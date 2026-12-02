/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMidRemCore
public import FormalResearch.SignUncertainty.FctHhatPhiSym
public import FormalResearch.SignUncertainty.FctHhatSymExp
public import FormalResearch.SignUncertainty.FctHhatConj
public import FormalResearch.SignUncertainty.FctHhatProfileSqrt
public import FormalResearch.SignUncertainty.FctHhatSymSech
public import FormalResearch.SignUncertainty.BinetVertical

/-!
# Even/odd `z = τ²` lifts of the smooth `τ`-amplitude `hhatSmoothAmp` (`fct:ce-band`, step 3b)

This module constructs real functions `G_ev, G_od : ℝ → ℝ` in `MidCompJet C_amp τ₁ U_z K_z`
(where `U_z = Ioo (-0.2 τ₁²) (5.5 τ₁²)`, `K_z = Icc 0 (5.5 τ₁²)`) such that for all
`|τ| ≤ 2 * τ₁`:
```
  hhatSmoothAmp K4 c L1 α τ = ((G_ev (τ ^ 2) : ℝ) : ℂ) + Complex.I * ((τ * G_od (τ ^ 2) : ℝ) : ℂ)
```
with constants `C_amp ≥ 0` and `c_amp ≥ 160000` depending only on `K4` and `h` (independent of `S_w`).

The construction decomposes `hhatSmoothAmp` into three cleanly lifted pieces:
1. Fixed `C^∞` even factor `e^{f0Base .ce τ} * sech²(π τ / 2) * hhatSqrtProfile τ`, multiplied by
   a fixed even `ContDiffBump` supported in `(-3/16, 3/16)` and lifted via `FctEvenDivide.evenLift 4`.
2. Remaining real exponential `e^{v1(τ) - K4 τ⁴ + α τ²}`, where `v1` is lifted at the `τ₁`-scale
   via `MidCompJet.of_evenLift_scaled` (`fct_comp_D_part1 .ce` gives `|∂^r v1| ≤ C τ₁^{3-r}`).
3. Complex factor `Z(τ) = e^{B_c(iτ)} Φ̂_c^{CE}(1 - iτ)`: conjugate-symmetric (`Z(-τ) = conj Z(τ)`),
   globally `C^∞` with uniform `C^{12}` bounds on `[-1, 1]` (`binetDiff_vertical_decay` +
   `fctPhiHat_edge_symbolK`), so `Re Z` lifts via `evenLift 4` and `Im Z / τ = hadamardRem 1 (Im Z)`
   lifts via `evenLift 4`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.BinetDecay

namespace FormalResearch.SignUncertainty

/-! ### 1. Fixed `C^∞` even factor `e^{f0Base .ce τ} * sech²(π τ / 2) * hhatSqrtProfile τ` -/

private noncomputable def hhatMidBumpRaw : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩

private noncomputable def hhatMidEvenBump (t : ℝ) : ℝ :=
  (hhatMidBumpRaw t + hhatMidBumpRaw (-t)) / 2

private lemma hhatMidEvenBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) hhatMidEvenBump :=
  ((hhatMidBumpRaw.contDiff).add (hhatMidBumpRaw.contDiff.comp contDiff_neg)).div_const 2

private lemma hhatMidEvenBump_even (t : ℝ) : hhatMidEvenBump (-t) = hhatMidEvenBump t := by
  unfold hhatMidEvenBump; rw [neg_neg, add_comm]

private lemma hhatMidEvenBump_one {t : ℝ} (ht : |t| ≤ 1 / 8) : hhatMidEvenBump t = 1 := by
  unfold hhatMidEvenBump
  have h1 : hhatMidBumpRaw t = 1 := hhatMidBumpRaw.one_of_mem_closedBall (by simpa [hhatMidBumpRaw, Real.norm_eq_abs] using ht)
  have h2 : hhatMidBumpRaw (-t) = 1 := hhatMidBumpRaw.one_of_mem_closedBall (by simpa [hhatMidBumpRaw, Real.norm_eq_abs, abs_neg] using ht)
  rw [h1, h2]; norm_num

private lemma hhatMidEvenBump_zero {t : ℝ} (ht : 3 / 16 ≤ |t|) : hhatMidEvenBump t = 0 := by
  unfold hhatMidEvenBump
  have h1 : hhatMidBumpRaw t = 0 := by
    by_contra hne
    have hm : t ∈ Function.support hhatMidBumpRaw := hne
    rw [hhatMidBumpRaw.support_eq] at hm
    simp only [hhatMidBumpRaw, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
    linarith
  have h2 : hhatMidBumpRaw (-t) = 0 := by
    by_contra hne
    have hm : -t ∈ Function.support hhatMidBumpRaw := hne
    rw [hhatMidBumpRaw.support_eq] at hm
    simp only [hhatMidBumpRaw, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg] at hm
    linarith
  rw [h1, h2]; norm_num

private noncomputable def hhatFixedEven (t : ℝ) : ℝ :=
  hhatMidEvenBump t * (Real.exp (f0Base .ce t) * (Real.cosh (π * t / 2) ^ 2)⁻¹ * hhatSqrtProfile t)

private lemma hhatFixedEven_contDiff : ContDiff ℝ (⊤ : ℕ∞) hhatFixedEven := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : |t| < 7 / 32
  · have hmem : t ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
      have hab := abs_lt.mp ht
      exact ⟨by linarith, by linarith⟩
    have hf0 : ContDiffAt ℝ (⊤ : ℕ∞) (f0Base .ce) t :=
      (contDiffOn_f0Base .ce).contDiffAt (isOpen_Ioo.mem_nhds hmem)
    have hsech : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (Real.cosh (π * x / 2) ^ 2)⁻¹) t := by
      have hcosh : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.cosh (π * x / 2) ^ 2) :=
        (Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2)).pow 2
      exact hcosh.contDiffAt.inv (pow_ne_zero 2 (Real.cosh_pos _).ne')
    have hsq : ContDiffAt ℝ (⊤ : ℕ∞) hhatSqrtProfile t :=
      hhatSqrtProfile_contDiffOn_near.contDiffAt (isOpen_Ioo.mem_nhds hmem)
    exact hhatMidEvenBump_contDiff.contDiffAt.mul ((Real.contDiff_exp.contDiffAt.comp t hf0 |>.mul hsech).mul hsq)
  · push Not at ht
    have hgt : 3 / 16 < |t| := by linarith
    have hev : hhatFixedEven =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {x : ℝ | 3 / 16 < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with x hx
      unfold hhatFixedEven
      rw [hhatMidEvenBump_zero (le_of_lt hx), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma hhatFixedEven_even (t : ℝ) : hhatFixedEven (-t) = hhatFixedEven t := by
  by_cases ht : |t| < 1 / 4
  · unfold hhatFixedEven
    rw [hhatMidEvenBump_even, f0Base_even ht, hhatSqrtProfile_even,
      show π * -t / 2 = -(π * t / 2) by ring, Real.cosh_neg]
  · push Not at ht
    have h316 : 3 / 16 ≤ |t| := by linarith
    unfold hhatFixedEven
    rw [hhatMidEvenBump_zero (by rwa [abs_neg]), hhatMidEvenBump_zero h316, zero_mul, zero_mul]

private lemma hhatFixedEven_eq_of_le {t : ℝ} (ht : |t| ≤ 1 / 8) :
    hhatFixedEven t = Real.exp (f0Base .ce t) * (Real.cosh (π * t / 2) ^ 2)⁻¹ * hhatSqrtProfile t := by
  unfold hhatFixedEven; rw [hhatMidEvenBump_one ht, one_mul]

/-- Fixed uniform `C^3` lift `L_fix` of `e^{f0Base .ce τ} * sech²(π τ / 2) * hhatSqrtProfile τ`. -/
private lemma hhatFixedEven_lift :
    ∃ C_fix : ℝ, 0 ≤ C_fix ∧ ∀ {τ₁ : ℝ}, 0 < τ₁ → τ₁ ≤ 1 →
      MidCompJet C_fix τ₁ (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) (evenLift 4 hhatFixedEven) ∧
      ∀ τ : ℝ, |τ| ≤ 1 / 8 →
        evenLift 4 hhatFixedEven (τ ^ 2) =
          Real.exp (f0Base .ce τ) * (Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ := by
  have hcont : ∀ k : ℕ, Continuous (iteratedDeriv k hhatFixedEven) := fun k =>
    (hhatFixedEven_contDiff.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top))
  have hbd_k : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k hhatFixedEven y| ≤ M := fun k => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont k).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
    have h1 : |iteratedDeriv k hhatFixedEven y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
    exact h1.trans (le_max_left _ _)
  choose M hM0 hM using hbd_k
  set B : ℝ := ∑ k ∈ Finset.range 12, M k
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => hM0 k
  refine ⟨evenLiftBound 3 4 1 B, evenLiftBound_nonneg 3 4 1 B zero_le_one hB0, fun {τ₁} hτ0 hτ1 => ?_⟩
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hjet := MidCompJet.of_evenLift_unif (R := 1) (B := B) le_rfl hB0 hτ0 hτ1
    (hhatFixedEven_contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun k hk y hy => (hM k y (abs_le.mp hy)).trans
      (Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_range.mpr (by omega))))
  rw [h1] at hjet
  refine ⟨hjet, fun τ hτ => ?_⟩
  rw [evenLift_sq (by norm_num) (hhatFixedEven_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) hhatFixedEven_even]
  exact hhatFixedEven_eq_of_le hτ

/-! ### 2. Uniform `C^{12}` bounds for `e^{B_c(iτ)}` and `Z(τ) = e^{B_c(iτ)} Φ̂_c^{CE}(1 - iτ)` -/

/-- Recursive uniform derivative envelope for `exp ∘ f` when `‖f(τ)‖ ≤ B0` and `‖f^{(r)}(τ)‖ ≤ B r` (`r ≥ 1`). -/
private noncomputable def expDerivEnv (B0 : ℝ) (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.exp B0
  | k + 1 => ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B (j + 1) * expDerivEnv B0 B (k - j)

private lemma expDerivEnv_nonneg {B0 : ℝ} {B : ℕ → ℝ} (hB : ∀ r, 0 ≤ B r) :
    ∀ k : ℕ, 0 ≤ expDerivEnv B0 B k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [expDerivEnv]; exact (Real.exp_pos _).le
    | succ k =>
      rw [expDerivEnv]
      exact Finset.sum_nonneg fun j hj => by
        have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB (j + 1))) (ih (k - j) (by omega))

private lemma norm_iteratedDeriv_cexp_le {f : ℝ → ℂ} {B0 : ℝ} {B : ℕ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hB : ∀ r, 0 ≤ B r)
    (h0 : ∀ τ : ℝ, ‖f τ‖ ≤ B0)
    (hk : ∀ r : ℕ, 1 ≤ r → ∀ τ : ℝ, ‖iteratedDeriv r f τ‖ ≤ B r) :
    ∀ k : ℕ, ∀ τ : ℝ, ‖iteratedDeriv k (fun t => Complex.exp (f t)) τ‖ ≤ expDerivEnv B0 B k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, expDerivEnv, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm (f τ)).trans (h0 τ))
    | succ k =>
      have hd_eq : deriv (fun t : ℝ => Complex.exp (f t)) = fun t => deriv f t * Complex.exp (f t) := by
        ext t
        have hfd : HasDerivAt f (deriv f t) t :=
          (hf.differentiable (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) t).hasDerivAt
        exact (hfd.cexp).congr_deriv (by ring) |>.deriv
      rw [iteratedDeriv_succ', hd_eq]
      have hcd1 : ContDiffAt ℝ k (deriv f) τ := by
        have hk1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
        rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hk1
        exact hk1.2.2.contDiffAt
      have hcd2 : ContDiffAt ℝ k (fun t => Complex.exp (f t)) τ :=
        (Complex.contDiff_exp.comp hf).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      change ‖iteratedDeriv k (deriv f * fun t => Complex.exp (f t)) τ‖ ≤ _
      rw [iteratedDeriv_mul hcd1 hcd2, expDerivEnv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
      rw [norm_mul, norm_mul, Complex.norm_natCast, ← iteratedDeriv_succ']
      have hb1 := hk (j + 1) (Nat.succ_pos j) τ
      have hb2 := ih (k - j) (by omega) τ
      have hBj := hB (j + 1)
      gcongr

private lemma iteratedDeriv_re_eq {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (τ : ℝ) :
    iteratedDeriv k (fun t => (f t).re) τ = (iteratedDeriv k f τ).re := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun t => (f t).re) = fun t => (iteratedDeriv k f t).re from funext ih]
    have hfk : DifferentiableAt ℝ (iteratedDeriv k f) τ :=
      hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) τ
    have h1 : HasDerivAt (fun t => (iteratedDeriv k f t).re) ((deriv (iteratedDeriv k f) τ).re) τ :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hfk.hasDerivAt)
    exact h1.deriv

private lemma iteratedDeriv_im_eq {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (τ : ℝ) :
    iteratedDeriv k (fun t => (f t).im) τ = (iteratedDeriv k f τ).im := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun t => (f t).im) = fun t => (iteratedDeriv k f t).im from funext ih]
    have hfk : DifferentiableAt ℝ (iteratedDeriv k f) τ :=
      hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) τ
    have h1 : HasDerivAt (fun t => (iteratedDeriv k f t).im) ((deriv (iteratedDeriv k f) τ).im) τ :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hfk.hasDerivAt)
    exact h1.deriv

private lemma hadamardRem_one_even_of_odd {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hodd : ∀ x, g (-x) = -g x) (x : ℝ) :
    hadamardRem 1 g (-x) = hadamardRem 1 g x := by
  rw [hadamardRem_succ, hadamardRem_succ]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add, iteratedDeriv_one]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd_even : ∀ y : ℝ, deriv g (-y) = deriv g y := fun y => by
    have h1 : HasDerivAt g (deriv g (-y)) (-y) := (hg.differentiable (by norm_num) (-y)).hasDerivAt
    have h2 : HasDerivAt (fun s => g (-s)) (-(deriv g (-y))) y :=
      (HasDerivAt.comp (h₂ := g) (h := fun s : ℝ => -s) y h1 (hasDerivAt_neg y)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s => -g s) (-(deriv g y)) y :=
      ((hg.differentiable (by norm_num) y).hasDerivAt).neg
    have heq : (fun s => g (-s)) = fun s => -g s := funext hodd
    have hu := (heq ▸ h2).unique h3
    linarith
  rw [mul_neg, hd_even]

/-! ### 3. Headline theorem: even/odd `MidCompJet` lifts for `hhatSmoothAmp` -/

set_option maxHeartbeats 800000 in
/-- **Even/odd `z = τ²` lifts of `hhatSmoothAmp K4 c L1 α τ`** on `|τ| ≤ 2 τ₁`:
constructs `G_ev, G_od ∈ MidCompJet C_amp τ₁ U_z K_z` (`U_z = Ioo (-0.2 τ₁²) (5.5 τ₁²)`,
`K_z = Icc 0 (5.4 τ₁²)`) with `hhatSmoothAmp τ = G_ev(τ²) + i τ G_od(τ²)` for all `|τ| ≤ 2 τ₁`,
with constants independent of `S_w`. -/
theorem hhatMid_tauAmp_lifts {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_amp c_amp : ℝ, 0 ≤ C_amp ∧ 160000 ≤ c_amp ∧ ∀ {c : ℝ}, c_amp ≤ c →
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let L1 := fctWarpL1K .ce h (-1) c
      let α := fctWarpAlphaK .ce h (-1) c
      let U_z : Set ℝ := Ioo (-(0.2 * τ₁ ^ 2)) (5.5 * τ₁ ^ 2)
      let K_z : Set ℝ := Icc (0 : ℝ) (5.4 * τ₁ ^ 2)
      ∃ G_ev G_od : ℝ → ℝ,
        MidCompJet C_amp τ₁ U_z K_z G_ev ∧
        MidCompJet C_amp τ₁ U_z K_z G_od ∧
        ∀ τ : ℝ, |τ| ≤ 2 * τ₁ →
          hhatSmoothAmp K4 c L1 α τ =
            ((G_ev (τ ^ 2) : ℝ) : ℂ) + Complex.I * ((τ * G_od (τ ^ 2) : ℝ) : ℂ) := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨C_fix, hCfix0, hFix⟩ := hhatFixedEven_lift
  obtain ⟨M_phi, c_phi, hMphi0, hPhi_sym⟩ := fctPhiHat_edge_symbolK .ce hK4 hD
  obtain ⟨c_conj, hPhi_conj⟩ := fctPhiHat_conjK .ce hK4 hD
  obtain ⟨C_α, c_α, hCα⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨τ₀, hτ₀_pos, _, C_v0b, C_v0m, C_va, C_v1b, C_v1m, _, _, _, _, _, _, _, _, _, _, _, _, hnn_v, _, _, _, hD1⟩ :=
    fct_comp_D_part1 .ce
  -- Uniform `C^{11}` bound for `v1` at the `τ₁`-scale
  let B_v1 : ℝ := ∑ k ∈ Finset.range 12, (C_v1b k + K4 * C_v1m k)
  have hBv1_nn : 0 ≤ B_v1 := Finset.sum_nonneg fun k _ => by
    have h1 := (hnn_v k).2.2.2.1; have h2 := (hnn_v k).2.2.2.2; positivity
  let C_v1 : ℝ := evenLiftBound 3 4 3 B_v1
  have hCv1_nn : 0 ≤ C_v1 := evenLiftBound_nonneg 3 4 3 B_v1 (by norm_num) hBv1_nn
  -- Uniform `C^{12}` bound for `Z(τ) = exp(binetDiff c (I * τ)) * Φ̂_c(1 - i τ)` on `|τ| ≤ 1`
  let B_bin_d : ℕ → ℝ := fun r => (r.factorial : ℝ) * 4 ^ r
  have hBbin_nn : ∀ r, 0 ≤ B_bin_d r := fun r => by positivity
  let B_bin_max : ℝ := ∑ k ∈ Finset.range 13, expDerivEnv (1 / 6) B_bin_d k
  have hBbinmax_nn : 0 ≤ B_bin_max := Finset.sum_nonneg fun k _ => expDerivEnv_nonneg hBbin_nn k
  let B_phi_max : ℝ := ∑ k ∈ Finset.range 13, (k.factorial : ℝ) * 8 ^ k * M_phi * 3
  have hBphimax_nn : 0 ≤ B_phi_max := Finset.sum_nonneg fun k _ => by positivity
  let B_Z : ℝ := (2 : ℝ) ^ 12 * B_bin_max * B_phi_max
  have hBZ_nn : 0 ≤ B_Z := by positivity
  let C_Z : ℝ := evenLiftBound 3 4 1 B_Z
  have hCZ_nn : 0 ≤ C_Z := evenLiftBound_nonneg 3 4 1 B_Z zero_le_one hBZ_nn
  -- Uniform `MidCompJet` constants
  let C_vr : ℝ := C_v1 + (4 * K4 + 2)
  have hCvr_nn : 0 ≤ C_vr := by positivity
  let C_evr : ℝ := 5 * Real.exp 3 * (max C_vr 1) ^ 3
  have hCevr_nn : 0 ≤ C_evr := by positivity
  let C_real : ℝ := 8 * C_fix * C_evr
  let C_amp : ℝ := 8 * C_real * C_Z
  -- Choose `c_amp` large enough for all smallness conditions
  have hev : ∀ᶠ c : ℝ in atTop,
      (160000 : ℝ) ≤ c ∧ c_phi ≤ c ∧ c_conj ≤ c ∧ c_α ≤ c ∧
      c ^ (-(1 / 4 : ℝ)) ≤ τ₀ ∧
      |C_α| * c ^ (-(1 / 6 : ℝ)) ≤ 1 ∧
      (100 : ℝ) * c ^ (-(1 / 2 : ℝ)) ≤ 1 ∧
      C_v1 * c ^ (-(3 / 4 : ℝ)) ≤ 1 ∧
      (31 * K4 + 6) * c ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
        (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))))))
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (Iic_mem_nhds hτ₀_pos)
    · have ht : Tendsto (fun c : ℝ => |C_α| * c ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul |C_α|
      exact ht.eventually (Iic_mem_nhds zero_lt_one)
    · have ht : Tendsto (fun c : ℝ => (100 : ℝ) * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (100 : ℝ)
      exact ht.eventually (Iic_mem_nhds zero_lt_one)
    · have ht : Tendsto (fun c : ℝ => C_v1 * c ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul C_v1
      exact ht.eventually (Iic_mem_nhds zero_lt_one)
    · have ht : Tendsto (fun c : ℝ => (31 * K4 + 6) * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (31 * K4 + 6)
      exact ht.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev
  refine ⟨C_amp, max 160000 c_ev, by positivity, le_max_left _ _, fun {c} hc => ?_⟩
  obtain ⟨hc160, hc_phi, hc_conj, hc_α, hτ₁_le_τ₀, hCα_small, h100_small, hCv1_small, hK4_small⟩ :=
    hc_ev c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc160]
  have hc1 : 1 ≤ c := by linarith only [hc160]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  set α : ℝ := fctWarpAlphaK .ce h (-1) c
  set U_z : Set ℝ := Ioo (-(0.2 * τ₁ ^ 2)) (5.5 * τ₁ ^ 2)
  set K_z : Set ℝ := Icc (0 : ℝ) (5.4 * τ₁ ^ 2)
  have hτ0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ20 : τ₁ ≤ 1 / 20 := by
    have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num) hc160 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have h3 : (160000 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 20 := by
      rw [show (160000 : ℝ) = (20 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    exact h2.trans_eq h3
  have hτ1 : τ₁ ≤ 1 := by linarith only [hτ20]
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁_3 : τ₁ ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁_4 : τ₁ ^ 4 * c = 1 := by
    dsimp only [τ₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    have h1 : (-(1 / 4 : ℝ)) * (4 : ℕ) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ hc0.ne']
  have hα_le : |α| ≤ τ₁ ^ 2 := by
    have h1 := (hCα (-1) c hε hc_α).2
    have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [hτ₁_sq]
    calc |α| ≤ C_α * c ^ (-(2 / 3 : ℝ)) := h1
      _ ≤ |C_α| * c ^ (-(2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self C_α) (by positivity)
      _ = (|C_α| * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [hsplit]; ring
      _ ≤ 1 * c ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hCα_small (by positivity)
      _ = c ^ (-(1 / 2 : ℝ)) := one_mul _
  have hα_le1 : |α| ≤ 1 := hα_le.trans (by nlinarith only [hτ1, hτ0])
  have hKZ_sub_UZ : K_z ⊆ U_z := fun z hz =>
    ⟨by linarith only [hz.1, sq_pos_of_pos hτ0], by linarith only [hz.2, sq_pos_of_pos hτ0]⟩
  have hUZ_sub_1 : U_z ⊆ Ioo (-1 : ℝ) 1 := fun z hz => by
    have h55 : 5.5 * τ₁ ^ 2 < 1 := by rw [hτ₁_sq]; linarith only [h100_small, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
    exact ⟨by linarith only [hz.1, h55, sq_pos_of_pos hτ0], lt_trans hz.2 h55⟩
  have hUZ_sub_9 : U_z ⊆ Ioo (-(τ₁ ^ 2)) (3 ^ 2 * τ₁ ^ 2) := fun z hz =>
    ⟨by linarith only [hz.1, sq_pos_of_pos hτ0], by linarith only [hz.2, sq_pos_of_pos hτ0]⟩
  -- Apply `fct_comp_D_part1 .ce`
  obtain ⟨hD_cd, hD_even, _, _, _, hD_inner, hD_derivs, _⟩ :=
    hD1 hK4 hc0 hτ0 hτ₁_le_τ₀ hτ₁_4 hα_le
  -- 1. Fixed even lift `L_fix`
  obtain ⟨hFix_jet, hFix_eq⟩ := hFix hτ0 hτ1
  have hFix_jetZ : MidCompJet C_fix τ₁ U_z K_z (evenLift 4 hhatFixedEven) :=
    hFix_jet.mono_set hUZ_sub_1 (hKZ_sub_UZ.trans hUZ_sub_1)
  -- 2. Scaled even lift of `v1` and `exp(v1 - K4 τ⁴ + α τ²)`
  set g_v1 : ℝ → ℝ := v1 .ce K4 c τ₁
  have hv1_def : g_v1 = fun t => v1Base .ce c τ₁ t + K4 * v1Marg c τ₁ t := by
    ext t; dsimp only [g_v1]; unfold v1; rfl
  have hv1_cd : ContDiff ℝ (⊤ : ℕ∞) g_v1 := by
    rw [hv1_def]; exact hD_cd.2.2.2.1.add (contDiff_const.mul hD_cd.2.2.2.2.1)
  have hv1_even : ∀ t, g_v1 (-t) = g_v1 t := fun t => by
    rw [hv1_def]; simp only [hD_even.2.2.2.1 t, hD_even.2.2.2.2.1 t]
  have hv1_iter_scale : ∀ k ≤ 11, ∀ t : ℝ, |t| ≤ 3 →
      |iteratedDeriv k (fun u => g_v1 (τ₁ * u)) t| ≤ B_v1 * τ₁ ^ 3 := by
    intro k hk t _
    -- `iteratedDeriv k (u ↦ g_v1 (τ₁ * u)) t = τ₁^k * iteratedDeriv k g_v1 (τ₁ * t)`
    have hscale : ∀ m : ℕ, ∀ x : ℝ, iteratedDeriv m (fun u => g_v1 (τ₁ * u)) x =
        τ₁ ^ m * iteratedDeriv m g_v1 (τ₁ * x) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ihm =>
        intro x
        rw [iteratedDeriv_succ, show iteratedDeriv m (fun u => g_v1 (τ₁ * u)) =
          fun u => τ₁ ^ m * iteratedDeriv m g_v1 (τ₁ * u) from funext ihm]
        have h1 : HasDerivAt (iteratedDeriv m g_v1) (iteratedDeriv (m + 1) g_v1 (τ₁ * x)) (τ₁ * x) := by
          rw [iteratedDeriv_succ]
          exact (hv1_cd.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) (τ₁ * x)).hasDerivAt
        have h2 : HasDerivAt (fun u => τ₁ * u) τ₁ x := by simpa using (hasDerivAt_id x).const_mul τ₁
        have h3 : HasDerivAt (fun u => τ₁ ^ m * iteratedDeriv m g_v1 (τ₁ * u))
            (τ₁ ^ m * (iteratedDeriv (m + 1) g_v1 (τ₁ * x) * τ₁)) x :=
          (HasDerivAt.comp (h₂ := iteratedDeriv m g_v1) (h := fun u => τ₁ * u) x h1 h2).const_mul (τ₁ ^ m)
        rw [h3.deriv, pow_succ]; ring
    rw [hscale k t, abs_mul, abs_pow, abs_of_pos hτ0]
    have hadd : iteratedDeriv k g_v1 (τ₁ * t) =
        iteratedDeriv k (v1Base .ce c τ₁) (τ₁ * t) + K4 * iteratedDeriv k (v1Marg c τ₁) (τ₁ * t) := by
      rw [hv1_def]
      have h1 : ContDiffAt ℝ k (v1Base .ce c τ₁) (τ₁ * t) :=
        hD_cd.2.2.2.1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have h2 : ContDiffAt ℝ k (v1Marg c τ₁) (τ₁ * t) :=
        hD_cd.2.2.2.2.1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      change iteratedDeriv k (v1Base .ce c τ₁ + fun u => K4 * v1Marg c τ₁ u) (τ₁ * t) = _
      rw [iteratedDeriv_add h1 (contDiffAt_const.mul h2), iteratedDeriv_const_mul_field]
    have hd := hD_derivs k (τ₁ * t)
    have hc_inv : c⁻¹ = τ₁ ^ 4 := by
      have h1 := congrArg (fun x => x * c⁻¹) hτ₁_4
      rw [mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one, one_mul] at h1
      exact h1.symm
    have hp1 : τ₁ ^ k * (c⁻¹ * τ₁ ^ ((-1 : ℤ) - (k : ℤ))) = τ₁ ^ 3 := by
      rw [hc_inv, ← zpow_natCast τ₁ k, ← zpow_natCast τ₁ 4, ← zpow_add₀ hτ0.ne', ← zpow_add₀ hτ0.ne']
      have he : (k : ℤ) + ((4 : ℕ) + ((-1 : ℤ) - (k : ℤ))) = (3 : ℤ) := by omega
      rw [he]; norm_cast
    have hp2 : τ₁ ^ k * (c⁻¹ * τ₁ ^ ((1 : ℤ) - (k : ℤ))) = τ₁ ^ 5 := by
      rw [hc_inv, ← zpow_natCast τ₁ k, ← zpow_natCast τ₁ 4, ← zpow_add₀ hτ0.ne', ← zpow_add₀ hτ0.ne']
      have he : (k : ℤ) + ((4 : ℕ) + ((1 : ℤ) - (k : ℤ))) = (5 : ℤ) := by omega
      rw [he]; norm_cast
    have hτ5_le3 : τ₁ ^ 5 ≤ τ₁ ^ 3 := by
      have : τ₁ ^ 2 ≤ 1 := by nlinarith only [hτ1, hτ0]
      nlinarith only [this, pow_pos hτ0 3]
    have hterm_le : C_v1b k + K4 * C_v1m k ≤ B_v1 :=
      Finset.single_le_sum (f := fun j => C_v1b j + K4 * C_v1m j)
        (fun j _ => by have h1 := (hnn_v j).2.2.2.1; have h2 := (hnn_v j).2.2.2.2; positivity)
        (Finset.mem_range.mpr (by omega))
    have h1 : |iteratedDeriv k (v1Base .ce c τ₁) (τ₁ * t)| ≤ C_v1b k * (c⁻¹ * τ₁ ^ ((-1 : ℤ) - (k : ℤ))) := by
      simpa [mul_assoc] using hd.2.2.2.1
    have h2 : |iteratedDeriv k (v1Marg c τ₁) (τ₁ * t)| ≤ C_v1m k * (c⁻¹ * τ₁ ^ ((1 : ℤ) - (k : ℤ))) := by
      simpa [mul_assoc] using hd.2.2.2.2
    have hK4_pos : 0 < K4 := by linarith only [hK4]
    rw [hadd]
    calc τ₁ ^ k * |iteratedDeriv k (v1Base .ce c τ₁) (τ₁ * t) + K4 * iteratedDeriv k (v1Marg c τ₁) (τ₁ * t)|
        ≤ τ₁ ^ k * (|iteratedDeriv k (v1Base .ce c τ₁) (τ₁ * t)| + K4 * |iteratedDeriv k (v1Marg c τ₁) (τ₁ * t)|) := by
          gcongr
          calc |iteratedDeriv k (v1Base .ce c τ₁) (τ₁ * t) + K4 * iteratedDeriv k (v1Marg c τ₁) (τ₁ * t)|
              ≤ |iteratedDeriv k (v1Base .ce c τ₁) (τ₁ * t)| + |K4 * iteratedDeriv k (v1Marg c τ₁) (τ₁ * t)| :=
                abs_add_le _ _
            _ = |iteratedDeriv k (v1Base .ce c τ₁) (τ₁ * t)| + K4 * |iteratedDeriv k (v1Marg c τ₁) (τ₁ * t)| := by
                rw [abs_mul, abs_of_pos hK4_pos]
      _ ≤ τ₁ ^ k * (C_v1b k * (c⁻¹ * τ₁ ^ ((-1 : ℤ) - (k : ℤ))) +
            K4 * (C_v1m k * (c⁻¹ * τ₁ ^ ((1 : ℤ) - (k : ℤ))))) := by gcongr
      _ = C_v1b k * (τ₁ ^ k * (c⁻¹ * τ₁ ^ ((-1 : ℤ) - (k : ℤ)))) +
            K4 * C_v1m k * (τ₁ ^ k * (c⁻¹ * τ₁ ^ ((1 : ℤ) - (k : ℤ)))) := by ring
      _ = C_v1b k * τ₁ ^ 3 + K4 * C_v1m k * τ₁ ^ 5 := by rw [hp1, hp2]
      _ ≤ C_v1b k * τ₁ ^ 3 + K4 * C_v1m k * τ₁ ^ 3 := by
          have := (hnn_v k).2.2.2.2; gcongr
      _ = (C_v1b k + K4 * C_v1m k) * τ₁ ^ 3 := by ring
      _ ≤ B_v1 * τ₁ ^ 3 := mul_le_mul_of_nonneg_right hterm_le (pow_nonneg hτ0.le 3)
  obtain ⟨hv1_jet9, hv1_lift_eq⟩ := MidCompJet.of_evenLift_scaled (R := 3) (B := B_v1)
    (by norm_num) hBv1_nn hτ0 hτ1 (hv1_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hv1_even hv1_iter_scale
  let L_v1 : ℝ → ℝ := fun z => evenLift 4 (fun u => g_v1 (τ₁ * u)) (z / τ₁ ^ 2)
  have hv1_jetZ : MidCompJet C_v1 τ₁ U_z K_z L_v1 :=
    hv1_jet9.mono_set hUZ_sub_9 (hKZ_sub_UZ.trans hUZ_sub_9)
  -- Check `|L_v1 z| ≤ 1` on `U_z` (using `evenLift_jc` with `B_v1 * τ₁^3`)
  have hv1_abs1 : ∀ z ∈ U_z, |L_v1 z| ≤ 1 := fun z hz => by
    have hmaps : z / τ₁ ^ 2 ∈ Ioo (-1 : ℝ) (3 ^ 2) := by
      have hz9 := hUZ_sub_9 hz
      constructor
      · rw [lt_div_iff₀ (sq_pos_of_pos hτ0)]; linarith [hz9.1]
      · rw [div_lt_iff₀ (sq_pos_of_pos hτ0)]; exact hz9.2
    have hh_cd : ContDiff ℝ 11 (fun u => g_v1 (τ₁ * u)) :=
      (hv1_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.mul contDiff_id)
    have hjc := evenLift_jc (M := 3) (N := 4) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3)
      (by positivity : 0 ≤ B_v1 * τ₁ ^ 3) hh_cd hv1_iter_scale
    have hb0 := hjc.2 0 (by norm_num) (z / τ₁ ^ 2) hmaps
    rw [iteratedFDerivWithin_of_isOpen 0 isOpen_Ioo hmaps, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_zero, Real.norm_eq_abs] at hb0
    have hlin : evenLiftBound 3 4 3 (B_v1 * τ₁ ^ 3) = C_v1 * τ₁ ^ 3 := by
      dsimp only [C_v1]; unfold evenLiftBound
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hmap : ∀ l : List SqrtTerm,
          ((l.map fun t => |t.c| * (3 : ℝ) ^ (2 * t.k + 1) *
            (B_v1 * τ₁ ^ 3 + (4 : ℕ) * ((Nat.factorial (2 * 4) : ℝ) * (3 : ℝ) ^ (2 ^ 2 * 4)) * (B_v1 * τ₁ ^ 3))).sum) =
          ((l.map fun t => |t.c| * (3 : ℝ) ^ (2 * t.k + 1) *
            (B_v1 + (4 : ℕ) * ((Nat.factorial (2 * 4) : ℝ) * (3 : ℝ) ^ (2 ^ 2 * 4)) * B_v1)).sum) * τ₁ ^ 3 := fun l => by
        induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hmap, hmap, hmap, hmap]; ring
    rw [hlin, hτ₁_3] at hb0
    exact hb0.trans hCv1_small
  -- Polynomial `v_poly(z) = -K4 * z^2 + α * z`
  let v_poly : ℝ → ℝ := fun z => -K4 * z ^ 2 + α * z
  have hvpoly_jet : MidCompJet (4 * K4 + 2) τ₁ U_z K_z v_poly := by
    have hcd : ContDiffOn ℝ 3 v_poly U_z :=
      ((contDiffOn_const.mul (contDiffOn_id.pow 2)).add (contDiffOn_const.mul contDiffOn_id))
    have hd1 : deriv v_poly = fun z => -2 * K4 * z + α := by
      ext z; dsimp only [v_poly]
      have h1 := ((hasDerivAt_pow 2 z).const_mul (-K4)).add ((hasDerivAt_id z).const_mul α)
      exact (h1.congr_deriv (by ring)).deriv
    have hd2 : iteratedDeriv 2 v_poly = fun _ => -2 * K4 := by
      ext z; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((hasDerivAt_id z).const_mul (-2 * K4)).add_const α).congr_deriv (by ring) |>.deriv
    have hd3 : iteratedDeriv 3 v_poly = fun _ => 0 := by
      ext z; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]; exact deriv_const z _
    refine MidCompJet.of_C3_unif hτ0 hτ1 (by positivity) hcd fun k hk z hz => ?_
    have hz1 : |z| ≤ 1 := by
      have hz' := hUZ_sub_1 (hKZ_sub_UZ hz)
      exact abs_le.mpr ⟨hz'.1.le, hz'.2.le⟩
    interval_cases k
    · rw [iteratedDeriv_zero]; dsimp only [v_poly]
      have h1 : |-K4 * z ^ 2| ≤ K4 := by
        rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hK4]), abs_pow]
        have : |z| ^ 2 ≤ 1 := by nlinarith only [hz1, abs_nonneg z]
        nlinarith only [this, hK4]
      have h2 : |α * z| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul hα_le1 hz1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (abs_add_le _ _).trans (by linarith only [h1, h2, hK4])
    · rw [iteratedDeriv_one, hd1]
      have h1 : |-2 * K4 * z| ≤ 2 * K4 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos (by linarith only [hK4])]
        nlinarith only [hz1, hK4]
      exact (abs_add_le _ _).trans (by linarith only [h1, hα_le1, hK4])
    · rw [hd2, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos (by linarith only [hK4])]; linarith only [hK4]
    · rw [hd3, abs_zero]; positivity
  have hvpoly_abs1 : ∀ z ∈ U_z, |v_poly z| ≤ 1 := fun z hz => by
    have hz55 : |z| ≤ 5.5 * τ₁ ^ 2 := abs_le.mpr ⟨by linarith only [hz.1, sq_pos_of_pos hτ0], hz.2.le⟩
    have hz1 : |z| ≤ 1 := by
      have hz' := hUZ_sub_1 hz; exact abs_le.mpr ⟨hz'.1.le, hz'.2.le⟩
    dsimp only [v_poly]
    have h1 : |-K4 * z ^ 2| ≤ 31 * K4 * c ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hK4]), abs_pow]
      have hsq : |z| ^ 2 ≤ 31 * τ₁ ^ 2 := by
        have : |z| ^ 2 ≤ |z| := by nlinarith only [hz1, abs_nonneg z]
        linarith only [this, hz55, sq_pos_of_pos hτ0]
      rw [← hτ₁_sq]; nlinarith only [hsq, hK4]
    have h2 : |α * z| ≤ 6 * c ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, ← hτ₁_sq]
      calc |α| * |z| ≤ 1 * (5.5 * τ₁ ^ 2) := mul_le_mul hα_le1 hz55 (abs_nonneg _) zero_le_one
        _ ≤ 6 * τ₁ ^ 2 := by linarith only [sq_pos_of_pos hτ0]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, hK4_small])
  -- Combine `L_vr = L_v1 + v_poly` and compose with `Real.exp` on `Ioo (-3) 3`
  let L_vr : ℝ → ℝ := fun z => L_v1 z + v_poly z
  have hLvr_jet : MidCompJet C_vr τ₁ U_z K_z L_vr := hv1_jetZ.add isOpen_Ioo hKZ_sub_UZ hvpoly_jet
  have hLvr_maps : MapsTo L_vr U_z (Ioo (-3 : ℝ) 3) := fun z hz => by
    have hab : |L_vr z| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hv1_abs1 z hz, hvpoly_abs1 z hz])
    exact ⟨by linarith only [(abs_le.mp hab).1], by linarith only [(abs_le.mp hab).2]⟩
  have hexp3_jet : MidCompJet (Real.exp 3) τ₁ (Ioo (-3 : ℝ) 3) (Ioo (-3 : ℝ) 3) Real.exp := by
    refine MidCompJet.of_C3_unif hτ0 hτ1 (Real.exp_pos 3).le
      (Real.contDiff_exp.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) fun k hk x hx => ?_
    have hiter : iteratedDeriv k Real.exp x = Real.exp x := by
      clear hk hx
      induction k generalizing x with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ, show iteratedDeriv k Real.exp = Real.exp from funext ih, Real.deriv_exp]
    rw [hiter, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2.le
  let L_evr : ℝ → ℝ := fun z => Real.exp (L_vr z)
  have hLevr_jet : MidCompJet C_evr τ₁ U_z K_z L_evr :=
    hexp3_jet.comp isOpen_Ioo isOpen_Ioo hKZ_sub_UZ hτ0 hτ1 (Real.exp_pos 3).le hLvr_jet
      hLvr_maps (fun z hz => hLvr_maps (hKZ_sub_UZ hz))
  -- Real factor `L_real = evenLift 4 hhatFixedEven * L_evr`
  let L_real : ℝ → ℝ := fun z => evenLift 4 hhatFixedEven z * L_evr z
  have hLreal_jet : MidCompJet C_real τ₁ U_z K_z L_real :=
    hFix_jetZ.mul isOpen_Ioo hKZ_sub_UZ hτ0 hτ1 hCfix0 hCevr_nn hLevr_jet
  -- 3. Complex factor `Z(τ) = exp(binetDiff c (I * τ)) * fctPhiHatK .ce h (-1) c (1 - τ * I)`
  let f_bin : ℝ → ℂ := fun t => Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (t : ℂ)))
  let f_phi : ℝ → ℂ := fun t => fctPhiHatK .ce h (-1) c (1 - (t : ℂ) * Complex.I)
  let Z : ℝ → ℂ := fun t => f_bin t * f_phi t
  obtain ⟨hbin_cd, hbin_0, _⟩ := binetImag_edge_bounds 12 hc1
  have hbin_cd' : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => FormalResearch.Asymptotics.binetDiff c (Complex.I * (t : ℂ))) :=
    hbin_cd.of_le le_top
  obtain ⟨hphi_cd, hphi_bd⟩ := hPhi_sym (-1) c hε hc_phi
  have hfbin_cd : ContDiff ℝ (⊤ : ℕ∞) f_bin := Complex.contDiff_exp.comp hbin_cd'
  have hfbin_bd : ∀ k ≤ 12, ∀ τ : ℝ, ‖iteratedDeriv k f_bin τ‖ ≤ B_bin_max := fun k hk τ => by
    have h1 := norm_iteratedDeriv_cexp_le hbin_cd' hBbin_nn hbin_0 (fun r hr t => by
      have hdec := binetDiff_vertical_decay hc0 hr t
      have hden : 1 ≤ c * (1 + |t|) ^ (r + 1) := by
        have : 1 ≤ (1 + |t|) ^ (r + 1) := one_le_pow₀ (by linarith [abs_nonneg t])
        nlinarith only [hc1, this]
      exact hdec.trans (div_le_self (by positivity) hden)) k τ
    exact h1.trans (Finset.single_le_sum (f := fun j => expDerivEnv (1 / 6) B_bin_d j)
      (fun j _ => expDerivEnv_nonneg hBbin_nn j) (Finset.mem_range.mpr (by omega)))
  have hfphi_bd : ∀ k ≤ 12, ∀ τ : ℝ, |τ| ≤ 1 → ‖iteratedDeriv k f_phi τ‖ ≤ B_phi_max := fun k hk τ hτ => by
    have h1 := hphi_bd k τ
    have h2 : (k.factorial : ℝ) * 8 ^ k * M_phi * (2 + |τ|) ≤ (k.factorial : ℝ) * 8 ^ k * M_phi * 3 := by
      gcongr; linarith
    exact (h1.trans h2).trans (Finset.single_le_sum (f := fun j => (j.factorial : ℝ) * 8 ^ j * M_phi * 3)
      (fun j _ => by positivity) (Finset.mem_range.mpr (by omega)))
  have hZ_cd : ContDiff ℝ (⊤ : ℕ∞) Z := hfbin_cd.mul hphi_cd
  have hZ_bd : ∀ k ≤ 12, ∀ τ : ℝ, |τ| ≤ 1 → ‖iteratedDeriv k Z τ‖ ≤ B_Z := fun k hk τ hτ => by
    have h1 : ContDiffAt ℝ k f_bin τ := hfbin_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContDiffAt ℝ k f_phi τ := hphi_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    change ‖iteratedDeriv k (f_bin * f_phi) τ‖ ≤ _
    rw [iteratedDeriv_mul h1 h2]
    calc ‖∑ j ∈ Finset.range (k + 1), _‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖((k.choose j : ℕ) : ℂ) * iteratedDeriv j f_bin τ *
            iteratedDeriv (k - j) f_phi τ‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (B_bin_max * B_phi_max) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ k := by simp only [Finset.mem_range] at hj; omega
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hfbin_bd j (by omega) τ) (hfphi_bd (k - j) (by omega) τ hτ) (norm_nonneg _) hBbinmax_nn)
            (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (B_bin_max * B_phi_max) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ 12 * (B_bin_max * B_phi_max) := by
          have hsum2 : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hsum2]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = B_Z := by dsimp only [B_Z]; ring
  -- Conjugate symmetry `Z (-τ) = starRingEnd ℂ (Z τ)`
  have hZ_conj : ∀ τ : ℝ, Z (-τ) = starRingEnd ℂ (Z τ) := fun τ => by
    have hmem : (1 : ℂ) - (τ : ℂ) * Complex.I ∈ closedStrip := ⟨by simp, by simp⟩
    have hPhi := hPhi_conj (-1) c hε hc_conj _ hmem
    have hPhi' : f_phi (-τ) = starRingEnd ℂ (f_phi τ) := by
      dsimp only [f_phi]
      have e : starRingEnd ℂ ((1 : ℂ) - (τ : ℂ) * Complex.I) = 1 - ((-τ : ℝ) : ℂ) * Complex.I := by simp
      rw [← e]; exact hPhi
    have hBin' : f_bin (-τ) = starRingEnd ℂ (f_bin τ) := by
      dsimp only [f_bin]
      rw [← Complex.exp_conj, ← binetDiff_conj]
      congr 2; simp
    dsimp only [Z]; rw [hBin', hPhi', map_mul]
  -- Lift `g_re(τ) = (Z τ).re` (even) and `g_im(τ) = (Z τ).im` (odd)
  let g_re : ℝ → ℝ := fun t => (Z t).re
  let g_im : ℝ → ℝ := fun t => (Z t).im
  have hgre_cd : ContDiff ℝ (⊤ : ℕ∞) g_re := Complex.reCLM.contDiff.comp hZ_cd
  have hgim_cd : ContDiff ℝ (⊤ : ℕ∞) g_im := Complex.imCLM.contDiff.comp hZ_cd
  have hgre_even : ∀ t, g_re (-t) = g_re t := fun t => by dsimp only [g_re]; rw [hZ_conj t, Complex.conj_re]
  have hgim_odd : ∀ t, g_im (-t) = -g_im t := fun t => by dsimp only [g_im]; rw [hZ_conj t, Complex.conj_im]
  have hgim_0 : g_im 0 = 0 := by have := hgim_odd 0; rw [neg_zero] at this; linarith
  have hgre_bd : ∀ k ≤ 11, ∀ y : ℝ, |y| ≤ 1 → |iteratedDeriv k g_re y| ≤ B_Z := fun k hk y hy => by
    rw [iteratedDeriv_re_eq hZ_cd y]
    exact (Complex.abs_re_le_norm _).trans (hZ_bd k (by omega) y hy)
  have hgim_bd : ∀ k ≤ 12, ∀ y : ℝ, |y| ≤ 1 → |iteratedDeriv k g_im y| ≤ B_Z := fun k hk y hy => by
    rw [iteratedDeriv_im_eq hZ_cd y]
    exact (Complex.abs_im_le_norm _).trans (hZ_bd k hk y hy)
  let L_Zre : ℝ → ℝ := evenLift 4 g_re
  have hLZre_jet : MidCompJet C_Z τ₁ U_z K_z L_Zre := by
    have h1 := MidCompJet.of_evenLift_unif (R := 1) (B := B_Z) le_rfl hBZ_nn hτ0 hτ1
      (hgre_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hgre_bd
    rw [one_pow] at h1
    exact h1.mono_set hUZ_sub_1 (hKZ_sub_UZ.trans hUZ_sub_1)
  let h_im : ℝ → ℝ := hadamardRem 1 g_im
  have hhim_cd : ContDiff ℝ 11 h_im :=
    (hadamardRem_contDiff_and_iteratedDeriv (k := 1) (n := 11) (hgim_cd.of_le (WithTop.coe_le_coe.mpr le_top))).1
  have hhim_even : ∀ t, h_im (-t) = h_im t := fun t =>
    hadamardRem_one_even_of_odd (hgim_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hgim_odd t
  have hhim_bd : ∀ k ≤ 11, ∀ y : ℝ, |y| ≤ 1 → |iteratedDeriv k h_im y| ≤ B_Z := fun k hk y hy =>
    abs_iteratedDeriv_hadamardRem_le (k := 1) (r := k)
      (hgim_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hBZ_nn (fun u hu => hgim_bd (1 + k) (by omega) u hu) hy
  let L_Zim : ℝ → ℝ := evenLift 4 h_im
  have hLZim_jet : MidCompJet C_Z τ₁ U_z K_z L_Zim := by
    have h1 := MidCompJet.of_evenLift_unif (R := 1) (B := B_Z) le_rfl hBZ_nn hτ0 hτ1 hhim_cd hhim_bd
    rw [one_pow] at h1
    exact h1.mono_set hUZ_sub_1 (hKZ_sub_UZ.trans hUZ_sub_1)
  -- 4. Final products `G_ev = L_real * L_Zre` and `G_od = L_real * L_Zim`
  refine ⟨fun z => L_real z * L_Zre z, fun z => L_real z * L_Zim z,
    hLreal_jet.mul isOpen_Ioo hKZ_sub_UZ hτ0 hτ1 (by positivity) hCZ_nn hLZre_jet,
    hLreal_jet.mul isOpen_Ioo hKZ_sub_UZ hτ0 hτ1 (by positivity) hCZ_nn hLZim_jet,
    fun τ hτ => ?_⟩
  have hτ_18 : |τ| ≤ 1 / 8 := hτ.trans (by linarith only [hτ20])
  have hinner := hD_inner τ hτ
  have hv_eq : vTotal .ce K4 c α τ₁ τ = f0Base .ce τ + (g_v1 τ - K4 * τ ^ 4 + α * τ ^ 2) := by
    unfold vTotal v0
    dsimp only [g_v1]
    rw [hinner.1, hinner.2.1, hinner.2.2.1]
    ring
  have hLreal_val : L_real (τ ^ 2) =
      Real.exp (vTotal .ce K4 c α τ₁ τ) * (Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ := by
    dsimp only [L_real, L_evr, L_vr, v_poly]
    rw [hFix_eq τ hτ_18, show L_v1 (τ ^ 2) = g_v1 τ from hv1_lift_eq τ, hv_eq]
    have hexp_eq : Real.exp (f0Base .ce τ) * Real.exp (g_v1 τ + (-K4 * (τ ^ 2) ^ 2 + α * τ ^ 2)) =
        Real.exp (f0Base .ce τ + (g_v1 τ - K4 * τ ^ 4 + α * τ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (f0Base .ce τ) * (Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ *
            Real.exp (g_v1 τ + (-K4 * (τ ^ 2) ^ 2 + α * τ ^ 2))
        = (Real.exp (f0Base .ce τ) * Real.exp (g_v1 τ + (-K4 * (τ ^ 2) ^ 2 + α * τ ^ 2))) *
            (Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ := by ring
      _ = Real.exp (f0Base .ce τ + (g_v1 τ - K4 * τ ^ 4 + α * τ ^ 2)) *
            (Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ := by rw [hexp_eq]
  have hLZre_val : L_Zre (τ ^ 2) = (Z τ).re := by
    dsimp only [L_Zre]
    rw [evenLift_sq (by norm_num) (hgre_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hgre_even]
  have hLZim_val : τ * L_Zim (τ ^ 2) = (Z τ).im := by
    dsimp only [L_Zim]
    rw [evenLift_sq (by norm_num) (hhim_cd.of_le (by norm_num)) hhim_even]
    have hid := hadamardRem_identity (k := 1) (hgim_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      (fun j hj => by interval_cases j; simpa using hgim_0) τ
    rw [pow_one] at hid
    exact hid.symm
  have hZ_split : Z τ = ((L_Zre (τ ^ 2) : ℝ) : ℂ) + Complex.I * ((τ * L_Zim (τ ^ 2) : ℝ) : ℂ) := by
    rw [hLZre_val, hLZim_val, mul_comm Complex.I]; exact (Complex.re_add_im (Z τ)).symm
  unfold hhatSmoothAmp
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  have hrearr :
      Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
        ((Real.exp (vTotal .ce K4 c α τ₁ τ) : ℝ) : ℂ) *
        fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) *
        (((Real.cosh (π * τ / 2) ^ 2)⁻¹ : ℝ) : ℂ) * ((hhatSqrtProfile τ : ℝ) : ℂ) =
      ((L_real (τ ^ 2) : ℝ) : ℂ) * Z τ := by
    rw [hLreal_val]
    dsimp only [Z, f_bin, f_phi, fctPhiHatK, L1, α]
    push_cast; ring
  rw [hrearr, hZ_split]
  push_cast; ring

/-- info: 'FormalResearch.SignUncertainty.hhatMid_tauAmp_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_tauAmp_lifts

end FormalResearch.SignUncertainty
