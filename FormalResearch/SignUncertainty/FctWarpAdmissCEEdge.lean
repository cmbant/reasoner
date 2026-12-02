/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpAdmissCE

/-!
# The edge condition (M3) for the regularised multiplier `whatMul` and unconditional admissibility of `ctWwarpK .ce`

The right edge of `ctWwarpK .ce` is the left edge of `whatMul` (`W(1-iτ) = -whatMul(iτ)`).  The trace
`g(τ) = whatMul c Φ D (iτ) = C' Φ(1-iτ) D(iτ) H_CE(1-iτ) e^{-h(iτ)} (1-iτ)^{-1/2} (λ+iτ)^{-1/2}` is `C²` on all of `ℝ` and has the graded envelope
`EJ · 0 N 1 M` (the factor `H_CE(1-iτ) = π²/(4cosh²(πτ/2))` decays like `e^{-π|τ|}`), so (M3) follows from smoothness near `0` and the envelope far away.

* `edge0_of_contDiff_EJ`: a globally `C²` trace with an `EJ · 0 N 1 M` envelope satisfies `StripEdge0 (1/2)`.
* `sech_EJ`, `cpow_neg_env2`: the two new factor envelopes.
* `whatMul_stripEdge0`: (M3) for `whatMul`.
* `ctWwarpK_ce_admissible`: `StripAdmissFullData (1/2) (ctWwarpK .ce Φ̂ D (-1) c)`, unconditional given the splitting and compensator data.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- A trace that is `C²` on all of `ℝ` and has the envelope `EJ · 0 N 1 M` satisfies (M3) with `α = 1/2`: near `0` by the mean value theorem on `[-1,1]`
(so `g(0)` need not vanish), far away by `ejW_zero_far_le`. -/
lemma edge0_of_contDiff_EJ {W : ℂ → ℂ} {N : ℕ} {M : ℝ} (hc : ContDiff ℝ 2 (stripEdge0 W))
    (hE : EJ (stripEdge0 W) 0 N 1 M) : StripEdge0 (1 / 2 : ℝ) W := by
  set g := stripEdge0 W with hg
  have hd1 : ContDiff ℝ 1 (deriv g) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) g := by simpa [one_add_one_eq_two] using hc
    exact ((contDiff_succ_iff_deriv (𝕜 := ℝ)).mp h2).2.2
  have hdg : Differentiable ℝ g := hc.differentiable (by norm_num)
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨K2, hK2⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd1.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨K, hK0, hK⟩ := ejW_zero_far_le N
  have hM := hE.hM
  refine ⟨hc.contDiffOn, ⟨max (max K1 K2) 0, fun τ hτ hτ1 => ?_⟩, ⟨4 * M * K, fun τ hτ => ?_⟩⟩
  · have h0 : 0 < |τ| := abs_pos.mpr hτ
    have hmem : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩
    have hC : 0 ≤ max (max K1 K2) 0 := le_max_right _ _
    have p0 : |τ| ≤ |τ| ^ (1 / 2 : ℝ) := by
      calc |τ| = |τ| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |τ| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 hτ1 (by norm_num)
    have p1 : 1 ≤ |τ| ^ ((1 / 2 : ℝ) - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 hτ1 (by norm_num)
    have p2 : 1 ≤ |τ| ^ ((1 / 2 : ℝ) - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 hτ1 (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · have hmv : ‖g τ - g 0‖ ≤ K1 * ‖τ - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-1 : ℝ) 1) (fun x _ => hdg x)
          (fun x hx => hK1 x hx) (convex_Icc _ _) ⟨by norm_num, by norm_num⟩ hmem
      rw [sub_zero, Real.norm_eq_abs] at hmv
      have : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0 ⟨by norm_num, by norm_num⟩)
      calc ‖g τ - g 0‖ ≤ K1 * |τ| := hmv
        _ ≤ max (max K1 K2) 0 * |τ| ^ (1 / 2 : ℝ) := by
          have : K1 ≤ max (max K1 K2) 0 := (le_max_left _ _).trans (le_max_left _ _)
          exact mul_le_mul this p0 h0.le hC
    · have := hK1 τ hmem
      have hK1' : K1 ≤ max (max K1 K2) 0 := (le_max_left _ _).trans (le_max_left _ _)
      calc ‖deriv g τ‖ ≤ K1 := this
        _ ≤ max (max K1 K2) 0 * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left p1 hC
    · have := hK2 τ hmem
      have hK2' : K2 ≤ max (max K1 K2) 0 := (le_max_right _ _).trans (le_max_left _ _)
      calc ‖deriv (deriv g) τ‖ ≤ K2 := this
        _ ≤ max (max K1 K2) 0 * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left p2 hC
  · have hτ' : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ; linarith
    have hw := fun j (hj : j ≤ 2) => hK τ hτ j hj
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ M * ejW 0 N 1 0 τ := hE.b0 τ hτ'
        _ ≤ M * (4 * K * (1 + |τ|) ^ (-(2 : ℝ))) := by gcongr; exact hw 0 (by norm_num)
        _ = _ := by ring
    · calc _ ≤ M * ejW 0 N 1 1 τ := hE.b1 τ hτ'
        _ ≤ M * (4 * K * (1 + |τ|) ^ (-(2 : ℝ))) := by gcongr; exact hw 1 (by norm_num)
        _ = _ := by ring
    · calc _ ≤ M * ejW 0 N 1 2 τ := hE.b2 τ hτ'
        _ ≤ M * (4 * K * (1 + |τ|) ^ (-(2 : ℝ))) := by gcongr; exact hw 2 (by norm_num)
        _ = _ := by ring

/-! ### The factor `H_CE(1-iτ) = π²/(4cosh²(πτ/2))` -/

/-- `τ ↦ π²/(4cosh²(πτ/2))`. -/
noncomputable def sechF0 (τ : ℝ) : ℝ := π ^ 2 / (4 * Real.cosh (π * τ / 2) ^ 2)

/-- First derivative of `sechF0`: `-(π³/4) sinh/cosh³`. -/
noncomputable def sechF1 (τ : ℝ) : ℝ := -(π ^ 3 / 4) * Real.sinh (π * τ / 2) / Real.cosh (π * τ / 2) ^ 3

/-- Second derivative of `sechF0`: `-(π⁴/8) (cosh² - 3 sinh²)/cosh⁴`. -/
noncomputable def sechF2 (τ : ℝ) : ℝ :=
  -(π ^ 4 / 8) * (Real.cosh (π * τ / 2) ^ 2 - 3 * Real.sinh (π * τ / 2) ^ 2) / Real.cosh (π * τ / 2) ^ 4

lemma hasDerivAt_pi_half (τ : ℝ) : HasDerivAt (fun τ : ℝ => π * τ / 2) (π / 2) τ := by
  simpa using ((hasDerivAt_id τ).const_mul π).div_const 2

lemma sechF0_hasDerivAt (τ : ℝ) : HasDerivAt sechF0 (sechF1 τ) τ := by
  have hc := (hasDerivAt_pi_half τ).cosh
  have hC : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
  have := (hasDerivAt_const τ (π ^ 2)).div ((hc.pow 2).const_mul 4)
    (by show 4 * Real.cosh (π * τ / 2) ^ 2 ≠ 0; positivity)
  refine HasDerivAt.congr_deriv (f := sechF0) this ?_
  unfold sechF1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma sechF1_hasDerivAt (τ : ℝ) : HasDerivAt sechF1 (sechF2 τ) τ := by
  have hc := (hasDerivAt_pi_half τ).cosh
  have hs := (hasDerivAt_pi_half τ).sinh
  have hC : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
  have := (hs.const_mul (-(π ^ 3 / 4))).div (hc.pow 3)
    (by show Real.cosh (π * τ / 2) ^ 3 ≠ 0; positivity)
  refine HasDerivAt.congr_deriv (f := sechF1) this ?_
  unfold sechF2
  simp only [Pi.pow_apply]
  have h2 : Real.cosh (π * τ / 2) ^ 2 = Real.sinh (π * τ / 2) ^ 2 + 1 := Real.cosh_sq _
  field_simp
  ring

lemma sechF0_contDiff : ContDiff ℝ 2 sechF0 := by
  unfold sechF0
  have h : ContDiff ℝ 2 fun τ : ℝ => Real.cosh (π * τ / 2) :=
    Real.contDiff_cosh.comp (by fun_prop)
  exact contDiff_const.div (contDiff_const.mul (h.pow 2)) (fun x => by positivity)

/-- `e^{π|τ|} ≤ 4 cosh²(πτ/2)`. -/
lemma exp_le_four_cosh_sq (τ : ℝ) : Real.exp (π * |τ|) ≤ 4 * Real.cosh (π * τ / 2) ^ 2 := by
  have h1 : Real.cosh (π * τ / 2) = Real.cosh (π * |τ| / 2) := by
    rw [show π * |τ| / 2 = |π * τ / 2| by rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; norm_num,
      Real.cosh_abs]
  rw [h1, Real.cosh_eq]
  have hx : Real.exp (π * |τ|) = Real.exp (π * |τ| / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hp : 0 < Real.exp (-(π * |τ| / 2)) := Real.exp_pos _
  rw [hx]
  nlinarith [Real.exp_pos (π * |τ| / 2)]

lemma inv_cosh_sq_le (τ : ℝ) : 1 / Real.cosh (π * τ / 2) ^ 2 ≤ 4 * Real.exp (-(π * |τ|)) := by
  have hC : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
  have h := exp_le_four_cosh_sq τ
  have he : Real.exp (-(π * |τ|)) * Real.exp (π * |τ|) = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_iff₀ (by positivity)]
  have : 0 < Real.exp (-(π * |τ|)) := Real.exp_pos _
  nlinarith

/-- `τ ↦ H_CE(1-iτ)` has the envelope `EJ · 0 0 1`, and is `C²` on `ℝ`. -/
lemma sech_EJ : ∃ M : ℝ, EJ (fun τ : ℝ => ((sechF0 τ : ℝ) : ℂ)) 0 0 1 M := by
  have hd1 : deriv sechF0 = sechF1 := funext fun τ => (sechF0_hasDerivAt τ).deriv
  have hd2 : deriv (deriv sechF0) = sechF2 := by
    rw [hd1]; exact funext fun τ => (sechF1_hasDerivAt τ).deriv
  have hP : ∀ τ : ℝ, 4 * π ^ 4 * Real.exp (-(π * |τ|)) ≤ (4 * π ^ 4) * ((1 + |τ|) ^ 0 * Real.exp (-(π * 1 * |τ|))) := by
    intro τ; simp
  have hπ : 3 < π := Real.pi_gt_three
  have hπ1 : π ^ 2 ≤ π ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hπ2 : π ^ 3 ≤ π ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ τ : ℝ, π ^ 4 / Real.cosh (π * τ / 2) ^ 2 ≤ 4 * π ^ 4 * Real.exp (-(π * |τ|)) := by
    intro τ
    have := inv_cosh_sq_le τ
    have h4 : 0 < π ^ 4 := by positivity
    calc π ^ 4 / Real.cosh (π * τ / 2) ^ 2 = π ^ 4 * (1 / Real.cosh (π * τ / 2) ^ 2) := by ring
      _ ≤ π ^ 4 * (4 * Real.exp (-(π * |τ|))) := by gcongr
      _ = _ := by ring
  have env : Env2 (fun τ : ℝ => ((sechF0 τ : ℝ) : ℂ)) (fun τ => 4 * π ^ 4 * Real.exp (-(π * |τ|))) := by
    refine Env2.ofReal sechF0_contDiff _ (fun τ => ?_) (fun τ => ?_) (fun τ => ?_)
    · have hC : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
      unfold sechF0
      rw [abs_of_pos (by positivity)]
      refine le_trans ?_ (key τ)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hC 2]
    · rw [hd1]
      have hC : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
      have hS : Real.sinh (π * τ / 2) ^ 2 ≤ Real.cosh (π * τ / 2) ^ 2 := by
        rw [Real.cosh_sq]; linarith
      have hSa : |Real.sinh (π * τ / 2)| ≤ Real.cosh (π * τ / 2) := by
        rw [abs_le]; constructor <;> nlinarith
      refine le_trans ?_ (key τ)
      unfold sechF1
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π ^ 3 / 4), abs_of_pos (pow_pos hC 3),
        div_le_div_iff₀ (pow_pos hC 3) (pow_pos hC 2)]
      have hpos : 0 ≤ π ^ 3 / 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hSa hpos, pow_pos hC 2, pow_pos hC 3, mul_nonneg hpos (abs_nonneg (Real.sinh (π * τ / 2)))]
    · rw [hd2]
      have hC : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
      have hS : Real.sinh (π * τ / 2) ^ 2 ≤ Real.cosh (π * τ / 2) ^ 2 := by
        rw [Real.cosh_sq]; linarith
      have hS0 : 0 ≤ Real.sinh (π * τ / 2) ^ 2 := sq_nonneg _
      refine le_trans ?_ (key τ)
      unfold sechF2
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π ^ 4 / 8), abs_of_pos (pow_pos hC 4),
        div_le_div_iff₀ (pow_pos hC 4) (pow_pos hC 2)]
      have habs : |Real.cosh (π * τ / 2) ^ 2 - 3 * Real.sinh (π * τ / 2) ^ 2| ≤ 3 * Real.cosh (π * τ / 2) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [pow_pos hC 2]
      have hpos : 0 < π ^ 4 / 8 := by positivity
      have hC2 : 0 < Real.cosh (π * τ / 2) ^ 2 := pow_pos hC 2
      have : π ^ 4 / 8 * |Real.cosh (π * τ / 2) ^ 2 - 3 * Real.sinh (π * τ / 2) ^ 2| ≤ π ^ 4 / 8 * (3 * Real.cosh (π * τ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left habs hpos.le
      have h4 : Real.cosh (π * τ / 2) ^ 4 = Real.cosh (π * τ / 2) ^ 2 * Real.cosh (π * τ / 2) ^ 2 := by ring
      rw [h4]
      nlinarith [pow_pos hC2 1, mul_pos hC2 hC2]
  exact ⟨4 * π ^ 4, EJ.of_env2 env (by positivity) 0 hP⟩

/-! ### The cpow factors `(a + dτ)^{-1/2}` -/

lemma norm_cpow_neg (z : ℂ) (hz : z ≠ 0) (r : ℝ) (s : ℂ) (hs : s = ((r : ℝ) : ℂ)) : ‖z ^ s‖ = ‖z‖ ^ r := by
  subst hs
  rw [Complex.norm_cpow_of_ne_zero hz]
  simp

/-- `τ ↦ (a + dτ)^s` for `a > 0`, `d = ±i`, `s = r ≤ 0` real, is `C²` with bounded derivatives. -/
lemma cpow_neg_env2 {a : ℝ} (ha : 0 < a) {d : ℂ} (hd : d = Complex.I ∨ d = -Complex.I) {r : ℝ} (hr : r ≤ 0) {s : ℂ}
    (hs : s = ((r : ℝ) : ℂ)) :
    ∃ P : ℝ, 0 ≤ P ∧ Env2 (fun τ : ℝ => ((a : ℂ) + d * (τ : ℂ)) ^ s) (fun _ => P) := by
  have hre : ∀ τ : ℝ, ((a : ℂ) + d * (τ : ℂ)).re = a := by
    intro τ; rcases hd with rfl | rfl <;> simp
  have hz : ∀ τ : ℝ, ((a : ℂ) + d * (τ : ℂ)) ∈ Complex.slitPlane := fun τ => Or.inl (by rw [hre]; exact ha)
  have hne : ∀ τ : ℝ, ((a : ℂ) + d * (τ : ℂ)) ≠ 0 := fun τ h => by
    have := hre τ; rw [h] at this; simp at this; linarith
  have hnorm : ∀ τ : ℝ, a ≤ ‖(a : ℂ) + d * (τ : ℂ)‖ := fun τ => by
    have := Complex.abs_re_le_norm ((a : ℂ) + d * (τ : ℂ))
    rw [hre, abs_of_pos ha] at this; exact this
  have hpow : ∀ (τ : ℝ) (r : ℝ) (s : ℂ), s = ((r : ℝ) : ℂ) → r ≤ 0 →
      ‖((a : ℂ) + d * (τ : ℂ)) ^ s‖ ≤ a ^ r := fun τ r s hs hr => by
    rw [norm_cpow_neg _ (hne τ) r s hs]
    exact Real.rpow_le_rpow_of_nonpos ha (hnorm τ) hr
  have hd2 : ‖d‖ = 1 := by rcases hd with rfl | rfl <;> simp
  have hdd : ‖d ^ 2‖ = 1 := by rw [norm_pow, hd2]; simp
  have hs2 : s - 1 = (((r - 1 : ℝ)) : ℂ) := by rw [hs]; push_cast; ring
  have hs3 : s - 1 - 1 = (((r - 2 : ℝ)) : ℂ) := by rw [hs]; push_cast; ring
  have hns : ‖s‖ = |r| := by rw [hs, Complex.norm_real, Real.norm_eq_abs]
  have hns1 : ‖s - 1‖ = |r - 1| := by rw [hs2, Complex.norm_real, Real.norm_eq_abs]
  have q0 : 0 ≤ a ^ r := by positivity
  have q1 : 0 ≤ a ^ (r - 1) := by positivity
  have q2 : 0 ≤ a ^ (r - 2) := by positivity
  refine ⟨a ^ r + |r| * a ^ (r - 1) + |r| * |r - 1| * a ^ (r - 2), by positivity, ?_, fun τ => ?_⟩
  · exact contDiffOn_univ.mp (cpow_line_contDiffOn (a : ℂ) d s (S := univ) (fun τ _ => hz τ))
  · have hdr := cpow_line_deriv (a : ℂ) d s (S := univ) isOpen_univ (fun τ _ => hz τ) (mem_univ τ)
    have p0 := hpow τ r s hs hr
    have p1 := hpow τ (r - 1) (s - 1) hs2 (by linarith)
    have p2 := hpow τ (r - 2) (s - 1 - 1) hs3 (by linarith)
    have n1 : 0 ≤ |r| * a ^ (r - 1) := by positivity
    have n2 : 0 ≤ |r| * |r - 1| * a ^ (r - 2) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · rw [hdr.1, norm_mul, norm_mul, hd2, hns]
      have := mul_le_mul_of_nonneg_left p1 (abs_nonneg r)
      nlinarith
    · rw [hdr.2, norm_mul, norm_mul, norm_mul, hdd, hns, hns1]
      have := mul_le_mul_of_nonneg_left p2 (mul_nonneg (abs_nonneg r) (abs_nonneg (r - 1)))
      nlinarith

/-! ### Assembly -/

/-- `τ ↦ Φ(1 - iτ)` is `C²` on all of `ℝ` (the line `Re = 1` lies in the open half-plane of holomorphy). -/
lemma splitting_right_contDiff {Φ : ℂ → ℂ} (hΦ : SplittingData Φ) :
    ContDiff ℝ 2 (fun t : ℝ => Φ (1 - (t : ℂ) * Complex.I)) := by
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : ContDiffOn ℝ 2 Φ {ζ : ℂ | 0 < ζ.re} := (hΦ.hol.contDiffOn hopen).restrict_scalars ℝ
  have hg : ContDiff ℝ 2 (fun t : ℝ => (1 : ℂ) - (t : ℂ) * Complex.I) :=
    contDiff_const.sub (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact contDiffOn_univ.mp (h2.comp hg.contDiffOn (fun t _ => by simp))

lemma uctHCE_one_sub_imag (τ : ℝ) : uctHCE (1 - (τ : ℂ) * Complex.I) = ((sechF0 τ : ℝ) : ℂ) := by
  have h1 : (1 : ℂ) - (τ : ℂ) * Complex.I = 1 + ((-τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, uctHCE_one_add_imag]
  have : Real.cosh (π * -τ / 2) = Real.cosh (π * τ / 2) := by
    rw [show π * -τ / 2 = -(π * τ / 2) by ring, Real.cosh_neg]
  unfold sechF0
  rw [this]

/-- **(M3) for the regularised Fourier-side multiplier**: `whatMul c Φ D` satisfies `StripEdge0 (1/2)`. -/
theorem whatMul_stripEdge0 {c : ℝ} (hc : 0 < c) {Φ D : ℂ → ℂ} (hΦ : SplittingData Φ) (hD : CompData D) :
    StripEdge0 (1 / 2 : ℝ) (whatMul c Φ D) := by
  set Cc : ℂ := ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) with hCc
  obtain ⟨MΦ, hΦE⟩ := splitting_right_EJ hΦ
  obtain ⟨P, hP0, hE⟩ := hD.env
  have hDe : EJ (fun τ : ℝ => D ((τ : ℂ) * Complex.I)) 0 0 0 P := EJ.of_env2 hE hP0 0 (fun τ => by simp)
  obtain ⟨MH, hHE⟩ := sech_EJ
  obtain ⟨aE, haE, hEE⟩ := env2_outerE
  have hEE' : Env2 (fun τ : ℝ => Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) (fun τ => aE * (1 + |τ|) ^ 6) := by
    have : (fun τ : ℝ => Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) =
        fun τ : ℝ => Complex.exp (-outerHbar (Complex.I * (τ : ℂ))) := funext fun τ => by rw [mul_comm]
    rw [this]; exact hEE
  have hEe : EJ (fun τ : ℝ => Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) 0 6 0 aE :=
    EJ.of_env2 hEE' haE 6 (fun τ => by simp)
  obtain ⟨P1, hP1, hA⟩ := cpow_neg_env2 (a := 1) one_pos (d := -Complex.I) (Or.inr rfl) (r := -(1 / 2)) (by norm_num)
    (s := -(1 / 2 : ℂ)) (by push_cast; ring)
  obtain ⟨P2, hP2, hB⟩ := cpow_neg_env2 (a := 1 / c) (by positivity) (d := Complex.I) (Or.inl rfl) (r := -(1 / 2)) (by norm_num)
    (s := -(1 / 2 : ℂ)) (by push_cast; ring)
  have hAe := EJ.of_env2 hA hP1 0 (b := 0) (fun τ => by simp)
  have hBe := EJ.of_env2 hB hP2 0 (b := 0) (fun τ => by simp)
  have hg : stripEdge0 (whatMul c Φ D) = fun τ : ℝ => Cc * (((((Φ (1 - (τ : ℂ) * Complex.I) * D ((τ : ℂ) * Complex.I)) *
      ((sechF0 τ : ℝ) : ℂ)) * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) *
      (((1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) *
      (((1 / c : ℝ) : ℂ) + Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
    funext τ
    unfold stripEdge0 whatMul
    rw [uctHCE_one_sub_imag]
    have e1 : ((1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ) = 1 - (τ : ℂ) * Complex.I := by push_cast; ring
    have e2 : ((1 / c : ℝ) : ℂ) + Complex.I * (τ : ℂ) = ((1 / c : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by ring
    rw [e1, e2]
    ring
  have hprod := ((((((hΦE.mul hDe).mul hHE).mul hEe).mul hAe).mul hBe).const_mul Cc)
  have hEJ := hprod.cast (a' := 0) (b' := 1) (by norm_num) (by norm_num)
  have hcd : ContDiff ℝ 2 (stripEdge0 (whatMul c Φ D)) := by
    rw [hg]
    exact contDiff_const.mul (((((((splitting_right_contDiff hΦ).mul hE.1).mul
      (Complex.ofRealCLM.contDiff.comp sechF0_contDiff)).mul hEE'.1).mul hA.1).mul hB.1))
  exact edge0_of_contDiff_EJ hcd (hg ▸ hEJ)

/-- **The CE warp multiplier is admissible** (`fct:Wce-warp`, `uct:admiss` with `α = 1/2`; no reflection clause, `W(1-ζ) ≠ ±W(ζ)` at `.ce`).
From `SplittingData Φ̂`, `CompData D`, the quadratic vanishing `D = 1 + O(|1-ζ|²)` (`fctDcomp_quadK`), and the left-edge far bound `WarpLeftFarK .ce`
(`fctWarp_far_of_restK`); the right edge `Re ζ = 1` is the left edge of `whatMul` (`W(1-iτ) = -whatMul(iτ)`, `whatMul_stripEdge0`). -/
theorem ctWwarpK_ce_admissible {c : ℝ} (hc : 1 ≤ c) {PhiHat D : ℝ → ℝ → ℂ → ℂ} (hΦ : SplittingData (PhiHat (-1) c))
    (hD : CompData (D (-1) c)) (hDq : ∃ M : ℝ, ∀ ζ ∈ closedStrip, ‖D (-1) c ζ - 1‖ ≤ M * ‖1 - ζ‖ ^ 2)
    (hfar : WarpLeftFarK .ce (-1) (PhiHat (-1) c) (D (-1) c)) :
    StripAdmissFullData (1 / 2 : ℝ) (ctWwarpK .ce PhiHat D (-1) c) := by
  have hc0 : 0 < c := by linarith
  refine
    { toStripM1 := ctWwarpK_ce_stripM1 hc0 hΦ hD
      holder1 := ctWwarpK_ce_holder1 hc0 hΦ hD hDq
      edge0 := ctWwarpK_ce_edge0 hc hΦ hD hfar
      holder0 := ctWwarpK_ce_holder0 hc0 hΦ hD
      edge1 := ?_ }
  unfold StripEdge1
  refine ((whatMul_stripEdge0 hc0 hΦ hD).smul (-1)).congr fun ζ h0 h1 => ?_
  have hcl : (1 - ζ) ∈ closedStrip := ⟨by simp [h1], by simp [h0]⟩
  rw [ctWwarpK_ce_eq_neg_whatMul hc0 hD hcl, sub_sub_cancel]
  ring

/-- info: 'FormalResearch.SignUncertainty.whatMul_stripEdge0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.whatMul_stripEdge0

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce_admissible

end FormalResearch.SignUncertainty
