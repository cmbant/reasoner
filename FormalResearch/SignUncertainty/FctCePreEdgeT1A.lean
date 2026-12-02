/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeHhatPos
public import FormalResearch.SignUncertainty.FctCompDPart1
public import FormalResearch.SignUncertainty.FctSplittingLogLog
public import FormalResearch.SignUncertainty.FctSplittingCauchyLogLog
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Pre-edge bounds for `T₁` in Range (a) (`σ ∈ (0, 5/8]`) and splitting remainder `T_{1,sp}` (`fct:ce-preedge`)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of Proposition FCT.9 (`fct:ce-preedge`),
Step 1 (`T₁`, items (a) and splitting remainder `T_{1,sp}` of item (b)) and Step 2 (`T_{1,sp}` at the origin).

Main results:
* `ceT1`: the warped-seed Fourier-side multiplier `T₁(ζ) = -ctWwarpK .ce Φ̂ D (-1) c (1 - ζ)`.
* `fctDcompK_ce_near_one_and_deriv`: `‖D(ζ) - 1‖ ≤ 1/10` on `S̄` and `‖g_D'(ζ)‖ ≤ C(K₄) c^{-1/4}` on `strip`.
* `fctPhiHat_ce_right_sub_one`: `‖Φ̂(w) - 1‖ ≤ C(K₄) c⁻¹ log log(4 + |Im w|)` uniformly for all
  `w ∈ closedStrip` with `5/16 ≤ w.re` (no contour shift needed: combines `fctCauchy_loglog_lineK`
  at `σ = 3/8, 7/16` with `FctDescentStmtK .ce` on `[5/16, 13/32]`).
* `cePreEdge_T1_rangeA`: strictly absolute `(c₁ₐ, C₁ₐ, M₁ₐ, Λ₁ₐ)` for `T₁` on `σ ∈ (0, 5/8]` (`c^{-1/3} ≤ σ`),
  using Cauchy's estimate on radius `σ/4` (for `σ ≤ 3/8`) or `1/16` (for `3/8 < σ ≤ 5/8`) so `Re w ≥ 5/16`
  throughout without shifting the splitting contour.
* `cePreEdge_T1_split_decomp` & `cePreEdge_T1sp_bound`: exact decomposition `T₁ = ceT1Main + ceT1Sp` on
  `0 < Re(1 - ζ) < 7/16` and uniform bound `‖ceT1Sp(ζ)‖ ≤ C_sp(K₄) c^{-11/6} ‖1 - ζ‖^{1/2} exp(-(π/2) |Im ζ|)`
  on `0 ≤ Re(1 - ζ) ≤ 13/32` (`ζ ≠ 1`).

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Definitions -/

/-- The warped-seed Fourier-side term `T₁(ζ) = W̃_ĥ^{warp}(ζ) = -W̃_{-h}^{warp}(1 - ζ)`. -/
noncomputable def ceT1 {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) (ζ : ℂ) : ℂ :=
  -ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)

/-- Leading `Ψ_c^{CE}` part of `T₁(ζ)` in Range (b): `(|C_Ai| c^{1/6} / N_c) q_λ(ζ) Ψ_c^{CE}(1 - ζ)`. -/
noncomputable def ceT1Main {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) (ζ : ℂ) : ℂ :=
  ((|uctCAi| * c ^ (1 / 6 : ℝ) : ℝ) : ℂ) /
    fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) *
    qLamC c ζ *
    fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - ζ)

/-- Splitting remainder `T_{1,sp}(ζ)` of `T₁(ζ)` in Range (b) (`Re(1 - ζ) < 7/16`):
`|C_Ai| c^{-5/6} D(1 - ζ) (H_CE/G_-)(1 - ζ) q_λ(ζ) (-F_-(1 - ζ)/N_c + β_c q₁(1 - ζ))`. -/
noncomputable def ceT1Sp {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) (ζ : ℂ) : ℂ :=
  ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
    fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (1 - ζ) *
    ctHGk .ce (-1) (1 - ζ) *
    qLamC c ζ *
    (-(fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) (1 - ζ) /
        fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)) +
      fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 (1 - ζ))

/-! ### 2. `D(ζ)` closeness to `1` and derivative bound (`fct:comp-D` (1)) -/

/-- Elementary complex exponential bound `‖exp z - 1‖ ≤ 2 ‖z‖` for `‖z‖ ≤ 1`. -/
private lemma norm_cexp_sub_one_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ :=
  (Complex.norm_exp_sub_one_le hz).trans (by linarith [norm_nonneg z])

/-- **Compensator closeness to `1` and global derivative bound** (`fct:comp-D` (1)):
for `c ≥ c₀(K₄, h)`:
- `‖D(ζ) - 1‖ ≤ 1/10` and `‖D(ζ)‖ ≤ 11/10` on `closedStrip`,
- `‖g_D'(ζ)‖ ≤ C_gD c^{-1/4}` and `‖D'(ζ)‖ ≤ 2 C_gD c^{-1/4}` on `strip`,
- for real `x ∈ [0, 1]`, `D(x)` is real and lies in `[9/10, 11/10]`. -/
theorem fctDcompK_ce_near_one_and_deriv {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_gD c₀ : ℝ, 0 ≤ C_gD ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      let D := fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c
      let v := vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ)))
      (∀ ζ ∈ closedStrip, ‖D ζ - 1‖ ≤ 1 / 10 ∧ ‖D ζ‖ ≤ 11 / 10) ∧
      (∀ ζ ∈ strip, ‖deriv (stripCompG v) ζ‖ ≤ C_gD * c ^ (-(1 / 4 : ℝ)) ∧
        ‖deriv D ζ‖ ≤ 2 * C_gD * c ^ (-(1 / 4 : ℝ))) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → (D (x : ℂ)).im = 0 ∧ 9 / 10 ≤ (D (x : ℂ)).re ∧ (D (x : ℂ)).re ≤ 11 / 10) := by
  obtain ⟨τ₀, hτ₀, _, C_v0b, C_v0m, C_va, C_v1b, C_v1m, C_th0b, C_th0m, C_tha, C_th1b, C_th1m,
    C_L1_0b, C_L1_0m, C_L1_a, C_L1_1b, C_L1_1m, C_tail, _, hCv, hCth, hCL1, hCt, hpart1⟩ :=
    fct_comp_D_part1 StripKernelChoice.ce
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  have hα_ex : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, kindEps .ce ε → c₀ ≤ c →
      |fctWarpAlphaK .ce h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨cDc, hDc⟩ := fctDcomp_compDataK .ce hK4 hα_ex
  set M_r : ℕ → ℝ := fun r =>
    (C_v0b r + K4 * C_v0m r + C_v1b r + K4 * C_v1m r + C_va r) +
      max (C_th0b r + K4 * C_th0m r + C_th1b r + K4 * C_th1m r + C_tha r)
        (C_tail r * ((C_L1_0b + K4 * C_L1_0m) + (C_L1_1b + K4 * C_L1_1m) + C_L1_a) *
          (12 : ℝ) ^ (-(1 + (r : ℤ))))
  have hMr0 : ∀ r, 0 ≤ M_r r := fun r => by
    have ⟨a1, a2, a3, a4, a5⟩ := hCv r
    have ⟨b1, b2, b3, b4, b5⟩ := hCth r
    have h1 : 0 ≤ C_v0b r + K4 * C_v0m r + C_v1b r + K4 * C_v1m r + C_va r := by positivity
    have h2 : 0 ≤ C_th0b r + K4 * C_th0m r + C_th1b r + K4 * C_th1m r + C_tha r := by positivity
    exact add_nonneg h1 (h2.trans (le_max_left _ _))
  obtain ⟨c_τ, _, hcτ⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := τ₀) (by norm_num) hτ₀
  obtain ⟨c_α, _, hcα⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 1 / (|Cz| + 1)) (by norm_num) (by positivity)
  obtain ⟨c_0, _, hc0_sm⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (20 * (M_r 0 + 1))) (by norm_num)
    (by have := hMr0 0; positivity)
  refine ⟨M_r 1, max (max (max cz cDc) (max c_τ c_α)) (max c_0 64), hMr0 1,
    le_max_of_le_right (le_max_right _ _), fun {c} hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcz', hcDc'⟩, ⟨hcτ', hcα'⟩⟩, ⟨hc0', hc64⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc64]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁_def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁4 : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hc0.ne']
  have hα_le : |fctWarpAlphaK .ce h (-1) c| ≤ τ₁ ^ 2 := by
    have hα1 := (hCz (-1) c rfl hcz').2
    have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * τ₁ ^ 2 := by
      rw [hτ₁_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
    have hsmall : Cz * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      calc Cz * c ^ (-(1 / 6 : ℝ)) ≤ |Cz| * c ^ (-(1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cz) (Real.rpow_nonneg hc0.le _)
        _ ≤ |Cz| * (1 / (|Cz| + 1)) := mul_le_mul_of_nonneg_left (hcα c hcα') (abs_nonneg _)
        _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
    rw [hsplit, ← mul_assoc] at hα1
    exact hα1.trans (by nlinarith [sq_nonneg τ₁])
  have hp := hpart1 hK4 hc0 hτ₁0 (hcτ c hcτ') hτ₁4 hα_le
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) := hp.1.2.2.2.2.2
  have hv_cs : HasCompactSupport (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) :=
    hp.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hglob := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hDcomp := hDc (-1) c rfl hcDc'
  have hg0 : ∀ ζ ∈ closedStrip, ‖stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ‖ ≤ 1 / 20 := by
    intro ζ hζ
    have h1 := hglob 0 ζ hζ
    simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.cast_zero, sub_zero, zpow_ofNat] at h1
    have hτ2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
      rw [hτ₁_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
    rw [hτ2] at h1
    calc ‖stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ‖
        ≤ M_r 0 * c ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ M_r 0 * (1 / (20 * (M_r 0 + 1))) := mul_le_mul_of_nonneg_left (hc0_sm c hc0') (hMr0 0)
      _ ≤ 1 / 20 := by
          rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by have := hMr0 0; positivity) (by norm_num)]
          linarith [hMr0 0]
  have hD_near : ∀ ζ ∈ closedStrip,
      ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ - 1‖ ≤ 1 / 10 ∧
      ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ‖ ≤ 11 / 10 := by
    intro ζ hζ
    have h1 := hg0 ζ hζ
    have h2 : ‖Complex.exp (stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ) - 1‖ ≤ 1 / 10 :=
      (norm_cexp_sub_one_le_two (by linarith)).trans (by linarith)
    change ‖Complex.exp (stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ) - 1‖ ≤ 1 / 10 ∧
      ‖Complex.exp (stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ)‖ ≤ 11 / 10
    refine ⟨h2, ?_⟩
    have h3 : ‖Complex.exp (stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ)‖ ≤
        ‖Complex.exp (stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ) - 1‖ + 1 := by
      simpa using norm_add_le (Complex.exp (stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) ζ) - 1) 1
    linarith
  refine ⟨hD_near, ?_, ?_⟩
  · intro ζ hζ
    have hcl : ζ ∈ closedStrip := ⟨hζ.1.le, hζ.2.le⟩
    have h1 := hglob 1 ζ hcl
    simp only [pow_one, iteratedDeriv_one, Nat.cast_one, show (2 : ℤ) - 1 = 1 by decide, zpow_one] at h1
    have hgd_eq : deriv (stripCompG (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁)) ζ =
        (-Complex.I) * stripCompGExt (deriv (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁)) ζ := by
      rw [deriv_stripCompG hv_cd hv_cs hζ, stripCompGExt_eq_of_mem_strip hζ]
    have hgd : ‖deriv (stripCompG (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁)) ζ‖ ≤ M_r 1 * c ^ (-(1 / 4 : ℝ)) := by
      rw [hgd_eq]; exact h1
    refine ⟨hgd, ?_⟩
    have hopen : IsOpen strip := isOpen_lt continuous_const Complex.continuous_re |>.inter
      (isOpen_lt Complex.continuous_re continuous_const)
    have hD_eq : fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c =ᶠ[𝓝 ζ]
        fun w => Complex.exp (stripCompG (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) w) := by
      filter_upwards [hopen.mem_nhds hζ] with w hw
      change Complex.exp (stripCompGExt (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁) w) = _
      rw [stripCompGExt_eq_of_mem_strip hw]
    have hdiff_g : DifferentiableAt ℂ (stripCompG (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁)) ζ :=
      (differentiableOn_stripCompG hv_cd.continuous hv_cs).differentiableAt (hopen.mem_nhds hζ)
    have hderiv_D : deriv (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c) ζ =
        fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ *
          deriv (stripCompG (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁)) ζ := by
      rw [hD_eq.deriv_eq, (hdiff_g.hasDerivAt.cexp).deriv, hD_eq.self_of_nhds]
    rw [hderiv_D, norm_mul]
    calc ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ‖ *
          ‖deriv (stripCompG (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁)) ζ‖
        ≤ (11 / 10) * (M_r 1 * c ^ (-(1 / 4 : ℝ))) := mul_le_mul (hD_near ζ hcl).2 hgd (norm_nonneg _) (by norm_num)
      _ ≤ 2 * M_r 1 * c ^ (-(1 / 4 : ℝ)) := by nlinarith [hMr0 1, Real.rpow_nonneg hc0.le (-(1 / 4 : ℝ))]
  · intro x hx0 hx1
    have hcl : (x : ℂ) ∈ closedStrip := ⟨by simpa using hx0, by simpa using hx1⟩
    have hconj := hDcomp.conj (x : ℂ) hcl
    rw [Complex.conj_ofReal] at hconj
    have him : (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (x : ℂ)).im = 0 :=
      Complex.conj_eq_iff_im.mp hconj.symm
    have hre : |(fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (x : ℂ)).re - 1| ≤ 1 / 10 := by
      have := Complex.abs_re_le_norm (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (x : ℂ) - 1)
      simpa using this.trans (hD_near (x : ℂ) hcl).1
    exact ⟨him, by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩

/-! ### 3. `Φ̂_c^{CE}(w) - 1 = O(c⁻¹ log log(4 + |Im w|))` on `5/16 ≤ Re w ≤ 1` (no contour shift) -/

/-- **Right half-strip closeness of `Φ̂_c^{CE}` to `1`**: uniformly on `w ∈ closedStrip` with `5/16 ≤ w.re`,
`‖Φ̂_c^{CE}(w) - 1‖ ≤ C_Φ c⁻¹ log log(4 + |Im w|)`. In particular `‖Φ̂_c^{CE}(w) - 1‖ ≤ 1/10` on `|Im w| ≤ 2`,
and `Φ̂_c^{CE}(s)` is real in `[9/10, 11/10]` for `s ∈ [5/16, 1]`. -/
theorem fctPhiHat_ce_right_sub_one {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_Φ c₀ : ℝ, 0 ≤ C_Φ ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      (∀ w ∈ closedStrip, 5 / 16 ≤ w.re →
        ‖fctPhiHatK .ce h (-1) c w - 1‖ ≤ C_Φ * c⁻¹ * Real.log (Real.log (4 + |w.im|))) ∧
      (∀ w ∈ closedStrip, 5 / 16 ≤ w.re → |w.im| ≤ 2 →
        ‖fctPhiHatK .ce h (-1) c w - 1‖ ≤ 1 / 10) ∧
      (∀ s : ℝ, 5 / 16 ≤ s → s ≤ 1 →
        (fctPhiHatK .ce h (-1) c (s : ℂ)).im = 0 ∧
        9 / 10 ≤ (fctPhiHatK .ce h (-1) c (s : ℂ)).re ∧
        (fctPhiHatK .ce h (-1) c (s : ℂ)).re ≤ 11 / 10) := by
  have hD := fctDescent_uncondK .ce hK4 h
  have hD_save := hD
  obtain ⟨Cdesc, c0Desc, hDesc⟩ := hD
  obtain ⟨Cz, cz, hz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨c0D, hcD⟩ := fctDcomp_compDataK .ce hK4 ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).2⟩
  obtain ⟨cΦ, hΦ_sp⟩ := fctSplitting_uncondK .ce hK4 h
  obtain ⟨Kβ, c0B, hKβ0, hNb⟩ := fct_Nc_beta_boundsK .ce hK4 hD_save
  obtain ⟨Mr, c0R, hMr0, hCr⟩ := fctCauchy_loglog_lineK .ce hK4 hD_save (σ := 3 / 8) (by norm_num) (by norm_num)
  obtain ⟨Ml, c0L, hMl0, hCl⟩ := fctCauchy_loglog_lineK .ce hK4 hD_save (σ := 7 / 16) (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hll4 : 0 < Real.log (Real.log 4) := log_log_four_pos
  have hC0 : 0 ≤ Cdesc := by
    have hnn := (norm_nonneg _).trans (hDesc (-1) (max c0Desc 1) rfl (le_max_left _ _) (3 / 8) 0 (by norm_num) (by norm_num))
    have h1 : 0 ≤ Cdesc * (max c0Desc 1)⁻¹ :=
      (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (by simpa using hlog2)))
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  set C_w : ℝ := max Mr (Cdesc / Real.log 2 / Real.log (Real.log 4) + Ml) with hCw_def
  set C_N : ℝ := Mr * Real.log (Real.log 4) with hCN_def
  set C_Φ : ℝ := 2 * C_w + 2 * C_N / Real.log (Real.log 4) + 4000 * Kβ / Real.log (Real.log 4) with hCΦ_def
  have hCΦ0 : 0 ≤ C_Φ := by rw [hCΦ_def, hCN_def, hCw_def]; positivity
  set c_sm : ℝ := 10 * C_Φ * Real.log (Real.log 6) + 1
  set c₀ : ℝ := max (max (max c0Desc c0D) (max cΦ c0B)) (max (max c0R c0L) (max c_sm 64))
  refine ⟨C_Φ, c₀, hCΦ0, le_max_of_le_right (le_max_of_le_right (le_max_right _ _)), fun {c} hc => ?_⟩
  have hcDesc' : c0Desc ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcD' : c0D ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcΦ' : cΦ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcB' : c0B ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcR' : c0R ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcL' : c0L ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcsm' : c_sm ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc64 : 64 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  have hDc := hcD (-1) c rfl hcD'
  obtain ⟨B, hB⟩ := hDc.bd
  have hDesc_c := hDesc (-1) c rfl hcDesc'
  have hCr_c := hCr (-1) c rfl hcR'
  have hCl_c := hCl (-1) c rfl hcL'
  obtain ⟨hNc_inv, hβ_c, _, _⟩ := hNb (-1) c rfl hcB'
  have hΦ_data := hΦ_sp (-1) c rfl hcΦ'
  -- Bound on `fctPhiWarpK w - 1` for `w ∈ closedStrip, 5/16 ≤ w.re`
  have hwarp_sub : ∀ w ∈ closedStrip, 5 / 16 ≤ w.re →
      ‖fctPhiWarpK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w - 1‖ ≤
        C_w * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
    intro w hw hre
    have hll_ge : Real.log (Real.log 4) ≤ Real.log (Real.log (4 + |w.im|)) := log_log_four_le
    have hll_nn : 0 ≤ Real.log (Real.log (4 + |w.im|)) := (hll4.trans_le hll_ge).le
    by_cases hright : 13 / 32 ≤ w.re
    · have hF_bd : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 →
          ‖fctFintK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) ((σ : ℂ) + y * Complex.I)‖ ≤
            max B (Cdesc / Real.log 2) := fun σ y hσ1 hσ2 => by
        have h1 := hDesc_c σ y (by linarith) hσ2
        have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
        have h2 : Cdesc * c⁻¹ / Real.log (2 + |y|) ≤ Cdesc / Real.log 2 := by
          calc Cdesc * c⁻¹ / Real.log (2 + |y|)
              ≤ Cdesc * 1 / Real.log (2 + |y|) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hci hC0)
                (Real.log_nonneg (by linarith [abs_nonneg y]))
            _ = Cdesc / Real.log (2 + |y|) := by rw [mul_one]
            _ ≤ Cdesc / Real.log 2 := div_le_div_of_nonneg_left hC0 hlog2 (Real.log_le_log (by norm_num) (by linarith [abs_nonneg y]))
        exact h1.trans (h2.trans (le_max_right _ _))
      have hDb_max : ∀ z ∈ closedStrip, ‖fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) z‖ ≤ max B (Cdesc / Real.log 2) :=
        fun z hz => (hB z hz).trans (le_max_left _ _)
      have heq := fctPhiWarp_eq_rightK .ce (K4 := K4) (ε := -1) (c := c)
        (L1 := fctWarpL1K .ce h (-1) c) (α := fctWarpAlphaK .ce h (-1) c)
        hc0 hDc.hol hDc.cont ⟨_, hDb_max⟩ hF_bd (by linarith : 3 / 8 < w.re)
      rw [heq, sub_sub_cancel_left, norm_neg]
      have hδ : 1 / 32 ≤ |w.re - 3 / 8| := by rw [abs_of_nonneg (by linarith)]; linarith
      exact (hCr_c w hw hδ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hll_nn)
    · push Not at hright
      have hlt : w.re < 7 / 16 := by linarith
      have hwarp_eq : fctPhiWarpK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w - 1 =
          fctFintK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w -
            fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) w := by
        unfold fctPhiWarpK fctFintK; simp [hlt]; ring
      rw [hwarp_eq]
      have hw_eq : ((w.re : ℂ) + (w.im : ℂ) * Complex.I) = w := by apply Complex.ext <;> simp
      have hF_w : ‖fctFintK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w‖ ≤
          (Cdesc / Real.log 2 / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
        have h1 := hDesc_c w.re w.im hre hlt.le
        rw [hw_eq] at h1
        have h2 : Cdesc * c⁻¹ / Real.log (2 + |w.im|) ≤ (Cdesc / Real.log 2) * c⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc, mul_comm c⁻¹, ← mul_assoc, ← div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC0 hlog2
            (Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im]))) (by positivity)
        have h3 : 1 ≤ Real.log (Real.log (4 + |w.im|)) / Real.log (Real.log 4) := by
          rw [one_le_div hll4]; exact hll_ge
        calc ‖_‖ ≤ (Cdesc / Real.log 2) * c⁻¹ := h1.trans h2
          _ ≤ (Cdesc / Real.log 2) * c⁻¹ * (Real.log (Real.log (4 + |w.im|)) / Real.log (Real.log 4)) :=
              le_mul_of_one_le_right (by positivity) h3
          _ = (Cdesc / Real.log 2 / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by ring
      have hδ : 1 / 32 ≤ |w.re - 7 / 16| := by rw [abs_of_nonpos (by linarith)]; linarith
      have hC_w := hCl_c w hw hδ
      calc ‖fctFintK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w -
            fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) w‖
          ≤ ‖fctFintK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w‖ +
            ‖fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) w‖ := norm_sub_le _ _
        _ ≤ (Cdesc / Real.log 2 / Real.log (Real.log 4) + Ml) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by linarith
        _ ≤ C_w * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
            gcongr; exact le_max_right _ _
  -- Bound on `N_c - 1 = -fctCauchyK (3/8) 1`
  have hNc_sub : ‖fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) - 1‖ ≤ C_N * c⁻¹ := by
    unfold fctNcCK fctPhiWarpK
    simp only [Complex.one_re, show ¬((1 : ℝ) < 7 / 16) by norm_num, ite_false, sub_sub_cancel_left, norm_neg]
    have h1 := hCr_c 1 ⟨by simp, by simp⟩ (by simp; norm_num)
    simp only [Complex.one_im, abs_zero, add_zero] at h1
    rw [hCN_def]; linarith
  -- Combine for `fctPhiHatK w - 1`
  have hmain : ∀ w ∈ closedStrip, 5 / 16 ≤ w.re →
      ‖fctPhiHatK .ce h (-1) c w - 1‖ ≤ C_Φ * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
    intro w hw hre
    have hll_ge : Real.log (Real.log 4) ≤ Real.log (Real.log (4 + |w.im|)) := log_log_four_le
    have h1_ll : (1 : ℝ) ≤ (1 / Real.log (Real.log 4)) * Real.log (Real.log (4 + |w.im|)) := by
      rw [one_div, inv_mul_eq_div, one_le_div hll4]; exact hll_ge
    set Nc := fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
    have hNc_ne : Nc ≠ 0 := by
      intro h0; rw [h0, inv_zero, norm_zero] at hNc_inv; linarith [hNb (-1) c rfl hcB' |>.2.2.2, h0.symm ▸ norm_zero]
    have hdecomp : fctPhiHatK .ce h (-1) c w - 1 =
        (fctPhiWarpK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w - 1) * Nc⁻¹ +
        (1 - Nc) * Nc⁻¹ +
        fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w := by
      unfold fctPhiHatK fctPhiHatAtK
      change fctPhiWarpK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w / Nc +
        fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w - 1 = _
      rw [div_eq_mul_inv]
      have : Nc * Nc⁻¹ = 1 := mul_inv_cancel₀ hNc_ne
      linear_combination this
    rw [hdecomp]
    have hq1 : ‖fctQ1 w‖ ≤ 4000 := (fctQ1_deriv_bounds hw.1).1
    have hCw0 : 0 ≤ C_w := by rw [hCw_def]; exact le_max_of_le_left hMr0
    have ht1 : ‖(fctPhiWarpK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w - 1) * Nc⁻¹‖ ≤
        2 * C_w * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
      rw [norm_mul]
      calc _ ≤ (C_w * c⁻¹ * Real.log (Real.log (4 + |w.im|))) * 2 :=
            mul_le_mul (hwarp_sub w hw hre) hNc_inv (norm_nonneg _)
              (mul_nonneg (mul_nonneg hCw0 (inv_nonneg.mpr hc0.le)) (hll4.le.trans log_log_four_le))
        _ = 2 * C_w * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by ring
    have ht2 : ‖(1 - Nc) * Nc⁻¹‖ ≤ (2 * C_N / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
      rw [norm_mul, norm_sub_rev]
      calc ‖Nc - 1‖ * ‖Nc⁻¹‖ ≤ (C_N * c⁻¹) * 2 := mul_le_mul hNc_sub hNc_inv (norm_nonneg _) (by rw [hCN_def]; positivity)
        _ = 2 * C_N * c⁻¹ * 1 := by ring
        _ ≤ 2 * C_N * c⁻¹ * ((1 / Real.log (Real.log 4)) * Real.log (Real.log (4 + |w.im|))) :=
            mul_le_mul_of_nonneg_left h1_ll (by rw [hCN_def]; positivity)
        _ = (2 * C_N / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by ring
    have ht3 : ‖fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w‖ ≤
        (4000 * Kβ / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
      rw [norm_mul]
      calc _ ≤ (Kβ * c⁻¹) * 4000 := mul_le_mul hβ_c hq1 (norm_nonneg _) (by positivity)
        _ = 4000 * Kβ * c⁻¹ * 1 := by ring
        _ ≤ 4000 * Kβ * c⁻¹ * ((1 / Real.log (Real.log 4)) * Real.log (Real.log (4 + |w.im|))) :=
            mul_le_mul_of_nonneg_left h1_ll (by positivity)
        _ = (4000 * Kβ / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by ring
    have htri : ‖(fctPhiWarpK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w - 1) * Nc⁻¹ +
          (1 - Nc) * Nc⁻¹ +
          fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w‖ ≤
        ‖(fctPhiWarpK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w - 1) * Nc⁻¹‖ +
          ‖(1 - Nc) * Nc⁻¹‖ +
          ‖fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [hCΦ_def]
    linarith only [htri, ht1, ht2, ht3]
  have hdisc : ∀ w ∈ closedStrip, 5 / 16 ≤ w.re → |w.im| ≤ 2 → ‖fctPhiHatK .ce h (-1) c w - 1‖ ≤ 1 / 10 := by
    intro w hw hre him
    have h1 := hmain w hw hre
    have hll6 : Real.log (Real.log (4 + |w.im|)) ≤ Real.log (Real.log 6) :=
      Real.log_le_log (Real.log_pos (by linarith [abs_nonneg w.im]))
        (Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith))
    have hll6_pos : 0 < Real.log (Real.log 6) :=
      lt_of_lt_of_le hll4 (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by norm_num)))
    calc ‖fctPhiHatK .ce h (-1) c w - 1‖
        ≤ C_Φ * c⁻¹ * Real.log (Real.log 6) := h1.trans (mul_le_mul_of_nonneg_left hll6 (by positivity))
      _ = (C_Φ * Real.log (Real.log 6)) / c := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 / 10 := by rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith [hcsm']
  refine ⟨hmain, hdisc, fun s hs0 hs1 => ?_⟩
  have hcl : (s : ℂ) ∈ closedStrip := ⟨by simpa using (by linarith : (0 : ℝ) ≤ s), by simpa using hs1⟩
  have hconj := hΦ_data.conj (s : ℂ) hcl
  rw [Complex.conj_ofReal] at hconj
  have him : (fctPhiHatK .ce h (-1) c (s : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj.symm
  have hre : |(fctPhiHatK .ce h (-1) c (s : ℂ)).re - 1| ≤ 1 / 10 := by
    have := Complex.abs_re_le_norm (fctPhiHatK .ce h (-1) c (s : ℂ) - 1)
    simpa using this.trans (hdisc (s : ℂ) hcl (by simpa using hs0) (by simp))
  exact ⟨him, by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩

/-! ### 4. Step 1 Range (a): `T₁(ζ)` for `σ ∈ (0, 5/8]` (`s = 1 - σ ∈ [3/8, 1)`) -/

/-- Auxiliary `c`-independent profile `Q_ce(w) = H_CE(w) w^{-1/2} e^{-h(w)}` on `w ∈ closedStrip, 5/16 ≤ w.re`. -/
private noncomputable def ceQProfile (w : ℂ) : ℂ :=
  uctHCE w * w ^ (-(1 / 2 : ℂ)) * Complex.exp (-outerHbar w)

/-- Strictly absolute bounds for `ceQProfile` on `5/16 ≤ w.re ≤ 1`. -/
private lemma ceQProfile_bounds :
    ∃ cQ CQ CQd : ℝ, 0 < cQ ∧ 0 < CQ ∧ 0 < CQd ∧
      (∀ s : ℝ, 5 / 16 ≤ s → s ≤ 1 →
        (ceQProfile (s : ℂ)).im = 0 ∧ cQ ≤ (ceQProfile (s : ℂ)).re ∧ (ceQProfile (s : ℂ)).re ≤ CQ) ∧
      (∀ w ∈ closedStrip, 5 / 16 ≤ w.re →
        ‖ceQProfile w‖ ≤ CQd * Real.exp (-(π / 2) * |w.im|)) := by
  obtain ⟨Ce', hCe'⟩ := norm_exp_neg_outerHbar_le
  set Ce : ℝ := max Ce' 1
  have hCe0 : 0 < Ce := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCe : ∀ ζ ∈ closedStrip, ‖Complex.exp (-outerHbar ζ)‖ ≤ Ce * (1 + ζ.im ^ 2) := fun ζ hζ =>
    (hCe' ζ hζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- `outerHbar s` is real and bounded on `[0, 1]`
  have hH_cont : ContinuousOn (fun s : ℝ => (outerHbar (s : ℂ)).re) (Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn (continuousOn_outerHbar.comp Complex.continuous_ofReal.continuousOn
      fun s hs => ⟨by simpa using hs.1, by simpa using hs.2⟩))
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  have hH_re_le : ∀ s ∈ Icc (0 : ℝ) 1, |(outerHbar (s : ℂ)).re| ≤ |Mh| := fun s hs =>
    (hMh s hs).trans (le_abs_self _)
  -- Exponential decay of `(1 + τ²) e^{-π|τ|} ≤ M_e e^{-(π/2)|τ|}`
  have hexp_abs : ∃ Me : ℝ, 0 < Me ∧ ∀ t : ℝ, 0 ≤ t → (1 + t ^ 2) * Real.exp (-(π / 2) * t) ≤ Me := by
    refine ⟨1 + 2 / (π / 2) ^ 2, by positivity, fun t ht => ?_⟩
    have h1 : 1 ≤ Real.exp ((π / 2) * t) := Real.one_le_exp (by positivity)
    have h2 := Real.pow_div_factorial_le_exp ((π / 2) * t) (by positivity) 2
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac, mul_pow, div_le_iff₀ (by norm_num)] at h2
    have h3 : t ^ 2 ≤ (2 / (π / 2) ^ 2) * Real.exp ((π / 2) * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have h4 : 1 + t ^ 2 ≤ (1 + 2 / (π / 2) ^ 2) * Real.exp ((π / 2) * t) := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(π / 2) * t)).le
    rwa [mul_assoc, ← Real.exp_add, show (π / 2) * t + -(π / 2) * t = 0 by ring, Real.exp_zero, mul_one] at h5
  obtain ⟨Me, hMe, hMe_bd⟩ := hexp_abs
  have hsin_lo : 0 < Real.sin (π * (5 / 16) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  set cQ : ℝ := (π ^ 2 / 4) * Real.exp (-|Mh|) with hcQ_def
  set CQ : ℝ := (π ^ 2 / (4 * Real.sin (π * (5 / 16) / 2) ^ 2)) * (5 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp |Mh| with hCQ_def
  -- On `5/16 ≤ w.re ≤ 1`: `|sin(π w / 2)|² = sin²(π w.re / 2) + sinh²(π w.im / 2)`.
  -- For `|w.im| ≤ 1`: `|sin|² ≥ sin²(5π/32)`. For `|w.im| ≥ 1`: `|sin|² ≥ sinh²(π|w.im|/2) ≥ (1/16) e^{π|w.im|}`.
  set s0 : ℝ := Real.sin (π * (5 / 16) / 2) with hs0_def
  set CH : ℝ := max (π ^ 2 / (4 * s0 ^ 2) * Real.exp π) (4 * π ^ 2) with hCH_def
  set CQd : ℝ := CH * (5 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) * Ce * Me with hCQd_def
  refine ⟨cQ, CQ, CQd, by rw [hcQ_def]; positivity, by rw [hCQ_def]; positivity,
    by rw [hCQd_def, hCH_def]; positivity, ?_, ?_⟩
  · intro s hs0 hs1
    have hs_pos : 0 < s := by linarith
    have hcl : (s : ℂ) ∈ closedStrip := ⟨by simpa using hs_pos.le, by simpa using hs1⟩
    have hH_im : (outerHbar (s : ℂ)).im = 0 := by
      have hc := outerHbar_conj hcl; rw [Complex.conj_ofReal] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    have hH_eq : outerHbar (s : ℂ) = ((outerHbar (s : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hH_im])
    have hQ_real : ceQProfile (s : ℂ) =
        (((π ^ 2 / (4 * Real.sin (π * s / 2) ^ 2)) * s ^ (-(1 / 2 : ℝ)) * Real.exp (-(outerHbar (s : ℂ)).re) : ℝ) : ℂ) := by
      unfold ceQProfile uctHCE
      rw [hH_eq, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        show ((s : ℂ) ^ (-(1 / 2 : ℂ))) = ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
          rw [Complex.ofReal_cpow hs_pos.le]; push_cast; rfl]
      push_cast; rfl
    rw [hQ_real, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_⟩
    · have hsin1 : Real.sin (π * s / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hsin_pos : 0 < Real.sin (π * s / 2) ^ 2 :=
        sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
      have h1 : π ^ 2 / 4 ≤ π ^ 2 / (4 * Real.sin (π * s / 2) ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_pos]
      have h2 : (1 : ℝ) ≤ s ^ (-(1 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs_pos hs1 (by norm_num)
      have h3 : Real.exp (-|Mh|) ≤ Real.exp (-(outerHbar (s : ℂ)).re) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hH_re_le s ⟨hs_pos.le, hs1⟩)).2])
      rw [hcQ_def]
      calc π ^ 2 / 4 * Real.exp (-|Mh|) = π ^ 2 / 4 * 1 * Real.exp (-|Mh|) := by ring
        _ ≤ (π ^ 2 / (4 * Real.sin (π * s / 2) ^ 2)) * s ^ (-(1 / 2 : ℝ)) * Real.exp (-(outerHbar (s : ℂ)).re) := by gcongr
    · have hsin_ge : s0 ≤ Real.sin (π * s / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hsin_sq : s0 ^ 2 ≤ Real.sin (π * s / 2) ^ 2 := by nlinarith [hsin_lo]
      have h1 : π ^ 2 / (4 * Real.sin (π * s / 2) ^ 2) ≤ π ^ 2 / (4 * s0 ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h2 : s ^ (-(1 / 2 : ℝ)) ≤ (5 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hs0 (by norm_num)
      have h3 : Real.exp (-(outerHbar (s : ℂ)).re) ≤ Real.exp |Mh| :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hH_re_le s ⟨hs_pos.le, hs1⟩)).1])
      rw [hCQ_def]; gcongr
  · intro w hw hre
    have hw0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
    -- Bound `‖uctHCE w‖ ≤ CH * exp(-π * |w.im|)`
    have hHCE : ‖uctHCE w‖ ≤ CH * Real.exp (-(π * |w.im|)) := by
      unfold uctHCE
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        show ‖(4 : ℂ)‖ = 4 by simp]
      have hsin_sq : ‖Complex.sin ((π : ℂ) * w / 2)‖ ^ 2 =
          Real.sin (π * w.re / 2) ^ 2 + Real.sinh (π * w.im / 2) ^ 2 := by
        have hz : (π : ℂ) * w / 2 = ((π * w.re / 2 : ℝ) : ℂ) + ((π * w.im / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
        rw [hz, Complex.sin_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
          Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
          Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
        have hch := Real.cosh_sq_sub_sinh_sq (π * w.im / 2)
        have hsc := Real.sin_sq_add_cos_sq (π * w.re / 2)
        linear_combination (Real.sin (π * w.re / 2) ^ 2) * hch + (Real.sinh (π * w.im / 2) ^ 2) * hsc
      rw [hsin_sq]
      rcases le_or_gt |w.im| 1 with him1 | him1
      · have hsin_ge : s0 ≤ Real.sin (π * w.re / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hw.2]) (by nlinarith [Real.pi_pos])
        have hden : 4 * s0 ^ 2 ≤ 4 * (Real.sin (π * w.re / 2) ^ 2 + Real.sinh (π * w.im / 2) ^ 2) := by
          nlinarith [sq_nonneg (Real.sinh (π * w.im / 2)), hsin_lo]
        have hexp1 : 1 ≤ Real.exp π * Real.exp (-(π * |w.im|)) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
        calc π ^ 2 / (4 * (Real.sin (π * w.re / 2) ^ 2 + Real.sinh (π * w.im / 2) ^ 2))
            ≤ π ^ 2 / (4 * s0 ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ ≤ (π ^ 2 / (4 * s0 ^ 2)) * (Real.exp π * Real.exp (-(π * |w.im|))) := le_mul_of_one_le_right (by positivity) hexp1
          _ = (π ^ 2 / (4 * s0 ^ 2) * Real.exp π) * Real.exp (-(π * |w.im|)) := by ring
          _ ≤ CH * Real.exp (-(π * |w.im|)) := by gcongr; exact le_max_left _ _
      · have hsinh : (1 / 4 : ℝ) * Real.exp (π * |w.im| / 2) ≤ |Real.sinh (π * w.im / 2)| := by
          have habs : |Real.sinh (π * w.im / 2)| = Real.sinh (π * |w.im| / 2) := by
            rcases le_or_gt 0 w.im with h | h
            · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
            · rw [abs_of_neg h, show π * -w.im / 2 = -(π * w.im / 2) by ring, Real.sinh_neg,
                abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith [Real.pi_pos]))]
          rw [habs, Real.sinh_eq]
          have hx : 1 ≤ π * |w.im| / 2 := by nlinarith [Real.pi_gt_three]
          have hexp2 : Real.exp (-(π * |w.im| / 2)) ≤ (1 / 2) * Real.exp (π * |w.im| / 2) := by
            rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
            have h1 : 2 ≤ Real.exp (π * |w.im| / 2) := by linarith [Real.add_one_le_exp (π * |w.im| / 2)]
            nlinarith [Real.exp_pos (π * |w.im| / 2)]
          linarith
        have hsinh_sq : (1 / 16 : ℝ) * Real.exp (π * |w.im|) ≤ Real.sinh (π * w.im / 2) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hsinh 2
          rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h1
          have h16 : ((1 / 4 : ℝ) ^ 2) = 1 / 16 := by norm_num
          have h2pi : ((2 : ℕ) : ℝ) * (π * |w.im| / 2) = π * |w.im| := by push_cast; ring
          rwa [h16, h2pi] at h1
        have hden : (1 / 4 : ℝ) * Real.exp (π * |w.im|) ≤
            4 * (Real.sin (π * w.re / 2) ^ 2 + Real.sinh (π * w.im / 2) ^ 2) := by
          nlinarith [sq_nonneg (Real.sin (π * w.re / 2))]
        calc π ^ 2 / (4 * (Real.sin (π * w.re / 2) ^ 2 + Real.sinh (π * w.im / 2) ^ 2))
            ≤ π ^ 2 / ((1 / 4 : ℝ) * Real.exp (π * |w.im|)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 4 * π ^ 2 * Real.exp (-(π * |w.im|)) := by rw [Real.exp_neg]; field_simp
          _ ≤ CH * Real.exp (-(π * |w.im|)) := by gcongr; exact le_max_right _ _
    have hpow : ‖w ^ (-(1 / 2 : ℂ))‖ ≤ (5 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [norm_cpow_neg w hw0 (-(1 / 2)) (-(1 / 2 : ℂ)) (by push_cast; ring)]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))) (by norm_num)
    have hH : ‖Complex.exp (-outerHbar w)‖ ≤ Ce * (1 + w.im ^ 2) := hCe w hw
    have hexp_split : Real.exp (-(π * |w.im|)) = Real.exp (-(π / 2) * |w.im|) * Real.exp (-(π / 2) * |w.im|) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold ceQProfile
    rw [norm_mul, norm_mul]
    calc ‖uctHCE w‖ * ‖w ^ (-(1 / 2 : ℂ))‖ * ‖Complex.exp (-outerHbar w)‖
        ≤ (CH * Real.exp (-(π * |w.im|))) * (5 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) * (Ce * (1 + |w.im| ^ 2)) := by
          rw [sq_abs]; exact mul_le_mul (mul_le_mul hHCE hpow (norm_nonneg _) (by rw [hCH_def]; positivity)) hH (norm_nonneg _) (by rw [hCH_def]; positivity)
      _ = CH * (5 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) * Ce * ((1 + |w.im| ^ 2) * Real.exp (-(π / 2) * |w.im|)) *
            Real.exp (-(π / 2) * |w.im|) := by rw [hexp_split]; ring
      _ ≤ CH * (5 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) * Ce * Me * Real.exp (-(π / 2) * |w.im|) := by
          gcongr; exact hMe_bd |w.im| (abs_nonneg _)
      _ = CQd * Real.exp (-(π / 2) * |w.im|) := by rw [hCQd_def]

/-- Cauchy-estimate vertical variation bound on `strip`: if `F` is holomorphic on `strip`,
`0 < r`, `σ ∈ (0, 1)`, and `‖F z‖ ≤ B` on every closed ball of radius `r` centered at `σ + i y`
with `|y| ≤ L` (all contained in `strip`), then `‖F (σ + i τ) - F σ‖ ≤ (B / r) * |τ|` for `|τ| ≤ L`. -/
lemma strip_cauchy_vert_var {F : ℂ → ℂ} {σ r L B τ : ℝ}
    (hhol : DifferentiableOn ℂ F strip) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hr0 : 0 < r) (hL0 : 0 ≤ L)
    (hτ : |τ| ≤ L)
    (hball : ∀ y : ℝ, |y| ≤ L → ∀ z ∈ closedBall ((σ : ℂ) + (y : ℂ) * Complex.I) r, z ∈ strip ∧ ‖F z‖ ≤ B) :
    ‖F ((σ : ℂ) + (τ : ℂ) * Complex.I) - F (σ : ℂ)‖ ≤ (B / r) * |τ| := by
  have hopen : IsOpen strip := isOpen_lt continuous_const Complex.continuous_re |>.inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hderiv_bd : ∀ y : ℝ, |y| ≤ L → ‖deriv F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B / r := fun y hy => by
    have hsub_strip : closedBall ((σ : ℂ) + (y : ℂ) * Complex.I) r ⊆ strip := fun z hz => (hball y hy z hz).1
    have hdiff : DiffContOnCl ℂ F (ball ((σ : ℂ) + (y : ℂ) * Complex.I) r) :=
      ⟨hhol.mono ((subset_closure.trans closure_ball_subset_closedBall).trans hsub_strip),
        hhol.continuousOn.mono (closure_ball_subset_closedBall.trans hsub_strip)⟩
    have hsph : ∀ z ∈ sphere ((σ : ℂ) + (y : ℂ) * Complex.I) r, ‖F z‖ ≤ B :=
      fun z hz => (hball y hy z (sphere_subset_closedBall hz)).2
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdiff hsph
  let g : ℝ → ℂ := fun y => F ((σ : ℂ) + (y : ℂ) * Complex.I)
  have hgd : ∀ y : ℝ, HasDerivAt g (Complex.I * deriv F ((σ : ℂ) + (y : ℂ) * Complex.I)) y := fun y => by
    have hz_mem : (σ : ℂ) + (y : ℂ) * Complex.I ∈ strip := ⟨by simp [hσ0], by simp [hσ1]⟩
    have hda := (hhol.differentiableAt (hopen.mem_nhds hz_mem)).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) Complex.I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (σ : ℂ)
    have hcomp := (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hlin
    refine hcomp.congr_deriv ?_
    change Complex.I * deriv F ((σ : ℂ) + (y : ℂ) * Complex.I) =
      Complex.I * deriv F ((σ : ℂ) + (y : ℂ) * Complex.I)
    rfl
  have hmvt := (convex_Icc (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hgd y).hasDerivWithinAt)
    (fun y hy => by rw [norm_mul, Complex.norm_I, one_mul]; exact hderiv_bd y (abs_le.mpr hy))
    (⟨by linarith only [hL0], hL0⟩ : (0 : ℝ) ∈ Icc (-L) L)
    (abs_le.mp hτ)
  simpa [g, sub_zero, Real.norm_eq_abs] using hmvt

/-- Vertical line bound helper for `cePreEdge_T1_rangeA`:
given the factor bounds on `Re z = σ`, gives `‖ceT1 h c (σ + iτ)‖ ≤ Λ₁ₐ * (ceT1 h c σ).re`. -/
private lemma ceT1_rangeA_vert_aux {K4 : ℝ} {h : FctWarpSolveStmtK .ce K4}
    {c σ τ cQ CQd CΦ Mll c₁ₐ Λ₁ₐ : ℝ}
    (hc0 : 0 < c) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hσ_hi : σ ≤ 5 / 8)
    (hcQ : 0 < cQ) (hCQd : 0 < CQd) (hCΦ0 : 0 ≤ CΦ) (hcll : CΦ * Mll + 1 ≤ c)
    (hCAi : 0 < |uctCAi|)
    (hMll_bd : ∀ t : ℝ, 0 ≤ t → Real.log (Real.log (4 + t)) * Real.exp (-(π / 2) * t) ≤ Mll)
    (hc1a_def : c₁ₐ = |uctCAi| * (81 / 100) * cQ * (Real.sqrt 2)⁻¹)
    (hΛ1a_def : Λ₁ₐ = 2 * (11 / 10) * CQd * Real.sqrt 2 / ((81 / 100) * cQ * (Real.sqrt 2)⁻¹))
    (hT1_lb : c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re)
    (hT1_eq : ∀ ζ ∈ closedStrip, ceT1 h c ζ =
      ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
        fctPhiHatK .ce h (-1) c (1 - ζ) *
        fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ *
        ceQProfile (1 - ζ) *
        (((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ)))
    (hΦ_log : ∀ w ∈ closedStrip, 5 / 16 ≤ w.re →
      ‖fctPhiHatK .ce h (-1) c w - 1‖ ≤ CΦ * c⁻¹ * Real.log (Real.log (4 + |w.im|)))
    (hQ_bd : ∀ w ∈ closedStrip, 5 / 16 ≤ w.re → ‖ceQProfile w‖ ≤ CQd * Real.exp (-(π / 2) * |w.im|))
    (hD_bd : ∀ z ∈ closedStrip, ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c z‖ ≤ 11 / 10) :
    ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ Λ₁ₐ * (ceT1 h c (σ : ℂ)).re := by
  set z : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hz_def
  have hz_cl : z ∈ closedStrip := ⟨by simp [hz_def, hσ0.le], by simp [hz_def, hσ1.le]⟩
  have h1z_cl : (1 - z) ∈ closedStrip := ⟨by simp [hz_def, hσ1.le], by simp [hz_def, hσ0.le]⟩
  have hw_re : 5 / 16 ≤ (1 - z).re := by simp [hz_def]; linarith only [hσ_hi]
  have hw_im : |(1 - z).im| = |τ| := by simp [hz_def]
  have hΦ_ll : ‖fctPhiHatK .ce h (-1) c (1 - z)‖ ≤ 1 + CΦ * c⁻¹ * Real.log (Real.log (4 + |τ|)) := by
    have h1 := hΦ_log (1 - z) h1z_cl hw_re
    rw [hw_im] at h1
    have h2 := norm_add_le (fctPhiHatK .ce h (-1) c (1 - z) - 1) 1
    rw [sub_add_cancel, norm_one] at h2; linarith only [h1, h2]
  have hQ_τ : ‖ceQProfile (1 - z)‖ ≤ CQd * Real.exp (-(π / 2) * |τ|) := by
    have h1 := hQ_bd (1 - z) h1z_cl hw_re; rwa [hw_im] at h1
  have hΦQ : ‖fctPhiHatK .ce h (-1) c (1 - z)‖ * ‖ceQProfile (1 - z)‖ ≤ 2 * CQd := by
    have h1 : (1 + CΦ * c⁻¹ * Real.log (Real.log (4 + |τ|))) * Real.exp (-(π / 2) * |τ|) ≤ 2 := by
      have he1 : Real.exp (-(π / 2) * |τ|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, abs_nonneg τ])
      have he2 : CΦ * c⁻¹ * (Real.log (Real.log (4 + |τ|)) * Real.exp (-(π / 2) * |τ|)) ≤ 1 := by
        calc CΦ * c⁻¹ * (Real.log (Real.log (4 + |τ|)) * Real.exp (-(π / 2) * |τ|))
            ≤ CΦ * c⁻¹ * Mll := mul_le_mul_of_nonneg_left (hMll_bd |τ| (abs_nonneg _)) (mul_nonneg hCΦ0 (inv_nonneg.mpr hc0.le))
          _ = (CΦ * Mll) / c := by rw [div_eq_mul_inv]; ring
          _ ≤ 1 := by rw [div_le_one hc0]; linarith only [hcll]
      have hexp_eq : (1 + CΦ * c⁻¹ * Real.log (Real.log (4 + |τ|))) * Real.exp (-(π / 2) * |τ|) =
        Real.exp (-(π / 2) * |τ|) + CΦ * c⁻¹ * (Real.log (Real.log (4 + |τ|)) * Real.exp (-(π / 2) * |τ|)) := by ring
      linarith only [he1, he2, hexp_eq]
    have hll_nn : 0 ≤ Real.log (Real.log (4 + |τ|)) := log_log_four_pos.le.trans log_log_four_le
    calc ‖fctPhiHatK .ce h (-1) c (1 - z)‖ * ‖ceQProfile (1 - z)‖
        ≤ (1 + CΦ * c⁻¹ * Real.log (Real.log (4 + |τ|))) * (CQd * Real.exp (-(π / 2) * |τ|)) :=
          mul_le_mul hΦ_ll hQ_τ (norm_nonneg _)
            (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hCΦ0 (inv_nonneg.mpr hc0.le)) hll_nn))
      _ = CQd * ((1 + CΦ * c⁻¹ * Real.log (Real.log (4 + |τ|))) * Real.exp (-(π / 2) * |τ|)) := by ring
      _ ≤ CQd * 2 := mul_le_mul_of_nonneg_left h1 hCQd.le
      _ = 2 * CQd := by ring
  have hD11 := hD_bd z hz_cl
  have hbase : ‖(((1 / c : ℝ) : ℂ) + z) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ)) := by
    have hre_b : σ / 2 ≤ ((((1 / c : ℝ) : ℂ) + z)).re := by
      simp only [hz_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      linarith only [one_div_pos.mpr hc0, hσ0]
    have hne_b : (((1 / c : ℝ) : ℂ) + z) ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre_b; linarith only [hre_b, hσ0]
    rw [norm_cpow_neg _ hne_b (-(1 / 2)) (-(1 / 2 : ℂ)) (by push_cast; ring)]
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith only [hσ0])
      (hre_b.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.div_rpow hσ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, ← Real.sqrt_eq_rpow, mul_comm] at h1
    exact h1
  rw [hT1_eq z hz_cl, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hCAi.le (Real.rpow_nonneg hc0.le _))]
  have hrearr : |uctCAi| * c ^ (-(5 / 6 : ℝ)) * ‖fctPhiHatK .ce h (-1) c (1 - z)‖ *
      ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c z‖ * ‖ceQProfile (1 - z)‖ *
      ‖(((1 / c : ℝ) : ℂ) + z) ^ (-(1 / 2 : ℂ))‖ =
      |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (‖fctPhiHatK .ce h (-1) c (1 - z)‖ * ‖ceQProfile (1 - z)‖) *
      ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c z‖ * ‖(((1 / c : ℝ) : ℂ) + z) ^ (-(1 / 2 : ℂ))‖ := by ring
  rw [hrearr]
  have hprod : |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (2 * CQd) * (11 / 10) * (Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ))) =
      Λ₁ₐ * (c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) := by
    rw [hΛ1a_def, hc1a_def]; field_simp [hCAi.ne', hcQ.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hstep1 : |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (‖fctPhiHatK .ce h (-1) c (1 - z)‖ * ‖ceQProfile (1 - z)‖) *
        ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c z‖ * ‖(((1 / c : ℝ) : ℂ) + z) ^ (-(1 / 2 : ℂ))‖ ≤
      |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (2 * CQd) * (11 / 10) * (Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ))) := by gcongr
  have hΛ_nn : 0 ≤ Λ₁ₐ := by rw [hΛ1a_def]; positivity
  exact hstep1.trans (hprod.le.trans (mul_le_mul_of_nonneg_left hT1_lb hΛ_nn))

/-- **Step 1 Range (a) bounds for `T₁(ζ)`** (`fct:ce-preedge` Step 1 (a), `σ ∈ (0, 5/8]`):
there exist **strictly absolute** constants `c₁ₐ, C₁ₐ, M₁ₐ, Λ₁ₐ > 0` (independent of `K₄, h`) such that
for any `1 ≤ K₄`, `h : FctWarpSolveStmtK .ce K4`, there is `c₀ ≥ 64` so that for all `c ≥ c₀` and all
`σ ∈ (0, 5/8]` with `c^{-1/3} ≤ σ`:
1. `T₁(σ)` is real with `c₁ₐ c^{-5/6} σ^{-1/2} ≤ (T₁(σ)).re ≤ C₁ₐ c^{-5/6} σ^{-1/2}`;
2. `‖T₁(σ + iτ) - T₁(σ)‖ ≤ M₁ₐ (|τ| / min σ (1 - σ)) (T₁(σ)).re` for `|τ| ≤ min σ (1 - σ) / 4`;
3. `‖T₁(σ + iτ)‖ ≤ Λ₁ₐ (T₁(σ)).re` for all `τ ∈ ℝ`. -/
theorem cePreEdge_T1_rangeA :
    ∃ c₁ₐ C₁ₐ M₁ₐ Λ₁ₐ : ℝ, 0 < c₁ₐ ∧ 0 < C₁ₐ ∧ 0 < M₁ₐ ∧ 0 < Λ₁ₐ ∧
      ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c σ : ℝ}, c₀ ≤ c → c ^ (-(1 / 3 : ℝ)) ≤ σ → σ ≤ 5 / 8 →
        (ceT1 h c (σ : ℂ)).im = 0 ∧
        c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re ∧
        (ceT1 h c (σ : ℂ)).re ≤ C₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ∧
        (∀ τ : ℝ, |τ| ≤ min σ (1 - σ) / 4 →
          ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖ ≤
            M₁ₐ * (|τ| / min σ (1 - σ)) * (ceT1 h c (σ : ℂ)).re) ∧
        (∀ τ : ℝ, ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ Λ₁ₐ * (ceT1 h c (σ : ℂ)).re) := by
  obtain ⟨cQ, CQ, CQd, hcQ, hCQ, hCQd, hQ_real, hQ_bd⟩ := ceQProfile_bounds
  have hCAi : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  -- Absorb `log log(4 + t) * exp(-(π/2) t) ≤ M_ll`
  have hll_exp : ∃ Mll : ℝ, 0 < Mll ∧ ∀ t : ℝ, 0 ≤ t →
      Real.log (Real.log (4 + t)) * Real.exp (-(π / 2) * t) ≤ Mll := by
    refine ⟨4 + 1 / (π / 2), by positivity, fun t ht => ?_⟩
    have h1 : Real.log (Real.log (4 + t)) ≤ 4 + t := by
      have h2 : Real.log (4 + t) ≤ 4 + t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      exact (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith))).trans (by linarith)
    have h3 : (4 + t) * Real.exp (-(π / 2) * t) ≤ 4 + 1 / (π / 2) := by
      have he1 : Real.exp (-(π / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      have he2 : t * Real.exp (-(π / 2) * t) ≤ 1 / (π / 2) := by
        have h4 : (π / 2) * t ≤ Real.exp ((π / 2) * t) := by linarith [Real.add_one_le_exp ((π / 2) * t)]
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(π / 2) * t)).le
        rw [mul_assoc, ← Real.exp_add, show (π / 2) * t + -(π / 2) * t = 0 by ring, Real.exp_zero] at h5
        rw [le_div_iff₀ (by positivity)]; linarith only [h5]
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3
  obtain ⟨Mll, hMll, hMll_bd⟩ := hll_exp
  set c₁ₐ : ℝ := |uctCAi| * (81 / 100) * cQ * (Real.sqrt 2)⁻¹ with hc1a_def
  set C₁ₐ : ℝ := |uctCAi| * (121 / 100) * CQ with hC1a_def
  set C_disc : ℝ := (121 / 100) * CQd * Real.sqrt 2 / ((81 / 100) * cQ * (Real.sqrt 2)⁻¹) with hCdisc_def
  set M₁ₐ : ℝ := 10 * C_disc with hM1a_def
  set Λ₁ₐ : ℝ := 2 * (11 / 10) * CQd * Real.sqrt 2 / ((81 / 100) * cQ * (Real.sqrt 2)⁻¹) with hΛ1a_def
  refine ⟨c₁ₐ, C₁ₐ, M₁ₐ, Λ₁ₐ, by rw [hc1a_def]; positivity, by rw [hC1a_def]; positivity,
    by rw [hM1a_def, hCdisc_def]; positivity, by rw [hΛ1a_def]; positivity, fun {K4} hK4 h => ?_⟩
  obtain ⟨_, cD, _, hcD64, hD_bd⟩ := fctDcompK_ce_near_one_and_deriv hK4 h
  obtain ⟨CΦ, cΦ, hCΦ0, hcΦ64, hΦ_bd⟩ := fctPhiHat_ce_right_sub_one hK4 h
  obtain ⟨cw, _, hwadm⟩ := ctWwarpK_ce_admissible_uncond hK4 h
  set c_ll : ℝ := CΦ * Mll + 1
  refine ⟨max (max cD cΦ) (max cw (max c_ll 64)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _)), fun {c σ} hc hσ_lo hσ_hi => ?_⟩
  have hcD' : cD ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcΦ' : cΦ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcw' : cw ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcll' : c_ll ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc64 : 64 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hσ0 : 0 < σ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hσ_lo
  have hσ1 : σ < 1 := by linarith
  have hs_lo : 3 / 8 ≤ 1 - σ := by linarith
  have h1c_le_σ : 1 / c ≤ σ := by
    have h1 : 1 / c ≤ c ^ (-(1 / 3 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one c]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans hσ_lo
  obtain ⟨hD_near, _, hD_real⟩ := hD_bd hcD'
  obtain ⟨hΦ_log, hΦ_disc, hΦ_real⟩ := hΦ_bd hcΦ'
  obtain ⟨hw_adm, hD_comp⟩ := hwadm hcw'
  -- Exact expression for `ceT1 h c ζ` on `closedStrip` via `whatMul`
  have hT1_eq : ∀ ζ ∈ closedStrip, ceT1 h c ζ =
      ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
        fctPhiHatK .ce h (-1) c (1 - ζ) *
        fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ *
        ceQProfile (1 - ζ) *
        (((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ)) := by
    intro ζ hζ
    have h1cl : (1 - ζ) ∈ closedStrip := ⟨by simp [hζ.2], by simp [hζ.1]⟩
    unfold ceT1
    rw [ctWwarpK_ce_eq_neg_whatMul hc0 hD_comp h1cl, neg_neg, sub_sub_cancel]
    unfold whatMul ceQProfile
    rw [outerHbar_oneSub hζ]
    ring
  -- (1) Real value at `ζ = σ`
  have hσ_cl : (σ : ℂ) ∈ closedStrip := ⟨by simpa using hσ0.le, by simpa using hσ1.le⟩
  have h1σ_eq : (1 : ℂ) - (σ : ℂ) = ((1 - σ : ℝ) : ℂ) := by push_cast; ring
  obtain ⟨hΦ_im, hΦ_lo, hΦ_hi⟩ := hΦ_real (1 - σ) (by linarith) (by linarith)
  obtain ⟨hD_im, hD_lo, hD_hi⟩ := hD_real σ hσ0.le hσ1.le
  obtain ⟨hQ_im, hQ_lo, hQ_hi⟩ := hQ_real (1 - σ) (by linarith) (by linarith)
  have hT1_real_eq : ceT1 h c (σ : ℂ) =
      ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) * (fctPhiHatK .ce h (-1) c ((1 - σ : ℝ) : ℂ)).re *
        (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (σ : ℂ)).re *
        (ceQProfile ((1 - σ : ℝ) : ℂ)).re * (1 / c + σ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hT1_eq (σ : ℂ) hσ_cl, h1σ_eq]
    have h1 : fctPhiHatK .ce h (-1) c ((1 - σ : ℝ) : ℂ) = ((fctPhiHatK .ce h (-1) c ((1 - σ : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hΦ_im)
    have h2 : fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (σ : ℂ) =
        ((fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (σ : ℂ)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hD_im)
    have h3 : ceQProfile ((1 - σ : ℝ) : ℂ) = ((ceQProfile ((1 - σ : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hQ_im)
    have h4 : (((1 / c : ℝ) : ℂ) + (σ : ℂ)) ^ (-(1 / 2 : ℂ)) = (((1 / c + σ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have hpos : 0 ≤ 1 / c + σ := add_nonneg (one_div_nonneg.mpr hc0.le) hσ0.le
      rw [← Complex.ofReal_add, Complex.ofReal_cpow hpos]; push_cast; rfl
    conv_lhs => rw [h1, h2, h3, h4]
    simp only [Complex.ofReal_mul]
  have hT1_im : (ceT1 h c (σ : ℂ)).im = 0 := by rw [hT1_real_eq, Complex.ofReal_im]
  have hT1_re : (ceT1 h c (σ : ℂ)).re =
      |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (fctPhiHatK .ce h (-1) c ((1 - σ : ℝ) : ℂ)).re *
        (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (σ : ℂ)).re *
        (ceQProfile ((1 - σ : ℝ) : ℂ)).re * (1 / c + σ) ^ (-(1 / 2 : ℝ)) := by
    rw [hT1_real_eq, Complex.ofReal_re]
  have hbase_lo : (Real.sqrt 2)⁻¹ * σ ^ (-(1 / 2 : ℝ)) ≤ (1 / c + σ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (2 * σ) ^ (-(1 / 2 : ℝ)) ≤ (1 / c + σ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (add_pos (one_div_pos.mpr hc0) hσ0) (by linarith only [h1c_le_σ]) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hσ0.le, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow] at h1
    exact h1
  have hbase_hi : (1 / c + σ) ^ (-(1 / 2 : ℝ)) ≤ σ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hσ0 (by linarith only [one_div_pos.mpr hc0]) (by norm_num)
  have hΦ_nn : 0 ≤ (fctPhiHatK .ce h (-1) c ((1 - σ : ℝ) : ℂ)).re := by linarith only [hΦ_lo]
  have hD_nn : 0 ≤ (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c (σ : ℂ)).re := by linarith only [hD_lo]
  have hQ_nn : 0 ≤ (ceQProfile ((1 - σ : ℝ) : ℂ)).re := by linarith only [hQ_lo, hcQ]
  have hT1_lb : c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re := by
    rw [hT1_re, hc1a_def]
    calc |uctCAi| * (81 / 100) * cQ * (Real.sqrt 2)⁻¹ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ))
        = |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (9 / 10) * (9 / 10) * cQ * ((Real.sqrt 2)⁻¹ * σ ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ _ := by gcongr
  have hT1_ub : (ceT1 h c (σ : ℂ)).re ≤ C₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by
    rw [hT1_re, hC1a_def]
    calc _ ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (11 / 10) * (11 / 10) * CQ * σ ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = |uctCAi| * (121 / 100) * CQ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by ring
  have hT1_pos : 0 < (ceT1 h c (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hT1_lb
  -- Helper: disc bound for `z ∈ closedStrip` with `σ/2 ≤ z.re`, `5/16 ≤ (1 - z).re`, `|z.im| ≤ 2`
  have hdisc_bd : ∀ z ∈ closedStrip, σ / 2 ≤ z.re → 5 / 16 ≤ (1 - z).re → |z.im| ≤ 2 →
      ‖ceT1 h c z‖ ≤ C_disc * (ceT1 h c (σ : ℂ)).re := by
    intro z hz hz_lo hw_lo hz_im
    have h1z_cl : (1 - z) ∈ closedStrip := ⟨by simp [hz.2], by simp [hz.1]⟩
    have hΦ11 : ‖fctPhiHatK .ce h (-1) c (1 - z)‖ ≤ 11 / 10 := by
      have h1 := hΦ_disc (1 - z) h1z_cl hw_lo (by simpa using hz_im)
      have h2 := norm_add_le (fctPhiHatK .ce h (-1) c (1 - z) - 1) 1
      simp only [sub_add_cancel, norm_one] at h2; linarith
    have hD11 := (hD_near z hz).2
    have hQ1 : ‖ceQProfile (1 - z)‖ ≤ CQd := by
      have h1 := hQ_bd (1 - z) h1z_cl hw_lo
      exact h1.trans (mul_le_of_le_one_right hCQd.le (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg (1 - z).im])))
    have hbase : ‖(((1 / c : ℝ) : ℂ) + z) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ)) := by
      have hre_b : σ / 2 ≤ ((((1 / c : ℝ) : ℂ) + z)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith only [one_div_pos.mpr hc0, hz_lo]
      have hne_b : (((1 / c : ℝ) : ℂ) + z) ≠ 0 := fun h => by rw [h] at hre_b; simp at hre_b; linarith
      rw [norm_cpow_neg _ hne_b (-(1 / 2)) (-(1 / 2 : ℂ)) (by push_cast; ring)]
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
        (hre_b.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.div_rpow hσ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, ← Real.sqrt_eq_rpow, mul_comm] at h1
      exact h1
    rw [hT1_eq z hz, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)))]
    have hprod : |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (11 / 10) * (11 / 10) * CQd * (Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ))) =
        C_disc * (c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) := by
      rw [hCdisc_def, hc1a_def]; field_simp [hCAi.ne', hcQ.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring
    calc _ ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (11 / 10) * (11 / 10) * CQd * (Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = C_disc * (c₁ₐ * c ^ (-(5 / 6 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) := hprod
      _ ≤ C_disc * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_left hT1_lb (by rw [hCdisc_def]; positivity)
  refine ⟨hT1_im, hT1_lb, hT1_ub, ?_, ?_⟩
  -- (2) Local variation via Cauchy on radius `r = if σ ≤ 3/8 then σ/4 else 1/16`
  · intro τ hτ
    have hhol : DifferentiableOn ℂ (ceT1 h c) strip := by
      have h1 := (hw_adm.toStripM1.reflect.smul_real (-1)).hol
      have heq : (fun ζ => ((-1 : ℝ) : ℂ) * ctWwarpK .ce (fctPhiHatK .ce h)
          (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ)) = ceT1 h c := by
        funext ζ; unfold ceT1; push_cast; ring
      rwa [heq] at h1
    set r : ℝ := if σ ≤ 3 / 8 then σ / 4 else 1 / 16 with hr_def
    have hr_props : 0 < r ∧ 1 / r ≤ 10 / min σ (1 - σ) ∧ r ≤ σ / 2 ∧ σ + r ≤ 11 / 16 ∧ r ≤ 1 / 4 := by
      have hmin_pos : 0 < min σ (1 - σ) := lt_min hσ0 (sub_pos.mpr hσ1)
      by_cases h38 : σ ≤ 3 / 8
      · have hr_eq : r = σ / 4 := by rw [hr_def, if_pos h38]
        rw [hr_eq]
        refine ⟨by linarith only [hσ0], ?_, by linarith only [hσ0], by linarith only [h38], by linarith only [h38]⟩
        have hm : min σ (1 - σ) = σ := min_eq_left (by linarith only [h38])
        rw [hm, div_le_div_iff₀ (by linarith only [hσ0]) hσ0]; linarith only [hσ0]
      · have hr_eq : r = 1 / 16 := by rw [hr_def, if_neg h38]
        rw [hr_eq]
        refine ⟨by norm_num, ?_, by linarith only [h38], by linarith only [hσ_hi], by norm_num⟩
        have hm : min σ (1 - σ) ≤ 5 / 8 := (min_le_left _ _).trans hσ_hi
        rw [div_le_div_iff₀ (by norm_num) hmin_pos]; linarith only [hm]
    obtain ⟨hr0, hrinv, hr_le_σ2, hr_le_w, hr_le1⟩ := hr_props
    have hmvt : ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖ ≤
        (C_disc * (ceT1 h c (σ : ℂ)).re / r) * |τ| := by
      refine strip_cauchy_vert_var hhol hσ0 hσ1 hr0 (by linarith only [lt_min hσ0 (sub_pos.mpr hσ1)]) hτ fun y hy z hz => ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre_diff : |z.re - σ| ≤ r := by
        have h1 := Complex.abs_re_le_norm (z - ((σ : ℂ) + (y : ℂ) * Complex.I))
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h1
        exact h1.trans hz
      have him_diff : |z.im - y| ≤ r := by
        have h1 := Complex.abs_im_le_norm (z - ((σ : ℂ) + (y : ℂ) * Complex.I))
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.ofReal_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h1
        exact h1.trans hz
      have hy_le1 : |y| ≤ 1 := hy.trans (by linarith only [min_le_left σ (1 - σ), hσ_hi])
      have hz_re_lo : σ / 2 ≤ z.re := by linarith only [(abs_le.mp hre_diff).1, hr_le_σ2]
      have hz_re_hi : z.re ≤ 11 / 16 := by linarith only [(abs_le.mp hre_diff).2, hr_le_w]
      have hz_im : |z.im| ≤ 2 := by
        have := abs_add_le (z.im - y) y
        rw [sub_add_cancel] at this; linarith only [this, him_diff, hr_le1, hy_le1]
      have hz_strip : z ∈ strip := ⟨by linarith only [hz_re_lo, hσ0], by linarith only [hz_re_hi]⟩
      refine ⟨hz_strip, hdisc_bd z ⟨hz_strip.1.le, hz_strip.2.le⟩ hz_re_lo ?_ hz_im⟩
      simp only [Complex.sub_re, Complex.one_re]; linarith only [hz_re_hi]
    have hCd_nn : 0 ≤ C_disc := by rw [hCdisc_def]; positivity
    calc ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖
        ≤ (C_disc * (ceT1 h c (σ : ℂ)).re / r) * |τ| := hmvt
      _ = C_disc * (1 / r) * |τ| * (ceT1 h c (σ : ℂ)).re := by ring
      _ ≤ C_disc * (10 / min σ (1 - σ)) * |τ| * (ceT1 h c (σ : ℂ)).re :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrinv hCd_nn) (abs_nonneg τ)) hT1_pos.le
      _ = M₁ₐ * (|τ| / min σ (1 - σ)) * (ceT1 h c (σ : ℂ)).re := by rw [hM1a_def]; ring
  -- (3) Vertical line bound `‖T₁(σ + iτ)‖ ≤ Λ₁ₐ * (T₁(σ)).re`
  · intro τ
    exact ceT1_rangeA_vert_aux hc0 hσ0 hσ1 hσ_hi hcQ hCQd hCΦ0 hcll' hCAi hMll_bd hc1a_def hΛ1a_def
      hT1_lb hT1_eq hΦ_log hQ_bd (fun z hz => (hD_near z hz).2)

/-! ### 5. Exact splitting decomposition of `T₁` and uniform bound on `T_{1,sp}` (`0 ≤ Re w ≤ 13/32`) -/

/-- **Exact splitting decomposition of `T₁`** on `0 < Re(1 - ζ) < 7/16`, `ζ ∈ closedStrip`, `ζ ≠ 0`:
`ceT1 h c ζ = ceT1Main h c ζ + ceT1Sp h c ζ`. -/
lemma cePreEdge_T1_split_decomp {K4 : ℝ} {h : FctWarpSolveStmtK .ce K4} {c : ℝ} (hc : 0 < c)
    (hD : CompData (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c))
    {ζ : ℂ} (hζ : ζ ∈ closedStrip) (hζ0 : ζ ≠ 0) (hw0 : 0 < (1 - ζ).re) (hw7 : (1 - ζ).re < 7 / 16) :
    ceT1 h c ζ = ceT1Main h c ζ + ceT1Sp h c ζ := by
  set w : ℂ := 1 - ζ with hw_def
  have h1cl : w ∈ closedStrip := ⟨by simp [hw_def, hζ.2], by simp [hw_def, hζ.1]⟩
  have hζ1 : ζ ≠ 1 := fun h1 => by rw [hw_def, h1, sub_self, Complex.zero_re] at hw0; exact lt_irrefl _ hw0
  have hw_ne0 : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
  have hD_ne : fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c w ≠ 0 := by
    unfold fctDcompK fctDcompAtK; exact Complex.exp_ne_zero _
  have hHG_ne : ctHGk .ce (-1) w ≠ 0 := KernelBandFacts.ne_band (-1) hw0 (by linarith)
  unfold ceT1
  rw [ctWwarpK_ce_eq_neg_whatMul hc hD h1cl, neg_neg, sub_sub_cancel,
    whatMul_eq hc _ _ hζ hζ0 hζ1, ← hw_def, show ζ = 1 - w by rw [hw_def]; ring, hD.sym w h1cl,
    show 1 - w = ζ by rw [hw_def]; ring]
  unfold fctPhiHatK fctPhiHatAtK fctPhiWarpK fctPhiCK ceT1Main ceT1Sp
  rw [if_pos hw7]
  have hc_pow : ((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * (c : ℂ) =
      ((|uctCAi| * c ^ (1 / 6 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [mul_assoc, ← Real.rpow_add_one hc.ne']; congr 2; norm_num
  have hD_eq : fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c w =
      fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) w := rfl
  rw [← hD_eq]
  field_simp [hD_ne, hHG_ne]
  linear_combination
    (fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w *
      (fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c))⁻¹ *
      qLamC c ζ) * hc_pow

/-- **Uniform bound on the splitting remainder `T_{1,sp}`** on `0 ≤ Re(1 - ζ) ≤ 13/32`, `ζ ∈ closedStrip`, `ζ ≠ 1`:
`‖ceT1Sp h c ζ‖ ≤ C_sp * c^{-11/6} * ‖1 - ζ‖^{1/2} * exp(-(π/2) * |ζ.im|)`. -/
theorem cePreEdge_T1sp_bound {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_sp c₀ : ℝ, 0 ≤ C_sp ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ∀ ζ ∈ closedStrip, ζ ≠ 1 → (1 - ζ).re ≤ 13 / 32 →
        ‖ceT1Sp h c ζ‖ ≤ C_sp * c ^ (-(11 / 6 : ℝ)) * ‖1 - ζ‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) := by
  have hD_desc := fctDescent_uncondK .ce hK4 h
  have hD_desc_save := hD_desc
  obtain ⟨Cdesc, c0Desc, hDesc⟩ := hD_desc
  obtain ⟨Kβ, c0B, hKβ0, hNb⟩ := fct_Nc_beta_boundsK .ce hK4 hD_desc_save
  obtain ⟨Kc, hKc0, hCau_cub⟩ := fctCauchy_norm_le_cubicK .ce (σ := 7 / 16) (by norm_num) le_rfl
  obtain ⟨Ml, c0L, hMl0, hCl⟩ := fctCauchy_loglog_lineK .ce hK4 hD_desc_save (σ := 7 / 16) (by norm_num) le_rfl
  obtain ⟨_, cD, _, hcD64, hD_bd⟩ := fctDcompK_ce_near_one_and_deriv hK4 h
  obtain ⟨MH_near, hMHn0, hMHn⟩ := KernelBandFacts.near (kind := .ce) (-1 : ℝ)
  obtain ⟨MH_far, hMHf0, hMHf⟩ := KernelBandFacts.far (kind := .ce) (-1 : ℝ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCdesc0 : 0 ≤ Cdesc := by
    have hnn := (norm_nonneg _).trans (hDesc (-1) (max c0Desc 1) rfl (le_max_left _ _) (7 / 16) 0 (by norm_num) le_rfl)
    have h1 : 0 ≤ Cdesc * (max c0Desc 1)⁻¹ :=
      (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (by simpa using hlog2)))
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  -- Compactness bound on `ctHGk .ce (-1)` on `w ∈ closedStrip, ‖w‖ ≥ 1/4, |w.im| ≤ 1/2, w.re ≤ 13/32`
  have hHG_mid : ∃ M_mid : ℝ, 0 ≤ M_mid ∧ ∀ w ∈ closedStrip, 1 / 4 ≤ ‖w‖ → |w.im| ≤ 1 / 2 → w.re ≤ 13 / 32 →
      ‖ctHGk .ce (-1) w‖ ≤ M_mid := by
    let K : Set ℂ := {w : ℂ | 0 ≤ w.re ∧ w.re ≤ 13 / 32 ∧ -(1 / 2 : ℝ) ≤ w.im ∧ w.im ≤ 1 / 2 ∧ 1 / 4 ≤ ‖w‖}
    have hK_comp : IsCompact K := by
      have hbox : IsCompact (Icc (0 : ℝ) (13 / 32) ×ℂ Icc (-(1 / 2 : ℝ)) (1 / 2)) := isCompact_Icc.reProdIm isCompact_Icc
      have hcl : IsClosed {w : ℂ | 1 / 4 ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
      refine (hbox.inter_right hcl).of_isClosed_subset ?_ ?_
      · exact (isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
          ((isClosed_le Complex.continuous_im continuous_const).inter hcl)))
      · intro w hw; exact ⟨⟨⟨hw.1, hw.2.1⟩, ⟨hw.2.2.1, hw.2.2.2.1⟩⟩, hw.2.2.2.2⟩
    have hK_cont : ContinuousOn (ctHGk .ce (-1)) K :=
      (KernelBandFacts.cont (kind := .ce) (-1)).mono fun w hw =>
        ⟨⟨hw.1, by linarith [hw.2.1]⟩,
          fun h0 => by have := hw.2.2.2.2; rw [h0, norm_zero] at this; norm_num at this,
          fun h1 => by have := hw.2.1; rw [h1, Complex.one_re] at this; norm_num at this⟩
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
    exact ⟨|M|, abs_nonneg _, fun w hw hn him hre => (hM w ⟨hw.1, hre, (abs_le.mp him).1, (abs_le.mp him).2, hn⟩).trans (le_abs_self _)⟩
  obtain ⟨Mmid, hMmid0, hMmid⟩ := hHG_mid
  -- Absorb `(1 + t)^6 * log log(4 + t) * exp(-(π/2) t) ≤ Mf` for `t ≥ 0`
  have habs_far : ∃ Mf : ℝ, 0 < Mf ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ 6 * Real.log (Real.log (4 + t)) * Real.exp (-(π / 2) * t) ≤ Mf := by
    obtain ⟨M7, hM70, hM7⟩ := poly_exp_le_n 7
    refine ⟨4 * 2 ^ 7 * (M7 + 1), by positivity, fun t ht => ?_⟩
    have h1 : Real.log (Real.log (4 + t)) ≤ 4 * (1 + t) := by
      have h2 : Real.log (4 + t) ≤ 4 + t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h3 : Real.log (Real.log (4 + t)) ≤ 4 + t := (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith))).trans (by linarith)
      linarith
    have h2 : (1 + t) ^ 7 * Real.exp (-(π / 2) * t) ≤ 2 ^ 7 * M7 := by
      have h3 := hM7 (t / 2) (by positivity)
      have h4 : 1 + t ≤ 2 * (1 + t / 2) := by linarith
      have h5 : (1 + t) ^ 7 ≤ 2 ^ 7 * (1 + t / 2) ^ 7 := by
        calc (1 + t) ^ 7 ≤ (2 * (1 + t / 2)) ^ 7 := pow_le_pow_left₀ (by linarith) h4 7
          _ = 2 ^ 7 * (1 + t / 2) ^ 7 := mul_pow _ _ _
      have he : -(π / 2) * t = -(π * (t / 2)) := by ring
      rw [he]
      calc (1 + t) ^ 7 * Real.exp (-(π * (t / 2)))
          ≤ (2 ^ 7 * (1 + t / 2) ^ 7) * Real.exp (-(π * (t / 2))) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = 2 ^ 7 * ((1 + t / 2) ^ 7 * Real.exp (-(π * (t / 2)))) := by ring
        _ ≤ 2 ^ 7 * M7 := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (1 + t) ^ 6 * Real.log (Real.log (4 + t)) * Real.exp (-(π / 2) * t)
        ≤ (1 + t) ^ 6 * (4 * (1 + t)) * Real.exp (-(π / 2) * t) := by
          gcongr
      _ = 4 * ((1 + t) ^ 7 * Real.exp (-(π / 2) * t)) := by ring
      _ ≤ 4 * (2 ^ 7 * M7) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 4 * 2 ^ 7 * (M7 + 1) := by linarith
  obtain ⟨Mf, hMf, hMf_bd⟩ := habs_far
  have hll4 : 0 < Real.log (Real.log 4) := log_log_four_pos
  -- Constants for the three `w = 1 - ζ` zones: `‖w‖ ≤ 1/4`, `‖w‖ ≥ 1/4 ∧ |w.im| ≤ 1/2`, `|w.im| ≥ 1/2`
  set C_near : ℝ := |uctCAi| * (11 / 10) * MH_near * (2 * Kc * (Cdesc / Real.log 2) + 32 * Kβ) * Real.exp (π / 8)
  set C_mid : ℝ := |uctCAi| * (11 / 10) * Mmid * (2 * Ml * Real.log (Real.log 5) + 4000 * Kβ) * 2 * Real.exp (π / 4)
  set C_far : ℝ := |uctCAi| * (11 / 10) * MH_far * (2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) * 2 * Mf
  set C_sp : ℝ := max C_near (max C_mid C_far)
  have hCsp0 : 0 ≤ C_sp := by
    have : 0 ≤ C_near := by positivity
    exact this.trans (le_max_left _ _)
  refine ⟨C_sp, max (max (max c0Desc c0B) (max c0L cD)) 64, hCsp0, le_max_right _ _, fun {c} hc ζ hζ hζ1 hw_re => ?_⟩
  have hcDesc' : c0Desc ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcB' : c0B ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcL' : c0L ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcD' : cD ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hc64 : 64 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  set w : ℂ := 1 - ζ with hw_def
  have hw_cl : w ∈ closedStrip := ⟨by simp [hw_def, hζ.2], by simp [hw_def, hζ.1]⟩
  have hw0 : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [hw_def, h0, sub_zero, Complex.one_re] at hw_re; norm_num at hw_re
  have hD11 : ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c w‖ ≤ 11 / 10 := ((hD_bd hcD').1 w hw_cl).2
  have hq1_lam : ‖qLamC c ζ‖ ≤ 1 := norm_qLamC_le hc0 hζ.1 hζ0
  obtain ⟨hNc_inv, hβ_c, _, _⟩ := hNb (-1) c rfl hcB'
  have hDesc_c := hDesc (-1) c rfl hcDesc'
  have hCl_c := hCl (-1) c rfl hcL'
  have hw_im_eq : |w.im| = |ζ.im| := by simp [hw_def]
  have hc_pow : c ^ (-(5 / 6 : ℝ)) * c⁻¹ = c ^ (-(11 / 6 : ℝ)) := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc0]; congr 1; norm_num
  unfold ceT1Sp
  rw [← hw_def, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)))]
  set R_sp : ℂ := -(fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) w /
      fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)) +
    fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w
  rcases le_or_gt ‖w‖ (1 / 4) with hw_sm | hw_lg
  · -- Zone 1: `‖w‖ ≤ 1/4`
    have hF716 : ∀ y : ℝ, ‖fctFintK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
        (((7 / 16 : ℝ) : ℂ) + y * Complex.I)‖ ≤ (Cdesc / Real.log 2) * c⁻¹ := fun y => by
      have h1 := hDesc_c (7 / 16) y (by norm_num) le_rfl
      have h2 : Cdesc * c⁻¹ / Real.log (2 + |y|) ≤ (Cdesc / Real.log 2) * c⁻¹ := by
        rw [div_eq_mul_inv, mul_assoc, mul_comm c⁻¹, ← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hCdesc0 hlog2
          (Real.log_le_log (by norm_num) (by linarith [abs_nonneg y]))) (by positivity)
      exact h1.trans h2
    have hCau := hCau_cub K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
      ((Cdesc / Real.log 2) * c⁻¹) (by positivity) hF716 w hw_sm
    have hQ1_cub : ‖fctQ1 w‖ ≤ 32 * ‖w‖ ^ 3 := by
      unfold fctQ1
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, show ‖(16 : ℂ)‖ = 16 by simp]
      have h1w : ‖1 - w‖ ≤ 2 := by
        have h1 : ‖1 - w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
        linarith
      have hw1 : 1 ≤ ‖w + 1‖ := by
        have h1 : 1 ≤ (w + 1).re := by simp; linarith [hw_cl.1]
        exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hw1_4 : 1 ≤ ‖w + 1‖ ^ 4 := one_le_pow₀ hw1
      calc 16 * ‖w‖ ^ 3 * ‖1 - w‖ / ‖w + 1‖ ^ 4
          ≤ 16 * ‖w‖ ^ 3 * 2 / 1 := div_le_div₀ (by positivity) (by gcongr) zero_lt_one hw1_4
        _ = 32 * ‖w‖ ^ 3 := by ring
    have hR_le : ‖R_sp‖ ≤ (2 * Kc * (Cdesc / Real.log 2) + 32 * Kβ) * c⁻¹ * ‖w‖ ^ 3 := by
      have h1 : ‖-(fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) w /
          fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c))‖ ≤
          2 * Kc * (Cdesc / Real.log 2) * c⁻¹ * ‖w‖ ^ 3 := by
        rw [norm_neg, div_eq_mul_inv, norm_mul]
        calc _ ≤ (Kc * ((Cdesc / Real.log 2) * c⁻¹) * ‖w‖ ^ 3) * 2 :=
              mul_le_mul hCau hNc_inv (norm_nonneg _) (by positivity)
          _ = 2 * Kc * (Cdesc / Real.log 2) * c⁻¹ * ‖w‖ ^ 3 := by ring
      have h2 : ‖fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w‖ ≤
          32 * Kβ * c⁻¹ * ‖w‖ ^ 3 := by
        rw [norm_mul]
        calc _ ≤ (Kβ * c⁻¹) * (32 * ‖w‖ ^ 3) := mul_le_mul hβ_c hQ1_cub (norm_nonneg _) (by positivity)
          _ = 32 * Kβ * c⁻¹ * ‖w‖ ^ 3 := by ring
      exact (norm_add_le _ _).trans (by linarith)
    have hHG := hMHn w hw_cl hw0 (by linarith)
    have hpow_w : ‖w‖ ^ (-(5 / 2 : ℝ)) * ‖w‖ ^ 3 = ‖w‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ‖w‖ 3, ← Real.rpow_add hwn_pos]; congr 1; norm_num
    have hexp_ge : 1 ≤ Real.exp (π / 8) * Real.exp (-(π / 2) * |ζ.im|) := by
      have him : |ζ.im| ≤ 1 / 4 := by
        rw [← hw_im_eq]; exact (Complex.abs_im_le_norm w).trans hw_sm
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc |uctCAi| * c ^ (-(5 / 6 : ℝ)) * ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c w‖ *
          ‖ctHGk .ce (-1) w‖ * ‖qLamC c ζ‖ * ‖R_sp‖
        ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (11 / 10) * (MH_near * ‖w‖ ^ (-(5 / 2 : ℝ))) * 1 *
            ((2 * Kc * (Cdesc / Real.log 2) + 32 * Kβ) * c⁻¹ * ‖w‖ ^ 3) := by gcongr
      _ = |uctCAi| * (11 / 10) * MH_near * (2 * Kc * (Cdesc / Real.log 2) + 32 * Kβ) *
            (c ^ (-(5 / 6 : ℝ)) * c⁻¹) * (‖w‖ ^ (-(5 / 2 : ℝ)) * ‖w‖ ^ 3) * 1 := by ring
      _ ≤ |uctCAi| * (11 / 10) * MH_near * (2 * Kc * (Cdesc / Real.log 2) + 32 * Kβ) *
            c ^ (-(11 / 6 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) * (Real.exp (π / 8) * Real.exp (-(π / 2) * |ζ.im|)) := by
          rw [hc_pow, hpow_w]; gcongr
      _ = C_near * c ^ (-(11 / 6 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) := by ring
      _ ≤ C_sp * c ^ (-(11 / 6 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) := by
          gcongr; exact le_max_left _ _
  · -- Zones 2 & 3: `‖w‖ > 1/4`, so `1 ≤ 2 * ‖w‖^{1/2}`
    have hw_sqrt : (1 : ℝ) ≤ 2 * ‖w‖ ^ (1 / 2 : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ ‖w‖ ^ (1 / 2 : ℝ) := by
        have h12 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
          rw [← Real.sqrt_eq_rpow (1 / 4), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact h12.symm.trans_le (Real.rpow_le_rpow (by norm_num) hw_lg.le (by norm_num))
      linarith
    have hδ716 : 1 / 32 ≤ |w.re - 7 / 16| := by rw [abs_of_nonpos (by linarith)]; linarith
    have hCau_ll := hCl_c w hw_cl hδ716
    have hq1_4000 : ‖fctQ1 w‖ ≤ 4000 := (fctQ1_deriv_bounds hw_cl.1).1
    rcases le_or_gt |w.im| (1 / 2) with him_sm | him_lg
    · -- Zone 2: `‖w‖ ≥ 1/4, |w.im| ≤ 1/2`
      have hHG := hMmid w hw_cl hw_lg.le him_sm hw_re
      have hll5 : Real.log (Real.log (4 + |w.im|)) ≤ Real.log (Real.log 5) :=
        Real.log_le_log (Real.log_pos (by linarith [abs_nonneg w.im]))
          (Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith))
      have hll5_nn : 0 ≤ Real.log (Real.log 5) :=
        Real.log_nonneg (by linarith [Real.log_le_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 5),
          (Real.log_pos_iff (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le).mp hll4])
      have hR_le : ‖R_sp‖ ≤ (2 * Ml * Real.log (Real.log 5) + 4000 * Kβ) * c⁻¹ := by
        have h1 : ‖-(fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) w /
            fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c))‖ ≤
            2 * Ml * Real.log (Real.log 5) * c⁻¹ := by
          rw [norm_neg, div_eq_mul_inv, norm_mul]
          calc _ ≤ (Ml * c⁻¹ * Real.log (Real.log 5)) * 2 :=
                mul_le_mul (hCau_ll.trans (mul_le_mul_of_nonneg_left hll5 (by positivity))) hNc_inv (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hMl0 (inv_nonneg.mpr hc0.le)) hll5_nn)
            _ = 2 * Ml * Real.log (Real.log 5) * c⁻¹ := by ring
        have h2 : ‖fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w‖ ≤
            4000 * Kβ * c⁻¹ := by
          rw [norm_mul]
          calc _ ≤ (Kβ * c⁻¹) * 4000 := mul_le_mul hβ_c hq1_4000 (norm_nonneg _) (by positivity)
            _ = 4000 * Kβ * c⁻¹ := by ring
        exact (norm_add_le _ _).trans (by linarith)
      have hexp_ge : 1 ≤ Real.exp (π / 4) * Real.exp (-(π / 2) * |ζ.im|) := by
        rw [← hw_im_eq, ← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
      calc |uctCAi| * c ^ (-(5 / 6 : ℝ)) * ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c w‖ *
            ‖ctHGk .ce (-1) w‖ * ‖qLamC c ζ‖ * ‖R_sp‖
          ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (11 / 10) * Mmid * 1 *
              ((2 * Ml * Real.log (Real.log 5) + 4000 * Kβ) * c⁻¹) := by gcongr
        _ = |uctCAi| * (11 / 10) * Mmid * (2 * Ml * Real.log (Real.log 5) + 4000 * Kβ) *
              (c ^ (-(5 / 6 : ℝ)) * c⁻¹) * 1 * 1 := by ring
        _ ≤ |uctCAi| * (11 / 10) * Mmid * (2 * Ml * Real.log (Real.log 5) + 4000 * Kβ) *
              c ^ (-(11 / 6 : ℝ)) * (2 * ‖w‖ ^ (1 / 2 : ℝ)) * (Real.exp (π / 4) * Real.exp (-(π / 2) * |ζ.im|)) := by
            rw [hc_pow]; gcongr
        _ = C_mid * c ^ (-(11 / 6 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) := by ring
        _ ≤ C_sp * c ^ (-(11 / 6 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) := by
            gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
    · -- Zone 3: `|w.im| > 1/2`
      have hHG := hMHf w hw_cl him_lg.le
      have hll_ge : Real.log (Real.log 4) ≤ Real.log (Real.log (4 + |w.im|)) := log_log_four_le
      have hll_nn : 0 ≤ Real.log (Real.log (4 + |w.im|)) := (hll4.trans_le hll_ge).le
      have h1_ll : (1 : ℝ) ≤ (1 / Real.log (Real.log 4)) * Real.log (Real.log (4 + |w.im|)) := by
        rw [one_div, inv_mul_eq_div, one_le_div hll4]; exact hll_ge
      have hR_le : ‖R_sp‖ ≤ (2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
        have h1 : ‖-(fctCauchyK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (7 / 16) w /
            fctNcCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c))‖ ≤
            2 * Ml * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
          rw [norm_neg, div_eq_mul_inv, norm_mul]
          calc _ ≤ (Ml * c⁻¹ * Real.log (Real.log (4 + |w.im|))) * 2 :=
                mul_le_mul hCau_ll hNc_inv (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hMl0 (inv_nonneg.mpr hc0.le)) hll_nn)
            _ = 2 * Ml * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by ring
        have h2 : ‖fctBetaCK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) * fctQ1 w‖ ≤
            (4000 * Kβ / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by
          rw [norm_mul]
          calc _ ≤ (Kβ * c⁻¹) * 4000 := mul_le_mul hβ_c hq1_4000 (norm_nonneg _) (by positivity)
            _ = 4000 * Kβ * c⁻¹ * 1 := by ring
            _ ≤ 4000 * Kβ * c⁻¹ * ((1 / Real.log (Real.log 4)) * Real.log (Real.log (4 + |w.im|))) :=
                mul_le_mul_of_nonneg_left h1_ll (by positivity)
            _ = (4000 * Kβ / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|)) := by ring
        exact (norm_add_le _ _).trans (by linarith)
      have hexp_split : Real.exp (-(π * |w.im|)) = Real.exp (-(π / 2) * |w.im|) * Real.exp (-(π / 2) * |ζ.im|) := by
        rw [hw_im_eq, ← Real.exp_add]; congr 1; ring
      have hpref_nn : 0 ≤ |uctCAi| * (11 / 10) * MH_far * (2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) * c ^ (-(11 / 6 : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by norm_num)) hMHf0)
          (add_nonneg (by linarith only [hMl0]) (div_nonneg (by linarith only [hKβ0]) hll4.le)))
          (Real.rpow_nonneg hc0.le _)
      have hterm_nn : 0 ≤ (1 + |w.im|) ^ 6 * Real.log (Real.log (4 + |w.im|)) * Real.exp (-(π / 2) * |w.im|) :=
        mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [abs_nonneg w.im]) 6) hll_nn) (Real.exp_pos _).le
      have hmid_step : |uctCAi| * (11 / 10) * MH_far * (2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) *
            c ^ (-(11 / 6 : ℝ)) * 1 *
            ((1 + |w.im|) ^ 6 * Real.log (Real.log (4 + |w.im|)) * Real.exp (-(π / 2) * |w.im|)) ≤
          |uctCAi| * (11 / 10) * MH_far * (2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) *
            c ^ (-(11 / 6 : ℝ)) * (2 * ‖w‖ ^ (1 / 2 : ℝ)) * Mf :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw_sqrt hpref_nn) (hMf_bd |w.im| (abs_nonneg _)) hterm_nn
          (mul_nonneg hpref_nn (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)))
      have hmain_z3 : |uctCAi| * c ^ (-(5 / 6 : ℝ)) * ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c w‖ *
            ‖ctHGk .ce (-1) w‖ * ‖qLamC c ζ‖ * ‖R_sp‖ ≤
          |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (11 / 10) * (MH_far * ((1 + |w.im|) ^ 6 * Real.exp (-(π * |w.im|)))) * 1 *
            ((2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|))) := by gcongr
      calc |uctCAi| * c ^ (-(5 / 6 : ℝ)) * ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c w‖ *
            ‖ctHGk .ce (-1) w‖ * ‖qLamC c ζ‖ * ‖R_sp‖
          ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (11 / 10) * (MH_far * ((1 + |w.im|) ^ 6 * Real.exp (-(π * |w.im|)))) * 1 *
              ((2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) * c⁻¹ * Real.log (Real.log (4 + |w.im|))) := hmain_z3
        _ = |uctCAi| * (11 / 10) * MH_far * (2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) *
              (c ^ (-(5 / 6 : ℝ)) * c⁻¹) * 1 *
              ((1 + |w.im|) ^ 6 * Real.log (Real.log (4 + |w.im|)) * Real.exp (-(π / 2) * |w.im|)) *
              Real.exp (-(π / 2) * |ζ.im|) := by rw [hexp_split]; ring
        _ ≤ |uctCAi| * (11 / 10) * MH_far * (2 * Ml + 4000 * Kβ / Real.log (Real.log 4)) *
              c ^ (-(11 / 6 : ℝ)) * (2 * ‖w‖ ^ (1 / 2 : ℝ)) * Mf * Real.exp (-(π / 2) * |ζ.im|) := by
            rw [hc_pow]; exact mul_le_mul_of_nonneg_right hmid_step (Real.exp_pos _).le
        _ = C_far * c ^ (-(11 / 6 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) := by ring
        _ ≤ C_sp * c ^ (-(11 / 6 : ℝ)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hc0.le _))
              (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_pos _).le

end FormalResearch.SignUncertainty

