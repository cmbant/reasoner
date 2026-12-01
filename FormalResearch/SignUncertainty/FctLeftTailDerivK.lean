/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctTotSplit
public import FormalResearch.SignUncertainty.FctEJCE
public import FormalResearch.SignUncertainty.FctInnerEdgeK
public import FormalResearch.SignUncertainty.FctSplittingRest
public import FormalResearch.SignUncertainty.FctSplittingLogLog
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.FctSplittingEdgeDeriv
public import FormalResearch.SignUncertainty.FctNcCK

/-!
# Splitting identities and edge-tail error bounds for `ctWwarp` (`fct:warp-asymp` (2)-(3))

For `K4 ≥ 1`, let `(L₁, α) = (fctWarpL1, fctWarpAlpha)` be the unconditional zero pair of
`h := fctWarpSolve_uncond hK4`, with `Nc := fctNc h`.
We split `normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c ξ` into:
* `warpMainDensity h ε c ξ`: the `Φ_c(iτ)/Nc` main piece keeping `Φ̂_c(1 - iτ)` inside;
* `warpMainNoRightDensity h ε c ξ`: the same piece with `Φ̂_c(1 - iτ)` replaced by `1`;
* `warpLeftTailDensity h ε c ξ`: the left-edge tail `fctLeftTail`;
* `warpRightTailDensity h ε c ξ`: the right-edge error `fctRightTail τ := Φ̂_c(1 - iτ) - 1`.

Main bounds proved here (all unconditional in `K4 ≥ 1`):
* `fctPhiHat_one_eq_one` and `fctRightTail_bounds`: `Φ̂_c(1) = 1`, `‖fctRightTail‖ ≤ C c⁻¹ min |τ| 1`,
  and `‖∂_τ^k fctRightTail‖ ≤ C c⁻¹` for `k = 1, 2`.
* `fctPsi_imag_small_bound` & `fctPsi_imag_large_bound`: near-zero and far bounds on `c K₀(iτ, ξ) Ψ_c(iτ)`.
* `warpRightTailDensity_bound`: `|warpRightTailDensity h ε c ξ| ≤ C c^{-4/3}` for all `ξ > 0`.
* `fctLeftTail_cubic_deriv_bounds` & `fctLeftTail_global_deriv_bounds`: `O(c⁻¹ |τ|^{3-k})` on
  `|τ| ≤ 1/8` and `O(c⁻¹ (1 + |τ|))` globally (`k = 0, 1, 2`).
* `warpLeftTailDensity_global_bound`: `|warpLeftTailDensity h ε c ξ| ≤ C c^{-3/2}` for all `ξ > 0`.

Class: proved (depending only on `K4 ≥ 1`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty
open FctMoment FctCompD CtOuter

/-! ### 1. Definitions -/

lemma line_derivs {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (a b : ℂ) (hb : ‖b‖ = 1) (hm : ∀ t : ℝ, a + (t : ℂ) * b ∈ U) (τ : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => f (a + (t : ℂ) * b)) ∧
    ‖deriv (fun t : ℝ => f (a + (t : ℂ) * b)) τ‖ = ‖deriv f (a + (τ : ℂ) * b)‖ ∧
    ‖deriv (deriv (fun t : ℝ => f (a + (t : ℂ) * b))) τ‖ = ‖deriv (deriv f) (a + (τ : ℂ) * b)‖ := by
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => a + (s : ℂ) * b) b t := fun t => by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const b).const_add a
    simpa using h1
  have hcomp_cd : ContDiff ℝ 2 (fun t : ℝ => f (a + (t : ℂ) * b)) := by
    have hcd : ContDiffOn ℝ 2 f U := (hf.contDiffOn hU).restrict_scalars ℝ
    have hlin : ContDiff ℝ 2 (fun t : ℝ => a + (t : ℂ) * b) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact contDiffOn_univ.mp (hcd.comp hlin.contDiffOn fun t _ => hm t)
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (a + (s : ℂ) * b))
      (deriv f (a + (t : ℂ) * b) * b) t := fun t => by
    have hfa := (hf.differentiableAt (hU.mem_nhds (hm t))).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hfa.comp_hasDerivAt t (hg t)
  have hd2 : HasDerivAt (fun t : ℝ => deriv f (a + (t : ℂ) * b) * b)
      (deriv (deriv f) (a + (τ : ℂ) * b) * b * b) τ := by
    have hfa := (hf1.differentiableAt (hU.mem_nhds (hm τ))).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_assoc] using (hfa.comp_hasDerivAt τ (hg τ)).mul_const b
  have hev : deriv (fun t : ℝ => f (a + (t : ℂ) * b)) = fun t : ℝ => deriv f (a + (t : ℂ) * b) * b :=
    funext fun t => (hd1 t).deriv
  refine ⟨hcomp_cd, ?_, ?_⟩
  · rw [hev, norm_mul, hb, mul_one]
  · rw [hev, hd2.deriv, norm_mul, norm_mul, hb, mul_one, mul_one]

lemma hol_cubic_edge_deriv_on_eighth {F : ℂ → ℂ} {M3 : ℝ} (hM3 : 0 ≤ M3)
    (hF : DifferentiableOn ℂ F {ζ : ℂ | |ζ.re| < 3 / 8})
    (hcub : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → ‖F ζ‖ ≤ M3 * ‖ζ‖ ^ 3) :
    ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ 1 / 8 →
      ‖F ((τ : ℂ) * Complex.I)‖ ≤ M3 * |τ| ^ 3 ∧
      ‖deriv (fun t : ℝ => F ((t : ℂ) * Complex.I)) τ‖ ≤ (27 / 4 : ℝ) * M3 * |τ| ^ 2 ∧
      ‖deriv (deriv (fun t : ℝ => F ((t : ℂ) * Complex.I))) τ‖ ≤ 27 * M3 * |τ| := by
  intro τ hτ hτ8
  have hnorm : ‖(τ : ℂ) * Complex.I‖ = |τ| := by simp
  have hb0 : ‖F ((τ : ℂ) * Complex.I)‖ ≤ M3 * |τ| ^ 3 := by
    have := hcub ((τ : ℂ) * Complex.I) (by rw [hnorm]; linarith)
    rwa [hnorm] at this
  set r : ℝ := |τ| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hτ)
  have hU : IsOpen {ζ : ℂ | |ζ.re| < 3 / 8} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hball : closedBall ((τ : ℂ) * Complex.I) r ⊆ {ζ : ℂ | |ζ.re| < 3 / 8} := fun z hz => by
    have hz' : ‖z - (τ : ℂ) * Complex.I‖ ≤ r := by simpa [dist_eq_norm] using hz
    have hre : |z.re| ≤ r := by
      have : (z - (τ : ℂ) * Complex.I).re = z.re := by simp
      rw [← this]; exact (Complex.abs_re_le_norm _).trans hz'
    show |z.re| < 3 / 8
    exact lt_of_le_of_lt hre (by dsimp [r]; linarith)
  have hsphere : ∀ z ∈ sphere ((τ : ℂ) * Complex.I) r, ‖F z‖ ≤ (27 / 8 : ℝ) * M3 * |τ| ^ 3 := fun z hz => by
    have hz' : ‖z - (τ : ℂ) * Complex.I‖ = r := by simpa [mem_sphere_iff_norm] using hz
    have hzn : ‖z‖ ≤ 3 / 2 * |τ| := by
      calc ‖z‖ = ‖(z - (τ : ℂ) * Complex.I) + (τ : ℂ) * Complex.I‖ := by congr 1; ring
        _ ≤ ‖z - (τ : ℂ) * Complex.I‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = r + |τ| := by rw [hz', hnorm]
        _ = 3 / 2 * |τ| := by simp [r]; ring
    have hz14 : ‖z‖ ≤ 1 / 4 := by linarith
    calc ‖F z‖ ≤ M3 * ‖z‖ ^ 3 := hcub z hz14
      _ ≤ M3 * (3 / 2 * |τ|) ^ 3 := by gcongr
      _ = (27 / 8 : ℝ) * M3 * |τ| ^ 3 := by ring
  have hc := cauchy_deriv_two hr (hF.mono hball) hsphere
  have hmem : ∀ t : ℝ, 0 + (t : ℂ) * Complex.I ∈ {ζ : ℂ | |ζ.re| < 3 / 8} := fun t => by
    show |((0 : ℂ) + (t : ℂ) * Complex.I).re| < 3 / 8; simp
  obtain ⟨_, hd1, hd2⟩ := line_derivs hU hF 0 Complex.I (by simp) hmem τ
  simp only [zero_add] at hd1 hd2
  refine ⟨hb0, ?_, ?_⟩
  · rw [hd1]
    calc ‖deriv F ((τ : ℂ) * Complex.I)‖
        ≤ ((27 / 8 : ℝ) * M3 * |τ| ^ 3) / r := hc.1
      _ = (27 / 4 : ℝ) * M3 * |τ| ^ 2 := by
          dsimp [r]; have := (abs_pos.mpr hτ).ne'; field_simp; ring
  · rw [hd2]
    calc ‖deriv (deriv F) ((τ : ℂ) * Complex.I)‖
        ≤ 2 * ((27 / 8 : ℝ) * M3 * |τ| ^ 3) / r ^ 2 := hc.2
      _ = 27 * M3 * |τ| := by
          dsimp [r]; have := (abs_pos.mpr hτ).ne'; field_simp; ring

/-- Sharp `O(c⁻¹ |τ|^{3-k})` (`|τ| ≤ 1/8`) and `O(c⁻¹ (1 + |τ|))` (all `τ`) bounds for `(fctLeftTailK kind)`. -/
theorem fctLeftTail_deriv_boundsK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ 1 ≤ c₀ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      ContDiff ℝ 2 ((fctLeftTailK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c)) ∧
      (∀ τ : ℝ, |τ| ≤ 1 / 8 →
        ‖(fctLeftTailK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) τ‖ ≤ M * c⁻¹ * |τ| ^ 3 ∧
        ‖deriv ((fctLeftTailK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c)) τ‖ ≤ M * c⁻¹ * |τ| ^ 2 ∧
        ‖deriv (deriv ((fctLeftTailK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c))) τ‖ ≤ M * c⁻¹ * |τ|) ∧
      (∀ τ : ℝ,
        ‖(fctLeftTailK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) τ‖ ≤ M * c⁻¹ * (1 + |τ|) ∧
        ‖deriv ((fctLeftTailK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c)) τ‖ ≤ M * c⁻¹ ∧
        ‖deriv (deriv ((fctLeftTailK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c))) τ‖ ≤ M * c⁻¹) := by
  obtain ⟨Cdesc, c0Desc, hDesc⟩ := (fctDescent_uncondK kind) hK4 h
  obtain ⟨c0s, _, hSetup⟩ := (fctSplitting_setupK kind) hK4 ((fctDescent_uncondK kind) hK4 h)
  obtain ⟨Kβ, c0b, hKβ, hNb⟩ := (fct_Nc_beta_boundsK kind) hK4 ((fctDescent_uncondK kind) hK4 h)
  obtain ⟨K0, K1, K2, hK0, hK1, hK2, hCau⟩ :=
    fctCauchy_line_deriv_boundsK kind (σ := 7 / 16) (σζ := 0) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K3, hK30, hK3⟩ := fctCauchy_norm_le_cubicK kind (σ := 7 / 16) (by norm_num) le_rfl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C' : ℝ := |Cdesc| / Real.log 2
  have hC'0 : 0 ≤ C' := by positivity
  set M3_c : ℝ := 2 * K3 * C' + 64 * Kβ
  set Mg : ℝ := 2 * max K0 (max K1 K2) * C' + 4000 * Kβ
  set M : ℝ := max (27 * M3_c) Mg
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, max (max c0Desc c0s) (max c0b 1), hM0,
    le_max_of_le_right (le_max_right _ _), fun ε c hε hc => ?_⟩
  have hc1 : 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hcDesc := hDesc ε c hε (((le_max_left _ _).trans (le_max_left _ _)).trans hc)
  obtain ⟨hcpos, _, hDc, _, _, _⟩ :=
    hSetup ε c hε (((le_max_right _ _).trans (le_max_left _ _)).trans hc)
  obtain ⟨hNc_inv, hβ_c, _⟩ :=
    hNb ε c hε (((le_max_left _ _).trans (le_max_right _ _)).trans hc)
  set L1 := (fctWarpL1K kind) h ε c
  set α := (fctWarpAlphaK kind) h ε c
  set Nc := (fctNcCK kind) K4 ε c L1 α
  set β := (fctBetaCK kind) K4 ε c L1 α
  have hFc : ∀ y : ℝ, ‖(fctFintK kind) K4 ε c L1 α (((7 / 16 : ℝ) : ℂ) + y * Complex.I)‖ ≤ C' * c⁻¹ := fun y => by
    have hb := hcDesc (7 / 16) y (by norm_num) (by norm_num)
    have hly : 0 < Real.log (2 + |y|) := Real.log_pos (by linarith [abs_nonneg y])
    have hl : Real.log 2 ≤ Real.log (2 + |y|) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
    calc ‖(fctFintK kind) K4 ε c L1 α (((7 / 16 : ℝ) : ℂ) + y * Complex.I)‖
        ≤ Cdesc * c⁻¹ / Real.log (2 + |y|) := hb
      _ ≤ |Cdesc| * c⁻¹ / Real.log (2 + |y|) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hly.le
      _ ≤ |Cdesc| * c⁻¹ / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2_pos hl
      _ = C' * c⁻¹ := by simp only [C']; ring
  set U : Set ℂ := {ζ : ℂ | |ζ.re| < 3 / 8}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hC_hol : DifferentiableOn ℂ ((fctCauchyK kind) K4 ε c L1 α (7 / 16)) U :=
    (fctCauchy_differentiableOnK kind) hcpos hDc (by norm_num) le_rfl hFc hU fun w hw => by
      have hw' : |w.re| < 3 / 8 := hw
      have ha := abs_lt.mp hw'
      exact ⟨by linarith, by linarith⟩
  have hQ_hol : DifferentiableOn ℂ fctQ1 U :=
    fctQ1_differentiableOn_rhp.mono fun z hz => by
      have hz' : |z.re| < 3 / 8 := hz
      change -1 / 2 < z.re
      linarith [(abs_lt.mp hz').1]
  set G : ℂ → ℂ := fun ζ => -(Nc⁻¹ * (fctCauchyK kind) K4 ε c L1 α (7 / 16) ζ) + β * fctQ1 ζ
  have hG_hol : DifferentiableOn ℂ G U :=
    ((differentiableOn_const _).mul hC_hol).neg.add ((differentiableOn_const _).mul hQ_hol)
  have hG_eq : (fctLeftTailK kind) K4 ε c L1 α = fun t : ℝ => G ((t : ℂ) * Complex.I) := by
    funext t; unfold fctLeftTailK; simp only [G, div_eq_mul_inv]; ring
  have hmem : ∀ t : ℝ, 0 + (t : ℂ) * Complex.I ∈ U := fun t => by
    show |((0 : ℂ) + (t : ℂ) * Complex.I).re| < 3 / 8; simp
  have hC_cd : ContDiff ℝ 2 (fun t : ℝ => (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (t : ℂ) * Complex.I)) :=
    (line_derivs hU hC_hol 0 Complex.I (by simp) hmem 0).1
  have hQ_cd : ContDiff ℝ 2 (fun t : ℝ => fctQ1 ((0 : ℂ) + (t : ℂ) * Complex.I)) :=
    (line_derivs hU hQ_hol 0 Complex.I (by simp) hmem 0).1
  have hcd : ContDiff ℝ 2 ((fctLeftTailK kind) K4 ε c L1 α) := by
    rw [hG_eq]
    have : (fun t : ℝ => G ((t : ℂ) * Complex.I)) = fun t : ℝ =>
        -(Nc⁻¹ * (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (t : ℂ) * Complex.I)) +
          β * fctQ1 ((0 : ℂ) + (t : ℂ) * Complex.I) := funext fun t => by simp [G]
    rw [this]
    exact (contDiff_const.mul hC_cd).neg.add (contDiff_const.mul hQ_cd)
  have hG_cub : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → ‖G ζ‖ ≤ (M3_c * c⁻¹) * ‖ζ‖ ^ 3 := fun ζ hζ => by
    have hC3 := hK3 K4 ε c L1 α (C' * c⁻¹) (by positivity) hFc ζ hζ
    have hQ3 : ‖fctQ1 ζ‖ ≤ 64 * ‖ζ‖ ^ 3 := by
      unfold fctQ1
      have h1 : ‖1 - ζ‖ ≤ 5 / 4 := (norm_sub_le 1 ζ).trans (by norm_num; linarith)
      have h2 : 3 / 4 ≤ ‖ζ + 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-ζ)
        rw [norm_one, norm_neg, sub_neg_eq_add, add_comm] at this
        linarith
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
      have hn16 : ‖(16 : ℂ)‖ = 16 := by simp
      rw [hn16]
      calc 16 * ‖ζ‖ ^ 3 * ‖1 - ζ‖ / ‖ζ + 1‖ ^ 4
          ≤ 16 * ‖ζ‖ ^ 3 * (5 / 4) / (3 / 4) ^ 4 := by gcongr
        _ = (16 * (5 / 4) / (3 / 4) ^ 4) * ‖ζ‖ ^ 3 := by ring
        _ ≤ 64 * ‖ζ‖ ^ 3 := by gcongr; norm_num
    dsimp only [G]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul]
    calc ‖Nc⁻¹‖ * ‖(fctCauchyK kind) K4 ε c L1 α (7 / 16) ζ‖ + ‖β‖ * ‖fctQ1 ζ‖
        ≤ 2 * (K3 * (C' * c⁻¹) * ‖ζ‖ ^ 3) + (Kβ * c⁻¹) * (64 * ‖ζ‖ ^ 3) :=
          add_le_add (mul_le_mul hNc_inv hC3 (norm_nonneg _) (by positivity))
            (mul_le_mul hβ_c hQ3 (norm_nonneg _) (by positivity))
      _ = (M3_c * c⁻¹) * ‖ζ‖ ^ 3 := by simp only [M3_c]; ring
  have hsmall_nz := hol_cubic_edge_deriv_on_eighth (M3 := M3_c * c⁻¹) (by positivity) hG_hol hG_cub
  have hG0 : (fctLeftTailK kind) K4 ε c L1 α 0 = 0 := by
    rw [hG_eq]; exact norm_le_zero_iff.mp (by simpa using hG_cub 0 (by norm_num))
  have hG1_0 : deriv ((fctLeftTailK kind) K4 ε c L1 α) 0 = 0 := by
    have hcont : Continuous (deriv ((fctLeftTailK kind) K4 ε c L1 α)) :=
      hcd.continuous_deriv (by norm_num)
    have htend : Tendsto (deriv ((fctLeftTailK kind) K4 ε c L1 α)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (g := fun t : ℝ => (27 / 4 : ℝ) * (M3_c * c⁻¹) * |t| ^ 2)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-(1 / 8 : ℝ)) < 0)
            (by norm_num : (0 : ℝ) < 1 / 8)), self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
        have hab : |t| ≤ 1 / 8 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        have hb := (hsmall_nz t hne hab).2.1
        rwa [← hG_eq] at hb
      · have hlim : Tendsto (fun t : ℝ => (27 / 4 : ℝ) * (M3_c * c⁻¹) * |t| ^ 2) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => (27 / 4 : ℝ) * (M3_c * c⁻¹) * |t| ^ 2) := by fun_prop
          convert hc.tendsto 0 using 2; simp
        exact hlim.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) htend
  have hG2_0 : deriv (deriv ((fctLeftTailK kind) K4 ε c L1 α)) 0 = 0 := by
    have hcont : Continuous (deriv (deriv ((fctLeftTailK kind) K4 ε c L1 α))) :=
      (hcd.iterate_deriv' 1 1).continuous_deriv (by norm_num)
    have htend : Tendsto (deriv (deriv ((fctLeftTailK kind) K4 ε c L1 α))) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (g := fun t : ℝ => 27 * (M3_c * c⁻¹) * |t|)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-(1 / 8 : ℝ)) < 0)
            (by norm_num : (0 : ℝ) < 1 / 8)), self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
        have hab : |t| ≤ 1 / 8 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        have hb := (hsmall_nz t hne hab).2.2
        rwa [← hG_eq] at hb
      · have hlim : Tendsto (fun t : ℝ => 27 * (M3_c * c⁻¹) * |t|) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => 27 * (M3_c * c⁻¹) * |t|) := by fun_prop
          convert hc.tendsto 0 using 2; simp
        exact hlim.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) htend
  refine ⟨hcd, fun τ hτ => ?_, fun τ => ?_⟩
  · by_cases h0 : τ = 0
    · subst h0; simp [hG0, hG1_0, hG2_0]
    · obtain ⟨hb0, hb1, hb2⟩ := hsmall_nz τ h0 hτ
      have hb0' : ‖(fctLeftTailK kind) K4 ε c L1 α τ‖ ≤ M3_c * c⁻¹ * |τ| ^ 3 := by
        rw [hG_eq]; exact hb0
      rw [← hG_eq] at hb1 hb2
      have hM3_le : 27 * M3_c ≤ M := le_max_left _ _
      refine ⟨hb0'.trans ?_, hb1.trans ?_, hb2.trans ?_⟩
      · have : M3_c ≤ M := by linarith [show 0 ≤ M3_c by positivity]
        gcongr
      · have : 27 / 4 * M3_c ≤ M := by linarith [show 0 ≤ M3_c by positivity]
        calc 27 / 4 * (M3_c * c⁻¹) * |τ| ^ 2 = (27 / 4 * M3_c) * c⁻¹ * |τ| ^ 2 := by ring
          _ ≤ M * c⁻¹ * |τ| ^ 2 := by gcongr
      · calc 27 * (M3_c * c⁻¹) * |τ| = (27 * M3_c) * c⁻¹ * |τ| := by ring
          _ ≤ M * c⁻¹ * |τ| := by gcongr
  · obtain ⟨_, hC_d1, hC_d2⟩ := line_derivs hU hC_hol 0 Complex.I (by simp) hmem τ
    obtain ⟨_, hQ_d1, hQ_d2⟩ := line_derivs hU hQ_hol 0 Complex.I (by simp) hmem τ
    have hCau_bd := hCau K4 ε c L1 α (C' * c⁻¹) hcpos hDc (by positivity) hFc τ
    dsimp only at hCau_bd
    simp only [Complex.ofReal_zero, zero_add] at hCau_bd
    have hQ_bd := fctQ1_deriv_bounds (ζ := (τ : ℂ) * Complex.I) (by simp)
    have hK0le : K0 ≤ max K0 (max K1 K2) := le_max_left _ _
    have hK1le : K1 ≤ max K0 (max K1 K2) := (le_max_left _ _).trans (le_max_right _ _)
    have hK2le : K2 ≤ max K0 (max K1 K2) := (le_max_right _ _).trans (le_max_right _ _)
    have hMg_le : Mg ≤ M := le_max_right _ _
    have hfn_c : (fctLeftTailK kind) K4 ε c L1 α = fun t : ℝ =>
        -(Nc⁻¹ * (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (t : ℂ) * Complex.I)) +
          β * fctQ1 ((0 : ℂ) + (t : ℂ) * Complex.I) := by
      funext t; unfold fctLeftTailK; simp [div_eq_mul_inv]; ring
    have hd1_eq : ∀ t : ℝ, deriv ((fctLeftTailK kind) K4 ε c L1 α) t =
        -(Nc⁻¹ * deriv (fun s : ℝ => (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (s : ℂ) * Complex.I)) t) +
          β * deriv (fun s : ℝ => fctQ1 ((0 : ℂ) + (s : ℂ) * Complex.I)) t := fun t => by
      rw [hfn_c]
      have h1 : DifferentiableAt ℝ
          (fun s : ℝ => (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (s : ℂ) * Complex.I)) t :=
        (hC_cd.differentiable (by norm_num)) t
      have h2 : DifferentiableAt ℝ (fun s : ℝ => fctQ1 ((0 : ℂ) + (s : ℂ) * Complex.I)) t :=
        (hQ_cd.differentiable (by norm_num)) t
      exact (((h1.hasDerivAt.const_mul Nc⁻¹).neg).add (h2.hasDerivAt.const_mul β)).deriv
    have hd2_eq : deriv (deriv ((fctLeftTailK kind) K4 ε c L1 α)) τ =
        -(Nc⁻¹ * deriv (deriv (fun s : ℝ =>
            (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (s : ℂ) * Complex.I))) τ) +
          β * deriv (deriv (fun s : ℝ => fctQ1 ((0 : ℂ) + (s : ℂ) * Complex.I))) τ := by
      rw [funext hd1_eq]
      have hC1 : ContDiff ℝ 1
          (deriv (fun s : ℝ => (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (s : ℂ) * Complex.I))) :=
        hC_cd.iterate_deriv' 1 1
      have hQ1 : ContDiff ℝ 1 (deriv (fun s : ℝ => fctQ1 ((0 : ℂ) + (s : ℂ) * Complex.I))) :=
        hQ_cd.iterate_deriv' 1 1
      have h1 : DifferentiableAt ℝ
          (deriv (fun s : ℝ => (fctCauchyK kind) K4 ε c L1 α (7 / 16) ((0 : ℂ) + (s : ℂ) * Complex.I))) τ :=
        (hC1.differentiable one_ne_zero) τ
      have h2 : DifferentiableAt ℝ (deriv (fun s : ℝ => fctQ1 ((0 : ℂ) + (s : ℂ) * Complex.I))) τ :=
        (hQ1.differentiable one_ne_zero) τ
      exact (((h1.hasDerivAt.const_mul Nc⁻¹).neg).add (h2.hasDerivAt.const_mul β)).deriv
    refine ⟨?_, ?_, ?_⟩
    · unfold fctLeftTailK
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, div_eq_mul_inv, norm_mul, norm_mul]
      have hq1_le : ‖fctQ1 ((τ : ℂ) * Complex.I)‖ ≤ 4000 * (1 + |τ|) :=
        hQ_bd.1.trans (by nlinarith [abs_nonneg τ])
      calc ‖(fctCauchyK kind) K4 ε c L1 α (7 / 16) ((τ : ℂ) * Complex.I)‖ * ‖Nc⁻¹‖ +
            ‖β‖ * ‖fctQ1 ((τ : ℂ) * Complex.I)‖
          ≤ (K0 * (C' * c⁻¹) * (1 + |τ|)) * 2 + (Kβ * c⁻¹) * (4000 * (1 + |τ|)) :=
            add_le_add (mul_le_mul hCau_bd.1 hNc_inv (norm_nonneg _) (by positivity))
              (mul_le_mul hβ_c hq1_le (norm_nonneg _) (by positivity))
        _ = (2 * K0 * C' + 4000 * Kβ) * c⁻¹ * (1 + |τ|) := by ring
        _ ≤ Mg * c⁻¹ * (1 + |τ|) := by simp only [Mg]; gcongr
        _ ≤ M * c⁻¹ * (1 + |τ|) := by gcongr
    · rw [hd1_eq τ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul, hC_d1, hQ_d1]
      simp only [zero_add]
      calc ‖Nc⁻¹‖ * ‖deriv ((fctCauchyK kind) K4 ε c L1 α (7 / 16)) ((τ : ℂ) * Complex.I)‖ +
            ‖β‖ * ‖deriv fctQ1 ((τ : ℂ) * Complex.I)‖
          ≤ 2 * (K1 * (C' * c⁻¹)) + (Kβ * c⁻¹) * 4000 :=
            add_le_add (mul_le_mul hNc_inv hCau_bd.2.1 (norm_nonneg _) (by positivity))
              (mul_le_mul hβ_c hQ_bd.2.1 (norm_nonneg _) (by positivity))
        _ = (2 * K1 * C' + 4000 * Kβ) * c⁻¹ := by ring
        _ ≤ Mg * c⁻¹ := by simp only [Mg]; gcongr
        _ ≤ M * c⁻¹ := by gcongr
    · rw [hd2_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul, hC_d2, hQ_d2]
      simp only [zero_add]
      calc ‖Nc⁻¹‖ * ‖deriv (deriv ((fctCauchyK kind) K4 ε c L1 α (7 / 16))) ((τ : ℂ) * Complex.I)‖ +
            ‖β‖ * ‖deriv (deriv fctQ1) ((τ : ℂ) * Complex.I)‖
          ≤ 2 * (K2 * (C' * c⁻¹)) + (Kβ * c⁻¹) * 4000 :=
            add_le_add (mul_le_mul hNc_inv hCau_bd.2.2 (norm_nonneg _) (by positivity))
              (mul_le_mul hβ_c hQ_bd.2.2 (norm_nonneg _) (by positivity))
        _ = (2 * K2 * C' + 4000 * Kβ) * c⁻¹ := by ring
        _ ≤ Mg * c⁻¹ := by simp only [Mg]; gcongr
        _ ≤ M * c⁻¹ := by gcongr

/-! ### 4. Shared `D * ctHG` and `c K₀ Ψ_c` bounds on the left edge -/

end FormalResearch.SignUncertainty

/-- info: 'FormalResearch.SignUncertainty.fctLeftTail_deriv_boundsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctLeftTail_deriv_boundsK
