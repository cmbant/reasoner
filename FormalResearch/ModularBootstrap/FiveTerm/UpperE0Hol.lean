module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Arc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLinkNeg

/-!
# FIVE-U package E0: the holomorphic candidate `Ψ_hol`

With the tip-chart data `psiBase = (Y_0, T_out, ...)` (`y² = τ Y_0(τ)` on the slit band, `y T_out(y²) = θ_out(y)`), the
slit phase factors as `δφ_δ(x(τ))/(3π k_tip √τ) = -√(Y_0(τ)) (T_out(w) + A_δ(w)/2)/(3π k_tip)`, `w = τ Y_0(τ)`, and the right
side is holomorphic near `τ = 0`.  This file defines it (`psiHol`), chooses the radius, and proves holomorphy and the uniform bound.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- `3π k_tip`. -/
noncomputable def tipC : ℝ := 3 * π * kTip

lemma tipC_pos : 0 < tipC := by unfold tipC; have := kTip_pos; positivity

/-- The holomorphic candidate for `Ψ_δ`, `w = τ Y_0(τ)`. -/
noncomputable def psiHol (δ : ℝ) (τ : ℂ) : ℂ :=
  -(psiBase.Y0 τ ^ ((1 / 2 : ℝ) : ℂ)) / (tipC : ℂ) *
    (psiBase.Tout (τ * psiBase.Y0 τ) + aArc δ (τ * psiBase.Y0 τ) / 2)

/-- A radius `ρ₀` and a bound `M_Y` for `Y_0` with `ρ₀ M_Y` small: the disc where everything below happens. -/
lemma radius_exists (ρmax : ℝ) (hρmax : 0 < ρmax) : ∃ ρ0 MY : ℝ, 0 < ρ0 ∧ ρ0 ≤ ρmax ∧ ρ0 < psiBase.rY ∧ 0 < MY ∧
    (∀ τ : ℂ, ‖τ‖ ≤ ρ0 → ‖psiBase.Y0 τ‖ ≤ MY) ∧ ρ0 * MY ≤ psiBase.yTout ^ 2 / 2 ∧ ρ0 * MY ≤ 1 / 16 := by
  have hrY := psiBase.hrY_pos
  have hcomp : IsCompact (closedBall (0 : ℂ) (psiBase.rY / 2)) := isCompact_closedBall _ _
  have hcont : ContinuousOn psiBase.Y0 (closedBall (0 : ℂ) (psiBase.rY / 2)) :=
    psiBase.hY0_diff.continuousOn.mono (closedBall_subset_ball (by linarith))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  set MY : ℝ := max M 1 with hMY
  have hMY0 : 0 < MY := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hy := psiBase.hyTout_pos
  refine ⟨min (psiBase.rY / 2) (min ρmax (min (psiBase.yTout ^ 2 / (2 * MY)) (1 / (16 * MY)))), MY,
    lt_min (by linarith) (lt_min hρmax (lt_min (by positivity) (by positivity))),
    (min_le_right _ _).trans ((min_le_left _ _)), (min_le_left _ _).trans_lt (by linarith), hMY0, ?_, ?_, ?_⟩
  · intro τ hτ
    have : ‖τ‖ ≤ psiBase.rY / 2 := hτ.trans (min_le_left _ _)
    exact (hM τ (mem_closedBall_zero_iff.mpr this)).trans (le_max_left _ _)
  · have h1 : min (psiBase.rY / 2) (min ρmax (min (psiBase.yTout ^ 2 / (2 * MY)) (1 / (16 * MY)))) ≤
        psiBase.yTout ^ 2 / (2 * MY) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc _ ≤ psiBase.yTout ^ 2 / (2 * MY) * MY := mul_le_mul_of_nonneg_right h1 hMY0.le
      _ = psiBase.yTout ^ 2 / 2 := by field_simp
  · have h1 : min (psiBase.rY / 2) (min ρmax (min (psiBase.yTout ^ 2 / (2 * MY)) (1 / (16 * MY)))) ≤
        1 / (16 * MY) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc _ ≤ 1 / (16 * MY) * MY := mul_le_mul_of_nonneg_right h1 hMY0.le
      _ = 1 / 16 := by field_simp

/-- The ambient assumptions on a radius. -/
structure Rad (ρ0 MY : ℝ) : Prop where
  pos : 0 < ρ0
  ltY : ρ0 < psiBase.rY
  hY : ∀ τ : ℂ, ‖τ‖ ≤ ρ0 → ‖psiBase.Y0 τ‖ ≤ MY
  hMY : 0 < MY
  hw : ρ0 * MY ≤ psiBase.yTout ^ 2 / 2
  hw16 : ρ0 * MY ≤ 1 / 16

lemma Rad.norm_w {ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ0) :
    ‖τ * psiBase.Y0 τ‖ ≤ psiBase.yTout ^ 2 / 2 ∧ ‖τ * psiBase.Y0 τ‖ ≤ 1 / 16 := by
  have h1 : ‖τ * psiBase.Y0 τ‖ ≤ ρ0 * MY := by
    rw [norm_mul]
    exact mul_le_mul hτ (h.hY τ hτ) (norm_nonneg _) h.pos.le
  exact ⟨h1.trans h.hw, h1.trans h.hw16⟩

lemma Rad.w_lt_rTout {ρ0 MY : ℝ} (h : Rad ρ0 MY) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ0) :
    ‖τ * psiBase.Y0 τ‖ ≤ psiBase.rTout / 8 := by
  have := (h.norm_w hτ).1
  have h2 := psiBase.hy2_le
  linarith

lemma psiHol_differentiableOn {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY) :
    DifferentiableOn ℂ (psiHol δ) (ball (0 : ℂ) ρ0) := by
  intro τ hτ
  have hτn : ‖τ‖ < ρ0 := mem_ball_zero_iff.mp hτ
  have hτY : τ ∈ ball (0 : ℂ) psiBase.rY := by
    rw [mem_ball_zero_iff]; exact hτn.trans h.ltY
  have hY : DifferentiableAt ℂ psiBase.Y0 τ := psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds hτY)
  have hsl : psiBase.Y0 τ ∈ Complex.slitPlane := (psiBase.hY0_pos τ hτY).2
  have hw : DifferentiableAt ℂ (fun τ => τ * psiBase.Y0 τ) τ := differentiableAt_id.mul hY
  have hT : DifferentiableAt ℂ psiBase.Tout (τ * psiBase.Y0 τ) := by
    apply psiBase.hTout_diff.differentiableAt (isOpen_ball.mem_nhds _)
    rw [mem_ball_zero_iff]
    have := h.w_lt_rTout hτn.le
    have := psiBase.hrTout_pos
    linarith
  have hA : DifferentiableAt ℂ (aArc δ) (τ * psiBase.Y0 τ) :=
    aArc_hasDerivAt hδ0 hδ1 (by have := (h.norm_w hτn.le).2; linarith)
  unfold psiHol
  exact ((((hY.cpow_const hsl).neg).div_const _).mul ((hT.comp τ hw).add ((hA.comp τ hw).div_const 2))
    ).differentiableWithinAt

/-- The uniform bound. -/
lemma psiHol_bound {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ0) :
    ‖psiHol δ τ‖ ≤ MY ^ (1 / 2 : ℝ) * (psiBase.Mout + 1) / tipC := by
  have hτY : τ ∈ ball (0 : ℂ) psiBase.rY := by
    rw [mem_ball_zero_iff]; exact hτ.trans_lt h.ltY
  have hY0 : psiBase.Y0 τ ≠ 0 := (psiBase.hY0_pos τ hτY).2 |> Complex.slitPlane_ne_zero
  unfold psiHol
  rw [norm_mul, norm_div, norm_neg, Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg tipC_pos.le]
  have h1 : ‖psiBase.Y0 τ‖ ^ (1 / 2 : ℝ) ≤ MY ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (h.hY τ hτ) (by norm_num)
  have hw := h.norm_w hτ
  have hT : ‖psiBase.Tout (τ * psiBase.Y0 τ)‖ ≤ psiBase.Mout := by
    refine (psiBase.hTout_bd _ (mem_closedBall_zero_iff.mpr ?_)).1
    have := hw.1
    have h2 := psiBase.hy2_le
    have := psiBase.hrTout_pos
    linarith
  have hA : ‖aArc δ (τ * psiBase.Y0 τ)‖ ≤ 2 := by
    have := aArc_norm_le hδ0 hδ1 (ρ := 1 / 16) hw.2 (by norm_num)
    have h3 : δ / (1 - 1 / 16) ≤ 16 / 15 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have h2 : ‖psiBase.Tout (τ * psiBase.Y0 τ) + aArc δ (τ * psiBase.Y0 τ) / 2‖ ≤ psiBase.Mout + 1 := by
    calc _ ≤ ‖psiBase.Tout (τ * psiBase.Y0 τ)‖ + ‖aArc δ (τ * psiBase.Y0 τ) / 2‖ := norm_add_le _ _
      _ ≤ psiBase.Mout + 1 := by
        rw [norm_div]; norm_num
        linarith
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right tipC_pos]
  exact mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg h.hMY.le _)

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
