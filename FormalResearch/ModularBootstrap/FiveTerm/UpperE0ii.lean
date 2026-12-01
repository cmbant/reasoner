module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Split
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-!
# FIVE-U package E0ii': phase closeness on the complex disc

`theorem e0ii' : E0ii'`.  Every holomorphic `Ψ_c` on `ball 0 τ_0` with real trace `psiDelta δ` agrees with the candidate `psiHol δ` on the
common disc (identity theorem: the real trace on `(0, ρ₀)` is `psiDelta_pos`), and `psiHol δ = -ψ_0(-τ) + E_δ`, so
`ψ̃(a) - ψ_0(a) = -K E_δ(-a/K)` with `‖E_δ‖ ≤ C δ` (`Edel_bound`).  Class: proved.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

lemma virPsi_zero_eq (a : ℂ) : virPsi 0 a = (psiKtip : ℂ) * virasoroPsiEps 0 (a / (psiKtip : ℂ)) := by
  unfold virPsi
  rw [Real.zero_rpow (by norm_num)]
  have : (((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip : ℝ) : ℂ) = (psiKtip : ℂ) := rfl
  rw [this]
  have hK : psiKtip ≠ 0 := by unfold psiKtip; have := betaTip_pos; positivity
  push_cast
  congr 2
  unfold psiKtip
  push_cast
  ring

lemma psiKtip_pos : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity

/-- Identity theorem: `Ψ_c = psiHol δ` on the common disc. -/
lemma eqOn_psiHol {δ ρ0 MY τ0 : ℝ} (h : Rad ρ0 MY) (hτ0 : 0 < τ0) {Ψc : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0)) (hreal : ∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    EqOn Ψc (psiHol δ) (ball (0 : ℂ) (min τ0 ρ0)) := by
  have hm : 0 < min τ0 ρ0 := lt_min hτ0 h.pos
  have hf : AnalyticOnNhd ℂ Ψc (ball (0 : ℂ) (min τ0 ρ0)) :=
    (hd.mono (ball_subset_ball (min_le_left _ _))).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ (psiHol δ) (ball (0 : ℂ) (min τ0 ρ0)) :=
    ((psiHol_differentiableOn hδ0.le hδ1.le h).mono (ball_subset_ball (min_le_right _ _))).analyticOnNhd isOpen_ball
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected (mem_ball_self hm) ?_
  have h1 : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simpa using ne_of_gt ha
  refine h1.frequently ?_
  have : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), Ψc (a : ℂ) = psiHol δ (a : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hm] with a ha
    have hτ : |a| < τ0 := by rw [abs_of_pos ha.1]; exact ha.2.trans_le (min_le_left _ _)
    have hρ : a < ρ0 := ha.2.trans_le (min_le_right _ _)
    rw [hreal a hτ, psiHol_real h (by rw [abs_of_pos ha.1]; exact hρ.le), psiDelta_pos h ha.1 hρ]
  exact this.frequently

/-- **`E0ii'`**: `‖ψ̃ - ψ_0‖ ≤ C δ` on `ball 0 (K min(τ_0, τ_1))` for every holomorphic `Ψ_c` with real trace `psiDelta δ`.  Class: proved. -/
theorem e0ii' : E0ii' := by
  obtain ⟨ρ0, MY, hρ0, -, hY, hMY, hbd, hw, hw16⟩ := radius_exists 1 one_pos
  have h : Rad ρ0 MY := ⟨hρ0, hY, hbd, hMY, hw, hw16⟩
  have hK := psiKtip_pos
  have hC := tipC_pos
  refine ⟨ρ0, psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) + 1, h.pos, by
    have : 0 ≤ psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) :=
      mul_nonneg hK.le (div_nonneg (Real.rpow_nonneg hMY.le _) hC.le)
    linarith, fun δ hδ0 hδ4 τ0 Ψc hτ0 hd hreal a ha => ?_⟩
  have hδ1 : δ < 1 := by linarith
  have hEq := eqOn_psiHol h hτ0 hd hreal hδ0 hδ1
  set z : ℂ := -a / (psiKtip : ℂ) with hz
  have hzn : ‖z‖ < min τ0 ρ0 := by
    rw [hz, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hK.le, div_lt_iff₀ hK]
    have := mem_ball_zero_iff.mp ha
    linarith
  have hzmem : z ∈ ball (0 : ℂ) (min τ0 ρ0) := mem_ball_zero_iff.mpr hzn
  have hzρ : ‖z‖ ≤ ρ0 := hzn.le.trans (min_le_right _ _) |>.trans le_rfl
  have hsplit := psiHol_split (δ := δ) h hzρ
  have hneg : -z = a / (psiKtip : ℂ) := by rw [hz]; ring
  unfold psiTilde
  rw [← hz, hEq hzmem, hsplit, hneg, virPsi_zero_eq]
  have e : -(psiKtip : ℂ) * (-virasoroPsiEps 0 (a / (psiKtip : ℂ)) + Edel δ z) - (psiKtip : ℂ) * virasoroPsiEps 0 (a / (psiKtip : ℂ)) =
      -((psiKtip : ℂ) * Edel δ z) := by ring
  rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.le]
  have hE := Edel_bound hδ0.le hδ1.le h hzρ
  calc psiKtip * ‖Edel δ z‖ ≤ psiKtip * (MY ^ (1 / 2 : ℝ) / tipC * δ) := mul_le_mul_of_nonneg_left hE hK.le
    _ = psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) * δ := by ring
    _ ≤ (psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0ii'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e0ii'

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
