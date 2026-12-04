module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Ext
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
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The `δ = 0` saddle-linear phase `ψ_0^{(D)}(a) = K · D.psi0(a / K)` (`K = 2^{2/3} β_tip`),
agreeing locally with `virPsi 0` at Virasoro. -/
noncomputable def psi0SaddleOf (D : OuterTipDatum) (a : ℂ) : ℂ :=
  (psiKtip : ℂ) * D.psi0 (a / (psiKtip : ℂ))

/-- Parametrised `E0ii'` contract over `D : OuterTipDatum`: phase closeness
`‖ψ̃ - ψ_0^{(D)}‖ ≤ C δ` on `ball 0 (K min(τ_0, τ_1))`. -/
def E0ii'Of (D : OuterTipDatum) : Prop :=
  ∃ τ1 C : ℝ, 0 < τ1 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ (τ0 : ℝ) (Ψc : ℂ → ℂ), 0 < τ0 →
    DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) → (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDeltaOf D δ τ : ℂ)) →
    ∀ a ∈ ball (0 : ℂ) (psiKtip * min τ0 τ1), ‖psiTilde psiKtip Ψc a - psi0SaddleOf D a‖ ≤ C * δ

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

/-- Identity theorem over `D : OuterTipDatum`: `Ψ_c = psiHolOf D δ` on the common disc. -/
lemma eqOn_psiHolOf (D : OuterTipDatum) {δ ρ0 MY τ0 : ℝ} (h : RadOf D ρ0 MY) (hτ0 : 0 < τ0) {Ψc : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0)) (hreal : ∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDeltaOf D δ τ : ℂ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    EqOn Ψc (psiHolOf D δ) (ball (0 : ℂ) (min τ0 ρ0)) := by
  have hm : 0 < min τ0 ρ0 := lt_min hτ0 h.pos
  have hf : AnalyticOnNhd ℂ Ψc (ball (0 : ℂ) (min τ0 ρ0)) :=
    (hd.mono (ball_subset_ball (min_le_left _ _))).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ (psiHolOf D δ) (ball (0 : ℂ) (min τ0 ρ0)) :=
    ((psiHolOf_differentiableOn D hδ0.le hδ1.le h).mono (ball_subset_ball (min_le_right _ _))).analyticOnNhd isOpen_ball
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected (mem_ball_self hm) ?_
  have h1 : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simpa using ne_of_gt ha
  refine h1.frequently ?_
  have : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), Ψc (a : ℂ) = psiHolOf D δ (a : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hm] with a ha
    have hτ : |a| < τ0 := by rw [abs_of_pos ha.1]; exact ha.2.trans_le (min_le_left _ _)
    have hρ : a < ρ0 := ha.2.trans_le (min_le_right _ _)
    rw [hreal a hτ, psiHolOf_real D h (by rw [abs_of_pos ha.1]; exact hρ.le), psiDeltaOf_pos D h ha.1 hρ]
  exact this.frequently

/-- **`E0ii'Of D` for any `D : OuterTipDatum`**: `‖ψ̃ - ψ_0^{(D)}‖ ≤ C δ` on `ball 0 (K min(τ_0, τ_1))`. -/
theorem e0ii'Of (D : OuterTipDatum) : E0ii'Of D := by
  obtain ⟨ρ0, MY, hρ0, -, hY, hMY, hbd, hw, hw16⟩ := radius_existsOf D 1 one_pos
  have h : RadOf D ρ0 MY := ⟨hρ0, hY, hbd, hMY, hw, hw16⟩
  have hK := psiKtip_pos
  have hC := tipC_pos
  refine ⟨ρ0, psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) + 1, h.pos, by
    have : 0 ≤ psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) :=
      mul_nonneg hK.le (div_nonneg (Real.rpow_nonneg hMY.le _) hC.le)
    linarith, fun δ hδ0 hδ4 τ0 Ψc hτ0 hd hreal a ha => ?_⟩
  have hδ1 : δ < 1 := by linarith
  have hEq := eqOn_psiHolOf D h hτ0 hd hreal hδ0 hδ1
  set z : ℂ := -a / (psiKtip : ℂ) with hz
  have hzn : ‖z‖ < min τ0 ρ0 := by
    rw [hz, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hK.le, div_lt_iff₀ hK]
    have := mem_ball_zero_iff.mp ha
    linarith
  have hzmem : z ∈ ball (0 : ℂ) (min τ0 ρ0) := mem_ball_zero_iff.mpr hzn
  have hzρ : ‖z‖ ≤ ρ0 := hzn.le.trans (min_le_right _ _)
  have hsplit := psiHolOf_split D δ z
  have hneg : -z = a / (psiKtip : ℂ) := by rw [hz]; ring
  unfold psiTilde psi0SaddleOf
  rw [← hz, hEq hzmem, hsplit, hneg]
  have e : -(psiKtip : ℂ) * (-D.psi0 (a / (psiKtip : ℂ)) + Edel δ z) - (psiKtip : ℂ) * D.psi0 (a / (psiKtip : ℂ)) =
      -((psiKtip : ℂ) * Edel δ z) := by ring
  rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.le]
  have hE := Edel_boundOf hδ0.le hδ1.le h hzρ
  calc psiKtip * ‖Edel δ z‖ ≤ psiKtip * (MY ^ (1 / 2 : ℝ) / tipC * δ) := mul_le_mul_of_nonneg_left hE hK.le
    _ = psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) * δ := by ring
    _ ≤ (psiKtip * (MY ^ (1 / 2 : ℝ) / tipC) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le

/-- **`E0ii'`**: `‖ψ̃ - ψ_0‖ ≤ C δ` on `ball 0 (K min(τ_0, τ_1))` for every holomorphic `Ψ_c` with real trace `psiDelta δ`.  Class: proved. -/
theorem e0ii' : E0ii' := by
  obtain ⟨τ1, C, hτ1, hC, H⟩ := e0ii'Of virasoroOuterTipDatum
  obtain ⟨ρeq, hρeq, heq⟩ := psiDeltaOf_virasoro_eq_near
  obtain ⟨rψ, hrψ, hψeq⟩ := virasoroOuterTipDatum_psi0_eq
  have hK := psiKtip_pos
  refine ⟨min τ1 (min ρeq rψ), C, lt_min hτ1 (lt_min hρeq hrψ), hC,
    fun δ hδ0 hδ4 τ0 Ψc hτ0 hd hreal a ha => ?_⟩
  set τ0' : ℝ := min τ0 ρeq
  have hτ0' : 0 < τ0' := lt_min hτ0 hρeq
  have hd' : DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0') := hd.mono (ball_subset_ball (min_le_left _ _))
  have hreal' : ∀ τ : ℝ, |τ| < τ0' → Ψc (τ : ℂ) = (psiDeltaOf virasoroOuterTipDatum δ τ : ℂ) := by
    intro τ hτ
    rw [hreal τ (hτ.trans_le (min_le_left _ _)), heq δ τ (hτ.trans_le (min_le_right _ _))]
  have ha_in : a ∈ ball (0 : ℂ) (psiKtip * min τ0' τ1) := by
    rw [mem_ball_zero_iff] at ha ⊢
    refine ha.trans_le (mul_le_mul_of_nonneg_left ?_ hK.le)
    refine le_min ?_ ?_
    · exact le_min (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans (min_le_left _ _)
  have ha_rψ : a / (psiKtip : ℂ) ∈ ball (0 : ℂ) rψ := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hK.le, div_lt_iff₀ hK]
    rw [mem_ball_zero_iff] at ha
    have hle : min τ0 (min τ1 (min ρeq rψ)) ≤ rψ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖a‖ < psiKtip * min τ0 (min τ1 (min ρeq rψ)) := ha
      _ ≤ psiKtip * rψ := mul_le_mul_of_nonneg_left hle hK.le
      _ = rψ * psiKtip := mul_comm _ _
  have h0 := H δ hδ0 hδ4 τ0' Ψc hτ0' hd' hreal' a ha_in
  have hvir : psi0SaddleOf virasoroOuterTipDatum a = virPsi 0 a := by
    rw [virPsi_zero_eq]; unfold psi0SaddleOf; rw [hψeq _ ha_rψ]
  rwa [hvir] at h0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0ii'Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e0ii'Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0ii'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e0ii'

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
