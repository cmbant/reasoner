module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Wred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Shell

/-!
# FIVE-U package E7, part 43: interval integrability of the `E7` integrand

For a continuous `Ξ`, the integrand `‖W(-κ σ̂)‖ |Ξ - Ξ(ξ_*)| σ̂'` of the integral clause of `E7` is continuous on the window
(`σ̂' = τ̂'/λ` is Lipschitz by `tauHat_lip`, `W` is entire), hence interval integrable (`e7_hint`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

lemma continuous_Wtip (P : UpperParams) (c d : ℝ) : Continuous (Wtip P c d) := by
  have hWd : Differentiable ℂ (airyWindowProd 1 (airyZero 1 - d) (uSite P.toCutoffParams c) (epsU P c)) :=
    airyWindowProd_differentiable 1 le_rfl _ _ _ (wtip_tail_hyp P c)
  exact hWd.continuous

/-- `σ̂` is `C¹` on `[ξ_* - ρ, ξ_* + 2]` (`τ̂'` is Lipschitz there). -/
theorem sigmaHat_c1_window (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ContinuousOn (sigmaHat P c) (Icc (xiStar - ρ) (xiStar + 2)) ∧
      ContinuousOn (deriv (sigmaHat P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lip P
  refine ⟨ρ, c1, hρ, hρξ, hc1, fun c hc => ⟨?_, ?_⟩⟩
  · intro t ht
    exact ((h c hc t ht).1.div_const (lam c)).continuousAt.continuousWithinAt
  · have hd : ∀ t, deriv (sigmaHat P c) t = deriv (tauHat P c) t / lam c := fun t => by
      unfold sigmaHat; exact deriv_div_const _
    have hlip : LipschitzOnWith ⟨M, hM.le⟩ (deriv (tauHat P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (h c hc t ht).2.2 s hs
    have hc2 : ContinuousOn (deriv (tauHat P c)) (Icc (xiStar - ρ) (xiStar + 2)) := hlip.continuousOn
    rw [continuousOn_congr (fun t _ => hd t)]
    exact hc2.div_const _

/-- **Interval integrability** of the integrand of the integral clause of `E7`, for any continuous `Ξ`. -/
theorem e7_hint (P : UpperParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c d : ℝ, c1 ≤ c →
    ∀ (Xi : ℝ → ℝ), Continuous Xi → ∀ lo X : ℝ, xiStar - ρ ≤ lo → lo ≤ X → X ≤ xiStar + 2 →
    IntervalIntegrable (fun x =>
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x) volume lo X := by
  obtain ⟨ρ, c1, hρ, hρξ, hc1, h⟩ := sigmaHat_c1_window P.toCutoffParams
  refine ⟨ρ, c1, hρ, hρξ, hc1, fun c d hc Xi hXi lo X hlo hloX hX => ?_⟩
  obtain ⟨hσ, hσ'⟩ := h c hc
  have hsub : Icc lo X ⊆ Icc (xiStar - ρ) (xiStar + 2) := Icc_subset_Icc hlo hX
  refine ContinuousOn.intervalIntegrable_of_Icc hloX ?_
  have hW : ContinuousOn (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖) (Icc lo X) :=
    ((continuous_Wtip P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul (hσ.mono hsub)).neg))).norm
  exact (hW.mul ((hXi.sub continuous_const).abs.continuousOn)).mul (hσ'.mono hsub)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hint

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `σ̂` is `C¹` on `[ξ_* - ρ, ξ_* + 2]` (`τ̂'` is Lipschitz there). -/
theorem sigmaHat_c1_windowOf (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ContinuousOn (sigmaHatOf D P c) (Icc (xiStar - ρ) (xiStar + 2)) ∧
      ContinuousOn (deriv (sigmaHatOf D P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lipOf D P
  refine ⟨ρ, c1, hρ, hρξ, hc1, fun c hc => ⟨?_, ?_⟩⟩
  · intro t ht
    exact ((h c hc t ht).1.div_const (lam c)).continuousAt.continuousWithinAt
  · have hd : ∀ t, deriv (sigmaHatOf D P c) t = deriv (tauHatOf D P c) t / lam c := fun t => by
      unfold sigmaHatOf; exact deriv_div_const _
    have hlip : LipschitzOnWith ⟨M, hM.le⟩ (deriv (tauHatOf D P c)) (Icc (xiStar - ρ) (xiStar + 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (h c hc t ht).2.2 s hs
    have hc2 : ContinuousOn (deriv (tauHatOf D P c)) (Icc (xiStar - ρ) (xiStar + 2)) := hlip.continuousOn
    rw [continuousOn_congr (fun t _ => hd t)]
    exact hc2.div_const _


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_c1_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_c1_windowOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma continuous_WtipOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) : Continuous (WtipOf D P c d) := by
  have hWd : Differentiable ℂ (airyWindowProd 1 (airyZero 1 - d) (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (UpperE8.epsUOf D P c)) :=
    airyWindowProd_differentiable 1 le_rfl _ _ _ (wtip_tail_hypOf D P c)
  exact hWd.continuous


/-- **Interval integrability** of the integrand of the integral clause of `E7`, for any continuous `Ξ`. -/
theorem e7_hintOf (D : UpperDatum) (P : UpperParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c d : ℝ, c1 ≤ c →
    ∀ (Xi : ℝ → ℝ), Continuous Xi → ∀ lo X : ℝ, xiStar - ρ ≤ lo → lo ≤ X → X ≤ xiStar + 2 →
    IntervalIntegrable (fun x =>
      ‖WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) volume lo X := by
  obtain ⟨ρ, c1, hρ, hρξ, hc1, h⟩ := sigmaHat_c1_windowOf D.toOuterTipDatum P.toCutoffParams
  refine ⟨ρ, c1, hρ, hρξ, hc1, fun c d hc Xi hXi lo X hlo hloX hX => ?_⟩
  obtain ⟨hσ, hσ'⟩ := h c hc
  have hsub : Icc lo X ⊆ Icc (xiStar - ρ) (xiStar + 2) := Icc_subset_Icc hlo hX
  refine ContinuousOn.intervalIntegrable_of_Icc hloX ?_
  have hW : ContinuousOn (fun x => ‖WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖) (Icc lo X) :=
    ((continuous_WtipOf D P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul (hσ.mono hsub)).neg))).norm
  exact (hW.mul ((hXi.sub continuous_const).abs.continuousOn)).mul (hσ'.mono hsub)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_hintOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_hintOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
