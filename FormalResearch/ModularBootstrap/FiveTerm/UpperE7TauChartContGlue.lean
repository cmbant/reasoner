module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContTrace
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartSubtractions

/-!
# FIVE-U E7 assembly of the exact contour comparison

The real logarithmic comparison of `ctu:tip-kernel` (1) equals the
rectangular contour contribution, the left-end phase, and the finite
model-cut correction, with the two smooth endpoint terms subtracted.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- The exact comparison in `ctu:tip-kernel` (1) in terms of the three upper
sides of the rectangle. The real contour identity is supplied as an input
with its bottom integral and endpoint phases explicitly specified. -/
theorem tauChartCont_eq_arc_add_cut (P : UpperParams) {c : ℝ}
    (hc : 0 < c) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    (d : ℝ) {x : ℝ} (hx : 0 < x) (hY : xiStar ≤ pieceYc P.toCutoffParams c)
    (hker : ContinuousOn (chartKer P.toCutoffParams c x) (Icc xiStar (pieceYc P.toCutoffParams c)))
    (hhat : ∀ y ∈ Ioc xiStar (pieceYc P.toCutoffParams c), y ≠ x →
      tauHat P.toCutoffParams c x ≠ tauHat P.toCutoffParams c y)
    (hcut : tauHat P.toCutoffParams c x < lam c * (tauChartCut P.toCutoffParams c) ^ (2 / 3 : ℝ))
    {a arc : ℝ} {g g' : ℝ → ℝ} :
    let Q := P.toCutoffParams
    let r := langerTau (pieceYc Q c)
    let t := tauHat Q c x
    let A := lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)
    let bottom : ℝ → ℝ := fun w =>
      (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)
    a ≤ 0 → g a ≤ 0 → 0 ≤ g r →
    ContinuousOn g (Icc a r) → StrictMonoOn g (Icc a r) →
    (∀ w ∈ Icc a r, g w = w + c⁻¹ * psiDelta (delta Q c) w) →
    (∀ w ∈ Ioo a r, HasDerivAt g (g' w) w) → (∀ w ∈ Ioo a r, 0 ≤ g' w) →
    IntervalIntegrable bottom volume a r →
    (-(∫ w in a..r, bottom w) + π * (chartPhase (c * kTip) (langerTau x) t).im =
      arc + π * (chartPhase (c * kTip) a (g a)).im) →
    tauChartCont P c d x = arc + π * (chartPhase (c * kTip) a (g a)).im +
      tauChartCutCorrection c (g r) A t - tauChartSubtractions P c x := by
  dsimp only
  intro ha hga hgr hcont hmono htrace hD hD₀ hI hContour
  let Q := P.toCutoffParams
  let r := langerTau (pieceYc Q c)
  let t := tauHat Q c x
  let A := lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)
  let E : ℝ → ℝ := fun w => 2 * deriv (tauChartExactCount Q c) w *
    Real.log |w + c⁻¹ * psiDelta (delta Q c) w - t|
  let M : ℝ → ℝ := fun s => 2 * deriv (tauChartModelCount c) s * Real.log |s - t|
  have hr : 0 ≤ r :=
    langerTau_xiStar ▸ langerTau_strictMonoOn.monotoneOn xiStar_pos (xiStar_pos.trans_le hY) hY
  have hR := integral_chartPhaseSlope_re_log Q hc (ha.trans hr) hcont hmono htrace hD hD₀ hI
  change (∫ w in a..r, _) = (∫ w in a..r, E w) - ∫ s in g a..g r, M s at hR
  have hL := tauChartCont_eq_langer_potentials P hc hδ0 hδ1 d hx hY hker hhat hcut
  change tauChartCont P c d x =
    (∫ s in 0..A, M s) - (∫ w in 0..r, E w) + lobeTerm Q c x +
      2 * π * c * kTip * (max (-t) 0) ^ (3 / 2 : ℝ) - _ - _ at hL
  have hpadE : (∫ w in a..r, E w) = ∫ w in 0..r, E w :=
    integral_tauChartExactCount_from_nonpos Q c
      (fun w => Real.log |w + c⁻¹ * psiDelta (delta Q c) w - t|) ha hr
  have hpadM : (∫ s in g a..g r, M s) = ∫ s in 0..g r, M s :=
    integral_tauChartModelCount_from_nonpos c (fun s => Real.log |s - t|) hga hgr
  have hM : (∫ s in 0..A, M s) =
      (∫ s in 0..g r, M s) + tauChartCutCorrection c (g r) A t :=
    integral_tauChartModelLog_split c 0 (g r) A t
  have him := pi_mul_chartPhase_im_eq_lobe Q hc x
  rw [hpadE, hpadM] at hR
  rw [hL, hM, tauChartSubtractions]
  linarith only [hR, him, hContour]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_eq_arc_add_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_eq_arc_add_cut

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The exact comparison in `ctu:tip-kernel` (1) in terms of the three upper
sides of the rectangle. The real contour identity is supplied as an input
with its bottom integral and endpoint phases explicitly specified. -/
theorem tauChartCont_eq_arc_add_cutOf (D : OuterTipDatum) (P : UpperParams) {c : ℝ}
    (hc : 0 < c) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    (d : ℝ) {x : ℝ} (hx : 0 < x) (hY : xiStar ≤ pieceYcOf D P.toCutoffParams c)
    (hker : ContinuousOn (chartKerOf D P.toCutoffParams c x) (Icc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hhat : ∀ y ∈ Ioc xiStar (pieceYcOf D P.toCutoffParams c), y ≠ x →
      tauHatOf D P.toCutoffParams c x ≠ tauHatOf D P.toCutoffParams c y)
    (hcut : tauHatOf D P.toCutoffParams c x < lam c * (tauChartCut P.toCutoffParams c) ^ (2 / 3 : ℝ))
    {a arc : ℝ} {g g' : ℝ → ℝ} :
    let Q := P.toCutoffParams
    let r := langerTau (pieceYcOf D Q c)
    let t := tauHatOf D Q c x
    let A := lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)
    let bottom : ℝ → ℝ := fun w =>
      (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)
    a ≤ 0 → g a ≤ 0 → 0 ≤ g r →
    ContinuousOn g (Icc a r) → StrictMonoOn g (Icc a r) →
    (∀ w ∈ Icc a r, g w = w + c⁻¹ * UpperE0.psiDeltaOf D (delta Q c) w) →
    (∀ w ∈ Ioo a r, HasDerivAt g (g' w) w) → (∀ w ∈ Ioo a r, 0 ≤ g' w) →
    IntervalIntegrable bottom volume a r →
    (-(∫ w in a..r, bottom w) + π * (chartPhase (c * kTip) (langerTau x) t).im =
      arc + π * (chartPhase (c * kTip) a (g a)).im) →
    tauChartContOf D P c d x = arc + π * (chartPhase (c * kTip) a (g a)).im +
      tauChartCutCorrection c (g r) A t - tauChartSubtractionsOf D P c x := by
  dsimp only
  intro ha hga hgr hcont hmono htrace hD hD₀ hI hContour
  let Q := P.toCutoffParams
  let r := langerTau (pieceYcOf D Q c)
  let t := tauHatOf D Q c x
  let A := lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)
  let E : ℝ → ℝ := fun w => 2 * deriv (tauChartExactCountOf D Q c) w *
    Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta Q c) w - t|
  let M : ℝ → ℝ := fun s => 2 * deriv (tauChartModelCount c) s * Real.log |s - t|
  have hr : 0 ≤ r :=
    langerTau_xiStar ▸ langerTau_strictMonoOn.monotoneOn xiStar_pos (xiStar_pos.trans_le hY) hY
  have hR := integral_chartPhaseSlope_re_logOf D Q hc (ha.trans hr) hcont hmono htrace hD hD₀ hI
  change (∫ w in a..r, _) = (∫ w in a..r, E w) - ∫ s in g a..g r, M s at hR
  have hL := tauChartCont_eq_langer_potentialsOf D P hc hδ0 hδ1 d hx hY hker hhat hcut
  change tauChartContOf D P c d x =
    (∫ s in 0..A, M s) - (∫ w in 0..r, E w) + lobeTermOf D Q c x +
      2 * π * c * kTip * (max (-t) 0) ^ (3 / 2 : ℝ) - _ - _ at hL
  have hpadE : (∫ w in a..r, E w) = ∫ w in 0..r, E w :=
    integral_tauChartExactCount_from_nonposOf D Q c
      (fun w => Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta Q c) w - t|) ha hr
  have hpadM : (∫ s in g a..g r, M s) = ∫ s in 0..g r, M s :=
    integral_tauChartModelCount_from_nonpos c (fun s => Real.log |s - t|) hga hgr
  have hM : (∫ s in 0..A, M s) =
      (∫ s in 0..g r, M s) + tauChartCutCorrection c (g r) A t :=
    integral_tauChartModelLog_split c 0 (g r) A t
  have him := pi_mul_chartPhase_im_eq_lobeOf D Q hc x
  rw [hpadE, hpadM] at hR
  rw [hL, hM, tauChartSubtractionsOf]
  linarith only [hR, him, hContour]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_eq_arc_add_cutOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_eq_arc_add_cutOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
