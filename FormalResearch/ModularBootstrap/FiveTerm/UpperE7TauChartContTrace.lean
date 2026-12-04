module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContCut
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartPhase

/-!
# FIVE-U E7 real trace of the continuum contour

The real trace of the phase in `ctu:tip-kernel` (1) gives the difference of
the two counting functions. Its imaginary trace supplies the exact lobe
minus the model lobe. The real-part logarithmic integral is transported
to the shifted chart using ordinary monotone substitution.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- The real boundary trace in `ctu:tip-kernel` (1) is twice the
difference between the exact and shifted model counts. -/
theorem chartPhase_re_eq_count (P : CutoffParams) {c : ℝ} (hc : 0 < c) (w : ℝ) :
    (chartPhase (c * kTip) (w : ℂ)
      ((w + c⁻¹ * psiDelta (delta P c) w : ℝ) : ℂ)).re =
      2 * tauChartExactCount P c w -
        2 * tauChartModelCount c (w + c⁻¹ * psiDelta (delta P c) w) := by
  rw [chartPhase_re, tauChartExactCount, tauChartModelCount,
    add_sub_cancel_left]
  field_simp

/-- The imaginary boundary trace in `ctu:tip-kernel` (1), evaluated at a
physical position, is the lobe difference with its factor of `π`. -/
theorem pi_mul_chartPhase_im_eq_lobe (P : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    π * (chartPhase (c * kTip) (langerTau x) (tauHat P c x)).im =
      lobeTerm P c x + 2 * π * c * kTip * (max (-(tauHat P c x)) 0) ^ (3 / 2 : ℝ) := by
  rw [chartPhase_im, lobeTerm, ← Real.sqrt_eq_rpow,
    show tauHat P c x - langerTau x = c⁻¹ * psiDelta (delta P c) (langerTau x) from add_sub_cancel_left ..]
  field_simp

/-- The cut mismatch in `ctu:tip-kernel` (1) is exactly the real phase
at the finite exact cut. -/
theorem chartPhase_re_at_pieceYc (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    (hY : xiStar < pieceYc P c) :
    (chartPhase (c * kTip) (langerTau (pieceYc P c)) (tauHat P c (pieceYc P c))).re =
      2 * tauChartModelCount c (lam c * (tauChartCut P c) ^ (2 / 3 : ℝ)) -
        2 * tauChartModelCount c (tauHat P c (pieceYc P c)) := by
  change (chartPhase (c * kTip) (langerTau (pieceYc P c))
    ((langerTau (pieceYc P c) + c⁻¹ * psiDelta (delta P c) (langerTau (pieceYc P c)) : ℝ) : ℂ)).re = _
  rw [chartPhase_re_eq_count P hc, tauChartExactCount_cut_eq_model P hc hY]
  rfl

private theorem chartPhaseSlope_re_count_deriv (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} {w v : ℝ} (hw : w ≠ 0) (hgw : g w ≠ 0) (hgD : HasDerivAt g v w)
    (hg : g =ᶠ[nhds w] fun y => y + c⁻¹ * psiDelta (delta P c) y) :
    (chartPhaseSlope (c * kTip) w (g w) v).re =
      2 * deriv (tauChartExactCount P c) w -
        2 * deriv (tauChartModelCount c) (g w) * v := by
  have hPhase := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w
    (hasDerivAt_chartPhase_real (K := c * kTip) hw hgw hgD)
  have hMod := ((hasDerivAt_tauChartModelCount c (g w)).differentiableAt.hasDerivAt).comp w hgD
  have hBoth := (hPhase.div_const 2).add hMod
  have heq : (fun y : ℝ => (chartPhase (c * kTip) y (g y)).re / 2 +
        tauChartModelCount c (g y)) =ᶠ[nhds w] tauChartExactCount P c := by
    filter_upwards [hg] with y hy
    rw [hy, chartPhase_re_eq_count P hc]
    ring
  have hE := (hBoth.congr_of_eventuallyEq heq.symm).deriv
  change deriv (tauChartExactCount P c) w = (chartPhaseSlope (c * kTip) w (g w) v).re / 2 +
    deriv (tauChartModelCount c) (g w) * v at hE
  linarith only [hE]

/-- The ordinary real-part logarithmic integral on the rectangle's bottom
equals the finite exact log integral minus the model log integral at the
image of the same cut. The interval integrability premise is supplied by
the contour's bottom majorant. -/
theorem integral_chartPhaseSlope_re_log (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    {a r t : ℝ} (har : a ≤ r) {g g' : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a r)) (hmono : StrictMonoOn g (Icc a r))
    (htrace : ∀ w ∈ Icc a r, g w = w + c⁻¹ * psiDelta (delta P c) w)
    (hD : ∀ w ∈ Ioo a r, HasDerivAt g (g' w) w)
    (hD₀ : ∀ w ∈ Ioo a r, 0 ≤ g' w)
    (hI : IntervalIntegrable (fun w : ℝ =>
      (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)) volume a r) :
    (∫ w in a..r, (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)) =
      (∫ w in a..r, 2 * deriv (tauChartExactCount P c) w *
        Real.log |w + c⁻¹ * psiDelta (delta P c) w - t|) -
      ∫ s in g a..g r, 2 * deriv (tauChartModelCount c) s * Real.log |s - t| := by
  let M : ℝ → ℝ := fun s => 2 * deriv (tauChartModelCount c) s * Real.log |s - t|
  let G : ℝ → ℝ := fun w => M (g w) * g' w
  let E : ℝ → ℝ := fun w => 2 * deriv (tauChartExactCount P c) w *
    Real.log |w + c⁻¹ * psiDelta (delta P c) w - t|
  let J : ℝ → ℝ := fun w => (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)
  have hcont' : ContinuousOn g (uIcc a r) := by simpa only [uIcc_of_le har] using hcont
  have hD' : ∀ w ∈ Ioo (min a r) (max a r), HasDerivAt g (g' w) w := by
    simpa only [min_eq_left har, max_eq_right har] using hD
  have hD₀' : ∀ w ∈ Ioo (min a r) (max a r), 0 ≤ g' w := by
    simpa only [min_eq_left har, max_eq_right har] using hD₀
  have hmodel : (∫ w in a..r, G w) = ∫ s in g a..g r, M s :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := M) hcont' hD' hD₀'
  have hG : IntervalIntegrable G volume a r :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := M) hcont' hD' hD₀').mpr
      (intervalIntegrable_tauChartModelLog c (g a) (g r) t)
  have hzero : ({w | w ∈ Icc a r ∧ g w = 0} : Set ℝ).Subsingleton := by
    intro w hw u hu
    exact hmono.injOn hw.1 hu.1 (hw.2.trans hu.2.symm)
  have hE : E =ᵐ[volume.restrict (uIoc a r)] J + G := by
    rw [uIoc_of_le har]
    change ∀ᵐ w ∂volume.restrict (Ioc a r), E w = (J + G) w
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne r, volume.ae_ne 0, hzero.countable.ae_notMem (μ := volume)]
      with w hwr hw₀ hgw₀ hw
    have hw' : w ∈ Ioo a r := ⟨hw.1, lt_of_le_of_ne hw.2 hwr⟩
    have hwcc : w ∈ Icc a r := Ioo_subset_Icc_self hw'
    have hgw : g w ≠ 0 := fun hz => hgw₀ ⟨hwcc, hz⟩
    have hev : g =ᶠ[nhds w] fun y => y + c⁻¹ * psiDelta (delta P c) y := by
      filter_upwards [Ioo_mem_nhds hw'.1 hw'.2] with y hy
      exact htrace y (Ioo_subset_Icc_self hy)
    have hreal := chartPhaseSlope_re_count_deriv P hc hw₀ hgw (hD w hw') hev
    dsimp only [E, J, G, M, Pi.add_apply]
    rw [hreal, Real.log_abs, Real.log_abs, ← htrace w hwcc]
    ring
  have hEq : (∫ w in a..r, E w) = (∫ w in a..r, J w) + ∫ w in a..r, G w := by
    rw [intervalIntegral.integral_congr_ae_restrict hE]
    exact intervalIntegral.integral_add (show IntervalIntegrable J volume a r from hI) hG
  change (∫ w in a..r, J w) = (∫ w in a..r, E w) - ∫ s in g a..g r, M s
  rw [← hmodel, hEq, add_sub_cancel_right]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartPhase_re_eq_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPhase_re_eq_count

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pi_mul_chartPhase_im_eq_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_mul_chartPhase_im_eq_lobe

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartPhase_re_at_pieceYc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPhase_re_at_pieceYc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_chartPhaseSlope_re_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_chartPhaseSlope_re_log

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The real boundary trace in `ctu:tip-kernel` (1) is twice the
difference between the exact and shifted model counts. -/
theorem chartPhase_re_eq_countOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (w : ℝ) :
    (chartPhase (c * kTip) (w : ℂ)
      ((w + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) w : ℝ) : ℂ)).re =
      2 * tauChartExactCountOf D P c w -
        2 * tauChartModelCount c (w + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) w) := by
  rw [chartPhase_re, tauChartExactCountOf, tauChartModelCount,
    add_sub_cancel_left]
  field_simp


/-- The imaginary boundary trace in `ctu:tip-kernel` (1), evaluated at a
physical position, is the lobe difference with its factor of `π`. -/
theorem pi_mul_chartPhase_im_eq_lobeOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    π * (chartPhase (c * kTip) (langerTau x) (tauHatOf D P c x)).im =
      lobeTermOf D P c x + 2 * π * c * kTip * (max (-(tauHatOf D P c x)) 0) ^ (3 / 2 : ℝ) := by
  rw [chartPhase_im, lobeTermOf, ← Real.sqrt_eq_rpow,
    show tauHatOf D P c x - langerTau x = c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau x) from add_sub_cancel_left ..]
  field_simp


/-- The cut mismatch in `ctu:tip-kernel` (1) is exactly the real phase
at the finite exact cut. -/
theorem chartPhase_re_at_pieceYcOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    (hY : xiStar < pieceYcOf D P c) :
    (chartPhase (c * kTip) (langerTau (pieceYcOf D P c)) (tauHatOf D P c (pieceYcOf D P c))).re =
      2 * tauChartModelCount c (lam c * (tauChartCut P c) ^ (2 / 3 : ℝ)) -
        2 * tauChartModelCount c (tauHatOf D P c (pieceYcOf D P c)) := by
  change (chartPhase (c * kTip) (langerTau (pieceYcOf D P c))
    ((langerTau (pieceYcOf D P c) + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau (pieceYcOf D P c)) : ℝ) : ℂ)).re = _
  rw [chartPhase_re_eq_countOf D P hc, tauChartExactCount_cut_eq_modelOf D P hc hY]
  rfl


private theorem chartPhaseSlope_re_count_derivOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} {w v : ℝ} (hw : w ≠ 0) (hgw : g w ≠ 0) (hgD : HasDerivAt g v w)
    (hg : g =ᶠ[nhds w] fun y => y + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) y) :
    (chartPhaseSlope (c * kTip) w (g w) v).re =
      2 * deriv (tauChartExactCountOf D P c) w -
        2 * deriv (tauChartModelCount c) (g w) * v := by
  have hPhase := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w
    (hasDerivAt_chartPhase_real (K := c * kTip) hw hgw hgD)
  have hMod := ((hasDerivAt_tauChartModelCount c (g w)).differentiableAt.hasDerivAt).comp w hgD
  have hBoth := (hPhase.div_const 2).add hMod
  have heq : (fun y : ℝ => (chartPhase (c * kTip) y (g y)).re / 2 +
        tauChartModelCount c (g y)) =ᶠ[nhds w] tauChartExactCountOf D P c := by
    filter_upwards [hg] with y hy
    rw [hy, chartPhase_re_eq_countOf D P hc]
    ring
  have hE := (hBoth.congr_of_eventuallyEq heq.symm).deriv
  change deriv (tauChartExactCountOf D P c) w = (chartPhaseSlope (c * kTip) w (g w) v).re / 2 +
    deriv (tauChartModelCount c) (g w) * v at hE
  linarith only [hE]


/-- The ordinary real-part logarithmic integral on the rectangle's bottom
equals the finite exact log integral minus the model log integral at the
image of the same cut. The interval integrability premise is supplied by
the contour's bottom majorant. -/
theorem integral_chartPhaseSlope_re_logOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c)
    {a r t : ℝ} (har : a ≤ r) {g g' : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a r)) (hmono : StrictMonoOn g (Icc a r))
    (htrace : ∀ w ∈ Icc a r, g w = w + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) w)
    (hD : ∀ w ∈ Ioo a r, HasDerivAt g (g' w) w)
    (hD₀ : ∀ w ∈ Ioo a r, 0 ≤ g' w)
    (hI : IntervalIntegrable (fun w : ℝ =>
      (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)) volume a r) :
    (∫ w in a..r, (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)) =
      (∫ w in a..r, 2 * deriv (tauChartExactCountOf D P c) w *
        Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) w - t|) -
      ∫ s in g a..g r, 2 * deriv (tauChartModelCount c) s * Real.log |s - t| := by
  let M : ℝ → ℝ := fun s => 2 * deriv (tauChartModelCount c) s * Real.log |s - t|
  let G : ℝ → ℝ := fun w => M (g w) * g' w
  let E : ℝ → ℝ := fun w => 2 * deriv (tauChartExactCountOf D P c) w *
    Real.log |w + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) w - t|
  let J : ℝ → ℝ := fun w => (chartPhaseSlope (c * kTip) w (g w) (g' w)).re * Real.log (g w - t)
  have hcont' : ContinuousOn g (uIcc a r) := by simpa only [uIcc_of_le har] using hcont
  have hD' : ∀ w ∈ Ioo (min a r) (max a r), HasDerivAt g (g' w) w := by
    simpa only [min_eq_left har, max_eq_right har] using hD
  have hD₀' : ∀ w ∈ Ioo (min a r) (max a r), 0 ≤ g' w := by
    simpa only [min_eq_left har, max_eq_right har] using hD₀
  have hmodel : (∫ w in a..r, G w) = ∫ s in g a..g r, M s :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := M) hcont' hD' hD₀'
  have hG : IntervalIntegrable G volume a r :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := M) hcont' hD' hD₀').mpr
      (intervalIntegrable_tauChartModelLog c (g a) (g r) t)
  have hzero : ({w | w ∈ Icc a r ∧ g w = 0} : Set ℝ).Subsingleton := by
    intro w hw u hu
    exact hmono.injOn hw.1 hu.1 (hw.2.trans hu.2.symm)
  have hE : E =ᵐ[volume.restrict (uIoc a r)] J + G := by
    rw [uIoc_of_le har]
    change ∀ᵐ w ∂volume.restrict (Ioc a r), E w = (J + G) w
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne r, volume.ae_ne 0, hzero.countable.ae_notMem (μ := volume)]
      with w hwr hw₀ hgw₀ hw
    have hw' : w ∈ Ioo a r := ⟨hw.1, lt_of_le_of_ne hw.2 hwr⟩
    have hwcc : w ∈ Icc a r := Ioo_subset_Icc_self hw'
    have hgw : g w ≠ 0 := fun hz => hgw₀ ⟨hwcc, hz⟩
    have hev : g =ᶠ[nhds w] fun y => y + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) y := by
      filter_upwards [Ioo_mem_nhds hw'.1 hw'.2] with y hy
      exact htrace y (Ioo_subset_Icc_self hy)
    have hreal := chartPhaseSlope_re_count_derivOf D P hc hw₀ hgw (hD w hw') hev
    dsimp only [E, J, G, M, Pi.add_apply]
    rw [hreal, Real.log_abs, Real.log_abs, ← htrace w hwcc]
    ring
  have hEq : (∫ w in a..r, E w) = (∫ w in a..r, J w) + ∫ w in a..r, G w := by
    rw [intervalIntegral.integral_congr_ae_restrict hE]
    exact intervalIntegral.integral_add (show IntervalIntegrable J volume a r from hI) hG
  change (∫ w in a..r, J w) = (∫ w in a..r, E w) - ∫ s in g a..g r, M s
  rw [← hmodel, hEq, add_sub_cancel_right]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartPhase_re_eq_countOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPhase_re_eq_countOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pi_mul_chartPhase_im_eq_lobeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_mul_chartPhase_im_eq_lobeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartPhase_re_at_pieceYcOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPhase_re_at_pieceYcOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_chartPhaseSlope_re_logOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_chartPhaseSlope_re_logOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
