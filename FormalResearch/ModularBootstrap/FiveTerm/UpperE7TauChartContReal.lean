module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartKernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipMatch

/-!
# FIVE-U E7 continuum comparison on the real axis

The logarithmic splitting of `ctu:tip-kernel` (1) at the finite cut `pieceYc`.
The exact continuum uses the corrected Langer chart, and the Airy continuum
is retained in its closed form. The two endpoint subtractions are preserved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6
  FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- The exact counting function of `ctu:tip-kernel` (1), on the positive Langer branch. -/
theorem Mc_eq_langer_count (P : CutoffParams) (c : ℝ) {y : ℝ} (hy : xiStar < y) :
    Mc P c y = c * kTip * langerTau y ^ (3 / 2 : ℝ) +
      3 / 2 * kTip * √(langerTau y) * psiDelta (delta P c) (langerTau y) := by
  have hτ := langerTau_pos_of_gt hy
  have hs := Real.sqrt_pos.mpr hτ
  have hk := kTip_pos
  have hπ := Real.pi_pos
  rw [Mc, cumulN_eq_kTip_mul_langerTau hy.le, psiDelta]
  simp only [hτ, ite_true, langerTauInv_langerTau hy.le]
  field_simp

/-- Total count of the Airy continuum at the matching exact cutoff of `ctu:tip-kernel` (1). -/
theorem Mc_pieceYc_eq_tauChartCut (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    Mc P c (pieceYc P c) = tauChartCut P c := by
  rw [Mc_pieceYc P hc, tauChartCut]
  push_cast
  ring

/-- The usual charge scaling for the model count of `ctu:tip-kernel` (1). -/
theorem lam_rpow_inv_three_halves {c : ℝ} (hc : 0 < c) :
    (lam c) ^ (-(3 / 2 : ℝ)) = c * kTip := by
  unfold lam lambdaComb
  rw [← Real.rpow_mul (mul_pos kTip_pos hc).le]
  norm_num [mul_comm]

/-- The Airy lobe term of `ctu:tip-kernel` (1) in the unscaled chart. -/
theorem tauChart_model_lobe (P : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    4 / 3 * (max (-(kappaComb * sigmaHat P c x)) 0) ^ (3 / 2 : ℝ) =
      2 * π * c * kTip * (max (-(tauHat P c x)) 0) ^ (3 / 2 : ℝ) := by
  have hκ := kappaComb_pos
  have hl := lam_pos7 hc
  have hs : max (-(kappaComb * sigmaHat P c x)) 0 =
      (kappaComb / lam c) * max (-(tauHat P c x)) 0 := by
    rw [mul_max_of_nonneg _ _ (div_nonneg hκ.le hl.le), mul_zero, sigmaHat]
    congr 1
    ring
  rw [hs, Real.mul_rpow (div_nonneg hκ.le hl.le) (le_max_right _ _),
    Real.div_rpow hκ.le hl.le, kappaComb_rpow]
  have hscale : (lam c ^ (3 / 2 : ℝ))⁻¹ = c * kTip := by
    rw [← Real.rpow_neg hl.le, lam_rpow_inv_three_halves hc]
  rw [show 3 * π / 2 / lam c ^ (3 / 2 : ℝ) =
    (3 * π / 2) * (lam c ^ (3 / 2 : ℝ))⁻¹ from div_eq_mul_inv _ _, hscale]
  ring

/-- The Airy cut in the unscaled chart has exactly the count of `pieceYc` in
`ctu:tip-kernel` (1). -/
theorem tauChartCut_model_count (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    c * kTip * (lam c * (tauChartCut P c) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      Mc P c (pieceYc P c) := by
  have ha : 0 ≤ tauChartCut P c := by unfold tauChartCut; positivity
  have hl := lam_pos7 hc
  rw [Mc_pieceYc_eq_tauChartCut P hc, Real.mul_rpow hl.le (Real.rpow_nonneg ha _),
    ← Real.rpow_mul ha, ← lam_rpow_inv_three_halves hc]
  rw [show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one, ← mul_assoc, ← Real.rpow_add hl]
  norm_num

private theorem realLogT_sub_chartKer (P : CutoffParams) (c : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : y ≠ x)
    (hhat : tauHat P c x ≠ tauHat P c y) :
    realLogT x y - langerK x y - chartKer P c x y =
      Real.log |tauHat P c x - tauHat P c y| := by
  have hτ : langerTau x ≠ langerTau y :=
    fun h => hxy ((langerTau_strictMonoOn.injOn hx hy h).symm)
  rw [realLogT_eq_log_add_langerK hx hy hxy, chartKer, dslope_of_ne _ hxy.symm,
    dslope_of_ne _ hxy.symm, slope_def_field, slope_def_field,
    Real.log_div (sub_ne_zero.mpr hτ) (sub_ne_zero.mpr hxy.symm),
    Real.log_div (sub_ne_zero.mpr hhat) (sub_ne_zero.mpr hxy.symm)]
  simp only [Real.log_abs]
  ring

/-- The finite exact log integral in the corrected chart, as in the splitting of
`ctu:tip-kernel` (1). The input on the chart kernel is continuity on the integration
interval and injectivity of the shifted chart there relative to the evaluation point. -/
theorem tauChartCont_eq_shifted_potential (P : UpperParams) {c : ℝ}
    (hc : 0 < c) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    (d : ℝ) {x : ℝ} (hx : 0 < x) (hY : xiStar ≤ pieceYc P.toCutoffParams c)
    (hcont : ContinuousOn (chartKer P.toCutoffParams c x) (Icc xiStar (pieceYc P.toCutoffParams c)))
    (hhat : ∀ y ∈ Ioc xiStar (pieceYc P.toCutoffParams c), y ≠ x →
      tauHat P.toCutoffParams c x ≠ tauHat P.toCutoffParams c y) :
    tauChartCont P c d x =
      airyGcl (tauChartCut P.toCutoffParams c) (-(kappaComb * sigmaHat P.toCutoffParams c x)) -
        2 * tauChartCut P.toCutoffParams c * Real.log (kappaComb / lam c) -
        (∫ y in Ioc xiStar (pieceYc P.toCutoffParams c),
          2 * deriv (Mc P.toCutoffParams c) y * Real.log |tauHat P.toCutoffParams c x - tauHat P.toCutoffParams c y|) +
        lobeTerm P.toCutoffParams c x +
        2 * π * c * kTip * (max (-(tauHat P.toCutoffParams c x)) 0) ^ (3 / 2 : ℝ) -
        3 / 2 * chartKer P.toCutoffParams c x xiStar -
        |airyZero 1| * lam c / kappaComb * deriv (chartKer P.toCutoffParams c x) xiStar := by
  let Q := P.toCutoffParams
  let Y := pieceYc Q c
  let m : ℝ → ℝ := fun y => 2 * deriv (Mc Q c) y
  let g := chartKer Q c x
  let L : ℝ → ℝ := fun y => Real.log |tauHat Q c x - tauHat Q c y|
  have hM : IntegrableOn m (Ioc xiStar Y) :=
    (integrableOn_deriv_Mc_Ioc Q (x := Y) rfl hδ0 hδ1).const_mul 2
  have hKcont : ContinuousOn (langerK x) (Icc xiStar Y) := by
    exact (contDiffOn_langerK_joint 1).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hx, xiStar_pos.trans_le hy.1⟩)
  have hKi := hM.mul_continuousOn_of_subset hKcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hgi : IntegrableOn (fun y => m y * g y) (Ioc xiStar Y) :=
    hM.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hI : IntegrableOn (fun y => m y * realLogT x y) (Ioi xiStar) :=
    integrableOn_two_deriv_Mc_realLogT Q c hδ0 hδ1 x
  have hIA := hI.mono_set (show Ioc xiStar Y ⊆ Ioi xiStar from fun _ h => h.1)
  have hIB := hI.mono_set (Ioi_subset_Ioi hY)
  have hsplit : thetaPot Q c x = (∫ y in Ioc xiStar Y, m y * realLogT x y) +
      ∫ y in Ioi Y, m y * realLogT x y := by
    rw [thetaPot_eq_integral]
    rw [← Ioc_union_Ioi_eq_Ioi hY, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIA hIB]
  have hlog : (∫ y in Ioc xiStar Y, m y * L y) =
      (∫ y in Ioc xiStar Y, m y * realLogT x y) -
      (∫ y in Ioc xiStar Y, m y * langerK x y) -
      (∫ y in Ioc xiStar Y, m y * g y) := by
    calc
      _ = ∫ y in Ioc xiStar Y, (m y * realLogT x y - m y * langerK x y) - m y * g y := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [volume.ae_ne x] with y hy₀ hy
        have hypos := xiStar_pos.trans hy.1
        have he := realLogT_sub_chartKer Q c hx hypos hy₀ (hhat y hy hy₀)
        rw [show L y = realLogT x y - langerK x y - g y from he.symm]
        ring
      _ = _ := by
        have hsub : IntegrableOn (fun y => m y * realLogT x y - m y * langerK x y) (Ioc xiStar Y) :=
          hIA.sub hKi
        rw [integral_sub hsub hgi, integral_sub hIA hKi]
  unfold tauChartCont tauChartPot pieceThetaK
  rw [hsplit, hlog, tauChart_model_lobe _ hc, tauChartCut]
  push_cast
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.Mc_eq_langer_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mc_eq_langer_count

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.Mc_pieceYc_eq_tauChartCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mc_pieceYc_eq_tauChartCut

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.lam_rpow_inv_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_rpow_inv_three_halves

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChart_model_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChart_model_lobe

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCut_model_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCut_model_count

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_eq_shifted_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_eq_shifted_potential

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The exact counting function of `ctu:tip-kernel` (1), on the positive Langer branch. -/
theorem Mc_eq_langer_countOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {y : ℝ} (hy : xiStar < y) :
    McOf D.toOuterStripDatum P c y = c * kTip * langerTau y ^ (3 / 2 : ℝ) +
      3 / 2 * kTip * √(langerTau y) * UpperE0.psiDeltaOf D (delta P c) (langerTau y) := by
  have hτ := langerTau_pos_of_gt hy
  have hs := Real.sqrt_pos.mpr hτ
  have hk := kTip_pos
  have hπ := Real.pi_pos
  rw [McOf, cumulN_eq_kTip_mul_langerTau hy.le, UpperE0.psiDeltaOf]
  simp only [hτ, ite_true, langerTauInv_langerTau hy.le]
  field_simp


/-- Total count of the Airy continuum at the matching exact cutoff of `ctu:tip-kernel` (1). -/
theorem Mc_pieceYc_eq_tauChartCutOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    McOf D.toOuterStripDatum P c (pieceYcOf D P c) = tauChartCut P c := by
  rw [Mc_pieceYcOf D P hc, tauChartCut]
  push_cast
  ring


/-- The Airy lobe term of `ctu:tip-kernel` (1) in the unscaled chart. -/
theorem tauChart_model_lobeOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    4 / 3 * (max (-(kappaComb * sigmaHatOf D P c x)) 0) ^ (3 / 2 : ℝ) =
      2 * π * c * kTip * (max (-(tauHatOf D P c x)) 0) ^ (3 / 2 : ℝ) := by
  have hκ := kappaComb_pos
  have hl := lam_pos7 hc
  have hs : max (-(kappaComb * sigmaHatOf D P c x)) 0 =
      (kappaComb / lam c) * max (-(tauHatOf D P c x)) 0 := by
    rw [mul_max_of_nonneg _ _ (div_nonneg hκ.le hl.le), mul_zero, sigmaHatOf]
    congr 1
    ring
  rw [hs, Real.mul_rpow (div_nonneg hκ.le hl.le) (le_max_right _ _),
    Real.div_rpow hκ.le hl.le, kappaComb_rpow]
  have hscale : (lam c ^ (3 / 2 : ℝ))⁻¹ = c * kTip := by
    rw [← Real.rpow_neg hl.le, lam_rpow_inv_three_halves hc]
  rw [show 3 * π / 2 / lam c ^ (3 / 2 : ℝ) =
    (3 * π / 2) * (lam c ^ (3 / 2 : ℝ))⁻¹ from div_eq_mul_inv _ _, hscale]
  ring


/-- The Airy cut in the unscaled chart has exactly the count of `pieceYc` in
`ctu:tip-kernel` (1). -/
theorem tauChartCut_model_countOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    c * kTip * (lam c * (tauChartCut P c) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      McOf D.toOuterStripDatum P c (pieceYcOf D P c) := by
  have ha : 0 ≤ tauChartCut P c := by unfold tauChartCut; positivity
  have hl := lam_pos7 hc
  rw [Mc_pieceYc_eq_tauChartCutOf D P hc, Real.mul_rpow hl.le (Real.rpow_nonneg ha _),
    ← Real.rpow_mul ha, ← lam_rpow_inv_three_halves hc]
  rw [show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one, ← mul_assoc, ← Real.rpow_add hl]
  norm_num


private theorem realLogT_sub_chartKerOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : y ≠ x)
    (hhat : tauHatOf D P c x ≠ tauHatOf D P c y) :
    realLogT x y - langerK x y - chartKerOf D P c x y =
      Real.log |tauHatOf D P c x - tauHatOf D P c y| := by
  have hτ : langerTau x ≠ langerTau y :=
    fun h => hxy ((langerTau_strictMonoOn.injOn hx hy h).symm)
  rw [realLogT_eq_log_add_langerK hx hy hxy, chartKerOf, dslope_of_ne _ hxy.symm,
    dslope_of_ne _ hxy.symm, slope_def_field, slope_def_field,
    Real.log_div (sub_ne_zero.mpr hτ) (sub_ne_zero.mpr hxy.symm),
    Real.log_div (sub_ne_zero.mpr hhat) (sub_ne_zero.mpr hxy.symm)]
  simp only [Real.log_abs]
  ring


/-- The finite exact log integral in the corrected chart, as in the splitting of
`ctu:tip-kernel` (1). The input on the chart kernel is continuity on the integration
interval and injectivity of the shifted chart there relative to the evaluation point. -/
theorem tauChartCont_eq_shifted_potentialOf (D : OuterTipDatum) (P : UpperParams) {c : ℝ}
    (hc : 0 < c) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    (d : ℝ) {x : ℝ} (hx : 0 < x) (hY : xiStar ≤ pieceYcOf D P.toCutoffParams c)
    (hcont : ContinuousOn (chartKerOf D P.toCutoffParams c x) (Icc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hhat : ∀ y ∈ Ioc xiStar (pieceYcOf D P.toCutoffParams c), y ≠ x →
      tauHatOf D P.toCutoffParams c x ≠ tauHatOf D P.toCutoffParams c y) :
    tauChartContOf D P c d x =
      airyGcl (tauChartCut P.toCutoffParams c) (-(kappaComb * sigmaHatOf D P.toCutoffParams c x)) -
        2 * tauChartCut P.toCutoffParams c * Real.log (kappaComb / lam c) -
        (∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c),
          2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * Real.log |tauHatOf D P.toCutoffParams c x - tauHatOf D P.toCutoffParams c y|) +
        lobeTermOf D P.toCutoffParams c x +
        2 * π * c * kTip * (max (-(tauHatOf D P.toCutoffParams c x)) 0) ^ (3 / 2 : ℝ) -
        3 / 2 * chartKerOf D P.toCutoffParams c x xiStar -
        |airyZero 1| * lam c / kappaComb * deriv (chartKerOf D P.toCutoffParams c x) xiStar := by
  let Q := P.toCutoffParams
  let Y := pieceYcOf D Q c
  let m : ℝ → ℝ := fun y => 2 * deriv (McOf D.toOuterStripDatum Q c) y
  let g := chartKerOf D Q c x
  let L : ℝ → ℝ := fun y => Real.log |tauHatOf D Q c x - tauHatOf D Q c y|
  have hM : IntegrableOn m (Ioc xiStar Y) :=
    (integrableOn_deriv_McOf_Ioc D.toOuterStripDatum Q (x := Y) rfl hδ0 hδ1).const_mul 2
  have hKcont : ContinuousOn (langerK x) (Icc xiStar Y) := by
    exact (contDiffOn_langerK_joint 1).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hx, xiStar_pos.trans_le hy.1⟩)
  have hKi := hM.mul_continuousOn_of_subset hKcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hgi : IntegrableOn (fun y => m y * g y) (Ioc xiStar Y) :=
    hM.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hI : IntegrableOn (fun y => m y * realLogT x y) (Ioi xiStar) :=
    integrableOn_two_deriv_McOf_realLogT D.toOuterStripDatum Q c hδ0 hδ1 x
  have hIA := hI.mono_set (show Ioc xiStar Y ⊆ Ioi xiStar from fun _ h => h.1)
  have hIB := hI.mono_set (Ioi_subset_Ioi hY)
  have hsplit : thetaPotOf D.toOuterStripDatum Q c x = (∫ y in Ioc xiStar Y, m y * realLogT x y) +
      ∫ y in Ioi Y, m y * realLogT x y := by
    unfold thetaPotOf
    rw [← Ioc_union_Ioi_eq_Ioi hY, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIA hIB]
  have hlog : (∫ y in Ioc xiStar Y, m y * L y) =
      (∫ y in Ioc xiStar Y, m y * realLogT x y) -
      (∫ y in Ioc xiStar Y, m y * langerK x y) -
      (∫ y in Ioc xiStar Y, m y * g y) := by
    calc
      _ = ∫ y in Ioc xiStar Y, (m y * realLogT x y - m y * langerK x y) - m y * g y := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [volume.ae_ne x] with y hy₀ hy
        have hypos := xiStar_pos.trans hy.1
        have he := realLogT_sub_chartKerOf D Q c hx hypos hy₀ (hhat y hy hy₀)
        rw [show L y = realLogT x y - langerK x y - g y from he.symm]
        ring
      _ = _ := by
        have hsub : IntegrableOn (fun y => m y * realLogT x y - m y * langerK x y) (Ioc xiStar Y) :=
          hIA.sub hKi
        rw [integral_sub hsub hgi, integral_sub hIA hKi]
  unfold tauChartContOf tauChartPotOf pieceThetaKOf
  rw [hsplit, hlog, tauChart_model_lobeOf D _ hc, tauChartCut]
  push_cast
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.Mc_eq_langer_countOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mc_eq_langer_countOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.Mc_pieceYc_eq_tauChartCutOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mc_pieceYc_eq_tauChartCutOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChart_model_lobeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChart_model_lobeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCut_model_countOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCut_model_countOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_eq_shifted_potentialOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_eq_shifted_potentialOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
