module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDetuning
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# C14: the undetuned slit primitives and the size of the detuned target

The undetuned slit amplitude is `1 - y²`. Its regular density and its dipole
density have explicit primitives normalized to vanish at `y = 1`.
-/

@[expose] public section

open Set MeasureTheory
open FormalResearch.ModularBootstrap
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit

open OuterStrip UpperDesign FormalResearch.Special

/-- Primitive of the undetuned regular density, including the undetuned height. -/
noncomputable def bandRegularPrimitive (y : ℝ) : ℝ := -(1 / y) - y + 4 * y / (1 + y ^ 2)

/-- Primitive of the undetuned dipole density. Its negative powers are the
Hadamard counterterms in the slit coordinate. -/
noncomputable def bandTipPrimitive (y : ℝ) : ℝ := -(1 / (3 * y ^ 3)) + 1 / y - y + y ^ 3 / 3

theorem hasDerivAt_bandRegularPrimitive {y : ℝ} (hy : 0 < y) :
    HasDerivAt bandRegularPrimitive ((1 - y ^ 2) * (1 + qSlit y) / y ^ 2) y := by
  have hid := hasDerivAt_id y
  have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  have hp := (hid.const_mul 4).div ((hid.pow 2).const_add 1) hden
  have hinv := (hasDerivAt_const y (1 : ℝ)).div hid hy.ne'
  have hd := ((hinv.neg.sub hid).add hp)
  unfold bandRegularPrimitive
  refine hd.congr_deriv ?_
  simp only [qSlit, id_eq, Pi.pow_apply, Nat.cast_ofNat]
  field_simp [hy.ne', show (1 : ℝ) + y ^ 2 ≠ 0 by positivity]
  ring

theorem hasDerivAt_bandTipPrimitive {y : ℝ} (hy : 0 < y) :
    HasDerivAt bandTipPrimitive ((1 - y ^ 2) * (1 / y ^ 4 - 1)) y := by
  have hid := hasDerivAt_id y
  have hden : (3 : ℝ) * y ^ 3 ≠ 0 := by positivity
  have hone := hasDerivAt_const y (1 : ℝ)
  have hp := hone.div ((hid.pow 3).const_mul 3) hden
  have hd := ((hp.neg.add (hone.div hid hy.ne')).sub hid).add ((hid.pow 3).div_const 3)
  unfold bandTipPrimitive
  refine hd.congr_deriv ?_
  simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
  field_simp [hy.ne']
  ring

/-- The regular and dipole slit integrals cancel their respective window primitives
for every cutoff `s ∈ (0,1)`. -/
theorem band_finite_part_at_split {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    (∫ y in Ioo s 1, (1 - y ^ 2) * (1 + qSlit y) / y ^ 2) = -bandRegularPrimitive s ∧
    (∫ y in Ioo s 1, (1 - y ^ 2) * (1 / y ^ 4 - 1)) = -bandTipPrimitive s := by
  have hpos : ∀ y ∈ Icc s 1, 0 < y := fun y hy => hs₀.trans_le hy.1
  have hr : IntervalIntegrable (fun y => (1 - y ^ 2) * (1 + qSlit y) / y ^ 2) volume s 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hs₁.le ?_
    unfold qSlit
    refine ((continuous_const.sub (continuous_id.pow 2)).mul
      (continuous_const.add ((continuous_const.mul (continuous_id.pow 2)).div
        ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun y => show ((1 : ℝ) + y ^ 2) ^ 2 ≠ 0 by positivity)))).continuousOn.div
      (continuous_id.pow 2).continuousOn fun y hy => pow_ne_zero _ (hpos y hy).ne'
  have ht : IntervalIntegrable (fun y => (1 - y ^ 2) * (1 / y ^ 4 - 1)) volume s 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hs₁.le ?_
    exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.mul
      ((continuousOn_const.div (continuous_id.pow 4).continuousOn
        (fun y hy => pow_ne_zero _ (hpos y hy).ne')).sub continuousOn_const)
  constructor
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs₁.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hasDerivAt_bandRegularPrimitive (hpos y (by rwa [uIcc_of_le hs₁.le] at hy))) hr]
    norm_num [bandRegularPrimitive]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs₁.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hasDerivAt_bandTipPrimitive (hpos y (by rwa [uIcc_of_le hs₁.le] at hy))) ht]
    norm_num [bandTipPrimitive]

/-- General-weight size of the detuned band functional (`cts:upper-vac`, `cts:Jpf-lim`,
`ctu:upper-transfer`): for any outer datum `hG : OuterDatum W K g1 G`, the functional
`(c'^{-1/3}/c_*) 𝖡[F_δ]` is within the `O(c'^{-4/3} log c')` error budget. -/
theorem c14_combB_smallOf {W : ℝ → ℝ} {K : ℝ → ℂ} {g1 : ℝ} {G : ℂ → ℂ}
    (hG : OuterDatum W K g1 G) {Kc c : ℝ} (hc : 0 < c)
    (hδ₀ : 0 < Kc * c ^ (-1 : ℝ) * Real.log c) (hδ₁ : Kc * c ^ (-1 : ℝ) * Real.log c < 1) :
    |(c ^ (-(1 / 3) : ℝ) / cStar) *
      combB W K (fDelta G (Kc * c ^ (-1 : ℝ) * Real.log c))| ≤
      ((alphaTip / 2 + 25 * alphaC) * Kc / cStar) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  let δ := Kc * c ^ (-1 : ℝ) * Real.log c
  have hδ₀' : 0 < δ := hδ₀
  have hδ₁' : δ < 1 := hδ₁
  let B := combB W K (fDelta G δ)
  have hdet : |B + alphaTip / 2 * δ| ≤ 25 * alphaC * δ ^ 2 :=
    combB_fDelta_bounds hG hδ₀' hδ₁'
  have h₁ : |B| ≤ 25 * alphaC * δ ^ 2 + alphaTip / 2 * δ := by
    calc |B| = |(B + alphaTip / 2 * δ) - alphaTip / 2 * δ| := by ring_nf
      _ ≤ |B + alphaTip / 2 * δ| + |alphaTip / 2 * δ| := abs_sub ..
      _ ≤ _ := by
        rw [abs_of_nonneg (mul_nonneg (div_nonneg alphaTip_pos.le (by norm_num)) hδ₀'.le)]
        exact add_le_add_left hdet _
  have h₂ : |B| ≤ (alphaTip / 2 + 25 * alphaC) * δ := by
    have hsq : δ ^ 2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_right hδ₁'.le hδ₀'.le]
    have hprod := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : 0 ≤ (25 : ℝ)) alphaC_pos.le)
    linarith only [h₁, hprod]
  change |(c ^ (-(1 / 3) : ℝ) / cStar) * B| ≤ _
  have hm : 0 ≤ c ^ (-(1 / 3) : ℝ) / cStar := div_nonneg (Real.rpow_nonneg hc.le _) cStar_pos.le
  rw [abs_mul, abs_of_nonneg hm]
  refine (mul_le_mul_of_nonneg_left h₂ hm).trans_eq ?_
  dsimp only [δ]
  rw [show (-(4 / 3) : ℝ) = -(1 / 3) + (-1) by norm_num, Real.rpow_add hc]
  ring

/-- The functional appearing in C14 is itself within the error budget after
multiplication by `c'^{-1/3}/c_*`. -/
theorem c14_combB_small {K c : ℝ} (hc : 0 < c)
    (hδ₀ : 0 < K * c ^ (-1 : ℝ) * Real.log c) (hδ₁ : K * c ^ (-1 : ℝ) * Real.log c < 1) :
    |(c ^ (-(1 / 3) : ℝ) / cStar) *
      combB Wslit Kedge (fDelta Gout (K * c ^ (-1 : ℝ) * Real.log c))| ≤
      ((alphaTip / 2 + 25 * alphaC) * K / cStar) * (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  c14_combB_smallOf (g1Out_eq_g1Vir ▸ gout_outerDatum_g1Out) hc hδ₀ hδ₁

/-- The tip factor in the slit coordinate. -/
noncomputable def slitTipFactor (c y : ℝ) : ℝ :=
  |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2)) * (1 / y ^ 2 - y ^ 2)

theorem slitTipFactor_eq_epsTip (c x : ℝ) : slitTipFactor c (yOfX x) = epsTip c x := by
  unfold slitTipFactor epsTip
  rw [zpow_neg, zpow_two, one_div, pow_two]

/-- The window's two undetuned slit primitives in the normalization of C14. -/
noncomputable def slitVacuumMain (c s : ℝ) : ℝ :=
  c ^ (-(1 / 3) : ℝ) / cStar * alphaC * bandRegularPrimitive s +
    3 * |airyZero 1| / (16 * c) * bandTipPrimitive s

theorem slit_tip_coefficient {c : ℝ} (hc : 0 < c) :
    c ^ (-(1 / 3) : ℝ) / cStar * alphaC *
      (|airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2))) =
        3 * |airyZero 1| / (16 * c) := by
  have hpi := Real.pi_pos.ne'
  have hxi := xiStar_pos.ne'
  have hβ := betaTip_pos.ne'
  have htwo : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt : √(2 : ℝ) ≠ 0 := by positivity
  have hp : c ^ (2 / 3 : ℝ) / c = c ^ (-(1 / 3) : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc]
    norm_num
  rw [← hp]
  unfold cStar alphaC
  field_simp
  rw [htwo]
  ring

/-- The band mean at zero detuning is the negative of the window's undetuned
slit primitives, at the same split point. -/
theorem c14_slit_band_mean {c s : ℝ} (hc : 0 < c) (hs₀ : 0 < s) (hs₁ : s < 1) :
    (c ^ (-(1 / 3) : ℝ) / cStar * alphaC) *
      (∫ y in Ioo s 1, (1 - y ^ 2) * (1 + qSlit y + slitTipFactor c y) / y ^ 2) =
        -slitVacuumMain c s := by
  let A : ℝ := |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2))
  have hsplit : ∀ y ∈ Ioo s 1,
      (1 - y ^ 2) * (1 + qSlit y + slitTipFactor c y) / y ^ 2 =
        (1 - y ^ 2) * (1 + qSlit y) / y ^ 2 +
          A * ((1 - y ^ 2) * (1 / y ^ 4 - 1)) := by
    intro y hy
    have hy₀ := (hs₀.trans hy.1).ne'
    unfold slitTipFactor A
    field_simp [hy₀]
  have hr : IntegrableOn (fun y => (1 - y ^ 2) * (1 + qSlit y) / y ^ 2) (Ioo s 1) := by
    have hq : Continuous qSlit := by
      unfold qSlit
      exact (continuous_const.mul (continuous_id.pow 2)).div
        ((continuous_const.add (continuous_id.pow 2)).pow 2)
        (fun y => show ((1 : ℝ) + y ^ 2) ^ 2 ≠ 0 by positivity)
    have hd : ContinuousOn (fun y => (1 - y ^ 2) * (1 + qSlit y) / y ^ 2) (Icc s 1) :=
      ((continuous_const.sub (continuous_id.pow 2)).mul (continuous_const.add hq)).continuousOn.div
        (continuous_id.pow 2).continuousOn fun y hy => pow_ne_zero _ (hs₀.trans_le hy.1).ne'
    exact hd.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht : IntegrableOn (fun y => (1 - y ^ 2) * (1 / y ^ 4 - 1)) (Ioo s 1) := by
    have hd : ContinuousOn (fun y => (1 - y ^ 2) * (1 / y ^ 4 - 1)) (Icc s 1) :=
      (continuous_const.sub (continuous_id.pow 2)).continuousOn.mul
        ((continuousOn_const.div (continuous_id.pow 4).continuousOn
          (fun y (hy : y ∈ Icc s 1) => pow_ne_zero _ (hs₀.trans_le hy.1).ne')).sub continuousOn_const)
    exact hd.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨hreg, htip⟩ := band_finite_part_at_split hs₀ hs₁
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add hr (ht.const_mul A),
    integral_const_mul, hreg, htip]
  unfold slitVacuumMain
  rw [mul_add, ← mul_assoc, show c ^ (-(1 / 3) : ℝ) / cStar * alphaC * A = _ from slit_tip_coefficient hc]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit.band_finite_part_at_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_finite_part_at_split

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit.c14_combB_smallOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_combB_smallOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit.c14_combB_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_combB_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit.c14_slit_band_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_slit_band_mean

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit
