module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainWeights

/-!
# SPIN-Z Part A: the Narain weight `g` is a probability density, `int_0^infty g = 1`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`: `g(R) = 3 sqrt 3/(pi (R^3 + R^{-3}))`
(`gNar`), whose normalisation `int_0^infty g(R) dR = 1` makes the `(0,0)` atom of `B` have weight
`2 Lambda_a int g_sing >= 2 Lambda_a > 2`.  Proof by the explicit antiderivative
`H(R) = (1/6) log((R^4 - R^2 + 1)/(R^2 + 1)^2) + (1/sqrt 3) arctan((2R^2 - 1)/sqrt 3)`,
`H'(R) = 2 R^3/(1 + R^6) = (2 pi/(3 sqrt 3)) g(R)`, `H(0) = -pi/(6 sqrt 3)`, `H(infty) = pi/(2 sqrt 3)`.
-/

@[expose] public section

open scoped Real Topology
open MeasureTheory Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Antiderivative of `2 R^3/(1 + R^6)`. -/
noncomputable def gH (R : ℝ) : ℝ :=
  (1 / 6) * Real.log ((R ^ 4 - R ^ 2 + 1) / (R ^ 2 + 1) ^ 2) +
    (1 / Real.sqrt 3) * Real.arctan ((2 * R ^ 2 - 1) / Real.sqrt 3)

lemma quad_pos (R : ℝ) : 0 < R ^ 4 - R ^ 2 + 1 := by nlinarith [sq_nonneg (R ^ 2 - 1 / 2)]

lemma hasDerivAt_gH (R : ℝ) : HasDerivAt gH (2 * R ^ 3 / (1 + R ^ 6)) R := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq := quad_pos R
  have hp : 0 < (R ^ 2 + 1) ^ 2 := by positivity
  -- log term
  have hnum : HasDerivAt (fun R : ℝ => R ^ 4 - R ^ 2 + 1) (4 * R ^ 3 - 2 * R) R := by
    have := ((hasDerivAt_pow 4 R).sub (hasDerivAt_pow 2 R)).add_const 1
    convert this using 1; simp
  have hden : HasDerivAt (fun R : ℝ => (R ^ 2 + 1) ^ 2) (2 * (R ^ 2 + 1) * (2 * R)) R := by
    have h1 : HasDerivAt (fun R : ℝ => R ^ 2 + 1) (2 * R) R := by
      simpa using (hasDerivAt_pow 2 R).add_const 1
    have := h1.pow 2
    convert this using 1; simp
  have hlog : HasDerivAt (fun R : ℝ => Real.log ((R ^ 4 - R ^ 2 + 1) / (R ^ 2 + 1) ^ 2))
      (((4 * R ^ 3 - 2 * R) * (R ^ 2 + 1) ^ 2 - (R ^ 4 - R ^ 2 + 1) * (2 * (R ^ 2 + 1) * (2 * R))) /
        ((R ^ 2 + 1) ^ 2) ^ 2 / ((R ^ 4 - R ^ 2 + 1) / (R ^ 2 + 1) ^ 2)) R :=
    (hnum.div hden hp.ne').log (div_pos hq hp).ne'
  -- arctan term
  have harg : HasDerivAt (fun R : ℝ => (2 * R ^ 2 - 1) / Real.sqrt 3) (4 * R / Real.sqrt 3) R := by
    have := (((hasDerivAt_pow 2 R).const_mul 2).sub_const 1).div_const (Real.sqrt 3)
    convert this using 1; simp; ring
  have hat := harg.arctan
  have hall := (hlog.const_mul (1 / 6)).add (hat.const_mul (1 / Real.sqrt 3))
  refine hall.congr_deriv ?_
  have hd : (R ^ 2 + 1) ≠ 0 := by positivity
  have hpoly : 1 + R ^ 6 = (R ^ 2 + 1) * (R ^ 4 - R ^ 2 + 1) := by ring
  rw [hpoly]
  have hq' : R ^ 4 - R ^ 2 + 1 ≠ 0 := hq.ne'
  have e1 : 1 + ((2 * R ^ 2 - 1) / Real.sqrt 3) ^ 2 = (4 * R ^ 4 - 4 * R ^ 2 + 4) / 3 := by
    rw [div_pow, h3s]; field_simp; ring
  have hs3 : 1 / Real.sqrt 3 * (4 * R / Real.sqrt 3) = 4 * R / 3 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have e3 : 1 / Real.sqrt 3 * (1 / (1 + ((2 * R ^ 2 - 1) / Real.sqrt 3) ^ 2) * (4 * R / Real.sqrt 3)) =
      4 * R / 3 * (1 / ((4 * R ^ 4 - 4 * R ^ 2 + 4) / 3)) := by
    rw [← hs3, e1]; ring
  rw [e3]
  have hq4 : 4 * R ^ 4 - 4 * R ^ 2 + 4 ≠ 0 := by nlinarith [quad_pos R]
  field_simp
  ring

lemma gH_zero : gH 0 = -(π / (6 * Real.sqrt 3)) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  unfold gH
  have : (2 * (0 : ℝ) ^ 2 - 1) / Real.sqrt 3 = -(1 / Real.sqrt 3) := by ring
  rw [this, Real.arctan_neg]
  have h := Real.arctan_inv_sqrt_three
  have e : 1 / Real.sqrt 3 = (Real.sqrt 3)⁻¹ := one_div _
  rw [e, h]
  norm_num
  field_simp

lemma tendsto_gH : Tendsto gH atTop (𝓝 (π / (2 * Real.sqrt 3))) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  -- ratio -> 1
  have hu : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (two_ne_zero)).inv_tendsto_atTop
  have hr : Tendsto (fun R : ℝ => (1 - (R ^ 2)⁻¹ + ((R ^ 2)⁻¹) ^ 2) / (1 + (R ^ 2)⁻¹) ^ 2) atTop
      (𝓝 ((1 - 0 + 0 ^ 2) / (1 + 0) ^ 2)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hu).add (hu.pow 2)).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add hu).pow 2) (by norm_num)
  have hrat : Tendsto (fun R : ℝ => (R ^ 4 - R ^ 2 + 1) / (R ^ 2 + 1) ^ 2) atTop (𝓝 1) := by
    have h1 : (1 - 0 + 0 ^ 2) / (1 + 0) ^ 2 = (1 : ℝ) := by norm_num
    rw [h1] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    field_simp
  have hlog : Tendsto (fun R : ℝ => Real.log ((R ^ 4 - R ^ 2 + 1) / (R ^ 2 + 1) ^ 2)) atTop (𝓝 0) := by
    simpa using (hrat.log one_ne_zero)
  have harg : Tendsto (fun R : ℝ => (2 * R ^ 2 - 1) / Real.sqrt 3) atTop atTop := by
    refine Tendsto.atTop_div_const h3 ?_
    refine tendsto_atTop_add_const_right _ _ ?_
    exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
  have hat : Tendsto (fun R : ℝ => Real.arctan ((2 * R ^ 2 - 1) / Real.sqrt 3)) atTop (𝓝 (π / 2)) :=
    ((Real.tendsto_arctan_atTop).mono_right nhdsWithin_le_nhds).comp harg
  have := (hlog.const_mul (1 / 6)).add (hat.const_mul (1 / Real.sqrt 3))
  have e : (1 / 6 * 0 + 1 / Real.sqrt 3 * (π / 2)) = π / (2 * Real.sqrt 3) := by field_simp; ring
  rw [e] at this
  exact this

lemma gNar_eq_deriv {R : ℝ} (hR : 0 < R) :
    gNar R = (3 * Real.sqrt 3 / (2 * π)) * (2 * R ^ 3 / (1 + R ^ 6)) := by
  unfold gNar
  have : R ^ 3 + (R ^ 3) ⁻¹ = (1 + R ^ 6) / R ^ 3 := by field_simp; ring
  rw [this]
  have hp := Real.pi_pos
  field_simp

lemma gNar_pieces :
    (∀ R ∈ Set.Ici (0 : ℝ), HasDerivAt (fun R => (3 * Real.sqrt 3 / (2 * π)) * gH R)
        ((3 * Real.sqrt 3 / (2 * π)) * (2 * R ^ 3 / (1 + R ^ 6))) R) ∧
      (∀ R ∈ Set.Ioi (0 : ℝ), 0 ≤ (3 * Real.sqrt 3 / (2 * π)) * (2 * R ^ 3 / (1 + R ^ 6))) ∧
      Tendsto (fun R => (3 * Real.sqrt 3 / (2 * π)) * gH R) atTop
        (𝓝 ((3 * Real.sqrt 3 / (2 * π)) * (π / (2 * Real.sqrt 3)))) := by
  have hp := Real.pi_pos
  refine ⟨fun R _ => (hasDerivAt_gH R).const_mul _, fun R hR => ?_, tendsto_gH.const_mul _⟩
  have : 0 < R := hR
  positivity

/-- `g` is integrable on `(0, infty)`. -/
theorem integrableOn_gNar : IntegrableOn gNar (Set.Ioi 0) := by
  obtain ⟨h1, h2, h3⟩ := gNar_pieces
  have hI := integrableOn_Ioi_deriv_of_nonneg' h1 h2 h3
  exact hI.congr_fun (fun R hR => (gNar_eq_deriv hR).symm) measurableSet_Ioi

/-- **`int_0^infty g(R) dR = 1`**. -/
theorem integral_gNar : ∫ R in Set.Ioi (0 : ℝ), gNar R = 1 := by
  have hp := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  obtain ⟨h1, h2, h3'⟩ := gNar_pieces
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' h1 h2 h3'
  have e : ∫ R in Set.Ioi (0 : ℝ), gNar R =
      ∫ R in Set.Ioi (0 : ℝ), (3 * Real.sqrt 3 / (2 * π)) * (2 * R ^ 3 / (1 + R ^ 6)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun R hR => gNar_eq_deriv hR)
  rw [e, h]
  simp only [gH_zero]
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_gNar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integral_gNar

end FormalResearch.ModularBootstrap.Spin.SpinZ
