module

public import FormalResearch.ModularBootstrap.Constants

/-!
# `pmix:jets`, base declarations: `JetAmplitude`, the chart `x(t)` and the shift integral

The source-independent part of `Mixtures/Jets.lean`: the hypotheses `JetAmplitude` of `ctu:jets` on an amplitude `A`, the chart
`x(t) = π⁻¹ arsinh √q`, `q = √(1+t²)`, and the shift integral `∫₀^∞ x'(t)/t dt = ξ_*/√2` (`shift_integral`).  None of
these mentions `ShiftSource`; this module imports neither `Mixtures.Source` nor `Mixtures.WeightAxioms`, so the `FiveTerm/Upper*`
files that need them do not depend on the source representation.  `Mixtures/Jets.lean` re-exports it.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap


/-- The hypotheses of `ctu:jets` on an amplitude `A`: real analytic on a neighbourhood of `[ξ_*, ∞)`,
bounded above and below by positive constants, with bounded derivative there. -/
structure JetAmplitude (A : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ A (Ici xiStar)
  lower : ∃ lo : ℝ, 0 < lo ∧ ∀ x : ℝ, xiStar ≤ x → lo ≤ A x
  upper : ∃ hi : ℝ, ∀ x : ℝ, xiStar ≤ x → A x ≤ hi
  deriv_bdd : ∃ D : ℝ, ∀ x : ℝ, xiStar ≤ x → |deriv A x| ≤ D

/-! ### The chart `x(t)` of `ctu:jets` and the shift integral -/

/-- `q(t) = √(1 + t²)`. -/
noncomputable def qChart (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

lemma qChart_pos (t : ℝ) : 0 < qChart t := Real.sqrt_pos.2 (by positivity)

lemma qChart_sq (t : ℝ) : qChart t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

lemma one_le_qChart (t : ℝ) : 1 ≤ qChart t := by
  unfold qChart; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])

lemma qChart_hasDerivAt (t : ℝ) : HasDerivAt qChart (t / qChart t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  have := h1.sqrt (by positivity)
  unfold qChart
  convert this using 1
  field_simp

/-- The chart `x(t) = π⁻¹ arsinh √q(t)` of `ctu:jets` (`x(0) = ξ_*`, `x(t) ≥ ξ_*`). -/
noncomputable def xChart (t : ℝ) : ℝ := Real.arsinh (Real.sqrt (qChart t)) / π

lemma xChart_zero : xChart 0 = xiStar := by
  unfold xChart xiStar qChart
  simp

lemma xiStar_le_xChart (t : ℝ) : xiStar ≤ xChart t := by
  unfold xChart xiStar
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  refine Real.arsinh_le_arsinh.2 ?_
  exact Real.one_le_sqrt.2 (one_le_qChart t)

/-- `x'(t) = t / (2π q^{3/2} √(1+q))`, so `x'(t)/t = 1/(2π q^{3/2} √(1+q))` (the weight `ℓ`-factor of `ctu:jets`). -/
lemma xChart_hasDerivAt (t : ℝ) :
    HasDerivAt xChart (t / (2 * π * (qChart t * Real.sqrt (qChart t)) * Real.sqrt (1 + qChart t))) t := by
  have hq := qChart_hasDerivAt t
  have hqp := qChart_pos t
  have hr := hq.sqrt hqp.ne'
  have ha := hr.arsinh
  have := ha.div_const π
  unfold xChart
  convert this using 1
  have h1 : Real.sqrt (qChart t) ^ 2 = qChart t := Real.sq_sqrt hqp.le
  have hs : 0 < Real.sqrt (qChart t) := Real.sqrt_pos.2 hqp
  rw [h1]
  simp only [smul_eq_mul]
  field_simp

/-- The integrand of the shift integral, `x'(t)/t = 1 / (2π q^{3/2} √(1+q))`. -/
noncomputable def shiftDensity (t : ℝ) : ℝ :=
  1 / (2 * π * (qChart t * Real.sqrt (qChart t)) * Real.sqrt (1 + qChart t))

/-- The antiderivative `(π√2)⁻¹ arsinh(t/(1+q))` of `shiftDensity` (`v = tanh(u/2)`, `t = sinh u`). -/
noncomputable def shiftPrim (t : ℝ) : ℝ := Real.arsinh (t / (1 + qChart t)) / (π * Real.sqrt 2)

lemma shiftPrim_hasDerivAt (t : ℝ) : HasDerivAt shiftPrim (shiftDensity t) t := by
  have hq := qChart_hasDerivAt t
  have hqp := qChart_pos t
  have h1q : 0 < 1 + qChart t := by linarith
  have hv : HasDerivAt (fun t => t / (1 + qChart t)) (1 / (qChart t * (1 + qChart t))) t := by
    have h0 := (hasDerivAt_id t).div (hq.const_add 1) h1q.ne'
    have h2 := qChart_sq t
    have e : (1 * (1 + qChart t) - id t * (t / qChart t)) / (1 + qChart t) ^ 2 =
        1 / (qChart t * (1 + qChart t)) := by
      simp only [id]
      field_simp
      nlinarith [h2]
    exact h0.congr_deriv e
  have ha := hv.arsinh
  have := ha.div_const (π * Real.sqrt 2)
  unfold shiftPrim shiftDensity
  convert this using 1
  have h2 := qChart_sq t
  have hsq : 1 + (t / (1 + qChart t)) ^ 2 = 2 * qChart t / (1 + qChart t) := by
    field_simp
    nlinarith [h2]
  rw [hsq]
  have hs : 0 < Real.sqrt (qChart t) := Real.sqrt_pos.2 hqp
  have hs1 : 0 < Real.sqrt (1 + qChart t) := Real.sqrt_pos.2 h1q
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp only [smul_eq_mul]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  have e1 : Real.sqrt (qChart t) ^ 2 = qChart t := Real.sq_sqrt hqp.le
  have e2 : Real.sqrt (1 + qChart t) ^ 2 = 1 + qChart t := Real.sq_sqrt h1q.le
  have e3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [e1, e2, e3]

lemma shiftDensity_nonneg (t : ℝ) : 0 ≤ shiftDensity t := by
  unfold shiftDensity
  have := qChart_pos t
  positivity

lemma shiftPrim_zero : shiftPrim 0 = 0 := by
  unfold shiftPrim qChart
  simp

lemma tendsto_shiftPrim : Tendsto shiftPrim atTop (𝓝 (xiStar / Real.sqrt 2)) := by
  have hv : Tendsto (fun t : ℝ => t / (1 + qChart t)) atTop (𝓝 1) := by
    have hup : ∀ t : ℝ, 0 < t → t / (1 + qChart t) ≤ 1 := fun t ht => by
      rw [div_le_one (by linarith [qChart_pos t])]
      have : t ≤ qChart t := by
        unfold qChart
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
      linarith
    have hlow : ∀ t : ℝ, 0 < t → 1 - 2 / t ≤ t / (1 + qChart t) := fun t ht => by
      have hq := qChart_pos t
      have hqt : t ≤ qChart t := by
        unfold qChart
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
      have hqt2 : qChart t ≤ t + 1 / t := by
        have h2 := qChart_sq t
        have : qChart t ^ 2 ≤ (t + 1 / t) ^ 2 := by
          have : (t + 1 / t) ^ 2 = t ^ 2 + 2 + 1 / t ^ 2 := by field_simp; ring
          rw [h2, this]
          have : 0 ≤ 1 / t ^ 2 := by positivity
          linarith
        exact le_of_sq_le_sq (by simpa using this) (by positivity) |>.trans_eq rfl
      rw [le_div_iff₀ (by linarith)]
      have h3 : 1 - 2 / t = (t - 2) / t := by field_simp
      rw [h3, div_mul_eq_mul_div, div_le_iff₀ ht]
      nlinarith [hqt2, mul_pos ht ht, show t * (1 / t) = 1 by field_simp]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Filter.eventually_atTop.2 ⟨1, fun t ht => hlow t (by linarith)⟩)
      (Filter.eventually_atTop.2 ⟨1, fun t ht => hup t (by linarith)⟩)
    have : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have h1 := (Real.continuous_arsinh.tendsto 1).comp hv
  have h2 := h1.div_const (π * Real.sqrt 2)
  have e : xiStar / Real.sqrt 2 = Real.arsinh 1 / (π * Real.sqrt 2) := by
    unfold xiStar; field_simp
  rw [e]
  exact h2

/-- **The shift integral** (`pmix:jets`, proof): `∫₀^∞ x'(t)/t dt = ∫₀^∞ dt / (2π q^{3/2} √(1+q)) = ξ_*/√2`. -/
theorem shift_integral : ∫ t in Ioi (0 : ℝ), shiftDensity t = xiStar / Real.sqrt 2 := by
  have hcont : ContinuousWithinAt shiftPrim (Ici 0) 0 :=
    (HasDerivAt.continuousAt (shiftPrim_hasDerivAt 0)).continuousWithinAt
  have hint : IntegrableOn shiftDensity (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont (fun t _ => shiftPrim_hasDerivAt t)
      (fun t _ => shiftDensity_nonneg t) tendsto_shiftPrim
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun t _ => shiftPrim_hasDerivAt t) hint
    tendsto_shiftPrim
  rw [this, shiftPrim_zero, sub_zero]

/-- `x'(t) / t = shiftDensity t` for `t ≠ 0`. -/
lemma xChart_deriv_div (t : ℝ) (ht : t ≠ 0) : deriv xChart t / t = shiftDensity t := by
  rw [(xChart_hasDerivAt t).deriv]
  unfold shiftDensity
  field_simp

/-- `F_A(t) = log (A(x(t)) / A(ξ_*))` (`f` of `pmix:f-ell`). -/
noncomputable def logAmp (A : ℝ → ℝ) (t : ℝ) : ℝ := Real.log (A (xChart t) / A xiStar)

lemma continuous_xChart : Continuous xChart :=
  continuous_iff_continuousAt.2 fun t => (xChart_hasDerivAt t).continuousAt

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.shift_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_integral

end FormalResearch.ModularBootstrap.Mixtures
