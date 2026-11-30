module

public import Mathlib

/-!
# FIVE-U package E0: the arctan factor `A_δ(w)`

`A_δ(w) = ∫_{1-δ}^1 dt/(1 + t² w)` is holomorphic on `|w| < 1`, `|A_δ(w)| ≤ δ/(1-|w|)`, `A_δ(0) = δ`, and it factors the slit phase:
`arctan y - arctan((1-δ) y) = y A_δ(y²)` (`y ∈ ℝ`) and `artanh u - artanh((1-δ)u) = u A_δ(-u²)` (`|u| < 1`), the odd-in-`y`
holomorphic factorisation behind the holomorphic extension of `Ψ_δ` across the tip (`E0`).  Class: proved.
-/

@[expose] public section

open Complex Metric Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0

/-- `A_δ(w) = ∫_{1-δ}^1 1/(1 + t² w) dt`. -/
noncomputable def aArc (δ : ℝ) (w : ℂ) : ℂ := ∫ t in (1 - δ)..1, 1 / (1 + (t : ℂ) ^ 2 * w)

lemma aArc_denom_ne {ρ : ℝ} {w : ℂ} (hw : ‖w‖ ≤ ρ) (_hρ : ρ < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - ρ ≤ ‖1 + (t : ℂ) ^ 2 * w‖ := by
  have h1 : ‖(t : ℂ) ^ 2 * w‖ ≤ ρ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    have : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have h0 : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith only [this, hw, h0]
  have := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) ^ 2 * w))
  rw [norm_neg, sub_neg_eq_add] at this
  rw [norm_one] at this
  linarith only [this, h1]

lemma aArc_norm_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1) :
    ‖aArc δ w‖ ≤ δ / (1 - ρ) := by
  unfold aArc
  have hb : ∀ t ∈ Ι (1 - δ) 1, ‖1 / (1 + (t : ℂ) ^ 2 * w)‖ ≤ 1 / (1 - ρ) := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    have hd := aArc_denom_ne hw hρ (by linarith [ht.1]) ht.2
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by linarith) hd
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (by linarith)] at this
  calc _ ≤ 1 / (1 - ρ) * (1 - (1 - δ)) := this
    _ = δ / (1 - ρ) := by ring

lemma aArc_zero (δ : ℝ) : aArc δ 0 = (δ : ℂ) := by
  unfold aArc
  simp only [mul_zero, add_zero, div_one]
  rw [intervalIntegral.integral_const]
  simp

lemma aArc_hasDerivAt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {w0 : ℂ} (hw0 : ‖w0‖ < 1) :
    DifferentiableAt ℂ (aArc δ) w0 := by
  obtain ⟨ρ, hρ0, hρ1⟩ : ∃ ρ : ℝ, ‖w0‖ < ρ ∧ ρ < 1 := ⟨(‖w0‖ + 1) / 2, by linarith, by linarith⟩
  have hs : closedBall (0 : ℂ) ρ ∈ 𝓝 w0 :=
    mem_of_superset (isOpen_ball.mem_nhds (by simpa using hρ0)) (ball_subset_closedBall)
  have hden : ∀ w ∈ closedBall (0 : ℂ) ρ, ∀ t ∈ Ι (1 - δ) 1, 1 + (t : ℂ) ^ 2 * w ≠ 0 := by
    intro w hw t ht
    rw [uIoc_of_le (by linarith)] at ht
    have hd := aArc_denom_ne (mem_closedBall_zero_iff.mp hw) hρ1 (by linarith [ht.1]) ht.2
    intro h0
    rw [h0, norm_zero] at hd
    linarith
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 1 - δ) (b := 1) (x₀ := w0) (s := closedBall (0 : ℂ) ρ)
    (F := fun (w : ℂ) (t : ℝ) => 1 / (1 + (t : ℂ) ^ 2 * w))
    (F' := fun (w : ℂ) (t : ℝ) => -((t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2 * w) ^ 2)
    (bound := fun _ => 1 / (1 - ρ) ^ 2) hs ?_ ?_ ?_ ?_ ?_ ?_
  · exact hmain.2.differentiableAt
  · exact Filter.Eventually.of_forall fun w => Measurable.aestronglyMeasurable (by fun_prop)
  · have hc : ContinuousOn (fun t : ℝ => 1 / (1 + (t : ℂ) ^ 2 * w0)) (uIcc (1 - δ) 1) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      have hd := aArc_denom_ne (ρ := ρ) (w := w0) hρ0.le hρ1 (by linarith [ht.1]) ht.2
      intro h0
      rw [h0, norm_zero] at hd
      linarith
    exact hc.intervalIntegrable
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall fun t ht w hw => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hd := aArc_denom_ne (mem_closedBall_zero_iff.mp hw) hρ1 (by linarith [ht.1]) ht.2
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have h1 : 0 < 1 - ρ := by linarith
    rw [norm_div, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht.2]
    exact div_le_div₀ zero_le_one ht2 (by positivity) (pow_le_pow_left₀ h1.le hd 2)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht w hw => ?_
    have hne := hden w hw t ht
    have h1 : HasDerivAt (fun w : ℂ => 1 + (t : ℂ) ^ 2 * w) ((t : ℂ) ^ 2) w := by
      simpa using ((hasDerivAt_id w).const_mul ((t : ℂ) ^ 2)).const_add 1
    have := (hasDerivAt_const w (1 : ℂ)).div h1 hne
    refine HasDerivAt.congr_deriv this ?_
    ring

/-- The real form of `A_δ` on real `w`. -/
noncomputable def aArcR (δ w : ℝ) : ℝ := ∫ t in (1 - δ)..1, 1 / (1 + t ^ 2 * w)

lemma aArc_ofReal (δ w : ℝ) : aArc δ (w : ℂ) = ((aArcR δ w : ℝ) : ℂ) := by
  unfold aArc aArcR
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast; rfl

/-- `arctan y - arctan((1-δ) y) = y A_δ(y²)`. -/
lemma arctan_sub_eq (δ y : ℝ) :
    Real.arctan y - Real.arctan ((1 - δ) * y) = y * aArcR δ (y ^ 2) := by
  unfold aArcR
  have hd : ∀ t ∈ uIcc (1 - δ) 1, HasDerivAt (fun t : ℝ => Real.arctan (t * y)) (y * (1 / (1 + t ^ 2 * y ^ 2))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t * y) y t := by simpa using (hasDerivAt_id t).mul_const y
    have := (Real.hasDerivAt_arctan (t * y)).comp t h1
    refine HasDerivAt.congr_deriv this ?_
    ring
  have hc : Continuous fun t : ℝ => y * (1 / (1 + t ^ 2 * y ^ 2)) := by
    refine continuous_const.mul (Continuous.div continuous_const (by fun_prop) fun t => by positivity)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]
  simp

/-- The logarithmic form: `((log(1-u) - log(1-(1-δ)u)) - (log(1+u) - log(1+(1-δ)u)))/4 = -(u/2) A_δ(-u²)` for `|u| < 1`,
`0 ≤ δ ≤ 1`. -/
lemma log_sub_eq {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| < 1) :
    ((Real.log (1 - u) - Real.log (1 - (1 - δ) * u)) - (Real.log (1 + u) - Real.log (1 + (1 - δ) * u))) / 4 =
      -(u / 2) * aArcR δ (-u ^ 2) := by
  unfold aArcR
  have hpos : ∀ t ∈ uIcc (1 - δ) 1, 0 < 1 - t * u ∧ 0 < 1 + t * u := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have h0 : 0 ≤ t := by linarith [ht.1]
    have h1 : |t * u| < 1 := by
      rw [abs_mul, abs_of_nonneg h0]
      calc t * |u| ≤ 1 * |u| := by nlinarith only [ht.2, abs_nonneg u]
        _ < 1 := by linarith
    rw [abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hd : ∀ t ∈ uIcc (1 - δ) 1, HasDerivAt (fun t : ℝ => (Real.log (1 - t * u) - Real.log (1 + t * u)) / 4)
      (-(u / 2) * (1 / (1 + t ^ 2 * -u ^ 2))) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hpos t ht
    have e1 : HasDerivAt (fun t : ℝ => 1 - t * u) (-u) t := by
      simpa using (hasDerivAt_id t).mul_const u |>.const_sub 1
    have e2 : HasDerivAt (fun t : ℝ => 1 + t * u) u t := by
      simpa using (hasDerivAt_id t).mul_const u |>.const_add 1
    have := ((e1.log h1.ne').sub (e2.log h2.ne')).div_const 4
    refine HasDerivAt.congr_deriv this ?_
    have h3 : 1 + t ^ 2 * -u ^ 2 = (1 - t * u) * (1 + t * u) := by ring
    rw [h3]
    have key : ∀ p : ℝ, 1 - p ≠ 0 → 1 + p ≠ 0 →
        (-u / (1 - p) - u / (1 + p)) / 4 = -(u / 2) * (1 / ((1 - p) * (1 + p))) := by
      intro p n1 n2
      field_simp
      ring
    exact key (t * u) h1.ne' h2.ne'
  have hc : ContinuousOn (fun t : ℝ => -(u / 2) * (1 / (1 + t ^ 2 * -u ^ 2))) (uIcc (1 - δ) 1) := by
    refine continuousOn_const.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_)
    obtain ⟨h1, h2⟩ := hpos t ht
    have h3 : 1 + t ^ 2 * -u ^ 2 = (1 - t * u) * (1 + t * u) := by ring
    rw [h3]; positivity
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]
  simp only [one_mul]
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
