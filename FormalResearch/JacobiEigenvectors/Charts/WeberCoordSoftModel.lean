module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeber
public import FormalResearch.JacobiEigenvectors.Charts.SoftParabolicCylinder
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometryStatements
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometrySoftUnif
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZeroCore

/-!
# Paper J, Phase II (WP3a, part 1): model and soft-side actions for the soft Weber–Langer coordinate

Split from `WeberCoordSoft.lean`. Contains the desingularised model action `Ftilde` and `Fmod`
with their monotonicity and inversion (section 1), the general 1D implicit differentiation within a
set (section 2), and the physical soft action `softA`, `softAtilde`, the function `softWeberY` and
the compact domain `softDomain` (section 3). The headline `exists_soft_weber_coord` stays in
`WeberCoordSoft.lean`, which imports this module.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-! ### 1. Desingularised model forbidden action `Ftilde` (`eq:smo-RS.11`) -/

/-- Desingularised model forbidden action (`eq:smo-RS.11`):
`Ftilde u z = (z / 4) sqrt(z^2 - 4 u) - u log(z + sqrt(z^2 - 4 u)) + u log 2`.
For `u >= 0` and `z >= 2 sqrt u`, `F(u, z) = Ftilde u z + (1/2) u log u` equals
`int_u^{z^2/4} arccosh(z / (2 sqrt v)) dv`. -/
def Ftilde (u z : ℝ) : ℝ :=
  (z / 4) * Real.sqrt (z ^ 2 - 4 * u) - u * Real.log (z + Real.sqrt (z ^ 2 - 4 * u)) + u * Real.log 2

/-- Full model forbidden action `F(u, z) = Ftilde u z + (1/2) u log u`. -/
def Fmod (u z : ℝ) : ℝ := Ftilde u z + (1 / 2) * u * Real.log u

lemma Ftilde_zero_left (z : ℝ) (hz : 0 ≤ z) : Ftilde 0 z = z ^ 2 / 4 := by
  unfold Ftilde
  simp only [mul_zero, sub_zero, zero_mul, add_zero, Real.sqrt_sq hz]
  ring

lemma Fmod_zero_left (z : ℝ) (hz : 0 ≤ z) : Fmod 0 z = z ^ 2 / 4 := by
  unfold Fmod
  rw [Ftilde_zero_left z hz]
  simp

lemma Fmod_diag {u : ℝ} (hu : 0 ≤ u) : Fmod u (2 * Real.sqrt u) = 0 := by
  unfold Fmod Ftilde
  have hsq : (2 * Real.sqrt u) ^ 2 - 4 * u = 0 := by
    rw [mul_pow, Real.sq_sqrt hu]; ring
  rw [hsq, Real.sqrt_zero, mul_zero, add_zero, zero_sub]
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hpos).ne', Real.log_sqrt hpos.le]
    ring

lemma hasDerivAt_Ftilde_z {u z : ℝ} (hz : 0 < z) (h : 4 * u < z ^ 2) :
    HasDerivAt (Ftilde u) ((1 / 2) * Real.sqrt (z ^ 2 - 4 * u)) z := by
  have hd : 0 < z ^ 2 - 4 * u := by linarith
  have hs : 0 < Real.sqrt (z ^ 2 - 4 * u) := Real.sqrt_pos.mpr hd
  have hsq : Real.sqrt (z ^ 2 - 4 * u) ^ 2 = z ^ 2 - 4 * u := Real.sq_sqrt hd.le
  have hpos : 0 < z + Real.sqrt (z ^ 2 - 4 * u) := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 4 * u) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).sub_const (4 * u)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - 4 * u)) (z / Real.sqrt (z ^ 2 - 4 * u)) z := by
    convert h1.sqrt hd.ne' using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ => t / 4 * Real.sqrt (t ^ 2 - 4 * u))
      ((1 / 4) * Real.sqrt (z ^ 2 - 4 * u) + (z / 4) * (z / Real.sqrt (z ^ 2 - 4 * u))) z := by
    have h := ((hasDerivAt_id' z).div_const 4).mul h2
    refine h.congr_deriv ?_
    ring
  have h4 : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 - 4 * u)))
      ((1 + z / Real.sqrt (z ^ 2 - 4 * u)) / (z + Real.sqrt (z ^ 2 - 4 * u))) z :=
    ((hasDerivAt_id' z).add h2).log hpos.ne'
  have h5 : HasDerivAt (Ftilde u)
      (((1 / 4) * Real.sqrt (z ^ 2 - 4 * u) + (z / 4) * (z / Real.sqrt (z ^ 2 - 4 * u))) -
        u * ((1 + z / Real.sqrt (z ^ 2 - 4 * u)) / (z + Real.sqrt (z ^ 2 - 4 * u))) + 0) z := by
    unfold Ftilde
    exact (h3.sub (h4.const_mul u)).add (hasDerivAt_const z _)
  refine h5.congr_deriv ?_
  have hne1 : Real.sqrt (z ^ 2 - 4 * u) ≠ 0 := hs.ne'
  have hne2 : z + Real.sqrt (z ^ 2 - 4 * u) ≠ 0 := hpos.ne'
  field_simp
  nlinarith only [hsq, hs, hz]

lemma hasDerivAt_Ftilde_u {u z : ℝ} (hz : 0 < z) (h : 4 * u < z ^ 2) :
    HasDerivAt (fun v => Ftilde v z) (-(1 / 2) - Real.log ((z + Real.sqrt (z ^ 2 - 4 * u)) / 2)) u := by
  have hd : 0 < z ^ 2 - 4 * u := by linarith
  have hs : 0 < Real.sqrt (z ^ 2 - 4 * u) := Real.sqrt_pos.mpr hd
  have hsq : Real.sqrt (z ^ 2 - 4 * u) ^ 2 = z ^ 2 - 4 * u := Real.sq_sqrt hd.le
  have hpos : 0 < z + Real.sqrt (z ^ 2 - 4 * u) := by linarith
  have h1 : HasDerivAt (fun v : ℝ => z ^ 2 - 4 * v) (-4) u := by
    convert (hasDerivAt_const u (z ^ 2)).sub ((hasDerivAt_id' u).const_mul 4) using 1
    ring
  have h2 : HasDerivAt (fun v : ℝ => Real.sqrt (z ^ 2 - 4 * v)) (-2 / Real.sqrt (z ^ 2 - 4 * u)) u := by
    convert h1.sqrt hd.ne' using 1
    ring
  have h3 : HasDerivAt (fun v : ℝ => z / 4 * Real.sqrt (z ^ 2 - 4 * v))
      ((z / 4) * (-2 / Real.sqrt (z ^ 2 - 4 * u))) u := h2.const_mul (z / 4)
  have h4 : HasDerivAt (fun v : ℝ => Real.log (z + Real.sqrt (z ^ 2 - 4 * v)))
      ((-2 / Real.sqrt (z ^ 2 - 4 * u)) / (z + Real.sqrt (z ^ 2 - 4 * u))) u := by
    simpa using ((hasDerivAt_const u z).add h2).log hpos.ne'
  have h5 : HasDerivAt (fun v : ℝ => v * Real.log (z + Real.sqrt (z ^ 2 - 4 * v)))
      (1 * Real.log (z + Real.sqrt (z ^ 2 - 4 * u)) +
        u * ((-2 / Real.sqrt (z ^ 2 - 4 * u)) / (z + Real.sqrt (z ^ 2 - 4 * u)))) u :=
    (hasDerivAt_id u).mul h4
  have h6 : HasDerivAt (fun v : ℝ => v * Real.log 2) (1 * Real.log 2) u :=
    (hasDerivAt_id u).mul_const (Real.log 2)
  have h7 : HasDerivAt (fun v => Ftilde v z)
      ((z / 4) * (-2 / Real.sqrt (z ^ 2 - 4 * u)) -
        (1 * Real.log (z + Real.sqrt (z ^ 2 - 4 * u)) +
          u * ((-2 / Real.sqrt (z ^ 2 - 4 * u)) / (z + Real.sqrt (z ^ 2 - 4 * u)))) +
        1 * Real.log 2) u := by
    unfold Ftilde
    exact (h3.sub h5).add h6
  refine h7.congr_deriv ?_
  rw [Real.log_div hpos.ne' (by norm_num)]
  have hne1 : Real.sqrt (z ^ 2 - 4 * u) ≠ 0 := hs.ne'
  have hne2 : z + Real.sqrt (z ^ 2 - 4 * u) ≠ 0 := hpos.ne'
  have halg : (z / 4) * (-2 / Real.sqrt (z ^ 2 - 4 * u)) -
      u * ((-2 / Real.sqrt (z ^ 2 - 4 * u)) / (z + Real.sqrt (z ^ 2 - 4 * u))) = -(1 / 2) := by
    field_simp
    nlinarith only [hsq]
  linarith only [halg]

lemma arccoshR_div_two_sqrt {v z : ℝ} (hv : 0 < v) (h : 4 * v ≤ z ^ 2) (hz : 0 < z) :
    arccoshR (z / (2 * Real.sqrt v)) = Real.log (z + Real.sqrt (z ^ 2 - 4 * v)) - Real.log 2 - (1 / 2) * Real.log v := by
  unfold arccoshR
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hd : 0 ≤ z ^ 2 - 4 * v := by linarith
  have hsqrt : Real.sqrt ((z / (2 * Real.sqrt v)) ^ 2 - 1) = Real.sqrt (z ^ 2 - 4 * v) / (2 * Real.sqrt v) := by
    have h1 : (z / (2 * Real.sqrt v)) ^ 2 - 1 = (z ^ 2 - 4 * v) / (2 * Real.sqrt v) ^ 2 := by
      field_simp
      nlinarith only [hsqv]
    rw [h1, Real.sqrt_div hd, Real.sqrt_sq (by positivity)]
  rw [hsqrt, ← add_div]
  have hpos : 0 < z + Real.sqrt (z ^ 2 - 4 * v) := by positivity
  rw [Real.log_div hpos.ne' (by positivity), Real.log_mul (by norm_num) hsv.ne', Real.log_sqrt hv.le]
  ring

lemma arccoshR_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ arccoshR x := by
  unfold arccoshR
  apply Real.log_nonneg
  have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

/-- Exact integral identity (`eq:smo-RS.11` / `eq:tha-YLsoft`):
for all `u >= 0` and `z >= 2 sqrt u` (`z > 0`),
`int_u^{z^2/4} arccosh(z / (2 sqrt v)) dv = Ftilde u z + (1/2) u log u`. -/
lemma integral_arccoshR_eq_Fmod {u z : ℝ} (hu : 0 ≤ u) (hz : 0 < z) (h : 4 * u ≤ z ^ 2) :
    ∫ v in u..(z ^ 2 / 4), arccoshR (z / (2 * Real.sqrt v)) = Fmod u z := by
  have hub : u ≤ z ^ 2 / 4 := by linarith
  -- First prove for any `a` with `0 < a ≤ z^2 / 4` by FTC
  have hpos_case : ∀ a : ℝ, 0 < a → a ≤ z ^ 2 / 4 →
      ∫ v in a..(z ^ 2 / 4), arccoshR (z / (2 * Real.sqrt v)) = Fmod a z := by
    intro a ha hab
    rcases hab.eq_or_lt with rfl | halt
    · simp only [integral_same]
      have hz' : 2 * Real.sqrt (z ^ 2 / 4) = z := by
        rw [Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hz.le]
        norm_num
        ring
      have := Fmod_diag (u := z ^ 2 / 4) (by positivity)
      rw [hz'] at this
      exact this.symm
    · have hcont : ContinuousOn (fun v => -Fmod v z) (Icc a (z ^ 2 / 4)) := by
        unfold Fmod Ftilde
        have h1 : ContinuousOn (fun v => z ^ 2 - 4 * v) (Icc a (z ^ 2 / 4)) := by fun_prop
        have h2 : ContinuousOn (fun v => Real.sqrt (z ^ 2 - 4 * v)) (Icc a (z ^ 2 / 4)) := h1.sqrt
        have h3 : ContinuousOn (fun v => Real.log (z + Real.sqrt (z ^ 2 - 4 * v))) (Icc a (z ^ 2 / 4)) := by
          refine ContinuousOn.log (continuousOn_const.add h2) ?_
          intro v _; positivity
        have h4 : ContinuousOn (fun v => Real.log v) (Icc a (z ^ 2 / 4)) :=
          continuousOn_id.log (fun v hv => (lt_of_lt_of_le ha hv.1).ne')
        fun_prop
      have hd : ∀ v ∈ Ioo a (z ^ 2 / 4), HasDerivAt (fun w => -Fmod w z) (arccoshR (z / (2 * Real.sqrt v))) v := by
        intro v hv
        have hv0 : 0 < v := lt_trans ha hv.1
        have h4v : 4 * v < z ^ 2 := by linarith [hv.2]
        have hF := hasDerivAt_Ftilde_u hz h4v
        have hlog : HasDerivAt (fun w => (1 / 2) * w * Real.log w) ((1 / 2) * Real.log v + 1 / 2) v := by
          have h1 := ((hasDerivAt_id' v).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hv0.ne')
          refine h1.congr_deriv ?_
          field_simp
        have hsum : HasDerivAt (fun w => -Fmod w z)
            (-((-(1 / 2) - Real.log ((z + Real.sqrt (z ^ 2 - 4 * v)) / 2)) + ((1 / 2) * Real.log v + 1 / 2))) v := by
          unfold Fmod
          exact (hF.add hlog).neg
        refine hsum.congr_deriv ?_
        rw [arccoshR_div_two_sqrt hv0 h4v.le hz, Real.log_div (by positivity) (by norm_num)]
        ring
      have hint : IntervalIntegrable (fun v => arccoshR (z / (2 * Real.sqrt v))) volume a (z ^ 2 / 4) := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab]
        refine ContinuousOn.congr (f := fun v => Real.log (z + Real.sqrt (z ^ 2 - 4 * v)) - Real.log 2 - (1 / 2) * Real.log v) ?_ ?_
        · have h1 : ContinuousOn (fun v => Real.sqrt (z ^ 2 - 4 * v)) (Icc a (z ^ 2 / 4)) := by fun_prop
          have h2 : ContinuousOn (fun v => Real.log (z + Real.sqrt (z ^ 2 - 4 * v))) (Icc a (z ^ 2 / 4)) :=
            (continuousOn_const.add h1).log (fun v _ => (by positivity : 0 < z + Real.sqrt (z ^ 2 - 4 * v)).ne')
          have h3 : ContinuousOn (fun v => Real.log v) (Icc a (z ^ 2 / 4)) :=
            continuousOn_id.log (fun v hv => (lt_of_lt_of_le ha hv.1).ne')
          fun_prop
        · intro v hv
          exact arccoshR_div_two_sqrt (lt_of_lt_of_le ha hv.1) (by linarith [hv.2]) hz
      rw [integral_eq_sub_of_hasDerivAt_of_le hab hcont hd hint]
      have htop : Fmod (z ^ 2 / 4) z = 0 := by
        have hz' : 2 * Real.sqrt (z ^ 2 / 4) = z := by
          rw [Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hz.le]; norm_num; ring
        have := Fmod_diag (u := z ^ 2 / 4) (by positivity)
        rw [hz'] at this
        exact this
      linarith only [htop]
  rcases hu.eq_or_lt with rfl | hpos
  · -- Case `u = 0`: split `arccoshR(z/(2√v)) = (log(z + √(z^2-4v)) - log 2) - (1/2) log v` a.e. on `(0, z^2/4]`
    set b := z ^ 2 / 4 with hb_def
    have hb : 0 < b := by positivity
    have hcont_g : ContinuousOn (fun v => Real.log (z + Real.sqrt (z ^ 2 - 4 * v)) - Real.log 2) (Icc 0 b) := by
      have h1 : ContinuousOn (fun v => Real.sqrt (z ^ 2 - 4 * v)) (Icc 0 b) := by fun_prop
      exact ((continuousOn_const.add h1).log (fun v _ => (by positivity : 0 < z + Real.sqrt (z ^ 2 - 4 * v)).ne')).sub continuousOn_const
    have hint_g : IntervalIntegrable (fun v => Real.log (z + Real.sqrt (z ^ 2 - 4 * v)) - Real.log 2) volume 0 b :=
      hcont_g.intervalIntegrable_of_Icc hb.le
    have hint_log : IntervalIntegrable (fun v => (1 / 2 : ℝ) * Real.log v) volume 0 b :=
      intervalIntegrable_log'.const_mul (1 / 2)
    have hae : ∀ v ∈ Ioc 0 b, arccoshR (z / (2 * Real.sqrt v)) =
        (Real.log (z + Real.sqrt (z ^ 2 - 4 * v)) - Real.log 2) - (1 / 2) * Real.log v :=
      fun v hv => arccoshR_div_two_sqrt hv.1 (by linarith [hv.2, hb_def]) hz
    have hint_f : IntervalIntegrable (fun v => arccoshR (z / (2 * Real.sqrt v))) volume 0 b := by
      refine (hint_g.sub hint_log).congr ?_
      intro v hv
      rw [uIoc_of_le hb.le] at hv
      exact (hae v hv).symm
    have htend1 : Tendsto (fun a => ∫ v in a..b, arccoshR (z / (2 * Real.sqrt v))) (𝓝[>] 0)
        (𝓝 (∫ v in (0 : ℝ)..b, arccoshR (z / (2 * Real.sqrt v)))) := by
      have hcontI : ContinuousOn (fun a => ∫ v in a..b, arccoshR (z / (2 * Real.sqrt v))) (Icc 0 b) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval (a := b) (b := 0)
          (f := fun v => arccoshR (z / (2 * Real.sqrt v))) (by
            rw [uIcc_of_ge hb.le]
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp hint_f)
        rw [uIcc_of_ge hb.le] at h1
        have h2 : (fun a => ∫ v in a..b, arccoshR (z / (2 * Real.sqrt v))) =
            fun a => -(∫ v in b..a, arccoshR (z / (2 * Real.sqrt v))) := by
          funext a; exact intervalIntegral.integral_symm b a
        rw [h2]
        exact h1.neg
      refine (hcontI.continuousWithinAt ⟨le_rfl, hb.le⟩).mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsGT hb] with x hx using ⟨hx.1.le, hx.2.le⟩
    have htend2 : Tendsto (fun a => Fmod a z) (𝓝[>] 0) (𝓝 (Fmod 0 z)) := by
      unfold Fmod Ftilde
      have h1 : Tendsto (fun a : ℝ => (z / 4) * Real.sqrt (z ^ 2 - 4 * a) -
          a * Real.log (z + Real.sqrt (z ^ 2 - 4 * a)) + a * Real.log 2) (𝓝[>] 0)
          (𝓝 ((z / 4) * Real.sqrt (z ^ 2 - 4 * 0) - 0 * Real.log (z + Real.sqrt (z ^ 2 - 4 * 0)) + 0 * Real.log 2)) := by
        have hc : ContinuousAt (fun a : ℝ => (z / 4) * Real.sqrt (z ^ 2 - 4 * a) -
            a * Real.log (z + Real.sqrt (z ^ 2 - 4 * a)) + a * Real.log 2) 0 := by
          have hs : ContinuousAt (fun a : ℝ => Real.sqrt (z ^ 2 - 4 * a)) 0 := by fun_prop
          have hl : ContinuousAt (fun a : ℝ => Real.log (z + Real.sqrt (z ^ 2 - 4 * a))) 0 :=
            (continuousAt_const.add hs).log (by positivity : 0 < z + Real.sqrt (z ^ 2 - 4 * 0)).ne'
          fun_prop
        exact hc.continuousWithinAt
      have h2 : Tendsto (fun a : ℝ => (1 / 2) * a * Real.log a) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun a : ℝ => a * Real.log a) (𝓝[>] 0) (𝓝 (0 * Real.log 0)) :=
          Real.continuous_mul_log.continuousWithinAt
        simpa [mul_assoc] using h0.const_mul (1 / 2 : ℝ)
      simpa [mul_zero, zero_mul, add_zero] using h1.add h2
    have heq : (fun a => ∫ v in a..b, arccoshR (z / (2 * Real.sqrt v))) =ᶠ[𝓝[>] 0] (fun a => Fmod a z) := by
      filter_upwards [Ioo_mem_nhdsGT hb] with a ha
      exact hpos_case a ha.1 ha.2.le
    exact tendsto_nhds_unique htend1 (htend2.congr' heq.symm)
  · exact hpos_case u hpos hub

/-- `Fmod u z` is strictly increasing in `z` on `[2 sqrt u, ∞)`, and satisfies
`Fmod u z = int_{2 sqrt u}^z (1/2) sqrt(t^2 - 4 u) dt`. -/
lemma Fmod_eq_integral {u z : ℝ} (hu : 0 ≤ u) (hz : 2 * Real.sqrt u ≤ z) :
    Fmod u z = ∫ t in (2 * Real.sqrt u)..z, (1 / 2) * Real.sqrt (t ^ 2 - 4 * u) := by
  rcases hz.eq_or_lt with rfl | hlt
  · simp [Fmod_diag hu]
  · have hcont : ContinuousOn (Fmod u) (Icc (2 * Real.sqrt u) z) := by
      unfold Fmod Ftilde
      have h1 : ContinuousOn (fun t => Real.sqrt (t ^ 2 - 4 * u)) (Icc (2 * Real.sqrt u) z) := by fun_prop
      have h2 : ContinuousOn (fun t => u * Real.log (t + Real.sqrt (t ^ 2 - 4 * u))) (Icc (2 * Real.sqrt u) z) := by
        rcases hu.eq_or_lt with rfl | hpos
        · simp [continuousOn_const]
        · refine continuousOn_const.mul ((continuousOn_id.add h1).log ?_)
          intro t ht
          have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          exact (by positivity : 0 < t + Real.sqrt (t ^ 2 - 4 * u)).ne'
      fun_prop
    have hd : ∀ t ∈ Ioo (2 * Real.sqrt u) z, HasDerivAt (Fmod u) ((1 / 2) * Real.sqrt (t ^ 2 - 4 * u)) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
      have h4 : 4 * u < t ^ 2 := by
        have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu]; ring
        nlinarith only [ht.1, hsq, Real.sqrt_nonneg u]
      unfold Fmod
      simpa using (hasDerivAt_Ftilde_z ht0 h4).add_const ((1 / 2) * u * Real.log u)
    have hint : IntervalIntegrable (fun t => (1 / 2) * Real.sqrt (t ^ 2 - 4 * u)) volume (2 * Real.sqrt u) z := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont hd hint, Fmod_diag hu, sub_zero]

lemma Fmod_strictMonoOn {u : ℝ} (hu : 0 ≤ u) : StrictMonoOn (Fmod u) (Ici (2 * Real.sqrt u)) := by
  intro z1 hz1 z2 hz2 hlt
  rw [Fmod_eq_integral hu hz1, Fmod_eq_integral hu hz2]
  have h1 : (∫ t in (2 * Real.sqrt u)..z1, (1 / 2) * Real.sqrt (t ^ 2 - 4 * u)) +
      (∫ t in z1..z2, (1 / 2) * Real.sqrt (t ^ 2 - 4 * u)) =
      ∫ t in (2 * Real.sqrt u)..z2, (1 / 2) * Real.sqrt (t ^ 2 - 4 * u) :=
    intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun t => (1 / 2) * Real.sqrt (t ^ 2 - 4 * u)) (2 * Real.sqrt u) z1)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun t => (1 / 2) * Real.sqrt (t ^ 2 - 4 * u)) z1 z2)
  suffices hpos : 0 < ∫ t in z1..z2, (1 / 2) * Real.sqrt (t ^ 2 - 4 * u) by linarith
  have hcont : ContinuousOn (fun t => (1 / 2) * Real.sqrt (t ^ 2 - 4 * u)) (Icc z1 z2) := by fun_prop
  have hnn : ∀ t ∈ Ioc z1 z2, 0 ≤ (1 / 2) * Real.sqrt (t ^ 2 - 4 * u) := fun t _ => by positivity
  have hmid_mem : (z1 + z2) / 2 ∈ Icc z1 z2 := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < (1 / 2) * Real.sqrt (((z1 + z2) / 2) ^ 2 - 4 * u) := by
    have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu]; ring
    have hgt : 2 * Real.sqrt u < (z1 + z2) / 2 := by linarith [Set.mem_Ici.mp hz1]
    have h4 : 4 * u < ((z1 + z2) / 2) ^ 2 := by nlinarith only [hgt, hsq, Real.sqrt_nonneg u]
    positivity
  exact intervalIntegral.integral_pos hlt hcont hnn ⟨(z1 + z2) / 2, hmid_mem, hmid_pos⟩

/-- Lower growth bound: `Fmod u z >= (1/4) (z - 2 sqrt u)^2` for `u >= 0, z >= 2 sqrt u`. -/
lemma Fmod_ge_sq {u z : ℝ} (hu : 0 ≤ u) (hz : 2 * Real.sqrt u ≤ z) :
    (1 / 4) * (z - 2 * Real.sqrt u) ^ 2 ≤ Fmod u z := by
  rw [Fmod_eq_integral hu hz]
  have hle : ∫ t in (2 * Real.sqrt u)..z, (1 / 2) * (t - 2 * Real.sqrt u) ≤
      ∫ t in (2 * Real.sqrt u)..z, (1 / 2) * Real.sqrt (t ^ 2 - 4 * u) := by
    refine intervalIntegral.integral_mono_on hz
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) ?_
    intro t ht
    have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu]; ring
    have h1 : (t - 2 * Real.sqrt u) ^ 2 ≤ t ^ 2 - 4 * u := by
      nlinarith only [ht.1, hsq, Real.sqrt_nonneg u]
    have h2 : t - 2 * Real.sqrt u ≤ Real.sqrt (t ^ 2 - 4 * u) := by
      calc t - 2 * Real.sqrt u = Real.sqrt ((t - 2 * Real.sqrt u) ^ 2) := (Real.sqrt_sq (by linarith [ht.1])).symm
        _ ≤ Real.sqrt (t ^ 2 - 4 * u) := Real.sqrt_le_sqrt h1
    linarith
  have hval : ∫ t in (2 * Real.sqrt u)..z, (1 / 2) * (t - 2 * Real.sqrt u) = (1 / 4) * (z - 2 * Real.sqrt u) ^ 2 := by
    have hd : ∀ t ∈ uIcc (2 * Real.sqrt u) z,
        HasDerivAt (fun s => (1 / 4) * (s - 2 * Real.sqrt u) ^ 2) ((1 / 2) * (t - 2 * Real.sqrt u)) t := by
      intro t _
      have h1 := (((hasDerivAt_id' t).sub_const (2 * Real.sqrt u)).pow 2).const_mul (1 / 4 : ℝ)
      refine h1.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  linarith

/-- Upper bound near the turning point (`eq:smo-RS.4`):
for `u >= 0` and `z = 2 sqrt u + delta` (`delta >= 0`),
`Fmod u z <= delta * sqrt(delta * sqrt u + delta^2 / 4)`. -/
lemma Fmod_le_delta {u z : ℝ} (hu : 0 ≤ u) (hz : 2 * Real.sqrt u ≤ z) :
    Fmod u z ≤ (z - 2 * Real.sqrt u) * Real.sqrt ((z - 2 * Real.sqrt u) * Real.sqrt u + (z - 2 * Real.sqrt u) ^ 2 / 4) := by
  rw [Fmod_eq_integral hu hz]
  set δ := z - 2 * Real.sqrt u
  have hδ : 0 ≤ δ := by linarith
  have hle : ∫ t in (2 * Real.sqrt u)..z, (1 / 2) * Real.sqrt (t ^ 2 - 4 * u) ≤
      ∫ t in (2 * Real.sqrt u)..z, (1 / 2) * Real.sqrt (z ^ 2 - 4 * u) := by
    refine intervalIntegral.integral_mono_on hz
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) ?_
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    have hsq : t ^ 2 ≤ z ^ 2 := by nlinarith only [ht.2, ht0]
    gcongr
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu]; ring
  have hrew : z ^ 2 - 4 * u = 4 * (δ * Real.sqrt u + δ ^ 2 / 4) := by
    have hz' : z = 2 * Real.sqrt u + δ := by ring
    rw [hz']
    nlinarith only [hsq]
  rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hle
  linarith

/-- Existence and uniqueness of `z > 2 sqrt u` solving `Fmod u z = A` for any `u >= 0, A > 0`. -/
lemma existsUnique_Fmod_eq {u A : ℝ} (hu : 0 ≤ u) (hA : 0 < A) :
    ∃! z : ℝ, 2 * Real.sqrt u < z ∧ Fmod u z = A := by
  set z0 := 2 * Real.sqrt u
  set z1 := z0 + 2 * Real.sqrt A + 1
  have hz01 : z0 ≤ z1 := by
    have : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
    linarith
  have hcont : ContinuousOn (Fmod u) (Icc z0 z1) := by
    unfold Fmod Ftilde
    have h1 : ContinuousOn (fun t => Real.sqrt (t ^ 2 - 4 * u)) (Icc z0 z1) := by fun_prop
    have h2 : ContinuousOn (fun t => u * Real.log (t + Real.sqrt (t ^ 2 - 4 * u))) (Icc z0 z1) := by
      rcases hu.eq_or_lt with rfl | hpos
      · simp [continuousOn_const]
      · refine continuousOn_const.mul ((continuousOn_id.add h1).log ?_)
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        exact (by positivity : 0 < t + Real.sqrt (t ^ 2 - 4 * u)).ne'
    fun_prop
  have hF0 : Fmod u z0 = 0 := Fmod_diag hu
  have hF1 : A ≤ Fmod u z1 := by
    have hge := Fmod_ge_sq hu hz01
    have hdiff : z1 - z0 = 2 * Real.sqrt A + 1 := by ring
    rw [hdiff] at hge
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
    nlinarith only [hge, hsqA, Real.sqrt_nonneg A]
  obtain ⟨z, hz_mem, hFz⟩ := intermediate_value_Icc hz01 hcont ⟨by linarith, hF1⟩
  have hz_gt : z0 < z := by
    rcases hz_mem.1.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨z, ⟨hz_gt, hFz⟩, ?_⟩
  intro w ⟨hw_gt, hFw⟩
  exact (Fmod_strictMonoOn hu).injOn hw_gt.le hz_gt.le (hFw.trans hFz.symm)

/-! ### 2. General 1D implicit differentiation within a set and `C^3` bootstrap -/

/-- If `F(u, y u) = A u` on `s`, `y` is continuous within `s` at `u`, `F` has Fréchet derivative
`(F1, F2)` at `(u, y u)` with `F2 ≠ 0`, and `A` has derivative `A'` within `s` at `u`, then
`y` has derivative `(A' - F1) / F2` within `s` at `u`. -/
lemma hasDerivWithinAt_of_implicit {F : ℝ × ℝ → ℝ} {y A : ℝ → ℝ} {s : Set ℝ} {u F1 F2 A' : ℝ}
    (hu : u ∈ s) (heq : ∀ v ∈ s, F (v, y v) = A v)
    (hyc : ContinuousWithinAt y s u)
    (hF : HasFDerivAt F (F1 • ContinuousLinearMap.fst ℝ ℝ ℝ + F2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, y u))
    (hF2 : F2 ≠ 0)
    (hA : HasDerivWithinAt A A' s u) :
    HasDerivWithinAt y ((A' - F1) / F2) s u := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hA_slope := hasDerivWithinAt_iff_tendsto_slope.mp hA
  -- Use `HasFDerivAt.isLittleO` at `(u, y u)`
  have ho := hF.isLittleO
  -- First show `|y v - y u| <= C * |v - u|` eventually on `𝓝[s \ {u}] u`
  set ε := |F2| / 2
  have hε : 0 < ε := by positivity
  have ho_ev := ho.bound hε
  have htend_pair : Tendsto (fun v => (v, y v)) (𝓝[s \ {u}] u) (𝓝 (u, y u)) :=
    (continuousWithinAt_id.mono sdiff_subset).prodMk (hyc.mono sdiff_subset)
  have hbound_F : ∀ᶠ v in 𝓝[s \ {u}] u,
      |F (v, y v) - F (u, y u) - (F1 * (v - u) + F2 * (y v - y u))| ≤ ε * max |v - u| |y v - y u| := by
    filter_upwards [htend_pair ho_ev] with v hv
    simpa [Real.norm_eq_abs, Prod.norm_def, sub_eq_add_neg] using hv
  have hbound_A : ∀ᶠ v in 𝓝[s \ {u}] u, |A v - A u| ≤ (|A'| + 1) * |v - u| := by
    have h1 := Metric.tendsto_nhds.mp hA_slope 1 one_pos
    filter_upwards [h1, self_mem_nhdsWithin] with v hv hvs
    have hvne : v - u ≠ 0 := sub_ne_zero.mpr hvs.2
    rw [slope_def_field, Real.dist_eq] at hv
    have h2 : |(A v - A u) / (v - u)| ≤ |A'| + 1 := by
      have := abs_sub_abs_le_abs_sub ((A v - A u) / (v - u)) A'
      linarith
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hvne)] at h2
    exact h2
  have hLip : ∀ᶠ v in 𝓝[s \ {u}] u, |y v - y u| ≤ ((|A'| + 1 + |F1| + ε) / ε) * |v - u| := by
    filter_upwards [hbound_F, hbound_A, self_mem_nhdsWithin] with v hF' hA' hvs
    rw [heq v hvs.1, heq u hu] at hF'
    have htri : |F2| * |y v - y u| ≤ |A v - A u| + |F1| * |v - u| + ε * max |v - u| |y v - y u| := by
      have h1 : |F2 * (y v - y u)| ≤ |A v - A u - (F1 * (v - u) + F2 * (y v - y u))| + |A v - A u| + |F1 * (v - u)| := by
        calc |F2 * (y v - y u)|
            = |-(A v - A u - (F1 * (v - u) + F2 * (y v - y u))) + (A v - A u) - F1 * (v - u)| := by ring_nf
          _ ≤ |-(A v - A u - (F1 * (v - u) + F2 * (y v - y u))) + (A v - A u)| + |F1 * (v - u)| := abs_sub _ _
          _ ≤ |-(A v - A u - (F1 * (v - u) + F2 * (y v - y u)))| + |A v - A u| + |F1 * (v - u)| := by
              gcongr; exact abs_add_le _ _
          _ = _ := by rw [abs_neg]
      rw [abs_mul, abs_mul] at h1
      linarith only [h1, hF']
    have hmax : max |v - u| |y v - y u| ≤ |v - u| + |y v - y u| := max_le (by linarith [abs_nonneg (y v - y u)]) (by linarith [abs_nonneg (v - u)])
    have h2 : (|F2| - ε) * |y v - y u| ≤ (|A'| + 1 + |F1| + ε) * |v - u| := by
      nlinarith only [htri, hA', hmax, hε]
    have h3 : |F2| - ε = ε := by simp only [ε]; ring
    rw [h3] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith only [h2]
  -- Now prove `slope y u v -> (A' - F1) / F2`
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set C := (|A'| + 1 + |F1| + ε) / ε
  have hC : 0 ≤ C := by positivity
  set η1 := min (δ * |F2| / (2 * (1 + C))) (δ * |F2| / 2)
  have hη1 : 0 < η1 := by positivity
  have ho_ev2 := ho.bound hη1
  have hA_ev2 := Metric.tendsto_nhds.mp hA_slope (δ * |F2| / 2) (by positivity)
  filter_upwards [htend_pair ho_ev2, hLip, hA_ev2, self_mem_nhdsWithin] with v hF' hL hA' hvs
  have hvne : v - u ≠ 0 := sub_ne_zero.mpr hvs.2
  have hvpos : 0 < |v - u| := abs_pos.mpr hvne
  have hF'' : |A v - A u - (F1 * (v - u) + F2 * (y v - y u))| ≤ η1 * max |v - u| |y v - y u| := by
    have hF0 : |F (v, y v) - F (u, y u) - (F1 * (v - u) + F2 * (y v - y u))| ≤ η1 * max |v - u| |y v - y u| := by
      simpa [Real.norm_eq_abs, Prod.norm_def, sub_eq_add_neg] using hF'
    rwa [heq v hvs.1, heq u hu] at hF0
  have hmax : max |v - u| |y v - y u| ≤ (1 + C) * |v - u| := by
    apply max_le
    · nlinarith only [hC, hvpos]
    · nlinarith only [hL, hvpos]
  have hF3 : |A v - A u - (F1 * (v - u) + F2 * (y v - y u))| ≤ (δ * |F2| / 2) * |v - u| := by
    calc |A v - A u - (F1 * (v - u) + F2 * (y v - y u))|
        ≤ η1 * ((1 + C) * |v - u|) := hF''.trans (mul_le_mul_of_nonneg_left hmax hη1.le)
      _ ≤ (δ * |F2| / (2 * (1 + C))) * ((1 + C) * |v - u|) := by
          gcongr; exact min_le_left _ _
      _ = (δ * |F2| / 2) * |v - u| := by field_simp
  rw [slope_def_field, Real.dist_eq] at hA' ⊢
  have hident : (y v - y u) / (v - u) - (A' - F1) / F2 =
      (((A v - A u) / (v - u) - A') - (A v - A u - (F1 * (v - u) + F2 * (y v - y u))) / (v - u)) / F2 := by
    field_simp
    ring
  rw [hident, abs_div, div_lt_iff₀ (abs_pos.mpr hF2)]
  have hF4 : |(A v - A u - (F1 * (v - u) + F2 * (y v - y u))) / (v - u)| ≤ δ * |F2| / 2 := by
    rw [abs_div, div_le_iff₀ hvpos]
    exact hF3
  calc |((A v - A u) / (v - u) - A') - (A v - A u - (F1 * (v - u) + F2 * (y v - y u))) / (v - u)|
      ≤ |(A v - A u) / (v - u) - A'| + |(A v - A u - (F1 * (v - u) + F2 * (y v - y u))) / (v - u)| := abs_sub _ _
    _ < δ * |F2| / 2 + δ * |F2| / 2 := add_lt_add_of_lt_of_le hA' hF4
    _ = δ * |F2| := by ring

/-! ### 3. Physical soft-side desingularised action `Atilde` and construction of `Y_L` -/

/-- Physical rescaled symbol `a(v) = (X - B_0(v)) / (2 sqrt((L - v) G_0(v)))`. -/
def softPhysA (L : ℝ) (G0 B0 : ℝ → ℝ) (X v : ℝ) : ℝ :=
  (X - B0 v) / (2 * Real.sqrt ((L - v) * G0 v))

/-- Desingularised physical action (`eq:smo-RS.10`):
`Atilde(u) = Fstar - (1/2)(u2 log u2 - u2) - (1/2) u + int_u^{u2} log(a(s) + sqrt(a(s)^2 - s)) ds`. -/
def softAtilde (L : ℝ) (G0 B0 : ℝ → ℝ) (Fstar u2 X u : ℝ) : ℝ :=
  Fstar - (1 / 2) * (u2 * Real.log u2 - u2) - (1 / 2) * u +
    ∫ s in u..u2, Real.log (softPhysA L G0 B0 X s + Real.sqrt (softPhysA L G0 B0 X s ^ 2 - s))

/-- Full physical action on `[0, u2]`: `Atilde(u) + (1/2) u log u`. -/
def softA (L : ℝ) (G0 B0 : ℝ → ℝ) (Fstar u2 X u : ℝ) : ℝ :=
  softAtilde L G0 B0 Fstar u2 X u + (1 / 2) * u * Real.log u

lemma softPhysA_pos_and_sq_gt {L : ℝ} {G0 B0 : ℝ → ℝ} {X v : ℝ}
    (hvL : v < L) (hG : 0 < G0 v)
    (hT : Tfun L G0 B0 X v < 0) (hQ : 0 < X - B0 v) :
    0 < softPhysA L G0 B0 X v ∧ v < softPhysA L G0 B0 X v ^ 2 := by
  have hLG : 0 < (L - v) * G0 v := mul_pos (by linarith) hG
  have hsq : Real.sqrt ((L - v) * G0 v) ^ 2 = (L - v) * G0 v := Real.sq_sqrt hLG.le
  unfold softPhysA
  refine ⟨div_pos hQ (by positivity), ?_⟩
  rw [div_pow, mul_pow, hsq, lt_div_iff₀ (by positivity)]
  unfold Tfun E0 at hT
  nlinarith only [hT]

lemma softA_eq_integral {L : ℝ} {G0 B0 : ℝ → ℝ} {Fstar u2 X u : ℝ}
    (hu0 : 0 ≤ u) (huu2 : u ≤ u2) (hu2L : u2 < L)
    (hGcont : ContinuousOn G0 (Icc 0 u2)) (hBcont : ContinuousOn B0 (Icc 0 u2))
    (hGpos : ∀ v ∈ Icc 0 u2, 0 < G0 v)
    (hgeom : ∀ v ∈ Icc 0 u2, Tfun L G0 B0 X v < 0 ∧ 0 < X - B0 v) :
    softA L G0 B0 Fstar u2 X u =
      Fstar + ∫ v in u..u2, arccoshR ((X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) := by
  have hcont_log : ContinuousOn (fun s => Real.log (softPhysA L G0 B0 X s + Real.sqrt (softPhysA L G0 B0 X s ^ 2 - s))) (Icc 0 u2) := by
    have hLG : ContinuousOn (fun s => Real.sqrt ((L - s) * G0 s)) (Icc 0 u2) := by
      exact ((continuousOn_const.sub continuousOn_id).mul hGcont).sqrt
    have ha : ContinuousOn (softPhysA L G0 B0 X) (Icc 0 u2) := by
      unfold softPhysA
      refine (continuousOn_const.sub hBcont).div (continuousOn_const.mul hLG) ?_
      intro s hs
      have := mul_pos (by linarith [hs.2, hu2L] : 0 < L - s) (hGpos s hs)
      positivity
    refine (ha.add ((ha.pow 2).sub continuousOn_id).sqrt).log ?_
    intro s hs
    have h1 := (softPhysA_pos_and_sq_gt (lt_of_le_of_lt hs.2 hu2L) (hGpos s hs) (hgeom s hs).1 (hgeom s hs).2).1
    exact (by positivity : 0 < softPhysA L G0 B0 X s + Real.sqrt (softPhysA L G0 B0 X s ^ 2 - s)).ne'
  have hint_log_a : IntervalIntegrable (fun s => Real.log (softPhysA L G0 B0 X s + Real.sqrt (softPhysA L G0 B0 X s ^ 2 - s))) volume u u2 :=
    (hcont_log.mono (Icc_subset_Icc hu0 le_rfl)).intervalIntegrable_of_Icc huu2
  have hint_half_log : IntervalIntegrable (fun s => (1 / 2 : ℝ) * Real.log s) volume u u2 :=
    intervalIntegrable_log'.const_mul (1 / 2)
  have hae : ∀ v ∈ Ioc u u2,
      arccoshR ((X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) =
        Real.log (softPhysA L G0 B0 X v + Real.sqrt (softPhysA L G0 B0 X v ^ 2 - v)) - (1 / 2) * Real.log v := by
    intro v hv
    have hv0 : 0 < v := lt_of_le_of_lt hu0 hv.1
    have hvmem : v ∈ Icc 0 u2 := ⟨hv0.le, hv.2⟩
    have hvL : v < L := lt_of_le_of_lt hv.2 hu2L
    have hLG : 0 < (L - v) * G0 v := mul_pos (by linarith) (hGpos v hvmem)
    have hE : Real.sqrt (E0 L G0 v) = Real.sqrt v * Real.sqrt ((L - v) * G0 v) := by
      unfold E0
      rw [mul_assoc, Real.sqrt_mul hv0.le]
    have ha_eq : (X - B0 v) / (2 * Real.sqrt (E0 L G0 v)) = softPhysA L G0 B0 X v / Real.sqrt v := by
      rw [hE]; unfold softPhysA; ring
    rw [ha_eq]
    have ⟨ha_pos, ha_sq⟩ := softPhysA_pos_and_sq_gt hvL (hGpos v hvmem) (hgeom v hvmem).1 (hgeom v hvmem).2
    have h2 : softPhysA L G0 B0 X v / Real.sqrt v = (2 * softPhysA L G0 B0 X v) / (2 * Real.sqrt v) := by ring
    rw [h2, arccoshR_div_two_sqrt hv0 (by linarith : 4 * v ≤ (2 * softPhysA L G0 B0 X v) ^ 2) (by linarith)]
    have hrew : (2 * softPhysA L G0 B0 X v) ^ 2 - 4 * v = 4 * (softPhysA L G0 B0 X v ^ 2 - v) := by ring
    rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    have hsum : 2 * softPhysA L G0 B0 X v + 2 * Real.sqrt (softPhysA L G0 B0 X v ^ 2 - v) =
        2 * (softPhysA L G0 B0 X v + Real.sqrt (softPhysA L G0 B0 X v ^ 2 - v)) := by ring
    rw [hsum, Real.log_mul (by norm_num) (by positivity)]
    ring
  have hint_eq : ∫ v in u..u2, arccoshR ((X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) =
      ∫ v in u..u2, (Real.log (softPhysA L G0 B0 X v + Real.sqrt (softPhysA L G0 B0 X v ^ 2 - v)) - (1 / 2) * Real.log v) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with v hv
    rw [uIoc_of_le huu2] at hv
    exact hae v hv
  rw [hint_eq, intervalIntegral.integral_sub hint_log_a hint_half_log,
    intervalIntegral.integral_const_mul, integral_log]
  unfold softA softAtilde
  ring

lemma softA_ge_Fstar {L : ℝ} {G0 B0 : ℝ → ℝ} {Fstar u2 X u : ℝ}
    (hu0 : 0 ≤ u) (huu2 : u ≤ u2) (hu2L : u2 < L)
    (hGcont : ContinuousOn G0 (Icc 0 u2)) (hBcont : ContinuousOn B0 (Icc 0 u2))
    (hGpos : ∀ v ∈ Icc 0 u2, 0 < G0 v)
    (hgeom : ∀ v ∈ Icc 0 u2, Tfun L G0 B0 X v < 0 ∧ 0 < X - B0 v) :
    Fstar ≤ softA L G0 B0 Fstar u2 X u := by
  rw [softA_eq_integral hu0 huu2 hu2L hGcont hBcont hGpos hgeom]
  have hnn : 0 ≤ ∫ v in u..u2, arccoshR ((X - B0 v) / (2 * Real.sqrt (E0 L G0 v))) := by
    refine intervalIntegral.integral_nonneg huu2 fun v hv => ?_
    rcases (le_trans hu0 hv.1).eq_or_lt with hv0 | hv0
    · rw [← hv0]; unfold E0 arccoshR
      simp only [zero_mul, Real.sqrt_zero, mul_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_sub, zero_add]
      rw [Real.sqrt_eq_zero_of_nonpos (by norm_num), Real.log_zero]
    · have hvmem : v ∈ Icc 0 u2 := ⟨hv0.le, hv.2⟩
      have hT := (hgeom v hvmem).1
      have hQ := (hgeom v hvmem).2
      have hE : 0 < E0 L G0 v := by
        unfold E0; exact mul_pos (mul_pos hv0 (by linarith [hv.2, hu2L])) (hGpos v hvmem)
      apply arccoshR_nonneg
      rw [one_le_div (by positivity)]
      have hsq : (2 * Real.sqrt (E0 L G0 v)) ^ 2 = 4 * E0 L G0 v := by
        rw [mul_pow, Real.sq_sqrt hE.le]; ring
      unfold Tfun at hT
      nlinarith only [hT, hsq, hQ, Real.sqrt_nonneg (E0 L G0 v)]
  linarith

/-- The soft-side Weber coordinate `Y_L(u; X)` defined as the unique solution `z > 2 sqrt u` of
`Fmod u z = softA L (F.G 0 mu) (F.B 0 mu) Fstar (uc mu - eta / 2) X u` (`eq:tha-YLsoft`). -/
def softWeberY {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (η Fstar : ℝ)
    (μ : Par) (X u : ℝ) : ℝ :=
  if h : 0 ≤ u ∧ 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u then
    Classical.choose (existsUnique_Fmod_eq h.1 h.2)
  else 0

lemma softWeberY_spec {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (η Fstar : ℝ)
    {μ : Par} {X u : ℝ} (hu : 0 ≤ u)
    (hA : 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u) :
    2 * Real.sqrt u < softWeberY F uc η Fstar μ X u ∧
      Fmod u (softWeberY F uc η Fstar μ X u) =
        softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u := by
  simp only [softWeberY, hu, hA, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_Fmod_eq hu hA)).1

/-- Continuity of the unique maximiser `uc` of `f_+` on `K`. -/
lemma continuousOn_uc_of_hyp {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hH : HypOn F K) (hR : PrincipalReg F K 2)
    (uc : Par → ℝ) (huc : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ) :
    ContinuousOn uc K := by
  obtain ⟨g, hHg⟩ := hH
  have hcont_f : ContinuousOn (fun p : Par × ℝ => fPlus F.L (F.G 0 p.1) (F.B 0 p.1) p.2) (K ×ˢ Icc 0 F.L) := by
    unfold fPlus E0
    have hG := hR.1.2 0 (by norm_num)
    have hB := hR.2.2 0 (by norm_num)
    simp only [iteratedDerivWithin_zero] at hG hB
    exact hB.add (continuousOn_const.mul
      (((continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)).mul hG).sqrt))
  refine SoftUnif.uc_continuousOn (f := fun μ u => fPlus F.L (F.G 0 μ) (F.B 0 μ) u) hcont_f
    (fun μ hμ => ⟨(huc μ hμ).1.le, (huc μ hμ).2.1.le⟩) ?_ ?_
  · intro μ hμ u hu
    rw [(huc μ hμ).2.2]
    have hbdd : BddAbove (fPlus F.L (F.G 0 μ) (F.B 0 μ) '' Icc 0 F.L) :=
      (isCompact_Icc.image_of_continuousOn
        (hcont_f.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hμ, hv⟩))).bddAbove
    exact le_csSup hbdd ⟨u, hu, rfl⟩
  · intro μ hμ u hu hle
    have hmax : fPlus F.L (F.G 0 μ) (F.B 0 μ) u ≤ F.bandHi μ := by
      have hbdd : BddAbove (fPlus F.L (F.G 0 μ) (F.B 0 μ) '' Icc 0 F.L) :=
        (isCompact_Icc.image_of_continuousOn
          (hcont_f.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hμ, hv⟩))).bddAbove
      exact le_csSup hbdd ⟨u, hu, rfl⟩
    have heq : fPlus F.L (F.G 0 μ) (F.B 0 μ) u = F.bandHi μ := by
      linarith [(huc μ hμ).2.2]
    obtain ⟨uc0, _, _, huniq0, _⟩ := (hHg μ hμ).H3p
    have h1 := (huniq0 u hu).mp heq
    have h2 := (huniq0 (uc μ) ⟨(huc μ hμ).1.le, (huc μ hμ).2.1.le⟩).mp (huc μ hμ).2.2
    exact h1.trans h2.symm

/-- Joint continuity of `F.bandHi` on `K` from `PrincipalReg F K 2` and `uc_spec`. -/
lemma continuousOn_bandHi_of_uc {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hR : PrincipalReg F K 2) (uc : Par → ℝ) (huc_cont : ContinuousOn uc K)
    (huc : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ) :
    ContinuousOn F.bandHi K := by
  have hcont_f : ContinuousOn (fun p : Par × ℝ => fPlus F.L (F.G 0 p.1) (F.B 0 p.1) p.2) (K ×ˢ Icc 0 F.L) := by
    unfold fPlus E0
    have hG := hR.1.2 0 (by norm_num)
    have hB := hR.2.2 0 (by norm_num)
    simp only [iteratedDerivWithin_zero] at hG hB
    exact hB.add (continuousOn_const.mul
      (((continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)).mul hG).sqrt))
  have hcomp : ContinuousOn (fun μ => fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ)) K :=
    hcont_f.comp (continuousOn_id.prodMk huc_cont) (fun μ hμ => ⟨hμ, (huc μ hμ).1.le, (huc μ hμ).2.1.le⟩)
  exact hcomp.congr (fun μ hμ => (huc μ hμ).2.2.symm)

/-- The compact parameter-energy-space domain for the soft Weber chart:
`{(μ, X, u) | μ ∈ K, |X - bandHi μ| ≤ δ0, 0 ≤ u ≤ uc μ - η/2}`. -/
def softDomain {Par : Type*} (F : SymbolFamily Par) (K : Set Par) (uc : Par → ℝ) (η δ0 : ℝ) :
    Set (Par × ℝ × ℝ) :=
  {p | p.1 ∈ K ∧ |p.2.1 - F.bandHi p.1| ≤ δ0 ∧ p.2.2 ∈ Icc 0 (uc p.1 - η / 2)}

lemma isCompact_softDomain {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (uc : Par → ℝ) (η δ0 : ℝ)
    (huc_cont : ContinuousOn uc K) (hhi_cont : ContinuousOn F.bandHi K)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L) :
    IsCompact (softDomain F K uc η δ0) := by
  -- Bounded box `K ×ˢ [-M, M] ×ˢ [0, L]`
  have ⟨Mhi, hMhi⟩ : ∃ M : ℝ, ∀ μ ∈ K, |F.bandHi μ| ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hhi_cont
      exact ⟨M, fun μ hμ => by simpa [Real.norm_eq_abs] using hM μ hμ⟩
  set M := max Mhi 0 + max δ0 0
  set Box : Set (Par × ℝ × ℝ) := K ×ˢ (Icc (-M) M ×ˢ Icc 0 F.L)
  have hBox : IsCompact Box := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : softDomain F K uc η δ0 ⊆ Box := by
    rintro ⟨μ, X, u⟩ ⟨hμ, hX, hu0, hu2⟩
    refine ⟨hμ, ⟨?_, ?_⟩, hu0, hu2.trans (huc_in μ hμ).2.le⟩
    · have := (abs_le.mp hX).1
      have := (abs_le.mp (hMhi μ hμ)).1
      linarith [le_max_left Mhi 0, le_max_left δ0 0]
    · have := (abs_le.mp hX).2
      have := (abs_le.mp (hMhi μ hμ)).2
      linarith [le_max_left Mhi 0, le_max_left δ0 0]
  have hclosed_X : ContinuousOn (fun p : Par × ℝ × ℝ => |p.2.1 - F.bandHi p.1|) Box :=
    ((continuous_fst.comp continuous_snd).continuousOn.sub
      (hhi_cont.comp (s := Box) continuous_fst.continuousOn (fun p hp => hp.1))).abs
  have hclosed_u : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2 - (uc p.1 - η / 2)) Box :=
    (continuous_snd.comp continuous_snd).continuousOn.sub
      ((huc_cont.comp (s := Box) continuous_fst.continuousOn (fun p hp => hp.1)).sub continuousOn_const)
  have h1 : IsCompact ((fun p : Par × ℝ × ℝ => |p.2.1 - F.bandHi p.1|) ⁻¹' Iic δ0 ∩ Box) :=
    SoftUnif.isCompact_preimage hBox hclosed_X isClosed_Iic
  have h2 : IsCompact ((fun p : Par × ℝ × ℝ => p.2.2 - (uc p.1 - η / 2)) ⁻¹' Iic 0 ∩
      ((fun p : Par × ℝ × ℝ => |p.2.1 - F.bandHi p.1|) ⁻¹' Iic δ0 ∩ Box)) :=
    SoftUnif.isCompact_preimage h1 (hclosed_u.mono inter_subset_right) isClosed_Iic
  convert h2 using 1
  ext ⟨μ, X, u⟩
  constructor
  · intro hp
    exact ⟨by simp only [mem_preimage, mem_Iic]; linarith [hp.2.2.2],
      ⟨by simp only [mem_preimage, mem_Iic]; exact hp.2.1, hsub hp⟩⟩
  · rintro ⟨hu2, hX, hμ, _, hu0, _⟩
    simp only [mem_preimage, mem_Iic] at hu2 hX
    exact ⟨hμ, hX, hu0, by linarith⟩

/-- Continuity of a parametric integral `p ↦ ∫ t in a..b, H p t` over a compact interval `[a, b]`
for any topological parameter space `α` (by the tube lemma / compactness of `[a, b]`, no
`FirstCountableTopology` needed). -/
lemma continuous_integral_Icc_of_continuous {α : Type*} [TopologicalSpace α] {a b : ℝ} (hab : a ≤ b)
    {H : α → ℝ → ℝ} (hH : Continuous (fun q : α × Icc a b => H q.1 q.2.1)) :
    Continuous (fun p : α => ∫ t in a..b, H p t) := by
  rw [continuous_iff_continuousAt]
  intro p0
  rw [Metric.continuousAt_iff']
  intro ε hε
  set Llen := max (b - a) 1
  have hLpos : 0 < Llen := by positivity
  set δ := ε / (2 * Llen)
  have hδ : 0 < δ := by positivity
  -- For each `t ∈ Icc a b`, find open `U_t ∋ p0` and `V_t ∈ 𝓝[Icc a b] t` where `|H p s - H p0 t| < δ / 2`
  have hloc : ∀ t : Icc a b, ∃ U ∈ 𝓝 p0, ∃ V ∈ 𝓝 t,
      ∀ p ∈ U, ∀ s ∈ V, |H p s.1 - H p0 t.1| < δ / 2 := by
    intro t
    have hc := Metric.continuousAt_iff'.mp (hH.continuousAt (x := (p0, t))) (δ / 2) (by positivity)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hc
    obtain ⟨pa, hpa, pb, hpb, hab'⟩ := hc
    exact ⟨{p | pa p}, hpa, {s | pb s}, hpb, fun p hp s hs => by simpa [Real.dist_eq] using hab' hp hs⟩
  choose U hU V hV hUV using hloc
  have hopen : ∀ t : Icc a b, ∃ W : Set (Icc a b), IsOpen W ∧ t ∈ W ∧ W ⊆ V t := by
    intro t
    obtain ⟨W, hWsub, hWopen, hWmem⟩ := mem_nhds_iff.mp (hV t)
    exact ⟨W, hWopen, hWmem, hWsub⟩
  choose W hWopen hWmem hWsub using hopen
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcomp : IsCompact (univ : Set (Icc a b)) := isCompact_univ
  obtain ⟨S, hScov⟩ := hcomp.elim_finite_subcover W hWopen (fun t _ => mem_iUnion.mpr ⟨t, hWmem t⟩)
  -- Take `U_all = ⋂ t ∈ S, U t ∈ 𝓝 p0`
  have hUall : (⋂ t ∈ S, U t) ∈ 𝓝 p0 := (Filter.biInter_finset_mem S).mpr fun t _ => hU t
  filter_upwards [hUall] with p hp
  have hpt : ∀ s ∈ Icc a b, |H p s - H p0 s| ≤ δ := by
    intro s hs
    have hmem : (⟨s, hs⟩ : Icc a b) ∈ ⋃ t ∈ S, W t := hScov trivial
    simp only [mem_iUnion] at hmem
    obtain ⟨t, htS, hst⟩ := hmem
    have hpU : p ∈ U t := (mem_iInter₂.mp hp) t htS
    have h1 := hUV t p hpU ⟨s, hs⟩ (hWsub t hst)
    have h2 := hUV t p0 (mem_of_mem_nhds (hU t)) ⟨s, hs⟩ (hWsub t hst)
    have htri : |H p s - H p0 s| ≤ |H p s - H p0 t.1| + |H p0 s - H p0 t.1| := by
      simpa [abs_sub_comm] using abs_sub_le (H p s) (H p0 t.1) (H p0 s)
    linarith
  have hint_p : IntervalIntegrable (fun s => H p s) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    rw [continuousOn_iff_continuous_domRestrict]
    exact hH.comp (continuous_const.prodMk continuous_id)
  have hint_p0 : IntervalIntegrable (fun s => H p0 s) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    rw [continuousOn_iff_continuous_domRestrict]
    exact hH.comp (continuous_const.prodMk continuous_id)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_p hint_p0]
  have hbound : |∫ s in a..b, (H p s - H p0 s)| ≤ δ * |b - a| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => H p s - H p0 s) (C := δ)
      (fun s hs => by
        rw [uIoc_of_le hab] at hs
        simpa [Real.norm_eq_abs] using hpt s ⟨hs.1.le, hs.2⟩)
    simpa [Real.norm_eq_abs] using this
  have hba : |b - a| ≤ Llen := by rw [abs_of_nonneg (by linarith)]; exact le_max_left _ _
  calc |∫ s in a..b, (H p s - H p0 s)|
      ≤ δ * |b - a| := hbound
    _ ≤ δ * Llen := mul_le_mul_of_nonneg_left hba hδ.le
    _ = ε / 2 := by simp only [δ]; field_simp
    _ < ε := by linarith

end FormalResearch.JacobiEigenvectors.Charts
