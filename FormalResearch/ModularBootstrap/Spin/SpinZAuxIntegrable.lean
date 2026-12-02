module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: integrability of the slit-edge Poisson integrand of the auxiliary measure

The integrand `xi/(xi^2 + v^2) * 4 pi (x(v) + sqrt(x(v)^2 + Delta))` of `eq:K-aux` (with
`sinh(pi x(v)) = sqrt((A + v^2)/(1 - v^2))`) is interval integrable on `(0, 1)` for `xi > 0`,
`Delta >= 0`: `x(v) <= (log C - (1/2) log(1 - v))/pi` with `C = 2 sqrt(A + 1) + 1`, a logarithmic
singularity at `v = 1`.
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `x(v; A) <= (log C - (1/2) log(1 - v))/pi`, `C = 2 sqrt(A + 1) + 1`, for `A >= 0`, `0 <= v < 1`. -/
lemma slitX_le_log {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    slitX A v ≤ (Real.log (2 * √(A + 1) + 1) - Real.log (1 - v) / 2) / π := by
  unfold slitX
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have h1 : 0 < 1 - v := by linarith
  set y := √((A + v ^ 2) / (1 - v ^ 2)) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  set s := √(1 - v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h1
  have hs2 : s ^ 2 = 1 - v := Real.sq_sqrt h1.le
  have hs1 : s ≤ 1 := by nlinarith
  have hy2 : y ^ 2 ≤ (A + 1) / s ^ 2 := by
    rw [hy, Real.sq_sqrt (by apply div_nonneg <;> nlinarith)]
    rw [hs2]
    have h2 : 0 < 1 - v ^ 2 := by nlinarith
    rw [div_le_div_iff₀ h2 h1]
    nlinarith [mul_nonneg hA hv0, mul_nonneg hv0 hv0, mul_nonneg (mul_nonneg hv0 hv0) hv0]
  have hy3 : y ≤ √(A + 1) / s := by
    have := Real.le_sqrt_of_sq_le hy2
    rwa [Real.sqrt_div (by linarith), Real.sqrt_sq hs0.le] at this
  have hz : y + √(1 + y ^ 2) ≤ (2 * √(A + 1) + 1) / s := by
    have h1' : √(1 + y ^ 2) ≤ 1 + y := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2' : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
    have : (2 * √(A + 1) + 1) / s = 2 * (√(A + 1) / s) + 1 / s := by ring
    rw [this]; linarith
  have hzpos : 0 < y + √(1 + y ^ 2) := by positivity
  have hC : 0 < (2 * √(A + 1) + 1) / s := by positivity
  calc Real.arsinh y = Real.log (y + √(1 + y ^ 2)) := rfl
    _ ≤ Real.log ((2 * √(A + 1) + 1) / s) := Real.log_le_log hzpos hz
    _ = Real.log (2 * √(A + 1) + 1) - Real.log (1 - v) / 2 := by
      rw [Real.log_div (by positivity) hs0.ne', hs, Real.log_sqrt h1.le]

/-- The slit-edge Poisson integrand of `eq:K-aux` is interval integrable on `(0, 1)`. -/
theorem aux_integrand_intervalIntegrable {A Δ ξ : ℝ} (hA : 0 ≤ A) (hΔ : 0 ≤ Δ) (hξ : 0 < ξ) :
    IntervalIntegrable (fun v : ℝ => ξ / (ξ ^ 2 + v ^ 2) *
      (4 * π * (slitX A v + √(slitX A v ^ 2 + Δ)))) volume 0 1 := by
  have hπ := Real.pi_pos
  set C := Real.log (2 * √(A + 1) + 1) with hC
  have hC0 : 0 ≤ C := Real.log_nonneg (by nlinarith [Real.sqrt_nonneg (A + 1)])
  set g : ℝ → ℝ := fun v => 4 * π / ξ * (2 * ((C - Real.log (1 - v) / 2) / π) + √Δ) with hg
  have hlog : IntervalIntegrable (fun v : ℝ => Real.log (1 - v)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1
    simp only [sub_zero, sub_self] at this
    exact this.symm
  have hgi : IntervalIntegrable g volume 0 1 := by
    have h1 : IntervalIntegrable (fun v : ℝ => 2 * ((C - Real.log (1 - v) / 2) / π)) volume 0 1 :=
      (((intervalIntegrable_const (c := C)).sub (hlog.div_const 2)).div_const π).const_mul 2
    exact (h1.add (intervalIntegrable_const (c := √Δ))).const_mul _
  have hmeas : Measurable (fun v : ℝ => ξ / (ξ ^ 2 + v ^ 2) *
      (4 * π * (slitX A v + √(slitX A v ^ 2 + Δ)))) := by
    have hxm : Measurable (slitX A) := by
      unfold slitX
      exact (Real.continuous_arsinh.measurable.comp (by fun_prop)).div_const π
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hgi ⊢
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hgi ⊢
  refine hgi.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun v hv => ?_)
  have hx0 : 0 ≤ slitX A v := by
    unfold slitX
    exact div_nonneg (Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)) hπ.le
  have hxle := slitX_le_log hA hv.1.le hv.2
  have hw : 0 ≤ ξ / (ξ ^ 2 + v ^ 2) := by positivity
  have hw1 : ξ / (ξ ^ 2 + v ^ 2) ≤ 1 / ξ := by
    rw [div_le_div_iff₀ (by positivity) hξ]; nlinarith [sq_nonneg v]
  have hsq : √(slitX A v ^ 2 + Δ) ≤ slitX A v + √Δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hΔ, mul_nonneg hx0 (Real.sqrt_nonneg Δ)]
  have hf0 : 0 ≤ ξ / (ξ ^ 2 + v ^ 2) * (4 * π * (slitX A v + √(slitX A v ^ 2 + Δ))) := by
    have := Real.sqrt_nonneg (slitX A v ^ 2 + Δ)
    positivity
  rw [Real.norm_of_nonneg hf0]
  have hin : 4 * π * (slitX A v + √(slitX A v ^ 2 + Δ)) ≤
      4 * π * (2 * ((C - Real.log (1 - v) / 2) / π) + √Δ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc _ ≤ 1 / ξ * (4 * π * (slitX A v + √(slitX A v ^ 2 + Δ))) :=
        mul_le_mul_of_nonneg_right hw1 (by have := Real.sqrt_nonneg (slitX A v ^ 2 + Δ); positivity)
    _ ≤ 1 / ξ * (4 * π * (2 * ((C - Real.log (1 - v) / 2) / π) + √Δ)) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ = g v := by simp only [hg]; field_simp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.aux_integrand_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aux_integrand_intervalIntegrable

end FormalResearch.ModularBootstrap.Spin.SpinZ
