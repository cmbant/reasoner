module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL18a

/-!
# SPIN-Z Part L (L6): the tip-average estimate `eq:L-tip-average` (abstract form)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a
(`spinnotes:L3a`), the last paragraph of its proof: "The disc Poisson density from `|b' - b_t| ≤ r/4`
is between `3/5` and `5/3` times uniform ... subharmonic averaging of `log |H_j e^{12 a L_Δ}|`
gives `eq:L-tip-average`".

Abstract statement (`tip_average`): `Φ` is holomorphic on a neighbourhood of the closed disc
`|b - t| ≤ r`; on the circle `|b - t| = r` it obeys the Poisson–Jensen bound
`log |Φ(b)| ≤ L₀ + P log(1 + 1/Re ζ) + a (-σ Re ζ + D₃ |ζ|³ + D₂ |ζ|²)` for a chart `ζ` with
`Re ζ(b) ≥ c₀ |b - (t + r)| / (2 √r)` and `|ζ(b)| ≤ c₁ √r`.  Then for real `b'` with `|b' - t| ≤ r/4`,
`|Φ(b')| ≤ e^{L₀ + P} (1 + 1/κ)^P exp(a (-(2/π) σ κ + D₃ (c₁√r)³ + D₂ (c₁√r)²))`, `κ = (3 c₀/5) √r`.
The proof pulls the disc back by the real Möbius automorphism `w ↦ (w + u)/(1 + u w)`,
`u = (b' - t)/r`, applies Jensen's inequality at the centre and integrates the circle bound.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Unit-disc Jensen inequality (no symmetry): for `g` analytic on `ball 0 2` with `g 0 ≠ 0`,
`log ‖g 0‖ ≤ (2π)⁻¹ ∫_0^{2π} log ‖g(e^{iα})‖ dα`, the integrand being interval integrable. -/
lemma log_norm_le_circleAverage_unit {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 2))
    (hg0 : g 0 ≠ 0) :
    IntervalIntegrable (fun α : ℝ => Real.log ‖g (circleMap 0 1 α)‖) volume 0 (2 * π) ∧
    Real.log ‖g 0‖ ≤ (2 * π)⁻¹ * ∫ α in (0 : ℝ)..2 * π, Real.log ‖g (circleMap 0 1 α)‖ := by
  have hsub : closedBall (0 : ℂ) |(1 : ℝ)| ⊆ ball (0 : ℂ) 2 := by
    rw [abs_one]; exact closedBall_subset_ball (by norm_num)
  have hg_cl : AnalyticOnNhd ℂ g (closedBall 0 |(1 : ℝ)|) := hg.mono hsub
  have hjensen : Real.log ‖g 0‖ ≤ Real.circleAverage (fun z => Real.log ‖g z‖) 0 1 := by
    have hform := hg_cl.circleAverage_log_norm hg0
    have hsum_nn : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u : ℝ) *
        Real.log ((1 : ℝ) * ‖(0 : ℂ) - u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|)).support
      · have hDnn : 0 ≤ MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u :=
          MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_cl u
        have hu_mem : u ∈ closedBall (0 : ℂ) |(1 : ℝ)| :=
          (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|)).supportWithinDomain hu
        have hu_ne : u ≠ 0 := by
          intro h0; subst h0
          have hdiv0 := MeromorphicOn.divisor_apply hg_cl.meromorphicOn
            (by simp : (0 : ℂ) ∈ closedBall 0 |(1 : ℝ)|)
          have hord : analyticOrderAt g 0 = 0 :=
            (hg_cl 0 (by simp)).analyticOrderAt_eq_zero.2 hg0
          rw [Function.mem_support, hdiv0, (hg_cl 0 (by simp)).meromorphicOrderAt_eq, hord] at hu
          exact hu (by simp)
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hle : ‖u‖ ≤ 1 := by simpa using hu_mem
        have harg : 1 ≤ (1 : ℝ) * ‖(0 : ℂ) - u‖⁻¹ := by
          rw [zero_sub, norm_neg, one_mul, one_le_inv₀ hnorm_pos]; exact hle
        exact mul_nonneg (Int.cast_nonneg_iff.mpr hDnn) (Real.log_nonneg harg)
      · have h0 : MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u = 0 := by
          by_contra hne; exact hu hne
        simp [h0]
    linarith
  have hci : CircleIntegrable (fun z => Real.log ‖g z‖) 0 1 :=
    (hg_cl.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  refine ⟨hci, ?_⟩
  rw [Real.circleAverage_def, smul_eq_mul] at hjensen
  simpa using hjensen

/-- `∫_0^{2π} -log sin(α/2) dα ≤ 2π`, with interval integrability. -/
lemma neg_log_sin_half :
    IntervalIntegrable (fun α : ℝ => -Real.log (Real.sin (α / 2))) volume 0 (2 * π) ∧
    ∫ α in (0 : ℝ)..2 * π, -Real.log (Real.sin (α / 2)) ≤ 2 * π := by
  obtain ⟨hI, hle⟩ := integrableOn_neg_log_sin
  have hF : IntervalIntegrable (fun x : ℝ => -Real.log (Real.sin x)) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 hI
  have hint := (IntervalIntegrable.comp_mul_left_iff (a := 0) (b := π) (f := fun x : ℝ => -Real.log (Real.sin x))
    (c := 1 / 2) (by norm_num) eNorm_ne_top eNorm_ne_top).2 hF
  have e1 : (0 : ℝ) / (1 / 2) = 0 := by norm_num
  have e2 : π / (1 / 2) = 2 * π := by ring
  rw [e1, e2] at hint
  refine ⟨by simpa [div_eq_mul_inv, mul_comm] using hint, ?_⟩
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π)
    (fun x : ℝ => -Real.log (Real.sin x)) (c := 1 / 2) (by norm_num)
  have h3 : ∫ x in (0 : ℝ)..π, -Real.log (Real.sin x) = ∫ x in Ioo (0 : ℝ) π, -Real.log (Real.sin x) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have h4 : (fun α : ℝ => -Real.log (Real.sin (α / 2))) =
      (fun x : ℝ => -Real.log (Real.sin (1 / 2 * x))) := by
    funext x; rw [one_div, ← div_eq_inv_mul]
  rw [h4, h2]
  simp only [mul_zero, smul_eq_mul]
  have : (1 / 2 : ℝ) * (2 * π) = π := by ring
  rw [this, h3]
  have h5 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [h5]
  linarith

/-- `∫_0^{2π} sin(α/2) dα = 4`. -/
lemma integral_sin_half : ∫ α in (0 : ℝ)..2 * π, Real.sin (α / 2) = 4 := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π)
    (fun x : ℝ => Real.sin x) (c := 1 / 2) (by norm_num)
  have h4 : (fun α : ℝ => Real.sin (α / 2)) = (fun x : ℝ => Real.sin (1 / 2 * x)) := by
    funext x; rw [one_div, ← div_eq_inv_mul]
  rw [h4, h]
  simp only [mul_zero, smul_eq_mul]
  have : (1 / 2 : ℝ) * (2 * π) = π := by ring
  rw [this, integral_sin]
  simp
  norm_num

lemma norm_circleMap_sub_one (α : ℝ) : ‖circleMap 0 1 α - 1‖ = 2 * |Real.sin (α / 2)| := by
  have : circleMap 0 1 α = Complex.exp (Complex.I * (α : ℂ)) := by
    simp [circleMap, mul_comm]
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs]
  simp

lemma norm_mobiusDisk_sub_one_ge {u : ℝ} (hu : |u| ≤ 1 / 4) (α : ℝ) :
    (3 / 5 : ℝ) * ‖circleMap 0 1 α - 1‖ ≤ ‖mobiusDisk u (circleMap 0 1 α) - 1‖ := by
  set w : ℂ := circleMap 0 1 α with hw
  have hw1 : ‖w‖ = 1 := by simp [w, circleMap]
  have hden : 1 + (u : ℂ) * w ≠ 0 := mobiusDisk_den_ne_zero hu (by rw [hw1]; norm_num)
  have e : mobiusDisk u w - 1 = (w - 1) * ((1 - u : ℝ) : ℂ) / (1 + (u : ℂ) * w) := by
    unfold mobiusDisk
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    push_cast
    ring
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hu1 : (3 / 4 : ℝ) ≤ |1 - u| := by
    rw [abs_of_nonneg (by linarith [(abs_le.1 hu).2])]
    linarith [(abs_le.1 hu).2]
  have hd : ‖1 + (u : ℂ) * w‖ ≤ 5 / 4 := by
    calc ‖1 + (u : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) * w‖ := norm_add_le _ _
      _ = 1 + |u| * 1 := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hw1]
      _ ≤ 5 / 4 := by linarith
  have hdpos : 0 < ‖1 + (u : ℂ) * w‖ := norm_pos_iff.2 hden
  rw [le_div_iff₀ hdpos]
  have h0 := norm_nonneg (w - 1)
  calc 3 / 5 * ‖w - 1‖ * ‖1 + (u : ℂ) * w‖ ≤ 3 / 5 * ‖w - 1‖ * (5 / 4) := by gcongr
    _ = ‖w - 1‖ * (3 / 4) := by ring
    _ ≤ ‖w - 1‖ * |1 - u| := by gcongr

/-- The integral of the majorant used in `tip_average`. -/
lemma integral_majorant (K P c : ℝ) :
    ∫ α in (0 : ℝ)..2 * π, (K + P * (-Real.log (Real.sin (α / 2))) + c * Real.sin (α / 2)) =
      K * (2 * π) + P * (∫ α in (0 : ℝ)..2 * π, -Real.log (Real.sin (α / 2))) + c * 4 := by
  have hF1 := neg_log_sin_half.1
  have hsin_int : IntervalIntegrable (fun α : ℝ => Real.sin (α / 2)) volume 0 (2 * π) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hK : IntervalIntegrable (fun _ : ℝ => K) volume 0 (2 * π) := intervalIntegrable_const
  have hA : IntervalIntegrable (fun α : ℝ => K + P * (-Real.log (Real.sin (α / 2)))) volume 0 (2 * π) :=
    hK.add (hF1.const_mul P)
  rw [intervalIntegral.integral_add hA (hsin_int.const_mul c),
    intervalIntegral.integral_add hK (hF1.const_mul P),
    intervalIntegral.integral_const_mul P, intervalIntegral.integral_const_mul c, integral_sin_half,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- **`eq:L-tip-average`, abstract form (Möbius–Jensen averaging on the tip circle).**

`Φ` is holomorphic on `ball t (5r)`; on the circle `|b - t| = r` (away from the slit point `t + r`)
it obeys `log |Φ(b)| ≤ L₀ + P log(1 + 1/Re ζ(b)) + a(-σ Re ζ(b) + D₃ |ζ(b)|³ + D₂ |ζ(b)|²)` for a chart
`ζ` with `Re ζ(b) ≥ c₀ |b - (t + r)|/(2√r)` and `|ζ(b)| ≤ c₁ √r` (the paper's `Re ζ ≍ √r |sin(θ/2)|`).
Then for real `b'`, `|b' - t| ≤ r/4`, with `κ = 3 c₀ √r / 5`:
`|Φ(b')| ≤ exp(L₀ + P (log(1 + 1/κ) + 1) + a(-(2/π) σ κ + D₃ (c₁√r)³ + D₂ (c₁√r)²))`.
The averaging density is that of the paper (`P_u(φ)` between `3/5` and `5/3`), realised by pulling back
along the real Möbius automorphism `w ↦ (w + u)/(1 + u w)`, `u = (b' - t)/r`. -/
theorem tip_average {t r a σ L0 P D3 D2 c0 c1 : ℝ} {Φ ζ : ℂ → ℂ}
    (hr : 0 < r) (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hP : 0 ≤ P) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2)
    (hc0 : 0 < c0) (_hc1 : 0 ≤ c1)
    (hΦ : DifferentiableOn ℂ Φ (ball (t : ℂ) (5 * r)))
    (hcirc : ∀ b : ℂ, ‖b - t‖ = r → b ≠ t + r →
      Real.log ‖Φ b‖ ≤ L0 + P * Real.log (1 + ((ζ b).re)⁻¹) +
        a * (-σ * (ζ b).re + D3 * ‖ζ b‖ ^ 3 + D2 * ‖ζ b‖ ^ 2))
    (hre : ∀ b : ℂ, ‖b - t‖ = r → c0 * ‖b - (t + r)‖ / (2 * √r) ≤ (ζ b).re)
    (hnorm : ∀ b : ℂ, ‖b - t‖ = r → ‖ζ b‖ ≤ c1 * √r)
    {b' : ℝ} (hb' : |b' - t| ≤ r / 4) :
    ‖Φ b'‖ ≤ Real.exp (L0 + P * (Real.log (1 + (3 * c0 * √r / 5)⁻¹) + 1) +
      a * (-(2 / π) * σ * (3 * c0 * √r / 5) + D3 * (c1 * √r) ^ 3 + D2 * (c1 * √r) ^ 2)) := by
  have hpi := Real.pi_pos
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hsr2 : √r * √r = r := Real.mul_self_sqrt hr.le
  set κ : ℝ := 3 * c0 * √r / 5 with hκ
  have hκ0 : 0 < κ := by positivity
  set u : ℝ := (b' - t) / r with hu_def
  have hu : |u| ≤ 1 / 4 := by
    rw [hu_def, abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  set g : ℂ → ℂ := fun w => Φ ((t : ℂ) + (r : ℂ) * mobiusDisk u w) with hg_def
  have hg : AnalyticOnNhd ℂ g (ball 0 2) := by
    have hdiff : DifferentiableOn ℂ g (ball 0 2) := by
      intro w hw
      have hw_norm : ‖w‖ < 2 := mem_ball_zero_iff.mp hw
      have hden_ne : 1 + (u : ℂ) * w ≠ 0 := mobiusDisk_den_ne_zero hu hw_norm
      have hden_ge : (1 : ℝ) / 2 ≤ ‖1 + (u : ℂ) * w‖ := by
        have h1 : ‖(u : ℂ) * w‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [abs_nonneg u, norm_nonneg w]
        have h2 := norm_sub_norm_le (1 : ℂ) (-((u : ℂ) * w))
        rw [sub_neg_eq_add, norm_one, norm_neg] at h2
        linarith
      have hnum_le : ‖w + (u : ℂ)‖ ≤ 9 / 4 := by
        calc ‖w + (u : ℂ)‖ ≤ ‖w‖ + ‖(u : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + |u| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 9 / 4 := by linarith
      have hmem : (t : ℂ) + (r : ℂ) * mobiusDisk u w ∈ ball (t : ℂ) (5 * r) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hn : ‖(r : ℂ) * mobiusDisk u w‖ ≤ (9 / 2) * r := by
          unfold mobiusDisk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_div]
          calc r * (‖w + (u : ℂ)‖ / ‖1 + (u : ℂ) * w‖)
              ≤ r * ((9 / 4) / (1 / 2)) := by gcongr
            _ = (9 / 2) * r := by ring
        linarith
      have hΦ_at : DifferentiableAt ℂ Φ ((t : ℂ) + (r : ℂ) * mobiusDisk u w) :=
        hΦ.differentiableAt (isOpen_ball.mem_nhds hmem)
      have hφ_at : DifferentiableAt ℂ (fun z : ℂ => (t : ℂ) + (r : ℂ) * mobiusDisk u z) w := by
        unfold mobiusDisk
        exact (differentiableAt_const _).add ((differentiableAt_const _).mul
          ((differentiableAt_id.add (differentiableAt_const _)).div
            ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
            hden_ne))
      exact (hΦ_at.comp w hφ_at).differentiableWithinAt
    exact hdiff.analyticOnNhd isOpen_ball
  have hg0 : g 0 = Φ b' := by
    simp only [hg_def, mobiusDisk_zero]
    congr 1
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hu_def]; push_cast; field_simp; ring
  by_cases hz : Φ b' = 0
  · rw [hz]; simp only [norm_zero]; exact (Real.exp_pos _).le
  have hg0ne : g 0 ≠ 0 := by rwa [hg0]
  obtain ⟨hint, hJ⟩ := log_norm_le_circleAverage_unit hg hg0ne
  rw [hg0] at hJ
  -- the majorant
  set K : ℝ := L0 + P * Real.log (1 + κ⁻¹) + a * (D3 * (c1 * √r) ^ 3 + D2 * (c1 * √r) ^ 2) with hK
  set m : ℝ → ℝ := fun α => K + P * (-Real.log (Real.sin (α / 2))) +
    (-(a * σ * κ)) * Real.sin (α / 2) with hm
  have hpt : ∀ α ∈ Ioo (0 : ℝ) (2 * π), Real.log ‖g (circleMap 0 1 α)‖ ≤ m α := by
    intro α hα
    have hs0 : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
    have hs1 : Real.sin (α / 2) ≤ 1 := Real.sin_le_one _
    set s := Real.sin (α / 2) with hs
    set w : ℂ := circleMap 0 1 α with hw
    set bα : ℂ := (t : ℂ) + (r : ℂ) * mobiusDisk u w with hbα
    have hM1 : ‖mobiusDisk u w‖ = 1 := norm_mobiusDisk_circle hu α
    have hb1 : ‖bα - t‖ = r := by
      rw [hbα, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hM1,
        mul_one]
    have hMd : (6 / 5 : ℝ) * s ≤ ‖mobiusDisk u w - 1‖ := by
      have h1 := norm_mobiusDisk_sub_one_ge hu α
      rw [norm_circleMap_sub_one, abs_of_pos hs0] at h1
      linarith
    have hbd : (6 / 5 : ℝ) * r * s ≤ ‖bα - (t + r)‖ := by
      have : bα - ((t : ℂ) + r) = (r : ℂ) * (mobiusDisk u w - 1) := by rw [hbα]; ring
      rw [show ((t : ℂ) + (r : ℂ)) = ((t : ℂ) + r) from rfl, this, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    have hne : bα ≠ (t : ℂ) + r := by
      intro h
      rw [h, sub_self, norm_zero] at hbd
      have : 0 < (6 / 5 : ℝ) * r * s := by positivity
      linarith
    have hX : κ * s ≤ (ζ bα).re := by
      refine le_trans ?_ (hre bα hb1)
      have : c0 * ((6 / 5 : ℝ) * r * s) / (2 * √r) = κ * s := by
        rw [hκ]; field_simp; nlinarith [hsr2]
      rw [← this]
      gcongr
    have hXpos : 0 < κ * s := by positivity
    have hlog : Real.log (1 + ((ζ bα).re)⁻¹) ≤ Real.log (1 + κ⁻¹) + -Real.log s := by
      have h1 : ((ζ bα).re)⁻¹ ≤ (κ * s)⁻¹ := inv_anti₀ hXpos hX
      have h2 : 1 + (κ * s)⁻¹ ≤ (1 + κ⁻¹) / s := by
        rw [le_div_iff₀ hs0, add_mul, one_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]
        nlinarith [inv_pos.2 hκ0]
      have h3 : 0 < 1 + ((ζ bα).re)⁻¹ := by
        have := inv_pos.2 (lt_of_lt_of_le hXpos hX); linarith
      calc Real.log (1 + ((ζ bα).re)⁻¹) ≤ Real.log ((1 + κ⁻¹) / s) :=
            Real.log_le_log h3 (by linarith)
        _ = Real.log (1 + κ⁻¹) + -Real.log s := by
            rw [Real.log_div (by positivity) hs0.ne']; ring
    have hz1 := hcirc bα hb1 hne
    have hzn := hnorm bα hb1
    have hn3 : ‖ζ bα‖ ^ 3 ≤ (c1 * √r) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hzn 3
    have hn2 : ‖ζ bα‖ ^ 2 ≤ (c1 * √r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
    have hgeq : g w = Φ bα := rfl
    rw [hgeq]
    refine hz1.trans ?_
    simp only [hm, hK]
    have e1 : P * Real.log (1 + ((ζ bα).re)⁻¹) ≤ P * (Real.log (1 + κ⁻¹) + -Real.log s) :=
      mul_le_mul_of_nonneg_left hlog hP
    have e2 : -σ * (ζ bα).re ≤ -σ * (κ * s) := by nlinarith
    have e3 : a * (-σ * (ζ bα).re + D3 * ‖ζ bα‖ ^ 3 + D2 * ‖ζ bα‖ ^ 2) ≤
        a * (-σ * (κ * s) + D3 * (c1 * √r) ^ 3 + D2 * (c1 * √r) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have := mul_le_mul_of_nonneg_left hn3 hD3
      have := mul_le_mul_of_nonneg_left hn2 hD2
      linarith
    linarith only [e1, e3]
  -- integrate the majorant
  have hF1 := neg_log_sin_half
  have hsin_int : IntervalIntegrable (fun α : ℝ => Real.sin (α / 2)) volume 0 (2 * π) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hm_int : IntervalIntegrable m volume 0 (2 * π) :=
    ((intervalIntegrable_const (c := K)).add (hF1.1.const_mul P)).add (hsin_int.const_mul _)
  have hmono : ∫ α in (0 : ℝ)..2 * π, Real.log ‖g (circleMap 0 1 α)‖ ≤
      ∫ α in (0 : ℝ)..2 * π, m α := by
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo hpt
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).1 hint
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).1 hm_int
  have hmint : ∫ α in (0 : ℝ)..2 * π, m α ≤
      K * (2 * π) + P * (2 * π) + (-(a * σ * κ)) * 4 := by
    have e : ∫ α in (0 : ℝ)..2 * π, m α = K * (2 * π) + P * (∫ α in (0 : ℝ)..2 * π, -Real.log (Real.sin (α / 2))) +
        (-(a * σ * κ)) * 4 := integral_majorant K P _
    rw [e]
    have := mul_le_mul_of_nonneg_left hF1.2 hP
    linarith only [this]
  have hfinal : Real.log ‖Φ b'‖ ≤ K + P - 2 / π * (a * σ * κ) := by
    have h1 := hJ.trans (mul_le_mul_of_nonneg_left (hmono.trans hmint) (by positivity))
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring
  have hpos : 0 < ‖Φ b'‖ := norm_pos_iff.2 hz
  calc ‖Φ b'‖ = Real.exp (Real.log ‖Φ b'‖) := (Real.exp_log hpos).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        refine hfinal.trans (le_of_eq ?_)
        simp only [hK]
        ring

/-- **`eq:L-scaled-tip` / `eq:L29c`, abstract form.**  Take `tip_average` at the scaled radius
`r = ε² d` (`0 < d ≤ 1`, `0 < ε ≤ 1`) with the constants `σ ≥ cs d`, `D₃ ≤ B`, `D₂ ≤ B √d`
(`D₂ ≲ Δ ≤ √d` in the paper) and `ε` small, `B c₁² (c₁ + 1) ε ≤ c cs/2`, `c = 6 c₀/(5π)`.
Then for real `b'` with `|b' - t| ≤ ε² d/4`,
`|Φ(b')| ≤ exp(L₀ + P (log(1 + 5/(3 c₀ ε)) - (log d)/2 + 1) - a (c cs ε/2) d^{3/2})`,
i.e. `C a^P d^{-P/2} e^{-c' a d^{3/2}}` times `e^{L₀ - log(C a^P M)}`.  With `d = 1` this is the
fixed-radius estimate `eq:L29c`. -/
theorem tip_average_scaled {t a σ L0 P D3 D2 c0 c1 B d ε cs : ℝ} {Φ ζ : ℂ → ℂ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) (hcs : 0 ≤ cs)
    (hσ : cs * d ≤ σ) (hP : 0 ≤ P) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2)
    (hD3B : D3 ≤ B) (hD2B : D2 ≤ B * √d) (hc0 : 0 < c0) (hc1 : 0 ≤ c1)
    (hsmall : B * c1 ^ 2 * (c1 + 1) * ε ≤ 6 * c0 / (5 * π) * cs / 2)
    (hΦ : DifferentiableOn ℂ Φ (ball (t : ℂ) (5 * (ε ^ 2 * d))))
    (hcirc : ∀ b : ℂ, ‖b - t‖ = ε ^ 2 * d → b ≠ t + (ε ^ 2 * d : ℝ) →
      Real.log ‖Φ b‖ ≤ L0 + P * Real.log (1 + ((ζ b).re)⁻¹) +
        a * (-σ * (ζ b).re + D3 * ‖ζ b‖ ^ 3 + D2 * ‖ζ b‖ ^ 2))
    (hre : ∀ b : ℂ, ‖b - t‖ = ε ^ 2 * d →
      c0 * ‖b - (t + (ε ^ 2 * d : ℝ))‖ / (2 * √(ε ^ 2 * d)) ≤ (ζ b).re)
    (hnorm : ∀ b : ℂ, ‖b - t‖ = ε ^ 2 * d → ‖ζ b‖ ≤ c1 * √(ε ^ 2 * d))
    {b' : ℝ} (hb' : |b' - t| ≤ ε ^ 2 * d / 4) :
    ‖Φ b'‖ ≤ Real.exp (L0 + P * (Real.log (1 + 5 / (3 * c0 * ε)) - Real.log d / 2 + 1) -
      a * (6 * c0 / (5 * π) * cs * ε / 2) * (d * √d)) := by
  have hpi := Real.pi_pos
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have hsd2 : √d * √d = d := Real.mul_self_sqrt hd.le
  have hr : 0 < ε ^ 2 * d := by positivity
  have hsr : √(ε ^ 2 * d) = ε * √d := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  have hσ0 : 0 ≤ σ := (mul_nonneg hcs hd.le).trans hσ
  have key := tip_average (t := t) (r := ε ^ 2 * d) (a := a) (σ := σ) (L0 := L0) (P := P)
    (D3 := D3) (D2 := D2) (c0 := c0) (c1 := c1) hr ha hσ0 hP hD3 hD2 hc0 hc1 hΦ hcirc hre hnorm hb'
  refine key.trans (Real.exp_le_exp.2 ?_)
  rw [hsr]
  set c : ℝ := 6 * c0 / (5 * π) with hc
  have hc0' : 0 < c := by positivity
  set κ : ℝ := 3 * c0 * (ε * √d) / 5 with hκ
  have hκpos : 0 < κ := by positivity
  -- the logarithmic prefactor
  have hlog : Real.log (1 + κ⁻¹) ≤ Real.log (1 + 5 / (3 * c0 * ε)) - Real.log d / 2 := by
    have h1 : 1 + κ⁻¹ ≤ (1 + 5 / (3 * c0 * ε)) / √d := by
      have : κ⁻¹ = 5 / (3 * c0 * ε) / √d := by rw [hκ]; field_simp
      rw [this, le_div_iff₀ hsd, add_mul, one_mul, div_mul_cancel₀ _ hsd.ne']
      have : √d ≤ 1 := by
        rw [Real.sqrt_le_one]; exact hd1
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 5) (by positivity : 0 < 3 * c0 * ε)]
    calc Real.log (1 + κ⁻¹) ≤ Real.log ((1 + 5 / (3 * c0 * ε)) / √d) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (1 + 5 / (3 * c0 * ε)) - Real.log d / 2 := by
          rw [Real.log_div (by positivity) hsd.ne', Real.log_sqrt hd.le]
  have e1 : P * (Real.log (1 + κ⁻¹) + 1) ≤
      P * (Real.log (1 + 5 / (3 * c0 * ε)) - Real.log d / 2 + 1) := by
    apply mul_le_mul_of_nonneg_left _ hP
    linarith
  -- the exponent
  have hκc : 2 / π * κ = c * (ε * √d) := by rw [hκ, hc]; field_simp; ring
  have h2 : -(2 / π) * σ * κ ≤ -(c * cs * ε * (d * √d)) := by
    have : -(2 / π) * σ * κ = -(σ * (2 / π * κ)) := by ring
    rw [this, hκc]
    have : cs * d * (c * (ε * √d)) ≤ σ * (c * (ε * √d)) := by
      apply mul_le_mul_of_nonneg_right hσ (by positivity)
    nlinarith
  have hq : 0 ≤ ε * √d := by positivity
  have h3 : D3 * (c1 * (ε * √d)) ^ 3 ≤ B * c1 ^ 3 * ε ^ 3 * (d * √d) := by
    have : (c1 * (ε * √d)) ^ 3 = c1 ^ 3 * ε ^ 3 * (d * √d) := by
      have : (√d) ^ 3 = d * √d := by rw [pow_succ, sq, hsd2]
      rw [mul_pow, mul_pow, this]
      ring
    rw [this]
    have h0 : 0 ≤ c1 ^ 3 * ε ^ 3 * (d * √d) := by positivity
    calc D3 * (c1 ^ 3 * ε ^ 3 * (d * √d)) ≤ B * (c1 ^ 3 * ε ^ 3 * (d * √d)) :=
          mul_le_mul_of_nonneg_right hD3B h0
      _ = _ := by ring
  have h4 : D2 * (c1 * (ε * √d)) ^ 2 ≤ B * c1 ^ 2 * ε ^ 2 * (d * √d) := by
    have : (c1 * (ε * √d)) ^ 2 = c1 ^ 2 * ε ^ 2 * d := by
      rw [mul_pow, mul_pow, sq (√d), hsd2]
      ring
    rw [this]
    have h0 : 0 ≤ c1 ^ 2 * ε ^ 2 * d := by positivity
    calc D2 * (c1 ^ 2 * ε ^ 2 * d) ≤ B * √d * (c1 ^ 2 * ε ^ 2 * d) :=
          mul_le_mul_of_nonneg_right hD2B h0
      _ = _ := by ring
  have hB : 0 ≤ B := hD3.trans hD3B
  have h5 : B * c1 ^ 3 * ε ^ 3 + B * c1 ^ 2 * ε ^ 2 ≤ c * cs * ε / 2 := by
    have hx : 0 ≤ B * c1 ^ 3 * ε ^ 2 * (1 - ε) :=
      mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg hc1 3)) (sq_nonneg ε)) (sub_nonneg.2 hε1)
    have h6 : B * c1 ^ 2 * (c1 + 1) * ε * ε ≤ c * cs / 2 * ε :=
      mul_le_mul_of_nonneg_right hsmall hε.le
    nlinarith only [hx, h6]
  have hdd : 0 ≤ d * √d := by positivity
  have h5d := mul_le_mul_of_nonneg_right h5 hdd
  have h7 : a * (-(2 / π) * σ * κ + D3 * (c1 * (ε * √d)) ^ 3 + D2 * (c1 * (ε * √d)) ^ 2) ≤
      -(a * (c * cs * ε / 2) * (d * √d)) := by
    have hin : -(2 / π) * σ * κ + D3 * (c1 * (ε * √d)) ^ 3 + D2 * (c1 * (ε * √d)) ^ 2 ≤
        -((c * cs * ε / 2) * (d * √d)) := by
      linarith only [h2, h3, h4, h5d]
    have := mul_le_mul_of_nonneg_left hin ha
    linarith only [this]
  linarith only [e1, h7]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average_scaled

end FormalResearch.ModularBootstrap.Spin.SpinZ
