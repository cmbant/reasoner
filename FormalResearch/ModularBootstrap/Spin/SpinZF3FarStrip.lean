module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZUOrig
public import FormalResearch.ModularBootstrap.PoissonJensen.HalfPlaneJensen

/-!
# SPIN-Z Part L (L3a, part 3a): Norm-only half-plane Poisson--Jensen and far-strip derivative bound

Paper II, `spinning_integer_poincare.tex`, Section `isl:F3`(2).

This module provides two reusable ingredients for `isl:F3`(2):

1. `halfPlane_norm_poissonJensen` and `halfPlane_re_poissonJensen`: norm-only / real-part versions
   of the upper half-plane Poisson--Jensen inequality for nonvanishing bounded holomorphic functions,
   avoiding any boundary-limit assumption on imaginary parts.
2. `halfStrip_re_le_poisson`: damped upper half-strip Poisson inequality for holomorphic functions
   of linear real-part growth on `spinZUpperHalfStrip = {0 < Im b < 1/2}`, cancelling the
   `outerB0` damping factor via `uhp_log_outerB0_poisson`.
3. `deriv_uOrigB_far_strip_lower_bound`: uniform lower bound on `Re (deriv (uOrigB bt Δ) b)` in the
   far strip `{b ∈ slitStrip bt | bt + 2 ≤ b.re}` (derived by expressing
   `D(b) = uOrigB bt Δ b + (2π/3) b + (2π/3) i b²` as a half-strip Poisson integral, differentiating
   under the integral sign to `-π i ∫ D_bdy(t) / sinh²(π(b - t)) dt`, and integrating by parts on
   `[bt + 1, ∞)` where `D_bdy'(t) ≥ 0`).
-/

@[expose] public section

open Real Complex Metric MeasureTheory Set Filter Topology MeromorphicOn
open scoped Real ENNReal Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Norm-only and real-part half-plane Poisson--Jensen -/

private lemma beta_param_integral_eq' {z₀ : ℂ} (hz₀ : 0 < z₀.im) (f : ℝ → ℝ) :
    ∫ σ : ℝ, f σ * poissonKernel z₀.re z₀.im σ =
      (2 * π)⁻¹ * ∫ θ in Ioo 0 (2 * π),
        f (z₀.re + z₀.im * Real.tan ((θ - π) / 2)) := by
  let φ : ℝ → ℝ := fun β => z₀.re + z₀.im * Real.tan β
  let φ' : ℝ → ℝ := fun β => z₀.im / Real.cos β ^ 2
  have himg : φ '' Ioo (-(π / 2)) (π / 2) = univ := by
    ext σ
    simp only [mem_image, mem_Ioo, mem_univ, iff_true, φ]
    have hmem : (σ - z₀.re) / z₀.im ∈ Real.tan '' Ioo (-(π / 2)) (π / 2) := by
      rw [Real.image_tan_Ioo]; trivial
    obtain ⟨β, hβ, htan⟩ := hmem
    refine ⟨β, hβ, ?_⟩
    rw [htan]
    field_simp [hz₀.ne']
    ring
  have hcov := integral_image_eq_integral_abs_deriv_smul (f := φ) (f' := φ')
    measurableSet_Ioo
    (fun β hβ => by
      have hc := (Real.cos_pos_of_mem_Ioo hβ).ne'
      have hd := (Real.hasDerivAt_tan hc).const_mul z₀.im |>.const_add z₀.re
      exact hd.congr_deriv (by dsimp [φ']; ring) |>.hasDerivWithinAt)
    (fun β₁ hβ₁ β₂ hβ₂ heq => by
      have h1 : Real.tan β₁ = Real.tan β₂ := by
        dsimp [φ] at heq
        exact mul_left_cancel₀ hz₀.ne' (by linarith)
      exact Real.strictMonoOn_tan.injOn hβ₁ hβ₂ h1)
    (fun σ => f σ * poissonKernel z₀.re z₀.im σ)
  rw [himg, Measure.restrict_univ] at hcov
  have hsimp : ∫ β in Ioo (-(π / 2)) (π / 2),
      |φ' β| • (f (φ β) * poissonKernel z₀.re z₀.im (φ β)) =
      π⁻¹ * ∫ β in Ioo (-(π / 2)) (π / 2), f (φ β) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
    have hc : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo hβ
    have hc2 : 0 < Real.cos β ^ 2 := sq_pos_of_pos hc
    have hφ' : 0 < φ' β := div_pos hz₀ hc2
    rw [abs_of_pos hφ', smul_eq_mul]
    have hP : φ' β * poissonKernel z₀.re z₀.im (φ β) = π⁻¹ := by
      unfold poissonKernel
      dsimp [φ, φ']
      have htan : Real.tan β ^ 2 + 1 = (Real.cos β ^ 2)⁻¹ := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        have hpy : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
        field_simp [hc.ne']
        linarith
      have hden : (z₀.re + z₀.im * Real.tan β - z₀.re) ^ 2 + z₀.im ^ 2 =
          z₀.im ^ 2 * (Real.tan β ^ 2 + 1) := by ring
      rw [hden, htan]
      field_simp [hz₀.ne', hc.ne', Real.pi_pos.ne']
    calc φ' β * (f (φ β) * poissonKernel z₀.re z₀.im (φ β))
        = f (φ β) * (φ' β * poissonKernel z₀.re z₀.im (φ β)) := by ring
      _ = π⁻¹ * f (φ β) := by rw [hP]; ring
  rw [hcov, hsimp]
  let ψ : ℝ → ℝ := fun β => 2 * β + π
  have hψ_img : ψ '' Ioo (-(π / 2)) (π / 2) = Ioo 0 (2 * π) := by
    ext θ; simp only [mem_image, mem_Ioo, ψ]
    constructor
    · rintro ⟨β, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; refine ⟨(θ - π) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hψ_cov := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (-(π / 2)) (π / 2)) (f := ψ) (f' := fun _ => 2)
    measurableSet_Ioo
    (fun β _ => (((hasDerivAt_id β).const_mul 2).add_const π).congr_deriv (by ring) |>.hasDerivWithinAt)
    (fun β₁ _ β₂ _ heq => by dsimp [ψ] at heq; linarith)
    (fun θ => f (z₀.re + z₀.im * Real.tan ((θ - π) / 2)))
  rw [hψ_img] at hψ_cov
  have hψ_eq : ∫ θ in Ioo 0 (2 * π), f (z₀.re + z₀.im * Real.tan ((θ - π) / 2)) =
      2 * ∫ β in Ioo (-(π / 2)) (π / 2), f (φ β) := by
    rw [hψ_cov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun β _ => ?_
    rw [abs_of_pos two_pos, smul_eq_mul]
    dsimp [φ, ψ]
    have heq_arg : (2 * β + π - π) / 2 = β := by ring
    rw [heq_arg]
  rw [hψ_eq]
  have hpi := Real.pi_pos.ne'
  field_simp

private lemma beta_param_integrable_iff' {z₀ : ℂ} (hz₀ : 0 < z₀.im) (f : ℝ → ℝ) :
    Integrable (fun σ : ℝ => f σ * poissonKernel z₀.re z₀.im σ) ↔
      IntegrableOn (fun θ : ℝ => f (z₀.re + z₀.im * Real.tan ((θ - π) / 2))) (Ioo 0 (2 * π)) := by
  let φ : ℝ → ℝ := fun β => z₀.re + z₀.im * Real.tan β
  let φ' : ℝ → ℝ := fun β => z₀.im / Real.cos β ^ 2
  have himg : φ '' Ioo (-(π / 2)) (π / 2) = univ := by
    ext σ; simp only [mem_image, mem_Ioo, mem_univ, iff_true, φ]
    have hmem : (σ - z₀.re) / z₀.im ∈ Real.tan '' Ioo (-(π / 2)) (π / 2) := by
      rw [Real.image_tan_Ioo]; trivial
    obtain ⟨β, hβ, htan⟩ := hmem
    refine ⟨β, hβ, ?_⟩; rw [htan]; field_simp [hz₀.ne']; ring
  have hcov := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := φ) (f' := φ')
    measurableSet_Ioo
    (fun β hβ => by
      have hc := (Real.cos_pos_of_mem_Ioo hβ).ne'
      have hd := (Real.hasDerivAt_tan hc).const_mul z₀.im |>.const_add z₀.re
      exact hd.congr_deriv (by dsimp [φ']; ring) |>.hasDerivWithinAt)
    (fun β₁ hβ₁ β₂ hβ₂ heq => by
      have h1 : Real.tan β₁ = Real.tan β₂ := by
        dsimp [φ] at heq; exact mul_left_cancel₀ hz₀.ne' (by linarith)
      exact Real.strictMonoOn_tan.injOn hβ₁ hβ₂ h1)
    (fun σ => f σ * poissonKernel z₀.re z₀.im σ)
  rw [himg, integrableOn_univ] at hcov
  have hcongr : IntegrableOn (fun β : ℝ => |φ' β| • (f (φ β) * poissonKernel z₀.re z₀.im (φ β)))
      (Ioo (-(π / 2)) (π / 2)) ↔
      IntegrableOn (fun β : ℝ => π⁻¹ * f (φ β)) (Ioo (-(π / 2)) (π / 2)) := by
    refine integrableOn_congr_fun (fun β hβ => ?_) measurableSet_Ioo
    have hc : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo hβ
    have hφ' : 0 < φ' β := div_pos hz₀ (sq_pos_of_pos hc)
    rw [abs_of_pos hφ', smul_eq_mul]
    have hP : φ' β * poissonKernel z₀.re z₀.im (φ β) = π⁻¹ := by
      unfold poissonKernel; dsimp [φ, φ']
      have htan : Real.tan β ^ 2 + 1 = (Real.cos β ^ 2)⁻¹ := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        have hpy : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
        field_simp [hc.ne']; linarith
      have hden : (z₀.re + z₀.im * Real.tan β - z₀.re) ^ 2 + z₀.im ^ 2 =
          z₀.im ^ 2 * (Real.tan β ^ 2 + 1) := by ring
      rw [hden, htan]; field_simp [hz₀.ne', hc.ne', Real.pi_pos.ne']
    calc φ' β * (f (φ β) * poissonKernel z₀.re z₀.im (φ β))
        = f (φ β) * (φ' β * poissonKernel z₀.re z₀.im (φ β)) := by ring
      _ = π⁻¹ * f (φ β) := by rw [hP]; ring
  rw [hcov, hcongr, IntegrableOn,
    integrable_const_mul_iff (Ne.isUnit (inv_ne_zero Real.pi_pos.ne'))]
  let ψ : ℝ → ℝ := fun β => 2 * β + π
  have hψ_img : ψ '' Ioo (-(π / 2)) (π / 2) = Ioo 0 (2 * π) := by
    ext θ; simp only [mem_image, mem_Ioo, ψ]
    constructor
    · rintro ⟨β, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; refine ⟨(θ - π) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hψ_cov := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioo (-(π / 2)) (π / 2)) (f := ψ) (f' := fun _ => 2)
    measurableSet_Ioo
    (fun β _ => (((hasDerivAt_id β).const_mul 2).add_const π).congr_deriv (by ring) |>.hasDerivWithinAt)
    (fun β₁ _ β₂ _ heq => by dsimp [ψ] at heq; linarith)
    (fun θ => f (z₀.re + z₀.im * Real.tan ((θ - π) / 2)))
  rw [hψ_img] at hψ_cov
  rw [hψ_cov]
  have hcongr2 : IntegrableOn (fun β : ℝ => |(2 : ℝ)| • f (z₀.re + z₀.im * Real.tan ((ψ β - π) / 2)))
      (Ioo (-(π / 2)) (π / 2)) ↔
      IntegrableOn (fun β : ℝ => 2 * f (φ β)) (Ioo (-(π / 2)) (π / 2)) := by
    refine integrableOn_congr_fun (fun β _ => ?_) measurableSet_Ioo
    rw [abs_of_pos two_pos, smul_eq_mul]
    dsimp [φ, ψ]
    have heq_arg : (2 * β + π - π) / 2 = β := by ring
    rw [heq_arg]
  rw [hcongr2, IntegrableOn, integrable_const_mul_iff (Ne.isUnit two_ne_zero)]

private lemma ae_pullback_theta' {z₀ : ℂ} (hz₀ : 0 < z₀.im) {P : ℝ → Prop}
    (hP : ∀ᵐ σ : ℝ ∂volume, P σ) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo 0 (2 * π))),
      P (z₀.re + z₀.im * Real.tan ((θ - π) / 2)) := by
  let S : Set ℝ := {σ : ℝ | ¬ P σ}
  have h1 : Integrable (fun σ : ℝ => S.indicator (fun _ => (1 : ℝ)) σ * poissonKernel z₀.re z₀.im σ) := by
    refine (integrable_zero ℝ ℝ volume).congr ?_
    filter_upwards [hP] with σ hσ
    have hnot : σ ∉ S := fun h => h hσ
    simp [Set.indicator_of_notMem hnot]
  have h2 := (beta_param_integrable_iff' hz₀ (S.indicator (fun _ => (1 : ℝ)))).mp h1
  have hval := beta_param_integral_eq' hz₀ (S.indicator (fun _ => (1 : ℝ)))
  have hzero1 : ∫ σ : ℝ, S.indicator (fun _ => (1 : ℝ)) σ * poissonKernel z₀.re z₀.im σ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hP] with σ hσ
    have hnot : σ ∉ S := fun h => h hσ
    simp [Set.indicator_of_notMem hnot]
  rw [hzero1] at hval
  have h2pi : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity [Real.pi_pos])
  have hzero2 : ∫ θ in Ioo 0 (2 * π),
      S.indicator (fun _ => (1 : ℝ)) (z₀.re + z₀.im * Real.tan ((θ - π) / 2)) = 0 := by
    rcases mul_eq_zero.mp hval.symm with h | h
    · exact absurd h h2pi
    · exact h
  have hae0 : (fun θ : ℝ => S.indicator (fun _ => (1 : ℝ)) (z₀.re + z₀.im * Real.tan ((θ - π) / 2))) =ᵐ[volume.restrict (Ioo 0 (2 * π))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun θ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) h2).mp hzero2
  filter_upwards [hae0] with θ hθ
  by_contra hnot
  have hmem : z₀.re + z₀.im * Real.tan ((θ - π) / 2) ∈ S := hnot
  simp [Set.indicator_of_mem hmem] at hθ

/-- **Norm-only Poisson--Jensen inequality on the upper half-plane** for a nonvanishing bounded
holomorphic function `F` whose log-modulus has boundary limits `u` a.e. on `ℝ`. -/
theorem halfPlane_norm_poissonJensen {F : ℂ → ℂ} {u : ℝ → ℝ} {M : ℝ} (_hM : 0 < M)
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hF_ne : ∀ z : ℂ, 0 < z.im → F z ≠ 0)
    (hF_bd : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ M)
    (hF_bdy : ∀ᵐ σ : ℝ ∂volume,
      Tendsto (fun z : ℂ => Real.log ‖F z‖) (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 (u σ)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    Integrable (fun σ : ℝ => u σ * poissonKernel z₀.re z₀.im σ) ∧
      Real.log ‖F z₀‖ ≤ ∫ σ : ℝ, u σ * poissonKernel z₀.re z₀.im σ := by
  let h : ℂ → ℂ := fun w => F (cayleyAt z₀ w)
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := by
    refine hF_diff.comp (differentiableOn_cayleyAt z₀) ?_
    intro w hw; exact cayleyAt_im_pos hz₀ hw
  have hh_an : AnalyticOnNhd ℂ h (ball 0 1) := hh_diff.analyticOnNhd isOpen_ball
  have hh_ne : ∀ w ∈ ball (0 : ℂ) 1, h w ≠ 0 := fun w hw => hF_ne _ (cayleyAt_im_pos hz₀ hw)
  have hh0 : h 0 ≠ 0 := hh_ne 0 (by simp)
  have hh_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ M := fun w hw => hF_bd _ (cayleyAt_im_pos hz₀ hw)
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n => by
    dsimp [r]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n => by
    dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  have hjensen_r : ∀ n : ℕ,
      Real.log ‖h 0‖ ≤ circleAverage (Real.log ‖h ·‖) 0 (r n) := fun n => by
    have hsub : closedBall (0 : ℂ) |r n| ⊆ ball 0 1 := by
      rw [abs_of_pos (hr_pos n)]
      exact closedBall_subset_ball (hr_lt n)
    have hh_sub : AnalyticOnNhd ℂ h (closedBall 0 |r n|) := hh_an.mono hsub
    have hform := hh_sub.circleAverage_log_norm hh0
    have hsum_nn : 0 ≤ ∑ᶠ u, (divisor h (closedBall 0 |r n|) u : ℝ) *
        Real.log (|r n| * ‖(0 : ℂ) - u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ (divisor h (closedBall 0 |r n|)).support
      · have hu_mem : u ∈ closedBall (0 : ℂ) |r n| :=
          (divisor h (closedBall 0 |r n|)).supportWithinDomain hu
        have hne : h u ≠ 0 := hh_ne u (hsub hu_mem)
        have hord : analyticOrderAt h u = 0 :=
          (hh_sub u hu_mem).analyticOrderAt_eq_zero.2 hne
        have hdiv0 := divisor_apply hh_sub.meromorphicOn hu_mem
        rw [Function.mem_support, hdiv0, (hh_sub u hu_mem).meromorphicOrderAt_eq, hord] at hu
        exact absurd (by simp) hu
      · have h0 : MeromorphicOn.divisor h (closedBall 0 |r n|) u = 0 := by
          by_contra hne'; exact hu hne'
        simp [h0]
    have hlog_eq : ∑ᶠ u, (MeromorphicOn.divisor h (closedBall 0 |r n|) u : ℝ) *
          Real.log (r n * ‖(0 : ℂ) - u‖⁻¹) =
        ∑ᶠ u, (MeromorphicOn.divisor h (closedBall 0 |r n|) u : ℝ) *
          Real.log (|r n| * ‖(0 : ℂ) - u‖⁻¹) := by
      rw [abs_of_pos (hr_pos n)]
    linarith [hform, hlog_eq, hsum_nn]
  let σ : ℝ → ℝ := fun θ => z₀.re + z₀.im * Real.tan ((θ - π) / 2)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n θ =>
    ENNReal.ofReal (Real.log M - Real.log ‖h (circleMap 0 (r n) θ)‖)
  have hpi := Real.pi_pos
  have hmem_r : ∀ (n : ℕ) (θ : ℝ), circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 := fun n θ => by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos (hr_pos n)]
    exact hr_lt n
  have hg_lint : ∀ n : ℕ,
      ∫⁻ θ in Ioo 0 (2 * π), g n θ ≤ ENNReal.ofReal (2 * π * (Real.log M - Real.log ‖h 0‖)) := by
    intro n
    have hsub : closedBall (0 : ℂ) |r n| ⊆ ball 0 1 := by
      rw [abs_of_pos (hr_pos n)]
      exact closedBall_subset_ball (hr_lt n)
    have hci : CircleIntegrable (Real.log ‖h ·‖) 0 (r n) :=
      ((hh_an.mono hsub).mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hint_diff : IntervalIntegrable (fun θ : ℝ => Real.log M - Real.log ‖h (circleMap 0 (r n) θ)‖)
        volume 0 (2 * π) :=
      intervalIntegrable_const.sub hci
    have hint_Ioo : IntegrableOn (fun θ : ℝ => Real.log M - Real.log ‖h (circleMap 0 (r n) θ)‖)
        (Ioo 0 (2 * π)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 hint_diff).mono_set
        Ioo_subset_Ioc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 (2 * π))]
        fun θ => Real.log M - Real.log ‖h (circleMap 0 (r n) θ)‖ := by
      refine Eventually.of_forall fun θ => ?_
      simp only [Pi.zero_apply]
      have hpos : 0 < ‖h (circleMap 0 (r n) θ)‖ := norm_pos_iff.mpr (hh_ne _ (hmem_r n θ))
      linarith [Real.log_le_log hpos (hh_bd _ (hmem_r n θ))]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn]
    apply ENNReal.ofReal_le_ofReal
    have hint_eq : ∫ θ in Ioo 0 (2 * π), (Real.log M - Real.log ‖h (circleMap 0 (r n) θ)‖) =
        2 * π * (Real.log M - circleAverage (Real.log ‖h ·‖) 0 (r n)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_sub intervalIntegrable_const hci, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero]
      have hca : circleAverage (Real.log ‖h ·‖) 0 (r n) =
          (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.log ‖h (circleMap 0 (r n) θ)‖ := by
        rw [Real.circleAverage_def, smul_eq_mul]
      rw [hca]
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hint_eq]
    gcongr
    exact hjensen_r n
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n => by
    have hh_cont : Continuous (fun θ : ℝ => h (circleMap 0 (r n) θ)) := by
      refine continuous_iff_continuousAt.mpr fun θ => ?_
      exact (hh_an _ (hmem_r n θ)).continuousAt.comp (continuous_circleMap 0 (r n)).continuousAt
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.sub (Real.measurable_log.comp hh_cont.norm.measurable))
  have hfatou : ∫⁻ θ in Ioo 0 (2 * π), Filter.liminf (fun n => g n θ) atTop ≤
      ENNReal.ofReal (2 * π * (Real.log M - Real.log ‖h 0‖)) := by
    refine (lintegral_liminf_le hg_meas).trans ?_
    exact Filter.liminf_le_of_frequently_le (Eventually.of_forall hg_lint).frequently
  have hlim_ae : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo 0 (2 * π))),
      Tendsto (fun n : ℕ => Real.log ‖h (circleMap 0 (r n) θ)‖) atTop (𝓝 (u (σ θ))) := by
    have hpull := ae_pullback_theta' hz₀ hF_bdy
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hpull] with θ hθ htend
    set β : ℝ := (θ - π) / 2
    have hβ : β ∈ Ioo (-(π / 2)) (π / 2) := ⟨by dsimp [β]; linarith [hθ.1], by dsimp [β]; linarith [hθ.2]⟩
    have hθ_eq : θ = 2 * β + π := by dsimp [β]; ring
    obtain ⟨hd_ne, hcay⟩ := cayleyAt_circle_beta z₀ hβ
    rw [← hθ_eq] at hcay hd_ne
    have h_cay_cont : ContinuousAt (cayleyAt z₀) (circleMap 0 1 θ) := by
      unfold cayleyAt
      refine ContinuousAt.add continuousAt_const (ContinuousAt.mul continuousAt_const ?_)
      exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) hd_ne
    have h_cay_tend : Tendsto (cayleyAt z₀) (𝓝[ball 0 1] (circleMap 0 1 θ))
        (𝓝[{z : ℂ | 0 < z.im}] (σ θ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [← hcay]; exact h_cay_cont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact cayleyAt_im_pos hz₀ hw
    have h_seq : Tendsto (fun n : ℕ => circleMap 0 (r n) θ) atTop (𝓝[ball 0 1] (circleMap 0 1 θ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun ρ : ℝ => circleMap 0 ρ θ) := by
          simp only [circleMap]; fun_prop
        simpa [Function.comp_def] using (hc.tendsto 1).comp hr_tendsto
      · exact Eventually.of_forall fun n => hmem_r n θ
    exact (htend.comp h_cay_tend).comp h_seq
  have hlim_eq : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo 0 (2 * π))),
      Filter.liminf (fun n => g n θ) atTop = ENNReal.ofReal (Real.log M - u (σ θ)) := by
    filter_upwards [hlim_ae] with θ htend
    have htend_g : Tendsto (fun n : ℕ => g n θ) atTop (𝓝 (ENNReal.ofReal (Real.log M - u (σ θ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub htend)
    exact htend_g.liminf_eq
  have hdiff_nn : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo 0 (2 * π))),
      0 ≤ Real.log M - u (σ θ) := by
    filter_upwards [hlim_ae] with θ htend
    have hle : u (σ θ) ≤ Real.log M := by
      refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
      have hpos : 0 < ‖h (circleMap 0 (r n) θ)‖ := norm_pos_iff.mpr (hh_ne _ (hmem_r n θ))
      exact Real.log_le_log hpos (hh_bd _ (hmem_r n θ))
    linarith
  have hu_meas : AEStronglyMeasurable (fun θ => u (σ θ)) (volume.restrict (Ioo 0 (2 * π))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hlim_ae
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    have hc : ContinuousAt (fun t => h (circleMap 0 (r n) t)) θ :=
      (hh_an _ (hmem_r n θ)).continuousAt.comp (continuous_circleMap 0 (r n)).continuousAt
    exact (hc.norm).log (norm_ne_zero_iff.mpr (hh_ne _ (hmem_r n θ)))
  have hdiff_meas : AEStronglyMeasurable (fun θ => Real.log M - u (σ θ))
      (volume.restrict (Ioo 0 (2 * π))) :=
    aestronglyMeasurable_const.sub hu_meas
  have hdiff_lint : ∫⁻ θ in Ioo 0 (2 * π), ENNReal.ofReal (Real.log M - u (σ θ)) ≤
      ENNReal.ofReal (2 * π * (Real.log M - Real.log ‖h 0‖)) := by
    rw [← lintegral_congr_ae hlim_eq]
    exact hfatou
  have hdiff_int : IntegrableOn (fun θ => Real.log M - u (σ θ)) (Ioo 0 (2 * π)) := by
    refine ⟨hdiff_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun θ => ‖Real.log M - u (σ θ)‖ₑ) =ᵐ[volume.restrict (Ioo 0 (2 * π))]
        fun θ => ENNReal.ofReal (Real.log M - u (σ θ)) := by
      filter_upwards [hdiff_nn] with θ hnn
      rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    rw [lintegral_congr_ae hcongr]
    exact hdiff_lint.trans_lt ENNReal.ofReal_lt_top
  have hdiff_le : ∫ θ in Ioo 0 (2 * π), (Real.log M - u (σ θ)) ≤
      2 * π * (Real.log M - Real.log ‖h 0‖) := by
    have h1 : ENNReal.ofReal (∫ θ in Ioo 0 (2 * π), (Real.log M - u (σ θ))) ≤
        ENNReal.ofReal (2 * π * (Real.log M - Real.log ‖h 0‖)) := by
      rwa [ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nn]
    have hM_ge : 0 ≤ 2 * π * (Real.log M - Real.log ‖h 0‖) := by
      have h0_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr hh0
      have h0_le : ‖h 0‖ ≤ M := hh_bd 0 (by simp)
      have := Real.log_le_log h0_pos h0_le
      nlinarith
    exact (ENNReal.ofReal_le_ofReal_iff hM_ge).mp h1
  have hconst_int : IntegrableOn (fun _ : ℝ => Real.log M) (Ioo 0 (2 * π)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hu_int_Ioo : IntegrableOn (fun θ => u (σ θ)) (Ioo 0 (2 * π)) := by
    have heq : (fun θ => u (σ θ)) = fun θ => Real.log M - (Real.log M - u (σ θ)) := by
      ext θ; ring
    rw [heq]
    exact hconst_int.sub hdiff_int
  have hu_ge_Ioo : Real.log ‖F z₀‖ ≤ (2 * π)⁻¹ * ∫ θ in Ioo 0 (2 * π), u (σ θ) := by
    have hsub_int : ∫ θ in Ioo 0 (2 * π), (Real.log M - u (σ θ)) =
        2 * π * Real.log M - ∫ θ in Ioo 0 (2 * π), u (σ θ) := by
      rw [integral_sub hconst_int hu_int_Ioo, setIntegral_const,
        Real.volume_real_Ioo_of_le (by positivity), sub_zero, smul_eq_mul]
    rw [hsub_int] at hdiff_le
    have hle' : 2 * π * Real.log ‖F z₀‖ ≤ ∫ θ in Ioo 0 (2 * π), u (σ θ) := by
      have : h 0 = F z₀ := by simp [h, cayleyAt_zero]
      rw [this] at hdiff_le
      linarith
    calc Real.log ‖F z₀‖ = (2 * π)⁻¹ * (2 * π * Real.log ‖F z₀‖) := by
          field_simp [hpi.ne']
      _ ≤ (2 * π)⁻¹ * ∫ θ in Ioo 0 (2 * π), u (σ θ) := by gcongr
  refine ⟨(beta_param_integrable_iff' hz₀ u).mpr hu_int_Ioo, ?_⟩
  rw [beta_param_integral_eq' hz₀ u]
  exact hu_ge_Ioo

/-- Real-part Poisson inequality on `{0 < Im z}` for a holomorphic function `G` whose real part is
bounded above and has boundary limits `u` a.e. on `ℝ`. -/
theorem halfPlane_re_poissonJensen {G : ℂ → ℂ} {u : ℝ → ℝ} {M : ℝ}
    (hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hG_bd : ∀ z : ℂ, 0 < z.im → (G z).re ≤ M)
    (hG_bdy : ∀ᵐ σ : ℝ ∂volume,
      Tendsto (fun z : ℂ => (G z).re) (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 (u σ)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    Integrable (fun σ : ℝ => u σ * poissonKernel z₀.re z₀.im σ) ∧
      (G z₀).re ≤ ∫ σ : ℝ, u σ * poissonKernel z₀.re z₀.im σ := by
  have hF := halfPlane_norm_poissonJensen (F := fun z => Complex.exp (G z)) (u := u)
    (M := Real.exp M) (Real.exp_pos M)
    (fun z hz => (hG_diff z hz).cexp)
    (fun z _ => Complex.exp_ne_zero _)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (hG_bd z hz))
    (by
      filter_upwards [hG_bdy] with σ hσ
      refine hσ.congr fun z => ?_
      rw [Complex.norm_exp, Real.log_exp])
    hz₀
  simpa [Complex.norm_exp, Real.log_exp] using hF

/-! ### Section 2: Damped half-strip real-part Poisson inequality -/

lemma zetaZero_psiZero {w : ℂ} (hw : 0 < w.im) : zetaZero (psiZero w) = -Complex.I * w := by
  have h2pi : Complex.exp (2 * (π : ℂ) * psiZero w) = (1 + w) / (1 - w) := by
    unfold psiZero
    have h2pi_ne : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    rw [mul_div_cancel₀ _ h2pi_ne, Complex.exp_log]
    exact div_ne_zero (by intro h; have := congrArg Complex.im h; simp at this; linarith)
      (one_sub_ne_zero_of_im_pos hw)
  have hsh_div : Complex.sinh (π * psiZero w) / Complex.cosh (π * psiZero w) = w := by
    have hnum : Complex.sinh (π * psiZero w) =
        (Complex.exp (2 * π * psiZero w) - 1) / (2 * Complex.exp (π * psiZero w)) := by
      rw [Complex.sinh]
      have he : Complex.exp (2 * π * psiZero w) = Complex.exp (π * psiZero w) * Complex.exp (π * psiZero w) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he2 : Complex.exp (-(π * psiZero w)) = (Complex.exp (π * psiZero w))⁻¹ := Complex.exp_neg _
      rw [he, he2]; field_simp [Complex.exp_ne_zero _]
    have hden : Complex.cosh (π * psiZero w) =
        (Complex.exp (2 * π * psiZero w) + 1) / (2 * Complex.exp (π * psiZero w)) := by
      rw [Complex.cosh]
      have he : Complex.exp (2 * π * psiZero w) = Complex.exp (π * psiZero w) * Complex.exp (π * psiZero w) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he2 : Complex.exp (-(π * psiZero w)) = (Complex.exp (π * psiZero w))⁻¹ := Complex.exp_neg _
      rw [he, he2]; field_simp [Complex.exp_ne_zero _]
    rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)),
      h2pi]
    have h1mw : 1 - w ≠ 0 := one_sub_ne_zero_of_im_pos hw
    field_simp [h1mw]
    ring
  unfold zetaZero; rw [hsh_div]

/-- Damped real-part Poisson inequality on `spinZUpperHalfStrip = {0 < Im b < 1/2}`:
if `G` is holomorphic on `spinZUpperHalfStrip` with linear upper growth `(G b).re ≤ K (1 + |b.re|)`
and boundary limits `u_real` on `y = 0` (away from a finite set `S_real`) and `u_edge` on `y = 1/2`
(away from a finite set `S_edge`), then `(G b).re` is bounded by the half-strip Poisson integral
of its boundary data. -/
theorem halfStrip_re_le_poisson {K : ℝ} (hK : 0 ≤ K)
    {G : ℂ → ℂ} {u_real u_edge : ℝ → ℝ} {S_real S_edge : Set ℝ}
    (hSr_fin : S_real.Finite) (hSe_fin : S_edge.Finite)
    (hG_diff : DifferentiableOn ℂ G spinZUpperHalfStrip)
    (hG_growth : ∀ b ∈ spinZUpperHalfStrip, (G b).re ≤ K * (1 + |b.re|))
    (hG_real : ∀ t : ℝ, t ∉ S_real →
      Tendsto (fun b : ℂ => (G b).re) (𝓝[spinZUpperHalfStrip] (t : ℂ)) (𝓝 (u_real t)))
    (hG_edge : ∀ u : ℝ, u ∉ S_edge →
      Tendsto (fun b : ℂ => (G b).re)
        (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (u_edge u)))
    {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) :
    let z₀ := Complex.I * zetaZero b
    let u_bdy : ℝ → ℝ := fun σ =>
      if |σ| < 1 then u_real (Real.log ((1 + σ) / (1 - σ)) / (2 * π))
      else if 1 < |σ| then u_edge (Real.log ((σ + 1) / (σ - 1)) / (2 * π))
      else 0
    Integrable (fun σ : ℝ => u_bdy σ * poissonKernel z₀.re z₀.im σ) ∧
      (G b).re ≤ ∫ σ : ℝ, u_bdy σ * poissonKernel z₀.re z₀.im σ := by
  intro z₀ u_bdy
  have hζ_re : 0 < (zetaZero b).re := zetaZero_re_pos hb
  have hz₀_im : 0 < z₀.im := by simpa [z₀] using hζ_re
  set M : ℕ := Nat.ceil (K / (2 * π))
  have hKM : K ≤ 2 * π * (M : ℝ) := by
    have h1 : K / (2 * π) ≤ (M : ℝ) := Nat.le_ceil _
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * π)).mp h1
    linarith
  set Cdamp : ℝ := max (Real.exp (2 * K)) ((16 : ℝ) ^ M * Real.exp K)
  have hCdamp_pos : 0 < Cdamp := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  let F : ℂ → ℂ := fun w => outerB0 (-Complex.I * w) ^ M * Complex.exp (G (psiZero w))
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} := by
    have hB0_d : DifferentiableOn ℂ (fun w : ℂ => outerB0 (-Complex.I * w)) {w : ℂ | 0 < w.im} := by
      intro w hw
      have hre : 0 < (-Complex.I * w).re := by simpa using hw
      have hden : (-Complex.I * w + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hre.le)
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (-Complex.I * z) ^ 2 + 1) w := by fun_prop
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (-Complex.I * z + 1) ^ 2) w := by fun_prop
      exact (h1.div h2 hden).differentiableWithinAt
    have hG_comp : DifferentiableOn ℂ (fun w => Complex.exp (G (psiZero w))) {w : ℂ | 0 < w.im} := by
      intro w hw
      exact ((hG_diff.comp psiZero_differentiableOn fun z hz => psiZero_mem_spinZUpperHalfStrip hz) w hw).cexp
    exact (hB0_d.pow M).mul hG_comp
  have hF_ne : ∀ w : ℂ, 0 < w.im → F w ≠ 0 := fun w hw => by
    have hre : 0 < (-Complex.I * w).re := by simpa using hw
    exact mul_ne_zero (pow_ne_zero M (outerB0_ne_zero_of_re_pos hre)) (Complex.exp_ne_zero _)
  have hF_bd : ∀ w : ℂ, 0 < w.im → ‖F w‖ ≤ Cdamp := by
    intro w hw
    have hbw : psiZero w ∈ spinZUpperHalfStrip := psiZero_mem_spinZUpperHalfStrip hw
    have hζ_eq : zetaZero (psiZero w) = -Complex.I * w := zetaZero_psiZero hw
    dsimp [F]
    rw [norm_mul, norm_pow, Complex.norm_exp, ← hζ_eq]
    by_cases hre1 : |(psiZero w).re| ≤ 1
    · have hB1 : ‖outerB0 (zetaZero (psiZero w))‖ ^ M ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_outerB0_le_one (zetaZero_re_pos hbw).le)
      have hh1 : Real.exp (G (psiZero w)).re ≤ Real.exp (2 * K) :=
        Real.exp_le_exp.mpr ((hG_growth _ hbw).trans (by nlinarith))
      exact (mul_le_mul hB1 hh1 (Real.exp_pos _).le zero_le_one).trans
        (by rw [one_mul]; exact le_max_left _ _)
    · push Not at hre1
      have hB := norm_outerB0_zetaZero_le hbw hre1.le
      have hBM : ‖outerB0 (zetaZero (psiZero w))‖ ^ M ≤
          (16 : ℝ) ^ M * Real.exp (-(2 * π * (M : ℝ) * |(psiZero w).re|)) := by
        calc ‖outerB0 (zetaZero (psiZero w))‖ ^ M
            ≤ (16 * Real.exp (-2 * π * |(psiZero w).re|)) ^ M := pow_le_pow_left₀ (norm_nonneg _) hB M
          _ = (16 : ℝ) ^ M * Real.exp (-2 * π * |(psiZero w).re|) ^ M := mul_pow _ _ M
          _ = (16 : ℝ) ^ M * Real.exp (-(2 * π * (M : ℝ) * |(psiZero w).re|)) := by
              rw [← Real.exp_nat_mul]; congr 2; ring
      have hh := Real.exp_le_exp.mpr (hG_growth _ hbw)
      have hprod : ‖outerB0 (zetaZero (psiZero w))‖ ^ M * Real.exp (G (psiZero w)).re ≤
          (16 : ℝ) ^ M * Real.exp K := by
        calc ‖outerB0 (zetaZero (psiZero w))‖ ^ M * Real.exp (G (psiZero w)).re
            ≤ ((16 : ℝ) ^ M * Real.exp (-(2 * π * (M : ℝ) * |(psiZero w).re|))) *
                Real.exp (K * (1 + |(psiZero w).re|)) :=
              mul_le_mul hBM hh (Real.exp_pos _).le (by positivity)
          _ = (16 : ℝ) ^ M * Real.exp (K - (2 * π * (M : ℝ) - K) * |(psiZero w).re|) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (16 : ℝ) ^ M * Real.exp K := by
              gcongr
              nlinarith [abs_nonneg (psiZero w).re]
      exact hprod.trans (le_max_right _ _)
  let S_bad : Set ℝ :=
    ({-1, 1} : Set ℝ) ∪
    (fun t : ℝ => Real.tanh (π * t)) '' S_real ∪
    (fun u : ℝ => (Real.tanh (π * u))⁻¹) '' S_edge
  have hSbad_fin : S_bad.Finite :=
    ((Set.toFinite _).union (hSr_fin.image _)).union (hSe_fin.image _)
  have hSbad_ae : ∀ᵐ σ : ℝ ∂volume, σ ∉ S_bad :=
    measure_eq_zero_iff_ae_notMem.mp (hSbad_fin.measure_zero volume)
  let v_bdy : ℝ → ℝ := fun σ => (M : ℝ) * Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ + u_bdy σ
  have hF_bdy : ∀ᵐ σ : ℝ ∂volume,
      Tendsto (fun w : ℂ => Real.log ‖F w‖) (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (v_bdy σ)) := by
    filter_upwards [hSbad_ae] with σ hσ
    have hσ_ne1 : σ ≠ 1 := fun h => hσ (Or.inl (Or.inl (by simp [h])))
    have hσ_nem1 : σ ≠ -1 := fun h => hσ (Or.inl (Or.inl (by simp [h])))
    have hB0_ne : outerB0 (-Complex.I * (σ : ℂ)) ≠ 0 := by
      unfold outerB0
      have hnum : (-Complex.I * (σ : ℂ)) ^ 2 + 1 = ((1 - σ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      have hden : (-Complex.I * (σ : ℂ) + 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg (by simp))
      refine div_ne_zero ?_ hden
      rw [hnum]
      have hne : (1 : ℝ) - σ ^ 2 ≠ 0 := by
        intro h; have : (1 - σ) * (1 + σ) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hσ_ne1 (by linarith)
        · exact hσ_nem1 (by linarith)
      exact_mod_cast hne
    have hB0_cont : ContinuousAt (fun w : ℂ => outerB0 (-Complex.I * w)) (σ : ℂ) := by
      unfold outerB0
      have hden : (-Complex.I * (σ : ℂ) + 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg (by simp))
      have h1 : ContinuousAt (fun w : ℂ => (-Complex.I * w) ^ 2 + 1) (σ : ℂ) := by fun_prop
      have h2 : ContinuousAt (fun w : ℂ => (-Complex.I * w + 1) ^ 2) (σ : ℂ) := by fun_prop
      exact h1.div h2 hden
    have hB0_tend : Tendsto (fun w : ℂ => (M : ℝ) * Real.log ‖outerB0 (-Complex.I * w)‖)
        (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 ((M : ℝ) * Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖)) :=
      ((hB0_cont.norm.log (norm_ne_zero_iff.mpr hB0_ne)).const_mul (M : ℝ)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hG_tend : Tendsto (fun w : ℂ => (G (psiZero w)).re)
        (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (u_bdy σ)) := by
      rcases lt_or_gt_of_ne (show |σ| ≠ 1 by
        intro h; rcases eq_or_eq_neg_of_abs_eq h with h1 | h2
        · exact hσ_ne1 h1
        · exact hσ_nem1 h2) with hlt | hgt
      · have hσ_Ioo := abs_lt.mp hlt
        set t : ℝ := Real.log ((1 + σ) / (1 - σ)) / (2 * π) with ht_def
        have ht_tanh : Real.tanh (π * t) = σ := by
          have h1m : 0 < 1 - σ := by linarith [hσ_Ioo.2]
          have h1p : 0 < 1 + σ := by linarith [hσ_Ioo.1]
          rw [ht_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          have harg : π * (Real.log ((1 + σ) / (1 - σ)) / (2 * π)) = Real.log ((1 + σ) / (1 - σ)) / 2 := by
            field_simp [Real.pi_pos.ne']
          rw [harg, Real.exp_neg]
          have hsq : Real.exp (Real.log ((1 + σ) / (1 - σ)) / 2) ^ 2 = (1 + σ) / (1 - σ) := by
            rw [← Real.exp_nat_mul]
            have : ((2 : ℕ) : ℝ) * (Real.log ((1 + σ) / (1 - σ)) / 2) = Real.log ((1 + σ) / (1 - σ)) := by
              push_cast; ring
            rw [this, Real.exp_log (div_pos h1p h1m)]
          set e := Real.exp (Real.log ((1 + σ) / (1 - σ)) / 2)
          have he : e ≠ 0 := (Real.exp_pos _).ne'
          have h1 : (e - e⁻¹) / 2 / ((e + e⁻¹) / 2) = (e ^ 2 - 1) / (e ^ 2 + 1) := by
            field_simp [he]
          rw [h1, hsq]
          field_simp [h1m.ne']
          ring
        have ht_not : t ∉ S_real := fun ht =>
          hσ (Or.inl (Or.inr ⟨t, ht, ht_tanh⟩))
        have hmaps : Tendsto psiZero (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
            (𝓝[spinZUpperHalfStrip] (t : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (psiZero_slit_tendsto hσ_Ioo.1 hσ_Ioo.2) ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact psiZero_mem_spinZUpperHalfStrip hw
        have hu_eq : u_bdy σ = u_real t := by simp only [u_bdy, hlt, ↓reduceIte, ht_def]
        rw [hu_eq]
        exact (hG_real t ht_not).comp hmaps
      · set u : ℝ := Real.log ((σ + 1) / (σ - 1)) / (2 * π) with hu_def
        have hu_tanh : (Real.tanh (π * u))⁻¹ = σ := by
          have hpos : 0 < (σ + 1) / (σ - 1) := by
            rcases le_or_gt 0 σ with h0 | h0
            · rw [abs_of_nonneg h0] at hgt; exact div_pos (by linarith) (by linarith)
            · rw [abs_of_neg h0] at hgt; exact div_pos_of_neg_of_neg (by linarith) (by linarith)
          have hσ1 : σ - 1 ≠ 0 := by
            intro h; exact hσ_ne1 (by linarith)
          rw [hu_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          have harg : π * (Real.log ((σ + 1) / (σ - 1)) / (2 * π)) = Real.log ((σ + 1) / (σ - 1)) / 2 := by
            field_simp [Real.pi_pos.ne']
          rw [harg, Real.exp_neg]
          have hsq : Real.exp (Real.log ((σ + 1) / (σ - 1)) / 2) ^ 2 = (σ + 1) / (σ - 1) := by
            rw [← Real.exp_nat_mul]
            have : ((2 : ℕ) : ℝ) * (Real.log ((σ + 1) / (σ - 1)) / 2) = Real.log ((σ + 1) / (σ - 1)) := by
              push_cast; ring
            rw [this, Real.exp_log hpos]
          set e := Real.exp (Real.log ((σ + 1) / (σ - 1)) / 2)
          have he : e ≠ 0 := (Real.exp_pos _).ne'
          have h1 : ((e - e⁻¹) / 2 / ((e + e⁻¹) / 2))⁻¹ = (e ^ 2 + 1) / (e ^ 2 - 1) := by
            field_simp [he]
          rw [h1, hsq]
          field_simp [hσ1]
          ring
        have hu_not : u ∉ S_edge := fun hu =>
          hσ (Or.inr ⟨u, hu, hu_tanh⟩)
        have hmaps : Tendsto psiZero (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
            (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (psiZero_edge_tendsto hgt) ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact psiZero_mem_spinZUpperHalfStrip hw
        have hlt_not : ¬ |σ| < 1 := not_lt.mpr hgt.le
        have hu_eq : u_bdy σ = u_edge u := by simp only [u_bdy, hlt_not, hgt, ↓reduceIte, hu_def]
        rw [hu_eq]
        exact (hG_edge u hu_not).comp hmaps
    have hsum := hB0_tend.add hG_tend
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hre : 0 < (-Complex.I * w).re := by simpa using hw
    have hB0_pos : 0 < ‖outerB0 (-Complex.I * w)‖ := norm_pos_iff.mpr (outerB0_ne_zero_of_re_pos hre)
    dsimp [F]
    rw [norm_mul, norm_pow, Complex.norm_exp,
      Real.log_mul (pow_ne_zero M hB0_pos.ne') (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
  obtain ⟨hInt_v, hLe_v⟩ :=
    halfPlane_norm_poissonJensen hCdamp_pos hF_diff hF_ne hF_bd hF_bdy hz₀_im
  obtain ⟨hInt_B0, hEq_B0⟩ := uhp_log_outerB0_poisson hz₀_im
  have hInt_MB0 : Integrable (fun σ : ℝ =>
      (M : ℝ) * Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ * poissonKernel z₀.re z₀.im σ) := by
    have h1 := hInt_B0.const_mul (M : ℝ)
    refine h1.congr (Eventually.of_forall fun σ => ?_)
    ring
  have hInt_u : Integrable (fun σ : ℝ => u_bdy σ * poissonKernel z₀.re z₀.im σ) := by
    have hsub := hInt_v.sub hInt_MB0
    refine hsub.congr (Eventually.of_forall fun σ => ?_)
    dsimp [v_bdy]
    ring
  have hLHS : Real.log ‖F z₀‖ =
      (M : ℝ) * Real.log ‖outerB0 (zetaZero b)‖ + (G b).re := by
    have hIz₀ : -Complex.I * z₀ = zetaZero b := by
      dsimp [z₀]; rw [← mul_assoc]; simp
    have hpsi : psiZero z₀ = b := psiZero_I_mul_zetaZero hb
    dsimp [F]
    rw [hIz₀, hpsi, norm_mul, norm_pow, Complex.norm_exp,
      Real.log_mul (pow_ne_zero M (norm_pos_iff.mpr (outerB0_ne_zero_of_re_pos hζ_re)).ne')
        (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
  have hRHS : ∫ σ : ℝ, v_bdy σ * poissonKernel z₀.re z₀.im σ =
      (M : ℝ) * Real.log ‖outerB0 (zetaZero b)‖ +
        ∫ σ : ℝ, u_bdy σ * poissonKernel z₀.re z₀.im σ := by
    have hsplit : (fun σ : ℝ => v_bdy σ * poissonKernel z₀.re z₀.im σ) =
        fun σ : ℝ => (M : ℝ) * Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ * poissonKernel z₀.re z₀.im σ +
          u_bdy σ * poissonKernel z₀.re z₀.im σ := by
      ext σ; dsimp [v_bdy]; ring
    rw [hsplit, integral_add hInt_MB0 hInt_u]
    congr 1
    have hmul : (fun σ : ℝ => (M : ℝ) * Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ *
        poissonKernel z₀.re z₀.im σ) =
        fun σ : ℝ => (M : ℝ) * (Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ *
          poissonKernel z₀.re z₀.im σ) := by
      ext σ; ring
    rw [hmul, integral_const_mul, ← hEq_B0]
    have hIz₀ : -Complex.I * z₀ = zetaZero b := by
      dsimp [z₀]; rw [← mul_assoc]; simp
    rw [hIz₀]
  rw [hLHS, hRHS] at hLe_v
  exact ⟨hInt_u, by linarith⟩

/-- A holomorphic function on an open set `U` with zero real part has zero complex derivative
everywhere on `U`. -/
lemma deriv_eq_zero_of_re_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hre : ∀ z ∈ U, (f z).re = 0) {z : ℂ} (hz : z ∈ U) :
    deriv f z = 0 := by
  have hd : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (f (z + (t : ℂ))).re) (deriv f z).re 0 := by
    have hc : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (deriv f z) 0 := by
      have harg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
      have hfd : HasFDerivAt f
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) (z + ((0 : ℝ) : ℂ)) := by
        simpa using hd.hasFDerivAt.restrictScalars ℝ
      have hcomp := hfd.comp_hasDerivAt 0 harg
      exact hcomp.congr_deriv (by simp)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have h1_zero : HasDerivAt (fun t : ℝ => (f (z + (t : ℂ))).re) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hz)] with t ht
    exact hre _ ht
  have hre0 : (deriv f z).re = 0 := h1.unique h1_zero
  have h2 : HasDerivAt (fun t : ℝ => (f (z + Complex.I * (t : ℂ))).re) (-(deriv f z).im) 0 := by
    have hc : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (deriv f z * Complex.I) 0 := by
      have harg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
        have hmul : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
        exact hmul.const_add z
      have hfd : HasFDerivAt f
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)
          (z + Complex.I * ((0 : ℝ) : ℂ)) := by
        simpa using hd.hasFDerivAt.restrictScalars ℝ
      have hcomp := hfd.comp_hasDerivAt 0 harg
      exact hcomp.congr_deriv (by simp [mul_comm])
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc).congr_deriv (by simp [Complex.mul_re])
  have h2_zero : HasDerivAt (fun t : ℝ => (f (z + Complex.I * (t : ℂ))).re) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hz)] with t ht
    exact hre _ ht
  have him0 : (deriv f z).im = 0 := by linarith [h2.unique h2_zero]
  exact Complex.ext hre0 him0

/-! ### Section 3: Strip deficit `D(b)` and its Poisson representation -/

/-- Holomorphic strip deficit on `spinZUpperHalfStrip`:
`D(b) = uOrigB bt Δ b + (2π/3) b + (2π/3) i b²`, whose real part is
`uOrig bt Δ b + (2π/3) Re(b) (1 - 2 Im(b))`. -/
noncomputable def stripDeficitHolo (bt Δ : ℝ) (b : ℂ) : ℂ :=
  uOrigB bt Δ b + ((2 * π / 3 : ℝ) : ℂ) * b + ((2 * π / 3 : ℝ) : ℂ) * Complex.I * b ^ 2

/-- Boundary value of `Re (stripDeficitHolo bt Δ b)` on the real axis `y = 0`. -/
noncomputable def stripDeficitBdy (bt Δ t : ℝ) : ℝ :=
  (if |t| < bt then uOrig bt Δ (t : ℂ) else -spinL Δ t) + (2 * π / 3) * t

/-- Holomorphic Poisson integral of `stripDeficitBdy` on `spinZUpperHalfStrip` (vanishing on
the top edge `y = 1/2`). -/
noncomputable def stripPoissonHolo (bt Δ : ℝ) (b : ℂ) : ℂ :=
  (1 / (π : ℂ)) * ∫ σ in Ioo (-1 : ℝ) 1,
    ((stripDeficitBdy bt Δ (Real.log ((1 + σ) / (1 - σ)) / (2 * π)) : ℝ) : ℂ) /
      (zetaZero b + Complex.I * (σ : ℂ))

lemma spinZUpperHalfStrip_isOpen : IsOpen spinZUpperHalfStrip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private lemma isOpen_slitStrip' {bt : ℝ} : IsOpen (slitStrip bt) := by
  have hstrip : IsOpen {b : ℂ | |b.im| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hslit : IsClosed {b : ℂ | b.im = 0 ∧ bt ≤ |b.re|} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
  exact hstrip.inter hslit.isOpen_compl

private lemma integrableOn_comp_add_right' {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hf : IntegrableOn f s) :
    IntegrableOn (fun t : ℝ => f (t + a)) ((fun t : ℝ => t + a) ⁻¹' s) := by
  have hms : MeasurableSet ((fun t : ℝ => t + a) ⁻¹' s) :=
    (measurable_id.add measurable_const) hs
  rw [← integrable_indicator_iff hms]
  have h1 : Integrable (s.indicator f) := (integrable_indicator_iff hs).mpr hf
  refine (h1.comp_add_right a).congr (Eventually.of_forall fun t => ?_)
  by_cases ht : t + a ∈ s
  · have hmem : t ∈ (fun x : ℝ => x + a) ⁻¹' s := ht
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
  · have hmem : t ∉ (fun x : ℝ => x + a) ⁻¹' s := ht
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hmem]

private lemma integrableOn_comp_sub_left' {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hf : IntegrableOn f s) :
    IntegrableOn (fun t : ℝ => f (a - t)) ((fun t : ℝ => a - t) ⁻¹' s) := by
  have hms : MeasurableSet ((fun t : ℝ => a - t) ⁻¹' s) :=
    (measurable_const.sub measurable_id) hs
  rw [← integrable_indicator_iff hms]
  have h1 : Integrable (s.indicator f) := (integrable_indicator_iff hs).mpr hf
  refine (h1.comp_sub_left a).congr (Eventually.of_forall fun t => ?_)
  by_cases ht : a - t ∈ s
  · have hmem : t ∈ (fun x : ℝ => a - x) ⁻¹' s := ht
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
  · have hmem : t ∉ (fun x : ℝ => a - x) ⁻¹' s := ht
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hmem]

private lemma integrableOn_comp_sub_right' {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hf : IntegrableOn f s) :
    IntegrableOn (fun t : ℝ => f (t - a)) ((fun t : ℝ => t - a) ⁻¹' s) := by
  have hms : MeasurableSet ((fun t : ℝ => t - a) ⁻¹' s) :=
    (measurable_id.sub measurable_const) hs
  rw [← integrable_indicator_iff hms]
  have h1 : Integrable (s.indicator f) := (integrable_indicator_iff hs).mpr hf
  refine (h1.comp_sub_right a).congr (Eventually.of_forall fun t => ?_)
  by_cases ht : t - a ∈ s
  · have hmem : t ∈ (fun x : ℝ => x - a) ⁻¹' s := ht
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
  · have hmem : t ∉ (fun x : ℝ => x - a) ⁻¹' s := ht
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hmem]

private lemma integral_comp_sub_left_Iic' (f : ℝ → ℝ) (a : ℝ) :
    ∫ t in Iic a, f (a - t) = ∫ u in Ici (0 : ℝ), f u := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
  have h := MeasureTheory.integral_sub_left_eq_self (fun u => (Ici (0 : ℝ)).indicator f u) volume a
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ≤ a
  · have hu : a - t ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
    simp [Set.indicator_of_mem (show t ∈ Iic a from ht), Set.indicator_of_mem hu]
  · have hu : a - t ∉ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
    simp [Set.indicator_of_notMem (show t ∉ Iic a from ht), Set.indicator_of_notMem hu]

lemma spinZUpperHalfStrip_subset_slitStrip {bt : ℝ} :
    spinZUpperHalfStrip ⊆ slitStrip bt := by
  intro b hb
  refine ⟨by rw [abs_of_pos hb.1]; exact hb.2, ?_⟩
  intro h; linarith [h.1, hb.1]

lemma uOrigB_conj {bt Δ : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt) :
    uOrigB bt Δ (starRingEnd ℂ b) = starRingEnd ℂ (uOrigB bt Δ b) := by
  unfold uOrigB
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), uOrigHolo_conj]

lemma stripDeficitHolo_re (bt Δ : ℝ) (b : ℂ) :
    (stripDeficitHolo bt Δ b).re =
      uOrig bt Δ b + (2 * π / 3) * b.re * (1 - 2 * b.im) := by
  unfold stripDeficitHolo uOrig
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, sq, Complex.mul_im]
  ring

lemma stripDeficitHolo_differentiableOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    DifferentiableOn ℂ (stripDeficitHolo bt Δ) spinZUpperHalfStrip := by
  unfold stripDeficitHolo
  have hu := (uOrigB_differentiableOn hbt hΔ).mono spinZUpperHalfStrip_subset_slitStrip
  have hlin : DifferentiableOn ℂ (fun b : ℂ => ((2 * π / 3 : ℝ) : ℂ) * b) spinZUpperHalfStrip :=
    (differentiable_id.const_mul _).differentiableOn
  have hquad : DifferentiableOn ℂ (fun b : ℂ => ((2 * π / 3 : ℝ) : ℂ) * Complex.I * b ^ 2)
      spinZUpperHalfStrip :=
    ((differentiable_id.pow 2).const_mul _).differentiableOn
  exact (hu.add hlin).add hquad

lemma stripDeficitBdy_of_ge {bt Δ t : ℝ} (hbt : 0 < bt) (ht : bt ≤ t) :
    stripDeficitBdy bt Δ t = π / 3 * (t - Real.sqrt (t ^ 2 + Δ)) := by
  unfold stripDeficitBdy
  have hnot : ¬ |t| < bt := by rw [abs_of_nonneg (hbt.le.trans ht)]; linarith
  simp only [hnot, ↓reduceIte]
  rw [spinL_of_nonneg (hbt.le.trans ht)]
  ring

lemma hasDerivAt_stripDeficitBdy_of_gt {bt Δ t : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (ht : bt < t) :
    HasDerivAt (stripDeficitBdy bt Δ) (π / 3 * (1 - t / Real.sqrt (t ^ 2 + Δ))) t := by
  have ht_pos : 0 < t := hbt.trans ht
  have hpos : 0 < t ^ 2 + Δ := by positivity
  have hd : HasDerivAt (fun x : ℝ => π / 3 * (x - Real.sqrt (x ^ 2 + Δ)))
      (π / 3 * (1 - t / Real.sqrt (t ^ 2 + Δ))) t := by
    have h1 := ((hasDerivAt_pow 2 t).add_const Δ).sqrt hpos.ne'
    have h2 := ((hasDerivAt_id t).sub h1).const_mul (π / 3)
    refine h2.congr_deriv ?_
    have hsr : Real.sqrt (t ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hsr]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact stripDeficitBdy_of_ge hbt (le_of_lt hx)

lemma continuousOn_uOrig_real {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ContinuousOn (fun t : ℝ => uOrig bt Δ (t : ℂ)) (Ioo (-bt) bt) := by
  intro t ht
  have hmem : (t : ℂ) ∈ slitStrip bt := by
    refine ⟨by simp, ?_⟩
    rintro ⟨_, hge⟩
    simp only [Complex.ofReal_re] at hge
    have : |t| < bt := abs_lt.mpr ht
    linarith
  have hd := (uOrigB_differentiableOn hbt hΔ) (t : ℂ) hmem
  have hc := (hd.differentiableAt (isOpen_slitStrip'.mem_nhds hmem)).continuousAt
  exact (Complex.continuous_re.continuousAt.comp (hc.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt

lemma measurable_indicator_of_continuousOn_isOpen {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  classical
  refine measurable_of_isOpen fun V hV => ?_
  have hpre : U.indicator f ⁻¹' V =
      (U ∩ f ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0]
  rw [hpre]
  have h1 : IsOpen (U ∩ f ⁻¹' V) := hf.isOpen_inter_preimage hU hV
  refine h1.measurableSet.union ?_
  by_cases h0 : (0 : ℝ) ∈ V
  · simp only [h0, ↓reduceIte]; exact hU.measurableSet.compl
  · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty

lemma stripDeficitBdy_measurable {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    Measurable (stripDeficitBdy bt Δ) := by
  have heq : stripDeficitBdy bt Δ = fun t : ℝ =>
      (Ioo (-bt) bt).indicator (fun x => uOrig bt Δ (x : ℂ)) t +
      (Ioo (-bt) bt)ᶜ.indicator (fun x => -spinL Δ x) t + (2 * π / 3) * t := by
    ext t
    unfold stripDeficitBdy
    by_cases h : |t| < bt
    · have ht : t ∈ Ioo (-bt) bt := abs_lt.mp h
      simp [h, Set.indicator_of_mem ht, Set.indicator_of_notMem (show t ∉ (Ioo (-bt) bt)ᶜ from fun hc => hc ht)]
    · have ht : t ∉ Ioo (-bt) bt := fun hm => h (abs_lt.mpr hm)
      simp [h, Set.indicator_of_notMem ht, Set.indicator_of_mem (show t ∈ (Ioo (-bt) bt)ᶜ from ht)]
  rw [heq]
  have hm1 : Measurable ((Ioo (-bt) bt).indicator (fun x => uOrig bt Δ (x : ℂ))) :=
    measurable_indicator_of_continuousOn_isOpen isOpen_Ioo (continuousOn_uOrig_real hbt hΔ)
  have hm2 : Measurable ((Ioo (-bt) bt)ᶜ.indicator (fun x => -spinL Δ x)) := by
    have hcont : Continuous (fun x : ℝ => -spinL Δ x) := by
      unfold spinL; fun_prop
    exact hcont.measurable.indicator measurableSet_Ioo.compl
  exact (hm1.add hm2).add (measurable_const.mul measurable_id)

lemma stripDeficitBdy_continuousAt {bt Δ t : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (ht1 : t ≠ bt) (ht2 : t ≠ -bt) : ContinuousAt (stripDeficitBdy bt Δ) t := by
  have hne : |t| ≠ bt := by
    intro h; rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · exact ht1 rfl
    · exact ht2 rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : t ∈ Ioo (-bt) bt := abs_lt.mp hlt
    have hc : ContinuousAt (fun x : ℝ => uOrig bt Δ (x : ℂ) + (2 * π / 3) * x) t :=
      ((continuousOn_uOrig_real hbt hΔ).continuousAt (isOpen_Ioo.mem_nhds hmem)).add
        (continuousAt_const.mul continuousAt_id)
    refine hc.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
    unfold stripDeficitBdy
    have : |x| < bt := abs_lt.mpr hx
    simp [this]
  · have hopen : IsOpen {x : ℝ | bt < |x|} := isOpen_lt continuous_const continuous_abs
    have hc : ContinuousAt (fun x : ℝ => -spinL Δ x + (2 * π / 3) * x) t := by
      unfold spinL; fun_prop
    refine hc.congr ?_
    filter_upwards [hopen.mem_nhds hgt] with x hx
    unfold stripDeficitBdy
    have : ¬ |x| < bt := not_lt.mpr (le_of_lt hx)
    simp [this]

lemma stripDeficitBdy_linear_growth {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |stripDeficitBdy bt Δ t| ≤ C * (1 + |t|) := by
  obtain ⟨C0, hC0, hu_lin⟩ := uOrig_linear_growth hbt hΔ
  set C : ℝ := max C0 (π / 3 * (2 + Real.sqrt Δ)) + 2 * π / 3
  refine ⟨C, by positivity, fun t => ?_⟩
  unfold stripDeficitBdy
  have hbase : |if |t| < bt then uOrig bt Δ (t : ℂ) else -spinL Δ t| ≤
      max C0 (π / 3 * (2 + Real.sqrt Δ)) * (1 + |t|) := by
    by_cases h : |t| < bt
    · simp only [h, ↓reduceIte]
      have hmem : (t : ℂ) ∈ slitStrip bt := by
        refine ⟨by simp, ?_⟩
        rintro ⟨_, hge⟩; simp only [Complex.ofReal_re] at hge; linarith
      obtain ⟨hlb, hub⟩ := hu_lin (t : ℂ) hmem
      simp only [Complex.ofReal_re] at hlb
      rw [abs_of_nonpos hub]
      have : C0 ≤ max C0 (π / 3 * (2 + Real.sqrt Δ)) := le_max_left _ _
      nlinarith [abs_nonneg t]
    · simp only [h, ↓reduceIte, abs_neg, abs_of_nonneg spinL_nonneg]
      unfold spinL
      have hsq : Real.sqrt (t ^ 2 + Δ) ≤ |t| + Real.sqrt Δ := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt hΔ, sq_abs t, mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg Δ)]
      have h1 : π / 3 * (Real.sqrt (t ^ 2 + Δ) + |t|) ≤ π / 3 * (2 + Real.sqrt Δ) * (1 + |t|) := by
        have hpi := Real.pi_pos
        have hsr := Real.sqrt_nonneg Δ
        have hprod : 0 ≤ Real.sqrt Δ * |t| := mul_nonneg hsr (abs_nonneg t)
        have hinner : Real.sqrt (t ^ 2 + Δ) + |t| ≤ (2 + Real.sqrt Δ) * (1 + |t|) := by
          nlinarith [abs_nonneg t]
        have := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ π / 3)
        linarith
      have h2 : π / 3 * (2 + Real.sqrt Δ) ≤ max C0 (π / 3 * (2 + Real.sqrt Δ)) := le_max_right _ _
      nlinarith [abs_nonneg t]
  calc |(if |t| < bt then uOrig bt Δ (t : ℂ) else -spinL Δ t) + 2 * π / 3 * t|
      ≤ |if |t| < bt then uOrig bt Δ (t : ℂ) else -spinL Δ t| + |2 * π / 3 * t| := abs_add_le _ _
    _ ≤ max C0 (π / 3 * (2 + Real.sqrt Δ)) * (1 + |t|) + 2 * π / 3 * |t| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 3)]; linarith
    _ ≤ C * (1 + |t|) := by dsimp [C]; nlinarith [Real.pi_pos, abs_nonneg t]

lemma stripDeficitBdy_artanh_integrableOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    IntegrableOn (fun σ : ℝ => stripDeficitBdy bt Δ (Real.log ((1 + σ) / (1 - σ)) / (2 * π)))
      (Ioo (-1 : ℝ) 1) := by
  obtain ⟨C, hC, hlin⟩ := stripDeficitBdy_linear_growth hbt hΔ
  have hlog1 : IntegrableOn (fun σ : ℝ => |Real.log (1 + σ)|) (Ioo (-1 : ℝ) 1) := by
    have h1 : IntervalIntegrable (fun u : ℝ => Real.log u) volume 0 2 :=
      intervalIntegral.intervalIntegrable_log'
    have h2_Ioc : IntegrableOn (fun u : ℝ => |Real.log u|) (Ioc 0 2) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 h1).abs
    have h2 : IntegrableOn (fun u : ℝ => |Real.log u|) (Ioo 0 2) :=
      h2_Ioc.mono_set Ioo_subset_Ioc_self
    have hshift : IntegrableOn (fun σ : ℝ => |Real.log (σ + 1)|) (Ioo (-1 : ℝ) 1) := by
      have hcomp := integrableOn_comp_add_right' (f := fun u => |Real.log u|) (a := (1 : ℝ))
        measurableSet_Ioo h2
      have hpre : (fun σ : ℝ => σ + 1) ⁻¹' Ioo 0 2 = Ioo (-1 : ℝ) 1 := by
        ext σ; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [hpre] at hcomp
    refine hshift.congr_fun (fun σ _ => by rw [add_comm]) measurableSet_Ioo
  have hlog2 : IntegrableOn (fun σ : ℝ => |Real.log (1 - σ)|) (Ioo (-1 : ℝ) 1) := by
    rw [← integrable_indicator_iff measurableSet_Ioo]
    have h1 : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun σ => |Real.log (1 + σ)|)) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hlog1
    refine h1.comp_neg.congr (Eventually.of_forall fun σ => ?_)
    by_cases h : σ ∈ Ioo (-1 : ℝ) 1
    · have hn : -σ ∈ Ioo (-1 : ℝ) 1 := by simp only [mem_Ioo] at h ⊢; constructor <;> linarith
      simp [h, hn, sub_eq_add_neg]
    · have hn : -σ ∉ Ioo (-1 : ℝ) 1 := fun hm => h (by simp only [mem_Ioo] at hm ⊢; constructor <;> linarith)
      simp [h, hn]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-1 : ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hdom : IntegrableOn (fun σ : ℝ => C * (1 + (|Real.log (1 + σ)| + |Real.log (1 - σ)|) / (2 * π)))
      (Ioo (-1 : ℝ) 1) :=
    (hconst.add ((hlog1.add hlog2).div_const (2 * π))).const_mul C
  have hmeas : Measurable (fun σ : ℝ => stripDeficitBdy bt Δ (Real.log ((1 + σ) / (1 - σ)) / (2 * π))) :=
    (stripDeficitBdy_measurable hbt hΔ).comp
      ((Real.measurable_log.comp ((measurable_const.add measurable_id).div
        (measurable_const.sub measurable_id))).div_const (2 * π))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun σ hσ => ?_)
  have h1p : 0 < 1 + σ := by linarith [hσ.1]
  have h1m : 0 < 1 - σ := by linarith [hσ.2]
  rw [Real.norm_eq_abs]
  refine (hlin _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [Real.log_div h1p.ne' h1m.ne', abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  gcongr
  exact abs_sub _ _

lemma stripPoissonHolo_re_eq {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) :
    (stripPoissonHolo bt Δ b).re =
      ∫ σ : ℝ,
        (Ioo (-1 : ℝ) 1).indicator
          (fun s => stripDeficitBdy bt Δ (Real.log ((1 + s) / (1 - s)) / (2 * π))) σ *
        poissonKernel (-(zetaZero b).im) (zetaZero b).re σ := by
  set ζ := zetaZero b
  have hζ : 0 < ζ.re := zetaZero_re_pos hb
  set g : ℝ → ℝ := fun σ => stripDeficitBdy bt Δ (Real.log ((1 + σ) / (1 - σ)) / (2 * π))
  have hg_int : IntegrableOn g (Ioo (-1 : ℝ) 1) := stripDeficitBdy_artanh_integrableOn hbt hΔ
  have hI_int : IntegrableOn (fun σ : ℝ => (g σ : ℂ) / (ζ + Complex.I * (σ : ℂ))) (Ioo (-1 : ℝ) 1) := by
    have hmeas : Measurable (fun σ : ℝ => (g σ : ℂ) / (ζ + Complex.I * (σ : ℂ))) := by
      have hm1 : Measurable g :=
        (stripDeficitBdy_measurable hbt hΔ).comp
          ((Real.measurable_log.comp ((measurable_const.add measurable_id).div
            (measurable_const.sub measurable_id))).div_const (2 * π))
      exact (Complex.continuous_ofReal.measurable.comp hm1).div
        (measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable))
    refine (hg_int.norm.div_const ζ.re).mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun σ _ => ?_)
    have hden_ge : ζ.re ≤ ‖ζ + Complex.I * (σ : ℂ)‖ := by
      have hre : (ζ + Complex.I * (σ : ℂ)).re = ζ.re := by simp
      rw [← hre]; exact Complex.re_le_norm _
    rw [norm_div, Complex.norm_real]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hζ hden_ge
  have hre_mul : (stripPoissonHolo bt Δ b).re =
      (1 / π) * (∫ σ in Ioo (-1 : ℝ) 1, (g σ : ℂ) / (ζ + Complex.I * (σ : ℂ))).re := by
    unfold stripPoissonHolo
    have hc : (1 / (π : ℂ)) = ((1 / π : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.re_ofReal_mul]
  have hre_int : (∫ σ in Ioo (-1 : ℝ) 1, (g σ : ℂ) / (ζ + Complex.I * (σ : ℂ))).re =
      ∫ σ in Ioo (-1 : ℝ) 1, ((g σ : ℂ) / (ζ + Complex.I * (σ : ℂ))).re := by
    simpa using (Complex.reCLM.integral_comp_comm hI_int).symm
  rw [hre_mul, hre_int, ← integral_const_mul]
  rw [← integral_indicator measurableSet_Ioo]
  have heq : (fun σ : ℝ => (Ioo (-1 : ℝ) 1).indicator g σ * poissonKernel (-ζ.im) ζ.re σ) =
      (Ioo (-1 : ℝ) 1).indicator (fun σ => (1 / π) * ((g σ : ℂ) / (ζ + Complex.I * (σ : ℂ))).re) := by
    ext σ
    by_cases hσ : σ ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ]
      have hdiv_re : ((g σ : ℂ) / (ζ + Complex.I * (σ : ℂ))).re =
          g σ * ζ.re / (ζ.re ^ 2 + (ζ.im + σ) ^ 2) := by
        rw [Complex.div_re, Complex.normSq_apply]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_sub, zero_add]
        ring
      rw [hdiv_re]
      unfold poissonKernel
      have hden : (σ - -ζ.im) ^ 2 + ζ.re ^ 2 = ζ.re ^ 2 + (ζ.im + σ) ^ 2 := by ring
      rw [hden, div_eq_mul_inv, mul_inv]
      ring
    · simp [hσ]
  rw [heq, integral_indicator measurableSet_Ioo]

lemma stripPoissonHolo_linear_growth {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ spinZUpperHalfStrip, |(stripPoissonHolo bt Δ b).re| ≤ C * (1 + |b.re|) := by
  obtain ⟨C0, hC0, hlin⟩ := stripDeficitBdy_linear_growth hbt hΔ
  set C1 : ℝ := C0 * (1 + 2 / (2 * π))
  set C : ℝ := C1 * (1 + Real.log 4 + 2 * π)
  refine ⟨C, by positivity, fun b hb => ?_⟩
  set ζ := zetaZero b
  have hζ : 0 < ζ.re := zetaZero_re_pos hb
  have hz₀_im : 0 < (Complex.I * ζ).im := by simpa using hζ
  obtain ⟨hB0_int, hB0_eq⟩ := uhp_log_outerB0_poisson hz₀_im
  have hIζ_re : (Complex.I * ζ).re = -ζ.im := by simp
  have hIζ_im : (Complex.I * ζ).im = ζ.re := by simp
  have hnegI_Iζ : -Complex.I * (Complex.I * ζ) = ζ := by rw [← mul_assoc]; simp
  rw [hIζ_re, hIζ_im] at hB0_int hB0_eq
  rw [hnegI_Iζ] at hB0_eq
  have hpk_int : Integrable (fun t : ℝ => poissonKernel (-ζ.im) ζ.re t) :=
    integrable_poissonKernel (-ζ.im) hζ
  have hpk_one : ∫ t : ℝ, poissonKernel (-ζ.im) ζ.re t = 1 :=
    integral_poissonKernel (-ζ.im) hζ
  set g : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator
    (fun s => stripDeficitBdy bt Δ (Real.log ((1 + s) / (1 - s)) / (2 * π)))
  have hg_int_raw : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (stripDeficitBdy_artanh_integrableOn hbt hΔ)
  have hg_pk_int : Integrable (fun σ : ℝ => g σ * poissonKernel (-ζ.im) ζ.re σ) := by
    refine (hg_int_raw.norm.mul_const (1 / (π * ζ.re))).mono'
      (hg_int_raw.aestronglyMeasurable.mul (continuous_poissonKernel (-ζ.im) hζ).aestronglyMeasurable)
      (Eventually.of_forall fun σ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_nonneg hζ.le σ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold poissonKernel
    have hden : ζ.re ^ 2 ≤ (σ - -ζ.im) ^ 2 + ζ.re ^ 2 := by nlinarith [sq_nonneg (σ - -ζ.im)]
    calc ζ.re / (π * ((σ - -ζ.im) ^ 2 + ζ.re ^ 2))
        ≤ ζ.re / (π * ζ.re ^ 2) := by gcongr
      _ = 1 / (π * ζ.re) := by field_simp [hζ.ne', Real.pi_pos.ne']
  have hpt : ∀ᵐ σ : ℝ ∂volume,
      |g σ| * poissonKernel (-ζ.im) ζ.re σ ≤
        C1 * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖) * poissonKernel (-ζ.im) ζ.re σ := by
    have hbad : volume ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad] with σ hσ
    refine mul_le_mul_of_nonneg_right ?_ (poissonKernel_nonneg hζ.le σ)
    have hB0_le1 : ‖outerB0 (-Complex.I * (σ : ℂ))‖ ≤ 1 := norm_outerB0_le_one (by simp)
    have hB0_pos : 0 < ‖outerB0 (-Complex.I * (σ : ℂ))‖ := by
      rw [norm_pos_iff]; unfold outerB0
      have hnum : (-Complex.I * (σ : ℂ)) ^ 2 + 1 = ((1 - σ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      have hden : (-Complex.I * (σ : ℂ) + 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg (by simp))
      refine div_ne_zero ?_ hden
      rw [hnum]
      have h1 : σ ≠ 1 := fun h => hσ (by simp [h])
      have h2 : σ ≠ -1 := fun h => hσ (by simp [h])
      have hne : (1 : ℝ) - σ ^ 2 ≠ 0 := by
        intro h; have : (1 - σ) * (1 + σ) = 0 := by linarith
        rcases mul_eq_zero.mp this with ha | hb'
        · exact h1 (by linarith)
        · exact h2 (by linarith)
      exact_mod_cast hne
    have hlog_neg : 0 ≤ -Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ := by
      linarith [Real.log_nonpos hB0_pos.le hB0_le1]
    by_cases hmem : σ ∈ Ioo (-1 : ℝ) 1
    · dsimp [g]; rw [Set.indicator_of_mem hmem]
      have habs : |σ| < 1 := abs_lt.mpr hmem
      have h1m : 0 < 1 - |σ| := by linarith
      have h1p : 0 < 1 + |σ| := by linarith [abs_nonneg σ]
      have hB0_val : ‖outerB0 (-Complex.I * (σ : ℂ))‖ = (1 - σ ^ 2) / (1 + σ ^ 2) := by
        unfold outerB0
        have hnum : (-Complex.I * (σ : ℂ)) ^ 2 + 1 = ((1 - σ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring_nf; simp [Complex.I_sq]; ring
        have hden : ‖(-Complex.I * (σ : ℂ) + 1) ^ 2‖ = 1 + σ ^ 2 := by
          rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        have hσ2 : σ ^ 2 < 1 := by rw [← sq_abs σ]; nlinarith [abs_nonneg σ, habs]
        rw [norm_div, hnum, hden, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hlog_cmp : -Real.log (1 - |σ|) ≤ 1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ := by
        have h2 : ‖outerB0 (-Complex.I * (σ : ℂ))‖ ≤ 2 * (1 - |σ|) := by
          rw [hB0_val, div_le_iff₀ (by positivity)]
          rw [show σ ^ 2 = |σ| ^ 2 from (sq_abs σ).symm]
          nlinarith [sq_nonneg |σ|, abs_nonneg σ]
        have hlog2 : Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ ≤ Real.log 2 + Real.log (1 - |σ|) := by
          rw [← Real.log_mul two_ne_zero h1m.ne']
          exact Real.log_le_log hB0_pos h2
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlog_artanh : |Real.log ((1 + σ) / (1 - σ))| ≤ 2 * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖) := by
        have hsym : |Real.log ((1 + σ) / (1 - σ))| = Real.log ((1 + |σ|) / (1 - |σ|)) := by
          rcases le_total 0 σ with h0 | h0
          · rw [abs_of_nonneg h0, abs_of_nonneg]
            exact Real.log_nonneg (by rw [one_le_div (by linarith [hmem.2])]; linarith)
          · rw [abs_of_nonpos h0]
            have hinv : (1 + σ) / (1 - σ) = ((1 + -σ) / (1 - -σ))⁻¹ := by
              rw [inv_div]; ring_nf
            rw [hinv, Real.log_inv, abs_neg, abs_of_nonneg]
            exact Real.log_nonneg (by rw [one_le_div (by linarith [hmem.1])]; linarith)
        rw [hsym, Real.log_div h1p.ne' h1m.ne']
        have h1 : Real.log (1 + |σ|) ≤ 1 := by
          have : Real.log (1 + |σ|) ≤ Real.log 2 := Real.log_le_log h1p (by linarith)
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      refine (hlin _).trans ?_
      have h1 : |Real.log ((1 + σ) / (1 - σ)) / (2 * π)| ≤
          2 / (2 * π) * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        calc |Real.log ((1 + σ) / (1 - σ))| / (2 * π)
            ≤ (2 * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖)) / (2 * π) :=
              div_le_div_of_nonneg_right hlog_artanh (by positivity)
          _ = 2 / (2 * π) * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖) := by ring
      dsimp [C1]
      nlinarith
    · dsimp [g]; rw [Set.indicator_of_notMem hmem, abs_zero]
      have : 0 ≤ C1 := by positivity
      nlinarith
  have hrhs_int : Integrable (fun σ : ℝ =>
      C1 * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖) * poissonKernel (-ζ.im) ζ.re σ) := by
    have h1 := (hpk_int.sub hB0_int).const_mul C1
    refine h1.congr (Eventually.of_forall fun σ => ?_)
    simp only [Pi.sub_apply]; ring
  have hmono : ∫ σ : ℝ, |g σ| * poissonKernel (-ζ.im) ζ.re σ ≤
      C1 * (1 - Real.log ‖outerB0 ζ‖) := by
    have h1 : Integrable (fun σ : ℝ => |g σ| * poissonKernel (-ζ.im) ζ.re σ) := by
      refine hg_pk_int.norm.congr (Eventually.of_forall fun σ => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hζ.le σ)]
    have h2 := integral_mono_ae h1 hrhs_int hpt
    have heval : ∫ σ : ℝ, C1 * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖) *
        poissonKernel (-ζ.im) ζ.re σ = C1 * (1 - Real.log ‖outerB0 ζ‖) := by
      have heq : (fun σ : ℝ => C1 * (1 - Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖) *
          poissonKernel (-ζ.im) ζ.re σ) =
          fun σ => C1 * (poissonKernel (-ζ.im) ζ.re σ -
            Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ * poissonKernel (-ζ.im) ζ.re σ) := by
        ext σ; ring
      rw [heq, integral_const_mul, integral_sub hpk_int hB0_int, hpk_one, ← hB0_eq]
    linarith
  have habs_le : |(stripPoissonHolo bt Δ b).re| ≤ C1 * (1 - Real.log ‖outerB0 ζ‖) := by
    rw [stripPoissonHolo_re_eq hbt hΔ hb]
    calc |∫ σ : ℝ, g σ * poissonKernel (-ζ.im) ζ.re σ|
        ≤ ∫ σ : ℝ, |g σ * poissonKernel (-ζ.im) ζ.re σ| := abs_integral_le_integral_abs
      _ = ∫ σ : ℝ, |g σ| * poissonKernel (-ζ.im) ζ.re σ := by
          refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (poissonKernel_nonneg hζ.le σ)]
      _ ≤ C1 * (1 - Real.log ‖outerB0 ζ‖) := hmono
  -- Lower bound `‖outerB0 (zetaZero b)‖ ≥ (1/4) * exp(-2 π |b.re|)`
  have habs : |b.im| < 1 / 2 := by rw [abs_of_pos hb.1]; exact hb.2
  have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero habs
  have hden_ne : ζ + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg hζ.le
  have hB0_lb : (1 / 4 : ℝ) * Real.exp (-2 * π * |b.re|) ≤ ‖outerB0 ζ‖ := by
    unfold outerB0
    rw [zetaZero_sq_add_one habs, norm_div, norm_div, norm_one, norm_pow, norm_pow, div_div]
    have hprod_le : ‖Complex.cosh (π * b)‖ * ‖ζ + 1‖ ≤ 2 * Real.exp (π * |b.re|) := by
      have hmul : Complex.cosh (π * b) * (ζ + 1) =
          -Complex.I * Complex.sinh (π * b) + Complex.cosh (π * b) := by
        dsimp [ζ]; unfold zetaZero; field_simp [hc_ne]
      rw [← norm_mul, hmul]
      calc ‖-Complex.I * Complex.sinh (π * b) + Complex.cosh (π * b)‖
          ≤ ‖-Complex.I * Complex.sinh (π * b)‖ + ‖Complex.cosh (π * b)‖ := norm_add_le _ _
        _ = ‖Complex.sinh (π * b)‖ + ‖Complex.cosh (π * b)‖ := by simp
        _ ≤ 2 * Real.exp (π * |b.re|) := by linarith [norm_sinh_le_exp_abs b, norm_cosh_le_exp_abs b]
    have hden_le : ‖Complex.cosh (π * b)‖ ^ 2 * ‖ζ + 1‖ ^ 2 ≤ 4 * Real.exp (2 * π * |b.re|) := by
      have hsq := pow_le_pow_left₀ (by positivity) hprod_le 2
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
      have heq : ((2 : ℕ) : ℝ) * (π * |b.re|) = 2 * π * |b.re| := by push_cast; ring
      rw [heq] at hsq; linarith
    have hden_pos : 0 < ‖Complex.cosh (π * b)‖ ^ 2 * ‖ζ + 1‖ ^ 2 := by
      have h1' := norm_pos_iff.mpr hc_ne
      have h2' := norm_pos_iff.mpr hden_ne
      positivity
    calc (1 / 4 : ℝ) * Real.exp (-2 * π * |b.re|)
        = 1 / (4 * Real.exp (2 * π * |b.re|)) := by
          rw [show -2 * π * |b.re| = -(2 * π * |b.re|) by ring, Real.exp_neg]
          field_simp [(Real.exp_pos _).ne']
      _ ≤ 1 / (‖Complex.cosh (π * b)‖ ^ 2 * ‖ζ + 1‖ ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
  have hlog_lb : -Real.log ‖outerB0 ζ‖ ≤ Real.log 4 + 2 * π * |b.re| := by
    have hpos : 0 < (1 / 4 : ℝ) * Real.exp (-2 * π * |b.re|) := by positivity
    have hlog := Real.log_le_log hpos hB0_lb
    rw [Real.log_mul (by norm_num : (1 / 4 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at hlog
    linarith
  have hfinal : C1 * (1 - Real.log ‖outerB0 ζ‖) ≤ C * (1 + |b.re|) := by
    have hC1_nn : 0 ≤ C1 := mul_nonneg hC0.le (by positivity)
    calc C1 * (1 - Real.log ‖outerB0 ζ‖)
        ≤ C1 * ((1 + Real.log 4 + 2 * π) * (1 + |b.re|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC1_nn
          nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), abs_nonneg b.re, Real.pi_pos]
      _ = C * (1 + |b.re|) := by dsimp [C]; ring
  exact habs_le.trans hfinal

lemma hasDerivAt_zetaZero {b : ℂ} (hb : |b.im| < 1 / 2) :
    HasDerivAt zetaZero (-Complex.I * (π : ℂ) / Complex.cosh (π * b) ^ 2) b := by
  have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero hb
  have harg : HasDerivAt (fun z : ℂ => (π : ℂ) * z) (π : ℂ) b := by
    simpa using (hasDerivAt_id b).const_mul (π : ℂ)
  have hsh : HasDerivAt (fun z : ℂ => Complex.sinh (π * z)) (Complex.cosh (π * b) * π) b :=
    harg.csinh
  have hch : HasDerivAt (fun z : ℂ => Complex.cosh (π * z)) (Complex.sinh (π * b) * π) b :=
    harg.ccosh
  have hdiv := (hsh.div hch hc_ne).const_mul (-Complex.I)
  refine hdiv.congr_deriv ?_
  have hcs := cosh_sq_eq (π * b)
  field_simp [hc_ne]
  rw [hcs]; ring

lemma hasDerivAt_stripPoissonHolo {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    {b₀ : ℂ} (hb₀ : b₀ ∈ spinZUpperHalfStrip) :
    HasDerivAt (stripPoissonHolo bt Δ)
      (-(π : ℂ) * Complex.I *
        ∫ t : ℝ, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (b₀ - (t : ℂ))) ^ 2) b₀ := by
  set g : ℝ → ℝ := fun σ => stripDeficitBdy bt Δ (Real.log ((1 + σ) / (1 - σ)) / (2 * π))
  have hg_int : IntegrableOn g (Ioo (-1 : ℝ) 1) := stripDeficitBdy_artanh_integrableOn hbt hΔ
  have hg_meas : Measurable g :=
    (stripDeficitBdy_measurable hbt hΔ).comp
      ((Real.measurable_log.comp ((measurable_const.add measurable_id).div
        (measurable_const.sub measurable_id))).div_const (2 * π))
  have hζ₀_re : 0 < (zetaZero b₀).re := zetaZero_re_pos hb₀
  have habs₀ : |b₀.im| < 1 / 2 := by rw [abs_of_pos hb₀.1]; exact hb₀.2
  have hc₀_ne : Complex.cosh (π * b₀) ≠ 0 := cosh_ne_zero habs₀
  have hζ_cont : ContinuousAt zetaZero b₀ := (hasDerivAt_zetaZero habs₀).continuousAt
  have hch_cont : ContinuousAt (fun b : ℂ => Complex.cosh (π * b)) b₀ := by fun_prop
  have hball_mem : ∀ᶠ b in 𝓝 b₀,
      b ∈ spinZUpperHalfStrip ∧ (zetaZero b₀).re / 2 < (zetaZero b).re ∧
        ‖Complex.cosh (π * b₀)‖ / 2 < ‖Complex.cosh (π * b)‖ := by
    have h1 : ∀ᶠ b in 𝓝 b₀, b ∈ spinZUpperHalfStrip := spinZUpperHalfStrip_isOpen.mem_nhds hb₀
    have h2 : ∀ᶠ b in 𝓝 b₀, (zetaZero b₀).re / 2 < (zetaZero b).re := by
      have hc : ContinuousAt (fun b : ℂ => (zetaZero b).re) b₀ :=
        Complex.continuous_re.continuousAt.comp hζ_cont
      exact hc.eventually (lt_mem_nhds (by linarith))
    have h3 : ∀ᶠ b in 𝓝 b₀, ‖Complex.cosh (π * b₀)‖ / 2 < ‖Complex.cosh (π * b)‖ :=
      hch_cont.norm.eventually (lt_mem_nhds (by have := norm_pos_iff.mpr hc₀_ne; linarith))
    exact h1.and (h2.and h3)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hball_mem
  let F : ℂ → ℝ → ℂ := fun b σ => (g σ : ℂ) / (zetaZero b + Complex.I * (σ : ℂ))
  let F' : ℂ → ℝ → ℂ := fun b σ =>
    (g σ : ℂ) * (Complex.I * (π : ℂ) / (Complex.cosh (π * b) ^ 2 * (zetaZero b + Complex.I * (σ : ℂ)) ^ 2))
  let bound : ℝ → ℝ := fun σ =>
    |g σ| * (π / ((‖Complex.cosh (π * b₀)‖ / 2) ^ 2 * ((zetaZero b₀).re / 2) ^ 2))
  have hbound_int : Integrable bound (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hg_int.abs.mul_const _
  have hF_meas : ∀ᶠ b in 𝓝 b₀, AEStronglyMeasurable (F b) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine Eventually.of_forall fun b => ?_
    exact ((Complex.continuous_ofReal.measurable.comp hg_meas).div
      (measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hF_int : Integrable (F b₀) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine (hg_int.abs.div_const (zetaZero b₀).re).mono'
      (((Complex.continuous_ofReal.measurable.comp hg_meas).div
        (measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
      (Eventually.of_forall fun σ => ?_)
    have hden_ge : (zetaZero b₀).re ≤ ‖zetaZero b₀ + Complex.I * (σ : ℂ)‖ := by
      have hre : (zetaZero b₀ + Complex.I * (σ : ℂ)).re = (zetaZero b₀).re := by simp
      rw [← hre]; exact Complex.re_le_norm _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hζ₀_re hden_ge
  have hF'_meas : AEStronglyMeasurable (F' b₀) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    exact ((Complex.continuous_ofReal.measurable.comp hg_meas).mul
      (measurable_const.div (measurable_const.mul
        ((measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable)).pow_const 2)))).aestronglyMeasurable
  have hF'_bound : ∀ᵐ σ ∂(volume.restrict (Ioo (-1 : ℝ) 1)), ∀ b ∈ ball b₀ ε, ‖F' b σ‖ ≤ bound σ := by
    refine Eventually.of_forall fun σ b hb => ?_
    obtain ⟨_, hre, hch⟩ := hball b hb
    have hden_ge : (zetaZero b₀).re / 2 ≤ ‖zetaZero b + Complex.I * (σ : ℂ)‖ := by
      have hre' : (zetaZero b + Complex.I * (σ : ℂ)).re = (zetaZero b).re := by simp
      exact hre.le.trans (by rw [← hre']; exact Complex.re_le_norm _)
    dsimp [F', bound]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le, norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hpos1 : 0 < (‖Complex.cosh (π * b₀)‖ / 2) ^ 2 * ((zetaZero b₀).re / 2) ^ 2 := by
      have := norm_pos_iff.mpr hc₀_ne; positivity
    refine div_le_div_of_nonneg_left Real.pi_pos.le hpos1 ?_
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hch.le 2)
      (pow_le_pow_left₀ (by positivity) hden_ge 2) (by positivity) (by positivity)
  have hF_deriv : ∀ᵐ σ ∂(volume.restrict (Ioo (-1 : ℝ) 1)), ∀ b ∈ ball b₀ ε,
      HasDerivAt (fun z => F z σ) (F' b σ) b := by
    refine Eventually.of_forall fun σ b hb => ?_
    obtain ⟨hb_strip, _, _⟩ := hball b hb
    have habs : |b.im| < 1 / 2 := by rw [abs_of_pos hb_strip.1]; exact hb_strip.2
    have hζ_re : 0 < (zetaZero b).re := zetaZero_re_pos hb_strip
    have hden_ne : zetaZero b + Complex.I * (σ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero habs
    have h1 := ((hasDerivAt_zetaZero habs).add_const (Complex.I * (σ : ℂ))).inv hden_ne
    have h2 := h1.const_mul ((g σ : ℝ) : ℂ)
    refine h2.congr_deriv ?_
    dsimp [F']
    field_simp [hc_ne, hden_ne]
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds b₀ hε)
    hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
  have hd := hd_int.const_mul (1 / (π : ℂ))
  refine hd.congr_deriv ?_
  -- Change of variables `σ = Real.tanh (π * t)`
  let φ : ℝ → ℝ := fun t => Real.tanh (π * t)
  let φ' : ℝ → ℝ := fun t => π / Real.cosh (π * t) ^ 2
  have hφ_img : φ '' univ = Ioo (-1 : ℝ) 1 := by
    ext σ
    simp only [mem_image, mem_univ, true_and, mem_Ioo, φ]
    constructor
    · rintro ⟨t, rfl⟩
      rw [Real.tanh_eq_sinh_div_cosh]
      have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
      have habs_lt : |Real.sinh (π * t)| < Real.cosh (π * t) := by
        have hsq : Real.sinh (π * t) ^ 2 < Real.cosh (π * t) ^ 2 := by rw [Real.cosh_sq]; linarith
        have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hc.le] at this
      have hlt := abs_lt.mp habs_lt
      constructor
      · rw [lt_div_iff₀ hc]; linarith
      · rw [div_lt_iff₀ hc]; linarith
    · intro ⟨h1, h2⟩
      refine ⟨Real.log ((1 + σ) / (1 - σ)) / (2 * π), ?_⟩
      have h1m : 0 < 1 - σ := by linarith
      have h1p : 0 < 1 + σ := by linarith
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have harg : π * (Real.log ((1 + σ) / (1 - σ)) / (2 * π)) = Real.log ((1 + σ) / (1 - σ)) / 2 := by
        field_simp [Real.pi_pos.ne']
      rw [harg, Real.exp_neg]
      have hsq : Real.exp (Real.log ((1 + σ) / (1 - σ)) / 2) ^ 2 = (1 + σ) / (1 - σ) := by
        rw [← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * (Real.log ((1 + σ) / (1 - σ)) / 2) = Real.log ((1 + σ) / (1 - σ)) := by
          push_cast; ring
        rw [this, Real.exp_log (div_pos h1p h1m)]
      set e := Real.exp (Real.log ((1 + σ) / (1 - σ)) / 2)
      have he : e ≠ 0 := (Real.exp_pos _).ne'
      have h_eq : (e - e⁻¹) / 2 / ((e + e⁻¹) / 2) = (e ^ 2 - 1) / (e ^ 2 + 1) := by
        field_simp [he]
      rw [h_eq, hsq]; field_simp [h1m.ne']; ring
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
    have harg : HasDerivAt (fun x : ℝ => π * x) π t := by
      simpa using (hasDerivAt_id t).const_mul π
    have hsh : HasDerivAt (fun x => Real.sinh (π * x)) (Real.cosh (π * t) * π) t := harg.sinh
    have hch : HasDerivAt (fun x => Real.cosh (π * x)) (Real.sinh (π * t) * π) t := harg.cosh
    have hdiv := hsh.div hch (Real.cosh_pos _).ne'
    have hfun : φ = fun x => Real.sinh (π * x) / Real.cosh (π * x) := by
      ext x; exact Real.tanh_eq_sinh_div_cosh _
    rw [hfun]
    refine hdiv.congr_deriv ?_
    dsimp [φ']
    have hcs : Real.cosh (π * t) ^ 2 = 1 + Real.sinh (π * t) ^ 2 := by rw [Real.cosh_sq]; ring
    field_simp [(Real.cosh_pos _).ne']
    rw [hcs]; ring
  have hφ_inj : InjOn φ univ := by
    have hsm : StrictMono φ := strictMono_of_deriv_pos fun t => by
      rw [(hφ_deriv t).deriv]; dsimp [φ']; positivity
    exact hsm.injective.injOn
  have hcov := integral_image_eq_integral_abs_deriv_smul (f := φ) (f' := φ')
    MeasurableSet.univ (fun t _ => (hφ_deriv t).hasDerivWithinAt) hφ_inj (F' b₀)
  rw [hφ_img, Measure.restrict_univ] at hcov
  rw [hcov, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  have hφ'_pos : 0 < φ' t := by dsimp [φ']; positivity
  rw [abs_of_pos hφ'_pos, Complex.real_smul]
  have hartanh : Real.log ((1 + φ t) / (1 - φ t)) / (2 * π) = t := by
    dsimp [φ]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : (1 + (Real.exp (π * t) - Real.exp (-(π * t))) / 2 /
        ((Real.exp (π * t) + Real.exp (-(π * t))) / 2)) /
        (1 - (Real.exp (π * t) - Real.exp (-(π * t))) / 2 /
        ((Real.exp (π * t) + Real.exp (-(π * t))) / 2)) = Real.exp (2 * π * t) := by
      have he1 : Real.exp (-(π * t)) = (Real.exp (π * t))⁻¹ := Real.exp_neg _
      have he2 : Real.exp (2 * π * t) = Real.exp (π * t) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [he1, he2]
      have hp : 0 < Real.exp (π * t) := Real.exp_pos _
      field_simp [hp.ne']
      ring
    rw [h1, Real.log_exp]; field_simp [Real.pi_pos.ne']
  have hg_val : g (φ t) = stripDeficitBdy bt Δ t := by dsimp [g]; rw [hartanh]
  -- Algebraic identity: `cosh(π b₀) * (zetaZero b₀ + I * tanh(π t)) = -I * sinh(π(b₀ - t)) / cosh(π t)`
  have hcht_pos : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hcht_ne : (Real.cosh (π * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcht_pos.ne'
  have hden_ne : zetaZero b₀ + Complex.I * (φ t : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsh_sub_ne : Complex.sinh (π * (b₀ - (t : ℂ))) ≠ 0 := by
    intro h
    obtain ⟨_, hsi, _, _⟩ := sinh_re_im (b₀ - (t : ℂ))
    have him : (Complex.sinh (π * (b₀ - (t : ℂ)))).im = 0 := by rw [h]; simp
    rw [hsi] at him
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
    have hch : 0 < Real.cosh (π * (b₀ - (t : ℂ)).re) := Real.cosh_pos _
    have hsin : 0 < Real.sin (π * b₀.im) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hb₀.1) (by nlinarith [Real.pi_pos, hb₀.2])
    nlinarith
  have hprod : Complex.cosh (π * b₀) * (zetaZero b₀ + Complex.I * (φ t : ℂ)) =
      -Complex.I * Complex.sinh (π * (b₀ - (t : ℂ))) / (Real.cosh (π * t) : ℂ) := by
    unfold zetaZero
    have hφc : (φ t : ℂ) = Complex.sinh (π * (t : ℂ)) / Complex.cosh (π * (t : ℂ)) := by
      dsimp [φ]
      rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_cosh,
        Complex.ofReal_mul]
    have hch_t : (Real.cosh (π * t) : ℂ) = Complex.cosh (π * (t : ℂ)) := by
      rw [Complex.ofReal_cosh, Complex.ofReal_mul]
    rw [hφc, hch_t]
    have hsub : Complex.sinh (π * (b₀ - (t : ℂ))) =
        Complex.sinh (π * b₀) * Complex.cosh (π * (t : ℂ)) -
        Complex.cosh (π * b₀) * Complex.sinh (π * (t : ℂ)) := by
      rw [show (π : ℂ) * (b₀ - (t : ℂ)) = π * b₀ - π * (t : ℂ) by ring, Complex.sinh_sub]
    rw [hsub]
    have hch_ne' : Complex.cosh (π * (t : ℂ)) ≠ 0 := by rwa [← hch_t]
    field_simp [hc₀_ne, hch_ne']
    ring
  have hsq : Complex.cosh (π * b₀) ^ 2 * (zetaZero b₀ + Complex.I * (φ t : ℂ)) ^ 2 =
      -Complex.sinh (π * (b₀ - (t : ℂ))) ^ 2 / (Real.cosh (π * t) : ℂ) ^ 2 := by
    have h1 := congrArg (· ^ 2) hprod
    rw [mul_pow, div_pow, mul_pow, neg_sq, Complex.I_sq] at h1
    simpa [neg_div] using h1
  dsimp [F', φ']
  rw [hg_val, hsq]
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hcht_ne' : Complex.cosh ((π : ℂ) * (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]; exact hcht_ne
  push_cast
  field_simp [hpiC, hcht_ne, hcht_ne', hsh_sub_ne]

lemma stripPoissonHolo_differentiableOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    DifferentiableOn ℂ (stripPoissonHolo bt Δ) spinZUpperHalfStrip := fun _ hb =>
  (hasDerivAt_stripPoissonHolo hbt hΔ hb).differentiableAt.differentiableWithinAt

lemma stripPoissonHolo_tendsto_real {bt Δ t : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (ht1 : t ≠ bt) (ht2 : t ≠ -bt) :
    Tendsto (fun b : ℂ => (stripPoissonHolo bt Δ b).re)
      (𝓝[spinZUpperHalfStrip] (t : ℂ)) (𝓝 (stripDeficitBdy bt Δ t)) := by
  set σ₀ := Real.tanh (π * t)
  have hσ₀_abs : |σ₀| < 1 := by
    dsimp [σ₀]; rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
      div_lt_one (Real.cosh_pos _)]
    have hsq : Real.sinh (π * t) ^ 2 < Real.cosh (π * t) ^ 2 := by rw [Real.cosh_sq]; linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.cosh_pos _).le] at this
  have hσ₀_mem : σ₀ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hσ₀_abs
  have hartanh : Real.log ((1 + σ₀) / (1 - σ₀)) / (2 * π) = t := by
    dsimp [σ₀]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : (1 + (Real.exp (π * t) - Real.exp (-(π * t))) / 2 /
        ((Real.exp (π * t) + Real.exp (-(π * t))) / 2)) /
        (1 - (Real.exp (π * t) - Real.exp (-(π * t))) / 2 /
        ((Real.exp (π * t) + Real.exp (-(π * t))) / 2)) = Real.exp (2 * π * t) := by
      have he1 : Real.exp (-(π * t)) = (Real.exp (π * t))⁻¹ := Real.exp_neg _
      have he2 : Real.exp (2 * π * t) = Real.exp (π * t) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [he1, he2]
      have hp : 0 < Real.exp (π * t) := Real.exp_pos _
      field_simp [hp.ne']; ring
    rw [h1, Real.log_exp]; field_simp [Real.pi_pos.ne']
  set G : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator
    (fun s => stripDeficitBdy bt Δ (Real.log ((1 + s) / (1 - s)) / (2 * π)))
  have hG_int : Integrable G :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (stripDeficitBdy_artanh_integrableOn hbt hΔ)
  have hG_cont : ContinuousAt G σ₀ := by
    have h1 : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)) / (2 * π)) σ₀ := by
      have h1p : 0 < 1 + σ₀ := by linarith [hσ₀_mem.1]
      have h1m : 0 < 1 - σ₀ := by linarith [hσ₀_mem.2]
      have hq : ContinuousAt (fun s : ℝ => (1 + s) / (1 - s)) σ₀ :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1m.ne'
      exact (hq.log (div_pos h1p h1m).ne').div_const _
    have hcomp : ContinuousAt
        (fun s => stripDeficitBdy bt Δ (Real.log ((1 + s) / (1 - s)) / (2 * π))) σ₀ := by
      have hc := stripDeficitBdy_continuousAt hbt hΔ ht1 ht2
      rw [← hartanh] at hc
      exact ContinuousAt.comp (g := stripDeficitBdy bt Δ) hc h1
    refine hcomp.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hσ₀_mem] with s hs
    simp [G, hs]
  have hG_val : G σ₀ = stripDeficitBdy bt Δ t := by simp [G, hσ₀_mem, hartanh]
  have hlim := tendsto_integral_poissonKernel_rhp hG_int hG_cont
  rw [hG_val] at hlim
  have hζ_cont : ContinuousAt zetaZero (t : ℂ) :=
    (hasDerivAt_zetaZero (by simp : |((t : ℂ)).im| < 1 / 2)).continuousAt
  have hζ_val : zetaZero (t : ℂ) = -Complex.I * (σ₀ : ℂ) := by
    unfold zetaZero; dsimp [σ₀]
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_cosh,
      Complex.ofReal_mul]
  have hmaps : Tendsto zetaZero (𝓝[spinZUpperHalfStrip] (t : ℂ))
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ₀ : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [← hζ_val]; exact hζ_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact zetaZero_re_pos hb
  refine (hlim.comp hmaps).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (stripPoissonHolo_re_eq hbt hΔ hb).symm

lemma stripPoissonHolo_tendsto_edge {bt Δ u : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hu : u ≠ 0) :
    Tendsto (fun b : ℂ => (stripPoissonHolo bt Δ b).re)
      (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 0) := by
  have hS_ne : Real.sinh (π * u) ≠ 0 := by
    intro h
    have : π * u = 0 := Real.sinh_strictMono.injective (by simpa [Real.sinh_zero] using h)
    exact hu (by nlinarith [Real.pi_pos])
  set σ₀ := Real.cosh (π * u) / Real.sinh (π * u)
  have hσ₀_gt : 1 < |σ₀| := by
    dsimp [σ₀]
    rw [abs_div, abs_of_pos (Real.cosh_pos _), one_lt_div (abs_pos.mpr hS_ne)]
    have hsq : Real.sinh (π * u) ^ 2 < Real.cosh (π * u) ^ 2 := by rw [Real.cosh_sq]; linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.cosh_pos _).le] at this
  set G : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator
    (fun s => stripDeficitBdy bt Δ (Real.log ((1 + s) / (1 - s)) / (2 * π)))
  have hG_int : Integrable G :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (stripDeficitBdy_artanh_integrableOn hbt hΔ)
  have hG_cont : ContinuousAt G σ₀ := by
    have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hσ₀_gt] with s hs
    have hnot : s ∉ Ioo (-1 : ℝ) 1 := fun hm => by linarith [abs_lt.mpr hm]
    simp [G, hnot]
  have hG_val : G σ₀ = 0 := by
    have hnot : σ₀ ∉ Ioo (-1 : ℝ) 1 := fun hm => by linarith [abs_lt.mpr hm]
    simp [G, hnot]
  have hlim := tendsto_integral_poissonKernel_rhp hG_int hG_cont
  rw [hG_val] at hlim
  have hch_val : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) =
      Complex.I * (Real.sinh (π * u) : ℂ) := by
    rw [show (π : ℂ) * ((u : ℂ) + Complex.I / 2) = ((π * u : ℝ) : ℂ) + (π / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    have hc : Complex.cos (π / 2 : ℂ) = 0 := by
      rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos, Real.cos_pi_div_two]
      simp
    have hs : Complex.sin (π / 2 : ℂ) = 1 := by
      rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin, Real.sin_pi_div_two]
      simp
    rw [hc, hs, ← Complex.ofReal_sinh]; ring
  have hsh_val : Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) =
      Complex.I * (Real.cosh (π * u) : ℂ) := by
    rw [show (π : ℂ) * ((u : ℂ) + Complex.I / 2) = ((π * u : ℝ) : ℂ) + (π / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    have hc : Complex.cos (π / 2 : ℂ) = 0 := by
      rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos, Real.cos_pi_div_two]
      simp
    have hs : Complex.sin (π / 2 : ℂ) = 1 := by
      rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin, Real.sin_pi_div_two]
      simp
    rw [hc, hs, ← Complex.ofReal_cosh]; ring
  have hS_neC : (Real.sinh (π * u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_ne
  have hch_ne : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) ≠ 0 := by
    rw [hch_val]; exact mul_ne_zero Complex.I_ne_zero hS_neC
  have hζ_cont : ContinuousAt zetaZero ((u : ℂ) + Complex.I / 2) := by
    unfold zetaZero
    have h1 : ContinuousAt (fun b : ℂ => Complex.sinh (π * b)) ((u : ℂ) + Complex.I / 2) := by fun_prop
    have h2 : ContinuousAt (fun b : ℂ => Complex.cosh (π * b)) ((u : ℂ) + Complex.I / 2) := by fun_prop
    exact continuousAt_const.mul (h1.div h2 hch_ne)
  have hζ_val : zetaZero ((u : ℂ) + Complex.I / 2) = -Complex.I * (σ₀ : ℂ) := by
    unfold zetaZero; dsimp [σ₀]
    rw [hsh_val, hch_val, Complex.ofReal_div]
    field_simp [hS_neC, Complex.I_ne_zero]
  have hmaps : Tendsto zetaZero (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ₀ : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [← hζ_val]; exact hζ_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact zetaZero_re_pos hb
  refine (hlim.comp hmaps).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (stripPoissonHolo_re_eq hbt hΔ hb).symm

lemma stripDeficitHolo_tendsto_real {bt Δ t : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (ht1 : t ≠ bt) (ht2 : t ≠ -bt) :
    Tendsto (fun b : ℂ => (stripDeficitHolo bt Δ b).re)
      (𝓝[spinZUpperHalfStrip] (t : ℂ)) (𝓝 (stripDeficitBdy bt Δ t)) := by
  have hlin : Tendsto (fun b : ℂ => (2 * π / 3) * b.re * (1 - 2 * b.im))
      (𝓝[spinZUpperHalfStrip] (t : ℂ)) (𝓝 ((2 * π / 3) * t)) := by
    have hc : ContinuousAt (fun b : ℂ => (2 * π / 3) * b.re * (1 - 2 * b.im)) (t : ℂ) := by fun_prop
    have hval : (2 * π / 3) * ((t : ℂ)).re * (1 - 2 * ((t : ℂ)).im) = (2 * π / 3) * t := by simp
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun b : ℂ => uOrig bt Δ b)
      (𝓝[spinZUpperHalfStrip] (t : ℂ))
      (𝓝 (if |t| < bt then uOrig bt Δ (t : ℂ) else -spinL Δ t)) := by
    have hne : |t| ≠ bt := by
      intro h; rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
      · exact ht1 rfl
      · exact ht2 rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hmem : (t : ℂ) ∈ slitStrip bt := by
        refine ⟨by simp, ?_⟩
        rintro ⟨_, hge⟩; simp only [Complex.ofReal_re] at hge; linarith
      have hd := (uOrigB_differentiableOn hbt hΔ) (t : ℂ) hmem
      have hc := Complex.continuous_re.continuousAt.comp
        (hd.differentiableAt (isOpen_slitStrip'.mem_nhds hmem)).continuousAt
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hnot : ¬ |t| < bt := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte]
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at hgt
        exact uOrig_tendsto_slit_upper hbt hΔ hgt
      · rw [abs_of_neg h0] at hgt
        have hneg_lim := uOrig_tendsto_slit_upper hbt hΔ hgt
        have hspin_neg : spinL Δ (-t) = spinL Δ t := by unfold spinL; simp
        rw [hspin_neg] at hneg_lim
        have hmaps : Tendsto (fun b : ℂ => -starRingEnd ℂ b)
            (𝓝[spinZUpperHalfStrip] (t : ℂ)) (𝓝[spinZUpperHalfStrip] ((-t : ℝ) : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun b : ℂ => -starRingEnd ℂ b) := by fun_prop
            have hval : -starRingEnd ℂ (t : ℂ) = ((-t : ℝ) : ℂ) := by simp
            rw [← hval]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with b hb
            refine ⟨by simpa using hb.1, by simpa using hb.2⟩
        refine (hneg_lim.comp hmaps).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with b hb
        have hbs : b ∈ slitStrip bt := spinZUpperHalfStrip_subset_slitStrip hb
        dsimp only [Function.comp_def]
        rw [uOrig_neg bt Δ (starRingEnd ℂ b), uOrig_conj hbt hbs]
  have hsum := hu.add hlin
  refine hsum.congr' (Eventually.of_forall fun b => ?_)
  exact (stripDeficitHolo_re bt Δ b).symm

lemma stripDeficitHolo_tendsto_edge {bt Δ u : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    Tendsto (fun b : ℂ => (stripDeficitHolo bt Δ b).re)
      (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 0) := by
  have hlin : Tendsto (fun b : ℂ => (2 * π / 3) * b.re * (1 - 2 * b.im))
      (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 0) := by
    have hc : ContinuousAt (fun b : ℂ => (2 * π / 3) * b.re * (1 - 2 * b.im)) ((u : ℂ) + Complex.I / 2) := by
      fun_prop
    have hval : (2 * π / 3) * ((u : ℂ) + Complex.I / 2).re * (1 - 2 * ((u : ℂ) + Complex.I / 2).im) = 0 := by
      simp
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hu_lim : Tendsto (fun b : ℂ => uOrig bt Δ b)
      (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 0) :=
    (uOrig_tendsto_edge hbt hΔ).mono_left
      (nhdsWithin_mono _ spinZUpperHalfStrip_subset_slitStrip)
  have hsum := hu_lim.add hlin
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun b => ?_)
  exact (stripDeficitHolo_re bt Δ b).symm

/-- On `spinZUpperHalfStrip`, the complex derivatives of `stripDeficitHolo` and `stripPoissonHolo`
agree identically. -/
theorem deriv_stripDeficitHolo_eq_stripPoissonHolo {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) :
    deriv (stripDeficitHolo bt Δ) b = deriv (stripPoissonHolo bt Δ) b := by
  obtain ⟨C1, hC1, hu_lin⟩ := uOrig_linear_growth hbt hΔ
  obtain ⟨C2, hC2, hp_lin⟩ := stripPoissonHolo_linear_growth hbt hΔ
  set K : ℝ := C1 + 2 * π / 3 + C2
  have hK : 0 ≤ K := by positivity
  have hdiff_re_zero : ∀ z ∈ spinZUpperHalfStrip,
      (stripDeficitHolo bt Δ z - stripPoissonHolo bt Δ z).re = 0 := by
    intro z hz
    have hle1 : (stripDeficitHolo bt Δ z - stripPoissonHolo bt Δ z).re ≤ 0 := by
      have hG := halfStrip_re_le_poisson hK
        (G := fun w => stripDeficitHolo bt Δ w - stripPoissonHolo bt Δ w)
        (u_real := fun _ => 0) (u_edge := fun _ => 0)
        (S_real := {bt, -bt}) (S_edge := {0})
        (Set.toFinite _) (Set.toFinite _)
        ((stripDeficitHolo_differentiableOn hbt hΔ).sub (stripPoissonHolo_differentiableOn hbt hΔ))
        (fun w hw => by
          rw [Complex.sub_re, stripDeficitHolo_re]
          obtain ⟨hlb, hub⟩ := hu_lin w (spinZUpperHalfStrip_subset_slitStrip hw)
          have hp := hp_lin w hw
          have hp' : -(C2 * (1 + |w.re|)) ≤ (stripPoissonHolo bt Δ w).re := by
            linarith [neg_abs_le (stripPoissonHolo bt Δ w).re]
          have hlin_le : (2 * π / 3) * w.re * (1 - 2 * w.im) ≤ (2 * π / 3) * |w.re| := by
            have h1 : 0 ≤ 1 - 2 * w.im := by linarith [hw.2]
            have h2 : 1 - 2 * w.im ≤ 1 := by linarith [hw.1]
            have h3 : (2 * π / 3) * w.re * (1 - 2 * w.im) ≤ (2 * π / 3) * |w.re| * (1 - 2 * w.im) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self w.re) (by positivity)) h1
            have h4 : (2 * π / 3) * |w.re| * (1 - 2 * w.im) ≤ (2 * π / 3) * |w.re| * 1 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            linarith
          dsimp [K]
          nlinarith [abs_nonneg w.re, Real.pi_pos])
        (fun t ht => by
          have ht1 : t ≠ bt := fun h => ht (by simp [h])
          have ht2 : t ≠ -bt := fun h => ht (by simp [h])
          have h1 := stripDeficitHolo_tendsto_real hbt hΔ ht1 ht2
          have h2 := stripPoissonHolo_tendsto_real hbt hΔ ht1 ht2
          simpa [Complex.sub_re] using h1.sub h2)
        (fun u hu => by
          have hu0 : u ≠ 0 := fun h => hu (by simp [h])
          have h1 := stripDeficitHolo_tendsto_edge (u := u) hbt hΔ
          have h2 := stripPoissonHolo_tendsto_edge hbt hΔ hu0
          simpa [Complex.sub_re] using h1.sub h2)
        hz
      have h0 : ∫ σ : ℝ,
          (if |σ| < 1 then (0 : ℝ) else if 1 < |σ| then 0 else 0) *
            poissonKernel (Complex.I * zetaZero z).re (Complex.I * zetaZero z).im σ = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun σ => by dsimp; split_ifs <;> simp)
      linarith [hG.2, h0]
    have hle2 : (stripPoissonHolo bt Δ z - stripDeficitHolo bt Δ z).re ≤ 0 := by
      have hG := halfStrip_re_le_poisson hK
        (G := fun w => stripPoissonHolo bt Δ w - stripDeficitHolo bt Δ w)
        (u_real := fun _ => 0) (u_edge := fun _ => 0)
        (S_real := {bt, -bt}) (S_edge := {0})
        (Set.toFinite _) (Set.toFinite _)
        ((stripPoissonHolo_differentiableOn hbt hΔ).sub (stripDeficitHolo_differentiableOn hbt hΔ))
        (fun w hw => by
          rw [Complex.sub_re, stripDeficitHolo_re]
          obtain ⟨hlb, _⟩ := hu_lin w (spinZUpperHalfStrip_subset_slitStrip hw)
          have hp := (le_abs_self _).trans (hp_lin w hw)
          have hlin_ge : -((2 * π / 3) * |w.re|) ≤ (2 * π / 3) * w.re * (1 - 2 * w.im) := by
            have h1 : 0 ≤ 1 - 2 * w.im := by linarith [hw.2]
            have h2 : 1 - 2 * w.im ≤ 1 := by linarith [hw.1]
            have h3 : -((2 * π / 3) * |w.re|) * (1 - 2 * w.im) ≤ (2 * π / 3) * w.re * (1 - 2 * w.im) :=
              mul_le_mul_of_nonneg_right (by nlinarith [neg_abs_le w.re, Real.pi_pos]) h1
            have h4 : (2 * π / 3) * |w.re| * (1 - 2 * w.im) ≤ (2 * π / 3) * |w.re| * 1 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            linarith
          dsimp [K]
          nlinarith [abs_nonneg w.re, Real.pi_pos])
        (fun t ht => by
          have ht1 : t ≠ bt := fun h => ht (by simp [h])
          have ht2 : t ≠ -bt := fun h => ht (by simp [h])
          have h1 := stripDeficitHolo_tendsto_real hbt hΔ ht1 ht2
          have h2 := stripPoissonHolo_tendsto_real hbt hΔ ht1 ht2
          simpa [Complex.sub_re] using h2.sub h1)
        (fun u hu => by
          have hu0 : u ≠ 0 := fun h => hu (by simp [h])
          have h1 := stripDeficitHolo_tendsto_edge (u := u) hbt hΔ
          have h2 := stripPoissonHolo_tendsto_edge hbt hΔ hu0
          simpa [Complex.sub_re] using h2.sub h1)
        hz
      have h0 : ∫ σ : ℝ,
          (if |σ| < 1 then (0 : ℝ) else if 1 < |σ| then 0 else 0) *
            poissonKernel (Complex.I * zetaZero z).re (Complex.I * zetaZero z).im σ = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun σ => by dsimp; split_ifs <;> simp)
      linarith [hG.2, h0]
    rw [Complex.sub_re] at hle1 hle2 ⊢
    linarith
  have hd0 := deriv_eq_zero_of_re_eq_zero spinZUpperHalfStrip_isOpen
    ((stripDeficitHolo_differentiableOn hbt hΔ).sub (stripPoissonHolo_differentiableOn hbt hΔ))
    hdiff_re_zero hb
  have hd1 := (stripDeficitHolo_differentiableOn hbt hΔ).differentiableAt
    (spinZUpperHalfStrip_isOpen.mem_nhds hb)
  have hd2 := (stripPoissonHolo_differentiableOn hbt hΔ).differentiableAt
    (spinZUpperHalfStrip_isOpen.mem_nhds hb)
  have hsub_d : deriv (fun w => stripDeficitHolo bt Δ w - stripPoissonHolo bt Δ w) b =
      deriv (stripDeficitHolo bt Δ) b - deriv (stripPoissonHolo bt Δ) b :=
    deriv_sub hd1 hd2
  exact sub_eq_zero.mp (hsub_d ▸ hd0)

/-! ### Section 4: Far-strip derivative lower bound -/

private lemma sinh_re_im_raw (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im ∧
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
    (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have hz : z = (π : ℂ) * (z / (π : ℂ)) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi]
  obtain ⟨h1, h2, h3, h4⟩ := sinh_re_im (z / (π : ℂ))
  have hre : π * (z / (π : ℂ)).re = z.re := by
    rw [Complex.div_ofReal_re]; field_simp [Real.pi_pos.ne']
  have him : π * (z / (π : ℂ)).im = z.im := by
    rw [Complex.div_ofReal_im]; field_simp [Real.pi_pos.ne']
  rw [← hz, hre, him] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma sinh_complex_ne_zero_of_im_Ioo {z : ℂ} (h1 : 0 < z.im) (h2 : z.im < π / 2) :
    Complex.sinh z ≠ 0 := by
  intro h
  obtain ⟨_, hsi, _, _⟩ := sinh_re_im_raw z
  have him : (Complex.sinh z).im = 0 := by rw [h]; simp
  rw [hsi] at him
  have hch : 0 < Real.cosh z.re := Real.cosh_pos _
  have hsin : 0 < Real.sin z.im := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  nlinarith

private lemma norm_sinh_ge_abs_sinh_re (z : ℂ) :
    |Real.sinh z.re| ≤ ‖Complex.sinh z‖ := by
  obtain ⟨hre, him, _, _⟩ := sinh_re_im_raw z
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.sinh z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hch : Real.cosh z.re ^ 2 = Real.sinh z.re ^ 2 + 1 := by rw [Real.cosh_sq]
    have hpy : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq z.im]
    nlinarith [sq_nonneg (Real.sin z.im)]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this

private lemma exp_div_four_le_sinh_of_ge_one {x : ℝ} (hx : 1 ≤ x) :
    Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ Real.exp x / 2 := by
    rw [Real.exp_neg]
    have hexp : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    rw [inv_eq_one_div, div_le_div_iff₀ hpos two_pos]
    nlinarith
  linarith

private lemma re_I_mul_coth_add_one_pos {z : ℂ} (h1 : 0 < z.im) (h2 : z.im < π / 2) :
    0 < (Complex.I * (Complex.cosh z / Complex.sinh z + 1)).re := by
  have hs_ne : Complex.sinh z ≠ 0 := sinh_complex_ne_zero_of_im_Ioo h1 h2
  have hns : 0 < Complex.normSq (Complex.sinh z) := Complex.normSq_pos.mpr hs_ne
  obtain ⟨hsr, hsi, hcr, hci⟩ := sinh_re_im_raw z
  have hre : (Complex.I * (Complex.cosh z / Complex.sinh z + 1)).re =
      -(Complex.cosh z / Complex.sinh z).im := by
    simp [Complex.mul_re]
  rw [hre, Complex.div_im, hsr, hsi, hcr, hci]
  have hch : Real.cosh z.re ^ 2 - Real.sinh z.re ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z.re
  have hnum : -(Real.sinh z.re * Real.sin z.im * (Real.sinh z.re * Real.cos z.im) -
      Real.cosh z.re * Real.cos z.im * (Real.cosh z.re * Real.sin z.im)) =
      (Real.cosh z.re ^ 2 - Real.sinh z.re ^ 2) * (Real.sin z.im * Real.cos z.im) := by ring
  rw [← sub_div, ← neg_div, hnum, hch, one_mul]
  have hsin : 0 < Real.sin z.im := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  positivity

private lemma coth_add_one_eq_two_exp {z : ℂ} (hz : Complex.sinh z ≠ 0) :
    Complex.cosh z / Complex.sinh z + 1 = 2 * Complex.exp (2 * z) / (Complex.exp (2 * z) - 1) := by
  have hexp : Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by
    rw [← Complex.exp_add]; congr 1; ring
  have he := Complex.exp_ne_zero z
  have hden_ne : Complex.exp (2 * z) - 1 ≠ 0 := by
    intro h
    apply hz
    rw [Complex.sinh, Complex.exp_neg]
    have h1 : Complex.exp z * Complex.exp z - 1 = 0 := by rw [← hexp]; exact h
    have h2 : Complex.exp z - (Complex.exp z)⁻¹ =
        (Complex.exp z * Complex.exp z - 1) / Complex.exp z := by
      field_simp [he]
    rw [h2, h1, zero_div, zero_div]
  have h1 : Complex.cosh z / Complex.sinh z + 1 = (Complex.cosh z + Complex.sinh z) / Complex.sinh z := by
    field_simp [hz]
  rw [h1, Complex.cosh_add_sinh, Complex.sinh, Complex.exp_neg, hexp]
  have hsub : Complex.exp z - (Complex.exp z)⁻¹ ≠ 0 := by
    intro h; apply hz; rw [Complex.sinh, Complex.exp_neg, h]; simp
  rw [hexp] at hden_ne
  field_simp [he, hsub, hden_ne]

private lemma norm_coth_add_one_le_of_re_ge_one {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.cosh z / Complex.sinh z + 1‖ ≤ 4 := by
  have he_lt : ‖Complex.exp (-(2 * z))‖ ≤ 1 / 2 := by
    rw [Complex.norm_exp, Complex.neg_re, show (2 * z).re = 2 * z.re by simp]
    have h1 : Real.exp (2 * z.re) ≥ 2 := by linarith [Real.add_one_le_exp (2 * z.re)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos h1
  have h1m_ge : 1 / 2 ≤ ‖1 - Complex.exp (-(2 * z))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-(2 * z)))
    rw [norm_one] at htri
    linarith
  have h1m_ne : 1 - Complex.exp (-(2 * z)) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1m_ge; linarith
  have hs_ne : Complex.sinh z ≠ 0 := by
    intro h
    have hge := norm_sinh_ge_abs_sinh_re z
    rw [h, norm_zero] at hge
    have hpos : 0 < Real.sinh z.re := Real.sinh_pos_iff.mpr (by linarith)
    rw [abs_of_pos hpos] at hge
    linarith
  have heq : Complex.cosh z / Complex.sinh z + 1 = 2 / (1 - Complex.exp (-(2 * z))) := by
    rw [coth_add_one_eq_two_exp hs_ne, Complex.exp_neg]
    have he := Complex.exp_ne_zero (2 * z)
    have hden_ne : Complex.exp (2 * z) - 1 ≠ 0 := by
      intro h; apply h1m_ne
      have h1 : Complex.exp (2 * z) = 1 := sub_eq_zero.mp h
      rw [Complex.exp_neg, h1, inv_one, sub_self]
    field_simp [he, hden_ne, h1m_ne]
  rw [heq, norm_div, Complex.norm_ofNat]
  calc (2 : ℝ) / ‖1 - Complex.exp (-(2 * z))‖
      ≤ 2 / (1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1m_ge
    _ = 4 := by norm_num

private lemma norm_coth_add_one_le_of_re_le_neg_one {z : ℂ} (hz : z.re ≤ -1) :
    ‖Complex.cosh z / Complex.sinh z + 1‖ ≤ 4 * Real.exp (2 * z.re) := by
  have he_le : ‖Complex.exp (2 * z)‖ ≤ 1 / 2 := by
    rw [Complex.norm_exp, show (2 * z).re = 2 * z.re by simp]
    have h1 : Real.exp (-(2 * z.re)) ≥ 2 := by linarith [Real.add_one_le_exp (-(2 * z.re))]
    have h2 : Real.exp (2 * z.re) = (Real.exp (-(2 * z.re)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [h2, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos h1
  have h1m_ge : 1 / 2 ≤ ‖Complex.exp (2 * z) - 1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * z))
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hs_ne : Complex.sinh z ≠ 0 := by
    intro h
    have hge := norm_sinh_ge_abs_sinh_re z
    rw [h, norm_zero] at hge
    have hneg : Real.sinh z.re < 0 := Real.sinh_neg_iff.mpr (by linarith)
    rw [abs_of_neg hneg] at hge
    linarith
  rw [coth_add_one_eq_two_exp hs_ne, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_exp,
    show (2 * z).re = 2 * z.re by simp]
  calc 2 * Real.exp (2 * z.re) / ‖Complex.exp (2 * z) - 1‖
      ≤ 2 * Real.exp (2 * z.re) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1m_ge
    _ = 4 * Real.exp (2 * z.re) := by ring

private lemma deriv_uOrigB_conj {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    {b : ℂ} (hb : b ∈ slitStrip bt) :
    deriv (uOrigB bt Δ) (starRingEnd ℂ b) = starRingEnd ℂ (deriv (uOrigB bt Δ) b) := by
  have hb' : starRingEnd ℂ b ∈ slitStrip bt := by
    refine ⟨by simpa using hb.1, ?_⟩
    intro h; exact hb.2 ⟨by simpa using h.1, by simpa using h.2⟩
  have hd : HasDerivAt (uOrigB bt Δ) (deriv (uOrigB bt Δ) b) b :=
    ((uOrigB_differentiableOn hbt hΔ).differentiableAt (isOpen_slitStrip'.mem_nhds hb)).hasDerivAt
  have hd' : HasDerivAt (uOrigB bt Δ) (deriv (uOrigB bt Δ) (starRingEnd ℂ b)) (starRingEnd ℂ b) :=
    ((uOrigB_differentiableOn hbt hΔ).differentiableAt (isOpen_slitStrip'.mem_nhds hb')).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => uOrigB bt Δ (starRingEnd ℂ b + (t : ℂ)))
      (deriv (uOrigB bt Δ) (starRingEnd ℂ b)) 0 := by
    have harg : HasDerivAt (fun t : ℝ => starRingEnd ℂ b + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (starRingEnd ℂ b)
    have hfd : HasFDerivAt (uOrigB bt Δ)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (uOrigB bt Δ) (starRingEnd ℂ b))).restrictScalars ℝ)
        (starRingEnd ℂ b + ((0 : ℝ) : ℂ)) := by
      simpa using hd'.hasFDerivAt.restrictScalars ℝ
    have hcomp := hfd.comp_hasDerivAt 0 harg
    exact hcomp.congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ => starRingEnd ℂ (uOrigB bt Δ (b + (t : ℂ))))
      (starRingEnd ℂ (deriv (uOrigB bt Δ) b)) 0 := by
    have harg : HasDerivAt (fun t : ℝ => b + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add b
    have hfd : HasFDerivAt (uOrigB bt Δ)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (uOrigB bt Δ) b)).restrictScalars ℝ)
        (b + ((0 : ℝ) : ℂ)) := by
      simpa using hd.hasFDerivAt.restrictScalars ℝ
    have hcomp := hfd.comp_hasDerivAt 0 harg
    have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hcomp
    exact hconj.congr_deriv (by simp)
  have hev : (fun t : ℝ => uOrigB bt Δ (starRingEnd ℂ b + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => starRingEnd ℂ (uOrigB bt Δ (b + (t : ℂ))) := by
    have hcont : ContinuousAt (fun t : ℝ => b + (t : ℂ)) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (by simpa using isOpen_slitStrip'.mem_nhds hb)] with t ht
    have hsum : starRingEnd ℂ b + (t : ℂ) = starRingEnd ℂ (b + (t : ℂ)) := by simp
    rw [hsum, uOrigB_conj hbt ht]
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **Far-strip derivative lower bound (`isl:F3`(2))**: there exists a constant `C > 0` (depending
only on `b_t, Δ`) such that for every `b ∈ slitStrip bt` with `bt + 2 ≤ b.re`,
`-C ≤ (deriv (uOrigB bt Δ) b).re`. -/
theorem deriv_uOrigB_far_strip_lower_bound {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ slitStrip bt, bt + 2 ≤ b.re →
      -C ≤ (deriv (uOrigB bt Δ) b).re := by
  obtain ⟨C0, hC0, hlin⟩ := stripDeficitBdy_linear_growth hbt hΔ
  set a : ℝ := bt + 1
  -- Constant bound for the `t ≤ a` tail integral: `16 π C0 ∫_{u ≥ 0} (1 + a + u) e^{-2π u} du`
  have htail_const : ∃ C_L : ℝ, 0 ≤ C_L ∧
      ∀ b ∈ spinZUpperHalfStrip, bt + 2 ≤ b.re →
        ‖-(π : ℂ) * Complex.I *
          ∫ t in Iic a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (b - (t : ℂ))) ^ 2‖ ≤ C_L := by
    have hint_u : IntegrableOn (fun u : ℝ => (1 + a + u) * Real.exp (-(2 * π * u))) (Ici (0 : ℝ)) := by
      have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(2 * π) * u)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0
      have h2 : IntegrableOn (fun u : ℝ => u * Real.exp (-(2 * π) * u)) (Ioi (0 : ℝ)) := by
        have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(π) * u)) (Ioi (0 : ℝ)) :=
          integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0
        refine (hdom.const_mul (1 / π)).mono'
          ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
        have hu0 : 0 < u := hu
        rw [Real.norm_of_nonneg (by positivity)]
        have hexp_le : π * u ≤ Real.exp (π * u) := by linarith [Real.add_one_le_exp (π * u)]
        have heq : Real.exp (-(2 * π) * u) = Real.exp (-(π) * u) / Real.exp (π * u) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [heq]
        have hpos : 0 < Real.exp (π * u) := Real.exp_pos _
        calc u * (Real.exp (-π * u) / Real.exp (π * u))
            = (π * u / Real.exp (π * u)) * (1 / π * Real.exp (-π * u)) := by
              field_simp [Real.pi_pos.ne', hpos.ne']
          _ ≤ 1 * (1 / π * Real.exp (-π * u)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (div_le_one hpos).mpr hexp_le
          _ = 1 / π * Real.exp (-π * u) := one_mul _
      have hsum : IntegrableOn (fun u : ℝ => (1 + a) * Real.exp (-(2 * π) * u) + u * Real.exp (-(2 * π) * u))
          (Ioi (0 : ℝ)) := (h1.const_mul (1 + a)).add h2
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine hsum.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
    set I_u := ∫ u in Ici (0 : ℝ), (1 + a + u) * Real.exp (-(2 * π * u))
    have hIu_nn : 0 ≤ I_u := setIntegral_nonneg measurableSet_Ici fun u hu => by
      have : 0 ≤ u := hu; positivity
    refine ⟨16 * π * C0 * I_u, by positivity, fun b hb hbre => ?_⟩
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
    have hnorm_le : ‖∫ t in Iic a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (b - (t : ℂ))) ^ 2‖ ≤
        ∫ t in Iic a, 16 * C0 * (1 + a + (a - t)) * Real.exp (-(2 * π * (a - t))) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_t : IntegrableOn (fun t : ℝ => 16 * C0 * (1 + a + (a - t)) * Real.exp (-(2 * π * (a - t))))
          (Iic a) := by
        have h1 : IntegrableOn (fun u : ℝ => 16 * C0 * (1 + a + u) * Real.exp (-(2 * π * u))) (Ici 0) :=
          (hint_u.const_mul (16 * C0)).congr (Eventually.of_forall fun u => by ring)
        have hcomp := integrableOn_comp_sub_left' (a := a) measurableSet_Ici h1
        have hpre : (fun t : ℝ => a - t) ⁻¹' Ici 0 = Iic a := by
          ext t; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
        rwa [hpre] at hcomp
      have hmeas_t : Measurable (fun t : ℝ =>
          ‖((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (b - (t : ℂ))) ^ 2‖) := by
        have hm1 := Complex.continuous_ofReal.measurable.comp (stripDeficitBdy_measurable hbt hΔ)
        have hm2 : Measurable (fun t : ℝ => Complex.sinh (π * (b - (t : ℂ))) ^ 2) := by
          have hc : Continuous (fun t : ℝ => Complex.sinh (π * (b - (t : ℂ))) ^ 2) := by fun_prop
          exact hc.measurable
        exact (hm1.div hm2).norm
      have hpt : ∀ t ∈ Iic a,
          ‖((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (b - (t : ℂ))) ^ 2‖ ≤
            16 * C0 * (1 + a + (a - t)) * Real.exp (-(2 * π * (a - t))) := by
        intro t ht
        have hta : t ≤ a := ht
        have hbt_ge : 1 ≤ b.re - t := by dsimp [a] at hta; linarith
        have hre_ge : 1 ≤ (π * (b - (t : ℂ))).re := by
          have : (π * (b - (t : ℂ))).re = π * (b.re - t) := by
            rw [show (π : ℂ) * (b - (t : ℂ)) = ((π : ℝ) : ℂ) * (b - (t : ℂ)) from rfl,
              Complex.re_ofReal_mul]; simp
          rw [this]; nlinarith [Real.pi_gt_three]
        have hsh_ge : Real.exp (π * (b.re - t)) / 4 ≤ ‖Complex.sinh (π * (b - (t : ℂ)))‖ := by
          have h1 := norm_sinh_ge_abs_sinh_re (π * (b - (t : ℂ)))
          have hre_eq : (π * (b - (t : ℂ))).re = π * (b.re - t) := by
            rw [show (π : ℂ) * (b - (t : ℂ)) = ((π : ℝ) : ℂ) * (b - (t : ℂ)) from rfl,
              Complex.re_ofReal_mul]; simp
          rw [hre_eq, abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))] at h1
          exact (exp_div_four_le_sinh_of_ge_one (by rw [← hre_eq]; exact hre_ge)).trans h1
        have hsh2_ge : Real.exp (2 * π * (b.re - t)) / 16 ≤ ‖Complex.sinh (π * (b - (t : ℂ)))‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hsh_ge 2
          rw [div_pow, ← Real.exp_nat_mul] at hsq
          have heq : ((2 : ℕ) : ℝ) * (π * (b.re - t)) = 2 * π * (b.re - t) := by push_cast; ring
          rw [heq] at hsq; norm_num at hsq; exact hsq
        have hD_le : |stripDeficitBdy bt Δ t| ≤ C0 * (1 + a + (a - t)) := by
          refine (hlin t).trans ?_
          have habs_t : |t| ≤ a + (a - t) := by
            rw [abs_le]; constructor <;> linarith
          nlinarith
        have hexp_le : Real.exp (-(2 * π * (b.re - t))) ≤ Real.exp (-(2 * π * (a - t))) := by
          apply Real.exp_le_exp.mpr
          have : a ≤ b.re := by dsimp [a]; linarith
          nlinarith [Real.pi_pos]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        calc |stripDeficitBdy bt Δ t| / ‖Complex.sinh (π * (b - (t : ℂ)))‖ ^ 2
            ≤ C0 * (1 + a + (a - t)) / (Real.exp (2 * π * (b.re - t)) / 16) :=
              div_le_div₀ (by positivity) hD_le (by positivity) hsh2_ge
          _ = 16 * C0 * (1 + a + (a - t)) * Real.exp (-(2 * π * (b.re - t))) := by
              rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
          _ ≤ 16 * C0 * (1 + a + (a - t)) * Real.exp (-(2 * π * (a - t))) := by
              refine mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hint_lhs : IntegrableOn (fun t : ℝ =>
          ‖((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (b - (t : ℂ))) ^ 2‖) (Iic a) :=
        hdom_t.mono' hmeas_t.aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t ht))
      exact setIntegral_mono_on hint_lhs hdom_t measurableSet_Iic hpt
    have heval_t : ∫ t in Iic a, 16 * C0 * (1 + a + (a - t)) * Real.exp (-(2 * π * (a - t))) =
        16 * C0 * I_u := by
      rw [integral_comp_sub_left_Iic' (fun u => 16 * C0 * (1 + a + u) * Real.exp (-(2 * π * u))) a]
      have hmul : (fun u : ℝ => 16 * C0 * (1 + a + u) * Real.exp (-(2 * π * u))) =
          fun u => (16 * C0) * ((1 + a + u) * Real.exp (-(2 * π * u))) := by ext u; ring
      rw [hmul, integral_const_mul]
    calc π * ‖∫ t in Iic a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (b - (t : ℂ))) ^ 2‖
        ≤ π * (16 * C0 * I_u) := mul_le_mul_of_nonneg_left (hnorm_le.trans heval_t.le) Real.pi_pos.le
      _ = 16 * π * C0 * I_u := by ring
  obtain ⟨C_L, hCL_nn, hCL⟩ := htail_const
  set C : ℝ := C_L + 4 * |stripDeficitBdy bt Δ a| + 2 * π / 3 + 1
  refine ⟨C, by positivity, fun b hb hbre => ?_⟩
  -- Reduce to `b ∈ spinZUpperHalfStrip` via conjugation symmetry `deriv_uOrigB_conj`
  suffices hupper : ∀ z ∈ spinZUpperHalfStrip, bt + 2 ≤ z.re → -C ≤ (deriv (uOrigB bt Δ) z).re by
    rcases lt_trichotomy b.im 0 with hneg | hzero | hpos
    · have hconj_strip : starRingEnd ℂ b ∈ spinZUpperHalfStrip := by
        refine ⟨by simp [hneg], ?_⟩
        have h1 : -b.im < 1 / 2 := by linarith [(abs_lt.mp hb.1).1]
        simpa using h1
      have h1 := hupper (starRingEnd ℂ b) hconj_strip (by simpa using hbre)
      rw [deriv_uOrigB_conj hbt hΔ hb, Complex.conj_re] at h1
      exact h1
    · exfalso
      exact hb.2 ⟨hzero, by linarith [le_abs_self b.re]⟩
    · exact hupper b ⟨hpos, (abs_lt.mp hb.1).2⟩ hbre
  intro z hz hzre
  have hz_im1 : 0 < π * z.im := mul_pos Real.pi_pos hz.1
  have hz_im2 : π * z.im < π / 2 := by nlinarith [Real.pi_pos, hz.2]
  have hsh_ne : ∀ t : ℝ, Complex.sinh (π * (z - (t : ℂ))) ≠ 0 := fun t => by
    refine sinh_complex_ne_zero_of_im_Ioo ?_ ?_
    · have : (π * (z - (t : ℂ))).im = π * z.im := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.im_ofReal_mul]; simp
      rw [this]; exact hz_im1
    · have : (π * (z - (t : ℂ))).im = π * z.im := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.im_ofReal_mul]; simp
      rw [this]; exact hz_im2
  -- Relate `deriv (uOrigB bt Δ) z` to `deriv (stripPoissonHolo bt Δ) z`
  have hdu : deriv (stripDeficitHolo bt Δ) z =
      deriv (uOrigB bt Δ) z + ((2 * π / 3 : ℝ) : ℂ) + ((4 * π / 3 : ℝ) : ℂ) * Complex.I * z := by
    have h1 : HasDerivAt (uOrigB bt Δ) (deriv (uOrigB bt Δ) z) z :=
      ((uOrigB_differentiableOn hbt hΔ).differentiableAt
        (isOpen_slitStrip'.mem_nhds (spinZUpperHalfStrip_subset_slitStrip hz))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => ((2 * π / 3 : ℝ) : ℂ) * w) ((2 * π / 3 : ℝ) : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((2 * π / 3 : ℝ) : ℂ)
    have h3 : HasDerivAt (fun w : ℂ => ((2 * π / 3 : ℝ) : ℂ) * Complex.I * w ^ 2)
        (((4 * π / 3 : ℝ) : ℂ) * Complex.I * z) z := by
      have hp := ((hasDerivAt_pow 2 z).const_mul (((2 * π / 3 : ℝ) : ℂ) * Complex.I))
      refine hp.congr_deriv ?_
      push_cast; ring
    exact ((h1.add h2).add h3).deriv
  have hdp := (hasDerivAt_stripPoissonHolo hbt hΔ hz).deriv
  have heq_d : deriv (uOrigB bt Δ) z + ((2 * π / 3 : ℝ) : ℂ) + ((4 * π / 3 : ℝ) : ℂ) * Complex.I * z =
      -(π : ℂ) * Complex.I *
        ∫ t : ℝ, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2 := by
    rw [← hdu, deriv_stripDeficitHolo_eq_stripPoissonHolo hbt hΔ hz, hdp]
  -- Integrability of `t ↦ D(t) / sinh(π(z - t))^2` on `ℝ`
  have hint_full : Integrable (fun t : ℝ =>
      ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) := by
    have hmeas : Measurable (fun t : ℝ =>
        ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) := by
      have hm1 := Complex.continuous_ofReal.measurable.comp (stripDeficitBdy_measurable hbt hΔ)
      have hc2 : Continuous (fun t : ℝ => Complex.sinh (π * (z - (t : ℂ))) ^ 2) := by fun_prop
      exact hm1.div hc2.measurable
    -- Split into `Iic (z.re - 1)`, `Ioo (z.re - 1) (z.re + 1)`, `Ici (z.re + 1)`
    have hR : IntegrableOn (fun t : ℝ =>
        ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) (Ici (z.re + 1)) := by
      have hdom : IntegrableOn (fun t : ℝ => 16 * C0 * (1 + |z.re| + (t - z.re)) * Real.exp (-(2 * π * (t - z.re))))
          (Ici (z.re + 1)) := by
        have hdom0 : IntegrableOn (fun u : ℝ => 16 * C0 * (1 + |z.re| + u) * Real.exp (-(2 * π * u))) (Ioi 1) := by
          have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(2 * π) * u)) (Ioi 1) :=
            integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1
          have h2 : IntegrableOn (fun u : ℝ => u * Real.exp (-(2 * π) * u)) (Ioi 1) := by
            have hd : IntegrableOn (fun u : ℝ => Real.exp (-π * u)) (Ioi 1) :=
              integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1
            refine (hd.const_mul (1 / π)).mono'
              ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
            refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
            have hu0 : 0 < u := by have : 1 < u := hu; linarith
            rw [Real.norm_of_nonneg (by positivity)]
            have hexp_le : π * u ≤ Real.exp (π * u) := by linarith [Real.add_one_le_exp (π * u)]
            have heq : Real.exp (-(2 * π) * u) = Real.exp (-π * u) / Real.exp (π * u) := by
              rw [← Real.exp_sub]; congr 1; ring
            rw [heq]
            have hpos : 0 < Real.exp (π * u) := Real.exp_pos _
            calc u * (Real.exp (-π * u) / Real.exp (π * u))
                = (π * u / Real.exp (π * u)) * (1 / π * Real.exp (-π * u)) := by
                  field_simp [Real.pi_pos.ne', hpos.ne']
              _ ≤ 1 * (1 / π * Real.exp (-π * u)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact (div_le_one hpos).mpr hexp_le
              _ = 1 / π * Real.exp (-π * u) := one_mul _
          have hsum : IntegrableOn (fun u : ℝ => 16 * C0 * ((1 + |z.re|) * Real.exp (-(2 * π) * u) +
              u * Real.exp (-(2 * π) * u))) (Ioi 1) :=
            ((h1.const_mul (1 + |z.re|)).add h2).const_mul (16 * C0)
          refine hsum.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        have hcomp := integrableOn_comp_sub_right' (a := z.re) measurableSet_Ioi hdom0
        have hpre : (fun t : ℝ => t - z.re) ⁻¹' Ioi 1 = Ioi (z.re + 1) := by
          ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
        rwa [hpre] at hcomp
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 ≤ t - z.re := by have : z.re + 1 ≤ t := ht; linarith
      have hre_eq : (π * (z - (t : ℂ))).re = -(π * (t - z.re)) := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.re_ofReal_mul]; simp; ring
      have hsh_ge : Real.exp (π * (t - z.re)) / 4 ≤ ‖Complex.sinh (π * (z - (t : ℂ)))‖ := by
        have h1 := norm_sinh_ge_abs_sinh_re (π * (z - (t : ℂ)))
        rw [hre_eq, Real.sinh_neg, abs_neg, abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))] at h1
        exact (exp_div_four_le_sinh_of_ge_one (by nlinarith [Real.pi_gt_three])).trans h1
      have hsh2_ge : Real.exp (2 * π * (t - z.re)) / 16 ≤ ‖Complex.sinh (π * (z - (t : ℂ)))‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hsh_ge 2
        rw [div_pow, ← Real.exp_nat_mul] at hsq
        have heq : ((2 : ℕ) : ℝ) * (π * (t - z.re)) = 2 * π * (t - z.re) := by push_cast; ring
        rw [heq] at hsq; norm_num at hsq; exact hsq
      have hD_le : |stripDeficitBdy bt Δ t| ≤ C0 * (1 + |z.re| + (t - z.re)) := by
        refine (hlin t).trans ?_
        have habs_t : |t| ≤ |z.re| + (t - z.re) := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le z.re, le_abs_self z.re]
        nlinarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc |stripDeficitBdy bt Δ t| / ‖Complex.sinh (π * (z - (t : ℂ)))‖ ^ 2
          ≤ C0 * (1 + |z.re| + (t - z.re)) / (Real.exp (2 * π * (t - z.re)) / 16) :=
            div_le_div₀ (by positivity) hD_le (by positivity) hsh2_ge
        _ = 16 * C0 * (1 + |z.re| + (t - z.re)) * Real.exp (-(2 * π * (t - z.re))) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    have hL : IntegrableOn (fun t : ℝ =>
        ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) (Iic (z.re - 1)) := by
      have hdom : IntegrableOn (fun t : ℝ => 16 * C0 * (1 + |z.re| + (z.re - t)) * Real.exp (-(2 * π * (z.re - t))))
          (Iic (z.re - 1)) := by
        have hdom0 : IntegrableOn (fun u : ℝ => 16 * C0 * (1 + |z.re| + u) * Real.exp (-(2 * π * u))) (Ici 1) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(2 * π) * u)) (Ioi 1) :=
            integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1
          have h2 : IntegrableOn (fun u : ℝ => u * Real.exp (-(2 * π) * u)) (Ioi 1) := by
            have hd : IntegrableOn (fun u : ℝ => Real.exp (-π * u)) (Ioi 1) :=
              integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1
            refine (hd.const_mul (1 / π)).mono'
              ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
            refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
            have hu0 : 0 < u := by have : 1 < u := hu; linarith
            rw [Real.norm_of_nonneg (by positivity)]
            have hexp_le : π * u ≤ Real.exp (π * u) := by linarith [Real.add_one_le_exp (π * u)]
            have heq : Real.exp (-(2 * π) * u) = Real.exp (-π * u) / Real.exp (π * u) := by
              rw [← Real.exp_sub]; congr 1; ring
            rw [heq]
            have hpos : 0 < Real.exp (π * u) := Real.exp_pos _
            calc u * (Real.exp (-π * u) / Real.exp (π * u))
                = (π * u / Real.exp (π * u)) * (1 / π * Real.exp (-π * u)) := by
                  field_simp [Real.pi_pos.ne', hpos.ne']
              _ ≤ 1 * (1 / π * Real.exp (-π * u)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact (div_le_one hpos).mpr hexp_le
              _ = 1 / π * Real.exp (-π * u) := one_mul _
          have hsum : IntegrableOn (fun u : ℝ => 16 * C0 * ((1 + |z.re|) * Real.exp (-(2 * π) * u) +
              u * Real.exp (-(2 * π) * u))) (Ioi 1) :=
            ((h1.const_mul (1 + |z.re|)).add h2).const_mul (16 * C0)
          refine hsum.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
        have hcomp := integrableOn_comp_sub_left' (a := z.re) measurableSet_Ici hdom0
        have hpre : (fun t : ℝ => z.re - t) ⁻¹' Ici 1 = Iic (z.re - 1) := by
          ext t; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
        rwa [hpre] at hcomp
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 ≤ z.re - t := by have : t ≤ z.re - 1 := ht; linarith
      have hre_eq : (π * (z - (t : ℂ))).re = π * (z.re - t) := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.re_ofReal_mul]; simp
      have hsh_ge : Real.exp (π * (z.re - t)) / 4 ≤ ‖Complex.sinh (π * (z - (t : ℂ)))‖ := by
        have h1 := norm_sinh_ge_abs_sinh_re (π * (z - (t : ℂ)))
        rw [hre_eq, abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))] at h1
        exact (exp_div_four_le_sinh_of_ge_one (by nlinarith [Real.pi_gt_three])).trans h1
      have hsh2_ge : Real.exp (2 * π * (z.re - t)) / 16 ≤ ‖Complex.sinh (π * (z - (t : ℂ)))‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hsh_ge 2
        rw [div_pow, ← Real.exp_nat_mul] at hsq
        have heq : ((2 : ℕ) : ℝ) * (π * (z.re - t)) = 2 * π * (z.re - t) := by push_cast; ring
        rw [heq] at hsq; norm_num at hsq; exact hsq
      have hD_le : |stripDeficitBdy bt Δ t| ≤ C0 * (1 + |z.re| + (z.re - t)) := by
        refine (hlin t).trans ?_
        have habs_t : |t| ≤ |z.re| + (z.re - t) := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le z.re, le_abs_self z.re]
        nlinarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc |stripDeficitBdy bt Δ t| / ‖Complex.sinh (π * (z - (t : ℂ)))‖ ^ 2
          ≤ C0 * (1 + |z.re| + (z.re - t)) / (Real.exp (2 * π * (z.re - t)) / 16) :=
            div_le_div₀ (by positivity) hD_le (by positivity) hsh2_ge
        _ = 16 * C0 * (1 + |z.re| + (z.re - t)) * Real.exp (-(2 * π * (z.re - t))) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    have hM : IntegrableOn (fun t : ℝ =>
        ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2)
        (Icc (z.re - 1) (z.re + 1)) := by
      have hsh_lb : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (z.re - 1) (z.re + 1),
          m ≤ ‖Complex.sinh (π * (z - (t : ℂ))) ^ 2‖ := by
        have hc : ContinuousOn (fun t : ℝ => ‖Complex.sinh (π * (z - (t : ℂ))) ^ 2‖)
            (Icc (z.re - 1) (z.re + 1)) := by
          have : Continuous (fun t : ℝ => ‖Complex.sinh (π * (z - (t : ℂ))) ^ 2‖) := by fun_prop
          exact this.continuousOn
        obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn
          ⟨z.re, by constructor <;> linarith⟩ hc
        exact ⟨‖Complex.sinh (π * (z - (t0 : ℂ))) ^ 2‖,
          norm_pos_iff.mpr (pow_ne_zero 2 (hsh_ne t0)), fun t ht => hmin ht⟩
      obtain ⟨m, hm, hmin⟩ := hsh_lb
      set B : ℝ := C0 * (1 + |z.re| + 1) / m
      refine Measure.integrableOn_of_bounded (M := B) (by simp) hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      have habs_t : |t| ≤ |z.re| + 1 := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2, neg_abs_le z.re, le_abs_self z.re]
      exact div_le_div₀ (by positivity) ((hlin t).trans (by nlinarith)) hm (hmin t ht)
    have huniv : (univ : Set ℝ) = Iic (z.re - 1) ∪ Icc (z.re - 1) (z.re + 1) ∪ Ici (z.re + 1) := by
      ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
      rcases le_or_gt t (z.re - 1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt t (z.re + 1) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr h2.le
    rw [← integrableOn_univ, huniv]
    exact (hL.union hM).union hR
  -- Split `∫_ℝ = ∫_{Iic a} + ∫_{Ioi a}`
  have hsplit : ∫ t : ℝ, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2 =
      (∫ t in Iic a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) +
      (∫ t in Ioi a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) := by
    have hunion : (Iic a : Set ℝ) ∪ Ioi a = univ := Iic_union_Ioi
    have hdisj : Disjoint (Iic a) (Ioi a) := Iic_disjoint_Ioi le_rfl
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn]
  -- IBP on `Ioi a` using `F(t) = D(t) * (coth(π(z - t)) + 1)`
  let D' : ℝ → ℝ := fun t => π / 3 * (1 - t / Real.sqrt (t ^ 2 + Δ))
  let coth1 : ℝ → ℂ := fun t => Complex.cosh (π * (z - (t : ℂ))) / Complex.sinh (π * (z - (t : ℂ))) + 1
  let F : ℝ → ℂ := fun t => ((stripDeficitBdy bt Δ t : ℝ) : ℂ) * coth1 t
  have hF_deriv : ∀ t ∈ Ioi a,
      HasDerivAt F
        (((D' t : ℝ) : ℂ) * coth1 t +
          ((stripDeficitBdy bt Δ t : ℝ) : ℂ) * ((π : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2)) t := by
    intro t ht
    have hgt : bt < t := by have : a < t := ht; dsimp [a] at this; linarith
    have hD_d : HasDerivAt (fun x : ℝ => ((stripDeficitBdy bt Δ x : ℝ) : ℂ)) ((D' t : ℝ) : ℂ) t :=
      (hasDerivAt_stripDeficitBdy_of_gt hbt hΔ hgt).ofReal_comp
    have harg : HasDerivAt (fun x : ℝ => (π : ℂ) * (z - (x : ℂ))) (-(π : ℂ)) t := by
      have h1 : HasDerivAt (fun x : ℝ => z - (x : ℂ)) (-1) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub z
      simpa using h1.const_mul (π : ℂ)
    have hch_d : HasDerivAt (fun x : ℝ => Complex.cosh (π * (z - (x : ℂ))))
        (Complex.sinh (π * (z - (t : ℂ))) * -(π : ℂ)) t :=
      (Complex.hasDerivAt_cosh _).comp t harg
    have hsh_d : HasDerivAt (fun x : ℝ => Complex.sinh (π * (z - (x : ℂ))))
        (Complex.cosh (π * (z - (t : ℂ))) * -(π : ℂ)) t :=
      (Complex.hasDerivAt_sinh _).comp t harg
    have hcoth_d : HasDerivAt coth1 ((π : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) t := by
      have h1 := (hch_d.div hsh_d (hsh_ne t)).add_const (1 : ℂ)
      refine h1.congr_deriv ?_
      have hcs := cosh_sq_eq (π * (z - (t : ℂ)))
      field_simp [hsh_ne t]
      rw [hcs]; ring
    exact hD_d.mul hcoth_d
  have hF_cont : ContinuousWithinAt F (Ici a) a := by
    have hgt : bt < a := by dsimp [a]; linarith
    have hD_c : ContinuousAt (fun x : ℝ => ((stripDeficitBdy bt Δ x : ℝ) : ℂ)) a :=
      Complex.continuous_ofReal.continuousAt.comp
        (hasDerivAt_stripDeficitBdy_of_gt hbt hΔ hgt).continuousAt
    have hc_c : ContinuousAt coth1 a := by
      have h1 : ContinuousAt (fun x : ℝ => Complex.cosh (π * (z - (x : ℂ)))) a := by fun_prop
      have h2 : ContinuousAt (fun x : ℝ => Complex.sinh (π * (z - (x : ℂ)))) a := by fun_prop
      exact (h1.div h2 (hsh_ne a)).add continuousAt_const
    exact (hD_c.mul hc_c).continuousWithinAt
  have hF_top : Tendsto F atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max (z.re + 1) (z.re + Real.log (4 * C0 * (1 + |z.re| + 1) / ε + 1) / π + 1), fun t ht => ?_⟩
    have ht1 : z.re + 1 ≤ t := le_trans (le_max_left _ _) ht
    have hre_le : (π * (z - (t : ℂ))).re ≤ -1 := by
      have : (π * (z - (t : ℂ))).re = -(π * (t - z.re)) := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.re_ofReal_mul]; simp; ring
      rw [this]; nlinarith [Real.pi_gt_three]
    have hc_le := norm_coth_add_one_le_of_re_le_neg_one hre_le
    have hre_eq : 2 * (π * (z - (t : ℂ))).re = -(2 * π * (t - z.re)) := by
      rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
        Complex.re_ofReal_mul]; simp; ring
    rw [hre_eq] at hc_le
    have hu_pos : 0 < t - z.re := by linarith
    have habs_t : |t| ≤ |z.re| + (t - z.re) := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le z.re, le_abs_self z.re]
    have hD_le : |stripDeficitBdy bt Δ t| ≤ C0 * (1 + |z.re| + (t - z.re)) :=
      (hlin t).trans (by nlinarith)
    have h1 : (1 + |z.re| + (t - z.re)) * Real.exp (-(2 * π * (t - z.re))) ≤
        (1 + |z.re| + 1) * Real.exp (-(π * (t - z.re))) := by
      have hexp : t - z.re ≤ Real.exp (π * (t - z.re)) := by
        have h0 : π * (t - z.re) + 1 ≤ Real.exp (π * (t - z.re)) := Real.add_one_le_exp _
        nlinarith [Real.pi_gt_three]
      have hge1 : 1 ≤ Real.exp (π * (t - z.re)) := Real.one_le_exp (by positivity)
      have hmul : 1 + |z.re| + (t - z.re) ≤ (1 + |z.re| + 1) * Real.exp (π * (t - z.re)) := by
        nlinarith [abs_nonneg z.re]
      have hsplit_e : Real.exp (-(2 * π * (t - z.re))) =
          Real.exp (-(π * (t - z.re))) / Real.exp (π * (t - z.re)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hsplit_e]
      have hpos := Real.exp_pos (π * (t - z.re))
      calc (1 + |z.re| + (t - z.re)) * (Real.exp (-(π * (t - z.re))) / Real.exp (π * (t - z.re)))
          = ((1 + |z.re| + (t - z.re)) / Real.exp (π * (t - z.re))) * Real.exp (-(π * (t - z.re))) := by ring
        _ ≤ (1 + |z.re| + 1) * Real.exp (-(π * (t - z.re))) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact (div_le_iff₀ hpos).mpr hmul
    rw [dist_zero_right]
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlog_gt : Real.log (4 * C0 * (1 + |z.re| + 1) / ε + 1) < π * (t - z.re) := by
      have ht2 := le_trans (le_max_right _ _) ht
      have hpi := Real.pi_pos
      have : Real.log (4 * C0 * (1 + |z.re| + 1) / ε + 1) / π < t - z.re := by linarith
      have := (div_lt_iff₀ hpi).mp this
      linarith
    have hexp_gt : 4 * C0 * (1 + |z.re| + 1) / ε + 1 < Real.exp (π * (t - z.re)) := by
      have hpos : 0 < 4 * C0 * (1 + |z.re| + 1) / ε + 1 := by positivity
      rwa [← Real.log_lt_iff_lt_exp hpos]
    calc |stripDeficitBdy bt Δ t| * ‖coth1 t‖
        ≤ (C0 * (1 + |z.re| + (t - z.re))) * (4 * Real.exp (-(2 * π * (t - z.re)))) :=
          mul_le_mul hD_le hc_le (norm_nonneg _) (by positivity)
      _ = 4 * C0 * ((1 + |z.re| + (t - z.re)) * Real.exp (-(2 * π * (t - z.re)))) := by ring
      _ ≤ 4 * C0 * ((1 + |z.re| + 1) * Real.exp (-(π * (t - z.re)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * C0 * (1 + |z.re| + 1) / Real.exp (π * (t - z.re)) := by
          rw [Real.exp_neg]; ring
      _ < ε := by
          rw [div_lt_iff₀ (Real.exp_pos _)]
          have : 4 * C0 * (1 + |z.re| + 1) / ε < Real.exp (π * (t - z.re)) := by linarith
          have := (div_lt_iff₀ hε).mp this
          linarith
  have hD'_int : IntegrableOn (fun t : ℝ => ((D' t : ℝ) : ℂ) * coth1 t) (Ioi a) := by
    have hcont : ContinuousOn (fun t : ℝ => ((D' t : ℝ) : ℂ) * coth1 t) (Ioi a) := by
      intro t ht
      have ht_pos : 0 < t := by have : a < t := ht; dsimp [a] at this; linarith
      have hD'_c : ContinuousAt D' t := by
        dsimp [D']
        have hsq : t ^ 2 + Δ ≠ 0 := by positivity
        have hsr : Real.sqrt (t ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have h1 : ContinuousAt (fun x : ℝ => Real.sqrt (x ^ 2 + Δ)) t := by fun_prop
        exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.div h1 hsr))
      have hc_c : ContinuousAt coth1 t := by
        have h1 : ContinuousAt (fun x : ℝ => Complex.cosh (π * (z - (x : ℂ)))) t := by fun_prop
        have h2 : ContinuousAt (fun x : ℝ => Complex.sinh (π * (z - (x : ℂ)))) t := by fun_prop
        exact (h1.div h2 (hsh_ne t)).add continuousAt_const
      exact ((Complex.continuous_ofReal.continuousAt.comp hD'_c).mul hc_c).continuousWithinAt
    have hsplit_a : Ioi a = Ioc a (z.re + 1) ∪ Ioi (z.re + 1) := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro h; rcases le_or_gt t (z.re + 1) with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1
      · rintro (⟨h1, _⟩ | h2); exact h1; dsimp [a]; linarith
    rw [hsplit_a]
    refine IntegrableOn.union ?_ ?_
    · have hcont_Icc : ContinuousOn (fun t : ℝ => ((D' t : ℝ) : ℂ) * coth1 t) (Icc a (z.re + 1)) := by
        intro t ht
        have ht_pos : 0 < t := by have : a ≤ t := ht.1; dsimp [a] at this; linarith
        have hD'_c : ContinuousAt D' t := by
          dsimp [D']
          have hsr : Real.sqrt (t ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have h1 : ContinuousAt (fun x : ℝ => Real.sqrt (x ^ 2 + Δ)) t := by fun_prop
          exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.div h1 hsr))
        have hc_c : ContinuousAt coth1 t := by
          have h1 : ContinuousAt (fun x : ℝ => Complex.cosh (π * (z - (x : ℂ)))) t := by fun_prop
          have h2 : ContinuousAt (fun x : ℝ => Complex.sinh (π * (z - (x : ℂ)))) t := by fun_prop
          exact (h1.div h2 (hsh_ne t)).add continuousAt_const
        exact ((Complex.continuous_ofReal.continuousAt.comp hD'_c).mul hc_c).continuousWithinAt
      exact (hcont_Icc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have hdom : IntegrableOn (fun t : ℝ => (4 * π / 3) * Real.exp (-(2 * π * (t - z.re)))) (Ioi (z.re + 1)) := by
        have h0 : IntegrableOn (fun u : ℝ => (4 * π / 3) * Real.exp (-(2 * π) * u)) (Ioi 1) :=
          (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1).const_mul (4 * π / 3)
        have hcomp := integrableOn_comp_sub_right' (a := z.re) measurableSet_Ioi h0
        have hpre : (fun t : ℝ => t - z.re) ⁻¹' Ioi 1 = Ioi (z.re + 1) := by
          ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
        rw [hpre] at hcomp
        refine hcomp.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
      have hcont_sub : ContinuousOn (fun t : ℝ => ((D' t : ℝ) : ℂ) * coth1 t) (Ioi (z.re + 1)) :=
        hcont.mono fun t ht => by
          have ht' : z.re + 1 < t := ht
          show a < t
          dsimp [a]; linarith [hzre]
      refine hdom.mono' (hcont_sub.aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht_pos : 0 < t := by have : z.re + 1 < t := ht; linarith
      have hre_le : (π * (z - (t : ℂ))).re ≤ -1 := by
        have hre_v : (π * (z - (t : ℂ))).re = -(π * (t - z.re)) := by
          rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
            Complex.re_ofReal_mul]; simp; ring
        have hgt : z.re + 1 < t := ht
        rw [hre_v]; nlinarith [Real.pi_gt_three]
      have hc_le := norm_coth_add_one_le_of_re_le_neg_one hre_le
      have hre_eq : 2 * (π * (z - (t : ℂ))).re = -(2 * π * (t - z.re)) := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.re_ofReal_mul]; simp; ring
      rw [hre_eq] at hc_le
      have hD'_nn : 0 ≤ D' t := by
        dsimp [D']
        have hle : t ≤ Real.sqrt (t ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
        have hdiv : t / Real.sqrt (t ^ 2 + Δ) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hle
        nlinarith [Real.pi_pos]
      have hD'_le : D' t ≤ π / 3 := by
        dsimp [D']
        have hpos : 0 ≤ t / Real.sqrt (t ^ 2 + Δ) := div_nonneg ht_pos.le (Real.sqrt_nonneg _)
        nlinarith [Real.pi_pos]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD'_nn]
      calc D' t * ‖coth1 t‖ ≤ (π / 3) * (4 * Real.exp (-(2 * π * (t - z.re)))) :=
            mul_le_mul hD'_le hc_le (norm_nonneg _) (by positivity)
        _ = (4 * π / 3) * Real.exp (-(2 * π * (t - z.re))) := by ring
  have hterm2_int : IntegrableOn (fun t : ℝ =>
      ((stripDeficitBdy bt Δ t : ℝ) : ℂ) * ((π : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2)) (Ioi a) := by
    have h1 : IntegrableOn (fun t : ℝ => (π : ℂ) *
        (((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2)) (Ioi a) :=
      hint_full.integrableOn.const_mul (π : ℂ)
    refine h1.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv (hD'_int.add hterm2_int) hF_top
  rw [integral_add hD'_int hterm2_int, zero_sub] at hibp
  have hR_eval : -(π : ℂ) * Complex.I *
      ∫ t in Ioi a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2 =
      Complex.I * F a + Complex.I * ∫ t in Ioi a, ((D' t : ℝ) : ℂ) * coth1 t := by
    have hpi_pull : ∫ t in Ioi a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) *
        ((π : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2) =
        (π : ℂ) * ∫ t in Ioi a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hpi_pull] at hibp
    linear_combination -Complex.I * hibp
  -- Take real parts
  have hR_int_nn : 0 ≤ (Complex.I * ∫ t in Ioi a, ((D' t : ℝ) : ℂ) * coth1 t).re := by
    have hpull : Complex.I * ∫ t in Ioi a, ((D' t : ℝ) : ℂ) * coth1 t =
        ∫ t in Ioi a, Complex.I * (((D' t : ℝ) : ℂ) * coth1 t) := (integral_const_mul _ _).symm
    have hre_int : (∫ t in Ioi a, Complex.I * (((D' t : ℝ) : ℂ) * coth1 t)).re =
        ∫ t in Ioi a, (Complex.I * (((D' t : ℝ) : ℂ) * coth1 t)).re := by
      simpa using (Complex.reCLM.integral_comp_comm (hD'_int.const_mul Complex.I)).symm
    rw [hpull, hre_int]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := by have : a < t := ht; dsimp [a] at this; linarith
    have hD'_nn : 0 ≤ D' t := by
      dsimp [D']
      have hle : t ≤ Real.sqrt (t ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
      have hdiv : t / Real.sqrt (t ^ 2 + Δ) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hle
      nlinarith [Real.pi_pos]
    have hre_mul : (Complex.I * (((D' t : ℝ) : ℂ) * coth1 t)).re =
        D' t * (Complex.I * coth1 t).re := by
      rw [show Complex.I * (((D' t : ℝ) : ℂ) * coth1 t) = ((D' t : ℝ) : ℂ) * (Complex.I * coth1 t) by ring,
        Complex.re_ofReal_mul]
    rw [hre_mul]
    refine mul_nonneg hD'_nn (le_of_lt (re_I_mul_coth_add_one_pos ?_ ?_))
    · have : (π * (z - (t : ℂ))).im = π * z.im := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.im_ofReal_mul]; simp
      rw [this]; exact hz_im1
    · have : (π * (z - (t : ℂ))).im = π * z.im := by
        rw [show (π : ℂ) * (z - (t : ℂ)) = ((π : ℝ) : ℂ) * (z - (t : ℂ)) from rfl,
          Complex.im_ofReal_mul]; simp
      rw [this]; exact hz_im2
  have hFa_bd : -(4 * |stripDeficitBdy bt Δ a|) ≤ (Complex.I * F a).re := by
    have hre_ge : 1 ≤ (π * (z - (a : ℂ))).re := by
      have : (π * (z - (a : ℂ))).re = π * (z.re - a) := by
        rw [show (π : ℂ) * (z - (a : ℂ)) = ((π : ℝ) : ℂ) * (z - (a : ℂ)) from rfl,
          Complex.re_ofReal_mul]; simp
      rw [this]; dsimp [a]; nlinarith [Real.pi_gt_three]
    have hc_le := norm_coth_add_one_le_of_re_ge_one hre_ge
    have hnorm : ‖Complex.I * F a‖ ≤ 4 * |stripDeficitBdy bt Δ a| := by
      dsimp [F]
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (stripDeficitBdy bt Δ a)]
    linarith [neg_abs_le (Complex.I * F a).re, Complex.abs_re_le_norm (Complex.I * F a)]
  have hL_bd : -C_L ≤ (-(π : ℂ) * Complex.I *
      ∫ t in Iic a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2).re := by
    have h1 := hCL z hz hzre
    have h2 := Complex.abs_re_le_norm (-(π : ℂ) * Complex.I *
      ∫ t in Iic a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2)
    have h3 := neg_abs_le (-(π : ℂ) * Complex.I *
      ∫ t in Iic a, ((stripDeficitBdy bt Δ t : ℝ) : ℂ) / Complex.sinh (π * (z - (t : ℂ))) ^ 2).re
    linarith
  have hre_eq := congrArg Complex.re heq_d
  rw [hsplit, mul_add, hR_eval, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at hre_eq
  have hIz_re : (((4 * π / 3 : ℝ) : ℂ) * Complex.I * z).re = -(4 * π / 3) * z.im := by
    simp [Complex.mul_re]
  rw [Complex.ofReal_re, hIz_re] at hre_eq
  have hlin_bd : (2 * π / 3 : ℝ) + -(4 * π / 3) * z.im ≤ 2 * π / 3 := by
    nlinarith [Real.pi_pos, hz.1]
  dsimp [C]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.halfPlane_norm_poissonJensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfPlane_norm_poissonJensen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.halfStrip_re_le_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfStrip_re_le_poisson

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.deriv_uOrigB_far_strip_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_uOrigB_far_strip_lower_bound

end FormalResearch.ModularBootstrap.Spin.SpinZ
