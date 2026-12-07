module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPair

/-!
# `ctu:tip-kernel` (3): size facts about the Airy window kernel (piece 3a)

With `k = airyWindowKernel` (`k(v) = Re f_*(-v)`, `μ(t) dt = k(κ t) d(κ t)`):
`kernel_env`: `|k(v)| ≤ F (1 + |v|)^{-3/2}` for all real `v`;
`kernel_lobe_moment`: `∫_{a'}^{b'} (|v| + 1)² |k(v)| dv ≤ L` for `b' ≤ 1`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Kernel

open UpperA5WindowAiry UpperA5WindowFinitePart FormalResearch.Special UpperDesign

lemma continuous_kernel : Continuous airyWindowKernel :=
  Complex.continuous_re.comp
    (UpperE8.fAiry_differentiable.continuous.comp (Complex.continuous_ofReal.comp continuous_neg))

/-- The envelope `|k(v)| ≤ F (1 + |v|)^{-3/2}`. -/
theorem kernel_env : ∃ F : ℝ, 0 ≤ F ∧ ∀ v : ℝ, |airyWindowKernel v| ≤ F * (1 + |v|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨F, hF, hb⟩ := UpperE8.fAiry_env
  refine ⟨F, hF, fun v => ?_⟩
  have h1 := hb ((-v : ℝ) : ℂ)
  have he := airyEnv_ofReal_le_one (-v)
  have hn : ‖((-v : ℝ) : ℂ)‖ = |v| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [hn] at h1
  have hp : 0 ≤ F * (1 + |v|) ^ (-(3 / 2) : ℝ) := by positivity
  calc |airyWindowKernel v| ≤ ‖fAiry ((-v : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ F * (1 + |v|) ^ (-(3 / 2) : ℝ) * airyEnv ((-v : ℝ) : ℂ) := h1
    _ ≤ F * (1 + |v|) ^ (-(3 / 2) : ℝ) * 1 := mul_le_mul_of_nonneg_left he hp
    _ = _ := mul_one _

/-- `k` is integrable on `ℝ`. -/
theorem kernel_integrable : Integrable airyWindowKernel := by
  have hfi : Integrable (fun u : ℝ => (fAiry (u : ℂ)).re) := UpperE8.fAiry_integral_zero.1.re
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hfi
  exact this

/-- The weighted moment `(|v| + 1)² |k(v)|` is integrable on `(-∞, 1)`. -/
theorem kernel_lobe_integrable : IntegrableOn (fun v : ℝ => (|v| + 1) ^ 2 * |airyWindowKernel v|) (Iio 1) := by
  have h0 : IntegrableOn (fun v : ℝ => (|v| + 1) ^ 2 * |airyWindowKernel v|) (Iio 0) := by
    have hk := kernel_integrable.norm.integrableOn (s := Iio (0 : ℝ))
    have hm := window_kernel_negative_moment
    refine ((hk.const_mul 2).add (hm.const_mul 2)).mono' ?_ ?_
    · exact (((continuous_abs.add continuous_const).pow 2).mul (continuous_kernel.abs)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall fun v hv => ?_)
      have hv0 : v < 0 := hv
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_neg hv0]
      have : (-v + 1) ^ 2 ≤ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (-v - 1)]
      have hn : 0 ≤ |airyWindowKernel v| := abs_nonneg _
      simp only [Real.norm_eq_abs, Pi.add_apply]
      nlinarith only [this, hn]
  have h1 : IntegrableOn (fun v : ℝ => (|v| + 1) ^ 2 * |airyWindowKernel v|) (Icc 0 1) :=
    (((continuous_abs.add continuous_const).pow 2).mul (continuous_kernel.abs)).continuousOn.integrableOn_Icc
  have h1' : IntegrableOn (fun v : ℝ => (|v| + 1) ^ 2 * |airyWindowKernel v|) (Ico 0 1) := h1.mono_set Ico_subset_Icc_self
  have := h0.union h1'
  rwa [Iio_union_Ico_eq_Iio (by norm_num)] at this

/-- The lobe moment `∫_{a'}^{b'} (|v| + 1)² |k(v)| dv ≤ L` for `a' ≤ b' ≤ 1`. -/
theorem kernel_lobe_moment : ∃ L : ℝ, 0 ≤ L ∧ ∀ a' b' : ℝ, a' ≤ b' → b' ≤ 1 →
    ∫ v in a'..b', (|v| + 1) ^ 2 * |airyWindowKernel v| ≤ L := by
  have hi : IntegrableOn (fun v : ℝ => (|v| + 1) ^ 2 * |airyWindowKernel v|) (Iic 1) :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr kernel_lobe_integrable
  have hnn : ∀ v : ℝ, 0 ≤ (|v| + 1) ^ 2 * |airyWindowKernel v| := fun v => by positivity
  refine ⟨∫ v in Iic (1 : ℝ), (|v| + 1) ^ 2 * |airyWindowKernel v|,
    setIntegral_nonneg measurableSet_Iic (fun v _ => hnn v), fun a' b' hab hb => ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hi (Eventually.of_forall hnn)
    (Eventually.of_forall (fun v hv => (Iic_subset_Iic.mpr hb) hv.2) |> fun h => h.mono (fun v hv => hv) )

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Kernel.kernel_lobe_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_lobe_moment

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Kernel
