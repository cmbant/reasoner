module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Airy kernel paired with a Taylor expansion at the shifted origin. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart

open UpperA5WindowAiry UpperDesign FormalResearch.Special

private theorem continuous_airy_kernel : Continuous airyWindowKernel :=
  Complex.continuous_re.comp
    (UpperE8.fAiry_differentiable.continuous.comp (Complex.continuous_ofReal.comp continuous_neg))

/-- The fixed lobe moment used to bound a quadratic amplitude remainder. -/
theorem window_kernel_negative_moment :
    IntegrableOn (fun v : ℝ => v ^ 2 * |airyWindowKernel v|) (Iio 0) := by
  let f (u : ℝ) := u ^ 2 * |(fAiry (u : ℂ)).re|
  have hf : Continuous f := (continuous_id.pow 2).mul
    (Complex.continuous_re.comp (UpperE8.fAiry_differentiable.continuous.comp Complex.continuous_ofReal)).abs
  have hi0 : IntegrableOn f (Ioc 0 10) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hf.intervalIntegrable _ _)
  have hex : IntegrableOn (fun u : ℝ => u ^ (2 : ℝ) * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)))
      (Ioi 0) := by
    simpa only [neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 3 / 2) (b := 4 / 3)
        (by norm_num) (by norm_num) (by norm_num))
  have hi1 : IntegrableOn f (Ioi 10) := by
    apply ((hex.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul 9).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 10 ≤ u := hu.le
    change ‖f u‖ ≤ 9 * (u ^ (2 : ℝ) * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)))
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f u by dsimp only [f]; positivity)]
    dsimp only [f]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (UpperE8.fAiry_pos_le hu0) (sq_nonneg u)).trans_eq (by ring)
  have hi := hi0.union hi1
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 10)] at hi
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Ioi 0)
  have hpre : (fun u : ℝ => -u) ⁻¹' Ioi 0 = Iio 0 := by ext u; simp
  rw [hpre] at hmp
  simpa only [Function.comp_def, f, neg_sq, airyWindowKernel] using hmp.mpr hi

/-- The canonical positive-cutoff finite part of the two-term Airy density.
The affine terms are integrated explicitly and the remaining integral
converges at zero for a quadratic Taylor remainder. -/
noncomputable def airyWindowFinitePart (A : ℝ → ℝ) (A₀ A₁ S : ℝ) : ℝ :=
  A₀ * (-(1 / π * S ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (3 * π) * S ^ (-(3 / 2) : ℝ))) +
    A₁ * (√S / π - (-airyZero 1) / π * S ^ (-(1 / 2) : ℝ)) +
    ∫ v in (0 : ℝ)..S, (A v - A₀ - A₁ * v) * airyWindowDensity v

noncomputable def windowAffinePrimitive (A₀ A₁ v : ℝ) : ℝ :=
  A₀ * (-(1 / π * v ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (3 * π) * v ^ (-(3 / 2) : ℝ))) +
    A₁ * (√v / π - (-airyZero 1) / π * v ^ (-(1 / 2) : ℝ))

private theorem window_affine_primitive_deriv (A₀ A₁ : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (windowAffinePrimitive A₀ A₁) ((A₀ + A₁ * v) * airyWindowDensity v) v := by
  have h (p : ℝ) := Real.hasDerivAt_rpow_const (x := v) (p := p) (Or.inl hv.ne')
  have h₁ := (h (-(1 / 2))).const_mul (1 / π)
  have h₃ := (h (-(3 / 2))).const_mul ((-airyZero 1) / (3 * π))
  have h₅ := ((hasDerivAt_id v).sqrt hv.ne').div_const π
  have h₇ := (h (-(1 / 2))).const_mul ((-airyZero 1) / π)
  have hdiff := ((h₁.add h₃).neg.const_mul A₀).add ((h₅.sub h₇).const_mul A₁)
  change HasDerivAt (windowAffinePrimitive A₀ A₁) _ v at hdiff
  refine hdiff.congr_deriv ?_
  simp only [id_eq, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num,
    show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num, airyWindowDensity]
  have hs : (2 * √v)⁻¹ = v ^ (-(1 / 2) : ℝ) / 2 := by
    rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
    ring
  rw [one_div (2 * √v), hs]
  have e1 : v ^ (-(1 / 2) : ℝ) = v * v ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hv.le (by norm_num)]; norm_num
  have e2 : v ^ (-(3 / 2) : ℝ) = v * v ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hv.le (by norm_num)]; norm_num
  rw [e1, e2]
  ring

/-- The regularized integral at an arbitrary positive cutoff tends to the
finite-part expression as the lower cutoff goes to zero from the right. -/
theorem airy_window_finite_part_is_limit {A : ℝ → ℝ} {A₀ A₁ S : ℝ} (hS : 0 < S)
    (hR : IntervalIntegrable (fun v => (A v - A₀ - A₁ * v) * airyWindowDensity v) volume 0 S) :
    Tendsto (fun s => (∫ v in s..S, A v * airyWindowDensity v) + windowAffinePrimitive A₀ A₁ s)
      (𝓝[>] 0) (𝓝 (airyWindowFinitePart A A₀ A₁ S)) := by
  let R (v : ℝ) := (A v - A₀ - A₁ * v) * airyWindowDensity v
  have hR' : IntervalIntegrable R volume 0 S := hR
  have hcont := continuousOn_primitive_interval' hR' (a := (0 : ℝ)) left_mem_uIcc
  have hlimit := (hcont 0 (show (0 : ℝ) ∈ uIcc 0 S from left_mem_uIcc)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
      rw [uIcc_of_le hS.le]
      exact Icc_mem_nhdsGT hS)))
  have hlim0 : Tendsto (fun s => ∫ v in (0 : ℝ)..s, R v) (𝓝[>] 0) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using hlimit
  have htarget := ((tendsto_const_nhds (x := airyWindowFinitePart A A₀ A₁ S)).sub hlim0).congr (fun _ => rfl)
  rw [sub_zero] at htarget
  apply htarget.congr'
  filter_upwards [Icc_mem_nhdsGT hS, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs hs0
  have hs0' : 0 < s := hs0
  have hR0 : IntervalIntegrable R volume 0 s := hR'.mono_set (by
    rw [uIcc_of_le hs.1, uIcc_of_le hS.le]
    exact Icc_subset_Icc_right hs.2)
  have hRs : IntervalIntegrable R volume s S := hR'.mono_set (by
    rw [uIcc_of_le hs.2, uIcc_of_le hS.le]
    exact Icc_subset_Icc_left hs.1)
  have hpoly : IntervalIntegrable (fun v => (A₀ + A₁ * v) * airyWindowDensity v) volume s S := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs.2
    apply (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.mul
    intro v hv
    have hv0 := hs0'.trans_le hv.1
    unfold airyWindowDensity
    exact (((Real.continuousAt_rpow_const v _ (Or.inl hv0.ne')).const_mul _).add
      ((Real.continuousAt_rpow_const v _ (Or.inl hv0.ne')).const_mul _)).continuousWithinAt
  have hpolyInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := windowAffinePrimitive A₀ A₁)
    (fun v hv => window_affine_primitive_deriv A₀ A₁ (hs0'.trans_le ((uIcc_of_le hs.2 ▸ hv).1))) hpoly
  have hsplit : (∫ v in s..S, A v * airyWindowDensity v) =
      (∫ v in s..S, (A₀ + A₁ * v) * airyWindowDensity v) + ∫ v in s..S, R v := by
    rw [← intervalIntegral.integral_add hpoly hRs]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only [R]
    ring
  rw [hsplit, hpolyInt, airyWindowFinitePart, ← integral_add_adjacent_intervals hR0 hRs]
  unfold windowAffinePrimitive
  dsimp only [R]
  ring

/-- Pair the Airy kernel with a smooth amplitude. The formula retains the
exact lower-endpoint primitives so it also applies to a finite lobe. -/
theorem weighted_window_finite_part :
    ∃ K : ℝ, 0 < K ∧ ∀ {a S B A₀ A₁ : ℝ} {A A' : ℝ → ℝ}, a ≤ 0 → 10 ≤ S → 0 ≤ B →
      (∀ v ∈ Icc a S, HasDerivAt A (A' v) v) → ContinuousOn A' (Icc 0 S) →
      (∀ v ∈ Icc a S, |A v - A₀ - A₁ * v| ≤ B * v ^ 2) →
      (∀ v ∈ Icc 0 S, |A' v - A₁| ≤ B * v) →
      |(∫ v in a..S, A v * airyWindowKernel v) + A₀ * airyWindowMass a +
        A₁ * airyWindowFirstMoment a - airyWindowFinitePart A A₀ A₁ S| ≤
        K * (B * (1 + Real.log S) + |A₀| * S ^ (-2 : ℝ) + |A₁| / S) := by
  obtain ⟨C, hC, hprim⟩ := airy_window_primitive_estimates
  obtain ⟨D, hD, hpos⟩ := weighted_remainder_at_positive_cutoff
  let G (v : ℝ) := v ^ 2 * |airyWindowKernel v|
  let L : ℝ := ∫ v in Iio (0 : ℝ), G v
  have hL : 0 ≤ L := setIntegral_nonneg measurableSet_Iio (fun _ _ => by dsimp only [G]; positivity)
  refine ⟨C + D + L, by positivity, ?_⟩
  intro a S B A₀ A₁ A A' ha hS hB hA hA' hval hder
  have hS0 : 0 ≤ S := by linarith only [hS]
  let R (v : ℝ) := A v - A₀ - A₁ * v
  have hdiff (v : ℝ) (hv : v ∈ Icc a S) : HasDerivAt R (A' v - A₁) v := by
    exact ((hA v hv).sub_const A₀).sub (((hasDerivAt_id v).const_mul A₁).congr_deriv (mul_one _))
  have hpos' := hpos (f := R) (f' := fun v => A' v - A₁) hS hB
    (fun v hv => hdiff v ⟨ha.trans hv.1, hv.2⟩) (hA'.sub continuousOn_const)
    (fun v hv => ⟨hval v ⟨ha.trans hv.1, hv.2⟩, hder v hv⟩)
  have hcR : ContinuousOn R (Icc a S) := fun v hv => (hdiff v hv).continuousAt.continuousWithinAt
  have hRi₀ : IntervalIntegrable (fun v => R v * airyWindowKernel v) volume a 0 := by
    exact ((hcR.mono (Icc_subset_Icc_right hS0)).mul
      continuous_airy_kernel.continuousOn).intervalIntegrable_of_Icc ha
  have hRi₁ : IntervalIntegrable (fun v => R v * airyWindowKernel v) volume 0 S := by
    exact ((hcR.mono (Icc_subset_Icc_left ha)).mul
      continuous_airy_kernel.continuousOn).intervalIntegrable_of_Icc hS0
  have hneg : |∫ v in a..(0 : ℝ), R v * airyWindowKernel v| ≤ B * L := by
    rw [intervalIntegral.integral_of_le ha]
    have hzero : ∫ v in Ioc a (0 : ℝ), R v * airyWindowKernel v =
        ∫ v in Ioo a (0 : ℝ), R v * airyWindowKernel v := integral_Ioc_eq_integral_Ioo
    rw [hzero]
    have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hRi₀).mono_set Ioo_subset_Ioc_self
    have hGi := window_kernel_negative_moment.mono_set (Ioo_subset_Iio_self (a := a) (b := 0))
    calc
      _ ≤ ∫ v in Ioo a (0 : ℝ), |R v * airyWindowKernel v| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioo a 0))
          (fun v => R v * airyWindowKernel v)
      _ ≤ ∫ v in Ioo a (0 : ℝ), B * G v :=
        setIntegral_mono_on hi.abs (hGi.const_mul B) measurableSet_Ioo (fun v hv => by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (hval v ⟨hv.1.le, hv.2.le.trans hS0⟩)
            (abs_nonneg _)).trans_eq (mul_assoc _ _ _))
      _ ≤ B * L := by
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set window_kernel_negative_moment
            (Filter.Eventually.of_forall (fun v => show 0 ≤ G v by dsimp only [G]; positivity))
            Ioo_subset_Iio_self.eventuallySubset) hB
  have hK : IntervalIntegrable airyWindowKernel volume a S :=
    continuous_airy_kernel.intervalIntegrable a S
  have hKv : IntervalIntegrable (fun v => v * airyWindowKernel v) volume a S :=
    (continuous_id.mul continuous_airy_kernel).intervalIntegrable a S
  have hmass := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_airyWindowMass v) hK
  have hmoment := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_airyWindowFirstMoment v) hKv
  have hsplit : (∫ v in a..S, A v * airyWindowKernel v) =
      A₀ * (airyWindowMass S - airyWindowMass a) +
        A₁ * (airyWindowFirstMoment S - airyWindowFirstMoment a) +
        (∫ v in a..(0 : ℝ), R v * airyWindowKernel v) + ∫ v in (0 : ℝ)..S, R v * airyWindowKernel v := by
    simp_rw [show ∀ v, A v * airyWindowKernel v =
      (A₀ * airyWindowKernel v + A₁ * (v * airyWindowKernel v)) + R v * airyWindowKernel v by
        intro v; dsimp only [R]; ring]
    rw [intervalIntegral.integral_add ((hK.const_mul _).add (hKv.const_mul _)) (hRi₀.trans hRi₁),
      intervalIntegral.integral_add (hK.const_mul A₀) (hKv.const_mul A₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmass, hmoment,
      ← integral_add_adjacent_intervals hRi₀ hRi₁]
    ring
  obtain ⟨hm, he⟩ := hprim S hS
  rw [hsplit, airyWindowFinitePart]
  let E₀ := airyWindowMass S + (1 / π * S ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (3 * π) * S ^ (-(3 / 2) : ℝ))
  let E₁ := airyWindowFirstMoment S - (√S / π - (-airyZero 1) / π * S ^ (-(1 / 2) : ℝ))
  convert_to |(A₀ * E₀ + A₁ * E₁) + ((∫ v in a..(0 : ℝ), R v * airyWindowKernel v) +
      ((∫ v in (0 : ℝ)..S, R v * airyWindowKernel v) - ∫ v in (0 : ℝ)..S, R v * airyWindowDensity v))| ≤ _
  · dsimp only [E₀, E₁, R]
    ring
  have hm' : |A₀ * E₀| ≤ |A₀| * (C * S ^ (-2 : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg A₀)
  have he' : |A₁ * E₁| ≤ |A₁| * (C / S) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg A₁)
  have h := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hm' he'))
    ((abs_add_le _ _).trans (add_le_add hneg hpos')))
  refine h.trans ?_
  have hlog : 0 ≤ Real.log S := Real.log_nonneg (by linarith only [hS])
  have hSm : 0 ≤ |A₀| * S ^ (-2 : ℝ) := by positivity
  have hSe : 0 ≤ |A₁| / S := by positivity
  have hBL : B * L ≤ L * (B * (1 + Real.log S)) := by
    rw [mul_comm B L]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hB (by linarith only [hlog])) hL
  calc
    _ ≤ C * (|A₀| * S ^ (-2 : ℝ) + |A₁| / S) + (D + L) * (B * (1 + Real.log S)) := by
      simp only [div_eq_mul_inv] at hBL ⊢
      linarith only [hBL]
    _ ≤ _ := by
      have h0 : 0 ≤ (D + L) * (|A₀| * S ^ (-2 : ℝ) + |A₁| / S) := mul_nonneg (by positivity) (add_nonneg hSm hSe)
      have h1 : 0 ≤ C * (B * (1 + Real.log S)) := by positivity
      linarith only [h0, h1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart.window_kernel_negative_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_kernel_negative_moment

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart.weighted_window_finite_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_window_finite_part

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart.airy_window_finite_part_is_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_window_finite_part_is_limit

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFinitePart
