module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8FTail
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailInt

/-! The constant and linear Airy moments and the regularized primitive for C14 (b). -/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry

open FormalResearch.Special UpperDesign

noncomputable def airyWindowKernel (v : ℝ) : ℝ := (fAiry ((-v : ℝ) : ℂ)).re

noncomputable def airyWindowMass (v : ℝ) : ℝ := ∫ u in Ioi (-v), (fAiry (u : ℂ)).re

noncomputable def airyWindowFirstMoment (v : ℝ) : ℝ := airyEnergy v + (-airyZero 1) * airyWindowMass v

private theorem continuous_kernel : Continuous airyWindowKernel :=
  Complex.continuous_re.comp
    (UpperE8.fAiry_differentiable.continuous.comp (Complex.continuous_ofReal.comp continuous_neg))

theorem hasDerivAt_airyWindowMass (v : ℝ) : HasDerivAt airyWindowMass (airyWindowKernel v) v := by
  have hfi : Integrable (fun u : ℝ => (fAiry (u : ℂ)).re) := UpperE8.fAiry_integral_zero.1.re
  have h : (fun w : ℝ => ∫ u in (0 : ℝ)..w, airyWindowKernel u) =
      fun w => airyWindowMass w - airyWindowMass 0 := by
    funext w
    unfold airyWindowKernel airyWindowMass
    rw [intervalIntegral.integral_comp_neg (f := fun u : ℝ => (fAiry (u : ℂ)).re)]
    have hadd := intervalIntegral.integral_interval_add_Ioi (a := -w) (b := -0)
      hfi.integrableOn hfi.integrableOn
    linarith only [hadd]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (continuous_kernel.intervalIntegrable 0 v)
    continuous_kernel.stronglyMeasurable.stronglyMeasurableAtFilter continuous_kernel.continuousAt
  rw [h] at hd
  convert hd.add_const (airyWindowMass 0) using 1
  funext w
  exact (sub_add_cancel _ _).symm

theorem hasDerivAt_airyWindowFirstMoment (v : ℝ) :
    HasDerivAt airyWindowFirstMoment (v * airyWindowKernel v) v := by
  have he : airyAi (-v) ^ 2 + (-airyZero 1) * airyWindowKernel v = v * airyWindowKernel v := by
    rw [airyWindowKernel, UpperE8.fAiry_ofReal, Complex.ofReal_re]
    by_cases hz : airyZero 1 - -v = 0
    · have ha : -v = airyZero 1 := by linarith only [hz]
      rw [ha, airyAi_airyZero]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero, add_zero]
    · field_simp
      ring
  exact he ▸ (hasDerivAt_airyEnergy v).add ((hasDerivAt_airyWindowMass v).const_mul _)

/-- The Airy mass and first moment at a positive cutoff. The moment is an
energy term plus a multiple of the mass, so it needs no separate oscillatory
integral estimate. -/
theorem airy_window_primitive_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S →
      |airyWindowMass S + (1 / π * S ^ (-(1 / 2) : ℝ) +
        (-airyZero 1) / (3 * π) * S ^ (-(3 / 2) : ℝ))| ≤ C * S ^ (-2 : ℝ) ∧
      |airyWindowFirstMoment S - (√S / π - (-airyZero 1) / π * S ^ (-(1 / 2) : ℝ))| ≤ C / S := by
  obtain ⟨Ct, hCt, ht⟩ := UpperE8.fstar_tail
  obtain ⟨Ce, hCe, he⟩ := UpperE8.energy_close
  obtain ⟨hα, _⟩ := UpperE8.alpha_bounds
  let α := -airyZero 1
  have hα0 : 0 ≤ α := hα.le
  refine ⟨Ct + Ce / π + α * (Ct + α / (3 * π)), by positivity, ?_⟩
  intro S hS
  have hSp : 0 < S := by linarith only [hS]
  have hS1 : 1 ≤ S := by linarith only [hS]
  obtain ⟨hi, hv⟩ := UpperE8.fAiry_integral_zero
  have hzero : ∫ u : ℝ, (fAiry (u : ℂ)).re = 0 := by
    have hr := integral_re hi
    change (∫ u : ℝ, (fAiry (u : ℂ)).re) = (∫ u : ℝ, fAiry (u : ℂ)).re at hr
    rw [hr, hv, Complex.zero_re]
  have hir : Integrable (fun u : ℝ => (fAiry (u : ℂ)).re) := hi.re
  have hmass := integral_Iic_add_Ioi (b := -S) hir.integrableOn hir.integrableOn
  have hm : airyWindowMass S = -(∫ u in Iic (-S), (fAiry (u : ℂ)).re) := by
    unfold airyWindowMass
    change (∫ u in Iic (-S), (fAiry (u : ℂ)).re) + (∫ u in Ioi (-S), (fAiry (u : ℂ)).re) = (∫ u : ℝ, (fAiry (u : ℂ)).re) at hmass
    rw [hzero] at hmass
    linarith only [hmass]
  have hmasserr : |airyWindowMass S + (1 / π * S ^ (-(1 / 2) : ℝ) +
      α / (3 * π) * S ^ (-(3 / 2) : ℝ))| ≤ Ct * S ^ (-2 : ℝ) := by
    rw [hm, UpperE8.fAiry_neg_tail, add_comm, ← sub_eq_add_neg, ← neg_sub, abs_neg]
    exact (ht S hS).2
  refine ⟨hmasserr.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hSp.le _)), ?_⟩
  · have hnonneg : 0 ≤ Ce / π + α * (Ct + α / (3 * π)) := by positivity
    linarith only [hnonneg]
  have hE : |airyEnergy S - √S / π| ≤ Ce / π / S := by
    have h := (div_le_div_of_nonneg_right (he S hS1) Real.pi_pos.le)
    rw [show airyEnergy S - √S / π = (π * airyEnergy S - √S) / π by
      field_simp, abs_div, abs_of_pos Real.pi_pos]
    exact h.trans_eq (by ring)
  have hpower (p : ℝ) (hp : p ≤ -1) : S ^ p ≤ S⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hS1 hp
  rw [airyWindowFirstMoment]
  change |airyEnergy S + α * airyWindowMass S -
      (√S / π - α / π * S ^ (-(1 / 2) : ℝ))| ≤ _
  rw [show airyEnergy S + α * airyWindowMass S - (√S / π - α / π * S ^ (-(1 / 2) : ℝ)) =
      airyEnergy S - √S / π +
        α * (airyWindowMass S + (1 / π * S ^ (-(1 / 2) : ℝ) + α / (3 * π) * S ^ (-(3 / 2) : ℝ))) -
        α * (α / (3 * π) * S ^ (-(3 / 2) : ℝ)) by ring]
  calc
    _ ≤ |airyEnergy S - √S / π| +
        |α| * |airyWindowMass S + (1 / π * S ^ (-(1 / 2) : ℝ) + α / (3 * π) * S ^ (-(3 / 2) : ℝ))| +
        |α * (α / (3 * π) * S ^ (-(3 / 2) : ℝ))| := by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ Ce / π / S + α * (Ct * S ^ (-2 : ℝ)) + α * (α / (3 * π) * S ^ (-(3 / 2) : ℝ)) := by
      rw [abs_of_nonneg hα0, abs_of_nonneg (by positivity : 0 ≤ α * (α / (3 * π) * S ^ (-(3 / 2) : ℝ)))]
      exact add_le_add (add_le_add hE (mul_le_mul_of_nonneg_left hmasserr hα0)) le_rfl
    _ ≤ Ce / π / S + α * (Ct * S⁻¹) + α * (α / (3 * π) * S⁻¹) := by
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hpower _ (by norm_num)) hCt.le) hα0))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpower _ (by norm_num)) (by positivity)) hα0)
    _ ≤ _ := by
      have hnonneg : 0 ≤ Ct / S := by positivity
      simp only [div_eq_mul_inv] at hnonneg ⊢
      linarith only [hnonneg]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry.airy_window_primitive_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_window_primitive_estimates

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry.hasDerivAt_airyWindowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_airyWindowMass

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry.hasDerivAt_airyWindowFirstMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_airyWindowFirstMoment

noncomputable def airyWindowDensity (v : ℝ) : ℝ :=
  1 / (2 * π) * v ^ (-(3 / 2) : ℝ) + (-airyZero 1) / (2 * π) * v ^ (-(5 / 2) : ℝ)

noncomputable def airyWindowErrorPrimitive (v : ℝ) : ℝ :=
  airyWindowMass v + (1 / π * v ^ (-(1 / 2) : ℝ) +
    (-airyZero 1) / (3 * π) * v ^ (-(3 / 2) : ℝ))

private theorem hasDerivAt_airyWindowErrorPrimitive {v : ℝ} (hv : 0 < v) :
    HasDerivAt airyWindowErrorPrimitive (airyWindowKernel v - airyWindowDensity v) v := by
  have h1 := (Real.hasDerivAt_rpow_const (x := v) (p := -(1 / 2 : ℝ)) (Or.inl hv.ne')).const_mul (1 / π)
  have h2 := (Real.hasDerivAt_rpow_const (x := v) (p := -(3 / 2 : ℝ)) (Or.inl hv.ne')).const_mul
    ((-airyZero 1) / (3 * π))
  change HasDerivAt (fun w => airyWindowMass w +
    (1 / π * w ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (3 * π) * w ^ (-(3 / 2) : ℝ))) _ v
  convert (hasDerivAt_airyWindowMass v).add (h1.add h2) using 1
  rw [airyWindowDensity, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num,
    show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]
  ring

/-- A quadratic Taylor remainder can be paired with the two Airy densities.
The logarithm comes from the product of its linear derivative bound with
the inverse-square bound on the error primitive. -/
theorem weighted_remainder_at_positive_cutoff :
    ∃ K : ℝ, 0 < K ∧ ∀ {S B : ℝ} {f f' : ℝ → ℝ}, 10 ≤ S → 0 ≤ B →
      (∀ v ∈ Icc 0 S, HasDerivAt f (f' v) v) →
      ContinuousOn f' (Icc 0 S) →
      (∀ v ∈ Icc 0 S, |f v| ≤ B * v ^ 2 ∧ |f' v| ≤ B * v) →
      |(∫ v in (0 : ℝ)..S, f v * airyWindowKernel v) -
        (∫ v in (0 : ℝ)..S, f v * airyWindowDensity v)| ≤ K * B * (1 + Real.log S) := by
  obtain ⟨C, hC, hCbound⟩ := airy_window_primitive_estimates
  obtain ⟨F, hF, hFbound⟩ := UpperE8.fAiry_env
  let α := -airyZero 1
  have hα : 0 < α := neg_pos.mpr (airyZero_neg 1)
  let M := (10 + α) / (2 * π)
  have hM : 0 ≤ M := by positivity
  refine ⟨2 * C + 1000 * F + 2 * Real.sqrt 10 * M + C, by positivity, ?_⟩
  intro S B f f' hS hB hdf hdf' hfb
  have hS0 : (0 : ℝ) ≤ S := by linarith only [hS]
  have hs0 : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContinuousOn f (Icc 0 S) := fun v hv => (hdf v hv).continuousAt.continuousWithinAt
  have hs1 : Icc (10 : ℝ) S ⊆ Icc 0 S := Icc_subset_Icc_left hs0
  have hs2 : Icc (0 : ℝ) 10 ⊆ Icc 0 S := Icc_subset_Icc_right hS
  have hEc : Continuous airyWindowMass := continuous_iff_continuousAt.mpr fun v =>
    (hasDerivAt_airyWindowMass v).continuousAt
  have hcont (p : ℝ) : ContinuousOn (fun v : ℝ => v ^ p) (Icc (10 : ℝ) S) := by
    intro v hv
    exact (Real.continuousAt_rpow_const v p (Or.inl (by linarith only [hv.1]))).continuousWithinAt
  have hmodel : ContinuousOn airyWindowDensity (Icc 10 S) :=
    ((hcont _).const_mul _).add ((hcont _).const_mul _)
  have hErr : ContinuousOn airyWindowErrorPrimitive (Icc 10 S) :=
    hEc.continuousOn.add (((hcont _).const_mul _).add ((hcont _).const_mul _))
  have hErrb (v : ℝ) (hv : 10 ≤ v) : |airyWindowErrorPrimitive v| ≤ C * v ^ (-2 : ℝ) :=
    (hCbound v hv).1
  have hD (v : ℝ) (hv : 10 ≤ v) : v * v ^ (-2 : ℝ) = v⁻¹ := by
    calc
      v * v ^ (-2 : ℝ) = v ^ (1 : ℝ) * v ^ (-2 : ℝ) := by rw [Real.rpow_one]
      _ = v⁻¹ := by
        rw [← Real.rpow_add (by linarith only [hv]), show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]
  have hprod (v : ℝ) (hv : 10 ≤ v) : v ^ 2 * v ^ (-2 : ℝ) = 1 := by
    rw [show v ^ (2 : ℕ) = v ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
      ← Real.rpow_add (by linarith only [hv]), show (2 : ℝ) + -2 = 0 by norm_num, Real.rpow_zero]
  have hiInv : IntervalIntegrable (fun v : ℝ => v⁻¹) volume 10 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hS]
    exact fun v hv => (continuousAt_id.inv₀ (show v ≠ 0 by linarith only [hv.1])).continuousWithinAt
  have hib (v : ℝ) (hv : v ∈ Icc 10 S) :
      |f' v * airyWindowErrorPrimitive v| ≤ B * C * v⁻¹ := by
    rw [abs_mul]
    have hv0 : 0 ≤ v := by linarith only [hv.1]
    calc
      _ ≤ (B * v) * (C * v ^ (-2 : ℝ)) :=
        mul_le_mul (hfb v (hs1 hv)).2 (hErrb v hv.1) (abs_nonneg _) (by positivity)
      _ = _ := by rw [show B * v * (C * v ^ (-2 : ℝ)) = B * C * (v * v ^ (-2 : ℝ)) by ring, hD v hv.1]
  have hiErr : |∫ v in (10 : ℝ)..S, f' v * airyWindowErrorPrimitive v| ≤ B * C * Real.log S := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le hS
      (f := fun v => f' v * airyWindowErrorPrimitive v)
      (g := fun v => B * C * v⁻¹)
      (Eventually.of_forall fun v hv => by rw [Real.norm_eq_abs]; exact hib v ⟨hv.1.le, hv.2⟩)
      (hiInv.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num)
      (by linarith only [hS]), Real.log_div (by linarith only [hS]) (by norm_num)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg (by norm_num))) (by positivity))
  have hboundary (v : ℝ) (hv : v ∈ Icc 10 S) : |f v * airyWindowErrorPrimitive v| ≤ B * C := by
    rw [abs_mul]
    calc
      _ ≤ (B * v ^ 2) * (C * v ^ (-2 : ℝ)) :=
        mul_le_mul (hfb v (hs1 hv)).1 (hErrb v hv.1) (abs_nonneg _) (by positivity)
      _ = _ := by rw [show B * v ^ 2 * (C * v ^ (-2 : ℝ)) = B * C * (v ^ 2 * v ^ (-2 : ℝ)) by ring,
          hprod v hv.1, mul_one]
  have hhigh : |∫ v in (10 : ℝ)..S, f v * (airyWindowKernel v - airyWindowDensity v)| ≤
      2 * B * C + B * C * Real.log S := by
    have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := f) (v := airyWindowErrorPrimitive) (u' := f') (v' := fun v => airyWindowKernel v - airyWindowDensity v)
      (by rw [uIcc_of_le hS]; exact hf.mono hs1)
      (by rw [uIcc_of_le hS]; exact hErr)
      (by rw [min_eq_left hS, max_eq_right hS]; exact fun v hv => hdf v (hs1 (Ioo_subset_Icc_self hv)))
      (by rw [min_eq_left hS, max_eq_right hS]; exact fun v hv =>
        hasDerivAt_airyWindowErrorPrimitive (by linarith only [hv.1]))
      (by rw [← uIcc_of_le hS] at hs1; exact (hdf'.mono hs1).intervalIntegrable)
      (by rw [← uIcc_of_le hS] at hmodel; exact (continuous_kernel.continuousOn.sub hmodel).intervalIntegrable)
    rw [hip]
    have hd := (abs_sub _ _).trans
      (add_le_add (hboundary S ⟨hS, le_rfl⟩) (hboundary 10 ⟨le_rfl, hS⟩))
    exact (abs_sub _ _).trans ((add_le_add hd hiErr).trans_eq (by ring))
  have hF10 (v : ℝ) : |airyWindowKernel v| ≤ F := by
    have hb := hFbound ((-v : ℝ) : ℂ)
    have hbase : (1 + ‖((-v : ℝ) : ℂ)‖) ^ (-(3 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [norm_nonneg ((-v : ℝ) : ℂ)]) (by norm_num)
    have he := airyEnv_ofReal_le_one (-v)
    exact (Complex.abs_re_le_norm _).trans (hb.trans (by
      calc _ ≤ F * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hbase hF) he (airyEnv_pos _).le (by positivity)
           _ = _ := by rw [mul_one, mul_one]))
  have himodel (v : ℝ) (hv : v ∈ Ioc 0 10) :
      |f v * airyWindowDensity v| ≤ B * M * v ^ (-(1 / 2) : ℝ) := by
    have hv0 : 0 < v := hv.1
    have hm : 0 ≤ airyWindowDensity v := by
      change 0 ≤ 1 / (2 * π) * v ^ (-(3 / 2) : ℝ) + α / (2 * π) * v ^ (-(5 / 2) : ℝ)
      positivity
    rw [abs_mul, abs_of_nonneg hm]
    calc
      _ ≤ B * v ^ 2 * airyWindowDensity v := mul_le_mul_of_nonneg_right
        (hfb v (hs2 ⟨hv.1.le, hv.2⟩)).1 hm
      _ = B * ((1 / (2 * π)) * v ^ (1 / 2 : ℝ) +
          α / (2 * π) * v ^ (-(1 / 2) : ℝ)) := by
        unfold airyWindowDensity
        rw [show v ^ (2 : ℕ) = v ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        calc
          _ = B * (1 / (2 * π) * (v ^ (2 : ℝ) * v ^ (-(3 / 2) : ℝ)) +
            α / (2 * π) * (v ^ (2 : ℝ) * v ^ (-(5 / 2) : ℝ))) := by dsimp only [α]; ring
          _ = _ := by rw [← Real.rpow_add hv0, ← Real.rpow_add hv0]; norm_num
      _ ≤ _ := by
        have hle : v ^ (1 / 2 : ℝ) ≤ 10 * v ^ (-(1 / 2) : ℝ) := by
          rw [show (1 / 2 : ℝ) = 1 + -(1 / 2) by norm_num, Real.rpow_add hv.1, Real.rpow_one]
          norm_num
          exact mul_le_mul_of_nonneg_right hv.2 (by positivity)
        have hle' := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 * π)))
            (le_refl (α / (2 * π) * v ^ (-(1 / 2) : ℝ)))) hB
        exact hle'.trans_eq (by dsimp only [M]; ring)
  have hpos : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) volume 0 10 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmeas : AEStronglyMeasurable (fun v => f v * airyWindowDensity v)
      (volume.restrict (Ioc (0 : ℝ) 10)) := by
    refine ((hf.mono hs2).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self |>.mul ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro v hv
    have hv0 : 0 < v := hv.1
    have h (p : ℝ) := Real.continuousAt_rpow_const v p (Or.inl hv0.ne')
    exact (((h _).const_mul _).add ((h _).const_mul _)).continuousWithinAt
  have hmp : IntervalIntegrable (fun v => f v * airyWindowDensity v) volume 0 10 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs0]
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mp hpos).const_mul (B * M)).mono'
      hmeas (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [Real.norm_eq_abs]
        exact himodel v hv)
  have hml : |∫ v in (0 : ℝ)..10, f v * airyWindowDensity v| ≤ B * M * (2 * Real.sqrt 10) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le hs0
      (f := fun v => f v * airyWindowDensity v)
      (g := fun v => B * M * v ^ (-(1 / 2) : ℝ))
      (Eventually.of_forall fun v hv => by rw [Real.norm_eq_abs]; exact himodel v hv)
      (hpos.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow] at hb
    exact hb.trans_eq (by ring)
  have hkl : |∫ v in (0 : ℝ)..10, f v * airyWindowKernel v| ≤ 1000 * B * F := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 10) (f := fun v => f v * airyWindowKernel v) (C := 100 * B * F)
      (fun v hv => by
        rw [uIoc_of_le hs0] at hv
        rw [Real.norm_eq_abs, abs_mul]
        have hv0 : 0 ≤ v := hv.1.le
        have hv2 : v ^ 2 ≤ 100 := by nlinarith only [hv.2, hv0, mul_nonneg (sub_nonneg.mpr hv.2) (by positivity : 0 ≤ 10 + v)]
        exact (mul_le_mul (hfb v (hs2 ⟨hv0, hv.2⟩)).1 (hF10 v) (abs_nonneg _) (by positivity)).trans
          (by rw [mul_comm (100 : ℝ) B]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv2 hB) hF))
    rw [Real.norm_eq_abs] at hb
    exact hb.trans_eq (by norm_num; ring)
  have hk (a b : ℝ) (hab : a ≤ b) (hs : Icc a b ⊆ Icc 0 S) :
      IntervalIntegrable (fun v => f v * airyWindowKernel v) volume a b := by
    rw [← uIcc_of_le hab] at hs
    exact ((hf.mono hs).mul continuous_kernel.continuousOn).intervalIntegrable
  have hmh : IntervalIntegrable (fun v => f v * airyWindowDensity v) volume 10 S := by
    rw [← uIcc_of_le hS] at hs1 hmodel
    exact ((hf.mono hs1).mul hmodel).intervalIntegrable
  have hsplit (a b c d : ℝ) : a + b - (c + d) = (a - c) + (b - d) := by ring
  rw [← integral_add_adjacent_intervals (hk 0 10 hs0 hs2) (hk 10 S hS hs1),
    ← integral_add_adjacent_intervals hmp hmh, hsplit, ← intervalIntegral.integral_sub (hk 10 S hS hs1) hmh]
  simp only [← mul_sub]
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hkl hml)) hhigh)
  refine hsum.trans ?_
  have hlog : 0 ≤ Real.log S := Real.log_nonneg (by linarith only [hS])
  have hsep : 0 ≤ (2 * C + 1000 * F + 2 * √10 * M) * B * Real.log S := by positivity
  have hCB : 0 ≤ C * B := by positivity
  nlinarith only [hsep, hCB]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry.weighted_remainder_at_positive_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_remainder_at_positive_cutoff

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowAiry
