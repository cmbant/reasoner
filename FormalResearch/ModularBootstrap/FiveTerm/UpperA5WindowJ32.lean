module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-! Integration of the secant comparator over the signed C14 window. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJ32

open UpperDesign

noncomputable def windowJ32Main (v τ : ℝ) : ℝ :=
  if 0 < v then ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
    Real.exp (-((2 : ℝ) ^ (2 / 3 : ℝ) * τ * v))
  else 0

/-- The secant error is integrable at the lobe end and contributes only a
single logarithm at the band end. The damping parameter may vary throughout
the window. -/
theorem window_j32_comparator_bound (h4b : E4b) (hL : E4bLobe) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a S M : ℝ} {D τ : ℝ → ℝ}, a ≤ -1 → 1 ≤ S → 0 ≤ M →
      (∀ v ∈ Icc a S, 0 < τ v ∧ τ v < 1) →
      (∀ v ∈ Icc a S, |D v| ≤ M) →
      IntervalIntegrable (fun v => D v * (J32 v (τ v) - windowJ32Main v (τ v))) volume a S →
      |∫ v in a..S, D v * (J32 v (τ v) - windowJ32Main v (τ v))| ≤ M * K * (1 + Real.log S) := by
  obtain ⟨C, hC, hc⟩ := h4b
  obtain ⟨CL, hCL, hcl⟩ := hL
  let b := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨CL ^ 2 + 2 * (C + √b) + C, by positivity, ?_⟩
  intro a S M D τ ha hS hM hτ hD hi
  let f (v : ℝ) := D v * (J32 v (τ v) - windowJ32Main v (τ v))
  have hsub {c d : ℝ} (hcd : c ≤ d) (h₁ : a ≤ c) (h₂ : d ≤ S) :
      IntervalIntegrable f volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [ha, hS])).mp hi).mono_set
      (Ioc_subset_Ioc h₁ h₂)
  have hleft : |∫ v in a..(-1 : ℝ), f v| ≤ M * CL ^ 2 := by
    have hd (v : ℝ) (hv : v ∈ Ioc a (-1)) :
        |f v| ≤ M * CL * Real.exp (v / CL) := by
      have hvSet : v ∈ Icc a S := ⟨hv.1.le, hv.2.trans (by linarith only [hS])⟩
      obtain ⟨h0, h1⟩ := hτ v hvSet
      have hvNeg : ¬0 < v := by linarith only [hv.2]
      have hvAbs : 1 ≤ |v| := by rw [abs_of_nonpos (by linarith only [hv.2])]; linarith only [hv.2]
      have hpow : |v| ≤ |v| ^ (3 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one |v|]
        exact Real.rpow_le_rpow_of_exponent_le hvAbs (by norm_num)
      have hex : Real.exp (-(|v| ^ (3 / 2 : ℝ) / CL)) ≤ Real.exp (v / CL) := by
        apply Real.exp_le_exp.mpr
        have hk := div_le_div_of_nonneg_right hpow hCL.le
        have hn : v ≤ 0 := by linarith only [hv.2]
        rw [abs_of_nonpos hn, neg_div] at hk
        rw [abs_of_nonpos hn]
        linarith only [hk]
      have hj := (le_add_of_nonneg_left (abs_nonneg (Ihalf (-v) (τ v)))).trans (hcl (τ v) h0 h1 v hv.2)
      dsimp only [f, windowJ32Main]
      rw [ite_eq_right hvNeg, sub_zero, abs_mul]
      exact (mul_le_mul (hD v hvSet) (hj.trans (mul_le_mul_of_nonneg_left hex hCL.le))
        (abs_nonneg _) hM).trans_eq (by ring)
    have hexp : IntervalIntegrable (fun v : ℝ => Real.exp (v / CL)) volume a (-1) :=
      (Real.continuous_exp.comp (continuous_id.div_const _)).intervalIntegrable _ _
    have hm := intervalIntegral.norm_integral_le_of_norm_le ha
      (f := f) (g := fun v => M * CL * Real.exp (v / CL))
      (Filter.Eventually.of_forall fun v hv => by rw [Real.norm_eq_abs]; exact hd v hv)
      (hexp.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hm
    have hI : (∫ v in a..(-1 : ℝ), Real.exp (v / CL)) =
        CL * (Real.exp (-1 / CL) - Real.exp (a / CL)) := by
      have hs (v : ℝ) : HasDerivAt (fun x => CL * Real.exp (x / CL)) (Real.exp (v / CL)) v := by
        refine ((((hasDerivAt_id v).div_const CL).exp).const_mul CL).congr_deriv ?_
        simp only [id_eq]
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hs x) hexp]
      ring
    rw [hI] at hm
    have he : Real.exp (-1 / CL) - Real.exp (a / CL) ≤ 1 :=
      (sub_le_self _ (Real.exp_pos _).le).trans
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hCL.le))
    exact hm.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hCL.le)
      (mul_nonneg hM hCL.le)).trans_eq (by ring))
  have hmid : |∫ v in (-1 : ℝ)..1, f v| ≤ 2 * M * (C + √b) := by
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
      (f := f) (C := M * (C + √b)) (fun v hv => by
        rw [uIoc_of_le (by norm_num)] at hv
        have hvSet : v ∈ Icc a S := ⟨ha.trans hv.1.le, hv.2.trans hS⟩
        obtain ⟨h0, h1⟩ := hτ v hvSet
        have hv4 : |v| ≤ 4 := abs_le.mpr ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
        have hG : |windowJ32Main v (τ v)| ≤ √b := by
          unfold windowJ32Main
          split_ifs with hvp
          · rw [← Real.sqrt_eq_rpow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_pos (Real.exp_pos _)]
            have hX : b * v ≤ b := mul_le_of_le_one_right hb.le hv.2
            have hExp : Real.exp (-(b * τ v * v)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            exact (mul_le_mul (Real.sqrt_le_sqrt hX) hExp (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans_eq (mul_one _)
          · rw [abs_zero]
            exact Real.sqrt_nonneg _
        rw [Real.norm_eq_abs]
        dsimp only [f]
        rw [abs_mul]
        exact mul_le_mul (hD v hvSet)
          ((abs_sub _ _).trans (add_le_add ((hc (τ v) h0 h1).2.2.2.2.1 v hv4) hG)) (abs_nonneg _) hM)
    rw [Real.norm_eq_abs] at hm
    exact hm.trans_eq (by norm_num; ring)
  have hright : |∫ v in (1 : ℝ)..S, f v| ≤ M * C * Real.log S := by
    have hInv : IntervalIntegrable (fun v : ℝ => v⁻¹) volume 1 S := by
      apply ContinuousOn.intervalIntegrable_of_Icc hS
      exact fun v hv => (continuousAt_id.inv₀ (show v ≠ 0 by linarith only [hv.1])).continuousWithinAt
    have hm := intervalIntegral.norm_integral_le_of_norm_le hS
      (f := f) (g := fun v => M * C * v⁻¹)
      (Filter.Eventually.of_forall fun v hv => by
        have hvSet : v ∈ Icc a S := ⟨(by linarith only [ha, hv.1]), hv.2⟩
        obtain ⟨h0, h1⟩ := hτ v hvSet
        have hv₀ : 0 < v := zero_lt_one.trans hv.1
        have hj := (hc (τ v) h0 h1).2.2.2.1 v hv.1.le
        rw [Real.norm_eq_abs]
        dsimp only [f, windowJ32Main]
        rw [ite_eq_left hv₀, abs_mul]
        refine (mul_le_mul (hD v hvSet) hj (abs_nonneg _) hM).trans_eq ?_
        ring)
      (hInv.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_of_pos one_pos (by linarith only [hS]), div_one] at hm
    exact hm
  have he : (∫ v in a..S, f v) =
      (∫ v in a..(-1 : ℝ), f v) + (∫ v in (-1 : ℝ)..1, f v) + ∫ v in (1 : ℝ)..S, f v := by
    rw [← integral_add_adjacent_intervals (hsub (by linarith only [ha]) le_rfl (by linarith only [hS]))
      (hsub hS (by linarith only [ha]) le_rfl),
      ← integral_add_adjacent_intervals (hsub ha le_rfl (by linarith only [hS]))
        (hsub (by norm_num) ha hS)]
  change |∫ v in a..S, f v| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hleft hmid)) hright).trans ?_)
  have he' := mul_nonneg
    (mul_nonneg hM (by positivity : 0 ≤ CL ^ 2 + 2 * (C + √b)))
    (Real.log_nonneg hS)
  have he'' := mul_nonneg hM hC.le
  dsimp only [b] at he' ⊢
  nlinarith only [he', he'']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJ32.window_j32_comparator_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_j32_comparator_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJ32
