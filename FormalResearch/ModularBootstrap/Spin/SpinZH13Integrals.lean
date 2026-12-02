module

public import Mathlib

/-!
# SPIN-Z: two real integrals for the strip-edge estimate `isl:eq-H13`

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(2), proof of `isl:eq-H13`.  Both cases of the proof end in
an integral over the Bromwich line of a function bounded by a power law: `|y|^{-1/2}` near the origin and
`|y|^{-3/2}` at infinity.  `integral_min_rpow` is this integral, for every `alpha, beta > 0`:

  `int_R min(alpha |y|^{-1/2}, beta |y|^{-3/2}) dy <= 8 sqrt(alpha beta)`  (and the integrand is integrable),

and `integral_gauss_shift` is the translated Gaussian integral used in the window around `y = -p_L` of Case A.

Class: proved.
-/

@[expose] public section

open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The power-law envelope `min(alpha |y|^{-1/2}, beta |y|^{-3/2})` (`0` at `y = 0`, a null set). -/
noncomputable def minRpow (α β : ℝ) (y : ℝ) : ℝ :=
  min (α * |y| ^ (-(1 / 2 : ℝ))) (β * |y| ^ (-(3 / 2 : ℝ)))

lemma measurable_minRpow (α β : ℝ) : Measurable (minRpow α β) := by
  unfold minRpow
  fun_prop

lemma minRpow_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (y : ℝ) : 0 ≤ minRpow α β y := by
  unfold minRpow
  exact le_min (mul_nonneg hα (Real.rpow_nonneg (abs_nonneg _) _))
    (mul_nonneg hβ (Real.rpow_nonneg (abs_nonneg _) _))

lemma minRpow_neg (α β y : ℝ) : minRpow α β (-y) = minRpow α β y := by
  simp [minRpow]

/-- On `(0, infty)` the envelope is integrable, with `int <= 4 alpha sqrt(Y0) + 4 beta / sqrt(Y0)` -/
lemma integrableOn_minRpow_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (minRpow α β) (Ioi 0) ∧
      ∫ y in Ioi 0, minRpow α β y ≤ 2 * α * Y ^ (1 / 2 : ℝ) + 2 * β * Y ^ (-(1 / 2 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 Y ∪ Ioi Y := (Ioc_union_Ioi_eq_Ioi hY.le).symm
  have h1 : IntegrableOn (fun y : ℝ => α * y ^ (-(1 / 2 : ℝ))) (Ioc 0 Y) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Y) (r := -(1 / 2 : ℝ))
      (by norm_num)).const_mul α
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).mp this
  have h2 : IntegrableOn (fun y : ℝ => β * y ^ (-(3 / 2 : ℝ))) (Ioi Y) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hY).const_mul β
  have habs1 : ∀ y ∈ Ioc (0 : ℝ) Y, minRpow α β y ≤ α * y ^ (-(1 / 2 : ℝ)) := by
    intro y hy
    unfold minRpow
    rw [abs_of_pos hy.1]
    exact min_le_left _ _
  have habs2 : ∀ y ∈ Ioi Y, minRpow α β y ≤ β * y ^ (-(3 / 2 : ℝ)) := by
    intro y hy
    unfold minRpow
    rw [abs_of_pos (hY.trans hy)]
    exact min_le_right _ _
  have hI1 : IntegrableOn (minRpow α β) (Ioc 0 Y) := by
    refine Integrable.mono' h1 (measurable_minRpow α β).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun y hy => by
      rw [Real.norm_of_nonneg (minRpow_nonneg hα.le hβ.le y)]
      exact habs1 y hy
  have hI2 : IntegrableOn (minRpow α β) (Ioi Y) := by
    refine Integrable.mono' h2 (measurable_minRpow α β).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun y hy => by
      rw [Real.norm_of_nonneg (minRpow_nonneg hα.le hβ.le y)]
      exact habs2 y hy
  refine ⟨by rw [hsplit]; exact hI1.union hI2, ?_⟩
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2]
  have e1 : ∫ y in Ioc 0 Y, α * y ^ (-(1 / 2 : ℝ)) = 2 * α * Y ^ (1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num)]
    norm_num
    ring
  have e2 : ∫ y in Ioi Y, β * y ^ (-(3 / 2 : ℝ)) = 2 * β * Y ^ (-(1 / 2 : ℝ)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hY]
    norm_num
    ring
  have i1 : ∫ y in Ioc 0 Y, minRpow α β y ≤ ∫ y in Ioc 0 Y, α * y ^ (-(1 / 2 : ℝ)) :=
    setIntegral_mono_on hI1 h1 measurableSet_Ioc habs1
  have i2 : ∫ y in Ioi Y, minRpow α β y ≤ ∫ y in Ioi Y, β * y ^ (-(3 / 2 : ℝ)) :=
    setIntegral_mono_on hI2 h2 measurableSet_Ioi habs2
  linarith

/-- **The power-law integral.**  For `alpha, beta > 0`,
`y |-> min(alpha |y|^{-1/2}, beta |y|^{-3/2})` is integrable on `R` with integral `<= 8 sqrt(alpha beta)`. -/
theorem integral_min_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (minRpow α β) ∧ ∫ y, minRpow α β y ≤ 8 * Real.sqrt (α * β) := by
  have hY : 0 < β / α := div_pos hβ hα
  obtain ⟨hint, hbd⟩ := integrableOn_minRpow_Ioi hα hβ hY
  set F1 : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (minRpow α β) with hF1
  have hF1i : Integrable F1 := (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hF1neg : Integrable (fun y => F1 (-y)) := hF1i.comp_neg
  have hEq : minRpow α β =ᵐ[volume] fun y => F1 y + F1 (-y) := by
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
      simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem volume
    filter_upwards [hne] with y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have h' : ¬ (0 < y) := not_lt.mpr h.le
      have h'' : (0 : ℝ) < -y := by linarith
      simp only [hF1, Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from h'),
        Set.indicator_of_mem (show -y ∈ Ioi (0 : ℝ) from h''), minRpow_neg, zero_add]
    · have h'' : ¬ ((0 : ℝ) < -y) := by linarith
      simp only [hF1, Set.indicator_of_mem (show y ∈ Ioi (0 : ℝ) from h),
        Set.indicator_of_notMem (show -y ∉ Ioi (0 : ℝ) from h''), add_zero]
  refine ⟨(hF1i.add hF1neg).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_add hF1i hF1neg, integral_neg_eq_self F1 volume,
    integral_indicator measurableSet_Ioi]
  have e : 2 * α * (β / α) ^ (1 / 2 : ℝ) = 2 * Real.sqrt (α * β) ∧
      2 * β * (β / α) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (α * β) := by
    have hs : (β / α) ^ (1 / 2 : ℝ) = Real.sqrt (β / α) := (Real.sqrt_eq_rpow _).symm
    have hαβ : Real.sqrt (α * β) = α * Real.sqrt (β / α) := by
      rw [show α * β = α ^ 2 * (β / α) by field_simp, Real.sqrt_mul (sq_nonneg α),
        Real.sqrt_sq hα.le]
    have hneg : (β / α) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (β / α))⁻¹ := by
      rw [Real.rpow_neg hY.le, hs]
    have hsq : 0 < Real.sqrt (β / α) := Real.sqrt_pos.mpr hY
    constructor
    · rw [hs, hαβ]; ring
    · rw [hneg, hαβ]
      have : Real.sqrt (β / α) ^ 2 = β / α := Real.sq_sqrt hY.le
      field_simp
      rw [this]
      field_simp
  have := hbd
  rw [e.1, e.2] at this
  linarith

/-- The translated Gaussian integral `int exp(-c (y + p)^2) dy = sqrt(pi/c)`. -/
theorem integral_gauss_shift {c : ℝ} (p : ℝ) :
    ∫ y : ℝ, Real.exp (-c * (y + p) ^ 2) = Real.sqrt (Real.pi / c) := by
  rw [integral_add_right_eq_self (fun y : ℝ => Real.exp (-c * y ^ 2)) p, integral_gaussian]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_min_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integral_min_rpow

end FormalResearch.ModularBootstrap.Spin.SpinZ
