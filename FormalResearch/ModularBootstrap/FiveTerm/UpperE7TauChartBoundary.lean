module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The lower edge of the logarithmic contour

In `ctu:tip-kernel` (1), the real part of the upper logarithm is the real
logarithmic kernel. Its imaginary jump gives the difference of the
imaginary phase at the evaluation point and at the left corner.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- An integrable bound controls a continuous integrand off finitely many
points, including the bottom-edge trace in `ctu:tip-kernel` (1). -/
theorem intervalIntegrable_of_continuousOn_off_finite
    {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} {G : ℝ → ℝ} {a b : ℝ} {T : Set ℝ}
    (hT : T.Finite) (hab : a ≤ b) (hF : ContinuousOn F (Icc a b \ T))
    (hG : IntervalIntegrable G volume a b)
    (h : ∀ x ∈ Icc a b \ T, ‖F x‖ ≤ G x) : IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hG' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hG
  rw [← integrableOn_congr_set_ae (sdiff_null_ae_eq_self (hT.countable.measure_zero volume))]
  have hm : MeasurableSet (Icc a b \ T) := measurableSet_Icc.diff hT.measurableSet
  exact (hG'.mono_set sdiff_subset).mono' (hF.aestronglyMeasurable hm)
    ((ae_restrict_iff' hm).2 (Eventually.of_forall h))

/-- The interval fundamental theorem when a continuous primitive has finitely
many derivative exceptions, as on the real edge of `ctu:tip-kernel` (1). -/
theorem integral_eq_sub_of_hasDerivAt_off_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F S : ℝ → E} {a b : ℝ} {T : Set ℝ} (hT : T.Finite) (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hS : IntervalIntegrable S volume a b)
    (hD : ∀ x ∈ Ioo a b, x ∉ T → HasDerivAt F (S x) x) :
    ∫ x in a..b, S x = F b - F a := by
  classical
  induction T, hT using Set.Finite.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF
      (fun x hx => hD x hx (notMem_empty x)) hS
  | @insert u T hu hT ih =>
    by_cases h : u ∈ Ioo a b
    · have hl : IntervalIntegrable S volume a u := hS.mono_set
        (by rw [uIcc_of_le h.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right h.2.le)
      have hr : IntervalIntegrable S volume u b := hS.mono_set
        (by rw [uIcc_of_le h.2.le, uIcc_of_le hab]; exact Icc_subset_Icc_left h.1.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
      have hleft := ih h.1.le (hF.mono (Icc_subset_Icc_right h.2.le)) hl
        (fun x hx hxT => hD x ⟨hx.1, hx.2.trans h.2⟩ (by simp [hx.2.ne, hxT]))
      have hright := ih h.2.le (hF.mono (Icc_subset_Icc_left h.1.le)) hr
        (fun x hx hxT => hD x ⟨h.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxT]))
      rw [hleft, hright]
      abel
    · exact ih hab hF hS (fun x hx hxT => hD x hx (by
        have hxu : x ≠ u := fun e => h (e ▸ hx)
        simp [hxu, hxT]))

private theorem re_mul_log_real (s : ℂ) {x : ℝ} (hx : x < 0) :
    (s * Complex.log (x : ℂ)).re = s.re * Real.log x - π * s.im := by
  rw [Complex.mul_re, Complex.log_ofReal_re, Complex.log_im, Complex.arg_ofReal_of_neg hx, mul_comm π]

private theorem re_mul_log_real_nonneg (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    (s * Complex.log (x : ℂ)).re = s.re * Real.log x := by
  rw [Complex.mul_re, Complex.log_ofReal_re, Complex.log_im, Complex.arg_ofReal_of_nonneg hx,
    mul_zero, sub_zero]

/-- The endpoint contribution on the lower edge in `ctu:tip-kernel` (1).
The bottom edge is oriented from left to right and `g u = t` is its unique
logarithmic singularity. The whole formula remains valid when the logarithmic
singularity coincides with a derivative exception of the phase. -/
theorem re_integral_chartLog_bottom {a u b t : ℝ} {g : ℝ → ℝ} {F S : ℝ → ℂ}
    {T : Set ℝ} (hT : T.Finite) (hau : a ≤ u) (hub : u ≤ b)
    (hF : ContinuousOn F (Icc a u))
    (hD : ∀ x ∈ Ioo a u, x ∉ T → HasDerivAt F (S x) x)
    (hSi : IntervalIntegrable S volume a u)
    (hBi : IntervalIntegrable (fun x => S x * Complex.log ((g x - t : ℝ) : ℂ)) volume a b)
    (hl : ∀ x ∈ Ioo a u, g x < t) (hr : ∀ x ∈ Ioc u b, t ≤ g x) :
    IntervalIntegrable (fun x => (S x).re * Real.log (g x - t)) volume a b ∧
    (∫ x in a..b, S x * Complex.log ((g x - t : ℝ) : ℂ)).re =
      (∫ x in a..b, (S x).re * Real.log (g x - t)) - π * ((F u).im - (F a).im) := by
  let B : ℝ → ℂ := fun x => S x * Complex.log ((g x - t : ℝ) : ℂ)
  let L : ℝ → ℝ := fun x => (S x).re * Real.log (g x - t)
  have hBi₁ : IntervalIntegrable B volume a u := hBi.mono_set
    (by rw [uIcc_of_le hau, uIcc_of_le (hau.trans hub)]; exact Icc_subset_Icc_right hub)
  have hBi₂ : IntervalIntegrable B volume u b := hBi.mono_set
    (by rw [uIcc_of_le hub, uIcc_of_le (hau.trans hub)]; exact Icc_subset_Icc_left hau)
  have hi₁ : IntervalIntegrable (fun x => (B x).re) volume a u :=
    ⟨Complex.reCLM.integrable_comp hBi₁.1, Complex.reCLM.integrable_comp hBi₁.2⟩
  have hi₂ : IntervalIntegrable (fun x => (B x).re) volume u b :=
    ⟨Complex.reCLM.integrable_comp hBi₂.1, Complex.reCLM.integrable_comp hBi₂.2⟩
  have hIm : IntervalIntegrable (fun x => (S x).im) volume a u :=
    ⟨Complex.imCLM.integrable_comp hSi.1, Complex.imCLM.integrable_comp hSi.2⟩
  have hleft : ∀ᵐ x ∂volume, x ∈ uIoc a u →
      (B x).re + π * (S x).im = L x := by
    filter_upwards [volume.ae_ne u] with x hxu hx
    rw [uIoc_of_le hau] at hx
    rw [show (B x).re = L x - π * (S x).im from
      re_mul_log_real _ (sub_neg.mpr (hl x ⟨hx.1, lt_of_le_of_ne hx.2 hxu⟩))]
    ring
  have hright : ∀ᵐ x ∂volume, x ∈ uIoc u b → (B x).re = L x := by
    filter_upwards with x hx
    rw [uIoc_of_le hub] at hx
    exact re_mul_log_real_nonneg _ (sub_nonneg.mpr (hr x hx))
  have hL₁ : IntervalIntegrable L volume a u :=
    (hi₁.add (hIm.const_mul π)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hleft)
  have hL₂ : IntervalIntegrable L volume u b := hi₂.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hright)
  have hI₁ := intervalIntegral.integral_congr_ae hleft
  have hI₂ := intervalIntegral.integral_congr_ae hright
  rw [intervalIntegral.integral_add hi₁ (hIm.const_mul π), intervalIntegral.integral_const_mul] at hI₁
  have hSigma := integral_eq_sub_of_hasDerivAt_off_finite hT hau hF hSi hD
  have hV : (∫ x in a..u, (S x).im) = (F u).im - (F a).im := by
    simpa only [Complex.imCLM_apply, Complex.sub_im] using
      (Complex.imCLM.intervalIntegral_comp_comm hSi).trans (congrArg Complex.im hSigma)
  refine ⟨hL₁.trans hL₂, ?_⟩
  change (∫ x in a..b, B x).re = (∫ x in a..b, L x) - _
  rw [← intervalIntegral.integral_add_adjacent_intervals hBi₁ hBi₂,
    ← intervalIntegral.integral_add_adjacent_intervals hL₁ hL₂, Complex.add_re]
  have hRe₁ := Complex.reCLM.intervalIntegral_comp_comm hBi₁
  have hRe₂ := Complex.reCLM.intervalIntegral_comp_comm hBi₂
  simp only [Complex.reCLM_apply] at hRe₁ hRe₂
  rw [← hRe₁, ← hRe₂, hI₂, ← hI₁, hV]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.re_integral_chartLog_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms re_integral_chartLog_bottom

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
