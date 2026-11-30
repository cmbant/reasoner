module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuLaplace
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# Leading and secant terms on the infinite upper Airy contour

C11 (2), `cts:regI-vdC`: exact identification with the reviewed `Ihalf`
and `J32` kernels after cubic rescaling. The contour is the full horizontal
line at height `d > 0`, parametrised by `s = i(d + ix)` with real Lebesgue
measure in `x`. Reversing the real parameter gives the usual left-to-right
orientation. These identities do not compare the original Hankel contour
with this line.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real
open FormalResearch.Special

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

private lemma upper_phase_cancel :
    Complex.exp ((π : ℂ) * I / 4) * Complex.exp ((π / 2 : ℂ) * I * (-(1 / 2 : ℂ))) = 1 := by
  rw [← Complex.exp_add, show (π : ℂ) * I / 4 + (π / 2 : ℂ) * I * (-(1 / 2 : ℂ)) = 0 by ring, Complex.exp_zero]

private lemma re_branch_arg (τ d x : ℝ) : (τ + airyLine d x).re = τ + d := by simp [airyLine, mul_re]

private lemma upper_half_phase {τ d : ℝ} (hτd : 0 < τ + d) (x : ℝ) :
    Complex.exp ((π : ℂ) * I / 4) * (I * airyLine d x + τ * I) ^ (-(1 / 2 : ℂ)) =
      (τ + airyLine d x) ^ (-(1 / 2 : ℂ)) := by
  rw [show I * airyLine d x + τ * I = I * (τ + airyLine d x) by ring,
    upperCfu_rotated_cpow ((re_branch_arg τ d x).symm ▸ hτd),
    ← mul_assoc, upper_phase_cancel, one_mul]

private lemma sqrt_pi_sq : ((Real.sqrt π : ℝ) : ℂ) ^ 2 = (π : ℂ) := by
  rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]

/-- C11 (2), `cts:regI-vdC`: the rescaled leading contour term is twice
`Ihalf u τ`, with the Hankel phase (e^{iπ/4}) included. -/
theorem upperCfu_leading_Ihalf {d τ : ℝ} (hd : 0 < d) (hτd : 0 < τ + d) (u : ℝ) :
    Complex.exp ((π : ℂ) * I / 4) *
      (∫ x : ℝ, airyKernel d ((2 ^ (2 / 3 : ℝ) * u : ℝ) : ℂ) x *
        (I * airyLine d x + τ * I) ^ (-(1 / 2 : ℂ))) = (2 * Ihalf u τ : ℝ) := by
  let A : ℝ := 2 ^ (2 / 3 : ℝ) * u
  have h := upperCfu_laplace_moment (p := -(1 / 2 : ℝ)) (by norm_num) hd hτd 0 (A : ℂ)
  norm_num [airyPoly, Real.Gamma_one_half_eq] at h
  have he (t : ℝ) : airyMom 0 d ((A : ℂ) + t) = (airyAi (t + A) : ℝ) := by
    rw [← airyAiC_eq_airyMom hd, ← ofReal_add, add_comm A, airyAiC_ofReal]
  simp_rw [he, ← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  rw [← integral_const_mul]
  simp_rw [mul_left_comm (Complex.exp _), upper_half_phase hτd]
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  apply (mul_left_inj' hπ).mp
  rw [h]
  let J : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-(τ * t)) * airyAi (t + A)
  change 2 * (π : ℂ) * (J : ℂ) = ((2 * (Real.sqrt π * J) : ℝ) : ℂ) * (Real.sqrt π : ℂ)
  push_cast
  linear_combination -2 * (J : ℂ) * sqrt_pi_sq

/-- C11 (2), `cts:regI-vdC`: the rescaled secant contour term is
`-2 √π J32 v τ`, including the Hankel phase. The minus sign comes from the
Airy equation applied to the saddle factor. -/
theorem upperCfu_secant_J32 {d τ : ℝ} (hd : 0 < d) (hτd : 0 < τ + d) (v : ℝ) :
    Complex.exp ((π : ℂ) * I / 4) *
      (∫ x : ℝ, ((I * airyLine d x) ^ 2 -
          ((2 ^ (2 / 3 : ℝ) * v : ℝ) : ℂ)) *
        airyKernel d (-((2 ^ (2 / 3 : ℝ) * v : ℝ) : ℂ)) x *
        (I * airyLine d x + τ * I) ^ (-(1 / 2 : ℂ))) =
      (-2 * Real.sqrt π * J32 v τ : ℝ) := by
  let A : ℝ := -(2 ^ (2 / 3 : ℝ) * v)
  have h := upperCfu_laplace_secant_moment (p := -(1 / 2 : ℝ)) (by norm_num) hd hτd (A : ℂ)
  norm_num [airyPoly, Real.Gamma_one_half_eq] at h
  have he (t : ℝ) : airyMom 0 d ((A : ℂ) + t) = (airyAi (t - 2 ^ (2 / 3 : ℝ) * v) : ℝ) := by
    rw [← airyAiC_eq_airyMom hd, ← ofReal_add, add_comm A, airyAiC_ofReal]
    rfl
  simp_rw [he, ← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  have hterm (x : ℝ) : (I * airyLine d x) ^ 2 -
      ((2 ^ (2 / 3 : ℝ) * v : ℝ) : ℂ) = (A : ℂ) - airyLine d x ^ 2 := by
    simp only [A, ofReal_neg]
    rw [mul_pow, I_sq]
    ring
  rw [← integral_const_mul]
  simp_rw [hterm, mul_left_comm (Complex.exp _), upper_half_phase hτd]
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  apply (mul_left_inj' hπ).mp
  have hA : (A : ℂ) = -((2 ^ (2 / 3 : ℝ) * v : ℝ) : ℂ) := ofReal_neg _
  rw [← hA, h]
  change -(2 * (π : ℂ) * (J32 v τ : ℂ)) = (-2 * Real.sqrt π * J32 v τ : ℝ) * (Real.sqrt π : ℂ)
  push_cast
  linear_combination 2 * (J32 v τ : ℂ) * sqrt_pi_sq

/-- C11 (2), `cts:K1-bnd`: the odd leading contour term is
`2 √π K₁(v, τ)`, with (K₁) written as the integral against `airyAi'`.
This identity leaves the unregularised Airy-square evaluation and the
`τ`-dependent estimates as separate steps. -/
theorem upperCfu_odd_airy_deriv {d τ : ℝ} (hd : 0 < d) (hτd : 0 < τ + d) (v : ℝ) :
    Complex.exp ((π : ℂ) * I / 4) *
      (∫ x : ℝ, (I * (I * airyLine d x)) *
        airyKernel d (-((2 ^ (2 / 3 : ℝ) * v : ℝ) : ℂ)) x *
        (I * airyLine d x + τ * I) ^ (-(1 / 2 : ℂ))) =
      ((2 * Real.sqrt π * ∫ t in Ioi (0 : ℝ),
        t ^ (-(1 / 2) : ℝ) * Real.exp (-(τ * t)) *
          airyAi' (t - 2 ^ (2 / 3 : ℝ) * v) : ℝ) : ℂ) := by
  let A : ℝ := -(2 ^ (2 / 3 : ℝ) * v)
  have h := upperCfu_laplace_moment (p := -(1 / 2 : ℝ)) (by norm_num) hd hτd 1 (A : ℂ)
  norm_num [airyPoly, Real.Gamma_one_half_eq] at h
  have he (t : ℝ) : airyMom 1 d ((A : ℂ) + t) = (airyAi' (t - 2 ^ (2 / 3 : ℝ) * v) : ℝ) := by
    rw [← deriv_airyAiC hd, ← ofReal_add, add_comm A, deriv_airyAiC_ofReal]
    rfl
  simp_rw [he, ← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  have hterm (x : ℝ) : I * (I * airyLine d x) = -airyLine d x := by
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [← integral_const_mul]
  simp_rw [hterm, mul_left_comm (Complex.exp _), upper_half_phase hτd]
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  apply (mul_left_inj' hπ).mp
  have hA : (A : ℂ) = -((2 ^ (2 / 3 : ℝ) * v : ℝ) : ℂ) := ofReal_neg _
  rw [← hA]
  simp only [neg_mul]
  rw [h]
  let J : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-(τ * t)) *
    airyAi' (t - 2 ^ (2 / 3 : ℝ) * v)
  change 2 * (π : ℂ) * (J : ℂ) =
    ((2 * Real.sqrt π * J : ℝ) : ℂ) * (Real.sqrt π : ℂ)
  push_cast
  linear_combination -2 * (J : ℂ) * sqrt_pi_sq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_leading_Ihalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_leading_Ihalf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_secant_J32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_secant_J32

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_odd_airy_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_odd_airy_deriv

end FormalResearch.ModularBootstrap.FiveTerm
