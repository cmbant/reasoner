module

public import FormalResearch.ModularBootstrap.Spin.SpinZChiralKernel

/-!
# SPIN-Z: the chiral Laplace identity (Gaussian cosine transform)

Paper II, `spinning_integer_poincare.tex`, `isl:F1` proof: for `Re p > 0` and every `A in C`,
`int_0^infty sqrt(2/t) C_1(A, t) e^{-2 pi p t} dt = p^{-1/2} e^{-2 pi A / p}`.  Here in the equivalent form
after `t = r^2` (`C_1(A, r^2) = cos(4 pi rho r)`, `rho^2 = A`):
`int_R C_1(A, r^2) e^{-2 pi p r^2} dr = (1/(2p))^{1/2} e^{-2 pi A/p}` (`integral_chiC_sq_gaussian`).
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

lemma chiC_one_sq {A ρ : ℂ} (hρ : ρ ^ 2 = A) (r : ℝ) :
    chiC 1 A ((r : ℂ) ^ 2) = Complex.cos (4 * π * (ρ * r)) := by
  have h : (ρ * r) ^ 2 = A * ((r : ℂ) ^ 2) := by rw [mul_pow, hρ]
  rw [chiC_eq_cos_of_sq h]
  simp

/-- The Gaussian cosine transform. -/
theorem integral_chiC_sq_gaussian {p : ℂ} (hp : 0 < p.re) (A : ℂ) :
    ∫ r : ℝ, chiC 1 A ((r : ℂ) ^ 2) * cexp (-(2 * π * p) * (r : ℂ) ^ 2) =
      (π / (2 * π * p)) ^ (1 / 2 : ℂ) * cexp (-(2 * π * A) / p) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, ρ ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  have hb : 0 < (2 * π * p).re := by
    have : (2 * π * p).re = 2 * π * p.re := by simp
    rw [this]; positivity
  have hpne : p ≠ 0 := by rintro rfl; simp at hp
  have e : ∀ r : ℝ, chiC 1 A ((r : ℂ) ^ 2) * cexp (-(2 * π * p) * (r : ℂ) ^ 2) =
      (1 / 2) * (cexp (I * (4 * π * ρ) * r) * cexp (-(2 * π * p) * (r : ℂ) ^ 2) +
        cexp (I * (-(4 * π * ρ)) * r) * cexp (-(2 * π * p) * (r : ℂ) ^ 2)) := by
    intro r
    rw [chiC_one_sq hρ, Complex.cos]
    have h1 : I * (4 * π * ρ) * (r : ℂ) = (4 * π * (ρ * r)) * I := by ring
    have h2 : I * (-(4 * π * ρ)) * (r : ℂ) = -(4 * π * (ρ * r)) * I := by ring
    rw [h1, h2]; ring
  simp_rw [e]
  have i1 : Integrable (fun r : ℝ => cexp (I * (4 * π * ρ) * r) * cexp (-(2 * π * p) * (r : ℂ) ^ 2)) := by
    have := integrable_cexp_quadratic hb (I * (4 * π * ρ)) 0
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [add_zero, ← Complex.exp_add]
    congr 1; ring
  have i2 : Integrable (fun r : ℝ => cexp (I * (-(4 * π * ρ)) * r) * cexp (-(2 * π * p) * (r : ℂ) ^ 2)) := by
    have := integrable_cexp_quadratic hb (I * (-(4 * π * ρ))) 0
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [add_zero, ← Complex.exp_add]
    congr 1; ring
  rw [integral_const_mul, integral_add i1 i2, fourierIntegral_gaussian hb, fourierIntegral_gaussian hb]
  have hq : (-(4 * π * ρ)) ^ 2 = (4 * π * ρ) ^ 2 := by ring
  rw [hq]
  have hexp : cexp (-(4 * π * ρ) ^ 2 / (4 * (2 * π * p))) = cexp (-(2 * π * A) / p) := by
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [← hρ]; field_simp; ring
  rw [hexp]; ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_chiC_sq_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integral_chiC_sq_gaussian

end FormalResearch.ModularBootstrap.Spin.SpinZ
