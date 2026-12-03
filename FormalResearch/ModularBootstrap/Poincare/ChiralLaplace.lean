module

public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichChiral

/-!
# The modulus-`c` chiral Laplace identity and its bounds (package P2)

Paper II, `spinning_integer_poincare.tex`, `isl:F1`(1): for `c > 0`, `Re p > 0` and `A in C`,
`int_0^infty sqrt(2/t) C_c(A,t) e^{-2 pi p t} dt = p^{-1/2} e^{-2 pi A/(c^2 p)}`, where
`C_c(A,t) = chiC c A t = cos((4 pi/c) sqrt(A t))`.  Here `p^{-1/2}` is the principal branch
`p ^ (-(1/2 : C))` (`Complex.cpow`); since `Re p > 0` this is `exp(-(1/2) Log p)` with `|arg p| < pi/2`.

Proved here as wrappers of the `c = 1` results in `Spin/SpinZBromwichChiral.lean`: the rescaling
`C_c(A,t) = C_1(A/c^2, t)` (`chiC_eq_chiC_one_div_sq`) and the constant `sqrt(2/t) = sqrt 2 / sqrt t`
together with `theta_eq`.  The bounds come from `norm_cos_le` and `norm_chiC_sub_le` (`eq:F9`).

Consumers: INT-5A `int:poinc` (`integrality_lattice.tex`) and SPIN-Z Part B
(`spinning_integer_poincare.tex`, `isl:F1`(1)-(2) and the common-shift tail).
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Rescaling of the modulus: `C_c(A,t) = C_1(A/c^2, t)` (no hypothesis on `c`: both sides are `cos` of `4 pi r / c`). -/
lemma chiC_eq_chiC_one_div_sq {c : ℝ} (A t : ℂ) :
    chiC c A t = chiC 1 (A / (c : ℂ) ^ 2) t := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 2 = A * t := ⟨(A * t) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
  have h2 : (r / (c : ℂ)) ^ 2 = (A / (c : ℂ) ^ 2) * t := by
    rw [div_pow, hr]; ring
  rw [chiC_eq_cos_of_sq hr, chiC_eq_cos_of_sq h2]
  congr 1
  push_cast
  ring

/-- **`isl:F1`(1), modulus `c`** (serves INT-5A `int:poinc` and SPIN-Z Part B): for `c > 0`,
`Re p > 0` and every `A in C`,
`int_0^infty sqrt(2/t) C_c(A,t) e^{-2 pi p t} dt = p^{-1/2} e^{-2 pi A/(c^2 p)}`
(principal branch of `p^{-1/2}`).  Classical analytic result, proved from the `c = 1` Gaussian
cosine transform. -/
theorem integral_Ioi_chiC_laplace_mod {c : ℝ} (hc : 0 < c) {p : ℂ} (hp : 0 < p.re) (A : ℂ) :
    ∫ t in Ioi (0 : ℝ), ((Real.sqrt (2 / t) : ℝ) : ℂ) * chiC c A (t : ℂ) * cexp (-(2 * π * p) * (t : ℂ)) =
      p ^ (-(1 / 2 : ℂ)) * cexp (-(2 * π * A) / ((c : ℂ) ^ 2 * p)) := by
  have hc0 : c ≠ 0 := hc.ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have h1 := integral_Ioi_chiC_laplace (p := p) hp (A / (c : ℂ) ^ 2)
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      ((Real.sqrt (2 / t) : ℝ) : ℂ) * chiC c A (t : ℂ) * cexp (-(2 * π * p) * (t : ℂ)) =
        ((Real.sqrt 2 : ℝ) : ℂ) *
          (chiC 1 (A / (c : ℂ) ^ 2) (t : ℂ) * cexp (-(2 * π * p) * (t : ℂ)) /
            ((Real.sqrt t : ℝ) : ℂ)) := by
    intro t ht
    have ht' : 0 < t := mem_Ioi.mp ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
    have hsq : Real.sqrt (2 / t) = Real.sqrt 2 / Real.sqrt t := Real.sqrt_div (by norm_num) t
    rw [hsq, chiC_eq_chiC_one_div_sq A (t : ℂ)]
    push_cast
    ring
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hexp : -(2 * π * (A / (c : ℂ) ^ 2)) / p = -(2 * π * A) / ((c : ℂ) ^ 2 * p) := by
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, h1, theta_eq hp, hexp]
  field_simp

/-- Integrability of the modulus-`c` Laplace integrand `C_c(A,t) e^{-2 pi p t} / sqrt t` on `(0, infty)`
(for `c > 0` and `Re p > 0`); the `L^1` input of `isl:F1`(1) and INT-5A. -/
lemma integrableOn_chiC_mod_laplace (c : ℝ) {p : ℂ} (hp : 0 < p.re) (A : ℂ) :
    IntegrableOn (fun t : ℝ => chiC c A (t : ℂ) * cexp (-(2 * π * p) * (t : ℂ)) /
      ((Real.sqrt t : ℝ) : ℂ)) (Ioi 0) := by
  have h := integrableOn_chiC_laplace (c := p.re) hp (A / (c : ℂ) ^ 2) p rfl
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  rw [chiC_eq_chiC_one_div_sq A (t : ℂ)]

/-- Integrability of the difference `(C_c(A,t) - C_c(B,t)) e^{-2 pi p t} / sqrt t` on `(0, infty)`
(for `c > 0`, `Re p > 0`, any `A, B in C`); used with `B = A + s`, `s >= 0`, for the common-shift
difference of `isl:F1`. -/
lemma integrableOn_chiC_sub_laplace_mod (c : ℝ) {p : ℂ} (hp : 0 < p.re) (A B : ℂ) :
    IntegrableOn (fun t : ℝ => (chiC c A (t : ℂ) - chiC c B (t : ℂ)) *
      cexp (-(2 * π * p) * (t : ℂ)) / ((Real.sqrt t : ℝ) : ℂ)) (Ioi 0) := by
  have h := (integrableOn_chiC_mod_laplace c hp A).sub (integrableOn_chiC_mod_laplace c hp B)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  ring

/-- Pointwise bound `|C_c(A,t)| <= exp(4 pi |Im rho| sqrt t / c)` for `rho^2 = A`, `t >= 0`
(`isl:F1`(2) input; the `c`-version of `norm_chiC_one_le`). -/
lemma norm_chiC_mod_le {c : ℝ} (hc : 0 < c) {A ρ : ℂ} (hρ : ρ ^ 2 = A) {t : ℝ} (ht : 0 ≤ t) :
    ‖chiC c A (t : ℂ)‖ ≤ Real.exp (4 * π * |ρ.im| * Real.sqrt t / c) := by
  have hs : (Real.sqrt t : ℝ) ^ 2 = t := Real.sq_sqrt ht
  have h : (ρ * (Real.sqrt t : ℝ)) ^ 2 = A * (t : ℂ) := by
    rw [mul_pow, hρ]; congr 1; rw [← Complex.ofReal_pow, hs]
  rw [chiC_eq_cos_of_sq h]
  refine (norm_cos_le _).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  have him : (((4 * π / c : ℝ) : ℂ) * (ρ * (Real.sqrt t : ℝ))).im =
      4 * π / c * (ρ.im * Real.sqrt t) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π / c), abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg t)]
  ring

/-- Pointwise bound on the common-shift difference, from `eq:F9` (`norm_chiC_sub_le`) with `a = 1/2`:
`|C_c(A,t) - C_c(A+s,t)| <= min(2, 8 pi^2 s t/c^2) exp(4 pi |Im rho| sqrt t / c)` for `rho^2 = A`,
`s >= 0`, `t >= 0`. -/
lemma norm_chiC_mod_sub_le {c : ℝ} (hc : 0 < c) {A ρ : ℂ} (hρ : ρ ^ 2 = A) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖chiC c A (t : ℂ) - chiC c (A + s) (t : ℂ)‖ ≤
      min 2 (8 * π ^ 2 * s * t / c ^ 2) * Real.exp (4 * π * |ρ.im| * Real.sqrt t / c) := by
  have e := norm_chiC_sub_le (a := 1 / 2) (c := c) (N := s) (u := 2 * t) (by norm_num) hc hs
    (by linarith) ρ
  have e1 : 2 * ((1 / 2 : ℝ) : ℂ) * ρ ^ 2 = A := by rw [hρ]; push_cast; ring
  have e2 : ((2 * t : ℝ) : ℂ) / 2 = (t : ℂ) := by push_cast; ring
  have e3 : 2 * ((1 / 2 : ℝ) : ℂ) * ρ ^ 2 + (s : ℂ) = A + (s : ℂ) := by rw [e1]
  rw [e3, e1, e2] at e
  have e4 : 4 * π ^ 2 * s * (2 * t) / c ^ 2 = 8 * π ^ 2 * s * t / c ^ 2 := by ring
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (2 * t) = Real.sqrt t := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1; ring
  have e5 : 4 * π * Real.sqrt (1 / 2) * |ρ.im| * Real.sqrt (2 * t) / c =
      4 * π * |ρ.im| * Real.sqrt t / c := by
    rw [show 4 * π * Real.sqrt (1 / 2) * |ρ.im| * Real.sqrt (2 * t) / c =
      4 * π * |ρ.im| * (Real.sqrt (1 / 2) * Real.sqrt (2 * t)) / c by ring, hsq]
  rw [e4, e5] at e
  exact e

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_Ioi_chiC_laplace_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integral_Ioi_chiC_laplace_mod

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integrableOn_chiC_mod_laplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integrableOn_chiC_mod_laplace

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integrableOn_chiC_sub_laplace_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integrableOn_chiC_sub_laplace_mod

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiC_mod_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiC_mod_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiC_mod_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiC_mod_sub_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
