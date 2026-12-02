module

public import Mathlib

/-!
# SPIN-Z: Cauchy bounds for the multiplier coefficients (`isl:eq-H4`)

Paper II, `spinning_integer_multipliers.tex`, `isl:H0`, formulas `isl:eq-H3`, `isl:eq-H4`.  For the symbol
`P(q) = sum_{r=1}^K g_r q^r` the multiplier `M(q) = exp(a P(q)) = sum_n m_n q^n` has Taylor coefficients
`m_n = (d/dq)^n M (0) / n!` (`multCoeff`).  The Cauchy estimate at radius `rho` and
`|exp(a P)| = exp(a Re P)` give, for every `rho > 0` and every bound `M` of `Re P` on `|q| = rho`,

`|m_n| <= rho^{-n} exp(a M)`;

the paper's `inf_rho` form is the infimum of these.  The same with `-P` bounds the inverse multiplier
`M^{-1} = exp(-a P)`, and for the polynomial symbol `M = sum_r |g_r| rho^r` is admissible
(the last display of `isl:H0`).
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The `n`-th Taylor coefficient at `0` of `q ↦ exp(a P(q))`. -/
noncomputable def multCoeff (a : ℝ) (P : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun q => Complex.exp (a * P q)) 0 / n.factorial

/-- The polynomial symbol `P(q) = sum_{r=1}^K g_r q^r`. -/
noncomputable def symbolP (K : ℕ) (g : ℕ → ℂ) (q : ℂ) : ℂ := ∑ r ∈ Icc 1 K, g r * q ^ r

lemma differentiable_symbolP (K : ℕ) (g : ℕ → ℂ) : Differentiable ℂ (symbolP K g) := by
  unfold symbolP
  fun_prop

/-- **`isl:eq-H4`** (Cauchy bound at radius `rho`). -/
theorem multCoeff_cauchy {a : ℝ} (ha : 0 ≤ a) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : ∀ q : ℂ, ‖q‖ = ρ → (P q).re ≤ M) (n : ℕ) :
    ‖multCoeff a P n‖ ≤ ρ⁻¹ ^ n * Real.exp (a * M) := by
  have hf : Differentiable ℂ (fun q => Complex.exp (a * P q)) := by fun_prop
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖Complex.exp (a * P z)‖ ≤ Real.exp (a * M) := by
    intro z hz
    rw [Complex.norm_exp]
    have hz' : ‖z‖ = ρ := by simpa using hz
    have := hM z hz'
    simp only [Complex.re_ofReal_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this ha)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hf.diffContOnCl hC
  unfold multCoeff
  rw [norm_div]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have : ‖(n.factorial : ℂ)‖ = n.factorial := by simp
  rw [this, div_le_iff₀ hfac]
  calc ‖iteratedDeriv n (fun q => Complex.exp (a * P q)) 0‖
      ≤ n.factorial * Real.exp (a * M) / ρ ^ n := h
    _ = ρ⁻¹ ^ n * Real.exp (a * M) * n.factorial := by rw [inv_pow]; field_simp

/-- The inverse multiplier `exp(-a P)`: Cauchy bound with a bound of `-Re P` on the circle. -/
theorem multCoeffInv_cauchy {a : ℝ} (ha : 0 ≤ a) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : ∀ q : ℂ, ‖q‖ = ρ → -(P q).re ≤ M) (n : ℕ) :
    ‖multCoeff (-a) P n‖ ≤ ρ⁻¹ ^ n * Real.exp (a * M) := by
  have h := multCoeff_cauchy ha (P := fun q => -P q) (by fun_prop) hρ
    (fun q hq => by simpa using hM q hq) n
  have e : multCoeff a (fun q => -P q) n = multCoeff (-a) P n := by
    unfold multCoeff; congr 3; ext q; simp
  rwa [e] at h

/-- Polynomial symbol: `sum_r |g_r| rho^r` bounds `|Re P|` on `|q| = rho`
(the last display of `isl:H0`). -/
theorem multCoeffInv_cauchy_poly {a : ℝ} (ha : 0 ≤ a) (K : ℕ) (g : ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) :
    ‖multCoeff (-a) (symbolP K g) n‖ ≤ ρ⁻¹ ^ n * Real.exp (a * ∑ r ∈ Icc 1 K, ‖g r‖ * ρ ^ r) := by
  refine multCoeffInv_cauchy ha (differentiable_symbolP K g) hρ (fun q hq => ?_) n
  have : ‖symbolP K g q‖ ≤ ∑ r ∈ Icc 1 K, ‖g r‖ * ρ ^ r := by
    unfold symbolP
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow, hq]
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans this)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeff_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeff_cauchy

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeffInv_cauchy_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeffInv_cauchy_poly

end FormalResearch.ModularBootstrap.Spin.SpinZ
