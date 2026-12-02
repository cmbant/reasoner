module

public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierInverse
public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the pure-exponential multiplier family `isl:eq-H3`

Paper II, `spinning_integer_multipliers.tex`, `isl:H0`: with `tau(zeta) = (zeta - 1)/(zeta + 1)`
(`tauC`), `phi_3(zeta) = (zeta/(zeta + 0.15))^3` (`phi3`), a scale `sigma` and real polynomials `p_r`,
`g_r(zeta) = sigma phi_3(zeta) p_r(tau(zeta))` (`polyG`) and `P(q; zeta) = sum_{r=1}^K g_r(zeta) q^r`
(`symbolP`).  Proved here: on `Re zeta >= 0`, `|tau| <= 1`, `|zeta/(zeta + delta)| <= 1`,
`|phi_3(zeta)| <= (|zeta|/delta)^3` (vanishing to order 3 at `zeta = 0`), `g_r` is bounded by
`|sigma| sum_i |coeff_i p_r|`, continuous on `Re zeta >= 0` and holomorphic on `Re zeta > 0`, and real
on `zeta >= 0`.  The coefficients `m_n(zeta) = multCoeff 1 (P(.; zeta)) n` obey `isl:eq-H4`
(`multCoeff_cauchy`) and `M^{-1} M = 1` (`multCoeff_convolution`).
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `P(q; zeta) = sum_{r=1}^K g_r(zeta) q^r` with `g_r = polyG` of `SpinZEnclosures`. -/
noncomputable def multSymbol (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (ζ : ℂ) (q : ℂ) : ℂ :=
  symbolP K (polyG d coef σ ζ) q

lemma phi3_eq (ζ : ℂ) : phi3 ζ = (ζ / (ζ + (((15 / 100 : ℝ)) : ℂ))) ^ 3 := by
  unfold phi3; push_cast; rfl

lemma norm_le_of_normSq_le {z w : ℂ} (h : Complex.normSq z ≤ Complex.normSq w) : ‖z‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]; exact h

lemma norm_le_norm_add_pos {ζ : ℂ} (hζ : 0 ≤ ζ.re) {c : ℝ} (_hc : 0 < c) : ‖ζ‖ ≤ ‖ζ + c‖ := by
  apply norm_le_of_normSq_le
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

lemma norm_sub_le_norm_add_pos {ζ : ℂ} (hζ : 0 ≤ ζ.re) {c : ℝ} (hc : 0 < c) : ‖ζ - c‖ ≤ ‖ζ + c‖ := by
  apply norm_le_of_normSq_le
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

lemma le_norm_add_pos {ζ : ℂ} (hζ : 0 ≤ ζ.re) {c : ℝ} (_hc : 0 < c) : c ≤ ‖ζ + c‖ := by
  have := Complex.re_le_norm (ζ + c)
  simp only [Complex.add_re, Complex.ofReal_re] at this
  linarith

lemma add_ofReal_ne_zero {ζ : ℂ} (hζ : 0 ≤ ζ.re) {c : ℝ} (hc : 0 < c) : ζ + c ≠ 0 := by
  intro e
  have := le_norm_add_pos hζ hc
  rw [e] at this; simp at this; linarith

/-- `|tau(zeta)| <= 1` on `Re zeta >= 0`. -/
lemma norm_tauC_le_one {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖tauC ζ‖ ≤ 1 := by
  unfold tauC
  have h1 := add_ofReal_ne_zero hζ (c := 1) one_pos
  have h2 := norm_sub_le_norm_add_pos hζ (c := 1) one_pos
  simp only [Complex.ofReal_one] at h1 h2
  rw [norm_div, div_le_one (norm_pos_iff.mpr h1)]
  exact h2

/-- `|zeta/(zeta + delta)| <= 1` on `Re zeta >= 0`. -/
lemma norm_ratio_le_one {ζ : ℂ} (hζ : 0 ≤ ζ.re) {δ : ℝ} (hδ : 0 < δ) : ‖ζ / (ζ + δ)‖ ≤ 1 := by
  have h1 := add_ofReal_ne_zero hζ hδ
  rw [norm_div, div_le_one (norm_pos_iff.mpr h1)]
  exact norm_le_norm_add_pos hζ hδ

lemma delta_pos : (0 : ℝ) < 15 / 100 := by norm_num

/-- `phi_3` is bounded by `1` on `Re zeta >= 0`. -/
lemma norm_phi3_le_one {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖phi3 ζ‖ ≤ 1 := by
  rw [phi3_eq, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_ratio_le_one hζ delta_pos)

/-- `phi_3` vanishes to order `3` at `zeta = 0`: `|phi_3(zeta)| <= (|zeta|/0.15)^3`. -/
lemma norm_phi3_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖phi3 ζ‖ ≤ (‖ζ‖ / (15 / 100)) ^ 3 := by
  rw [phi3_eq, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) delta_pos (le_norm_add_pos hζ delta_pos)

lemma norm_aeval_le_sum {d : ℕ} {c : ℕ → ℝ} {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    ‖∑ k ∈ range (d + 1), (c k : ℂ) * τ ^ k‖ ≤ ∑ k ∈ range (d + 1), |c k| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |c k| * ‖τ‖ ^ k ≤ |c k| * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hτ) (abs_nonneg _)
    _ = |c k| := mul_one _

/-- `g_r` is bounded on `Re zeta >= 0` by `|sigma| sum_k |coef_{r,k}|`. -/
theorem norm_polyG_le (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (r : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖polyG d coef σ ζ r‖ ≤ |σ| * ∑ k ∈ range (d + 1), |coef r k| := by
  unfold polyG
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_phi3_le_one hζ
  have h2 := norm_aeval_le_sum (d := d) (c := coef r) (norm_tauC_le_one hζ)
  calc |σ| * ‖phi3 ζ‖ * ‖∑ k ∈ range (d + 1), (coef r k : ℂ) * tauC ζ ^ k‖
      ≤ |σ| * 1 * (∑ k ∈ range (d + 1), |coef r k|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma differentiableAt_tau {ζ : ℂ} (h : ζ + 1 ≠ 0) : DifferentiableAt ℂ tauC ζ := by
  unfold tauC
  exact (differentiableAt_id.sub_const 1).div (differentiableAt_id.add_const 1) h

/-- `g_r` is holomorphic near every point of `Re zeta >= 0`: continuous on `Re zeta >= 0`,
holomorphic on `Re zeta > 0`. -/
theorem polyG_differentiableAt (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (r : ℕ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) : DifferentiableAt ℂ (fun z => polyG d coef σ z r) ζ := by
  have h1 := add_ofReal_ne_zero hζ delta_pos
  have h2 : ζ + 1 ≠ 0 := by
    have := add_ofReal_ne_zero hζ (c := 1) one_pos
    simpa using this
  have hph : DifferentiableAt ℂ phi3 ζ := by
    have : phi3 = fun z => (z / (z + (((15 / 100 : ℝ)) : ℂ))) ^ 3 := funext phi3_eq
    rw [this]
    exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z) ζ).div
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z + (((15 / 100 : ℝ)) : ℂ)) ζ) h1).pow 3
  unfold polyG
  exact ((differentiableAt_const _).mul hph).mul
    (DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul ((differentiableAt_tau h2).pow k))

/-- `g_r` is real on `zeta >= 0`. -/
theorem polyG_real (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (r : ℕ) (x : ℝ) :
    (polyG d coef σ (x : ℂ) r).im = 0 := by
  have h1 : phi3 (x : ℂ) = (((x / (x + 15 / 100)) ^ 3 : ℝ) : ℂ) := by
    unfold phi3; push_cast; rfl
  have h2 : tauC (x : ℂ) = (((x - 1) / (x + 1) : ℝ) : ℂ) := by
    unfold tauC; push_cast; rfl
  unfold polyG
  rw [h1, h2]
  have : (σ : ℂ) * (((x / (x + 15 / 100)) ^ 3 : ℝ) : ℂ) *
      ∑ k ∈ range (d + 1), (coef r k : ℂ) * (((x - 1) / (x + 1) : ℝ) : ℂ) ^ k =
      ((σ * (x / (x + 15 / 100)) ^ 3 *
        ∑ k ∈ range (d + 1), coef r k * ((x - 1) / (x + 1)) ^ k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this]
  exact Complex.ofReal_im _

/-- **`isl:eq-H4`** for the family `isl:eq-H3`: Cauchy bound for `m_n(zeta)` at every radius. -/
theorem multSymbol_cauchy {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (ζ : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ‖multCoeff a (multSymbol K d coef σ ζ) n‖ ≤
      ρ⁻¹ ^ n * Real.exp (a * ∑ r ∈ Icc 1 K, ‖polyG d coef σ ζ r‖ * ρ ^ r) := by
  refine multCoeff_cauchy ha (differentiable_symbolP K _) hρ (fun q hq => ?_) n
  have : ‖multSymbol K d coef σ ζ q‖ ≤ ∑ r ∈ Icc 1 K, ‖polyG d coef σ ζ r‖ * ρ ^ r := by
    unfold multSymbol symbolP
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow, hq]
  exact (Complex.re_le_norm _).trans this

/-- `M^{-1} M = 1` for the family `isl:eq-H3`. -/
theorem multSymbol_convolution {a : ℝ} (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (ζ : ℂ) (m : ℕ) :
    ∑ kl ∈ antidiagonal m, multCoeff (-a) (multSymbol K d coef σ ζ) kl.1 *
        multCoeff a (multSymbol K d coef σ ζ) kl.2 = if m = 0 then 1 else 0 :=
  multCoeff_convolution (differentiable_symbolP K _) m

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_polyG_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_polyG_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multSymbol_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multSymbol_cauchy

end FormalResearch.ModularBootstrap.Spin.SpinZ
