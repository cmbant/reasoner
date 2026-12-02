module

public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierFamily

/-!
# SPIN-Z: uniform summability of the multiplier coefficients and `isl:eq-H28`

Paper II, `spinning_integer_multipliers.tex`, `isl:H2`(2): "by `isl:eq-H4` at `rho = 2`,
`sum_k |m_k^{(-1)}| sum_n |m_n| < infinity` uniformly on `closure(Omega_{b_t})`".  For the family
`isl:eq-H3` (`multSymbol`), with `W_r = |sigma| sum_i |coef_{r,i}|` the bound of `g_r` on `Re zeta >= 0`
(`norm_polyG_le`) and `C = exp(a sum_r W_r 2^r)`, the Cauchy bound at radius `2` gives
`|m_n(zeta)|, |m_n^{(-1)}(zeta)| <= C 2^{-n}` for every `zeta` with `Re zeta >= 0`, hence
`sum_n |m_n|, sum_k |m_k^{(-1)}| <= 2 C` uniformly, and the Fubini inversion
`sum_k m_k^{(-1)} (sum_n m_n H_{k+n}) = H_0` for every bounded sequence `H` (`multSymbol_inversion`).
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The uniform constant `C = exp(a sum_{r=1}^K W_r 2^r)` of the Cauchy bound at `rho = 2`. -/
noncomputable def multCauchyConst (a : ℝ) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) : ℝ :=
  Real.exp (a * ∑ r ∈ Icc 1 K, (|σ| * ∑ i ∈ range (d + 1), |coef r i|) * 2 ^ r)

lemma multCauchyConst_pos (a : ℝ) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) :
    0 < multCauchyConst a K d coef σ := Real.exp_pos _

lemma exp_sum_le {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) :
    Real.exp (a * ∑ r ∈ Icc 1 K, ‖polyG d coef σ ζ r‖ * (2 : ℝ) ^ r) ≤
      multCauchyConst a K d coef σ := by
  unfold multCauchyConst
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) ha)
  exact mul_le_mul_of_nonneg_right (norm_polyG_le d coef σ r hζ) (by positivity)

/-- `|m_n(zeta)| <= C 2^{-n}` uniformly on `Re zeta >= 0` (`isl:eq-H4` at `rho = 2`). -/
theorem norm_multCoeff_le_two {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) (n : ℕ) :
    ‖multCoeff a (multSymbol K d coef σ ζ) n‖ ≤
      (2⁻¹ : ℝ) ^ n * multCauchyConst a K d coef σ :=
  (multSymbol_cauchy ha K d coef σ ζ (ρ := 2) two_pos n).trans
    (mul_le_mul_of_nonneg_left (exp_sum_le ha K d coef σ hζ) (by positivity))

/-- `|m_n^{(-1)}(zeta)| <= C 2^{-n}` uniformly on `Re zeta >= 0`. -/
theorem norm_multCoeffInv_le_two {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ)
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) (n : ℕ) :
    ‖multCoeff (-a) (multSymbol K d coef σ ζ) n‖ ≤
      (2⁻¹ : ℝ) ^ n * multCauchyConst a K d coef σ :=
  (multCoeffInv_cauchy_poly ha K (polyG d coef σ ζ) (ρ := 2) two_pos n).trans
    (mul_le_mul_of_nonneg_left (exp_sum_le ha K d coef σ hζ) (by positivity))

lemma summable_geom_const (C : ℝ) : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ n * C :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C

lemma tsum_geom_const {C : ℝ} : ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * C = 2 * C := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Summability of `|m_n(zeta)|` on `Re zeta >= 0`. -/
theorem summable_multCoeff {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) :
    Summable fun n => ‖multCoeff a (multSymbol K d coef σ ζ) n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_multCoeff_le_two ha K d coef σ hζ)
    (summable_geom_const _)

/-- Summability of `|m_k^{(-1)}(zeta)|` on `Re zeta >= 0`. -/
theorem summable_multCoeffInv {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) :
    Summable fun n => ‖multCoeff (-a) (multSymbol K d coef σ ζ) n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_multCoeffInv_le_two ha K d coef σ hζ)
    (summable_geom_const _)

/-- Uniform `l^1` bound: `sum_n |m_n(zeta)| <= 2 C` for every `Re zeta >= 0`. -/
theorem tsum_norm_multCoeff_le {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) :
    ∑' n, ‖multCoeff a (multSymbol K d coef σ ζ) n‖ ≤ 2 * multCauchyConst a K d coef σ := by
  rw [← tsum_geom_const]
  exact (summable_multCoeff ha K d coef σ hζ).tsum_le_tsum (norm_multCoeff_le_two ha K d coef σ hζ)
    (summable_geom_const _)

/-- Uniform `l^1` bound: `sum_k |m_k^{(-1)}(zeta)| <= 2 C` for every `Re zeta >= 0`. -/
theorem tsum_norm_multCoeffInv_le {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ)
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ∑' n, ‖multCoeff (-a) (multSymbol K d coef σ ζ) n‖ ≤ 2 * multCauchyConst a K d coef σ := by
  rw [← tsum_geom_const]
  exact (summable_multCoeffInv ha K d coef σ hζ).tsum_le_tsum
    (norm_multCoeffInv_le_two ha K d coef σ hζ) (summable_geom_const _)

/-- **`isl:eq-H28`** for the family `isl:eq-H3`: on `Re zeta >= 0`, for every bounded sequence `H`
(e.g. `H_m = H^{(8)}_{Phi,m}(b)`, bounded in `m` by `isl:H1`(1)),
`sum_k m_k^{(-1)}(zeta) (sum_n m_n(zeta) H_{k+n}) = H_0`. -/
theorem multSymbol_inversion {a : ℝ} (ha : 0 ≤ a) (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) {H : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖H n‖ ≤ B) :
    ∑' k, multCoeff (-a) (multSymbol K d coef σ ζ) k *
        ∑' n, multCoeff a (multSymbol K d coef σ ζ) n * H (k + n) = H 0 :=
  multiplier_inversion_exp (differentiable_symbolP K _) hB (summable_multCoeffInv ha K d coef σ hζ)
    (summable_multCoeff ha K d coef σ hζ)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tsum_norm_multCoeffInv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tsum_norm_multCoeffInv_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multSymbol_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multSymbol_inversion

end FormalResearch.ModularBootstrap.Spin.SpinZ
