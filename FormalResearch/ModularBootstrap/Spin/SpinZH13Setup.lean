module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierCauchy
public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichH11
public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichSubtract

/-!
# SPIN-Z: definitions and algebra for `isl:eq-H13`

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(2).  For a polynomial symbol `P(q) = sum_{r=1}^K g_r q^r`
(`symbolP K g`; `g_r = g_r(zeta)` at the fixed `zeta = -i/s` of the strip edge) with `W = sum |g_r|` and
`m_n = multCoeff a (symbolP K g) n` (the coefficients of `M(q) = exp(a P(q))`):

* `qRT u v r theta` is `q_{r,theta} = exp(-((u^2 + 1/4)/v) r cos theta e^{-i theta})`;
* `eRaw K g u Delta p v` is the raw strip-edge exponent `E_raw(u, Delta)` of `isl:eq-H12` (`b_L = p + i v`);
* `K1M a m k w t` is `K_1^{(M,k)}(w; 2t) = sum_n m_n (C_1(S + n, t) - C_1(S + n + 1, t))`, `S = 2 a w^2 + k`;
* the elementary facts `v in [2/5, 1/2]`, `p <= u + 1/2` for `b_L = p + i v`, `Delta in [0, 2/25]`
  (the paper's `v_L in [0.41, 0.5]`, `p_L <= u + 0.5`);
* `|P(q)| <= W |q|` on `|q| <= 1`, `|q_{r,theta}| <= 1`, boundedness of the `E_raw` set by `W` and the
  lower bound `E_raw >= -W` (the paper's "`E_raw >= -W_max` at `r = 0`");
* the Taylor identity `sum_n m_n q^n = exp(a P(q))` and `sum |m_n| < infinity`.

Class: proved.
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `q_{r,theta} = exp(-((u^2 + 1/4)/v) r cos theta e^{-i theta})` (`isl:eq-H11`). -/
noncomputable def qRT (u v r θ : ℝ) : ℂ :=
  cexp (-((((u ^ 2 + 1 / 4) / v * r * Real.cos θ : ℝ) : ℂ) * cexp (-(θ : ℂ) * I)))

/-- The set whose supremum is the raw strip-edge exponent `E_raw(u, Delta)` of `isl:eq-H12`. -/
def eRawSet (K : ℕ) (g : ℕ → ℂ) (u Δ p v : ℝ) : Set ℝ :=
  {x | ∃ r θ : ℝ, 0 ≤ r ∧ -(π / 2) < θ ∧ θ < π / 2 ∧
    x = -r * (8 * v ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) +
        2 * (u ^ 2 + 1 / 4) * (p ^ 2 + v ^ 2) / v *
          Real.sin (θ - Real.arctan (-p / v)) ^ 2) + (symbolP K g (qRT u v r θ)).re}

/-- **`isl:eq-H12`**: the raw strip-edge exponent
`E_raw(u, Delta) = sup_{r >= 0, theta in (-pi/2, pi/2)} { -r [ ... ] + Re P(q_{r,theta}) }`,
with `b_L = p + i v` (`p = p_L`, `v = v_L`). -/
noncomputable def eRaw (K : ℕ) (g : ℕ → ℂ) (u Δ p v : ℝ) : ℝ := sSup (eRawSet K g u Δ p v)

/-- `K_1^{(M,k)}(w; 2t) = sum_n m_n (C_1(2 a w^2 + k + n, t) - C_1(2 a w^2 + k + n + 1, t))`
(the left side of `isl:eq-H8`). -/
noncomputable def K1M (a : ℝ) (m : ℕ → ℂ) (k : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, m n * (chiC 1 (2 * a * w ^ 2 + k + n) (t : ℂ) - chiC 1 (2 * a * w ^ 2 + k + n + 1) (t : ℂ))

/-- `N`-step form `K_1^{(M,k)}(w; 2t; N) = sum_n m_n (C_1(2 a w^2 + k + n, t) - C_1(2 a w^2 + k + n + N, t))`,
the left side of the `N`-step Bromwich identity `bromwich_series_N` (`N = 1` is `K1M`). -/
noncomputable def K1M_N (a : ℝ) (m : ℕ → ℂ) (k : ℝ) (w : ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑' n : ℕ, m n * (chiC 1 (2 * a * w ^ 2 + k + n) (t : ℂ) - chiC 1 (2 * a * w ^ 2 + k + n + N) (t : ℂ))

/-- The `N = 1` case of `K1M_N` is `K1M`. -/
lemma K1M_N_one (a : ℝ) (m : ℕ → ℂ) (k : ℝ) (w : ℂ) (t : ℝ) : K1M_N a m k w t 1 = K1M a m k w t := by
  simp [K1M_N, K1M]

/-- `v_L` and `p_L`: `v in [2/5, 1/2]` and `p <= u + 1/2` for `(p + i v)^2 = (u + i/2)^2 + Delta`,
`p >= 0`, `v > 0`, `0 <= Delta <= 2/25` (the paper's `v_L in [0.41, 0.5]`, `p_L <= u + 0.5`). -/
lemma bL_bounds {u Δ p v : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 2 / 25) (hv : 0 < v)
    (hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ)) :
    v ≤ 1 / 2 ∧ 2 / 5 ≤ v ∧ p ≤ |u| + 1 / 2 := by
  have hre := congrArg Complex.re hb
  have him := congrArg Complex.im hb
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_re,
    Complex.div_im] at hre him
  norm_num at hre him
  have h1 : p ^ 2 - v ^ 2 = u ^ 2 - 1 / 4 + Δ := by linarith
  have h2 : 2 * p * v = u := by linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    rw [not_le] at h
    have h3 : p ^ 2 * (2 * v) ^ 2 = u ^ 2 := by rw [← h2]; ring
    have h4 : 1 < (2 * v) ^ 2 := by nlinarith
    nlinarith [sq_nonneg p, sq_nonneg u]
  · by_contra h
    rw [not_le] at h
    have h3 : p ^ 2 * (2 * v) ^ 2 = u ^ 2 := by rw [← h2]; ring
    have h4 : (2 * v) ^ 2 < 16 / 25 := by nlinarith
    nlinarith [sq_nonneg p, sq_nonneg u]
  · have h3 : p ^ 2 ≤ u ^ 2 + 2 / 25 := by
      have : v ^ 2 ≤ 1 / 4 := by
        by_contra h
        rw [not_le] at h
        have h5 : p ^ 2 * (2 * v) ^ 2 = u ^ 2 := by rw [← h2]; ring
        nlinarith [sq_nonneg p, sq_nonneg u]
      nlinarith
    nlinarith [sq_nonneg (p - |u| - 1 / 2), abs_nonneg u, sq_abs u]


/-- `|P(q)| <= W |q|` for `|q| <= 1`, `W = sum_r |g_r|`. -/
lemma norm_symbolP_le (K : ℕ) (g : ℕ → ℂ) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖symbolP K g q‖ ≤ (∑ r ∈ Finset.Icc 1 K, ‖g r‖) * ‖q‖ := by
  unfold symbolP
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [norm_mul, norm_pow]
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have : ‖q‖ ^ r ≤ ‖q‖ := by
    calc ‖q‖ ^ r ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hq hr1
      _ = ‖q‖ := pow_one _
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

/-- The Taylor identity: `sum_n m_n q^n = exp(a P(q))` (`M(q) = exp(a P(q))` is entire). -/
lemma hasSum_multCoeff (a : ℝ) (K : ℕ) (g : ℕ → ℂ) (q : ℂ) :
    HasSum (fun n : ℕ => multCoeff a (symbolP K g) n * q ^ n) (cexp (a * symbolP K g q)) := by
  have hf : Differentiable ℂ (fun q => cexp (a * symbolP K g q)) := by
    have := differentiable_symbolP K g
    fun_prop
  have h := Complex.hasSum_taylorSeries_of_entire hf 0 q
  convert h using 1
  ext n
  unfold multCoeff
  simp only [sub_zero, smul_eq_mul]
  rw [div_eq_inv_mul]
  ring

/-- `sum |m_n| < infinity` (Cauchy bound at radius `2`, `isl:eq-H4`). -/
lemma summable_norm_multCoeff {a : ℝ} (ha : 0 ≤ a) (K : ℕ) (g : ℕ → ℂ) :
    Summable fun n : ℕ => ‖multCoeff a (symbolP K g) n‖ := by
  have hb : ∀ n : ℕ, ‖multCoeff a (symbolP K g) n‖ ≤
      (2⁻¹ : ℝ) ^ n * Real.exp (a * ∑ r ∈ Finset.Icc 1 K, ‖g r‖ * 2 ^ r) := by
    intro n
    have := multCoeff_cauchy ha (differentiable_symbolP K g) (ρ := 2)
      (M := ∑ r ∈ Finset.Icc 1 K, ‖g r‖ * 2 ^ r) two_pos (fun q hq => ?_) n
    · simpa using this
    · have : ‖symbolP K g q‖ ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ * 2 ^ r := by
        unfold symbolP
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_pow, hq]
      exact (Complex.re_le_norm _).trans this
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)

/-- `e^{-i theta} = cos theta - i sin theta`. -/
lemma cexp_neg_mul_I (θ : ℝ) : cexp (-(θ : ℂ) * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
  rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `|q_{r,theta}| <= 1` for `r >= 0`, `|theta| < pi/2`, `v > 0`. -/
lemma norm_qRT_le_one {u v r θ : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (hθ : -(π / 2) < θ) (hθ' : θ < π / 2) :
    ‖qRT u v r θ‖ ≤ 1 := by
  unfold qRT
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨hθ.le, hθ'.le⟩
  rw [cexp_neg_mul_I θ]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul]
  have : 0 ≤ (u ^ 2 + 1 / 4) / v * r * Real.cos θ * Real.cos θ := by positivity
  linarith


/-- Every element of the `E_raw` set is `<= W = sum_r |g_r|`. -/
lemma eRawSet_le (K : ℕ) (g : ℕ → ℂ) {u Δ p v : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 < v) {x : ℝ}
    (hx : x ∈ eRawSet K g u Δ p v) : x ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ := by
  obtain ⟨r, θ, hr, hθ, hθ', rfl⟩ := hx
  have h1 : 0 ≤ 8 * v ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) := by positivity
  have h2 : 0 ≤ 2 * (u ^ 2 + 1 / 4) * (p ^ 2 + v ^ 2) / v *
      Real.sin (θ - Real.arctan (-p / v)) ^ 2 := by positivity
  have h3 : -r * (8 * v ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) +
      2 * (u ^ 2 + 1 / 4) * (p ^ 2 + v ^ 2) / v * Real.sin (θ - Real.arctan (-p / v)) ^ 2) ≤ 0 := by
    have := mul_nonneg hr (add_nonneg h1 h2)
    linarith
  have hq := norm_qRT_le_one (u := u) hv hr hθ hθ'
  have h4 : (symbolP K g (qRT u v r θ)).re ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ := by
    refine (Complex.re_le_norm _).trans ((norm_symbolP_le K g hq).trans ?_)
    have : 0 ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith [norm_nonneg (qRT u v r θ)]
  linarith

lemma bddAbove_eRawSet (K : ℕ) (g : ℕ → ℂ) {u Δ p v : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 < v) :
    BddAbove (eRawSet K g u Δ p v) := ⟨_, fun _ hx => eRawSet_le K g hΔ hv hx⟩

/-- Each element of the `E_raw` set is `<= E_raw`. -/
lemma le_eRaw (K : ℕ) (g : ℕ → ℂ) {u Δ p v : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 < v) {x : ℝ}
    (hx : x ∈ eRawSet K g u Δ p v) : x ≤ eRaw K g u Δ p v :=
  le_csSup (bddAbove_eRawSet K g hΔ hv) hx

/-- `E_raw >= -W` (the value at `r = 0`, `theta = 0`). -/
lemma neg_le_eRaw (K : ℕ) (g : ℕ → ℂ) {u Δ p v : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 < v) :
    -(∑ r ∈ Finset.Icc 1 K, ‖g r‖) ≤ eRaw K g u Δ p v := by
  have hmem : (symbolP K g (qRT u v 0 0)).re ∈ eRawSet K g u Δ p v :=
    ⟨0, 0, le_rfl, by linarith [Real.pi_pos], by linarith [Real.pi_pos], by simp⟩
  have hq : qRT u v 0 0 = 1 := by simp [qRT]
  have h1 := le_eRaw K g hΔ hv hmem
  have h2 : ‖symbolP K g 1‖ ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ := by
    simpa using norm_symbolP_le K g (q := 1) (by simp)
  rw [hq] at h1
  have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h2)
  linarith

end FormalResearch.ModularBootstrap.Spin.SpinZ
