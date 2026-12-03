module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZH13Setup
public import FormalResearch.ModularBootstrap.Spin.SpinZH13Core

/-!
# SPIN-Z: pointwise bounds on the Bromwich line for `isl:eq-H13`

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(2).  On the line `z = c + i y'`, `c = v/rho > 0`:

* `norm_one_sub_exp_neg_le`: `|1 - e^{-w}| <= |w|` for `Re w >= 0`;
* `norm_bromwich_integrand_le`: the integrand of `isl:eq-H8` is bounded by
  `|z|^{-1/2} min(2, 2 pi/|z|) exp(Re(2 pi t z - 2 pi t_*/z) + a Re P(q))` (`k >= 0`);
* `re_exponent_eq`: with `z = (v + i Y)/rho`, `t = 2 a rho^2`, `t_* = 2 a b_L^2`,
  `Re(2 pi t z - 2 pi t_*/z) = 4 pi a rho - 4 pi a rho ((1 - 2v) + v (Y + p)^2/(v^2 + Y^2))` (`isl:eq-H10`);
* `qRT_eq` (`q(z) = q_{rtilde, theta}`, `theta = arctan(Y/v)`, `isl:eq-H11`) and `phiA_mem_eRawSet`:
  the exponent `phi(Y) = phiA ...` of `SpinZH13Core` equals `a x` for an element `x` of the `E_raw` set.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `|e^x - 1| <= |x|` for `Re x <= 0`. -/
lemma norm_exp_sub_one_le_of_re_nonpos {x : ℂ} (hx : x.re ≤ 0) : ‖cexp x - 1‖ ≤ ‖x‖ := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => cexp ((s : ℂ) * x)) (x * cexp ((s : ℂ) * x)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * x) x s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x
    have h2 := (Complex.hasDerivAt_exp ((s : ℂ) * x)).scomp s h1
    exact h2.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hc : Continuous fun s : ℝ => x * cexp ((s : ℂ) * x) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
  rw [← h]
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖x * cexp ((s : ℂ) * x)‖ ≤ ‖x‖ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_exp]
    have : Real.exp ((s : ℂ) * x).re ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hs.1, hs.2]
    calc ‖x‖ * Real.exp ((s : ℂ) * x).re ≤ ‖x‖ * 1 := by gcongr
      _ = ‖x‖ := mul_one _
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) hb
  simpa using this

/-- `|1 - e^{-w}| <= |w|` for `Re w >= 0`. -/
lemma norm_one_sub_exp_neg_le {w : ℂ} (hw : 0 ≤ w.re) : ‖1 - cexp (-w)‖ ≤ ‖w‖ := by
  rw [norm_sub_rev]
  simpa using norm_exp_sub_one_le_of_re_nonpos (x := -w) (by simpa using hw)


lemma norm_cpow_neg_half {z : ℂ} (hz : z ≠ 0) : ‖z ^ (-(1 / 2 : ℂ))‖ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_of_ne_zero hz]
  simp

lemma re_inv_nonneg {z : ℂ} (hz : 0 < z.re) : 0 ≤ (1 / z).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg hz.le (Complex.normSq_nonneg _)

/-- `|1 - q| <= min(2, 2 pi/|z|)`, `q = e^{-2 pi/z}`, `Re z > 0`. -/
lemma norm_one_sub_q_le {z : ℂ} (hz : 0 < z.re) :
    ‖1 - cexp (-(2 * π) / z)‖ ≤ min 2 (2 * π / ‖z‖) := by
  have hq : ‖cexp (-(2 * π) / z)‖ ≤ 1 := bromG_norm_exp_le_one hz
  refine le_min ?_ ?_
  · calc ‖1 - cexp (-(2 * π) / z)‖ ≤ ‖(1 : ℂ)‖ + ‖cexp (-(2 * π) / z)‖ := norm_sub_le _ _
      _ ≤ 2 := by simp; linarith
  · have hw : 0 ≤ ((2 * π : ℂ) / z).re := by
      rw [show (2 * π : ℂ) / z = ((2 * π : ℝ) : ℂ) * (1 / z) by push_cast; ring,
        Complex.re_ofReal_mul]
      have := re_inv_nonneg hz
      positivity
    have := norm_one_sub_exp_neg_le hw
    rw [show -(2 * π : ℂ) / z = -((2 * π : ℂ) / z) by ring]
    refine this.trans (le_of_eq ?_)
    rw [norm_div]
    have : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
    rw [this]

/-- `|sum_n m_n q^n| = exp(a Re P(q))`. -/
lemma norm_tsum_multCoeff (a : ℝ) (K : ℕ) (g : ℕ → ℂ) (q : ℂ) :
    ‖∑' n : ℕ, multCoeff a (symbolP K g) n * q ^ n‖ = Real.exp (a * (symbolP K g q).re) := by
  rw [(hasSum_multCoeff a K g q).tsum_eq, Complex.norm_exp, Complex.re_ofReal_mul]


/-- The exponential factor: `|e^{2 pi t z - 2 pi (ts + k)/z}| <= e^{Re(2 pi t z - 2 pi ts/z)}` for `k >= 0`. -/
lemma norm_cexp_le {z : ℂ} (hz : 0 < z.re) (t k : ℝ) (ts : ℂ) (hk : 0 ≤ k) :
    ‖cexp (2 * π * t * z - 2 * π * (ts + k) / z)‖ ≤
      Real.exp ((2 * π * t * z - 2 * π * ts / z).re) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have : 2 * π * t * z - 2 * π * (ts + k) / z =
      (2 * π * t * z - 2 * π * ts / z) - ((2 * π * k : ℝ) : ℂ) * (1 / z) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.sub_re, Complex.re_ofReal_mul]
  have := re_inv_nonneg hz
  have : 0 ≤ 2 * π * k * (1 / z).re := by positivity
  linarith

/-- `N`-step factor bound: `|1 - e^{-2 pi N/z}| <= N min(2, 2 pi/|z|)` for `Re z > 0`, `N >= 1`
(`norm_one_sub_cexp_neg_le` gives `min(2, 2 pi N/|z|)`, and `min(2, N x) <= N min(2, x)` for `N >= 1`). -/
lemma norm_one_sub_cexp_neg_le_mul {z : ℂ} (hz : 0 < z.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖ ≤ (N : ℝ) * min 2 (2 * π / ‖z‖) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (norm_one_sub_cexp_neg_le hz N).trans ?_
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg N)]
  refine le_min ((min_le_left _ _).trans (by linarith)) ?_
  exact (min_le_right _ _).trans (le_of_eq (by ring))

/-- **Pointwise bound of the `N`-step `isl:eq-H8` integrand** on `Re z > 0`, `k >= 0`, `N >= 1`:
`|z^{-1/2} e^{2 pi t z - 2 pi (ts + k)/z} M(q) (1 - e^{-2 pi N/z})| <=
  N |z|^{-1/2} min(2, 2 pi/|z|) exp(Re(2 pi t z - 2 pi ts/z) + a Re P(q))`.  For `N = 1` this is
`norm_integrand_A_le`. -/
lemma norm_integrand_A_le_N (a : ℝ) (K : ℕ) (g : ℕ → ℂ) {z : ℂ} (hz : 0 < z.re) (t k : ℝ) (ts : ℂ)
    (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    ‖z ^ (-(1 / 2 : ℂ)) * cexp (2 * π * t * z - 2 * π * (ts + k) / z) *
        (∑' n : ℕ, multCoeff a (symbolP K g) n * cexp (-(2 * π) / z) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / z))‖ ≤
      (N : ℝ) * ‖z‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π / ‖z‖) *
        Real.exp ((2 * π * t * z - 2 * π * ts / z).re +
          a * (symbolP K g (cexp (-(2 * π) / z))).re) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [norm_mul, norm_mul, norm_mul, norm_cpow_neg_half hz0, norm_tsum_multCoeff]
  have h1 := norm_cexp_le hz t k ts hk
  have h2 := norm_one_sub_cexp_neg_le_mul hz hN
  rw [Real.exp_add]
  have e1 : 0 ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖cexp (2 * π * t * z - 2 * π * (ts + k) / z)‖ *
        Real.exp (a * (symbolP K g (cexp (-(2 * π) / z))).re) * ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖
      ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) * Real.exp ((2 * π * t * z - 2 * π * ts / z).re) *
        Real.exp (a * (symbolP K g (cexp (-(2 * π) / z))).re) * ((N : ℝ) * min 2 (2 * π / ‖z‖)) := by
        gcongr
    _ = _ := by ring

/-- **Pointwise bound of the `isl:eq-H8` integrand** on `Re z > 0`, `k >= 0`:
`|z^{-1/2} e^{2 pi t z - 2 pi (ts + k)/z} M(q) (1 - q)| <=
  |z|^{-1/2} min(2, 2 pi/|z|) exp(Re(2 pi t z - 2 pi ts/z) + a Re P(q))`.  The case `N = 1` of
`norm_integrand_A_le_N`. -/
lemma norm_integrand_A_le (a : ℝ) (K : ℕ) (g : ℕ → ℂ) {z : ℂ} (hz : 0 < z.re) (t k : ℝ) (ts : ℂ)
    (hk : 0 ≤ k) :
    ‖z ^ (-(1 / 2 : ℂ)) * cexp (2 * π * t * z - 2 * π * (ts + k) / z) *
        (∑' n : ℕ, multCoeff a (symbolP K g) n * cexp (-(2 * π) / z) ^ n) *
        (1 - cexp (-(2 * π) / z))‖ ≤
      ‖z‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π / ‖z‖) *
        Real.exp ((2 * π * t * z - 2 * π * ts / z).re +
          a * (symbolP K g (cexp (-(2 * π) / z))).re) := by
  have h := norm_integrand_A_le_N a K g hz t k ts hk (N := 1) le_rfl
  simpa using h

/-- `|e^w - 1| <= e^{Re w} min(2, |w|)` for `Re w >= 0`. -/
lemma norm_cexp_sub_one_le {w : ℂ} (hw : 0 ≤ w.re) :
    ‖cexp w - 1‖ ≤ Real.exp w.re * min 2 ‖w‖ := by
  have hn : ‖cexp w‖ = Real.exp w.re := Complex.norm_exp _
  have hone : 1 ≤ Real.exp w.re := Real.one_le_exp hw
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  refine le_min ?_ ?_
  · calc ‖cexp w - 1‖ ≤ ‖cexp w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.exp w.re + 1 := by simp [hn]
      _ ≤ Real.exp w.re * 2 := by linarith
  · have : cexp w - 1 = cexp w * (1 - cexp (-w)) := by
      rw [mul_sub, ← Complex.exp_add]; simp
    rw [this, norm_mul, hn]
    exact mul_le_mul_of_nonneg_left (norm_one_sub_exp_neg_le hw) (Real.exp_pos _).le

/-- `|e^{-2 pi (ts + k)/z}| <= e^{Re(-2 pi ts/z)}` for `k >= 0`, `Re z > 0`. -/
lemma norm_cexp_neg_le {z : ℂ} (hz : 0 < z.re) (k : ℝ) (ts : ℂ) (hk : 0 ≤ k) :
    ‖cexp (-(2 * π * (ts + k)) / z)‖ ≤ Real.exp ((-(2 * π * ts) / z).re) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have : -(2 * π * (ts + k)) / z = (-(2 * π * ts) / z) - ((2 * π * k : ℝ) : ℂ) * (1 / z) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.sub_re, Complex.re_ofReal_mul]
  have := re_inv_nonneg hz
  have : 0 ≤ 2 * π * k * (1 / z).re := by positivity
  linarith

/-- The `N`-step `isl:eq-H9` variant of the pointwise bound (`N >= 1`): the extra factor `e^{2 pi t z} - 1`
costs `e^{2 pi t Re z} min(2, 2 pi t |z|)`, and the factor `1 - e^{-2 pi N/z}` costs `N min(2, 2 pi/|z|)`. -/
lemma norm_integrand_B_le_N (a : ℝ) (K : ℕ) (g : ℕ → ℂ) {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 < t)
    (k : ℝ) (ts : ℂ) (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    ‖z ^ (-(1 / 2 : ℂ)) * ((cexp (2 * π * t * z) - 1) * cexp (-(2 * π * (ts + k)) / z)) *
        (∑' n : ℕ, multCoeff a (symbolP K g) n * cexp (-(2 * π) / z) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / z))‖ ≤
      (N : ℝ) * ‖z‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π * t * ‖z‖) * min 2 (2 * π / ‖z‖) *
        Real.exp ((2 * π * t * z - 2 * π * ts / z).re +
          a * (symbolP K g (cexp (-(2 * π) / z))).re) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_neg_half hz0, norm_tsum_multCoeff]
  have hw : 0 ≤ (2 * π * t * z).re := by
    rw [show (2 * π * t * z : ℂ) = ((2 * π * t : ℝ) : ℂ) * z by push_cast; ring,
      Complex.re_ofReal_mul]
    positivity
  have hnw : ‖(2 * π * t * z : ℂ)‖ = 2 * π * t * ‖z‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos, abs_of_pos ht]
  have h1 := norm_cexp_sub_one_le hw
  rw [hnw] at h1
  have h2 := norm_cexp_neg_le hz k ts hk
  have h3 := norm_one_sub_cexp_neg_le_mul hz hN
  have hre : (2 * π * t * z - 2 * π * ts / z).re =
      (2 * π * t * z).re + (-(2 * π * ts) / z).re := by
    rw [show (2 * π * t * z - 2 * π * ts / z : ℂ) = 2 * π * t * z + (-(2 * π * ts) / z) by ring,
      Complex.add_re]
  rw [hre, Real.exp_add, Real.exp_add]
  have e1 : 0 ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖z‖ ^ (-(1 / 2 : ℝ)) * (‖cexp (2 * π * t * z) - 1‖ *
          ‖cexp (-(2 * π * (ts + k)) / z)‖) * Real.exp (a * (symbolP K g (cexp (-(2 * π) / z))).re) *
          ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖
      ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) * ((Real.exp (2 * π * t * z).re * min 2 (2 * π * t * ‖z‖)) *
          Real.exp ((-(2 * π * ts) / z).re)) *
          Real.exp (a * (symbolP K g (cexp (-(2 * π) / z))).re) * ((N : ℝ) * min 2 (2 * π / ‖z‖)) := by
        gcongr
    _ = _ := by ring

/-- The `isl:eq-H9` variant of the pointwise bound: the extra factor `e^{2 pi t z} - 1` costs
`e^{2 pi t Re z} min(2, 2 pi t |z|)`.  The case `N = 1` of `norm_integrand_B_le_N`. -/
lemma norm_integrand_B_le (a : ℝ) (K : ℕ) (g : ℕ → ℂ) {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 < t)
    (k : ℝ) (ts : ℂ) (hk : 0 ≤ k) :
    ‖z ^ (-(1 / 2 : ℂ)) * ((cexp (2 * π * t * z) - 1) * cexp (-(2 * π * (ts + k)) / z)) *
        (∑' n : ℕ, multCoeff a (symbolP K g) n * cexp (-(2 * π) / z) ^ n) *
        (1 - cexp (-(2 * π) / z))‖ ≤
      ‖z‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π * t * ‖z‖) * min 2 (2 * π / ‖z‖) *
        Real.exp ((2 * π * t * z - 2 * π * ts / z).re +
          a * (symbolP K g (cexp (-(2 * π) / z))).re) := by
  have h := norm_integrand_B_le_N a K g hz ht k ts hk (N := 1) le_rfl
  simpa using h


/-! ### The line `z = (v + i Y)/rho` -/

/-- The Bromwich line point `z(Y) = (v + i Y)/rho`. -/
noncomputable def linePt (ρ v Y : ℝ) : ℂ := ((v : ℂ) + (Y : ℂ) * I) / (ρ : ℂ)

lemma linePt_re {ρ v : ℝ} (Y : ℝ) : (linePt ρ v Y).re = v / ρ := by
  unfold linePt
  rw [Complex.div_ofReal_re]
  simp

lemma linePt_norm {ρ v : ℝ} (hρ : 0 < ρ) (Y : ℝ) :
    ‖linePt ρ v Y‖ = Real.sqrt (v ^ 2 + Y ^ 2) / ρ := by
  unfold linePt
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_def]
  congr 2
  simp [Complex.normSq_apply, sq]

lemma linePt_eq {ρ v : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    (((v / ρ : ℝ) : ℂ) + y * I) = linePt ρ v (ρ * y) := by
  unfold linePt
  have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  push_cast
  field_simp

/-- `Re(2 pi/z) = 2 pi rho v/(v^2 + Y^2)` on the line. -/
lemma re_two_pi_div_linePt {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (Y : ℝ) :
    (-(2 * π : ℂ) / linePt ρ v Y).re = -(2 * π * ρ * v / (v ^ 2 + Y ^ 2)) := by
  unfold linePt
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hvY : (v : ℂ) + (Y : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : ((v : ℂ) + Y * I) * ((v : ℂ) - Y * I) = (v : ℂ) ^ 2 + (Y : ℂ) ^ 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  have hvY' : (v : ℂ) - (Y : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [show -(2 * π : ℂ) / (((v : ℂ) + (Y : ℂ) * I) / (ρ : ℂ)) =
      -(2 * π * ρ : ℝ) * ((v : ℂ) - (Y : ℂ) * I) / ((v ^ 2 + Y ^ 2 : ℝ) : ℂ) by
    rw [show (((v ^ 2 + Y ^ 2 : ℝ)) : ℂ) = ((v : ℂ) + Y * I) * ((v : ℂ) - Y * I) by
      push_cast; exact h2.symm]
    push_cast
    field_simp]
  rw [Complex.div_ofReal_re]
  simp
  ring


/-- **`isl:eq-H10`** on the line: with `t = 2 a rho^2`, `t_* = 2 a (p + i v)^2`,
`Re(2 pi t z - 2 pi t_*/z) = 4 pi a rho - 4 pi a rho ((1 - 2v) + v (Y + p)^2/(v^2 + Y^2))`. -/
lemma re_exponent_eq {a ρ v t : ℝ} (p : ℝ) (hρ : 0 < ρ) (hv : 0 < v) (ht : t = 2 * a * ρ ^ 2) (Y : ℝ) :
    (2 * π * t * linePt ρ v Y -
        2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v Y).re =
      4 * π * a * ρ + (-(4 * π * a * ρ)) * ((1 - 2 * v) + v * (Y + p) ^ 2 / (v ^ 2 + Y ^ 2)) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hvY : (v : ℂ) + (Y : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hden : v ^ 2 + Y ^ 2 ≠ 0 := by positivity
  have hc : 2 * π * t * linePt ρ v Y -
      2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v Y =
      ((4 * π * a * ρ : ℝ) : ℂ) * (((v : ℂ) + Y * I) - ((p : ℂ) + v * I) ^ 2 / ((v : ℂ) + Y * I)) := by
    unfold linePt
    rw [ht]
    push_cast
    field_simp
    ring
  rw [hc, Complex.re_ofReal_mul]
  have := eqH10_re p v Y hden
  rw [show ((v : ℂ) + Y * I - ((p : ℂ) + v * I) ^ 2 / ((v : ℂ) + Y * I)).re =
    1 - (1 - 2 * v) - v * (Y + p) ^ 2 / (v ^ 2 + Y ^ 2) by linarith]
  ring

/-- **`isl:eq-H11`, the `q`-factor**: `q(z) = e^{-2 pi/z} = q_{rtilde, theta}` with
`rtilde = 2 pi rho/(u^2 + 1/4)`, `theta = arctan(Y/v)`. -/
lemma cexp_eq_qRT {ρ v : ℝ} (u : ℝ) (hρ : 0 < ρ) (hv : 0 < v) (Y : ℝ) :
    cexp (-(2 * π : ℂ) / linePt ρ v Y) =
      qRT u v (2 * π * ρ / (u ^ 2 + 1 / 4)) (Real.arctan (Y / v)) := by
  unfold qRT
  congr 1
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hs : 0 < Real.sqrt (v ^ 2 + Y ^ 2) := sqrt_vY_pos hv Y
  set s := Real.sqrt (v ^ 2 + Y ^ 2) with hsdef
  have hs2 : s ^ 2 = v ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : Real.sqrt (1 + (Y / v) ^ 2) = s / v := by
    rw [show 1 + (Y / v) ^ 2 = (s / v) ^ 2 by field_simp; linarith, Real.sqrt_sq (by positivity)]
  have hcos : Real.cos (Real.arctan (Y / v)) = v / s := by
    rw [Real.cos_arctan, hsq]; field_simp
  have hsin : Real.sin (Real.arctan (Y / v)) = Y / s := by
    rw [Real.sin_arctan, hsq]; field_simp
  rw [cexp_neg_mul_I, hcos, hsin]
  have hvY : (v : ℂ) + (Y : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hvY' : (v : ℂ) - (Y : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : ((v : ℂ) + Y * I) * ((v : ℂ) - Y * I) = (s : ℂ) ^ 2 := by
    have : ((s ^ 2 : ℝ) : ℂ) = ((v ^ 2 + Y ^ 2 : ℝ) : ℂ) := by rw [hs2]
    push_cast at this
    rw [this]
    ring_nf; rw [Complex.I_sq]; ring
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hu : (u : ℂ) ^ 2 + 1 / 4 ≠ 0 := by
    have : (0 : ℝ) < u ^ 2 + 1 / 4 := by positivity
    have h' : ((u ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
    simpa using h'
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  unfold linePt
  push_cast
  field_simp
  have h4 : (u : ℂ) ^ 2 * 4 + 1 ≠ 0 := by
    intro h; apply hu; linear_combination h / 4
  have h5 : ((v : ℂ) + Y * I) * ((u : ℂ) ^ 2 * 4 + 1) * ((v : ℂ) - Y * I) /
      ((u : ℂ) ^ 2 * 4 + 1) = ((v : ℂ) + Y * I) * ((v : ℂ) - Y * I) := by
    field_simp
  rw [h5, h2]


/-- `Re P(q(z))` on the line. -/
noncomputable def prLine (K : ℕ) (g : ℕ → ℂ) (ρ v : ℝ) (Y : ℝ) : ℝ :=
  (symbolP K g (cexp (-(2 * π : ℂ) / linePt ρ v Y))).re

lemma spinZRho_sq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : t = 2 * a * spinZRho a t ^ 2 := by
  unfold spinZRho
  rw [Real.sq_sqrt (div_pos ht (by linarith)).le]
  field_simp

lemma spinZRho_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < spinZRho a t :=
  Real.sqrt_pos.mpr (div_pos ht (by linarith))

/-- The exponent `phi(Y)` of `SpinZH13Core` is `a x` for an element `x` of the `E_raw` set
(`isl:eq-H11` + `isl:eq-H10`; `rtilde = 2 pi rho/(u^2 + 1/4)`, `theta = arctan(Y/v)`). -/
lemma phiA_eq_mem (K : ℕ) (g : ℕ → ℂ) {a t u Δ p v : ℝ} (ha : 0 < a) (ht : 0 < t) (hv : 0 < v)
    (hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ)) (Y : ℝ) :
    ∃ x ∈ eRawSet K g u Δ p v,
      phiA a (spinZRho a t) v p (prLine K g (spinZRho a t) v) Y = a * x := by
  set ρ := spinZRho a t with hρdef
  have hρ : 0 < ρ := spinZRho_pos ha ht
  have ht2 : t = 2 * a * ρ ^ 2 := spinZRho_sq ha ht
  have hr : spinZRtilde u a t = 2 * π * ρ / (u ^ 2 + 1 / 4) := rfl
  have hr0 : 0 ≤ spinZRtilde u a t := by rw [hr]; positivity
  have h11 := eqH11 (y := Y) ha ht hv hb
  have hsq : 2 * π * Real.sqrt (2 * a * t) = 4 * π * a * ρ := by
    rw [ht2, show 2 * a * (2 * a * ρ ^ 2) = (2 * a * ρ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  have hre := re_exponent_eq (a := a) (t := t) p hρ hv ht2 Y
  have hline : linePt ρ v Y = ((v : ℂ) + Y * I) / (spinZRho a t : ℂ) := rfl
  rw [← hline, hsq] at h11
  set x : ℝ := -(spinZRtilde u a t) *
      (8 * v ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) +
        2 * (u ^ 2 + 1 / 4) * (p ^ 2 + v ^ 2) / v *
          Real.sin (Real.arctan (Y / v) - Real.arctan (-p / v)) ^ 2) +
      (symbolP K g (qRT u v (spinZRtilde u a t) (Real.arctan (Y / v)))).re with hx
  refine ⟨x, ⟨spinZRtilde u a t, Real.arctan (Y / v), hr0, Real.neg_pi_div_two_lt_arctan _,
    Real.arctan_lt_pi_div_two _, hx⟩, ?_⟩
  have hq : cexp (-(2 * π : ℂ) / linePt ρ v Y) = qRT u v (spinZRtilde u a t) (Real.arctan (Y / v)) :=
    cexp_eq_qRT u hρ hv Y
  have h11' : (2 * π * t * linePt ρ v Y -
        2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v Y).re - 4 * π * a * ρ =
      a * (-(spinZRtilde u a t) *
      (8 * v ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) +
        2 * (u ^ 2 + 1 / 4) * (p ^ 2 + v ^ 2) / v *
          Real.sin (Real.arctan (Y / v) - Real.arctan (-p / v)) ^ 2)) := by
    rw [← h11]; field_simp
  unfold phiA prLine
  rw [hq, hx]
  rw [hre] at h11'
  linarith

end FormalResearch.ModularBootstrap.Spin.SpinZ
