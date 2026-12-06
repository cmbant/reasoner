module

public import Mathlib
public import FormalResearch.ModularBootstrap.PoissonJensen.HalfPlaneJensen
public import FormalResearch.ModularBootstrap.PoissonJensen.HalfPlanePoisson
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitJensen
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL21

/-!
# SPIN-Z Part L (L1b, part i): weighted slit Poisson--Jensen bound (`isl:eq-F29a`)

Paper II, `spinning_integer_poincare.tex`, Section `isl:F4`, equation `isl:eq-F29a`.

For an even, real-symmetric holomorphic function `h` on the slit strip `Ω_{b_t}` (`0 ≤ b_t ≤ B₀`)
with linear exponential growth `‖h b‖ ≤ exp(K (1 + |Re b|))` on vertical end-caps, continuous
boundary limits on the upper slit face and upper strip edge, a weighted slit `L¹` bound `B_s`,
and a polynomial-exponential edge bound `B_e`, we establish:
1. Outer damping `outerB0 ζ = (ζ² + 1) / (ζ + 1)²` on `{Re ζ ≥ 0}` with exact Poisson integral
   cancellation `uhp_log_outerB0_poisson` (proved from `halfPlane_poisson_re` on regularized
   factors `log ((z - c + i ε)/(z + i))` as `ε ↓ 0`).
2. Damped slit-strip Poisson--Jensen inequalities (`slitStrip_damped_poissonJensen` for `b_t > 0`
   and `halfStrip_damped_poissonJensen` for `b_t = 0`), with explicit folded Poisson integrals
   in the half-plane chart.
3. The full weighted slit Poisson--Jensen estimate **`spinZ_eqF29a`** (`isl:eq-F29a`) for
   `0 < b_t ≤ B₀` and **`spinZ_eqF29a_zero`** for `b_t = 0`, using a direct `v`-density bound
   and the change-of-variables split `log f(x(v)) = log(f(x(v)) x'(v)) - log x'(v)` instead of
   `L^{3/2}` Hölder, with constants `(C, P)` depending only on `(B₀, Z, p, q)`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Outer damping factor `B₀(ζ)` and exact Poisson cancellation -/

/-- Outer damping function `B₀(ζ) = (ζ² + 1) / (ζ + 1)²` on the closed right half-plane
(outer damping: `|B₀(ζ_{b_t}(R + iy))| ≤ (1+A)/sinh²(πR)`). -/
noncomputable def outerB0 (ζ : ℂ) : ℂ :=
  (ζ ^ 2 + 1) / (ζ + 1) ^ 2

lemma add_one_ne_zero_of_re_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ζ + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma outerB0_ne_zero_of_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) : outerB0 ζ ≠ 0 := by
  unfold outerB0
  refine div_ne_zero ?_ (pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hζ.le))
  have h := one_add_sq_ne_zero_of_re_pos hζ
  rwa [add_comm] at h

lemma outerB0_conj (ζ : ℂ) : outerB0 (starRingEnd ℂ ζ) = starRingEnd ℂ (outerB0 ζ) := by
  unfold outerB0
  simp [map_div₀, map_add, map_pow]

/-- On the closed right half-plane `{Re ζ ≥ 0}`, `‖outerB0 ζ‖ ≤ 1`. -/
theorem norm_outerB0_le_one {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ‖outerB0 ζ‖ ≤ 1 := by
  unfold outerB0
  have hden : (ζ + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hζ)
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
  have hsq : ‖ζ ^ 2 + 1‖ ^ 2 ≤ ‖(ζ + 1) ^ 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    have hdiff :
        ((ζ.re + 1) * (ζ.re + 1) - (ζ.im + 0) * (ζ.im + 0)) *
            ((ζ.re + 1) * (ζ.re + 1) - (ζ.im + 0) * (ζ.im + 0)) +
          ((ζ.re + 1) * (ζ.im + 0) + (ζ.im + 0) * (ζ.re + 1)) *
            ((ζ.re + 1) * (ζ.im + 0) + (ζ.im + 0) * (ζ.re + 1)) -
        ((ζ.re * ζ.re - ζ.im * ζ.im + 1) * (ζ.re * ζ.re - ζ.im * ζ.im + 1) +
          (ζ.re * ζ.im + ζ.im * ζ.re + 0) * (ζ.re * ζ.im + ζ.im * ζ.re + 0)) =
        4 * ζ.re * (ζ.re ^ 2 + ζ.im ^ 2 + 1) + 4 * ζ.re ^ 2 + 4 * ζ.im ^ 2 := by ring
    have hnn : 0 ≤ 4 * ζ.re * (ζ.re ^ 2 + ζ.im ^ 2 + 1) + 4 * ζ.re ^ 2 + 4 * ζ.im ^ 2 := by
      positivity
    linarith
  nlinarith [norm_nonneg (ζ ^ 2 + 1), norm_nonneg ((ζ + 1) ^ 2)]

lemma outerB0_rot (z : ℂ) :
    outerB0 (-Complex.I * z) = ((z - 1) / (z + Complex.I)) * ((z + 1) / (z + Complex.I)) := by
  unfold outerB0
  have hnum : (-Complex.I * z) ^ 2 + 1 = -(z - 1) * (z + 1) := by
    ring_nf; simp [Complex.I_sq]; ring
  have hden : (-Complex.I * z + 1) ^ 2 = -(z + Complex.I) ^ 2 := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [hnum, hden]
  by_cases h : z + Complex.I = 0
  · simp [h]
  · field_simp [h]

/-- Exact identity `ζ_{b_t}(b)² + 1 = (1 + A) / cosh(π b)²` on `slitStrip bt`. -/
lemma zetaB_sq_add_one {bt : ℝ} {b : ℂ} (hb : b ∈ slitStrip bt) :
    zetaB (aOfBt bt) b ^ 2 + 1 = ((1 + aOfBt bt : ℝ) : ℂ) / Complex.cosh (π * b) ^ 2 := by
  have hc : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero hb.1
  unfold zetaB
  rw [div_pow, csqrt_sq]
  have hcs := cosh_sq_eq (π * b)
  field_simp [hc]
  push_cast
  linear_combination hcs

/-- Lower bound `|sinh(π x)| ≤ ‖cosh(π (x + i y))‖`. -/
lemma abs_sinh_le_norm_cosh (b : ℂ) : |Real.sinh (π * b.re)| ≤ ‖Complex.cosh (π * b)‖ := by
  have hsq : Real.sinh (π * b.re) ^ 2 ≤ ‖Complex.cosh (π * b)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    obtain ⟨_, _, hcr, hci⟩ := sinh_re_im b
    rw [hcr, hci]
    have hpy : Real.cos (π * b.im) ^ 2 + Real.sin (π * b.im) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (π * b.im)
    have hch : Real.cosh (π * b.re) ^ 2 = 1 + Real.sinh (π * b.re) ^ 2 := by
      rw [Real.cosh_sq]; ring
    have heq :
        Real.cosh (π * b.re) * Real.cos (π * b.im) * (Real.cosh (π * b.re) * Real.cos (π * b.im)) +
        Real.sinh (π * b.re) * Real.sin (π * b.im) * (Real.sinh (π * b.re) * Real.sin (π * b.im)) =
        Real.sinh (π * b.re) ^ 2 + Real.cos (π * b.im) ^ 2 := by
      calc _ = Real.cosh (π * b.re) ^ 2 * Real.cos (π * b.im) ^ 2 +
              Real.sinh (π * b.re) ^ 2 * Real.sin (π * b.im) ^ 2 := by ring
        _ = (1 + Real.sinh (π * b.re) ^ 2) * Real.cos (π * b.im) ^ 2 +
              Real.sinh (π * b.re) ^ 2 * Real.sin (π * b.im) ^ 2 := by rw [hch]
        _ = Real.sinh (π * b.re) ^ 2 * (Real.cos (π * b.im) ^ 2 + Real.sin (π * b.im) ^ 2) +
              Real.cos (π * b.im) ^ 2 := by ring
        _ = Real.sinh (π * b.re) ^ 2 + Real.cos (π * b.im) ^ 2 := by rw [hpy, mul_one]
    rw [heq]
    nlinarith [sq_nonneg (Real.cos (π * b.im))]
  have h1 : |Real.sinh (π * b.re)| ^ 2 ≤ ‖Complex.cosh (π * b)‖ ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (Real.sinh (π * b.re)), norm_nonneg (Complex.cosh (π * b))]

/-- Exponential decay of `sinh(π r)²` for `r ≥ 1`: `exp(2 π r) / 16 ≤ sinh(π r)²`. -/
lemma exp_div_sixteen_le_sinh_sq {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (2 * π * r) / 16 ≤ Real.sinh (π * r) ^ 2 := by
  have hpi : 3 < π := Real.pi_gt_three
  have h2pr : 2 ≤ 2 * π * r := by nlinarith
  have hexp_ge : 2 ≤ Real.exp (2 * π * r) := by
    have h1 := Real.add_one_le_exp (2 * π * r)
    linarith
  have hneg : Real.exp (-(π * r)) ≤ Real.exp (π * r) / 2 := by
    rw [le_div_iff₀ two_pos, ← mul_le_mul_iff_right₀ (Real.exp_pos (π * r))]
    have hmul : Real.exp (-(π * r)) * Real.exp (π * r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq : Real.exp (π * r) * Real.exp (π * r) = Real.exp (2 * π * r) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hsinh : Real.exp (π * r) / 4 ≤ Real.sinh (π * r) := by
    rw [Real.sinh_eq]
    linarith
  have hsq : (Real.exp (π * r) / 4) ^ 2 ≤ Real.sinh (π * r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsinh 2
  have hexp2 : (Real.exp (π * r) / 4) ^ 2 = Real.exp (2 * π * r) / 16 := by
    rw [div_pow, ← Real.exp_nat_mul]
    have hmul : ((2 : ℕ) : ℝ) * (π * r) = 2 * π * r := by push_cast; ring
    rw [hmul]
    norm_num
  linarith

/-- Exponential decay of `outerB0 (zetaB A b)` on vertical end-caps `|Re b| ≥ 1`. -/
lemma norm_outerB0_zetaB_le {bt : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt)
    (hre : 1 ≤ |b.re|) :
    ‖outerB0 (zetaB (aOfBt bt) b)‖ ≤ 16 * (1 + aOfBt bt) * Real.exp (-2 * π * |b.re|) := by
  set ζ := zetaB (aOfBt bt) b with hζ_def
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb
  have hden_ge : 1 ≤ ‖ζ + 1‖ := by
    have h1 : 1 ≤ (ζ + 1).re := by simp; linarith
    exact h1.trans (Complex.re_le_norm _)
  have hden2 : 1 ≤ ‖(ζ + 1) ^ 2‖ := by
    rw [norm_pow]; nlinarith
  have hB0_le : ‖outerB0 ζ‖ ≤ ‖ζ ^ 2 + 1‖ := by
    unfold outerB0
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hden2
  rw [hζ_def, zetaB_sq_add_one hb, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hB0_le
  have hA_nn : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + aOfBt bt)] at hB0_le
  have hsinh_abs : |Real.sinh (π * b.re)| = Real.sinh (π * |b.re|) := by
    rcases le_total 0 b.re with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg,
        abs_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h))]
  have hcosh_ge : Real.sinh (π * |b.re|) ^ 2 ≤ ‖Complex.cosh (π * b)‖ ^ 2 := by
    have h1 := abs_sinh_le_norm_cosh b
    rw [hsinh_abs] at h1
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) h1 2
  have hexp_le : Real.exp (2 * π * |b.re|) / 16 ≤ ‖Complex.cosh (π * b)‖ ^ 2 :=
    (exp_div_sixteen_le_sinh_sq hre).trans hcosh_ge
  have hexp_pos : 0 < Real.exp (2 * π * |b.re|) / 16 := by positivity
  calc ‖outerB0 ζ‖
      ≤ (1 + aOfBt bt) / ‖Complex.cosh (π * b)‖ ^ 2 := hB0_le
    _ ≤ (1 + aOfBt bt) / (Real.exp (2 * π * |b.re|) / 16) :=
        div_le_div_of_nonneg_left (by linarith) hexp_pos hexp_le
    _ = 16 * (1 + aOfBt bt) * Real.exp (-2 * π * |b.re|) := by
        rw [show -2 * π * |b.re| = -(2 * π * |b.re|) by ring, Real.exp_neg]
        field_simp

/-- Regularized UHP factor `(z - c + i ε) / (z + i)` lies in `Complex.slitPlane` for `Im z ≥ 0`,
`ε > 0`. -/
lemma uhp_reg_factor_mem_slitPlane {c ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.im) :
    (z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I) ∈ Complex.slitPlane := by
  have hden_im : 0 < (z + Complex.I).im := by simp; linarith
  have hnum_im : 0 < (z - (c : ℂ) + (ε : ℂ) * Complex.I).im := by simp; linarith
  have hden_ne : z + Complex.I ≠ 0 := by intro h; rw [h] at hden_im; simp at hden_im
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  set q := (z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I) with hq
  have hq_real : q = ((q.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hmul : z - (c : ℂ) + (ε : ℂ) * Complex.I = ((q.re : ℝ) : ℂ) * (z + Complex.I) := by
    rw [← hq_real, hq, div_mul_cancel₀ _ hden_ne]
  have him_eq := congrArg Complex.im hmul
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him_eq
  nlinarith

/-- Uniform modulus bounds on the regularized factor `(z - c + i ε)/(z + i)` on `{Im z ≥ 0}`. -/
lemma uhp_reg_factor_norm_bounds {c ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.im) :
    (1 + (|c| + |1 - ε|) / ε)⁻¹ ≤ ‖(z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I)‖ ∧
    ‖(z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I)‖ ≤ 1 + (|c| + |ε - 1|) := by
  have hden_ge : 1 ≤ ‖z + Complex.I‖ := by
    have h1 : 1 ≤ (z + Complex.I).im := by simp; linarith
    exact h1.trans (Complex.im_le_norm _)
  have hnum_ge : ε ≤ ‖z - (c : ℂ) + (ε : ℂ) * Complex.I‖ := by
    have h1 : ε ≤ (z - (c : ℂ) + (ε : ℂ) * Complex.I).im := by simp; linarith
    exact h1.trans (Complex.im_le_norm _)
  have hden_ne : z + Complex.I ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_ge; linarith
  have hnum_ne : z - (c : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := by
    intro h; rw [h, norm_zero] at hnum_ge; linarith
  constructor
  · have hinv : ‖(z + Complex.I) / (z - (c : ℂ) + (ε : ℂ) * Complex.I)‖ ≤
        1 + (|c| + |1 - ε|) / ε := by
      have hsplit : (z + Complex.I) / (z - (c : ℂ) + (ε : ℂ) * Complex.I) =
          1 + ((c : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) / (z - (c : ℂ) + (ε : ℂ) * Complex.I) := by
        rw [one_add_div hnum_ne]; congr 1; push_cast; ring
      rw [hsplit]
      calc ‖1 + ((c : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) / (z - (c : ℂ) + (ε : ℂ) * Complex.I)‖
          ≤ ‖(1 : ℂ)‖ + ‖((c : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I) /
              (z - (c : ℂ) + (ε : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ = 1 + ‖(c : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I‖ /
              ‖z - (c : ℂ) + (ε : ℂ) * Complex.I‖ := by rw [norm_one, norm_div]
        _ ≤ 1 + (|c| + |1 - ε|) / ε := by
            gcongr
            calc ‖(c : ℂ) + ((1 - ε : ℝ) : ℂ) * Complex.I‖
                ≤ ‖(c : ℂ)‖ + ‖((1 - ε : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |c| + |1 - ε| := by
                  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs]
    have hpos : 0 < ‖(z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I)‖ :=
      norm_pos_iff.mpr (div_ne_zero hnum_ne hden_ne)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hprod : ‖(z + Complex.I) / (z - (c : ℂ) + (ε : ℂ) * Complex.I)‖ *
        ‖(z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I)‖ = 1 := by
      rw [← norm_mul, div_mul_div_cancel₀ hnum_ne, div_self hden_ne, norm_one]
    nlinarith
  · have hsplit : (z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I) =
        1 + ((-(c : ℂ)) + ((ε - 1 : ℝ) : ℂ) * Complex.I) / (z + Complex.I) := by
      rw [one_add_div hden_ne]; congr 1; push_cast; ring
    rw [hsplit]
    calc ‖1 + ((-(c : ℂ)) + ((ε - 1 : ℝ) : ℂ) * Complex.I) / (z + Complex.I)‖
        ≤ ‖(1 : ℂ)‖ + ‖((-(c : ℂ)) + ((ε - 1 : ℝ) : ℂ) * Complex.I) / (z + Complex.I)‖ :=
          norm_add_le _ _
      _ = 1 + ‖(-(c : ℂ)) + ((ε - 1 : ℝ) : ℂ) * Complex.I‖ / ‖z + Complex.I‖ := by
          rw [norm_one, norm_div]
      _ ≤ 1 + (|c| + |ε - 1|) / 1 := by
          gcongr
          calc ‖(-(c : ℂ)) + ((ε - 1 : ℝ) : ℂ) * Complex.I‖
              ≤ ‖-(c : ℂ)‖ + ‖((ε - 1 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |c| + |ε - 1| := by
                rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                  Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = 1 + (|c| + |ε - 1|) := by rw [div_one]

/-- Exact Poisson identity for the regularized factor `log ‖(z - c + i ε)/(z + i)‖`. -/
lemma uhp_log_reg_factor_poisson {c ε : ℝ} (hε : 0 < ε) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    Real.log ‖(z₀ - (c : ℂ) + (ε : ℂ) * Complex.I) / (z₀ + Complex.I)‖ =
      ∫ t : ℝ, Real.log ‖((t : ℂ) - (c : ℂ) + (ε : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t := by
  let q : ℂ → ℂ := fun z => (z - (c : ℂ) + (ε : ℂ) * Complex.I) / (z + Complex.I)
  let G : ℂ → ℂ := fun z => Complex.log (q z)
  have hden_ne : ∀ z : ℂ, 0 ≤ z.im → z + Complex.I ≠ 0 := by
    intro z hz h; have := congrArg Complex.im h; simp at this; linarith
  have hq_diffAt : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ q z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - (c : ℂ) + (ε : ℂ) * Complex.I) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w + Complex.I) z := by fun_prop
    exact h1.div h2 (hden_ne z hz)
  have hG_dcl : DiffContOnCl ℂ G {z : ℂ | 0 < z.im} := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ((hq_diffAt z hz.le).clog (uhp_reg_factor_mem_slitPlane hε hz.le)).differentiableWithinAt
    · rw [closure_upper]
      intro z hz
      exact ((hq_diffAt z hz).clog (uhp_reg_factor_mem_slitPlane hε hz)).continuousAt.continuousWithinAt
  set C1 : ℝ := 1 + (|c| + |1 - ε|) / ε
  set C2 : ℝ := 1 + (|c| + |ε - 1|)
  have hC1 : 1 ≤ C1 := by dsimp [C1]; linarith [div_nonneg (add_nonneg (abs_nonneg c) (abs_nonneg (1 - ε))) hε.le]
  have hC2 : 1 ≤ C2 := by dsimp [C2]; linarith [abs_nonneg c, abs_nonneg (ε - 1)]
  have hG_bd : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ max (Real.log C1) (Real.log C2) + π := by
    intro z hz
    obtain ⟨hlo, hhi⟩ := uhp_reg_factor_norm_bounds (c := c) hε hz
    have hre_abs : |(G z).re| ≤ max (Real.log C1) (Real.log C2) := by
      simp only [G, Complex.log_re]
      rw [abs_le]
      constructor
      · have h1 := Real.log_le_log (by positivity : 0 < C1⁻¹) hlo
        rw [Real.log_inv] at h1
        linarith [le_max_left (Real.log C1) (Real.log C2)]
      · have h2 := Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
        linarith [le_max_right (Real.log C1) (Real.log C2)]
    have him_abs : |(G z).im| ≤ π := by
      simp only [G, Complex.log_im]
      exact Complex.abs_arg_le_pi _
    calc ‖G z‖ ≤ |(G z).re| + |(G z).im| := Complex.norm_le_abs_re_add_abs_im (G z)
      _ ≤ max (Real.log C1) (Real.log C2) + π := add_le_add hre_abs him_abs
  have hrepr := halfPlane_poisson_re hG_dcl hG_bd hz₀
  simp only [G, Complex.log_re] at hrepr
  rw [hrepr]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

/-- Integrability of `|log ‖(t - c)/(t + i)‖| * poissonKernel x₀ y₀ t` on `ℝ`. -/
lemma integrable_abs_log_factor_mul_poissonKernel (c x₀ : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Integrable (fun t : ℝ => |Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖| *
      poissonKernel x₀ y₀ t) := by
  have hnorm_eq : ∀ t : ℝ, ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ =
      |t - c| / √(t ^ 2 + 1) := by
    intro t
    rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
    ring_nf
  simp_rw [hnorm_eq]
  -- Split into `Icc (c - 1) (c + 1)` and its complement
  set s : Set ℝ := Icc (c - 1) (c + 1)
  have hs_meas : MeasurableSet s := measurableSet_Icc
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |Real.log (|t - c| / √(t ^ 2 + 1))| *
      poissonKernel x₀ y₀ t) volume := by
    have hm : Measurable (fun t : ℝ => |Real.log (|t - c| / √(t ^ 2 + 1))| *
        poissonKernel x₀ y₀ t) := by
      refine (Measurable.abs (Real.measurable_log.comp ?_)).mul
        (continuous_poissonKernel x₀ hy₀).measurable
      exact (continuous_abs.comp (continuous_id.sub continuous_const)).measurable.div
        (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).measurable
    exact hm.aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self s, integrableOn_union]
  constructor
  · -- On `Icc (c - 1) (c + 1)`: bound `poissonKernel ≤ 1 / (π y₀)` and split `log(|t-c|/√(t²+1))`
    have hlog_sub : IntegrableOn (fun t : ℝ => |Real.log (t - c)|) s := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have h1 := ((intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).abs).comp_sub_right c
      have ha1 : (-1 : ℝ) + c = c - 1 := by ring
      have hb1 : (1 : ℝ) + c = c + 1 := by ring
      rwa [ha1, hb1] at h1
    set Mlog : ℝ := Real.log (√((|c| + 1) ^ 2 + 1))
    have hMlog_nn : 0 ≤ Mlog := Real.log_nonneg (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (|c| + 1)]))
    have hdom : IntegrableOn (fun t : ℝ => (|Real.log (t - c)| + Mlog) * (1 / (π * y₀))) s :=
      (hlog_sub.add (integrableOn_const isCompact_Icc.measure_lt_top.ne)).mul_const _
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hs_meas] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (poissonKernel_nonneg hy₀.le t))]
    have hpk_le : poissonKernel x₀ y₀ t ≤ 1 / (π * y₀) := by
      unfold poissonKernel
      have hden : y₀ ^ 2 ≤ (t - x₀) ^ 2 + y₀ ^ 2 := by nlinarith [sq_nonneg (t - x₀)]
      have hpos : 0 < π * y₀ ^ 2 := by positivity
      calc y₀ / (π * ((t - x₀) ^ 2 + y₀ ^ 2))
          ≤ y₀ / (π * y₀ ^ 2) := by gcongr
        _ = 1 / (π * y₀) := by field_simp [hy₀.ne', Real.pi_pos.ne']
    have hlog_bd : |Real.log (|t - c| / √(t ^ 2 + 1))| ≤ |Real.log (t - c)| + Mlog := by
      by_cases htc : t = c
      · subst htc; simp [hMlog_nn]
      · have hne : |t - c| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htc)
        have hsq_pos : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
        rw [Real.log_div hne hsq_pos.ne', Real.log_abs]
        have hsqrt_le : √(t ^ 2 + 1) ≤ √((|c| + 1) ^ 2 + 1) := by
          refine Real.sqrt_le_sqrt ?_
          have ht_abs : |t| ≤ |c| + 1 := by
            have := ht.1; have := ht.2
            rw [abs_le]; constructor <;> linarith [neg_abs_le c, le_abs_self c]
          have : t ^ 2 ≤ (|c| + 1) ^ 2 := by
            rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
          linarith
        have h2 : 0 ≤ Real.log (√(t ^ 2 + 1)) :=
          Real.log_nonneg (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg t]))
        have h3 : Real.log (√(t ^ 2 + 1)) ≤ Mlog :=
          Real.log_le_log hsq_pos hsqrt_le
        calc |Real.log (t - c) - Real.log (√(t ^ 2 + 1))|
            ≤ |Real.log (t - c)| + |Real.log (√(t ^ 2 + 1))| := abs_sub _ _
          _ = |Real.log (t - c)| + Real.log (√(t ^ 2 + 1)) := by rw [abs_of_nonneg h2]
          _ ≤ |Real.log (t - c)| + Mlog := by linarith
    exact mul_le_mul hlog_bd hpk_le (poissonKernel_nonneg hy₀.le t) (by positivity)
  · -- On `sᶜ`: `|t - c| > 1`, so `|t - c| / √(t² + 1)` is bounded above and below by constants!
    set B : ℝ := Real.log (3 + 2 * c ^ 2) / 2
    have hB_nn : 0 ≤ B := div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg c])) zero_le_two
    have hdom : IntegrableOn (fun t : ℝ => B * poissonKernel x₀ y₀ t) sᶜ :=
      ((integrable_poissonKernel x₀ hy₀).const_mul B).integrableOn
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hs_meas.compl] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (poissonKernel_nonneg hy₀.le t))]
    have htc1 : 1 < |t - c| := by
      simp only [s, mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have htc2 : 1 ≤ (t - c) ^ 2 := by
      have : (1 : ℝ) ^ 2 ≤ |t - c| ^ 2 := pow_le_pow_left₀ zero_le_one htc1.le 2
      simpa [sq_abs] using this
    have hlo : (3 + 2 * c ^ 2)⁻¹ ≤ (t - c) ^ 2 / (t ^ 2 + 1) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
      have h1 : t ^ 2 + 1 ≤ 2 * (t - c) ^ 2 + (2 * c ^ 2 + 1) := by
        nlinarith [sq_nonneg (t - 2 * c)]
      have h2 : (2 * c ^ 2 + 1) * 1 ≤ (2 * c ^ 2 + 1) * (t - c) ^ 2 :=
        mul_le_mul_of_nonneg_left htc2 (by positivity)
      nlinarith
    have hhi : (t - c) ^ 2 / (t ^ 2 + 1) ≤ 3 + 2 * c ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (t - c) ^ 2 ≤ 2 * t ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (t + c)]
      nlinarith [sq_nonneg t, sq_nonneg c]
    have hsq_eq : (|t - c| / √(t ^ 2 + 1)) ^ 2 = (t - c) ^ 2 / (t ^ 2 + 1) := by
      rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have hlog_eq : Real.log (|t - c| / √(t ^ 2 + 1)) =
        Real.log ((t - c) ^ 2 / (t ^ 2 + 1)) / 2 := by
      rw [← hsq_eq, Real.log_pow]
      ring
    have habs_le : |Real.log (|t - c| / √(t ^ 2 + 1))| ≤ B := by
      rw [hlog_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      dsimp [B]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      rw [abs_le]
      constructor
      · have := Real.log_le_log (by positivity) hlo
        rwa [Real.log_inv] at this
      · exact Real.log_le_log (by positivity) hhi
    exact mul_le_mul_of_nonneg_right habs_le (poissonKernel_nonneg hy₀.le t)

/-- **Exact Poisson identity for `log ‖(z - c)/(z + i)‖`** (`c ∈ ℝ`, `Im z₀ > 0`), proved by
sending `ε = 1 / (n + 1) ↓ 0` in `uhp_log_reg_factor_poisson` via dominated convergence. -/
theorem uhp_log_factor_poisson (c : ℝ) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    Integrable (fun t : ℝ => Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ *
      poissonKernel z₀.re z₀.im t) ∧
    Real.log ‖(z₀ - (c : ℂ)) / (z₀ + Complex.I)‖ =
      ∫ t : ℝ, Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t := by
  have hint_abs := integrable_abs_log_factor_mul_poissonKernel c z₀.re hz₀
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t) volume := by
    have hm : Measurable (fun t : ℝ => Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t) := by
      refine (Real.measurable_log.comp ?_).mul (continuous_poissonKernel z₀.re hz₀).measurable
      exact (Continuous.div (Complex.continuous_ofReal.sub continuous_const)
        (Complex.continuous_ofReal.add continuous_const)
        (fun t => by intro h; have := congrArg Complex.im h; simp at this)).norm.measurable
    exact hm.aestronglyMeasurable
  have hint : Integrable (fun t : ℝ => Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ *
      poissonKernel z₀.re z₀.im t) := by
    refine hint_abs.mono' hmeas (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hz₀.le t)]
  refine ⟨hint, ?_⟩
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_le : ∀ n : ℕ, ε n ≤ 1 := fun n => by
    dsimp [ε]; rw [div_le_one (by positivity)]; linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- LHS converges to `log ‖(z₀ - c) / (z₀ + i)‖`
  have hz₀_num_ne : z₀ - (c : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hz₀_den_ne : z₀ + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hlhs_lim : Tendsto
      (fun n : ℕ => Real.log ‖(z₀ - (c : ℂ) + (ε n : ℂ) * Complex.I) / (z₀ + Complex.I)‖)
      atTop (𝓝 (Real.log ‖(z₀ - (c : ℂ)) / (z₀ + Complex.I)‖)) := by
    have hq_lim : Tendsto (fun n : ℕ => (z₀ - (c : ℂ) + (ε n : ℂ) * Complex.I) / (z₀ + Complex.I))
        atTop (𝓝 ((z₀ - (c : ℂ)) / (z₀ + Complex.I))) := by
      have h1 : Tendsto (fun n : ℕ => (ε n : ℂ) * Complex.I) atTop (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hε_lim).mul_const Complex.I
      have h2 := (tendsto_const_nhds (x := z₀ - (c : ℂ)) |>.add h1).div_const (z₀ + Complex.I)
      simpa using h2
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (div_ne_zero hz₀_num_ne hz₀_den_ne))).tendsto.comp
      hq_lim.norm
  -- RHS converges via dominated convergence
  set M0 : ℝ := Real.log (2 + 2 * c ^ 2) / 2
  have hM0_nn : 0 ≤ M0 := div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg c])) zero_le_two
  let bound : ℝ → ℝ := fun t =>
    (|Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖| + M0) * poissonKernel z₀.re z₀.im t
  have hbound_int : Integrable bound := by
    have heq : bound = fun t : ℝ =>
        |Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖| * poissonKernel z₀.re z₀.im t +
        M0 * poissonKernel z₀.re z₀.im t := by ext t; dsimp [bound]; ring
    rw [heq]
    exact hint_abs.add ((integrable_poissonKernel z₀.re hz₀).const_mul M0)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun t : ℝ => Real.log ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t) volume := fun n => by
    have hcont : Continuous (fun t : ℝ =>
        Real.log ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ *
          poissonKernel z₀.re z₀.im t) := by
      have hden_ne : ∀ t : ℝ, (t : ℂ) + Complex.I ≠ 0 := by
        intro t h; have := congrArg Complex.im h; simp at this
      have hnum_ne : ∀ t : ℝ, (t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I ≠ 0 := by
        intro t h; have := congrArg Complex.im h; simp at this; linarith [hε_pos n]
      refine Continuous.mul ?_ (continuous_poissonKernel z₀.re hz₀)
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hc_q : Continuous (fun s : ℝ => ‖((s : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) /
          ((s : ℂ) + Complex.I)‖) :=
        (((Complex.continuous_ofReal.sub continuous_const).add continuous_const).div
          (Complex.continuous_ofReal.add continuous_const) hden_ne).norm
      exact ContinuousAt.comp (g := Real.log)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr (div_ne_zero (hnum_ne t) (hden_ne t))))
        hc_q.continuousAt
    exact hcont.aestronglyMeasurable
  have hdom : ∀ n : ℕ, ∀ᵐ t : ℝ ∂volume,
      ‖Real.log ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t‖ ≤ bound t := fun n => by
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
      rw [ae_iff]; simp
    filter_upwards [hae] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hz₀.le t)]
    refine mul_le_mul_of_nonneg_right ?_ (poissonKernel_nonneg hz₀.le t)
    have hden_sq : ‖(t : ℂ) + Complex.I‖ ^ 2 = t ^ 2 + 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hnum_sq : ‖(t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I‖ ^ 2 = (t - c) ^ 2 + (ε n) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hnum0_sq : ‖(t : ℂ) - (c : ℂ)‖ ^ 2 = (t - c) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hlo : ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ ≤
        ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ := by
      rw [norm_div, norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have : ‖(t : ℂ) - (c : ℂ)‖ ^ 2 ≤ ‖(t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I‖ ^ 2 := by
        rw [hnum0_sq, hnum_sq]; nlinarith [sq_nonneg (ε n)]
      nlinarith [norm_nonneg ((t : ℂ) - (c : ℂ)),
        norm_nonneg ((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I)]
    have hhi : ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ ^ 2 ≤
        2 + 2 * c ^ 2 := by
      rw [norm_div, div_pow, hnum_sq, hden_sq, div_le_iff₀ (by positivity)]
      have hε1 : (ε n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le n]
      have h1 : (t - c) ^ 2 ≤ 2 * t ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (t + c)]
      nlinarith [sq_nonneg t, sq_nonneg c]
    have hpos0 : 0 < ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ := by
      refine norm_pos_iff.mpr (div_ne_zero ?_ ?_)
      · rw [sub_ne_zero]; exact_mod_cast ht
      · intro h; have := congrArg Complex.im h; simp at this
    have hlog_lo : Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ ≤
        Real.log ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ :=
      Real.log_le_log hpos0 hlo
    have hlog_hi : Real.log ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ ≤ M0 := by
      have h2 := Real.log_le_log (sq_pos_of_pos (lt_of_lt_of_le hpos0 hlo)) hhi
      rw [Real.log_pow] at h2
      dsimp [M0]; linarith
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖)]
    · linarith [abs_nonneg (Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖)]
  have hpt_lim : ∀ᵐ t : ℝ ∂volume, Tendsto
      (fun n : ℕ => Real.log ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t)
      atTop (𝓝 (Real.log ‖((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t)) := by
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ c := by rw [ae_iff]; simp
    filter_upwards [hae] with t ht
    have ht_num : (t : ℂ) - (c : ℂ) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast ht
    have ht_den : (t : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hq_lim : Tendsto (fun n : ℕ => ((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I))
        atTop (𝓝 (((t : ℂ) - (c : ℂ)) / ((t : ℂ) + Complex.I))) := by
      have h1 : Tendsto (fun n : ℕ => (ε n : ℂ) * Complex.I) atTop (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hε_lim).mul_const Complex.I
      simpa using (tendsto_const_nhds.add h1).div_const ((t : ℂ) + Complex.I)
    exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr (div_ne_zero ht_num ht_den))).tendsto.comp
      hq_lim.norm).mul_const _
  have hrhs_lim := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hdom hpt_lim
  have hlhs_eq : (fun n : ℕ => Real.log ‖(z₀ - (c : ℂ) + (ε n : ℂ) * Complex.I) / (z₀ + Complex.I)‖) =
      fun n => ∫ t : ℝ, Real.log ‖((t : ℂ) - (c : ℂ) + (ε n : ℂ) * Complex.I) / ((t : ℂ) + Complex.I)‖ *
        poissonKernel z₀.re z₀.im t := by
    funext n; exact uhp_log_reg_factor_poisson (hε_pos n) hz₀
  rw [hlhs_eq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- **Exact Poisson identity for the outer damping factor `log ‖outerB0 (-i z)‖`** on the upper
half-plane (`Im z₀ > 0`). -/
theorem uhp_log_outerB0_poisson {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    Integrable (fun t : ℝ => Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ *
      poissonKernel z₀.re z₀.im t) ∧
    Real.log ‖outerB0 (-Complex.I * z₀)‖ =
      ∫ t : ℝ, Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ * poissonKernel z₀.re z₀.im t := by
  obtain ⟨hI1, hE1⟩ := uhp_log_factor_poisson (1 : ℝ) hz₀
  obtain ⟨hI2, hE2⟩ := uhp_log_factor_poisson (-1 : ℝ) hz₀
  have hsum_ae : (fun t : ℝ => Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ *
      poissonKernel z₀.re z₀.im t) =ᵐ[volume]
      (fun t : ℝ =>
        Real.log ‖((t : ℂ) - (1 : ℝ)) / ((t : ℂ) + Complex.I)‖ * poissonKernel z₀.re z₀.im t +
        Real.log ‖((t : ℂ) - (-1 : ℝ)) / ((t : ℂ) + Complex.I)‖ * poissonKernel z₀.re z₀.im t) := by
    have hbad : volume ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).measure_zero volume
    have hae : ∀ᵐ t : ℝ ∂volume, t ∉ ({(-1 : ℝ), 1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hbad
    filter_upwards [hae] with t ht
    have ht1 : t ≠ 1 := fun h => ht (by simp [h])
    have htm1 : t ≠ -1 := fun h => ht (by simp [h])
    have hden : (t : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hn1 : ((t : ℂ) - 1) / ((t : ℂ) + Complex.I) ≠ 0 :=
      div_ne_zero (by rw [sub_ne_zero]; exact_mod_cast ht1) hden
    have hn2 : ((t : ℂ) + 1) / ((t : ℂ) + Complex.I) ≠ 0 :=
      div_ne_zero (by intro h; apply htm1; have := congrArg Complex.re h; simp at this; linarith) hden
    rw [outerB0_rot (t : ℂ), norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hn1) (norm_ne_zero_iff.mpr hn2)]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, sub_neg_eq_add]
    ring
  have hint : Integrable (fun t : ℝ => Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ *
      poissonKernel z₀.re z₀.im t) := (hI1.add hI2).congr hsum_ae.symm
  refine ⟨hint, ?_⟩
  have hden0 : z₀ + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hn01 : (z₀ - 1) / (z₀ + Complex.I) ≠ 0 :=
    div_ne_zero (by intro h; have := congrArg Complex.im h; simp at this; linarith) hden0
  have hn02 : (z₀ + 1) / (z₀ + Complex.I) ≠ 0 :=
    div_ne_zero (by intro h; have := congrArg Complex.im h; simp at this; linarith) hden0
  rw [outerB0_rot z₀, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hn01) (norm_ne_zero_iff.mpr hn02),
    integral_congr_ae hsum_ae, integral_add hI1 hI2]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, sub_neg_eq_add] at hE1 hE2 ⊢
  linarith

/-- A.e. boundary nonvanishing deduced directly from `halfPlane_poissonJensen` by scaling
`F ↦ exp(R) • F` and sending `R → ∞`. -/
theorem halfPlane_ae_bdy_ne_zero {F : ℂ → ℂ} {F_bdy : ℝ → ℂ} {M : ℝ} (hM : 0 < M)
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hF_bd : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ M)
    (hF_bdy : ∀ᵐ σ : ℝ ∂volume, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 (F_bdy σ)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hFz₀ : F z₀ ≠ 0) :
    ∀ᵐ σ : ℝ ∂volume, F_bdy σ ≠ 0 := by
  obtain ⟨hI0, hPJ0⟩ := halfPlane_poissonJensen hM hF_diff hF_bd hF_bdy hz₀ hFz₀
  have hscaled : ∀ R : ℝ, 0 < R →
      Integrable (fun σ : ℝ => Real.log ‖((Real.exp R : ℝ) : ℂ) * F_bdy σ‖ *
        poissonKernel z₀.re z₀.im σ) ∧
      R + Real.log ‖F z₀‖ ≤
        ∫ σ : ℝ, Real.log ‖((Real.exp R : ℝ) : ℂ) * F_bdy σ‖ *
          poissonKernel z₀.re z₀.im σ := by
    intro R _
    set c : ℝ := Real.exp R
    have hc : 0 < c := Real.exp_pos R
    have hdiff' : DifferentiableOn ℂ (fun z => (c : ℂ) * F z) {z : ℂ | 0 < z.im} :=
      hF_diff.const_mul (c : ℂ)
    have hbd' : ∀ z : ℂ, 0 < z.im → ‖(c : ℂ) * F z‖ ≤ c * M := fun z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hF_bd z hz) hc.le
    have hbdy' : ∀ᵐ σ : ℝ ∂volume, Tendsto (fun z => (c : ℂ) * F z)
        (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 ((c : ℂ) * F_bdy σ)) := by
      filter_upwards [hF_bdy] with σ hσ
      exact hσ.const_mul (c : ℂ)
    have hne' : (c : ℂ) * F z₀ ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') hFz₀
    obtain ⟨hIR, hPJR⟩ := halfPlane_poissonJensen (mul_pos hc hM) hdiff' hbd' hbdy' hz₀ hne'
    refine ⟨hIR, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hFz₀), Real.log_exp] at hPJR
    exact hPJR
  -- Indicator `g σ = if F_bdy σ = 0 then poissonKernel z₀.re z₀.im σ else 0`
  let g : ℝ → ℝ := fun σ => if F_bdy σ = 0 then poissonKernel z₀.re z₀.im σ else 0
  have hg_eq : ∀ R : ℝ, 0 < R →
      (fun σ : ℝ => R * g σ) =
      fun σ => R * poissonKernel z₀.re z₀.im σ -
        (Real.log ‖((Real.exp R : ℝ) : ℂ) * F_bdy σ‖ * poissonKernel z₀.re z₀.im σ -
          Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ) := by
    intro R _
    ext σ
    by_cases h0 : F_bdy σ = 0
    · simp [g, h0]
    · simp only [g, h0, ↓reduceIte, mul_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos R),
        Real.log_mul (Real.exp_pos R).ne' (norm_ne_zero_iff.mpr h0), Real.log_exp]
      ring
  have hg_int : Integrable g := by
    obtain ⟨hI1, _⟩ := hscaled 1 zero_lt_one
    have h1 := hg_eq 1 zero_lt_one
    simp only [one_mul] at h1
    change Integrable (fun σ => g σ) volume
    rw [h1]
    exact (integrable_poissonKernel z₀.re hz₀).sub (hI1.sub hI0)
  have hg_nn : ∀ σ : ℝ, 0 ≤ g σ := fun σ => by
    dsimp [g]; split_ifs
    · exact poissonKernel_nonneg hz₀.le σ
    · exact le_rfl
  set K0 : ℝ := (∫ σ : ℝ, Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ) - Real.log ‖F z₀‖
  have hint_le : ∀ R : ℝ, 0 < R → R * ∫ σ : ℝ, g σ ≤ K0 := by
    intro R hR
    obtain ⟨hIR, hPJR⟩ := hscaled R hR
    have hsub1 : ∫ σ : ℝ, (R * poissonKernel z₀.re z₀.im σ -
        (Real.log ‖((Real.exp R : ℝ) : ℂ) * F_bdy σ‖ * poissonKernel z₀.re z₀.im σ -
          Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ)) =
        (∫ σ : ℝ, R * poissonKernel z₀.re z₀.im σ) -
        ∫ σ : ℝ, (Real.log ‖((Real.exp R : ℝ) : ℂ) * F_bdy σ‖ * poissonKernel z₀.re z₀.im σ -
          Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ) :=
      integral_sub ((integrable_poissonKernel z₀.re hz₀).const_mul R) (hIR.sub hI0)
    have hsub2 : ∫ σ : ℝ, (Real.log ‖((Real.exp R : ℝ) : ℂ) * F_bdy σ‖ * poissonKernel z₀.re z₀.im σ -
          Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ) =
        (∫ σ : ℝ, Real.log ‖((Real.exp R : ℝ) : ℂ) * F_bdy σ‖ * poissonKernel z₀.re z₀.im σ) -
        ∫ σ : ℝ, Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ :=
      integral_sub hIR hI0
    rw [← integral_const_mul, hg_eq R hR, hsub1, hsub2, integral_const_mul,
      integral_poissonKernel z₀.re hz₀, mul_one]
    dsimp [K0]; linarith
  have hint_zero : ∫ σ : ℝ, g σ = 0 := by
    have hnn : 0 ≤ ∫ σ : ℝ, g σ := integral_nonneg hg_nn
    by_contra hne
    have hpos : 0 < ∫ σ : ℝ, g σ := lt_of_le_of_ne hnn (Ne.symm hne)
    set R : ℝ := (max K0 0 + 1) / ∫ σ : ℝ, g σ
    have hR : 0 < R := div_pos (by linarith [le_max_right K0 0]) hpos
    have h1 := hint_le R hR
    have h2 : R * ∫ σ : ℝ, g σ = max K0 0 + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith [le_max_left K0 0]
  have hae0 : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hint_zero
  filter_upwards [hae0] with σ hσ
  intro h0
  simp only [g, h0, ↓reduceIte, Pi.zero_apply] at hσ
  have hpk_pos : 0 < poissonKernel z₀.re z₀.im σ := by
    unfold poissonKernel
    have : 0 < (σ - z₀.re) ^ 2 + z₀.im ^ 2 := by positivity
    positivity
  linarith

/-! ### Section 2: Folded Poisson kernels, harmonic mass, and harmonic extension -/

/-- Folded slit Poisson kernel on `v ∈ (0, 1)` at `ζ` (`Re ζ > 0`):
`P_{-Im ζ, Re ζ}(v) + P_{-Im ζ, Re ζ}(-v) = (2/π) Re(ζ / (ζ² + v²))`. -/
noncomputable def foldedSlitKernel (ζ : ℂ) (v : ℝ) : ℝ :=
  poissonKernel (-ζ.im) ζ.re v + poissonKernel (-ζ.im) ζ.re (-v)

/-- Folded edge Poisson kernel on `s ∈ (0, 1)` at `ζ` (`Re ζ > 0`):
`s⁻² (P_{-Im ζ, Re ζ}(s⁻¹) + P_{-Im ζ, Re ζ}(-s⁻¹)) = (2/π) Re(ζ / (1 + ζ² s²))`. -/
noncomputable def foldedEdgeKernel (ζ : ℂ) (s : ℝ) : ℝ :=
  s⁻¹ ^ 2 * (poissonKernel (-ζ.im) ζ.re s⁻¹ + poissonKernel (-ζ.im) ζ.re (-s⁻¹))

/-- Slit harmonic-measure mass `m(ζ) = ∫_{0}^{1} foldedSlitKernel ζ v dv` at `ζ` (`isl:F4`). -/
noncomputable def slitHarmonicMass (ζ : ℂ) : ℝ :=
  ∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v

/-- Harmonic extension `V(b)` of `-12 L_Δ + S` on the slit faces and `E` on the strip edges,
expressed directly as the folded Poisson integral in the half-plane chart `ζ` (`isl:F4`). -/
noncomputable def slitHarmonicExt (A Δ : ℝ) (S E : ℝ → ℝ) (ζ : ℂ) : ℝ :=
  (∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX A v) + S (slitX A v)) * foldedSlitKernel ζ v) +
  (∫ s in Ioo (0 : ℝ) 1, E (edgeU A s) * foldedEdgeKernel ζ s)

lemma foldedSlitKernel_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) (v : ℝ) : 0 ≤ foldedSlitKernel ζ v :=
  add_nonneg (poissonKernel_nonneg hζ v) (poissonKernel_nonneg hζ (-v))

lemma foldedEdgeKernel_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) (s : ℝ) : 0 ≤ foldedEdgeKernel ζ s :=
  mul_nonneg (sq_nonneg _) (add_nonneg (poissonKernel_nonneg hζ s⁻¹) (poissonKernel_nonneg hζ (-s⁻¹)))

lemma foldedSlitKernel_pos {ζ : ℂ} (hζ : 0 < ζ.re) (v : ℝ) : 0 < foldedSlitKernel ζ v := by
  unfold foldedSlitKernel poissonKernel
  have h1 : 0 < (v - -ζ.im) ^ 2 + ζ.re ^ 2 := by positivity
  have h2 : 0 < (-v - -ζ.im) ^ 2 + ζ.re ^ 2 := by positivity
  positivity

lemma foldedEdgeKernel_pos {ζ : ℂ} (hζ : 0 < ζ.re) {s : ℝ} (hs : s ≠ 0) :
    0 < foldedEdgeKernel ζ s := by
  unfold foldedEdgeKernel poissonKernel
  have hs2 : 0 < s⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hs)
  have h1 : 0 < (s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2 := by positivity
  have h2 : 0 < (-s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2 := by positivity
  positivity

lemma continuous_foldedSlitKernel {ζ : ℂ} (hζ : 0 < ζ.re) : Continuous (foldedSlitKernel ζ) :=
  (continuous_poissonKernel (-ζ.im) hζ).add
    ((continuous_poissonKernel (-ζ.im) hζ).comp continuous_neg)

lemma continuousOn_foldedEdgeKernel {ζ : ℂ} (hζ : 0 < ζ.re) :
    ContinuousOn (foldedEdgeKernel ζ) (Ioo 0 1) := by
  intro s hs
  have hs0 : s ≠ 0 := hs.1.ne'
  have hinv : ContinuousAt (fun t : ℝ => t⁻¹) s := continuousAt_inv₀ hs0
  have h1 : ContinuousAt (fun t : ℝ => t⁻¹ ^ 2) s := hinv.pow 2
  have h2 : ContinuousAt (fun t : ℝ => poissonKernel (-ζ.im) ζ.re t⁻¹) s :=
    (continuous_poissonKernel (-ζ.im) hζ).continuousAt.comp hinv
  have h3 : ContinuousAt (fun t : ℝ => poissonKernel (-ζ.im) ζ.re (-t⁻¹)) s :=
    (continuous_poissonKernel (-ζ.im) hζ).continuousAt.comp hinv.neg
  exact (h1.mul (h2.add h3)).continuousWithinAt

/-- Complex closed form of `foldedSlitKernel`: `(2 / π) * Re(ζ / (ζ² + v²))`. -/
theorem foldedSlitKernel_eq_re {ζ : ℂ} (hζ : 0 < ζ.re) (v : ℝ) :
    foldedSlitKernel ζ v = 2 / π * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)).re := by
  have hp : ζ + (v : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm : ζ - (v : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hfac : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ + (v : ℂ) * Complex.I) * (ζ - (v : ℂ) * Complex.I) := by
    ring_nf; simp [Complex.I_sq]
  have hpf : ζ / (ζ ^ 2 + (v : ℂ) ^ 2) =
      (1 / 2 : ℂ) * ((ζ + (v : ℂ) * Complex.I)⁻¹ + (ζ - (v : ℂ) * Complex.I)⁻¹) := by
    rw [hfac]
    field_simp [hp, hm]
    ring
  rw [hpf]
  have hre_half : ((1 / 2 : ℂ) * ((ζ + (v : ℂ) * Complex.I)⁻¹ + (ζ - (v : ℂ) * Complex.I)⁻¹)).re =
      (1 / 2 : ℝ) * (((ζ + (v : ℂ) * Complex.I)⁻¹).re + ((ζ - (v : ℂ) * Complex.I)⁻¹).re) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h12, Complex.re_ofReal_mul, Complex.add_re]
  rw [hre_half, Complex.inv_re, Complex.inv_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.normSq_apply,
    Complex.add_im, Complex.sub_im, Complex.mul_im, mul_one]
  unfold foldedSlitKernel poissonKernel
  have hden1 : (v - -ζ.im) ^ 2 + ζ.re ^ 2 = ζ.re * ζ.re + (ζ.im + v) * (ζ.im + v) := by ring
  have hden2 : (-v - -ζ.im) ^ 2 + ζ.re ^ 2 = ζ.re * ζ.re + (ζ.im - v) * (ζ.im - v) := by ring
  rw [hden1, hden2]
  field_simp [Real.pi_pos.ne']

/-- Complex closed form of `foldedEdgeKernel`: `(2 / π) * Re(ζ / (1 + ζ² s²))` for `s ≠ 0`. -/
theorem foldedEdgeKernel_eq_re {ζ : ℂ} (hζ : 0 < ζ.re) {s : ℝ} (hs : s ≠ 0) :
    foldedEdgeKernel ζ s = 2 / π * (ζ / (1 + ζ ^ 2 * (s : ℂ) ^ 2)).re := by
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have h1 : ζ / (1 + ζ ^ 2 * (s : ℂ) ^ 2) =
      ((s⁻¹ ^ 2 : ℝ) : ℂ) * (ζ / (ζ ^ 2 + ((s⁻¹ : ℝ) : ℂ) ^ 2)) := by
    push_cast
    field_simp [hsC]
    ring
  rw [h1, Complex.re_ofReal_mul]
  have h2 := foldedSlitKernel_eq_re hζ s⁻¹
  unfold foldedEdgeKernel
  unfold foldedSlitKernel at h2
  rw [h2]
  ring

/-- Uniform pointwise bound `foldedSlitKernel ζ v ≤ 2 / (π * Re ζ)`. -/
lemma foldedSlitKernel_le {ζ : ℂ} (hζ : 0 < ζ.re) (v : ℝ) :
    foldedSlitKernel ζ v ≤ 2 / (π * ζ.re) := by
  have hpk : ∀ t : ℝ, poissonKernel (-ζ.im) ζ.re t ≤ 1 / (π * ζ.re) := fun t => by
    unfold poissonKernel
    have hden : ζ.re ^ 2 ≤ (t - -ζ.im) ^ 2 + ζ.re ^ 2 := by nlinarith [sq_nonneg (t - -ζ.im)]
    have hpos : 0 < π * ζ.re ^ 2 := by positivity
    calc ζ.re / (π * ((t - -ζ.im) ^ 2 + ζ.re ^ 2))
        ≤ ζ.re / (π * ζ.re ^ 2) := by gcongr
      _ = 1 / (π * ζ.re) := by field_simp [hζ.ne', Real.pi_pos.ne']
  unfold foldedSlitKernel
  have hsum : 1 / (π * ζ.re) + 1 / (π * ζ.re) = 2 / (π * ζ.re) := by ring
  linarith [hpk v, hpk (-v), hsum]

/-- Uniform pointwise bound `foldedEdgeKernel ζ s ≤ 8 (Z + 1)² / π * (1 + (Re ζ)⁻¹)` for
`‖ζ‖ ≤ Z`, `Re ζ > 0`, `s ∈ (0, 1)`. -/
lemma foldedEdgeKernel_le {ζ : ℂ} {Z : ℝ} (hζ : 0 < ζ.re) (hZ : ‖ζ‖ ≤ Z)
    {s : ℝ} (hs0 : 0 < s) (_hs1 : s < 1) :
    foldedEdgeKernel ζ s ≤ 8 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) := by
  have hZ_nn : 0 ≤ Z := (norm_nonneg ζ).trans hZ
  have hZ1 : 1 ≤ Z + 1 := by linarith
  have hX_le : ζ.re ≤ Z := (Complex.re_le_norm ζ).trans hZ
  have hY_le : |ζ.im| ≤ Z := (Complex.abs_im_le_norm ζ).trans hZ
  have hterm : ∀ σ : ℝ, |σ| = 1 →
      s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (σ * s⁻¹) ≤ 4 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
    have heq : s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (σ * s⁻¹) =
        ζ.re / (π * ((σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2)) := by
      unfold poissonKernel
      have hden : s ^ 2 * ((σ * s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2) =
          (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by
        field_simp [hs0.ne']
        ring
      have hpos : 0 < (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by positivity
      have hpos2 : 0 < (σ * s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2 := by positivity
      rw [← hden]
      field_simp [hs0.ne', Real.pi_pos.ne', hpos2.ne']
    rw [heq]
    by_cases hsmall : s ≤ 1 / (2 * (Z + 1))
    · have hYs : |ζ.im * s| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hs0]
        calc |ζ.im| * s ≤ Z * (1 / (2 * (Z + 1))) :=
              mul_le_mul hY_le hsmall hs0.le hZ_nn
          _ ≤ (Z + 1) * (1 / (2 * (Z + 1))) := by gcongr; linarith
          _ = 1 / 2 := by field_simp [(by linarith : (Z + 1 : ℝ) ≠ 0)]
      have h12 : 1 / 2 ≤ |σ + ζ.im * s| := by
        have htri := abs_sub_abs_le_abs_add σ (ζ.im * s)
        rw [hσ] at htri
        linarith
      have hden : 1 / 4 ≤ (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ |σ + ζ.im * s| ^ 2 := pow_le_pow_left₀ (by norm_num) h12 2
        rw [sq_abs] at hsq
        nlinarith [sq_nonneg (ζ.re * s)]
      calc ζ.re / (π * ((σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2))
          ≤ ζ.re / (π * (1 / 4)) := by gcongr
        _ = 4 * ζ.re / π := by ring
        _ ≤ 4 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) := by
            have h1 : ζ.re ≤ (Z + 1) ^ 2 := by nlinarith
            have h2 : 1 ≤ 1 + ζ.re⁻¹ := by linarith [inv_pos.mpr hζ]
            have h3 : (Z + 1) ^ 2 ≤ (Z + 1) ^ 2 * (1 + ζ.re⁻¹) :=
              le_mul_of_one_le_right (by positivity) h2
            have h4 : 4 * ζ.re / π ≤ 4 * ((Z + 1) ^ 2 * (1 + ζ.re⁻¹)) / π := by
              gcongr; linarith
            have h5 : 4 * ((Z + 1) ^ 2 * (1 + ζ.re⁻¹)) / π = 4 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) := by
              ring
            linarith
    · push Not at hsmall
      have hden : ζ.re ^ 2 / (4 * (Z + 1) ^ 2) ≤ (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by
        have h1 : (1 / (2 * (Z + 1))) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hsmall.le 2
        have h2 : ζ.re ^ 2 * (1 / (2 * (Z + 1))) ^ 2 ≤ ζ.re ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg ζ.re)
        have h3 : ζ.re ^ 2 * (1 / (2 * (Z + 1))) ^ 2 = ζ.re ^ 2 / (4 * (Z + 1) ^ 2) := by
          field_simp; ring
        nlinarith [sq_nonneg (σ + ζ.im * s)]
      calc ζ.re / (π * ((σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2))
          ≤ ζ.re / (π * (ζ.re ^ 2 / (4 * (Z + 1) ^ 2))) := by gcongr
        _ = 4 * (Z + 1) ^ 2 / π * ζ.re⁻¹ := by
            field_simp [hζ.ne', Real.pi_pos.ne', (by linarith : (Z + 1 : ℝ) ≠ 0)]
        _ ≤ 4 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) := by
            gcongr; linarith
  have h1 := hterm 1 (by norm_num)
  have h2 := hterm (-1) (by norm_num)
  simp only [one_mul, neg_mul] at h1 h2
  unfold foldedEdgeKernel
  rw [mul_add]
  have hsum : 4 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) + 4 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) =
      8 * (Z + 1) ^ 2 / π * (1 + ζ.re⁻¹) := by ring
  linarith

/-- Folding an even function against the UHP Poisson kernel at `-Im ζ + i Re ζ` onto the slit
`(0, 1)` and edge `(0, 1)` charts. -/
theorem integral_mul_poissonKernel_eq_folded {ζ : ℂ} (_hζ : 0 < ζ.re) {g : ℝ → ℝ}
    (hg_even : ∀ᵐ σ : ℝ ∂volume, g (-σ) = g σ)
    (hg_int : Integrable (fun σ : ℝ => g σ * poissonKernel (-ζ.im) ζ.re σ)) :
    IntegrableOn (fun v : ℝ => g v * foldedSlitKernel ζ v) (Ioo 0 1) ∧
    IntegrableOn (fun s : ℝ => g s⁻¹ * foldedEdgeKernel ζ s) (Ioo 0 1) ∧
    ∫ σ : ℝ, g σ * poissonKernel (-ζ.im) ζ.re σ =
      (∫ v in Ioo (0 : ℝ) 1, g v * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, g s⁻¹ * foldedEdgeKernel ζ s) := by
  let f : ℝ → ℝ := fun σ => g σ * poissonKernel (-ζ.im) ζ.re σ
  -- 1. Negative slit `(Ioo (-1) 0)` reflects to `Ioo 0 1`
  have hneg_slit_img : Neg.neg '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
    ext x; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨v, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h0⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
  have hneg_slit_int_raw : IntegrableOn (fun v : ℝ => f (-v)) (Ioo 0 1) := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := Neg.neg) (f' := fun _ => -1) measurableSet_Ioo
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn f).mp
    rw [hneg_slit_img] at hcov
    have h1 := hcov hg_int.integrableOn
    simpa [abs_neg, abs_one, one_smul] using h1
  have hneg_slit_ae : (fun v : ℝ => f (-v)) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun v : ℝ => g v * poissonKernel (-ζ.im) ζ.re (-v)) := by
    filter_upwards [ae_restrict_of_ae hg_even] with v hv
    dsimp [f]; rw [hv]
  have hneg_slit_int : IntegrableOn (fun v : ℝ => g v * poissonKernel (-ζ.im) ζ.re (-v)) (Ioo 0 1) :=
    hneg_slit_int_raw.congr hneg_slit_ae
  have hneg_slit_eq : ∫ σ in Ioo (-1 : ℝ) 0, f σ =
      ∫ v in Ioo (0 : ℝ) 1, g v * poissonKernel (-ζ.im) ζ.re (-v) := by
    rw [← hneg_slit_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    simpa [abs_neg, abs_one, one_smul] using integral_congr_ae hneg_slit_ae
  -- 2. Positive edge `(Ioi 1)` pulls back via `s ↦ s⁻¹` to `Ioo 0 1`
  have hpos_edge_img : (fun s : ℝ => s⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact (one_lt_inv₀ h0).mpr h1
    · intro hy; exact ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
  have hpos_edge_int_raw : IntegrableOn (fun s : ℝ => |-(s ^ 2)⁻¹| • f s⁻¹) (Ioo 0 1) := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹) measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h) f).mp
    rw [hpos_edge_img] at hcov
    exact hcov hg_int.integrableOn
  have hpos_edge_ae : (fun s : ℝ => |-(s ^ 2)⁻¹| • f s⁻¹) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun s : ℝ => g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re s⁻¹)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := hs.1
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹)]
    dsimp [f]; rw [inv_pow]; ring
  have hpos_edge_int : IntegrableOn
      (fun s : ℝ => g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re s⁻¹)) (Ioo 0 1) :=
    hpos_edge_int_raw.congr hpos_edge_ae
  have hpos_edge_eq : ∫ σ in Ioi (1 : ℝ), f σ =
      ∫ s in Ioo (0 : ℝ) 1, g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re s⁻¹) := by
    rw [← hpos_edge_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)]
    exact integral_congr_ae hpos_edge_ae
  -- 3. Negative edge `(Iio (-1))` pulls back via `s ↦ -s⁻¹` to `Ioo 0 1`
  have hneg_edge_img : (fun s : ℝ => -s⁻¹) '' Ioo (0 : ℝ) 1 = Iio (-1) := by
    ext y; simp only [mem_image, mem_Ioo, mem_Iio]
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; linarith [(one_lt_inv₀ h0).mpr h1]
    · intro hy
      have hy0 : 0 < -y := by linarith
      exact ⟨(-y)⁻¹, ⟨inv_pos.mpr hy0, inv_lt_one_of_one_lt₀ (by linarith)⟩, by rw [inv_inv, neg_neg]⟩
  have hneg_inv_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => -s⁻¹) (x ^ 2)⁻¹ (Ioo 0 1) x := fun x hx => by
    have hd : HasDerivAt (fun s : ℝ => -s⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx.1.ne').neg
    rw [neg_neg] at hd
    exact hd.hasDerivWithinAt
  have hneg_edge_int_raw : IntegrableOn (fun s : ℝ => |(s ^ 2)⁻¹| • f (-s⁻¹)) (Ioo 0 1) := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => -s⁻¹) (f' := fun s : ℝ => (s ^ 2)⁻¹) measurableSet_Ioo
      hneg_inv_deriv
      (fun _ _ _ _ h => inv_injective (neg_injective h)) f).mp
    rw [hneg_edge_img] at hcov
    exact hcov hg_int.integrableOn
  -- Pull back `hg_even` along `s ↦ s⁻¹` on `Ioo 0 1`
  have hg_even_inv : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), g (-s⁻¹) = g s⁻¹ := by
    let Sbad : Set ℝ := {σ : ℝ | g (-σ) ≠ g σ}
    have hSbad0 : volume Sbad = 0 := ae_iff.mp hg_even
    have hind_int : Integrable (fun σ : ℝ => Sbad.indicator (fun _ => (1 : ℝ)) σ) := by
      refine (integrable_zero ℝ ℝ volume).congr ?_
      filter_upwards [hg_even] with σ hσ
      have hnot : σ ∉ Sbad := fun h => h hσ
      simp [Set.indicator_of_notMem hnot]
    have hcov := integral_image_eq_integral_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹) measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)
      (fun σ => Sbad.indicator (fun _ => (1 : ℝ)) σ)
    rw [hpos_edge_img] at hcov
    have hzero1 : ∫ σ in Ioi (1 : ℝ), Sbad.indicator (fun _ => (1 : ℝ)) σ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hg_even] with σ hσ
      have hnot : σ ∉ Sbad := fun h => h hσ
      simp [Set.indicator_of_notMem hnot]
    rw [hzero1] at hcov
    have hcov_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹) measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)
      (fun σ => Sbad.indicator (fun _ => (1 : ℝ)) σ)).mp
    rw [hpos_edge_img] at hcov_int
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun s => mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      (hcov_int hind_int.integrableOn)).mp hcov.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero_ae] with s hs h0
    by_contra hne
    have hmem : s⁻¹ ∈ Sbad := hne
    simp only [Set.indicator_of_mem hmem, mul_one, Pi.zero_apply, abs_neg,
      abs_eq_zero, inv_eq_zero, pow_eq_zero_iff two_ne_zero] at h0
    exact hs.1.ne' h0
  have hneg_edge_ae : (fun s : ℝ => |(s ^ 2)⁻¹| • f (-s⁻¹)) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun s : ℝ => g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (-s⁻¹))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_even_inv] with s hs hev
    have hs0 : 0 < s := hs.1
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹)]
    dsimp [f]; rw [hev, inv_pow]; ring
  have hneg_edge_int : IntegrableOn
      (fun s : ℝ => g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (-s⁻¹))) (Ioo 0 1) :=
    hneg_edge_int_raw.congr hneg_edge_ae
  have hneg_edge_eq : ∫ σ in Iio (-1 : ℝ), f σ =
      ∫ s in Ioo (0 : ℝ) 1, g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (-s⁻¹)) := by
    rw [← hneg_edge_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hneg_inv_deriv (fun _ _ _ _ h => inv_injective (neg_injective h))]
    exact integral_congr_ae hneg_edge_ae
  -- 4. Combine the four pieces
  have hslit_int : IntegrableOn (fun v : ℝ => g v * foldedSlitKernel ζ v) (Ioo 0 1) := by
    have heq : (fun v : ℝ => g v * foldedSlitKernel ζ v) =
        fun v => f v + g v * poissonKernel (-ζ.im) ζ.re (-v) := by
      ext v; dsimp [f, foldedSlitKernel]; ring
    rw [heq]
    exact hg_int.integrableOn.add hneg_slit_int
  have hedge_int : IntegrableOn (fun s : ℝ => g s⁻¹ * foldedEdgeKernel ζ s) (Ioo 0 1) := by
    have heq : (fun s : ℝ => g s⁻¹ * foldedEdgeKernel ζ s) =
        fun s => g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re s⁻¹) +
          g s⁻¹ * (s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (-s⁻¹)) := by
      ext s; dsimp [foldedEdgeKernel]; ring
    rw [heq]
    exact hpos_edge_int.add hneg_edge_int
  refine ⟨hslit_int, hedge_int, ?_⟩
  have hpart : (Iio (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ)) =ᵐ[volume] univ := by
    have hdiff : (univ : Set ℝ) \ (Iio (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ)) =
        {(-1 : ℝ), 0, 1} := by
      ext x
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_Iio, mem_Ioo, mem_Ioi,
        mem_insert_iff, mem_singleton_iff]
      constructor
      · intro h; push Not at h
        by_contra hnot; push Not at hnot
        rcases lt_or_gt_of_ne hnot.1 with h1 | h1
        · exact absurd h1 (not_lt.mpr h.1.1.1)
        · rcases lt_or_gt_of_ne hnot.2.1 with h2 | h2
          · exact absurd h2 (not_lt.mpr (h.1.1.2 h1))
          · rcases lt_or_gt_of_ne hnot.2.2 with h3 | h3
            · exact absurd h3 (not_lt.mpr (h.1.2 h2))
            · exact absurd h3 (not_lt.mpr h.2)
      · rintro (rfl | rfl | rfl) <;> norm_num
    refine ae_eq_set.mpr ⟨by simp, ?_⟩
    rw [hdiff]
    exact (Set.toFinite ({(-1 : ℝ), 0, 1} : Set ℝ)).measure_zero volume
  have hd1 : Disjoint (Iio (-1 : ℝ)) (Ioo (-1 : ℝ) 0) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [mem_Iio.mp h1, h2.1]
  have hd2 : Disjoint (Iio (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0) (Ioo (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with h1 | h1
      · linarith [mem_Iio.mp h1, h2.1]
      · linarith [h1.2, h2.1]
  have hd3 : Disjoint (Iio (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with (h1 | h1) | h1
      · linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
      · linarith [h1.2, mem_Ioi.mp h2]
      · linarith [h1.2, mem_Ioi.mp h2]
  have hall : ∫ σ : ℝ, f σ =
      (∫ σ in Iio (-1 : ℝ), f σ) + (∫ σ in Ioo (-1 : ℝ) 0, f σ) +
      (∫ σ in Ioo (0 : ℝ) 1, f σ) + (∫ σ in Ioi (1 : ℝ), f σ) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hpart,
      setIntegral_union hd3 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hd2 measurableSet_Ioo hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hd1 measurableSet_Ioo hg_int.integrableOn hg_int.integrableOn]
  have hslit_eq : ∫ v in Ioo (0 : ℝ) 1, g v * foldedSlitKernel ζ v =
      (∫ σ in Ioo (0 : ℝ) 1, f σ) + ∫ σ in Ioo (-1 : ℝ) 0, f σ := by
    rw [hneg_slit_eq, ← integral_add hg_int.integrableOn hneg_slit_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    dsimp [f, foldedSlitKernel]; ring
  have hedge_eq : ∫ s in Ioo (0 : ℝ) 1, g s⁻¹ * foldedEdgeKernel ζ s =
      (∫ σ in Ioi (1 : ℝ), f σ) + ∫ σ in Iio (-1 : ℝ), f σ := by
    rw [hpos_edge_eq, hneg_edge_eq, ← integral_add hpos_edge_int hneg_edge_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    dsimp [foldedEdgeKernel]; ring
  show ∫ σ : ℝ, f σ = _
  linarith [hall, hslit_eq, hedge_eq]

/-- Total folded harmonic mass: `slitHarmonicMass ζ + ∫ s in Ioo 0 1, foldedEdgeKernel ζ s = 1`. -/
theorem slitHarmonicMass_add_edge {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn (foldedSlitKernel ζ) (Ioo 0 1) ∧
    IntegrableOn (foldedEdgeKernel ζ) (Ioo 0 1) ∧
    slitHarmonicMass ζ + ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s = 1 := by
  have hint : Integrable (fun σ : ℝ => (1 : ℝ) * poissonKernel (-ζ.im) ζ.re σ) := by
    simpa using integrable_poissonKernel (-ζ.im) hζ
  obtain ⟨h1, h2, heq⟩ := integral_mul_poissonKernel_eq_folded hζ (Eventually.of_forall fun _ => rfl) hint
  simp only [one_mul] at h1 h2 heq
  rw [integral_poissonKernel (-ζ.im) hζ] at heq
  exact ⟨h1, h2, heq.symm⟩

lemma slitHarmonicMass_pos {ζ : ℂ} (hζ : 0 < ζ.re) : 0 < slitHarmonicMass ζ := by
  obtain ⟨h1, _, _⟩ := slitHarmonicMass_add_edge hζ
  unfold slitHarmonicMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun v => foldedSlitKernel_nonneg hζ.le v) h1]
  have hsup : Function.support (foldedSlitKernel ζ) ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext v; simp only [mem_inter_iff, Function.mem_support, mem_Ioo, and_iff_right_iff_imp]
    intro _; exact (foldedSlitKernel_pos hζ v).ne'
  rw [hsup, Real.volume_Ioo]
  norm_num

lemma edgeHarmonicMass_pos {ζ : ℂ} (hζ : 0 < ζ.re) :
    0 < ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s := by
  obtain ⟨_, h2, _⟩ := slitHarmonicMass_add_edge hζ
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun s => foldedEdgeKernel_nonneg hζ.le s) h2]
  have hsup : Function.support (foldedEdgeKernel ζ) ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext s; simp only [mem_inter_iff, Function.mem_support, mem_Ioo, and_iff_right_iff_imp]
    intro hs; exact (foldedEdgeKernel_pos hζ hs.1.ne').ne'
  rw [hsup, Real.volume_Ioo]
  norm_num

lemma slitHarmonicMass_lt_one {ζ : ℂ} (hζ : 0 < ζ.re) : slitHarmonicMass ζ < 1 := by
  obtain ⟨_, _, heq⟩ := slitHarmonicMass_add_edge hζ
  linarith [edgeHarmonicMass_pos hζ]

/-! ### Section 3: Core damped slit-strip Poisson--Jensen inequality (`b_t > 0`) -/

/-- Exact identification `edgePt A σ = edgeU A σ⁻¹ + i / 2` for `A ≥ 0`, `σ > 1`. -/
lemma edgePt_eq_edgeU {A σ : ℝ} (hA : 0 ≤ A) (hσ : 1 < σ) :
    edgePt A σ = ((edgeU A σ⁻¹ : ℝ) : ℂ) + Complex.I / 2 := by
  unfold edgePt
  congr 1
  congr 1
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hs0 : 0 < σ⁻¹ := inv_pos.mpr hσ0
  have hs1 : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hσ
  have hsh := sinh_edgeU hA hs0 hs1
  have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
  have h1s2 : 1 - (σ⁻¹) ^ 2 = (σ ^ 2 - 1) / σ ^ 2 := by field_simp [hσ0.ne']
  have hsh_eq : Real.sinh (π * edgeU A σ⁻¹) = √(1 + A) / √(σ ^ 2 - 1) := by
    rw [hsh, h1s2, div_div_eq_mul_div, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by linarith : 0 ≤ 1 + A), Real.sqrt_sq hσ0.le]
    field_simp [hσ0.ne', (Real.sqrt_pos.mpr hσ2).ne']
  have hch_eq : Real.cosh (π * edgeU A σ⁻¹) = √(A + σ ^ 2) / √(σ ^ 2 - 1) := by
    have hsq : Real.cosh (π * edgeU A σ⁻¹) ^ 2 = (A + σ ^ 2) / (σ ^ 2 - 1) := by
      rw [Real.cosh_sq, hsh_eq, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hσ2.le]
      field_simp [hσ2.ne']
      ring
    have hch_pos : 0 ≤ Real.cosh (π * edgeU A σ⁻¹) := (Real.cosh_pos _).le
    rw [← Real.sqrt_sq hch_pos, hsq, Real.sqrt_div (by positivity)]
  have hars : π * edgeU A σ⁻¹ = Real.log ((√(1 + A) + √(A + σ ^ 2)) / √(σ ^ 2 - 1)) := by
    rw [← Real.arsinh_sinh (π * edgeU A σ⁻¹), Real.arsinh, hsh_eq]
    congr 1
    have hrad : √(1 + (√(1 + A) / √(σ ^ 2 - 1)) ^ 2) = √(A + σ ^ 2) / √(σ ^ 2 - 1) := by
      rw [← hsh_eq, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le, hch_eq]
    rw [hrad]
    ring
  rw [← hars, mul_div_cancel_left₀ _ Real.pi_pos.ne']

/-- **Core damped slit-strip Poisson--Jensen inequality (`b_t > 0`)**: for `h` even, real-symmetric,
holomorphic on `slitStrip bt` with exponential-linear end-cap growth `‖h b‖ ≤ exp(K(1 + |Re b|))`
and boundary limits `h_slit` on `(b_t, ∞)` and `h_edge` on `(0, ∞)` from `quarterStrip`, at any
`b ∈ slitStrip bt` with `h b ≠ 0` (setting `ζ = zetaB (aOfBt bt) b`):
1. both folded log-boundary integrands are integrable on `(0, 1)`;
2. `h_slit (slitX A v) ≠ 0` and `h_edge (edgeU A s) ≠ 0` for a.e. `v, s ∈ (0, 1)`;
3. `log ‖h b‖ ≤ ∫ v in Ioo 0 1, log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v +
     ∫ s in Ioo 0 1, log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s`. -/
theorem slitStrip_damped_poissonJensen {bt K : ℝ} (hbt : 0 < bt) (hK : 0 ≤ K)
    {h : ℂ → ℂ} {h_slit h_edge : ℝ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (slitStrip bt))
    (hh_even : ∀ b ∈ slitStrip bt, h (-b) = h b)
    (hh_symm : ∀ b ∈ slitStrip bt, h (starRingEnd ℂ b) = starRingEnd ℂ (h b))
    (hh_growth : ∀ b ∈ slitStrip bt, ‖h b‖ ≤ Real.exp (K * (1 + |b.re|)))
    (hh_slit : ∀ x : ℝ, bt < x → Tendsto h (𝓝[quarterStrip] (x : ℂ)) (𝓝 (h_slit x)))
    (hh_edge : ∀ u : ℝ, 0 < u → Tendsto h (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (h_edge u)))
    {b : ℂ} (hb : b ∈ slitStrip bt) (hhb : h b ≠ 0) :
    let A := aOfBt bt
    let ζ := zetaB A b
    IntegrableOn (fun v : ℝ => Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v) (Ioo 0 1) ∧
    IntegrableOn (fun s : ℝ => Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s) (Ioo 0 1) ∧
    (∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit (slitX A v) ≠ 0) ∧
    (∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge (edgeU A s) ≠ 0) ∧
    Real.log ‖h b‖ ≤
      (∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s) := by
  intro A ζ
  have hA : 0 < A := aOfBt_pos hbt
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb
  -- 1. Choose damping exponent `M : ℕ` with `K ≤ 2 π M`
  set M : ℕ := Nat.ceil (K / (2 * π)) with hM_def
  have hKM : K ≤ 2 * π * (M : ℝ) := by
    have h1 : K / (2 * π) ≤ (M : ℝ) := Nat.le_ceil _
    have h2pi : 0 < 2 * π := by positivity
    have h2 := (div_le_iff₀ h2pi).mp h1
    linarith
  -- Define damped function `G b = outerB0 (zetaB A b) ^ M * h b` on `slitStrip bt`
  let G : ℂ → ℂ := fun w => outerB0 (zetaB A w) ^ M * h w
  have hG_diff : DifferentiableOn ℂ G (slitStrip bt) := by
    have hB0_diff : DifferentiableOn ℂ (fun w => outerB0 (zetaB A w)) (slitStrip bt) := by
      intro w hw
      have hdz : DifferentiableAt ℂ (zetaB A) w := zetaB_differentiableAt_slit hbt hw
      have hre : 0 < (zetaB A w).re := zetaB_re_pos hbt hw
      have hden : (zetaB A w + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hre.le)
      have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ 2 + 1) (zetaB A w) := by fun_prop
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (z + 1) ^ 2) (zetaB A w) := by fun_prop
      exact ((h1.div h2 hden).comp w hdz).differentiableWithinAt
    exact (hB0_diff.pow M).mul hh_diff
  have hG_even : ∀ w ∈ slitStrip bt, G (-w) = G w := fun w hw => by
    simp only [G, zetaB_neg, hh_even w hw]
  have hG_symm : ∀ w ∈ slitStrip bt, G (starRingEnd ℂ w) = starRingEnd ℂ (G w) := fun w hw => by
    dsimp [G]
    rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hw), outerB0_conj, hh_symm w hw,
      map_mul, map_pow]
  set Cdamp : ℝ := max (Real.exp (2 * K)) ((16 * (1 + A)) ^ M * Real.exp K) with hCdamp_def
  have hCdamp_pos : 0 < Cdamp := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hG_bd : ∀ w ∈ slitStrip bt, ‖G w‖ ≤ Cdamp := by
    intro w hw
    simp only [G, norm_mul, norm_pow]
    by_cases hre1 : |w.re| ≤ 1
    · have hB1 : ‖outerB0 (zetaB A w)‖ ^ M ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_outerB0_le_one (zetaB_re_pos hbt hw).le)
      have hh1 : ‖h w‖ ≤ Real.exp (2 * K) :=
        (hh_growth w hw).trans (Real.exp_le_exp.mpr (by nlinarith))
      exact (mul_le_mul hB1 hh1 (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_max_left _ _)
    · push Not at hre1
      have hB := norm_outerB0_zetaB_le hbt hw hre1.le
      have hBM : ‖outerB0 (zetaB A w)‖ ^ M ≤
          (16 * (1 + A)) ^ M * Real.exp (-(2 * π * (M : ℝ) * |w.re|)) := by
        calc ‖outerB0 (zetaB A w)‖ ^ M
            ≤ (16 * (1 + A) * Real.exp (-2 * π * |w.re|)) ^ M :=
              pow_le_pow_left₀ (norm_nonneg _) hB M
          _ = (16 * (1 + A)) ^ M * Real.exp (-2 * π * |w.re|) ^ M := mul_pow _ _ M
          _ = (16 * (1 + A)) ^ M * Real.exp (-(2 * π * (M : ℝ) * |w.re|)) := by
              rw [← Real.exp_nat_mul]; congr 2; ring
      have hh := hh_growth w hw
      have hprod : ‖outerB0 (zetaB A w)‖ ^ M * ‖h w‖ ≤
          (16 * (1 + A)) ^ M * Real.exp K := by
        calc ‖outerB0 (zetaB A w)‖ ^ M * ‖h w‖
            ≤ ((16 * (1 + A)) ^ M * Real.exp (-(2 * π * (M : ℝ) * |w.re|))) *
                Real.exp (K * (1 + |w.re|)) :=
              mul_le_mul hBM hh (norm_nonneg _) (by positivity)
          _ = (16 * (1 + A)) ^ M *
                Real.exp (K + (K - 2 * π * (M : ℝ)) * |w.re|) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (16 * (1 + A)) ^ M * Real.exp K := by
              gcongr
              nlinarith [abs_nonneg w.re]
      exact hprod.trans (le_max_right _ _)
  -- 2. Descend `G` to `Ghat` on `{Re ζ > 0}` and rotate to `F` on `{Im z > 0}`
  obtain ⟨Ghat, hGhat_diff, hGhat_bd, hGhat_symm, hGhat_rel⟩ :=
    exists_descent hbt hG_diff hG_bd hG_even hG_symm
  let F : ℂ → ℂ := fun z => Ghat (-Complex.I * z)
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    refine hGhat_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) ?_
    intro z hz; simpa using hz
  have hF_bd : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ Cdamp := fun z hz =>
    hGhat_bd (-Complex.I * z) (by simpa using hz)
  -- 3. Boundary limits on `ℝ \ {-1, 0, 1}`
  let h_bdy : ℝ → ℂ := fun σ =>
    if 0 < σ then
      if σ < 1 then h_slit (slitX A σ) else h_edge (edgeU A σ⁻¹)
    else
      if -1 < σ then starRingEnd ℂ (h_slit (slitX A (-σ)))
      else starRingEnd ℂ (h_edge (edgeU A (-σ)⁻¹))
  let F_bdy : ℝ → ℂ := fun σ => outerB0 (-Complex.I * (σ : ℂ)) ^ M * h_bdy σ
  have hGhat_lim_pos : ∀ σ : ℝ, 0 < σ → σ ≠ 1 →
      Tendsto Ghat (𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ)))
        (𝓝 (outerB0 (-Complex.I * (σ : ℂ)) ^ M *
          (if σ < 1 then h_slit (slitX A σ) else h_edge (edgeU A σ⁻¹)))) := by
    intro σ hσ0 hσ1
    have him_neg : ∀ᶠ z : ℂ in 𝓝 (-Complex.I * (σ : ℂ)), z.im < 0 := by
      have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      exact hopen.mem_nhds (by simp [hσ0])
    have hev_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ)),
        Ghat z = outerB0 z ^ M * h (psiB A z) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds him_neg] with z hre him
      have hq : z ∈ fourthQuadrant := ⟨hre, him⟩
      have hbw : psiB A z ∈ slitStrip bt := slitStrip_of_quarter (psiB_mem_quarterStrip hA hq)
      have hz_eq : zetaB A (psiB A z) = z := zetaB_psiB hA hq
      rw [← hz_eq, hGhat_rel _ hbw]
      dsimp [G]
      rw [hz_eq]
    have hev_q : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ)),
        psiB A z ∈ quarterStrip := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds him_neg] with z hre him
      exact psiB_mem_quarterStrip hA ⟨hre, him⟩
    have hB0_lim : Tendsto (fun z : ℂ => outerB0 z ^ M)
        (𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ)))
        (𝓝 (outerB0 (-Complex.I * (σ : ℂ)) ^ M)) := by
      have hden : (-Complex.I * (σ : ℂ) + 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg (by simp))
      have hc : ContinuousAt (fun z : ℂ => outerB0 z ^ M) (-Complex.I * (σ : ℂ)) := by
        unfold outerB0
        exact (((continuousAt_id.pow 2).add continuousAt_const).div
          ((continuousAt_id.add continuousAt_const).pow 2) hden).pow M
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hh_lim : Tendsto (fun z : ℂ => h (psiB A z))
        (𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ)))
        (𝓝 (if σ < 1 then h_slit (slitX A σ) else h_edge (edgeU A σ⁻¹))) := by
      rcases lt_or_gt_of_ne hσ1 with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        have hpsi : Tendsto (psiB A) (𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ)))
            (𝓝[quarterStrip] ((slitX A σ : ℝ) : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (psiB_slit_tendsto hA hσ0 hlt) hev_q
        exact (hh_slit (slitX A σ) (slitX_gt_delta hbt hσ0 hlt)).comp hpsi
      · simp only [not_lt.mpr hgt.le, ↓reduceIte]
        have hpsi : Tendsto (psiB A) (𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ)))
            (𝓝[quarterStrip] (((edgeU A σ⁻¹ : ℝ) : ℂ) + Complex.I / 2)) := by
          have h1 := psiB_edge_tendsto hA hgt
          rw [edgePt_eq_edgeU hA.le hgt] at h1
          exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hev_q
        have hu_pos : 0 < edgeU A σ⁻¹ := by
          have hsh := sinh_edgeU hA.le (inv_pos.mpr hσ0) (inv_lt_one_of_one_lt₀ hgt)
          have hsh_pos : 0 < Real.sinh (π * edgeU A σ⁻¹) := by
            rw [hsh]
            have h1s : 0 < 1 - (σ⁻¹) ^ 2 := by
              have : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
              have : 0 < σ⁻¹ := inv_pos.mpr hσ0
              nlinarith
            positivity
          have : 0 < π * edgeU A σ⁻¹ := Real.sinh_pos_iff.mp hsh_pos
          exact pos_of_mul_pos_right this Real.pi_pos.le
        exact (hh_edge (edgeU A σ⁻¹) hu_pos).comp hpsi
    exact (hB0_lim.mul hh_lim).congr' (hev_eq.mono fun _ h => h.symm)
  have hF_bdy : ∀ᵐ σ : ℝ ∂volume, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 (F_bdy σ)) := by
    have hbad : volume ({(-1 : ℝ), 0, 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 0, 1} : Set ℝ)).measure_zero volume
    have hae : ∀ᵐ σ : ℝ ∂volume, σ ∉ ({(-1 : ℝ), 0, 1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hbad
    filter_upwards [hae] with σ hσ
    have hσm1 : σ ≠ -1 := fun h => hσ (by simp [h])
    have hσ0 : σ ≠ 0 := fun h => hσ (by simp [h])
    have hσ1 : σ ≠ 1 := fun h => hσ (by simp [h])
    have hrot : Tendsto (fun w : ℂ => -Complex.I * w) (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
        (𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * (σ : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_const.mul continuous_id).tendsto (σ : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw; simpa using hw
    rcases lt_or_gt_of_ne hσ0 with hneg | hpos
    · have hpos' : 0 < -σ := by linarith
      have hne1' : -σ ≠ 1 := fun h => hσm1 (by linarith)
      have hrot_conj : Tendsto (fun w : ℂ => starRingEnd ℂ (-Complex.I * w))
          (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
          (𝓝[{z : ℂ | 0 < z.re}] (-Complex.I * ((-σ : ℝ) : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun w : ℂ => starRingEnd ℂ (-Complex.I * w)) :=
            Complex.continuous_conj.comp (continuous_const.mul continuous_id)
          have hval : starRingEnd ℂ (-Complex.I * (σ : ℂ)) = -Complex.I * ((-σ : ℝ) : ℂ) := by
            simp [map_mul, Complex.conj_ofReal]
          rw [← hval]
          exact (hc.tendsto (σ : ℂ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw; simpa using hw
      have hG_conj := (Complex.continuous_conj.tendsto _).comp
        ((hGhat_lim_pos (-σ) hpos' hne1').comp hrot_conj)
      have hev_symm : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ),
          F w = starRingEnd ℂ (Ghat (starRingEnd ℂ (-Complex.I * w))) := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hre : 0 < (-Complex.I * w).re := by simpa using hw
        dsimp [F]
        rw [hGhat_symm _ hre, starRingEnd_self_apply]
      have hFb_eq : starRingEnd ℂ (outerB0 (-Complex.I * ((-σ : ℝ) : ℂ)) ^ M *
            (if -σ < 1 then h_slit (slitX A (-σ)) else h_edge (edgeU A (-σ)⁻¹))) = F_bdy σ := by
        rw [map_mul, map_pow, ← outerB0_conj]
        have hconj_arg : starRingEnd ℂ (-Complex.I * ((-σ : ℝ) : ℂ)) = -Complex.I * (σ : ℂ) := by
          simp [map_mul, Complex.conj_ofReal]
        rw [hconj_arg]
        dsimp [F_bdy, h_bdy]
        simp only [not_lt.mpr hneg.le, ↓reduceIte]
        by_cases h1 : -1 < σ
        · have h2 : -σ < 1 := by linarith
          simp [h1, h2]
        · have h2 : ¬(-σ < 1) := by linarith
          simp [h1, h2]
      rw [← hFb_eq]
      exact hG_conj.congr' (hev_symm.mono fun _ h => h.symm)
    · have hG_lim := (hGhat_lim_pos σ hpos hσ1).comp hrot
      have hFb_eq : outerB0 (-Complex.I * (σ : ℂ)) ^ M *
            (if σ < 1 then h_slit (slitX A σ) else h_edge (edgeU A σ⁻¹)) = F_bdy σ := by
        dsimp [F_bdy, h_bdy]
        simp [hpos]
      rw [← hFb_eq]
      exact hG_lim
  -- 4. Apply `halfPlane_poissonJensen` and `halfPlane_ae_bdy_ne_zero` at `z₀ = I * ζ`
  set z₀ : ℂ := Complex.I * ζ with hz₀_def
  have hz₀_re : z₀.re = -ζ.im := by simp [hz₀_def]
  have hz₀_im : z₀.im = ζ.re := by simp [hz₀_def]
  have hz₀_pos : 0 < z₀.im := by rw [hz₀_im]; exact hζ_re
  have hFz₀_eq : F z₀ = outerB0 ζ ^ M * h b := by
    have h1 : -Complex.I * z₀ = ζ := by rw [hz₀_def]; ring_nf; simp [Complex.I_sq]
    dsimp [F]
    rw [h1]
    exact hGhat_rel b hb
  have hB0ζ_ne : outerB0 ζ ≠ 0 := outerB0_ne_zero_of_re_pos hζ_re
  have hFz₀_ne : F z₀ ≠ 0 := by
    rw [hFz₀_eq]
    exact mul_ne_zero (pow_ne_zero M hB0ζ_ne) hhb
  obtain ⟨hInt_F, hPJ_F⟩ := halfPlane_poissonJensen hCdamp_pos hF_diff hF_bd hF_bdy hz₀_pos hFz₀_ne
  have hae_Fne : ∀ᵐ σ : ℝ ∂volume, F_bdy σ ≠ 0 :=
    halfPlane_ae_bdy_ne_zero hCdamp_pos hF_diff hF_bd hF_bdy hz₀_pos hFz₀_ne
  -- 5. Cancel the outer factor `M * log ‖outerB0‖` via `uhp_log_outerB0_poisson`
  obtain ⟨hInt_B0, hEq_B0⟩ := uhp_log_outerB0_poisson hz₀_pos
  have hae_hne : ∀ᵐ σ : ℝ ∂volume, h_bdy σ ≠ 0 := by
    filter_upwards [hae_Fne] with σ hσ h0
    exact hσ (by simp [F_bdy, h0])
  have hae_split : (fun σ : ℝ => Real.log ‖h_bdy σ‖ * poissonKernel z₀.re z₀.im σ) =ᵐ[volume]
      (fun σ : ℝ => Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ -
        (M : ℝ) * (Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ * poissonKernel z₀.re z₀.im σ)) := by
    have hbad : volume ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).measure_zero volume
    have hae1 : ∀ᵐ σ : ℝ ∂volume, σ ∉ ({(-1 : ℝ), 1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hbad
    filter_upwards [hae_hne, hae1] with σ hne hσ1
    have hB0_ne : outerB0 (-Complex.I * (σ : ℂ)) ≠ 0 := by
      have h1 : σ ≠ 1 := fun h => hσ1 (by simp [h])
      have h2 : σ ≠ -1 := fun h => hσ1 (by simp [h])
      rw [outerB0_rot (σ : ℂ)]
      have hden : (σ : ℂ) + Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this
      exact mul_ne_zero
        (div_ne_zero (by rw [sub_ne_zero]; exact_mod_cast h1) hden)
        (div_ne_zero (by intro h; apply h2; have := congrArg Complex.re h; simp at this; linarith) hden)
    dsimp [F_bdy]
    rw [norm_mul, norm_pow, Real.log_mul (pow_ne_zero M (norm_ne_zero_iff.mpr hB0_ne))
      (norm_ne_zero_iff.mpr hne), Real.log_pow]
    ring
  have hInt_h : Integrable (fun σ : ℝ => Real.log ‖h_bdy σ‖ * poissonKernel (-ζ.im) ζ.re σ) := by
    rw [← hz₀_re, ← hz₀_im]
    exact (hInt_F.sub (hInt_B0.const_mul (M : ℝ))).congr hae_split.symm
  have hPJ_h : Real.log ‖h b‖ ≤
      ∫ σ : ℝ, Real.log ‖h_bdy σ‖ * poissonKernel (-ζ.im) ζ.re σ := by
    rw [← hz₀_re, ← hz₀_im]
    have hlhs : Real.log ‖F z₀‖ = (M : ℝ) * Real.log ‖outerB0 (-Complex.I * z₀)‖ + Real.log ‖h b‖ := by
      have h1 : -Complex.I * z₀ = ζ := by rw [hz₀_def]; ring_nf; simp [Complex.I_sq]
      rw [hFz₀_eq, h1, norm_mul, norm_pow,
        Real.log_mul (pow_ne_zero M (norm_ne_zero_iff.mpr hB0ζ_ne)) (norm_ne_zero_iff.mpr hhb),
        Real.log_pow]
    have hrhs : ∫ σ : ℝ, Real.log ‖h_bdy σ‖ * poissonKernel z₀.re z₀.im σ =
        (∫ σ : ℝ, Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ) -
        (M : ℝ) * ∫ σ : ℝ, Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ *
          poissonKernel z₀.re z₀.im σ := by
      rw [integral_congr_ae hae_split, integral_sub hInt_F (hInt_B0.const_mul (M : ℝ)),
        integral_const_mul]
    rw [hEq_B0] at hlhs
    linarith [hPJ_F, hlhs, hrhs]
  -- 6. Fold onto `(0, 1)` (slit) and `(0, 1)` (edge)
  have hnorm_even : ∀ᵐ σ : ℝ ∂volume, Real.log ‖h_bdy (-σ)‖ = Real.log ‖h_bdy σ‖ := by
    have hae0 : ∀ᵐ σ : ℝ ∂volume, σ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae0] with σ hσ0
    congr 1
    rcases lt_or_gt_of_ne hσ0 with hneg | hpos
    · have h1 : 0 < -σ := by linarith
      dsimp [h_bdy]
      simp only [h1, not_lt.mpr hneg.le, ↓reduceIte]
      by_cases hlt : -σ < 1
      · have hlt' : -1 < σ := by linarith
        simp [hlt, hlt']
      · have hlt' : ¬(-1 < σ) := by linarith
        simp [hlt, hlt']
    · have h1 : ¬(0 < -σ) := by linarith
      dsimp [h_bdy]
      simp only [h1, hpos, ↓reduceIte, neg_neg]
      by_cases hlt : σ < 1
      · have hlt' : -1 < -σ := by linarith
        simp [hlt, hlt']
      · have hlt' : ¬(-1 < -σ) := by linarith
        simp [hlt, hlt']
  obtain ⟨hInt_slit_raw, hInt_edge_raw, hFold_eq⟩ :=
    integral_mul_poissonKernel_eq_folded hζ_re hnorm_even hInt_h
  have hslit_eq_fun : ∀ v ∈ Ioo (0 : ℝ) 1, h_bdy v = h_slit (slitX A v) := fun v hv => by
    dsimp [h_bdy]; simp [hv.1, hv.2]
  have hedge_eq_fun : ∀ s ∈ Ioo (0 : ℝ) 1, h_bdy s⁻¹ = h_edge (edgeU A s) := fun s hs => by
    have hs1 : 1 < s⁻¹ := (one_lt_inv₀ hs.1).mpr hs.2
    dsimp [h_bdy]
    simp [zero_lt_one.trans hs1, not_lt.mpr hs1.le]
  have hInt_slit : IntegrableOn
      (fun v : ℝ => Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v) (Ioo 0 1) :=
    hInt_slit_raw.congr_fun (fun v hv => by dsimp; rw [hslit_eq_fun v hv]) measurableSet_Ioo
  have hInt_edge : IntegrableOn
      (fun s : ℝ => Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s) (Ioo 0 1) :=
    hInt_edge_raw.congr_fun (fun s hs => by dsimp; rw [hedge_eq_fun s hs]) measurableSet_Ioo
  have hae_slit_ne : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit (slitX A v) ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_hne] with v hv hne
    rwa [← hslit_eq_fun v hv]
  have hae_edge_ne : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge (edgeU A s) ≠ 0 := by
    -- Pull back `hae_hne` along `s ↦ s⁻¹` on `Ioo 0 1`
    let S0 : Set ℝ := {σ : ℝ | h_bdy σ = 0}
    have hind_int : Integrable (fun σ : ℝ => S0.indicator (fun _ => (1 : ℝ)) σ) := by
      refine (integrable_zero ℝ ℝ volume).congr ?_
      filter_upwards [hae_hne] with σ hσ
      have hnot : σ ∉ S0 := hσ
      simp [Set.indicator_of_notMem hnot]
    have himg : (fun s : ℝ => s⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
      ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact (one_lt_inv₀ h0).mpr h1
      · intro hy; exact ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
    have hcov := integral_image_eq_integral_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹) measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)
      (fun σ => S0.indicator (fun _ => (1 : ℝ)) σ)
    rw [himg] at hcov
    have hzero1 : ∫ σ in Ioi (1 : ℝ), S0.indicator (fun _ => (1 : ℝ)) σ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hae_hne] with σ hσ
      have hnot : σ ∉ S0 := hσ
      simp [Set.indicator_of_notMem hnot]
    rw [hzero1] at hcov
    have hcov_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹) measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)
      (fun σ => S0.indicator (fun _ => (1 : ℝ)) σ)).mp
    rw [himg] at hcov_int
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun s => mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      (hcov_int hind_int.integrableOn)).mp hcov.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero_ae] with s hs h0
    rw [← hedge_eq_fun s hs]
    intro heq0
    have hmem : s⁻¹ ∈ S0 := heq0
    simp only [Set.indicator_of_mem hmem, mul_one, Pi.zero_apply, abs_neg,
      abs_eq_zero, inv_eq_zero, pow_eq_zero_iff two_ne_zero] at h0
    exact hs.1.ne' h0
  refine ⟨hInt_slit, hInt_edge, hae_slit_ne, hae_edge_ne, ?_⟩
  have h1 : ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_bdy v‖ * foldedSlitKernel ζ v =
      ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v :=
    setIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [hslit_eq_fun v hv]
  have h2 : ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_bdy s⁻¹‖ * foldedEdgeKernel ζ s =
      ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [hedge_eq_fun s hs]
  linarith [hPJ_h, hFold_eq, h1, h2]

/-! ### Section 4: Universal log-singularity bound, geometry, and `isl:eq-F29a` (`b_t > 0`) -/

/-- General slit polynomial weight `w(x) = min(1, x²) / (1 + x)^{1 + q}` (`isl:F4`, `isl:eq-F29a`). -/
noncomputable def slitWeight (q x : ℝ) : ℝ :=
  min 1 (x ^ 2) / (1 + x) ^ (1 + q)

lemma slitWeight_pos {q x : ℝ} (hx : 0 < x) : 0 < slitWeight q x := by
  unfold slitWeight
  have h1 : 0 < min 1 (x ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hx)
  have h2 : 0 < (1 + x) ^ (1 + q) := Real.rpow_pos_of_pos (by linarith) _
  exact div_pos h1 h2

lemma integral_neg_log_Ioo {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => -Real.log t) (Ioo 0 δ) ∧
    ∫ t in Ioo (0 : ℝ) δ, (-Real.log t) = δ * (1 - Real.log δ) := by
  have hint_ii : IntervalIntegrable (fun t : ℝ => -Real.log t) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := δ)).neg
  have hint : IntegrableOn (fun t : ℝ => -Real.log t) (Ioo 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hint_ii).mono_set Ioo_subset_Ioc_self
  refine ⟨hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
    intervalIntegral.integral_neg, integral_log]
  simp only [zero_mul, sub_zero]
  ring

/-- Universal log-singularity bound at `0`: for a nonnegative density `p ≤ K` (`K ≥ 1`) on `(0, 1)`
with total mass `≤ 1`, `∫ t in Ioo 0 1, (-log t) * p t ≤ 1 + 2 * log K`. -/
lemma integral_neg_log_mul_density_le {K : ℝ} (hK : 1 ≤ K) {p : ℝ → ℝ}
    (hp_int : IntegrableOn p (Ioo 0 1))
    (hp_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ p t)
    (hp_le : ∀ t ∈ Ioo (0 : ℝ) 1, p t ≤ K)
    (hp_mass : ∫ t in Ioo (0 : ℝ) 1, p t ≤ 1) :
    IntegrableOn (fun t : ℝ => (-Real.log t) * p t) (Ioo 0 1) ∧
    ∫ t in Ioo (0 : ℝ) 1, (-Real.log t) * p t ≤ 1 + 2 * Real.log K := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨hlog1_int, _⟩ := integral_neg_log_Ioo zero_lt_one
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (-Real.log t) * p t) (volume.restrict (Ioo 0 1)) :=
    (Real.measurable_log.neg.aestronglyMeasurable.restrict).mul hp_int.aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ => (-Real.log t) * p t) (Ioo 0 1) := by
    refine (hlog1_int.mul_const K).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlog_nn : 0 ≤ -Real.log t := by linarith [Real.log_neg ht.1 ht.2]
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (hp_nn t ht))]
    exact mul_le_mul_of_nonneg_left (hp_le t ht) hlog_nn
  refine ⟨hint, ?_⟩
  set δ : ℝ := K⁻¹ with hδ_def
  have hδ0 : 0 < δ := inv_pos.mpr hK0
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hK
  obtain ⟨hlogδ_int, hlogδ_eq⟩ := integral_neg_log_Ioo hδ0
  -- Split `Ioo 0 1 =ᵐ Ioo 0 δ ∪ Ioo δ 1`
  have hunion : Ioo (0 : ℝ) δ ∪ Ioo δ 1 =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hsub : Ioo (0 : ℝ) δ ∪ Ioo δ 1 ⊆ Ioo (0 : ℝ) 1 := by
      rintro t (ht | ht)
      · exact ⟨ht.1, lt_of_lt_of_le ht.2 hδ1⟩
      · exact ⟨hδ0.trans ht.1, ht.2⟩
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) δ ∪ Ioo δ 1) ⊆ {δ} := by
      intro t ht
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff] at ht ⊢
      push Not at ht
      rcases lt_trichotomy t δ with h | h | h
      · exact absurd h (not_lt.mpr (ht.2.1 ht.1.1))
      · exact h
      · exact absurd ht.1.2 (not_lt.mpr (ht.2.2 h))
    refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hsub]; simp, ?_⟩
    exact measure_mono_null hdiff (measure_singleton δ)
  have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ioo δ 1) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
  have hsub1 : Ioo (0 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hδ1⟩
  have hsub2 : Ioo δ 1 ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨hδ0.trans ht.1, ht.2⟩
  rw [← setIntegral_congr_set hunion,
    setIntegral_union hdisj measurableSet_Ioo (hint.mono_set hsub1) (hint.mono_set hsub2)]
  -- Bound on `Ioo 0 δ`
  have h1 : ∫ t in Ioo (0 : ℝ) δ, (-Real.log t) * p t ≤ 1 + Real.log K := by
    have hle : ∫ t in Ioo (0 : ℝ) δ, (-Real.log t) * p t ≤
        ∫ t in Ioo (0 : ℝ) δ, (-Real.log t) * K := by
      refine setIntegral_mono_on (hint.mono_set hsub1) (hlogδ_int.mul_const K) measurableSet_Ioo ?_
      intro t ht
      have hlog_nn : 0 ≤ -Real.log t := by linarith [Real.log_neg ht.1 (lt_of_lt_of_le ht.2 hδ1)]
      exact mul_le_mul_of_nonneg_left (hp_le t (hsub1 ht)) hlog_nn
    rw [integral_mul_const, hlogδ_eq, hδ_def, Real.log_inv] at hle
    have hsimp : K⁻¹ * (1 - -Real.log K) * K = 1 + Real.log K := by field_simp [hK0.ne']; ring
    linarith
  -- Bound on `Ioo δ 1`
  have h2 : ∫ t in Ioo δ 1, (-Real.log t) * p t ≤ Real.log K := by
    have hle : ∫ t in Ioo δ 1, (-Real.log t) * p t ≤
        ∫ t in Ioo δ 1, Real.log K * p t := by
      refine setIntegral_mono_on (hint.mono_set hsub2) ((hp_int.mono_set hsub2).const_mul _)
        measurableSet_Ioo ?_
      intro t ht
      have hlog : -Real.log t ≤ Real.log K := by
        have hlt := Real.log_le_log hδ0 ht.1.le
        rw [hδ_def, Real.log_inv] at hlt
        linarith
      exact mul_le_mul_of_nonneg_right hlog (hp_nn t (hsub2 ht))
    rw [integral_const_mul] at hle
    have hmass2 : ∫ t in Ioo δ 1, p t ≤ 1 := by
      have hsub_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] p := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hp_nn t ht
      exact (setIntegral_mono_set hp_int hsub_nn (Eventually.of_forall hsub2)).trans hp_mass
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
    nlinarith
  linarith

/-- Universal log-singularity bound at `1`: for a nonnegative density `p ≤ K` (`K ≥ 1`) on `(0, 1)`
with total mass `≤ 1`, `∫ t in Ioo 0 1, (-log (1 - t)) * p t ≤ 1 + 2 * log K`. -/
lemma integral_neg_log_one_sub_mul_density_le {K : ℝ} (hK : 1 ≤ K) {p : ℝ → ℝ}
    (hp_int : IntegrableOn p (Ioo 0 1))
    (hp_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ p t)
    (hp_le : ∀ t ∈ Ioo (0 : ℝ) 1, p t ≤ K)
    (hp_mass : ∫ t in Ioo (0 : ℝ) 1, p t ≤ 1) :
    IntegrableOn (fun t : ℝ => (-Real.log (1 - t)) * p t) (Ioo 0 1) ∧
    ∫ t in Ioo (0 : ℝ) 1, (-Real.log (1 - t)) * p t ≤ 1 + 2 * Real.log K := by
  let φ : ℝ → ℝ := fun t => 1 - t
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y; simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · intro ⟨h0, h1⟩; exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-1) (Ioo 0 1) t := fun t _ => by
    have hd : HasDerivAt φ (0 - 1) t := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    simpa using hd.hasDerivWithinAt
  have hinj : InjOn φ (Ioo 0 1) := fun _ _ _ _ h => by dsimp [φ] at h; linarith
  let p' : ℝ → ℝ := fun t => p (1 - t)
  have hp'_int : IntegrableOn p' (Ioo 0 1) := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj p).mp
    rw [himg] at hcov
    simpa [p', φ, abs_neg, abs_one, one_smul] using hcov hp_int
  have hp'_mass : ∫ t in Ioo (0 : ℝ) 1, p' t ≤ 1 := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj p
    rw [himg] at hcov
    simpa [p', φ, abs_neg, abs_one, one_smul] using hcov.symm.trans_le hp_mass
  obtain ⟨hInt', hLe'⟩ := integral_neg_log_mul_density_le hK hp'_int
    (fun t ht => hp_nn (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => hp_le (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) hp'_mass
  have hInt : IntegrableOn (fun t : ℝ => (-Real.log (1 - t)) * p t) (Ioo 0 1) := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun t => (-Real.log (1 - t)) * p t)).mpr
    rw [himg] at hcov
    refine hcov ?_
    simpa [φ, p', abs_neg, abs_one, one_smul] using hInt'
  refine ⟨hInt, ?_⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun t => (-Real.log (1 - t)) * p t)
  rw [himg] at hcov
  simp only [φ, abs_neg, abs_one, one_smul, sub_sub_cancel] at hcov
  exact hcov.trans_le hLe'

/-! #### Geometry bounds for `slitX` and `edgeU` (uniform in `A ≥ 0`, including `A = 0`) -/

lemma slitX_nonneg_of_nonneg {A v : ℝ} : 0 ≤ slitX A v := by
  unfold slitX
  exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le

/-- Uniform lower bound `v / (2 π) ≤ slitX A v` for all `A ≥ 0` and `0 ≤ v < 1`. -/
lemma slitX_ge_div_two_pi {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    v / (2 * π) ≤ slitX A v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hsinh_le : Real.sinh (v / 2) ≤ v := by
    set t : ℝ := v / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
    have h1mt : 0 < 1 - t := by linarith
    have hneg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hpos : Real.exp t ≤ 1 + 2 * t := by
      have h1 : (1 - t) * Real.exp t ≤ 1 := by
        calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
              mul_le_mul_of_nonneg_right hneg (Real.exp_pos t).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
      nlinarith
    rw [Real.sinh_eq]
    dsimp [t] at hpos hneg ⊢
    linarith
  have hv_le_sq : v ≤ √((A + v ^ 2) / (1 - v ^ 2)) := by
    calc v = √(v ^ 2) := (Real.sqrt_sq hv0).symm
      _ ≤ √((A + v ^ 2) / (1 - v ^ 2)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [le_div_iff₀ h1v]
          nlinarith [sq_nonneg v]
  have hars : v / 2 ≤ Real.arsinh (√((A + v ^ 2) / (1 - v ^ 2))) := by
    calc v / 2 = Real.arsinh (Real.sinh (v / 2)) := (Real.arsinh_sinh _).symm
      _ ≤ Real.arsinh v := Real.arsinh_le_arsinh.mpr hsinh_le
      _ ≤ Real.arsinh (√((A + v ^ 2) / (1 - v ^ 2))) := Real.arsinh_le_arsinh.mpr hv_le_sq
  unfold slitX
  rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- Uniform logarithmic upper bound on `slitX A v` for all `A ≥ 0` and `0 ≤ v < 1`. -/
lemma slitX_le_log_of_nonneg {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    slitX A v ≤ Real.log (2 * √(1 + A)) / π + (-Real.log (1 - v)) / (2 * π) := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have h1v1 : 0 < 1 - v := by linarith
  have hAv : 0 ≤ A + v ^ 2 := by positivity
  have h1A : 0 < 1 + A := by linarith
  have hq : 0 ≤ (A + v ^ 2) / (1 - v ^ 2) := div_nonneg hAv h1v.le
  have hR_eq : slitX A v = Real.log ((√(A + v ^ 2) + √(1 + A)) / √(1 - v ^ 2)) / π := by
    unfold slitX Real.arsinh
    congr 1; congr 1
    have h1 : √((A + v ^ 2) / (1 - v ^ 2)) = √(A + v ^ 2) / √(1 - v ^ 2) :=
      Real.sqrt_div hAv _
    have h2 : 1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2 = (1 + A) / (1 - v ^ 2) := by
      rw [Real.sq_sqrt hq]; field_simp; ring
    have h3 : √(1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2) = √(1 + A) / √(1 - v ^ 2) := by
      rw [h2, Real.sqrt_div h1A.le _]
    rw [h3, h1]; ring
  rw [hR_eq]
  have hnum_le : √(A + v ^ 2) + √(1 + A) ≤ 2 * √(1 + A) := by
    have : √(A + v ^ 2) ≤ √(1 + A) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hden_ge : √(1 - v) ≤ √(1 - v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hnum_pos : 0 < √(A + v ^ 2) + √(1 + A) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr h1A)
  have hquot : (√(A + v ^ 2) + √(1 + A)) / √(1 - v ^ 2) ≤ 2 * √(1 + A) / √(1 - v) :=
    div_le_div₀ (by positivity) hnum_le (Real.sqrt_pos.mpr h1v1) hden_ge
  have hlog : Real.log ((√(A + v ^ 2) + √(1 + A)) / √(1 - v ^ 2)) ≤
      Real.log (2 * √(1 + A) / √(1 - v)) :=
    Real.log_le_log (div_pos hnum_pos (Real.sqrt_pos.mpr h1v)) hquot
  rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr h1v1).ne', Real.log_sqrt h1v1.le] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog Real.pi_pos.le
  linarith [show (Real.log (2 * √(1 + A)) - Real.log (1 - v) / 2) / π =
    Real.log (2 * √(1 + A)) / π + (-Real.log (1 - v)) / (2 * π) by ring]

/-- Pointwise comparison `edgeU A s ≤ slitX A s` for all `A ≥ 0`, `s ∈ (0, 1)`. -/
lemma edgeU_le_slitX {A s : ℝ} (hA : 0 ≤ A) (hs0 : 0 < s) (hs1 : s < 1) :
    edgeU A s ≤ slitX A s := by
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hsh1 := sinh_edgeU hA hs0 hs1
  have hsh2 : Real.sinh (π * slitX A s) = √((A + s ^ 2) / (1 - s ^ 2)) := sinh_slitX
  have hle : Real.sinh (π * edgeU A s) ≤ Real.sinh (π * slitX A s) := by
    rw [hsh1, hsh2]
    calc s * √((1 + A) / (1 - s ^ 2))
        = √(s ^ 2) * √((1 + A) / (1 - s ^ 2)) := by rw [Real.sqrt_sq hs0.le]
      _ = √(s ^ 2 * ((1 + A) / (1 - s ^ 2))) := (Real.sqrt_mul (sq_nonneg s) _).symm
      _ ≤ √((A + s ^ 2) / (1 - s ^ 2)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ h1s.le
          nlinarith
  have h2 := Real.sinh_le_sinh.mp hle
  exact le_of_mul_le_mul_left h2 Real.pi_pos

lemma edgeU_pos_of_nonneg {A s : ℝ} (hA : 0 ≤ A) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < edgeU A s := by
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hsh := sinh_edgeU hA hs0 hs1
  have hsh_pos : 0 < Real.sinh (π * edgeU A s) := by rw [hsh]; positivity
  exact pos_of_mul_pos_right (Real.sinh_pos_iff.mp hsh_pos) Real.pi_pos.le

lemma edgeU_le_log_of_nonneg {A s : ℝ} (hA : 0 ≤ A) (hs0 : 0 < s) (hs1 : s < 1) :
    edgeU A s ≤ Real.log (2 * √(1 + A)) / π + (-Real.log (1 - s)) / (2 * π) :=
  (edgeU_le_slitX hA hs0 hs1).trans (slitX_le_log_of_nonneg hA hs0.le hs1)

lemma continuousOn_edgeU {A : ℝ} (hA : 0 ≤ A) : ContinuousOn (edgeU A) (Ioo 0 1) := by
  intro s hs
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hcont : ContinuousOn (fun t : ℝ => Real.arsinh (t * √((1 + A) / (1 - t ^ 2))) / π) (Ioo 0 1) := by
    refine ContinuousOn.div_const ?_ π
    refine Real.continuous_arsinh.comp_continuousOn ?_
    refine continuousOn_id.mul (Real.continuous_sqrt.comp_continuousOn ?_)
    exact continuousOn_const.div (by fun_prop) fun t ht => (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)
  have heq : EqOn (edgeU A) (fun t : ℝ => Real.arsinh (t * √((1 + A) / (1 - t ^ 2))) / π) (Ioo 0 1) := by
    intro t ht
    have hsh := sinh_edgeU hA ht.1 ht.2
    dsimp
    rw [← hsh, Real.arsinh_sinh, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  exact (hcont s hs).congr (fun t ht => heq ht) (heq hs)

lemma slitXDeriv_pos_of_nonneg {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < slitXDeriv A v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have h1A : 0 < 1 + A := by linarith
  unfold slitXDeriv
  positivity

lemma slitXDeriv_ge_of_nonneg {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 < v) (hv1 : v < 1) :
    v / π ≤ slitXDeriv A v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have h1v_le : 1 - v ^ 2 ≤ 1 := by nlinarith
  have hAv_le : √(A + v ^ 2) ≤ √(1 + A) := Real.sqrt_le_sqrt (by nlinarith)
  have hden_pos : 0 < π * (1 - v ^ 2) * √(A + v ^ 2) := by positivity
  unfold slitXDeriv
  rw [div_le_div_iff₀ Real.pi_pos hden_pos]
  have h1 : (1 - v ^ 2) * √(A + v ^ 2) ≤ 1 * √(1 + A) :=
    mul_le_mul h1v_le hAv_le (Real.sqrt_nonneg _) zero_le_one
  have h2 : 0 ≤ v * π := by positivity
  nlinarith

lemma slitXDeriv_le_of_nonneg {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 < v) (hv1 : v < 1) :
    slitXDeriv A v ≤ √(1 + A) / (π * (1 - v)) := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have h1v1 : 0 < 1 - v := by linarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have hv_le : v ≤ √(A + v ^ 2) := by
    calc v = √(v ^ 2) := (Real.sqrt_sq hv0.le).symm
      _ ≤ √(A + v ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h1v_ge : 1 - v ≤ 1 - v ^ 2 := by nlinarith
  unfold slitXDeriv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : (1 - v) * v ≤ (1 - v ^ 2) * √(A + v ^ 2) :=
    mul_le_mul h1v_ge hv_le hv0.le h1v.le
  have hfac : 0 ≤ √(1 + A) * π := by positivity
  nlinarith

lemma hasDerivAt_slitX_of_nonneg {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt (slitX A) (slitXDeriv A v) v := by
  rcases hA.eq_or_lt with rfl | hpos
  · -- `A = 0`: `slitX 0 v = arsinh (√(v² / (1 - v²))) / π`
    have h1v : 0 < 1 - v ^ 2 := by nlinarith
    have hq_pos : 0 < (0 + v ^ 2) / (1 - v ^ 2) := by positivity
    have hnum : HasDerivAt (fun t : ℝ => (0 : ℝ) + t ^ 2) (2 * v) v := by
      have h := (hasDerivAt_const v (0 : ℝ)).add (hasDerivAt_pow 2 v)
      convert h using 1; norm_num
    have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * v)) v := by
      have h := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v)
      convert h using 1; norm_num
    have hq : HasDerivAt (fun t : ℝ => (0 + t ^ 2) / (1 - t ^ 2))
        ((2 * v * (1 - v ^ 2) - (0 + v ^ 2) * -(2 * v)) / (1 - v ^ 2) ^ 2) v :=
      hnum.div hden h1v.ne'
    have hsq : HasDerivAt (fun t : ℝ => √((0 + t ^ 2) / (1 - t ^ 2)))
        (((2 * v * (1 - v ^ 2) - (0 + v ^ 2) * -(2 * v)) / (1 - v ^ 2) ^ 2) /
          (2 * √((0 + v ^ 2) / (1 - v ^ 2)))) v :=
      hq.sqrt hq_pos.ne'
    have hars := HasDerivAt.comp (h₂ := Real.arsinh) (h := fun t : ℝ => √((0 + t ^ 2) / (1 - t ^ 2))) v
      (Real.hasDerivAt_arsinh _) hsq
    refine (hars.div_const π).congr_deriv ?_
    have h1 : √((0 + v ^ 2) / (1 - v ^ 2)) = v / √(1 - v ^ 2) := by
      rw [zero_add, Real.sqrt_div (sq_nonneg v), Real.sqrt_sq hv0.le]
    have h2 : 1 + √((0 + v ^ 2) / (1 - v ^ 2)) ^ 2 = 1 / (1 - v ^ 2) := by
      rw [Real.sq_sqrt hq_pos.le]; field_simp; ring
    have h3 : √(1 + √((0 + v ^ 2) / (1 - v ^ 2)) ^ 2) = 1 / √(1 - v ^ 2) := by
      rw [h2, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [h3, h1]
    unfold slitXDeriv
    rw [add_zero, zero_add, Real.sqrt_one, Real.sqrt_sq hv0.le]
    have hs1v : 0 < √(1 - v ^ 2) := Real.sqrt_pos.mpr h1v
    have hsq1v : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1v.le
    field_simp [Real.pi_pos.ne', h1v.ne', hs1v.ne', hv0.ne']
    nlinarith [hsq1v]
  · exact hasDerivAt_slitX hpos hv0 hv1

lemma strictMonoOn_slitX_of_nonneg {A : ℝ} (hA : 0 ≤ A) : StrictMonoOn (slitX A) (Ioo 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have h1 : 0 < 1 - v₁ ^ 2 := by nlinarith [hv₁.1, hv₁.2]
  have h2 : 0 < 1 - v₂ ^ 2 := by nlinarith [hv₂.1, hv₂.2]
  unfold slitX
  refine div_lt_div_of_pos_right
    (Real.arsinh_strictMono (Real.sqrt_lt_sqrt (div_nonneg (by positivity) h1.le) ?_)) Real.pi_pos
  rw [div_lt_div_iff₀ h1 h2]
  have hvsq : v₁ ^ 2 < v₂ ^ 2 := by nlinarith [hv₁.1, hv₂.1]
  nlinarith

lemma slitX_image_Ioo_of_nonneg {bt : ℝ} (hbt : 0 ≤ bt) :
    slitX (aOfBt bt) '' Ioo 0 1 = Ioi bt := by
  rcases hbt.eq_or_lt with rfl | hpos
  · have hA0 : aOfBt 0 = 0 := by simp [aOfBt]
    rw [hA0]
    ext u
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      have := slitX_ge_div_two_pi le_rfl hv0.le hv1
      exact lt_of_lt_of_le (by positivity) this
    · intro hu
      set S : ℝ := Real.sinh (π * u)
      have hS0 : 0 < S := Real.sinh_pos_iff.mpr (by positivity)
      have hS1 : 0 < S ^ 2 + 1 := by positivity
      set v : ℝ := S / √(S ^ 2 + 1) with hv_def
      have hv0 : 0 < v := div_pos hS0 (Real.sqrt_pos.mpr hS1)
      have hvsq : v ^ 2 = S ^ 2 / (S ^ 2 + 1) := by
        rw [hv_def, div_pow, Real.sq_sqrt hS1.le]
      have hv1 : v < 1 := by
        have hlt : v ^ 2 < 1 := by rw [hvsq, div_lt_one hS1]; linarith
        nlinarith
      refine ⟨v, ⟨hv0, hv1⟩, ?_⟩
      unfold slitX
      have hq : (0 + v ^ 2) / (1 - v ^ 2) = S ^ 2 := by
        rw [zero_add, hvsq]
        have h1 : 1 - S ^ 2 / (S ^ 2 + 1) = 1 / (S ^ 2 + 1) := by field_simp [hS1.ne']; ring
        rw [h1]; field_simp [hS1.ne']
      rw [hq, Real.sqrt_sq hS0.le, Real.arsinh_sinh, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  · exact slitX_image_Ioo hpos

/-- Change of variables `x = slitX (aOfBt bt) v` between `Ioi bt` and `Ioo 0 1` (`0 ≤ bt`). -/
lemma slitX_change_of_vars {bt : ℝ} (hbt : 0 ≤ bt) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi bt)) :
    IntegrableOn (fun v : ℝ => f (slitX (aOfBt bt) v) * slitXDeriv (aOfBt bt) v) (Ioo 0 1) ∧
    ∫ v in Ioo (0 : ℝ) 1, f (slitX (aOfBt bt) v) * slitXDeriv (aOfBt bt) v =
      ∫ x in Ioi bt, f x := by
  set A := aOfBt bt with hA_def
  have hA : 0 ≤ A := by unfold aOfBt at hA_def; rw [hA_def]; positivity
  have himg := slitX_image_Ioo_of_nonneg hbt
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (slitX A) (slitXDeriv A v) (Ioo 0 1) v :=
    fun v hv => (hasDerivAt_slitX_of_nonneg hA hv.1 hv.2).hasDerivWithinAt
  have hinj : InjOn (slitX A) (Ioo 0 1) := (strictMonoOn_slitX_of_nonneg hA).injOn
  have hcov_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj f).mp
  rw [himg] at hcov_int
  have hInt_raw := hcov_int hf
  have hcongr : ∀ v ∈ Ioo (0 : ℝ) 1,
      |slitXDeriv A v| • f (slitX A v) = f (slitX A v) * slitXDeriv A v := fun v hv => by
    rw [smul_eq_mul, abs_of_pos (slitXDeriv_pos_of_nonneg hA hv.1 hv.2), mul_comm]
  refine ⟨hInt_raw.congr_fun hcongr measurableSet_Ioo, ?_⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f
  rw [himg] at hcov
  rw [hcov]
  exact (setIntegral_congr_fun measurableSet_Ioo hcongr).symm

/-- Linear-growth integrability on the slit `(0, 1)` against `foldedSlitKernel ζ`. -/
lemma integrableOn_of_linear_growth_slit {bt KS : ℝ} (hbt : 0 ≤ bt) (hKS : 0 ≤ KS)
    {ζ : ℂ} (hζ : 0 < ζ.re) {S : ℝ → ℝ} (hS_meas : Measurable S)
    (hS_bd : ∀ x : ℝ, bt < x → |S x| ≤ KS * (1 + |x|)) :
    IntegrableOn (fun v : ℝ => S (slitX (aOfBt bt) v) * foldedSlitKernel ζ v) (Ioo 0 1) := by
  set A := aOfBt bt with hA_def
  have hA : 0 ≤ A := by unfold aOfBt at hA_def; rw [hA_def]; positivity
  obtain ⟨hps_int, _, hmass⟩ := slitHarmonicMass_add_edge hζ
  have hmass_le : ∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v ≤ 1 := by
    have : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s :=
      setIntegral_nonneg measurableSet_Ioo fun s _ => foldedEdgeKernel_nonneg hζ.le s
    unfold slitHarmonicMass at hmass; linarith
  set Ks : ℝ := 1 + ζ.re⁻¹
  have hKs1 : 1 ≤ Ks := by dsimp [Ks]; linarith [inv_pos.mpr hζ]
  have hps_le : ∀ v ∈ Ioo (0 : ℝ) 1, foldedSlitKernel ζ v ≤ Ks := fun v _ => by
    have h1 := foldedSlitKernel_le hζ v
    have h2 : 2 / (π * ζ.re) ≤ ζ.re⁻¹ := by
      have hpi : 2 < π := by linarith [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, mul_div_cancel_right₀ _ hζ.ne']
      linarith
    dsimp [Ks]; linarith
  obtain ⟨hlog1_int, _⟩ := integral_neg_log_one_sub_mul_density_le hKs1 hps_int
    (fun v _ => foldedSlitKernel_nonneg hζ.le v) hps_le hmass_le
  set C0 : ℝ := Real.log (2 * √(1 + A)) / π
  have hdom : IntegrableOn (fun v : ℝ =>
      (KS * (1 + C0)) * foldedSlitKernel ζ v +
      (KS / (2 * π)) * ((-Real.log (1 - v)) * foldedSlitKernel ζ v)) (Ioo 0 1) :=
    (hps_int.const_mul _).add (hlog1_int.const_mul _)
  have hmeas_slitX : Measurable (slitX A) := by
    unfold slitX
    exact (Real.continuous_arsinh.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        ((measurable_const.add (measurable_id.pow_const 2)).div
          (measurable_const.sub (measurable_id.pow_const 2))))).div_const π
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => S (slitX A v) * foldedSlitKernel ζ v) (volume.restrict (Ioo 0 1)) :=
    ((hS_meas.comp hmeas_slitX).mul (continuous_foldedSlitKernel hζ).measurable).aestronglyMeasurable.restrict
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hx_gt : bt < slitX A v := by
    have : slitX A v ∈ Ioi bt := by
      rw [← slitX_image_Ioo_of_nonneg hbt]; exact ⟨v, hv, rfl⟩
    exact mem_Ioi.mp this
  have hx_nn : 0 ≤ slitX A v := slitX_nonneg_of_nonneg
  have hx_le := slitX_le_log_of_nonneg hA hv.1.le hv.2
  have hS_v : |S (slitX A v)| ≤ KS * (1 + C0) + (KS / (2 * π)) * (-Real.log (1 - v)) := by
    have h1 := hS_bd (slitX A v) hx_gt
    rw [abs_of_nonneg hx_nn] at h1
    have h2 : KS * (1 + slitX A v) ≤ KS * (1 + (C0 + (-Real.log (1 - v)) / (2 * π))) :=
      mul_le_mul_of_nonneg_left (by linarith) hKS
    have h3 : KS * (1 + (C0 + (-Real.log (1 - v)) / (2 * π))) =
        KS * (1 + C0) + (KS / (2 * π)) * (-Real.log (1 - v)) := by ring
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (foldedSlitKernel_nonneg hζ.le v)]
  have hmul := mul_le_mul_of_nonneg_right hS_v (foldedSlitKernel_nonneg hζ.le v)
  linarith

/-- Linear-growth integrability on the edge `(0, 1)` against `foldedEdgeKernel ζ`. -/
lemma integrableOn_of_linear_growth_edge {bt KE Z : ℝ} (_hbt : 0 ≤ bt) (hKE : 0 ≤ KE)
    {ζ : ℂ} (hζ : 0 < ζ.re) (hZ : ‖ζ‖ ≤ Z) {E : ℝ → ℝ} (hE_meas : Measurable E)
    (hE_bd : ∀ u : ℝ, 0 < u → |E u| ≤ KE * (1 + |u|)) :
    IntegrableOn (fun s : ℝ => E (edgeU (aOfBt bt) s) * foldedEdgeKernel ζ s) (Ioo 0 1) := by
  set A := aOfBt bt with hA_def
  have hA : 0 ≤ A := by unfold aOfBt at hA_def; rw [hA_def]; positivity
  obtain ⟨_, hpe_int, hmass⟩ := slitHarmonicMass_add_edge hζ
  have hmass_le : ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s ≤ 1 := by
    linarith [slitHarmonicMass_pos hζ]
  have hZ_nn : 0 ≤ Z := (norm_nonneg ζ).trans hZ
  set Ke : ℝ := 3 * (Z + 1) ^ 2 * (1 + ζ.re⁻¹)
  have hKe1 : 1 ≤ Ke := by
    have h1 : 1 ≤ (Z + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ 1 + ζ.re⁻¹ := by linarith [inv_pos.mpr hζ]
    dsimp [Ke]; nlinarith
  have hpe_le : ∀ s ∈ Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s ≤ Ke := fun s hs => by
    have h1 := foldedEdgeKernel_le hζ hZ hs.1 hs.2
    have hpi : (8 : ℝ) / π ≤ 3 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have h2 : 8 * (Z + 1) ^ 2 / π ≤ 3 * (Z + 1) ^ 2 := by
      have : 8 * (Z + 1) ^ 2 / π = (8 / π) * (Z + 1) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
    dsimp [Ke]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  obtain ⟨hlog1_int, _⟩ := integral_neg_log_one_sub_mul_density_le hKe1 hpe_int
    (fun s _ => foldedEdgeKernel_nonneg hζ.le s) hpe_le hmass_le
  set C0 : ℝ := Real.log (2 * √(1 + A)) / π
  have hdom : IntegrableOn (fun s : ℝ =>
      (KE * (1 + C0)) * foldedEdgeKernel ζ s +
      (KE / (2 * π)) * ((-Real.log (1 - s)) * foldedEdgeKernel ζ s)) (Ioo 0 1) :=
    (hpe_int.const_mul _).add (hlog1_int.const_mul _)
  have hmeas_edgeU : Measurable (edgeU A) := by
    have hm0 : Measurable edgeU0 := by
      unfold edgeU0
      exact (Real.continuous_arsinh.measurable.comp
        ((measurable_const.mul measurable_id).div
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (measurable_id.pow_const 2))))).div_const π
    unfold edgeU
    exact (Real.continuous_arsinh.measurable.comp
      (measurable_const.mul (Real.continuous_sinh.measurable.comp
        (measurable_const.mul hm0)))).div_const π
  have hmeas_pe : AEStronglyMeasurable (foldedEdgeKernel ζ) (volume.restrict (Ioo 0 1)) :=
    (continuousOn_foldedEdgeKernel hζ).aestronglyMeasurable measurableSet_Ioo
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => E (edgeU A s) * foldedEdgeKernel ζ s) (volume.restrict (Ioo 0 1)) :=
    ((hE_meas.comp hmeas_edgeU).aestronglyMeasurable.restrict).mul hmeas_pe
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hu_pos : 0 < edgeU A s := edgeU_pos_of_nonneg hA hs.1 hs.2
  have hu_le := edgeU_le_log_of_nonneg hA hs.1 hs.2
  have hE_s : |E (edgeU A s)| ≤ KE * (1 + C0) + (KE / (2 * π)) * (-Real.log (1 - s)) := by
    have h1 := hE_bd (edgeU A s) hu_pos
    rw [abs_of_pos hu_pos] at h1
    have h2 : KE * (1 + edgeU A s) ≤ KE * (1 + (C0 + (-Real.log (1 - s)) / (2 * π))) :=
      mul_le_mul_of_nonneg_left (by linarith) hKE
    have h3 : KE * (1 + (C0 + (-Real.log (1 - s)) / (2 * π))) =
        KE * (1 + C0) + (KE / (2 * π)) * (-Real.log (1 - s)) := by ring
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (foldedEdgeKernel_nonneg hζ.le s)]
  have hmul := mul_le_mul_of_nonneg_right hE_s (foldedEdgeKernel_nonneg hζ.le s)
  linarith

/-- Explicit constant `C(B₀, Z, p, q)` for `isl:eq-F29a`. -/
noncomputable def cF29a (B0 Z p q : ℝ) : ℝ :=
  let C0 := Real.log (2 * √(1 + aOfBt B0)) / π
  Real.exp (p * (C0 + 1 + Real.log (3 * (Z + 1) ^ 2)) + 1 + Real.log π + 1 +
    (1 + q) * (C0 + 1) + 2 * Real.log (2 * π) + 2)

lemma cF29a_pos (B0 Z p q : ℝ) : 0 < cF29a B0 Z p q := Real.exp_pos _

/-- Helper: edge integral upper bound in `weighted_folded_poissonJensen`. -/
private lemma weighted_edge_integral_le {B0 Z p bt a Be KE : ℝ}
    (hbt0 : 0 ≤ bt) (hbtB0 : bt ≤ B0) (hp : 0 ≤ p) (hBe_pos : 0 < Be) (hKE : 0 ≤ KE)
    {ζ : ℂ} (hζ : 0 < ζ.re) (hZ : ‖ζ‖ ≤ Z)
    {E : ℝ → ℝ} (hE_meas : Measurable E) (hE_bd : ∀ u : ℝ, 0 < u → |E u| ≤ KE * (1 + |u|))
    {h_edge : ℝ → ℂ}
    (hInt_edge : IntegrableOn (fun s : ℝ => Real.log ‖h_edge (edgeU (aOfBt bt) s)‖ * foldedEdgeKernel ζ s) (Ioo 0 1))
    (hae_edge_ne : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge (edgeU (aOfBt bt) s) ≠ 0)
    (hedge_le : ∀ u : ℝ, 0 < u → ‖h_edge u‖ ≤ Be * (1 + u) ^ p * Real.exp (a * E u)) :
    let A := aOfBt bt
    let m := slitHarmonicMass ζ
    let C0 := Real.log (2 * √(1 + aOfBt B0)) / π
    ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s ≤
      (1 - m) * Real.log Be + p * (C0 + 1 + Real.log (3 * (Z + 1) ^ 2) + Real.log (1 + ζ.re⁻¹)) +
      a * ∫ s in Ioo (0 : ℝ) 1, E (edgeU A s) * foldedEdgeKernel ζ s := by
  intro A m C0
  have hA : 0 ≤ A := by dsimp [A]; unfold aOfBt; positivity
  have hAB0 : A ≤ aOfBt B0 := by
    dsimp [A]; unfold aOfBt
    have hsh : Real.sinh (π * bt) ≤ Real.sinh (π * B0) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hbtB0 Real.pi_pos.le)
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hsh 2
  obtain ⟨_, hpe_int, hmass_eq⟩ := slitHarmonicMass_add_edge hζ
  have hm_pos : 0 < m := slitHarmonicMass_pos hζ
  have hedge_mass : ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s = 1 - m := by linarith
  have hZ_nn : 0 ≤ Z := (norm_nonneg ζ).trans hZ
  set Ks : ℝ := 1 + ζ.re⁻¹
  set Ke : ℝ := 3 * (Z + 1) ^ 2 * Ks
  have hKs1 : 1 ≤ Ks := by dsimp [Ks]; linarith [inv_pos.mpr hζ]
  have hKs_pos : 0 < Ks := lt_of_lt_of_le zero_lt_one hKs1
  have hKe1 : 1 ≤ Ke := by
    have h1 : 1 ≤ (Z + 1) ^ 2 := by nlinarith
    dsimp [Ke]; nlinarith
  have hpe_le : ∀ s ∈ Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s ≤ Ke := fun s hs => by
    have h1 := foldedEdgeKernel_le hζ hZ hs.1 hs.2
    have hpi : (8 : ℝ) / π ≤ 3 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have h2 : 8 * (Z + 1) ^ 2 / π ≤ 3 * (Z + 1) ^ 2 := by
      have : 8 * (Z + 1) ^ 2 / π = (8 / π) * (Z + 1) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
    dsimp [Ke, Ks]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  obtain ⟨hlog1_e_int, hlog1_e_le⟩ := integral_neg_log_one_sub_mul_density_le hKe1 hpe_int
    (fun s _ => foldedEdgeKernel_nonneg hζ.le s) hpe_le (by linarith)
  have hC0_ge : Real.log (2 * √(1 + A)) / π ≤ C0 := by
    dsimp [C0]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) Real.pi_pos.le
    gcongr
  have hC0_nn : 0 ≤ C0 := by
    dsimp [C0]
    have h1 : (1 : ℝ) ≤ 2 * √(1 + aOfBt B0) := by
      have : 1 ≤ √(1 + aOfBt B0) := Real.one_le_sqrt.mpr (by unfold aOfBt; nlinarith [sq_nonneg (Real.sinh (π * B0))])
      linarith
    exact div_nonneg (Real.log_nonneg h1) Real.pi_pos.le
  have hE_int : IntegrableOn (fun s : ℝ => E (edgeU A s) * foldedEdgeKernel ζ s) (Ioo 0 1) :=
    integrableOn_of_linear_growth_edge hbt0 hKE hζ hZ hE_meas hE_bd
  let g1 : ℝ → ℝ := fun s => (Real.log Be + p * C0) * foldedEdgeKernel ζ s
  let g2 : ℝ → ℝ := fun s => (p / (2 * π)) * ((-Real.log (1 - s)) * foldedEdgeKernel ζ s)
  let g3 : ℝ → ℝ := fun s => a * (E (edgeU A s) * foldedEdgeKernel ζ s)
  have hg1_int : IntegrableOn g1 (Ioo 0 1) := hpe_int.const_mul _
  have hg2_int : IntegrableOn g2 (Ioo 0 1) := hlog1_e_int.const_mul _
  have hg3_int : IntegrableOn g3 (Ioo 0 1) := hE_int.const_mul _
  have hpt : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s ≤ (g1 s + g2 s) + g3 s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_edge_ne] with s hs hne
    have hpe_nn : 0 ≤ foldedEdgeKernel ζ s := foldedEdgeKernel_nonneg hζ.le s
    have hu_pos : 0 < edgeU A s := edgeU_pos_of_nonneg hA hs.1 hs.2
    have h1 := hedge_le (edgeU A s) hu_pos
    have hlog := Real.log_le_log (norm_pos_iff.mpr hne) h1
    rw [Real.log_mul (mul_pos hBe_pos (Real.rpow_pos_of_pos (by linarith) p)).ne' (Real.exp_pos _).ne',
      Real.log_mul hBe_pos.ne' (Real.rpow_pos_of_pos (by linarith) p).ne',
      Real.log_rpow (by linarith), Real.log_exp] at hlog
    have hlu : Real.log (1 + edgeU A s) ≤ edgeU A s := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + edgeU A s)
      linarith
    have hu_le : edgeU A s ≤ C0 + (-Real.log (1 - s)) / (2 * π) :=
      (edgeU_le_log_of_nonneg hA hs.1 hs.2).trans (by linarith [hC0_ge])
    have hlog_bd : Real.log ‖h_edge (edgeU A s)‖ ≤
        Real.log Be + p * C0 + (p / (2 * π)) * (-Real.log (1 - s)) + a * E (edgeU A s) := by
      have hpu : p * Real.log (1 + edgeU A s) ≤ p * (C0 + (-Real.log (1 - s)) / (2 * π)) :=
        mul_le_mul_of_nonneg_left (hlu.trans hu_le) hp
      have hring : p * (C0 + (-Real.log (1 - s)) / (2 * π)) =
          p * C0 + (p / (2 * π)) * (-Real.log (1 - s)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlog_bd hpe_nn
    dsimp [g1, g2, g3]
    linarith
  have hle1 : ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s ≤
      ∫ s in Ioo (0 : ℝ) 1, (g1 + g2 + g3) s :=
    integral_mono_ae hInt_edge ((hg1_int.add hg2_int).add hg3_int) hpt
  have hgE_eq : ∫ s in Ioo (0 : ℝ) 1, (g1 + g2 + g3) s =
      (Real.log Be + p * C0) * (1 - m) +
      (p / (2 * π)) * (∫ s in Ioo (0 : ℝ) 1, (-Real.log (1 - s)) * foldedEdgeKernel ζ s) +
      a * ∫ s in Ioo (0 : ℝ) 1, E (edgeU A s) * foldedEdgeKernel ζ s := by
    have hadd1 : ∫ s in Ioo (0 : ℝ) 1, (g1 + g2 + g3) s =
        (∫ s in Ioo (0 : ℝ) 1, (g1 + g2) s) + ∫ s in Ioo (0 : ℝ) 1, g3 s :=
      integral_add (hg1_int.add hg2_int) hg3_int
    have hadd2 : ∫ s in Ioo (0 : ℝ) 1, (g1 + g2) s =
        (∫ s in Ioo (0 : ℝ) 1, g1 s) + ∫ s in Ioo (0 : ℝ) 1, g2 s :=
      integral_add hg1_int hg2_int
    rw [hadd1, hadd2]
    dsimp [g1, g2, g3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hedge_mass]
  have hlogKe_eq : Real.log Ke = Real.log (3 * (Z + 1) ^ 2) + Real.log Ks := by
    dsimp [Ke]; exact Real.log_mul (by positivity) hKs_pos.ne'
  have hterm_e : (p / (2 * π)) * (∫ s in Ioo (0 : ℝ) 1, (-Real.log (1 - s)) * foldedEdgeKernel ζ s) ≤
      p * (1 + Real.log (3 * (Z + 1) ^ 2) + Real.log Ks) := by
    have h1 : (p / (2 * π)) * (∫ s in Ioo (0 : ℝ) 1, (-Real.log (1 - s)) * foldedEdgeKernel ζ s) ≤
        (p / (2 * π)) * (1 + 2 * Real.log Ke) :=
      mul_le_mul_of_nonneg_left hlog1_e_le (by positivity)
    rw [hlogKe_eq] at h1
    have hlogZ_nn : 0 ≤ Real.log (3 * (Z + 1) ^ 2) := Real.log_nonneg (by nlinarith)
    have hlogKs_nn : 0 ≤ Real.log Ks := Real.log_nonneg hKs1
    have hdiv1 : (1 : ℝ) / (2 * π) ≤ 1 := div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
    have hdiv2 : (2 : ℝ) / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    have hstep : (1 + 2 * (Real.log (3 * (Z + 1) ^ 2) + Real.log Ks)) / (2 * π) ≤
        1 + Real.log (3 * (Z + 1) ^ 2) + Real.log Ks := by
      have heq2 : (1 + 2 * (Real.log (3 * (Z + 1) ^ 2) + Real.log Ks)) / (2 * π) =
          1 / (2 * π) + (2 / (2 * π)) * (Real.log (3 * (Z + 1) ^ 2) + Real.log Ks) := by ring
      rw [heq2]; nlinarith
    calc (p / (2 * π)) * (∫ s in Ioo (0 : ℝ) 1, (-Real.log (1 - s)) * foldedEdgeKernel ζ s)
        ≤ (p / (2 * π)) * (1 + 2 * (Real.log (3 * (Z + 1) ^ 2) + Real.log Ks)) := h1
      _ = p * ((1 + 2 * (Real.log (3 * (Z + 1) ^ 2) + Real.log Ks)) / (2 * π)) := by ring
      _ ≤ p * (1 + Real.log (3 * (Z + 1) ^ 2) + Real.log Ks) := mul_le_mul_of_nonneg_left hstep hp
  have hpC0 : p * C0 * (1 - m) ≤ p * C0 := by nlinarith [mul_nonneg hp hC0_nn]
  linarith [hle1, hgE_eq, hterm_e, hpC0]

/-- Helper: slit integral upper bound in `weighted_folded_poissonJensen` via direct `v`-density
bound (no `L^{3/2}` Hölder). -/
private lemma weighted_slit_integral_le {B0 q bt a Δ Bs KS : ℝ}
    (hbt0 : 0 ≤ bt) (hbtB0 : bt ≤ B0) (hq : 0 ≤ q) (hΔ : 0 ≤ Δ) (hBs_pos : 0 < Bs) (hKS : 0 ≤ KS)
    {ζ : ℂ} (hζ : 0 < ζ.re)
    {S : ℝ → ℝ} (hS_meas : Measurable S) (hS_bd : ∀ x : ℝ, bt < x → |S x| ≤ KS * (1 + |x|))
    {h_slit : ℝ → ℂ}
    (hInt_slit : IntegrableOn (fun v : ℝ => Real.log ‖h_slit (slitX (aOfBt bt) v)‖ * foldedSlitKernel ζ v) (Ioo 0 1))
    (hae_slit_ne : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit (slitX (aOfBt bt) v) ≠ 0)
    (hf_int : IntegrableOn (fun x : ℝ => ‖h_slit x‖ * slitWeight q x *
      Real.exp (a * (12 * spinL Δ x - S x))) (Ioi bt))
    (hf_le : ∫ x in Ioi bt, ‖h_slit x‖ * slitWeight q x *
      Real.exp (a * (12 * spinL Δ x - S x)) ≤ Bs) :
    let A := aOfBt bt
    let m := slitHarmonicMass ζ
    let C0 := Real.log (2 * √(1 + aOfBt B0)) / π
    ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v ≤
      m * Real.log Bs + 1 + Real.log π + 1 + (1 + q) * (C0 + 1) + 2 * Real.log (2 * π) + 2 +
      (8 + q) * Real.log (1 + ζ.re⁻¹) +
      a * ∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX A v) + S (slitX A v)) * foldedSlitKernel ζ v := by
  intro A m C0
  have hA : 0 ≤ A := by dsimp [A]; unfold aOfBt; positivity
  have hAB0 : A ≤ aOfBt B0 := by
    dsimp [A]; unfold aOfBt
    have hsh : Real.sinh (π * bt) ≤ Real.sinh (π * B0) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hbtB0 Real.pi_pos.le)
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hsh 2
  obtain ⟨hps_int, _, hmass_eq⟩ := slitHarmonicMass_add_edge hζ
  have hm_pos : 0 < m := slitHarmonicMass_pos hζ
  have hm_lt1 : m < 1 := slitHarmonicMass_lt_one hζ
  set Ks : ℝ := 1 + ζ.re⁻¹
  have hKs1 : 1 ≤ Ks := by dsimp [Ks]; linarith [inv_pos.mpr hζ]
  have hKs_pos : 0 < Ks := lt_of_lt_of_le zero_lt_one hKs1
  have hps_le : ∀ v ∈ Ioo (0 : ℝ) 1, foldedSlitKernel ζ v ≤ Ks := fun v _ => by
    have h1 := foldedSlitKernel_le hζ v
    have h2 : 2 / (π * ζ.re) ≤ ζ.re⁻¹ := by
      have hpi : 2 < π := by linarith [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, mul_div_cancel_right₀ _ hζ.ne']
      linarith
    dsimp [Ks]; linarith
  obtain ⟨hlog0_s_int, hlog0_s_le⟩ := integral_neg_log_mul_density_le hKs1 hps_int
    (fun v _ => foldedSlitKernel_nonneg hζ.le v) hps_le hm_lt1.le
  obtain ⟨hlog1_s_int, hlog1_s_le⟩ := integral_neg_log_one_sub_mul_density_le hKs1 hps_int
    (fun v _ => foldedSlitKernel_nonneg hζ.le v) hps_le hm_lt1.le
  have hC0_ge : Real.log (2 * √(1 + A)) / π ≤ C0 := by
    dsimp [C0]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) Real.pi_pos.le
    gcongr
  have hC0_nn : 0 ≤ C0 := by
    dsimp [C0]
    have h1 : (1 : ℝ) ≤ 2 * √(1 + aOfBt B0) := by
      have : 1 ≤ √(1 + aOfBt B0) := Real.one_le_sqrt.mpr (by unfold aOfBt; nlinarith [sq_nonneg (Real.sinh (π * B0))])
      linarith
    exact div_nonneg (Real.log_nonneg h1) Real.pi_pos.le
  let f : ℝ → ℝ := fun x => ‖h_slit x‖ * slitWeight q x * Real.exp (a * (12 * spinL Δ x - S x))
  obtain ⟨hfx_int, hfx_eq⟩ := slitX_change_of_vars hbt0 hf_int
  have hS_int : IntegrableOn (fun v : ℝ => S (slitX A v) * foldedSlitKernel ζ v) (Ioo 0 1) :=
    integrableOn_of_linear_growth_slit hbt0 hKS hζ hS_meas hS_bd
  have hL_int : IntegrableOn (fun v : ℝ => spinL Δ (slitX A v) * foldedSlitKernel ζ v) (Ioo 0 1) := by
    refine integrableOn_of_linear_growth_slit hbt0 (KS := π * (1 + √Δ)) (by positivity) hζ ?_ ?_
    · unfold spinL; fun_prop
    · intro x _
      unfold spinL
      rw [abs_of_nonneg (by positivity)]
      have hsq : √(x ^ 2 + Δ) ≤ |x| + √Δ := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, sq_abs, Real.sq_sqrt hΔ]
        nlinarith [mul_nonneg (abs_nonneg x) (Real.sqrt_nonneg Δ)]
      have hlin : √(x ^ 2 + Δ) + |x| ≤ 3 * (1 + √Δ) * (1 + |x|) := by
        nlinarith [hsq, abs_nonneg x, Real.sqrt_nonneg Δ]
      nlinarith [Real.pi_pos, hlin]
  have hV_slit_int : IntegrableOn
      (fun v : ℝ => (-12 * spinL Δ (slitX A v) + S (slitX A v)) * foldedSlitKernel ζ v) (Ioo 0 1) := by
    have heq : (fun v : ℝ => (-12 * spinL Δ (slitX A v) + S (slitX A v)) * foldedSlitKernel ζ v) =
        fun v => (-12) * (spinL Δ (slitX A v) * foldedSlitKernel ζ v) +
          S (slitX A v) * foldedSlitKernel ζ v := by ext v; ring
    rw [heq]
    exact (hL_int.const_mul (-12)).add hS_int
  set α : ℝ := Bs * Ks / m
  have hα_pos : 0 < α := div_pos (mul_pos hBs_pos hKs_pos) hm_pos
  set cK : ℝ := Real.log α - 1 + Real.log π + (1 + q) * C0 + 2 * Real.log (2 * π)
  let t1 : ℝ → ℝ := fun v => cK * foldedSlitKernel ζ v
  let t2 : ℝ → ℝ := fun v => (Ks / α) * (f (slitX A v) * slitXDeriv A v)
  let t3 : ℝ → ℝ := fun v => 3 * ((-Real.log v) * foldedSlitKernel ζ v)
  let t4 : ℝ → ℝ := fun v => ((1 + q) / (2 * π)) * ((-Real.log (1 - v)) * foldedSlitKernel ζ v)
  let t5 : ℝ → ℝ := fun v => a * ((-12 * spinL Δ (slitX A v) + S (slitX A v)) * foldedSlitKernel ζ v)
  have ht1 : IntegrableOn t1 (Ioo 0 1) := hps_int.const_mul _
  have ht2 : IntegrableOn t2 (Ioo 0 1) := hfx_int.const_mul _
  have ht3 : IntegrableOn t3 (Ioo 0 1) := hlog0_s_int.const_mul _
  have ht4 : IntegrableOn t4 (Ioo 0 1) := hlog1_s_int.const_mul _
  have ht5 : IntegrableOn t5 (Ioo 0 1) := hV_slit_int.const_mul _
  have hpt : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v ≤
        (((t1 v + t2 v) + t3 v) + t4 v) + t5 v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_slit_ne] with v hv hne
    have hx_pos : 0 < slitX A v := lt_of_lt_of_le (div_pos hv.1 (by positivity))
      (slitX_ge_div_two_pi hA hv.1.le hv.2)
    have hw_pos : 0 < slitWeight q (slitX A v) := slitWeight_pos hx_pos
    have hxd_pos : 0 < slitXDeriv A v := slitXDeriv_pos_of_nonneg hA hv.1 hv.2
    have hf_pos : 0 < f (slitX A v) :=
      mul_pos (mul_pos (norm_pos_iff.mpr hne) hw_pos) (Real.exp_pos _)
    have hps_nn : 0 ≤ foldedSlitKernel ζ v := foldedSlitKernel_nonneg hζ.le v
    have hdecomp : Real.log ‖h_slit (slitX A v)‖ =
        Real.log (f (slitX A v) * slitXDeriv A v) - Real.log (slitXDeriv A v) -
        Real.log (slitWeight q (slitX A v)) + a * (-12 * spinL Δ (slitX A v) + S (slitX A v)) := by
      dsimp [f]
      rw [Real.log_mul hf_pos.ne' hxd_pos.ne',
        Real.log_mul (mul_pos (norm_pos_iff.mpr hne) hw_pos).ne' (Real.exp_pos _).ne',
        Real.log_mul (norm_pos_iff.mpr hne).ne' hw_pos.ne', Real.log_exp]
      ring
    have hp1 : Real.log (f (slitX A v) * slitXDeriv A v) * foldedSlitKernel ζ v ≤
        (Real.log α - 1) * foldedSlitKernel ζ v + (Ks / α) * (f (slitX A v) * slitXDeriv A v) := by
      have h1 : Real.log (f (slitX A v) * slitXDeriv A v) ≤
          Real.log α + f (slitX A v) * slitXDeriv A v / α - 1 := by
        have hdiv := Real.log_le_sub_one_of_pos (div_pos (mul_pos hf_pos hxd_pos) hα_pos)
        rw [Real.log_div (mul_pos hf_pos hxd_pos).ne' hα_pos.ne'] at hdiv
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hps_nn
      have h3 : (f (slitX A v) * slitXDeriv A v / α) * foldedSlitKernel ζ v ≤
          (Ks / α) * (f (slitX A v) * slitXDeriv A v) := by
        have := mul_le_mul_of_nonneg_left (hps_le v hv)
          (div_nonneg (mul_pos hf_pos hxd_pos).le hα_pos.le)
        linarith [show f (slitX A v) * slitXDeriv A v / α * Ks =
          Ks / α * (f (slitX A v) * slitXDeriv A v) by ring]
      linarith
    have hp2 : -Real.log (slitXDeriv A v) ≤ Real.log π + (-Real.log v) := by
      have h1 := Real.log_le_log (div_pos hv.1 Real.pi_pos) (slitXDeriv_ge_of_nonneg hA hv.1 hv.2)
      rw [Real.log_div hv.1.ne' Real.pi_pos.ne'] at h1
      linarith
    have hp3 : -Real.log (slitWeight q (slitX A v)) ≤
        (1 + q) * C0 + ((1 + q) / (2 * π)) * (-Real.log (1 - v)) +
        2 * Real.log (2 * π) + 2 * (-Real.log v) := by
      unfold slitWeight
      have hmin_pos : 0 < min 1 (slitX A v ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hx_pos)
      rw [Real.log_div hmin_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_rpow (by linarith)]
      have h1 : Real.log (1 + slitX A v) ≤ C0 + (-Real.log (1 - v)) / (2 * π) := by
        have hlu : Real.log (1 + slitX A v) ≤ slitX A v := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + slitX A v)
          linarith
        exact hlu.trans ((slitX_le_log_of_nonneg hA hv.1.le hv.2).trans (by linarith [hC0_ge]))
      have h2 : -Real.log (min 1 (slitX A v ^ 2)) ≤ 2 * Real.log (2 * π) + 2 * (-Real.log v) := by
        rcases le_total 1 (slitX A v ^ 2) with hge | hle
        · rw [min_eq_left hge, Real.log_one, neg_zero]
          have hlog2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
          have hlogv : 0 ≤ -Real.log v := by linarith [Real.log_neg hv.1 hv.2]
          nlinarith
        · rw [min_eq_right hle, Real.log_pow]
          have hge_v := Real.log_le_log (div_pos hv.1 (by positivity))
            (slitX_ge_div_two_pi hA hv.1.le hv.2)
          rw [Real.log_div hv.1.ne' (by positivity)] at hge_v
          push_cast; linarith
      have h1q : 0 ≤ 1 + q := by linarith
      have h3 : (1 + q) * Real.log (1 + slitX A v) ≤
          (1 + q) * C0 + ((1 + q) / (2 * π)) * (-Real.log (1 - v)) := by
        have := mul_le_mul_of_nonneg_left h1 h1q
        linarith [show (1 + q) * (C0 + (-Real.log (1 - v)) / (2 * π)) =
          (1 + q) * C0 + ((1 + q) / (2 * π)) * (-Real.log (1 - v)) by ring]
      linarith
    rw [hdecomp]
    have hm23 := mul_le_mul_of_nonneg_right (add_le_add hp2 hp3) hps_nn
    dsimp [t1, t2, t3, t4, t5, cK]
    linarith
  have hle1 : ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v ≤
      ∫ v in Ioo (0 : ℝ) 1, (t1 + t2 + t3 + t4 + t5) v :=
    integral_mono_ae hInt_slit ((((ht1.add ht2).add ht3).add ht4).add ht5) hpt
  have hgS_eq : ∫ v in Ioo (0 : ℝ) 1, (t1 + t2 + t3 + t4 + t5) v =
      cK * m + (Ks / α) * (∫ v in Ioo (0 : ℝ) 1, f (slitX A v) * slitXDeriv A v) +
      3 * (∫ v in Ioo (0 : ℝ) 1, (-Real.log v) * foldedSlitKernel ζ v) +
      ((1 + q) / (2 * π)) * (∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v) +
      a * ∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX A v) + S (slitX A v)) * foldedSlitKernel ζ v := by
    have ha4 : ∫ v in Ioo (0 : ℝ) 1, (t1 + t2 + t3 + t4 + t5) v =
        (∫ v in Ioo (0 : ℝ) 1, (t1 + t2 + t3 + t4) v) + ∫ v in Ioo (0 : ℝ) 1, t5 v :=
      integral_add (((ht1.add ht2).add ht3).add ht4) ht5
    have ha3 : ∫ v in Ioo (0 : ℝ) 1, (t1 + t2 + t3 + t4) v =
        (∫ v in Ioo (0 : ℝ) 1, (t1 + t2 + t3) v) + ∫ v in Ioo (0 : ℝ) 1, t4 v :=
      integral_add ((ht1.add ht2).add ht3) ht4
    have ha2 : ∫ v in Ioo (0 : ℝ) 1, (t1 + t2 + t3) v =
        (∫ v in Ioo (0 : ℝ) 1, (t1 + t2) v) + ∫ v in Ioo (0 : ℝ) 1, t3 v :=
      integral_add (ht1.add ht2) ht3
    have ha1 : ∫ v in Ioo (0 : ℝ) 1, (t1 + t2) v =
        (∫ v in Ioo (0 : ℝ) 1, t1 v) + ∫ v in Ioo (0 : ℝ) 1, t2 v :=
      integral_add ht1 ht2
    rw [ha4, ha3, ha2, ha1]
    dsimp [t1, t2, t3, t4, t5]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    rfl
  have hlogα : Real.log α = Real.log Bs + Real.log Ks - Real.log m := by
    dsimp [α]
    rw [Real.log_div (mul_pos hBs_pos hKs_pos).ne' hm_pos.ne', Real.log_mul hBs_pos.ne' hKs_pos.ne']
  have hmlogm : -m * Real.log m ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hm_pos)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    rw [mul_sub, mul_inv_cancel₀ hm_pos.ne', mul_one] at h2
    linarith
  have hBterm : (Ks / α) * (∫ v in Ioo (0 : ℝ) 1, f (slitX A v) * slitXDeriv A v) ≤ m := by
    rw [hfx_eq]
    have h1 : (Ks / α) * (∫ x in Ioi bt, f x) ≤ (Ks / α) * Bs :=
      mul_le_mul_of_nonneg_left hf_le (by positivity)
    have h2 : (Ks / α) * Bs = m := by dsimp [α]; field_simp [hBs_pos.ne', hKs_pos.ne', hm_pos.ne']
    linarith
  have hlogKs_nn : 0 ≤ Real.log Ks := Real.log_nonneg hKs1
  have hlogpi_nn : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlog2pi_nn : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h1q_nn : 0 ≤ 1 + q := by linarith
  have hterm_s1 : ((1 + q) / (2 * π)) *
      (∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v) ≤
      (1 + q) * (1 + Real.log Ks) := by
    have h1 : ((1 + q) / (2 * π)) *
        (∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v) ≤
        ((1 + q) / (2 * π)) * (1 + 2 * Real.log Ks) :=
      mul_le_mul_of_nonneg_left hlog1_s_le (by positivity)
    have hdiv1 : (1 : ℝ) / (2 * π) ≤ 1 := div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
    have hdiv2 : (2 : ℝ) / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    have hstep : (1 + 2 * Real.log Ks) / (2 * π) ≤ 1 + Real.log Ks := by
      have heq2 : (1 + 2 * Real.log Ks) / (2 * π) = 1 / (2 * π) + (2 / (2 * π)) * Real.log Ks := by ring
      rw [heq2]; nlinarith
    calc ((1 + q) / (2 * π)) * (∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v)
        ≤ ((1 + q) / (2 * π)) * (1 + 2 * Real.log Ks) := h1
      _ = (1 + q) * ((1 + 2 * Real.log Ks) / (2 * π)) := by ring
      _ ≤ (1 + q) * (1 + Real.log Ks) := mul_le_mul_of_nonneg_left hstep h1q_nn
  have hcK_bd : cK * m + (Ks / α) * (∫ v in Ioo (0 : ℝ) 1, f (slitX A v) * slitXDeriv A v) ≤
      m * Real.log Bs + 1 + Real.log Ks + Real.log π + (1 + q) * C0 + 2 * Real.log (2 * π) := by
    have h1 : m * Real.log Ks ≤ Real.log Ks := by nlinarith only [hm_lt1, hlogKs_nn]
    have h2 : Real.log π * m ≤ Real.log π := by nlinarith only [hm_lt1, hlogpi_nn]
    have h3 : (1 + q) * C0 * m ≤ (1 + q) * C0 := by nlinarith only [hm_lt1, mul_nonneg h1q_nn hC0_nn]
    have h4 : 2 * Real.log (2 * π) * m ≤ 2 * Real.log (2 * π) := by nlinarith only [hm_lt1, hlog2pi_nn]
    have hcK_exp : cK * m = (Real.log Bs + Real.log Ks - Real.log m - 1) * m +
        Real.log π * m + (1 + q) * C0 * m + 2 * Real.log (2 * π) * m := by
      dsimp [cK]; rw [hlogα]; ring
    linarith only [hcK_exp, hmlogm, hBterm, h1, h2, h3, h4]
  linarith only [hle1, hgS_eq, hcK_bd, hlog0_s_le, hterm_s1]

/-- **Real-analytic weighted slit Poisson--Jensen assembly** (shared by `b_t > 0` and `b_t = 0`):
combines the folded Poisson--Jensen inequality with the slit `L¹` bound `B_s` and edge bound `B_e`
via the direct `v`-density split `log f(x(v)) = log(f(x(v)) x'(v)) - log x'(v)`, avoiding `L^{3/2}`
Hölder and yielding explicit `(cF29a B0 Z p q, 8 + p + q)` uniform for all `0 ≤ b_t ≤ B₀`. -/
theorem weighted_folded_poissonJensen {B0 Z p q bt a Δ Bs Be KS KE val : ℝ}
    (hbt0 : 0 ≤ bt) (hbtB0 : bt ≤ B0) (hp : 0 ≤ p) (hq : 0 ≤ q) (hΔ : 0 ≤ Δ)
    (hBs : 0 ≤ Bs) (hBe : 0 ≤ Be) (hKS : 0 ≤ KS) (hKE : 0 ≤ KE) (hval : 0 < val)
    {ζ : ℂ} (hζ : 0 < ζ.re) (hZ : ‖ζ‖ ≤ Z)
    {S E : ℝ → ℝ} (hS_meas : Measurable S) (hE_meas : Measurable E)
    (hS_bd : ∀ x : ℝ, bt < x → |S x| ≤ KS * (1 + |x|))
    (hE_bd : ∀ u : ℝ, 0 < u → |E u| ≤ KE * (1 + |u|))
    {h_slit h_edge : ℝ → ℂ}
    (hInt_slit : IntegrableOn (fun v : ℝ => Real.log ‖h_slit (slitX (aOfBt bt) v)‖ * foldedSlitKernel ζ v) (Ioo 0 1))
    (hInt_edge : IntegrableOn (fun s : ℝ => Real.log ‖h_edge (edgeU (aOfBt bt) s)‖ * foldedEdgeKernel ζ s) (Ioo 0 1))
    (hae_slit_ne : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit (slitX (aOfBt bt) v) ≠ 0)
    (hae_edge_ne : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge (edgeU (aOfBt bt) s) ≠ 0)
    (hPJ : Real.log val ≤
      (∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX (aOfBt bt) v)‖ * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU (aOfBt bt) s)‖ * foldedEdgeKernel ζ s))
    (hf_int : IntegrableOn (fun x : ℝ => ‖h_slit x‖ * slitWeight q x *
      Real.exp (a * (12 * spinL Δ x - S x))) (Ioi bt))
    (hf_le : ∫ x in Ioi bt, ‖h_slit x‖ * slitWeight q x *
      Real.exp (a * (12 * spinL Δ x - S x)) ≤ Bs)
    (hedge_le : ∀ u : ℝ, 0 < u → ‖h_edge u‖ ≤ Be * (1 + u) ^ p * Real.exp (a * E u)) :
    val ≤ cF29a B0 Z p q * (1 + ζ.re⁻¹) ^ (8 + p + q) *
      Bs ^ (slitHarmonicMass ζ) * Be ^ (1 - slitHarmonicMass ζ) *
      Real.exp (a * slitHarmonicExt (aOfBt bt) Δ S E ζ) := by
  set A := aOfBt bt with hA_def
  have hA : 0 ≤ A := by unfold aOfBt at hA_def; rw [hA_def]; positivity
  set m := slitHarmonicMass ζ with hm_def
  let f : ℝ → ℝ := fun x => ‖h_slit x‖ * slitWeight q x * Real.exp (a * (12 * spinL Δ x - S x))
  obtain ⟨hfx_int, hfx_eq⟩ := slitX_change_of_vars hbt0 hf_int
  have hBs_pos : 0 < Bs := by
    rcases hBs.eq_or_lt with rfl | hpos
    · exfalso
      have hfx_nn : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ f (slitX A v) * slitXDeriv A v := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have hx_pos : 0 < slitX A v := lt_of_lt_of_le (div_pos hv.1 (by positivity))
          (slitX_ge_div_two_pi hA hv.1.le hv.2)
        exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (slitWeight_pos hx_pos).le)
          (Real.exp_pos _).le) (slitXDeriv_pos_of_nonneg hA hv.1 hv.2).le
      have hzero : ∫ v in Ioo (0 : ℝ) 1, f (slitX A v) * slitXDeriv A v = 0 :=
        le_antisymm (hfx_eq.trans_le hf_le) (integral_nonneg_of_ae hfx_nn)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hfx_nn hfx_int).mp hzero
      have hcontra : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), False := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae0, hae_slit_ne] with v hv h0 hne
        have hx_pos : 0 < slitX A v := lt_of_lt_of_le (div_pos hv.1 (by positivity))
          (slitX_ge_div_two_pi hA hv.1.le hv.2)
        have hpos_prod : 0 < f (slitX A v) * slitXDeriv A v :=
          mul_pos (mul_pos (mul_pos (norm_pos_iff.mpr hne) (slitWeight_pos hx_pos))
            (Real.exp_pos _)) (slitXDeriv_pos_of_nonneg hA hv.1 hv.2)
        simp only [Pi.zero_apply] at h0
        linarith
      have hm0 : (volume.restrict (Ioo (0 : ℝ) 1)) Set.univ = 0 := by
        have h := ae_iff.mp hcontra
        simp only [not_false_eq_true, Set.ofPred_true] at h
        exact h
      rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm0
      norm_num at hm0
    · exact hpos
  have hBe_pos : 0 < Be := by
    rcases hBe.eq_or_lt with rfl | hpos
    · exfalso
      have hcontra : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), False := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_edge_ne] with s hs hne
        have h1 := hedge_le (edgeU A s) (edgeU_pos_of_nonneg hA hs.1 hs.2)
        simp only [zero_mul] at h1
        exact hne (norm_le_zero_iff.mp h1)
      have hm0 : (volume.restrict (Ioo (0 : ℝ) 1)) Set.univ = 0 := by
        have h := ae_iff.mp hcontra
        simp only [not_false_eq_true, Set.ofPred_true] at h
        exact h
      rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm0
      norm_num at hm0
    · exact hpos
  have hedge_bound := weighted_edge_integral_le hbt0 hbtB0 hp hBe_pos hKE hζ hZ hE_meas hE_bd
    hInt_edge hae_edge_ne hedge_le
  have hslit_bound := weighted_slit_integral_le hbt0 hbtB0 hq hΔ hBs_pos hKS hζ hS_meas hS_bd
    hInt_slit hae_slit_ne hf_int hf_le
  set Ks : ℝ := 1 + ζ.re⁻¹
  have hKs_pos : 0 < Ks := by dsimp [Ks]; positivity
  have hC_pos : 0 < cF29a B0 Z p q := cF29a_pos B0 Z p q
  have hKs_rpow : 0 < Ks ^ (8 + p + q) := Real.rpow_pos_of_pos hKs_pos _
  have hBs_rpow : 0 < Bs ^ m := Real.rpow_pos_of_pos hBs_pos _
  have hBe_rpow : 0 < Be ^ (1 - m) := Real.rpow_pos_of_pos hBe_pos _
  have hlog_tot : Real.log val ≤
      Real.log (cF29a B0 Z p q * Ks ^ (8 + p + q) * Bs ^ m * Be ^ (1 - m) *
        Real.exp (a * slitHarmonicExt A Δ S E ζ)) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) hBe_rpow.ne',
      Real.log_mul (by positivity) hBs_rpow.ne',
      Real.log_mul hC_pos.ne' hKs_rpow.ne',
      Real.log_rpow hKs_pos, Real.log_rpow hBs_pos, Real.log_rpow hBe_pos, Real.log_exp]
    unfold cF29a slitHarmonicExt
    rw [Real.log_exp]
    dsimp only at hedge_bound hslit_bound
    linarith only [hPJ, hslit_bound, hedge_bound]
  exact (Real.log_le_log_iff hval (by positivity)).mp hlog_tot

/-- **`isl:eq-F29a` (`isl:F4`, `0 < b_t ≤ B₀`)**: Weighted slit Poisson--Jensen estimate.
For any `B₀ ≥ 0`, `Z > 0`, `p, q ≥ 0`, there exist constants `C > 0` and `P ≥ 0` depending only on
`(B₀, Z, p, q)` (explicitly `C = cF29a B0 Z p q` and `P = 8 + p + q`, uniform as `b_t ↓ 0`) such
that for every `0 < b_t ≤ B₀`, every even real-symmetric holomorphic `h` on `slitStrip b_t` with
linear exponential growth on vertical end-caps and boundary limits `h_slit`, `h_edge` from
`quarterStrip`, measurable `S, E` with at most linear growth, weighted slit `L¹` bound `B_s`, and
edge bound `B_e`, every `b ∈ slitStrip b_t` with `‖ζ_{b_t}(b)‖ ≤ Z` satisfies
`‖h b‖ ≤ C (1 + X⁻¹)^P B_s^m B_e^{1 - m} exp(a V(b))`. -/
theorem spinZ_eqF29a (B0 Z p q : ℝ) (_hB0 : 0 ≤ B0) (_hZ : 0 < Z) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ {bt : ℝ}, 0 < bt → bt ≤ B0 →
    ∀ {a Δ Bs Be K KS KE : ℝ}, 0 ≤ Δ → 0 ≤ Bs → 0 ≤ Be → 0 ≤ K → 0 ≤ KS → 0 ≤ KE →
    ∀ {S E : ℝ → ℝ}, Measurable S → Measurable E →
      (∀ x : ℝ, bt < x → |S x| ≤ KS * (1 + |x|)) →
      (∀ u : ℝ, 0 < u → |E u| ≤ KE * (1 + |u|)) →
    ∀ {h : ℂ → ℂ} {h_slit h_edge : ℝ → ℂ},
      DifferentiableOn ℂ h (slitStrip bt) →
      (∀ b ∈ slitStrip bt, h (-b) = h b) →
      (∀ b ∈ slitStrip bt, h (starRingEnd ℂ b) = starRingEnd ℂ (h b)) →
      (∀ b ∈ slitStrip bt, ‖h b‖ ≤ Real.exp (K * (1 + |b.re|))) →
      (∀ x : ℝ, bt < x → Tendsto h (𝓝[quarterStrip] (x : ℂ)) (𝓝 (h_slit x))) →
      (∀ u : ℝ, 0 < u → Tendsto h (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (h_edge u))) →
      IntegrableOn (fun x : ℝ => ‖h_slit x‖ * slitWeight q x *
        Real.exp (a * (12 * spinL Δ x - S x))) (Ioi bt) →
      (∫ x in Ioi bt, ‖h_slit x‖ * slitWeight q x *
        Real.exp (a * (12 * spinL Δ x - S x))) ≤ Bs →
      (∀ u : ℝ, 0 < u → ‖h_edge u‖ ≤ Be * (1 + u) ^ p * Real.exp (a * E u)) →
    ∀ {b : ℂ}, b ∈ slitStrip bt → ‖zetaB (aOfBt bt) b‖ ≤ Z →
      let ζ := zetaB (aOfBt bt) b
      let m := slitHarmonicMass ζ
      ‖h b‖ ≤ C * (1 + ζ.re⁻¹) ^ P * Bs ^ m * Be ^ (1 - m) *
        Real.exp (a * slitHarmonicExt (aOfBt bt) Δ S E ζ) := by
  refine ⟨cF29a B0 Z p q, 8 + p + q, cF29a_pos B0 Z p q, by linarith, ?_⟩
  intro bt hbt hbtB0 a Δ Bs Be K KS KE hΔ hBs hBe hK hKS hKE S E hS_meas hE_meas hS_bd hE_bd
    h h_slit h_edge hh_diff hh_even hh_symm hh_growth hh_slit hh_edge hf_int hf_le hedge_le
    b hb hZ_b ζ m
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb
  by_cases hhb : h b = 0
  · rw [hhb, norm_zero]
    have hC := (cF29a_pos B0 Z p q).le
    have hX : 0 ≤ (1 + ζ.re⁻¹) ^ (8 + p + q) := by positivity
    have hB1 : 0 ≤ Bs ^ m := Real.rpow_nonneg hBs _
    have hB2 : 0 ≤ Be ^ (1 - m) := Real.rpow_nonneg hBe _
    positivity
  · obtain ⟨hInt_slit, hInt_edge, hae_slit_ne, hae_edge_ne, hPJ⟩ :=
      slitStrip_damped_poissonJensen hbt hK hh_diff hh_even hh_symm hh_growth hh_slit hh_edge hb hhb
    exact weighted_folded_poissonJensen hbt.le hbtB0 hp hq hΔ hBs hBe hKS hKE
      (norm_pos_iff.mpr hhb) hζ_re hZ_b hS_meas hE_meas hS_bd hE_bd
      hInt_slit hInt_edge hae_slit_ne hae_edge_ne hPJ hf_int hf_le hedge_le

/-! ### Section 5: The `b_t = 0` upper half-strip map `-i tanh(π b)` and `isl:eq-F29a` at `b_t = 0` -/

/-- Upper half-strip `Ω₀⁺ = {0 < Im b < 1/2}` (`isl:F4`, `b_t = 0`). -/
def spinZUpperHalfStrip : Set ℂ := {b : ℂ | 0 < b.im ∧ b.im < 1 / 2}

/-- Right half-plane chart at `b_t = 0`: `ζ₀(b) = -i tanh(π b)` on `spinZUpperHalfStrip`. -/
noncomputable def zetaZero (b : ℂ) : ℂ :=
  -Complex.I * (Complex.sinh (π * b) / Complex.cosh (π * b))

/-- Inverse of `w = i ζ₀(b) = tanh(π b)` on the upper half-plane `{0 < Im w}`:
`ψ₀(w) = log((1 + w) / (1 - w)) / (2 π)`. -/
noncomputable def psiZero (w : ℂ) : ℂ :=
  Complex.log ((1 + w) / (1 - w)) / (2 * π)

lemma spinZUpperHalfStrip_subset_slitStrip_zero : spinZUpperHalfStrip ⊆ slitStrip 0 := by
  intro b hb
  refine ⟨by rw [abs_of_pos hb.1]; exact hb.2, ?_⟩
  intro h; linarith [h.1, hb.1]

lemma zetaZero_re_pos {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) : 0 < (zetaZero b).re := by
  have habs : |b.im| < 1 / 2 := by rw [abs_of_pos hb.1]; exact hb.2
  have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero habs
  have hns : 0 < Complex.normSq (Complex.cosh (π * b)) := Complex.normSq_pos.mpr hc_ne
  obtain ⟨hsr, hsi, hcr, hci⟩ := sinh_re_im b
  have him : (Complex.sinh (π * b) / Complex.cosh (π * b)).im =
      Real.sin (π * b.im) * Real.cos (π * b.im) / Complex.normSq (Complex.cosh (π * b)) := by
    rw [Complex.div_im, hsr, hsi, hcr, hci]
    have hch : Real.cosh (π * b.re) ^ 2 - Real.sinh (π * b.re) ^ 2 = 1 := by
      rw [Real.cosh_sq]; ring
    have hnum : Real.cosh (π * b.re) * Real.sin (π * b.im) * (Real.cosh (π * b.re) * Real.cos (π * b.im)) -
        Real.sinh (π * b.re) * Real.cos (π * b.im) * (Real.sinh (π * b.re) * Real.sin (π * b.im)) =
        (Real.cosh (π * b.re) ^ 2 - Real.sinh (π * b.re) ^ 2) *
          (Real.sin (π * b.im) * Real.cos (π * b.im)) := by ring
    rw [← sub_div, hnum, hch, one_mul]
  have hsin : 0 < Real.sin (π * b.im) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hb.1) (by nlinarith [Real.pi_pos, hb.2])
  have hcos : 0 < Real.cos (π * b.im) := cos_pi_pos_of_abs habs
  unfold zetaZero
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, neg_neg]
  rw [him]
  positivity

lemma zetaZero_sq_add_one {b : ℂ} (hb : |b.im| < 1 / 2) :
    zetaZero b ^ 2 + 1 = 1 / Complex.cosh (π * b) ^ 2 := by
  have hc : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero hb
  unfold zetaZero
  have hcs := cosh_sq_eq (π * b)
  rw [mul_pow, neg_sq, Complex.I_sq, div_pow]
  field_simp [hc]
  linear_combination hcs

lemma norm_outerB0_zetaZero_le {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) (hre : 1 ≤ |b.re|) :
    ‖outerB0 (zetaZero b)‖ ≤ 16 * Real.exp (-2 * π * |b.re|) := by
  have habs : |b.im| < 1 / 2 := by rw [abs_of_pos hb.1]; exact hb.2
  have hζ_re : 0 < (zetaZero b).re := zetaZero_re_pos hb
  have hden_ge : 1 ≤ ‖zetaZero b + 1‖ := by
    have h1 : 1 ≤ (zetaZero b + 1).re := by simp; linarith
    exact h1.trans (Complex.re_le_norm _)
  have hden2 : 1 ≤ ‖(zetaZero b + 1) ^ 2‖ := by rw [norm_pow]; nlinarith
  have hB0_le : ‖outerB0 (zetaZero b)‖ ≤ ‖zetaZero b ^ 2 + 1‖ := by
    unfold outerB0; rw [norm_div]; exact div_le_self (norm_nonneg _) hden2
  rw [zetaZero_sq_add_one habs, norm_div, norm_one, norm_pow] at hB0_le
  have hsinh_abs : |Real.sinh (π * b.re)| = Real.sinh (π * |b.re|) := by
    rcases le_total 0 b.re with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg,
        abs_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h))]
  have hcosh_ge : Real.sinh (π * |b.re|) ^ 2 ≤ ‖Complex.cosh (π * b)‖ ^ 2 := by
    have h1 := abs_sinh_le_norm_cosh b
    rw [hsinh_abs] at h1
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) h1 2
  have hexp_le : Real.exp (2 * π * |b.re|) / 16 ≤ ‖Complex.cosh (π * b)‖ ^ 2 :=
    (exp_div_sixteen_le_sinh_sq hre).trans hcosh_ge
  calc ‖outerB0 (zetaZero b)‖
      ≤ 1 / ‖Complex.cosh (π * b)‖ ^ 2 := hB0_le
    _ ≤ 1 / (Real.exp (2 * π * |b.re|) / 16) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hexp_le
    _ = 16 * Real.exp (-2 * π * |b.re|) := by
        rw [show -2 * π * |b.re| = -(2 * π * |b.re|) by ring, Real.exp_neg]
        field_simp

lemma one_sub_ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : 1 - w ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

lemma cayleyRatio_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < ((1 + w) / (1 - w)).im := by
  have hne : 1 - w ≠ 0 := one_sub_ne_zero_of_im_pos hw
  have hns : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  rw [Complex.div_im]
  simp only [Complex.add_im, Complex.one_im, zero_add, Complex.sub_re, Complex.one_re,
    Complex.add_re, Complex.sub_im, zero_sub]
  have hnum : w.im * (1 - w.re) - (1 + w.re) * -w.im = 2 * w.im := by ring
  rw [← sub_div, hnum]
  positivity

lemma psiZero_mem_spinZUpperHalfStrip {w : ℂ} (hw : 0 < w.im) : psiZero w ∈ spinZUpperHalfStrip := by
  set q := (1 + w) / (1 - w)
  have hq_im : 0 < q.im := cayleyRatio_im_pos hw
  have harg_pos : 0 < Complex.arg q := by
    rcases (Complex.arg_nonneg_iff.mpr hq_im.le).lt_or_eq with h | h
    · exact h
    · exfalso; have := (Complex.arg_eq_zero_iff.mp h.symm).2; linarith
  have harg_lt : Complex.arg q < π := by
    have hle := Complex.arg_le_pi q
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso; have := (Complex.arg_eq_pi_iff.mp h).2; linarith
  have h2pi : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
  unfold psiZero
  simp only [spinZUpperHalfStrip, Set.mem_ofPred_eq, h2pi, Complex.div_ofReal_im, Complex.log_im]
  refine ⟨div_pos harg_pos (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma psiZero_differentiableOn : DifferentiableOn ℂ psiZero {w : ℂ | 0 < w.im} := by
  intro w hw
  have hne : 1 - w ≠ 0 := one_sub_ne_zero_of_im_pos hw
  have hq_slit : (1 + w) / (1 - w) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (cayleyRatio_im_pos hw).ne')
  have hq_diff : DifferentiableAt ℂ (fun z : ℂ => (1 + z) / (1 - z)) w := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) + z) w := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - z) w := by fun_prop
    exact h1.div h2 hne
  exact ((hq_diff.clog hq_slit).div_const (2 * (π : ℂ))).differentiableWithinAt

lemma psiZero_I_mul_zetaZero {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) :
    psiZero (Complex.I * zetaZero b) = b := by
  have habs : |b.im| < 1 / 2 := by rw [abs_of_pos hb.1]; exact hb.2
  have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero habs
  have hIz : Complex.I * zetaZero b = Complex.sinh (π * b) / Complex.cosh (π * b) := by
    unfold zetaZero; ring_nf; simp [Complex.I_sq]
  rw [hIz]
  have h1 : (1 + Complex.sinh (π * b) / Complex.cosh (π * b)) /
      (1 - Complex.sinh (π * b) / Complex.cosh (π * b)) = Complex.exp (2 * π * b) := by
    have hsub_ne : Complex.cosh (π * b) - Complex.sinh (π * b) ≠ 0 := by
      rw [Complex.cosh_sub_sinh]; exact Complex.exp_ne_zero _
    have hnum : 1 + Complex.sinh (π * b) / Complex.cosh (π * b) =
        Complex.exp (π * b) / Complex.cosh (π * b) := by
      rw [← Complex.cosh_add_sinh]; field_simp [hc_ne]
    have hden : 1 - Complex.sinh (π * b) / Complex.cosh (π * b) =
        Complex.exp (-(π * b)) / Complex.cosh (π * b) := by
      rw [← Complex.cosh_sub_sinh]; field_simp [hc_ne]
    rw [hnum, hden, div_div_div_cancel_right₀ hc_ne, ← Complex.exp_sub]
    congr 1; ring
  unfold psiZero
  rw [h1, Complex.log_exp]
  · have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    field_simp [h2pi]
  · have him : (2 * (π : ℂ) * b).im = 2 * π * b.im := by
      have : (2 * (π : ℂ) * b) = ((2 * π : ℝ) : ℂ) * b := by push_cast; ring
      rw [this, Complex.im_ofReal_mul]
    rw [him]; nlinarith [Real.pi_pos, hb.1]
  · have him : (2 * (π : ℂ) * b).im = 2 * π * b.im := by
      have : (2 * (π : ℂ) * b) = ((2 * π : ℝ) : ℂ) * b := by push_cast; ring
      rw [this, Complex.im_ofReal_mul]
    rw [him]; nlinarith [Real.pi_pos, hb.2]

lemma log_eq_log_neg_I_mul_add {z : ℂ} (hz : 0 < z.im) :
    Complex.log z = Complex.log (-Complex.I * z) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
  have hIz_re : 0 < (-Complex.I * z).re := by simpa using hz
  have hIz_ne : -Complex.I * z ≠ 0 := by intro h; rw [h] at hIz_re; simp at hIz_re
  have harg_abs : |Complex.arg (-Complex.I * z)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hIz_re)
  have hexp : Complex.exp (Complex.log (-Complex.I * z) + ((π / 2 : ℝ) : ℂ) * Complex.I) = z := by
    rw [Complex.exp_add, Complex.exp_log hIz_ne, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
    ring_nf; simp [Complex.I_sq]
  have him : (Complex.log (-Complex.I * z) + ((π / 2 : ℝ) : ℂ) * Complex.I).im =
      Complex.arg (-Complex.I * z) + π / 2 := by
    simp [Complex.log_im]
  have hlt := abs_lt.mp harg_abs
  calc Complex.log z
      = Complex.log (Complex.exp (Complex.log (-Complex.I * z) + ((π / 2 : ℝ) : ℂ) * Complex.I)) := by
          rw [hexp]
    _ = Complex.log (-Complex.I * z) + ((π / 2 : ℝ) : ℂ) * Complex.I :=
          Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)

lemma slitX_zero_eq_log {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    slitX 0 v = Real.log ((1 + v) / (1 - v)) / (2 * π) := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have h1mv : 0 < 1 - v := by linarith
  have h1pv : 0 < 1 + v := by linarith
  have hsh : Real.sinh (Real.log ((1 + v) / (1 - v)) / 2) = √((0 + v ^ 2) / (1 - v ^ 2)) := by
    rw [Real.sinh_eq, ← Real.log_sqrt (div_pos h1pv h1mv).le, Real.exp_log (Real.sqrt_pos.mpr (div_pos h1pv h1mv)),
      Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (div_pos h1pv h1mv)), zero_add,
      Real.sqrt_div (sq_nonneg v), Real.sqrt_sq hv0.le, Real.sqrt_div h1pv.le,
      show 1 - v ^ 2 = (1 + v) * (1 - v) by ring, Real.sqrt_mul h1pv.le]
    have hs1 : 0 < √(1 + v) := Real.sqrt_pos.mpr h1pv
    have hs2 : 0 < √(1 - v) := Real.sqrt_pos.mpr h1mv
    have hsq1 : √(1 + v) ^ 2 = 1 + v := Real.sq_sqrt h1pv.le
    have hsq2 : √(1 - v) ^ 2 = 1 - v := Real.sq_sqrt h1mv.le
    field_simp [hs1.ne', hs2.ne']
    nlinarith [hsq1, hsq2]
  unfold slitX
  rw [← hsh, Real.arsinh_sinh]
  ring

lemma edgeU_zero_eq_log {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    edgeU 0 s = Real.log ((1 + s) / (1 - s)) / (2 * π) := by
  have hsh := sinh_edgeU le_rfl hs0 hs1
  have hsh2 : Real.sinh (π * slitX 0 s) = √((0 + s ^ 2) / (1 - s ^ 2)) := sinh_slitX
  have heq : Real.sinh (π * edgeU 0 s) = Real.sinh (π * slitX 0 s) := by
    rw [hsh, hsh2, add_zero, zero_add,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs0.le]
    ring
  have h1 := Real.sinh_injective heq
  have h2 : edgeU 0 s = slitX 0 s := mul_left_cancel₀ Real.pi_pos.ne' h1
  rw [h2, slitX_zero_eq_log hs0 hs1]

/-- Boundary limits of `psiZero` along `{0 < Im w}` on `(-1, 1)`. -/
lemma psiZero_slit_tendsto {v : ℝ} (hv0 : -1 < v) (hv1 : v < 1) :
    Tendsto psiZero (𝓝[{w : ℂ | 0 < w.im}] (v : ℂ))
      (𝓝 ((Real.log ((1 + v) / (1 - v)) / (2 * π) : ℝ) : ℂ)) := by
  set R : ℝ := (1 + v) / (1 - v) with hR_def
  have hR_pos : 0 < R := div_pos (by linarith) (by linarith)
  have hden_ne : (1 : ℂ) - (v : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hq_val : ((1 : ℂ) + (v : ℂ)) / ((1 : ℂ) - (v : ℂ)) = (R : ℂ) := by
    rw [hR_def]; push_cast; rfl
  have hq_slit : ((1 : ℂ) + (v : ℂ)) / ((1 : ℂ) - (v : ℂ)) ∈ Complex.slitPlane := by
    rw [hq_val]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hR_pos))
  have hc : ContinuousAt psiZero (v : ℂ) := by
    unfold psiZero
    have hq_c : ContinuousAt (fun z : ℂ => (1 + z) / (1 - z)) (v : ℂ) :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) hden_ne
    exact (ContinuousAt.comp (g := Complex.log) (f := fun z : ℂ => (1 + z) / (1 - z))
      (Complex.differentiableAt_log hq_slit).continuousAt hq_c).div_const _
  have hval : psiZero (v : ℂ) = ((Real.log R / (2 * π) : ℝ) : ℂ) := by
    unfold psiZero
    rw [hq_val, ← Complex.ofReal_log hR_pos.le]
    push_cast; rfl
  rw [← hval]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Boundary limits of `psiZero` along `{0 < Im w}` on `|σ| > 1`. -/
lemma psiZero_edge_tendsto {σ : ℝ} (hσ : 1 < |σ|) :
    Tendsto psiZero (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
      (𝓝 (((Real.log ((σ + 1) / (σ - 1)) / (2 * π) : ℝ) : ℂ) + Complex.I / 2)) := by
  set R : ℝ := (σ + 1) / (σ - 1) with hR_def
  have hR_pos : 0 < R := by
    rw [hR_def]
    rcases lt_or_gt_of_ne (show σ ≠ 0 by intro h; subst h; simp at hσ; linarith) with hneg | hpos
    · rw [abs_of_neg hneg] at hσ
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [abs_of_pos hpos] at hσ
      exact div_pos (by linarith) (by linarith)
  have hden_ne : (1 : ℂ) - (σ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
    rcases le_or_gt 0 σ with h0 | h0
    · rw [abs_of_nonneg h0] at hσ; linarith
    · rw [abs_of_neg h0] at hσ; linarith
  let ψ' : ℂ → ℂ := fun w =>
    (Complex.log (-Complex.I * ((1 + w) / (1 - w))) + ((π / 2 : ℝ) : ℂ) * Complex.I) / (2 * π)
  have hq_val : -Complex.I * (((1 : ℂ) + (σ : ℂ)) / ((1 : ℂ) - (σ : ℂ))) = (R : ℂ) * Complex.I := by
    have hσ1 : (σ : ℂ) - 1 ≠ 0 := by
      intro h; apply hden_ne; linear_combination -h
    rw [hR_def]; push_cast
    field_simp [hden_ne, hσ1]
    ring
  have hq_slit : -Complex.I * (((1 : ℂ) + (σ : ℂ)) / ((1 : ℂ) - (σ : ℂ))) ∈ Complex.slitPlane := by
    rw [hq_val]; exact Or.inr (by simp [hR_pos.ne'])
  have hc : ContinuousAt ψ' (σ : ℂ) := by
    have hq_c : ContinuousAt (fun w : ℂ => -Complex.I * ((1 + w) / (1 - w))) (σ : ℂ) :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hden_ne)
    exact ((ContinuousAt.comp (g := Complex.log) (f := fun w : ℂ => -Complex.I * ((1 + w) / (1 - w)))
      (Complex.differentiableAt_log hq_slit).continuousAt hq_c).add continuousAt_const).div_const _
  have hlog_val : Complex.log ((R : ℂ) * Complex.I) =
      (Real.log R : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_pos hR_pos]
    · simp [Complex.log_im, Complex.arg_real_mul Complex.I hR_pos, Complex.arg_I]
  have hval : ψ' (σ : ℂ) = ((Real.log R / (2 * π) : ℝ) : ℂ) + Complex.I / 2 := by
    dsimp [ψ']
    rw [hq_val, hlog_val]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hev : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ), psiZero w = ψ' w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    unfold psiZero; dsimp [ψ']
    rw [log_eq_log_neg_I_mul_add (cayleyRatio_im_pos hw)]
  rw [← hval]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm)

/-- **Core damped half-strip Poisson--Jensen inequality (`b_t = 0`)**: on `spinZUpperHalfStrip`, using
`zetaZero b = -i tanh(π b)` and reflection for even, real-symmetric `h` on `slitStrip 0`. -/
theorem halfStrip_damped_poissonJensen {K : ℝ} (hK : 0 ≤ K)
    {h : ℂ → ℂ} {h_slit h_edge : ℝ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (slitStrip 0))
    (hh_even : ∀ b ∈ slitStrip 0, h (-b) = h b)
    (hh_symm : ∀ b ∈ slitStrip 0, h (starRingEnd ℂ b) = starRingEnd ℂ (h b))
    (hh_growth : ∀ b ∈ slitStrip 0, ‖h b‖ ≤ Real.exp (K * (1 + |b.re|)))
    (hh_slit : ∀ x : ℝ, 0 < x → Tendsto h (𝓝[quarterStrip] (x : ℂ)) (𝓝 (h_slit x)))
    (hh_edge : ∀ u : ℝ, 0 < u → Tendsto h (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (h_edge u)))
    {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) (hhb : h b ≠ 0) :
    let ζ := zetaZero b
    IntegrableOn (fun v : ℝ => Real.log ‖h_slit (slitX 0 v)‖ * foldedSlitKernel ζ v) (Ioo 0 1) ∧
    IntegrableOn (fun s : ℝ => Real.log ‖h_edge (edgeU 0 s)‖ * foldedEdgeKernel ζ s) (Ioo 0 1) ∧
    (∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit (slitX 0 v) ≠ 0) ∧
    (∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge (edgeU 0 s) ≠ 0) ∧
    Real.log ‖h b‖ ≤
      (∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX 0 v)‖ * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU 0 s)‖ * foldedEdgeKernel ζ s) := by
  intro ζ
  have hζ_re : 0 < ζ.re := zetaZero_re_pos hb
  set M : ℕ := Nat.ceil (K / (2 * π))
  have hKM : K ≤ 2 * π * (M : ℝ) := by
    have h1 : K / (2 * π) ≤ (M : ℝ) := Nat.le_ceil _
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * π)).mp h1
    linarith
  set Cdamp : ℝ := max (Real.exp (2 * K)) ((16 : ℝ) ^ M * Real.exp K)
  have hCdamp_pos : 0 < Cdamp := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  let F : ℂ → ℂ := fun w => outerB0 (-Complex.I * w) ^ M * h (psiZero w)
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} := by
    have hB0_d : DifferentiableOn ℂ (fun w : ℂ => outerB0 (-Complex.I * w)) {w : ℂ | 0 < w.im} := by
      intro w hw
      have hre : 0 < (-Complex.I * w).re := by simpa using hw
      have hden : (-Complex.I * w + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg hre.le)
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (-Complex.I * z) ^ 2 + 1) w := by fun_prop
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (-Complex.I * z + 1) ^ 2) w := by fun_prop
      exact (h1.div h2 hden).differentiableWithinAt
    have hh_comp : DifferentiableOn ℂ (fun w => h (psiZero w)) {w : ℂ | 0 < w.im} :=
      hh_diff.comp psiZero_differentiableOn fun w hw =>
        spinZUpperHalfStrip_subset_slitStrip_zero (psiZero_mem_spinZUpperHalfStrip hw)
    exact (hB0_d.pow M).mul hh_comp
  have hF_bd : ∀ w : ℂ, 0 < w.im → ‖F w‖ ≤ Cdamp := by
    intro w hw
    have hbw : psiZero w ∈ spinZUpperHalfStrip := psiZero_mem_spinZUpperHalfStrip hw
    have hbw_slit : psiZero w ∈ slitStrip 0 := spinZUpperHalfStrip_subset_slitStrip_zero hbw
    have hζ_eq : zetaZero (psiZero w) = -Complex.I * w := by
      have habs : |(psiZero w).im| < 1 / 2 := by rw [abs_of_pos hbw.1]; exact hbw.2
      have h2pi : Complex.exp (2 * (π : ℂ) * psiZero w) = (1 + w) / (1 - w) := by
        unfold psiZero
        have h2pi_ne : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
        rw [mul_div_cancel₀ _ h2pi_ne, Complex.exp_log]
        exact div_ne_zero (by intro h; have := congrArg Complex.im h; simp at this; linarith)
          (one_sub_ne_zero_of_im_pos hw)
      have hsh_div : Complex.sinh (π * psiZero w) / Complex.cosh (π * psiZero w) = w := by
        have hnum : Complex.sinh (π * psiZero w) =
            (Complex.exp (2 * π * psiZero w) - 1) / (2 * Complex.exp (π * psiZero w)) := by
          rw [Complex.sinh]
          have he : Complex.exp (2 * π * psiZero w) = Complex.exp (π * psiZero w) * Complex.exp (π * psiZero w) := by
            rw [← Complex.exp_add]; congr 1; ring
          have he2 : Complex.exp (-(π * psiZero w)) = (Complex.exp (π * psiZero w))⁻¹ := Complex.exp_neg _
          rw [he, he2]; field_simp [Complex.exp_ne_zero _]
        have hden : Complex.cosh (π * psiZero w) =
            (Complex.exp (2 * π * psiZero w) + 1) / (2 * Complex.exp (π * psiZero w)) := by
          rw [Complex.cosh]
          have he : Complex.exp (2 * π * psiZero w) = Complex.exp (π * psiZero w) * Complex.exp (π * psiZero w) := by
            rw [← Complex.exp_add]; congr 1; ring
          have he2 : Complex.exp (-(π * psiZero w)) = (Complex.exp (π * psiZero w))⁻¹ := Complex.exp_neg _
          rw [he, he2]; field_simp [Complex.exp_ne_zero _]
        rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)),
          h2pi]
        have h1mw : 1 - w ≠ 0 := one_sub_ne_zero_of_im_pos hw
        field_simp [h1mw]
        ring
      unfold zetaZero; rw [hsh_div]
    dsimp [F]
    rw [norm_mul, norm_pow, ← hζ_eq]
    by_cases hre1 : |(psiZero w).re| ≤ 1
    · have hB1 : ‖outerB0 (zetaZero (psiZero w))‖ ^ M ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_outerB0_le_one (zetaZero_re_pos hbw).le)
      have hh1 : ‖h (psiZero w)‖ ≤ Real.exp (2 * K) :=
        (hh_growth _ hbw_slit).trans (Real.exp_le_exp.mpr (by nlinarith))
      exact (mul_le_mul hB1 hh1 (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_max_left _ _)
    · push Not at hre1
      have hB := norm_outerB0_zetaZero_le hbw hre1.le
      have hBM : ‖outerB0 (zetaZero (psiZero w))‖ ^ M ≤
          (16 : ℝ) ^ M * Real.exp (-(2 * π * (M : ℝ) * |(psiZero w).re|)) := by
        calc ‖outerB0 (zetaZero (psiZero w))‖ ^ M
            ≤ (16 * Real.exp (-2 * π * |(psiZero w).re|)) ^ M := pow_le_pow_left₀ (norm_nonneg _) hB M
          _ = (16 : ℝ) ^ M * Real.exp (-2 * π * |(psiZero w).re|) ^ M := mul_pow _ _ M
          _ = (16 : ℝ) ^ M * Real.exp (-(2 * π * (M : ℝ) * |(psiZero w).re|)) := by
              rw [← Real.exp_nat_mul]; congr 2; ring
      have hh := hh_growth _ hbw_slit
      have hprod : ‖outerB0 (zetaZero (psiZero w))‖ ^ M * ‖h (psiZero w)‖ ≤
          (16 : ℝ) ^ M * Real.exp K := by
        calc ‖outerB0 (zetaZero (psiZero w))‖ ^ M * ‖h (psiZero w)‖
            ≤ ((16 : ℝ) ^ M * Real.exp (-(2 * π * (M : ℝ) * |(psiZero w).re|))) *
                Real.exp (K * (1 + |(psiZero w).re|)) :=
              mul_le_mul hBM hh (norm_nonneg _) (by positivity)
          _ = (16 : ℝ) ^ M * Real.exp (K + (K - 2 * π * (M : ℝ)) * |(psiZero w).re|) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (16 : ℝ) ^ M * Real.exp K := by
              gcongr; nlinarith [abs_nonneg (psiZero w).re]
      exact hprod.trans (le_max_right _ _)
  -- Boundary limits on `ℝ \ {-1, 0, 1}`
  let h_bdy : ℝ → ℂ := fun σ =>
    if 0 < σ then
      if σ < 1 then h_slit (slitX 0 σ) else h_edge (edgeU 0 σ⁻¹)
    else
      if -1 < σ then starRingEnd ℂ (h_slit (slitX 0 (-σ)))
      else starRingEnd ℂ (h_edge (edgeU 0 (-σ)⁻¹))
  let F_bdy : ℝ → ℂ := fun σ => outerB0 (-Complex.I * (σ : ℂ)) ^ M * h_bdy σ
  have hF_bdy : ∀ᵐ σ : ℝ ∂volume, Tendsto F (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (F_bdy σ)) := by
    have hbad : volume ({(-1 : ℝ), 0, 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 0, 1} : Set ℝ)).measure_zero volume
    have hae : ∀ᵐ σ : ℝ ∂volume, σ ∉ ({(-1 : ℝ), 0, 1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hbad
    filter_upwards [hae] with σ hσ
    have hσm1 : σ ≠ -1 := fun h => hσ (by simp [h])
    have hσ0 : σ ≠ 0 := fun h => hσ (by simp [h])
    have hσ1 : σ ≠ 1 := fun h => hσ (by simp [h])
    have hB0_lim : Tendsto (fun w : ℂ => outerB0 (-Complex.I * w) ^ M)
        (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (outerB0 (-Complex.I * (σ : ℂ)) ^ M)) := by
      have hden : (-Complex.I * (σ : ℂ) + 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg (by simp))
      have hc : ContinuousAt (fun w : ℂ => outerB0 (-Complex.I * w) ^ M) (σ : ℂ) := by
        unfold outerB0
        exact ((((continuousAt_const.mul continuousAt_id).pow 2).add continuousAt_const).div
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).pow 2) hden).pow M
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hrefl : ∀ w : ℂ, 0 < w.im →
        h (psiZero w) = starRingEnd ℂ (h (-(starRingEnd ℂ (psiZero w)))) := by
      intro w hw
      have hmem : psiZero w ∈ slitStrip 0 :=
        spinZUpperHalfStrip_subset_slitStrip_zero (psiZero_mem_spinZUpperHalfStrip hw)
      have hneg_mem : -(psiZero w) ∈ slitStrip 0 := slitStrip_neg hmem
      have hceq : -(starRingEnd ℂ (psiZero w)) = starRingEnd ℂ (-(psiZero w)) := by simp [map_neg]
      rw [hceq, hh_symm _ hneg_mem, starRingEnd_self_apply, hh_even _ hmem]
    suffices hh_lim : Tendsto (fun w : ℂ => h (psiZero w))
        (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (h_bdy σ)) by
      exact hB0_lim.mul hh_lim
    rcases lt_or_gt_of_ne hσ0 with hneg | hpos
    · have hpos' : 0 < -σ := by linarith
      have hne1' : -σ ≠ 1 := fun h => hσm1 (by linarith)
      rcases lt_or_gt_of_ne hne1' with hlt | hgt
      · have h1m : -1 < σ := by linarith
        have hFb : h_bdy σ = starRingEnd ℂ (h_slit (slitX 0 (-σ))) := by
          dsimp [h_bdy]; simp [not_lt.mpr hneg.le, h1m]
        rw [hFb]
        have hlog_neg : Real.log ((1 + σ) / (1 - σ)) / (2 * π) = -slitX 0 (-σ) := by
          rw [slitX_zero_eq_log hpos' hlt]
          have hinv : (1 + σ) / (1 - σ) = ((1 + -σ) / (1 - -σ))⁻¹ := by
            rw [inv_div]; ring
          rw [hinv, Real.log_inv]; ring
        have hpsi := psiZero_slit_tendsto h1m (by linarith)
        rw [hlog_neg] at hpsi
        have href_tend : Tendsto (fun w : ℂ => -(starRingEnd ℂ (psiZero w)))
            (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 ((slitX 0 (-σ) : ℝ) : ℂ)) := by
          have h1 : Tendsto (fun w : ℂ => -(starRingEnd ℂ (psiZero w)))
              (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (-(starRingEnd ℂ ((-slitX 0 (-σ) : ℝ) : ℂ)))) :=
            ((Complex.continuous_conj.tendsto _).comp hpsi).neg
          simpa [Complex.conj_ofReal] using h1
        have hx_pos : 0 < slitX 0 (-σ) := lt_of_lt_of_le (div_pos hpos' (by positivity))
          (slitX_ge_div_two_pi le_rfl hpos'.le hlt)
        have hev_re : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ),
            0 < (-(starRingEnd ℂ (psiZero w))).re :=
          href_tend.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hx_pos))
        have hev_q : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ),
            -(starRingEnd ℂ (psiZero w)) ∈ quarterStrip := by
          filter_upwards [self_mem_nhdsWithin, hev_re] with w hw hre
          have hbw := psiZero_mem_spinZUpperHalfStrip hw
          exact ⟨hre, by simpa using hbw.1, by simpa using hbw.2⟩
        have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ href_tend hev_q
        have hconj_lim := (Complex.continuous_conj.tendsto _).comp ((hh_slit _ hx_pos).comp hwithin)
        exact hconj_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hrefl w hw).symm)
      · have h1m : ¬(-1 < σ) := by linarith
        have hFb : h_bdy σ = starRingEnd ℂ (h_edge (edgeU 0 (-σ)⁻¹)) := by
          dsimp [h_bdy]; simp [not_lt.mpr hneg.le, h1m]
        rw [hFb]
        have hlog_neg : Real.log ((σ + 1) / (σ - 1)) / (2 * π) = -edgeU 0 (-σ)⁻¹ := by
          rw [edgeU_zero_eq_log (inv_pos.mpr hpos') (inv_lt_one_of_one_lt₀ hgt)]
          have hinv : (σ + 1) / (σ - 1) = ((1 + (-σ)⁻¹) / (1 - (-σ)⁻¹))⁻¹ := by
            rw [inv_div]
            have h1 : σ - 1 ≠ 0 := by linarith
            have h2 : 1 + (-σ)⁻¹ ≠ 0 := by positivity
            rw [div_eq_div_iff h1 h2]
            field_simp [hpos'.ne']
            ring
          rw [hinv, Real.log_inv]; ring
        have hpsi := psiZero_edge_tendsto (by rw [abs_of_neg hneg]; exact hgt)
        rw [hlog_neg] at hpsi
        have href_tend : Tendsto (fun w : ℂ => -(starRingEnd ℂ (psiZero w)))
            (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (((edgeU 0 (-σ)⁻¹ : ℝ) : ℂ) + Complex.I / 2)) := by
          have h1 : Tendsto (fun w : ℂ => -(starRingEnd ℂ (psiZero w)))
              (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
              (𝓝 (-(starRingEnd ℂ (((-edgeU 0 (-σ)⁻¹ : ℝ) : ℂ) + Complex.I / 2)))) :=
            ((Complex.continuous_conj.tendsto _).comp hpsi).neg
          have hval : -(starRingEnd ℂ (((-edgeU 0 (-σ)⁻¹ : ℝ) : ℂ) + Complex.I / 2)) =
              ((edgeU 0 (-σ)⁻¹ : ℝ) : ℂ) + Complex.I / 2 := by
            simp [map_add, map_div₀, Complex.conj_ofReal, map_ofNat]
            ring
          rwa [hval] at h1
        have hu_pos : 0 < edgeU 0 (-σ)⁻¹ :=
          edgeU_pos_of_nonneg le_rfl (inv_pos.mpr hpos') (inv_lt_one_of_one_lt₀ hgt)
        have hev_re : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ),
            0 < (-(starRingEnd ℂ (psiZero w))).re :=
          href_tend.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hu_pos))
        have hev_q : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ),
            -(starRingEnd ℂ (psiZero w)) ∈ quarterStrip := by
          filter_upwards [self_mem_nhdsWithin, hev_re] with w hw hre
          have hbw := psiZero_mem_spinZUpperHalfStrip hw
          exact ⟨hre, by simpa using hbw.1, by simpa using hbw.2⟩
        have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ href_tend hev_q
        have hconj_lim := (Complex.continuous_conj.tendsto _).comp ((hh_edge _ hu_pos).comp hwithin)
        exact hconj_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hrefl w hw).symm)
    · rcases lt_or_gt_of_ne hσ1 with hlt | hgt
      · have hFb : h_bdy σ = h_slit (slitX 0 σ) := by dsimp [h_bdy]; simp [hpos, hlt]
        rw [hFb]
        have hpsi := psiZero_slit_tendsto (by linarith) hlt
        rw [← slitX_zero_eq_log hpos hlt] at hpsi
        have hx_pos : 0 < slitX 0 σ := lt_of_lt_of_le (div_pos hpos (by positivity))
          (slitX_ge_div_two_pi le_rfl hpos.le hlt)
        have hev_re : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ), 0 < (psiZero w).re :=
          hpsi.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hx_pos))
        have hev_q : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ), psiZero w ∈ quarterStrip := by
          filter_upwards [self_mem_nhdsWithin, hev_re] with w hw hre
          have hbw := psiZero_mem_spinZUpperHalfStrip hw
          exact ⟨hre, hbw.1, hbw.2⟩
        exact (hh_slit _ hx_pos).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpsi hev_q)
      · have hFb : h_bdy σ = h_edge (edgeU 0 σ⁻¹) := by
          dsimp [h_bdy]; simp [hpos, not_lt.mpr hgt.le]
        rw [hFb]
        have hlog_eq : Real.log ((σ + 1) / (σ - 1)) / (2 * π) = edgeU 0 σ⁻¹ := by
          rw [edgeU_zero_eq_log (inv_pos.mpr hpos) (inv_lt_one_of_one_lt₀ hgt)]
          congr 2; field_simp [hpos.ne']
        have hpsi := psiZero_edge_tendsto (by rw [abs_of_pos hpos]; exact hgt)
        rw [hlog_eq] at hpsi
        have hu_pos : 0 < edgeU 0 σ⁻¹ :=
          edgeU_pos_of_nonneg le_rfl (inv_pos.mpr hpos) (inv_lt_one_of_one_lt₀ hgt)
        have hev_re : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ), 0 < (psiZero w).re :=
          hpsi.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hu_pos))
        have hev_q : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ), psiZero w ∈ quarterStrip := by
          filter_upwards [self_mem_nhdsWithin, hev_re] with w hw hre
          have hbw := psiZero_mem_spinZUpperHalfStrip hw
          exact ⟨hre, hbw.1, hbw.2⟩
        exact (hh_edge _ hu_pos).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpsi hev_q)
  -- Apply `halfPlane_poissonJensen` + `halfPlane_ae_bdy_ne_zero` + outer cancellation at `z₀ = I * ζ`
  set z₀ : ℂ := Complex.I * ζ with hz₀_def
  have hz₀_re : z₀.re = -ζ.im := by simp [hz₀_def]
  have hz₀_im : z₀.im = ζ.re := by simp [hz₀_def]
  have hz₀_pos : 0 < z₀.im := by rw [hz₀_im]; exact hζ_re
  have hFz₀_eq : F z₀ = outerB0 ζ ^ M * h b := by
    have h1 : -Complex.I * z₀ = ζ := by rw [hz₀_def]; ring_nf; simp [Complex.I_sq]
    dsimp [F]
    rw [h1, hz₀_def, psiZero_I_mul_zetaZero hb]
  have hB0ζ_ne : outerB0 ζ ≠ 0 := outerB0_ne_zero_of_re_pos hζ_re
  have hFz₀_ne : F z₀ ≠ 0 := by rw [hFz₀_eq]; exact mul_ne_zero (pow_ne_zero M hB0ζ_ne) hhb
  obtain ⟨hInt_F, hPJ_F⟩ := halfPlane_poissonJensen hCdamp_pos hF_diff hF_bd hF_bdy hz₀_pos hFz₀_ne
  have hae_Fne := halfPlane_ae_bdy_ne_zero hCdamp_pos hF_diff hF_bd hF_bdy hz₀_pos hFz₀_ne
  obtain ⟨hInt_B0, hEq_B0⟩ := uhp_log_outerB0_poisson hz₀_pos
  have hae_hne : ∀ᵐ σ : ℝ ∂volume, h_bdy σ ≠ 0 := by
    filter_upwards [hae_Fne] with σ hσ h0; exact hσ (by simp [F_bdy, h0])
  have hae_split : (fun σ : ℝ => Real.log ‖h_bdy σ‖ * poissonKernel z₀.re z₀.im σ) =ᵐ[volume]
      (fun σ : ℝ => Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ -
        (M : ℝ) * (Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ * poissonKernel z₀.re z₀.im σ)) := by
    have hbad : volume ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).measure_zero volume
    have hae1 : ∀ᵐ σ : ℝ ∂volume, σ ∉ ({(-1 : ℝ), 1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hbad
    filter_upwards [hae_hne, hae1] with σ hne hσ1
    have hB0_ne : outerB0 (-Complex.I * (σ : ℂ)) ≠ 0 := by
      have h1 : σ ≠ 1 := fun h => hσ1 (by simp [h])
      have h2 : σ ≠ -1 := fun h => hσ1 (by simp [h])
      rw [outerB0_rot (σ : ℂ)]
      have hden : (σ : ℂ) + Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this
      exact mul_ne_zero
        (div_ne_zero (by rw [sub_ne_zero]; exact_mod_cast h1) hden)
        (div_ne_zero (by intro h; apply h2; have := congrArg Complex.re h; simp at this; linarith) hden)
    dsimp [F_bdy]
    rw [norm_mul, norm_pow, Real.log_mul (pow_ne_zero M (norm_ne_zero_iff.mpr hB0_ne))
      (norm_ne_zero_iff.mpr hne), Real.log_pow]
    ring
  have hInt_h : Integrable (fun σ : ℝ => Real.log ‖h_bdy σ‖ * poissonKernel (-ζ.im) ζ.re σ) := by
    rw [← hz₀_re, ← hz₀_im]
    exact (hInt_F.sub (hInt_B0.const_mul (M : ℝ))).congr hae_split.symm
  have hPJ_h : Real.log ‖h b‖ ≤
      ∫ σ : ℝ, Real.log ‖h_bdy σ‖ * poissonKernel (-ζ.im) ζ.re σ := by
    rw [← hz₀_re, ← hz₀_im]
    have hlhs : Real.log ‖F z₀‖ = (M : ℝ) * Real.log ‖outerB0 (-Complex.I * z₀)‖ + Real.log ‖h b‖ := by
      have h1 : -Complex.I * z₀ = ζ := by rw [hz₀_def]; ring_nf; simp [Complex.I_sq]
      rw [hFz₀_eq, h1, norm_mul, norm_pow,
        Real.log_mul (pow_ne_zero M (norm_ne_zero_iff.mpr hB0ζ_ne)) (norm_ne_zero_iff.mpr hhb),
        Real.log_pow]
    have hrhs : ∫ σ : ℝ, Real.log ‖h_bdy σ‖ * poissonKernel z₀.re z₀.im σ =
        (∫ σ : ℝ, Real.log ‖F_bdy σ‖ * poissonKernel z₀.re z₀.im σ) -
        (M : ℝ) * ∫ σ : ℝ, Real.log ‖outerB0 (-Complex.I * (σ : ℂ))‖ *
          poissonKernel z₀.re z₀.im σ := by
      rw [integral_congr_ae hae_split, integral_sub hInt_F (hInt_B0.const_mul (M : ℝ)),
        integral_const_mul]
    rw [hEq_B0] at hlhs
    linarith [hPJ_F, hlhs, hrhs]
  have hnorm_even : ∀ᵐ σ : ℝ ∂volume, Real.log ‖h_bdy (-σ)‖ = Real.log ‖h_bdy σ‖ := by
    have hae0 : ∀ᵐ σ : ℝ ∂volume, σ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae0] with σ hσ0
    congr 1
    rcases lt_or_gt_of_ne hσ0 with hneg | hpos
    · have h1 : 0 < -σ := by linarith
      dsimp [h_bdy]
      simp only [h1, not_lt.mpr hneg.le, ↓reduceIte]
      by_cases hlt : -σ < 1
      · have hlt' : -1 < σ := by linarith
        simp [hlt, hlt']
      · have hlt' : ¬(-1 < σ) := by linarith
        simp [hlt, hlt']
    · have h1 : ¬(0 < -σ) := by linarith
      dsimp [h_bdy]
      simp only [h1, hpos, ↓reduceIte, neg_neg]
      by_cases hlt : σ < 1
      · have hlt' : -1 < -σ := by linarith
        simp [hlt, hlt']
      · have hlt' : ¬(-1 < -σ) := by linarith
        simp [hlt, hlt']
  obtain ⟨hInt_slit_raw, hInt_edge_raw, hFold_eq⟩ :=
    integral_mul_poissonKernel_eq_folded hζ_re hnorm_even hInt_h
  have hslit_eq_fun : ∀ v ∈ Ioo (0 : ℝ) 1, h_bdy v = h_slit (slitX 0 v) := fun v hv => by
    dsimp [h_bdy]; simp [hv.1, hv.2]
  have hedge_eq_fun : ∀ s ∈ Ioo (0 : ℝ) 1, h_bdy s⁻¹ = h_edge (edgeU 0 s) := fun s hs => by
    have hs1 : 1 < s⁻¹ := (one_lt_inv₀ hs.1).mpr hs.2
    dsimp [h_bdy]; simp [zero_lt_one.trans hs1, not_lt.mpr hs1.le]
  have hInt_slit : IntegrableOn
      (fun v : ℝ => Real.log ‖h_slit (slitX 0 v)‖ * foldedSlitKernel ζ v) (Ioo 0 1) :=
    hInt_slit_raw.congr_fun (fun v hv => by dsimp; rw [hslit_eq_fun v hv]) measurableSet_Ioo
  have hInt_edge : IntegrableOn
      (fun s : ℝ => Real.log ‖h_edge (edgeU 0 s)‖ * foldedEdgeKernel ζ s) (Ioo 0 1) :=
    hInt_edge_raw.congr_fun (fun s hs => by dsimp; rw [hedge_eq_fun s hs]) measurableSet_Ioo
  have hae_slit_ne : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo 0 1)), h_slit (slitX 0 v) ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_hne] with v hv hne
    rwa [← hslit_eq_fun v hv]
  have hae_edge_ne : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 1)), h_edge (edgeU 0 s) ≠ 0 := by
    let S0 : Set ℝ := {σ : ℝ | h_bdy σ = 0}
    have hind_int : Integrable (fun σ : ℝ => S0.indicator (fun _ => (1 : ℝ)) σ) := by
      refine (integrable_zero ℝ ℝ volume).congr ?_
      filter_upwards [hae_hne] with σ hσ
      have hnot : σ ∉ S0 := hσ
      simp [Set.indicator_of_notMem hnot]
    have himg : (fun s : ℝ => s⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
      ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact (one_lt_inv₀ h0).mpr h1
      · intro hy; exact ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
    have hcov := integral_image_eq_integral_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹) measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)
      (fun σ => S0.indicator (fun _ => (1 : ℝ)) σ)
    rw [himg] at hcov
    have hzero1 : ∫ σ in Ioi (1 : ℝ), S0.indicator (fun _ => (1 : ℝ)) σ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hae_hne] with σ hσ
      have hnot : σ ∉ S0 := hσ
      simp [Set.indicator_of_notMem hnot]
    rw [hzero1] at hcov
    have hcov_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹) measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      (fun _ _ _ _ h => inv_injective h)
      (fun σ => S0.indicator (fun _ => (1 : ℝ)) σ)).mp
    rw [himg] at hcov_int
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun s => mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      (hcov_int hind_int.integrableOn)).mp hcov.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero_ae] with s hs h0
    rw [← hedge_eq_fun s hs]
    intro heq0
    have hmem : s⁻¹ ∈ S0 := heq0
    simp only [Set.indicator_of_mem hmem, mul_one, Pi.zero_apply, abs_neg,
      abs_eq_zero, inv_eq_zero, pow_eq_zero_iff two_ne_zero] at h0
    exact hs.1.ne' h0
  refine ⟨hInt_slit, hInt_edge, hae_slit_ne, hae_edge_ne, ?_⟩
  have h1 : ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_bdy v‖ * foldedSlitKernel ζ v =
      ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX 0 v)‖ * foldedSlitKernel ζ v :=
    setIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [hslit_eq_fun v hv]
  have h2 : ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_bdy s⁻¹‖ * foldedEdgeKernel ζ s =
      ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU 0 s)‖ * foldedEdgeKernel ζ s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [hedge_eq_fun s hs]
  linarith [hPJ_h, hFold_eq, h1, h2]

/-- **`isl:eq-F29a` (`isl:F4`, `b_t = 0`)**: Weighted half-strip Poisson--Jensen estimate on
`spinZUpperHalfStrip` via `zetaZero b = -i tanh(π b)` (with the same explicit `(cF29a B0 Z p q, 8 + p + q)`
as `spinZ_eqF29a`; points in the lower half-strip follow immediately by `h (conj b) = conj (h b)`). -/
theorem spinZ_eqF29a_zero (B0 Z p q : ℝ) (hB0 : 0 ≤ B0) (_hZ : 0 < Z) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ {a Δ Bs Be K KS KE : ℝ}, 0 ≤ Δ → 0 ≤ Bs → 0 ≤ Be → 0 ≤ K → 0 ≤ KS → 0 ≤ KE →
    ∀ {S E : ℝ → ℝ}, Measurable S → Measurable E →
      (∀ x : ℝ, 0 < x → |S x| ≤ KS * (1 + |x|)) →
      (∀ u : ℝ, 0 < u → |E u| ≤ KE * (1 + |u|)) →
    ∀ {h : ℂ → ℂ} {h_slit h_edge : ℝ → ℂ},
      DifferentiableOn ℂ h (slitStrip 0) →
      (∀ b ∈ slitStrip 0, h (-b) = h b) →
      (∀ b ∈ slitStrip 0, h (starRingEnd ℂ b) = starRingEnd ℂ (h b)) →
      (∀ b ∈ slitStrip 0, ‖h b‖ ≤ Real.exp (K * (1 + |b.re|))) →
      (∀ x : ℝ, 0 < x → Tendsto h (𝓝[quarterStrip] (x : ℂ)) (𝓝 (h_slit x))) →
      (∀ u : ℝ, 0 < u → Tendsto h (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (h_edge u))) →
      IntegrableOn (fun x : ℝ => ‖h_slit x‖ * slitWeight q x *
        Real.exp (a * (12 * spinL Δ x - S x))) (Ioi 0) →
      (∫ x in Ioi (0 : ℝ), ‖h_slit x‖ * slitWeight q x *
        Real.exp (a * (12 * spinL Δ x - S x))) ≤ Bs →
      (∀ u : ℝ, 0 < u → ‖h_edge u‖ ≤ Be * (1 + u) ^ p * Real.exp (a * E u)) →
    ∀ {b : ℂ}, b ∈ spinZUpperHalfStrip → ‖zetaZero b‖ ≤ Z →
      let ζ := zetaZero b
      let m := slitHarmonicMass ζ
      ‖h b‖ ≤ C * (1 + ζ.re⁻¹) ^ P * Bs ^ m * Be ^ (1 - m) *
        Real.exp (a * slitHarmonicExt 0 Δ S E ζ) := by
  refine ⟨cF29a B0 Z p q, 8 + p + q, cF29a_pos B0 Z p q, by linarith, ?_⟩
  intro a Δ Bs Be K KS KE hΔ hBs hBe hK hKS hKE S E hS_meas hE_meas hS_bd hE_bd
    h h_slit h_edge hh_diff hh_even hh_symm hh_growth hh_slit hh_edge hf_int hf_le hedge_le
    b hb hZ_b ζ m
  have hζ_re : 0 < ζ.re := zetaZero_re_pos hb
  by_cases hhb : h b = 0
  · rw [hhb, norm_zero]
    have hC := (cF29a_pos B0 Z p q).le
    have hX : 0 ≤ (1 + ζ.re⁻¹) ^ (8 + p + q) := by positivity
    have hB1 : 0 ≤ Bs ^ m := Real.rpow_nonneg hBs _
    have hB2 : 0 ≤ Be ^ (1 - m) := Real.rpow_nonneg hBe _
    positivity
  · obtain ⟨hInt_slit, hInt_edge, hae_slit_ne, hae_edge_ne, hPJ⟩ :=
      halfStrip_damped_poissonJensen hK hh_diff hh_even hh_symm hh_growth hh_slit hh_edge hb hhb
    have hA0 : aOfBt 0 = 0 := by simp [aOfBt]
    have hres := weighted_folded_poissonJensen (B0 := B0) (bt := 0) le_rfl hB0 hp hq hΔ hBs hBe
      hKS hKE (norm_pos_iff.mpr hhb) hζ_re hZ_b hS_meas hE_meas hS_bd hE_bd
      (by rwa [hA0]) (by rwa [hA0]) (by rwa [hA0]) (by rwa [hA0]) (by rwa [hA0])
      hf_int hf_le hedge_le
    rwa [hA0] at hres

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uhp_log_outerB0_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.uhp_log_outerB0_poisson

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slitStrip_damped_poissonJensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slitStrip_damped_poissonJensen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.halfStrip_damped_poissonJensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.halfStrip_damped_poissonJensen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqF29a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqF29a

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqF29a_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqF29a_zero

end FormalResearch.ModularBootstrap.Spin.SpinZ
