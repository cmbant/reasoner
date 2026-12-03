module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNuVBound
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainMeasure

/-!
# SPIN-Z Part A: `eq:L0c`, the `B_eff` half, and combined `eq:L0b` (`spinnotes:L0b`(1))

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L0b`(1) ("`B_eff` bound", lines 53–58,
and combined `eq:L0b`, line 41).

Proved for all `a ≥ 2` (in particular every `c = 12a + 1 ≥ 40`):
* `spinTestClass_exp_decay` (`eq:L0c`): there exists `C₃(a) > 0` such that for all
  `Φ ∈ SpinTestClass a` and all `(r_L, r_R) ∈ ℝ²`,
  `|Φ(r_L, r_R)| ≤ C₃(a) * spinM2 a Φ * exp(-(π/6) √a (|r_L| + |r_R|))`.
* `beff_trace_bound`: there exists `C₄(a) > 0` such that for all `Φ ∈ SpinTestClass a`,
  `spinEvalT Φ` is `narainBeff a`-integrable and
  `∫ p, |spinEvalT Φ p| ∂(narainBeff a) ≤ C₄(a) * spinM2 a Φ`.
* `spinZ_L0b_part1` (`eq:L0b`): combining `nuV_trace_bound` and `beff_trace_bound`,
  `M[Φ] := ∫ p, |spinEvalT Φ p| ∂(nuV a + narainBeff a) ≤ C_a * spinM2 a Φ`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Part 1: Pointwise exponential decay `eq:L0c` -/

lemma norm_cexp_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  have h1 : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      Complex.exp ((θ₂ : ℂ) * Complex.I) * (Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set t := θ₁ - θ₂
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    ring
  have htrig : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      exact this
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [hcos, hsin]
    nlinarith
  have hsin_le : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    have h := Real.abs_sin_le_abs (x := t / 2)
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]
  have hnorm_sq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [hsq, htrig, sq_abs]; nlinarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

/-- Global Lipschitz bound on `SpinTestClass a` from `I_{1/8}[Φ]`. -/
lemma spinTestClass_lipschitz {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hint18 : Integrable (fun p : ℝ × ℝ =>
      |Φ p| * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
        Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)))
    (r q : ℝ × ℝ) :
    |Φ r - Φ q| ≤ (8 / Real.sqrt a) * spinITheta a (1 / 8) Φ * (|r.1 - q.1| + |r.2 - q.2|) := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hint_fn : ∀ x : ℝ × ℝ, Integrable (fun p : ℝ × ℝ => (Φ p : ℂ) *
      Complex.exp (-2 * π * Complex.I * ((x.1 : ℂ) * (p.1 : ℂ) + (x.2 : ℂ) * (p.2 : ℂ)))) := by
    intro x
    refine hΦ.int.abs.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((Complex.continuous_ofReal.comp hΦ.cont).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : -2 * π * Complex.I * ((x.1 : ℂ) * (p.1 : ℂ) + (x.2 : ℂ) * (p.2 : ℂ)) =
          ((-2 * π * (x.1 * p.1 + x.2 * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hdiff : ((Φ r - Φ q : ℝ) : ℂ) =
      -(∫ p : ℝ × ℝ, (Φ p : ℂ) *
        (Complex.exp (((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I))) := by
    rw [Complex.ofReal_sub, spinTestClass_fourier_eval hΦ r.1 r.2,
      spinTestClass_fourier_eval hΦ q.1 q.2, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub,
      ← integral_sub (hint_fn r) (hint_fn q)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have h1 : -2 * π * Complex.I * ((r.1 : ℂ) * (p.1 : ℂ) + (r.2 : ℂ) * (p.2 : ℂ)) =
        ((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -2 * π * Complex.I * ((q.1 : ℂ) * (p.1 : ℂ) + (q.2 : ℂ) * (p.2 : ℂ)) =
        ((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only
    rw [h1, h2]; ring
  have hnorm_eq : |Φ r - Φ q| = ‖((Φ r - Φ q : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff, norm_neg]
  have hlin : ∀ t : ℝ, 2 * π * |t| ≤ (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * t) := by
    intro t
    have harg : (π * Real.sqrt a / 2) * |t| ≤ Real.exp ((π * Real.sqrt a / 2) * |t|) := by
      linarith [Real.add_one_le_exp ((π * Real.sqrt a / 2) * |t|)]
    have hcosh : Real.exp ((π * Real.sqrt a / 2) * |t|) / 2 ≤
        Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * t) := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have heq : |4 * π * Real.sqrt a * (1 / 8 : ℝ) * t| = (π * Real.sqrt a / 2) * |t| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * Real.sqrt a * (1 / 8 : ℝ))]
        ring
      rw [heq]; linarith [Real.exp_pos (-((π * Real.sqrt a / 2) * |t|))]
    have h1 : (π * Real.sqrt a / 4) * |t| ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * t) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / Real.sqrt a)
    have hlhs : 8 / Real.sqrt a * (π * Real.sqrt a / 4 * |t|) = 2 * π * |t| := by
      field_simp [hsqa.ne']; ring
    linarith
  have hpt : ∀ p : ℝ × ℝ,
      ‖(Φ p : ℂ) * (Complex.exp (((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I))‖ ≤
      ((8 / Real.sqrt a) * (|r.1 - q.1| + |r.2 - q.2|)) *
        (|Φ p| * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
          Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)) := by
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcexp := norm_cexp_I_sub_le (-2 * π * (r.1 * p.1 + r.2 * p.2))
      (-2 * π * (q.1 * p.1 + q.2 * p.2))
    have hsub : |-2 * π * (r.1 * p.1 + r.2 * p.2) - -2 * π * (q.1 * p.1 + q.2 * p.2)| ≤
        |r.1 - q.1| * (2 * π * |p.1|) + |r.2 - q.2| * (2 * π * |p.2|) := by
      have heq : -2 * π * (r.1 * p.1 + r.2 * p.2) - -2 * π * (q.1 * p.1 + q.2 * p.2) =
          -(2 * π * ((r.1 - q.1) * p.1 + (r.2 - q.2) * p.2)) := by ring
      rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      have htri := abs_add_le ((r.1 - q.1) * p.1) ((r.2 - q.2) * p.2)
      rw [abs_mul, abs_mul] at htri
      nlinarith [Real.pi_pos]
    have hc1 := Real.one_le_cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1)
    have hc2 := Real.one_le_cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)
    have hlin1 := hlin p.1
    have hlin2 := hlin p.2
    have hbound : |r.1 - q.1| * (2 * π * |p.1|) + |r.2 - q.2| * (2 * π * |p.2|) ≤
        (8 / Real.sqrt a) * (|r.1 - q.1| + |r.2 - q.2|) *
          (Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)) := by
      have h1 : |r.1 - q.1| * (2 * π * |p.1|) ≤
          |r.1 - q.1| * ((8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)) := by
        have : 2 * π * |p.1| ≤ (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2) :=
          calc 2 * π * |p.1|
              ≤ (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) := hlin1
            _ = (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) * 1 := (mul_one _).symm
            _ ≤ (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
                  Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2) :=
                mul_le_mul_of_nonneg_left hc2 (by have := (Real.cosh_pos (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1)).le; positivity)
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
      have h2 : |r.2 - q.2| * (2 * π * |p.2|) ≤
          |r.2 - q.2| * ((8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)) := by
        have : 2 * π * |p.2| ≤ (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2) :=
          calc 2 * π * |p.2|
              ≤ (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2) := hlin2
            _ = (8 / Real.sqrt a) * 1 * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2) := by ring
            _ ≤ (8 / Real.sqrt a) * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
                  Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2) := by
                have := (Real.cosh_pos (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)).le
                gcongr
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
      linarith
    calc |Φ p| * ‖Complex.exp (((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I)‖
        ≤ |Φ p| * ((8 / Real.sqrt a) * (|r.1 - q.1| + |r.2 - q.2|) *
            (Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
              Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2))) :=
          mul_le_mul_of_nonneg_left (hcexp.trans (hsub.trans hbound)) (abs_nonneg _)
      _ = _ := by ring
  have hint_norm : Integrable (fun p : ℝ × ℝ =>
      ‖(Φ p : ℂ) * (Complex.exp (((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I))‖) := by
    have h1 := ((hint_fn r).sub (hint_fn q)).norm
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Pi.sub_apply]
    have h1' : -2 * π * Complex.I * ((r.1 : ℂ) * (p.1 : ℂ) + (r.2 : ℂ) * (p.2 : ℂ)) =
        ((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2' : -2 * π * Complex.I * ((q.1 : ℂ) * (p.1 : ℂ) + (q.2 : ℂ) * (p.2 : ℂ)) =
        ((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1', h2']; congr 1; ring
  calc ‖∫ p : ℝ × ℝ, (Φ p : ℂ) *
          (Complex.exp (((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I) -
           Complex.exp (((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I))‖
      ≤ ∫ p : ℝ × ℝ, ‖(Φ p : ℂ) *
          (Complex.exp (((-2 * π * (r.1 * p.1 + r.2 * p.2) : ℝ) : ℂ) * Complex.I) -
           Complex.exp (((-2 * π * (q.1 * p.1 + q.2 * p.2) : ℝ) : ℂ) * Complex.I))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, ((8 / Real.sqrt a) * (|r.1 - q.1| + |r.2 - q.2|)) *
          (|Φ p| * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)) :=
        integral_mono hint_norm (hint18.const_mul _) hpt
    _ = ((8 / Real.sqrt a) * (|r.1 - q.1| + |r.2 - q.2|)) * spinITheta a (1 / 8) Φ := by
        rw [integral_const_mul]; rfl
    _ = (8 / Real.sqrt a) * spinITheta a (1 / 8) Φ * (|r.1 - q.1| + |r.2 - q.2|) := by ring

/-- **`eq:L0c` (`spinnotes:L0b`(1))**: pointwise exponential decay on `ℝ²` for `Φ ∈ SpinTestClass a`:
`|Φ(r_L, r_R)| ≤ C₃(a) * M_2[Φ] * exp(-(π/6) √a (|r_L| + |r_R|))`. -/
theorem spinTestClass_exp_decay {a : ℝ} (ha : 2 ≤ a) :
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ r : ℝ × ℝ, |Φ r| ≤ C3 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|)) := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hc25 : 25 ≤ 12 * a + 1 := by linarith
  obtain ⟨C1, hC1_pos, hS24⟩ := spinS24.1 hc25 (show (0 : ℝ) < 1 / 8 by norm_num)
    (show (1 / 8 : ℝ) < 1 / 2 by norm_num)
  have ha_eq : (12 * a + 1 - 1) / 12 = a := by ring
  let C2 : ℝ := (8 / Real.sqrt a) * C1
  have hC2_pos : 0 < C2 := by dsimp [C2]; positivity
  let A1 : ℝ := 2 * C1 * Real.exp (π * Real.sqrt a)
  let A2 : ℝ := (32 * C1 * C2 ^ 2 * Real.exp (π * Real.sqrt a)) ^ ((1 : ℝ) / 3)
  let C3 : ℝ := max A1 A2
  have hC3_pos : 0 < C3 := lt_max_of_lt_left (by dsimp [A1]; positivity)
  refine ⟨C3, hC3_pos, fun {Φ} hΦ r => ?_⟩
  have hΦ' : SpinTestClass ((12 * a + 1 - 1) / 12) Φ := by rwa [ha_eq]
  obtain ⟨hint18, hI18, -, -, -, -⟩ := hS24 hΦ'
  rw [ha_eq] at hint18 hI18
  have hM2_nn : 0 ≤ spinM2 a Φ := spinM2_nonneg ha Φ
  rcases hM2_nn.eq_or_lt with hM0 | hMpos
  · have hI0 : spinITheta a (1 / 8) Φ ≤ 0 := by
      rw [← hM0, mul_zero] at hI18; exact hI18
    have hL1 : ∫ p : ℝ × ℝ, |Φ p| ≤ spinITheta a (1 / 8) Φ := by
      unfold spinITheta
      refine integral_mono hΦ.int.abs hint18 fun p => ?_
      have hc1 := Real.one_le_cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1)
      have hc2 := Real.one_le_cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)
      have hprod : 1 ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
          Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2) := by nlinarith
      calc |Φ p| = |Φ p| * 1 := (mul_one _).symm
        _ ≤ |Φ p| * (Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1) *
              Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)) :=
            mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = _ := by ring
    have hPhi0 : |Φ r| ≤ 0 := (spinTestClass_abs_le_integral_abs hΦ r).trans (hL1.trans hI0)
    rw [← hM0, mul_zero, zero_mul]
    exact hPhi0
  · set h : ℝ := |Φ r| with hh_def
    have hh_nn : 0 ≤ h := abs_nonneg _
    rcases hh_nn.eq_or_lt with hh0 | hhpos
    · rw [← hh0]; positivity
    · let ρ : ℝ := min 1 (h / (4 * C2 * spinM2 a Φ))
      have hρ_pos : 0 < ρ := lt_min one_pos (by positivity)
      have hρ_le1 : ρ ≤ 1 := min_le_left _ _
      have hρ_leh : ρ ≤ h / (4 * C2 * spinM2 a Φ) := min_le_right _ _
      let S : Set (ℝ × ℝ) := Icc (r.1 - ρ) (r.1 + ρ) ×ˢ Icc (r.2 - ρ) (r.2 + ρ)
      have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
      have hS_vol : volume.real S = 4 * ρ ^ 2 := by
        simp only [S, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ r.1 + ρ - (r.1 - ρ)),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ r.2 + ρ - (r.2 - ρ))]
        ring
      have hpt_S : ∀ q ∈ S,
          (h / 8) * Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2)) ≤
            |Φ q| * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.1) *
              Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.2) := by
        intro q hq
        have hq1 : |r.1 - q.1| ≤ ρ := abs_le.mpr ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
        have hq2 : |r.2 - q.2| ≤ ρ := abs_le.mpr ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
        have hlip := spinTestClass_lipschitz ha hΦ hint18 r q
        have hlip2 : |Φ r - Φ q| ≤ C2 * spinM2 a Φ * (|r.1 - q.1| + |r.2 - q.2|) := by
          have : (8 / Real.sqrt a) * spinITheta a (1 / 8) Φ ≤ C2 * spinM2 a Φ := by
            dsimp [C2]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hI18 (by positivity)
          exact hlip.trans (mul_le_mul_of_nonneg_right this (by positivity))
        have hdiff_le : |Φ r - Φ q| ≤ h / 2 := by
          have h1 : |r.1 - q.1| + |r.2 - q.2| ≤ 2 * ρ := by linarith
          have h2 : 2 * ρ ≤ h / (2 * C2 * spinM2 a Φ) := by
            have := mul_le_mul_of_nonneg_left hρ_leh (by norm_num : (0 : ℝ) ≤ 2)
            linarith [show 2 * (h / (4 * C2 * spinM2 a Φ)) = h / (2 * C2 * spinM2 a Φ) by ring]
          have h3 : C2 * spinM2 a Φ * (|r.1 - q.1| + |r.2 - q.2|) ≤
              C2 * spinM2 a Φ * (h / (2 * C2 * spinM2 a Φ)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          have h4 : C2 * spinM2 a Φ * (h / (2 * C2 * spinM2 a Φ)) = h / 2 := by
            field_simp [hC2_pos.ne', hMpos.ne']
          linarith
        have hPhi_ge : h / 2 ≤ |Φ q| := by
          have htri := abs_sub_abs_le_abs_sub (Φ r) (Φ q)
          linarith
        have hc_ge : ∀ x y : ℝ, |x - y| ≤ 1 →
            Real.exp ((π / 2) * Real.sqrt a * (|x| - 1)) / 2 ≤
              Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * y) := by
          intro x y hxy
          rw [← Real.cosh_abs, Real.cosh_eq]
          have hy : |x| - 1 ≤ |y| := by
            have := abs_sub_abs_le_abs_sub x y; linarith
          have harg : (π / 2) * Real.sqrt a * (|x| - 1) ≤
              |4 * π * Real.sqrt a * (1 / 8 : ℝ) * y| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * Real.sqrt a * (1 / 8 : ℝ))]
            have : 0 < (π / 2) * Real.sqrt a := by positivity
            nlinarith
          have he1 := Real.exp_le_exp.mpr harg
          have he2 := (Real.exp_pos (-|4 * π * Real.sqrt a * (1 / 8 : ℝ) * y|)).le
          linarith
        have hc1 := hc_ge r.1 q.1 (hq1.trans hρ_le1)
        have hc2 := hc_ge r.2 q.2 (hq2.trans hρ_le1)
        have hmul_c : Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2)) / 4 ≤
            Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.1) *
              Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.2) := by
          have h1 := mul_le_mul hc1 hc2 (by positivity) (Real.cosh_pos _).le
          refine le_trans ?_ h1
          have : Real.exp ((π / 2) * Real.sqrt a * (|r.1| - 1)) / 2 *
              (Real.exp ((π / 2) * Real.sqrt a * (|r.2| - 1)) / 2) =
              Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2)) / 4 := by
            rw [div_mul_div_comm, ← Real.exp_add]
            congr 1
            · congr 1; ring
            · norm_num
          linarith
        have hprod := mul_le_mul hPhi_ge hmul_c (by positivity) (abs_nonneg _)
        calc (h / 8) * Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2))
            = (h / 2) * (Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2)) / 4) := by ring
          _ ≤ |Φ q| * (Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.1) *
                Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.2)) := hprod
          _ = _ := by ring
      have hS_fin : volume S < ⊤ := by
        simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hbox_le : (1 / 2 : ℝ) * ρ ^ 2 * h * Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2)) ≤
          C1 * spinM2 a Φ := by
        have h1 : ∫ _ in S, (h / 8) * Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2)) ≤
            ∫ q in S, |Φ q| * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.1) *
              Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.2) :=
          setIntegral_mono_on (integrableOn_const (hs := hS_fin.ne)) hint18.integrableOn hS_meas hpt_S
        have h2 : ∫ q in S, |Φ q| * Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.1) *
              Real.cosh (4 * π * Real.sqrt a * (1 / 8 : ℝ) * q.2) ≤ spinITheta a (1 / 8) Φ :=
          setIntegral_le_integral hint18 (Eventually.of_forall fun p => by
            have := (Real.cosh_pos (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.1)).le
            have := (Real.cosh_pos (4 * π * Real.sqrt a * (1 / 8 : ℝ) * p.2)).le
            positivity)
        rw [setIntegral_const, smul_eq_mul, hS_vol] at h1
        linarith [h1.trans (h2.trans hI18)]
      have hexp_shift : Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2| - 2)) =
          Real.exp (-(π * Real.sqrt a)) * Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2|)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_shift] at hbox_le
      have hbox2 : ρ ^ 2 * h ≤
          2 * C1 * Real.exp (π * Real.sqrt a) * spinM2 a Φ *
            Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)) := by
        have hpos1 : 0 < Real.exp (-(π * Real.sqrt a)) * Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2|)) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right hbox_le
          (by positivity : 0 ≤ 2 * Real.exp (π * Real.sqrt a) * Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)))
        have hlhs : (1 / 2) * ρ ^ 2 * h * (Real.exp (-(π * Real.sqrt a)) *
            Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2|))) *
            (2 * Real.exp (π * Real.sqrt a) * Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|))) =
            ρ ^ 2 * h := by
          have e1 : Real.exp (-(π * Real.sqrt a)) * Real.exp (π * Real.sqrt a) = 1 := by
            rw [← Real.exp_add]; simp
          have e2 : Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2|)) *
              Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)) = 1 := by
            rw [← Real.exp_add]; ring_nf; simp
          calc (1 / 2) * ρ ^ 2 * h * (Real.exp (-(π * Real.sqrt a)) *
                Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2|))) *
                (2 * Real.exp (π * Real.sqrt a) * Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)))
              = ρ ^ 2 * h * (Real.exp (-(π * Real.sqrt a)) * Real.exp (π * Real.sqrt a)) *
                  (Real.exp ((π / 2) * Real.sqrt a * (|r.1| + |r.2|)) *
                    Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|))) := by ring
            _ = ρ ^ 2 * h := by rw [e1, e2]; ring
        linarith
      rcases le_or_gt 1 (h / (4 * C2 * spinM2 a Φ)) with hcase | hcase
      · have hρ1 : ρ = 1 := min_eq_left hcase
        rw [hρ1, one_pow, one_mul] at hbox2
        have hexp_le : Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)) ≤
            Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|)) :=
          Real.exp_le_exp.mpr (by
            have : 0 ≤ π * Real.sqrt a * (|r.1| + |r.2|) := by positivity
            linarith)
        calc h ≤ A1 * spinM2 a Φ * Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)) := hbox2
          _ ≤ C3 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|)) := by
              have hA1 : A1 ≤ C3 := le_max_left _ _
              gcongr
      · have hρ2 : ρ = h / (4 * C2 * spinM2 a Φ) := min_eq_right hcase.le
        rw [hρ2] at hbox2
        have hcube : h ^ 3 ≤
            (A2 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|))) ^ 3 := by
          have h1 : (h / (4 * C2 * spinM2 a Φ)) ^ 2 * h = h ^ 3 / (16 * C2 ^ 2 * spinM2 a Φ ^ 2) := by
            ring
          rw [h1, div_le_iff₀ (by positivity)] at hbox2
          have hA2_cube : A2 ^ 3 = 32 * C1 * C2 ^ 2 * Real.exp (π * Real.sqrt a) := by
            dsimp [A2]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          have hexp_cube : Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|)) ^ 3 =
              Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have hrhs : (A2 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|))) ^ 3 =
              2 * C1 * Real.exp (π * Real.sqrt a) * spinM2 a Φ *
                Real.exp (-(π / 2) * Real.sqrt a * (|r.1| + |r.2|)) *
                (16 * C2 ^ 2 * spinM2 a Φ ^ 2) := by
            rw [mul_pow, mul_pow, hA2_cube, hexp_cube]; ring
          linarith
        have hle_A2 : h ≤ A2 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|)) := by
          by_contra hlt
          push Not at hlt
          have hnn : 0 ≤ A2 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|)) := by
            dsimp [A2]; positivity
          have : (A2 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a * (|r.1| + |r.2|))) ^ 3 < h ^ 3 :=
            pow_lt_pow_left₀ hlt hnn (by norm_num)
          linarith
        have hA2 : A2 ≤ C3 := le_max_right _ _
        exact hle_A2.trans (by gcongr)

/-! ### Part 2: Narain exponential lattice sum and `B_eff` bound -/

lemma tsum_exp_neg_abs_int_le {β : ℝ} (hβ : 0 < β) :
    (∑' n : ℤ, ENNReal.ofReal (Real.exp (-β * |(n : ℝ)|))) ≤
      ENNReal.ofReal (2 * (1 + 1 / β)) := by
  have he : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m : β / (1 + β) ≤ 1 - Real.exp (-β) := by
    have h1 : 1 + β ≤ Real.exp β := by linarith [Real.add_one_le_exp β]
    have h2 : Real.exp (-β) ≤ 1 / (1 + β) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) h1
    have h3 : 1 - 1 / (1 + β) = β / (1 + β) := by field_simp [(by linarith : 1 + β ≠ 0)]; ring
    linarith
  have hgeom_sum : (∑' n : ℕ, ENNReal.ofReal (Real.exp (-β * (n : ℝ)))) =
      ENNReal.ofReal ((1 - Real.exp (-β))⁻¹) := by
    have h1 : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-β * (n : ℝ))) = (ENNReal.ofReal (Real.exp (-β))) ^ n := by
      intro n
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; ring
    simp_rw [h1]
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
      ← ENNReal.ofReal_inv_of_pos (by linarith)]
  have hZ_le : (∑' n : ℤ, ENNReal.ofReal (Real.exp (-β * |(n : ℝ)|))) ≤
      2 * ∑' n : ℕ, ENNReal.ofReal (Real.exp (-β * (n : ℝ))) := by
    have h := ennreal_tsum_int_le_two_mul_nat
      (fun n : ℤ => ENNReal.ofReal (Real.exp (-β * |(n : ℝ)|)))
      (fun n => by push_cast; rw [abs_neg])
    refine h.trans_eq ?_
    congr 1; congr 1; ext n; push_cast; rw [abs_of_nonneg (Nat.cast_nonneg n)]
  calc (∑' n : ℤ, ENNReal.ofReal (Real.exp (-β * |(n : ℝ)|)))
      ≤ 2 * ENNReal.ofReal ((1 - Real.exp (-β))⁻¹) := by rw [← hgeom_sum]; exact hZ_le
    _ = ENNReal.ofReal (2 * (1 - Real.exp (-β))⁻¹) := by
        have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal (2 * (1 + 1 / β)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : (1 - Real.exp (-β))⁻¹ ≤ (β / (1 + β))⁻¹ :=
          inv_anti₀ (by positivity) h1m
        have heq : (β / (1 + β))⁻¹ = 1 + 1 / β := by field_simp [hβ.ne']; ring
        linarith

lemma narain_exp_sum_le {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    (∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp (-α *
      (Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2))))) ≤
      ENNReal.ofReal ((8 * (max 1 (2 / α)) ^ 2 / 14) * (14 * (R + 1 / R))) := by
  have hpt : ∀ mw : ℤ × ℤ,
      Real.exp (-α * (Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2))) ≤
        Real.exp (-(α / R) * |(mw.1 : ℝ)|) * Real.exp (-(α * R / 2) * |(mw.2 : ℝ)|) := by
    intro mw
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hE : (narVec R mw).1 + (narVec R mw).2 = ((mw.1 : ℝ) / R) ^ 2 + ((mw.2 : ℝ) * R / 2) ^ 2 :=
      narTL_add_narTR R mw.1 mw.2
    have htL : 0 ≤ (narVec R mw).1 := by unfold narVec narTL; positivity
    have htR : 0 ≤ (narVec R mw).2 := by unfold narVec narTR; positivity
    have hsq1 : (|(mw.1 : ℝ)| / R + |(mw.2 : ℝ)| * R / 2) ^ 2 ≤
        (Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2)) ^ 2 := by
      have h1 : (|(mw.1 : ℝ)| / R + |(mw.2 : ℝ)| * R / 2) ^ 2 ≤
          2 * (((mw.1 : ℝ) / R) ^ 2 + ((mw.2 : ℝ) * R / 2) ^ 2) := by
        have hsqa : (|(mw.1 : ℝ)| / R) ^ 2 = ((mw.1 : ℝ) / R) ^ 2 := by rw [div_pow, sq_abs, div_pow]
        have hsqb : (|(mw.2 : ℝ)| * R / 2) ^ 2 = ((mw.2 : ℝ) * R / 2) ^ 2 := by
          rw [div_pow, mul_pow, sq_abs, div_pow, mul_pow]
        nlinarith [sq_nonneg (|(mw.1 : ℝ)| / R - |(mw.2 : ℝ)| * R / 2)]
      have h2 : 2 * ((narVec R mw).1 + (narVec R mw).2) ≤
          (Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2)) ^ 2 := by
        have hs1 : Real.sqrt (2 * (narVec R mw).1) ^ 2 = 2 * (narVec R mw).1 := Real.sq_sqrt (by linarith)
        have hs2 : Real.sqrt (2 * (narVec R mw).2) ^ 2 = 2 * (narVec R mw).2 := Real.sq_sqrt (by linarith)
        have hnn : 0 ≤ Real.sqrt (2 * (narVec R mw).1) * Real.sqrt (2 * (narVec R mw).2) := by positivity
        nlinarith
      linarith
    have hlin : |(mw.1 : ℝ)| / R + |(mw.2 : ℝ)| * R / 2 ≤
        Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2) := by
      have hnn1 : 0 ≤ |(mw.1 : ℝ)| / R + |(mw.2 : ℝ)| * R / 2 := by positivity
      have hnn2 : 0 ≤ Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlin hα.le
    linarith [show -(α / R) * |(mw.1 : ℝ)| + -(α * R / 2) * |(mw.2 : ℝ)| =
      -(α * (|(mw.1 : ℝ)| / R + |(mw.2 : ℝ)| * R / 2)) by ring]
  calc (∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp (-α *
          (Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2)))))
      ≤ ∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(α / R) * |(mw.1 : ℝ)|)) *
          ENNReal.ofReal (Real.exp (-(α * R / 2) * |(mw.2 : ℝ)|)) := by
        refine tsum_le_tsum fun mw => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (hpt mw)
    _ = (∑' m : ℤ, ENNReal.ofReal (Real.exp (-(α / R) * |(m : ℝ)|))) *
          (∑' w : ℤ, ENNReal.ofReal (Real.exp (-(α * R / 2) * |(w : ℝ)|))) := by
        rw [tsum_prod']
        dsimp only
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal (2 * (1 + 1 / (α / R))) * ENNReal.ofReal (2 * (1 + 1 / (α * R / 2))) :=
        mul_le_mul' (tsum_exp_neg_abs_int_le (by positivity))
          (tsum_exp_neg_abs_int_le (by positivity))
    _ = ENNReal.ofReal ((2 * (1 + R / α)) * (2 * (1 + 2 / (α * R)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hα.ne', hR.ne']
    _ ≤ ENNReal.ofReal ((8 * (max 1 (2 / α)) ^ 2 / 14) * (14 * (R + 1 / R))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        set c := max (1 : ℝ) (2 / α)
        have hc1 : 1 ≤ c := le_max_left _ _
        have hc2 : 2 / α ≤ c := le_max_right _ _
        have hc_inv : 1 / α ≤ c := le_trans (by gcongr; norm_num) hc2
        have h1 : 1 + R / α ≤ c * (1 + R) := by
          have : R / α ≤ c * R := by
            rw [show R / α = (1 / α) * R by ring]
            exact mul_le_mul_of_nonneg_right hc_inv hR.le
          linarith
        have h2 : 1 + 2 / (α * R) ≤ c * (1 + 1 / R) := by
          have : 2 / (α * R) ≤ c * (1 / R) := by
            rw [show 2 / (α * R) = (2 / α) * (1 / R) by ring]
            exact mul_le_mul_of_nonneg_right hc2 (by positivity)
          linarith
        have hprod1 : (2 * (1 + R / α)) * (2 * (1 + 2 / (α * R))) ≤
            4 * c ^ 2 * ((1 + R) * (1 + 1 / R)) := by
          have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
          nlinarith
        have hamgm : (1 + R) * (1 + 1 / R) ≤ 2 * (R + 1 / R) := by
          have hsq : 0 ≤ (R - 1) ^ 2 / R := by positivity
          have heq : 2 * (R + 1 / R) - (1 + R) * (1 + 1 / R) = (R - 1) ^ 2 / R := by
            field_simp [hR.ne']; ring
          linarith
        have hmul2 : 4 * c ^ 2 * ((1 + R) * (1 + 1 / R)) ≤ 4 * c ^ 2 * (2 * (R + 1 / R)) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
        linarith [show (8 * c ^ 2 / 14) * (14 * (R + 1 / R)) = 4 * c ^ 2 * (2 * (R + 1 / R)) by ring]

/-- **`B_eff` half of `spinnotes:L0b`(1) (`eq:L0b`)**:
for every `a ≥ 2`, there exists `C₄ > 0` depending only on `a` such that for every
`Φ ∈ SpinTestClass a`, `spinEvalT Φ` is `narainBeff a`-integrable and
`∫ p, |spinEvalT Φ p| ∂(narainBeff a) ≤ C₄ * spinM2 a Φ`. -/
theorem beff_trace_bound {a : ℝ} (ha : 2 ≤ a) :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      Integrable (spinEvalT Φ) (narainBeff a) ∧
      Integrable (fun p : ℝ × ℝ => |spinEvalT Φ p|) (narainBeff a) ∧
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(narainBeff a) ≤ C4 * spinM2 a Φ := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  obtain ⟨C3, hC3_pos, hL0c⟩ := spinTestClass_exp_decay ha
  let α : ℝ := (π / 6) * Real.sqrt a
  have hα : 0 < α := by dsimp [α]; positivity
  let Wint : ENNReal := ∫⁻ R in Ioi (0 : ℝ), Wfun R * ENNReal.ofReal (gSing R)
  have hWfin : Wint ≠ ⊤ := lintegral_W_gSing_lt_top.ne
  let K_nar : ℝ := 8 * (max 1 (2 / α)) ^ 2 / 14
  let C4 : ℝ := C3 * (2 * lamA a * K_nar * Wint.toReal + 2)
  have hC4_pos : 0 < C4 := by
    dsimp [C4]
    have h1 : 0 ≤ 2 * lamA a * K_nar * Wint.toReal := by
      have := lamA_pos a
      have := ENNReal.toReal_nonneg (a := Wint)
      dsimp [K_nar]; positivity
    nlinarith
  refine ⟨C4, hC4_pos, fun {Φ} hΦ => ?_⟩
  have hM2_nn : 0 ≤ spinM2 a Φ := spinM2_nonneg ha Φ
  have hEval_cont : Continuous (spinEvalT Φ) := by
    unfold spinEvalT
    exact hΦ.cont.comp ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)))
  have hEval_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |spinEvalT Φ p|) :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp hEval_cont.measurable)
  -- Bound `∫⁻ |spinEvalT Φ| ∂(narainB a)`
  have hB_le : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(narainB a) ≤
      ENNReal.ofReal (C3 * (2 * lamA a * K_nar * Wint.toReal) * spinM2 a Φ) := by
    rw [lintegral_narainB a hEval_meas]
    have hinner : ∫⁻ R in Ioi (0 : ℝ),
        (∑' mw : ℤ × ℤ, ENNReal.ofReal |spinEvalT Φ (narVec R mw)|) * ENNReal.ofReal (gSing R) ≤
        ENNReal.ofReal (C3 * spinM2 a Φ * K_nar) * Wint := by
      calc ∫⁻ R in Ioi (0 : ℝ),
            (∑' mw : ℤ × ℤ, ENNReal.ofReal |spinEvalT Φ (narVec R mw)|) * ENNReal.ofReal (gSing R)
          ≤ ∫⁻ R in Ioi (0 : ℝ),
              (ENNReal.ofReal (C3 * spinM2 a Φ * K_nar) * Wfun R) * ENNReal.ofReal (gSing R) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
            have hR0 : 0 < R := hR
            gcongr
            calc ∑' mw : ℤ × ℤ, ENNReal.ofReal |spinEvalT Φ (narVec R mw)|
                ≤ ∑' mw : ℤ × ℤ, ENNReal.ofReal (C3 * spinM2 a Φ) *
                    ENNReal.ofReal (Real.exp (-α * (Real.sqrt (2 * (narVec R mw).1) +
                      Real.sqrt (2 * (narVec R mw).2)))) := by
                  refine tsum_le_tsum fun mw => ?_
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have h1 := hL0c hΦ (Real.sqrt (2 * (narVec R mw).1), Real.sqrt (2 * (narVec R mw).2))
                  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at h1
                  simpa [spinEvalT, α] using h1
              _ = ENNReal.ofReal (C3 * spinM2 a Φ) *
                    ∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp (-α *
                      (Real.sqrt (2 * (narVec R mw).1) + Real.sqrt (2 * (narVec R mw).2)))) := by
                  rw [ENNReal.tsum_mul_left]
              _ ≤ ENNReal.ofReal (C3 * spinM2 a Φ) *
                    ENNReal.ofReal (K_nar * (14 * (R + 1 / R))) := by
                  gcongr; exact narain_exp_sum_le hα hR0
              _ = ENNReal.ofReal (C3 * spinM2 a Φ * K_nar) * Wfun R := by
                  unfold Wfun
                  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K_nar),
                    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (C3 * spinM2 a Φ * K_nar) * Wint := by
            dsimp only [Wint]
            simp_rw [mul_assoc]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc ENNReal.ofReal (2 * lamA a) *
          ∫⁻ R in Ioi (0 : ℝ),
            (∑' mw : ℤ × ℤ, ENNReal.ofReal |spinEvalT Φ (narVec R mw)|) * ENNReal.ofReal (gSing R)
        ≤ ENNReal.ofReal (2 * lamA a) * (ENNReal.ofReal (C3 * spinM2 a Φ * K_nar) * Wint) := by
          gcongr
      _ = ENNReal.ofReal (C3 * (2 * lamA a * K_nar * Wint.toReal) * spinM2 a Φ) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hWfin]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C3 * spinM2 a Φ * K_nar),
            ← ENNReal.ofReal_mul (by have := lamA_pos a; positivity)]
          congr 1; ring
  -- Combine `B_eff ≤ B + δ_{(1,0)} + δ_{(0,1)}`
  have hBeff_le : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(narainBeff a) ≤
      ENNReal.ofReal (C4 * spinM2 a Φ) := by
    unfold narainBeff
    rw [lintegral_add_measure, lintegral_add_measure,
      lintegral_dirac' _ hEval_meas, lintegral_dirac' _ hEval_meas]
    have hsub : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(narainB a - Measure.dirac (0, 0)) ≤
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(narainB a) :=
      lintegral_mono' Measure.sub_le le_rfl
    have hatom : ∀ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ≤ ENNReal.ofReal (C3 * spinM2 a Φ) := by
      intro p
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hL0c hΦ (Real.sqrt (2 * p.1), Real.sqrt (2 * p.2))
      have hexp : Real.exp (-(π / 6) * Real.sqrt a * (|Real.sqrt (2 * p.1)| + |Real.sqrt (2 * p.2)|)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have hnn : 0 ≤ (π / 6) * Real.sqrt a * (|Real.sqrt (2 * p.1)| + |Real.sqrt (2 * p.2)|) := by
            positivity
          linarith)
      calc |spinEvalT Φ p|
          ≤ C3 * spinM2 a Φ * Real.exp (-(π / 6) * Real.sqrt a *
              (|Real.sqrt (2 * p.1)| + |Real.sqrt (2 * p.2)|)) := h1
        _ ≤ C3 * spinM2 a Φ * 1 := by gcongr
        _ = C3 * spinM2 a Φ := mul_one _
    calc (∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(narainB a - Measure.dirac (0, 0))) +
          ENNReal.ofReal |spinEvalT Φ (1, 0)| + ENNReal.ofReal |spinEvalT Φ (0, 1)|
        ≤ ENNReal.ofReal (C3 * (2 * lamA a * K_nar * Wint.toReal) * spinM2 a Φ) +
            ENNReal.ofReal (C3 * spinM2 a Φ) + ENNReal.ofReal (C3 * spinM2 a Φ) :=
          add_le_add (add_le_add (hsub.trans hB_le) (hatom (1, 0))) (hatom (0, 1))
      _ = ENNReal.ofReal (C4 * spinM2 a Φ) := by
          have h1 : 0 ≤ C3 * (2 * lamA a * K_nar * Wint.toReal) * spinM2 a Φ := by
            have := lamA_pos a; have := ENNReal.toReal_nonneg (a := Wint); dsimp [K_nar]; positivity
          have h2 : 0 ≤ C3 * spinM2 a Φ := by positivity
          rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h2]
          congr 1; dsimp [C4]; ring
  have hfin : ∫⁻ p : ℝ × ℝ, ‖spinEvalT Φ p‖ₑ ∂(narainBeff a) < ⊤ := by
    have heq : (fun p : ℝ × ℝ => ‖spinEvalT Φ p‖ₑ) = fun p => ENNReal.ofReal |spinEvalT Φ p| := by
      ext p; rw [Real.eNorm_eq_ofReal_abs]
    rw [heq]
    exact hBeff_le.trans_lt ENNReal.ofReal_lt_top
  have hint_eval : Integrable (spinEvalT Φ) (narainBeff a) :=
    ⟨hEval_cont.aestronglyMeasurable, hfin⟩
  have hint_abs : Integrable (fun p : ℝ × ℝ => |spinEvalT Φ p|) (narainBeff a) := hint_eval.abs
  refine ⟨hint_eval, hint_abs, ?_⟩
  have hboch : ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(narainBeff a)) ≤
      ENNReal.ofReal (C4 * spinM2 a Φ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ => abs_nonneg _)]
    exact hBeff_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC4_pos.le hM2_nn)).mp hboch

/-! ### Part 3: Combined Lemma L.0b(1) (`eq:L0b`) -/

/-- The positive majorant measure `μ_+ = ν_V + B_eff` (`spinnotes:L2`(2), `spinnotes:L0b`(1)). -/
noncomputable def muPlus (a : ℝ) : Measure (ℝ × ℝ) :=
  nuV a + narainBeff a

theorem muPlus_omega (a : ℝ) : muPlus a narOmegaᶜ = 0 := by
  unfold muPlus
  simp [nuV_omega a, narainBeff_omega]

/-- **Lemma L.0b(1) (`spinnotes:L0b`, `eq:L0b`)**:
for every `a ≥ 2` (in particular every `c = 12a + 1 ≥ 40`), there exists `C_a > 0` depending only on
`a` such that for every `Φ ∈ SpinTestClass a`, `spinEvalT Φ` is `muPlus a`-integrable and
`∫ p, |spinEvalT Φ p| ∂(nuV a + narainBeff a) ≤ C_a * spinM2 a Φ`. -/
theorem spinZ_L0b_part1 {a : ℝ} (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      Integrable (spinEvalT Φ) (muPlus a) ∧
      Integrable (fun p : ℝ × ℝ => |spinEvalT Φ p|) (muPlus a) ∧
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤ C * spinM2 a Φ := by
  obtain ⟨C1, hC1, hnu⟩ := nuV_trace_bound ha
  obtain ⟨C2, hC2, hbe⟩ := beff_trace_bound ha
  refine ⟨C1 + C2, by linarith, fun {Φ} hΦ => ?_⟩
  obtain ⟨hnu_i, hnu_ai, hnu_le⟩ := hnu hΦ
  obtain ⟨hbe_i, hbe_ai, hbe_le⟩ := hbe hΦ
  have hi : Integrable (spinEvalT Φ) (muPlus a) := hnu_i.add_measure hbe_i
  have hai : Integrable (fun p : ℝ × ℝ => |spinEvalT Φ p|) (muPlus a) := hnu_ai.add_measure hbe_ai
  refine ⟨hi, hai, ?_⟩
  unfold muPlus
  rw [integral_add_measure hnu_ai hbe_ai]
  linarith

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinTestClass_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinTestClass_exp_decay

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.beff_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.beff_trace_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L0b_part1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L0b_part1

end FormalResearch.ModularBootstrap.Spin.SpinZ
