/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdTheta0

/-!
# Macroscopic band `fct:warp-asymp` (3): elementary real-analysis helpers for the cancellation estimate

`pdiv_le_one`: `t^p / s^q ≤ 1` for `0 < t ≤ s`, `t ≤ 1`, `q ≤ p`.  `mvt_iter`: derivative bound `⇒` increment bound for `iteratedDeriv`.
`cross_alg`: `|a/M - b/N| ≤ |a||N - M|/(M N) + |a - b|/N`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat

namespace FormalResearch.SignUncertainty

lemma pdiv_le_one {t s : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) {p q : ℕ} (h : q ≤ p) :
    t ^ p / s ^ q ≤ 2 ^ q := by
  have hs : 0 < s := by linarith only [ht, hts]
  rw [div_le_iff₀ (by positivity)]
  calc t ^ p ≤ t ^ q := pow_le_pow_of_le_one ht.le ht1 h
    _ ≤ (2 * s) ^ q := pow_le_pow_left₀ ht.le hts q
    _ = 2 ^ q * s ^ q := by rw [mul_pow]

lemma mvt_iter {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) {a b Λ : ℝ} (hab : a ≤ b)
    (hΛ : ∀ x ∈ Icc a b, |iteratedDeriv (j + 1) f x| ≤ Λ) :
    |iteratedDeriv j f b - iteratedDeriv j f a| ≤ Λ * (b - a) := by
  have hcd : ContDiff ℝ ∞ (iteratedDeriv j f) := FormalResearch.SignUncertainty.FctMoment.contDiff_iteratedDeriv_infty hf j
  have hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv j f) x := fun x _ =>
    hcd.differentiable (by simp) x
  have hder : ∀ x ∈ Icc a b, ‖deriv (iteratedDeriv j f) x‖ ≤ Λ := by
    intro x hx
    have := hΛ x hx
    rw [iteratedDeriv_succ] at this
    simpa [Real.norm_eq_abs] using this
  have := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder (convex_Icc a b)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at this
  exact this

lemma mvt_iter2 {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) {x y lo hi Λ : ℝ}
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hΛ : ∀ z ∈ Icc lo hi, |iteratedDeriv (j + 1) f z| ≤ Λ) :
    |iteratedDeriv j f x - iteratedDeriv j f y| ≤ Λ * |x - y| := by
  rcases le_total x y with h | h
  · have := mvt_iter hf j h (fun z hz => hΛ z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)
    rw [abs_sub_comm (iteratedDeriv j f x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact this
  · have := mvt_iter hf j h (fun z hz => hΛ z ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact this

lemma invpow_win {s z : ℝ} (hs : 0 < s) (hz : 3 * s / 4 ≤ z) (k : ℕ) :
    (z ^ k)⁻¹ ≤ (4 / 3) ^ k * (s ^ k)⁻¹ := by
  have h1 : z⁻¹ ≤ (4 / 3) * s⁻¹ := by
    have := inv_anti₀ (by positivity : 0 < 3 * s / 4) hz
    calc z⁻¹ ≤ (3 * s / 4)⁻¹ := this
      _ = (4 / 3) * s⁻¹ := by field_simp
  rw [← inv_pow, ← inv_pow, ← mul_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hz, show 0 < 3 * s / 4 by positivity])) h1 k

lemma cross_alg {a b M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    |a / M - b / N| ≤ |a| * |N - M| / (M * N) + |a - b| / N := by
  have e : a / M - b / N = a * (N - M) / (M * N) + (a - b) / N := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos (mul_pos hM hN), abs_of_pos hN]

/-- Monomial comparison: `t⁴ (s² + t²/s) ≤ 9 t³ s²` for `0 < t ≤ 2 s`, `t ≤ 1`. -/
lemma mono1 {t s : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) :
    t ^ 4 * (s ^ 2 + t ^ 2 / s) ≤ 9 * t ^ 3 * s ^ 2 := by
  have hs : 0 < s := by linarith only [ht, hts]
  have a1 : t ^ 4 * s ^ 2 ≤ t ^ 3 * s ^ 2 := by
    have : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have a2 : t ^ 4 * (t ^ 2 / s) ≤ 8 * t ^ 3 * s ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    have : t ^ 3 ≤ 8 * s ^ 3 := by nlinarith only [pow_le_pow_left₀ ht.le hts 3]
    nlinarith [pow_pos ht 3, mul_le_mul_of_nonneg_left this (pow_pos ht 3).le]
  nlinarith only [a1, a2]

/-- Monomial comparison: `t⁴ (s + t²/s²) ≤ 9 t³ s` for `0 < t ≤ 2 s`, `t ≤ 1`. -/
lemma mono2 {t s : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) :
    t ^ 4 * (s + t ^ 2 / s ^ 2) ≤ 9 * t ^ 3 * s := by
  have hs : 0 < s := by linarith only [ht, hts]
  have a1 : t ^ 4 * s ≤ t ^ 3 * s := by
    have : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this hs.le
  have a2 : t ^ 4 * (t ^ 2 / s ^ 2) ≤ 8 * t ^ 3 * s := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : t ^ 3 ≤ 8 * s ^ 3 := by nlinarith only [pow_le_pow_left₀ ht.le hts 3]
    nlinarith [pow_pos ht 3, mul_le_mul_of_nonneg_left this (pow_pos ht 3).le]
  nlinarith only [a1, a2]

/-- Relative size of `pp = u - M`. -/
lemma rel_small1 {t s M pp m0 C1 : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) (hm0 : 0 < m0)
    (hC1 : 0 ≤ C1) (hM : m0 * s ^ 2 ≤ M) (hpp : |pp| ≤ C1 * t ^ 4 * (s ^ 2 + t ^ 2 / s)) :
    |pp / M| ≤ 9 * C1 / m0 * t ^ 3 := by
  have hs : 0 < s := by linarith only [ht, hts]
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  refine hpp.trans ?_
  have := mul_le_mul_of_nonneg_left (mono1 ht hts ht1) hC1
  have h2 : 9 * C1 / m0 * t ^ 3 * (m0 * s ^ 2) = 9 * C1 * t ^ 3 * s ^ 2 := by field_simp
  have h3 : 9 * C1 / m0 * t ^ 3 * (m0 * s ^ 2) ≤ 9 * C1 / m0 * t ^ 3 * M :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  nlinarith only [this, h2, h3]

/-- Relative size of `qq = R' - M'`. -/
lemma rel_small2 {t s M' qq m0 C1 : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) (hm0 : 0 < m0)
    (hC1 : 0 ≤ C1) (hM : m0 * s ≤ M') (hqq : |qq| ≤ C1 * t ^ 4 * (s + t ^ 2 / s ^ 2)) :
    |qq / M'| ≤ 9 * C1 / m0 * t ^ 3 := by
  have hs : 0 < s := by linarith only [ht, hts]
  have hM0 : 0 < M' := lt_of_lt_of_le (by positivity) hM
  rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  refine hqq.trans ?_
  have := mul_le_mul_of_nonneg_left (mono2 ht hts ht1) hC1
  have h2 : 9 * C1 / m0 * t ^ 3 * (m0 * s) = 9 * C1 * t ^ 3 * s := by field_simp
  have h3 : 9 * C1 / m0 * t ^ 3 * (m0 * s) ≤ 9 * C1 / m0 * t ^ 3 * M' :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  nlinarith only [this, h2, h3]

lemma cross_gen {a b M N μ Aa E Ab : ℝ} (hμ : 0 < μ) (hM : μ ≤ M) (hN : M / 2 ≤ N)
    (ha : |a| ≤ Aa) (hE : |N - M| ≤ E) (hab : |a - b| ≤ Ab) :
    |a / M - b / N| ≤ 2 * Aa * E / μ ^ 2 + 2 * Ab / μ := by
  have hM0 : 0 < M := lt_of_lt_of_le hμ hM
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine (cross_alg hM0 hN0).trans ?_
  have hMN : μ ^ 2 / 2 ≤ M * N := by nlinarith [mul_le_mul hM hN (by positivity) hM0.le]
  have hAa : 0 ≤ Aa := (abs_nonneg _).trans ha
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have t1 : |a| * |N - M| / (M * N) ≤ 2 * Aa * E / μ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul ha hE (abs_nonneg _) hAa
    nlinarith [mul_le_mul_of_nonneg_left hMN (mul_nonneg hAa hE0), this, hAa, hE0]
  have t2 : |a - b| / N ≤ 2 * Ab / μ := by
    have hAb : 0 ≤ Ab := (abs_nonneg _).trans hab
    rw [div_le_div_iff₀ hN0 hμ]
    nlinarith [mul_le_mul hab hM (by positivity) hAb, mul_le_mul_of_nonneg_left hN hAb, abs_nonneg (a - b)]
  linarith only [t1, t2]

/-- Cross term of the first bracket. -/
lemma cross1 {t s M u a b d m0 A C1 : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) (hm0 : 0 < m0)
    (hA : 0 ≤ A) (hC1 : 0 ≤ C1) (hM : m0 * s ^ 2 ≤ M) (hu : M / 2 ≤ u)
    (hdu : |u - M| ≤ C1 * t ^ 4 * (s ^ 2 + t ^ 2 / s)) (ha : |a| ≤ A * t ^ 2 / s)
    (hab : |a - b| ≤ A * t ^ 2 / s ^ 2 * d) (hd : d ≤ C1 * t ^ 4 * (s + t ^ 2 / s ^ 2)) :
    |a / M - b / u| ≤ 144 * A * C1 / m0 ^ 2 + 144 * A * C1 / m0 := by
  have hs : 0 < s := by linarith only [ht, hts]
  have m1 := mono1 ht hts ht1
  have m2 := mono2 ht hts ht1
  have hE : |u - M| ≤ 9 * C1 * t ^ 3 * s ^ 2 := by
    refine hdu.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left m1 hC1]
  have hd' : d ≤ 9 * C1 * t ^ 3 * s := by
    refine hd.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left m2 hC1]
  have hAb : |a - b| ≤ 9 * A * C1 * t ^ 5 / s := by
    refine hab.trans ?_
    have : A * t ^ 2 / s ^ 2 * d ≤ A * t ^ 2 / s ^ 2 * (9 * C1 * t ^ 3 * s) :=
      mul_le_mul_of_nonneg_left hd' (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  have key := cross_gen (a := a) (b := b) (M := M) (N := u) (μ := m0 * s ^ 2) (by positivity) hM hu ha hE hAb
  have hp : t ^ 5 / s ^ 3 ≤ 8 := by
    have := pdiv_le_one ht hts ht1 (p := 5) (q := 3) (by norm_num)
    norm_num at this; exact this
  have e1 : 2 * (A * t ^ 2 / s) * (9 * C1 * t ^ 3 * s ^ 2) / (m0 * s ^ 2) ^ 2 = 18 * A * C1 / m0 ^ 2 * (t ^ 5 / s ^ 3) := by
    field_simp; ring
  have e2 : 2 * (9 * A * C1 * t ^ 5 / s) / (m0 * s ^ 2) = 18 * A * C1 / m0 * (t ^ 5 / s ^ 3) := by
    field_simp; ring
  rw [e1, e2] at key
  have c1 : 18 * A * C1 / m0 ^ 2 * (t ^ 5 / s ^ 3) ≤ 144 * A * C1 / m0 ^ 2 := by
    have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 18 * A * C1 / m0 ^ 2)
    linarith only [this, show 18 * A * C1 / m0 ^ 2 * 8 = 144 * A * C1 / m0 ^ 2 by ring]
  have c2 : 18 * A * C1 / m0 * (t ^ 5 / s ^ 3) ≤ 144 * A * C1 / m0 := by
    have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 18 * A * C1 / m0)
    linarith only [this, show 18 * A * C1 / m0 * 8 = 144 * A * C1 / m0 by ring]
  linarith only [key, c1, c2]

/-- Cross term of the second bracket. -/
lemma cross2 {t s M u a b d m0 A C1 L : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) (hm0 : 0 < m0)
    (hA : 0 ≤ A) (hC1 : 0 ≤ C1) (hL : 0 ≤ L) (hM : m0 * s ≤ M) (hu : M / 2 ≤ u)
    (hdu : |u - M| ≤ L * d) (ha : |a| ≤ A * t ^ 2 / s ^ 2)
    (hab : |a - b| ≤ A * t ^ 2 / s ^ 3 * d) (hd : d ≤ C1 * t ^ 4 * (s + t ^ 2 / s ^ 2)) :
    |a / M - b / u| ≤ 144 * A * L * C1 / m0 ^ 2 + 144 * A * C1 / m0 := by
  have hs : 0 < s := by linarith only [ht, hts]
  have m2 := mono2 ht hts ht1
  have hd' : d ≤ 9 * C1 * t ^ 3 * s := by
    refine hd.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left m2 hC1]
  have hE : |u - M| ≤ L * (9 * C1 * t ^ 3 * s) := hdu.trans (mul_le_mul_of_nonneg_left hd' hL)
  have hAb : |a - b| ≤ 9 * A * C1 * t ^ 5 / s ^ 2 := by
    refine hab.trans ?_
    have : A * t ^ 2 / s ^ 3 * d ≤ A * t ^ 2 / s ^ 3 * (9 * C1 * t ^ 3 * s) :=
      mul_le_mul_of_nonneg_left hd' (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  have key := cross_gen (a := a) (b := b) (M := M) (N := u) (μ := m0 * s) (by positivity) hM hu ha hE hAb
  have hp : t ^ 5 / s ^ 3 ≤ 8 := by
    have := pdiv_le_one ht hts ht1 (p := 5) (q := 3) (by norm_num)
    norm_num at this; exact this
  have e1 : 2 * (A * t ^ 2 / s ^ 2) * (L * (9 * C1 * t ^ 3 * s)) / (m0 * s) ^ 2 =
      18 * A * L * C1 / m0 ^ 2 * (t ^ 5 / s ^ 3) := by
    field_simp; ring
  have e2 : 2 * (9 * A * C1 * t ^ 5 / s ^ 2) / (m0 * s) = 18 * A * C1 / m0 * (t ^ 5 / s ^ 3) := by
    field_simp; ring
  rw [e1, e2] at key
  have c1 : 18 * A * L * C1 / m0 ^ 2 * (t ^ 5 / s ^ 3) ≤ 144 * A * L * C1 / m0 ^ 2 := by
    have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 18 * A * L * C1 / m0 ^ 2)
    linarith only [this, show 18 * A * L * C1 / m0 ^ 2 * 8 = 144 * A * L * C1 / m0 ^ 2 by ring]
  have c2 : 18 * A * C1 / m0 * (t ^ 5 / s ^ 3) ≤ 144 * A * C1 / m0 := by
    have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 18 * A * C1 / m0)
    linarith only [this, show 18 * A * C1 / m0 * 8 = 144 * A * C1 / m0 by ring]
  linarith only [key, c1, c2]

lemma xbound1 {t s p1 B1 w1 M m0 Bs Aw : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) (hm0 : 0 < m0)
    (hBs : 0 ≤ Bs) (hAw : 0 ≤ Aw) (hM : m0 * s ^ 2 ≤ M) (hp1 : |p1| ≤ Bs * s ^ 2) (hB1 : |B1| ≤ t ^ 4 / 12)
    (hw1 : |w1| ≤ Aw * t ^ 3 / s) : |(p1 - B1 - w1) / M| ≤ (Bs + 1 / 3 + 8 * Aw) / m0 := by
  have hs : 0 < s := by linarith only [ht, hts]
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  have h4 : t ^ 4 ≤ 4 * s ^ 2 := by
    calc t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
      _ ≤ 4 * s ^ 2 := by nlinarith only [pow_le_pow_left₀ ht.le hts 2]
  have h3 : t ^ 3 / s ≤ 8 * s ^ 2 := by
    rw [div_le_iff₀ hs]
    nlinarith [pow_le_pow_left₀ ht.le hts 3]
  have hw : Aw * t ^ 3 / s ≤ Aw * (8 * s ^ 2) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 hAw
  have hnum : |p1 - B1 - w1| ≤ (Bs + 1 / 3 + 8 * Aw) * s ^ 2 := by
    have := abs_sub (p1 - B1) w1
    have := abs_sub p1 B1
    nlinarith only [‹|p1 - B1| ≤ |p1| + |B1|›, ‹|p1 - B1 - w1| ≤ |p1 - B1| + |w1|›, hp1, hB1, hw1, h4, hw]
  refine hnum.trans ?_
  have : (Bs + 1 / 3 + 8 * Aw) / m0 * (m0 * s ^ 2) = (Bs + 1 / 3 + 8 * Aw) * s ^ 2 := by field_simp
  rw [← this]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

lemma xbound2 {t s p2 B2 w2 M' m0 Bs Aw : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) (ht1 : t ≤ 1) (hm0 : 0 < m0)
    (hBs : 0 ≤ Bs) (hAw : 0 ≤ Aw) (hM : m0 * s ≤ M') (hp2 : |p2| ≤ Bs * s) (hB2 : |B2| ≤ t ^ 4 / 6)
    (hw2 : |w2| ≤ Aw * t ^ 3 / s ^ 2) : |(p2 - B2 - w2) / M'| ≤ (Bs + 1 / 3 + 8 * Aw) / m0 := by
  have hs : 0 < s := by linarith only [ht, hts]
  have hM0 : 0 < M' := lt_of_lt_of_le (by positivity) hM
  rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  have h4 : t ^ 4 ≤ 2 * s := by
    calc t ^ 4 ≤ t := pow_le_of_le_one ht.le ht1 (by norm_num)
      _ ≤ 2 * s := hts
  have h3 : t ^ 3 / s ^ 2 ≤ 8 * s := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ ht.le hts 3]
  have hw : Aw * t ^ 3 / s ^ 2 ≤ Aw * (8 * s) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 hAw
  have hnum : |p2 - B2 - w2| ≤ (Bs + 1 / 3 + 8 * Aw) * s := by
    have := abs_sub (p2 - B2) w2
    have := abs_sub p2 B2
    nlinarith only [‹|p2 - B2| ≤ |p2| + |B2|›, ‹|p2 - B2 - w2| ≤ |p2 - B2| + |w2|›, hp2, hB2, hw2, h4, hw]
  refine hnum.trans ?_
  have : (Bs + 1 / 3 + 8 * Aw) / m0 * (m0 * s) = (Bs + 1 / 3 + 8 * Aw) * s := by field_simp
  rw [← this]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- Size of `Δ_curv(τ)`: `Δ = (t⁴/2)(a₂/N' - a₁/u)`, `u = m(τ) ≥ m0 τ²`, `N' = m'(τ) ≥ m0 τ`, `τ ≥ 3t/8`. -/
lemma delta_size {t τ a1 a2 N' u m0 A : ℝ} (ht : 0 < t) (hτ : 3 * t / 8 ≤ τ) (hm0 : 0 < m0) (hA : 0 ≤ A)
    (hN : m0 * τ ≤ N') (hu : m0 * τ ^ 2 ≤ u) (ha1 : |a1| ≤ A * t ^ 2 / τ) (ha2 : |a2| ≤ A * t ^ 2 / τ ^ 2) :
    |t ^ 4 / 2 * (a2 / N' - a1 / u)| ≤ 19 * A / m0 * t ^ 3 := by
  have hτ0 : 0 < τ := by linarith
  have hN0 : 0 < N' := lt_of_lt_of_le (by positivity) hN
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have e1 : |a2 / N'| ≤ A * t ^ 2 / (m0 * τ ^ 3) := by
    rw [abs_div, abs_of_pos hN0, div_le_div_iff₀ hN0 (by positivity)]
    have h1 : |a2| * τ ^ 2 ≤ A * t ^ 2 := by rwa [le_div_iff₀ (by positivity)] at ha2
    have := mul_le_mul h1 hN (by positivity) (by positivity)
    calc |a2| * (m0 * τ ^ 3) = (|a2| * τ ^ 2) * (m0 * τ) := by ring
      _ ≤ _ := this
  have e2 : |a1 / u| ≤ A * t ^ 2 / (m0 * τ ^ 3) := by
    rw [abs_div, abs_of_pos hu0, div_le_div_iff₀ hu0 (by positivity)]
    have h1 : |a1| * τ ≤ A * t ^ 2 := by rwa [le_div_iff₀ hτ0] at ha1
    have := mul_le_mul h1 hu (by positivity) (by positivity)
    calc |a1| * (m0 * τ ^ 3) = (|a1| * τ) * (m0 * τ ^ 2) := by ring
      _ ≤ _ := this
  have h3 : 27 / 512 * t ^ 3 ≤ τ ^ 3 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * t / 8) hτ 3
    nlinarith [this]
  have hc : A * t ^ 2 / (m0 * τ ^ 3) ≤ A * t ^ 2 / (m0 * (27 / 512 * t ^ 3)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left h3 hm0.le
  have e3 : A * t ^ 2 / (m0 * (27 / 512 * t ^ 3)) = 512 / 27 * A / m0 / t := by field_simp
  have hsub := abs_sub (a2 / N') (a1 / u)
  rw [abs_mul, abs_of_pos (by positivity : 0 < t ^ 4 / 2)]
  have h4 : |a2 / N' - a1 / u| ≤ 2 * (512 / 27 * A / m0 / t) := by linarith only [hsub, e1, e2, hc, e3]
  calc t ^ 4 / 2 * |a2 / N' - a1 / u| ≤ t ^ 4 / 2 * (2 * (512 / 27 * A / m0 / t)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 512 / 27 * A / m0 * t ^ 3 := by field_simp
    _ ≤ 19 * A / m0 * t ^ 3 := by
        have : 512 / 27 * A / m0 ≤ 19 * A / m0 := by
          apply div_le_div_of_nonneg_right _ hm0.le; nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)

end FormalResearch.SignUncertainty
