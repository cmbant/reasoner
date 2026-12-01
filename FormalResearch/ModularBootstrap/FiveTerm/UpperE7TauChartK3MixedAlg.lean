module

public import Mathlib

/-!
# FIVE-U package E7, part 103 (K3 mixed, algebra): derivative bounds for `ε N / D`

Generic facts for the mixed chart-kernel bounds `UpperE7TauChartK3Mixed`:

* `k3m_quot`: the quotient rule for `s ↦ ε f s / g s`;
* `k3m_M1`, `k3m_M2`: the first and second derivative of `M = ε (α b - β a) / (a (a + ε b))`, written out pointwise;
* `k3m_bound1`, `k3m_bound2`: the bounds `|M'| ≤ 64 ε (n₁ d₀ + n₀ d₁)` and `|M''| ≤ 512 ε (…)` when `D ≥ 1/8`;
* `k3m_mixed_bounds`: with all twelve building functions bounded by `K` on an open set `U` and `ε K ≤ 1/4`,
  `|M'(y)| ≤ 1024 ε K⁴` and `|M''(y)| ≤ 98304 ε K⁶` for `y ∈ U`.

Class: proved (no hypotheses beyond those stated).
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- Quotient rule for `s ↦ ε f s / g s` at a point where `g x ≠ 0`. -/
lemma k3m_quot {f g : ℝ → ℝ} {ε x f' g' : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hgx : g x ≠ 0) :
    HasDerivAt (fun s => ε * f s / g s) (ε * (f' * g x - f x * g') / (g x) ^ 2) x :=
  ((hf.const_mul ε).div hg hgx).congr_deriv (by ring)

/-- First derivative of `M = ε (α b - β a) / (a (a + ε b))`, pointwise. -/
lemma k3m_M1 {a a1 b b1 α α1 β β1 : ℝ → ℝ} {ε s : ℝ} (ha : HasDerivAt a (a1 s) s)
    (hb : HasDerivAt b (b1 s) s) (hα : HasDerivAt α (α1 s) s) (hβ : HasDerivAt β (β1 s) s)
    (hD0 : a s * (a s + ε * b s) ≠ 0) :
    HasDerivAt (fun t => ε * (α t * b t - β t * a t) / (a t * (a t + ε * b t)))
      (ε * ((α1 s * b s + α s * b1 s - (β1 s * a s + β s * a1 s)) * (a s * (a s + ε * b s)) -
        (α s * b s - β s * a s) * (a1 s * (a s + ε * b s) + a s * (a1 s + ε * b1 s))) /
        (a s * (a s + ε * b s)) ^ 2) s :=
  k3m_quot (ε := ε) ((hα.mul hb).sub (hβ.mul ha)) (ha.mul (ha.add (hb.const_mul ε))) hD0

/-- Second derivative of `M`, pointwise: the derivative of the first-derivative function `M1`. -/
lemma k3m_M2 {a a1 a2 b b1 b2 α α1 α2 β β1 β2 : ℝ → ℝ} {ε s : ℝ} (ha : HasDerivAt a (a1 s) s)
    (ha1 : HasDerivAt a1 (a2 s) s) (hb : HasDerivAt b (b1 s) s) (hb1 : HasDerivAt b1 (b2 s) s)
    (hα : HasDerivAt α (α1 s) s) (hα1 : HasDerivAt α1 (α2 s) s)
    (hβ : HasDerivAt β (β1 s) s) (hβ1 : HasDerivAt β1 (β2 s) s)
    (hD0 : a s * (a s + ε * b s) ≠ 0) :
    HasDerivAt (fun t => ε * ((α1 t * b t + α t * b1 t - (β1 t * a t + β t * a1 t)) * (a t * (a t + ε * b t)) -
        (α t * b t - β t * a t) * (a1 t * (a t + ε * b t) + a t * (a1 t + ε * b1 t))) /
        (a t * (a t + ε * b t)) ^ 2)
      (ε * (((α2 s * b s + 2 * (α1 s * b1 s) + α s * b2 s - (β2 s * a s + 2 * (β1 s * a1 s) + β s * a2 s)) *
          (a s * (a s + ε * b s)) -
          (α s * b s - β s * a s) *
          (a2 s * (a s + ε * b s) + 2 * (a1 s * (a1 s + ε * b1 s)) + a s * (a2 s + ε * b2 s))) *
          (a s * (a s + ε * b s)) -
        2 * (a1 s * (a s + ε * b s) + a s * (a1 s + ε * b1 s)) *
          ((α1 s * b s + α s * b1 s - (β1 s * a s + β s * a1 s)) * (a s * (a s + ε * b s)) -
            (α s * b s - β s * a s) * (a1 s * (a s + ε * b s) + a s * (a1 s + ε * b1 s)))) /
        (a s * (a s + ε * b s)) ^ 3) s := by
  have hN : HasDerivAt (fun t => α t * b t - β t * a t)
      (α1 s * b s + α s * b1 s - (β1 s * a s + β s * a1 s)) s :=
    (hα.mul hb).sub (hβ.mul ha)
  have hN1 : HasDerivAt (fun t => α1 t * b t + α t * b1 t - (β1 t * a t + β t * a1 t))
      (α2 s * b s + 2 * (α1 s * b1 s) + α s * b2 s - (β2 s * a s + 2 * (β1 s * a1 s) + β s * a2 s)) s :=
    (((hα1.mul hb).add (hα.mul hb1)).sub ((hβ1.mul ha).add (hβ.mul ha1))).congr_deriv (by ring)
  have hS : HasDerivAt (fun t => a t + ε * b t) (a1 s + ε * b1 s) s := ha.add (hb.const_mul ε)
  have hS1 : HasDerivAt (fun t => a1 t + ε * b1 t) (a2 s + ε * b2 s) s := ha1.add (hb1.const_mul ε)
  have hD : HasDerivAt (fun t => a t * (a t + ε * b t))
      (a1 s * (a s + ε * b s) + a s * (a1 s + ε * b1 s)) s :=
    ha.mul hS
  have hD1 : HasDerivAt (fun t => a1 t * (a t + ε * b t) + a t * (a1 t + ε * b1 t))
      (a2 s * (a s + ε * b s) + 2 * (a1 s * (a1 s + ε * b1 s)) + a s * (a2 s + ε * b2 s)) s :=
    ((ha1.mul hS).add (ha.mul hS1)).congr_deriv (by ring)
  have hNN : HasDerivAt (fun t => (α1 t * b t + α t * b1 t - (β1 t * a t + β t * a1 t)) * (a t * (a t + ε * b t)) -
      (α t * b t - β t * a t) * (a1 t * (a t + ε * b t) + a t * (a1 t + ε * b1 t)))
      ((α2 s * b s + 2 * (α1 s * b1 s) + α s * b2 s - (β2 s * a s + 2 * (β1 s * a1 s) + β s * a2 s)) *
          (a s * (a s + ε * b s)) + (α1 s * b s + α s * b1 s - (β1 s * a s + β s * a1 s)) *
          (a1 s * (a s + ε * b s) + a s * (a1 s + ε * b1 s)) -
        ((α1 s * b s + α s * b1 s - (β1 s * a s + β s * a1 s)) *
          (a1 s * (a s + ε * b s) + a s * (a1 s + ε * b1 s)) +
         (α s * b s - β s * a s) *
          (a2 s * (a s + ε * b s) + 2 * (a1 s * (a1 s + ε * b1 s)) + a s * (a2 s + ε * b2 s)))) s :=
    (hN1.mul hD).sub (hN.mul hD1)
  have hD2 : HasDerivAt (fun t => (a t * (a t + ε * b t)) ^ 2)
      (2 * (a s * (a s + ε * b s)) * (a1 s * (a s + ε * b s) + a s * (a1 s + ε * b1 s))) s :=
    (hD.pow 2).congr_deriv (by norm_num)
  have h := k3m_quot (ε := ε) hNN hD2 (pow_ne_zero 2 hD0)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Absolute value of a product bounded by `K * K`. -/
lemma k3m_abs_mul_le {x y K : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) (hK : 0 ≤ K) : |x * y| ≤ K * K := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hK

/-- First-derivative bound: `|ε (N₁ D - N D₁) / D²| ≤ 64 ε (n₁ d₀ + n₀ d₁)` when `D ≥ 1/8`. -/
lemma k3m_bound1 {ε N N1 D D1 n0 n1 d0 d1 : ℝ} (hε : 0 ≤ ε) (hD : 1 / 8 ≤ D) (hN : |N| ≤ n0)
    (hN1 : |N1| ≤ n1) (hDb : |D| ≤ d0) (hD1 : |D1| ≤ d1) :
    |ε * (N1 * D - N * D1) / D ^ 2| ≤ 64 * ε * (n1 * d0 + n0 * d1) := by
  have hDpos : 0 < D := by linarith
  have hn1 : 0 ≤ n1 := (abs_nonneg _).trans hN1
  have hn0 : 0 ≤ n0 := (abs_nonneg _).trans hN
  have hD' : |D| = D := abs_of_pos hDpos
  have hDd : D ≤ d0 := by rw [← hD']; exact hDb
  have hnum : |N1 * D - N * D1| ≤ n1 * d0 + n0 * d1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hD']; exact mul_le_mul hN1 hDd hDpos.le hn1
    · rw [abs_mul]; exact mul_le_mul hN hD1 (abs_nonneg _) hn0
  have hd0 : 0 ≤ d0 := hDpos.le.trans hDd
  have hY : 0 ≤ n1 * d0 + n0 * d1 := add_nonneg (mul_nonneg hn1 hd0) (mul_nonneg hn0 ((abs_nonneg D1).trans hD1))
  have hD2 : 1 ≤ 64 * D ^ 2 := by nlinarith
  rw [abs_div, abs_mul, abs_of_nonneg hε, abs_of_nonneg (sq_nonneg D), div_le_iff₀ (pow_pos hDpos 2)]
  calc ε * |N1 * D - N * D1| ≤ ε * (n1 * d0 + n0 * d1) := mul_le_mul_of_nonneg_left hnum hε
    _ ≤ ε * (n1 * d0 + n0 * d1) * (64 * D ^ 2) := le_mul_of_one_le_right (mul_nonneg hε hY) hD2
    _ = 64 * ε * (n1 * d0 + n0 * d1) * D ^ 2 := by ring

/-- Second-derivative bound for the numerator of `k3m_M2`: `≤ 512 ε (…)` when `D ≥ 1/8`. -/
lemma k3m_bound2 {ε N N1 N2 D D1 D2 n0 n1 n2 d0 d1 d2 : ℝ} (hε : 0 ≤ ε) (hD : 1 / 8 ≤ D)
    (hN : |N| ≤ n0) (hN1 : |N1| ≤ n1) (hN2 : |N2| ≤ n2) (hDb : |D| ≤ d0) (hD1 : |D1| ≤ d1)
    (hD2 : |D2| ≤ d2) :
    |ε * ((N2 * D - N * D2) * D - 2 * D1 * (N1 * D - N * D1)) / D ^ 3| ≤
      512 * ε * ((n2 * d0 + n0 * d2) * d0 + 2 * d1 * (n1 * d0 + n0 * d1)) := by
  have hDpos : 0 < D := by linarith
  have hn1 : 0 ≤ n1 := (abs_nonneg _).trans hN1
  have hn0 : 0 ≤ n0 := (abs_nonneg _).trans hN
  have hn2 : 0 ≤ n2 := (abs_nonneg _).trans hN2
  have hd1 : 0 ≤ d1 := (abs_nonneg _).trans hD1
  have hD' : |D| = D := abs_of_pos hDpos
  have hDd : D ≤ d0 := by rw [← hD']; exact hDb
  have hX1 : |N1 * D - N * D1| ≤ n1 * d0 + n0 * d1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hD']; exact mul_le_mul hN1 hDd hDpos.le hn1
    · rw [abs_mul]; exact mul_le_mul hN hD1 (abs_nonneg _) hn0
  have hX2 : |N2 * D - N * D2| ≤ n2 * d0 + n0 * d2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hD']; exact mul_le_mul hN2 hDd hDpos.le hn2
    · rw [abs_mul]; exact mul_le_mul hN hD2 (abs_nonneg _) hn0
  have hd0 : 0 ≤ d0 := hDpos.le.trans hDd
  have hd2 : 0 ≤ d2 := (abs_nonneg D2).trans hD2
  have hY1 : 0 ≤ n1 * d0 + n0 * d1 := add_nonneg (mul_nonneg hn1 hd0) (mul_nonneg hn0 hd1)
  have hZ : |(N2 * D - N * D2) * D - 2 * D1 * (N1 * D - N * D1)| ≤
      (n2 * d0 + n0 * d2) * d0 + 2 * d1 * (n1 * d0 + n0 * d1) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hD']
      exact mul_le_mul hX2 hDd hDpos.le (add_nonneg (mul_nonneg hn2 hd0) (mul_nonneg hn0 hd2))
    · rw [abs_mul, abs_mul, abs_two]
      have h1 : |D1| * |N1 * D - N * D1| ≤ d1 * (n1 * d0 + n0 * d1) :=
        mul_le_mul hD1 hX1 (abs_nonneg _) hd1
      linarith
  have hY : 0 ≤ (n2 * d0 + n0 * d2) * d0 + 2 * d1 * (n1 * d0 + n0 * d1) :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hn2 hd0) (mul_nonneg hn0 hd2)) hd0)
      (mul_nonneg (mul_nonneg (by norm_num) hd1) hY1)
  have h8 : (1 / 8 : ℝ) ^ 3 ≤ D ^ 3 := by gcongr
  have hD3 : 1 ≤ 512 * D ^ 3 := by norm_num at h8; linarith
  rw [abs_div, abs_mul, abs_of_nonneg hε, abs_of_nonneg (pow_nonneg hDpos.le 3),
    div_le_iff₀ (pow_pos hDpos 3)]
  calc ε * |(N2 * D - N * D2) * D - 2 * D1 * (N1 * D - N * D1)|
      ≤ ε * ((n2 * d0 + n0 * d2) * d0 + 2 * d1 * (n1 * d0 + n0 * d1)) :=
        mul_le_mul_of_nonneg_left hZ hε
    _ ≤ ε * ((n2 * d0 + n0 * d2) * d0 + 2 * d1 * (n1 * d0 + n0 * d1)) * (512 * D ^ 3) :=
        le_mul_of_one_le_right (mul_nonneg hε hY) hD3
    _ = 512 * ε * ((n2 * d0 + n0 * d2) * d0 + 2 * d1 * (n1 * d0 + n0 * d1)) * D ^ 3 := by ring

/-- `|x + y| ≤ p + q`. -/
lemma k3m_bnd_add {x y p q : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) : |x + y| ≤ p + q :=
  (abs_add_le _ _).trans (add_le_add hx hy)

/-- `|x - y| ≤ p + q`. -/
lemma k3m_bnd_sub {x y p q : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) : |x - y| ≤ p + q :=
  (abs_sub _ _).trans (add_le_add hx hy)

/-- `|x * y| ≤ p * q`. -/
lemma k3m_bnd_mul {x y p q : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) (hp : 0 ≤ p) : |x * y| ≤ p * q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hp

/-- `|2 x| ≤ 2 p`. -/
lemma k3m_bnd_two {x p : ℝ} (hx : |x| ≤ p) : |2 * x| ≤ 2 * p := by
  rw [abs_mul, abs_two]
  linarith

/-- Multiplication by `ε ∈ (0, 1]` does not increase a bound `K ≥ 0`. -/
lemma k3m_eps_le {ε x K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K) (hx : |x| ≤ K) :
    |ε * x| ≤ K := by
  rw [abs_mul, abs_of_pos hε]
  exact (mul_le_mul_of_nonneg_left hx hε.le).trans (mul_le_of_le_one_left hK hε1)

/-- **Mixed quotient bounds.** With the twelve building functions bounded by `K ≥ 1` on the open set `U`, a
lower bound `1/2 ≤ a` there and `ε K ≤ 1/4`, the function `M = ε (α b - β a) / (a (a + ε b))` satisfies
`|M'(y)| ≤ 1024 ε K⁴` and `|M''(y)| ≤ 98304 ε K⁶` at each `y ∈ U`. -/
theorem k3m_mixed_bounds {U : Set ℝ} (hU : IsOpen U) {a a1 a2 b b1 b2 α α1 α2 β β1 β2 : ℝ → ℝ}
    {ε K : ℝ} (hε : 0 < ε) (hεK : ε * K ≤ 1 / 4) (hK : 1 ≤ K)
    (ha : ∀ s ∈ U, HasDerivAt a (a1 s) s) (ha1 : ∀ s ∈ U, HasDerivAt a1 (a2 s) s)
    (hb : ∀ s ∈ U, HasDerivAt b (b1 s) s) (hb1 : ∀ s ∈ U, HasDerivAt b1 (b2 s) s)
    (hα : ∀ s ∈ U, HasDerivAt α (α1 s) s) (hα1 : ∀ s ∈ U, HasDerivAt α1 (α2 s) s)
    (hβ : ∀ s ∈ U, HasDerivAt β (β1 s) s) (hβ1 : ∀ s ∈ U, HasDerivAt β1 (β2 s) s)
    (hlow : ∀ s ∈ U, 1 / 2 ≤ a s)
    (hA0 : ∀ s ∈ U, |a s| ≤ K) (hA1 : ∀ s ∈ U, |a1 s| ≤ K) (hA2 : ∀ s ∈ U, |a2 s| ≤ K)
    (hB0 : ∀ s ∈ U, |b s| ≤ K) (hB1 : ∀ s ∈ U, |b1 s| ≤ K) (hB2 : ∀ s ∈ U, |b2 s| ≤ K)
    (hC0 : ∀ s ∈ U, |α s| ≤ K) (hC1 : ∀ s ∈ U, |α1 s| ≤ K) (hC2 : ∀ s ∈ U, |α2 s| ≤ K)
    (hE0 : ∀ s ∈ U, |β s| ≤ K) (hE1 : ∀ s ∈ U, |β1 s| ≤ K) (hE2 : ∀ s ∈ U, |β2 s| ≤ K)
    {y : ℝ} (hy : y ∈ U) :
    |deriv (fun s => ε * (α s * b s - β s * a s) / (a s * (a s + ε * b s))) y| ≤ 1024 * ε * K ^ 4 ∧
    |deriv (deriv (fun s => ε * (α s * b s - β s * a s) / (a s * (a s + ε * b s)))) y| ≤
      98304 * ε * K ^ 6 := by
  have hK0 : 0 ≤ K := by linarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hDs : ∀ s ∈ U, 1 / 8 ≤ a s * (a s + ε * b s) := by
    intro s hs
    have hbK : |ε * b s| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hB0 s hs) hε.le).trans hεK
    have hS : 1 / 4 ≤ a s + ε * b s := by
      have := (abs_le.1 hbK).1
      linarith [hlow s hs]
    calc (1 / 8 : ℝ) = 1 / 2 * (1 / 4) := by norm_num
      _ ≤ a s * (a s + ε * b s) := mul_le_mul (hlow s hs) hS (by norm_num) (by linarith [hlow s hs])
  have hne : ∀ s ∈ U, a s * (a s + ε * b s) ≠ 0 := fun s hs =>
    (lt_of_lt_of_le (by norm_num) (hDs s hs)).ne'
  have hbY : |ε * b y| ≤ K := k3m_eps_le hε hε1 hK0 (hB0 y hy)
  have hb1Y : |ε * b1 y| ≤ K := k3m_eps_le hε hε1 hK0 (hB1 y hy)
  have hb2Y : |ε * b2 y| ≤ K := k3m_eps_le hε hε1 hK0 (hB2 y hy)
  have hS : |a y + ε * b y| ≤ 2 * K := (k3m_bnd_add (hA0 y hy) hbY).trans (le_of_eq (by ring))
  have hS1 : |a1 y + ε * b1 y| ≤ 2 * K :=
    (k3m_bnd_add (hA1 y hy) hb1Y).trans (le_of_eq (by ring))
  have hS2 : |a2 y + ε * b2 y| ≤ 2 * K :=
    (k3m_bnd_add (hA2 y hy) hb2Y).trans (le_of_eq (by ring))
  -- the building blocks at `y`
  have hN : |α y * b y - β y * a y| ≤ 2 * (K * K) :=
    (k3m_bnd_sub (k3m_bnd_mul (hC0 y hy) (hB0 y hy) hK0) (k3m_bnd_mul (hE0 y hy) (hA0 y hy) hK0)).trans
      (le_of_eq (by ring))
  have hN1 : |α1 y * b y + α y * b1 y - (β1 y * a y + β y * a1 y)| ≤ 4 * (K * K) :=
    (k3m_bnd_sub (k3m_bnd_add (k3m_bnd_mul (hC1 y hy) (hB0 y hy) hK0) (k3m_bnd_mul (hC0 y hy) (hB1 y hy) hK0))
      (k3m_bnd_add (k3m_bnd_mul (hE1 y hy) (hA0 y hy) hK0) (k3m_bnd_mul (hE0 y hy) (hA1 y hy) hK0))).trans
      (le_of_eq (by ring))
  have hN2 : |α2 y * b y + 2 * (α1 y * b1 y) + α y * b2 y - (β2 y * a y + 2 * (β1 y * a1 y) + β y * a2 y)| ≤
      8 * (K * K) :=
    (k3m_bnd_sub
      (k3m_bnd_add (k3m_bnd_add (k3m_bnd_mul (hC2 y hy) (hB0 y hy) hK0)
        (k3m_bnd_two (k3m_bnd_mul (hC1 y hy) (hB1 y hy) hK0))) (k3m_bnd_mul (hC0 y hy) (hB2 y hy) hK0))
      (k3m_bnd_add (k3m_bnd_add (k3m_bnd_mul (hE2 y hy) (hA0 y hy) hK0)
        (k3m_bnd_two (k3m_bnd_mul (hE1 y hy) (hA1 y hy) hK0))) (k3m_bnd_mul (hE0 y hy) (hA2 y hy) hK0))).trans
      (le_of_eq (by ring))
  have hD : |a y * (a y + ε * b y)| ≤ 2 * (K * K) :=
    (k3m_bnd_mul (hA0 y hy) hS hK0).trans (le_of_eq (by ring))
  have hD1 : |a1 y * (a y + ε * b y) + a y * (a1 y + ε * b1 y)| ≤ 4 * (K * K) :=
    (k3m_bnd_add (k3m_bnd_mul (hA1 y hy) hS hK0) (k3m_bnd_mul (hA0 y hy) hS1 hK0)).trans (le_of_eq (by ring))
  have hD2 : |a2 y * (a y + ε * b y) + 2 * (a1 y * (a1 y + ε * b1 y)) + a y * (a2 y + ε * b2 y)| ≤
      8 * (K * K) :=
    (k3m_bnd_add (k3m_bnd_add (k3m_bnd_mul (hA2 y hy) hS hK0)
      (k3m_bnd_two (k3m_bnd_mul (hA1 y hy) hS1 hK0))) (k3m_bnd_mul (hA0 y hy) hS2 hK0)).trans
      (le_of_eq (by ring))
  have hDy : 1 / 8 ≤ a y * (a y + ε * b y) := hDs y hy
  -- the derivatives of `M` near `y`
  have hev1 : deriv (fun s => ε * (α s * b s - β s * a s) / (a s * (a s + ε * b s))) =ᶠ[𝓝 y]
      (fun t => ε * ((α1 t * b t + α t * b1 t - (β1 t * a t + β t * a1 t)) * (a t * (a t + ε * b t)) -
        (α t * b t - β t * a t) * (a1 t * (a t + ε * b t) + a t * (a1 t + ε * b1 t))) /
        (a t * (a t + ε * b t)) ^ 2) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun s hs =>
      (k3m_M1 (ha s hs) (hb s hs) (hα s hs) (hβ s hs) (hne s hs)).deriv
  have e1 := (k3m_M1 (ha y hy) (hb y hy) (hα y hy) (hβ y hy) (hne y hy)).deriv
  have e2 := hev1.deriv_eq.trans
    (k3m_M2 (ha y hy) (ha1 y hy) (hb y hy) (hb1 y hy) (hα y hy) (hα1 y hy) (hβ y hy) (hβ1 y hy)
      (hne y hy)).deriv
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact (k3m_bound1 hε.le hDy hN hN1 hD hD1).trans (le_of_eq (by ring))
  · rw [e2]
    exact (k3m_bound2 hε.le hDy hN hN1 hN2 hD hD1 hD2).trans (le_of_eq (by ring))

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
