module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartRatio

/-!
# FIVE-U package E7, part 99 (K3c): the log-difference `log a - log (a + ε b)` and its derivatives

With `a ≥ 1/4` and `a + ε b ≥ 1/4` (the slopes of `τ` and `τ̂ = τ + ε Ψ∘τ`, `ε = c⁻¹`), the chart kernel
`log dslope τ - log dslope τ̂` is `log a - log (a + ε b)` with `a = dslope τ`, `b = dslope (Ψ∘τ)`.  Closed forms
(one variable; the two-variable statements are the next step):

* `k3_logdiff_abs_le`: `|log a - log (a + ε b)| ≤ 4 |ε b|` (the `O(ε)` value bound);
* `k3_logdiff_hasDerivAt1`: `∂ (log a - log (a + ε b)) = ε (a' b - b' a) / (a (a + ε b))`;
* `k3_logdiff_deriv_bound1`: `|∂ (...)| ≤ 16 |ε| (M₁ M_b + M_{b'} M_a)`;
* `k3_logdiff_hasDerivAt2`: the derivative of the first-order formula, `ε (N' D - N D') / D²` with
  `N = a' b - b' a`, `N' = a'' b - b'' a`, `D = a (a + ε b)`, `D' = a' (a + ε b) + a (a' + ε b')`.

The point of the closed forms: the `ε` in front is the `1/c` gain that `pieceL_boundOf` needs, and the constants
depend only on the lower bounds `1/4` and on the sup bounds of `a, a', b, b'`, not on `ε`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- Value bound: `|log a - log (a + ε b)| ≤ 4 |ε b|` when `a ≥ 1/4` and `a + ε b ≥ 1/4`. -/
theorem k3_logdiff_abs_le {a b ε : ℝ} (ha : 1 / 4 ≤ a) (hS : 1 / 4 ≤ a + ε * b) :
    |Real.log a - Real.log (a + ε * b)| ≤ 4 * |ε * b| := by
  have hA : 0 < a := by linarith
  have hB : 0 < a + ε * b := by linarith
  have h := FormalResearch.ModularBootstrap.FiveTerm.UpperE7.abs_log_sub_log_le hA hB (μ := 1 / 4)
    (by norm_num) ha hS
  have e : |a - (a + ε * b)| = |ε * b| := by
    rw [show a - (a + ε * b) = -(ε * b) by ring, abs_neg]
  have e4 : |ε * b| / (1 / 4 : ℝ) = 4 * |ε * b| := by ring
  rw [e, e4] at h
  exact h

/-- First derivative of `log a - log (a + ε b)`. -/
theorem k3_logdiff_hasDerivAt1 {U : Set ℝ} {a a1 b b1 : ℝ → ℝ} {ε : ℝ}
    (ha : ∀ s ∈ U, HasDerivAt a (a1 s) s) (hb : ∀ s ∈ U, HasDerivAt b (b1 s) s) {t : ℝ} (ht : t ∈ U)
    (hA : a t ≠ 0) (hS : a t + ε * b t ≠ 0) :
    HasDerivAt (fun s => Real.log (a s) - Real.log (a s + ε * b s))
      (ε * (a1 t * b t - b1 t * a t) / (a t * (a t + ε * b t))) t := by
  have h1 := (ha t ht).log hA
  have h2 : HasDerivAt (fun s => Real.log (a s + ε * b s)) ((a1 t + ε * b1 t) / (a t + ε * b t)) t :=
    ((ha t ht).add ((hb t ht).const_mul ε)).log hS
  have h := h1.sub h2
  convert h using 1
  field_simp
  ring

/-- Bound on the first derivative: `|∂ (log a - log (a + ε b))| ≤ 16 |ε| (M₁ M_b + M_{b'} M_a)`. -/
theorem k3_logdiff_deriv_bound1 {a a1 b b1 : ℝ} {ε M₁ Mb Mb1 Ma : ℝ} (ha : 1 / 4 ≤ a) (hS : 1 / 4 ≤ a + ε * b)
    (ha1 : |a1| ≤ M₁) (hb : |b| ≤ Mb) (hb1 : |b1| ≤ Mb1) (haM : |a| ≤ Ma) :
    |ε * (a1 * b - b1 * a) / (a * (a + ε * b))| ≤ 16 * |ε| * (M₁ * Mb + Mb1 * Ma) := by
  have hD : 1 / 16 ≤ a * (a + ε * b) := by nlinarith
  have hDpos : 0 < a * (a + ε * b) := by linarith
  have hN : |a1 * b - b1 * a| ≤ M₁ * Mb + Mb1 * Ma := by
    calc |a1 * b - b1 * a| ≤ |a1 * b| + |b1 * a| := abs_sub _ _
      _ = |a1| * |b| + |b1| * |a| := by rw [abs_mul, abs_mul]
      _ ≤ M₁ * Mb + Mb1 * Ma := by
        have h1 : |a1| * |b| ≤ M₁ * Mb := mul_le_mul ha1 hb (abs_nonneg _) ((abs_nonneg _).trans ha1)
        have h2 : |b1| * |a| ≤ Mb1 * Ma := mul_le_mul hb1 haM (abs_nonneg _) ((abs_nonneg _).trans hb1)
        linarith
  rw [abs_div, abs_mul, abs_of_pos hDpos]
  have hnum : 0 ≤ |ε| := abs_nonneg _
  rw [div_le_iff₀ hDpos]
  have hkey : |ε| * |a1 * b - b1 * a| ≤ |ε| * (M₁ * Mb + Mb1 * Ma) := mul_le_mul_of_nonneg_left hN hnum
  have hMM : 0 ≤ M₁ * Mb + Mb1 * Ma := (abs_nonneg _).trans hN
  nlinarith [mul_le_mul_of_nonneg_left hD (mul_nonneg hnum hMM)]

/-- Second derivative of `log a - log (a + ε b)`: the derivative of the first-order formula. -/
theorem k3_logdiff_hasDerivAt2 {U : Set ℝ} {a a1 a2 b b1 b2 : ℝ → ℝ} {ε : ℝ}
    (ha : ∀ s ∈ U, HasDerivAt a (a1 s) s) (ha1 : ∀ s ∈ U, HasDerivAt a1 (a2 s) s)
    (hb : ∀ s ∈ U, HasDerivAt b (b1 s) s) (hb1 : ∀ s ∈ U, HasDerivAt b1 (b2 s) s)
    {t : ℝ} (ht : t ∈ U) (hA : a t ≠ 0) (hS : a t + ε * b t ≠ 0) :
    HasDerivAt (fun s => ε * (a1 s * b s - b1 s * a s) / (a s * (a s + ε * b s)))
      (ε * ((a2 t * b t - b2 t * a t) * (a t * (a t + ε * b t))
        - (a1 t * b t - b1 t * a t) * (a1 t * (a t + ε * b t) + a t * (a1 t + ε * b1 t)))
        / (a t * (a t + ε * b t)) ^ 2) t := by
  have hN : HasDerivAt (fun s => a1 s * b s - b1 s * a s)
      (a2 t * b t + a1 t * b1 t - (b2 t * a t + b1 t * a1 t)) t :=
    (((ha1 t ht).mul (hb t ht)).sub ((hb1 t ht).mul (ha t ht)))
  have hD : HasDerivAt (fun s => a s * (a s + ε * b s)) (a1 t * (a t + ε * b t) + a t * (a1 t + ε * b1 t)) t :=
    (ha t ht).mul ((ha t ht).add ((hb t ht).const_mul ε))
  have hDne : a t * (a t + ε * b t) ≠ 0 := mul_ne_zero hA hS
  have h := (hN.const_mul ε).div hD hDne
  convert h using 1
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_logdiff_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_logdiff_abs_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_logdiff_hasDerivAt1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_logdiff_hasDerivAt1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_logdiff_deriv_bound1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_logdiff_deriv_bound1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_logdiff_hasDerivAt2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_logdiff_hasDerivAt2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
