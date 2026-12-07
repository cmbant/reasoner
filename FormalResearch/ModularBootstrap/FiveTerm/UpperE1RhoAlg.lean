module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E1, algebra for the `j = 1` site error (Lemma C11 (1), `cts:sh-site-err`)

With `n = c N(x)`, `w = δφ/(3π)`, `u = n'`, `v = w'`, `σ³ = (n + w)³/n` and `M = u + 3v/2`:
`d(σ³)/dx · M^{-1} - (2n + 3w) = -w³/n² + (3/2)((n+w)/n)² w v M^{-1}` (`alg_rho1_core`), and the resulting bounds on `σ' - Φ'`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma alg_rho1_id {n w u v X : ℝ} (hn : n ≠ 0) :
    (3 * (n + w) ^ 2 * (u + v) / n - (n + w) ^ 3 * u / n ^ 2) * X - (2 * n + 3 * w) -
        (-(w ^ 3 / n ^ 2) + 3 / 2 * ((n + w) / n) ^ 2 * w * v * X) =
      ((2 * n + 3 * w) - w ^ 3 / n ^ 2) * ((u + 3 / 2 * v) * X - 1) := by
  field_simp
  ring

lemma alg_rho1_core {n w u v X : ℝ} (hn : n ≠ 0) (hX : (u + 3 / 2 * v) * X = 1) :
    (3 * (n + w) ^ 2 * (u + v) / n - (n + w) ^ 3 * u / n ^ 2) * X - (2 * n + 3 * w) =
      -(w ^ 3 / n ^ 2) + 3 / 2 * ((n + w) / n) ^ 2 * w * v * X := by
  have := alg_rho1_id (u := u) (v := v) (w := w) (X := X) hn
  rw [hX, sub_self, mul_zero] at this
  linarith only [this]

/-- Bound for the right-hand side of `alg_rho1_core`. -/
lemma alg_rho1_bound {n w v X1 a ε Cw0 Cw2 Cwv K : ℝ} (ha : 1 ≤ a) (hn : 3 / 8 * a ≤ n) (hw0 : |w| ≤ Cw0)
    (hw2 : w ^ 2 ≤ Cw2 * ε) (hwv : |w * v| ≤ Cwv) (hX1 : 0 ≤ X1) (hX1' : a * X1 ≤ K * ε) (hε : 0 ≤ ε)
    (hCw0 : 0 ≤ Cw0) (hCw2 : 0 ≤ Cw2) (_hK : 0 ≤ K) :
    |-(w ^ 3 / n ^ 2) + 3 / 2 * ((n + w) / n) ^ 2 * w * v * X1| ≤
      ((64 / 9 * Cw0 * Cw2) + 3 / 2 * (1 + 8 / 3 * Cw0) ^ 2 * Cwv * K) * (ε / a) := by
  have ha0 : 0 < a := by linarith
  have hn0 : 0 < n := by linarith
  have hQ : |(n + w) / n| ≤ 1 + 8 / 3 * Cw0 := by
    have : (n + w) / n = 1 + w / n := by field_simp
    rw [this]
    have h1 : |w / n| ≤ 8 / 3 * Cw0 := by
      rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
      have : Cw0 ≤ 8 / 3 * Cw0 * n := by nlinarith only [hn, ha, hCw0]
      linarith only [hw0, this]
    calc |1 + w / n| ≤ |(1 : ℝ)| + |w / n| := abs_add_le _ _
      _ ≤ 1 + 8 / 3 * Cw0 := by rw [abs_one]; linarith only [h1]
  -- first term
  have t1 : |w ^ 3 / n ^ 2| ≤ 64 / 9 * Cw0 * Cw2 * (ε / a) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < n ^ 2), div_le_iff₀ (by positivity)]
    have e1 : |w ^ 3| = |w| * w ^ 2 := by
      rw [abs_pow, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq_abs]; ring
    have h2 : |w| * w ^ 2 ≤ Cw0 * (Cw2 * ε) := mul_le_mul hw0 hw2 (sq_nonneg w) hCw0
    have h3 : (3 / 8 * a) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    have h4 : 64 / 9 * Cw0 * Cw2 * (ε / a) * (3 / 8 * a) ^ 2 = Cw0 * Cw2 * ε * a := by field_simp; ring
    have h5 : 64 / 9 * Cw0 * Cw2 * (ε / a) * (3 / 8 * a) ^ 2 ≤ 64 / 9 * Cw0 * Cw2 * (ε / a) * n ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : Cw0 * (Cw2 * ε) ≤ Cw0 * Cw2 * ε * a := by
      have : 0 ≤ Cw0 * Cw2 * ε := by positivity
      nlinarith only [this, ha]
    rw [e1]
    linarith only [h2, h4, h5, h6]
  -- second term
  have t2 : |3 / 2 * ((n + w) / n) ^ 2 * w * v * X1| ≤
      3 / 2 * (1 + 8 / 3 * Cw0) ^ 2 * Cwv * K * (ε / a) := by
    have e : 3 / 2 * ((n + w) / n) ^ 2 * w * v * X1 = (3 / 2 * ((n + w) / n) ^ 2) * ((w * v) * X1) := by ring
    have e' : |3 / 2 * ((n + w) / n) ^ 2 * ((w * v) * X1)| = (3 / 2 * ((n + w) / n) ^ 2) * (|w * v| * X1) := by
      rw [abs_mul, abs_mul (w * v) X1, abs_of_nonneg hX1,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2 * ((n + w) / n) ^ 2)]
    rw [e, e']
    have hq : ((n + w) / n) ^ 2 ≤ (1 + 8 / 3 * Cw0) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hQ 2
    have hX : X1 ≤ K * (ε / a) := by
      rw [← mul_div_assoc, le_div_iff₀ ha0]; linarith only [hX1', mul_comm a X1]
    calc 3 / 2 * ((n + w) / n) ^ 2 * (|w * v| * X1)
        ≤ 3 / 2 * (1 + 8 / 3 * Cw0) ^ 2 * (Cwv * (K * (ε / a))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (mul_le_mul hwv hX hX1 (by
            exact le_trans (abs_nonneg _) hwv)) (by positivity) (by positivity)
      _ = _ := by ring
  have := abs_add_le (-(w ^ 3 / n ^ 2)) (3 / 2 * ((n + w) / n) ^ 2 * w * v * X1)
  rw [abs_neg] at this
  linarith only [this, t1, t2]

/-- From `3σ²σ' - 2A = E` to `|σ' - Φ'|`. -/
lemma alg_rho1_final {σ Φ Φ1 sp A E Eb D q : ℝ} (hΦ : 0 < Φ) (hΦσ : Φ ≤ σ) (hσΦ : σ - Φ ≤ D)
    (hA : 0 < A) (h3 : Φ ^ 3 = A ^ 2) (hΦ1 : Φ1 * Φ ^ 2 = 2 / 3 * A) (hE : 3 * σ ^ 2 * sp - 2 * A = E)
    (hEb : |E| ≤ Eb) (hq : q ≤ Φ ^ 2) (hq0 : 0 < q) :
    |sp - Φ1| ≤ Eb / (3 * q) + 4 / (3 * A) * D := by
  have hσ : 0 < σ := lt_of_lt_of_le hΦ hΦσ
  have hΦ10 : 0 ≤ Φ1 := by
    have : 0 ≤ Φ1 * Φ ^ 2 := by rw [hΦ1]; positivity
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hsp : sp = (E + 3 * Φ1 * Φ ^ 2) / (3 * σ ^ 2) := by
    rw [eq_div_iff (by positivity)]
    nlinarith only [hE, hΦ1]
  have e : sp - Φ1 = E / (3 * σ ^ 2) - Φ1 * (σ ^ 2 - Φ ^ 2) / σ ^ 2 := by
    rw [hsp]; field_simp; ring
  rw [e]
  have b1 : |E / (3 * σ ^ 2)| ≤ Eb / (3 * q) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * σ ^ 2)]
    have : q ≤ σ ^ 2 := hq.trans (pow_le_pow_left₀ hΦ.le hΦσ 2)
    calc |E| / (3 * σ ^ 2) ≤ Eb / (3 * σ ^ 2) := div_le_div_of_nonneg_right hEb (by positivity)
      _ ≤ Eb / (3 * q) := by
          apply div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hEb) (by positivity) (by linarith)
  have hD : 0 ≤ D := le_trans (by linarith) hσΦ
  have h1 : 0 ≤ σ ^ 2 - Φ ^ 2 := by nlinarith only [hΦσ, hΦ]
  have h2 : σ ^ 2 - Φ ^ 2 ≤ 2 * σ * D := by
    have : σ ^ 2 - Φ ^ 2 = (σ - Φ) * (σ + Φ) := by ring
    rw [this]
    have h3' : σ + Φ ≤ 2 * σ := by linarith
    calc (σ - Φ) * (σ + Φ) ≤ D * (2 * σ) :=
          mul_le_mul hσΦ h3' (by linarith) hD
      _ = 2 * σ * D := by ring
  have hr : Φ1 / Φ = 2 / (3 * A) := by
    have : Φ1 / Φ = (Φ1 * Φ ^ 2) / Φ ^ 3 := by field_simp
    rw [this, hΦ1, h3]; field_simp
  have b2 : Φ1 * (σ ^ 2 - Φ ^ 2) / σ ^ 2 ≤ 4 / (3 * A) * D := by
    calc Φ1 * (σ ^ 2 - Φ ^ 2) / σ ^ 2 ≤ Φ1 * (2 * σ * D) / σ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hΦ10) (by positivity)
      _ = 2 * D * Φ1 / σ := by field_simp
      _ ≤ 2 * D * Φ1 / Φ := div_le_div_of_nonneg_left (by positivity) hΦ hΦσ
      _ = 2 * D * (Φ1 / Φ) := by ring
      _ = 4 / (3 * A) * D := by rw [hr]; field_simp; ring
  have b3 : 0 ≤ Φ1 * (σ ^ 2 - Φ ^ 2) / σ ^ 2 := by positivity
  have := abs_sub (E / (3 * σ ^ 2)) (Φ1 * (σ ^ 2 - Φ ^ 2) / σ ^ 2)
  rw [abs_of_nonneg b3] at this
  linarith only [this, b1, b2]


/-- The bound on `E = 3σ²σ' - 2(a - 1/4)` from the abstract data. -/
lemma E_alg {a ε n w u v X1 σ sp Cw0 Cw2 Cwv K : ℝ} (ha : 1 ≤ a) (hn : 0 < n) (hX1 : 0 < X1)
    (hX : (u + 3 / 2 * v) * X1 = 1) (hA : n + 3 / 2 * w = a - 1 / 4)
    (hcube : 3 * σ ^ 2 * sp = (3 * (n + w) ^ 2 * (u + v) / n - (n + w) ^ 3 * u / n ^ 2) * X1)
    (hnn : 3 / 8 * a ≤ n) (hw0 : |w| ≤ Cw0) (hw2 : w ^ 2 ≤ Cw2 * ε) (hwv : |w * v| ≤ Cwv)
    (hX1' : a * X1 ≤ K * ε) (hε : 0 ≤ ε) (hCw0 : 0 ≤ Cw0) (hCw2 : 0 ≤ Cw2) (hK : 0 ≤ K) :
    |3 * σ ^ 2 * sp - 2 * (a - 1 / 4)| ≤
      ((64 / 9 * Cw0 * Cw2) + 3 / 2 * (1 + 8 / 3 * Cw0) ^ 2 * Cwv * K) * (ε / a) := by
  have hcore := alg_rho1_core (n := n) (w := w) (u := u) (v := v) hn.ne' hX
  have e : 3 * σ ^ 2 * sp - 2 * (a - 1 / 4) =
      -(w ^ 3 / n ^ 2) + 3 / 2 * ((n + w) / n) ^ 2 * w * v * X1 := by
    rw [hcube, ← hcore]
    have : 2 * (a - 1 / 4) = 2 * n + 3 * w := by linarith
    rw [this]
  rw [e]
  exact alg_rho1_bound ha hnn hw0 hw2 hwv hX1.le hX1' hε hCw0 hCw2 hK

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
