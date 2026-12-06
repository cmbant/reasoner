module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassWindow

/-!
# Exponential convexity bounds for the near-raw mass (`dsl:hb-near-raw`)

Public copies of the convexity estimates used in `Proposition E'-HB-M`, proof of `dsl:hb-near-raw`:
* `exp_mul_sub_one_le`: `exp(q y) - 1 ≤ ((exp(q D) - 1)/D) y` for `0 ≤ y ≤ D`, `q ≥ 0`
  (the private `exp_sub_one_le_div_mul` of `OneLevelMass`, generalised to a slope `q`);
* `abs_exp_sub_one_le_exp_abs`: `|exp E - 1| ≤ exp |E| - 1`.
Pure real analysis; no hypothesis on the Hermite-Biehler data.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Mixtures

open Set

/-- Convexity of the exponential on `[0, D]` at slope `q ≥ 0`. -/
theorem exp_mul_sub_one_le {q y D : ℝ} (_hq : 0 ≤ q) (hy : 0 ≤ y) (hyD : y ≤ D) :
    Real.exp (q * y) - 1 ≤ ((Real.exp (q * D) - 1) / D) * y := by
  rcases eq_or_lt_of_le (hy.trans hyD) with hD | hD
  · have hy0 : y = 0 := by linarith
    subst hy0
    simp
  · have hθ0 : 0 ≤ y / D := div_nonneg hy hD.le
    have hθ1 : y / D ≤ 1 := (div_le_one hD).mpr hyD
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (q * D))
      (sub_nonneg.mpr hθ1) hθ0 (by ring)
    have harg : (1 - y / D) • (0 : ℝ) + (y / D) • (q * D) = q * y := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero] at hconv
    have h1 : (y / D) * (Real.exp (q * D) - 1) = (y / D) * Real.exp (q * D) - y / D := by ring
    have h2 : ((Real.exp (q * D) - 1) / D) * y = (y / D) * (Real.exp (q * D) - 1) := by ring
    rw [h2, h1]
    linarith

/-- `|exp E - 1| ≤ exp |E| - 1`. -/
theorem abs_exp_sub_one_le_exp_abs (E : ℝ) : |Real.exp E - 1| ≤ Real.exp |E| - 1 := by
  have h1 := Real.add_one_le_exp E
  have h2 := Real.add_one_le_exp (-E)
  rcases le_total 0 E with hE | hE
  · rw [abs_of_nonneg hE]
    have : 1 ≤ Real.exp E := Real.one_le_exp hE
    rw [abs_of_nonneg (by linarith)]
  · rw [abs_of_nonpos hE]
    have h3 : Real.exp E ≤ 1 := by
      have := Real.exp_le_exp.mpr hE
      rwa [Real.exp_zero] at this
    have h4 : 1 ≤ Real.exp (-E) := Real.one_le_exp (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- The second-order remainder of the exponential as a series: `exp x - 1 - x = ∑_{n ≥ 0} x^{n+2}/(n+2)!`. -/
theorem exp_sub_two_terms_tsum (x : ℝ) :
    Real.exp x - 1 - x = ∑' n : ℕ, x ^ (n + 2) / ((n + 2).factorial : ℝ) := by
  have hs : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial x
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h2 := hs.sum_add_tsum_nat_add 2
  rw [hexp, ← h2]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

/-- `φ(l X) ≤ l² φ(X)` for `φ(x) = e^x - 1 - x`, `0 ≤ l ≤ 1`, `X ≥ 0`. -/
theorem exp_sub_one_sub_le_sq_mul {l X : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hX : 0 ≤ X) :
    Real.exp (l * X) - 1 - l * X ≤ l ^ 2 * (Real.exp X - 1 - X) := by
  rw [exp_sub_two_terms_tsum (l * X), exp_sub_two_terms_tsum X, ← tsum_mul_left]
  have hs : Summable (fun n : ℕ => X ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial X)
  have hs' : Summable (fun n : ℕ => (l * X) ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial (l * X))
  refine Summable.tsum_le_tsum (fun n => ?_) hs' (hs.mul_left _)
  have hpos : 0 ≤ X ^ (n + 2) / ((n + 2).factorial : ℝ) := by positivity
  have hpow : l ^ (n + 2) ≤ l ^ 2 := pow_le_pow_of_le_one h0 h1 (by omega)
  calc (l * X) ^ (n + 2) / ((n + 2).factorial : ℝ)
      = l ^ (n + 2) * (X ^ (n + 2) / ((n + 2).factorial : ℝ)) := by ring
    _ ≤ l ^ 2 * (X ^ (n + 2) / ((n + 2).factorial : ℝ)) := mul_le_mul_of_nonneg_right hpow hpos

/-- **Quadratic exponential bound on `[0, D]`.** For `0 ≤ y ≤ D` and `q ≥ 0`:
`e^{q y} - 1 ≤ q y + (e^{q D}/D²) y²`. -/
theorem exp_mul_sub_one_le_quad {q y D : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (hyD : y ≤ D) :
    Real.exp (q * y) - 1 ≤ q * y + (Real.exp (q * D) / D ^ 2) * y ^ 2 := by
  rcases eq_or_lt_of_le (hy.trans hyD) with hD | hD
  · have hy0 : y = 0 := by linarith
    subst hy0
    simp
  · have hl0 : 0 ≤ y / D := div_nonneg hy hD.le
    have hl1 : y / D ≤ 1 := (div_le_one hD).mpr hyD
    have hX : 0 ≤ q * D := mul_nonneg hq hD.le
    have hkey := exp_sub_one_sub_le_sq_mul hl0 hl1 hX
    have harg : y / D * (q * D) = q * y := by field_simp
    rw [harg] at hkey
    have hφ : Real.exp (q * D) - 1 - q * D ≤ Real.exp (q * D) := by linarith
    have h2 : (y / D) ^ 2 * (Real.exp (q * D) - 1 - q * D) ≤ (y / D) ^ 2 * Real.exp (q * D) :=
      mul_le_mul_of_nonneg_left hφ (by positivity)
    have h3 : (y / D) ^ 2 * Real.exp (q * D) = (Real.exp (q * D) / D ^ 2) * y ^ 2 := by
      field_simp
    have : Real.exp (q * y) - 1 - q * y ≤ (Real.exp (q * D) / D ^ 2) * y ^ 2 := by
      linarith
    linarith

end FormalResearch.ModularBootstrap.Mixtures
