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
theorem exp_mul_sub_one_le {q y D : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (hyD : y ≤ D) :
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

end FormalResearch.ModularBootstrap.Mixtures
