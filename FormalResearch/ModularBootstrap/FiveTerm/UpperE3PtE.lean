module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The pointwise remainder of the band integrand (`E3`, third clause)

An algebraic estimate: with `G = ĥ V (2c'x/3)`, `-(ĥ e^{cL}) = m (Re(A e) + ‖A‖ err)`, `V e^{-cL} = (Q + r_V)/√(2π c L)`,
`m (2cx/3)/√(2π c L) = √c √D/π`, one has
`|G + √c Re((Q√D/π) A₀ e)| ≤ (√D_r/π)(2 + 2C_V + 4C_{er}) ‖A₀‖/√c`.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

lemma pt_E {Hh V ec en c x Q rV m sq D Dr err Cer CV : ℝ} {A A₀ e : ℂ}
    (hc : 1 ≤ c) (hec : ec * en = 1)
    (hH : -(Hh * ec) = m * ((A * e).re + ‖A‖ * err))
    (hVw : V * en = (Q + rV) / sq) (hsq : 0 < sq)
    (hms : m * ((2 * c * x / 3) / sq) = Real.sqrt c * Real.sqrt D / π)
    (he : ‖e‖ = 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hrV : |rV| ≤ CV / c) (hCV0 : 0 ≤ CV) (hCV : CV ≤ c)
    (herr : |err| ≤ Cer / c) (hCer0 : 0 ≤ Cer) (hAA : ‖A - A₀‖ ≤ 2 * ‖A₀‖ / c) (hAn : ‖A‖ ≤ 2 * ‖A₀‖)
    (hD : 0 < D) (hDDr : D ≤ Dr) :
    |Hh * V * (2 * c * x / 3) - (-Real.sqrt c * (((Q * Real.sqrt D / π : ℝ) : ℂ) * A₀ * e).re)| ≤
      Real.sqrt Dr / π * (2 + 2 * CV + 4 * Cer) * ‖A₀‖ / Real.sqrt c := by
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsc2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hsD : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  set RA : ℝ := (A * e).re with hRA
  set R0 : ℝ := (A₀ * e).re with hR0
  -- the main identity
  have hG : Hh * V * (2 * c * x / 3) = -(Real.sqrt c * Real.sqrt D / π) * ((Q + rV) * (RA + ‖A‖ * err)) := by
    have h1 : Hh * V = (Hh * ec) * (V * en) := by
      calc Hh * V = Hh * V * (ec * en) := by rw [hec, mul_one]
        _ = _ := by ring
    rw [h1, show Hh * ec = -(m * (RA + ‖A‖ * err)) by rw [← hH]; ring, hVw]
    rw [← hms]
    field_simp
  have hmain : (((Q * Real.sqrt D / π : ℝ) : ℂ) * A₀ * e).re = Q * Real.sqrt D / π * R0 := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [hG, hmain]
  have hdiff : |RA - R0| ≤ 2 * ‖A₀‖ / c := by
    have : RA - R0 = ((A - A₀) * e).re := by rw [hRA, hR0, sub_mul, Complex.sub_re]
    rw [this]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, he, mul_one]; exact hAA
  have hRAb : |RA| ≤ 2 * ‖A₀‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, he, mul_one]; exact hAn
  have hrVc : CV / c ≤ 1 := (div_le_one hc0).mpr hCV
  have hQr : |Q + rV| ≤ 2 := by
    calc |Q + rV| ≤ |Q| + |rV| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (by rw [abs_of_nonneg hQ0]; exact hQ1) (hrV.trans hrVc)
      _ = 2 := by norm_num
  have hA0 : 0 ≤ ‖A₀‖ := norm_nonneg _
  have hbr : |Q * (RA - R0) + rV * RA + (Q + rV) * (‖A‖ * err)| ≤ ‖A₀‖ / c * (2 + 2 * CV + 4 * Cer) := by
    have t1 : |Q * (RA - R0)| ≤ 2 * ‖A₀‖ / c := by
      rw [abs_mul, abs_of_nonneg hQ0]
      calc Q * |RA - R0| ≤ 1 * |RA - R0| := mul_le_mul_of_nonneg_right hQ1 (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hdiff
    have t2 : |rV * RA| ≤ CV / c * (2 * ‖A₀‖) := by
      rw [abs_mul]; exact mul_le_mul hrV hRAb (abs_nonneg _) (by positivity)
    have t3 : |(Q + rV) * (‖A‖ * err)| ≤ 2 * (2 * ‖A₀‖ * (Cer / c)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg A)]
      refine mul_le_mul hQr (mul_le_mul hAn herr (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
    calc _ ≤ |Q * (RA - R0) + rV * RA| + |(Q + rV) * (‖A‖ * err)| := abs_add_le _ _
      _ ≤ |Q * (RA - R0)| + |rV * RA| + |(Q + rV) * (‖A‖ * err)| := by
          have := abs_add_le (Q * (RA - R0)) (rV * RA); linarith
      _ ≤ 2 * ‖A₀‖ / c + CV / c * (2 * ‖A₀‖) + 2 * (2 * ‖A₀‖ * (Cer / c)) := by linarith
      _ = ‖A₀‖ / c * (2 + 2 * CV + 4 * Cer) := by field_simp; ring
  have hgoal : -(Real.sqrt c * Real.sqrt D / π) * ((Q + rV) * (RA + ‖A‖ * err)) -
      (-Real.sqrt c * (Q * Real.sqrt D / π * R0)) =
      -(Real.sqrt c * Real.sqrt D / π) * (Q * (RA - R0) + rV * RA + (Q + rV) * (‖A‖ * err)) := by ring
  rw [hgoal, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hsDle : Real.sqrt D ≤ Real.sqrt Dr := Real.sqrt_le_sqrt hDDr
  calc Real.sqrt c * Real.sqrt D / π * |Q * (RA - R0) + rV * RA + (Q + rV) * (‖A‖ * err)|
      ≤ Real.sqrt c * Real.sqrt Dr / π * (‖A₀‖ / c * (2 + 2 * CV + 4 * Cer)) := by
        refine mul_le_mul ?_ hbr (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsDle hsc.le) hpi.le
    _ = Real.sqrt Dr / π * (2 + 2 * CV + 4 * Cer) * ‖A₀‖ / Real.sqrt c := by
        have h2 : Real.sqrt c ^ 2 = c := by rw [pow_two]; exact hsc2
        field_simp
        rw [h2]; ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
