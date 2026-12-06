module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel

/-!
# FIVE-U assembly A4, Mid cells: small arithmetic lemmas for the node comparison

`A_diff` (difference of the exponents `A = 2^{2/3} τ v`), `phi_ratio` (`Φ_n/Φ_x`, from the Lipschitz bound of `C_pre` and the ratio
of the `v`'s), `R_ratio` (`|R_x/R_n - 1| ≤ 3u` from the two exponential comparisons), `theta_close` (`|e^t - 1| ≤ 3|t|`).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidArith

lemma A_diff (τx τn v a : ℝ) :
    |2 ^ (2 / 3 : ℝ) * τx * v - 2 ^ (2 / 3 : ℝ) * τn * a| ≤
      2 ^ (2 / 3 : ℝ) * (|τx - τn| * |v| + |τn| * |v - a|) := by
  have e : 2 ^ (2 / 3 : ℝ) * τx * v - 2 ^ (2 / 3 : ℝ) * τn * a =
      2 ^ (2 / 3 : ℝ) * ((τx - τn) * v + τn * (v - a)) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 / 3 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc |(τx - τn) * v + τn * (v - a)| ≤ |(τx - τn) * v| + |τn * (v - a)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]

lemma R_ratio {Rx Rn u : ℝ} (hRn : 0 < Rn) (_hRx : 0 < Rx) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3)
    (h1 : Rx ≤ Rn * Real.exp u) (h2 : Rn ≤ Rx * Real.exp u) : |Rx / Rn - 1| ≤ 3 * u := by
  have hu : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
  have hum : |-u| ≤ 1 := by rw [abs_neg]; exact hu
  have e1 := UpperA4MidRel.abs_exp_sub_one_le hu
  have e2 := UpperA4MidRel.abs_exp_sub_one_le hum
  have a1 : Rx / Rn ≤ Real.exp u := by rw [div_le_iff₀ hRn]; linarith only [h1]
  have a2 : Real.exp (-u) ≤ Rx / Rn := by
    rw [le_div_iff₀ hRn, Real.exp_neg]
    have : Rn * (Real.exp u)⁻¹ ≤ Rx := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]; linarith only [h2]
    linarith only [this]
  rw [abs_of_nonneg hu0] at e1
  rw [abs_neg, abs_of_nonneg hu0] at e2
  rw [abs_le] at e1 e2 ⊢
  constructor <;> nlinarith only [e1, e2, a1, a2]

lemma theta_close {t : ℝ} (ht : |t| ≤ 1) : |Real.exp t - 1| ≤ 3 * |t| := UpperA4MidRel.abs_exp_sub_one_le ht

/-- `Φ_n/Φ_x` with `Φ = C_p c^{1/3} (2^{-1/3} √π v^{-1/2})`: `|Φ_n/Φ_x - 1| ≤ 2 L d/c_0 + η_v` for `|C_n - C_x| ≤ L d`,
`C_x, C_n ≥ c_0 > 0`, `|v_x - v_n| ≤ η_v v_n`, `η_v ≤ 1/2`. -/
lemma phi_ratio {Cx Cn vx vn c L d c0 η : ℝ} (hc : 0 < c) (hc0 : 0 < c0) (hCx : c0 ≤ Cx) (_hCn : c0 ≤ Cn)
    (hC : |Cn - Cx| ≤ L * d) (hd : 0 ≤ d) (hL : 0 ≤ L) (hvn : 0 < vn) (hvx : 0 < vx) (hv : |vx - vn| ≤ η * vn)
    (hη : η ≤ 1 / 2) :
    |Cn * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * vn ^ (-(1 / 2) : ℝ)) /
        (Cx * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * vx ^ (-(1 / 2) : ℝ))) - 1| ≤
      2 * (L * d / c0) + η := by
  have hq : 0 < c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π) := by
    have : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have hCx0 : 0 < Cx := by linarith
  have hvxm : 0 < vx ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hvx _
  have hvnm : 0 < vn ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hvn _
  set q : ℝ := c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π) with hqd
  have e : Cn * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * vn ^ (-(1 / 2) : ℝ)) /
        (Cx * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * vx ^ (-(1 / 2) : ℝ))) =
      (Cn / Cx) * (vn ^ (-(1 / 2) : ℝ) / vx ^ (-(1 / 2) : ℝ)) := by
    rw [hqd] at *; field_simp
  rw [e]
  -- ratio of v-powers
  have hvr : vn ^ (-(1 / 2) : ℝ) / vx ^ (-(1 / 2) : ℝ) = (vx / vn) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hvn.le, Real.rpow_neg hvx.le, Real.div_rpow hvx.le hvn.le]
    field_simp
  rw [hvr]
  have hu : |vx / vn - 1| ≤ η := by
    rw [show vx / vn - 1 = (vx - vn) / vn by field_simp, abs_div, abs_of_pos hvn, div_le_iff₀ hvn]; exact hv
  have hu' := abs_le.mp hu
  have hvpos : 0 < vx / vn := div_pos hvx hvn
  -- |√u - 1| ≤ |u - 1|
  have hs : |(vx / vn) ^ (1 / 2 : ℝ) - 1| ≤ η := by
    have h1 : (vx / vn) ^ (1 / 2 : ℝ) = Real.sqrt (vx / vn) := (Real.sqrt_eq_rpow _).symm
    rw [h1]
    have hsq := Real.sq_sqrt hvpos.le
    have hs0 := Real.sqrt_nonneg (vx / vn)
    have : |Real.sqrt (vx / vn) - 1| * (Real.sqrt (vx / vn) + 1) = |vx / vn - 1| := by
      rw [← abs_of_pos (show 0 < Real.sqrt (vx / vn) + 1 by linarith), ← abs_mul]
      congr 1; nlinarith only [hsq]
    have h2 : 1 ≤ Real.sqrt (vx / vn) + 1 := by linarith
    have h3 := abs_nonneg (Real.sqrt (vx / vn) - 1)
    nlinarith only [this, h2, h3, hu]
  have hs' := abs_le.mp hs
  have hCr : |Cn / Cx - 1| ≤ L * d / c0 := by
    rw [show Cn / Cx - 1 = (Cn - Cx) / Cx by field_simp, abs_div, abs_of_pos hCx0, div_le_iff₀ hCx0]
    have : L * d / c0 * Cx ≥ L * d := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hc0]
      nlinarith only [hCx, mul_nonneg hL hd]
    linarith only [hC, this]
  have hCr' := abs_le.mp hCr
  set a := Cn / Cx with ha
  set b := (vx / vn) ^ (1 / 2 : ℝ) with hb
  have hb2 : b ≤ 2 := by linarith only [hs'.2, hη]
  have hb0 : 0 ≤ b := Real.rpow_nonneg hvpos.le _
  have hLd : 0 ≤ L * d / c0 := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [hs'.1, hs'.2, hCr'.1, hCr'.2, hb2, hb0, hLd, mul_nonneg hLd hb0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidArith.R_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms R_ratio

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidArith.phi_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_ratio

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidArith
