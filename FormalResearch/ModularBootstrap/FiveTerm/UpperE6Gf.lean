module

public import Mathlib

/-!
# FIVE-U package E6, step F2c: the logarithm of the tip factor `1/(1 + ε_tip) + κ` as a function of `v = y²`

`Ψ(v) = 1 + A(1/v - v)` (so `ε_tip = A(1/y² - y²)` and `1 + ε_tip = Ψ(y²)`), `F(v) = 1/Ψ(v) + κ` (`coshm1II = R_δ · F(v)` with
`κ = C_buf c^{-1} log c`).  For `A ∈ [0,1]`, `κ ≥ 0`, `v ∈ (0,1)`:
`(log F)' = g1`, `g1' = g2`, `0 ≤ v g1 ≤ 3`, `|v² g2| ≤ 11` (`g1_mul_bounds`, `g2_mul_sq_le`).  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- `Ψ(v) = 1 + A (1/v - v)`. -/
noncomputable def Psi (A v : ℝ) : ℝ := 1 + A * (v⁻¹ - v)

/-- `F(v) = 1/Ψ(v) + κ`. -/
noncomputable def Fv (A κ v : ℝ) : ℝ := (Psi A v)⁻¹ + κ

/-- `(log F)'`. -/
noncomputable def g1 (A κ v : ℝ) : ℝ := A * (v⁻¹ ^ 2 + 1) / (Psi A v * (1 + κ * Psi A v))

/-- `g1'`. -/
noncomputable def g2 (A κ v : ℝ) : ℝ :=
  (-(2 * A * v⁻¹ ^ 3) * (Psi A v * (1 + κ * Psi A v)) + (A * (v⁻¹ ^ 2 + 1)) ^ 2 * (1 + 2 * κ * Psi A v)) /
    (Psi A v * (1 + κ * Psi A v)) ^ 2

lemma Psi_ge_one {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 < v) (hv1 : v ≤ 1) : 1 ≤ Psi A v := by
  unfold Psi
  have h1 : 1 ≤ v⁻¹ := (one_le_inv₀ hv0).mpr hv1
  nlinarith only [mul_nonneg hA (by linarith : 0 ≤ v⁻¹ - v)]

lemma Psi_pos {A v : ℝ} (hA : 0 ≤ A) (hv0 : 0 < v) (hv1 : v ≤ 1) : 0 < Psi A v :=
  lt_of_lt_of_le one_pos (Psi_ge_one hA hv0 hv1)

lemma hasDerivAt_Psi (A : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (Psi A) (-(A * (v⁻¹ ^ 2 + 1))) v := by
  have h := ((hasDerivAt_inv hv).sub (hasDerivAt_id v)).const_mul A |>.const_add 1
  refine h.congr_deriv ?_
  rw [inv_pow]
  ring

lemma hasDerivAt_Gf {A κ v : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    HasDerivAt (fun v => Real.log (Fv A κ v)) (g1 A κ v) v := by
  have hP := Psi_pos hA hv0 hv1
  have hd := hasDerivAt_Psi A hv0.ne'
  have hF : HasDerivAt (Fv A κ) (-(-(A * (v⁻¹ ^ 2 + 1))) / Psi A v ^ 2) v := by
    unfold Fv
    exact (hd.inv hP.ne').add_const κ
  have hFp : 0 < Fv A κ v := by unfold Fv; positivity
  refine (hF.log hFp.ne').congr_deriv ?_
  unfold g1 Fv
  have : 0 < 1 + κ * Psi A v := by positivity
  field_simp

lemma hasDerivAt_g1 {A κ v : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    HasDerivAt (g1 A κ) (g2 A κ v) v := by
  have hP := Psi_pos hA hv0 hv1
  have hd := hasDerivAt_Psi A hv0.ne'
  have hm : HasDerivAt (fun v : ℝ => A * (v⁻¹ ^ 2 + 1)) (A * (2 * v⁻¹ * (-(v ^ 2)⁻¹))) v := by
    have := (((hasDerivAt_inv hv0.ne').pow 2).add_const 1).const_mul A
    refine this.congr_deriv ?_
    simp
  have hden : HasDerivAt (fun v : ℝ => Psi A v * (1 + κ * Psi A v))
      (-(A * (v⁻¹ ^ 2 + 1)) * (1 + κ * Psi A v) + Psi A v * (κ * (-(A * (v⁻¹ ^ 2 + 1))))) v :=
    hd.mul ((hd.const_mul κ).const_add 1)
  have hne : Psi A v * (1 + κ * Psi A v) ≠ 0 := by positivity
  have h := hm.div hden hne
  unfold g1 g2
  refine h.congr_deriv ?_
  have : 0 < 1 + κ * Psi A v := by positivity
  field_simp
  ring

lemma g1_mul_bounds {A κ v : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hκ : 0 ≤ κ) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ g1 A κ v * v ∧ g1 A κ v * v ≤ 3 := by
  have hP := Psi_pos hA0 hv0 hv1
  have hP1 := Psi_ge_one hA0 hv0 hv1
  have hQ : 0 < 1 + κ * Psi A v := by positivity
  set u := v⁻¹ with hu
  have huv : u * v = 1 := inv_mul_cancel₀ hv0.ne'
  have e : g1 A κ v * v = A * (u + v) / (Psi A v * (1 + κ * Psi A v)) := by
    unfold g1
    rw [← hu, div_mul_eq_mul_div]
    congr 1
    linear_combination (A * u) * huv
  rw [e]
  have hu0 : 0 < u := inv_pos.mpr hv0
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 : A * (u + v) ≤ Psi A v + 2 := by
    unfold Psi
    rw [← hu]
    nlinarith only [mul_nonneg hA0 hv0.le, mul_le_mul hA1 hv1 hv0.le zero_le_one]
  have h2 : Psi A v ≤ Psi A v * (1 + κ * Psi A v) := by
    nlinarith only [mul_nonneg hP.le (mul_nonneg hκ hP.le)]
  nlinarith only [h1, h2, hP1]

lemma g2_mul_sq_le {A κ v : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hκ : 0 ≤ κ) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    |g2 A κ v * v ^ 2| ≤ 11 := by
  have hP := Psi_pos hA0 hv0 hv1
  have hP1 := Psi_ge_one hA0 hv0 hv1
  have hQ : 0 < 1 + κ * Psi A v := by positivity
  have hu0 : 0 < v⁻¹ := inv_pos.mpr hv0
  have huv : v⁻¹ * v = 1 := inv_mul_cancel₀ hv0.ne'
  have h3 : v⁻¹ ^ 3 * v ^ 2 = v⁻¹ := by field_simp
  have h4 : (v⁻¹ ^ 2 + 1) ^ 2 * v ^ 2 = (v⁻¹ + v) ^ 2 := by field_simp
  have e : g2 A κ v * v ^ 2 =
      (-(2 * A * v⁻¹) * (Psi A v * (1 + κ * Psi A v)) + (A * (v⁻¹ + v)) ^ 2 * (1 + 2 * κ * Psi A v)) /
        (Psi A v * (1 + κ * Psi A v)) ^ 2 := by
    unfold g2
    rw [div_mul_eq_mul_div]
    congr 1
    linear_combination (-(2 * A) * (Psi A v * (1 + κ * Psi A v))) * h3 + (A ^ 2 * (1 + 2 * κ * Psi A v)) * h4
  rw [e]
  set Pp := Psi A v with hPp
  set Q := 1 + κ * Pp with hQd
  have hPQ : 0 < Pp * Q := mul_pos hP hQ
  have hPQ1 : Pp ≤ Pp * Q := by nlinarith only [mul_nonneg hP.le (mul_nonneg hκ hP.le)]
  have hA3 : A * v⁻¹ ≤ Pp := by
    have : A * v⁻¹ = (Pp - 1) + A * v := by rw [hPp]; unfold Psi; ring
    nlinarith only [this, mul_le_mul hA1 hv1 hv0.le zero_le_one]
  have hA4 : A * (v⁻¹ + v) ≤ Pp + 2 := by
    have : A * (v⁻¹ + v) = (Pp - 1) + 2 * (A * v) := by rw [hPp]; unfold Psi; ring
    nlinarith only [this, mul_le_mul hA1 hv1 hv0.le zero_le_one]
  have hA5 : 0 ≤ A * (v⁻¹ + v) := by positivity
  -- the two terms
  have t1 : 2 * A * v⁻¹ * (Pp * Q) / (Pp * Q) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * A * v⁻¹ ≤ 2 * (Pp * Q) := by nlinarith only [hA3, hPQ1]
    nlinarith only [mul_le_mul_of_nonneg_right this hPQ.le]
  have t2 : (A * (v⁻¹ + v)) ^ 2 * (1 + 2 * κ * Pp) / (Pp * Q) ^ 2 ≤ 9 := by
    rw [div_le_iff₀ (by positivity)]
    have hq : 1 + 2 * κ * Pp ≤ Q ^ 2 := by rw [hQd]; nlinarith only [sq_nonneg (κ * Pp)]
    have h5 : A * (v⁻¹ + v) ≤ 3 * Pp := by nlinarith only [hA4, hP1]
    have h6 : (A * (v⁻¹ + v)) ^ 2 ≤ 9 * Pp ^ 2 := by nlinarith only [h5, hA5]
    calc (A * (v⁻¹ + v)) ^ 2 * (1 + 2 * κ * Pp) ≤ (9 * Pp ^ 2) * Q ^ 2 :=
          mul_le_mul h6 hq (by positivity) (by positivity)
      _ = 9 * (Pp * Q) ^ 2 := by ring
  rw [abs_le]
  have hden : 0 < (Pp * Q) ^ 2 := by positivity
  have e2 : (-(2 * A * v⁻¹) * (Pp * Q) + (A * (v⁻¹ + v)) ^ 2 * (1 + 2 * κ * Pp)) / (Pp * Q) ^ 2 =
      -(2 * A * v⁻¹ * (Pp * Q) / (Pp * Q) ^ 2) + (A * (v⁻¹ + v)) ^ 2 * (1 + 2 * κ * Pp) / (Pp * Q) ^ 2 := by
    field_simp
  rw [e2]
  have t1' : 0 ≤ 2 * A * v⁻¹ * (Pp * Q) / (Pp * Q) ^ 2 := by positivity
  have t2' : 0 ≤ (A * (v⁻¹ + v)) ^ 2 * (1 + 2 * κ * Pp) / (Pp * Q) ^ 2 := by positivity
  constructor <;> linarith only [t1, t2, t1', t2']

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
