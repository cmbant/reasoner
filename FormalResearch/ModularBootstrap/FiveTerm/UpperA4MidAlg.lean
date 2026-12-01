module

public import Mathlib

/-!
# FIVE-U assembly A4: the algebra of the Mid cell floor

`mid_alg`: the final combination of the four relative errors of `E8cellMid`
(`ea`: Airy amplitude, `ew`: comb width vs `η_n`, `Ec`: comb vs Euler product, `ρ`: window-product defect).  Pure algebra.
Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAlg

lemma mid_alg {Rw Q Y Y' Eul Pr R ea ew Ec ρ : ℝ} (hQ : 0 ≤ Q) (hY' : 0 ≤ Y') (hea : 0 ≤ ea) (hew : 0 ≤ ew)
    (hEc : 0 ≤ Ec) (hρ : 0 ≤ ρ) (hR : |R| ≤ ρ) (h0 : 0 ≤ Pr * (1 + R)) (h1 : Rw = Q * (Pr * (1 + R)))
    (h2 : Eul * Real.exp (-Ec) ≤ Pr) (h3 : Q + (1 - ea) * Y ≤ Eul * Q) (h4 : (1 - ew) * Y' ≤ Y) :
    (1 - (ea + ew + Ec + ρ)) * (Q + Y') ≤ Rw := by
  by_cases ht : 1 ≤ ea + ew + Ec + ρ
  · have : 0 ≤ Rw := by rw [h1]; exact mul_nonneg hQ h0
    nlinarith [add_nonneg hQ hY']
  push Not at ht
  have hea1 : ea < 1 := by linarith
  have hR1 := abs_le.1 hR
  have hE1 : 1 - Ec ≤ Real.exp (-Ec) := by linarith [Real.add_one_le_exp (-Ec)]
  have hEc1 : Ec < 1 := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hexp0 : 0 ≤ Real.exp (-Ec) * (1 + R) := mul_nonneg (Real.exp_pos _).le (by linarith)
  -- a)
  have hRw : Q * (Eul * Real.exp (-Ec) * (1 + R)) ≤ Rw := by
    rw [h1]
    have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 + R)
    exact mul_le_mul_of_nonneg_left this hQ
  have ha : (Q + (1 - ea) * Y) * (Real.exp (-Ec) * (1 + R)) ≤ Q * (Eul * Real.exp (-Ec) * (1 + R)) := by
    have := mul_le_mul_of_nonneg_right h3 hexp0
    calc _ ≤ Eul * Q * (Real.exp (-Ec) * (1 + R)) := this
      _ = _ := by ring
  set X : ℝ := Q + (1 - ea) * (1 - ew) * Y' with hX
  have hXY : X ≤ Q + (1 - ea) * Y := by
    have := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - ea)
    rw [hX]; nlinarith
  have hX0 : 0 ≤ X := by
    rw [hX]; have : 0 ≤ (1 - ea) * (1 - ew) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg this hY']
  have hpe : (1 - Ec) * (1 - ρ) ≤ Real.exp (-Ec) * (1 + R) := by
    have h5 : (1 - Ec) * (1 - ρ) ≤ Real.exp (-Ec) * (1 - ρ) := mul_le_mul_of_nonneg_right hE1 (by linarith)
    have h6 : Real.exp (-Ec) * (1 - ρ) ≤ Real.exp (-Ec) * (1 + R) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    linarith
  have hb : X * ((1 - Ec) * (1 - ρ)) ≤ (Q + (1 - ea) * Y) * (Real.exp (-Ec) * (1 + R)) := by
    calc _ ≤ X * (Real.exp (-Ec) * (1 + R)) := mul_le_mul_of_nonneg_left hpe hX0
      _ ≤ _ := mul_le_mul_of_nonneg_right hXY hexp0
  have hZ : (1 - ea - ew) * (Q + Y') ≤ X := by
    rw [hX]
    have h7 : (1 - ea - ew) * Y' ≤ (1 - ea) * (1 - ew) * Y' := by
      nlinarith [mul_nonneg (mul_nonneg hea hew) hY']
    nlinarith [mul_nonneg (add_nonneg hea hew) hQ]
  have hc : 1 - Ec - ρ ≤ (1 - Ec) * (1 - ρ) := by nlinarith [mul_nonneg hEc hρ]
  have hd : (1 - (ea + ew + Ec + ρ)) * (Q + Y') ≤ ((1 - ea - ew) * (Q + Y')) * (1 - Ec - ρ) := by
    have : 0 ≤ Q + Y' := add_nonneg hQ hY'
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hea hew) (add_nonneg hEc hρ)) this]
  have he : ((1 - ea - ew) * (Q + Y')) * (1 - Ec - ρ) ≤ X * ((1 - Ec) * (1 - ρ)) := by
    have hz0 : 0 ≤ (1 - ea - ew) * (Q + Y') := mul_nonneg (by linarith) (add_nonneg hQ hY')
    calc _ ≤ ((1 - ea - ew) * (Q + Y')) * ((1 - Ec) * (1 - ρ)) := mul_le_mul_of_nonneg_left hc hz0
      _ ≤ _ := mul_le_mul_of_nonneg_right hZ (mul_nonneg (by linarith) (by linarith))
  linarith [hRw, ha, hb, hd, he]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAlg.mid_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_alg

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAlg
