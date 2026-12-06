module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSinh

/-!
# FIVE-U assembly A4: the logical chain of the Mid cell floor (data-free)

`mid_chain`: from the four ingredients of `E8cellMid` at a point `v` (all as hypotheses on real numbers)
* the window factorisation `Re W = Q · (Pr (1+R))`, `Q = Ai(-v)² pref`, `|R| ≤ ρ`;
* the comb against the shifted Euler product `Eul = (sin²πς + sinh²π√W)/sin²πς`: `Eul e^{-Ec} ≤ Pr`;
* the Airy amplitude `(1 - ea) sin²πς/(π√v) ≤ Ai(-v)²` (`airy_cell_amp`);
* the width `W ≥ (1-δ) η²`, `0 < η ≤ 1/4`, `coshm1 = 2 sinh²(πη)`,
conclude `(1 - (ea + 4δ + Ec + ρ)) (Ai² pref + ½ (v^{-1/2}/π · pref) coshm1) ≤ Re W`.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidChain

open UpperA4MidAlg UpperA4MidSinh

theorem mid_chain {Rw A2 pref v ς W η δ Pr R ea Ec ρ cm : ℝ} (hv : 0 < v) (hpref : 0 ≤ pref) (hA2 : 0 ≤ A2)
    (hs : Real.sin (π * ς) ≠ 0) (_hW : 0 ≤ W) (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hWη : (1 - δ) * η ^ 2 ≤ W) (hea : 0 ≤ ea) (hEc : 0 ≤ Ec) (hρ : 0 ≤ ρ) (hR : |R| ≤ ρ)
    (h0 : 0 ≤ Pr * (1 + R)) (h1 : Rw = A2 * pref * (Pr * (1 + R)))
    (h2 : (Real.sin (π * ς) ^ 2 + Real.sinh (π * Real.sqrt W) ^ 2) / Real.sin (π * ς) ^ 2 * Real.exp (-Ec) ≤ Pr)
    (h3 : (1 - ea) * (Real.sin (π * ς) ^ 2 / (π * √v)) ≤ A2) (hcm : cm = 2 * Real.sinh (π * η) ^ 2) :
    (1 - (ea + 4 * δ + Ec + ρ)) * (A2 * pref + 1 / 2 * (v ^ (-(1 / 2) : ℝ) / π * pref) * cm) ≤ Rw := by
  have hpi := Real.pi_pos
  have hsv : 0 < √v := Real.sqrt_pos.2 hv
  have hV : 0 < π * √v := mul_pos hpi hsv
  have hs2 : 0 < Real.sin (π * ς) ^ 2 := by positivity
  have hvr : v ^ (-(1 / 2) : ℝ) / π = 1 / (π * √v) := by
    rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]; field_simp
  set s2 := Real.sin (π * ς) ^ 2 with hs2def
  set sh2 := Real.sinh (π * Real.sqrt W) ^ 2 with hsh2
  set Q := A2 * pref with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hA2 hpref
  set Y := pref * (sh2 / (π * √v)) with hY
  set Y' := 1 / 2 * (v ^ (-(1 / 2) : ℝ) / π * pref) * cm with hY'
  have hY'e : Y' = pref * (Real.sinh (π * η) ^ 2 / (π * √v)) := by
    rw [hY', hvr, hcm]; ring
  have hY'0 : 0 ≤ Y' := by rw [hY'e]; positivity
  have hsc := sinh_sq_cmp hη hη1 hWη hδ0 hδ1
  have h4 : (1 - 4 * δ) * Y' ≤ Y := by
    rw [hY'e, hY]
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsc hV.le) hpref
    calc _ = pref * ((1 - 4 * δ) * Real.sinh (π * η) ^ 2 / (π * √v)) := by ring
      _ ≤ _ := this
  have h3' : (1 - ea) * Y ≤ (s2 / s2) * 0 + Q * (sh2 / s2) := by
    have hq : (1 - ea) / (π * √v) ≤ A2 / s2 := by
      rw [le_div_iff₀ hs2]
      calc (1 - ea) / (π * √v) * s2 = (1 - ea) * (s2 / (π * √v)) := by ring
        _ ≤ A2 := h3
    have hsh0 : 0 ≤ sh2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg hpref hsh0)
    calc (1 - ea) * Y = pref * sh2 * ((1 - ea) / (π * √v)) := by rw [hY]; ring
      _ ≤ pref * sh2 * (A2 / s2) := this
      _ = _ := by rw [hQ]; field_simp; ring
  have h3'' : Q + (1 - ea) * Y ≤ (s2 + sh2) / s2 * Q := by
    have : (s2 + sh2) / s2 * Q = Q + Q * (sh2 / s2) := by field_simp
    rw [this]; linarith
  have key := mid_alg (Rw := Rw) (Q := Q) (Y := Y) (Y' := Y') (Eul := (s2 + sh2) / s2) (Pr := Pr) (R := R)
    (ea := ea) (ew := 4 * δ) (Ec := Ec) (ρ := ρ) hQ0 hY'0 hea (by linarith) hEc hρ hR h0 h1 h2 h3'' h4
  exact key

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidChain.mid_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_chain

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidChain
