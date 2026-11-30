module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize

/-!
# FIVE-U package E1, the Airy site curve `s_Ai` (Lemma C11 (1), taper derivative clauses)

`airySite_gt`: `s_Ai(a) > 3/4` for `a ≥ 1`; `airySite_chain`: the chain `s, s_1, s_2, s_3` on `a > 1/4`; weighted bounds
`s_1 ≍ a^{-1/3}`, `|s_2| ≤ C s_1/a`, `|s_3| ≤ C s_1/a²` for `a ≥ 1`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `airySite a > 3/4` for `a ≥ 1`. -/
lemma airySite_gt {a : ℝ} (ha : 1 ≤ a) : 3 / 4 < airySite a := by
  have hH := airySite_scaleHyp
  have hmono : MonotoneOn airySite (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro x hx
      exact (hH.d0 x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hH.d0 x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hH.d0 x hx.le).deriv]
      exact (hH.pos x hx.le).le
  have h1 : airySite 1 = |airyZero 1| / kappaComb := by
    simpa using (airySite_nodes (k := 1) le_rfl)
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have h2 : 3 / 4 < |airyZero 1| / kappaComb := by
    rw [lt_div_iff₀ kappaComb_pos, habs]; nlinarith
  exact lt_of_lt_of_le h2 (h1 ▸ hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha)

/-- The derivative chain of the Airy site curve on `a > 1/4`. -/
lemma airySite_chain {a : ℝ} (ha : 1 / 4 < a) : Ch airySite airySite1 airySite2 airySite3 a := by
  have hv0 : ∀ x, 1 / 2 ≤ |x| → airyBump x = 0 := fun x hx => (airyBump_of_abs_ge hx).1
  have hv1 : ∀ x, 1 / 2 ≤ |x| → airyBump1 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.1
  have hv2 : ∀ x, 1 / 2 ≤ |x| → airyBump2 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.2.1
  have hv3 : ∀ x, 1 / 2 ≤ |x| → airyBump3 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.2.2
  exact ⟨(hasDerivAt_airySiteMain ha).add (hasDerivAt_airySiteSum hv0 hv1 hasDerivAt_airyBump a),
    (hasDerivAt_airySiteMain1 ha).add (hasDerivAt_airySiteSum hv1 hv2 hasDerivAt_airyBump1 a),
    (hasDerivAt_airySiteMain2 ha).add (hasDerivAt_airySiteSum hv2 hv3 hasDerivAt_airyBump2 a)⟩


lemma mul_rpow_neg_third {a : ℝ} (ha : 0 < a) : a * a ^ (-(1 / 3) : ℝ) = a ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_one_add' ha.le (by norm_num)]; norm_num

/-- `s_1 ≤ 50002 a^{-1/3}` for `a ≥ 1`. -/
lemma airySite1_upper {a : ℝ} (ha : 1 ≤ a) : airySite1 a ≤ 50002 * a ^ (-(1 / 3) : ℝ) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨-, h1, -, -⟩ := airySite_close ha
  have h2 : airySite1 a ≤ airySitePhi1 a + 50000 * a ^ (-(7 / 3) : ℝ) := by
    have := (le_abs_self _).trans h1
    linarith
  have h3 : a ^ (-(7 / 3) : ℝ) ≤ a ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have h4 : airySitePhi1 a ≤ 2 * a ^ (-(1 / 3) : ℝ) := by
    unfold airySitePhi1
    have h5 : (a / 2) ≤ a - 1 / 4 := by linarith
    have h6 : (a - 1 / 4) ^ (-(1 / 3) : ℝ) ≤ (a / 2) ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h5 (by norm_num)
    have h7 : (a / 2) ^ (-(1 / 3) : ℝ) = a ^ (-(1 / 3) : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow ha0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) , div_eq_mul_inv, inv_inv]
    have h8 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hp : 0 ≤ a ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
    nlinarith only [h6, h7, h8, hp]
  nlinarith only [h2, h3, h4]

/-- The jet bounds of `A = λ s_Ai` in terms of the scale `ε = λ a^{2/3}` (`a ≥ 1`):
`ε ≤ 8 a A_1`, `a A_1 ≤ 50002 ε`, `|A_2| a ≤ 400000 A_1`, `|A_3| a² ≤ 400000 A_1`. -/
lemma airyA_bounds {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) :
    epsA c a ≤ 8 * (a * (lam c * airySite1 a)) ∧ a * (lam c * airySite1 a) ≤ 50002 * epsA c a ∧
      0 ≤ lam c * airySite1 a ∧
      |lam c * airySite2 a| * a ≤ 400000 * (lam c * airySite1 a) ∧
      |lam c * airySite3 a| * a ^ 2 ≤ 400000 * (lam c * airySite1 a) := by
  have ha0 : 0 < a := by linarith
  have hl : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hH := airySite_scaleHyp
  have hs1 := hH.pos a ha
  have e := mul_rpow_neg_third ha0
  have hlow := airySite1_lower ha
  have hup := airySite1_upper ha
  have hp : 0 ≤ a ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  refine ⟨?_, ?_, by positivity, ?_, ?_⟩
  · unfold epsA
    rw [← e]
    nlinarith only [mul_le_mul_of_nonneg_left hlow (mul_nonneg hl.le ha0.le)]
  · unfold epsA
    rw [← e]
    nlinarith only [mul_le_mul_of_nonneg_left hup (mul_nonneg hl.le ha0.le)]
  · have := hH.b2 a ha
    rw [abs_mul, abs_of_pos hl]
    have h2 : |airySite2 a| * a ≤ 400000 * airySite1 a := by
      rw [le_div_iff₀ ha0] at this; exact this
    nlinarith only [mul_le_mul_of_nonneg_left h2 hl.le]
  · have := hH.b3 a ha
    rw [abs_mul, abs_of_pos hl]
    have h2 : |airySite3 a| * a ^ 2 ≤ 400000 * airySite1 a := by
      rw [le_div_iff₀ (by positivity)] at this; exact this
    nlinarith only [mul_le_mul_of_nonneg_left h2 hl.le]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
