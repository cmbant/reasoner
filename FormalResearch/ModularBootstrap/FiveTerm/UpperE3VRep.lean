module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause2
public import FormalResearch.ModularBootstrap.Bessel.VAsymptotic
public import FormalResearch.ModularBootstrap.WeightAxioms.ComplexAsymptotics

/-!
# The Cardy weight on the band and the weight identity (`E3`, third clause)

`V(c'x²/3) e^{-c'L(x)} = (Q(x) + r_V)/√(2π c' L(x))`, `|r_V| ≤ (96 + 60/x_s)/c'` (`besselV_asymptotic`), and
`(2/√(x F'(v_x))) · (2c'x/3)/√(2π c' L(x)) = √c' √(ρ_U'(x))/π`.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

lemma V_repOf (prob : Crossing.FixedWeightProblem) {xs : ℝ} (hxs : 0 < xs) :
    ∃ CV : ℝ, 0 ≤ CV ∧ ∀ {c x : ℝ}, max 1 (24 * prob.totalShift) ≤ c → xs ≤ x →
      ∃ rV : ℝ, |rV| ≤ CV / c ∧
        prob.cardyV (c / 12) (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) =
          (2 * x) ^ (prob.w - 1) * (prob.nullPoly (Real.exp (-(4 * π * x))) + rV) /
            √(2 * π * (c * Lfun x)) := by
  obtain ⟨CV, hCV, hasy⟩ := WeightAxioms.cardyV_asymptotic_real prob hxs
  refine ⟨CV, hCV, fun {c x} hc hx => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hxs hx
  have hLpos : 0 < c * Lfun x := by unfold Lfun; positivity
  have hA : 0 < Bessel.besselAs (c * Lfun x) := Bessel.besselAs_pos hLpos
  have hpx : 0 < (2 * x) ^ (prob.w - 1) := by positivity
  have h1 := hasy hc hx
  have hL : c * (2 * π * x / 3) = c * Lfun x := by unfold Lfun; ring
  have hneg : -4 * π * x = -(4 * π * x) := by ring
  rw [hL, hneg] at h1
  set V0 := prob.cardyV (c / 12) (c * x ^ 2 / 3) with hV0
  set A0 := Bessel.besselAs (c * Lfun x) with hA0
  set r := V0 / ((2 * x) ^ (prob.w - 1) * A0) - prob.nullPoly (Real.exp (-(4 * π * x))) with hr
  refine ⟨r, h1, ?_⟩
  have key : V0 = (2 * x) ^ (prob.w - 1) * A0 * (prob.nullPoly (Real.exp (-(4 * π * x))) + r) := by
    rw [hr]; field_simp; ring
  have hexp : Real.exp (c * Lfun x) * Real.exp (-(c * Lfun x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [key, hA0]
  unfold Bessel.besselAs
  calc (2 * x) ^ (prob.w - 1) * (Real.exp (c * Lfun x) / √(2 * π * (c * Lfun x))) *
        (prob.nullPoly (Real.exp (-(4 * π * x))) + r) * Real.exp (-(c * Lfun x))
      = (2 * x) ^ (prob.w - 1) * (prob.nullPoly (Real.exp (-(4 * π * x))) + r) *
          (Real.exp (c * Lfun x) * Real.exp (-(c * Lfun x))) / √(2 * π * (c * Lfun x)) := by ring
    _ = (2 * x) ^ (prob.w - 1) * (prob.nullPoly (Real.exp (-(4 * π * x))) + r) /
          √(2 * π * (c * Lfun x)) := by rw [hexp, mul_one]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.V_repOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V_repOf

lemma V_rep {c x xs : ℝ} (hxs : 0 < xs) (hx : xs ≤ x) (hc : 48 + 4 / xs ≤ c) :
    ∃ rV : ℝ, |rV| ≤ (96 + 60 / xs) / c ∧
      Vker c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) = (Qfun x + rV) / √(2 * π * (c * Lfun x)) := by
  have h4 : 0 < 4 / xs := by positivity
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hxs hx
  have ha : (2 : ℝ) ≤ c / 12 := by linarith
  have ht0 : 0 ≤ c * x ^ 2 / 3 := by positivity
  have hV : Vker c (c * x ^ 2 / 3) = Bessel.besselV (c / 12) (c * x ^ 2 / 3) := by
    unfold Vker
    rw [Mixtures.ofProblem_cardyV]
    exact Integration.virasoro_cardyV_eq_besselV ha ht0
  have hasy := Bessel.besselV_asymptotic hxs hc hx
  have hL : c * Bessel.besselL x = c * Lfun x := by unfold Bessel.besselL Lfun; ring
  rw [hL] at hasy
  have hLpos : 0 < c * Lfun x := by unfold Lfun; positivity
  have hA : 0 < Bessel.besselAs (c * Lfun x) := Bessel.besselAs_pos hLpos
  set V0 := Bessel.besselV (c / 12) (c * x ^ 2 / 3) with hV0
  set A0 := Bessel.besselAs (c * Lfun x) with hA0
  set r := V0 / A0 - Qfun x with hr
  refine ⟨r, hasy, ?_⟩
  have key : V0 = A0 * (Qfun x + r) := by
    rw [hr]; field_simp; ring
  rw [hV, key, hA0]
  unfold Bessel.besselAs
  have hsq : 0 < √(2 * π * (c * Lfun x)) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.exp_neg]
  field_simp

lemma weight_ms {c x : ℝ} (hx : xiStar < x) (hc : 0 < c) :
    2 / √(x * edgeF' (edgeV x)) * ((2 * c * x / 3) / √(2 * π * (c * Lfun x))) =
      √c * √(rhoUDeriv x) / π := by
  have hpi := Real.pi_pos
  have hx0 : 0 < x := lt_trans xiStar_pos hx
  have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hx)
  rw [edgeF'_edgeV_eq hx]
  have hden : √(x * ((4 / 3) / rhoUDeriv x)) * √(2 * π * (c * Lfun x)) = 4 * π * x * √c / (3 * √(rhoUDeriv x)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsc := Real.sqrt_pos.mpr hc
    have hsD := Real.sqrt_pos.mpr hD
    rw [Real.sqrt_eq_iff_mul_self_eq (by unfold Lfun; positivity) (by positivity)]
    have e1 : (√c) ^ 2 = c := Real.sq_sqrt hc.le
    have e2 : (√(rhoUDeriv x)) ^ 2 = rhoUDeriv x := Real.sq_sqrt hD.le
    unfold Lfun
    field_simp
    nlinarith [e1, e2]
  have hs1 : 0 < √(x * ((4 / 3) / rhoUDeriv x)) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < √(2 * π * (c * Lfun x)) := Real.sqrt_pos.mpr (by unfold Lfun; positivity)
  have hsc := Real.sqrt_pos.mpr hc
  have hsD := Real.sqrt_pos.mpr hD
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) hpi.ne']
  have e1 : (√c) ^ 2 = c := Real.sq_sqrt hc.le
  calc 2 * (2 * c * x / 3) * π
      = √c * √(rhoUDeriv x) * (4 * π * x * √c / (3 * √(rhoUDeriv x))) := by
        field_simp
        nlinarith [e1]
    _ = √c * √(rhoUDeriv x) * (√(x * (4 / 3 / rhoUDeriv x)) * √(2 * π * (c * Lfun x))) := by rw [hden]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
