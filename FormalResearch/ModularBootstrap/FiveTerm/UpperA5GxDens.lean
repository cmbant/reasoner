module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg

/-! # A5 step (3.2a): the size of the Cardy density

`windowCardyDensity c x <= A c^{-1/3}` for `0 < x0 <= x <= X`, `c >= 1`, with `A = 2 X / (3 √(2π L(x0)) F_const)`.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5WindowCardy UpperE3

/-- General-weight uniform `O(c^{-1/3})` upper bound on `windowCardyDensityOf D` on compact
`[x0, X] ⊂ (0, ∞)` (`cts:upper-vac`, `ctu:V-exp`). -/
theorem cd_leOf (D : UpperDatum) {x0 X : ℝ} (hx0 : 0 < x0) (hX : x0 ≤ X) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℝ, 1 ≤ c → ∀ x : ℝ, x0 ≤ x → x ≤ X →
      windowCardyDensityOf D c x ≤ A * c ^ (-(1 / 3) : ℝ) := by
  have hξ := hx0
  have hpi := Real.pi_pos
  set L0 : ℝ := Lfun x0 with hL0
  have hL0p : 0 < L0 := by rw [hL0]; unfold Lfun; positivity
  have hFc := FcConstOf_pos D
  set A : ℝ := (2 * X) ^ (D.prob.w - 1) * (2 * X) / (3 * Real.sqrt (2 * π * L0) * FcConstOf D) with hA
  refine ⟨A, ?_, fun c hc x hx hxX => ?_⟩
  · rw [hA]
    have : 0 ≤ X := by linarith only [hξ, hX]
    positivity
  have hc0 : 0 < c := by linarith only [hc]
  have hxp : 0 < x := by linarith only [hξ, hx]
  have hQ0 : 0 ≤ D.prob.nullPoly (Real.exp (-(4 * π * x))) :=
    (UpperA5WindowCardy.nullPoly_exp_pos D.prob hxp).le
  have hQ1 : D.prob.nullPoly (Real.exp (-(4 * π * x))) ≤ 1 :=
    D.prob.nullPoly_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith only [hpi, hxp]))
  have hpow : (2 * x) ^ (D.prob.w - 1) ≤ (2 * X) ^ (D.prob.w - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hxX]) _
  have hnum : (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) ≤
      (2 * X) ^ (D.prob.w - 1) := by
    calc (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x)))
        ≤ (2 * x) ^ (D.prob.w - 1) * 1 := mul_le_mul_of_nonneg_left hQ1 (by positivity)
      _ = (2 * x) ^ (D.prob.w - 1) := mul_one _
      _ ≤ (2 * X) ^ (D.prob.w - 1) := hpow
  have hLx : L0 ≤ Lfun x := by
    rw [hL0]; unfold Lfun; nlinarith only [hx, hpi]
  have hsq : Real.sqrt (2 * π * L0) * Real.sqrt c ≤ Real.sqrt (2 * π * (c * Lfun x)) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : 0 ≤ 2 * π * c := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hLx this]
  have hs0 : 0 < Real.sqrt (2 * π * L0) * Real.sqrt c := by positivity
  have hF : FcOf D c = FcConstOf D * c ^ (5 / 6 : ℝ) := FcOf_eq D hc0
  have hc56 : 0 < c ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hkey : c / (Real.sqrt c * c ^ (5 / 6 : ℝ)) = c ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc c / (c ^ (1 / 2 : ℝ) * c ^ (5 / 6 : ℝ)) = c ^ (1 : ℝ) / c ^ ((1 / 2 : ℝ) + 5 / 6) := by
          rw [Real.rpow_add hc0, Real.rpow_one]
      _ = c ^ ((1 : ℝ) - ((1 / 2 : ℝ) + 5 / 6)) := (Real.rpow_sub hc0 _ _).symm
      _ = c ^ (-(1 / 3) : ℝ) := by norm_num
  unfold windowCardyDensityOf
  rw [hF]
  have h1 : (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) /
      Real.sqrt (2 * π * (c * Lfun x)) ≤
      (2 * X) ^ (D.prob.w - 1) / (Real.sqrt (2 * π * L0) * Real.sqrt c) := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le hs0 hsq) hs0]
    have hX0 : 0 ≤ X := by linarith only [hξ, hX]
    exact mul_le_mul hnum hsq hs0.le (by positivity)
  have h2 : 2 * c * x / 3 ≤ 2 * c * X / 3 := by nlinarith only [hxX, hc0]
  calc (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) /
        Real.sqrt (2 * π * (c * Lfun x)) * (2 * c * x / 3) / (FcConstOf D * c ^ (5 / 6 : ℝ))
      ≤ (2 * X) ^ (D.prob.w - 1) / (Real.sqrt (2 * π * L0) * Real.sqrt c) * (2 * c * X / 3) /
          (FcConstOf D * c ^ (5 / 6 : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hX0 : 0 ≤ X := by linarith only [hξ, hX]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = A * (c / (Real.sqrt c * c ^ (5 / 6 : ℝ))) := by
        rw [hA]; have := Real.sqrt_pos.mpr hc0; field_simp
    _ = A * c ^ (-(1 / 3) : ℝ) := by rw [hkey]

theorem cd_le {x0 X : ℝ} (hx0 : 0 < x0) (hX : x0 ≤ X) : ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℝ, 1 ≤ c → ∀ x : ℝ, x0 ≤ x → x ≤ X →
    windowCardyDensity c x ≤ A * c ^ (-(1 / 3) : ℝ) := by
  simpa only [windowCardyDensityOf_virasoro] using cd_leOf virasoroUpperDatum hx0 hX

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens.cd_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cd_leOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens.cd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cd_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens
