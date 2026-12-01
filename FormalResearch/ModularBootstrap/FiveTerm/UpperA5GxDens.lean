module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg

/-! # A5 step (3.2a): the size of the Cardy density

`windowCardyDensity c x <= A c^{-1/3}` for `0 < x0 <= x <= X`, `c >= 1`, with `A = 2 X / (3 √(2π L(x0)) F_const)`.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens

open UpperDesign UpperA5WindowDensity UpperE3

theorem cd_le {x0 X : ℝ} (hx0 : 0 < x0) (hX : x0 ≤ X) : ∃ A : ℝ, 0 ≤ A ∧ ∀ c : ℝ, 1 ≤ c → ∀ x : ℝ, x0 ≤ x → x ≤ X →
    windowCardyDensity c x ≤ A * c ^ (-(1 / 3) : ℝ) := by
  have hξ := hx0
  have hpi := Real.pi_pos
  set L0 : ℝ := Lfun x0 with hL0
  have hL0p : 0 < L0 := by rw [hL0]; unfold Lfun; positivity
  have hFc := FcConst_pos
  set A : ℝ := 2 * X / (3 * Real.sqrt (2 * π * L0) * FcConst) with hA
  refine ⟨A, ?_, fun c hc x hx hxX => ?_⟩
  · rw [hA]
    have : 0 ≤ X := by linarith only [hξ, hX]
    positivity
  have hc0 : 0 < c := by linarith only [hc]
  have hx0 : 0 < x := by linarith only [hξ, hx]
  have hQ0 : 0 ≤ Qfun x := by
    unfold Qfun
    exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) _
  have hQ1 : Qfun x ≤ 1 := by
    unfold Qfun
    have h1 : 0 < Real.exp (-(4 * π * x)) := Real.exp_pos _
    have h2 : 1 - Real.exp (-(4 * π * x)) ≤ 1 := by linarith only [h1]
    have h3 : 0 ≤ 1 - Real.exp (-(4 * π * x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    nlinarith only [h2, h3]
  have hLx : L0 ≤ Lfun x := by
    rw [hL0]; unfold Lfun; nlinarith only [hx, hpi]
  have hsq : Real.sqrt (2 * π * L0) * Real.sqrt c ≤ Real.sqrt (2 * π * (c * Lfun x)) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : 0 ≤ 2 * π * c := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hLx this]
  have hs0 : 0 < Real.sqrt (2 * π * L0) * Real.sqrt c := by positivity
  have hF : FcVir c = FcConst * c ^ (5 / 6 : ℝ) := FcVir_eq hc0
  have hc56 : 0 < c ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hkey : c / (Real.sqrt c * c ^ (5 / 6 : ℝ)) = c ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc c / (c ^ (1 / 2 : ℝ) * c ^ (5 / 6 : ℝ)) = c ^ (1 : ℝ) / c ^ ((1 / 2 : ℝ) + 5 / 6) := by
          rw [Real.rpow_add hc0, Real.rpow_one]
      _ = c ^ ((1 : ℝ) - ((1 / 2 : ℝ) + 5 / 6)) := (Real.rpow_sub hc0 _ _).symm
      _ = c ^ (-(1 / 3) : ℝ) := by norm_num
  unfold windowCardyDensity
  rw [hF]
  have h1 : Qfun x / Real.sqrt (2 * π * (c * Lfun x)) ≤ 1 / (Real.sqrt (2 * π * L0) * Real.sqrt c) := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le hs0 hsq) hs0]
    nlinarith only [hQ0, hQ1, hsq, hs0]
  have h2 : 2 * c * x / 3 ≤ 2 * c * X / 3 := by nlinarith only [hxX, hc0]
  calc Qfun x / Real.sqrt (2 * π * (c * Lfun x)) * (2 * c * x / 3) / (FcConst * c ^ (5 / 6 : ℝ))
      ≤ 1 / (Real.sqrt (2 * π * L0) * Real.sqrt c) * (2 * c * X / 3) / (FcConst * c ^ (5 / 6 : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = A * (c / (Real.sqrt c * c ^ (5 / 6 : ℝ))) := by
        rw [hA]; have := Real.sqrt_pos.mpr hc0; field_simp
    _ = A * c ^ (-(1 / 3) : ℝ) := by rw [hkey]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens.cd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cd_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens
