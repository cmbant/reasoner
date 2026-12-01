module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub

/-!
# FIVE-U package E1, algebra for the middle-band heights (Lemma C11 (1))

* `qTheta`: `Q g² e^{-A} ≤ 1 - e^{-A}` from `Q g² ≤ 1/2`, `A ≥ B g²`, `B ≥ 2Q`.
* `rpow_third`: `x^{n/3} = (x^{1/3})^n`.
* `core_pos`, `core_le`: positivity and the upper bound of `Υ (R Θ - q + C_I R Θ S_1 + C_I S_2)`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma qTheta {Q g2 A B : ℝ} (hQ : 0 ≤ Q) (hg : 0 ≤ g2) (hQg : Q * g2 ≤ 1 / 2) (hA : B * g2 ≤ A)
    (hB : 2 * Q ≤ B) (hA0 : 0 ≤ A) : Q * g2 * Real.exp (-A) ≤ 1 - Real.exp (-A) := by
  have hex : 0 < Real.exp (-A) := Real.exp_pos _
  have hex1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hQg0 : 0 ≤ Q * g2 := mul_nonneg hQ hg
  have h1 : Q * g2 * Real.exp (-A) ≤ Q * g2 := by nlinarith only [hQg0, hex1]
  by_cases hA1 : 1 ≤ A
  · have h2 : Real.exp (-A) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp 1 ≥ 2 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith only [h1, h2, h4, hQg]
  · push Not at hA1
    -- `1 - e^{-A} ≥ A/2` for `A < 1`
    have h5 : 1 + A ≤ Real.exp A := by have := Real.add_one_le_exp A; linarith
    have h6 : Real.exp (-A) * (1 + A) ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp A)⁻¹ * (1 + A) ≤ (Real.exp A)⁻¹ * Real.exp A := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos A).ne'
    have h7 : A / 2 ≤ 1 - Real.exp (-A) := by nlinarith only [h6, hex, hA1, hA0]
    have h8 : Q * g2 ≤ A / 2 := by nlinarith only [hA, hB, hg, hQ, mul_nonneg hg (sub_nonneg.mpr hB)]
    linarith only [h1, h7, h8]

lemma rpow_third {x : ℝ} (hx : 0 < x) (n : ℤ) : x ^ ((n : ℝ) / 3) = (x ^ (1 / 3 : ℝ)) ^ n := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hx.le]; congr 1; ring

/-- Positivity and the upper bound of the pair height numerator. -/
lemma core_bounds {Υ ΥM R Θ q CI S1 S2 Z : ℝ} (hΥ : 0 < Υ) (hΥM : Υ ≤ ΥM) (hR : 0 < R)
    (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ 1) (hq : |q| ≤ R * Θ) (hCI : 1 ≤ CI) (hS1 : 0 ≤ S1) (hS2 : 0 < S2)
    (hCS1 : CI * Θ * S1 ≤ 1) (hCS2 : CI * S2 ≤ Z) :
    0 < Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) ∧
      Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) ≤ ΥM * (3 * R + Z) := by
  have hq1 := abs_le.mp hq
  have hCS20 : 0 < CI * S2 := by positivity
  have hRΘ : 0 ≤ R * Θ := by positivity
  have hS1' : 0 ≤ CI * R * Θ * S1 := by positivity
  have hin : 0 < R * Θ - q + CI * R * Θ * S1 + CI * S2 := by linarith only [hq1.2, hS1', hCS20]
  refine ⟨mul_pos hΥ hin, ?_⟩
  have h1 : R * Θ - q + CI * R * Θ * S1 + CI * S2 ≤ 3 * R + Z := by
    have e : CI * R * Θ * S1 = R * (CI * Θ * S1) := by ring
    have h2 : R * (CI * Θ * S1) ≤ R * 1 := mul_le_mul_of_nonneg_left hCS1 hR.le
    have h3 : R * Θ ≤ R := by nlinarith only [hR, hΘ1]
    linarith only [hq1.1, e, h2, h3, hCS2]
  have hZ : 0 ≤ 3 * R + Z := by linarith only [hin, h1]
  calc Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) ≤ Υ * (3 * R + Z) :=
        mul_le_mul_of_nonneg_left h1 hΥ.le
    _ ≤ ΥM * (3 * R + Z) := mul_le_mul_of_nonneg_right hΥM hZ

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
