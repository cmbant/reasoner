module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubHolo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCSigmaTwoSided
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCWindow

/-!
# FIVE-U package E1, the tip window for the chart objects (middle band)

One window `ξ_* < x < ξ_* + r_W` on which `|a(x)| < r_0` (so `δ/C_σ ≤ σ_δ(a(x)) ≤ C_σ δ`, `sigmaDelta_two_sided`),
`|C^up_sub(x)| ≤ C_s` (`ecsubReg`) and `y(x) ≤ 1/2`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- Tip window constants (`σ_δ ≍ δ`, `|D.CsubUp| ≤ C_s`, `y ≤ 1/2`) over `D : UpperDatum`. -/
lemma window_constOf (D : UpperDatum) : ∃ rW δ₀ Cσ Cs : ℝ, 0 < rW ∧ rW ≤ 1 ∧ 0 < δ₀ ∧ 0 < Cσ ∧ 0 < Cs ∧
    ∀ x : ℝ, xiStar < x → x < xiStar + rW →
      (∀ δ : ℝ, 0 < δ → δ < δ₀ →
        δ / Cσ ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ Cσ * δ) ∧
      |D.CsubUp x| ≤ Cs ∧ yOfX x ≤ 1 / 2 := by
  obtain ⟨r₀, δ₀, Cσ, hr₀, hδ₀, hCσ, hσ⟩ := sigmaDelta_two_sided
  obtain ⟨rw1, hrw1, hA⟩ := aOfX_abs_lt r₀ hr₀
  obtain ⟨r0e, Ce, hr0e, hCe, hC⟩ := D.hCsubUp_bdd
  have hpi := Real.pi_pos
  have hC1 : 0 < C1c := Real.cosh_pos _
  have hS1 : 0 < S1c + 1 := by
    have : 0 < S1c := Real.sinh_pos_iff.mpr (by have := xiStar_pos; positivity)
    linarith
  set Cy : ℝ := C1c * π * (S1c + 1) / 8 with hCy
  have hCy0 : 0 < Cy := by positivity
  refine ⟨min (min rw1 r0e) (min 1 (1 / (4 * Cy))), δ₀, Cσ, Ce, by positivity, min_le_of_right_le (min_le_left _ _),
    hδ₀, hCσ, hCe, fun x hx hxr => ?_⟩
  have hm : x - xiStar < min (min rw1 r0e) (min 1 (1 / (4 * Cy))) := by linarith
  simp only [lt_min_iff] at hm
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hm
  refine ⟨fun δ hδ hδ1 => hσ (aOfX x) δ (hA x (by rw [abs_of_pos (sub_pos.mpr hx)]; exact h1)) hδ hδ1, ?_, ?_⟩
  · exact hC x hx (by linarith)
  · have hy := yOfX_sq_le' hx h3.le
    rw [← hCy] at hy
    have : yOfX x ^ 2 ≤ 1 / 4 := by
      have h5 : Cy * (x - xiStar) ≤ Cy * (1 / (4 * Cy)) := mul_le_mul_of_nonneg_left h4.le hCy0.le
      have h6 : Cy * (1 / (4 * Cy)) = 1 / 4 := by field_simp
      linarith only [hy, h5, h6]
    have h7 := (yOfX_mem hx).1
    nlinarith only [this, h7]

/-- Tip window constants, Virasoro instance of `window_constOf`. -/
lemma window_const : ∃ rW δ₀ Cσ Cs : ℝ, 0 < rW ∧ rW ≤ 1 ∧ 0 < δ₀ ∧ 0 < Cσ ∧ 0 < Cs ∧
    ∀ x : ℝ, xiStar < x → x < xiStar + rW →
      (∀ δ : ℝ, 0 < δ → δ < δ₀ →
        δ / Cσ ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ Cσ * δ) ∧
      |CsubUp x| ≤ Cs ∧ yOfX x ≤ 1 / 2 :=
  window_constOf virasoroUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.window_constOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_constOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
