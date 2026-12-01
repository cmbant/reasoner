module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma

/-!
# FIVE-U package E8, part 52: `τ` and `1/τ` in the tip gauge (step C5.2d, factor `Υ`)

`tau_regX`: `langerTau` is `RegX ξ_* r` for `r ≤ 1` (`tau_jet`: `|τ'| ≤ B`, `|τ''| ≤ B/ρ`; `τ ≥ (4/5) ρ`: `langerTau_ge_lin`), constant `5B/4`.
`tau_wOn`, `tauInv_wOn`: `s ↦ τ(ξ_* + r/s)` and its inverse are `WOn A` for every `A` (constants independent of `r ≤ 1` and `A`).
This is the term `|a_1| λ/(κ τ(x))` of the exponent of `Υ` (`tip_exponent_eq`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-- `τ` is tip-gauge regular. -/
theorem tau_regX : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    RegX xiStar r langerTau (deriv langerTau) (deriv (deriv langerTau)) C := by
  obtain ⟨B, hB, hj, -⟩ := tau_jet
  refine ⟨5 * B / 4, by positivity, fun r hr hr1 => ⟨by positivity, fun x hx _ => (hj.1 x hx).1, fun x hx _ => (hj.1 x hx).2.1,
    fun x hx _ => langerTau_pos_of_gt hx, fun x hx hxr => ?_, fun x hx hxr => ?_⟩⟩
  · have hρ : 0 < x - xiStar := sub_pos.2 hx
    obtain ⟨-, h1, -, -⟩ := hj.2 x hx (by linarith)
    rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one] at h1
    have hl := langerTau_ge_lin hx.le
    rw [le_div_iff₀ hρ]
    nlinarith only [h1, hl, hB, hρ]
  · have hρ : 0 < x - xiStar := sub_pos.2 hx
    obtain ⟨-, -, h2, -⟩ := hj.2 x hx (by linarith)
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at h2
    have hl := langerTau_ge_lin hx.le
    rw [le_div_iff₀ (by positivity)]
    have : B * (x - xiStar)⁻¹ * (x - xiStar) ^ 2 = B * (x - xiStar) := by field_simp
    nlinarith only [h2, hl, hB, hρ, this, mul_le_mul_of_nonneg_right h2 (sq_nonneg (x - xiStar))]

/-- `τ(ξ_* + r/s)` is `WOn`. -/
theorem tau_wOn : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ A : ℝ, WOn A (fun s => langerTau (xiStar + r / s)) C := by
  obtain ⟨C, hC, h⟩ := tau_regX
  exact ⟨3 * C, by positivity, fun r hr hr1 A => ⟨_, _, (h r hr hr1).toWeightOn hr A⟩⟩

/-- `1/τ(ξ_* + r/s)` is `WOn`. -/
theorem tauInv_wOn : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ A : ℝ, WOn A (fun s => (langerTau (xiStar + r / s))⁻¹) C := by
  obtain ⟨C, hC, h⟩ := tau_wOn
  exact ⟨_, by positivity, fun r hr hr1 A => (h r hr hr1 A).inv⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.tau_regX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_regX

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.tau_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_wOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.tauInv_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauInv_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
