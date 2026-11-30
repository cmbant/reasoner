module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveDefs
public import FormalResearch.ModularBootstrap.Integrality.ReserveCore

/-!
# The constants `κ_N^res`, `p_N` at `m₀ = 1` (`int:hb-reserve`, `int:kappa-hb`)

For the Airy datum `ShellHBData.airy` (`N = Ai`, `m₀ = 1`, `z₁ = a₁`, `ω₁ = Ai'(a₁)⁻²`,
`G_N = airyExtremal`), the constants of `integrality.tex`, Theorem INT-2HB (`int:hb-reserve`) reduce to those of
Theorem INT-2 (`int:reserve`): `κ_N^res = κ_*^res = 1/(2 c_* L_*)` (`kappaRes`) and `p_N = 1/2`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.ConcreteBootstrap FormalResearch.ModularBootstrap.Stability

/-- `‖G_N‖₁ = 2 L_*` at `m₀ = 1`. -/
lemma hbMass_airy : hbMass ShellHBData.airy = 2 * LStar := by
  unfold hbMass
  rw [two_mul_LStar_eq_quantC1Mass]
  rfl

/-- **`κ_N^res` at `m₀ = 1`** (`int:kappa-hb`): `hbKappa ShellHBData.airy = κ_*^res = 1/(2 c_* L_*)`. -/
theorem hbKappa_airy : hbKappa ShellHBData.airy = kappaRes := by
  have hL := LStar_pos
  have hc := cStar_pos
  have hAi : airyAi' (airyZero 1) ≠ 0 := by
    have := airyNodeWeight_pos 0
    unfold airyNodeWeight at this
    intro h
    rw [airyNode_zero] at this
    simp [h] at this
  have hω : hbQuadWeight ShellHBData.airy ShellHBData.airy.tm = 1 / airyAi' (airyZero 1) ^ 2 := by
    have := hbQuadWeight_airy_eq 0
    rw [airyNode_zero] at this
    exact this
  have hslope : hbSlope ShellHBData.airy = airyAi' (airyZero 1) ^ 2 / (2 * LStar) := by
    unfold hbSlope
    rw [hbMass_airy]
    have : (deriv ShellHBData.airy.G (ShellHBData.airy.tm : ℂ)) =
        ((-(airyAi' (airyZero 1)) ^ 2 : ℝ) : ℂ) := airyExtremal_deriv_a1
    rw [this, Complex.ofReal_re]
    ring
  unfold hbKappa kappaRes
  rw [hω, hslope]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hbKappa_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hbKappa_airy

/-- **`p_N` at `m₀ = 1`**: `hbPN ShellHBData.airy = 1/2`. -/
theorem hbPN_airy : hbPN ShellHBData.airy = 1 / 2 := by
  have hL := LStar_pos
  have hiC : Integrable (fun u : ℝ => airyExtremal (u : ℂ)) := airyExtremal_integrable
  have hiRe : Integrable (fun u : ℝ => (airyExtremal (u : ℂ)).re) := hiC.re
  have hzero : ∫ u : ℝ, (airyExtremal (u : ℂ)).re = 0 := by
    have h2 : ∫ u : ℝ, (airyExtremal (u : ℂ)).re = (∫ u : ℝ, airyExtremal (u : ℂ)).re :=
      integral_re hiC
    rw [h2, airyExtremal_integral]; rfl
  have hsplit :
      (∫ u in Iic (airyZero 1), (airyExtremal (u : ℂ)).re) +
        ∫ u in Ioi (airyZero 1), (airyExtremal (u : ℂ)).re =
      ∫ u : ℝ, (airyExtremal (u : ℂ)).re := by
    simpa only [compl_Iic] using integral_add_compl measurableSet_Iic hiRe
  have hIoi_L : -(∫ u in Ioi (airyZero 1), (airyExtremal (u : ℂ)).re) = LStar := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [airyExtremal_re, neg_neg]
  have hiic : ∫ u in Iic (airyZero 1), (airyExtremal (u : ℂ)).re = LStar := by
    rw [hzero] at hsplit
    linarith [hIoi_L]
  unfold hbPN ShellHBData.normG
  have : ∫ x in Iic ShellHBData.airy.tm, (ShellHBData.airy.G (x : ℂ)).re /
      ∫ y : ℝ, ‖ShellHBData.airy.G (y : ℂ)‖ =
      (∫ x in Iic (airyZero 1), (airyExtremal (x : ℂ)).re) / hbMass ShellHBData.airy := by
    rw [integral_div]
    rfl
  rw [this, hiic, hbMass_airy]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hbPN_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hbPN_airy

end FormalResearch.ModularBootstrap.Integrality
