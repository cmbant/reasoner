module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNeg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel

/-!
# FIVE-U assembly A4, Mid cells: the negative side at `x` in the form of `mid_wire`

`neg_side` composes `neg_mid_pt` with the band-clause cancellation `cpre_mker_two_sided` (`C_pre c^{1/3} M_ker ≤ (1+ε₄) amp R_x (1 - E)`)
and the exact `C_sub` cancellation (`q_x · amp = C_sub c^{-1/3} J`), giving the hypothesis
`gA Ai² - amp P₁ + amp q_x - Erem ≤ H` of `UpperA4MidCmp.mid_wire` with `P₁ = (1+ε₄) R_x (1 - E)`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNegPt

open UpperA4MidNeg UpperA4MidCancel UpperDesign FormalResearch.Special

/-- The remainder `Erem` of the negative side (everything of `neg_mid_pt` that is not a main term). -/
noncomputable def Erem (Cs CB CE C4 c0 S Cpre c v τ : ℝ) : ℝ :=
  Cpre * c ^ (1 / 3 : ℝ) * (C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) +
    Cs * C4 * c ^ (-(1 / 3) : ℝ) / v +
    (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 * 25 * (1 + v) ^ (1 / 2 : ℝ) /
      (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0 * c ^ (1 / 3 : ℝ)) +
    CE * (c ^ (-(2 / 3) : ℝ) * (1 + v) ^ (-(1 / 2) : ℝ) + c⁻¹ +
      c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))

theorem neg_side {Cs CB CE C4 c0 S : ℝ} (hC4 : 0 ≤ C4) (hc0 : 0 < c0) (hS : 0 ≤ S)
    (c v τ x H Cpre Csub B1 Et amp Rx ε4 qx : ℝ) (hc : 1 ≤ c) (hv : 1 ≤ v) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hSx : Real.sqrt (2 * π / (3 * x)) ≤ S) (hCpre : c0 ≤ Cpre) (hCsub : |Csub| ≤ Cs)
    (hB1 : |B1| ≤ CB * c ^ (-(2 / 3) : ℝ))
    (hEt : |Et| ≤ CE * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))))
    (hI : DeltaI v τ - Mker v τ ≤ (1 / 2) * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2) +
        C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ)))
    (hJ : |J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C4 / v)
    (hHid : H = Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ + Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ +
        4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) + Et)
    (hΦ : |Cpre * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) - amp * Rx| ≤
      ε4 * (amp * Rx))
    (hq : qx * amp = Csub * c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))) :
    1 / 4 * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * Cpre * c ^ (1 / 3 : ℝ) * airyAi (-v) ^ 2 -
        amp * ((1 + ε4) * (Rx * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))))) + amp * qx -
        Erem Cs CB CE C4 c0 S Cpre c v τ ≤ H := by
  have h := neg_mid_pt (Cs := Cs) (CB := CB) (CE := CE) (C4 := C4) (c0 := c0) (S := S) hC4 hc0 hS c v τ x H
    Cpre Csub B1 Et hc hv hτ hτ1 hSx hCpre hCsub hB1 hEt hI hJ hHid
  have hE1 : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have : 0 ≤ 2 ^ (2 / 3 : ℝ) * τ * v := by positivity
    linarith
  have hm := cpre_mker_eq Cpre c v τ
  have h2 := (cpre_mker_two_sided hΦ hE1).2
  have hmk : Cpre * c ^ (1 / 3 : ℝ) * Mker v τ ≤ amp * ((1 + ε4) * (Rx * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))))) := by
    rw [hm]; nlinarith only [h2]
  have hq' : amp * qx = Csub * c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) := by rw [← hq]; ring
  unfold Erem
  rw [hq']
  nlinarith only [h, hmk]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNegPt.neg_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neg_side

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNegPt
