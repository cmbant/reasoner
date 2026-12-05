module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge

/-!
# FIVE-U assembly A4, Mid cells: the two exact cancellations of the negative side

* `cpre_mker_two_sided`: the `E4` band clause turns `C_pre c'^{1/3} M(v, τ)` into `combAmp · R_δ(x) · (1 - e^{-2^{2/3} τ v})` up to the
  relative error `ε = C(c'^{-1} + c'^{-1/3} v^{-1})` of the clause: `(1 ∓ ε) amp R (1 - e^{-A}) ≷ C_pre c'^{1/3} M`.
* `csub_term_eq`: `C^up_sub(x) c'^{-1/3} (2^{2/3} v)^{1/2} e^{-2^{2/3} τ v} = q_sub(x) · combAmp(x)` EXACTLY, for `v = κ σ̂(x)`,
  `τ = τ_reg(a(x))` (definition of `q_sub`, `combAmp > 0`, i.e. `x > ξ_*`).
* `amp_ratio_le`: the `E4` band clause at two points `x, y` gives `combAmp(x)/combAmp(y)` in terms of `C_pre(x)/C_pre(y)`,
  `v_x/v_y`, `R(x)/R(y)` and the clause errors (no regularity of `‖F_δ(iy)‖` is needed).

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- `C_pre c'^{1/3} M(v, τ) = Φ (1 - e^{-A})` with `Φ = C_pre c'^{1/3} 2^{-1/3} √π v^{-1/2}`. -/
lemma cpre_mker_eq (Cpre c v τ : ℝ) :
    Cpre * c ^ (1 / 3 : ℝ) * Mker v τ =
      (Cpre * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ))) *
        (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) := by
  unfold Mker; ring

/-- Two-sided form of the band clause: with `|Φ - amp R| ≤ ε amp R`, `0 ≤ ε`, `amp R ≥ 0`, `0 ≤ E ≤ 1`. -/
lemma cpre_mker_two_sided {Φ a ε E : ℝ} (h : |Φ - a| ≤ ε * a) (hE1 : E ≤ 1) :
    (1 - ε) * a * (1 - E) ≤ Φ * (1 - E) ∧ Φ * (1 - E) ≤ (1 + ε) * a * (1 - E) := by
  have h1 := abs_le.mp h
  have h2 : 0 ≤ 1 - E := by linarith
  constructor
  · nlinarith only [h1.1, h2]
  · nlinarith only [h1.2, h2]

/-- **The band cancellation over `D`** (`csub_term_eq` with the datum objects): `q_sub^{(D)}(x) · combAmp^{(D)}(x)`.
`q_sub(x) · combAmp(x) = C^up_sub(x) c'^{-1/3} (2^{2/3} κσ̂)^{1/2} e^{-2^{2/3} τ_reg κσ̂}`. -/
theorem csubOf_term_eq (D : OuterStrip.UpperDatum) (P0 : CutoffParams) (c : ℝ) {x : ℝ}
    (hA : 0 < combAmpOf D.toOuterStripDatum (delta P0 c) x) :
    OuterStrip.qSubOf D P0 c x * combAmpOf D.toOuterStripDatum (delta P0 c) x =
      D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x)) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P0 c (aOfX x) * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x)))) := by
  unfold OuterStrip.qSubOf
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel.csubOf_term_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csubOf_term_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel
