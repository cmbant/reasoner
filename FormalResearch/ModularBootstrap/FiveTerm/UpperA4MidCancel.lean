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

/-- `q_sub(x) · combAmp(x) = C^up_sub(x) c'^{-1/3} (2^{2/3} κσ̂)^{1/2} e^{-2^{2/3} τ_reg κσ̂}`. -/
theorem csub_term_eq (P0 : CutoffParams) (c : ℝ) {x : ℝ} (hA : 0 < combAmp (delta P0 c) x) :
    qSub P0 c x * combAmp (delta P0 c) x =
      CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * (kappaComb * sigmaHat P0 c x)) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P0 c (aOfX x) * (kappaComb * sigmaHat P0 c x)))) := by
  have hA' : combAmp (delta P0 c) x =
      2 * ‖fDelta Gout (delta P0 c) (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ) := rfl
  unfold qSub
  rw [← hA']
  field_simp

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

/-- **Band clause at two points** (`Φ_x ≈ amp_x R_x`, `Φ_y ≈ amp_y R_y`): the ratio
`amp_x R_x/(amp_y R_y)` is within the clause errors of `Φ_x/Φ_y`.  Stated multiplicatively:
`amp_x R_x · Φ_y ≤ (1+ε_y)/(1-ε_x) · amp_y R_y · Φ_x`, and the reverse. -/
lemma amp_ratio_le {Φx Φy ax ay εx εy : ℝ} (hx : |Φx - ax| ≤ εx * ax) (hy : |Φy - ay| ≤ εy * ay)
    (hax : 0 ≤ ax) (hay : 0 ≤ ay) (hεx : εx < 1) (hεy : εy < 1) (hεx0 : 0 ≤ εx) :
    (1 - εx) * (1 - εy) * (ax * ay) ≤ Φx * Φy ∧ Φx * Φy ≤ (1 + εx) * (1 + εy) * (ax * ay) := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  have a1 : (1 - εx) * ax ≤ Φx := by nlinarith only [h1.1]
  have a2 : Φx ≤ (1 + εx) * ax := by nlinarith only [h1.2]
  have b1 : (1 - εy) * ay ≤ Φy := by nlinarith only [h2.1]
  have b2 : Φy ≤ (1 + εy) * ay := by nlinarith only [h2.2]
  have p1 : 0 ≤ (1 - εx) * ax := mul_nonneg (by linarith) hax
  have p2 : 0 ≤ (1 - εy) * ay := mul_nonneg (by linarith) hay
  constructor
  · nlinarith only [mul_le_mul a1 b1 p2 (p1.trans a1)]
  · have := mul_le_mul a2 b2 (p2.trans b1) (by nlinarith only [hεx0, hax])
    nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel.csub_term_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csub_term_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel.csubOf_term_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csubOf_term_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel
