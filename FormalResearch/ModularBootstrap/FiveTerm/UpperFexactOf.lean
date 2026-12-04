module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Hol
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-!
# `F_even^exact` over an outer tip datum (`cts:shifted-langer`, `ctu:tip-kernel`)

The definition `FexactOf D` is the object `Fexact` of the exact-CFU shifted Langer identity, with the Virasoro outer function and
tip slope `Ψ_δ` replaced by `D.Gout` and `psiDeltaOf D`.  It sits in this small module (below `UpperE7Fexact` and
`UpperE10Envelope`) so that both the E7 statement `E7Of` and the E7 files can state their results over `D`; its namespace is the one
it always had.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperE0 UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped

/-- General-outer `F_even^exact` over `D : OuterTipDatum` (`cts:shifted-langer`, `ctu:tip-kernel`). -/
noncomputable def FexactOf (D : OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  ‖fDelta D.Gout (delta P c) (zetaD (x : ℂ))‖ *
    Real.exp (-(3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) *
      UpperE0.psiDeltaOf D (delta P c) (langerTau x)))

/-- On `x ≥ ξ_*`, `FexactOf virasoroOuterTipDatum` agrees identically with `Fexact`. -/
lemma FexactOf_virasoro_ge (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    FexactOf virasoroOuterTipDatum P c x = Fexact P c x := by
  have hτ : 0 ≤ langerTau x := langerTau_nonneg hx
  have hmax : max (-(langerTau x)) 0 = 0 := max_eq_right (neg_nonpos.mpr hτ)
  unfold FexactOf Fexact
  rw [hmax, Real.zero_rpow (by norm_num)]
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
  rfl

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
