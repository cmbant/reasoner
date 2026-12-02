/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctTotSplit
public import FormalResearch.SignUncertainty.FctWinDefsK

/-!
# The density of the total multiplier, for every kernel

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, `(fct:Wtot-hankel)` (`W̃_c^ε = W̃^{warp} - d g̃₁ + η₀ fl + bump`) and the `Ξ`-density
of `uct:admiss`.

* `normDensity_ctWtotK`: for every `kind`, if the four summands `ctWwarpK`, `ctWg1K`, `ctWfl`, `ctWbump` are admissible (`StripAdmissFullData (1/2)`), the density of
  `ctWtotK` is the sum of the summand densities with the weights `1, -d, η₀, 1`.  The `.star` case is `normDensity_ctWtot` (`FctTotSplit`); both are instances of
  `normDensity_split4`.  The admissibility of each summand is a hypothesis (for `.ce`, the admissibility of `ctWwarpK .ce` and `ctWg1K .ce` is not yet proved).

Class: proved.
-/

@[expose] public section

open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **The density of `ctWtotK` splits** (`(fct:Wtot-hankel)`, every kernel): from the admissibility of the four summands. -/
lemma normDensity_ctWtotK (kind : StripKernelChoice) (PhiHat D : ℝ → ℝ → ℂ → ℂ) (B : ℝ → ℝ → ℝ → ℝ → ℝ)
    {ε c Kfl K0 K1 Kd ξ : ℝ} (hc : 1 ≤ c) (hξ : 0 < ξ)
    (hwarp : StripAdmissFullData (1 / 2) (ctWwarpK kind PhiHat D ε c))
    (hg : StripAdmissFullData (1 / 2) (ctWg1K kind ε c))
    (hfl : StripAdmissFullData (1 / 2) (ctWfl Kfl ε c))
    (hb : StripAdmissFullData (1 / 2) (ctWbump (B ε c K1) ε c)) :
    normDensity (ctWtotK kind PhiHat D B ε c Kfl K0 K1 Kd) c ξ =
      normDensity (ctWwarpK kind PhiHat D ε c) c ξ -
        Kd * c ^ (-(13 / 12 : ℝ)) * normDensity (ctWg1K kind ε c) c ξ +
        K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ +
        normDensity (ctWbump (B ε c K1) ε c) c ξ :=
  normDensity_split4 hc hξ hwarp hg hfl hb fun ζ => rfl

/-- info: 'FormalResearch.SignUncertainty.normDensity_ctWtotK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normDensity_ctWtotK

end FormalResearch.SignUncertainty
