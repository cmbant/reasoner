module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Final

/-!
# FIVE-U assembly A1, final: `c12_regionII_vir` from the proved packages `e3_final` and `UpperE6.e6`

`c12_regionII_vir`: the shell form of the `c12_regionII` field of `UpperMainInputs` for the concrete comb `h0Vir P`
(`I.h0 = h0Vir P`, `I.xs = xsplit P.toCutoffParams`), with no hypotheses.  The field itself is its instance at the
`P` chosen by the assembly (`C_buf ≥ C_b`, then `C_I`, `n_0` by A4).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA1
open UpperDesign

/-- **A1, unconditional:** `E3` (`e3_final`) and `E6` (`UpperE6.e6`) give the Region-II positivity `g ≥ 0` on `x ≥ x_split`
for every `P` in the range with `C_buf ≥ C_b = 4(C_1 + C_2) + 1`. -/
theorem c12_regionII_vir :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplit P0 c ^ 2 ≤ t → 0 ≤ upperTest srcVir (h0Vir P c d) c t :=
  a1_regionII e3_final UpperE6.e6

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.c12_regionII_vir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c12_regionII_vir

end FormalResearch.ModularBootstrap.FiveTerm.UpperA1
