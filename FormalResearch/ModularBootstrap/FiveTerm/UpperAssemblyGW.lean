module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperFinalAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble
public import FormalResearch.ModularBootstrap.GeneralWeight.OuterPhaseChart

/-!
# General-weight FIVE-U assembly: the upper headline from the A5 vacuum estimate (`ctu:main`, `ctu:upper-transfer`)

The assembly of `UpperFinalAssembly.assembly_of_packagesG` at a datum `D : UpperDatum`: `UpperAssemblyConclusionOf D`
(the conclusion over `srcOf D`, `D.Wslit`, `KedgeW D.prob.w`, `D.Gout`, `D.g₁`, `D.γ₀`, `h0Of D`, `chi1Of`, `xsplitOf`,
`FcOf D`) from the five packages in their datum forms, and then the sharp upper bound `sharp_upper_of_inputs` with the outer
datum `hG` as a hypothesis (it is not an `UpperDatum` field).

The packages at `gwUpperDatum prob` are proved unconditionally (`gw_membership` (A3), `gw_a1` (A1), `gw_a2` (A2), `gw_a4` (A4)).
The A5 vacuum estimate `C14VacuumOf` is the hypothesis `hV` of the headline `five_term_upper_gw_of_vacuum`; it is proved at general weight
by `UpperA5WindowGW.gw_c14_vacuum`, which gives `UpperGWUncond.five_term_upper_gw_uncond` in one line.

Class: proved given `hV` (the A5 vacuum expansion, `cts:upper-vac`; discharged in `UpperGWUncond`).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.Special

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperAssemblyGW

/-- The assembly conclusion at a datum `D`: `UpperFinalAssembly.UpperAssemblyConclusionG` at `D`'s shift source, slit data,
comb `h0Of D`, first site `chi1Of`, split `xsplitOf` and vacuum normalisation `FcOf D`. -/
abbrev UpperAssemblyConclusionOf (D : OuterStrip.UpperDatum) : Prop :=
  UpperFinalAssembly.UpperAssemblyConclusionG (OuterStrip.srcOf D) D.Wslit (KedgeW D.prob.w) D.Gout D.g1 D.gamma0
    (OuterStrip.h0Of D) (fun P c d => UpperE1.chi1Of D.toOuterTipDatum P c d)
    (fun P c => UpperE1.xsplitOf D.toOuterTipDatum P c) (OuterStrip.FcOf D)

/-- **The five packages merge at one `P`, over a datum `D`** (`ctu:upper-transfer`): the A5 vacuum estimate `hv` (the
`C14VacuumOf D` shape of `UpperA5Assemble`), the A3 membership `hm`, the A1 positivity `h1`, the A2 first-site relation `h2`
and the A4 Region-I positivity `h4`, in their datum forms, give `UpperAssemblyConclusionOf D`.  The proof is
`UpperFinalAssembly.assembly_of_packagesG` at `D`. -/
theorem assembly_of_packagesOf (D : OuterStrip.UpperDatum)
    (hv : UniformEstBuf fun _ _ CV P c d => UpperA5Assemble.C14VacuumOf D CV P c d)
    (hm : UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12) (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c))
    (h1 : ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D' : ℝ, 0 < D' → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D' * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P0 c ^ 2 ≤ t →
              0 ≤ upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c t)
    (h2 : ∀ P : CutoffParams, ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D' : ℝ, 0 < D' → ∃ cmin : ℝ,
      ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ, |d| ≤ D' * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < UpperE1.chi1Of D.toOuterTipDatum P c d ∧
        |tauPhase (UpperE1.chi1Of D.toOuterTipDatum P c d) -
            ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
              3 * (-D.g1 - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
              |airyZero 1| / betaTip * D.gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ))
    (h4 : UpperFinalA4.A4ConclNOf D) :
    UpperAssemblyConclusionOf D :=
  UpperFinalAssembly.assembly_of_packagesG (OuterStrip.srcOf D) D.Wslit (KedgeW D.prob.w) D.Gout D.g1 D.gamma0
    (OuterStrip.h0Of D) (fun P c d => UpperE1.chi1Of D.toOuterTipDatum P c d)
    (fun P c => UpperE1.xsplitOf D.toOuterTipDatum P c) (OuterStrip.FcOf D) hv hm h1 h2 h4

/-- **The sharp upper bound over a datum `D`, conditional on the assembly packages** (`ctu:main`, upper half): for `c` large,
`Δ_best(c) ≤ P5(c) + C c^{-1} log c` for the shift source `srcOf D`, with the datum constants `c₀^* = c0StarOf D.g₁` and
`γ₀ = D.γ₀`.  The outer datum `hG` is a hypothesis (`sharp_upper_of_inputs`). -/
theorem sharp_upper_of_packagesOf (D : OuterStrip.UpperDatum)
    (hG : OuterDatum D.Wslit (KedgeW D.prob.w) D.g1 D.Gout)
    (hv : UniformEstBuf fun _ _ CV P c d => UpperA5Assemble.C14VacuumOf D CV P c d)
    (hm : UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12) (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c))
    (h1 : ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D' : ℝ, 0 < D' → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D' * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P0 c ^ 2 ≤ t →
              0 ≤ upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c t)
    (h2 : ∀ P : CutoffParams, ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D' : ℝ, 0 < D' → ∃ cmin : ℝ,
      ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ, |d| ≤ D' * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < UpperE1.chi1Of D.toOuterTipDatum P c d ∧
        |tauPhase (UpperE1.chi1Of D.toOuterTipDatum P c d) -
            ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
              3 * (-D.g1 - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
              |airyZero 1| / betaTip * D.gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ))
    (h4 : UpperFinalA4.A4ConclNOf D) :
    ∃ Cp c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → (OuterStrip.srcOf D).Delta_best c ≤
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + c0StarOf D.g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
        d2Of (c0StarOf D.g1) D.gamma0 * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c := by
  obtain ⟨-, I, -⟩ := assembly_of_packagesOf D hv hm h1 h2 h4
  exact sharp_upper_of_inputs hG I

/-- **General-weight FIVE-U upper bound, conditional on the A5 vacuum estimate** (`ctu:main` upper half, `ctu:upper-transfer`):
for every `prob : FixedWeightProblem` and `c` large, `Δ_best(c) ≤ P5(c) + C c^{-1} log c`, with the paper's constants
`c₀^* = Mixtures.c0StarOf` and `γ₀ = GeneralWeight.gamma0WA` (`c0StarOf D.g₁ = c0StarOf` and `D.γ₀ = gamma0WA` by `rfl`).

The hypothesis `hV` is the A5 vacuum expansion `UniformEstBuf (C14VacuumOf (gwUpperDatum prob))` (Lemma C14 `cts:upper-vac`,
proved at general weight by `UpperA5WindowGW.gw_c14_vacuum`).  Every other input is unconditional: A3 `gw_membership`, A1 `gw_a1`, A2
`gw_a2`, A4 `gw_a4`, and the outer datum `goutWA_outerDatum_g1OutWA`. -/
theorem five_term_upper_gw_of_vacuum (prob : FixedWeightProblem)
    (hV : UniformEstBuf fun _ _ CV P c d => UpperA5Assemble.C14VacuumOf (OuterStrip.gwUpperDatum prob) CV P c d) :
    ∃ Cp c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → prob.Delta_best c ≤
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + Mixtures.c0StarOf prob.w prob.hw prob +
        c1Langer * c ^ (-(1 / 3) : ℝ) +
        d2Of (Mixtures.c0StarOf prob.w prob.hw prob)
          (GeneralWeight.gamma0WA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)) *
          c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c := by
  obtain ⟨Cp, c₀, h⟩ := sharp_upper_of_packagesOf (OuterStrip.gwUpperDatum prob)
    (goutWA_outerDatum_g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)) hV
    (UpperE6GW.gw_membership prob) (UpperE4A1A2GW.gw_a1 prob) (UpperE4A1A2GW.gw_a2 prob)
    (UpperA4GW.gw_a4 prob)
  refine ⟨Cp, c₀, fun c hc => ?_⟩
  have hD := h c hc
  have e : (OuterStrip.srcOf (OuterStrip.gwUpperDatum prob)).Delta_best c = prob.Delta_best c :=
    ofProblem_Delta_best prob c
  rw [e] at hD
  exact hD

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperAssemblyGW.five_term_upper_gw_of_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_term_upper_gw_of_vacuum

end FormalResearch.ModularBootstrap.FiveTerm.UpperAssemblyGW
