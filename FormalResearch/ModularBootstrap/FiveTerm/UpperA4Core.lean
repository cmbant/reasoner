module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCore

/-!
# FIVE-U assembly A4: the datum merge of the cell-1, low-cell and Mid-cell parts

`MidCoreOf D` is the Mid-cell part of `A4CoreOf D` (`n_0^* < n ≤ N_split`, i.e. `κσ̂(x) ≥ (|a_{n_0}| + |a_{n_0+1}|)/2`), in the
same quantifier shape as `Cell1CoreOf`/`LowCoreOf`, with the data `(n_0^*, C_b, C_I^{mid})` it chooses.  `a4CoreOf_of_parts`
merges the three parts by `mergeR` and splits `x` by the value of `κσ̂(x)`; `a4_regionI_ofParts` is the `t`-window statement
`A4ConclOf D` from `E7Of D` and `MidCoreOf D`.  The Virasoro `MidCore`, `a4_core_of_parts` and `a4_regionI` were retired in
FIVE-W U10-B5 (their datum forms are the headlines).  Class: proved (given `E7Of D` and `MidCoreOf D`).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Core

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4 UpperA4Cell1Shell UpperA4LowCore

/-- The Mid-cell part of `A4CoreOf D`: the datum form of `MidCore` (its proof is the Mid batch, B2). -/
def MidCoreOf (D : OuterStrip.UpperDatum) : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∀ nmin : ℕ,
    ∃ (n0s : ℕ) (Cb CImid : ℝ), nmin ≤ n0s ∧ 2 ≤ n0s ∧ R.n0min ≤ n0s ∧ 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → Cb ≤ P.Cbuf → CImid ≤ P.CI →
        ∀ Dc : ℝ, 0 < Dc → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ Dc * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, UpperE1.chi1Of D.toOuterTipDatum P0 c d ≤ x → x ≤ UpperE1.xsplitOf D.toOuterTipDatum P0 c →
              (|airyZero n0s| + |airyZero (n0s + 1)|) / 2 ≤ kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x →
                OuterStrip.hhatProfOf D P c d x ≤ OuterStrip.uProfOf D P c d x

/-- **The merge over `D`** (datum form of `a4_core_of_parts`): `Cell1CoreOf D`, `LowCoreOf D`, `MidCoreOf D` give `A4CoreOf D`. -/
theorem a4CoreOf_of_parts (D : OuterStrip.UpperDatum) (h1 : Cell1CoreOf D) (hl : LowCoreOf D) (hm : MidCoreOf D) :
    A4CoreOf D := by
  obtain ⟨R1, hR1, H1⟩ := h1
  obtain ⟨R2, hR2, H2⟩ := hl
  obtain ⟨R3, hR3, H3⟩ := hm
  refine ⟨mergeR (mergeR R1 R2) R3, lt_min (lt_min hR1 hR2) hR3, ?_⟩
  intro P0 hP0
  obtain ⟨h012, h03⟩ := mergeR_ok0 hP0
  obtain ⟨h01, h02⟩ := mergeR_ok0 h012
  obtain ⟨C1x, hC1x, H1'⟩ := H1 P0 h01
  obtain ⟨n0s, Cb, CIm, hnmin, hn2, hn3, hCb, Hm⟩ := H3 P0 h03 (max R1.n0min R2.n0min)
  obtain ⟨CIl, H2'⟩ := H2 P0 h02 n0s hn2
  refine ⟨n0s, Cb, max CIm CIl, C1x, hCb, hC1x, ?_, ?_⟩
  · exact max_le (max_le ((le_max_left _ _).trans hnmin) ((le_max_right _ _).trans hnmin)) hn3
  intro P hP hok hn0 hCbP hCI Dc hDc
  obtain ⟨hok12, hok3⟩ := mergeR_ok hok
  obtain ⟨hok1, hok2⟩ := mergeR_ok hok12
  obtain ⟨c1, K1⟩ := H1' P hP hok1 Dc hDc
  obtain ⟨c2, K2⟩ := H2' P hP hok2 hn0 ((le_max_right _ _).trans hCI) Dc hDc
  obtain ⟨c3, K3⟩ := Hm P hP hok3 hn0 hCbP ((le_max_left _ _).trans hCI) Dc hDc
  refine ⟨max (max c1 c2) (max c3 1), fun c hc d hd x hx1 hx2 => ?_⟩
  have hc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3 : c3 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc4
  have hcl : 0 ≤ C1x * (c ^ (-2 : ℝ) * Real.log c) :=
    mul_nonneg hC1x (mul_nonneg (Real.rpow_nonneg (by linarith) _) hlog)
  have hx1' : UpperE1.chi1Of D.toOuterTipDatum P0 c d ≤ x := by linarith only [hx1, hcl]
  by_cases ha : kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x ≤ (|airyZero 1| + |airyZero 2|) / 2
  · exact K1 c hc1 d hd x hx1 hx2 ha
  · push Not at ha
    by_cases hb : kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x ≤ (|airyZero n0s| + |airyZero (n0s + 1)|) / 2
    · exact K2 c hc2 d hd x hx1' hx2 ha.le hb
    · push Not at hb
      exact K3 c hc3 d hd x hx1' hx2 hb.le


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Core.a4CoreOf_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4CoreOf_of_parts

/-- **`A4CoreOf D` from `E7Of D` and the Mid-cell part**: `E4` is `e4Of D` and the other inputs (`E1`, `E8cellFirst`,
`E8cellLow`, `E_b`, the prefactor and Airy window bounds) are unconditional on the datum. The only hypotheses are `E7Of D` and
`MidCoreOf D` (batch B2). -/
theorem a4CoreOf_ofE7 (D : OuterStrip.UpperDatum) (h7 : UpperE7.E7Of D) (hm : MidCoreOf D) : A4CoreOf D :=
  a4CoreOf_of_parts D (cell1_coreOf D h7) (low_coreOf D h7) hm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Core.a4CoreOf_ofE7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4CoreOf_ofE7

/-- **A4 over the datum `D`** (`ctu`-general form of `a4_regionI`): the `t`-window statement `A4ConclOf D` from `E7Of D` and
`MidCoreOf D` (through `a4_regionI_of_coreOf`). -/
theorem a4_regionI_ofParts (D : OuterStrip.UpperDatum) (h7 : UpperE7.E7Of D) (hm : MidCoreOf D) : A4ConclOf D :=
  a4_regionI_of_coreOf D (a4CoreOf_ofE7 D h7 hm)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Core.a4_regionI_ofParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_regionI_ofParts

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Core
