module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorAll
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final

/-!
# FIVE-U package E6, S8: the shell of the floor clause

`e6_floor_shell`: the first conjunct of `E6` (the floor, `cts:regII-fl`) in the `UniformEstBuf` shell with a constant `C`
chosen before `P`.  The shell range is `⟨min (min ν0max(E1) ν_*) (k_tip/10), max Kmin(E1) K_min, max CIlin(E1) 8, n0min(E1)⟩`,
`E1` giving `ε'_k ≤ 1/8` and `coshm1_ge_II` the height comparison.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign

theorem e6_floor_shellOf (D : OuterStrip.UpperDatum) : ∃ r0 : ℝ, 0 < r0 ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r0 → ∃ R : ParamRange, 0 < R.ν0max ∧
    ∀ P0 : CutoffParams, R.ok0 P0 → ∃ C : ℝ, 1 ≤ C ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P →
      ∀ Dd : ℝ, 0 < Dd → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ Dd * c ^ (-(4 / 3) : ℝ) * Real.log c →
        ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P0 c ≤ x →
          OuterStrip.uProfOf D P c d x * Real.exp (c * Lfun x) ≥
            OuterStrip.combAmpOf D.toOuterStripDatum (delta P0 c) x * (1 + epsTip c x) *
              (1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P0 c x - ⌊aTildeOf D.toOuterTipDatum P0 c x⌋))) *
              (1 - C * c⁻¹ * Real.log c) := by
  obtain ⟨r1, hr1, h1⟩ := UpperE1.e1Of D
  obtain ⟨νs, hνs, Km, hge⟩ := coshm1Of_ge_II D
  have hk := kTip_pos
  refine ⟨r1, hr1, fun rs hrs hsr => ?_⟩
  obtain ⟨R1, hR1, h1⟩ := h1 rs hrs hsr
  refine ⟨⟨min (min R1.ν0max νs) (kTip / 10), fun ν => max (R1.Kmin ν) (Km ν), max R1.CIlin 8, R1.n0min⟩,
    lt_min (lt_min hR1 hνs) (by positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hR1ok : R1.ok0 P0 := ⟨hP0a.trans ((min_le_left _ _).trans (min_le_left _ _)),
    (le_max_left _ _).trans hP0b⟩
  obtain ⟨C, hC, hfc⟩ := floor_clauseOf D P0 hν
  obtain ⟨Ce, -, h1P⟩ := h1 P0 hR1ok
  refine ⟨C, hC, fun P hP hPR Dd hDd => ?_⟩
  subst hP
  obtain ⟨⟨hPa, hPb⟩, hPc, hPd⟩ := hPR
  have hPR1 : R1.ok P := ⟨hR1ok, by have h : 2 * P.Cbuf + max R1.CIlin 8 ≤ P.CI := hPc; have := le_max_left R1.CIlin 8; linarith, hPd⟩
  have hgeP := hge P (hPa.trans ((min_le_left _ _).trans (min_le_right _ _))) ((le_max_right _ _).trans hPb)
    (by have h : 2 * P.Cbuf + max R1.CIlin 8 ≤ P.CI := hPc; have := le_max_right R1.CIlin 8; linarith)
  obtain ⟨c0e, hE⟩ := h1P P rfl hPR1 1 one_pos
  refine hfc P rfl hgeP ⟨max c0e 1, le_max_right _ _, fun c hc k hk => ?_⟩ Dd hDd
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hlog := Real.log_nonneg hc1
  have hd : |(0 : ℝ)| ≤ 1 * c ^ (-(4 / 3) : ℝ) * Real.log c := by
    have : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    simp only [abs_zero]; positivity
  obtain ⟨-, -, -, -, -, -, -, -, hw, -, -, -⟩ := hE c ((le_max_left _ _).trans hc) 0 hd
  obtain ⟨-, -, -, h8, -⟩ := hw k hk
  exact h8
theorem e6_floor_shell : ∃ r0 : ℝ, 0 < r0 ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r0 → ∃ R : ParamRange, 0 < R.ν0max ∧
    ∀ P0 : CutoffParams, R.ok0 P0 → ∃ C : ℝ, 1 ≤ C ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P →
      ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
        ∀ x : ℝ, xsplit P0 c ≤ x →
          uProf P c d x * Real.exp (c * Lfun x) ≥
            combAmp (delta P0 c) x * (1 + epsTip c x) *
              (1 + coshm1II P c x - Real.cos (2 * π * (aTilde P0 c x - ⌊aTilde P0 c x⌋))) *
              (1 - C * c⁻¹ * Real.log c) := by
  obtain ⟨r1, hr1, h1⟩ := UpperE1.e1
  obtain ⟨νs, hνs, Km, hge⟩ := coshm1_ge_II
  have hk := kTip_pos
  refine ⟨r1, hr1, fun rs hrs hsr => ?_⟩
  obtain ⟨R1, hR1, h1⟩ := h1 rs hrs hsr
  refine ⟨⟨min (min R1.ν0max νs) (kTip / 10), fun ν => max (R1.Kmin ν) (Km ν), max R1.CIlin 8, R1.n0min⟩,
    lt_min (lt_min hR1 hνs) (by positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hR1ok : R1.ok0 P0 := ⟨hP0a.trans ((min_le_left _ _).trans (min_le_left _ _)),
    (le_max_left _ _).trans hP0b⟩
  obtain ⟨C, hC, hfc⟩ := floor_clause P0 hν
  obtain ⟨Ce, -, h1P⟩ := h1 P0 hR1ok
  refine ⟨C, hC, fun P hP hPR D hD => ?_⟩
  subst hP
  obtain ⟨⟨hPa, hPb⟩, hPc, hPd⟩ := hPR
  have hPR1 : R1.ok P := ⟨hR1ok, by have h : 2 * P.Cbuf + max R1.CIlin 8 ≤ P.CI := hPc; have := le_max_left R1.CIlin 8; linarith, hPd⟩
  have hgeP := hge P (hPa.trans ((min_le_left _ _).trans (min_le_right _ _))) ((le_max_right _ _).trans hPb)
    (by have h : 2 * P.Cbuf + max R1.CIlin 8 ≤ P.CI := hPc; have := le_max_right R1.CIlin 8; linarith)
  obtain ⟨c0e, hE⟩ := h1P P rfl hPR1 1 one_pos
  refine hfc P rfl hgeP ⟨max c0e 1, le_max_right _ _, fun c hc k hk => ?_⟩ D hD
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hlog := Real.log_nonneg hc1
  have hd : |(0 : ℝ)| ≤ 1 * c ^ (-(4 / 3) : ℝ) * Real.log c := by
    have : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    simp only [abs_zero]; positivity
  obtain ⟨-, -, -, -, -, -, -, -, hw, -, -, -⟩ := hE c ((le_max_left _ _).trans hc) 0 hd
  obtain ⟨-, -, -, h8, -⟩ := hw k hk
  exact h8
/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.e6_floor_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e6_floor_shell

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
