module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoAll

/-!
# FIVE-U package E6, S8: `E6Of D`, `e6Of D : E6Of D`, and Virasoro `e6 : E6`

The floor clause (`floor_clauseOf`, Lemma C12 (1) `cts:regII-fl`) and the two-sided clause
(`two_sided_clauseOf`, `cts:regII-2side`, `ctu:upper-transfer` Region II) in the `UniformEstBuf`
shell over any `D : OuterStrip.UpperDatum`.  Virasoro `e6 : E6` is re-derived as the instance
`e6_of_virasoro (e6Of OuterStrip.virasoroUpperDatum)`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign

/-- **`E6Of D`: Region-II floor and two-sided asymptotic over any `D : UpperDatum`**
(Lemma C12 (1), `cts:regII-fl`, `cts:regII-2side`, `ctu:upper-transfer`).  For `x ≥ x_split^{(D)}`,
`u' = {ã^{(D)}(x)}`: the **floor** with constant `C` independent of `C_buf, C_I, n_0, d, D`, and the
**two-sided asymptotic** with constant `C'` allowed to depend on `P`. -/
def E6Of (D : OuterStrip.UpperDatum) : Prop := UniformEstBuf fun _ C C' P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  (∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P0 c ≤ x →
    OuterStrip.uProfOf D P c d x * Real.exp (c * Lfun x) ≥
      OuterStrip.combAmpOf D.toOuterStripDatum δ x * (1 + epsTip c x) *
        (1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P0 c x - ⌊aTildeOf D.toOuterTipDatum P0 c x⌋))) *
        (1 - C * c⁻¹ * Real.log c)) ∧
  ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P0 c ≤ x →
    |OuterStrip.uProfOf D P c d x * Real.exp (c * Lfun x) /
        (OuterStrip.combAmpOf D.toOuterStripDatum δ x * (1 + epsTip c x)) -
        (1 + coshm1II P c x - Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P0 c x + π / 2))| ≤
      C' * c⁻¹ * Real.log c

/-- **Full `E6` over any `D : UpperDatum`** (`cts:regII-fl`, `cts:regII-2side`, `ctu:upper-transfer`). -/
theorem e6Of (D : OuterStrip.UpperDatum) : E6Of D := by
  obtain ⟨r1, hr1, h1⟩ := UpperE1.e1Of D
  obtain ⟨νs, hνs, Km, hge⟩ := coshm1Of_ge_II D
  obtain ⟨ν2, hν2, hν2k, Km2, hts⟩ := two_sided_clauseOf D
  have hk := kTip_pos
  refine ⟨r1, hr1, fun rs hrs hsr => ?_⟩
  obtain ⟨R1, hR1, h1⟩ := h1 rs hrs hsr
  refine ⟨⟨min (min (min R1.ν0max νs) ν2) (kTip / 10), fun ν => max (max (R1.Kmin ν) (Km ν)) (Km2 ν),
    max R1.CIlin 8, R1.n0min⟩,
    lt_min (lt_min (lt_min hR1 hνs) hν2) (by positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hR1ok : R1.ok0 P0 := ⟨hP0a.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)),
    ((le_max_left _ _).trans (le_max_left _ _)).trans hP0b⟩
  obtain ⟨C, hC, hfc⟩ := floor_clauseOf D P0 hν
  obtain ⟨Ce, hCe1, h1P⟩ := h1 P0 hR1ok
  refine ⟨C, hC, fun P hP hPR => ?_⟩
  subst hP
  obtain ⟨⟨hPa, hPb⟩, hPc, hPd⟩ := hPR
  have hPR1 : R1.ok P := ⟨hR1ok, by have h : 2 * P.Cbuf + max R1.CIlin 8 ≤ P.CI := hPc; have := le_max_left R1.CIlin 8; linarith, hPd⟩
  have hCI8 : 2 * P.Cbuf + 8 ≤ P.CI := by
    have h : 2 * P.Cbuf + max R1.CIlin 8 ≤ P.CI := hPc
    have := le_max_right R1.CIlin 8; linarith
  have hgeP := hge P (hPa.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    (((le_max_right _ _).trans (le_max_left _ _)).trans hPb) hCI8
  -- the E1 data of the heights
  have hEdata : ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → OuterStrip.etaOf D P c k < 1 / 4 ∧ 0 ≤ OuterStrip.epsPrimeOf D P c k ∧ OuterStrip.epsPrimeOf D P c k ≤ 1 / 8) ∧
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        OuterStrip.etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → OuterStrip.etaOf D P c k ^ 2 ≤ lam c) := by
    obtain ⟨c0e, hE⟩ := h1P P rfl hPR1 1 one_pos
    refine ⟨max c0e 1, fun c hc => ?_⟩
    have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
    have hd : |(0 : ℝ)| ≤ 1 * c ^ (-(4 / 3) : ℝ) * Real.log c := by
      have : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have := Real.log_nonneg hc1
      simp only [abs_zero]; positivity
    obtain ⟨-, -, -, -, -, -, -, -, hw, hη1, hη2, -⟩ := hE c ((le_max_left _ _).trans hc) 0 hd
    exact ⟨fun k hk => by
      obtain ⟨-, h2, h3, h4, -⟩ := hw k hk
      exact ⟨h2, h3, h4⟩, hη1, hη2⟩
  obtain ⟨C', hC', hts'⟩ := hts P (hPa.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (((le_max_right _ _)).trans hPb) hCI8 Ce (by linarith) hEdata
  refine ⟨C', hC', fun Dd hDd => ?_⟩
  obtain ⟨c0f, hf⟩ := hfc P rfl hgeP (by
    obtain ⟨c0e, hE⟩ := h1P P rfl hPR1 1 one_pos
    refine ⟨max c0e 1, le_max_right _ _, fun c hc k hk => ?_⟩
    have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
    have hd : |(0 : ℝ)| ≤ 1 * c ^ (-(4 / 3) : ℝ) * Real.log c := by
      have : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have := Real.log_nonneg hc1
      simp only [abs_zero]; positivity
    obtain ⟨-, -, -, -, -, -, -, -, hw, -, -, -⟩ := hE c ((le_max_left _ _).trans hc) 0 hd
    obtain ⟨-, -, -, h8, -⟩ := hw k hk
    exact h8) Dd hDd
  obtain ⟨c0t, ht⟩ := hts' Dd hDd
  exact ⟨max c0f c0t, fun c hc d hd => ⟨hf c ((le_max_left _ _).trans hc) d hd,
    ht c ((le_max_right _ _).trans hc) d hd⟩⟩

/-- Virasoro bridge: `E6Of virasoroUpperDatum` implies Virasoro `E6`. -/
theorem e6_of_virasoro (h : E6Of OuterStrip.virasoroUpperDatum) : E6 := by
  obtain ⟨r0, hr0, hE⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hRν, hRP⟩ := hE rs hrs hsr
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P0 hν
  refine ⟨C, hC, fun P hPP hok => ?_⟩
  subst hPP
  obtain ⟨C', hC', hD⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩
  refine ⟨C', hC', fun Db hDb => ?_⟩
  obtain ⟨c0, hc0⟩ := hD Db hDb
  refine ⟨max (max c0 c1m) 1, fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams (a := ((j + 2 : ℕ) : ℝ)) hcpos
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hu := OuterStrip.uProfOf_virasoro P c d hsh hct
  have hxs := xsplitOf_virasoro_pos P.toCutoffParams hcpos
  obtain ⟨hfl, htwo⟩ := hc0 c hc_c0 d hd
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : UpperE1.xsplitOf OuterStrip.virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c ≤ x := by
      rwa [OuterStrip.virasoroUpperDatum_toOuterTipDatum, hxs]
    have h1 := hfl x hx'
    rw [hu, OuterStrip.virasoroUpperDatum_toOuterTipDatum, aTildeOf_virasoro P.toCutoffParams hcpos] at h1
    exact h1
  · have hx' : UpperE1.xsplitOf OuterStrip.virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c ≤ x := by
      rwa [OuterStrip.virasoroUpperDatum_toOuterTipDatum, hxs]
    have h1 := htwo x hx'
    rw [hu] at h1
    exact h1

/-- Virasoro `e6 : E6`, re-derived as an instance of `e6Of OuterStrip.virasoroUpperDatum`. -/
theorem e6 : E6 := e6_of_virasoro (e6Of OuterStrip.virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.e6Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e6Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e6

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
