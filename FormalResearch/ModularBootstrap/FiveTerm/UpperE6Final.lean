module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoAll

/-!
# FIVE-U package E6, S8: `e6 : E6`

The floor clause (`floor_clause`, via the `e6_floor_shell` assembly) and the two-sided clause (`two_sided_clause`) in the
`UniformEstBuf` shell: the range is `⟨min (min (min ν0max(E1) ν_*) ν_2) (k_tip/10), max (max Kmin(E1) K_min) K_2, max CIlin(E1) 8, n0min(E1)⟩`,
`C` is the floor constant, and `C'` (chosen after `P`, from `two_sided_clause` with the E1 constant `C_e`) the two-sided one.
`E1` supplies the height data (`η < 1/4`, `0 ≤ ε' ≤ 1/8`, `η² ≤ C_e λ k^{2/3}`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign

theorem e6 : E6 := by
  obtain ⟨r1, hr1, h1⟩ := UpperE1.e1
  obtain ⟨νs, hνs, Km, hge⟩ := coshm1_ge_II
  obtain ⟨ν2, hν2, hν2k, Km2, hts⟩ := two_sided_clause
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
  obtain ⟨C, hC, hfc⟩ := floor_clause P0 hν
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
      (∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) ∧
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) := by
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
  refine ⟨C', hC', fun D hD => ?_⟩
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
    exact h8) D hD
  obtain ⟨c0t, ht⟩ := hts' D hD
  exact ⟨max c0f c0t, fun c hc d hd => ⟨hf c ((le_max_left _ _).trans hc) d hd,
    ht c ((le_max_right _ _).trans hc) d hd⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e6

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
