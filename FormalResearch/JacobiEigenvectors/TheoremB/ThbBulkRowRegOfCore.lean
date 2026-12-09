module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbBulkLocal
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCore
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorCore
public import FormalResearch.JacobiEigenvectors.Charts.BulkRowRegExplicit

/-!
# Paper J, Phase III P5a: `BulkRowReg` for the unconditional bulk Weber core

Source: `thmB.tex`, Section `sec:thb-proof` (*Local residual*, bulk blocks), `thm:cha-I`.

`bulkRowReg_of_core` proves the named analytic input `BulkRowReg` (`ThbBulkLocal.lean`) for `BulkWeberChart.ofCore C`, `C` any core of the
bulk block whose chain is `weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X)` (the chain of
`exists_bulkWeberCore_unconditional`), on the thresholds `N ≥ N₂ ≤ C.N0`.  `exists_bulkWeberCore_rowReg` packages this: the core of
`exists_bulkWeberCore_unconditional` with `N0` raised (`BulkWeberCore.raiseN0`) to the threshold, so that `BulkRowReg` holds with no further
premise.  The proof of the five bounds is `bulk_rowreg_explicit` (`Charts/BulkRowRegExplicit.lean`); the only hypothesis beyond those of
`exists_bulkWeberCore_unconditional` is `1 ≤ Kidx` in `(E_K)` (`EK F K Kidx r`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA FormalResearch.JacobiEigenvectors.Engine

variable {Par : Type*} [TopologicalSpace Par]

/-- **`BulkRowReg` for the chart of a core with the explicit Weber chain** (module docstring; `m = 1`).  The extra hypotheses are
`1 ≤ Kidx` and the threshold `N₂ ≤ C.N0`. -/
theorem bulkRowReg_of_core {F : SymbolFamily (Par × ℝ)} {K : Set (Par × ℝ)} {Jlo Jhi c' c σ : ℝ} {Kidx r : ℕ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hEK : EK F K Kidx r) (hk : 1 ≤ Kidx) :
    ∃ N2 : ℕ, ∀ C : BulkWeberCore F K Jlo Jhi 1 pcU pcV,
      (∀ μ X N, C.chain μ X N =
        weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N) →
      N2 ≤ C.N0 → BulkRowReg (BulkWeberChart.ofCore C) := by
  obtain ⟨Cp, CA1, CPi, CD1, N2, hCp, hCA1, hCPi, hCD1, H⟩ :=
    bulk_rowreg_explicit hK hhyp hreg hband hgeom hoverlap hEK hk
  refine ⟨N2, fun C hch hN2 => ⟨Cp, CA1, CPi, CD1, hCp, hCA1, hCPi, hCD1, fun p hp X hX N hN => ?_⟩⟩
  have hN' : C.N0 ≤ N := le_trans (le_max_left _ _) hN
  have h := H p hp X hX N (hN2.trans hN')
  have hc : (BulkWeberChart.ofCore C).chain p X N = weberChain F c (bulkWeberYExt F p X) (bulkG0 F p X)
      (weberPP F p N) (weberQQ F p N X) p X N := hch p X N
  rw [hc]
  exact h

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkRowReg_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkRowReg_of_core

/-- **The unconditional bulk Weber core with `BulkRowReg`** (`m = 1`): the core of `exists_bulkWeberCore_unconditional` (same hypotheses
and same properties) together with `BulkRowReg (BulkWeberChart.ofCore C)`.  Extra hypothesis: `1 ≤ Kidx`. -/
theorem exists_bulkWeberCore_rowReg {F : SymbolFamily (Par × ℝ)} {K : Set (Par × ℝ)}
    {Jlo Jhi c' c σ : ℝ} {Kidx r : ℕ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) (hJ : Jlo ≤ Jhi)
    (htheta : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc c' c,
      |X - F.B 0 μ u| ≤ (1 - ε) * (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))
    (hEK : EK F K Kidx r) (hk : 1 ≤ Kidx) :
    ∃ C : BulkWeberCore F K Jlo Jhi 1 pcU pcV, C.Y = bulkWeberYExt F ∧ C.Hz = bulkWeberHz F ∧ C.c' = c' ∧ C.c = c ∧
      C.σ = σ ∧ (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), C.Y μ X u = bulkWeberY F μ X u) ∧
      (∀ μ X N, C.chain μ X N =
        weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N) ∧
      BulkRowReg (BulkWeberChart.ofCore C) := by
  obtain ⟨C, hY, hHz, hc', hcc, hσ, hYe, hch⟩ := exists_bulkWeberCore_unconditional hK hhyp hreg hband hgeom hoverlap hJ htheta hEK
  obtain ⟨N2, hN2⟩ := bulkRowReg_of_core hK hhyp hreg hband hgeom hoverlap hEK hk
  refine ⟨C.raiseN0 N2, hY, hHz, hc', hcc, hσ, hYe, hch, hN2 _ hch (le_max_right _ _)⟩

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.exists_bulkWeberCore_rowReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkWeberCore_rowReg

end FormalResearch.JacobiEigenvectors.TheoremB
