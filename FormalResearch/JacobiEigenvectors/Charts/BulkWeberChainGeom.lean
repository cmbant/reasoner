module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainCore
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainForb
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulk

/-!
# Paper J, charts (P1): the bulk Weber core from the geometry of a bulk block

`exists_bulkWeberCore_of_geom` combines `exists_bulk_weber_coord` (the coordinate `Y = bulkWeberY F`, `Hz = bulkWeberHz F`),
`forbiddenAction_of_geom` (`W_mono`) and `exists_bulkWeberCore_canonical`: the only inputs left are the leading corrector `g_0`,
the margin `theta_margin` (from `local_bulk_cover_of_geom`) and the five defect fields (`WeberDefectInputs`, package P4).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

/-- **`BulkWeberCore` at `m = 1` on a bulk block, modulo the corrector analysis.**  Hypotheses of `exists_bulk_weber_coord` on the
compact parameter set `K`, the margin `theta_margin` of `local_bulk_cover_of_geom`, a positive leading corrector `g_0`, and the defect
inputs of the chain `weberChain` with the canonical symbols `weberPP`, `weberQQ`. -/
theorem exists_bulkWeberCore_of_geom {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) (hJ : Jlo ≤ Jhi)
    (htheta : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc c' c,
      |X - F.B 0 μ u| ≤ (1 - ε) * (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))
    (g0 : Par → ℝ → ℝ → ℝ)
    (hg0 : ∃ cg : ℝ, 0 < cg ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 c, cg ≤ g0 μ X u)
    (hdef : ∃ (cm KD KA KB : ℝ) (N1 : ℕ), 0 < cm ∧ 0 ≤ KD ∧ 0 ≤ KA ∧ 0 ≤ KB ∧
      WeberDefectInputs K Jlo Jhi F.step
        (fun μ X N => weberChain F c (bulkWeberY F μ X) (g0 μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N) cm KD KA KB 1 N1) :
    ∃ C : BulkWeberCore F K Jlo Jhi 1 pcU pcV, C.Y = bulkWeberY F ∧ C.Hz = bulkWeberHz F ∧ C.c' = c' ∧ C.c = c ∧ C.σ = σ ∧
      ∀ μ X N, C.chain μ X N =
        weberChain F c (bulkWeberY F μ X) (g0 μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N := by
  obtain ⟨cH, CY, M_Y, hcH, -, hturn, hHz, hmF, hmO, hYb, -, -, -⟩ := exists_bulk_weber_coord hK hhyp hreg hband hgeom hoverlap
  refine exists_bulkWeberCore_canonical g0
    ⟨hturn, hHz, hmF, fun μ hμ X hX u hu => hmO μ hμ X hX u ⟨hu.1, hu.2.trans (by linarith [hgeom.2.2.1])⟩, ⟨CY, hYb⟩⟩
    ⟨⟨hgeom.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2, hcH, hJ⟩,
      fun μ hμ X hX => ⟨(hoverlap μ hμ X hX).1, by linarith [(hoverlap μ hμ X hX).2]⟩, htheta⟩
    (forbiddenAction_of_geom hhyp hreg hband hgeom hoverlap) hg0 hdef

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulkWeberCore_of_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkWeberCore_of_geom

end FormalResearch.JacobiEigenvectors.Charts
