module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrector
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainGeom

/-!
# Paper J, Phase III P4: the unconditional bulk Weber core at `m = 1`

Source: `thm:cha-I` (bulk chart at `m = 1`), `prop:cha-halfrow`, `thm:eng-corr`.

`exists_bulkWeberCore_unconditional` is the first `BulkWeberCore` on a bulk block with no chart premise: its hypotheses are those of
`exists_bulk_weber_coord_C4` (`PrincipalReg F K 5`, band, block geometry), the margin `theta_margin` of `local_bulk_cover_of_geom`
(`lem:tha-geom`) and `(E_K)` (`eq:tha-AK`, any `Kidx`).  The chain is `weberChain` of the extended coordinate `bulkWeberYExt`
(the `C^4` Hestenes extension of `bulkWeberY`, equal to it on `u ≥ 0`), the leading corrector `bulkG0 = √(1/V₀)` and the lattice symbols
`weberPP`, `weberQQ`; its five defect fields are `bulkChain_defect_inputs`, and every other field is `exists_bulkWeberCore_of_geom`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

/-- **The bulk Weber core at `m = 1`, with no chart premise** (module docstring).  `C.Y = bulkWeberYExt F` agrees with
`bulkWeberY F` on `[0, c + σ]`, `C.Hz = bulkWeberHz F`, and the chain is `weberChain` of `bulkWeberYExt`, `bulkG0`, `weberPP`, `weberQQ`.
(The name `exists_bulkWeberCore` is taken by the chart-premise version in `BulkWeberChainCore.lean`.) -/
theorem exists_bulkWeberCore_unconditional {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par}
    {Jlo Jhi c' c σ : ℝ} {Kidx r : ℕ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) (hJ : Jlo ≤ Jhi)
    (htheta : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc c' c,
      |X - F.B 0 μ u| ≤ (1 - ε) * (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))
    (hEK : EK F K Kidx r) :
    ∃ C : BulkWeberCore F K Jlo Jhi 1 pcU pcV, C.Y = bulkWeberYExt F ∧ C.Hz = bulkWeberHz F ∧ C.c' = c' ∧ C.c = c ∧
      C.σ = σ ∧ (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), C.Y μ X u = bulkWeberY F μ X u) ∧
      ∀ μ X N, C.chain μ X N =
        weberChain F c (bulkWeberYExt F μ X) (bulkG0 F μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N := by
  obtain ⟨η, Bg, Bp, cg, C1, C2, δ, hη, -, hδ, hcg, hg, -⟩ := bulk_model_uniform hK hhyp hreg hband hgeom hoverlap
  have hc : 0 < c := by linarith [hgeom.1, hgeom.2.1]
  obtain ⟨C, hY, hHz, hc', hcc, hσ, hch⟩ := exists_bulkWeberCore_of_geom hK hhyp (principalReg_mono hreg (by norm_num : 4 ≤ 5))
    hband hgeom hoverlap hJ htheta (bulkWeberYExt F) (fun μ _ X _ u hu => bulkWeberYExt_eq F μ X hu.1) (fun μ X => bulkG0 F μ X)
    ⟨cg, hcg, fun μ hμ X hX u hu => (hg μ hμ X hX u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1⟩
    (bulkChain_defect_inputs hK hhyp hreg hband hgeom hoverlap (latticeRem2_of_EK hK hEK))
  exact ⟨C, hY, hHz, hc', hcc, hσ, fun μ hμ X hX u hu => by rw [hY]; exact bulkWeberYExt_eq F μ X hu.1, hch⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulkWeberCore_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkWeberCore_unconditional

end FormalResearch.JacobiEigenvectors.Charts
