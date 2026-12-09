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

/-- The coordinate inputs only see the values of `Y` on `[0, c + σ]`: they transfer to any `Y'` agreeing with `Y` there
(`uMinus ∈ [0, c]` and `σ ≥ 0` put every evaluation point of `matchF`, `matchO` in `[0, c + σ]`). -/
lemma WeberCoordInputs.congrY {Par : Type*} {F : SymbolFamily Par} {P : Set Par} {Jlo Jhi c σ cH : ℝ} {Y Y' Hz : Par → ℝ → ℝ → ℝ}
    (h : WeberCoordInputs F P Jlo Jhi c σ cH Y Hz) (hσ : 0 ≤ σ)
    (hu0 : ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, 0 ≤ F.uMinus μ X) (huc : ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X ≤ c)
    (hY : ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), Y' μ X u = Y μ X u) :
    WeberCoordInputs F P Jlo Jhi c σ cH Y' Hz where
  turn_eq := fun μ hμ X hX u hu => by rw [hY μ hμ X hX u hu]; exact h.turn_eq μ hμ X hX u hu
  Hz_lb := h.Hz_lb
  matchF := fun μ hμ X hX u hu => by
    have hu' : u ∈ Icc 0 (c + σ) := ⟨hu.1, hu.2.trans ((huc μ hμ X hX).trans (by linarith))⟩
    rw [hY μ hμ X hX u hu']; exact h.matchF μ hμ X hX u hu
  matchO := fun μ hμ X hX u hu => by
    have hu' : u ∈ Icc 0 (c + σ) := ⟨(hu0 μ hμ X hX).trans hu.1, hu.2.trans (by linarith)⟩
    rw [hY μ hμ X hX u hu']; exact h.matchO μ hμ X hX u hu
  Y_bound := by
    obtain ⟨CY, hCY⟩ := h.Y_bound
    exact ⟨CY, fun μ hμ X hX u hu => by rw [hY μ hμ X hX u hu]; exact hCY μ hμ X hX u hu⟩

/-- **`BulkWeberCore` at `m = 1` on a bulk block, modulo the corrector analysis.**  Hypotheses of `exists_bulk_weber_coord` on the
compact parameter set `K`, the margin `theta_margin` of `local_bulk_cover_of_geom`, any coordinate `Yx` agreeing with `bulkWeberY F`
on `[0, c + σ]` (for example its `C^4` extension `bulkWeberYExt`), a positive leading corrector `g_0`, and the defect
inputs of the chain `weberChain` with the canonical symbols `weberPP`, `weberQQ`. -/
theorem exists_bulkWeberCore_of_geom {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) (hJ : Jlo ≤ Jhi)
    (htheta : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc c' c,
      |X - F.B 0 μ u| ≤ (1 - ε) * (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))
    (Yx : Par → ℝ → ℝ → ℝ) (hYx : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 (c + σ), Yx μ X u = bulkWeberY F μ X u)
    (g0 : Par → ℝ → ℝ → ℝ)
    (hg0 : ∃ cg : ℝ, 0 < cg ∧ ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 c, cg ≤ g0 μ X u)
    (hdef : ∃ (cm KD KA KB : ℝ) (N1 : ℕ), 0 < cm ∧ 0 ≤ KD ∧ 0 ≤ KA ∧ 0 ≤ KB ∧
      WeberDefectInputs K Jlo Jhi F.step
        (fun μ X N => weberChain F c (Yx μ X) (g0 μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N) cm KD KA KB 1 N1) :
    ∃ C : BulkWeberCore F K Jlo Jhi 1 pcU pcV, C.Y = Yx ∧ C.Hz = bulkWeberHz F ∧ C.c' = c' ∧ C.c = c ∧ C.σ = σ ∧
      ∀ μ X N, C.chain μ X N =
        weberChain F c (Yx μ X) (g0 μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N := by
  obtain ⟨cH, CY, M_Y, hcH, -, hturn, hHz, hmF, hmO, hYb, -, -, -⟩ := exists_bulk_weber_coord hK hhyp hreg hband hgeom hoverlap
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hum := fun μ (hμ : μ ∈ K) X (hX : X ∈ Icc Jlo Jhi) => bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hcoord : WeberCoordInputs F K Jlo Jhi c σ cH (bulkWeberY F) (bulkWeberHz F) :=
    ⟨hturn, hHz, hmF, fun μ hμ X hX u hu => hmO μ hμ X hX u ⟨hu.1, hu.2.trans (by linarith [hgeom.2.2.1])⟩, ⟨CY, hYb⟩⟩
  refine exists_bulkWeberCore_canonical g0
    (hcoord.congrY hgeom.2.2.1.le (fun μ hμ X hX => (hum μ hμ X hX).1)
      (fun μ hμ X hX => ((hum μ hμ X hX).2.1).trans (by linarith [hgeom.2.2.1, hgeom.2.1, (hoverlap μ hμ X hX).1]))
      hYx)
    ⟨⟨hgeom.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2, hcH, hJ⟩,
      fun μ hμ X hX => ⟨(hoverlap μ hμ X hX).1, by linarith [(hoverlap μ hμ X hX).2]⟩, htheta⟩
    (forbiddenAction_of_geom hhyp hreg hband hgeom hoverlap) hg0 hdef

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulkWeberCore_of_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkWeberCore_of_geom

end FormalResearch.JacobiEigenvectors.Charts
