module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.BulkHalfStd
public import FormalResearch.JacobiEigenvectors.Charts.LocalGeometry
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbBulkRowRegOfCore

/-!
# Paper J, bulk half of `ChartCores` (m = 1), part 2: one block, left and right

Source: `thm:cha-I` (bulk chart at `m = 1`), `prop:cha-halfrow`, `thmB.tex` (*Local residual*, bulk blocks).

`exists_bulkBlockPair`: on a parameter set `P` with the standing hypotheses `BulkStd Fz P Kidx` (`1 ≤ Kidx`), a bulk block `[lo, hi]` with
the overlap and phase-margin data of `local_bulk_cover_of_geom` carries a left core `CL` for `Fz` and a right core `CR` for `mirrorFamily Fz`,
each with `BulkRowReg` (`exists_bulkWeberCore_rowReg`), and `CR.c = L - CL.c'`, `CR.c' = L - CL.c` (`ChartInputs.overlap_match`).  The right
block geometry is the mirrored one (`mirror_bulk_overlap_match`): `c'_R = L - c`, `c_R = L - c'`, `σ_R = σ`, `ε_R = ε`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par]

/-- **One bulk block, left and right** (module docstring).  Premises: the standing hypotheses `BulkStd`, `1 ≤ Kidx`, the block data
of `local_bulk_cover_of_geom` on `P` (`hov`: `overlap_in_well` with margin `σ`; `hth`: `theta_margin` with `ε`), the strict band
`hband` around `[Jlo, Jhi] ⊇ [lo, hi]`, and one parameter `p0 ∈ P` (to fix `0 < c'`, `c + σ < L`). -/
theorem exists_bulkBlockPair {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Kidx : ℕ} (hk : 1 ≤ Kidx)
    (S : BulkStd Fz P Kidx) {Jlo Jhi lo hi c' c σ ε : ℝ}
    (hband : ∀ p ∈ P, Fz.bandLo p < Jlo ∧ Jhi < Fz.bandHi p)
    (hlohi : lo < hi) (hsub : Icc lo hi ⊆ Icc Jlo Jhi) (hcc : c' < c) (hσ : 0 < σ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {p0 : Par × ℝ} (hp0 : p0 ∈ P)
    (hov : ∀ p ∈ P, ∀ X ∈ Icc lo hi, Fz.uMinus p X + σ < c' ∧ c < Fz.uPlus p X - σ)
    (hth : ∀ p ∈ P, ∀ X ∈ Icc lo hi, ∀ u ∈ Icc c' c,
      |X - Fz.B 0 p u| ≤ (1 - ε) * (2 * Real.sqrt (E0 Fz.L (Fz.G 0 p) u))) :
    ∃ (CL : BulkWeberCore Fz P lo hi 1 pcU pcV) (CR : BulkWeberCore (mirrorFamily Fz) P lo hi 1 pcU pcV),
      BulkRowReg (BulkWeberChart.ofCore CL) ∧ BulkRowReg (BulkWeberChart.ofCore CR) ∧
        CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c := by
  have hbandX : ∀ p ∈ P, ∀ X ∈ Icc lo hi, Fz.bandLo p < X ∧ X < Fz.bandHi p := fun p hp X hX =>
    ⟨(hband p hp).1.trans_le (hsub hX).1, (hsub hX).2.trans_lt (hband p hp).2⟩
  have hX0 : lo ∈ Icc lo hi := ⟨le_rfl, hlohi.le⟩
  obtain ⟨-, hum0, -⟩ := allowed_facts S.hyp hp0 (hbandX p0 hp0 lo hX0).1 (hbandX p0 hp0 lo hX0).2
  obtain ⟨-, -, hup0⟩ := allowed_facts S.hyp hp0 (hbandX p0 hp0 lo hX0).1 (hbandX p0 hp0 lo hX0).2
  obtain ⟨hov1, hov2⟩ := hov p0 hp0 lo hX0
  have hc'pos : 0 < c' := by linarith
  have hcL : c + σ < Fz.L := by linarith
  have hne : ∀ p ∈ P, ∀ X ∈ Icc lo hi, (Icc 0 Fz.L ∩ {u | 0 ≤ Tfun Fz.L (Fz.G 0 p) (Fz.B 0 p) X u}).Nonempty :=
    fun p hp X hX => (allowed_facts S.hyp hp (hbandX p hp X hX).1 (hbandX p hp X hX).2).1
  obtain ⟨hccR, -, -, hovR, hthR⟩ := mirror_bulk_overlap_match Fz (P := P) (Jlo := lo) (Jhi := hi) (c' := c') (c := c) (σ := σ)
    (ε := ε) hcc hne hov hth
  -- left core
  obtain ⟨r, hr⟩ := S.ek
  obtain ⟨CL, -, -, hc'L, hcL', -, -, -, hrowL⟩ := exists_bulkWeberCore_rowReg (F := Fz) (K := P) (Jlo := lo) (Jhi := hi) (c' := c') (c := c)
    (σ := σ) (Kidx := Kidx) (r := r) S.compact S.hyp S.reg hbandX ⟨hc'pos, hcc, hσ, hcL⟩
    (fun μ hμ X hX => ⟨(hov μ hμ X hX).1.le, by linarith [(hov μ hμ X hX).2]⟩) hlohi.le
    ⟨ε, hε0, hε1, hth⟩ hr hk
  -- right core
  have SM := S.mirror
  obtain ⟨rM, hrM⟩ := SM.ek
  have hbandM : ∀ p ∈ P, ∀ X ∈ Icc lo hi, (mirrorFamily Fz).bandLo p < X ∧ X < (mirrorFamily Fz).bandHi p := fun p hp X hX => by
    rw [bandLo_mirror', bandHi_mirror']; exact hbandX p hp X hX
  have hgeomR : 0 < Fz.L - c ∧ Fz.L - c < Fz.L - c' ∧ 0 < σ ∧ Fz.L - c' + σ < Fz.L :=
    ⟨by linarith, by linarith, hσ, by linarith⟩
  obtain ⟨CR, -, -, hc'R, hcR, -, -, -, hrowR⟩ := exists_bulkWeberCore_rowReg (F := mirrorFamily Fz) (K := P) (Jlo := lo) (Jhi := hi)
    (c' := Fz.L - c) (c := Fz.L - c') (σ := σ) (Kidx := Kidx) (r := rM) SM.compact SM.hyp SM.reg hbandM
    hgeomR
    (fun μ hμ X hX => ⟨(hovR μ hμ X hX).1, by linarith [(hovR μ hμ X hX).2]⟩) hlohi.le
    ⟨ε, hε0, hε1, hthR⟩ hrM hk
  exact ⟨CL, CR, hrowL, hrowR, by rw [hcR, hc'L], by rw [hc'R, hcL']⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulkBlockPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkBlockPair

end FormalResearch.JacobiEigenvectors.Charts
