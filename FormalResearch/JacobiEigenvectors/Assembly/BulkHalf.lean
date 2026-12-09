module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.BulkHalfBlock

/-!
# Paper J, bulk half of `ChartCores` (m = 1), part 3: `BulkHalf` and `exists_bulkHalf_local`

Source: `thm:cha-I` (bulk charts at `m = 1`), `lem:tha-geom` (block cover), `thmB.tex` (right bulk charts by mirror symmetry).

`BulkHalf F K Kidx t0` is exactly the bulk part of `ChartCores F K Kidx t0 1 q` (`Jlo`, `Jhi`, `nb`, `lo`, `hi`, `bulkL`, `bulkR`, `overlap_match`,
`cover_bulk`, `blocks_in_J`), together with `Jlo < Jhi` and `BulkRowReg` of `BulkWeberChart.ofCore` of every core (the premises of
`eigGapBound_of_cores_rowReg` and of the bulk part of `TrackBInputs`).

`exists_bulkHalf_local` is the local result: for `μ0 ∈ K`, any `δup, δlo > 0`, any `t1 > 0` and any neighbourhood `S` of `μ0` in `K`, there are a compact
`K' ⊆ S ∩ K` which is a neighbourhood of `μ0` in `K`, `0 < t0 ≤ t1`, and a `BulkHalf F K' Kidx t0` whose energies `Jlo < Jhi` are those of
`local_cover_of_geom_strict` with windows `δup, δlo` (so that `BandCover` holds: `bandLo < Jlo`, `Jhi < bandHi`, `bandHi < Jhi + δup`,
`Jlo - δlo < bandLo` on `paramSet K' t0`; `δup = softUpL.δ0`, `δlo = softLoL.δ0` give the `cover` field of `ChartCores`).  The proof shrinks `K'`
and `t0` three times: for `local_cover_of_geom_strict`, for the standing hypotheses (`bulkStd_frozen`), and for the neighbourhood of `local_bulk_cover_of_geom`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par]

/-- **The bulk half of `ChartCores` at `m = 1`** (module docstring). -/
structure BulkHalf (F : SymbolFamily Par) (K : Set Par) (Kidx : ℕ) (t0 : ℝ) where
  Jlo : ℝ
  Jhi : ℝ
  Jlo_lt : Jlo < Jhi
  nb : ℕ
  lo : Fin nb → ℝ
  hi : Fin nb → ℝ
  bulkL : (ν : Fin nb) → BulkWeberCore (frozenFamily F Kidx) (paramSet K t0) (lo ν) (hi ν) 1 pcU pcV
  bulkR : (ν : Fin nb) → BulkWeberCore (mirrorFamily (frozenFamily F Kidx)) (paramSet K t0) (lo ν) (hi ν) 1 pcU pcV
  rowRegL : ∀ ν, BulkRowReg (BulkWeberChart.ofCore (bulkL ν))
  rowRegR : ∀ ν, BulkRowReg (BulkWeberChart.ofCore (bulkR ν))
  overlap_match : ∀ ν, (bulkR ν).c = F.L - (bulkL ν).c' ∧ (bulkR ν).c' = F.L - (bulkL ν).c
  cover_bulk : ∀ X, Jlo ≤ X → X ≤ Jhi → ∃ ν, lo ν ≤ X ∧ X ≤ hi ν ∧ (lo ν < X ∨ lo ν = Jlo) ∧ (X < hi ν ∨ hi ν = Jhi)
  blocks_in_J : ∀ ν, Jlo ≤ lo ν ∧ lo ν ≤ hi ν ∧ hi ν ≤ Jhi

/-- The relation of the bulk energy interval to the band and to the soft windows `δup`, `δlo` (the `cover` field of `ChartCores` with
`δup = softUpL.δ0`, `δlo = softLoL.δ0`, apart from `Jlo ≤ Jhi`, which is `Jlo_lt`). -/
def BulkHalf.BandCover {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} (B : BulkHalf F K Kidx t0) (δup δlo : ℝ) : Prop :=
  ∀ p ∈ paramSet K t0, (frozenFamily F Kidx).bandLo p < B.Jlo ∧ B.Jhi < (frozenFamily F Kidx).bandHi p ∧
    (frozenFamily F Kidx).bandHi p < B.Jhi + δup ∧ B.Jlo - δlo < (frozenFamily F Kidx).bandLo p

/-- A compact neighbourhood of `μ0` in `K` inside a given neighbourhood `S` of `μ0` in `K`. -/
theorem exists_compact_nhd [RegularSpace Par] {K S : Set Par} (hK : IsCompact K) {μ0 : Par} (hμ0 : μ0 ∈ K) (hS : S ∈ 𝓝[K] μ0) :
    ∃ K' : Set Par, IsCompact K' ∧ K' ⊆ K ∧ K' ⊆ S ∧ K' ∈ 𝓝[K] μ0 ∧ μ0 ∈ K' := by
  obtain ⟨V, hVo, hμV, hVK⟩ := mem_nhdsWithin.mp hS
  obtain ⟨C, hCn, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hμV)
  refine ⟨K ∩ C, hK.inter_right hCc, inter_subset_left, fun x hx => hVK ⟨hCV hx.2, hx.1⟩, ?_, hμ0, mem_of_mem_nhds hCn⟩
  exact mem_nhdsWithin.mpr ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hCn,
    fun x hx => ⟨hx.2, interior_subset hx.1⟩⟩

/-- **The bulk half, locally** (module docstring).  Premises: `K` compact, `HypOn F K`, `DM F K (2 Kidx + 1)`, `1 ≤ Kidx`. -/
theorem exists_bulkHalf_local [RegularSpace Par] {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} (hK : IsCompact K)
    (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1)) (hk : 1 ≤ Kidx) {μ0 : Par} (hμ0 : μ0 ∈ K) {δup δlo : ℝ}
    (hδup : 0 < δup) (hδlo : 0 < δlo) {t1 : ℝ} (ht1 : 0 < t1) {S : Set Par} (hS : S ∈ 𝓝[K] μ0) :
    ∃ K' : Set Par, K' ∈ 𝓝[K] μ0 ∧ K' ⊆ K ∧ K' ⊆ S ∧ IsCompact K' ∧ μ0 ∈ K' ∧ ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ t1 ∧
      ∃ B : BulkHalf F K' Kidx t0, B.BandCover δup δlo := by
  -- stage 1: the energies and the soft-window cover
  obtain ⟨K0, hK0, t00, Jlo, Jhi, ht00, -, hJlt, hcov⟩ :=
    local_cover_of_geom_strict F hK hH (stdDM_of_dm hK hD).d1 μ0 hμ0 hδup hδlo Kidx
  -- stage 2: the standing hypotheses
  obtain ⟨tS, htS, hstd⟩ := bulkStd_frozen hK hH hD
  obtain ⟨K1, hK1c, hK1K, hK1S, hK1n, hμ1⟩ := exists_compact_nhd hK hμ0 (Filter.inter_mem hK0 hS)
  set tt : ℝ := min (min t00 tS) t1 with htt
  have htt0 : 0 < tt := lt_min (lt_min ht00 htS) ht1
  have htt_t00 : tt ≤ t00 := (min_le_left _ _).trans (min_le_left _ _)
  have htt_tS : tt ≤ tS := (min_le_left _ _).trans (min_le_right _ _)
  have htt_t1 : tt ≤ t1 := min_le_right _ _
  have hsubI : ∀ {a b : ℝ}, a ≤ b → Icc (-a) a ⊆ Icc (-b) b := fun h => Icc_subset_Icc (by linarith) h
  have hP1c : IsCompact (paramSet K1 tt) := hK1c.prod isCompact_Icc
  have hP1sub : paramSet K1 tt ⊆ paramSet K tt := Set.prod_mono hK1K subset_rfl
  have S1 : BulkStd (frozenFamily F Kidx) (paramSet K1 tt) Kidx := (hstd tt htt0 htt_tS).mono hP1sub hP1c
  have hP1cov : ∀ p ∈ paramSet K1 tt, p ∈ paramSet K0 t00 := fun p hp =>
    ⟨(hK1S hp.1).1, hsubI htt_t00 hp.2⟩
  have hband1 : ∀ p ∈ paramSet K1 tt, (frozenFamily F Kidx).bandLo p < Jlo ∧ Jhi < (frozenFamily F Kidx).bandHi p :=
    fun p hp => let h := hcov p (hP1cov p hp); ⟨h.1, h.2.2.1⟩
  have hp01 : ((μ0, (0 : ℝ)) : Par × ℝ) ∈ paramSet K1 tt := ⟨hμ1, ⟨by linarith, by linarith⟩⟩
  -- stage 3: the blocks
  obtain ⟨N, hN, nb, lo, hi, c', c, σ, ε, hnb, hσ, hε0, hε1, hblk, hcovB, hcc, hov⟩ :=
    local_bulk_cover_of_geom (frozenFamily F Kidx) hP1c S1.hyp (principalReg_mono S1.reg (by norm_num)) (μ0, 0) hp01 hJlt hband1
  obtain ⟨W, hWo, hW0, hWN⟩ := mem_nhdsWithin.mp hN
  obtain ⟨V, hV, s, hs, hVs⟩ := mem_nhds_prod_iff.mp (hWo.mem_nhds hW0)
  obtain ⟨e, he, hes⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨K2, hK2c, hK2K, hK2S, hK2n, hμ2⟩ := exists_compact_nhd hK hμ0
    (Filter.inter_mem hK1n (Filter.inter_mem hS (mem_nhdsWithin_of_mem_nhds hV)))
  set t2 : ℝ := min tt (e / 2) with ht2
  have ht20 : 0 < t2 := lt_min htt0 (half_pos he)
  have ht2tt : t2 ≤ tt := min_le_left _ _
  have ht2e : t2 ≤ e / 2 := min_le_right _ _
  have hP2sub : paramSet K2 t2 ⊆ paramSet K1 tt := fun p hp => ⟨(hK2S hp.1).1, hsubI ht2tt hp.2⟩
  have hP2N : ∀ p ∈ paramSet K2 t2, p ∈ N := fun p hp => by
    refine hWN ⟨hVs ⟨(hK2S hp.1).2.2, hes ?_⟩, hP2sub hp⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have := abs_le.mpr ⟨hp.2.1, hp.2.2⟩
    linarith
  have hP2c : IsCompact (paramSet K2 t2) := hK2c.prod isCompact_Icc
  have S2 : BulkStd (frozenFamily F Kidx) (paramSet K2 t2) Kidx := S1.mono hP2sub hP2c
  have hp02 : ((μ0, (0 : ℝ)) : Par × ℝ) ∈ paramSet K2 t2 := ⟨hμ2, ⟨by linarith, by linarith⟩⟩
  have hpair : ∀ ν : Fin nb, ∃ (CL : BulkWeberCore (frozenFamily F Kidx) (paramSet K2 t2) (lo ν) (hi ν) 1 pcU pcV)
      (CR : BulkWeberCore (mirrorFamily (frozenFamily F Kidx)) (paramSet K2 t2) (lo ν) (hi ν) 1 pcU pcV),
      BulkRowReg (BulkWeberChart.ofCore CL) ∧ BulkRowReg (BulkWeberChart.ofCore CR) ∧
        CR.c = F.L - CL.c' ∧ CR.c' = F.L - CL.c := fun ν =>
    exists_bulkBlockPair hk S2 (fun p hp => hband1 p (hP2sub hp)) (hblk ν).1 (hblk ν).2 (hcc ν) hσ hε0 hε1 hp02
      (fun p hp X hX => let h := hov ν p ⟨hP2N p hp, hP2sub hp⟩ X hX; ⟨h.1, h.2.1⟩)
      (fun p hp X hX => (hov ν p ⟨hP2N p hp, hP2sub hp⟩ X hX).2.2)
  choose CL CR hL hR hm using hpair
  refine ⟨K2, hK2n, hK2K, fun x hx => (hK2S hx).2.1, hK2c, hμ2, t2, ht20, ht2tt.trans htt_t1, ?_⟩
  have hbl : ∀ ν, Jlo ≤ lo ν ∧ lo ν ≤ hi ν ∧ hi ν ≤ Jhi := fun ν =>
    ⟨((hblk ν).2 ⟨le_rfl, (hblk ν).1.le⟩).1, (hblk ν).1.le, ((hblk ν).2 ⟨(hblk ν).1.le, le_rfl⟩).2⟩
  refine ⟨⟨Jlo, Jhi, hJlt, nb, lo, hi, CL, CR, hL, hR, hm, fun X h1 h2 => hcovB X ⟨h1, h2⟩, hbl⟩, fun p hp => ?_⟩
  obtain ⟨h1, -, h3, h4, h5⟩ := hcov p (hP1cov p (hP2sub hp))
  exact ⟨h1, h3, h4, h5⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_bulkHalf_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bulkHalf_local

end FormalResearch.JacobiEigenvectors.Charts
