module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M1SoftHalfProof
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkCasProof
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkPhaseS0
public import FormalResearch.JacobiEigenvectors.Assembly.M2CoverGlue

/-!
# Paper J, Milestone M2: local `Layer4Inputs` at `M = 1` and M2 headlines (`thm:A` (i), `cor:eigen` (a)–(d))

Source: Paper J `main_results.tex`, `thm:A` (i) and `cor:eigen` (a)–(d); `app_thmA.tex`,
`thm:smo-BSr`, `lem:smo-bulkphase`, `lem:smo-S0`, `thm:smo-spec`.

## What is proved here (guard-verified)

* `stdDM_trunc_one`: `DM G K 1 → StdDM (truncFamily G 1) K 1` (from `dm_truncSM` and `frozenReg_trunc`).
* `exists_bulkHalf_m2_local`: local bulk half of `truncFamily G 1` on a compact neighbourhood
  `K' ∈ 𝓝[K] μ0`, `t0 > 0`, with `weberChain` equalities exported so `bulkPhase_casoratian_m1`
  applies directly.
* `BulkActionBddM1 G K`: named `Prop` for the uniform-in-`μ` `C^3` norm bound of
  `(X, t) ↦ actionS0 (frozenFamily (truncFamily G 1) 1) (μ, t) X` on each bulk block.
  The pointwise-in-`μ` joint `C^3` regularity `BulkPhaseInputs.Sigma_reg` (including through
  hard-edge turning-point collisions) is proved unconditionally in `Assembly/M2BulkPhaseS0.lean`.
* `SoftPhaseRegM1 G K`: named `Prop` bundling the soft-edge `C^3` regularity inputs at `M = 1`
  (`bandHi_reg` — proved on master as `bandHi_contDiffOn_of_stdDM` (`Charts/BandHiRegFrozen.lean`), not yet folded out of this premise — together with `muS_reg`
  for `r = 0` and `Sigma_bdd`) for the soft charts of `truncSM G 1` at both band ends, with
  `bandHi_close` already discharged by `softPhase_bandHi_close`.
* `exists_local_layer4_m1`: builds `Layer4Inputs G K' 1` on a compact neighbourhood `K' ∈ 𝓝[K] μ0`
  of every `μ0 ∈ K`, discharging `ChartInputs`, `BulkPhaseInputs.casoratian`, `SoftPhaseInputs.bandHi_close`,
  and the cover constants `hw, hlt, hJhi, hJlo, hwb, hKidx`.
* **Headlines**:
  - `thmAi_m2_one`: `ThmAi G K 1` from `[RegularSpace Par]`, `BulkActionBddM1 G K`, `SoftPhaseRegM1 G K`.
  - `thmAi_m2_zero_of_dm1`: conclusion of `ThmAi G K 0` under `DM G K 1` and the same premises.
  - `corEigenS1_m2`: `CorEigenS1 G K` (`cor:eigen` (a)) from `[RegularSpace Par]`, `BulkActionBddM1 G K`, `SoftPhaseRegM1 G K`.
  - `corEigen_m2`: full `CorEigen G K M` (`cor:eigen` (a)–(d), all `M : ℕ`), where (b), (c), (d) are
    already unconditional (`Assembly/M2BandSlope.lean`) and (a) is `corEigenS1_m2`.
-/

@[expose] public section

noncomputable section

universe u

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set Filter Topology FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type u} [TopologicalSpace Par]

/-! ### `StdDM` of `truncFamily G 1` from `DM G K 1` -/

/-- `truncFamily G 1` satisfies `StdDM (truncFamily G 1) K 1` directly from `DM G K 1`
(since `truncFamily G 1 = truncSM G 1` definitionally, `dm_truncSM` and `frozenReg_trunc`). -/
theorem stdDM_trunc_one {G : SymbolFamily Par} {K : Set Par} (hD : DM G K 1) :
    StdDM (truncSM G 1) K 1 :=
  ⟨dm_truncSM G K 1 hD, regBudget 1, frozenReg_trunc G K 1 1 rfl hD⟩

/-! ### Named analytic regularity premises for `BulkPhaseInputs` and `SoftPhaseInputs` at `M = 1` -/

/-- **Bulk `S_0` uniform `C^3` norm bound premise at `M = 1`** (`BulkPhaseInputs.Sigma_bdd` at `M = 1`):
on any compact `K' ⊆ K`, `t0 > 0`, and bulk energy block `[Jlo, Jhi]` strictly inside the frozen
band of `Fz := frozenFamily (truncSM G 1) 1`, the `C^3` norm of `(X, t) ↦ actionS0 Fz (μ, t) X`
on `[Jlo, Jhi] × [-t0, t0]` is bounded uniformly in `μ ∈ K'`.
(Pointwise-in-`μ` joint `C^3` regularity `BulkPhaseInputs.Sigma_reg` is proved unconditionally in
`Assembly/M2BulkPhaseS0.lean`.) -/
def BulkActionBddM1 (G : SymbolFamily Par) (K : Set Par) : Prop :=
  ∀ {K' : Set Par} {t0 Jlo Jhi : ℝ}, IsCompact K' → K' ⊆ K → 0 < t0 → Jlo < Jhi →
    HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t0) →
    (∀ p ∈ paramSet K' t0,
      (frozenFamily (truncSM G 1) 1).bandLo p < Jlo ∧
      Jhi < (frozenFamily (truncSM G 1) 1).bandHi p) →
    ∃ C : ℝ, ∀ μ ∈ K', ∀ i ≤ 3, ∀ p ∈ Icc Jlo Jhi ×ˢ Icc (-t0) t0,
      ‖iteratedFDerivWithin ℝ i
        (fun q : ℝ × ℝ => actionS0 (frozenFamily (truncSM G 1) 1) (μ, q.2) q.1)
        (Icc Jlo Jhi ×ˢ Icc (-t0) t0) p‖ ≤ C

/-- **Soft-edge `C^3` regularity premise at `M = 1`**: supplies the soft half of `truncFamily G 1`
together with `bandHi_reg` (`ContDiffOn ℝ 3` of `t ↦ X_s^±(μ, t)`, proved in
`Charts/BandHiReg*.lean`), `muS_reg` (`r = 0`: joint `C^3` in `(α, t)` of `mu_0`), and `Sigma_bdd`
(uniform `C^3` norm bound of `softSigma`) on both band ends, with a common window width `w > 0`
chosen before `K', t0` (matching the `δ0`-first quantifier order of `SoftHalfAt`).
`bandHi_close` is discharged automatically via `softPhase_bandHi_close`. -/
def SoftPhaseRegM1 (G : SymbolFamily Par) (K : Set Par) : Prop :=
  ∃ (δup δlo w ρ t_s : ℝ), 0 < δup ∧ 0 < δlo ∧ 0 < w ∧ 0 < ρ ∧ w + ρ ≤ δup ∧ w + ρ ≤ δlo ∧ 0 < t_s ∧
    ∀ {K' : Set Par} {t0 : ℝ}, IsCompact K' → K' ⊆ K → 0 < t0 → t0 ≤ t_s →
      ∃ (S : SoftHalf (truncFamily G 1) K' 1 t0 δup δlo),
        let Fz := frozenFamily (truncSM G 1) 1
        let Cu := S.softUpL.pairChartL S.softUpR S.mirror_up S.fam_upL
        let Cl := S.softLoL.pairChartL S.softLoR S.mirror_lo S.fam_loL
        -- `bandHi_reg` (exact shape of `SoftPhaseInputs.bandHi_reg` at `M = 1`, upper & lower)
        (∀ μ ∈ K', ContDiffOn ℝ 3 (fun t => Fz.bandHi (μ, t)) (Icc (-t0) t0)) ∧
        (∀ μ ∈ K', ContDiffOn ℝ 3 (fun t => (negFamily Fz).bandHi (μ, t)) (Icc (-t0) t0)) ∧
        -- `muS_reg` (`r = 0`, upper & lower)
        (∀ μ ∈ K', JetRegJ (fun α t => Cu.muS 0 (μ, t) α) (Icc (-(w + ρ)) (w + ρ)) t0 3) ∧
        (∀ μ ∈ K', JetRegJ (fun α t => Cl.muS 0 (μ, t) α) (Icc (-(w + ρ)) (w + ρ)) t0 3) ∧
        -- `Sigma_bdd` (upper & lower)
        (∃ Cbu : ℝ, ∀ μ ∈ K', ∀ j ≤ 1, ∀ i ≤ 3,
          ∀ p ∈ Icc (Fz.bandHi (μ, 0) - w) (Fz.bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0,
            ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma Cu μ j q.1 q.2)
              (Icc (Fz.bandHi (μ, 0) - w) (Fz.bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0) p‖ ≤ Cbu) ∧
        (∃ Cbl : ℝ, ∀ μ ∈ K', ∀ j ≤ 1, ∀ i ≤ 3,
          ∀ p ∈ Icc ((negFamily Fz).bandHi (μ, 0) - w) ((negFamily Fz).bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0,
            ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma Cl μ j q.1 q.2)
              (Icc ((negFamily Fz).bandHi (μ, 0) - w) ((negFamily Fz).bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0) p‖ ≤ Cbl)

/-! ### Local bulk half with exported `weberChain` equalities -/

/-- Local bulk half of `F` on `paramSet K' t0` together with the explicit `weberChain` equalities,
`BulkStd`, and strict block endpoints needed to construct `BulkPhaseInputs` at `M = 1`. -/
private structure BulkHalfM2 (F : SymbolFamily Par) (K : Set Par) (Kidx : ℕ) (t0 : ℝ) where
  B : BulkHalf F K Kidx t0
  std : BulkStd (frozenFamily F Kidx) (paramSet K t0) Kidx
  hlt : ∀ ν, B.lo ν < B.hi ν
  hchL : ∀ ν p X N, (B.bulkL ν).chain p X N =
    weberChain (frozenFamily F Kidx) (B.bulkL ν).c (bulkWeberYExt (frozenFamily F Kidx) p X)
      (bulkG0 (frozenFamily F Kidx) p X) (weberPP (frozenFamily F Kidx) p N)
      (weberQQ (frozenFamily F Kidx) p N X) p X N
  hchR : ∀ ν p X N, (B.bulkR ν).chain p X N =
    weberChain (mirrorFamily (frozenFamily F Kidx)) (B.bulkR ν).c
      (bulkWeberYExt (mirrorFamily (frozenFamily F Kidx)) p X)
      (bulkG0 (mirrorFamily (frozenFamily F Kidx)) p X)
      (weberPP (mirrorFamily (frozenFamily F Kidx)) p N)
      (weberQQ (mirrorFamily (frozenFamily F Kidx)) p N X) p X N

private lemma exists_bulkBlockPair_m2 {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Kidx : ℕ}
    (hk : 1 ≤ Kidx) (S : BulkStd Fz P Kidx) {Jlo Jhi lo hi c' c σ ε : ℝ}
    (hband : ∀ p ∈ P, Fz.bandLo p < Jlo ∧ Jhi < Fz.bandHi p)
    (hlohi : lo < hi) (hsub : Icc lo hi ⊆ Icc Jlo Jhi) (hcc : c' < c) (hσ : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1) {p0 : Par × ℝ} (hp0 : p0 ∈ P)
    (hov : ∀ p ∈ P, ∀ X ∈ Icc lo hi, Fz.uMinus p X + σ < c' ∧ c < Fz.uPlus p X - σ)
    (hth : ∀ p ∈ P, ∀ X ∈ Icc lo hi, ∀ u ∈ Icc c' c,
      |X - Fz.B 0 p u| ≤ (1 - ε) * (2 * Real.sqrt (E0 Fz.L (Fz.G 0 p) u))) :
    ∃ (CL : BulkWeberCore Fz P lo hi 1 pcU pcV) (CR : BulkWeberCore (mirrorFamily Fz) P lo hi 1 pcU pcV),
      BulkRowReg (BulkWeberChart.ofCore CL) ∧ BulkRowReg (BulkWeberChart.ofCore CR) ∧
        CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c ∧
        (∀ p X N, CL.chain p X N = weberChain Fz CL.c (bulkWeberYExt Fz p X) (bulkG0 Fz p X)
          (weberPP Fz p N) (weberQQ Fz p N X) p X N) ∧
        (∀ p X N, CR.chain p X N = weberChain (mirrorFamily Fz) CR.c
          (bulkWeberYExt (mirrorFamily Fz) p X) (bulkG0 (mirrorFamily Fz) p X)
          (weberPP (mirrorFamily Fz) p N) (weberQQ (mirrorFamily Fz) p N X) p X N) := by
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
  obtain ⟨r, hr⟩ := S.ek
  obtain ⟨CL, -, -, hc'L, hcL', -, -, hchL, hrowL⟩ := exists_bulkWeberCore_rowReg (F := Fz) (K := P) (Jlo := lo) (Jhi := hi)
    (c' := c') (c := c) (σ := σ) (Kidx := Kidx) (r := r) S.compact S.hyp S.reg hbandX ⟨hc'pos, hcc, hσ, hcL⟩
    (fun μ hμ X hX => ⟨(hov μ hμ X hX).1.le, by linarith [(hov μ hμ X hX).2]⟩) hlohi.le
    ⟨ε, hε0, hε1, hth⟩ hr hk
  have SM := S.mirror
  obtain ⟨rM, hrM⟩ := SM.ek
  have hbandM : ∀ p ∈ P, ∀ X ∈ Icc lo hi, (mirrorFamily Fz).bandLo p < X ∧ X < (mirrorFamily Fz).bandHi p := fun p hp X hX => by
    rw [bandLo_mirror', bandHi_mirror']; exact hbandX p hp X hX
  have hgeomR : 0 < Fz.L - c ∧ Fz.L - c < Fz.L - c' ∧ 0 < σ ∧ Fz.L - c' + σ < Fz.L :=
    ⟨by linarith, by linarith, hσ, by linarith⟩
  obtain ⟨CR, -, -, hc'R, hcR, -, -, hchR, hrowR⟩ := exists_bulkWeberCore_rowReg (F := mirrorFamily Fz) (K := P) (Jlo := lo) (Jhi := hi)
    (c' := Fz.L - c) (c := Fz.L - c') (σ := σ) (Kidx := Kidx) (r := rM) SM.compact SM.hyp SM.reg hbandM
    hgeomR (fun μ hμ X hX => ⟨(hovR μ hμ X hX).1, by linarith [(hovR μ hμ X hX).2]⟩) hlohi.le
    ⟨ε, hε0, hε1, hthR⟩ hrM hk
  exact ⟨CL, CR, hrowL, hrowR, by rw [hcR, hc'L], by rw [hc'R, hcL'],
    fun p X N => by rw [hcL']; exact hchL p X N,
    fun p X N => by rw [hcR]; exact hchR p X N⟩

private lemma exists_bulkHalf_m2_local [RegularSpace Par] {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ}
    (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K Kidx) (hk : 1 ≤ Kidx)
    {μ0 : Par} (hμ0 : μ0 ∈ K) {δup δlo t1 : ℝ} (hδup : 0 < δup) (hδlo : 0 < δlo) (ht1 : 0 < t1) :
    ∃ K' : Set Par, K' ∈ 𝓝[K] μ0 ∧ K' ⊆ K ∧ IsCompact K' ∧ μ0 ∈ K' ∧ ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ t1 ∧
      ∃ BM : BulkHalfM2 F K' Kidx t0, BM.B.BandCover δup δlo := by
  obtain ⟨K0, hK0, t00, Jlo, Jhi, ht00, -, hJlt, hcov⟩ :=
    local_cover_of_geom_strict F hK hH hD.d1 μ0 hμ0 hδup hδlo Kidx
  obtain ⟨tS, htS, hstd⟩ := bulkStd_frozen hK hH hD
  obtain ⟨K1, hK1c, hK1K, hK1S, hK1n, hμ1⟩ := exists_compact_nhd hK hμ0 hK0
  set tt : ℝ := min (min t00 tS) t1
  have htt0 : 0 < tt := lt_min (lt_min ht00 htS) ht1
  have htt_t00 : tt ≤ t00 := (min_le_left _ _).trans (min_le_left _ _)
  have htt_tS : tt ≤ tS := (min_le_left _ _).trans (min_le_right _ _)
  have htt_t1 : tt ≤ t1 := min_le_right _ _
  have hsubI : ∀ {a b : ℝ}, a ≤ b → Icc (-a) a ⊆ Icc (-b) b := fun h => Icc_subset_Icc (by linarith) h
  have hP1c : IsCompact (paramSet K1 tt) := hK1c.prod isCompact_Icc
  have hP1sub : paramSet K1 tt ⊆ paramSet K tt := Set.prod_mono hK1K subset_rfl
  have S1 : BulkStd (frozenFamily F Kidx) (paramSet K1 tt) Kidx := (hstd tt htt0 htt_tS).mono hP1sub hP1c
  have hP1cov : ∀ p ∈ paramSet K1 tt, p ∈ paramSet K0 t00 := fun p hp => ⟨hK1S hp.1, hsubI htt_t00 hp.2⟩
  have hband1 : ∀ p ∈ paramSet K1 tt, (frozenFamily F Kidx).bandLo p < Jlo ∧ Jhi < (frozenFamily F Kidx).bandHi p :=
    fun p hp => let h := hcov p (hP1cov p hp); ⟨h.1, h.2.2.1⟩
  have hp01 : ((μ0, (0 : ℝ)) : Par × ℝ) ∈ paramSet K1 tt := ⟨hμ1, ⟨by linarith, by linarith⟩⟩
  obtain ⟨N, hN, nb, lo, hi, c', c, σ, ε, hnb, hσ, hε0, hε1, hblk, hcovB, hcc, hov⟩ :=
    local_bulk_cover_of_geom (frozenFamily F Kidx) hP1c S1.hyp (principalReg_mono S1.reg (by norm_num)) (μ0, 0) hp01 hJlt hband1
  obtain ⟨W, hWo, hW0, hWN⟩ := mem_nhdsWithin.mp hN
  obtain ⟨V, hV, s, hs, hVs⟩ := mem_nhds_prod_iff.mp (hWo.mem_nhds hW0)
  obtain ⟨e, he, hes⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨K2, hK2c, hK2K, hK2S, hK2n, hμ2⟩ := exists_compact_nhd hK hμ0
    (Filter.inter_mem hK1n (mem_nhdsWithin_of_mem_nhds hV))
  set t2 : ℝ := min tt (e / 2)
  have ht20 : 0 < t2 := lt_min htt0 (half_pos he)
  have ht2tt : t2 ≤ tt := min_le_left _ _
  have ht2e : t2 ≤ e / 2 := min_le_right _ _
  have hP2sub : paramSet K2 t2 ⊆ paramSet K1 tt := fun p hp => ⟨(hK2S hp.1).1, hsubI ht2tt hp.2⟩
  have hP2N : ∀ p ∈ paramSet K2 t2, p ∈ N := fun p hp => by
    refine hWN ⟨hVs ⟨(hK2S hp.1).2, hes ?_⟩, hP2sub hp⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have := abs_le.mpr ⟨hp.2.1, hp.2.2⟩
    linarith
  have hP2c : IsCompact (paramSet K2 t2) := hK2c.prod isCompact_Icc
  have S2 : BulkStd (frozenFamily F Kidx) (paramSet K2 t2) Kidx := S1.mono hP2sub hP2c
  have hp02 : ((μ0, (0 : ℝ)) : Par × ℝ) ∈ paramSet K2 t2 := ⟨hμ2, ⟨by linarith, by linarith⟩⟩
  have hpair : ∀ ν : Fin nb, ∃ (CL : BulkWeberCore (frozenFamily F Kidx) (paramSet K2 t2) (lo ν) (hi ν) 1 pcU pcV)
      (CR : BulkWeberCore (mirrorFamily (frozenFamily F Kidx)) (paramSet K2 t2) (lo ν) (hi ν) 1 pcU pcV),
      BulkRowReg (BulkWeberChart.ofCore CL) ∧ BulkRowReg (BulkWeberChart.ofCore CR) ∧
        CR.c = F.L - CL.c' ∧ CR.c' = F.L - CL.c ∧
        (∀ p X N, CL.chain p X N = weberChain (frozenFamily F Kidx) CL.c (bulkWeberYExt (frozenFamily F Kidx) p X)
          (bulkG0 (frozenFamily F Kidx) p X) (weberPP (frozenFamily F Kidx) p N) (weberQQ (frozenFamily F Kidx) p N X) p X N) ∧
        (∀ p X N, CR.chain p X N = weberChain (mirrorFamily (frozenFamily F Kidx)) CR.c
          (bulkWeberYExt (mirrorFamily (frozenFamily F Kidx)) p X) (bulkG0 (mirrorFamily (frozenFamily F Kidx)) p X)
          (weberPP (mirrorFamily (frozenFamily F Kidx)) p N) (weberQQ (mirrorFamily (frozenFamily F Kidx)) p N X) p X N) :=
    fun ν => exists_bulkBlockPair_m2 hk S2 (fun p hp => hband1 p (hP2sub hp)) (hblk ν).1 (hblk ν).2 (hcc ν) hσ hε0 hε1 hp02
      (fun p hp X hX => let h := hov ν p ⟨hP2N p hp, hP2sub hp⟩ X hX; ⟨h.1, h.2.1⟩)
      (fun p hp X hX => (hov ν p ⟨hP2N p hp, hP2sub hp⟩ X hX).2.2)
  choose CL CR hL hR hm1 hm2 hchL hchR using hpair
  refine ⟨K2, hK2n, hK2K, hK2c, hμ2, t2, ht20, ht2tt.trans htt_t1, ?_⟩
  have hbl : ∀ ν, Jlo ≤ lo ν ∧ lo ν ≤ hi ν ∧ hi ν ≤ Jhi := fun ν =>
    ⟨((hblk ν).2 ⟨le_rfl, (hblk ν).1.le⟩).1, (hblk ν).1.le, ((hblk ν).2 ⟨(hblk ν).1.le, le_rfl⟩).2⟩
  refine ⟨⟨⟨Jlo, Jhi, hJlt, nb, lo, hi, CL, CR, hL, hR, fun ν => ⟨hm1 ν, hm2 ν⟩, fun X h1 h2 => hcovB X ⟨h1, h2⟩, hbl⟩,
    S2, fun ν => (hblk ν).1, hchL, hchR⟩, fun p hp => ?_⟩
  obtain ⟨h1, -, h3, h4, h5⟩ := hcov p (hP1cov p (hP2sub hp))
  exact ⟨h1, h3, h4, h5⟩

/-! ### Local `Layer4Inputs G K' 1` and M2 headlines -/

/-- **Local `Layer4Inputs G K' 1`** near every `μ0 ∈ K`, from `BulkActionBddM1` and `SoftPhaseRegM1`. -/
theorem exists_local_layer4_m1 [RegularSpace Par] {G : SymbolFamily Par} {K : Set Par}
    (hK : IsCompact K) (hH : HypOn G K) (hD : DM G K 1)
    (hBulk : BulkActionBddM1 G K) (hSoft : SoftPhaseRegM1 G K) :
    ∀ μ0 ∈ K, ∃ K' : Set Par, K' ∈ 𝓝[K] μ0 ∧ K' ⊆ K ∧ IsCompact K' ∧ μ0 ∈ K' ∧
      Nonempty (Layer4Inputs G K' 1) := by
  have hHT : HypOn (truncSM G 1) K := hypOn_truncSM G K 1 hH
  have hDT : DM (truncSM G 1) K 1 := dm_truncSM G K 1 hD
  have hST : StdDM (truncSM G 1) K 1 := stdDM_trunc_one hD
  obtain ⟨δup, δlo, w, ρ, t_s, hδup, hδlo, hw_pos, hρ_pos, hwu, hwl, hts, hSoftK⟩ := hSoft
  have hDn_trunc : DM (negFamily (truncSM G 1)) K 1 := by
    refine ⟨fun j hj => ⟨(hDT.reg j hj).1, ⟨fun μ hμ => ((hDT.reg j hj).2.1 μ hμ).neg, fun i hi => ?_⟩⟩, ?_⟩
    · exact ((hDT.reg j hj).2.2 i hi).neg.congr fun p _ => iteratedDerivWithin_neg (f := (truncSM G 1).B j p.1)
    · obtain ⟨C, hC⟩ := hDT.rem
      refine ⟨C, fun μ hμ N s hs => ⟨(hC μ hμ N s hs).1, ?_⟩⟩
      have h2 := (hC μ hμ N s hs).2
      have hstep_eq : (negFamily (truncSM G 1)).step N = (truncSM G 1).step N := rfl
      have heq : (negFamily (truncSM G 1)).Bh μ ((negFamily (truncSM G 1)).step N) s -
          ∑ j ∈ range 2, (negFamily (truncSM G 1)).step N ^ j * (negFamily (truncSM G 1)).B j μ s =
          -((truncSM G 1).Bh μ ((truncSM G 1).step N) s -
            ∑ j ∈ range 2, (truncSM G 1).step N ^ j * (truncSM G 1).B j μ s) := by
        rw [hstep_eq]; simp only [negFamily, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]; ring
      rw [heq, abs_neg]; exact h2
  -- Compute a uniform positive lower bound `bw > 0` on `bandHi μ - bandLo μ` over compact `K`
  have hbw : ∃ bw : ℝ, 0 < bw ∧ ∀ μ ∈ K, bw ≤ (truncSM G 1).bandHi μ - (truncSM G 1).bandLo μ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    have hcore := coreReg_of_DM hK hDT
    have hcoreN := coreReg_of_DM hK hDn_trunc
    have hlo_cont : ContinuousOn (truncSM G 1).bandLo K := by
      have hc : ContinuousOn (negFamily (truncSM G 1)).bandHi K :=
        continuousOn_iff_continuous_domRestrict.mpr hcoreN.contBandHi
      refine hc.neg.congr fun μ _ => ?_
      dsimp only [Pi.neg_apply]
      have hnb : (negFamily (truncSM G 1)).bandHi μ = -(truncSM G 1).bandLo μ := by
        unfold SymbolFamily.bandHi SymbolFamily.bandLo negFamily Xsp Xsm fPlus fMinus
        simp only
        have h : (fun u => -(truncSM G 1).B 0 μ u + 2 * Real.sqrt (E0 (truncSM G 1).L ((truncSM G 1).G 0 μ) u)) '' Icc 0 (truncSM G 1).L =
            (fun x => -x) '' ((fun u => (truncSM G 1).B 0 μ u - 2 * Real.sqrt (E0 (truncSM G 1).L ((truncSM G 1).G 0 μ) u)) '' Icc 0 (truncSM G 1).L) := by
          rw [← Set.image_comp]; congr 1; funext u; simp; ring
        have hs : sSup ((fun x => -x) '' ((fun u => (truncSM G 1).B 0 μ u - 2 * Real.sqrt (E0 (truncSM G 1).L ((truncSM G 1).G 0 μ) u)) '' Icc 0 (truncSM G 1).L)) =
            -sInf ((fun u => (truncSM G 1).B 0 μ u - 2 * Real.sqrt (E0 (truncSM G 1).L ((truncSM G 1).G 0 μ) u)) '' Icc 0 (truncSM G 1).L) := by
          open scoped Pointwise in
          rw [Set.image_neg_eq_neg, Real.sSup_neg]
        rw [h, hs]
      rw [hnb, neg_neg]
    have hcont : ContinuousOn (fun μ => (truncSM G 1).bandHi μ - (truncSM G 1).bandLo μ) K :=
      (continuousOn_iff_continuous_domRestrict.mpr hcore.contBandHi).sub hlo_cont
    obtain ⟨μm, hμm, hmin⟩ := hK.exists_isMinOn hKne hcont
    have hlt := bandLo_lt_bandHi (truncSM G 1) K 1 hHT hDT μm hμm
    exact ⟨(truncSM G 1).bandHi μm - (truncSM G 1).bandLo μm, by linarith, fun μ hμ => hmin hμ⟩
  obtain ⟨bw, hbw_pos, hbw_le⟩ := hbw
  set w_eff : ℝ := min w bw
  have hw_eff_pos : 0 < w_eff := lt_min hw_pos hbw_pos
  have hw_eff_le_w : w_eff ≤ w := min_le_left _ _
  have hwr_le : w_eff + ρ ≤ w + ρ := by linarith
  obtain ⟨t_cu, ht_cu_pos, _, hcl_u⟩ := softPhase_bandHi_close (truncSM G 1) hK 1 hST hρ_pos
  have hST_neg : StdDM (negFamily (truncSM G 1)) K 1 := by
    obtain ⟨r, hr⟩ := hST.frozen
    exact ⟨hDn_trunc, r, by
      refine ⟨hr.budget, fun j hj => ?_, ?_⟩
      · have h := hr.reg j hj
        refine ⟨h.1,
          ⟨fun μ hμ => (h.2.1.1 μ hμ).neg, fun i hi => (h.2.1.2 i hi).neg.congr fun p _ =>
            iteratedDerivWithin_neg (f := (truncSM G 1).B (2 * j) p.1)⟩,
          h.2.2.1,
          ⟨fun μ hμ => (h.2.2.2.1 μ hμ).neg, fun i hi => (h.2.2.2.2 i hi).neg.congr fun p _ =>
            iteratedDerivWithin_neg (f := (truncSM G 1).B (2 * j + 1) p.1)⟩⟩
      · obtain ⟨C, hC⟩ := hr.rem
        refine ⟨C, fun μ hμ N s hs => ⟨(hC μ hμ N s hs).1, ?_⟩⟩
        have h2 := (hC μ hμ N s hs).2
        have hstep_eq : (negFamily (truncSM G 1)).step N = (truncSM G 1).step N := rfl
        have heq : (negFamily (truncSM G 1)).Bh μ ((negFamily (truncSM G 1)).step N) s -
            ∑ i ∈ range 4, (negFamily (truncSM G 1)).step N ^ i * (negFamily (truncSM G 1)).B i μ s =
            -((truncSM G 1).Bh μ ((truncSM G 1).step N) s -
              ∑ i ∈ range 4, (truncSM G 1).step N ^ i * (truncSM G 1).B i μ s) := by
          rw [hstep_eq]; simp only [negFamily, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]; ring
        rw [heq, abs_neg]; exact h2⟩
  obtain ⟨t_cl, ht_cl_pos, _, hcl_l⟩ := softPhase_bandHi_close (negFamily (truncSM G 1)) hK 1 hST_neg hρ_pos
  obtain ⟨t_hyp, ht_hyp_pos, hStd_hyp⟩ :=
    HypMorse.frozenStandard_of_reg (truncSM G 1) K 1 (regBudget 1) hK hHT (frozenReg_trunc G K 1 1 rfl hD)
  have hR_hyp : CoreReg (frozenFamily (truncSM G 1) 1) (paramSet K t_hyp) 2 :=
    coreReg_of_EK (hK.prod isCompact_Icc) (HypMorse.EK_frozen_of_reg t_hyp (frozenReg_trunc G K 1 1 rfl hD))
  have hconHi_hyp : ContinuousOn (frozenFamily (truncSM G 1) 1).bandHi (paramSet K t_hyp) :=
    continuousOn_iff_continuous_domRestrict.mpr hR_hyp.contBandHi
  have hconLo_hyp : ContinuousOn (frozenFamily (truncSM G 1) 1).bandLo (paramSet K t_hyp) := by
    have hNeg : ContinuousOn (fun p => -((negFamily (frozenFamily (truncSM G 1) 1)).bandHi p)) (paramSet K t_hyp) :=
      (continuousOn_iff_continuous_domRestrict.mpr (hR_hyp.neg).contBandHi).neg
    refine hNeg.congr fun p _ => ?_
    dsimp only; rw [negFamily_bandHi, neg_neg]
  set t1 : ℝ := min (t_hyp / 2) (min t_s (min t_cu t_cl))
  have ht1_pos : 0 < t1 := lt_min (half_pos ht_hyp_pos) (lt_min hts (lt_min ht_cu_pos ht_cl_pos))
  intro μ0 hμ0
  obtain ⟨K', hK'n, hK'K, hK'c, hμ0K', t0, ht0_pos, ht0_le, BM, hBcov⟩ :=
    exists_bulkHalf_m2_local (F := truncSM G 1) (K := K) (Kidx := 1) hK hHT hST le_rfl hμ0
      hw_eff_pos hw_eff_pos ht1_pos
  have ht0_lt_hyp : t0 < t_hyp := by
    have h1 : t0 ≤ t_hyp / 2 := ht0_le.trans (min_le_left _ _)
    linarith
  have ht0_s : t0 ≤ t_s := ht0_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht0_cu : t0 ≤ t_cu := ht0_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht0_cl : t0 ≤ t_cl := ht0_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hH_hyp_K' : HypOn (frozenFamily (truncSM G 1) 1) (paramSet K' t_hyp) := by
    obtain ⟨gstar, hHg⟩ := hStd_hyp.2.2
    exact ⟨gstar, fun p hp => hHg p ⟨hK'K hp.1, hp.2⟩⟩
  have hconLo_K' : ContinuousOn (frozenFamily (truncSM G 1) 1).bandLo (paramSet K' t_hyp) :=
    hconLo_hyp.mono (Set.prod_mono hK'K subset_rfl)
  have hconHi_K' : ContinuousOn (frozenFamily (truncSM G 1) 1).bandHi (paramSet K' t_hyp) :=
    hconHi_hyp.mono (Set.prod_mono hK'K subset_rfl)
  obtain ⟨S, hbh_u, hbh_l, hmu_u, hmu_l, hbd_u, hbd_l⟩ := hSoftK hK'c hK'K ht0_pos ht0_s
  -- `B.BandCover S.softUpL.δ0 S.softLoL.δ0` from `hBcov : B.BandCover w_eff w_eff` and `w_eff ≤ δup, δlo`
  have hw_le_δu : w_eff ≤ S.softUpL.δ0 := by rw [S.δup_eq]; linarith
  have hw_le_δl : w_eff ≤ S.softLoL.δ0 := by rw [S.δlo_eq]; linarith
  have hcov_full : BM.B.BandCover S.softUpL.δ0 S.softLoL.δ0 := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hBcov p hp
    exact ⟨h1, h2, by linarith, by linarith⟩
  let DC : ChartCores (truncSM G 1) K' 1 t0 1 2 :=
    ChartCores.ofBulkHalf BM.B S.softUpL S.softUpR S.softLoL S.softLoR
      S.fam_upL S.fam_loL S.mirror_up S.mirror_lo hcov_full
  let CI : ChartInputs (truncSM G 1) K' 1 t0 1 2 pcU pcV pcCs.1 pcCs.2 := ChartInputs.ofCore DC
  -- Build `BulkPhaseInputs` for each block `ν`
  let hPI : ∀ ν : Fin CI.nb, BulkPhaseInputs (frozenFamily (truncSM G 1) 1) (paramSet K' t0) K' t0
      (CI.lo ν) (CI.hi ν) 1 pcU pcV (CI.bulkL ν) (CI.bulkR ν) := fun ν =>
    have hband_blk : ∀ p ∈ paramSet K' t0,
        (frozenFamily (truncSM G 1) 1).bandLo p < CI.lo ν ∧
        CI.hi ν < (frozenFamily (truncSM G 1) 1).bandHi p := fun p hp => by
      have h1 := hBcov p hp
      have h2 := CI.blocks_in_J ν
      exact ⟨lt_of_lt_of_le h1.1 h2.1, lt_of_le_of_lt h2.2.2 h1.2.1⟩
    have hBulk_ν := hBulk hK'c hK'K ht0_pos (BM.hlt ν) BM.std.hyp hband_blk
    have hband_X : ∀ p ∈ paramSet K' t0, ∀ X ∈ Icc (CI.lo ν) (CI.hi ν),
        (frozenFamily (truncSM G 1) 1).bandLo p < X ∧ X < (frozenFamily (truncSM G 1) 1).bandHi p :=
      fun p hp X hX => ⟨lt_of_lt_of_le (hband_blk p hp).1 hX.1, lt_of_le_of_lt hX.2 (hband_blk p hp).2⟩
    have hcas := by
      obtain ⟨r, hr⟩ := BM.std.ek
      exact bulkPhase_casoratian_m1 (M := 1) (CL := CI.bulkL ν) (CR := CI.bulkR ν) le_rfl
        (fun μ hμ t ht => ⟨hμ, ht⟩) BM.std.compact BM.std.hyp BM.std.reg hr hband_X
        (CI.overlap_match ν) (BM.hchL ν) (BM.hchR ν)
        (Sigma := fun μ j X t => if j = 0 then actionS0 (frozenFamily (truncSM G 1) 1) (μ, t) X else 0)
        (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    {
      Sigma := fun μ j X t => if j = 0 then actionS0 (frozenFamily (truncSM G 1) 1) (μ, t) X else 0
      Sigma_reg := fun μ hμ j hj => by
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte]
          exact actionS0_frozen_contDiffOn_C3_of_compact hK'c hK'K hD ht0_pos ht0_lt_hyp
            hH_hyp_K' hconLo_K' hconHi_K' hband_blk hμ
        · simp only [hj0, ↓reduceIte]; exact contDiffOn_const
      Sigma_zero := fun _ _ _ _ _ _ => rfl
      Sigma_one := fun _ _ _ _ _ _ => rfl
      casoratian := hcas
      Sigma_bdd := by
        obtain ⟨C, hC⟩ := hBulk_ν
        refine ⟨max C 0, fun μ hμ j hj i hi p hp => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => actionS0 (frozenFamily (truncSM G 1) 1) (μ, q.2) q.1)
              (Icc (CI.lo ν) (CI.hi ν) ×ˢ Icc (-t0) t0) p‖ ≤ C := hC μ hμ i hi p hp
          simpa only [↓reduceIte] using h1.trans (le_max_left C 0)
        · have heq : (fun q : ℝ × ℝ => if j = 0 then actionS0 (frozenFamily (truncSM G 1) 1) (μ, q.2) q.1 else 0) =
              fun _ => 0 := by funext q; simp [hj0]
          rw [heq]
          rcases i with _ | i'
          · simp
          · rw [iteratedFDerivWithin_const_of_ne (Nat.add_one_ne_zero i') (0 : ℝ)]
            simp
    }
  -- Build `SIu` and `SIl` (`SoftPhaseInputs` at upper and lower band ends, with common `w_eff`)
  let hSIu : SoftPhaseInputs (frozenFamily (truncSM G 1) 1) (paramSet K' t0) K' t0 1 CI.softUpL :=
    have hδ_eq : CI.softUpL.δ0 = δup :=
      (SoftEdgeChart.ofCore_δ0 DC.softUpL DC.fam_upL DC.Nup (le_max_left _ _)).trans S.δup_eq
    {
      w := w_eff
      ρ := ρ
      w_pos := hw_eff_pos
      ρ_nonneg := hρ_pos.le
      window_in_chart := by rw [hδ_eq]; linarith [hwr_le, hwu]
      bandHi_close := fun μ hμ t ht =>
        hcl_u μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      bandHi_reg := hbh_u
      muS_reg := fun μ hμ r hr => by
        have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
        subst hr0
        exact (hmu_u μ hμ).mono (Set.prod_mono (Icc_subset_Icc (by linarith) hwr_le) subset_rfl)
      Sigma_bdd := by
        obtain ⟨Cbu, hCbu⟩ := hbd_u
        refine ⟨Cbu, fun μ hμ j hj i hi p hp => ?_⟩
        set Su' := Icc ((frozenFamily (truncSM G 1) 1).bandHi (μ, 0) - w_eff)
              ((frozenFamily (truncSM G 1) 1).bandHi (μ, 0) + w_eff) ×ˢ Icc (-t0) t0
        set Su := Icc ((frozenFamily (truncSM G 1) 1).bandHi (μ, 0) - w)
              ((frozenFamily (truncSM G 1) 1).bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0
        have hsub : Su' ⊆ Su := Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl
        have hU' := (uniqueDiffOn_Icc (by linarith : (frozenFamily (truncSM G 1) 1).bandHi (μ, 0) - w_eff <
            (frozenFamily (truncSM G 1) 1).bandHi (μ, 0) + w_eff)).prod (uniqueDiffOn_Icc (by linarith : -t0 < t0))
        have hU := (uniqueDiffOn_Icc (by linarith : (frozenFamily (truncSM G 1) 1).bandHi (μ, 0) - w <
            (frozenFamily (truncSM G 1) 1).bandHi (μ, 0) + w)).prod (uniqueDiffOn_Icc (by linarith : -t0 < t0))
        have hreg : ContDiffOn ℝ (i : WithTop ℕ∞) (fun q : ℝ × ℝ => softSigma CI.softUpL μ j q.1 q.2) Su := by
          by_cases hje : j % 2 = 0
          · have hj0 : j / 2 = 0 := by omega
            have hcomp : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (fun q : ℝ × ℝ => softSigma CI.softUpL μ j q.1 q.2) Su := by
              have hband : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞)
                  (fun q : ℝ × ℝ => (frozenFamily (truncSM G 1) 1).bandHi (μ, q.2)) Su :=
                (hbh_u μ hμ).comp contDiff_snd.contDiffOn (fun q hq => hq.2)
              have hφ := (hband.sub contDiff_fst.contDiffOn).prodMk contDiff_snd.contDiffOn
              have hmaps : MapsTo (fun q : ℝ × ℝ => ((frozenFamily (truncSM G 1) 1).bandHi (μ, q.2) - q.1, q.2))
                  Su (Icc (-(w + ρ)) (w + ρ) ×ˢ Icc (-t0) t0) := by
                intro q hq
                have hcl := abs_le.mp (hcl_u μ (hK'K hμ) q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
                exact ⟨⟨by linarith [hq.1.1, hq.1.2, hcl.1], by linarith [hq.1.1, hq.1.2, hcl.2]⟩, hq.2⟩
              exact ((contDiffOn_const (c := Real.pi)).mul ((hmu_u μ hμ).comp hφ hmaps)).congr fun q _ => by
                simp [softSigma, hje, hj0]; rfl
            exact hcomp.of_le (by exact_mod_cast hi)
          · have : (fun q : ℝ × ℝ => softSigma CI.softUpL μ j q.1 q.2) = fun _ => 0 := by
              funext q; simp [softSigma, hje]
            rw [this]; exact contDiffOn_const
        have hcongr : iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma CI.softUpL μ j q.1 q.2) Su' p =
            iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma CI.softUpL μ j q.1 q.2) Su p :=
          iteratedFDerivWithin_subset hsub hU' hU hreg hp
        rw [hcongr]
        exact hCbu μ hμ j hj i hi p (hsub hp)
    }
  let hSIl : SoftPhaseInputs (negFamily (frozenFamily (truncSM G 1) 1)) (paramSet K' t0) K' t0 1 CI.softLoL :=
    have hδ_eq : CI.softLoL.δ0 = δlo :=
      (SoftEdgeChart.ofCore_δ0 DC.softLoL DC.fam_loL DC.Nlo (le_max_left _ _)).trans S.δlo_eq
    have hneg_bandHi : ∀ p, (negFamily (frozenFamily (truncSM G 1) 1)).bandHi p =
        (frozenFamily (negFamily (truncSM G 1)) 1).bandHi p := fun p => by
      unfold SymbolFamily.bandHi negFamily frozenFamily Xsp fPlus
      congr 1; ext y; constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;>
        simp only [E0, Nat.zero_mod, Nat.zero_le, and_self, ↓reduceIte] <;> ring
    {
      w := w_eff
      ρ := ρ
      w_pos := hw_eff_pos
      ρ_nonneg := hρ_pos.le
      window_in_chart := by rw [hδ_eq]; linarith [hwr_le, hwl]
      bandHi_close := fun μ hμ t ht => by
        rw [hneg_bandHi, hneg_bandHi]
        exact hcl_l μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      bandHi_reg := hbh_l
      muS_reg := fun μ hμ r hr => by
        have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
        subst hr0
        exact (hmu_l μ hμ).mono (Set.prod_mono (Icc_subset_Icc (by linarith) hwr_le) subset_rfl)
      Sigma_bdd := by
        obtain ⟨Cbl, hCbl⟩ := hbd_l
        refine ⟨Cbl, fun μ hμ j hj i hi p hp => ?_⟩
        set Sl' := Icc ((negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) - w_eff)
              ((negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) + w_eff) ×ˢ Icc (-t0) t0
        set Sl := Icc ((negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) - w)
              ((negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0
        have hsub : Sl' ⊆ Sl := Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl
        have hU' := (uniqueDiffOn_Icc (by linarith : (negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) - w_eff <
            (negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) + w_eff)).prod (uniqueDiffOn_Icc (by linarith : -t0 < t0))
        have hU := (uniqueDiffOn_Icc (by linarith : (negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) - w <
            (negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, 0) + w)).prod (uniqueDiffOn_Icc (by linarith : -t0 < t0))
        have hreg : ContDiffOn ℝ (i : WithTop ℕ∞) (fun q : ℝ × ℝ => softSigma CI.softLoL μ j q.1 q.2) Sl := by
          by_cases hje : j % 2 = 0
          · have hj0 : j / 2 = 0 := by omega
            have hcomp : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (fun q : ℝ × ℝ => softSigma CI.softLoL μ j q.1 q.2) Sl := by
              have hband : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞)
                  (fun q : ℝ × ℝ => (negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, q.2)) Sl :=
                (hbh_l μ hμ).comp contDiff_snd.contDiffOn (fun q hq => hq.2)
              have hφ := (hband.sub contDiff_fst.contDiffOn).prodMk contDiff_snd.contDiffOn
              have hmaps : MapsTo (fun q : ℝ × ℝ => ((negFamily (frozenFamily (truncSM G 1) 1)).bandHi (μ, q.2) - q.1, q.2))
                  Sl (Icc (-(w + ρ)) (w + ρ) ×ˢ Icc (-t0) t0) := by
                intro q hq
                have hcl' := hcl_l μ (hK'K hμ) q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
                rw [← hneg_bandHi, ← hneg_bandHi] at hcl'
                have hcl := abs_le.mp hcl'
                exact ⟨⟨by linarith [hq.1.1, hq.1.2, hcl.1], by linarith [hq.1.1, hq.1.2, hcl.2]⟩, hq.2⟩
              exact ((contDiffOn_const (c := Real.pi)).mul ((hmu_l μ hμ).comp hφ hmaps)).congr fun q _ => by
                simp [softSigma, hje, hj0]; rfl
            exact hcomp.of_le (by exact_mod_cast hi)
          · have : (fun q : ℝ × ℝ => softSigma CI.softLoL μ j q.1 q.2) = fun _ => 0 := by
              funext q; simp [softSigma, hje]
            rw [this]; exact contDiffOn_const
        have hcongr : iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma CI.softLoL μ j q.1 q.2) Sl' p =
            iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma CI.softLoL μ j q.1 q.2) Sl p :=
          iteratedFDerivWithin_subset hsub hU' hU hreg hp
        rw [hcongr]
        exact hCbl μ hμ j hj i hi p (hsub hp)
    }
  -- Assemble `Layer4Inputs G K' 1`
  have hcov0 : ∀ μ ∈ K', (truncSM G 1).bandLo μ < CI.Jlo ∧ CI.Jlo ≤ CI.Jhi ∧ CI.Jhi < (truncSM G 1).bandHi μ ∧
      (truncSM G 1).bandHi μ < CI.Jhi + w_eff ∧ CI.Jlo - w_eff < (truncSM G 1).bandLo μ := by
    intro μ hμ
    have h0 := hBcov (μ, 0) ⟨hμ, ⟨by linarith, ht0_pos.le⟩⟩
    rw [frozen_bandHi_zero, frozen_bandLo_zero] at h0
    exact ⟨h0.1, BM.B.Jlo_lt.le, h0.2.1, h0.2.2.1, h0.2.2.2⟩
  obtain ⟨hw_eq, hlt_eq, hJhi_eq, hJlo_eq, hwb_eq, hKidx_eq⟩ :=
    layer4_cover_consts (truncSM G 1) K' 1 (w := w_eff) (wu := hSIu.w) (wl := hSIl.w) rfl rfl
      BM.hlt hcov0 (fun μ hμ => (min_le_right w bw).trans (hbw_le μ (hK'K hμ)))
  exact ⟨K', hK'n, hK'K, hK'c, hμ0K', ⟨{
    Kidx := 1
    t0 := t0
    U := pcU
    V := pcV
    cPC := pcCs.1
    CPC := pcCs.2
    CI := CI
    PI := hPI
    ht0 := ht0_pos
    SIu := hSIu
    SIl := hSIl
    hw := hw_eq
    hlt := hlt_eq
    hJhi := hJhi_eq
    hJlo := hJlo_eq
    hwb := hwb_eq
    hKidx := hKidx_eq
  }⟩⟩

/-- **Milestone M2 headline: `thm:A` (i) at `M = 1`** (`ThmAi G K 1`), from `[RegularSpace Par]`,
`BulkActionBddM1 G K`, and `SoftPhaseRegM1 G K`. -/
theorem thmAi_m2_one [RegularSpace Par] {G : SymbolFamily Par} {K : Set Par}
    (hBulk : BulkActionBddM1 G K) (hSoft : SoftPhaseRegM1 G K) :
    ThmAi G K 1 :=
  thmAi_of_local_layer4 fun hK hH hD μ hμ => by
    obtain ⟨K', hn, hsub, hc, -, hL⟩ := exists_local_layer4_m1 hK hH hD hBulk hSoft μ hμ
    exact ⟨K', hn, hsub, hc, hL⟩

/-- **Milestone M2 headline: `thm:A` (i) at `M = 0`** (under `DM G K 1`), from `[RegularSpace Par]`,
`BulkActionBddM1 G K`, and `SoftPhaseRegM1 G K`. -/
theorem thmAi_m2_zero_of_dm1 [RegularSpace Par] {G : SymbolFamily Par} {K : Set Par}
    (hK : IsCompact K) (hH : HypOn G K) (hD1 : DM G K 1)
    (hBulk : BulkActionBddM1 G K) (hSoft : SoftPhaseRegM1 G K) :
    ∃ (δ Cn C hM : ℝ) (S : ℕ → Par → ℝ → ℝ), 0 < δ ∧ SmoothExt G K 0 S δ Cn ∧
      ActionFormula G K S ∧ EigenRule G K 0 S hM C :=
  thmAi_zero_concl_of_one (thmAi_m2_one hBulk hSoft) hK hH hD1

/-- **Milestone M2 headline: `cor:eigen` (a)** (`CorEigenS1 G K`), from `[RegularSpace Par]`,
`BulkActionBddM1 G K`, and `SoftPhaseRegM1 G K`. -/
theorem corEigenS1_m2 [RegularSpace Par] {G : SymbolFamily Par} {K : Set Par}
    (hBulk : BulkActionBddM1 G K) (hSoft : SoftPhaseRegM1 G K) :
    CorEigenS1 G K :=
  corEigenS1_of_local_layer4 fun hK hH hD μ hμ => by
    obtain ⟨K', -, hsub, hc, hμK', hL⟩ := exists_local_layer4_m1 hK hH hD hBulk hSoft μ hμ
    exact ⟨K', hμK', hsub, hc, hL⟩

/-- **Milestone M2 headline: full `cor:eigen` (a)–(d)** (`CorEigen G K M`, all `M : ℕ`), where
items (b), (c), (d) are unconditional (`Assembly/M2BandSlope.lean`) and item (a) is
`corEigenS1_m2`. -/
theorem corEigen_m2 [RegularSpace Par] {G : SymbolFamily Par} {K : Set Par} (M : ℕ)
    (hBulk : BulkActionBddM1 G K) (hSoft : SoftPhaseRegM1 G K) :
    CorEigen G K M :=
  corEigen_of_local_layer4 M fun hK hH hD μ hμ => by
    obtain ⟨K', -, hsub, hc, hμK', hL⟩ := exists_local_layer4_m1 hK hH hD hBulk hSoft μ hμ
    exact ⟨K', hμK', hsub, hc, hL⟩

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmAi_m2_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.thmAi_m2_one

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmAi_m2_zero_of_dm1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.thmAi_m2_zero_of_dm1

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigenS1_m2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.corEigenS1_m2

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigen_m2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.corEigen_m2

end FormalResearch.JacobiEigenvectors.TheoremA

end

