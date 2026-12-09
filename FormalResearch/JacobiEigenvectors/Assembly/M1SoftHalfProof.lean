module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M1ThmB
public import FormalResearch.JacobiEigenvectors.Assembly.M1Entropy
public import FormalResearch.JacobiEigenvectors.TheoremB.CapJets
public import FormalResearch.JacobiEigenvectors.Assembly.BulkHalfStd
public import FormalResearch.JacobiEigenvectors.Assembly.ChartRestrict
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeMirrorCore
public import FormalResearch.JacobiEigenvectors.TheoremB.NegColumns
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftRowRegOfCore

/-!
# Paper J, Milestone M1: unconditional `SoftHalfAt F K 1`, `thm:B`, `cor:fermions`, `thm:A (ii)`, and `rem:thb-entropy` at `m = 1`

Source: `thm:cha-II` (soft-edge charts), `thm:B`, `cor:fermions`, `thm:A (ii)`, `rem:thb-entropy` (`thmB.tex`, `main_results.tex`).

Assembles the soft half `SoftHalfAt F K 1` (`Assembly/M1SoftHalf.lean`) unconditionally from `IsCompact K`,
`HypOn F K`, and `DM F K 3`, discharging the `SoftRowReg` fields via `softRowReg_of_core`
(`TheoremB/ThbSoftRowRegOfCore.lean`), and deduces the unconditional `m = 1` headlines
`thmB_m1`, `corFermions_m1`, `thmAii_m1`, and `thbEntropy_m1`.

## Structure

1. `exists_uc_η_of_hyp`: selects the unique upper fold `uc` from `(H3)` and a uniform margin `η > 0`
   on compact `P` with `0 < uc p - 2 η` and `uc p + 2 η < Fz.L`.
2. `exists_soft_edge_pair_full`: on a compact parameter set `P` with `HypOn Fz P` and `EK Fz P 1 r`,
   constructs a mirror pair `(CL, CR)` via `exists_softEdgeCore_mirror_pair`, discharges `SoftRowReg`
   on both sides via `softRowReg_of_core`, and pre-raises `N0` past the pair chart threshold `Nch`, so
   that restriction to any compact `P' ⊆ P` via `mono_set` preserves `δ0`, `Mirror`, `FamilyInputs`,
   `SoftRowReg` of both pair charts, and `SoftMirrorCorr`.
3. `softHalfAt_one`: proves `SoftHalfAt F K 1` unconditionally in the `δ0`-first quantifier order by
   applying `exists_soft_edge_pair_full` once on `paramSet K t_s` (from `bulkStd_frozen`) for
   `frozenFamily F 1` and `negFamily (frozenFamily F 1)`, and restricting to `paramSet K' t0 ⊆ paramSet K t_s`.
4. `thmB_m1`, `corFermions_m1`, `thmAii_m1`, `thbEntropy_m1`: unconditional
   corollaries of `thmB_m1_of_softHalfAt`, `corFermions_m1_of_softHalfAt`, `thmAii_m1_of_softHalfAt` (`Assembly/M1ThmB.lean`) and `thbEntropy_m1_of_softHalfAt`
   (`Assembly/M1Entropy.lean`), with hypotheses only `IsCompact K`, `HypOn F K`, `DM F K 3`, and `[RegularSpace Par]`.
-/

@[expose] public section

noncomputable section

universe u

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB
open scoped Matrix.Norms.L2Operator MatrixOrder Matrix

/-! ### Section 1: Fold selection `uc` and uniform interior margin `η` -/

/-- Selects the unique upper fold `uc` from `(H3)` and a uniform margin `η > 0` with
`0 < uc p - 2 η` and `uc p + 2 η < Fz.L` on a compact parameter set `P`. -/
private lemma exists_uc_η_of_hyp {Par : Type*} [TopologicalSpace Par] {Fz : SymbolFamily Par}
    {P : Set Par} (hP : IsCompact P) (hH : HypOn Fz P) (hR2 : PrincipalReg Fz P 2) :
    ∃ (uc : Par → ℝ) (η : ℝ), 0 < η ∧
      (∀ p ∈ P, 0 < uc p ∧ uc p < Fz.L ∧ fPlus Fz.L (Fz.G 0 p) (Fz.B 0 p) (uc p) = Fz.bandHi p) ∧
      (∀ p ∈ P, 0 < uc p - 2 * η ∧ uc p + 2 * η < Fz.L) := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact ⟨fun _ => Fz.L / 2, Fz.L / 8, by have := Fz.L_pos; positivity,
      fun _ h => h.elim, fun _ h => h.elim⟩
  obtain ⟨gstar, hHg⟩ := hH
  have hex : ∀ p : Par, ∃ u : ℝ, p ∈ P →
      0 < u ∧ u < Fz.L ∧ fPlus Fz.L (Fz.G 0 p) (Fz.B 0 p) u = Fz.bandHi p := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨u, hu0, huL, hiff, -⟩ := (hHg p hp).H3p
      exact ⟨u, fun _ => ⟨hu0, huL, (hiff u ⟨hu0.le, huL.le⟩).mpr rfl⟩⟩
    · exact ⟨Fz.L / 2, fun h => (hp h).elim⟩
  choose uc huc using hex
  have huc_spec : ∀ p ∈ P, 0 < uc p ∧ uc p < Fz.L ∧
      fPlus Fz.L (Fz.G 0 p) (Fz.B 0 p) (uc p) = Fz.bandHi p := fun p hp => huc p hp
  have huc_cont : ContinuousOn uc P := continuousOn_uc_of_hyp Fz ⟨gstar, hHg⟩ hR2 uc huc_spec
  have hmargin_cont : ContinuousOn (fun p => min (uc p) (Fz.L - uc p)) P :=
    huc_cont.inf (continuousOn_const.sub huc_cont)
  obtain ⟨p0, hp0, hmin⟩ := hP.exists_isMinOn hPne hmargin_cont
  set m0 : ℝ := min (uc p0) (Fz.L - uc p0)
  have hm0 : 0 < m0 := lt_min (huc_spec p0 hp0).1 (by linarith [(huc_spec p0 hp0).2.1])
  refine ⟨uc, m0 / 4, by positivity, huc_spec, fun p hp => ?_⟩
  have hle : m0 ≤ min (uc p) (Fz.L - uc p) := hmin hp
  have h1 : m0 ≤ uc p := hle.trans (min_le_left _ _)
  have h2 : m0 ≤ Fz.L - uc p := hle.trans (min_le_right _ _)
  constructor <;> linarith

/-! ### Section 2: Restricting a pre-raised mirror pair with `SoftRowReg` and `SoftMirrorCorr` -/

/-- Transfers `SoftRowReg` from a chart on `P` to any chart on `P' ⊆ P` with the same `chain` and `δ0`
and a threshold `N0` at least as large. -/
private lemma softRowReg_of_same_chain {Par : Type*} [TopologicalSpace Par]
    {Fz : SymbolFamily (Par × ℝ)} {P P' : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
    {C1 : SoftEdgeChart Fz P m q U V (fun _ => 1)}
    {C2 : SoftEdgeChart Fz P' m q U V (fun _ => 1)}
    (hRR : SoftRowReg C1) (hsub : P' ⊆ P)
    (hch : C2.chain = C1.chain) (hδ : C2.δ0 = C1.δ0) (hN : C1.N0 ≤ C2.N0) :
    SoftRowReg C2 := by
  obtain ⟨CPi, CD0, CD1, hCPi, hCD0, hCD1, h⟩ := hRR
  refine ⟨CPi, CD0, CD1, hCPi, hCD0, hCD1, fun p hp X hX N hN2 => ?_⟩
  rw [hch]
  exact h p (hsub hp) X (hδ ▸ hX) N (hN.trans hN2)

/-- Builds a mirror pair `(CL, CR)` on a compact `P ⊆ Par × ℝ` unconditionally from `HypOn` and `EK`,
pre-raised so that restricting to any compact `P' ⊆ P` yields `Mirror`, `FamilyInputs`,
`SoftRowReg` on both pair charts, and `SoftMirrorCorr`. -/
private lemma exists_soft_edge_pair_full {Par : Type u} [TopologicalSpace Par]
    (Fz : SymbolFamily (Par × ℝ)) {P : Set (Par × ℝ)} {r : ℕ}
    (hP : IsCompact P) (hH : HypOn Fz P) (hEK : EK Fz P 1 r) :
    ∃ (δ0 : ℝ), 0 < δ0 ∧
      ∀ {P' : Set (Par × ℝ)}, IsCompact P' → P' ⊆ P →
        ∃ (CL : SoftEdgeCore Fz P' 1 2 pcU pcV (fun _ => 1))
          (CR : SoftEdgeCore (mirrorFamily Fz) P' 1 2 pcU pcV (fun _ => 1))
          (hM : CL.Mirror CR) (hL : CL.FamilyInputs),
          CL.δ0 = δ0 ∧
          SoftRowReg (CL.pairChartL CR hM hL) ∧
          SoftRowReg (CL.pairChartR CR hM hL) ∧
          SoftMirrorCorr (CL.pairChartL CR hM hL) (CL.pairChartR CR hM hL) := by
  have hr : 18 ≤ r := by have := hEK.budget; unfold regBudget at this; omega
  have hR2 : PrincipalReg Fz P 2 := principalReg_mono (hEK.reg 0 (by omega)) (by omega)
  obtain ⟨uc, η, hη, huc_spec, hucη⟩ := exists_uc_η_of_hyp hP hH hR2
  obtain ⟨D, mu2, δ2, Cmu2, CL0, CR0, hδ2, hδ2_le0, hδ2_μ, hmu2_bd, hCL0_δ, hCR0_δ,
      hM0, hL0, _hCL0_η, _hCL0_uc, _hCL0_ζ, _hCR0_η, _hCR0_uc, _hCR0_ζ, hCL0_ch, hCR0_ch⟩ :=
    exists_softEdgeCore_mirror_pair Fz hP hH hEK hη uc huc_spec hucη
  have hucR_spec : ∀ p ∈ P, 0 < Fz.L - uc p ∧ Fz.L - uc p < (mirrorFamily Fz).L ∧
      fPlus (mirrorFamily Fz).L ((mirrorFamily Fz).G 0 p) ((mirrorFamily Fz).B 0 p) (Fz.L - uc p) =
        (mirrorFamily Fz).bandHi p := fun p hp => by
    refine ⟨by linarith [(huc_spec p hp).2.1], by change Fz.L - uc p < Fz.L; linarith [(huc_spec p hp).1], ?_⟩
    rw [bandHi_mirror]
    change fPlus Fz.L (fun s => Fz.G 0 p (Fz.L - s)) (fun s => Fz.B 0 p (Fz.L - s)) (Fz.L - uc p) = Fz.bandHi p
    rw [fPlus_mirror_eq, sub_sub_cancel]
    exact (huc_spec p hp).2.2
  obtain ⟨N2L, hN2L⟩ :=
    softRowReg_of_core hP hH hEK hη uc huc_spec D hδ2 hδ2_le0 hδ2_μ hmu2_bd
  obtain ⟨N2R, hN2R⟩ :=
    softRowReg_of_core hP (hypOn_mirror hH) (ek_mirror hEK) hη (fun p => Fz.L - uc p) hucR_spec
      (D.mirror hη) hδ2 hδ2_le0 hδ2_μ hmu2_bd
  set N2 : ℕ := max N2L N2R
  let CL1 := CL0.raiseN0 N2
  let CR1 := CR0.raiseN0 N2
  have hM1 : CL1.Mirror CR1 := hM0.raiseN0 N2
  have hL1 : CL1.FamilyInputs := hL0.raiseN0 N2
  have hR1 : CR1.FamilyInputs := SoftEdgeCore.familyInputs_of_mirror hM1 hL1
  set Nch : ℕ := max (CL1.chartN0 hL1) (CR1.chartN0 hR1)
  have hRRL1 : SoftRowReg (CL1.pairChartL CR1 hM1 hL1) :=
    hN2L CL1 hCL0_δ (softWeberYExt Fz uc η 1) (softG0W Fz uc η 1) hCL0_ch
      ((le_max_left N2L N2R).trans (le_max_right CL0.N0 N2)) hL1 Nch (le_max_left _ _)
  have hRRR1 : SoftRowReg (CL1.pairChartR CR1 hM1 hL1) :=
    hN2R CR1 hCR0_δ
      (softWeberYExt (mirrorFamily Fz) (fun q => Fz.L - uc q) η 1)
      (softG0W (mirrorFamily Fz) (fun q => Fz.L - uc q) η 1)
      hCR0_ch ((le_max_right N2L N2R).trans (le_max_right CR0.N0 N2)) hR1 Nch (le_max_right _ _)
  let CL := CL1.raiseN0 Nch
  let CR := CR1.raiseN0 Nch
  have hM : CL.Mirror CR := hM1.raiseN0 Nch
  have hL : CL.FamilyInputs := hL1.raiseN0 Nch
  refine ⟨CL.δ0, CL.consts_pos.1, fun {P'} hP' hsub => ?_⟩
  let CL' := CL.mono_set hsub
  let CR' := CR.mono_set hsub
  have hM' : CL'.Mirror CR' := hM.mono_set hsub
  have hL' : CL'.FamilyInputs := hL.mono_set hP' hsub
  have hR' : CR'.FamilyInputs := SoftEdgeCore.familyInputs_of_mirror hM' hL'
  have hcoreL1 : (CL1.pairChartL CR1 hM1 hL1).toSoftEdgeCore = CL1.raiseN0 Nch :=
    SoftEdgeChart.ofCore_core CL1 hL1 Nch (le_max_left _ _)
  have hcoreR1 : (CL1.pairChartR CR1 hM1 hL1).toSoftEdgeCore = CR1.raiseN0 Nch :=
    SoftEdgeChart.ofCore_core CR1 hR1 Nch (le_max_right _ _)
  have hcoreL' : (CL'.pairChartL CR' hM' hL').toSoftEdgeCore =
      CL'.raiseN0 (max (CL'.chartN0 hL') (CR'.chartN0 hR')) :=
    SoftEdgeChart.ofCore_core CL' hL' _ (le_max_left _ _)
  have hcoreR' : (CL'.pairChartR CR' hM' hL').toSoftEdgeCore =
      CR'.raiseN0 (max (CL'.chartN0 hL') (CR'.chartN0 hR')) :=
    SoftEdgeChart.ofCore_core CR' hR' _ (le_max_right _ _)
  have hchL1 : (CL1.pairChartL CR1 hM1 hL1).chain = CL0.chain := (congrArg SoftEdgeCore.chain hcoreL1).trans rfl
  have hchR1 : (CL1.pairChartR CR1 hM1 hL1).chain = CR0.chain := (congrArg SoftEdgeCore.chain hcoreR1).trans rfl
  have hchL' : (CL'.pairChartL CR' hM' hL').chain = CL0.chain := (congrArg SoftEdgeCore.chain hcoreL').trans rfl
  have hchR' : (CL'.pairChartR CR' hM' hL').chain = CR0.chain := (congrArg SoftEdgeCore.chain hcoreR').trans rfl
  have hδL1 : (CL1.pairChartL CR1 hM1 hL1).δ0 = CL0.δ0 := (congrArg SoftEdgeCore.δ0 hcoreL1).trans rfl
  have hδR1 : (CL1.pairChartR CR1 hM1 hL1).δ0 = CR0.δ0 := (congrArg SoftEdgeCore.δ0 hcoreR1).trans rfl
  have hδL' : (CL'.pairChartL CR' hM' hL').δ0 = CL0.δ0 := (congrArg SoftEdgeCore.δ0 hcoreL').trans rfl
  have hδR' : (CL'.pairChartR CR' hM' hL').δ0 = CR0.δ0 := (congrArg SoftEdgeCore.δ0 hcoreR').trans rfl
  have hNL1 : (CL1.pairChartL CR1 hM1 hL1).N0 = max CL1.N0 Nch := congrArg SoftEdgeCore.N0 hcoreL1
  have hNR1 : (CL1.pairChartR CR1 hM1 hL1).N0 = max CR1.N0 Nch := congrArg SoftEdgeCore.N0 hcoreR1
  have hNL' : max CL1.N0 Nch ≤ (CL'.pairChartL CR' hM' hL').N0 :=
    (le_max_left (max CL1.N0 Nch) _).trans (congrArg SoftEdgeCore.N0 hcoreL').symm.le
  have hNR' : max CR1.N0 Nch ≤ (CL'.pairChartR CR' hM' hL').N0 :=
    (le_max_left (max CR1.N0 Nch) _).trans (congrArg SoftEdgeCore.N0 hcoreR').symm.le
  have hRRL' : SoftRowReg (CL'.pairChartL CR' hM' hL') :=
    softRowReg_of_same_chain hRRL1 hsub (hchL'.trans hchL1.symm) (hδL'.trans hδL1.symm) (hNL1.symm ▸ hNL')
  have hRRR' : SoftRowReg (CL'.pairChartR CR' hM' hL') :=
    softRowReg_of_same_chain hRRR1 hsub (hchR'.trans hchR1.symm) (hδR'.trans hδR1.symm) (hNR1.symm ▸ hNR')
  have hcorr' : SoftMirrorCorr (CL'.pairChartL CR' hM' hL') (CL'.pairChartR CR' hM' hL') := by
    intro p _ X _ N _ n _
    rw [hchL', hchR', hCL0_ch, hCR0_ch]
    simp only [softChain, OfNat.ofNat_ne_one, ↓reduceIte, neg_zero, and_true]
    rw [bandHi_mirror]
    have hu : uNode (Fz.step N) ((N : ℤ) - n) = Fz.L - uNode (Fz.step N) n := by
      unfold uNode SymbolFamily.step FormalResearch.JB.stepSize
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hN1]; ring
    rw [hu]
    have e : Fz.L - uNode (Fz.step N) n - (Fz.L - uc p) = -(uNode (Fz.step N) n - uc p) := by ring
    rw [e]
    dsimp only [SoftPCCoordC6Data.mirror]
    simpa only [neg_neg] using
      pcG0_mirror Fz uc p (D.zeta p (Fz.bandHi p - X)) (D.mu0 p (Fz.bandHi p - X)) (-(uNode (Fz.step N) n - uc p))
  exact ⟨CL', CR', hM', hL', rfl, hRRL', hRRR', hcorr'⟩

/-! ### Section 3: Unconditional `SoftHalfAt F K 1` and the `m = 1` headlines -/

/-- **Unconditional proof of `SoftHalfAt F K 1`** from `IsCompact K`, `HypOn F K`, and `StdDM F K 1`. -/
theorem softHalfAt_one {Par : Type u} [TopologicalSpace Par]
    {F : SymbolFamily Par} {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K 1) :
    SoftHalfAt F K 1 := by
  obtain ⟨t_s, hts, hStd_all⟩ := bulkStd_frozen (Kidx := 1) hK hH hD
  have hStd := hStd_all t_s hts le_rfl
  obtain ⟨r, hEK_up⟩ := hStd.ek
  obtain ⟨δup, hδup, hup⟩ :=
    exists_soft_edge_pair_full (frozenFamily F 1) hStd.compact hStd.hyp hEK_up
  obtain ⟨δlo, hδlo, hlo⟩ :=
    exists_soft_edge_pair_full (negFamily (frozenFamily F 1)) hStd.compact
      (hypOn_neg hStd.hyp) (ek_neg hEK_up)
  intro μ0 _hμ0
  refine ⟨δup, δlo, t_s, hδup, hδlo, hts, K, self_mem_nhdsWithin, fun K' hK'c hK'K _ t0 _ht0 ht0s => ?_⟩
  have hsub : paramSet K' t0 ⊆ paramSet K t_s :=
    (paramSet_mono_set hK'K t0).trans (paramSet_mono K ht0s)
  have hP'c : IsCompact (paramSet K' t0) := hK'c.prod isCompact_Icc
  obtain ⟨CLup, CRup, hMup, hLup, hδup_eq, hRRLup, hRRRup, hcorrup⟩ := hup hP'c hsub
  obtain ⟨CLlo, CRlo, hMlo, hLlo, hδlo_eq, hRRLlo, hRRRlo, hcorrlo⟩ := hlo hP'c hsub
  exact ⟨{
    softUpL := CLup
    softUpR := CRup
    softLoL := CLlo
    softLoR := CRlo
    fam_upL := hLup
    fam_loL := hLlo
    mirror_up := hMup
    mirror_lo := hMlo
    δup_eq := hδup_eq
    δlo_eq := hδlo_eq
    rowReg_upL := hRRLup
    rowReg_upR := hRRRup
    rowReg_loL := hRRLlo
    rowReg_loR := hRRRlo
    corr_up := hcorrup
    corr_lo := hcorrlo
  }⟩

/-- **Unconditional `thm:B` at `m = 1` on all of a compact `K`**: hypotheses are only
`IsCompact K`, `HypOn F K`, `DM F K 2`, and `[RegularSpace Par]` (matching Paper J's `(D_{m+1}) = (D_2)` at `m = 1`
via `(E_1^-)` on `capJets F 2`, whose `jacobiMat`, `step`, and `L` are definitionally equal to `F`'s:
`capJets_jacobiMat`, `capJets_step`, `capJets_L`).  The comparison matrix (and, for `thmAii_m1`, the comparison vectors) are those of an existentially chosen admissible chart bundle `CI i` on each cover piece (its corrector row constrained by the chart fields: defect, `cas_lb`, `corr_lead`; the charts built here use the row `(g_0, 0)` of the paper), with splices at the block-overlap midpoints (`midSplice`). -/
theorem thmB_m1 {Par : Type u} [TopologicalSpace Par] [RegularSpace Par]
    {F : SymbolFamily Par} {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K 2) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs (capJets F 2) (Kα i) 1 (t0α i) 1 2 pcU pcV pcCs.1 pcCs.2),
      K ⊆ ⋃ i, Kα i ∧ (∀ i, Kα i ⊆ K) ∧ (∀ i, IsCompact (Kα i)) ∧ (∀ i, 0 < t0α i) ∧
      ThmBOnCover (capJets F 2) K 1 2 1 pcU pcV pcCs.1 pcCs.2 Kα t0α CI (fun i => midSplice (CI i)) :=
  let hH' : HypOn (capJets F 2) K := (hypOn_capJets_iff F 2 K).mpr hH
  let hS : StdDM (capJets F 2) K 1 := stdDM_of_dm_cap (Kidx := 1) le_rfl hK hD
  thmB_m1_of_softHalfAt hK hH' hS (softHalfAt_one hK hH' hS)

/-- **Unconditional `cor:fermions` at `m = 1` on all of a compact `K`**: hypotheses are only
`IsCompact K`, `HypOn F K`, `DM F K 2`, and `[RegularSpace Par]` (`(capJets F 2).jacobiMat = F.jacobiMat`,
`(capJets F 2).step = F.step` definitionally). -/
theorem corFermions_m1 {Par : Type u} [TopologicalSpace Par] [RegularSpace Par]
    {F : SymbolFamily Par} {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K 2) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs (capJets F 2) (Kα i) 1 (t0α i) 1 2 pcU pcV pcCs.1 pcCs.2),
      K ⊆ ⋃ i, Kα i ∧ (∀ i, Kα i ⊆ K) ∧ (∀ i, IsCompact (Kα i)) ∧ (∀ i, 0 < t0α i) ∧
      CorFermionsOnCover (capJets F 2) K 1 2 1 pcU pcV pcCs.1 pcCs.2 Kα t0α CI (fun i => midSplice (CI i)) :=
  let hH' : HypOn (capJets F 2) K := (hypOn_capJets_iff F 2 K).mpr hH
  let hS : StdDM (capJets F 2) K 1 := stdDM_of_dm_cap (Kidx := 1) le_rfl hK hD
  corFermions_m1_of_softHalfAt hK hH' hS (softHalfAt_one hK hH' hS)

/-- **Unconditional `thm:A (ii)` at `m = 1` on all of a compact `K`**: hypotheses are only
`IsCompact K`, `HypOn F K`, `DM F K 2`, and `[RegularSpace Par]` (`(capJets F 2).jacobiMat = F.jacobiMat`,
`(capJets F 2).step = F.step`, `(capJets F 2).G 0 = F.G 0`, `(capJets F 2).B 0 = F.B 0`).  The comparison matrix (and, for `thmAii_m1`, the comparison vectors) are those of an existentially chosen admissible chart bundle `CI i` on each cover piece (its corrector row constrained by the chart fields: defect, `cas_lb`, `corr_lead`; the charts built here use the row `(g_0, 0)` of the paper), with splices at the block-overlap midpoints (`midSplice`). -/
theorem thmAii_m1 {Par : Type u} [TopologicalSpace Par] [RegularSpace Par]
    {F : SymbolFamily Par} {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K 2) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs (capJets F 2) (Kα i) 1 (t0α i) 1 (2 * 1) pcU pcV pcCs.1 pcCs.2),
      ThmAiiCover (capJets F 2) K 1 1 pcU pcV pcCs.1 pcCs.2 Kα t0α CI :=
  let hH' : HypOn (capJets F 2) K := (hypOn_capJets_iff F 2 K).mpr hH
  let hS : StdDM (capJets F 2) K 1 := stdDM_of_dm_cap (Kidx := 1) le_rfl hK hD
  thmAii_m1_of_softHalfAt hK hH' hS (softHalfAt_one hK hH' hS)

/-- **Unconditional `rem:thb-entropy` at `m = 1` on all of a compact `K`**: hypotheses are only
`IsCompact K`, `HypOn F K`, `DM F K 2`, and `[RegularSpace Par]`. -/
theorem thbEntropy_m1 {Par : Type u} [TopologicalSpace Par] [RegularSpace Par]
    {F : SymbolFamily Par} {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K 2) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs (capJets F 2) (Kα i) 1 (t0α i) 1 2 pcU pcV pcCs.1 pcCs.2),
      K ⊆ ⋃ i, Kα i ∧ (∀ i, Kα i ⊆ K) ∧ (∀ i, IsCompact (Kα i)) ∧ (∀ i, 0 < t0α i) ∧
      ∃ C hm : ℝ, 0 < hm ∧ C * hm < 1 ∧ ∀ μ ∈ K, ∃ i, μ ∈ Kα i ∧ ∀ N : ℕ, F.step N ≤ hm →
        ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
          IsEigenSystem (F.jacobiMat μ N) Xs Um →
          (thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs))ᵀ *
              thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs) = 1 ∧
          ‖thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs) - Um‖ ≤ 2 * C * F.step N ∧
          ∀ (p : ℕ) (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), Pᵀ = P → P * P = P → P.rank ≤ p →
            ∀ Fh Gh : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, Fhᵀ = Fh → Ghᵀ = Gh → Fh * Fh + Gh * Gh = 1 →
              |((P * Um * (Fh * Fh) * Umᵀ * P).charpoly.roots.map Real.binEntropy).sum -
                  ((P * thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs) * (Fh * Fh) *
                    (thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs))ᵀ * P).charpoly.roots.map
                      Real.binEntropy).sum| ≤
                4 * π * C * √(p : ℝ) * √(F.L * F.step N) :=
  let hH' : HypOn (capJets F 2) K := (hypOn_capJets_iff F 2 K).mpr hH
  let hS : StdDM (capJets F 2) K 1 := stdDM_of_dm_cap (Kidx := 1) le_rfl hK hD
  thbEntropy_m1_of_softHalfAt hK hH' hS (softHalfAt_one hK hH' hS)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softHalfAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softHalfAt_one

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thmB_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thmB_m1

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.corFermions_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corFermions_m1

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thmAii_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thmAii_m1

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thbEntropy_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thbEntropy_m1

end FormalResearch.JacobiEigenvectors.Charts
