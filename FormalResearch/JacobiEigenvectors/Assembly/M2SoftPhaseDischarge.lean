module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2SoftMu0Reg
public import FormalResearch.JacobiEigenvectors.Charts.BandHiRegFrozen
public import FormalResearch.JacobiEigenvectors.Charts.SoftPhaseInputs
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeMirrorCore
public import FormalResearch.JacobiEigenvectors.Assembly.M1SoftHalf
public import FormalResearch.JacobiEigenvectors.Assembly.BulkHalfStd
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftRowRegOfCore
public import FormalResearch.JacobiEigenvectors.TheoremB.NegColumns

/-!
# Paper J, Milestone M2: Unconditional discharge of `SoftPhaseRegM1 G K` from `DM G K 1`

Discharges every field of `SoftPhaseRegM1 G K` (`bandHi_reg`, `muS_reg` at `r = 0`, and soft
`Sigma_bdd` at both band ends) unconditionally from `IsCompact K`, `HypOn G K`, `DM G K 1`:
1. `exists_soft_edge_pair_with_mu0`: builds a pre-raised mirror pair `(CL, CR)` via
   `exists_softPCCoordC6_with_mu0` and `exists_softEdgeCore_mirror_pair_of_coordC6`, exporting the
   canonical `wtObs 3 R 8` formula for `(CL.pairChartL CR hM hL).muS 0`.
2. `softPhaseRegM1_of_dm1`: combines `bandHi_contDiffOn_of_stdDM` (`Charts/BandHiRegFrozen.lean`),
   `exists_mu0_jointCF_of_frozen` (`Assembly/M2SoftMu0Reg.lean`) on both `(G_0, G_1, B_0, B_1)` and
   `(G_0, G_1, -B_0, -B_1)`, and `exists_soft_edge_pair_with_mu0` on `paramSet K t_b` to prove
   `SoftPhaseRegM1 G K` unconditionally.
-/

@[expose] public section

noncomputable section

universe u

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology Real FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type u} [TopologicalSpace Par]

/-- **Soft-edge `C^3` regularity bundle at `M = 1`**: supplies the soft half of `truncFamily G 1`
together with `bandHi_reg`, `muS_reg` (`r = 0`), and `Sigma_bdd` on both band ends.
Discharged unconditionally from `IsCompact K`, `HypOn G K`, `DM G K 1` by `softPhaseRegM1_of_dm1`. -/
def SoftPhaseRegM1 (G : SymbolFamily Par) (K : Set Par) : Prop :=
  ∃ (δup δlo w ρ t_s : ℝ), 0 < δup ∧ 0 < δlo ∧ 0 < w ∧ 0 < ρ ∧ w + ρ ≤ δup ∧ w + ρ ≤ δlo ∧ 0 < t_s ∧
    ∀ {K' : Set Par} {t0 : ℝ}, IsCompact K' → K' ⊆ K → 0 < t0 → t0 ≤ t_s →
      ∃ (S : SoftHalf (truncFamily G 1) K' 1 t0 δup δlo),
        let Fz := frozenFamily (truncSM G 1) 1
        let Cu := S.softUpL.pairChartL S.softUpR S.mirror_up S.fam_upL
        let Cl := S.softLoL.pairChartL S.softLoR S.mirror_lo S.fam_loL
        (∀ μ ∈ K', ContDiffOn ℝ 3 (fun t => Fz.bandHi (μ, t)) (Icc (-t0) t0)) ∧
        (∀ μ ∈ K', ContDiffOn ℝ 3 (fun t => (negFamily Fz).bandHi (μ, t)) (Icc (-t0) t0)) ∧
        (∀ μ ∈ K', JetRegJ (fun α t => Cu.muS 0 (μ, t) α) (Icc (-(w + ρ)) (w + ρ)) t0 3) ∧
        (∀ μ ∈ K', JetRegJ (fun α t => Cl.muS 0 (μ, t) α) (Icc (-(w + ρ)) (w + ρ)) t0 3) ∧
        (∃ Cbu : ℝ, ∀ μ ∈ K', ∀ j ≤ 1, ∀ i ≤ 3,
          ∀ p ∈ Icc (Fz.bandHi (μ, 0) - w) (Fz.bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0,
            ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma Cu μ j q.1 q.2)
              (Icc (Fz.bandHi (μ, 0) - w) (Fz.bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0) p‖ ≤ Cbu) ∧
        (∃ Cbl : ℝ, ∀ μ ∈ K', ∀ j ≤ 1, ∀ i ≤ 3,
          ∀ p ∈ Icc ((negFamily Fz).bandHi (μ, 0) - w) ((negFamily Fz).bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0,
            ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => softSigma Cl μ j q.1 q.2)
              (Icc ((negFamily Fz).bandHi (μ, 0) - w) ((negFamily Fz).bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0) p‖ ≤ Cbl)

private lemma exists_uc_η_of_hyp_m2 {Q : Type*} [TopologicalSpace Q] {Fz : SymbolFamily Q}
    {P : Set Q} (hP : IsCompact P) (hH : HypOn Fz P) (hR2 : PrincipalReg Fz P 2) :
    ∃ (uc : Q → ℝ) (η : ℝ), 0 < η ∧
      (∀ p ∈ P, 0 < uc p ∧ uc p < Fz.L ∧ fPlus Fz.L (Fz.G 0 p) (Fz.B 0 p) (uc p) = Fz.bandHi p) ∧
      (∀ p ∈ P, 0 < uc p - 2 * η ∧ uc p + 2 * η < Fz.L) := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact ⟨fun _ => Fz.L / 2, Fz.L / 8, by have := Fz.L_pos; positivity,
      fun _ h => h.elim, fun _ h => h.elim⟩
  obtain ⟨gstar, hHg⟩ := hH
  have hex : ∀ p : Q, ∃ u : ℝ, p ∈ P →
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

private lemma softRowReg_of_same_chain_m2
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

/-- Builds a pre-raised mirror pair `(CL, CR)` on compact `P ⊆ Par × ℝ` via `exists_softPCCoordC6_with_mu0`
and `exists_softEdgeCore_mirror_pair_of_coordC6`, additionally exporting `R > 0`, `uc`, `x_of_t`, and
the canonical `wtObs 3 R 8` formula for `(CL.pairChartL CR hM hL).muS 0`. -/
private lemma exists_soft_edge_pair_with_mu0
    (Fz : SymbolFamily (Par × ℝ)) {P : Set (Par × ℝ)} {r : ℕ}
    (hP : IsCompact P) (hH : HypOn Fz P) (hEK : EK Fz P 1 r) :
    ∃ (δ0 R : ℝ) (uc : (Par × ℝ) → ℝ) (x_of_t : (Par × ℝ) → ℝ → ℝ) (mu0_fn : (Par × ℝ) → ℝ → ℝ),
      0 < δ0 ∧ 0 < R ∧
      (∀ p ∈ P, 0 < uc p ∧ uc p < Fz.L ∧ fPlus Fz.L (Fz.G 0 p) (Fz.B 0 p) (uc p) = Fz.bandHi p) ∧
      (∀ p ∈ P, x_of_t p 0 = 0) ∧
      (∀ p ∈ P, ∀ τ ∈ Icc (-R) R,
        uc p + x_of_t p τ ∈ Ioo 0 Fz.L ∧
        Fz.bandHi p - fPlus Fz.L (Fz.G 0 p) (Fz.B 0 p) (uc p + x_of_t p τ) = τ ^ 2 ∧
        0 < derivWithin (x_of_t p) (Icc (-R) R) τ) ∧
      (∀ p ∈ P, ∀ α ∈ Icc (-δ0) δ0,
        mu0_fn p α = -(α / 2) * wtObs 3 R 8
          (fun τ => -(derivWithin (x_of_t p) (Icc (-R) R) τ *
            (E0 Fz.L (Fz.G 0 p) (uc p + x_of_t p τ)) ^ (-(1 / 4 : ℝ)) *
            pcA ((τ ^ 2 - α) / Real.sqrt (E0 Fz.L (Fz.G 0 p) (uc p + x_of_t p τ))))) α) ∧
      ∀ {P' : Set (Par × ℝ)}, IsCompact P' → P' ⊆ P →
        ∃ (CL : SoftEdgeCore Fz P' 1 2 pcU pcV (fun _ => 1))
          (CR : SoftEdgeCore (mirrorFamily Fz) P' 1 2 pcU pcV (fun _ => 1))
          (hM : CL.Mirror CR) (hL : CL.FamilyInputs),
          CL.δ0 = δ0 ∧
          (CL.pairChartL CR hM hL).muS 0 = mu0_fn ∧
          SoftRowReg (CL.pairChartL CR hM hL) ∧
          SoftRowReg (CL.pairChartR CR hM hL) ∧
          SoftMirrorCorr (CL.pairChartL CR hM hL) (CL.pairChartR CR hM hL) := by
  have hr : 18 ≤ r := by have := hEK.budget; unfold regBudget at this; omega
  have hR2 : PrincipalReg Fz P 2 := principalReg_mono (hEK.reg 0 (by omega)) (by omega)
  have hR11 : PrincipalReg Fz P 11 := principalReg_mono (hEK.reg 0 (by omega)) (by omega)
  obtain ⟨uc, η, hη, huc_spec, hucη⟩ := exists_uc_η_of_hyp_m2 hP hH hR2
  obtain ⟨D, R, x_of_t, hR, hx0, hx_spec, hμ0_form⟩ :=
    exists_softPCCoordC6_with_mu0 Fz hP hH hR11 hη uc huc_spec hucη
  obtain ⟨mu2, δ2, Cmu2, CL0, CR0, hδ2, hδ2_le0, hδ2_μ, hmu2_bd, hCL0_δ, hCR0_δ,
      hM0, hL0, _hCL0_η, _hCL0_uc, _hCL0_ζ, hCL0_mu0, _hCR0_η, _hCR0_uc, _hCR0_ζ, hCL0_ch, hCR0_ch⟩ :=
    exists_softEdgeCore_mirror_pair_of_coordC6 Fz hP hH hEK hη uc huc_spec D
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
  have hδ0_le : CL.δ0 ≤ D.δ0 := by
    change CL0.δ0 ≤ D.δ0; exact hCL0_δ.trans hδ2_le0
  refine ⟨CL.δ0, R, uc, x_of_t, D.mu0, CL.consts_pos.1, hR, huc_spec, hx0, hx_spec,
    fun p hp α hα => hμ0_form p hp α ⟨by linarith [hα.1], by linarith [hα.2]⟩, fun {P'} hP' hsub => ?_⟩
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
    softRowReg_of_same_chain_m2 hRRL1 hsub (hchL'.trans hchL1.symm) (hδL'.trans hδL1.symm) (hNL1.symm ▸ hNL')
  have hRRR' : SoftRowReg (CL'.pairChartR CR' hM' hL') :=
    softRowReg_of_same_chain_m2 hRRR1 hsub (hchR'.trans hchR1.symm) (hδR'.trans hδR1.symm) (hNR1.symm ▸ hNR')
  have hmu0_eq : (CL'.pairChartL CR' hM' hL').muS 0 = D.mu0 := by
    have h1 : (CL'.pairChartL CR' hM' hL').muS = CL0.muS := (congrArg SoftEdgeCore.muS hcoreL').trans rfl
    rw [h1, hCL0_mu0]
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
  exact ⟨CL', CR', hM', hL', rfl, hmu0_eq, hRRL', hRRR', hcorr'⟩

private lemma iteratedFDerivWithin_zero_const (S : Set (ℝ × ℝ)) :
    ∀ (i : ℕ) (p : ℝ × ℝ), iteratedFDerivWithin ℝ i (fun _ : ℝ × ℝ => (0 : ℝ)) S p = 0 := by
  intro i
  induction i with
  | zero => intro p; ext; simp
  | succ i ih =>
    intro p
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    dsimp only [Function.comp_apply]
    have h0 : iteratedFDerivWithin ℝ i (fun _ : ℝ × ℝ => (0 : ℝ)) S = fun _ => 0 := funext ih
    rw [h0, fderivWithin_const_apply]
    ext; simp

/-- **Unconditional discharge of `SoftPhaseRegM1 G K`** from `IsCompact K`, `HypOn G K`, `DM G K 1`. -/
theorem softPhaseRegM1_of_dm1 {G : SymbolFamily Par} {K : Set Par}
    (hK : IsCompact K) (hH : HypOn G K) (hD : DM G K 1) :
    SoftPhaseRegM1 G K := by
  let T : SymbolFamily Par := truncSM G 1
  have hH_T : HypOn T K := by
    obtain ⟨g, hg⟩ := hH
    exact ⟨g, fun μ hμ => hg μ hμ⟩
  have hStdDM : StdDM T K 1 := ⟨dm_truncSM G K 1 hD, regBudget 1, frozenReg_trunc G K 1 1 rfl hD⟩
  -- 1. BulkStd on `paramSet K t_b`
  obtain ⟨t_b, ht_b, hStd_all⟩ := bulkStd_frozen (Kidx := 1) hK hH_T hStdDM
  have hStd := hStd_all t_b ht_b le_rfl
  obtain ⟨r_ek, hEK_up⟩ := hStd.ek
  -- 2. `bandHi_reg` from `bandHi_contDiffOn_of_stdDM`
  obtain ⟨t_bh, ht_bh, hbh_reg⟩ := bandHi_contDiffOn_of_stdDM T hK hH_T (M := 1) rfl hStdDM
  -- 3. `JetReg K L 18` of `T.G 0, T.G 1, T.B 0, T.B 1`
  obtain ⟨r_fr, hFr⟩ := hStdDM.frozen
  have hr_fr : 18 ≤ r_fr := by have := hFr.budget; unfold regBudget at this; omega
  have hreg0 := hFr.reg 0 (Nat.zero_le _)
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add] at hreg0
  obtain ⟨hG0, hB0, hG1, hB1⟩ := hreg0
  have hG0_18 : JetReg (T.G 0) K T.L 18 := JetReg.mono hG0 hr_fr
  have hG1_18 : JetReg (T.G 1) K T.L 18 := JetReg.mono hG1 hr_fr
  have hB0_18 : JetReg (T.B 0) K T.L 18 := JetReg.mono hB0 hr_fr
  have hB1_18 : JetReg (T.B 1) K T.L 18 := JetReg.mono hB1 hr_fr
  obtain ⟨g, hHg⟩ := hH_T
  -- 4. `JointCF 3` of explicit `mu0` + `Sigma_bdd` at upper & lower band ends
  obtain ⟨t_ru, δ_ru, R_ru, mu0_u, ht_ru, hδ_ru, hR_ru, hmu0_u_J, hXsp_u_J, hagree_u, hbdd_u⟩ :=
    exists_mu0_jointCF_of_frozen T.L_pos hK (T.G 0) (T.G 1) (T.B 0) (T.B 1)
      hG0_18 hG1_18 hB0_18 hB1_18 hHg
  obtain ⟨t_rl, δ_rl, R_rl, mu0_l, ht_rl, hδ_rl, hR_rl, hmu0_l_J, hXsp_l_J, hagree_l, hbdd_l⟩ :=
    exists_mu0_jointCF_of_frozen T.L_pos hK (T.G 0) (T.G 1)
      (fun μ u => -T.B 0 μ u) (fun μ u => -T.B 1 μ u)
      hG0_18 hG1_18 (jetReg_neg hB0_18) (jetReg_neg hB1_18) (fun μ hμ => hyp_neg (hHg μ hμ))
  -- 5. Pre-raised soft edge pairs on `paramSet K t_b` with exported `mu0` formula
  let Fz := frozenFamily T 1
  obtain ⟨δup, R_up, uc_u, x_u, mu0_Du, hδup, hR_up, huc_u, hx0_u, hx_u, hform_u, hup⟩ :=
    exists_soft_edge_pair_with_mu0 Fz hStd.compact hStd.hyp hEK_up
  obtain ⟨δlo, R_lo, uc_l, x_l, mu0_Dl, hδlo, hR_lo, huc_l, hx0_l, hx_l, hform_l, hlo⟩ :=
    exists_soft_edge_pair_with_mu0 (negFamily Fz) hStd.compact (hypOn_neg hStd.hyp) (ek_neg hEK_up)
  -- 6. Choose `w, ρ > 0` strictly inside all chart & agreement thresholds
  set δ_eff : ℝ := min (min δup δlo) (min (min δ_ru δ_rl) (min ((min R_up R_ru) ^ 2) ((min R_lo R_rl) ^ 2)))
  have hδ_eff_pos : 0 < δ_eff := by
    dsimp only [δ_eff]
    exact lt_min (lt_min hδup hδlo) (lt_min (lt_min hδ_ru hδ_rl)
      (lt_min (sq_pos_of_pos (lt_min hR_up hR_ru)) (sq_pos_of_pos (lt_min hR_lo hR_rl))))
  set w : ℝ := δ_eff / 4
  set ρ : ℝ := δ_eff / 4
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hwρ_lt_eff : w + ρ < δ_eff := by dsimp only [w, ρ]; linarith
  have hwρ_le_up : w + ρ ≤ δup := hwρ_lt_eff.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwρ_le_lo : w + ρ ≤ δlo := hwρ_lt_eff.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwρ_lt_ru : w + ρ < δ_ru :=
    hwρ_lt_eff.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hwρ_lt_rl : w + ρ < δ_rl :=
    hwρ_lt_eff.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hwρ_lt_R2u : w + ρ < (min R_up R_ru) ^ 2 :=
    hwρ_lt_eff.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwρ_lt_R2l : w + ρ < (min R_lo R_rl) ^ 2 :=
    hwρ_lt_eff.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- 7. Choose `t_cu, t_cl > 0` so `|Xsp(μ, t) - Xsp(μ, 0)| ≤ ρ` on `K × [-t_s, t_s]`
  have hcu_ex : ∃ t_cu > 0, t_cu ≤ t_ru / 2 ∧
      ∀ μ ∈ K, ∀ t ∈ Icc (-t_cu) t_cu, |Fz.bandHi (μ, t) - Fz.bandHi (μ, 0)| ≤ ρ := by
    have hcont : ContinuousOn (fun p : Par × ℝ => ρ - |Xsp T.L (fun u => T.G 0 p.1 u + p.2 * T.G 1 p.1 u)
        (fun u => T.B 0 p.1 u + p.2 * T.B 1 p.1 u) - Xsp T.L (fun u => T.G 0 p.1 u + 0 * T.G 1 p.1 u)
        (fun u => T.B 0 p.1 u + 0 * T.B 1 p.1 u)|) (K ×ˢ Icc (-(t_ru / 2)) (t_ru / 2)) := by
      have h1 := hXsp_u_J.continuousOn.mono
        (Set.prod_mono Subset.rfl fun t (ht : t ∈ Icc (-(t_ru / 2)) (t_ru / 2)) =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h2 := hXsp_u_J.continuousOn.comp
        ((continuousOn_fst (s := K ×ˢ Icc (-(t_ru / 2)) (t_ru / 2))).prodMk continuousOn_const)
        fun p hp => ⟨hp.1, ⟨by linarith, ht_ru⟩⟩
      exact continuousOn_const.sub (h1.sub h2).abs
    obtain ⟨r, hr_pos, hr_le, hr_bd⟩ := exists_radius_of_continuousOn_gt hK (by positivity : 0 < t_ru / 2)
      hcont (c := 0) fun μ _ => by simp [hρ_pos]
    refine ⟨r, hr_pos, hr_le, fun μ hμ t ht => ?_⟩
    have hbd := hr_bd μ hμ t ht
    rw [frozen_bandHi_eq_Xsp, frozen_bandHi_eq_Xsp]
    linarith
  have hcl_ex : ∃ t_cl > 0, t_cl ≤ t_rl / 2 ∧
      ∀ μ ∈ K, ∀ t ∈ Icc (-t_cl) t_cl, |(negFamily Fz).bandHi (μ, t) - (negFamily Fz).bandHi (μ, 0)| ≤ ρ := by
    have hcont : ContinuousOn (fun p : Par × ℝ => ρ - |Xsp T.L (fun u => T.G 0 p.1 u + p.2 * T.G 1 p.1 u)
        (fun u => -T.B 0 p.1 u + p.2 * -T.B 1 p.1 u) - Xsp T.L (fun u => T.G 0 p.1 u + 0 * T.G 1 p.1 u)
        (fun u => -T.B 0 p.1 u + 0 * -T.B 1 p.1 u)|) (K ×ˢ Icc (-(t_rl / 2)) (t_rl / 2)) := by
      have h1 := hXsp_l_J.continuousOn.mono
        (Set.prod_mono Subset.rfl fun t (ht : t ∈ Icc (-(t_rl / 2)) (t_rl / 2)) =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h2 := hXsp_l_J.continuousOn.comp
        ((continuousOn_fst (s := K ×ˢ Icc (-(t_rl / 2)) (t_rl / 2))).prodMk continuousOn_const)
        fun p hp => ⟨hp.1, ⟨by linarith, ht_rl⟩⟩
      exact continuousOn_const.sub (h1.sub h2).abs
    obtain ⟨r, hr_pos, hr_le, hr_bd⟩ := exists_radius_of_continuousOn_gt hK (by positivity : 0 < t_rl / 2)
      hcont (c := 0) fun μ _ => by simp [hρ_pos]
    refine ⟨r, hr_pos, hr_le, fun μ hμ t ht => ?_⟩
    have hbd := hr_bd μ hμ t ht
    rw [negFrozen_bandHi_eq_Xsp, negFrozen_bandHi_eq_Xsp]
    linarith
  obtain ⟨t_cu, ht_cu, ht_cu_le, hclose_u⟩ := hcu_ex
  obtain ⟨t_cl, ht_cl, ht_cl_le, hclose_l⟩ := hcl_ex
  set t_s : ℝ := min (min t_b t_bh) (min t_cu t_cl)
  have ht_s_pos : 0 < t_s := lt_min (lt_min ht_b ht_bh) (lt_min ht_cu ht_cl)
  refine ⟨δup, δlo, w, ρ, t_s, hδup, hδlo, hw_pos, hρ_pos, hwρ_le_up, hwρ_le_lo, ht_s_pos, ?_⟩
  intro K' t0 hK' hK'K ht0 ht0_le
  have ht0_b : t0 ≤ t_b := ht0_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht0_bh : t0 ≤ t_bh := ht0_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht0_cu : t0 ≤ t_cu := ht0_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht0_cl : t0 ≤ t_cl := ht0_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht0_lt_ru : t0 < t_ru := lt_of_le_of_lt (ht0_cu.trans ht_cu_le) (by linarith)
  have ht0_lt_rl : t0 < t_rl := lt_of_le_of_lt (ht0_cl.trans ht_cl_le) (by linarith)
  have hsub : paramSet K' t0 ⊆ paramSet K t_b :=
    (paramSet_mono_set hK'K t0).trans (paramSet_mono K ht0_b)
  have hP'c : IsCompact (paramSet K' t0) := hK'.prod isCompact_Icc
  obtain ⟨CLup, CRup, hMup, hLup, hδup_eq, hmu0_up_eq, hRRLup, hRRRup, hcorrup⟩ := hup hP'c hsub
  obtain ⟨CLlo, CRlo, hMlo, hLlo, hδlo_eq, hmu0_lo_eq, hRRLlo, hRRRlo, hcorrlo⟩ := hlo hP'c hsub
  let S : SoftHalf (truncFamily G 1) K' 1 t0 δup δlo := {
    softUpL := CLup, softUpR := CRup, softLoL := CLlo, softLoR := CRlo,
    fam_upL := hLup, fam_loL := hLlo, mirror_up := hMup, mirror_lo := hMlo,
    δup_eq := hδup_eq, δlo_eq := hδlo_eq,
    rowReg_upL := hRRLup, rowReg_upR := hRRRup, rowReg_loL := hRRLlo, rowReg_loR := hRRRlo,
    corr_up := hcorrup, corr_lo := hcorrlo
  }
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `bandHi_reg` upper
    intro μ hμ; exact (hbh_reg μ (hK'K hμ) t0 ht0_bh).1
  · -- `bandHi_reg` lower
    intro μ hμ; exact (hbh_reg μ (hK'K hμ) t0 ht0_bh).2
  · -- `muS_reg` upper
    intro μ hμ
    have hagree : ∀ q ∈ Icc (-(w + ρ)) (w + ρ) ×ˢ Icc (-t0) t0,
        (S.softUpL.pairChartL S.softUpR S.mirror_up S.fam_upL).muS 0 (μ, q.2) q.1 = mu0_u μ q := by
      intro ⟨α, t⟩ ⟨hα, ht⟩
      have hp : (μ, t) ∈ paramSet K t_b := hsub ⟨hμ, ht⟩
      change (CLup.pairChartL CRup hMup hLup).muS 0 (μ, t) α = mu0_u μ (α, t)
      rw [hmu0_up_eq, hform_u (μ, t) hp α ⟨by linarith [hα.1], by linarith [hα.2]⟩]
      have hucp := huc_u (μ, t) hp
      have hspecp : ∀ τ ∈ Icc (-R_up) R_up, uc_u (μ, t) + x_u (μ, t) τ ∈ Ioo 0 T.L ∧
          Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => T.B 0 μ u + t * T.B 1 μ u) -
            fPlus T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => T.B 0 μ u + t * T.B 1 μ u)
              (uc_u (μ, t) + x_u (μ, t) τ) = τ ^ 2 ∧
          0 < derivWithin (x_u (μ, t)) (Icc (-R_up) R_up) τ := fun τ hτ => by
        simpa [Fz, frozenFamily, SymbolFamily.bandHi] using hx_u (μ, t) hp τ hτ
      have hGeq : Fz.G 0 (μ, t) = fun u => T.G 0 μ u + t * T.G 1 μ u := by
        funext u; simp [Fz, frozenFamily]
      have hLeq : Fz.L = T.L := rfl
      have := hagree_u μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (uc_u (μ, t))
        hucp.1 hucp.2.1 (by simpa [Fz, frozenFamily, SymbolFamily.bandHi] using hucp.2.2)
        R_up hR_up (x_u (μ, t)) (hx0_u (μ, t) hp) hspecp α
        ⟨by linarith [hα.1], by linarith [hα.2]⟩ (by linarith [hα.2])
      simpa only [hGeq, hLeq] using this
    exact ((hmu0_u_J.1 μ (hK'K hμ)).mono (Set.prod_mono
      (fun α hα => ⟨by linarith [hα.1], by linarith [hα.2]⟩)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))).congr hagree
  · -- `muS_reg` lower
    intro μ hμ
    have hneg_B : ∀ t u, (negFamily Fz).B 0 (μ, t) u = -T.B 0 μ u + t * -T.B 1 μ u := fun t u => by
      simp [negFamily, Fz, frozenFamily]; ring
    have hagree : ∀ q ∈ Icc (-(w + ρ)) (w + ρ) ×ˢ Icc (-t0) t0,
        (S.softLoL.pairChartL S.softLoR S.mirror_lo S.fam_loL).muS 0 (μ, q.2) q.1 = mu0_l μ q := by
      intro ⟨α, t⟩ ⟨hα, ht⟩
      have hp : (μ, t) ∈ paramSet K t_b := hsub ⟨hμ, ht⟩
      change (CLlo.pairChartL CRlo hMlo hLlo).muS 0 (μ, t) α = mu0_l μ (α, t)
      rw [hmu0_lo_eq, hform_l (μ, t) hp α ⟨by linarith [hα.1], by linarith [hα.2]⟩]
      have hucp := huc_l (μ, t) hp
      have hBeq : (negFamily Fz).B 0 (μ, t) = fun u => -T.B 0 μ u + t * -T.B 1 μ u := funext (hneg_B t)
      have hGeq : (negFamily Fz).G 0 (μ, t) = fun u => T.G 0 μ u + t * T.G 1 μ u := by
        funext u; simp [negFamily, Fz, frozenFamily]
      have hspecp : ∀ τ ∈ Icc (-R_lo) R_lo, uc_l (μ, t) + x_l (μ, t) τ ∈ Ioo 0 T.L ∧
          Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u) -
            fPlus T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u)
              (uc_l (μ, t) + x_l (μ, t) τ) = τ ^ 2 ∧
          0 < derivWithin (x_l (μ, t)) (Icc (-R_lo) R_lo) τ := fun τ hτ => by
        have := hx_l (μ, t) hp τ hτ
        rw [negFrozen_bandHi_eq_Xsp, hBeq, hGeq] at this
        exact this
      have huc_eq' : fPlus T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u)
          (uc_l (μ, t)) = Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u) := by
        have := hucp.2.2; rw [negFrozen_bandHi_eq_Xsp, hBeq, hGeq] at this; exact this
      have hLeq : (negFamily Fz).L = T.L := rfl
      have := hagree_l μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (uc_l (μ, t))
        hucp.1 hucp.2.1 huc_eq' R_lo hR_lo (x_l (μ, t)) (hx0_l (μ, t) hp) hspecp α
        ⟨by linarith [hα.1], by linarith [hα.2]⟩ (by linarith [hα.2])
      simpa only [hGeq, hLeq] using this
    exact ((hmu0_l_J.1 μ (hK'K hμ)).mono (Set.prod_mono
      (fun α hα => ⟨by linarith [hα.1], by linarith [hα.2]⟩)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))).congr hagree
  · -- `Sigma_bdd` upper
    obtain ⟨Cbu, hCbu⟩ := hbdd_u hK' hK'K hw_pos hρ_pos hwρ_lt_ru ht0 ht0_lt_ru fun μ hμ t ht => by
      dsimp only
      rw [← frozen_bandHi_eq_Xsp T 1 μ t, ← frozen_bandHi_eq_Xsp T 1 μ 0]
      exact hclose_u μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨max Cbu 0, fun μ hμ j hj i hi p hp => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · have hcongr : EqOn (fun q : ℝ × ℝ => softSigma (S.softUpL.pairChartL S.softUpR S.mirror_up S.fam_upL) μ 0 q.1 q.2)
          (fun q : ℝ × ℝ => Real.pi * mu0_u μ (Xsp T.L (fun u => T.G 0 μ u + q.2 * T.G 1 μ u)
            (fun u => T.B 0 μ u + q.2 * T.B 1 μ u) - q.1, q.2))
          (Icc (Fz.bandHi (μ, 0) - w) (Fz.bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0) := by
        intro ⟨X, t⟩ ⟨hX, ht⟩
        simp only [softSigma, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
        congr 1
        have hp_b : (μ, t) ∈ paramSet K t_b := hsub ⟨hμ, ht⟩
        have hcl := hclose_u μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hα_abs : |Fz.bandHi (μ, t) - X| ≤ w + ρ := by
          have h1 : |Fz.bandHi (μ, t) - X| ≤ |Fz.bandHi (μ, t) - Fz.bandHi (μ, 0)| + |Fz.bandHi (μ, 0) - X| := by
            have := abs_sub_le (Fz.bandHi (μ, t)) (Fz.bandHi (μ, 0)) X; exact this
          have h2 : |Fz.bandHi (μ, 0) - X| ≤ w := abs_le.mpr ⟨by linarith [hX.2], by linarith [hX.1]⟩
          linarith
        have hα_cc := abs_le.mp hα_abs
        change (CLup.pairChartL CRup hMup hLup).muS 0 (μ, t) (Fz.bandHi (μ, t) - X) = _
        rw [hmu0_up_eq, hform_u (μ, t) hp_b _ ⟨by linarith [hα_cc.1], by linarith [hα_cc.2]⟩]
        have hucp := huc_u (μ, t) hp_b
        have hspecp : ∀ τ ∈ Icc (-R_up) R_up, uc_u (μ, t) + x_u (μ, t) τ ∈ Ioo 0 T.L ∧
            Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => T.B 0 μ u + t * T.B 1 μ u) -
              fPlus T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => T.B 0 μ u + t * T.B 1 μ u)
                (uc_u (μ, t) + x_u (μ, t) τ) = τ ^ 2 ∧
            0 < derivWithin (x_u (μ, t)) (Icc (-R_up) R_up) τ := fun τ hτ => by
          simpa [Fz, frozenFamily, SymbolFamily.bandHi] using hx_u (μ, t) hp_b τ hτ
        have hGeq : Fz.G 0 (μ, t) = fun u => T.G 0 μ u + t * T.G 1 μ u := by
          funext u; simp [Fz, frozenFamily]
        have hLeq : Fz.L = T.L := rfl
        have := hagree_u μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (uc_u (μ, t))
          hucp.1 hucp.2.1 (by simpa [Fz, frozenFamily, SymbolFamily.bandHi] using hucp.2.2)
          R_up hR_up (x_u (μ, t)) (hx0_u (μ, t) hp_b) hspecp (Fz.bandHi (μ, t) - X)
          ⟨by linarith [hα_cc.1], by linarith [hα_cc.2]⟩ (by linarith [hα_cc.2])
        rw [← frozen_bandHi_eq_Xsp T 1 μ t]
        simpa only [hGeq, hLeq] using this
      rw [iteratedFDerivWithin_congr hcongr hp]
      have hbh0 : Fz.bandHi (μ, 0) = Xsp T.L (fun u => T.G 0 μ u + 0 * T.G 1 μ u)
          (fun u => T.B 0 μ u + 0 * T.B 1 μ u) := frozen_bandHi_eq_Xsp T 1 μ 0
      rw [hbh0] at hp ⊢
      exact (hCbu μ hμ i hi p hp).trans (le_max_left _ _)
    · have hzero : (fun q : ℝ × ℝ => softSigma (S.softUpL.pairChartL S.softUpR S.mirror_up S.fam_upL) μ 1 q.1 q.2) =
          fun _ => 0 := by funext q; simp [softSigma]
      rw [hzero, iteratedFDerivWithin_zero_const, norm_zero]
      exact le_max_right _ _
  · -- `Sigma_bdd` lower
    obtain ⟨Cbl, hCbl⟩ := hbdd_l hK' hK'K hw_pos hρ_pos hwρ_lt_rl ht0 ht0_lt_rl fun μ hμ t ht => by
      dsimp only
      rw [← negFrozen_bandHi_eq_Xsp T 1 μ t, ← negFrozen_bandHi_eq_Xsp T 1 μ 0]
      exact hclose_l μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨max Cbl 0, fun μ hμ j hj i hi p hp => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · have hneg_B : ∀ t u, (negFamily Fz).B 0 (μ, t) u = -T.B 0 μ u + t * -T.B 1 μ u := fun t u => by
        simp [negFamily, Fz, frozenFamily]; ring
      have hcongr : EqOn (fun q : ℝ × ℝ => softSigma (S.softLoL.pairChartL S.softLoR S.mirror_lo S.fam_loL) μ 0 q.1 q.2)
          (fun q : ℝ × ℝ => Real.pi * mu0_l μ (Xsp T.L (fun u => T.G 0 μ u + q.2 * T.G 1 μ u)
            (fun u => -T.B 0 μ u + q.2 * -T.B 1 μ u) - q.1, q.2))
          (Icc ((negFamily Fz).bandHi (μ, 0) - w) ((negFamily Fz).bandHi (μ, 0) + w) ×ˢ Icc (-t0) t0) := by
        intro ⟨X, t⟩ ⟨hX, ht⟩
        simp only [softSigma, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
        congr 1
        have hp_b : (μ, t) ∈ paramSet K t_b := hsub ⟨hμ, ht⟩
        have hcl := hclose_l μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hα_abs : |(negFamily Fz).bandHi (μ, t) - X| ≤ w + ρ := by
          have h1 := abs_sub_le ((negFamily Fz).bandHi (μ, t)) ((negFamily Fz).bandHi (μ, 0)) X
          have h2 : |(negFamily Fz).bandHi (μ, 0) - X| ≤ w := abs_le.mpr ⟨by linarith [hX.2], by linarith [hX.1]⟩
          linarith
        have hα_cc := abs_le.mp hα_abs
        change (CLlo.pairChartL CRlo hMlo hLlo).muS 0 (μ, t) ((negFamily Fz).bandHi (μ, t) - X) = _
        rw [hmu0_lo_eq, hform_l (μ, t) hp_b _ ⟨by linarith [hα_cc.1], by linarith [hα_cc.2]⟩]
        have hucp := huc_l (μ, t) hp_b
        have hBeq : (negFamily Fz).B 0 (μ, t) = fun u => -T.B 0 μ u + t * -T.B 1 μ u := funext (hneg_B t)
        have hGeq : (negFamily Fz).G 0 (μ, t) = fun u => T.G 0 μ u + t * T.G 1 μ u := by
          funext u; simp [negFamily, Fz, frozenFamily]
        have hspecp : ∀ τ ∈ Icc (-R_lo) R_lo, uc_l (μ, t) + x_l (μ, t) τ ∈ Ioo 0 T.L ∧
            Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u) -
              fPlus T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u)
                (uc_l (μ, t) + x_l (μ, t) τ) = τ ^ 2 ∧
            0 < derivWithin (x_l (μ, t)) (Icc (-R_lo) R_lo) τ := fun τ hτ => by
          have := hx_l (μ, t) hp_b τ hτ; rw [negFrozen_bandHi_eq_Xsp, hBeq, hGeq] at this; exact this
        have huc_eq' : fPlus T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u)
            (uc_l (μ, t)) = Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u) := by
          have := hucp.2.2; rw [negFrozen_bandHi_eq_Xsp, hBeq, hGeq] at this; exact this
        have hLeq : (negFamily Fz).L = T.L := rfl
        have := hagree_l μ (hK'K hμ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (uc_l (μ, t))
          hucp.1 hucp.2.1 huc_eq' R_lo hR_lo (x_l (μ, t)) (hx0_l (μ, t) hp_b) hspecp
          ((negFamily Fz).bandHi (μ, t) - X)
          ⟨by linarith [hα_cc.1], by linarith [hα_cc.2]⟩ (by linarith [hα_cc.2])
        rw [← negFrozen_bandHi_eq_Xsp T 1 μ t]
        simpa only [hGeq, hLeq] using this
      rw [iteratedFDerivWithin_congr hcongr hp]
      have hbh0 : (negFamily Fz).bandHi (μ, 0) = Xsp T.L (fun u => T.G 0 μ u + 0 * T.G 1 μ u)
          (fun u => -T.B 0 μ u + 0 * -T.B 1 μ u) := negFrozen_bandHi_eq_Xsp T 1 μ 0
      rw [hbh0] at hp ⊢
      exact (hCbl μ hμ i hi p hp).trans (le_max_left _ _)
    · have hzero : (fun q : ℝ × ℝ => softSigma (S.softLoL.pairChartL S.softLoR S.mirror_lo S.fam_loL) μ 1 q.1 q.2) =
          fun _ => 0 := by funext q; simp [softSigma]
      rw [hzero, iteratedFDerivWithin_zero_const, norm_zero]
      exact le_max_right _ _

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.softPhaseRegM1_of_dm1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.softPhaseRegM1_of_dm1

end FormalResearch.JacobiEigenvectors.TheoremA

end
