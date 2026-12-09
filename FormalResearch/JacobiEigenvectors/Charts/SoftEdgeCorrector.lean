module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeChainCore
public import FormalResearch.JacobiEigenvectors.Charts.SoftWeberCorrector
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgePCDefect
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoft

/-!
# Paper J, charts (Phase III, soft S3b): unconditional soft-edge chart core at `m = 1` modulo `SoftPCCoordC6`

Source: `charts.tex` `thm:cha-PC`, `lem:cha-PCcoord`, `eq:cha-defect-odd`, `eq:cha-weberOlver`,
`eq:cha-mu2r`; `thmA.tex` `prop:tha-W2`.

* `exists_soft_geom`: derives the strict left-forbidden-region geometry (`Tfun < 0` and `X - B₀ > 0`
  on `[0, u_c - η/2]`) for `|X - bandHi μ| ≤ δ_g` directly from `HypOn F K` + `PrincipalReg F K 2`
  and compactness of `K`.
* `exists_softEdgeCore_of_coordC6`: **Phase III soft-half headline theorem at `m = 1` (`q = 2`)** —
  assembles `SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1)` from `IsCompact K`, `HypOn F K`,
  `EK F K 1 r`, `huc_spec`, and the named Phase-II coordinate premise `SoftPCCoordC6 F K η uc`
  (`Charts/PCForcing.lean`), with no chart premise.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA

/-! ### Section 1: Left-forbidden geometry from `HypOn F K` -/

/-- Strict left-forbidden-region geometry (`Tfun < 0` and `X - B₀ > 0` on `[0, u_c - η/2]`)
derived from `HypOn F K`, `PrincipalReg F K 2`, and compactness of `K`. -/
lemma exists_soft_geom {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR2 : PrincipalReg F K 2)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L) :
    ∃ δg : ℝ, 0 < δg ∧ ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δg → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hR2.1.2 0 (by norm_num)
  have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hR2.2.2 0 (by norm_num)
  have hcont_f : ContinuousOn (fun p : Par × ℝ => fPlus F.L (F.G 0 p.1) (F.B 0 p.1) p.2) (K ×ˢ Icc 0 F.L) := by
    unfold fPlus E0
    exact hB0c.add (continuousOn_const.mul
      (((continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)).mul hG0c).sqrt))
  set S0 := softDomain F K uc η 0
  have hS0_comp : IsCompact S0 := isCompact_softDomain F hK uc η 0 huc_cont hhi_cont huc_in
  obtain ⟨μ0, hμ0⟩ := hKne
  have hS0_ne : S0.Nonempty := ⟨(μ0, F.bandHi μ0, 0), ⟨hμ0, by simp, le_rfl, (huc_in μ0 hμ0).1.le⟩⟩
  have hgap_cont : ContinuousOn (fun p : Par × ℝ × ℝ => F.bandHi p.1 - fPlus F.L (F.G 0 p.1) (F.B 0 p.1) p.2.2) S0 := by
    have h1 : ContinuousOn (fun p : Par × ℝ × ℝ => F.bandHi p.1) S0 :=
      hhi_cont.comp (continuousOn_fst (s := S0)) (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : Par × ℝ × ℝ => fPlus F.L (F.G 0 p.1) (F.B 0 p.1) p.2.2) S0 :=
      hcont_f.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn (s := S0))
        (fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans (huc_in p.1 hp.1).2.le⟩)
    exact h1.sub h2
  obtain ⟨pmin, hpmin, hmin⟩ := hS0_comp.exists_isMinOn hS0_ne hgap_cont
  obtain ⟨g, hHg⟩ := hH
  have hm_pos : 0 < F.bandHi pmin.1 - fPlus F.L (F.G 0 pmin.1) (F.B 0 pmin.1) pmin.2.2 := by
    have huL : pmin.2.2 ∈ Icc 0 F.L := ⟨hpmin.2.2.1, hpmin.2.2.2.trans (huc_in pmin.1 hpmin.1).2.le⟩
    have hbdd : BddAbove (fPlus F.L (F.G 0 pmin.1) (F.B 0 pmin.1) '' Icc 0 F.L) :=
      (isCompact_Icc.image_of_continuousOn
        (hcont_f.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hpmin.1, hv⟩))).bddAbove
    have hle : fPlus F.L (F.G 0 pmin.1) (F.B 0 pmin.1) pmin.2.2 ≤ F.bandHi pmin.1 := le_csSup hbdd ⟨pmin.2.2, huL, rfl⟩
    have hne : fPlus F.L (F.G 0 pmin.1) (F.B 0 pmin.1) pmin.2.2 ≠ F.bandHi pmin.1 := by
      intro heq
      obtain ⟨uc0, _, _, huniq0, _⟩ := (hHg pmin.1 hpmin.1).H3p
      have h1 := (huniq0 pmin.2.2 huL).mp heq
      have h2 := (huniq0 (uc pmin.1) ⟨(huc_spec pmin.1 hpmin.1).1.le, (huc_spec pmin.1 hpmin.1).2.1.le⟩).mp
        (huc_spec pmin.1 hpmin.1).2.2
      have : pmin.2.2 = uc pmin.1 := h1.trans h2.symm
      linarith [hpmin.2.2.2]
    linarith [lt_of_le_of_ne hle hne]
  set m : ℝ := F.bandHi pmin.1 - fPlus F.L (F.G 0 pmin.1) (F.B 0 pmin.1) pmin.2.2
  refine ⟨m / 2, by linarith, fun μ hμ X hX u hu => ?_⟩
  have hge : m ≤ F.bandHi μ - fPlus F.L (F.G 0 μ) (F.B 0 μ) u :=
    hmin (show (μ, F.bandHi μ, u) ∈ S0 from ⟨hμ, by simp, hu⟩)
  have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) u = F.B 0 μ u + 2 * Real.sqrt (E0 F.L (F.G 0 μ) u) := rfl
  have hE0_nn : 0 ≤ E0 F.L (F.G 0 μ) u := by
    unfold E0
    have h1 : 0 ≤ F.L - u := by linarith [hu.2, (huc_in μ hμ).2]
    have h2 : 0 ≤ F.G 0 μ u := (lt_of_lt_of_le (hHg μ hμ).gstar_pos
      ((hHg μ hμ).G0_lb u ⟨hu.1, hu.2.trans (huc_in μ hμ).2.le⟩)).le
    have := hu.1
    positivity
  have hX_lb : F.bandHi μ - m / 2 ≤ X := by linarith [(abs_le.mp hX).1]
  have hXB : 2 * Real.sqrt (E0 F.L (F.G 0 μ) u) + m / 2 ≤ X - F.B 0 μ u := by linarith
  have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)) ^ 2 = 4 * E0 F.L (F.G 0 μ) u := by
    rw [mul_pow, Real.sq_sqrt hE0_nn]; norm_num
  have hsqrt_nn : 0 ≤ Real.sqrt (E0 F.L (F.G 0 μ) u) := Real.sqrt_nonneg _
  refine ⟨?_, by linarith⟩
  unfold Tfun
  nlinarith

/-! ### Section 2: Phase III soft-half headline theorem `exists_softEdgeCore_of_coordC6` -/

set_option maxHeartbeats 600000 in
/-- **Phase III soft-half headline theorem at `m = 1` (`q = 2`)** (`thm:cha-PC`, `lem:cha-PCcoord`,
`eq:cha-defect-odd`, `prop:tha-W2`): constructs `SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1)` with no
chart premise beyond `IsCompact K`, `HypOn F K`, `EK F K 1 r`, `huc_spec`, and the named Phase-II
coordinate upgrade `SoftPCCoordC6 F K η uc` (`Charts/PCForcing.lean`).  It also exports the data
`softRowReg_of_core` consumes: the coordinate data `D`, `mu2`, `δ2`, `Cmu2` with `δ2 ≤ D.δ0`,
`δ2 ≤ 1 / (4 D.Cmu0 D.dp²)`, the `mu2` bound, `C.δ0 ≤ δ2`, and the explicit `softChain` equation of `C.chain`. -/
theorem exists_softEdgeCore_of_coordC6 {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) {r : ℕ} (hEK : EK F K 1 r)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ)
    (hPC : SoftPCCoordC6 F K η uc) :
    ∃ C : SoftEdgeCore F K 1 2 pcU pcV (fun _ => 1), C.η = η ∧ C.uc = uc ∧
      ∃ (D : SoftPCCoordC6Data F K η uc) (mu2 : Par → ℝ → ℝ) (δ2 Cmu2 : ℝ),
        0 < δ2 ∧ δ2 ≤ D.δ0 ∧ δ2 ≤ 1 / (4 * D.Cmu0 * D.dp ^ 2) ∧
        (∀ μ ∈ K, ∀ α, |α| ≤ δ2 → |mu2 μ α| ≤ Cmu2) ∧ C.δ0 ≤ δ2 ∧
        ∃ Yf g0W : Par → ℝ → ℝ → ℝ, ∀ μ X N, C.chain μ X N =
          softChain F (uc μ) η (Yf μ X) (g0W μ X) (D.zeta μ (F.bandHi μ - X))
            (fun r => if r = 0 then D.mu0 μ (F.bandHi μ - X) else if r = 1 then mu2 μ (F.bandHi μ - X) else 0)
            (pcG0 (pcP0 F uc μ) (D.zeta μ (F.bandHi μ - X)) (D.mu0 μ (F.bandHi μ - X))) μ X N := by
  obtain ⟨D⟩ := hPC
  have hR6 : PrincipalReg F K 6 := principalReg_mono (EK.one_reg hEK).1 (by norm_num)
  have hR4 : PrincipalReg F K 4 := principalReg_mono hR6 (by norm_num)
  have hR3 : PrincipalReg F K 3 := principalReg_mono hR4 (by norm_num)
  have hR2 : PrincipalReg F K 2 := principalReg_mono hR3 (by norm_num)
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F hH hR2 uc huc_spec
  have hhi_cont : ContinuousOn F.bandHi K := continuousOn_bandHi_of_uc F hR2 uc huc_cont huc_spec
  have huc_in : ∀ μ ∈ K, 0 < uc μ - η / 2 ∧ uc μ - η / 2 < F.L := fun μ hμ =>
    ⟨by linarith [(D.uc_eps μ hμ).1, D.hε], by linarith [(D.uc_eps μ hμ).2, D.hε]⟩
  have hucη : ∀ μ ∈ K, 0 < uc μ - 2 * η ∧ uc μ + 2 * η < F.L := fun μ hμ =>
    ⟨by linarith [(D.uc_eps μ hμ).1, D.hε], by linarith [(D.uc_eps μ hμ).2, D.hε]⟩
  -- Step 1: Left-forbidden geometry and PC lattice defect
  obtain ⟨δg, hδg, hgeom0⟩ := exists_soft_geom F hK hH hR2 hη uc huc_spec huc_in
  obtain ⟨δ2, Cmu2, cmPC, KDPC, KAPC, gm, Lg, N1_PC, mu2,
      hδ2, hδ2_le0, hδ2_μ, hCmu2, hcmPC, hKDPC, hKAPC, hgm, hLg,
      hmu2_bd, hmu2_cont, hg0PC_lb, hg0PC_lip, hg0PC_contA, hPC_def⟩ :=
    pc_lattice_defect F hK hH hEK hη uc huc_spec D
  set δ := min δ2 δg
  have hδ : 0 < δ := lt_min hδ2 hδg
  have hδ_le2 : δ ≤ δ2 := min_le_left _ _
  have hδ_leg : δ ≤ δg := min_le_right _ _
  have hδ_le0 : δ ≤ D.δ0 := hδ_le2.trans hδ2_le0
  have hgeom : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ u ∈ Icc 0 (uc μ - η / 2),
      Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u :=
    fun μ hμ X hX u hu => hgeom0 μ hμ X (hX.trans hδ_leg) u hu
  -- Step 2: Soft Weber coordinate `Y = softWeberYExt F uc η 1` and Weber lattice defect
  set Fstar : ℝ := 1
  have hFstar : 0 < Fstar := one_pos
  obtain ⟨Yw, cF, CY, _, hcF, _, _, hYw_forb, hYw_le, hYw_match, hYw_cont, _⟩ :=
    exists_soft_weber_coord F hK hH hR3 hη hδ hFstar uc huc_spec huc_in hgeom
  set Y : Par → ℝ → ℝ → ℝ := softWeberYExt F uc η Fstar
  set g0W : Par → ℝ → ℝ → ℝ := softG0W F uc η Fstar
  set g0PC : Par → ℝ → ℝ → ℝ := fun μ α x => pcG0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) x
  set muS : ℕ → Par → ℝ → ℝ := fun r μ α => if r = 0 then D.mu0 μ α else if r = 1 then mu2 μ α else 0
  have hY_eq_Yw : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ u ∈ Icc 0 (uc μ - η / 2), Y μ X u = Yw μ X u := by
    intro μ hμ X hX u hu
    have hY_ext : Y μ X u = softWeberY F uc η Fstar μ X u := hestenes4Both_eq_on hu
    rw [hY_ext]
    have hsub : Icc (0 : ℝ) (uc μ - η / 2) ⊆ Icc 0 F.L := Icc_subset_Icc le_rfl (huc_in μ hμ).2.le
    have hGpos : ∀ v ∈ Icc (0 : ℝ) (uc μ - η / 2), 0 < F.G 0 μ v := fun v hv => by
      obtain ⟨g, hHg⟩ := hH; exact lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v (hsub hv))
    have hA_pos : 0 < softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u :=
      lt_of_lt_of_le hFstar (softA_ge_Fstar hu.1 hu.2 (huc_in μ hμ).2
        ((hR2.1.1 μ hμ).continuousOn.mono hsub) ((hR2.2.1 μ hμ).continuousOn.mono hsub) hGpos (hgeom μ hμ X hX))
    have hspec_s := softWeberY_spec F uc η Fstar hu.1 hA_pos
    have hA_eq : softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u =
        Fstar + ∫ v in u..(uc μ - η / 2), arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) :=
      softA_eq_integral hu.1 hu.2 (huc_in μ hμ).2
        ((hR2.1.1 μ hμ).continuousOn.mono hsub) ((hR2.2.1 μ hμ).continuousOn.mono hsub) hGpos (hgeom μ hμ X hX)
    have hYw_f := hYw_forb μ hμ X hX u hu
    have hYw_gt : 2 * Real.sqrt u < Yw μ X u := by
      have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by rw [mul_pow, Real.sq_sqrt hu.1]; norm_num
      nlinarith [hYw_f.1, hYw_f.2, hcF, Real.sqrt_nonneg u]
    have hYw_Fmod : Fmod u (Yw μ X u) = softA F.L (F.G 0 μ) (F.B 0 μ) Fstar (uc μ - η / 2) X u := by
      rw [← integral_arccoshR_eq_Fmod hu.1 hYw_f.2 (by linarith [hYw_f.1]), hYw_match μ hμ X hX u hu, ← hA_eq]
    exact (existsUnique_Fmod_eq hu.1 hA_pos).unique hspec_s ⟨hYw_gt, hYw_Fmod⟩
  have hLR : LatticeRem2 F K := latticeRem2_of_EK hK hEK
  obtain ⟨cmW, KDW, KAW, KBW, cgW, BgW, N1_W, hcmW, hKDW, hKAW, hKBW, hcgW, _,
      hg0W_bd, hW_def⟩ := softWeber_lattice_defect F hK hH hR4 hη hδ hFstar uc huc_spec huc_in hgeom hLR
  -- Step 3: `huc_lb`, `huc_ub`, and `forb_int`, `forb_nn`, `forb_bd`
  have huc_lb : ∃ u0 : ℝ, 0 < u0 ∧ ∀ μ ∈ K, u0 ≤ uc μ - 2 * η := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    obtain ⟨μmin, hμmin, hmin⟩ := hK.exists_isMinOn hKne (huc_cont.sub continuousOn_const)
    exact ⟨uc μmin - 2 * η, (hucη μmin hμmin).1, fun μ hμ => hmin hμ⟩
  have huc_ub : ∃ u1 : ℝ, 0 < u1 ∧ ∀ μ ∈ K, uc μ + 2 * η + u1 ≤ F.L := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    obtain ⟨μmin, hμmin, hmin⟩ := hK.exists_isMinOn hKne ((continuousOn_const (c := F.L)).sub (huc_cont.add (continuousOn_const (c := 2 * η))))
    exact ⟨F.L - (uc μmin + 2 * η), sub_pos.mpr (hucη μmin hμmin).2, fun μ hμ => by
      have := hmin hμ; simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply] at this; linarith⟩
  have hforb_nn : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ v ∈ Ioc (0 : ℝ) (uc μ - η / 2),
      0 ≤ arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) := by
    intro μ hμ X hX v hv
    obtain ⟨g, hHg⟩ := hH
    have hE0_pos : 0 < E0 F.L (F.G 0 μ) v := by
      unfold E0
      have hg := lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v ⟨hv.1.le, hv.2.trans (huc_in μ hμ).2.le⟩)
      have h1 : 0 < v := hv.1; have h2 : 0 < F.L - v := by linarith [hv.2, (huc_in μ hμ).2]
      positivity
    have hge := hgeom μ hμ X hX v ⟨hv.1.le, hv.2⟩
    have hgt1 : 1 ≤ (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) := by
      rw [one_le_div (by positivity)]
      have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) ^ 2 = 4 * E0 F.L (F.G 0 μ) v := by
        rw [mul_pow, Real.sq_sqrt hE0_pos.le]; norm_num
      have hT := hge.1; unfold Tfun at hT
      nlinarith [hge.2, Real.sqrt_nonneg (E0 F.L (F.G 0 μ) v)]
    exact arccoshR_nonneg hgt1
  have hforb_int : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ u ∈ Ioc (0 : ℝ) (uc μ - η / 2),
      IntervalIntegrable (fun v => arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))))
        volume u (uc μ - η / 2) := by
    intro μ hμ X hX u hu
    obtain ⟨g, hHg⟩ := hH
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hu.2]
    have hG0c : ContinuousOn (F.G 0 μ) (Icc u (uc μ - η / 2)) :=
      (hR2.1.1 μ hμ).continuousOn.mono (Icc_subset_Icc hu.1.le (huc_in μ hμ).2.le)
    have hB0c : ContinuousOn (F.B 0 μ) (Icc u (uc μ - η / 2)) :=
      (hR2.2.1 μ hμ).continuousOn.mono (Icc_subset_Icc hu.1.le (huc_in μ hμ).2.le)
    have hE0_pos : ∀ v ∈ Icc u (uc μ - η / 2), 0 < E0 F.L (F.G 0 μ) v := fun v hv => by
      unfold E0
      have hg := lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb v ⟨hu.1.le.trans hv.1, hv.2.trans (huc_in μ hμ).2.le⟩)
      have h1 : 0 < v := lt_of_lt_of_le hu.1 hv.1; have h2 : 0 < F.L - v := by linarith [hv.2, (huc_in μ hμ).2]
      positivity
    have hrat : ContinuousOn (fun v => (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) (Icc u (uc μ - η / 2)) :=
      (continuousOn_const.sub hB0c).div
        (continuousOn_const.mul (((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hG0c).sqrt))
        (fun v hv => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hE0_pos v hv)).ne')
    unfold arccoshR
    refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) fun v hv => ?_
    have hge := hgeom μ hμ X hX v ⟨hu.1.le.trans hv.1, hv.2⟩
    have h1 : 0 < (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)) :=
      div_pos hge.2 (by have := hE0_pos v hv; positivity)
    linarith [Real.sqrt_nonneg (((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ^ 2 - 1)]
  have hforb_bd : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ →
      ∀ v ∈ Icc (uc μ - 3 * η / 2) (uc μ - η / 2),
        arccoshR ((X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v))) ≤ Mf := by
    obtain ⟨g, hHg⟩ := hH
    set Sbd := {p : Par × ℝ × ℝ | p ∈ softDomain F K uc η δ ∧ uc p.1 - 3 * η / 2 ≤ p.2.2}
    have hSbd_comp : IsCompact Sbd := by
      have hDom := isCompact_softDomain F hK uc η δ huc_cont hhi_cont huc_in
      have hc : ContinuousOn (fun p : Par × ℝ × ℝ => (uc p.1 - 3 * η / 2) - p.2.2) (softDomain F K uc η δ) :=
        ((huc_cont.comp (continuousOn_fst (s := softDomain F K uc η δ)) (fun p hp => hp.1)).sub continuousOn_const).sub
          (continuous_snd.comp continuous_snd).continuousOn
      have : CompactSpace (softDomain F K uc η δ) := isCompact_iff_compactSpace.mp hDom
      have hsub_c : IsCompact {p : softDomain F K uc η δ | (uc p.1.1 - 3 * η / 2) - p.1.2.2 ≤ 0} :=
        (isClosed_le (hc.comp_continuous continuous_subtype_val (fun p => p.2)) continuous_const).isCompact
      have himg : Subtype.val '' {p : softDomain F K uc η δ | (uc p.1.1 - 3 * η / 2) - p.1.2.2 ≤ 0} = Sbd := by
        ext p; simp [Sbd, and_comm]
      rw [← himg]
      exact hsub_c.image continuous_subtype_val
    have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR2.1.2 0 (by norm_num)
    have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
      simpa only [iteratedDerivWithin_zero] using hR2.2.2 0 (by norm_num)
    have hE0_pos : ∀ p ∈ Sbd, 0 < E0 F.L (F.G 0 p.1) p.2.2 := fun p hp => by
      unfold E0
      have hv1 : 0 < p.2.2 := by linarith [hp.2, (hucη p.1 hp.1.1).1]
      have hv2 : 0 < F.L - p.2.2 := by linarith [hp.1.2.2.2, (huc_in p.1 hp.1.1).2]
      have hg := lt_of_lt_of_le (hHg p.1 hp.1.1).gstar_pos
        ((hHg p.1 hp.1.1).G0_lb p.2.2 ⟨hv1.le, hp.1.2.2.2.trans (huc_in p.1 hp.1.1).2.le⟩)
      positivity
    have hcont_f : ContinuousOn (fun p : Par × ℝ × ℝ =>
        arccoshR ((p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2)))) Sbd := by
      have hmap : ContinuousOn (fun p : Par × ℝ × ℝ => (p.1, p.2.2)) Sbd :=
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      have hB : ContinuousOn (fun p : Par × ℝ × ℝ => F.B 0 p.1 p.2.2) Sbd :=
        hB0c.comp hmap fun p hp => ⟨hp.1.1, hp.1.2.2.1, hp.1.2.2.2.trans (huc_in p.1 hp.1.1).2.le⟩
      have hG : ContinuousOn (fun p : Par × ℝ × ℝ => F.G 0 p.1 p.2.2) Sbd :=
        hG0c.comp hmap fun p hp => ⟨hp.1.1, hp.1.2.2.1, hp.1.2.2.2.trans (huc_in p.1 hp.1.1).2.le⟩
      have hv : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.2) Sbd := (continuous_snd.comp continuous_snd).continuousOn
      have hX : ContinuousOn (fun p : Par × ℝ × ℝ => p.2.1) Sbd := (continuous_fst.comp continuous_snd).continuousOn
      have hrat : ContinuousOn (fun p : Par × ℝ × ℝ =>
          (p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2))) Sbd :=
        (hX.sub hB).div (continuousOn_const.mul (((hv.mul (continuousOn_const.sub hv)).mul hG).sqrt))
          (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hE0_pos p hp)).ne')
      unfold arccoshR
      refine ContinuousOn.log (hrat.add ((hrat.pow 2).sub continuousOn_const).sqrt) fun p hp => ?_
      have hge := hgeom p.1 hp.1.1 p.2.1 hp.1.2.1 p.2.2 hp.1.2.2
      have h1 : 0 < (p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2)) :=
        div_pos hge.2 (by have := hE0_pos p hp; positivity)
      linarith [Real.sqrt_nonneg (((p.2.1 - F.B 0 p.1 p.2.2) / (2 * Real.sqrt (E0 F.L (F.G 0 p.1) p.2.2))) ^ 2 - 1)]
    obtain ⟨Mf, hMf⟩ := hSbd_comp.exists_bound_of_continuousOn hcont_f
    refine ⟨max Mf 0, le_max_right _ _, fun μ hμ X hX v hv => ?_⟩
    have hv0 : 0 < v := by linarith [hv.1, (hucη μ hμ).1]
    have hmem : (μ, X, v) ∈ Sbd := ⟨⟨hμ, hX, hv0.le, hv.2⟩, hv.1⟩
    have h1 := hMf (μ, X, v) hmem
    rw [Real.norm_of_nonneg (hforb_nn μ hμ X hX v ⟨hv0, hv.2⟩)] at h1
    exact h1.trans (le_max_left _ _)
  -- Step 4: Assemble `SoftCoordInputs`, `SoftLeadCorrInputs`, `SoftDefectInputs`
  set Cmu_tot := max D.Cmu Cmu2
  have hcoord : SoftCoordInputs F K δ η D.dm D.dp Fstar cF D.cZ Cmu_tot D.cz1 D.cmu0 D.Cmu0 D.cT uc Y D.zeta muS :=
    { consts_pos := ⟨hδ, hη, D.hdm, D.hdmp, hFstar, hcF, D.hcZ⟩
      consts_pos2 := ⟨le_trans D.hCmu (le_max_left _ _), D.hcz1⟩
      consts_pos5 := ⟨D.hcmu0, D.hCmu0⟩
      cT_pos := D.hcT
      delta0_small := by
        have := D.delta0_small
        have : 0 ≤ 2 * D.cZ ^ 2 * D.Cmu0 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (D.hcmu0.le.trans D.hCmu0)
        nlinarith
      uc_spec := huc_spec
      ucη_in := hucη
      zeta_deriv := fun μ hμ α hα x hx => D.zeta_deriv μ hμ α (hα.trans hδ_le0) x hx
      zeta_diff := fun μ hμ α hα x hx =>
        ((D.zeta_jet.1 (μ, α) ⟨hμ, abs_le.mp (hα.trans hδ_le0)⟩).contDiffAt
          (Icc_mem_nhds (by linarith [(abs_le.mp hx).1, D.hε]) (by linarith [(abs_le.mp hx).2, D.hε]))).differentiableAt (by simp)
      zeta_alpha := fun μ hμ α hα => D.zeta_alpha μ hμ α (hα.trans hδ_le0)
      muS_bd := fun r hr μ hμ α hα => by
        obtain ⟨_, hr1⟩ := Finset.mem_Icc.mp hr
        interval_cases r
        · simp only [muS, ↓reduceIte]
          exact (D.mu0_bd μ hμ α (hα.trans hδ_le0)).trans (le_max_left _ _)
        · simp only [muS, one_ne_zero, ↓reduceIte]
          exact (hmu2_bd μ hμ α (hα.trans hδ_le2)).trans (le_max_right _ _)
      zeta_far := fun μ hμ α hα x hx hxq => by
        simpa [muS] using D.zeta_far μ hμ α (hα.trans hδ_le0) x hx hxq
      zeta_far_out := fun μ hμ α hα x hx2 h0 hL => by
        simpa [muS] using D.zeta_far_out μ hμ α (hα.trans hδ_le0) x hx2 h0 hL
      zeta_sign_out := fun μ hμ α hα x hxq h0 hL => D.zeta_sign_out μ hμ α (hα.trans hδ_le0) x hxq h0 hL
      mu0_zero := fun μ hμ => by simpa [muS] using D.mu0_zero μ hμ
      mu0_deriv := fun μ hμ => by simpa [muS] using D.mu0_deriv μ hμ
      mu0_S0 := fun μ hμ X hX1 hX2 => by simpa [muS] using D.mu0_S0 μ hμ X hX1 (hX2.trans hδ_le0)
      mu0_slope := fun μ hμ α hα => by simpa [muS] using D.mu0_slope μ hμ α (hα.trans hδ_le0)
      zeta_T := fun μ hμ α hα x hx h0 hL hT => by
        simpa [muS] using D.zeta_T μ hμ α (hα.trans hδ_le0) x hx h0 hL hT
      Y_forb := fun μ hμ X hX u hu => by rw [hY_eq_Yw μ hμ X hX u hu]; exact hYw_forb μ hμ X hX u hu
      Y_le := ⟨CY, fun μ hμ X hX u hu => by rw [hY_eq_Yw μ hμ X hX u hu]; exact hYw_le μ hμ X hX u hu⟩
      matchF_soft := fun μ hμ X hX u hu => by rw [hY_eq_Yw μ hμ X hX u hu]; exact hYw_match μ hμ X hX u hu
      forb_int := hforb_int
      forb_nn := hforb_nn
      forb_bd := hforb_bd
      Y_contX := fun μ hμ u hu => by
        have hcont_Yw : ContinuousOn (fun X => Yw μ X u) {X | |X - F.bandHi μ| ≤ δ} :=
          hYw_cont.comp ((continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)))
            (fun X hX => ⟨hμ, hX, hu⟩)
        exact hcont_Yw.congr fun X hX => hY_eq_Yw μ hμ X hX u hu
      zeta_contA := fun μ hμ x hx =>
        (D.zeta_jet.cont.comp (((continuousOn_const (s := {α : ℝ | |α| ≤ δ})).prodMk continuousOn_id).prodMk continuousOn_const)
          (fun α hα => ⟨⟨hμ, abs_le.mp (hα.trans hδ_le0)⟩,
            by linarith [(abs_le.mp hx).1, D.hε], by linarith [(abs_le.mp hx).2, D.hε]⟩)).congr (fun _ _ => rfl)
      mu1_contA := fun μ hμ => by
        have h1 : ContinuousOn (fun α => mu2 μ α) {α | |α| ≤ δ} :=
          (hmu2_cont.comp ((continuousOn_const (s := {α : ℝ | |α| ≤ δ})).prodMk continuousOn_id)
            (fun α hα => ⟨hμ, abs_le.mp (hα.trans hδ_le2)⟩)).congr (fun _ _ => rfl)
        exact h1.congr fun α _ => by simp [muS] }
  have hlead : SoftLeadCorrInputs F K δ η uc g0W g0PC cgW gm Lg :=
    { consts_pos := ⟨hcgW, hgm, hLg⟩
      g0W_lb := fun μ hμ X hX u hu => (hg0W_bd μ hμ X hX u hu).1
      g0PC_lb := fun μ hμ α hα x hx => hg0PC_lb μ hμ α (hα.trans hδ_le2) x hx
      g0PC_lip := fun μ hμ α hα x y hx hy => hg0PC_lip μ hμ α (hα.trans hδ_le2) x y hx hy
      g0W_contX := fun μ hμ u hu => by
        have hc := softG0W_continuousOn_X F hK hH hR4 hη hδ hFstar uc huc_spec huc_in hgeom hμ hu
        have heq : {X | |X - F.bandHi μ| ≤ δ} = Icc (F.bandHi μ - δ) (F.bandHi μ + δ) := by
          ext X; simp only [Set.mem_ofPred_eq, mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rwa [heq]
      g0PC_contA := fun μ hμ x hx => (hg0PC_contA μ hμ x hx).mono (fun α hα => hα.trans hδ_le2) }
  -- Step 5: Assemble `SoftDefectInputs` from `hW_def` (chainW + patch 1) and `hPC_def` (patches 2--3)
  set cm := min cmW cmPC
  set KD := max KDW KDPC
  set KA := max KAW KAPC
  set KB := KBW
  obtain ⟨N2_step, hN2_step⟩ := exists_step_le F (by linarith : 0 < η / 4)
  set N1 := max (max N1_W N1_PC) N2_step
  have hdef : SoftDefectInputs F K δ
      (fun μ X N => weberChain F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N)
      (fun μ X N => softChain F (uc μ) η (Y μ X) (g0W μ X) (D.zeta μ (F.bandHi μ - X))
        (fun r => muS r μ (F.bandHi μ - X)) (g0PC μ (F.bandHi μ - X)) μ X N)
      cm KD KA KB N1 := by
    have hmono_j1 : ∀ μ ∈ K, ∀ N ≥ N1, weberNR (uc μ - η) (F.step N) ≤ weberNR (uc μ - η / 2) (F.step N) - 1 := by
      intro μ hμ N hN
      have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
      have hhη : F.step N ≤ η / 4 := hN2_step N ((le_max_right _ _).trans hN)
      have h1 := uNode_weberNR_le (c := uc μ - η) hh
      have h2 := lt_uNode_weberNR_succ (c := uc μ - η / 2) hh
      have h3 : uNode (F.step N) (weberNR (uc μ - η) (F.step N) + 2) < uNode (F.step N) (weberNR (uc μ - η / 2) (F.step N) + 1) := by
        unfold uNode at h1 h2 ⊢; push_cast at h2 ⊢; linarith
      unfold uNode at h3
      have h4 : ((weberNR (uc μ - η) (F.step N) + 2 : ℤ) : ℝ) < ((weberNR (uc μ - η / 2) (F.step N) + 1 : ℤ) : ℝ) := by
        nlinarith
      have h5 : weberNR (uc μ - η) (F.step N) + 2 < weberNR (uc μ - η / 2) (F.step N) + 1 := by exact_mod_cast h4
      omega
    have hJ2 : ∀ μ ∈ K, ∀ X, |X - F.bandHi μ| ≤ δ → ∀ N ≥ N1,
        weberNR (uc μ - η) (F.step N) + 1 ≤ softJ2 (D.zeta μ (F.bandHi μ - X)) (uc μ) η (F.step N) ∧
        softJ2 (D.zeta μ (F.bandHi μ - X)) (uc μ) η (F.step N) ≤ weberNR (uc μ + 2 * η) (F.step N) - 2 := by
      intro μ hμ X hX N hN
      have hα0 : |F.bandHi μ - X| ≤ D.δ0 := by rw [abs_sub_comm]; exact hX.trans hδ_le0
      have ⟨hj12, hj2nr, _, _, _, _⟩ := softJ2_spec (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
        (show 0 < F.step N from FormalResearch.JB.stepSize_pos F.L_pos N) hη
        (hN2_step N ((le_max_right _ _).trans hN))
        (fun x hx => by
          have hs := (D.zeta_sign_out μ hμ (F.bandHi μ - X) hα0 x
            (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
            (by linarith [(hucη μ hμ).1, hx.1]) (by linarith [(hucη μ hμ).2, hx.2])).1 (by linarith [hx.2])
          have hf := D.zeta_far μ hμ (F.bandHi μ - X) hα0 x
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
          have hne : D.zeta μ (F.bandHi μ - X) x ≠ 0 := by intro h0; rw [h0] at hf; nlinarith [D.hcz1, le_max_right (D.mu0 μ (F.bandHi μ - X)) 0]
          exact lt_of_le_of_ne hs hne)
        (fun x hx => by
          have hs := (D.zeta_sign_out μ hμ (F.bandHi μ - X) hα0 x
            (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
            (by linarith [(hucη μ hμ).1, hx.1]) (by linarith [(hucη μ hμ).2, hx.2])).2 (by linarith [hx.1])
          have hf := D.zeta_far μ hμ (F.bandHi μ - X) hα0 x
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
          have hne : D.zeta μ (F.bandHi μ - X) x ≠ 0 := by intro h0; rw [h0] at hf; nlinarith [D.hcz1, le_max_right (D.mu0 μ (F.bandHi μ - X)) 0]
          exact lt_of_le_of_ne hs hne.symm)
      exact ⟨by omega, by omega⟩
    refine
      { cas_lbW := fun μ hμ X hX N hN =>
          weberChain_casLb_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun j hj => by
              have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).1 j hj
              have hsj : ((j : ℝ) + 1 / 2) * F.step N + F.step N / 2 = sNode (F.step N) j := by unfold sNode; ring
              rw [hsj]; exact (min_le_left _ _).trans hw)
        defect0W := fun μ hμ X hX N hN =>
          weberChain_defect0_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun k hk =>
              ((hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1 k hk).1.trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        defect1W := fun μ hμ X hX N hN =>
          weberChain_defect1_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun k hk =>
              ((hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1 k hk).2.trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        A_bdW := fun μ hμ X hX N hN =>
          weberChain_aBd_of F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N
            (fun k hk =>
              ((hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.2 k hk).1.trans
                (le_max_left _ _))
        B_bdW := fun μ hμ X hX N hN =>
          weberChain_bBd F (uc μ - η / 2) (Y μ X) (g0W μ X) (weberPP F μ N) (weberQQ F μ N X) μ X N KB hKBW
        cas_lb := fun μ hμ X hX N hN p hp j hj => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain] at hpI hj ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).1
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).1
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          have hsj : ((j : ℝ) + 1 / 2) * F.step N + F.step N / 2 = sNode (F.step N) j := by unfold sNode; ring
          obtain ⟨hp1, hp3⟩ := hpI
          interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hj ⊢
            rw [hsj]; exact (min_le_left _ _).trans (hw j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hj ⊢
            rw [hsj]; exact (min_le_right _ _).trans (hpc j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hj ⊢
            rw [hsj]; exact (min_le_right _ _).trans (hpc j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        defect0 := fun μ hμ X hX N hN p hp k hk => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain, eqLo, one_add_one_eq_two] at hpI hk ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).2.1
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          obtain ⟨hp1, hp3⟩ := hpI
          interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho : softRho (D.zeta μ (F.bandHi μ - X)) (uc μ)
                (muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N)) (F.step N)
                (weberNR (uc μ - η) (F.step N)) k = 1 := ite_eq_left hk.2
            rw [hrho, mul_one]
            exact (hw k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
        defect1 := fun μ hμ X hX N hN p hp k hk => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain, eqLo, one_add_one_eq_two] at hpI hk ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.1
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).2.1
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          obtain ⟨hp1, hp3⟩ := hpI
          interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho : softRho (D.zeta μ (F.bandHi μ - X)) (uc μ)
                (muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N)) (F.step N)
                (weberNR (uc μ - η) (F.step N)) k = 1 := ite_eq_left hk.2
            rw [hrho, mul_one]
            exact (hw k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            have hrho_nn := (softRho_pos (ζf := D.zeta μ (F.bandHi μ - X)) (uc := uc μ)
              (μtilde := muEvenPoly (fun r => muS r μ (F.bandHi μ - X)) 2 (F.step N))
              (FormalResearch.JB.stepSize_pos F.L_pos N) (weberNR (uc μ - η) (F.step N)) k).le
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hrho_nn)
        A_bd := fun μ hμ X hX N hN p hp k hk => by
          have hpI := Finset.mem_Icc.mp hp
          simp only [softChain] at hpI hk ⊢
          have hj1_le := hmono_j1 μ hμ N hN
          have hw := (hW_def μ hμ X hX N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))).2.2
          have hpc := (hPC_def μ hμ X (hX.trans hδ_le2) N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).2.2
          have ⟨hj12, hj2nr⟩ := hJ2 μ hμ X hX N hN
          obtain ⟨hp1, hp3⟩ := hpI
          interval_cases p
          · simp only [↓reduceIte, Finset.mem_Icc] at hk ⊢
            exact (hw k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans (le_max_left _ _)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (le_max_right _ _)
          · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_Icc] at hk ⊢
            exact (hpc k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (le_max_right _ _)
        B_bd := fun _ _ _ _ _ _ _ _ _ _ => by simp [softChain, KB, hKBW] }
  -- Step 6: Invoke `exists_softEdgeCore` (`Charts/SoftEdgeChainCore.lean`)
  obtain ⟨C, hCδ, hCη, hCuc, _, _, _, _, hCchain⟩ := exists_softEdgeCore hcoord hlead huc_lb huc_ub
    ⟨cm, KD, KA, KB, N1, lt_min hcmW hcmPC, le_trans hKDW (le_max_left _ _), le_trans hKAW (le_max_left _ _), hKBW, hdef⟩
  refine ⟨C, hCη, hCuc, D, mu2, δ2, Cmu2, hδ2, hδ2_le0, hδ2_μ, hmu2_bd, hCδ.trans_le hδ_le2, Y, g0W, ?_⟩
  intro μ X N
  exact hCchain μ X N

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_softEdgeCore_of_coordC6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_softEdgeCore_of_coordC6

end FormalResearch.JacobiEigenvectors.Charts
