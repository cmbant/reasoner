module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.FamilyInputsMirror
public import FormalResearch.JacobiEigenvectors.Charts.PCForcing
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCorrector
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordInner
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZero

/-!
# Soft-edge core operations (`shrinkδ0`, `mono_set`, `FamilyInputs`, `SoftPCCoordC6Data.mirror`)

Provides the structural operations on `SoftEdgeCore` and `SoftPCCoordC6Data` needed for
mirror-equivariant core construction and `δ0`-first assembly:

* `SoftEdgeCore.shrinkδ0`: shrinks `C.δ0` to `0 < δ' ≤ C.δ0`, preserving all other data fields.
* `SoftEdgeCore.mono_set`: restricts the parameter set `P` to `P' ⊆ P`, preserving all data fields.
* `SoftEdgeCore.FamilyInputs.mono_set` / `raiseN0` and `SoftEdgeCore.Mirror.mono_set` / `raiseN0`.
* `exists_soft_geom_far` and `SoftEdgeCore.familyInputs_of_hyp`: constructs `C.FamilyInputs`
  from `IsCompact P`, `HypOn F P`, `EK F P 1 8`, and `C.δ0 ≤ δs / 2`.
* `SoftPCCoordC6Data.mirror`: reflects `D : SoftPCCoordC6Data F K η uc` to `mirrorFamily F`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.Engine
open FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.TheoremB

/-! ### Section 1: `SoftEdgeCore.shrinkδ0` and `SoftEdgeCore.mono_set` -/

namespace SoftEdgeCore

variable {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {P P' : Set Par}
  {m q : ℕ} {U V : ℝ → ℝ → ℝ} {Lm : ℝ → ℝ}

/-- Shrink the energy half-width `C.δ0` to `δ'` with `0 < δ' ≤ C.δ0`, keeping every other data field identical. -/
def shrinkδ0 (C : SoftEdgeCore F P m q U V Lm) {δ' : ℝ} (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ C.δ0) :
    SoftEdgeCore F P m q U V Lm :=
  have hle : ∀ {x : ℝ}, |x| ≤ δ' → |x| ≤ C.δ0 := fun h => h.trans hδ'_le
  { C with
    δ0 := δ'
    consts_pos := ⟨hδ'_pos, C.consts_pos.2⟩
    zeta_deriv := fun μ hμ α hα => C.zeta_deriv μ hμ α (hle hα)
    zeta_alpha := fun μ hμ α hα => C.zeta_alpha μ hμ α (hle hα)
    muS_bd := fun r hr μ hμ α hα => C.muS_bd r hr μ hμ α (hle hα)
    zeta_far := fun μ hμ α hα => C.zeta_far μ hμ α (hle hα)
    zeta_far_out := fun μ hμ α hα => C.zeta_far_out μ hμ α (hle hα)
    mu0_S0 := fun μ hμ X hX hsub => C.mu0_S0 μ hμ X hX (hsub.trans hδ'_le)
    Y_forb := fun μ hμ X hX => C.Y_forb μ hμ X (hle hX)
    matchF_soft := fun μ hμ X hX => C.matchF_soft μ hμ X (hle hX)
    shapeW := fun μ hμ X hX => C.shapeW μ hμ X (hle hX)
    validW := fun μ hμ X hX => C.validW μ hμ X (hle hX)
    A_bondW := fun μ hμ X hX => C.A_bondW μ hμ X (hle hX)
    Q_diagW := fun μ hμ X hX => C.Q_diagW μ hμ X (hle hX)
    dd_sqrtW := fun μ hμ X hX => C.dd_sqrtW μ hμ X (hle hX)
    omega_sqrtW := fun μ hμ X hX => C.omega_sqrtW μ hμ X (hle hX)
    wfW_eq := fun μ hμ X hX => C.wfW_eq μ hμ X (hle hX)
    theta_leW := fun μ hμ X hX => C.theta_leW μ hμ X (hle hX)
    W_defW := fun μ hμ X hX => C.W_defW μ hμ X (hle hX)
    M_defW := fun μ hμ X hX => C.M_defW μ hμ X (hle hX)
    patch1_eq := fun μ hμ X hX => C.patch1_eq μ hμ X (hle hX)
    shape := fun μ hμ X hX => C.shape μ hμ X (hle hX)
    switch_in := fun μ hμ X hX => C.switch_in μ hμ X (hle hX)
    valid := fun μ hμ X hX => C.valid μ hμ X (hle hX)
    A_bond := fun μ hμ X hX => C.A_bond μ hμ X (hle hX)
    Q_diag := fun μ hμ X hX => C.Q_diag μ hμ X (hle hX)
    shared_PC := fun μ hμ X hX => C.shared_PC μ hμ X (hle hX)
    d2_PC := fun μ hμ X hX => C.d2_PC μ hμ X (hle hX)
    wf2_eq := fun μ hμ X hX => C.wf2_eq μ hμ X (hle hX)
    wf3_eq := fun μ hμ X hX => C.wf3_eq μ hμ X (hle hX)
    W1_def := fun μ hμ X hX => C.W1_def μ hμ X (hle hX)
    M1_def := fun μ hμ X hX => C.M1_def μ hμ X (hle hX)
    W2_def := fun μ hμ X hX => C.W2_def μ hμ X (hle hX)
    W3_def := fun μ hμ X hX => C.W3_def μ hμ X (hle hX)
    M2_def := fun μ hμ X hX => C.M2_def μ hμ X (hle hX)
    theta_le := fun μ hμ X hX => C.theta_le μ hμ X (hle hX)
    corr_PC := fun μ hμ X hX => C.corr_PC μ hμ X (hle hX)
    zeta_sign_out := fun μ hμ α hα => C.zeta_sign_out μ hμ α (hle hα)
    mu0_slope := fun μ hμ α hα => C.mu0_slope μ hμ α (hle hα)
    delta0_small := by
      have h1 : 0 ≤ 2 * C.cZ ^ 2 * C.Cmu0 := by
        have := C.consts_pos.2.2.2.2.2.2.2
        have := lt_of_lt_of_le C.consts_pos5.1 C.consts_pos5.2
        positivity
      exact (mul_le_mul_of_nonneg_left hδ'_le h1).trans C.delta0_small
    lamL_cont := fun μ hμ N hN => (C.lamL_cont μ hμ N hN).mono (fun _ hX => hle hX)
    zeta_T := fun μ hμ α hα => C.zeta_T μ hμ α (hle hα)
    Y_le := by
      obtain ⟨CY, h⟩ := C.Y_le
      exact ⟨CY, fun μ hμ X hX => h μ hμ X (hle hX)⟩
    corr_leadW := by
      obtain ⟨cg, Cg, hcg, g0, h⟩ := C.corr_leadW
      exact ⟨cg, Cg, hcg, g0, fun μ hμ X hX => h μ hμ X (hle hX)⟩
    AA2_ratio := by
      obtain ⟨CAl, hCAl, h⟩ := C.AA2_ratio
      exact ⟨CAl, hCAl, fun μ hμ X hX => h μ hμ X (hle hX)⟩ }

/-- Restrict a `SoftEdgeCore` from `P` to a subset `P' ⊆ P`, keeping every data field identical. -/
def mono_set (C : SoftEdgeCore F P m q U V Lm) (hsub : P' ⊆ P) :
    SoftEdgeCore F P' m q U V Lm :=
  { C with
    uc_spec := fun μ hμ => C.uc_spec μ (hsub hμ)
    ucη_in := fun μ hμ => C.ucη_in μ (hsub hμ)
    zeta_deriv := fun μ hμ => C.zeta_deriv μ (hsub hμ)
    zeta_alpha := fun μ hμ => C.zeta_alpha μ (hsub hμ)
    muS_bd := fun r hr μ hμ => C.muS_bd r hr μ (hsub hμ)
    zeta_far := fun μ hμ => C.zeta_far μ (hsub hμ)
    zeta_far_out := fun μ hμ => C.zeta_far_out μ (hsub hμ)
    mu0_zero := fun μ hμ => C.mu0_zero μ (hsub hμ)
    mu0_deriv := fun μ hμ => C.mu0_deriv μ (hsub hμ)
    mu0_S0 := fun μ hμ => C.mu0_S0 μ (hsub hμ)
    Y_forb := fun μ hμ => C.Y_forb μ (hsub hμ)
    matchF_soft := fun μ hμ => C.matchF_soft μ (hsub hμ)
    shapeW := fun μ hμ => C.shapeW μ (hsub hμ)
    validW := fun μ hμ => C.validW μ (hsub hμ)
    A_bondW := fun μ hμ => C.A_bondW μ (hsub hμ)
    Q_diagW := fun μ hμ => C.Q_diagW μ (hsub hμ)
    dd_sqrtW := fun μ hμ => C.dd_sqrtW μ (hsub hμ)
    omega_sqrtW := fun μ hμ => C.omega_sqrtW μ (hsub hμ)
    wfW_eq := fun μ hμ => C.wfW_eq μ (hsub hμ)
    theta_leW := fun μ hμ => C.theta_leW μ (hsub hμ)
    W_defW := fun μ hμ => C.W_defW μ (hsub hμ)
    M_defW := fun μ hμ => C.M_defW μ (hsub hμ)
    patch1_eq := fun μ hμ => C.patch1_eq μ (hsub hμ)
    shape := fun μ hμ => C.shape μ (hsub hμ)
    switch_in := fun μ hμ => C.switch_in μ (hsub hμ)
    valid := fun μ hμ => C.valid μ (hsub hμ)
    A_bond := fun μ hμ => C.A_bond μ (hsub hμ)
    Q_diag := fun μ hμ => C.Q_diag μ (hsub hμ)
    shared_PC := fun μ hμ => C.shared_PC μ (hsub hμ)
    d2_PC := fun μ hμ => C.d2_PC μ (hsub hμ)
    wf2_eq := fun μ hμ => C.wf2_eq μ (hsub hμ)
    wf3_eq := fun μ hμ => C.wf3_eq μ (hsub hμ)
    W1_def := fun μ hμ => C.W1_def μ (hsub hμ)
    M1_def := fun μ hμ => C.M1_def μ (hsub hμ)
    W2_def := fun μ hμ => C.W2_def μ (hsub hμ)
    W3_def := fun μ hμ => C.W3_def μ (hsub hμ)
    M2_def := fun μ hμ => C.M2_def μ (hsub hμ)
    theta_le := fun μ hμ => C.theta_le μ (hsub hμ)
    corr_PC := fun μ hμ => C.corr_PC μ (hsub hμ)
    zeta_sign_out := fun μ hμ => C.zeta_sign_out μ (hsub hμ)
    mu0_slope := fun μ hμ => C.mu0_slope μ (hsub hμ)
    lamL_cont := fun μ hμ => C.lamL_cont μ (hsub hμ)
    zeta_T := fun μ hμ => C.zeta_T μ (hsub hμ)
    Y_le := by
      obtain ⟨CY, h⟩ := C.Y_le
      exact ⟨CY, fun μ hμ => h μ (hsub hμ)⟩
    corr_leadW := by
      obtain ⟨cg, Cg, hcg, g0, h⟩ := C.corr_leadW
      exact ⟨cg, Cg, hcg, g0, fun μ hμ => h μ (hsub hμ)⟩
    AA2_ratio := by
      obtain ⟨CAl, hCAl, h⟩ := C.AA2_ratio
      exact ⟨CAl, hCAl, fun μ hμ => h μ (hsub hμ)⟩ }

lemma FamilyInputs.mono_set {C : SoftEdgeCore F P m q U V Lm} (hL : C.FamilyInputs)
    (hP' : IsCompact P') (hsub : P' ⊆ P) :
    (C.mono_set hsub).FamilyInputs := by
  obtain ⟨⟨e, he, hreg⟩, ⟨g, hg, hG⟩, ⟨δs, hδs, hδ0, hgeom⟩⟩ := hL
  refine ⟨⟨e, he, ?_⟩, ⟨g, hg, fun μ hμ => hG μ (hsub hμ)⟩,
    ⟨δs, hδs, hδ0, fun μ hμ => hgeom μ (hsub hμ)⟩⟩
  refine ⟨hP', ⟨fun μ hμ => hreg.regG.1 μ (hsub hμ), fun i hi => (hreg.regG.2 i hi).mono (prod_mono hsub Subset.rfl)⟩,
    hreg.regB.mono (prod_mono hsub Subset.rfl), ?_⟩
  obtain ⟨C0, hC0⟩ := hreg.rem
  exact ⟨C0, fun μ hμ => hC0 μ (hsub hμ)⟩

lemma FamilyInputs.raiseN0 {C : SoftEdgeCore F P m q U V Lm} (hL : C.FamilyInputs) (N1 : ℕ) :
    (C.raiseN0 N1).FamilyInputs :=
  ⟨hL.reg, hL.G_lb, hL.geom⟩

lemma Mirror.mono_set {CL : SoftEdgeCore F P m q U V Lm}
    {CR : SoftEdgeCore (mirrorFamily F) P m q U V Lm}
    (hM : CL.Mirror CR) (hsub : P' ⊆ P) :
    (CL.mono_set hsub).Mirror (CR.mono_set hsub) :=
  ⟨fun p hp => hM.1 p (hsub hp), fun p hp => hM.2.1 p (hsub hp),
   fun r p hp => hM.2.2.1 r p (hsub hp), hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2⟩

lemma Mirror.raiseN0 {CL : SoftEdgeCore F P m q U V Lm}
    {CR : SoftEdgeCore (mirrorFamily F) P m q U V Lm}
    (hM : CL.Mirror CR) (N1 : ℕ) :
    (CL.raiseN0 N1).Mirror (CR.raiseN0 N1) :=
  ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
   by change max CR.N0 N1 = max CL.N0 N1; rw [hM.2.2.2.2.2]⟩

end SoftEdgeCore

/-! ### Section 2: `exists_soft_geom_far` and `SoftEdgeCore.familyInputs_of_hyp` -/

/-- Strict off-collar forbidden-region geometry (`Tfun < 0` and `0 < X - B₀` on all of `[0, L]`
with `η / 4 ≤ |u - uc μ|`) from `IsCompact K`, `HypOn F K`, and `PrincipalReg F K 2`. -/
lemma exists_soft_geom_far {Par : Type*} [TopologicalSpace Par] (F : SymbolFamily Par)
    {K : Set Par} (hK : IsCompact K) (hH : HypOn F K) (hR2 : PrincipalReg F K 2)
    {η : ℝ} (hη : 0 < η) (uc : Par → ℝ)
    (huc_spec : ∀ μ ∈ K, 0 < uc μ ∧ uc μ < F.L ∧ fPlus F.L (F.G 0 μ) (F.B 0 μ) (uc μ) = F.bandHi μ) :
    ∃ δs : ℝ, 0 < δs ∧ ∀ μ ∈ K, ∀ δ0' : ℝ, 0 < δ0' → δ0' ≤ δs → ∀ X : ℝ, |X - F.bandHi μ| ≤ δ0' →
      ∀ u ∈ Set.Icc 0 F.L, η / 4 ≤ |u - uc μ| →
        Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u := by
  obtain ⟨gstar, hHg⟩ := hH
  have huc_cont : ContinuousOn uc K := continuousOn_uc_of_hyp F ⟨gstar, hHg⟩ hR2 uc huc_spec
  have hG0c : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hR2.1.2 0 (by norm_num)
  have hB0c : ContinuousOn (fun p : Par × ℝ => F.B 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    simpa only [iteratedDerivWithin_zero] using hR2.2.2 0 (by norm_num)
  have hfP_cont : ContinuousOn (fun p : Par × ℝ => fPlus F.L (F.G 0 p.1) (F.B 0 p.1) p.2) (K ×ˢ Icc 0 F.L) := by
    unfold fPlus E0
    exact hB0c.add (continuousOn_const.mul
      (((continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)).mul hG0c).sqrt))
  obtain ⟨γ, hγ_pos, hgap⟩ := SoftUnif.gap_unif (f := fun μ u => fPlus F.L (F.G 0 μ) (F.B 0 μ) u)
    hK hfP_cont huc_cont
    (fun μ hμ => ⟨(huc_spec μ hμ).1.le, (huc_spec μ hμ).2.1.le⟩)
    (fun μ hμ u hu hle => by
      obtain ⟨uc', _, _, huniq, _⟩ := (hHg μ hμ).H3p
      have huc_eq : uc μ = uc' := (huniq (uc μ) ⟨(huc_spec μ hμ).1.le, (huc_spec μ hμ).2.1.le⟩).mp (huc_spec μ hμ).2.2
      have hbd : BddAbove (fPlus F.L (F.G 0 μ) (F.B 0 μ) '' Icc 0 F.L) :=
        (isCompact_Icc.image_of_continuousOn
          (hfP_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hμ, hv⟩))).bddAbove
      have hle2 : fPlus F.L (F.G 0 μ) (F.B 0 μ) u ≤ F.bandHi μ := le_csSup hbd ⟨u, hu, rfl⟩
      rw [(huc_spec μ hμ).2.2] at hle
      exact ((huniq u hu).mp (le_antisymm hle2 hle)).trans huc_eq.symm) (by positivity : 0 < η / 4)
  refine ⟨γ / 2, half_pos hγ_pos, fun μ hμ δ0' _ hδ0' X hX u hu hfar => ?_⟩
  have hgp := hgap μ hμ u hu hfar
  rw [(huc_spec μ hμ).2.2] at hgp
  have hX_lb : F.bandHi μ - γ / 2 ≤ X := by linarith [(abs_le.mp hX).1]
  have hf : fPlus F.L (F.G 0 μ) (F.B 0 μ) u = F.B 0 μ u + 2 * Real.sqrt (E0 F.L (F.G 0 μ) u) := rfl
  have hE0_nn : 0 ≤ E0 F.L (F.G 0 μ) u := by
    unfold E0
    have h1 : 0 ≤ u := hu.1
    have h2 : 0 ≤ F.L - u := sub_nonneg.mpr hu.2
    have h3 : 0 ≤ F.G 0 μ u := (lt_of_lt_of_le (hHg μ hμ).gstar_pos ((hHg μ hμ).G0_lb u hu)).le
    positivity
  have hXB : 2 * Real.sqrt (E0 F.L (F.G 0 μ) u) + γ / 2 ≤ X - F.B 0 μ u := by linarith
  have hsq : (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)) ^ 2 = 4 * E0 F.L (F.G 0 μ) u := by
    rw [mul_pow, Real.sq_sqrt hE0_nn]; norm_num
  have hsqrt_nn : 0 ≤ Real.sqrt (E0 F.L (F.G 0 μ) u) := Real.sqrt_nonneg _
  refine ⟨?_, by linarith⟩
  unfold Tfun; nlinarith

/-- Builds `C.FamilyInputs` from `IsCompact P`, `HypOn F P`, `EK F P 1 r`, and `C.δ0 ≤ δs / 2`. -/
lemma SoftEdgeCore.familyInputs_of_hyp {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par}
    {P : Set Par} {m q r : ℕ} {U V : ℝ → ℝ → ℝ} {Lm : ℝ → ℝ}
    (C : SoftEdgeCore F P m q U V Lm) (hK : IsCompact P) (hH : HypOn F P) (hEK : EK F P 1 r)
    {δs : ℝ} (hδs : 0 < δs) (hδ0 : C.δ0 ≤ δs / 2)
    (hgeom : ∀ μ ∈ P, ∀ δ0' : ℝ, 0 < δ0' → δ0' ≤ δs → ∀ X : ℝ, |X - F.bandHi μ| ≤ δ0' →
      ∀ u ∈ Set.Icc 0 F.L, C.η / 4 ≤ |u - C.uc μ| →
        Tfun F.L (F.G 0 μ) (F.B 0 μ) X u < 0 ∧ 0 < X - F.B 0 μ u) :
    C.FamilyInputs := by
  have hcore : CoreReg F P 2 := coreReg_of_EK hK hEK
  have hG_lb : ∃ g : ℝ, 0 < g ∧ ∀ μ ∈ P, ∀ u ∈ Set.Icc 0 F.L, g ≤ F.G 0 μ u := by
    rcases P.eq_empty_or_nonempty with rfl | ⟨μ0, hμ0⟩
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    obtain ⟨gstar, hHg⟩ := hH
    exact ⟨gstar, (hHg μ0 hμ0).gstar_pos, fun μ hμ u hu => (hHg μ hμ).G0_lb u hu⟩
  exact ⟨⟨2, by omega, hcore⟩, hG_lb, ⟨δs, hδs, hδ0, hgeom⟩⟩

/-! ### Section 3: Reflecting `SoftPCCoordC6Data` under `mirrorFamily` -/

lemma pcP0_mirror {Par : Type*} (F : SymbolFamily Par) (uc : Par → ℝ) (μ : Par) (x : ℝ) :
    pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ x = pcP0 F uc μ (-x) := by
  unfold pcP0 E0 mirrorFamily
  simp only
  congr 1
  have e : F.L - (F.L - uc μ + x) = uc μ + (-x) := by ring
  rw [e]; ring

/-- Reflects `SoftPCCoordC6Data F K η uc` to `mirrorFamily F` with reflected fold `L - uc`,
reflected coordinate `ζ_R(μ, α, x) = -ζ(μ, α, -x)`, and identical shift `μ₀` and constants. -/
def SoftPCCoordC6Data.mirror {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par}
    {K : Set Par} {η : ℝ} (hη : 0 < η) {uc : Par → ℝ} (D : SoftPCCoordC6Data F K η uc) :
    SoftPCCoordC6Data (mirrorFamily F) K η (fun μ => F.L - uc μ) where
  δ0 := D.δ0
  dm := D.dm
  dp := D.dp
  cZ := D.cZ
  Cmu := D.Cmu
  cz1 := D.cz1
  cmu0 := D.cmu0
  Cmu0 := D.Cmu0
  cT := D.cT
  ε := D.ε
  zeta := fun μ α x => -D.zeta μ α (-x)
  mu0 := D.mu0
  hδ0 := D.hδ0
  hdm := D.hdm
  hdmp := D.hdmp
  hcZ := D.hcZ
  hCmu := D.hCmu
  hcz1 := D.hcz1
  hcmu0 := D.hcmu0
  hCmu0 := D.hCmu0
  hcT := D.hcT
  hε := D.hε
  delta0_small := D.delta0_small
  uc_eps := fun μ hμ => ⟨by linarith [(D.uc_eps μ hμ).2], by change F.L - uc μ + 2 * η + D.ε < F.L; linarith [(D.uc_eps μ hμ).1]⟩
  zeta_deriv := fun μ hμ α hα x hx => by
    have hd : deriv (fun y => -D.zeta μ α (-y)) x = deriv (D.zeta μ α) (-x) := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    rw [hd]
    exact D.zeta_deriv μ hμ α hα (-x) (by rwa [abs_neg])
  zeta_alpha := fun μ hμ α hα => by
    simpa only [neg_zero, abs_neg] using D.zeta_alpha μ hμ α hα
  mu0_bd := D.mu0_bd
  zeta_far := fun μ hμ α hα x hx hfar => by
    rw [neg_sq]
    exact D.zeta_far μ hμ α hα (-x) (by rwa [abs_neg]) (by rwa [abs_neg])
  zeta_far_out := fun μ hμ α hα x hx h0 hL => by
    rw [neg_sq]
    exact D.zeta_far_out μ hμ α hα (-x) (by rwa [abs_neg]) (by dsimp [mirrorFamily] at hL; linarith) (by linarith)
  zeta_sign_out := fun μ hμ α hα x hfar h0 hL => by
    have hs := D.zeta_sign_out μ hμ α hα (-x) (by rwa [abs_neg]) (by dsimp [mirrorFamily] at hL; linarith) (by linarith)
    exact ⟨fun hlt => by linarith [hs.2 (by linarith)], fun hgt => by linarith [hs.1 (by linarith)]⟩
  mu0_zero := D.mu0_zero
  mu0_deriv := D.mu0_deriv
  mu0_slope := D.mu0_slope
  mu0_S0 := fun μ hμ X hX hsub => by
    rw [bandHi_mirror] at hX hsub ⊢
    rw [D.mu0_S0 μ hμ X hX hsub]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => Real.arccos ((X - F.B 0 μ u) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) u)))) F.L (a := (0 : ℝ)) (b := F.L)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 2; unfold E0 mirrorFamily; simp only; ring_nf
  zeta_T := fun μ hμ α hα x hx h0 hL hT => by
    rw [bandHi_mirror] at hT ⊢
    change Tfun F.L ((mirrorFamily F).G 0 μ) ((mirrorFamily F).B 0 μ) (F.bandHi μ - α) (F.L - uc μ + x) ≤ 0 at hT
    change D.cT * -Tfun F.L ((mirrorFamily F).G 0 μ) ((mirrorFamily F).B 0 μ) (F.bandHi μ - α) (F.L - uc μ + x) ≤ _
    rw [tfun_mirror] at hT ⊢
    have e : F.L - (F.L - uc μ + x) = uc μ + (-x) := by ring
    rw [e] at hT ⊢
    rw [neg_sq]
    exact D.zeta_T μ hμ α hα (-x) (by rwa [abs_neg]) (by dsimp [mirrorFamily] at hL; linarith) (by linarith) hT
  zeta_jet := by
    have hE_lt : -2 * η - D.ε < 2 * η + D.ε := by linarith [D.hε, hη]
    have hneg_J : JointC (K ×ˢ Icc (-D.δ0) D.δ0) (-2 * η - D.ε) (2 * η + D.ε) 6 (fun _ x => -x) :=
      (JointC.id hE_lt 6).neg hE_lt
    have hcomp := JointC.comp hE_lt hE_lt D.zeta_jet hneg_J
      (fun _ _ x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    exact hcomp.neg hE_lt
  mu0_cont := D.mu0_cont
  disp := fun μ hμ α hα x hx => by
    rw [bandHi_mirror]
    have hd : deriv (fun y => -D.zeta μ α (-y)) x = deriv (D.zeta μ α) (-x) := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    have hL : pcLanger0 (pcP0 (mirrorFamily F) (fun μ => F.L - uc μ) μ) (fun y => -D.zeta μ α (-y)) (D.mu0 μ α) x =
        pcLanger0 (pcP0 F uc μ) (D.zeta μ α) (D.mu0 μ α) (-x) := by
      unfold pcLanger0
      rw [pcP0_mirror, neg_sq, hd]
    rw [hL, D.disp μ hμ α hα (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    unfold mirrorFamily; simp only
    have e : F.L - (F.L - uc μ + x) = uc μ + (-x) := by ring
    rw [e]

end FormalResearch.JacobiEigenvectors.Charts
