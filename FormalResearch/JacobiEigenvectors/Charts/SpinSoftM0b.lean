module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SpinSoftCore
public import FormalResearch.JacobiEigenvectors.Charts.SpinSoftHyp
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSpin
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordSoftC6
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeCoreOps

/-!
# Paper J, M0b (soft half): the spin-chain soft core, unconditionally

`Charts/SpinSoftCore.lean` proves the soft core of the frozen spin chain `spinFrozen` (and of `spinFamily` over `Unit`) from the coordinate
premise `SoftPCCoordC6`.  This module discharges that premise with `softPCCoordC6_of_reg`, whose only remaining inputs are
`PrincipalReg F K 11` (`IsSpinPrincipal.principalReg`, for constant principal symbols) and the window condition `2 η < 1/2` (`uc = 1/2`, `L = 1`),
so that `0 < η < 1/8` is the only hypothesis.

* `spinFrozen_principalReg`, `spinFamily_principalReg`: `PrincipalReg _ _ 11` for the spin chain on any `K`.
* `spinFrozen_softPCCoordC6`: `SoftPCCoordC6 spinFrozen (paramSet univ t0) η (fun _ => 1/2)` for `0 < η < 1/8`.
* `spinFrozen_softEdgeCore_uncond`, `spinFamily_softEdgeCore_uncond`: the cores of `SpinSoftCore.lean` with no coordinate premise.
* `spinFrozen_softEdgeCore_rowReg_uncond`: a core of `spinFrozen` with `FamilyInputs` and `SoftRowReg` of its charts, unconditionally.
  The core is `C0.shrinkδ0` of the core `C0` of `exists_softEdgeCore_of_coordC6`, with `N0` raised to the threshold of `softRowReg_of_core`,
  and its window `δ0` is shrunk below `min (η²/32) (1/4)` so that `spinFrozen_familyInputs` applies.  `shrinkδ0` keeps the chain, so the
  chain identity and the threshold of `softRowReg_of_core` transfer to the shrunk core.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB FormalResearch.JacobiEigenvectors.Engine

/-- Constant principal symbols (`L = 1`, `G_0 = 1`, `B_0 = 0`) give `PrincipalReg` of every order on every set. -/
lemma IsSpinPrincipal.principalReg {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} (hF : IsSpinPrincipal F)
    (K : Set Par) (r : ℕ) : PrincipalReg F K r := by
  unfold PrincipalReg
  have hG : F.G 0 = fun _ _ => (1 : ℝ) := funext fun μ => hF.G0_eq μ
  have hB : F.B 0 = fun _ _ => (0 : ℝ) := funext fun μ => hF.B0_eq μ
  rw [hG, hB, hF.L_eq]
  exact ⟨jetReg_const_fam K 1 r, jetReg_const_fam K 0 r⟩

/-- `PrincipalReg` of order `11` for the frozen spin chain on `paramSet univ t0`. -/
theorem spinFrozen_principalReg (t0 : ℝ) : PrincipalReg spinFrozen (paramSet (univ : Set Unit) t0) 11 :=
  spinFrozen_isSpinPrincipal.principalReg _ 11

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_principalReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_principalReg

/-- `PrincipalReg` of order `11` for the spin chain over `Unit` on `univ`. -/
theorem spinFamily_principalReg : PrincipalReg spinFamily (univ : Set Unit) 11 :=
  spinFamily_isSpinPrincipal.principalReg _ 11

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_principalReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_principalReg

/-- The coordinate premise `SoftPCCoordC6` of the frozen spin chain, from `0 < η < 1/8` alone: `softPCCoordC6_of_reg` with `uc = 1/2`,
`L = 1`, and `2η < 1/2`. -/
theorem spinFrozen_softPCCoordC6 (t0 : ℝ) {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) :
    SoftPCCoordC6 spinFrozen (paramSet (univ : Set Unit) t0) η (fun _ => 1 / 2) :=
  softPCCoordC6_of_reg spinFrozen (isCompact_univ.prod isCompact_Icc) (spinFrozen_isSpinPrincipal.hypOn _)
    (spinFrozen_principalReg t0) hη _ (spinFrozen_isSpinPrincipal.huc_spec _) (fun μ _ => by
      rw [spinFrozen_isSpinPrincipal.L_eq]
      constructor <;> linarith)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_softPCCoordC6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_softPCCoordC6

/-- **The soft core of the frozen spin chain with `SoftRowReg`, unconditionally** (`m = 1`, `q = 2`, `u_c = 1/2`, `0 < η < 1/8`).
Same conclusion as `spinFrozen_softEdgeCore`; the coordinate premise is discharged by `spinFrozen_softPCCoordC6`. -/
theorem spinFrozen_softEdgeCore_uncond (t0 : ℝ) {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) :
    ∃ C : SoftEdgeCore spinFrozen (paramSet (univ : Set Unit) t0) 1 2 pcU pcV (fun _ => 1),
      C.η = η ∧ C.uc = (fun _ => 1 / 2) ∧
      ∀ hL : C.FamilyInputs, ∀ (N0' : ℕ) (h : C.chartN0 hL ≤ N0'), SoftRowReg (SoftEdgeChart.ofCore C hL N0' h) :=
  spinFrozen_softEdgeCore t0 η hη (spinFrozen_softPCCoordC6 t0 hη hη')

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_softEdgeCore_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_softEdgeCore_uncond

/-- **The soft core of the spin chain over `Unit`, unconditionally** (`K = univ`, `m = 1`, `q = 2`, `u_c = 1/2`, `0 < η < 1/8`). -/
theorem spinFamily_softEdgeCore_uncond {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) :
    ∃ C : SoftEdgeCore spinFamily (univ : Set Unit) 1 2 pcU pcV (fun _ => 1), C.η = η ∧ C.uc = (fun _ => 1 / 2) :=
  spinFamily_softEdgeCore_of_coordC6 hη (softPCCoordC6_of_reg spinFamily isCompact_univ (spinFamily_isSpinPrincipal.hypOn _)
    spinFamily_principalReg hη _ (spinFamily_isSpinPrincipal.huc_spec _) (fun μ _ => by
      rw [spinFamily_isSpinPrincipal.L_eq]
      constructor <;> linarith))

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_softEdgeCore_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_softEdgeCore_uncond

/-- **A soft core of the frozen spin chain with `FamilyInputs` and `SoftRowReg`, unconditionally** (`m = 1`, `q = 2`, `u_c = 1/2`,
`0 < η < 1/8`).  The core `C` has `η` and `u_c = 1/2`, satisfies the standing `FamilyInputs` (for which the window `C.δ0` is shrunk
below `min (η²/32) (1/4)`), and its chart has `SoftRowReg` at every threshold `N0' ≥ C.chartN0 hL`. -/
theorem spinFrozen_softEdgeCore_rowReg_uncond (t0 : ℝ) {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) :
    ∃ C : SoftEdgeCore spinFrozen (paramSet (univ : Set Unit) t0) 1 2 pcU pcV (fun _ => 1),
      C.η = η ∧ C.uc = (fun _ => 1 / 2) ∧
      ∃ hL : C.FamilyInputs, ∀ (N0' : ℕ) (h : C.chartN0 hL ≤ N0'), SoftRowReg (SoftEdgeChart.ofCore C hL N0' h) := by
  have hK : IsCompact (paramSet (univ : Set Unit) t0) := isCompact_univ.prod isCompact_Icc
  have hH := spinFrozen_isSpinPrincipal.hypOn (paramSet (univ : Set Unit) t0)
  have hEK : EK spinFrozen (paramSet (univ : Set Unit) t0) 1 18 := spinFrozen_EK _ (by norm_num [regBudget])
  have huc := spinFrozen_isSpinPrincipal.huc_spec (paramSet (univ : Set Unit) t0)
  obtain ⟨C0, hC0η, hC0uc, D, mu2, δ2, Cmu2, hδ2, hδ2_le0, hδ2_μ, hmu2_bd, hC0δ, Yf, g0W, hch⟩ :=
    exists_softEdgeCore_of_coordC6 spinFrozen hK hH hEK hη (fun _ => 1 / 2) huc (spinFrozen_softPCCoordC6 t0 hη hη')
  obtain ⟨N2, hN2⟩ := softRowReg_of_core hK hH hEK hη (fun _ => 1 / 2) huc D hδ2 hδ2_le0 hδ2_μ hmu2_bd
  have hδ'_pos : 0 < min C0.δ0 (min (η ^ 2 / 32) (1 / 4)) :=
    lt_min C0.consts_pos.1 (lt_min (by positivity) (by norm_num))
  set C1 := (C0.shrinkδ0 hδ'_pos (min_le_left _ _)).raiseN0 N2 with hC1
  have hC1η : C1.η = η := hC0η
  have hC1uc : C1.uc = (fun _ => 1 / 2) := hC0uc
  have hC1δ0 : C1.δ0 = min C0.δ0 (min (η ^ 2 / 32) (1 / 4)) := rfl
  have hC1δ : C1.δ0 ≤ δ2 := by
    rw [hC1δ0]; exact (min_le_left _ _).trans hC0δ
  have hL : C1.FamilyInputs := by
    refine spinFrozen_familyInputs hK hη C1 hC1η hC1uc ?_ ?_
    · rw [hC1δ0]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [hC1δ0]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hN2C1 : N2 ≤ C1.N0 := le_max_right _ _
  exact ⟨C1, hC1η, hC1uc, hL, fun N0' h => hN2 C1 hC1δ Yf g0W hch hN2C1 hL N0' h⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_softEdgeCore_rowReg_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_softEdgeCore_rowReg_uncond

/-- Constant jets are `JetReg` of every order. -/
lemma spin_jetReg_const (c : ℝ) (r : ℕ) : JetReg (fun (_ : Unit) (_ : ℝ) => c) (univ : Set Unit) 1 r := by
  refine ⟨fun μ _ => contDiffOn_const, fun i _ => ?_⟩
  simp only [iteratedDerivWithin_const]
  exact continuousOn_const

/-- **Non-vacuity of the M1 hypotheses**: the spin chain satisfies `DM spinFamily univ 2` (with `spin_hypOn`, all
hypotheses of `thmB_m1`, `corFermions_m1`, `thmAii_m1`, `thbEntropy_m1` hold for `F = spinFamily`, `K = univ`, `Par = Unit`). -/
theorem spinFamily_DM2 : DM spinFamily (univ : Set Unit) 2 := by
  refine ⟨fun j hj => ⟨?_, ?_⟩, ⟨1, fun μ _ N s hs => ?_⟩⟩
  · exact spin_jetReg_const (if j = 0 then 1 else 0) _
  · exact spin_jetReg_const 0 _
  · have h0 : 0 ≤ spinFamily.step N := (FormalResearch.JB.stepSize_pos spinFamily.L_pos N).le
    simp [spinFamily] at h0 ⊢
    positivity

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_DM2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_DM2

end FormalResearch.JacobiEigenvectors.Charts
