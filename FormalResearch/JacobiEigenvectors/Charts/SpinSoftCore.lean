module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SpinSoftCoordC6
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftRowRegOfCore

/-!
# Paper J, M0b (soft half): the soft core of the spin chain at `m = 1`

`exists_softEdgeCore_of_coordC6` and `exists_softEdgeCore_of_coordC6_rowReg` (`m = 1`, `q = 2`) instantiated on the spin chain.  The rows-regular
version `softRowReg_of_core` is stated for families over `Par × ℝ`, which is where the cores of `SoftHalf` live (`frozenFamily F Kidx` on `paramSet K t0`);
for the spin chain this is `spinFrozen = frozenFamily spinFamily 1` over `Unit × ℝ` on `paramSet univ t0` (a compact set).  The core over `Unit`
itself (`spinFamily`, `K = univ`, no `SoftRowReg`) is `spinFamily_softEdgeCore_of_coordC6`.

All standing hypotheses (`HypOn`, `EK _ _ 1 r`, `huc_spec`) are discharged (`Charts/SpinSoftHyp.lean`); the only input is the coordinate premise
`SoftPCCoordC6`, in the elementary form `SpinZetaData η` of `Charts/SpinSoftCoordC6.lean` (the scalar Moser coordinate of the spin chain).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB FormalResearch.JacobiEigenvectors.Engine

/-- **The soft core of the frozen spin chain with `SoftRowReg`** (`m = 1`, `q = 2`, `u_c = 1/2`), from the coordinate premise.  Statement as
`exists_softEdgeCore_of_coordC6_rowReg`, with all other premises discharged. -/
theorem spinFrozen_softEdgeCore (t0 η : ℝ) (hη : 0 < η)
    (hPC : SoftPCCoordC6 spinFrozen (paramSet (univ : Set Unit) t0) η (fun _ => 1 / 2)) :
    ∃ C : SoftEdgeCore spinFrozen (paramSet (univ : Set Unit) t0) 1 2 pcU pcV (fun _ => 1),
      C.η = η ∧ C.uc = (fun _ => 1 / 2) ∧
      ∀ hL : C.FamilyInputs, ∀ (N0' : ℕ) (h : C.chartN0 hL ≤ N0'), SoftRowReg (SoftEdgeChart.ofCore C hL N0' h) :=
  exists_softEdgeCore_of_coordC6_rowReg (F := spinFrozen) (K := paramSet (univ : Set Unit) t0) (r := 18)
    (isCompact_univ.prod isCompact_Icc) (spinFrozen_isSpinPrincipal.hypOn _) (spinFrozen_EK _ (by norm_num [regBudget])) hη _
    (spinFrozen_isSpinPrincipal.huc_spec _) hPC

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_softEdgeCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_softEdgeCore

/-- **The soft core of the frozen spin chain with `SoftRowReg` from the scalar Moser coordinate `SpinZetaData`.** -/
theorem spinFrozen_softEdgeCore_of_spinZeta (t0 : ℝ) {η : ℝ} (hη : 0 < η) (D : SpinZetaData η) :
    ∃ C : SoftEdgeCore spinFrozen (paramSet (univ : Set Unit) t0) 1 2 pcU pcV (fun _ => 1),
      C.η = η ∧ C.uc = (fun _ => 1 / 2) ∧
      ∀ hL : C.FamilyInputs, ∀ (N0' : ℕ) (h : C.chartN0 hL ≤ N0'), SoftRowReg (SoftEdgeChart.ofCore C hL N0' h) :=
  spinFrozen_softEdgeCore t0 η hη (softPCCoordC6_of_spinZeta spinFrozen_isSpinPrincipal _ hη D)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_softEdgeCore_of_spinZeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_softEdgeCore_of_spinZeta

/-- **The soft core of the spin chain over `Unit`** (`K = univ`, `m = 1`, `q = 2`, `u_c = 1/2`; no `SoftRowReg`, which needs a family over `Par × ℝ`). -/
theorem spinFamily_softEdgeCore_of_coordC6 {η : ℝ} (hη : 0 < η)
    (hPC : SoftPCCoordC6 spinFamily (univ : Set Unit) η (fun _ => 1 / 2)) :
    ∃ C : SoftEdgeCore spinFamily (univ : Set Unit) 1 2 pcU pcV (fun _ => 1), C.η = η ∧ C.uc = (fun _ => 1 / 2) := by
  obtain ⟨C, h1, h2, -⟩ := exists_softEdgeCore_of_coordC6 (F := spinFamily) (K := (univ : Set Unit)) (r := 18)
    isCompact_univ (spinFamily_isSpinPrincipal.hypOn _) (spinFamily_EK_one _ (by norm_num [regBudget])) hη _
    (spinFamily_isSpinPrincipal.huc_spec _) hPC
  exact ⟨C, h1, h2⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_softEdgeCore_of_coordC6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_softEdgeCore_of_coordC6

/-- The soft core of the spin chain over `Unit` from the scalar Moser coordinate `SpinZetaData`. -/
theorem spinFamily_softEdgeCore_of_spinZeta {η : ℝ} (hη : 0 < η) (D : SpinZetaData η) :
    ∃ C : SoftEdgeCore spinFamily (univ : Set Unit) 1 2 pcU pcV (fun _ => 1), C.η = η ∧ C.uc = (fun _ => 1 / 2) :=
  spinFamily_softEdgeCore_of_coordC6 hη (softPCCoordC6_of_spinZeta spinFamily_isSpinPrincipal _ hη D)

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_softEdgeCore_of_spinZeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_softEdgeCore_of_spinZeta

/-- **`FamilyInputs` of a soft core of the frozen spin chain** (`reg`, `G_lb`, `geom`: elementary).  The only condition on the core is the smallness of
its window `C.δ0 ≤ min (η² / 32) (1/4)` (the collar geometry `T < 0` for `|u - 1/2| ≥ η/4` holds for `|X - 1| ≤ δs = min (η² / 16) (1/2)`,
and `FamilyInputs.geom` asks `C.δ0 ≤ δs / 2`).  `exists_softEdgeCore_of_coordC6` exports `C.δ0 ≤ D.δ0`, so the smallness is a choice of the
coordinate data's window. -/
theorem spinFrozen_familyInputs {P : Set (Unit × ℝ)} (hP : IsCompact P) {η : ℝ} (hη : 0 < η)
    (C : SoftEdgeCore spinFrozen P 1 2 pcU pcV (fun _ => 1)) (hCη : C.η = η) (hCuc : C.uc = fun _ => 1 / 2)
    (h1 : C.δ0 ≤ η ^ 2 / 32) (h2 : C.δ0 ≤ 1 / 4) : C.FamilyInputs := by
  have hF := spinFrozen_isSpinPrincipal
  refine ⟨⟨2, by norm_num, coreReg_of_EK hP (spinFrozen_EK P (r := 18) (by norm_num [regBudget]))⟩,
    ⟨1, one_pos, fun μ _ u _ => by simp [hF.G0_eq μ]⟩, ⟨min (η ^ 2 / 16) (1 / 2), lt_min (by positivity) (by norm_num), ?_, ?_⟩⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine le_min ?_ ?_ <;> nlinarith only [h1, h2]
  · intro μ _ δ' _ hδ' X hX u _ hu
    rw [hCη, hCuc] at hu
    simp only at hu
    have hδs1 : δ' ≤ η ^ 2 / 16 := hδ'.trans (min_le_left _ _)
    have hδs2 : δ' ≤ 1 / 2 := hδ'.trans (min_le_right _ _)
    rw [hF.bandHi] at hX
    have hX1 := abs_le.mp hX
    have hXlo : 1 - δ' ≤ X := by linarith [hX1.1]
    have hXpos : 0 < X := by linarith
    have hT : Tfun spinFrozen.L (spinFrozen.G 0 μ) (spinFrozen.B 0 μ) X u = 1 - X ^ 2 - (2 * u - 1) ^ 2 := by
      unfold Tfun; rw [hF.E0, hF.B0_eq]; ring
    have hsq : (η / 4) ^ 2 ≤ (u - 1 / 2) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg (u - 1 / 2), hu, abs_le.mp (le_refl |u - 1 / 2|)] : -|u - 1 / 2| ≤ η / 4) hu
      rw [sq_abs] at this; exact this
    refine ⟨?_, ?_⟩
    · rw [hT]
      nlinarith only [hsq, hXlo, hδs1, hδs2, hη]
    · rw [hF.B0_eq]; simpa using hXpos

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_familyInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_familyInputs

end FormalResearch.JacobiEigenvectors.Charts
