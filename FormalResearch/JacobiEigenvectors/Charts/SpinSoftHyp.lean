module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSpin
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorSpin

/-!
# Paper J, M0b (soft half): the standing hypotheses of the frozen spin chain

The soft cores of `ChartCores` live on the frozen family `frozenFamily F Kidx` over the parameter space `Par × ℝ`
(`Setting/JacobiFamily.lean`).  For the spin chain `spinFamily` (`G_h = 1`, `B_h = 0`) the odd jets vanish, so
`spinFrozen := frozenFamily spinFamily 1 : SymbolFamily (Unit × ℝ)` has `G_0 = 1`, `B_0 = 0`, `L = 1`, `G_j = B_j = 0` (`j ≥ 1`)
and `G_h = 1`, `B_h = 0` (all independent of `t`).  This module proves, on every set `K ⊆ Unit × ℝ`, the standing hypotheses that
the soft core `exists_softEdgeCore_of_coordC6` consumes besides the coordinate premise: `HypOn`, `EK _ _ 1 r` (`r ≥ 18`, i.e.
`regBudget 1 ≤ r`), the fold specification `huc_spec` (`u_c = 1/2`, `X_s^+ = 1`) and `bandHi = 1`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-- The frozen spin chain `frozenFamily spinFamily 1` over `Unit × ℝ` (`Kidx = 1`, the case `m = 1`, `q = 2`). -/
def spinFrozen : SymbolFamily (Unit × ℝ) := frozenFamily spinFamily 1

/-- The principal symbols of the spin chain: `L = 1`, `G_0 = 1`, `B_0 = 0` (a family with these principal symbols has the
spin-chain geometry of (H1)-(H3), whatever the jets of higher order). -/
structure IsSpinPrincipal {Par : Type*} (F : SymbolFamily Par) : Prop where
  L_eq : F.L = 1
  G0_eq : ∀ μ, F.G 0 μ = fun _ => 1
  B0_eq : ∀ μ, F.B 0 μ = fun _ => 0

lemma spinFamily_isSpinPrincipal : IsSpinPrincipal spinFamily :=
  ⟨rfl, fun _ => by funext s; simp [spinFamily], fun _ => by funext s; simp [spinFamily]⟩

lemma spinFrozen_isSpinPrincipal : IsSpinPrincipal spinFrozen :=
  ⟨rfl, fun p => by funext s; simp [spinFrozen, frozenFamily, spinFamily],
    fun p => by funext s; simp [spinFrozen, frozenFamily, spinFamily]⟩

lemma spinFrozen_G_ne (i : ℕ) (hi : i ≠ 0) (p : Unit × ℝ) : spinFrozen.G i p = fun _ => 0 := by
  funext s; simp [spinFrozen, frozenFamily, spinFamily, hi]

lemma spinFrozen_B (i : ℕ) (p : Unit × ℝ) : spinFrozen.B i p = fun _ => 0 := by
  funext s; simp [spinFrozen, frozenFamily, spinFamily]

variable {Par : Type*} {F : SymbolFamily Par}

lemma IsSpinPrincipal.G0_spin (hF : IsSpinPrincipal F) (μ : Par) : F.G 0 μ = spinFamily.G 0 () := by
  rw [hF.G0_eq]; funext s; simp [spinFamily]

lemma IsSpinPrincipal.B0_spin (hF : IsSpinPrincipal F) (μ : Par) : F.B 0 μ = spinFamily.B 0 () := by
  rw [hF.B0_eq]; funext s; simp [spinFamily]

lemma IsSpinPrincipal.E0 (hF : IsSpinPrincipal F) (μ : Par) (u : ℝ) : E0 F.L (F.G 0 μ) u = u * (1 - u) := by
  rw [hF.G0_spin, hF.L_eq]; exact spin_E0 u

/-- `X_s^+ = 1`. -/
lemma IsSpinPrincipal.bandHi (hF : IsSpinPrincipal F) (μ : Par) : F.bandHi μ = 1 := by
  have h := spin_bandHi
  unfold SymbolFamily.bandHi at h ⊢
  rw [hF.G0_spin, hF.B0_spin, hF.L_eq]
  exact h

/-- (H1)-(H3), on every `K`. -/
lemma IsSpinPrincipal.hypOn (hF : IsSpinPrincipal F) (K : Set Par) : HypOn F K := by
  obtain ⟨g, hg⟩ := spin_hypOn
  refine ⟨g, fun μ _ => ?_⟩
  have h := hg () (mem_univ _)
  rw [hF.G0_spin, hF.B0_spin, hF.L_eq]
  exact h

/-- The fold is `u_c = 1/2` (`X_s^+ = 1 = f_+(1/2)`). -/
lemma IsSpinPrincipal.huc_spec (hF : IsSpinPrincipal F) (K : Set Par) :
    ∀ μ ∈ K, 0 < (fun _ : Par => (1 / 2 : ℝ)) μ ∧ (fun _ : Par => (1 / 2 : ℝ)) μ < F.L ∧
      fPlus F.L (F.G 0 μ) (F.B 0 μ) ((fun _ : Par => (1 / 2 : ℝ)) μ) = F.bandHi μ := by
  intro μ _
  refine ⟨by norm_num, by rw [hF.L_eq]; norm_num, ?_⟩
  rw [hF.bandHi, hF.B0_spin]
  unfold fPlus
  rw [hF.E0]
  have h : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
  simp only [spinFamily]
  rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num

/-- A constant family is `JetReg` of every order. -/
lemma jetReg_const_fam {Par : Type*} [TopologicalSpace Par] (K : Set Par) (c : ℝ) (r : ℕ) :
    JetReg (fun (_ : Par) (_ : ℝ) => c) K 1 r := by
  have hc : ∀ (k : ℕ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
      iteratedDerivWithin (k + 1) (fun _ : ℝ => c) (Icc (0 : ℝ) 1) x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [iteratedDerivWithin_one]
      exact (hasDerivWithinAt_const x _ c).derivWithin (uniqueDiffOn_Icc one_pos x hx)
    | succ m ih =>
      intro x hx
      rw [iteratedDerivWithin_succ]
      have hcongr : EqOn (iteratedDerivWithin (m + 1) (fun _ : ℝ => c) (Icc (0 : ℝ) 1)) (fun _ => 0) (Icc (0 : ℝ) 1) :=
        fun y hy => ih hy
      rw [derivWithin_congr hcongr (ih hx)]
      exact (hasDerivWithinAt_const x _ (0 : ℝ)).derivWithin (uniqueDiffOn_Icc one_pos x hx)
  refine ⟨fun _ _ => contDiffOn_const, fun i _ => ?_⟩
  cases i with
  | zero => simp only [iteratedDerivWithin_zero]; exact continuousOn_const
  | succ k => exact continuousOn_const.congr (fun p hp => hc k hp.2)

/-- `(E_1)` for the frozen spin chain with `r ≥ 18 = regBudget 1`: exact, remainder `0`. -/
lemma spinFrozen_EK (K : Set (Unit × ℝ)) {r : ℕ} (hr : regBudget (max (2 * 1 - 1) 0) ≤ r) : EK spinFrozen K 1 r where
  budget := hr
  reg := fun j hj => by
    have hG : spinFrozen.G (2 * j) = fun _ _ => (if j = 0 then 1 else 0 : ℝ) := by
      by_cases h0 : j = 0
      · subst h0; funext p s; rw [show 2 * 0 = 0 from rfl, spinFrozen_isSpinPrincipal.G0_eq]; simp
      · funext p s; rw [spinFrozen_G_ne _ (by omega) p]; simp [h0]
    rw [hG]
    have hB : spinFrozen.B (2 * j) = fun _ _ => (0 : ℝ) := by funext p s; rw [spinFrozen_B]
    rw [hB]
    exact ⟨jetReg_const_fam K _ _, jetReg_const_fam K _ _⟩
  rem := ⟨0, fun μ _ N s _ => by
    simp [spinFrozen, frozenFamily, spinFamily, Finset.sum_range_succ]⟩

/-- `(E_1)` for the (unfrozen) spin chain over `Unit`, `r ≥ 18`: exact, remainder `0`. -/
lemma spinFamily_EK_one (K : Set Unit) {r : ℕ} (hr : regBudget (max (2 * 1 - 1) 0) ≤ r) : EK spinFamily K 1 r where
  budget := hr
  reg := fun j hj => by
    have hG : spinFamily.G (2 * j) = fun _ _ => (if j = 0 then 1 else 0 : ℝ) := by
      funext p s; simp [spinFamily]
    rw [hG]
    have hB : spinFamily.B (2 * j) = fun _ _ => (0 : ℝ) := by funext p s; simp [spinFamily]
    rw [hB]
    exact ⟨jetReg_const_fam K _ _, jetReg_const_fam K _ _⟩
  rem := ⟨0, fun μ _ N s _ => by
    simp [spinFamily]⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFrozen_EK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFrozen_EK

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.IsSpinPrincipal.hypOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsSpinPrincipal.hypOn

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.IsSpinPrincipal.huc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsSpinPrincipal.huc_spec

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_EK_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_EK_one

end FormalResearch.JacobiEigenvectors.Charts
