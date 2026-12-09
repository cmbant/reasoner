module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSpin
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorCore

/-!
# Paper J, Phase III P4: the spin-chain bulk core (milestone M0a)

Source: `thm:cha-I` at `m = 1`; the sanity instance of `WeberCoordSpin.lean` (`G_h = 1`, `B_h = 0`, `L = 1`).

`spinFamily_bulkWeberCore` instantiates `exists_bulkWeberCore_unconditional` on the spin chain, on every bulk block
`[Jlo, Jhi] ⊆ [-1/2, 1/2]` (so on the collision-free block `[1/4, 1/2]` and on the collision-crossing block `[-1/2, 1/2]`) with
`c' = 1/2`, `c = 5/8`, `σ = 1/8`: the first `BulkWeberCore` of a concrete family.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA

/-- `(E_K)` for the spin chain (`G_h = 1`, `B_h = 0`): exact, with `Kidx = 0`. -/
lemma spin_EK : EK spinFamily (univ : Set Unit) 0 (regBudget 0) where
  budget := by simp
  reg := fun j hj => by
    obtain rfl : j = 0 := by omega
    exact ⟨spin_principalReg.1, spin_principalReg.2⟩
  rem := ⟨0, fun μ _ N s _ => by simp [spinFamily]⟩

/-- **M0a: the spin-chain bulk core at `m = 1`** (module docstring). -/
theorem spinFamily_bulkWeberCore {Jlo Jhi : ℝ} (hlo : -1 / 2 ≤ Jlo) (hJ : Jlo ≤ Jhi) (hhi : Jhi ≤ 1 / 2) :
    ∃ C : BulkWeberCore spinFamily (univ : Set Unit) Jlo Jhi 1 pcU pcV, C.Y = bulkWeberYExt spinFamily ∧
      C.c' = 1 / 2 ∧ C.c = 5 / 8 ∧ C.σ = 1 / 8 ∧
      ∀ μ X N, C.chain μ X N = weberChain spinFamily (5 / 8) (bulkWeberYExt spinFamily μ X) (bulkG0 spinFamily μ X)
        (weberPP spinFamily μ N) (weberQQ spinFamily μ N X) μ X N := by
  have hX : ∀ X ∈ Icc Jlo Jhi, -1 / 2 ≤ X ∧ X ≤ 1 / 2 := fun X hX => ⟨by linarith [hX.1], by linarith [hX.2]⟩
  have hband : ∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc Jlo Jhi, spinFamily.bandLo μ < X ∧ X < spinFamily.bandHi μ := by
    rintro ⟨⟩ _ X hXm
    rw [spin_bandLo, spin_bandHi]
    exact ⟨by linarith [(hX X hXm).1], by linarith [(hX X hXm).2]⟩
  have hgeom : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 5 / 8 ∧ 0 < (1 / 8 : ℝ) ∧ (5 / 8 : ℝ) + 1 / 8 < spinFamily.L :=
    ⟨by norm_num, by norm_num, by norm_num, by rw [spin_L]; norm_num⟩
  have hoverlap : ∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc Jlo Jhi,
      spinFamily.uMinus μ X + 1 / 8 ≤ 1 / 2 ∧ (5 / 8 : ℝ) + 1 / 8 < spinFamily.uPlus μ X := by
    rintro ⟨⟩ _ X hXm
    have h1 := hX X hXm
    have ⟨hum, hup⟩ := spin_uMinus_uPlus (X := X) (by linarith [h1.1]) (by linarith [h1.2])
    have hsq_ge : (3 / 4 : ℝ) ≤ Real.sqrt (1 - X ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [h1.1, h1.2])]; nlinarith [h1.1, h1.2]
    rw [hum, hup]
    exact ⟨by linarith, by linarith⟩
  have htheta : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ μ ∈ (univ : Set Unit), ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc (1 / 2 : ℝ) (5 / 8),
      |X - spinFamily.B 0 μ u| ≤ (1 - ε) * (2 * Real.sqrt (E0 spinFamily.L (spinFamily.G 0 μ) u)) := by
    refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    rintro ⟨⟩ _ X hXm u hu
    have h1 := hX X hXm
    have hE : (15 / 64 : ℝ) ≤ E0 spinFamily.L (spinFamily.G 0 ()) u := by
      rw [spin_E0]; nlinarith [hu.1, hu.2]
    have hs : (3 / 8 : ℝ) ≤ Real.sqrt (E0 spinFamily.L (spinFamily.G 0 ()) u) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hB : spinFamily.B 0 () u = 0 := rfl
    rw [hB, sub_zero, abs_le]
    constructor <;> nlinarith [h1.1, h1.2]
  obtain ⟨C, hY, -, hc', hcc, hσ, -, hch⟩ := exists_bulkWeberCore_unconditional (F := spinFamily) (K := univ)
    (Jlo := Jlo) (Jhi := Jhi) (c' := 1 / 2) (c := 5 / 8) (σ := 1 / 8) isCompact_univ spin_hypOn spin_principalReg hband hgeom
    hoverlap hJ htheta spin_EK
  exact ⟨C, hY, hc', hcc, hσ, hch⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_bulkWeberCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_bulkWeberCore

end FormalResearch.JacobiEigenvectors.Charts
