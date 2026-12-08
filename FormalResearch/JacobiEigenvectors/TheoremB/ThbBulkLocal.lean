module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbLocalDefect
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbBulkSeam

/-!
# Paper J, Theorem B, Track B: local residual for bulk blocks

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Section `sec:thb-proof` (*Local residual*,
bulk blocks).

Discharges the residual decomposition `hR`, the local residual bound `‖R0‖ ≤ C0 h^{m+1} (1 + ‖G‖)`, and
the splice bond bound `|a_r| ≤ Ca` of `thb_seams_bulk_of_charts` (`ThbBulkSeam.lean`) for a bulk block
`S ⊆ Fin (N + 1)` with comparison matrix `G i k = bulkColAt CL CR p (Xs k) N r i`.

## Named analytic input

* `BulkRowReg C`: the four chart-level regularity bounds for a `BulkWeberChart` that are not fields of
  `BulkWeberChart` itself (the `O(1)` bound on `P_h`, the `O(h)` row-step of `A`, the `O(1)` and `O(h)`
  row-step bounds on `Π_+`, and the `O(h^{m+2})` one-step row difference of `defectRow`).  All other
  hypotheses of `PieceRowReg` (`ladder`, `dd_sqrt`, `cas_lb`, `A_bd`, `B_bd`, `def_bd`) are extracted
  directly from `BulkWeberChart`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset Matrix FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.MatrixAnalysis FormalResearch.JB
open scoped Matrix.Norms.L2Operator

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Row-embedding and mirror-`Lop` helpers -/

section Helpers

/-- Norm of a matrix zero-padded outside an injective row map `f : Fin R → Fin (N + 1)` equals at most
the norm of the compressed `Fin R × κ` matrix. -/
lemma norm_zeroPadRows_le {N R : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : Fin R → Fin (N + 1)) (hf : Function.Injective f)
    (A : Matrix (Fin (N + 1)) κ ℝ) (B : Matrix (Fin R) κ ℝ)
    (hB : ∀ i k, A (f i) k = B i k)
    (h0 : ∀ j k, (∀ i, f i ≠ j) → A j k = 0) :
    ‖A‖ ≤ ‖B‖ := by
  set E : Matrix (Fin (N + 1)) (Fin R) ℝ := Matrix.of fun j i => if j = f i then (1 : ℝ) else 0
  have hE_norm : ‖E‖ ≤ 1 := by
    have hE_sub : E = (Matrix.diagonal (fun _ : Fin (N + 1) => (1 : ℝ))).submatrix id f := by
      ext j i; simp [E, Matrix.diagonal]
    rw [hE_sub]
    exact (norm_submatrix_le_of_injective _ _ _ Function.injective_id hf).trans
      (jop_norm_diagonal_le _ zero_le_one fun _ => by simp)
  have hA_eq : A = E * B := by
    ext j k
    simp only [Matrix.mul_apply, E, Matrix.of_apply]
    by_cases hex : ∃ i : Fin R, f i = j
    · obtain ⟨i0, rfl⟩ := hex
      rw [Finset.sum_eq_single i0]
      · simp [hB i0 k]
      · intro i _ hne
        have : f i0 ≠ f i := fun e => hne (hf e).symm
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · push Not at hex
      rw [h0 j k hex]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have : j ≠ f i := Ne.symm (hex i)
      simp [this]
  rw [hA_eq]
  calc ‖E * B‖ ≤ ‖E‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hE_norm (norm_nonneg _)
    _ = ‖B‖ := one_mul _

lemma mirror_diagQ_eq (F : SymbolFamily Par) (μ : Par) (N : ℕ) (X : ℝ) (n : ℤ) :
    (mirrorFamily F).diagQ μ N X ((N : ℤ) - n) = F.diagQ μ N X n := by
  unfold SymbolFamily.diagQ SymbolFamily.entryB mirrorFamily
  dsimp only
  have hL : F.step N * ((N : ℝ) + 1) = F.L := step_mul_succ F N
  have hu : F.L - uNode (F.step N) ((N : ℤ) - n) = uNode (F.step N) n := by
    unfold uNode; push_cast; linarith
  show X - F.Bh μ (F.step N) (F.L - uNode (F.step N) ((N : ℤ) - n)) = X - F.Bh μ (F.step N) (uNode (F.step N) n)
  rw [hu]

lemma mirror_bondA_eq (F : SymbolFamily Par) (μ : Par) (N : ℕ) (n : ℤ) :
    (mirrorFamily F).bondA μ N ((N : ℤ) - 1 - n) = F.bondA μ N n := by
  unfold SymbolFamily.bondA SymbolFamily.entryE mirrorFamily
  dsimp only
  have hL : F.step N * ((N : ℝ) + 1) = F.L := step_mul_succ F N
  have hs : sNode (F.step N) ((N : ℤ) - 1 - n) = F.L - sNode (F.step N) n := by
    unfold sNode; push_cast; linarith
  have hcond : (0 ≤ (N : ℤ) - 1 - n ∧ (N : ℤ) - 1 - n < (N : ℤ)) ↔ (0 ≤ n ∧ n < (N : ℤ)) := by omega
  show (if 0 ≤ (N : ℤ) - 1 - n ∧ (N : ℤ) - 1 - n < (N : ℤ) then
      Real.sqrt (sNode (F.step N) ((N : ℤ) - 1 - n) * (F.L - sNode (F.step N) ((N : ℤ) - 1 - n)) *
        F.Gh μ (F.step N) (F.L - sNode (F.step N) ((N : ℤ) - 1 - n))) else 0) =
    if 0 ≤ n ∧ n < (N : ℤ) then
      Real.sqrt (sNode (F.step N) n * (F.L - sNode (F.step N) n) * F.Gh μ (F.step N) (sNode (F.step N) n)) else 0
  by_cases hc : 0 ≤ n ∧ n < (N : ℤ)
  · have hc' : 0 ≤ (N : ℤ) - 1 - n ∧ (N : ℤ) - 1 - n < (N : ℤ) := hcond.mpr hc
    rw [if_pos hc', if_pos hc, hs, sub_sub_cancel]
    congr 1; ring
  · have hc' : ¬ (0 ≤ (N : ℤ) - 1 - n ∧ (N : ℤ) - 1 - n < (N : ℤ)) := fun h => hc (hcond.mp h)
    rw [if_neg hc', if_neg hc]

/-- Mirror symmetry of `Lop`: `Lop (F.bondA) (F.diagQ) (fun k => g (N - k)) n` equals
`Lop ((mirrorFamily F).bondA) ((mirrorFamily F).diagQ) g (N - n)`. -/
lemma Lop_mirror_seq {F : SymbolFamily Par} (μ : Par) (N : ℕ) (X : ℝ) (g : ℤ → ℝ) (n : ℤ) :
    Lop (F.bondA μ N) (F.diagQ μ N X) (fun k => g ((N : ℤ) - k)) n =
      Lop ((mirrorFamily F).bondA μ N) ((mirrorFamily F).diagQ μ N X) g ((N : ℤ) - n) := by
  unfold Lop
  have hQ := mirror_diagQ_eq F μ N X n
  have hA1 : (mirrorFamily F).bondA μ N ((N : ℤ) - n) = F.bondA μ N (n - 1) := by
    have := mirror_bondA_eq F μ N (n - 1)
    rw [show (N : ℤ) - 1 - (n - 1) = (N : ℤ) - n by ring] at this
    exact this
  have hA2 : (mirrorFamily F).bondA μ N ((N : ℤ) - n - 1) = F.bondA μ N n := by
    have := mirror_bondA_eq F μ N n
    rw [show (N : ℤ) - 1 - n = (N : ℤ) - n - 1 by ring] at this
    exact this
  have e1 : (N : ℤ) - (n + 1) = (N : ℤ) - n - 1 := by ring
  have e2 : (N : ℤ) - (n - 1) = (N : ℤ) - n + 1 := by ring
  dsimp only
  rw [hQ, hA1, hA2, e1, e2]
  ring

/-- `Lop` of a scalar multiple of a sequence. -/
lemma Lop_const_mul (A Q f : ℤ → ℝ) (c : ℝ) (n : ℤ) :
    Lop A Q (fun k => c * f k) n = c * Lop A Q f n := by
  unfold Lop; ring

/-- For a one-patch `BulkWeberChart`, `psiHatL` on `0 .. NR` agrees with `phi 0 1` and its `Lop`
is given by the exact defect identity `defectRow_0 * wf_0 + defectRow_1 * wf_1` at every `0 ≤ n ≤ NR`. -/
lemma bulk_Lop_psiHatL {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V)
    {p : Par × ℝ} (hp : p ∈ P) {X : ℝ} (hX : X ∈ Set.Icc Jlo Jhi) {N : ℕ} (hN : CL.N0 ≤ N)
    {n : ℤ} (hn0 : 0 ≤ n) (hnR : n ≤ (CL.chain p X N).NR) :
    Lop (Fz.bondA p N) (Fz.diagQ p N X) (CL.psiHatL p X N) n =
      defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1)
          ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1)
          (uNode (Fz.step N) n) (Fz.step N) 0 *
        (CL.chain p X N).wf 1 0 (uNode (Fz.step N) n) (Fz.step N) 0 +
      defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1)
          ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1)
          (uNode (Fz.step N) n) (Fz.step N) 1 *
        (CL.chain p X N).wf 1 0 (uNode (Fz.step N) n) (Fz.step N) 1 := by
  set D := CL.chain p X N
  set h := Fz.step N
  have hv := CL.valid p hp X hX N hN
  obtain ⟨hP, hs0, -, -, -⟩ := CL.shape p hp X hX N hN
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 D.P := Finset.mem_Icc.mpr ⟨le_rfl, by rw [show D.P = 1 from hP]⟩
  have hlad := hv.ladder 1 h1mem
  have hpsi : ∀ k : ℤ, CL.psiHatL p X N k = D.phi h 0 1 k := fun k => psiHat_one_eq D h k
  have hA_eq : ∀ k ∈ Finset.Icc (-1 : ℤ) D.NR,
      bondUp (D.dd 1) (D.pp 1) (uNode h k) h = Fz.bondA p N k := fun k hk => by
    have h1 := hv.A_eq 1 h1mem k hk
    have h2 := CL.A_bond p hp X hX N hN k hk
    rw [← h2, ← h1]; rfl
  have hQ_eq : ∀ k ∈ Finset.Icc (0 : ℤ) D.NR, D.qq 1 (uNode h k) h = Fz.diagQ p N X k := fun k hk => by
    have h1 := hv.Q_eq 1 h1mem k hk
    have h2 := CL.Q_diag p hp X hX N hN k hk
    rw [← h2, ← h1]; rfl
  have hLop_eq : Lop (Fz.bondA p N) (Fz.diagQ p N X) (CL.psiHatL p X N) n =
      siteLop (D.dd 1) (D.pp 1) (D.qq 1) (D.AA 1) (D.BB 1) (D.wf 1) 0 (uNode h n) h := by
    have hbridge := Lop_seq_eq_siteLop (D.dd 1) (D.pp 1) (D.qq 1) (D.AA 1) (D.BB 1) (D.wf 1) 0 (1 / 2) h n
    have hbridge' : siteLop (D.dd 1) (D.pp 1) (D.qq 1) (D.AA 1) (D.BB 1) (D.wf 1) 0 (uNode h n) h =
        Lop (fun k : ℤ => bondUp (D.dd 1) (D.pp 1) (uNode h k) h)
          (fun k : ℤ => D.qq 1 (uNode h k) h)
          (fun k : ℤ => dot (vrow (D.AA 1) (D.BB 1) (uNode h k) h) (D.wf 1 0 (uNode h k) h)) n :=
      hbridge.symm
    rw [hbridge']
    unfold Lop
    have hn_mem : n ∈ Finset.Icc (-1 : ℤ) D.NR := Finset.mem_Icc.mpr ⟨by omega, hnR⟩
    have hn1_mem : n - 1 ∈ Finset.Icc (-1 : ℤ) D.NR := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hn0_mem : n ∈ Finset.Icc (0 : ℤ) D.NR := Finset.mem_Icc.mpr ⟨hn0, hnR⟩
    rw [hpsi (n + 1), hpsi (n - 1), hpsi n]
    rw [← hA_eq n hn_mem, ← hA_eq (n - 1) hn1_mem, ← hQ_eq n hn0_mem]
    rfl
  rw [hLop_eq]
  by_cases hn_zero : n = 0
  · subst hn_zero
    have hu0 : uNode h 0 = (1 / 2 : ℝ) * h := by unfold uNode; simp
    exact defect_identity_hard hlad (D.AA 1) (D.BB 1) 0 (uNode h 0) h hv.h_pos hu0
      (hu0 ▸ hv.D_hard hs0) (hu0 ▸ hv.annih hs0)
  · exact defect_identity_interior hlad (D.AA 1) (D.BB 1) 0 (uNode h n) h hv.h_pos
      (isSitePos_uNode (by omega))

lemma bulk_psiHatL_eq_corr {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V)
    (p : Par × ℝ) (X : ℝ) (N : ℕ) (n : ℤ) :
    CL.psiHatL p X N n =
      (CL.chain p X N).AA 1 (uNode (Fz.step N) n) (Fz.step N) *
        (CL.chain p X N).wf 1 0 (uNode (Fz.step N) n) (Fz.step N) 0 +
      (Fz.step N * (CL.chain p X N).BB 1 (uNode (Fz.step N) n) (Fz.step N)) *
        (CL.chain p X N).wf 1 0 (uNode (Fz.step N) n) (Fz.step N) 1 := by
  have h1 : CL.psiHatL p X N n = (CL.chain p X N).phi (Fz.step N) 0 1 n := psiHat_one_eq _ _ _
  rw [h1]
  unfold LadderData.phi ladderSeq dot vrow uNode
  simp

end Helpers

/-! ### Named analytic input `BulkRowReg` and bulk local residual -/

section BulkLocal

/-- **Named analytic input `BulkRowReg`** (Paper J `thmB.tex`, *Local residual*, bulk charts):
the four chart-level regularity bounds for a `BulkWeberChart` not already in its structure:
`P_h` bounded, `A` has `O(h)` row step, `Π_+` bounded with `O(h)` row step, and `defectRow` has
`O(h^{m+2})` one-step row difference (which covers both the smooth `O(h^{m+1})` defect and any
`O(h^{m+2})` lattice remainder without differentiating the remainder).  No eigenvalue or eigenvector
appears here. -/
def BulkRowReg {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V) : Prop :=
  ∃ Cp CA1 CPi CD1 : ℝ, 0 < Cp ∧ 0 ≤ CA1 ∧ 0 ≤ CPi ∧ 0 ≤ CD1 ∧
    ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N : ℕ, CL.N0 ≤ N →
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR →
        |(CL.chain p X N).pp 1 (uNode (Fz.step N) n + Fz.step N / 2) (Fz.step N)| ≤ Cp) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR →
        |(CL.chain p X N).AA 1 (uNode (Fz.step N) (n + 1)) (Fz.step N) -
          (CL.chain p X N).AA 1 (uNode (Fz.step N) n) (Fz.step N)| ≤ CA1 * Fz.step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 1 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi) ∧
      (∀ n : ℤ, 0 ≤ n → n + 1 < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 1 (uNode (Fz.step N) (n + 1)) (Fz.step N) i j -
          (CL.chain p X N).PiP 1 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi * Fz.step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1)
            ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1)
            (uNode (Fz.step N) (n + 1)) (Fz.step N) α -
          defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1)
            ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1)
            (uNode (Fz.step N) n) (Fz.step N) α| ≤ CD1 * Fz.step N ^ (m + 2))

/-- Build `PieceRowReg` for a `BulkWeberChart` on rows `0 .. r` (`0 < r < NR`) from `BulkRowReg`. -/
lemma bulk_pieceRowReg {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V)
    {Cp CA1 CPi CD1 CgB : ℝ} (hCp : 0 < Cp) (_hCA1 : 0 ≤ CA1) (hCPi : 0 ≤ CPi) (hCD1 : 0 ≤ CD1) (hCgB : 0 ≤ CgB)
    (hB_bd : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CL.N0 ≤ N → ∀ n ∈ Finset.Icc (0 : ℤ) (CL.chain p X N).NR,
      |(CL.chain p X N).BB 1 (uNode (Fz.step N) n) (Fz.step N)| ≤ CgB)
    (hreg : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CL.N0 ≤ N →
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR →
        |(CL.chain p X N).pp 1 (uNode (Fz.step N) n + Fz.step N / 2) (Fz.step N)| ≤ Cp) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR →
        |(CL.chain p X N).AA 1 (uNode (Fz.step N) (n + 1)) (Fz.step N) -
          (CL.chain p X N).AA 1 (uNode (Fz.step N) n) (Fz.step N)| ≤ CA1 * Fz.step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 1 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi) ∧
      (∀ n : ℤ, 0 ≤ n → n + 1 < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 1 (uNode (Fz.step N) (n + 1)) (Fz.step N) i j -
          (CL.chain p X N).PiP 1 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi * Fz.step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1)
            ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1)
            (uNode (Fz.step N) (n + 1)) (Fz.step N) α -
          defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1)
            ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1)
            (uNode (Fz.step N) n) (Fz.step N) α| ≤ CD1 * Fz.step N ^ (m + 2)))
    {p : Par × ℝ} (hp : p ∈ P) {N : ℕ} (hN : CL.N0 ≤ N)
    {κ : Type*} (X : κ → ℝ) (hX : ∀ k, X k ∈ Set.Icc Jlo Jhi)
    {r : ℤ} (hr0 : 0 < r) (hrN : ∀ k, r < (CL.chain p (X k) N).NR) (hrL : uNode (Fz.step N) r ≤ Fz.L) :
    PieceRowReg (fun k => CL.chain p (X k) N) 1 (fun s _ => Real.sqrt s) (Fz.step N) m 0 r
      CL.cs.cm Cp (Real.sqrt Fz.L) (max CL.cs.KA CA1) CgB CPi CL.cs.KD CD1 := by
  have hh : 0 < Fz.step N := FormalResearch.JB.stepSize_pos Fz.L_pos N
  have hLpos : 0 < Fz.L := Fz.L_pos
  have hω : 0 < Real.sqrt Fz.L := Real.sqrt_pos.mpr hLpos
  have h1mem : ∀ k, (1 : ℕ) ∈ Finset.Icc 1 (CL.chain p (X k) N).P := fun k => by
    have hP := (CL.shape p hp (X k) (hX k) N hN).1
    exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hjj : ∀ k, (CL.chain p (X k) N).jj 0 = 0 ∧ (CL.chain p (X k) N).jj 1 = (CL.chain p (X k) N).NR - 1 := fun k => by
    have hv := CL.valid p hp (X k) (hX k) N hN
    have hP := (CL.shape p hp (X k) (hX k) N hN).1
    exact ⟨hv.jj0, by simpa [hP] using hv.jj_last⟩
  refine
    { hh := hh
      hlo_nonneg := le_rfl
      hspan := hr0
      hcm := CL.cs.cm_pos
      hCp := hCp
      hω := hω
      hCA := le_max_of_le_left CL.cs.KA_nonneg
      hCB := hCgB
      hCPi := hCPi
      hCD0 := CL.cs.KD_nonneg
      hCD1 := hCD1
      ladder := fun k => (CL.valid p hp (X k) (hX k) N hN).ladder 1 (h1mem k)
      dd_eq := fun k => by
        funext s h'; exact (CL.dd_sqrt p hp (X k) (hX k) N hN s h').1
      cas_lb := fun k n hn0 hnr => by
        have hv := CL.valid p hp (X k) (hX k) N hN
        have hnr' : n ≤ (CL.chain p (X k) N).jj 1 + 1 := by have := (hjj k).2; have := hrN k; omega
        have hmem : n ∈ Finset.Icc (max ((CL.chain p (X k) N).jj 0) 0) ((CL.chain p (X k) N).jj 1 + 1) := by
          rw [(hjj k).1]; exact Finset.mem_Icc.mpr ⟨by omega, hnr'⟩
        simpa [uNode] using hv.cas_lb 1 (h1mem k) n hmem
      pp_bd := fun k n hn0 hnr =>
        (hreg p hp (X k) (hX k) N hN).1 n hn0 (lt_trans hnr (hrN k))
      dd_up := fun n hn0 hnr => by
        unfold Dp uNode
        have hs_pos : 0 < ((n : ℝ) + 1 / 2) * Fz.step N + Fz.step N / 2 := by
          have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
          nlinarith
        have hs_le : ((n : ℝ) + 1 / 2) * Fz.step N + Fz.step N / 2 ≤ Fz.L := by
          have : ((n : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast (show n + 1 ≤ r by omega)
          unfold uNode at hrL; nlinarith
        exact ⟨Real.sqrt_pos.mpr hs_pos, Real.sqrt_le_sqrt hs_le⟩
      dd_dn_last := by
        unfold Dm uNode
        have hs_pos : 0 < ((r : ℝ) + 1 / 2) * Fz.step N - Fz.step N / 2 := by
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
          nlinarith
        have hs_le : ((r : ℝ) + 1 / 2) * Fz.step N - Fz.step N / 2 ≤ Fz.L := by
          unfold uNode at hrL; linarith
        exact ⟨Real.sqrt_pos.mpr hs_pos, Real.sqrt_le_sqrt hs_le⟩
      d2_ne := fun k n hn0 _ => by
        unfold Dp uNode
        rw [(CL.dd_sqrt p hp (X k) (hX k) N hN _ _).2]
        have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
        nlinarith
      A_bd := fun k n hn0 hnr => by
        have hv := CL.valid p hp (X k) (hX k) N hN
        have hmem : n ∈ Finset.Icc (max ((CL.chain p (X k) N).jj 0) 0) ((CL.chain p (X k) N).jj 1 + 1) := by
          rw [(hjj k).1, (hjj k).2]; have := hrN k; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (hv.A_bd 1 (h1mem k) n hmem).trans (le_max_left _ _)
      A_step := fun k n hn0 hnr =>
        ((hreg p hp (X k) (hX k) N hN).2.1 n hn0 (lt_trans hnr (hrN k))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
      B_bd := fun k n hn0 hnr =>
        hB_bd p hp (X k) (hX k) N hN n (Finset.mem_Icc.mpr ⟨hn0, hnr.trans (hrN k).le⟩)
      PiP_bd := fun k n hn0 hnr i j =>
        (hreg p hp (X k) (hX k) N hN).2.2.1 n hn0 (lt_trans hnr (hrN k)) i j
      PiP_step := fun k n hn0 hnr i j =>
        (hreg p hp (X k) (hX k) N hN).2.2.2.1 n hn0 (lt_trans hnr (hrN k)) i j
      def_bd := fun k n hn0 hnr α => by
        have hv := CL.valid p hp (X k) (hX k) N hN
        have hrho := CL.rho_one p hp (X k) (hX k) N hN n (Finset.mem_Icc.mpr ⟨hn0, hnr.trans (hrN k).le⟩)
        have hs0 := (CL.shape p hp (X k) (hX k) N hN).2.1
        have hlo : eqLo (CL.chain p (X k) N).s0 (CL.chain p (X k) N).jj 1 = 0 := by
          unfold eqLo; simp [hs0]
        have hmem : n ∈ Finset.Icc (eqLo (CL.chain p (X k) N).s0 (CL.chain p (X k) N).jj 1)
            ((CL.chain p (X k) N).jj 1) := by
          rw [hlo, (hjj k).2]; have := hrN k; exact Finset.mem_Icc.mpr ⟨hn0, by omega⟩
        fin_cases α
        · simpa [uNode, hrho.1] using hv.defect0 1 (h1mem k) n hmem
        · simpa [uNode, hrho.2] using hv.defect1 1 (h1mem k) n hmem
      def_step := fun k n hn0 hnr α =>
        (hreg p hp (X k) (hX k) N hN).2.2.2.2 n hn0 (lt_trans hnr (hrN k)) α }

/-- Half-block bound for a `BulkWeberChart` on rows embedded via `f : Fin (r_nat + 1) → Fin (N + 1)`:
if `A (f i) k = s k * Lop (CL.psiHatL) i`, `A j k = 0` off `range f`, and `G (f i) k = s k * CL.psiHatL i`,
then `‖A‖ ≤ (KD + L * CD1) * glueConst ... * h^{m+1} * ‖G‖`. -/
lemma bulk_half_residual_le {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V)
    {Cp CA1 CPi CD1 CgB : ℝ} {p : Par × ℝ} (hp : p ∈ P) {N : ℕ} (hN : CL.N0 ≤ N)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (X : κ → ℝ) (hX : ∀ k, X k ∈ Set.Icc Jlo Jhi)
    {r_nat : ℕ} (hr_pos : 0 < r_nat) (hrN : ∀ k, (r_nat : ℤ) < (CL.chain p (X k) N).NR)
    (hh1 : Fz.step N ≤ 1) (hr_le_N : r_nat ≤ N)
    (hreg_piece : PieceRowReg (fun k => CL.chain p (X k) N) 1 (fun s _ => Real.sqrt s) (Fz.step N) m 0 (r_nat : ℤ)
      CL.cs.cm Cp (Real.sqrt Fz.L) (max CL.cs.KA CA1) CgB CPi CL.cs.KD CD1)
    (s : κ → ℝ) (f : Fin (r_nat + 1) → Fin (N + 1)) (hf : Function.Injective f)
    (A G : Matrix (Fin (N + 1)) κ ℝ)
    (hA_on : ∀ i k, A (f i) k = s k * Lop (Fz.bondA p N) (Fz.diagQ p N (X k)) (CL.psiHatL p (X k) N) (i : ℤ))
    (hA_off : ∀ j k, (∀ i, f i ≠ j) → A j k = 0)
    (hG_on : ∀ i k, G (f i) k = s k * CL.psiHatL p (X k) N (i : ℤ)) :
    ‖A‖ ≤ (CL.cs.KD + Fz.L * CD1) *
      glueConst Fz.L CL.cs.cm Cp (Real.sqrt Fz.L) (max CL.cs.KA CA1) CgB CPi *
      Fz.step N ^ (m + 1) * ‖G‖ := by
  have hh : 0 < Fz.step N := hreg_piece.hh
  have hLpos : 0 < Fz.L := Fz.L_pos
  have hLmul : Fz.step N * ((N : ℝ) + 1) = Fz.L := step_mul_succ Fz N
  have hr_span : (((r_nat : ℤ) - 0 : ℤ) : ℝ) * Fz.step N ≤ Fz.L := by
    rw [sub_zero]; push_cast
    have h1 : (r_nat : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show r_nat ≤ N + 1 by omega)
    nlinarith [hLmul, hh]
  have hloc := local_defect_piece_bound hreg_piece hh1 hr_span hLpos.le s
  dsimp only at hloc
  have hR_eq : ((r_nat : ℤ) - 0).toNat + 1 = r_nat + 1 := by omega
  let f' : Fin (((r_nat : ℤ) - 0).toNat + 1) → Fin (N + 1) := fun i => f (i.cast hR_eq)
  have hf'_inj : Function.Injective f' := hf.comp (finCongr hR_eq).injective
  have hA_le : ‖A‖ ≤ ‖Matrix.of fun (i : Fin (((r_nat : ℤ) - 0).toNat + 1)) (k : κ) =>
      defectRow ((CL.chain p (X k) N).pp 1) ((CL.chain p (X k) N).qq 1)
        ((CL.chain p (X k) N).AA 1) ((CL.chain p (X k) N).BB 1)
        ((CL.chain p (X k) N).PiP 1) ((CL.chain p (X k) N).PiM 1)
        (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 0 *
        (s k * (CL.chain p (X k) N).wf 1 0 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 0) +
      defectRow ((CL.chain p (X k) N).pp 1) ((CL.chain p (X k) N).qq 1)
        ((CL.chain p (X k) N).AA 1) ((CL.chain p (X k) N).BB 1)
        ((CL.chain p (X k) N).PiP 1) ((CL.chain p (X k) N).PiM 1)
        (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 1 *
        (s k * (CL.chain p (X k) N).wf 1 0 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 1)‖ := by
    refine norm_zeroPadRows_le f' hf'_inj A _ (fun i k => ?_) (fun j k hno => ?_)
    · simp only [f', Matrix.of_apply, zero_add]
      rw [hA_on (i.cast hR_eq) k]
      have hcast : ((i.cast hR_eq : Fin (r_nat + 1)) : ℤ) = (i : ℤ) := rfl
      rw [hcast, bulk_Lop_psiHatL CL hp (hX k) hN (by positivity)
        (by have := hrN k; have := i.isLt; omega)]
      ring
    · exact hA_off j k fun i => hno (i.cast hR_eq.symm)
  have hF_le : ‖Matrix.of fun (i : Fin (((r_nat : ℤ) - 0).toNat + 1)) (k : κ) =>
      (CL.chain p (X k) N).AA 1 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) *
        (s k * (CL.chain p (X k) N).wf 1 0 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 0) +
      Fz.step N * (CL.chain p (X k) N).BB 1 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) *
        (s k * (CL.chain p (X k) N).wf 1 0 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 1)‖ ≤ ‖G‖ := by
    have hsub : (Matrix.of fun (i : Fin (((r_nat : ℤ) - 0).toNat + 1)) (k : κ) =>
        (CL.chain p (X k) N).AA 1 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) *
          (s k * (CL.chain p (X k) N).wf 1 0 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 0) +
        Fz.step N * (CL.chain p (X k) N).BB 1 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) *
          (s k * (CL.chain p (X k) N).wf 1 0 (uNode (Fz.step N) (0 + (i : ℤ))) (Fz.step N) 1)) =
        G.submatrix f' id := by
      ext i k
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, f', zero_add]
      rw [hG_on (i.cast hR_eq) k]
      have hcast : ((i.cast hR_eq : Fin (r_nat + 1)) : ℤ) = (i : ℤ) := rfl
      rw [hcast, bulk_psiHatL_eq_corr CL p (X k) N (i : ℤ)]
      ring
    rw [hsub]
    exact norm_submatrix_le_of_injective G f' id hf'_inj Function.injective_id
  have hCnn : 0 ≤ (CL.cs.KD + Fz.L * CD1) *
      glueConst Fz.L CL.cs.cm Cp (Real.sqrt Fz.L) (max CL.cs.KA CA1) CgB CPi :=
    mul_nonneg (add_nonneg hreg_piece.hCD0 (mul_nonneg hLpos.le hreg_piece.hCD1))
      (glueConst_nonneg hLpos.le hreg_piece.hcm hreg_piece.hCp hreg_piece.hω
        hreg_piece.hCA hreg_piece.hCB hreg_piece.hCPi)
  calc ‖A‖ ≤ _ := hA_le
    _ ≤ _ := hloc
    _ ≤ _ := mul_le_mul_of_nonneg_left hF_le (mul_nonneg hCnn (pow_nonneg hh.le _))

/-- Bond bound `|Fz.bondA p N r| ≤ Cp * √L` from `BulkRowReg`'s `pp` bound. -/
lemma bulk_bond_le {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V) {Cp : ℝ} (hCp : 0 < Cp)
    (hpp_bd : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CL.N0 ≤ N →
      ∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR →
        |(CL.chain p X N).pp 1 (uNode (Fz.step N) n + Fz.step N / 2) (Fz.step N)| ≤ Cp)
    {p : Par × ℝ} (hp : p ∈ P) {N : ℕ} (hN : CL.N0 ≤ N) {r : Fin N}
    (hur1_le : uNode (Fz.step N) ((r : ℤ) + 1) ≤ CL.c) :
    |Fz.bondA p N (r : ℤ)| ≤ Cp * Real.sqrt Fz.L := by
  have hh : 0 < Fz.step N := FormalResearch.JB.stepSize_pos Fz.L_pos N
  have hcL : CL.c < Fz.L := by linarith [CL.consts_pos.2.2.2.1, CL.consts_pos.2.2.1]
  have hJ : Jlo ∈ Set.Icc Jlo Jhi := ⟨le_rfl, CL.consts_pos.2.2.2.2.2.2.2.2.2⟩
  have hshape := CL.shape p hp Jlo hJ N hN
  have hr_lt_NR0 : (r : ℤ) < (CL.chain p Jlo N).NR := by
    have hlt : uNode (Fz.step N) ((r : ℤ) + 1) < uNode (Fz.step N) ((CL.chain p Jlo N).NR + 1) :=
      lt_of_le_of_lt hur1_le hshape.2.2.2.2
    unfold uNode at hlt; push_cast at hlt
    have hcast : ((r : ℤ) : ℝ) + 1 < ((CL.chain p Jlo N).NR : ℝ) + 1 := by push_cast; nlinarith [hlt, hh]
    have : (r : ℤ) + 1 < (CL.chain p Jlo N).NR + 1 := by exact_mod_cast hcast
    omega
  have hv := CL.valid p hp Jlo hJ N hN
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (CL.chain p Jlo N).P :=
    Finset.mem_Icc.mpr ⟨le_rfl, by rw [hshape.1]⟩
  have hrmem : (r : ℤ) ∈ Finset.Icc (-1 : ℤ) (CL.chain p Jlo N).NR := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hAeq : Fz.bondA p N (r : ℤ) =
      (CL.chain p Jlo N).pp 1 (uNode (Fz.step N) (r : ℤ) + Fz.step N / 2) (Fz.step N) *
        Real.sqrt (uNode (Fz.step N) (r : ℤ) + Fz.step N / 2) := by
    rw [← CL.A_bond p hp Jlo hJ N hN (r : ℤ) hrmem, ← hv.A_eq 1 h1mem (r : ℤ) hrmem]
    unfold ladderA bondUp Dp uNode
    rw [(CL.dd_sqrt p hp Jlo hJ N hN _ _).1]
  rw [hAeq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpp := hpp_bd p hp Jlo hJ N hN (r : ℤ) (by omega) hr_lt_NR0
  have hsq : Real.sqrt (uNode (Fz.step N) (r : ℤ) + Fz.step N / 2) ≤ Real.sqrt Fz.L := by
    apply Real.sqrt_le_sqrt
    have : uNode (Fz.step N) (r : ℤ) + Fz.step N / 2 ≤ uNode (Fz.step N) ((r : ℤ) + 1) := by
      unfold uNode; push_cast; linarith
    linarith
  exact mul_le_mul hpp hsq (Real.sqrt_nonneg _) hCp.le

/-- Pointwise version of `bulk_local_residual` for fixed `(p, N, Xs, S, r)`. -/
lemma bulk_local_residual_at {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V)
    (CR : BulkWeberChart (mirrorFamily Fz) P Jlo Jhi m U V)
    (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c)
    {CpL CA1L CPiL CD1L CgL0 CpR CA1R CPiR CD1R CgR0 : ℝ}
    (hCpL : 0 < CpL) (hCA1L : 0 ≤ CA1L) (hCPiL : 0 ≤ CPiL) (hCD1L : 0 ≤ CD1L) (hCgL0 : 0 ≤ CgL0)
    (hCpR : 0 < CpR) (hCA1R : 0 ≤ CA1R) (hCPiR : 0 ≤ CPiR) (hCD1R : 0 ≤ CD1R) (hCgR0 : 0 ≤ CgR0)
    (hBL : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CL.N0 ≤ N → ∀ n ∈ Finset.Icc (0 : ℤ) (CL.chain p X N).NR,
      |(CL.chain p X N).BB 1 (uNode (Fz.step N) n) (Fz.step N)| ≤ CgL0)
    (hBR : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CR.N0 ≤ N → ∀ n ∈ Finset.Icc (0 : ℤ) (CR.chain p X N).NR,
      |(CR.chain p X N).BB 1 (uNode ((mirrorFamily Fz).step N) n) ((mirrorFamily Fz).step N)| ≤ CgR0)
    (HregL : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CL.N0 ≤ N →
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → |(CL.chain p X N).pp 1 (uNode (Fz.step N) n + Fz.step N / 2) (Fz.step N)| ≤ CpL) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → |(CL.chain p X N).AA 1 (uNode (Fz.step N) (n + 1)) (Fz.step N) - (CL.chain p X N).AA 1 (uNode (Fz.step N) n) (Fz.step N)| ≤ CA1L * Fz.step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → ∀ i j : Fin 2, |(CL.chain p X N).PiP 1 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPiL) ∧
      (∀ n : ℤ, 0 ≤ n → n + 1 < (CL.chain p X N).NR → ∀ i j : Fin 2, |(CL.chain p X N).PiP 1 (uNode (Fz.step N) (n + 1)) (Fz.step N) i j - (CL.chain p X N).PiP 1 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPiL * Fz.step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CL.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1) ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1) (uNode (Fz.step N) (n + 1)) (Fz.step N) α -
          defectRow ((CL.chain p X N).pp 1) ((CL.chain p X N).qq 1) ((CL.chain p X N).AA 1) ((CL.chain p X N).BB 1) ((CL.chain p X N).PiP 1) ((CL.chain p X N).PiM 1) (uNode (Fz.step N) n) (Fz.step N) α| ≤ CD1L * Fz.step N ^ (m + 2)))
    (HregR : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CR.N0 ≤ N →
      (∀ n : ℤ, 0 ≤ n → n < (CR.chain p X N).NR → |(CR.chain p X N).pp 1 (uNode ((mirrorFamily Fz).step N) n + (mirrorFamily Fz).step N / 2) ((mirrorFamily Fz).step N)| ≤ CpR) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CR.chain p X N).NR → |(CR.chain p X N).AA 1 (uNode ((mirrorFamily Fz).step N) (n + 1)) ((mirrorFamily Fz).step N) - (CR.chain p X N).AA 1 (uNode ((mirrorFamily Fz).step N) n) ((mirrorFamily Fz).step N)| ≤ CA1R * (mirrorFamily Fz).step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CR.chain p X N).NR → ∀ i j : Fin 2, |(CR.chain p X N).PiP 1 (uNode ((mirrorFamily Fz).step N) n) ((mirrorFamily Fz).step N) i j| ≤ CPiR) ∧
      (∀ n : ℤ, 0 ≤ n → n + 1 < (CR.chain p X N).NR → ∀ i j : Fin 2, |(CR.chain p X N).PiP 1 (uNode ((mirrorFamily Fz).step N) (n + 1)) ((mirrorFamily Fz).step N) i j - (CR.chain p X N).PiP 1 (uNode ((mirrorFamily Fz).step N) n) ((mirrorFamily Fz).step N) i j| ≤ CPiR * (mirrorFamily Fz).step N) ∧
      (∀ n : ℤ, 0 ≤ n → n < (CR.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CR.chain p X N).pp 1) ((CR.chain p X N).qq 1) ((CR.chain p X N).AA 1) ((CR.chain p X N).BB 1) ((CR.chain p X N).PiP 1) ((CR.chain p X N).PiM 1) (uNode ((mirrorFamily Fz).step N) (n + 1)) ((mirrorFamily Fz).step N) α -
          defectRow ((CR.chain p X N).pp 1) ((CR.chain p X N).qq 1) ((CR.chain p X N).AA 1) ((CR.chain p X N).BB 1) ((CR.chain p X N).PiP 1) ((CR.chain p X N).PiM 1) (uNode ((mirrorFamily Fz).step N) n) ((mirrorFamily Fz).step N) α| ≤ CD1R * (mirrorFamily Fz).step N ^ (m + 2)))
    {p : Par × ℝ} (hp : p ∈ P) {N : ℕ} (hN : max CL.N0 CR.N0 ≤ N)
    (hstep : Fz.step N ≤ min 1 (min CL.c' (Fz.L - CL.c)))
    (Xs : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) (hS : ∀ k ∈ S, Xs k ∈ Set.Icc Jlo Jhi)
    (r : Fin N) (hr : ((r : ℕ) : ℤ) ∈ bulkWindow CL N ∧ ((r : ℕ) : ℤ) + 1 ∈ bulkWindow CL N) :
    let G : Matrix (Fin (N + 1)) S ℝ :=
      Matrix.of fun i k => bulkColAt CL CR p (Xs k.1) N ((r : ℕ) : ℤ) (i : ℤ)
    let CL_c := (CL.cs.KD + Fz.L * CD1L) *
      glueConst Fz.L CL.cs.cm CpL (Real.sqrt Fz.L) (max CL.cs.KA CA1L) CgL0 CPiL
    let CR_c := (CR.cs.KD + Fz.L * CD1R) *
      glueConst Fz.L CR.cs.cm CpR (Real.sqrt Fz.L) (max CR.cs.KA CA1R) CgR0 CPiR
    ∃ R0 : Matrix (Fin (N + 1)) S ℝ,
      Fz.jacobiMat p N * G - G * Matrix.diagonal (fun k : S => Xs k.1) =
        R0 + seamMat r (Fz.bondA p N (r : ℤ))
          (fun k : S => bulkSeamD CL CR p (Xs k.1) N ((r : ℕ) : ℤ))
          (fun k : S => bulkSeamD CL CR p (Xs k.1) N (((r : ℕ) : ℤ) + 1)) ∧
      ‖R0‖ ≤ (CL_c + CR_c) * Fz.step N ^ (m + 1) * (1 + ‖G‖) ∧
      |Fz.bondA p N (r : ℤ)| ≤ CpL * Real.sqrt Fz.L := by
  intro G CL_const CR_const
  obtain ⟨hr_win, hr1_win⟩ := hr
  have hLpos : 0 < Fz.L := Fz.L_pos
  have hcL : CL.c < Fz.L := by linarith [CL.consts_pos.2.2.2.1, CL.consts_pos.2.2.1]
  have hCL_nn : 0 ≤ CL_const := mul_nonneg (add_nonneg CL.cs.KD_nonneg (mul_nonneg hLpos.le hCD1L))
    (glueConst_nonneg hLpos.le CL.cs.cm_pos hCpL (Real.sqrt_pos.mpr hLpos)
      (le_max_of_le_left CL.cs.KA_nonneg) hCgL0 hCPiL)
  have hCR_nn : 0 ≤ CR_const := mul_nonneg (add_nonneg CR.cs.KD_nonneg (mul_nonneg hLpos.le hCD1R))
    (glueConst_nonneg hLpos.le CR.cs.cm_pos hCpR (Real.sqrt_pos.mpr hLpos)
      (le_max_of_le_left CR.cs.KA_nonneg) hCgR0 hCPiR)
  have hNL : CL.N0 ≤ N := (le_max_left _ _).trans hN
  have hNR : CR.N0 ≤ N := (le_max_right _ _).trans hN
  have hh : 0 < Fz.step N := FormalResearch.JB.stepSize_pos hLpos N
  have hh1 : Fz.step N ≤ 1 := hstep.trans (min_le_left _ _)
  have hhc' : Fz.step N ≤ CL.c' := hstep.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhcL : Fz.step N ≤ Fz.L - CL.c := hstep.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLmul : Fz.step N * ((N : ℝ) + 1) = Fz.L := step_mul_succ Fz N
  unfold bulkWindow at hr_win hr1_win
  rw [Finset.mem_filter] at hr_win hr1_win
  have hur_ge : CL.c' ≤ uNode (Fz.step N) (r : ℤ) := hr_win.2.1
  have hur1_le : uNode (Fz.step N) ((r : ℤ) + 1) ≤ CL.c := hr1_win.2.2
  have hur_le : uNode (Fz.step N) (r : ℤ) ≤ CL.c := hr_win.2.2
  have hr_pos : 0 < (r : ℕ) := by
    by_contra hle; push Not at hle
    have hr0 : (r : ℤ) = 0 := by omega
    have hu0 : uNode (Fz.step N) (r : ℤ) = Fz.step N / 2 := by rw [hr0]; unfold uNode; simp; ring
    linarith
  have hr1_lt_N : (r : ℕ) + 1 < N := by
    by_contra hge; push Not at hge
    have hrN' : (r : ℤ) + 1 = (N : ℤ) := by omega
    have huN : uNode (Fz.step N) ((r : ℤ) + 1) = Fz.L - Fz.step N / 2 := by
      rw [hrN']; unfold uNode; push_cast; linarith
    linarith
  have hr_lt_NRL : ∀ k : S, ((r : ℕ) : ℤ) < (CL.chain p (Xs k.1) N).NR := fun k => by
    have hshape := CL.shape p hp (Xs k.1) (hS k.1 k.2) N hNL
    have hlt : uNode (Fz.step N) ((r : ℤ) + 1) < uNode (Fz.step N) ((CL.chain p (Xs k.1) N).NR + 1) :=
      lt_of_le_of_lt hur1_le hshape.2.2.2.2
    unfold uNode at hlt; push_cast at hlt
    have hcast : ((r : ℤ) : ℝ) + 1 < ((CL.chain p (Xs k.1) N).NR : ℝ) + 1 := by
      push_cast; nlinarith only [hlt, hh]
    have : (r : ℤ) + 1 < (CL.chain p (Xs k.1) N).NR + 1 := by exact_mod_cast hcast
    omega
  set rR_nat : ℕ := N - ((r : ℕ) + 1) with hrR_def
  have hrR_pos : 0 < rR_nat := by omega
  have hrR_lt_NRR : ∀ k : S, (rR_nat : ℤ) < (CR.chain p (Xs k.1) N).NR := fun k => by
    have hshape := CR.shape p hp (Xs k.1) (hS k.1 k.2) N hNR
    have hrR_z : (rR_nat : ℤ) + 1 = (N : ℤ) - (r : ℤ) := by omega
    have hu_mir : uNode ((mirrorFamily Fz).step N) ((rR_nat : ℤ) + 1) = Fz.L - uNode (Fz.step N) (r : ℤ) := by
      show uNode (Fz.step N) ((rR_nat : ℤ) + 1) = Fz.L - uNode (Fz.step N) (r : ℤ)
      rw [hrR_z]; unfold uNode; push_cast; linarith
    have hu_le : uNode ((mirrorFamily Fz).step N) ((rR_nat : ℤ) + 1) ≤ CR.c := by
      rw [hu_mir, hcoup.1]; linarith
    have hlt : uNode ((mirrorFamily Fz).step N) ((rR_nat : ℤ) + 1) <
        uNode ((mirrorFamily Fz).step N) ((CR.chain p (Xs k.1) N).NR + 1) :=
      lt_of_le_of_lt hu_le hshape.2.2.2.2
    unfold uNode at hlt; push_cast at hlt
    have hcast : ((rR_nat : ℤ) : ℝ) + 1 < ((CR.chain p (Xs k.1) N).NR : ℝ) + 1 := by
      have hh' : 0 < (mirrorFamily Fz).step N := hh
      push_cast; nlinarith only [hlt, hh']
    have : (rR_nat : ℤ) + 1 < (CR.chain p (Xs k.1) N).NR + 1 := by exact_mod_cast hcast
    omega
  have hG_eq : G = Matrix.of fun (i : Fin (N + 1)) (k : S) =>
      if (i : ℕ) ≤ (r : ℕ) then bulkProfL CL CR p (Xs k.1) N (i : ℤ)
      else bulkProfR CL CR p (Xs k.1) N (i : ℤ) := by
    ext i k
    simp only [G, Matrix.of_apply, bulkColAt_eq_prof]
    by_cases hle : (i : ℕ) ≤ (r : ℕ)
    · have hle' : ((i : ℕ) : ℤ) ≤ ((r : ℕ) : ℤ) := by exact_mod_cast hle
      simp only [hle, hle', ↓reduceIte]
    · have hle' : ¬ (((i : ℕ) : ℤ) ≤ ((r : ℕ) : ℤ)) := by omega
      simp only [hle, hle', ↓reduceIte]
  set R0 : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
    if (i : ℕ) ≤ (r : ℕ) then Lop (Fz.bondA p N) (Fz.diagQ p N (Xs k.1)) (bulkProfL CL CR p (Xs k.1) N) (i : ℤ)
    else Lop (Fz.bondA p N) (Fz.diagQ p N (Xs k.1)) (bulkProfR CL CR p (Xs k.1) N) (i : ℤ)
  have hdecomp : Fz.jacobiMat p N * G - G * Matrix.diagonal (fun k : S => Xs k.1) =
      R0 + seamMat r (Fz.bondA p N (r : ℤ))
        (fun k : S => bulkSeamD CL CR p (Xs k.1) N ((r : ℕ) : ℤ))
        (fun k : S => bulkSeamD CL CR p (Xs k.1) N (((r : ℕ) : ℤ) + 1)) := by
    rw [hG_eq]
    simpa [R0, bulkSeamD] using jacobi_splice_decomp Fz p (fun k : S => Xs k.1) r
      (fun k => bulkProfL CL CR p (Xs k.1) N) (fun k => bulkProfR CL CR p (Xs k.1) N)
  set R0L : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k => if (i : ℕ) ≤ (r : ℕ) then R0 i k else 0
  set R0R : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k => if (i : ℕ) ≤ (r : ℕ) then 0 else R0 i k
  have hR0_split : R0 = R0L + R0R := by
    ext i k; simp only [R0L, R0R, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> ring
  let fL : Fin ((r : ℕ) + 1) → Fin (N + 1) := fun i => ⟨i.val, by omega⟩
  have hfL : Function.Injective fL := fun a b h => Fin.ext (by simpa [fL] using congrArg Fin.val h)
  have hR0L_le : ‖R0L‖ ≤ CL_const * Fz.step N ^ (m + 1) * ‖G‖ :=
    bulk_half_residual_le CL hp hNL (fun k : S => Xs k.1) (fun k => hS k.1 k.2) hr_pos hr_lt_NRL
      hh1 (by omega)
      (bulk_pieceRowReg CL hCpL hCA1L hCPiL hCD1L hCgL0 hBL HregL hp hNL (fun k : S => Xs k.1)
        (fun k => hS k.1 k.2) (by exact_mod_cast hr_pos) hr_lt_NRL (by linarith))
      (fun k : S => (bulkNorm CL CR p (Xs k.1) N)⁻¹) fL hfL R0L G
      (fun i k => by
        have hle : (fL i : ℕ) ≤ (r : ℕ) := by dsimp [fL]; omega
        simp only [R0L, R0, Matrix.of_apply, hle, ↓reduceIte, fL]
        have hprof : bulkProfL CL CR p (Xs k.1) N = fun n => (bulkNorm CL CR p (Xs k.1) N)⁻¹ * CL.psiHatL p (Xs k.1) N n := by
          funext n; unfold bulkProfL; ring
        rw [hprof, Lop_const_mul])
      (fun j k hno => by
        have hgt : ¬ ((j : ℕ) ≤ (r : ℕ)) := fun hle => hno ⟨j.val, by omega⟩ (Fin.ext rfl)
        simp [R0L, hgt])
      (fun i k => by
        have hle : (fL i : ℕ) ≤ (r : ℕ) := by dsimp [fL]; omega
        rw [hG_eq]; simp only [Matrix.of_apply, hle, ↓reduceIte, fL, bulkProfL]; ring)
  let fR : Fin (rR_nat + 1) → Fin (N + 1) := fun i => ⟨N - i.val, by omega⟩
  have hfR : Function.Injective fR := fun a b h => by
    have hv : N - a.val = N - b.val := by simpa [fR] using congrArg Fin.val h
    have ha : a.val ≤ N := by have := a.isLt; omega
    have hb : b.val ≤ N := by have := b.isLt; omega
    exact Fin.ext (by omega)
  have hrR_uL : uNode ((mirrorFamily Fz).step N) (rR_nat : ℤ) ≤ (mirrorFamily Fz).L := by
    show uNode (Fz.step N) (rR_nat : ℤ) ≤ Fz.L
    unfold uNode; push_cast
    have h1 : (rR_nat : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show rR_nat ≤ N by omega)
    nlinarith only [hLmul, hh, h1]
  have hR0R_le : ‖R0R‖ ≤ CR_const * Fz.step N ^ (m + 1) * ‖G‖ :=
    bulk_half_residual_le CR hp hNR (fun k : S => Xs k.1) (fun k => hS k.1 k.2) hrR_pos hrR_lt_NRR
      hh1 (by omega)
      (bulk_pieceRowReg CR hCpR hCA1R hCPiR hCD1R hCgR0 hBR HregR hp hNR (fun k : S => Xs k.1)
        (fun k => hS k.1 k.2) (by exact_mod_cast hrR_pos) hrR_lt_NRR hrR_uL)
      (fun k : S => bulkKappa CL CR p (Xs k.1) N / bulkNorm CL CR p (Xs k.1) N) fR hfR R0R G
      (fun i k => by
        have hgt : ¬ ((fR i : ℕ) ≤ (r : ℕ)) := by dsimp [fR]; have := i.isLt; omega
        have hidx : (N : ℤ) - ((fR i : ℕ) : ℤ) = (i : ℤ) := by dsimp [fR]; have := i.isLt; omega
        simp only [R0R, R0, Matrix.of_apply, hgt, ↓reduceIte]
        have hprof : bulkProfR CL CR p (Xs k.1) N =
            fun n => (bulkKappa CL CR p (Xs k.1) N / bulkNorm CL CR p (Xs k.1) N) *
              (fun m => CR.psiHatL p (Xs k.1) N ((N : ℤ) - m)) n := by
          funext n; unfold bulkProfR bulkSeqR; ring
        rw [hprof, Lop_const_mul, Lop_mirror_seq, hidx])
      (fun j k hno => by
        have hle : (j : ℕ) ≤ (r : ℕ) := by
          by_contra hgt
          exact hno ⟨N - j.val, by omega⟩ (Fin.ext (by dsimp [fR]; omega))
        simp [R0R, hle])
      (fun i k => by
        have hgt : ¬ ((fR i : ℕ) ≤ (r : ℕ)) := by dsimp [fR]; have := i.isLt; omega
        have hidx : (N : ℤ) - ((fR i : ℕ) : ℤ) = (i : ℤ) := by dsimp [fR]; have := i.isLt; omega
        rw [hG_eq]; simp only [Matrix.of_apply, hgt, ↓reduceIte, bulkProfR, bulkSeqR, hidx]; ring)
  have hbond_le : |Fz.bondA p N (r : ℤ)| ≤ CpL * Real.sqrt Fz.L :=
    bulk_bond_le CL hCpL (fun p hp X hX N hN => (HregL p hp X hX N hN).1) hp hNL hur1_le
  refine ⟨R0, hdecomp, ?_, hbond_le⟩
  calc ‖R0‖ = ‖R0L + R0R‖ := by rw [hR0_split]
    _ ≤ ‖R0L‖ + ‖R0R‖ := norm_add_le _ _
    _ ≤ CL_const * Fz.step N ^ (m + 1) * ‖G‖ + CR_const * Fz.step N ^ (m + 1) * ‖G‖ :=
        add_le_add hR0L_le hR0R_le
    _ = (CL_const + CR_const) * Fz.step N ^ (m + 1) * ‖G‖ := by ring
    _ ≤ (CL_const + CR_const) * Fz.step N ^ (m + 1) * (1 + ‖G‖) := by
        have hnn : 0 ≤ (CL_const + CR_const) * Fz.step N ^ (m + 1) :=
          mul_nonneg (add_nonneg hCL_nn hCR_nn) (pow_nonneg hh.le _)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hnn

/-- **Local residual for a bulk block** (Paper J `thmB.tex`, Section `sec:thb-proof`, *Local residual*,
bulk blocks).

Given left/right bulk charts `CL, CR` with mirror overlap `hcoup` and row-regularity `BulkRowReg CL`,
`BulkRowReg CR`, there exist uniform constants `C0, Ca, h0` such that for every `p ∈ P`, `N ≥ max N0`,
`h = Fz.step N ≤ h0`, every spectrum `Xs`, every block `S ⊆ Fin (N + 1)` with `Xs k ∈ [Jlo, Jhi]`, and
every splice `r : Fin N` with `r, r + 1 ∈ bulkWindow CL N`:
the comparison matrix `G i k = bulkColAt CL CR p (Xs k) N r i` satisfies
`J G - G diag(Xs|_S) = R0 + seamMat r (a_r) (d_r) (d_{r+1})`
with `‖R0‖ ≤ C0 * h^{m+1} * (1 + ‖G‖)` and `|a_r| ≤ Ca`. -/
theorem bulk_local_residual {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : BulkWeberChart Fz P Jlo Jhi m U V)
    (CR : BulkWeberChart (mirrorFamily Fz) P Jlo Jhi m U V)
    (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c)
    (hregL : BulkRowReg CL) (hregR : BulkRowReg CR) :
    ∃ C0 Ca h0 : ℝ, 0 ≤ C0 ∧ 0 ≤ Ca ∧ 0 < h0 ∧
      ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))), (∀ k ∈ S, Xs k ∈ Set.Icc Jlo Jhi) →
      ∀ (r : Fin N), ((r : ℕ) : ℤ) ∈ bulkWindow CL N ∧ ((r : ℕ) : ℤ) + 1 ∈ bulkWindow CL N →
        let G : Matrix (Fin (N + 1)) S ℝ :=
          Matrix.of fun i k => bulkColAt CL CR p (Xs k.1) N ((r : ℕ) : ℤ) (i : ℤ)
        ∃ R0 : Matrix (Fin (N + 1)) S ℝ,
          Fz.jacobiMat p N * G - G * Matrix.diagonal (fun k : S => Xs k.1) =
            R0 + seamMat r (Fz.bondA p N (r : ℤ))
              (fun k : S => bulkSeamD CL CR p (Xs k.1) N ((r : ℕ) : ℤ))
              (fun k : S => bulkSeamD CL CR p (Xs k.1) N (((r : ℕ) : ℤ) + 1)) ∧
          ‖R0‖ ≤ C0 * Fz.step N ^ (m + 1) * (1 + ‖G‖) ∧
          |Fz.bondA p N (r : ℤ)| ≤ Ca := by
  obtain ⟨CpL, CA1L, CPiL, CD1L, hCpL, hCA1L, hCPiL, hCD1L, HregL⟩ := hregL
  obtain ⟨CpR, CA1R, CPiR, CD1R, hCpR, hCA1R, hCPiR, hCD1R, HregR⟩ := hregR
  obtain ⟨cgL, CgL, _, g0L, HleadL⟩ := CL.corr_lead
  obtain ⟨cgR, CgR, _, g0R, HleadR⟩ := CR.corr_lead
  have hCgL0 : 0 ≤ max CgL 0 := le_max_right _ _
  have hCgR0 : 0 ≤ max CgR 0 := le_max_right _ _
  have hBL : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CL.N0 ≤ N → ∀ n ∈ Finset.Icc (0 : ℤ) (CL.chain p X N).NR,
      |(CL.chain p X N).BB 1 (uNode (Fz.step N) n) (Fz.step N)| ≤ max CgL 0 :=
    fun p hp X hX N hN n hn => ((HleadL p hp X hX N hN n hn).2.2).trans (le_max_left _ _)
  have hBR : ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N, CR.N0 ≤ N → ∀ n ∈ Finset.Icc (0 : ℤ) (CR.chain p X N).NR,
      |(CR.chain p X N).BB 1 (uNode ((mirrorFamily Fz).step N) n) ((mirrorFamily Fz).step N)| ≤ max CgR 0 :=
    fun p hp X hX N hN n hn => ((HleadR p hp X hX N hN n hn).2.2).trans (le_max_left _ _)
  have hLpos : 0 < Fz.L := Fz.L_pos
  have hc'pos : 0 < CL.c' := CL.consts_pos.1
  have hcL : CL.c < Fz.L := by linarith [CL.consts_pos.2.2.2.1, CL.consts_pos.2.2.1]
  have hCL_nn : 0 ≤ (CL.cs.KD + Fz.L * CD1L) *
      glueConst Fz.L CL.cs.cm CpL (Real.sqrt Fz.L) (max CL.cs.KA CA1L) (max CgL 0) CPiL :=
    mul_nonneg (add_nonneg CL.cs.KD_nonneg (mul_nonneg hLpos.le hCD1L))
      (glueConst_nonneg hLpos.le CL.cs.cm_pos hCpL (Real.sqrt_pos.mpr hLpos)
        (le_max_of_le_left CL.cs.KA_nonneg) hCgL0 hCPiL)
  have hCR_nn : 0 ≤ (CR.cs.KD + Fz.L * CD1R) *
      glueConst Fz.L CR.cs.cm CpR (Real.sqrt Fz.L) (max CR.cs.KA CA1R) (max CgR 0) CPiR :=
    mul_nonneg (add_nonneg CR.cs.KD_nonneg (mul_nonneg hLpos.le hCD1R))
      (glueConst_nonneg hLpos.le CR.cs.cm_pos hCpR (Real.sqrt_pos.mpr hLpos)
        (le_max_of_le_left CR.cs.KA_nonneg) hCgR0 hCPiR)
  refine ⟨_, CpL * Real.sqrt Fz.L, min 1 (min CL.c' (Fz.L - CL.c)),
    add_nonneg hCL_nn hCR_nn, by positivity, lt_min one_pos (lt_min hc'pos (by linarith)), ?_⟩
  intro p hp N hN hstep Xs S hS r hr
  exact bulk_local_residual_at CL CR hcoup hCpL hCA1L hCPiL hCD1L hCgL0 hCpR hCA1R hCPiR hCD1R hCgR0
    hBL hBR HregL HregR hp hN hstep Xs S hS r hr

end BulkLocal

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulk_local_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulk_local_residual

end FormalResearch.JacobiEigenvectors.TheoremB

end
