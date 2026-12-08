module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbBulkLocal
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftLocal
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbMargin
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbStable
public import FormalResearch.JacobiEigenvectors.TheoremB.TwoOrdersBulk
public import FormalResearch.JacobiEigenvectors.TheoremB.NegColumns
public import FormalResearch.JacobiEigenvectors.TheoremB.SpliceSoft
public import FormalResearch.JacobiEigenvectors.TheoremA.SoftW2Proved
public import FormalResearch.JacobiEigenvectors.Assembly.ChartRestrict
public import FormalResearch.JB.JBPolar

/-!
# Paper J, Theorem B, Track B: full same-order assembly and polar factor

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Section `sec:thb-proof`
(*Local residual*, *Bulk seam*, *Soft seam*, and closing paragraph).

Assembles the complete public same-order proof of Theorem B (`thm:B`) for a single order-`m`
chart bundle `CI : ChartInputs` (without any order-`m+1` chart bundle `CI1`, `ChartPair`, or
`TransferBundle`), using:

1. **Local residual**: `bulk_local_residual` (`ThbBulkLocal.lean`), `soft_local_residual` and
   `softLo_local_residual` (`ThbSoftLocal.lean`).
2. **Column margin**: `exists_hasMargin` and `bulkBlockM` / `softUpBlockM` / `softLoBlockM`
   (`ThbMargin.lean`), providing the disjoint block partition and `hfar` separation `cs > 0`.
3. **Seam absorption**: `thb_seams_bulk_of_charts` (`ThbBulkSeam.lean`),
   `thb_seams_soft_of_charts` (`ThbSoftSeam.lean`), `thb_seams_softLo_of_charts`
   (`ThbSoftSeamLo.lean`), with `EigGapBound F K`.
4. **Prescribed gauge**: `bulk_col_clause` (`TwoOrdersBulk.lean`), `soft_col_clause`
   (`NegColumns.lean`), and `thb_seams_gauge` (`ThbSeams.lean`).
5. **Disjoint block sum and polar factor**: `padCols` / `norm_padCols_le` and
   `jop_polar_repair_matrix` (`JacobiOpPolar.lean`, `lem:thb-polar`).

## Named analytic inputs

* `TrackBInputs CI`: bundles `BulkRowReg` (for `CI.bulkL ν`, `CI.bulkR ν`), `SoftRowReg` (for
  `CI.softUpL`, `CI.softUpR`, `CI.softLoL`, `CI.softLoR`), and `SoftMirrorCorr` (for the upper
  and lower soft edges).
* `EigGapBound F K`: the eigenvalue-gap bound (discharged by `eigGapBound_of_cores` under
  `BulkWindowLabels`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset Matrix FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.MatrixAnalysis FormalResearch.JB
open scoped Matrix.Norms.L2Operator Classical MatrixOrder

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Small-power and soft-envelope helpers -/

section Helpers

lemma soft_env_data {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (hf : ParabolicCylinderFacts U V cPC CPC) (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))
    (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1)) (hm : 1 ≤ m) (hM : SoftMirror CL CR) (r : ℕ)
    (hr : StdAssump Fz P (q / 2) r) :
    ∃ CS h1 : ℝ, 0 < h1 ∧ ∀ p ∈ P, ∀ X, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h1 → CL.aOf p X N ≤ 1 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), Xs k = X → ∑ n ∈ rowsOf N, softEnv CL CR p X N n ^ 2 ≤ CS := by
  obtain ⟨Cs, hs0, hs0p, hsp⟩ := stepZero Fz P (q / 2) r hr
  obtain ⟨Cc, h0, clam, Clam, hh0, hclam, H⟩ := propThaW2_proved CL CR Cs cPC CPC hf hm (fun h _ _ => le_rfl) hM r hr
  refine ⟨Cc, min h0 hs0, lt_min hh0 hs0p, ?_⟩
  intro p hp X hX N hN hst _ Xs Um hE k hk
  have hS0 : ∀ i, Xs i ≤ Fz.bandHi p + Cs * Fz.step N ^ 2 :=
    fun i => (hsp p hp N (hst.trans (min_le_right _ _)) Xs Um hE i).2
  obtain ⟨hA, -, -⟩ := H p hp N hN (hst.trans (min_le_left _ _))
  obtain ⟨-, -, -, hEc⟩ := hA X hX
  obtain ⟨-, h2, -⟩ := hEc Xs Um hE hS0 k hk
  exact h2

lemma pow_small {m : ℕ} (hm : 1 ≤ m) : (∀ h : ℝ, 0 < h → h ≤ 1 → 0 ≤ (fun h : ℝ => h ^ m) h) ∧
    (∀ ε : ℝ, 0 < ε → ∃ h1 : ℝ, 0 < h1 ∧ ∀ h : ℝ, 0 < h → h ≤ h1 → |(fun h : ℝ => h ^ m) h| ≤ ε) := by
  refine ⟨fun h h0 _ => pow_nonneg h0.le _, fun ε hε => ⟨min ε 1, lt_min hε one_pos, fun h h0 h1 => ?_⟩⟩
  show |h ^ m| ≤ ε
  rw [abs_of_nonneg (pow_nonneg h0.le _)]
  exact (pow_le_of_le_one h0.le (h1.trans (min_le_right _ _)) (by omega)).trans (h1.trans (min_le_left _ _))

end Helpers

/-! ### Named analytic inputs `TrackBInputs` and restriction helpers -/

section InputsDef

/-- **Named analytic inputs of the public same-order proof of Theorem B** (`thmB.tex`,
Section `sec:thb-proof`):
* `bulkL_reg`, `bulkR_reg`: patch-1 row-variation and defect-step bounds (`BulkRowReg`) for each
  bulk block's left and right Weber charts;
* `softUpL_reg`, `softUpR_reg`, `softLoL_reg`, `softLoR_reg`: patch-2 PC row-variation and
  defect bounds (`SoftRowReg`) for the four soft-edge charts;
* `mirrorCorr_up`, `mirrorCorr_lo`: mirror-chart corrector symmetry (`SoftMirrorCorr`) for the
  upper and lower soft edges. -/
structure TrackBInputs {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) : Prop where
  bulkL_reg : ∀ ν, BulkRowReg (CI.bulkL ν)
  bulkR_reg : ∀ ν, BulkRowReg (CI.bulkR ν)
  softUpL_reg : SoftRowReg CI.softUpL
  softUpR_reg : SoftRowReg CI.softUpR
  mirrorCorr_up : SoftMirrorCorr CI.softUpL CI.softUpR
  softLoL_reg : SoftRowReg CI.softLoL
  softLoR_reg : SoftRowReg CI.softLoR
  mirrorCorr_lo : SoftMirrorCorr CI.softLoL CI.softLoR

lemma BulkRowReg.restrict {Fz : SymbolFamily (Par × ℝ)} {P P' : Set (Par × ℝ)} {Jlo Jhi : ℝ}
    {m : ℕ} {U V : ℝ → ℝ → ℝ} {CL : BulkWeberChart Fz P Jlo Jhi m U V} (h : BulkRowReg CL)
    (hsub : P' ⊆ P) : BulkRowReg (CL.restrict hsub) := by
  obtain ⟨Cp, CA1, CPi, CD1, h1, h2, h3, h4, H⟩ := h
  exact ⟨Cp, CA1, CPi, CD1, h1, h2, h3, h4, fun p hp => H p (hsub hp)⟩

lemma SoftRowReg.restrictSub {Fz : SymbolFamily (Par × ℝ)} {P P' : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} {CL : SoftEdgeChart Fz P m q U V (fun _ => 1)} (h : SoftRowReg CL)
    (hsub : P' ⊆ P) : SoftRowReg (CL.restrictSub hsub) := by
  obtain ⟨CPi, CD0, CD1, h1, h2, h3, H⟩ := h
  exact ⟨CPi, CD0, CD1, h1, h2, h3, fun p hp => H p (hsub hp)⟩

lemma SoftMirrorCorr.restrictSub {Fz : SymbolFamily (Par × ℝ)} {P P' : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} {CL : SoftEdgeChart Fz P m q U V (fun _ => 1)}
    {CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1)} (h : SoftMirrorCorr CL CR)
    (hsub : P' ⊆ P) : SoftMirrorCorr (CL.restrictSub hsub) (CR.restrictSub hsub) :=
  fun p hp => h p (hsub hp)

lemma softMirror_restrictSub {Fz : SymbolFamily (Par × ℝ)} {P P' : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} {CL : SoftEdgeChart Fz P m q U V (fun _ => 1)}
    {CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1)} (h : SoftMirror CL CR)
    (hsub : P' ⊆ P) : SoftMirror (CL.restrictSub hsub) (CR.restrictSub hsub) :=
  ⟨fun p hp => h.1 p (hsub hp), fun p hp => h.2.1 p (hsub hp), fun r p hp => h.2.2.1 r p (hsub hp),
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end InputsDef

/-! ### Matrix padding, column norm, and nearest-row helpers -/

section Helpers

/-- Zero-pad a block matrix `M : Matrix (Fin (N + 1)) S ℝ` into `Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ`. -/
def padColsTB {N : ℕ} (S : Finset (Fin (N + 1))) (M : Matrix (Fin (N + 1)) S ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j => if hj : j ∈ S then M i ⟨j, hj⟩ else 0

/-- Padding columns with zeros does not increase the ℓ² operator norm. -/
lemma norm_padColsTB_le {N : ℕ} (S : Finset (Fin (N + 1))) (M : Matrix (Fin (N + 1)) S ℝ) :
    ‖padColsTB S M‖ ≤ ‖M‖ := by
  have hmul : padColsTB S M = M * (coordEmb S)ᵀ := by
    ext i j
    simp only [padColsTB, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, coordEmb]
    by_cases hj : j ∈ S
    · simp only [hj, dite_true]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hne; simp [show j ≠ (k : Fin (N + 1)) from fun h => hne (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, dite_false]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      have hne : j ≠ (k : Fin (N + 1)) := fun h => hj (h ▸ k.2)
      simp [hne]
  rw [hmul]
  have hE : ‖(coordEmb S)ᵀ‖ ≤ 1 := by
    have hsub : (coordEmb S)ᵀ = (Matrix.diagonal (fun _ : Fin (N + 1) => (1 : ℝ))).submatrix
        (fun k : S => (k : Fin (N + 1))) id := by
      ext k j; simp [coordEmb, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    rw [hsub]
    calc _ ≤ ‖Matrix.diagonal (fun _ : Fin (N + 1) => (1 : ℝ))‖ :=
          norm_submatrix_le_of_injective _ _ _ Subtype.val_injective Function.injective_id
      _ ≤ 1 := jop_norm_diagonal_le _ zero_le_one (fun _ => by norm_num)
  calc ‖M * (coordEmb S)ᵀ‖ ≤ ‖M‖ * ‖(coordEmb S)ᵀ‖ := l2_opNorm_mul _ _
    _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left hE (norm_nonneg _)
    _ = ‖M‖ := mul_one _

/-- If `Uᵀ * U = 1` and `√(∑ i, (G i k - U i k)^2) ≤ δ ≤ 1`, then `√(∑ i, G i k ^ 2) ≤ 2`. -/
lemma col_norm_le_of_close {N : ℕ} {S : Finset (Fin (N + 1))}
    {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hU : Uᵀ * U = 1)
    (G : Matrix (Fin (N + 1)) S ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcol : ∀ k : S, √(∑ i, (G i k - U i k) ^ 2) ≤ δ) :
    ∀ k : S, √(∑ i, G i k ^ 2) ≤ 2 := by
  intro k
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hdiff_sq : ∑ i, (G i k - U i k) ^ 2 ≤ δ ^ 2 := by
    have h1 := hcol k
    rw [Real.sqrt_le_iff] at h1
    exact h1.2
  have hU_sq : ∑ i, U i k ^ 2 = 1 := by
    have h := congrFun (congrFun hU k.1) k.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa [sq] using h
  have hpt : ∀ i, G i k ^ 2 ≤ 2 * (G i k - U i k) ^ 2 + 2 * U i k ^ 2 := fun i => by
    nlinarith [sq_nonneg (G i k - 2 * U i k)]
  have hsum : ∑ i, G i k ^ 2 ≤ 2 * (∑ i, (G i k - U i k) ^ 2) + 2 * (∑ i, U i k ^ 2) := by
    calc ∑ i, G i k ^ 2 ≤ ∑ i, (2 * (G i k - U i k) ^ 2 + 2 * U i k ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 2 * (∑ i, (G i k - U i k) ^ 2) + 2 * (∑ i, U i k ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hδsq : δ ^ 2 ≤ 1 := by nlinarith
  linarith

/-- For `x ∈ (0, L)` and `h ≤ min x (L - x) / 2`, `nearestRow h x` lies in `0 .. N - 1`. -/
lemma nearestRow_in_finN {L h x : ℝ} {N : ℕ} (hh : 0 < h) (hL : h * ((N : ℝ) + 1) = L)
    (_hx0 : 0 < x) (_hxL : x < L) (hsm : h ≤ min x (L - x) / 2) :
    ∃ r : Fin N, ((r : ℕ) : ℤ) = nearestRow h x := by
  have hclose := nearestRow_close h x hh
  have h1 : x - h / 2 ≤ uNode h (nearestRow h x) := by linarith [(abs_le.mp hclose).1]
  have h2 : uNode h (nearestRow h x) ≤ x + h / 2 := by linarith [(abs_le.mp hclose).2]
  have hsm1 : h ≤ x / 2 := hsm.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hsm2 : h ≤ (L - x) / 2 := hsm.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hge0 : 0 ≤ nearestRow h x := by
    have hpos : h / 2 < uNode h (nearestRow h x) := by linarith
    unfold uNode at hpos
    have : (0 : ℝ) < (nearestRow h x : ℝ) := by nlinarith
    have : (0 : ℤ) < nearestRow h x := by exact_mod_cast this
    omega
  have hltN : nearestRow h x < (N : ℤ) := by
    have hlt : uNode h (nearestRow h x) < L - h / 2 := by linarith
    unfold uNode at hlt
    have : ((nearestRow h x : ℝ) + 1 / 2) * h < ((N : ℝ) + 1 / 2) * h := by linarith
    have : (nearestRow h x : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨(nearestRow h x).toNat, by omega⟩, Int.toNat_of_nonneg hge0⟩

/-- Standard `jbL2` equals `√(∑ i, v i ^ 2)`. -/
lemma jbL2_eq_sqrt_sum {N : ℕ} (v : Fin (N + 1) → ℝ) :
    FormalResearch.JB.jbL2 Finset.univ v = √(∑ i : Fin (N + 1), v i ^ 2) := rfl

omit [TopologicalSpace Par] in
/-- Step-size bound `F.step N ≤ h0` implies `N0 ≤ N` once `h0 ≤ F.step N0`. -/
lemma nat_le_of_step_le {F : SymbolFamily Par} {N0 N : ℕ} (h : F.step N ≤ F.step N0) : N0 ≤ N := by
  by_contra hlt
  have hlt' : N < N0 := Nat.lt_of_not_le hlt
  have hL := F.L_pos
  have hstep_lt : F.step N0 < F.step N := by
    unfold SymbolFamily.step FormalResearch.JB.stepSize
    exact div_lt_div_of_pos_left hL (by positivity) (by exact_mod_cast Nat.succ_lt_succ hlt')
  linarith

/-- Smallness of `A * h^m ≤ B` for `m ≥ 1` and `h` sufficiently small. -/
lemma exists_pow_small {m : ℕ} (hm : 1 ≤ m) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ h : ℝ, 0 < h → h ≤ h0 → A * h ^ m ≤ B := by
  refine ⟨min 1 (B / (A + 1)), lt_min one_pos (by positivity), fun h hh hle => ?_⟩
  have h1 : h ≤ 1 := hle.trans (min_le_left _ _)
  have h2 : h ≤ B / (A + 1) := hle.trans (min_le_right _ _)
  have hpow : h ^ m ≤ h := pow_le_of_le_one hh.le h1 (by omega)
  have h3 : A * h ^ m ≤ A * (B / (A + 1)) :=
    (mul_le_mul_of_nonneg_left hpow hA).trans (mul_le_mul_of_nonneg_left h2 hA)
  have h4 : A * (B / (A + 1)) ≤ B := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Helpers

/-! ### Per-block Track B bounds -/

section PerBlock

/-- **Bulk block Track B bound**: for a single bulk block `(CL, CR)` on `P' = paramSet K t0'`,
combining `bulk_local_residual`, `thb_seams_bulk_of_charts`, `bulk_col_clause`, and
`thb_seams_gauge` yields `‖G_S - Um_S‖ ≤ C * h^m` for any block `S` with margin `cs > 0`. -/
theorem trackB_bulk_block {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0' : ℝ}
    {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
    (CL : BulkWeberChart (frozenFamily F Kidx) (paramSet K t0') Jlo Jhi m U V)
    (CR : BulkWeberChart (mirrorFamily (frozenFamily F Kidx)) (paramSet K t0') Jlo Jhi m U V)
    (hm : 1 ≤ m) (hcoup : CR.c = F.L - CL.c' ∧ CR.c' = F.L - CL.c)
    {r0 : ℕ} (hrs : StdAssump (frozenFamily F Kidx) (paramSet K t0') (m / 2) r0)
    (hregL : BulkRowReg CL) (hregR : BulkRowReg CR)
    (hgap : EigGapBound F K)
    {sp : ℝ} (hsp : CL.c' < sp ∧ sp < CL.c) {cs : ℝ} (hcs : 0 < cs) :
    ∃ C h0 : ℝ, 0 ≤ C ∧ 0 < h0 ∧
      ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ h0 → F.step N ≤ t0' →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        IsEigenSystem (F.jacobiMat μ N) Xs Um →
      ∀ (S : Finset (Fin (N + 1))),
        (∀ k ∈ S, Xs k ∈ Set.Icc Jlo Jhi) →
        (∀ j : Fin (N + 1), ¬(Xs j ∈ Set.Icc Jlo Jhi) → ∀ k ∈ S, cs ≤ |Xs j - Xs k|) →
        let G : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
          bulkColAt CL CR (atStep F μ N) (Xs k) N (nearestRow (F.step N) sp) (i : ℤ)
        ‖G - Um.submatrix id (fun k : S => (k : Fin (N + 1)))‖ ≤ C * F.step N ^ m := by
  obtain ⟨c_gap, h_gap, hc_gap, hh_gap, Hgap⟩ := hgap
  obtain ⟨C0, Ca, h_loc, hC0, hCa, hh_loc, Hloc⟩ := bulk_local_residual CL CR hcoup hregL hregR
  obtain ⟨CU, CD, Cd, h_seam, hCU, hCD, hCd, hh_seam, Hseam⟩ :=
    thb_seams_bulk_of_charts CL CR hm hcoup hrs hc_gap
  obtain ⟨Ccol, h_col, hh_col, Hcol⟩ := bulk_col_clause CL CR hm hcoup r0 hrs
  set h_win := min (2 * (sp - CL.c')) (2 * (CL.c - sp) / 3)
  have hh_win : 0 < h_win := lt_min (by linarith [hsp.1]) (by linarith [hsp.2])
  have hsp0 : 0 < sp := lt_of_lt_of_le CL.consts_pos.1 hsp.1.le
  have hspL : sp < F.L := lt_of_lt_of_le hsp.2 (by
    have h1 := CL.consts_pos.2.2.1; have h2 := CL.consts_pos.2.2.2.1
    have hL : (frozenFamily F Kidx).L = F.L := rfl; linarith)
  set Ccol' := max Ccol 0
  set K_off := thbCf * C0 / c_gap + 1 * (Ca * (2 * CU * CD * (weightedConst 0 / c_gap) + Cd / cs))
  have hKoff0 : 0 ≤ K_off := by
    have hwc : 0 ≤ weightedConst 0 := by unfold weightedConst; have := Real.pi_pos; norm_num; positivity
    have hcf : 0 ≤ thbCf := (Classical.choose_spec ThbMult.thb_multiplier_bound).1
    positivity
  obtain ⟨h_sm1, hh_sm1, Hsm1⟩ := exists_pow_small hm hKoff0 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨h_sm2, hh_sm2, Hsm2⟩ := exists_pow_small hm (le_max_right Ccol 0) one_pos
  have hN_step : 0 < F.step (max CL.N0 CR.N0) := FormalResearch.JB.stepSize_pos F.L_pos _
  set h0 := min (min (min h_gap h_loc) (min h_seam h_col))
    (min (min h_win (min sp (F.L - sp) / 2)) (min (min h_sm1 h_sm2) (F.step (max CL.N0 CR.N0))))
  have hh0 : 0 < h0 :=
    lt_min (lt_min (lt_min hh_gap hh_loc) (lt_min hh_seam hh_col))
      (lt_min (lt_min hh_win (by have : 0 < min sp (F.L - sp) := lt_min hsp0 (by linarith); positivity))
        (lt_min (lt_min hh_sm1 hh_sm2) hN_step))
  refine ⟨K_off * (2 * 2 + 2) + Ccol', h0, by positivity, hh0, ?_⟩
  intro μ hμ N hNh hNt Xs Um hE S hS hfar G
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hp : atStep F μ N ∈ paramSet K t0' := by
    unfold atStep paramSet; exact ⟨hμ, by linarith only [hh, hNt], hNt⟩
  have hE' : IsEigenSystem ((frozenFamily F Kidx).jacobiMat (atStep F μ N) N) Xs Um := by
    unfold atStep; rw [frozenFamily_jacobiMat_at_step]; exact hE
  have hA := hNh.trans (min_le_left _ _)
  have hB := hNh.trans (min_le_right _ _)
  have s_gap : F.step N ≤ h_gap := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_loc : F.step N ≤ h_loc := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s_seam : F.step N ≤ h_seam := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s_col : F.step N ≤ h_col := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have s_win : F.step N ≤ h_win := hB.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_sp : F.step N ≤ min sp (F.L - sp) / 2 := hB.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s_sm1 : F.step N ≤ h_sm1 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s_sm2 : F.step N ≤ h_sm2 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s_N : max CL.N0 CR.N0 ≤ N := nat_le_of_step_le (hB.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨r, hr_eq⟩ := nearestRow_in_finN hh (step_mul_succ F N) hsp0 hspL s_sp
  have hst : (frozenFamily F Kidx).step N = F.step N := rfl
  have hr_win : ((r : ℕ) : ℤ) ∈ bulkWindow CL N ∧ ((r : ℕ) : ℤ) + 1 ∈ bulkWindow CL N := by
    rw [hr_eq]
    exact splice_rows_in_window CL N hsp (hst.symm ▸ hh) (hst.symm ▸ s_win.trans (min_le_left _ _))
      (hst.symm ▸ s_win.trans (min_le_right _ _))
  have hG_eq : G = Matrix.of fun (i : Fin (N + 1)) (k : S) => bulkColAt CL CR (atStep F μ N) (Xs k) N ((r : ℕ) : ℤ) (i : ℤ) := by
    ext i k; simp [G, hr_eq]
  obtain ⟨R0, hR, hR0, ha⟩ := Hloc (atStep F μ N) hp N s_N s_loc Xs S hS r hr_win
  rw [← hG_eq] at hR hR0
  have hcol_err : ∀ k : S, √(∑ i, (G i k - Um i k) ^ 2) ≤ Ccol' * F.step N ^ m := fun k => by
    have h1 := Hcol (atStep F μ N) hp (Xs k) (hS k.1 k.2) N s_N s_col (nearestRow (F.step N) sp)
      (hr_eq ▸ hr_win.1) Xs Um hE' k.1 rfl
    rw [jbL2_eq_sqrt_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.le _))
  have hcol_norm : ∀ k : S, √(∑ i, G i k ^ 2) ≤ 2 :=
    col_norm_le_of_close hE.orth G (by positivity) (Hsm2 (F.step N) hh s_sm2) hcol_err
  have hX_gap : ∀ j : Fin N, c_gap * (frozenFamily F Kidx).step N ≤ Xs j.castSucc - Xs j.succ := fun j =>
    Hgap μ hμ N s_gap Xs Um hE j.castSucc j.succ (by simp)
  have hhat : ∀ k : S, |Xs k - Xs k| ≤ c_gap * (frozenFamily F Kidx).step N / 4 := fun _ => by
    rw [sub_self, abs_zero, hst]; positivity
  have hsmall : (thbCf * C0 / c_gap +
      (Fintype.card Unit : ℝ) * (Ca * (2 * CU * CD * (weightedConst 0 / c_gap) + Cd / cs))) *
      (frozenFamily F Kidx).step N ^ m ≤ 1 / 2 := by
    simpa [K_off, hst] using Hsm1 (F.step N) hh s_sm1
  obtain ⟨-, hoff⟩ := Hseam (atStep F μ N) hp N s_N s_seam Xs Um hE' hX_gap S hS
    (fun k => Xs k) hhat Unit (fun _ => r) (fun _ => hr_win) G R0 (fun _ => (frozenFamily F Kidx).bondA (atStep F μ N) N ((r : ℕ) : ℤ))
    (by simpa [Fintype.sum_unique] using hR) hCa hcs (by norm_num) hcol_norm hR0 (fun _ => ha)
    (fun j hj k => hfar j hj k.1 k.2) hsmall
  have hgauge := thb_seams_gauge hE.orth G (by positivity) hcol_err
  have hoff' : ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ ≤ K_off * F.step N ^ m * (2 * 2 + 2) := by
    simpa [K_off, hst] using hoff
  calc ‖G - Um.submatrix id (fun k : S => (k : Fin (N + 1)))‖
      ≤ ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ + Ccol' * F.step N ^ m := hgauge
    _ ≤ K_off * F.step N ^ m * (2 * 2 + 2) + Ccol' * F.step N ^ m := add_le_add hoff' le_rfl
    _ = (K_off * (2 * 2 + 2) + Ccol') * F.step N ^ m := by ring

/-- **Upper soft block Track B bound**: for `(CL, CR)` on `P' = paramSet K t0'`, combining
`soft_local_residual`, `thb_seams_soft_of_charts`, `soft_col_clause`, and `thb_seams_gauge`
yields `‖G_S - Um_S‖ ≤ C * h^m` for any upper soft block `S` with margin `cs > 0`. -/
theorem trackB_softUp_block {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0' : ℝ}
    {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CL : SoftEdgeChart (frozenFamily F Kidx) (paramSet K t0') m q U V (fun _ => 1))
    (CR : SoftEdgeChart (mirrorFamily (frozenFamily F Kidx)) (paramSet K t0') m q U V (fun _ => 1))
    (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    (hMC : SoftMirrorCorr CL CR) {r0 : ℕ} (hr0 : StdAssump (frozenFamily F Kidx) (paramSet K t0') (q / 2) r0)
    (hregL : SoftRowReg CL) (hregR : SoftRowReg CR)
    (hgap : EigGapBound F K) {cs : ℝ} (hcs : 0 < cs) :
    ∃ C h0 : ℝ, 0 ≤ C ∧ 0 < h0 ∧
      ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ h0 → F.step N ≤ t0' →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        IsEigenSystem (F.jacobiMat μ N) Xs Um →
      ∀ (S : Finset (Fin (N + 1))),
        (∀ k ∈ S, |Xs k - (frozenFamily F Kidx).bandHi (atStep F μ N)| ≤ CL.δ0) →
        (∀ j : Fin (N + 1), ¬(|Xs j - (frozenFamily F Kidx).bandHi (atStep F μ N)| ≤ CL.δ0) →
          ∀ k ∈ S, cs ≤ |Xs j - Xs k|) →
        let G : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
          softColAt CL CR (atStep F μ N) (Xs k) N (nearestRow (F.step N) (CL.uc (atStep F μ N))) (i : ℤ)
        ‖G - Um.submatrix id (fun k : S => (k : Fin (N + 1)))‖ ≤ C * F.step N ^ m := by
  obtain ⟨c_gap, h_gap, hc_gap, hh_gap, Hgap⟩ := hgap
  obtain ⟨C0, Ca, h_loc, hC0, hCa, hh_loc, Hloc⟩ := soft_local_residual CL CR hf hm hM hr0 hregL hregR
  obtain ⟨Cu1, Cu2, Cd1, Cd2, Cd, h_seam, hCu1, hCu2, hCd1, hCd2, hCd, hh_seam, Hseam⟩ :=
    thb_seams_soft_of_charts CL CR hf hm hM hMC hr0 hc_gap
  obtain ⟨Ccol, h_col, hh_col, Hcol⟩ := soft_col_clause hf CL CR (fun h => h ^ m)
    (pow_small hm).1 (pow_small hm).2 (propThaSpliceSoft_proved CL CR) hm hM r0 hr0
    (soft_env_data hf CL CR hm hM r0 hr0)
  obtain ⟨Cc, h_lab, hCc0, hh_lab, Hlab⟩ := softSeam_label CL CR hf hm hM hr0
  set Ccol' := max Ccol 0
  set K_off := thbCf * C0 / c_gap + 1 * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c_gap) + Cd / cs))
  have hKoff0 : 0 ≤ K_off := by
    have hwc : 0 ≤ weightedConst (1 / 4) := by unfold weightedConst; have := Real.pi_pos; norm_num; positivity
    have hcf : 0 ≤ thbCf := (Classical.choose_spec ThbMult.thb_multiplier_bound).1
    positivity
  obtain ⟨h_sm1, hh_sm1, Hsm1⟩ := exists_pow_small hm hKoff0 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨h_sm2, hh_sm2, Hsm2⟩ := exists_pow_small hm (le_max_right Ccol 0) one_pos
  have hN_step : 0 < F.step (max CL.N0 CR.N0) := FormalResearch.JB.stepSize_pos F.L_pos _
  have hη : 0 < CL.η := CL.consts_pos.2.1
  set h0 := min (min (min h_gap h_loc) (min h_seam h_col))
    (min (min h_lab (min 1 (1 / (4 * (Cc + 1))))) (min (min h_sm1 h_sm2) (min CL.η (F.step (max CL.N0 CR.N0)))))
  have hh0 : 0 < h0 :=
    lt_min (lt_min (lt_min hh_gap hh_loc) (lt_min hh_seam hh_col))
      (lt_min (lt_min hh_lab (lt_min one_pos (by positivity))) (lt_min (lt_min hh_sm1 hh_sm2) (lt_min hη hN_step)))
  refine ⟨K_off * (2 * 2 + 2) + Ccol', h0, by positivity, hh0, ?_⟩
  intro μ hμ N hNh hNt Xs Um hE S hS hfar G
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hp : atStep F μ N ∈ paramSet K t0' := by
    unfold atStep paramSet; exact ⟨hμ, by linarith only [hh, hNt], hNt⟩
  have hE' : IsEigenSystem ((frozenFamily F Kidx).jacobiMat (atStep F μ N) N) Xs Um := by
    unfold atStep; rw [frozenFamily_jacobiMat_at_step]; exact hE
  have hA := hNh.trans (min_le_left _ _)
  have hB := hNh.trans (min_le_right _ _)
  have s_gap : F.step N ≤ h_gap := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_loc : F.step N ≤ h_loc := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s_seam : F.step N ≤ h_seam := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s_col : F.step N ≤ h_col := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have s_lab : F.step N ≤ h_lab := hB.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_one : F.step N ≤ 1 := hB.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s_cc : F.step N ≤ 1 / (4 * (Cc + 1)) := hB.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have s_sm1 : F.step N ≤ h_sm1 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s_sm2 : F.step N ≤ h_sm2 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s_η : F.step N ≤ CL.η := hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s_N : max CL.N0 CR.N0 ≤ N := nat_le_of_step_le (hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have huc_in := CL.ucη_in (atStep F μ N) hp
  have hsm_uc : F.step N ≤ min (CL.uc (atStep F μ N)) (F.L - CL.uc (atStep F μ N)) / 2 := by
    have hL_eq : (frozenFamily F Kidx).L = F.L := rfl
    have : 2 * CL.η ≤ min (CL.uc (atStep F μ N)) (F.L - CL.uc (atStep F μ N)) :=
      le_min (by linarith only [huc_in.1]) (by linarith only [huc_in.2, hL_eq])
    linarith only [this, s_η]
  obtain ⟨r, hr_eq⟩ := nearestRow_in_finN hh (step_mul_succ F N)
    (by linarith only [huc_in.1, hη]) (by have hL_eq : (frozenFamily F Kidx).L = F.L := rfl; linarith only [huc_in.2, hη, hL_eq]) hsm_uc
  have hr_close : |uNode ((frozenFamily F Kidx).step N) ((r : ℕ) : ℤ) - CL.uc (atStep F μ N)| ≤ (frozenFamily F Kidx).step N / 2 := by
    rw [hr_eq]; exact nearestRow_close (F.step N) (CL.uc (atStep F μ N)) hh
  have hG_eq : G = Matrix.of fun (i : Fin (N + 1)) (k : S) => softColAt CL CR (atStep F μ N) (Xs k) N ((r : ℕ) : ℤ) (i : ℤ) := by
    ext i k; simp [G, hr_eq]
  obtain ⟨R0, hR, hR0, ha⟩ := Hloc (atStep F μ N) hp N s_N s_loc Xs Um hE' S hS r hr_close
  rw [← hG_eq] at hR hR0
  have hst : (frozenFamily F Kidx).step N = F.step N := rfl
  have ha_le : ∀ k : S, CL.aOf (atStep F μ N) (Xs k) N ≤ 1 := fun k => by
    have hlab := Hlab (atStep F μ N) hp N s_N s_lab Xs Um hE' k.1 (hS k.1 k.2)
    rw [hst] at hlab
    have hεh : F.step N ^ m ≤ F.step N := pow_le_of_le_one hh.le s_one (by omega)
    have hlab' : |CL.aOf (atStep F μ N) (Xs k) N + (((k.1 : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4 := by
      refine hlab.trans ?_
      have h1 : Cc * F.step N ^ m ≤ Cc * F.step N := mul_le_mul_of_nonneg_left hεh hCc0
      have h2 : Cc * F.step N ≤ Cc * (1 / (4 * (Cc + 1))) := mul_le_mul_of_nonneg_left s_cc hCc0
      have h3 : Cc * (1 / (4 * (Cc + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCc0]
      linarith only [h1, h2, h3]
    have hk0 : (0 : ℝ) ≤ ((k.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [(abs_le.mp hlab').2, hk0]
  have hcol_err : ∀ k : S, √(∑ i, (G i k - Um i k) ^ 2) ≤ Ccol' * F.step N ^ m := fun k => by
    have h1 := Hcol (atStep F μ N) hp (Xs k) (hS k.1 k.2) N s_N s_col (ha_le k) Xs Um hE' k.1 rfl
    rw [jbL2_eq_sqrt_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.le _))
  have hcol_norm : ∀ k : S, √(∑ i, G i k ^ 2) ≤ 2 :=
    col_norm_le_of_close hE.orth G (by positivity) (Hsm2 (F.step N) hh s_sm2) hcol_err
  have hX_gap : ∀ j : Fin N, c_gap * (frozenFamily F Kidx).step N ≤ Xs j.castSucc - Xs j.succ := fun j =>
    Hgap μ hμ N s_gap Xs Um hE j.castSucc j.succ (by simp)
  have hhat : ∀ k : S, |Xs k - Xs k| ≤ c_gap * (frozenFamily F Kidx).step N / 4 := fun _ => by
    rw [sub_self, abs_zero, hst]; positivity
  have hsmall : (thbCf * C0 / c_gap +
      (Fintype.card Unit : ℝ) * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c_gap) + Cd / cs))) *
      (frozenFamily F Kidx).step N ^ m ≤ 1 / 2 := by
    simpa [K_off, hst] using Hsm1 (F.step N) hh s_sm1
  obtain ⟨-, hoff⟩ := Hseam (atStep F μ N) hp N s_N s_seam Xs Um hE' hX_gap S hS
    (fun k => Xs k) hhat Unit (fun _ => r) (fun _ => hr_close) G R0 (fun _ => (frozenFamily F Kidx).bondA (atStep F μ N) N ((r : ℕ) : ℤ))
    (by simpa [Fintype.sum_unique] using hR) hCa hcs (by norm_num) hcol_norm hR0 (fun _ => ha)
    (fun j hj k => hfar j hj k.1 k.2) hsmall
  have hgauge := thb_seams_gauge hE.orth G (by positivity) hcol_err
  have hoff' : ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ ≤ K_off * F.step N ^ m * (2 * 2 + 2) := by
    simpa [K_off, hst] using hoff
  calc ‖G - Um.submatrix id (fun k : S => (k : Fin (N + 1)))‖
      ≤ ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ + Ccol' * F.step N ^ m := hgauge
    _ ≤ K_off * F.step N ^ m * (2 * 2 + 2) + Ccol' * F.step N ^ m := add_le_add hoff' le_rfl
    _ = (K_off * (2 * 2 + 2) + Ccol') * F.step N ^ m := by ring

/-- **Lower soft block Track B bound**: for `(CL, CR)` on `negFamily (frozenFamily F Kidx)`,
combining `softLo_local_residual`, `thb_seams_softLo_of_charts`, `soft_col_clause` on `negFamily`,
and `thb_seams_gauge` yields `‖G_S - Um_S‖ ≤ C * h^m` for any lower soft block `S` with margin `cs > 0`. -/
theorem trackB_softLo_block {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0' : ℝ}
    {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CL : SoftEdgeChart (negFamily (frozenFamily F Kidx)) (paramSet K t0') m q U V (fun _ => 1))
    (CR : SoftEdgeChart (mirrorFamily (negFamily (frozenFamily F Kidx))) (paramSet K t0') m q U V (fun _ => 1))
    (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    (hMC : SoftMirrorCorr CL CR) {r0 : ℕ}
    (hr0 : StdAssump (frozenFamily F Kidx) (paramSet K t0') (q / 2) r0)
    (hregL : SoftRowReg CL) (hregR : SoftRowReg CR)
    (hgap : EigGapBound F K) {cs : ℝ} (hcs : 0 < cs) :
    ∃ C h0 : ℝ, 0 ≤ C ∧ 0 < h0 ∧
      ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ h0 → F.step N ≤ t0' →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        IsEigenSystem (F.jacobiMat μ N) Xs Um →
      ∀ (S : Finset (Fin (N + 1))),
        (∀ k ∈ S, |Xs k - (frozenFamily F Kidx).bandLo (atStep F μ N)| ≤ CL.δ0) →
        (∀ j : Fin (N + 1), ¬(|Xs j - (frozenFamily F Kidx).bandLo (atStep F μ N)| ≤ CL.δ0) →
          ∀ k ∈ S, cs ≤ |Xs j - Xs k|) →
        let G : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
          (-1 : ℝ) ^ ((i : ℕ) : ℤ) *
            softColAt CL CR (atStep F μ N) (-Xs k) N (nearestRow (F.step N) (CL.uc (atStep F μ N))) (i : ℤ)
        ‖G - Um.submatrix id (fun k : S => (k : Fin (N + 1)))‖ ≤ C * F.step N ^ m := by
  have hr0_neg : StdAssump (negFamily (frozenFamily F Kidx)) (paramSet K t0') (q / 2) r0 :=
    stdAssump_neg hr0
  obtain ⟨c_gap, h_gap, hc_gap, hh_gap, Hgap⟩ := hgap
  obtain ⟨C0, Ca, h_loc, hC0, hCa, hh_loc, Hloc⟩ := softLo_local_residual CL CR hf hm hM hr0_neg hregL hregR
  obtain ⟨Cu1, Cu2, Cd1, Cd2, Cd, h_seam, hCu1, hCu2, hCd1, hCd2, hCd, hh_seam, Hseam⟩ :=
    thb_seams_softLo_of_charts CL CR hf hm hM hMC hr0 hc_gap
  obtain ⟨Ccol, h_col, hh_col, Hcol⟩ := soft_col_clause hf CL CR (fun h => h ^ m)
    (pow_small hm).1 (pow_small hm).2 (propThaSpliceSoft_proved CL CR) hm hM r0 hr0_neg
    (soft_env_data hf CL CR hm hM r0 hr0_neg)
  obtain ⟨Cc, h_lab, hCc0, hh_lab, Hlab⟩ := softSeam_label CL CR hf hm hM hr0_neg
  set Ccol' := max Ccol 0
  set K_off := thbCf * C0 / c_gap + 1 * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c_gap) + Cd / cs))
  have hKoff0 : 0 ≤ K_off := by
    have hwc : 0 ≤ weightedConst (1 / 4) := by unfold weightedConst; have := Real.pi_pos; norm_num; positivity
    have hcf : 0 ≤ thbCf := (Classical.choose_spec ThbMult.thb_multiplier_bound).1
    positivity
  obtain ⟨h_sm1, hh_sm1, Hsm1⟩ := exists_pow_small hm hKoff0 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨h_sm2, hh_sm2, Hsm2⟩ := exists_pow_small hm (le_max_right Ccol 0) one_pos
  have hN_step : 0 < F.step (max CL.N0 CR.N0) := FormalResearch.JB.stepSize_pos F.L_pos _
  have hη : 0 < CL.η := CL.consts_pos.2.1
  set h0 := min (min (min h_gap h_loc) (min h_seam h_col))
    (min (min h_lab (min 1 (1 / (4 * (Cc + 1))))) (min (min h_sm1 h_sm2) (min CL.η (F.step (max CL.N0 CR.N0)))))
  have hh0 : 0 < h0 :=
    lt_min (lt_min (lt_min hh_gap hh_loc) (lt_min hh_seam hh_col))
      (lt_min (lt_min hh_lab (lt_min one_pos (by positivity))) (lt_min (lt_min hh_sm1 hh_sm2) (lt_min hη hN_step)))
  refine ⟨K_off * (2 * 2 + 2) + Ccol', h0, by positivity, hh0, ?_⟩
  intro μ hμ N hNh hNt Xs Um hE S hS hfar G
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hp : atStep F μ N ∈ paramSet K t0' := by
    unfold atStep paramSet; exact ⟨hμ, by linarith only [hh, hNt], hNt⟩
  have hE' : IsEigenSystem ((frozenFamily F Kidx).jacobiMat (atStep F μ N) N) Xs Um := by
    unfold atStep; rw [frozenFamily_jacobiMat_at_step]; exact hE
  have hA := hNh.trans (min_le_left _ _)
  have hB := hNh.trans (min_le_right _ _)
  have s_gap : F.step N ≤ h_gap := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_loc : F.step N ≤ h_loc := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s_seam : F.step N ≤ h_seam := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s_col : F.step N ≤ h_col := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have s_lab : F.step N ≤ h_lab := hB.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_one : F.step N ≤ 1 := hB.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s_cc : F.step N ≤ 1 / (4 * (Cc + 1)) := hB.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have s_sm1 : F.step N ≤ h_sm1 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s_sm2 : F.step N ≤ h_sm2 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s_η : F.step N ≤ CL.η := hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s_N : max CL.N0 CR.N0 ≤ N := nat_le_of_step_le (hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have huc_in := CL.ucη_in (atStep F μ N) hp
  have hsm_uc : F.step N ≤ min (CL.uc (atStep F μ N)) (F.L - CL.uc (atStep F μ N)) / 2 := by
    have hL_eq : (negFamily (frozenFamily F Kidx)).L = F.L := rfl
    have : 2 * CL.η ≤ min (CL.uc (atStep F μ N)) (F.L - CL.uc (atStep F μ N)) :=
      le_min (by linarith only [huc_in.1]) (by linarith only [huc_in.2, hL_eq])
    linarith only [this, s_η]
  obtain ⟨r, hr_eq⟩ := nearestRow_in_finN hh (step_mul_succ F N)
    (by linarith only [huc_in.1, hη]) (by have hL_eq : (negFamily (frozenFamily F Kidx)).L = F.L := rfl; linarith only [huc_in.2, hη, hL_eq]) hsm_uc
  have hr_close : |uNode ((frozenFamily F Kidx).step N) ((r : ℕ) : ℤ) - CL.uc (atStep F μ N)| ≤ (frozenFamily F Kidx).step N / 2 := by
    rw [hr_eq]; exact nearestRow_close (F.step N) (CL.uc (atStep F μ N)) hh
  have hG_eq : G = Matrix.of fun (i : Fin (N + 1)) (k : S) =>
      (-1 : ℝ) ^ ((i : ℕ) : ℤ) * softColAt CL CR (atStep F μ N) (-Xs k) N ((r : ℕ) : ℤ) (i : ℤ) := by
    ext i k; simp [G, hr_eq]
  obtain ⟨R0, hR, hR0, ha⟩ := Hloc (atStep F μ N) hp N s_N s_loc Xs Um hE' S hS r hr_close
  rw [← hG_eq] at hR hR0
  have hst : (frozenFamily F Kidx).step N = F.step N := rfl
  have hst_neg : (negFamily (frozenFamily F Kidx)).step N = F.step N := rfl
  have ha_le : ∀ k : S, CL.aOf (atStep F μ N) (-Xs k) N ≤ 1 := fun k => by
    have hSk' : |negX Xs (Fin.rev k.1) - (negFamily (frozenFamily F Kidx)).bandHi (atStep F μ N)| ≤ CL.δ0 := by
      rw [near_neg]; simpa using hS k.1 k.2
    have hlab := Hlab (atStep F μ N) hp N s_N s_lab (negX Xs) (negU Um) hE'.neg (Fin.rev k.1) hSk'
    rw [hst_neg] at hlab
    have hεh : F.step N ^ m ≤ F.step N := pow_le_of_le_one hh.le s_one (by omega)
    have hlab' : |CL.aOf (atStep F μ N) (-Xs k) N + (((Fin.rev k.1 : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4 := by
      have hneg_eq : negX Xs (Fin.rev k.1) = -Xs k := by simp [negX]
      rw [hneg_eq] at hlab
      refine hlab.trans ?_
      have h1 : Cc * F.step N ^ m ≤ Cc * F.step N := mul_le_mul_of_nonneg_left hεh hCc0
      have h2 : Cc * F.step N ≤ Cc * (1 / (4 * (Cc + 1))) := mul_le_mul_of_nonneg_left s_cc hCc0
      have h3 : Cc * (1 / (4 * (Cc + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCc0]
      linarith only [h1, h2, h3]
    have hk0 : (0 : ℝ) ≤ ((Fin.rev k.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [(abs_le.mp hlab').2, hk0]
  have hcol_err : ∀ k : S, √(∑ i, (G i k - Um i k) ^ 2) ≤ Ccol' * F.step N ^ m := fun k => by
    have hSk' : |-Xs k - (negFamily (frozenFamily F Kidx)).bandHi (atStep F μ N)| ≤ CL.δ0 := by
      rw [Setting.negFamily_bandHi, show -Xs k - -(frozenFamily F Kidx).bandLo (atStep F μ N) = -(Xs k - (frozenFamily F Kidx).bandLo (atStep F μ N)) by ring, abs_neg]
      exact hS k.1 k.2
    have h1 := Hcol (atStep F μ N) hp (-Xs k) hSk' N s_N s_col (ha_le k) (negX Xs) (negU Um) hE'.neg
      (Fin.rev k.1) (by simp [negX])
    rw [jbL2_eq_sqrt_sum] at h1
    have hsum_eq : ∑ i : Fin (N + 1), (G i k - Um i k) ^ 2 =
        ∑ i : Fin (N + 1), (softColAt CL CR (atStep F μ N) (-Xs k) N (nearestRow (F.step N) (CL.uc (atStep F μ N))) (i : ℤ) -
          negU Um i (Fin.rev k.1)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [G, Matrix.of_apply, negU, Fin.rev_rev, zpow_natCast]
      have hsq : gsg i.val * gsg i.val = 1 := gsg_sq i.val
      change (gsg i.val * softColAt CL CR (atStep F μ N) (-Xs k) N (nearestRow (F.step N) (CL.uc (atStep F μ N))) (i : ℤ) - Um i k) ^ 2 =
        (softColAt CL CR (atStep F μ N) (-Xs k) N (nearestRow (F.step N) (CL.uc (atStep F μ N))) (i : ℤ) - gsg i.val * Um i k) ^ 2
      linear_combination (softColAt CL CR (atStep F μ N) (-Xs k) N (nearestRow (F.step N) (CL.uc (atStep F μ N))) (i : ℤ) ^ 2 -
        Um i k ^ 2) * hsq
    rw [hsum_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.le _))
  have hcol_norm : ∀ k : S, √(∑ i, G i k ^ 2) ≤ 2 :=
    col_norm_le_of_close hE.orth G (by positivity) (Hsm2 (F.step N) hh s_sm2) hcol_err
  have hX_gap : ∀ j : Fin N, c_gap * (frozenFamily F Kidx).step N ≤ Xs j.castSucc - Xs j.succ := fun j =>
    Hgap μ hμ N s_gap Xs Um hE j.castSucc j.succ (by simp)
  have hhat : ∀ k : S, |Xs k - Xs k| ≤ c_gap * (frozenFamily F Kidx).step N / 4 := fun _ => by
    rw [sub_self, abs_zero, hst]; positivity
  have hsmall : (thbCf * C0 / c_gap +
      (Fintype.card Unit : ℝ) * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c_gap) + Cd / cs))) *
      (frozenFamily F Kidx).step N ^ m ≤ 1 / 2 := by
    simpa [K_off, hst] using Hsm1 (F.step N) hh s_sm1
  obtain ⟨-, hoff⟩ := Hseam (atStep F μ N) hp N s_N s_seam Xs Um hE' hX_gap S hS
    (fun k => Xs k) hhat Unit (fun _ => r) (fun _ => hr_close) G R0 (fun _ => (frozenFamily F Kidx).bondA (atStep F μ N) N ((r : ℕ) : ℤ))
    (by simpa [Fintype.sum_unique] using hR) hCa hcs (by norm_num) hcol_norm hR0 (fun _ => ha)
    (fun j hj k => hfar j hj k.1 k.2) hsmall
  have hgauge := thb_seams_gauge hE.orth G (by positivity) hcol_err
  have hoff' : ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ ≤ K_off * F.step N ^ m * (2 * 2 + 2) := by
    simpa [K_off, hst] using hoff
  calc ‖G - Um.submatrix id (fun k : S => (k : Fin (N + 1)))‖
      ≤ ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ + Ccol' * F.step N ^ m := hgauge
    _ ≤ K_off * F.step N ^ m * (2 * 2 + 2) + Ccol' * F.step N ^ m := add_le_add hoff' le_rfl
    _ = (K_off * (2 * 2 + 2) + Ccol') * F.step N ^ m := by ring

end PerBlock

/-! ### Full Track B assembly and polar factor (`thmB_trackB`) -/

section Assembly

/-- Disjoint block decomposition of `compMatrix - Um` into the `CI.nb + 2` padded blocks. -/
lemma compMatrix_sub_eq_sum_blocks {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ}
    {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ)
    (μ : Par) (N : ℕ) (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    compMatrix CI spl μ N Xs - Um =
      (∑ ν : Fin CI.nb, padColsTB (bulkBlockM CI Xs ν)
        ((Matrix.of fun (i : Fin (N + 1)) (k : bulkBlockM CI Xs ν) =>
            bulkColAt (CI.bulkL ν) (CI.bulkR ν) (atStep F μ N) (Xs k) N (nearestRow (F.step N) (spl ν)) (i : ℤ)) -
          Um.submatrix id (fun k : bulkBlockM CI Xs ν => (k : Fin (N + 1))))) +
      padColsTB (softUpBlockM CI Xs)
        ((Matrix.of fun (i : Fin (N + 1)) (k : softUpBlockM CI Xs) =>
            softColAt CI.softUpL CI.softUpR (atStep F μ N) (Xs k) N (nearestRow (F.step N) (CI.softUpL.uc (atStep F μ N))) (i : ℤ)) -
          Um.submatrix id (fun k : softUpBlockM CI Xs => (k : Fin (N + 1)))) +
      padColsTB (softLoBlockM CI Xs)
        ((Matrix.of fun (i : Fin (N + 1)) (k : softLoBlockM CI Xs) =>
            (-1 : ℝ) ^ ((i : ℕ) : ℤ) * softColAt CI.softLoL CI.softLoR (atStep F μ N) (-Xs k) N
              (nearestRow (F.step N) (CI.softLoL.uc (atStep F μ N))) (i : ℤ)) -
          Um.submatrix id (fun k : softLoBlockM CI Xs => (k : Fin (N + 1)))) := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, padColsTB, Matrix.of_apply,
    Matrix.submatrix_apply, id_eq]
  rcases block_partition_cases CI Xs k with ⟨ν, hν⟩ | hup | hlo
  · have hsum : (∑ ν' : Fin CI.nb, if hk : k ∈ bulkBlockM CI Xs ν' then
        bulkColAt (CI.bulkL ν') (CI.bulkR ν') (atStep F μ N) (Xs k) N (nearestRow (F.step N) (spl ν')) (i : ℤ) - Um i k
        else 0) =
        bulkColAt (CI.bulkL ν) (CI.bulkR ν) (atStep F μ N) (Xs k) N (nearestRow (F.step N) (spl ν)) (i : ℤ) - Um i k := by
      rw [Finset.sum_eq_single ν]
      · simp [hν]
      · intro ν' _ hne
        have hnot : k ∉ bulkBlockM CI Xs ν' := Finset.disjoint_left.mp (bulkBlockM_disjoint CI Xs hne.symm) hν
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ ν) h
    have hnotUp : k ∉ softUpBlockM CI Xs := Finset.disjoint_left.mp (bulkBlockM_disjoint_softUp CI Xs ν) hν
    have hnotLo : k ∉ softLoBlockM CI Xs := Finset.disjoint_left.mp (bulkBlockM_disjoint_softLo CI Xs ν) hν
    rw [hsum, dite_eq_right_iff.mpr (fun h => absurd h hnotUp), dite_eq_right_iff.mpr (fun h => absurd h hnotLo)]
    simp only [add_zero, compMatrix, Matrix.of_apply]
    rw [compColumn_bulk CI spl μ N Xs ν hν]
  · have hsum : (∑ ν' : Fin CI.nb, if hk : k ∈ bulkBlockM CI Xs ν' then
        bulkColAt (CI.bulkL ν') (CI.bulkR ν') (atStep F μ N) (Xs k) N (nearestRow (F.step N) (spl ν')) (i : ℤ) - Um i k
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun ν' _ => ?_
      have hnot : k ∉ bulkBlockM CI Xs ν' := Finset.disjoint_right.mp (bulkBlockM_disjoint_softUp CI Xs ν') hup
      simp [hnot]
    have hnotLo : k ∉ softLoBlockM CI Xs := Finset.disjoint_left.mp (softUpBlockM_disjoint_softLo CI Xs) hup
    rw [hsum, zero_add, dite_eq_left_iff.mpr (fun h => absurd hup h),
        dite_eq_right_iff.mpr (fun h => absurd h hnotLo), add_zero]
    simp only [compMatrix, Matrix.of_apply]
    rw [compColumn_softUp CI spl μ N Xs hup]
  · have hsum : (∑ ν' : Fin CI.nb, if hk : k ∈ bulkBlockM CI Xs ν' then
        bulkColAt (CI.bulkL ν') (CI.bulkR ν') (atStep F μ N) (Xs k) N (nearestRow (F.step N) (spl ν')) (i : ℤ) - Um i k
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun ν' _ => ?_
      have hnot : k ∉ bulkBlockM CI Xs ν' := Finset.disjoint_right.mp (bulkBlockM_disjoint_softLo CI Xs ν') hlo
      simp [hnot]
    have hnotUp : k ∉ softUpBlockM CI Xs := Finset.disjoint_right.mp (softUpBlockM_disjoint_softLo CI Xs) hlo
    rw [hsum, zero_add, dite_eq_right_iff.mpr (fun h => absurd h hnotUp), zero_add,
        dite_eq_left_iff.mpr (fun h => absurd hlo h)]
    simp only [compMatrix, Matrix.of_apply]
    rw [compColumn_softLo CI spl μ N Xs hlo]

/-- **Paper J, Theorem B (`thm:B`), public same-order proof** (`thmB.tex`, Section `sec:thb-proof`):
for a single order-`m` chart bundle `CI : ChartInputs` (with `TrackBInputs CI` and `EigGapBound F K`),
the comparison matrix `G_m = compMatrix CI spl μ N Xs` satisfies:
1. `‖G_m - U‖ ≤ C h^m`;
2. its orthogonal polar factor `Ũ_m = G_m (G_mᵀ G_m)^{-1/2}` is orthogonal (`Ũ_mᵀ Ũ_m = 1`);
3. `‖Ũ_m - U‖ ≤ 2 C h^m`. -/
theorem thmB_trackB {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 m q U V cPC CPC)
    (spl : Fin CI.nb → ℝ)
    (hTB : TrackBInputs CI) (hgap : EigGapBound F K)
    (hm : 1 ≤ m) (hKidx : Kidx = (m + 1) / 2) (hq : q = 2 * Kidx)
    (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K Kidx)
    (hsp : ∀ ν : Fin CI.nb, (CI.bulkL ν).c' < spl ν ∧ spl ν < (CI.bulkL ν).c) :
    ∃ C hm_rad : ℝ, 0 < hm_rad ∧ C * hm_rad ^ m < 1 ∧
      ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ hm_rad → F.step N ≤ t0 →
        ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
          IsEigenSystem (F.jacobiMat μ N) Xs Um →
          let G := compMatrix CI spl μ N Xs
          ‖G - Um‖ ≤ C * F.step N ^ m ∧
          (G * (CFC.sqrt (Gᵀ * G))⁻¹)ᵀ * (G * (CFC.sqrt (Gᵀ * G))⁻¹) = 1 ∧
          ‖G * (CFC.sqrt (Gᵀ * G))⁻¹ - Um‖ ≤ 2 * C * F.step N ^ m := by
  by_cases ht0 : t0 ≤ 0
  · refine ⟨0, 1, one_pos, by norm_num, fun μ _ N _ hNt => ?_⟩
    exact absurd (lt_of_lt_of_le (FormalResearch.JB.stepSize_pos F.L_pos N) hNt) (not_lt.mpr ht0)
  push Not at ht0
  -- 1. Column margins `(ε, δ)` and frozen parameter radius `t0'`
  have hM_ex := exists_hasMargin CI hK hH hD ht0
  have hM := marginPair_spec CI hM_ex
  have hδ_pos : 0 < marginDel CI := hM.1
  have hε_pos : 0 < marginEps CI := lt_of_lt_of_le hM.1 hM.2.1
  obtain ⟨t1, ht1_pos, ht1_le, hcov_m⟩ := hM.2.2.2
  obtain ⟨r0, hfr⟩ := hD.frozen
  obtain ⟨t2, ht2_pos, hstd2⟩ := HypMorse.frozenStandard_of_reg F K Kidx r0 hK hH hfr
  set t0' := min t1 t2
  have ht0'_pos : 0 < t0' := lt_min ht1_pos ht2_pos
  have hsub_t0 : paramSet K t0' ⊆ paramSet K t0 := fun p hp =>
    ⟨hp.1, Set.Icc_subset_Icc (by linarith [min_le_left t1 t2, ht1_le]) ((min_le_left t1 t2).trans ht1_le) hp.2⟩
  have hsub_t1 : paramSet K t0' ⊆ paramSet K t1 := fun p hp =>
    ⟨hp.1, Set.Icc_subset_Icc (by linarith [min_le_left t1 t2]) (min_le_left t1 t2) hp.2⟩
  have hsub_t2 : paramSet K t0' ⊆ paramSet K t2 := fun p hp =>
    ⟨hp.1, Set.Icc_subset_Icc (by linarith [min_le_right t1 t2]) (min_le_right t1 t2) hp.2⟩
  have hH_t0' : HypOn (frozenFamily F Kidx) (paramSet K t0') := by
    obtain ⟨g, hg⟩ := hstd2.2.2
    exact ⟨g, fun p hp => hg p (hsub_t2 hp)⟩
  have hstd_Kidx : StdAssump (frozenFamily F Kidx) (paramSet K t0') Kidx r0 :=
    ⟨hK.prod isCompact_Icc, EK_mono_set hstd2.2.1 hsub_t2, hH_t0'⟩
  have hstd_m2 : StdAssump (frozenFamily F Kidx) (paramSet K t0') (m / 2) r0 :=
    ⟨hstd_Kidx.1, EK_mono_idx hstd_Kidx.1 hstd_Kidx.2.1 (by omega), hstd_Kidx.2.2⟩
  have hstd_q2 : StdAssump (frozenFamily F Kidx) (paramSet K t0') (q / 2) r0 := by
    have : q / 2 = Kidx := by omega
    rw [this]; exact hstd_Kidx
  have hstd_q2_neg : StdAssump (negFamily (frozenFamily F Kidx)) (paramSet K t0') (q / 2) r0 :=
    stdAssump_neg hstd_q2
  -- 2. Step 0 eigenvalue location on `paramSet K t0'`
  obtain ⟨Cz, h_z, hh_z, Hz⟩ := stepZero (frozenFamily F Kidx) (paramSet K t0') (q / 2) r0 hstd_q2
  set Cz' := max Cz 0
  obtain ⟨h_zUp, hh_zUp, HzUp⟩ := exists_pow_small (m := 2) (by norm_num) (le_max_right Cz 0) CI.softUpL.consts_pos.1
  obtain ⟨h_zLo, hh_zLo, HzLo⟩ := exists_pow_small (m := 2) (by norm_num) (le_max_right Cz 0) CI.softLoL.consts_pos.1
  -- 3. Per-block bounds: bulk blocks `ν : Fin CI.nb`, upper soft, lower soft
  have hbulk_all : ∀ ν : Fin CI.nb, ∃ C h0 : ℝ, 0 ≤ C ∧ 0 < h0 ∧
      ∀ μ ∈ K, ∀ N : ℕ, F.step N ≤ h0 → F.step N ≤ t0' →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        IsEigenSystem (F.jacobiMat μ N) Xs Um →
        let S := bulkBlockM CI Xs ν
        let G : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
          bulkColAt (CI.bulkL ν) (CI.bulkR ν) (atStep F μ N) (Xs k) N (nearestRow (F.step N) (spl ν)) (i : ℤ)
        ‖G - Um.submatrix id (fun k : S => (k : Fin (N + 1)))‖ ≤ C * F.step N ^ m := by
    intro ν
    obtain ⟨C, h0, hC0, hh0, H⟩ := trackB_bulk_block
      ((CI.bulkL ν).restrict hsub_t0) ((CI.bulkR ν).restrict hsub_t0)
      hm (CI.overlap_match ν) hstd_m2
      ((hTB.bulkL_reg ν).restrict hsub_t0) ((hTB.bulkR_reg ν).restrict hsub_t0)
      hgap (hsp ν) hδ_pos
    refine ⟨C, h0, hC0, hh0, fun μ hμ N hNh hNt Xs Um hE => ?_⟩
    exact H μ hμ N hNh hNt Xs Um hE (bulkBlockM CI Xs ν)
      (fun k hk => (bulkBlockM_near_and_far CI hM Xs ν hk).1)
      (fun j hj k hk => (bulkBlockM_near_and_far CI hM Xs ν hk).2 j hj)
  choose C_b h_b hCb0 hhb0 Hb using hbulk_all
  obtain ⟨C_up, h_up, hCup0, hhup0, Hup⟩ := trackB_softUp_block
    (CI.softUpL.restrictSub hsub_t0) (CI.softUpR.restrictSub hsub_t0)
    CI.pc hm (softMirror_restrictSub CI.mirror_up hsub_t0) (hTB.mirrorCorr_up.restrictSub hsub_t0)
    hstd_q2 (hTB.softUpL_reg.restrictSub hsub_t0) (hTB.softUpR_reg.restrictSub hsub_t0)
    hgap hε_pos
  obtain ⟨C_lo, h_lo, hClo0, hhlo0, Hlo⟩ := trackB_softLo_block
    (CI.softLoL.restrictSub hsub_t0) (CI.softLoR.restrictSub hsub_t0)
    CI.pc hm (softMirror_restrictSub CI.mirror_lo hsub_t0) (hTB.mirrorCorr_lo.restrictSub hsub_t0)
    hstd_q2 (hTB.softLoL_reg.restrictSub hsub_t0) (hTB.softLoR_reg.restrictSub hsub_t0)
    hgap hε_pos
  have hbulk_rad : ∃ hb : ℝ, 0 < hb ∧ ∀ ν : Fin CI.nb, hb ≤ h_b ν := by
    by_cases hne : (Finset.univ : Finset (Fin CI.nb)).Nonempty
    · refine ⟨Finset.univ.inf' hne h_b, ?_, fun ν => Finset.inf'_le h_b (Finset.mem_univ ν)⟩
      rw [Finset.lt_inf'_iff]
      intro ν _; exact hhb0 ν
    · exact ⟨1, one_pos, fun ν => absurd ⟨ν, Finset.mem_univ ν⟩ hne⟩
  obtain ⟨hb_min, hhb_min, Hhb_min⟩ := hbulk_rad
  set C := (∑ ν : Fin CI.nb, C_b ν) + C_up + C_lo
  have hC0 : 0 ≤ C := add_nonneg (add_nonneg (Finset.sum_nonneg fun ν _ => hCb0 ν) hCup0) hClo0
  set h_all := min (min (min hb_min h_up) (min h_lo t0')) (min (min h_z h_zUp) h_zLo)
  have hh_all : 0 < h_all :=
    lt_min (lt_min (lt_min hhb_min hhup0) (lt_min hhlo0 ht0'_pos)) (lt_min (lt_min hh_z hh_zUp) hh_zLo)
  set hm_rad := min h_all (min 1 (1 / (C + 1)))
  have hhm_rad : 0 < hm_rad := lt_min hh_all (lt_min one_pos (by positivity))
  have hlt1 : C * hm_rad ^ m < 1 := by
    have h1 : hm_rad ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : hm_rad ≤ 1 / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hpow : hm_rad ^ m ≤ hm_rad := pow_le_of_le_one hhm_rad.le h1 (by omega)
    have h3 : C * hm_rad ^ m ≤ C * (1 / (C + 1)) :=
      (mul_le_mul_of_nonneg_left hpow hC0).trans (mul_le_mul_of_nonneg_left h2 hC0)
    have h4 : C * (1 / (C + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  refine ⟨C, hm_rad, hhm_rad, hlt1, ?_⟩
  intro μ hμ N hNh _ Xs Um hE G
  have hh : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hNh_all : F.step N ≤ h_all := hNh.trans (min_le_left _ _)
  have hNt' : F.step N ≤ t0' := hNh_all.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have s_up : F.step N ≤ h_up := hNh_all.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s_lo : F.step N ≤ h_lo := hNh_all.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s_b : F.step N ≤ hb_min := hNh_all.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s_z : F.step N ≤ h_z := hNh_all.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s_zUp : F.step N ≤ h_zUp := hNh_all.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s_zLo : F.step N ≤ h_zLo := hNh_all.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp' : atStep F μ N ∈ paramSet K t0' := by
    unfold atStep paramSet; exact ⟨hμ, by linarith only [hh, hNt'], hNt'⟩
  have hE' : IsEigenSystem ((frozenFamily F Kidx).jacobiMat (atStep F μ N) N) Xs Um := by
    unfold atStep; rw [frozenFamily_jacobiMat_at_step]; exact hE
  have hspecUp : ∀ j : Fin (N + 1), Xs j ≤ (frozenFamily F Kidx).bandHi (atStep F μ N) + CI.softUpL.δ0 := fun j => by
    have hz := (Hz (atStep F μ N) hp' N s_z Xs Um hE' j).2
    have h1 : Cz * F.step N ^ 2 ≤ Cz' * F.step N ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : Cz' * F.step N ^ 2 ≤ CI.softUpL.δ0 := HzUp (F.step N) hh s_zUp
    have hst : (frozenFamily F Kidx).step N = F.step N := rfl
    rw [hst] at hz; linarith only [hz, h1, h2]
  have hspecLo : ∀ j : Fin (N + 1), (frozenFamily F Kidx).bandLo (atStep F μ N) - CI.softLoL.δ0 ≤ Xs j := fun j => by
    have hz := (Hz (atStep F μ N) hp' N s_z Xs Um hE' j).1
    have h1 : Cz * F.step N ^ 2 ≤ Cz' * F.step N ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : Cz' * F.step N ^ 2 ≤ CI.softLoL.δ0 := HzLo (F.step N) hh s_zLo
    have hst : (frozenFamily F Kidx).step N = F.step N := rfl
    rw [hst] at hz; linarith only [hz, h1, h2]
  have hcov_p := hcov_m (atStep F μ N) (hsub_t1 hp')
  -- 4. Disjoint block norm bound
  let Eb : Fin CI.nb → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun ν =>
    padColsTB (bulkBlockM CI Xs ν)
      ((Matrix.of fun (i : Fin (N + 1)) (k : bulkBlockM CI Xs ν) =>
          bulkColAt (CI.bulkL ν) (CI.bulkR ν) (atStep F μ N) (Xs k) N (nearestRow (F.step N) (spl ν)) (i : ℤ)) -
        Um.submatrix id (fun k : bulkBlockM CI Xs ν => (k : Fin (N + 1))))
  let Eup : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    padColsTB (softUpBlockM CI Xs)
      ((Matrix.of fun (i : Fin (N + 1)) (k : softUpBlockM CI Xs) =>
          softColAt CI.softUpL CI.softUpR (atStep F μ N) (Xs k) N (nearestRow (F.step N) (CI.softUpL.uc (atStep F μ N))) (i : ℤ)) -
        Um.submatrix id (fun k : softUpBlockM CI Xs => (k : Fin (N + 1))))
  let Elo : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    padColsTB (softLoBlockM CI Xs)
      ((Matrix.of fun (i : Fin (N + 1)) (k : softLoBlockM CI Xs) =>
          (-1 : ℝ) ^ ((i : ℕ) : ℤ) * softColAt CI.softLoL CI.softLoR (atStep F μ N) (-Xs k) N
            (nearestRow (F.step N) (CI.softLoL.uc (atStep F μ N))) (i : ℤ)) -
        Um.submatrix id (fun k : softLoBlockM CI Xs => (k : Fin (N + 1))))
  have hEb : ∀ ν : Fin CI.nb, ‖Eb ν‖ ≤ C_b ν * F.step N ^ m := fun ν =>
    (norm_padColsTB_le _ _).trans (Hb ν μ hμ N (s_b.trans (Hhb_min ν)) hNt' Xs Um hE)
  have hEup : ‖Eup‖ ≤ C_up * F.step N ^ m :=
    (norm_padColsTB_le _ _).trans (Hup μ hμ N s_up hNt' Xs Um hE (softUpBlockM CI Xs)
      (fun k hk => (softUpBlockM_near_and_far CI hM hcov_p.1 Xs hspecUp hk).1)
      (fun j hj k hk => (softUpBlockM_near_and_far CI hM hcov_p.1 Xs hspecUp hk).2 j hj))
  have hElo : ‖Elo‖ ≤ C_lo * F.step N ^ m :=
    (norm_padColsTB_le _ _).trans (Hlo μ hμ N s_lo hNt' Xs Um hE (softLoBlockM CI Xs)
      (fun k hk => (softLoBlockM_near_and_far CI hM hcov_p.2 Xs hspecLo hk).1)
      (fun j hj k hk => (softLoBlockM_near_and_far CI hM hcov_p.2 Xs hspecLo hk).2 j hj))
  have hGU : ‖G - Um‖ ≤ C * F.step N ^ m := by
    have hdec : G - Um = (∑ ν : Fin CI.nb, Eb ν) + Eup + Elo :=
      compMatrix_sub_eq_sum_blocks CI spl μ N Xs Um
    rw [hdec]
    have htri1 := norm_add_le ((∑ ν : Fin CI.nb, Eb ν) + Eup) Elo
    have htri2 := norm_add_le (∑ ν : Fin CI.nb, Eb ν) Eup
    have hsum_le : ‖∑ ν : Fin CI.nb, Eb ν‖ ≤ (∑ ν : Fin CI.nb, C_b ν) * F.step N ^ m := by
      calc ‖∑ ν : Fin CI.nb, Eb ν‖ ≤ ∑ ν : Fin CI.nb, ‖Eb ν‖ := norm_sum_le _ _
        _ ≤ ∑ ν : Fin CI.nb, C_b ν * F.step N ^ m := Finset.sum_le_sum fun ν _ => hEb ν
        _ = (∑ ν : Fin CI.nb, C_b ν) * F.step N ^ m := (Finset.sum_mul ..).symm
    have hC_eq : C * F.step N ^ m = (∑ ν : Fin CI.nb, C_b ν) * F.step N ^ m + C_up * F.step N ^ m + C_lo * F.step N ^ m := by
      dsimp only [C]; ring
    linarith only [htri1, htri2, hsum_le, hEup, hElo, hC_eq]
  -- 5. Polar factor (`lem:thb-polar`, `jb_polar`)
  have hGU_lt1 : ‖G - Um‖ < 1 := by
    have hpow : F.step N ^ m ≤ hm_rad ^ m := pow_le_pow_left₀ hh.le hNh m
    have h1 : C * F.step N ^ m ≤ C * hm_rad ^ m := mul_le_mul_of_nonneg_left hpow hC0
    linarith only [hGU, h1, hlt1]
  obtain ⟨-, horth, -, -, hpol, -, -⟩ := FormalResearch.JB.jb_polar G Um hE.orth hGU_lt1
  refine ⟨hGU, horth, hpol.trans (by linarith only [hGU])⟩

end Assembly

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.trackB_bulk_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.trackB_bulk_block

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.trackB_softUp_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.trackB_softUp_block

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.trackB_softLo_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.trackB_softLo_block

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thmB_trackB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thmB_trackB

end FormalResearch.JacobiEigenvectors.TheoremB

end
