module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.SpliceBulk
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSeams

/-!
# Paper J, Theorem B, proof of `thm:B`, "Bulk seam": the two seam bounds (inputs of `lem:thb-seams`)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, proof of `thm:B` (`sec:thb-proof`), paragraph **Bulk seam**,
from `prop:tha-splice` (a), the Weber envelopes and normalisation, and `prop:tha-W`.  Claim class: **proved**
(from `propThaSpliceBulk_proved`, `propThaW`, `ladder_phi_bound`, `M_osc`).

## Statement formalised

At a bulk splice row `r` (a row with `r` and `r + 1` in the overlap window `{c' <= u_n <= c}` of the block chart), uniformly in
`N`, `mu in K` (`p in P`), the column energy `X in [Jlo, Jhi]`, the column and the row:

* `bulk_row_d`, `bulkSeam_d`: `|d_{r,k}| + |d_{r+1,k}| <= C_D h^m sqrt h`, where `d_i = (F_L - F_R)_i = bulkSeamD` is the difference of
  the two normalised local profiles `F_L = psi-hat^L / N-hat`, `F_R = kappa-hat psi-hat^R / N-hat` (the columns of the comparison
  matrix `bulkColAt` are `F_L` for `n <= r` and `F_R` for `n > r`, `bulkColAt_eq_prof`);
* `bulk_row_U`, `bulkSeam_U`: `|U_{r,j}| + |U_{r+1,j}| <= C_U sqrt h` for every `j` whose energy lies in the chart interval
  `[Jlo, Jhi]` (the chart interval is the "slightly enlarged" interval when the block's columns lie in the interior);
* `bulkSeam_hd_of_entries`: `sqrt(sum_k d0_k^2) + sqrt(sum_k d1_k^2) <= C_d h^m` from the entry bounds, since a block has at most `N + 1 = L/h`
  columns;
* `bulkSeam_inputs`: the three hypotheses `hd`, `hd'`, `hu` of `thb_seams_bulk_final` in exactly their shape (for a block `S` of
  columns, a seam family `r : sigma -> Fin N` with all rows in the window and `d0 s k = d_{r s, k}`, `d1 s k = d_{r s + 1, k}`);
* `thb_seams_bulk_of_charts`: `thb_seams_bulk_final` with `hd`, `hd'`, `hu` discharged by `bulkSeam_inputs` (the type-check that the
  shapes plug in);
* `bulkSeam_hfar`: the far separation `hfar` from a margin of the block energies to the chart interval;
* `splice_rows_in_window`: for a splice position `c' < sp < c` the rows `nearestRow h sp` and `nearestRow h sp + 1` lie in the
  window as soon as `h <= min (2 (sp - c')) (2 (c - sp) / 3)` (and `N` is the lattice with `h (N+1) = L`).

## Differences from the paper

* The paper's extension of the two profiles by one row for `r = n_nu^+` (using the exact order-`m` local defect) is **not** needed
  and **not** formalised: the splice here is strictly inside the overlap (`ChartPair.SplicesInWindow`, finding F-B10), hence both
  rows lie in the overlap and the bound at both rows is `bulk_row_d` itself.  The endpoint case `sp = c'` or `sp = c`
  (`Splices.spl_mem` allows it) is an open input of Track B, see the final report.
* Constants are existentially quantified before `N`, `p`, the column and the row, as in `PropThaSpliceBulk`; the statements are for
  one block chart `CL`, `CR`; they take `StdAssump Fz P (m / 2) rs` (`IsCompact P`, `EK`, `HypOn`) as the hypothesis of
  `prop:tha-W`, and `1 <= m` and the mirror overlap `hcoup`.
* "`near j`" is `X_j in [Jlo, Jhi]` (the chart interval of the block); the separation `hfar` of the remaining energies needs the
  block's columns to have a positive margin inside that interval (`bulkSeam_hfar`); `ChartInputs.blocks` (least block containing `X`)
  does not provide it, see the final report.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA
open scoped Classical Matrix.Norms.L2Operator
open Matrix FormalResearch.MatrixAnalysis

variable {Par : Type*} [TopologicalSpace Par]

/-! ### The normalised profiles and the seam difference -/

section Defs

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : BulkWeberChart Fz P Jlo Jhi m U V) (CR : BulkWeberChart (mirrorFamily Fz) P Jlo Jhi m U V)

/-- The normalised left profile `F_L = psi-hat^L / N-hat` of the bulk column at energy `X` (fixed, splice-independent normaliser). -/
def bulkProfL (p : Par × ℝ) (X : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  CL.psiHatL p X N i / bulkNorm CL CR p X N

/-- The normalised right profile `F_R = kappa-hat psi-hat^R / N-hat`. -/
def bulkProfR (p : Par × ℝ) (X : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  bulkKappa CL CR p X N * bulkSeqR CR p X N i / bulkNorm CL CR p X N

/-- The seam difference of the paper, `d_i = (F_L - F_R)_i` (proof of `thm:B`, "Bulk seam"). -/
def bulkSeamD (p : Par × ℝ) (X : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  bulkProfL CL CR p X N i - bulkProfR CL CR p X N i

theorem bulkSeamD_eq (p : Par × ℝ) (X : ℝ) (N : ℕ) (i : ℤ) :
    bulkSeamD CL CR p X N i =
      (CL.psiHatL p X N i - bulkKappa CL CR p X N * bulkSeqR CR p X N i) / bulkNorm CL CR p X N := by
  unfold bulkSeamD bulkProfL bulkProfR
  rw [sub_div]

/-- The column of the comparison matrix at splice row `ns` is `F_L` up to `ns` and `F_R` after it. -/
theorem bulkColAt_eq_prof (p : Par × ℝ) (X : ℝ) (N : ℕ) (ns n : ℤ) :
    bulkColAt CL CR p X N ns n = if n ≤ ns then bulkProfL CL CR p X N n else bulkProfR CL CR p X N n := by
  unfold bulkColAt glueVecAt bulkProfL bulkProfR bulkNorm bulkKappa
  by_cases h : n ≤ ns <;> simp [h]

end Defs

/-! ### Rows of the splice -/

/-- The node of the nearest row is within `h / 2` of the position. -/
theorem nearestRow_uNode_bounds (h sp : ℝ) (hh : 0 < h) :
    sp - h / 2 ≤ uNode h (nearestRow h sp) ∧ uNode h (nearestRow h sp) ≤ sp + h / 2 := by
  have h1 := abs_sub_round (sp / h - 1 / 2)
  rw [abs_le] at h1
  unfold uNode nearestRow
  have e : sp = (sp / h - 1 / 2 + 1 / 2) * h := by field_simp; ring
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1.2 hh.le]
  · nlinarith [mul_le_mul_of_nonneg_right h1.1 hh.le]

/-- **The splice rows lie in the window**: for `c' < sp < c` and `h <= min (2 (sp - c')) (2 (c - sp) / 3)`, `h (N + 1) = L`, `c < L`,
the rows `nearestRow h sp` and `nearestRow h sp + 1` belong to the window `bulkWindow CL N`. -/
theorem splice_rows_in_window {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
    (CL : BulkWeberChart Fz P Jlo Jhi m U V) (N : ℕ) {sp : ℝ} (hsp : CL.c' < sp ∧ sp < CL.c)
    (hst : 0 < Fz.step N) (hs1 : Fz.step N ≤ 2 * (sp - CL.c')) (hs2 : Fz.step N ≤ 2 * (CL.c - sp) / 3) :
    nearestRow (Fz.step N) sp ∈ bulkWindow CL N ∧ nearestRow (Fz.step N) sp + 1 ∈ bulkWindow CL N := by
  have hLs : Fz.step N * ((N : ℝ) + 1) = Fz.L := step_mul_succ Fz N
  have hcL : CL.c < Fz.L := by linarith [CL.consts_pos.2.2.2.1, CL.consts_pos.2.2.1]
  have hc'0 : 0 < CL.c' := CL.consts_pos.1
  obtain ⟨hb1, hb2⟩ := nearestRow_uNode_bounds (Fz.step N) sp hst
  set ns := nearestRow (Fz.step N) sp with hns
  have hu1 : uNode (Fz.step N) (ns + 1) = uNode (Fz.step N) ns + Fz.step N := by
    unfold uNode; push_cast; ring
  have hlo : CL.c' ≤ uNode (Fz.step N) ns := by linarith
  have hhi : uNode (Fz.step N) (ns + 1) ≤ CL.c := by linarith
  have hlo1 : CL.c' ≤ uNode (Fz.step N) (ns + 1) := by linarith
  have hns0 : 0 ≤ ns := by
    by_contra hneg
    push Not at hneg
    have : (ns : ℝ) + 1 / 2 ≤ -1 / 2 := by
      have : (ns : ℝ) ≤ -1 := by exact_mod_cast (by omega : ns ≤ -1)
      linarith
    unfold uNode at hlo
    nlinarith [mul_le_mul_of_nonneg_right this hst.le]
  have hnsN : ns + 1 ≤ (N : ℤ) := by
    by_contra hneg
    push Not at hneg
    have h2 : (N : ℝ) + 1 ≤ (ns : ℝ) + 1 := by exact_mod_cast (by omega : (N : ℤ) + 1 ≤ ns + 1)
    unfold uNode at hhi
    push_cast at hhi
    nlinarith [mul_le_mul_of_nonneg_right h2 hst.le]
  have hhiq : uNode (Fz.step N) ns ≤ CL.c := by linarith
  constructor
  · unfold bulkWindow rowsOf
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hns0, by omega⟩, hlo, hhiq⟩
  · unfold bulkWindow rowsOf
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnsN⟩, hlo1, hhi⟩

/-! ### Single-row bounds -/

section Rows

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : BulkWeberChart Fz P Jlo Jhi m U V) (CR : BulkWeberChart (mirrorFamily Fz) P Jlo Jhi m U V)

/-- The envelope `M` of the left chart on a window row is at most `C_M h^{1/4}`. -/
theorem window_M_le (p : Par × ℝ) (hp : p ∈ P) (X : ℝ) (hX : X ∈ Set.Icc Jlo Jhi) (N : ℕ) (hN : CL.N0 ≤ N)
    (hst : 0 < Fz.step N) (n : ℤ) (hn : n ∈ bulkWindow CL N) :
    (CL.chain p X N).W n = 1 ∧ 0 ≤ (CL.chain p X N).M n ∧ (CL.chain p X N).M n ≤ CL.CM * Fz.step N ^ ((1 : ℝ) / 4) := by
  have hnr := window_sub_rows CL p hp X hX N hN hst n hn
  have hcn : CL.c' ≤ uNode (Fz.step N) n := by
    have h := hn
    unfold bulkWindow at h
    exact (Finset.mem_filter.mp h).2.1
  have hM := CL.M_osc p hp X hX N hN n hnr hcn
  exact ⟨CL.W_osc p hp X hX N hN n hnr hcn,
    le_trans (mul_nonneg CL.consts_pos.2.2.2.2.2.1.le (Real.rpow_nonneg hst.le _)) hM.1, hM.2⟩

/-- The comparison sequence `psi-hat^L` on a window row is at most `K C_M h^{1/4}`, `K = (K_A + K_B) K_w`. -/
theorem window_psiHatL_le (p : Par × ℝ) (hp : p ∈ P) (X : ℝ) (hX : X ∈ Set.Icc Jlo Jhi) (N : ℕ) (hN : CL.N0 ≤ N)
    (hst : 0 < Fz.step N) (n : ℤ) (hn : n ∈ bulkWindow CL N) :
    |CL.psiHatL p X N n| ≤ (CL.cs.KA + CL.cs.KB) * CL.cs.Kw * (CL.CM * Fz.step N ^ ((1 : ℝ) / 4)) := by
  have hnr := Finset.mem_Icc.mp (window_sub_rows CL p hp X hX N hN hst n hn)
  obtain ⟨hW, hM0, hM⟩ := window_M_le CL p hp X hX N hN hst n hn
  obtain ⟨hP1, -, -, -, -⟩ := CL.shape p hp X hX N hN
  have hV := CL.valid p hp X hX N hN
  have hb := (ladder_phi_bound (CL.chain p X N) CL.cs (Fz.step N) m hV hP1 n hnr.1 hnr.2).1
  have e : CL.psiHatL p X N n = (CL.chain p X N).phi (Fz.step N) 0 1 n := psiHat_one_eq _ _ _
  rw [e]
  refine hb.trans ?_
  rw [hW, mul_one]
  exact mul_le_mul_of_nonneg_left hM
    (mul_nonneg (add_nonneg CL.cs.KA_nonneg CL.cs.KB_nonneg) CL.cs.Kw_nonneg)

/-- `M / N-hat <= C_M h^{1/2} / c_N` from `N-hat >= c_N h^{-1/4}` and `M <= C_M h^{1/4}`. -/
theorem env_div_norm_le (h CM cN M nn : ℝ) (hh : 0 < h) (hcN : 0 < cN) (hCM : 0 ≤ CM)
    (hM : M ≤ CM * h ^ ((1 : ℝ) / 4)) (hn : cN * h ^ (-(1 : ℝ) / 4) ≤ nn) :
    M / nn ≤ CM / cN * Real.sqrt h := by
  have hq := fourth_root_sq h hh
  set q := h ^ ((1 : ℝ) / 4) with hqdef
  have hqpos : 0 < q := hq.2
  have hneg : h ^ (-(1 : ℝ) / 4) = q⁻¹ := by
    rw [hqdef, ← Real.rpow_neg hh.le]; congr 1; ring
  rw [hneg] at hn
  have hnpos : 0 < nn := lt_of_lt_of_le (by positivity) hn
  rw [div_le_iff₀ hnpos]
  have h1 : cN * q⁻¹ * (CM / cN * Real.sqrt h) ≥ CM * q := by
    rw [← hq.1]; field_simp; nlinarith [le_refl (CM * q ^ 2 * q)]
  calc M ≤ CM * q := hM
    _ ≤ cN * q⁻¹ * (CM / cN * Real.sqrt h) := h1
    _ ≤ nn * (CM / cN * Real.sqrt h) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = CM / cN * Real.sqrt h * nn := mul_comm _ _

/-- **Row bound for `d`** (prop:tha-splice (a) with the Weber envelopes and the normalisation): `|d_{i,k}| <= C h^m sqrt h`
on every window row `i`, for every column `k` of energy `X`. -/
theorem bulk_row_d (hm : 1 ≤ m) (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c) {rs : ℕ}
    (hrs : StdAssump Fz P (m / 2) rs) :
    ∃ CD h0 : ℝ, 0 ≤ CD ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), Xs k = X → ∀ n ∈ bulkWindow CL N,
          |bulkSeamD CL CR p X N n| ≤ CD * (Fz.step N ^ m * Real.sqrt (Fz.step N)) := by
  obtain ⟨Csp, h1, hh1, hsp⟩ := propThaSpliceBulk_proved CL CR hm hcoup rs hrs
  obtain ⟨-, -, ⟨Cc, h2, cN, CN, cκ, Cκ, hh2, hcN, hcκ, hW⟩, -⟩ := propThaW CL CR hm hcoup rs hrs
  have hCM0 : 0 ≤ CL.CM := (CL.consts_pos.2.2.2.2.2.1.le).trans CL.consts_pos.2.2.2.2.2.2.1
  refine ⟨|Csp| * (CL.CM / cN), min h1 h2, by positivity, lt_min hh1 hh2, ?_⟩
  intro p hp X hX N hN hstep Xs Um hE k hk n hn
  have hst : 0 < Fz.step N := FormalResearch.JB.stepSize_pos Fz.L_pos N
  have hN1 : CL.N0 ≤ N := le_trans (le_max_left _ _) hN
  have hs1 : Fz.step N ≤ h1 := hstep.trans (min_le_left _ _)
  have hs2 : Fz.step N ≤ h2 := hstep.trans (min_le_right _ _)
  have hnorm := (hW p hp X hX N hN hs2).2.1
  obtain ⟨-, hM0, hM⟩ := window_M_le CL p hp X hX N hN1 hst n hn
  have hmatch := (hsp p hp X hX N hN hs1 n hn Xs Um hE k hk).1.2 n hn
  have hnpos : 0 < bulkNorm CL CR p X N := (hW p hp X hX N hN hs2).1
  rw [bulkSeamD_eq, abs_div, abs_of_pos hnpos]
  have hη0 : 0 ≤ Fz.step N ^ m := pow_nonneg hst.le _
  have hmatch' : |CL.psiHatL p X N n - bulkKappa CL CR p X N * bulkSeqR CR p X N n| ≤
      |Csp| * Fz.step N ^ m * (CL.chain p X N).M n :=
    hmatch.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hη0) hM0)
  have hq := env_div_norm_le (Fz.step N) CL.CM cN _ _ hst hcN hCM0 hM hnorm
  rw [div_le_iff₀ hnpos]
  calc _ ≤ |Csp| * Fz.step N ^ m * (CL.chain p X N).M n := hmatch'
    _ = |Csp| * Fz.step N ^ m * (((CL.chain p X N).M n / bulkNorm CL CR p X N) * bulkNorm CL CR p X N) := by
        rw [div_mul_cancel₀ _ hnpos.ne']
    _ ≤ |Csp| * Fz.step N ^ m * ((CL.CM / cN * Real.sqrt (Fz.step N)) * bulkNorm CL CR p X N) := by
        gcongr
    _ = |Csp| * (CL.CM / cN) * (Fz.step N ^ m * Real.sqrt (Fz.step N)) * bulkNorm CL CR p X N := by ring


/-- **Row bound for `U`** (prop:tha-W with the Weber envelopes): `|U_{n,j}| <= C sqrt h` on every window row `n`, for every column `j`
whose energy lies in the chart interval `[Jlo, Jhi]`. -/
theorem bulk_row_U (hm : 1 ≤ m) (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c) {rs : ℕ}
    (hrs : StdAssump Fz P (m / 2) rs) :
    ∃ CU h0 : ℝ, 0 ≤ CU ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ j : Fin (N + 1), Xs j ∈ Set.Icc Jlo Jhi → ∀ n ∈ bulkWindow CL N,
          |eigVec Um j n| ≤ CU * Real.sqrt (Fz.step N) := by
  obtain ⟨-, -, ⟨Cc, h2, cN, CN, cκ, Cκ, hh2, hcN, hcκ, hW⟩, -⟩ := propThaW CL CR hm hcoup rs hrs
  have hCM0 : 0 ≤ CL.CM := (CL.consts_pos.2.2.2.2.2.1.le).trans CL.consts_pos.2.2.2.2.2.2.1
  have hK0 : 0 ≤ (CL.cs.KA + CL.cs.KB) * CL.cs.Kw :=
    mul_nonneg (add_nonneg CL.cs.KA_nonneg CL.cs.KB_nonneg) CL.cs.Kw_nonneg
  refine ⟨((CL.cs.KA + CL.cs.KB) * CL.cs.Kw + |Cc|) * (CL.CM / cN), min h2 1, by positivity, lt_min hh2 one_pos, ?_⟩
  intro p hp N hN hstep Xs Um hE j hj n hn
  have hst : 0 < Fz.step N := FormalResearch.JB.stepSize_pos Fz.L_pos N
  have hN1 : CL.N0 ≤ N := le_trans (le_max_left _ _) hN
  have hs2 : Fz.step N ≤ h2 := hstep.trans (min_le_left _ _)
  have hs1 : Fz.step N ≤ 1 := hstep.trans (min_le_right _ _)
  obtain ⟨hnpos, hnorm, -, -, hev⟩ := hW p hp (Xs j) hj N hN hs2
  have hcomp := (hev Xs Um hE j rfl).2 n (by
    unfold bulkWindow at hn; exact (Finset.mem_filter.mp hn).1)
  have hcn : uNode (Fz.step N) n ≤ CL.c := by
    unfold bulkWindow at hn; exact (Finset.mem_filter.mp hn).2.2
  obtain ⟨hW1, hM0, hM⟩ := window_M_le CL p hp (Xs j) hj N hN1 hst n hn
  have hV : bulkVec CL CR p (Xs j) N n = CL.psiHatL p (Xs j) N n / bulkNorm CL CR p (Xs j) N := by
    unfold bulkVec glueVec; rw [ite_eq_left hcn]; rfl
  have hE' : bulkEnv CL CR p (Xs j) N n = (CL.chain p (Xs j) N).M n / bulkNorm CL CR p (Xs j) N := by
    unfold bulkEnv; rw [ite_eq_left hcn]; unfold BulkWeberChart.envL; rw [hW1, one_mul]
  have hpsi := window_psiHatL_le CL p hp (Xs j) hj N hN1 hst n hn
  have hq1 := env_div_norm_le (Fz.step N) (((CL.cs.KA + CL.cs.KB) * CL.cs.Kw) * CL.CM) cN
    |CL.psiHatL p (Xs j) N n| (bulkNorm CL CR p (Xs j) N) hst hcN
    (mul_nonneg hK0 hCM0) (hpsi.trans_eq (by ring)) hnorm
  have hq2 := env_div_norm_le (Fz.step N) CL.CM cN _ _ hst hcN hCM0 hM hnorm
  have hη0 : 0 ≤ Fz.step N ^ m := pow_nonneg hst.le _
  have hη1 : Fz.step N ^ m ≤ 1 := pow_le_one₀ hst.le hs1
  have hsq0 : 0 ≤ CL.CM / cN * Real.sqrt (Fz.step N) := by positivity
  calc |eigVec Um j n| = |bulkVec CL CR p (Xs j) N n + (eigVec Um j n - bulkVec CL CR p (Xs j) N n)| := by ring_nf
    _ ≤ |bulkVec CL CR p (Xs j) N n| + |eigVec Um j n - bulkVec CL CR p (Xs j) N n| := abs_add_le _ _
    _ ≤ |CL.psiHatL p (Xs j) N n| / bulkNorm CL CR p (Xs j) N +
          Cc * Fz.step N ^ m * ((CL.chain p (Xs j) N).M n / bulkNorm CL CR p (Xs j) N) := by
        rw [hV, abs_div, abs_of_pos hnpos]
        rw [hV, hE'] at hcomp
        exact add_le_add le_rfl hcomp
    _ ≤ ((CL.cs.KA + CL.cs.KB) * CL.cs.Kw) * CL.CM / cN * Real.sqrt (Fz.step N) +
          |Cc| * 1 * (CL.CM / cN * Real.sqrt (Fz.step N)) := by
        refine add_le_add hq1 ?_
        calc _ ≤ |Cc| * Fz.step N ^ m * ((CL.chain p (Xs j) N).M n / bulkNorm CL CR p (Xs j) N) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hη0)
                (div_nonneg hM0 hnpos.le)
          _ ≤ |Cc| * 1 * (CL.CM / cN * Real.sqrt (Fz.step N)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hη1 (abs_nonneg _)) hq2
                (div_nonneg hM0 hnpos.le) (by positivity)
    _ = _ := by ring

end Rows

/-! ### The seam bounds at rows `r`, `r + 1` -/

section Seams

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : BulkWeberChart Fz P Jlo Jhi m U V) (CR : BulkWeberChart (mirrorFamily Fz) P Jlo Jhi m U V)

/-- `eigVec` at the row `r` is the matrix entry `U_{r, j}` (`r : Fin N`, entry `r.castSucc`). -/
theorem eigVec_castSucc {N : ℕ} (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) (r : Fin N) :
    eigVec Um j ((r : ℕ) : ℤ) = Um r.castSucc j := by
  have h : 0 ≤ ((r : ℕ) : ℤ) ∧ ((r : ℕ) : ℤ) ≤ (N : ℤ) := ⟨by positivity, by have := r.2; omega⟩
  unfold eigVec
  simp only [h, and_self, ↓reduceDIte]
  congr 2

/-- `eigVec` at the row `r + 1` is the matrix entry `U_{r+1, j}` (entry `r.succ`). -/
theorem eigVec_succ {N : ℕ} (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) (r : Fin N) :
    eigVec Um j (((r : ℕ) : ℤ) + 1) = Um r.succ j := by
  have h : 0 ≤ ((r : ℕ) : ℤ) + 1 ∧ ((r : ℕ) : ℤ) + 1 ≤ (N : ℤ) := ⟨by positivity, by have := r.2; omega⟩
  unfold eigVec
  simp only [h, and_self, ↓reduceDIte]
  congr 2

/-- **Bulk seam, `d`** (proof of `thm:B`, "Bulk seam", first bound): for a splice row `r` with `r`, `r + 1` in the overlap window,
`|d_{r,k}| + |d_{r+1,k}| <= C_D h^m sqrt h` for every column `k` of energy `X in [Jlo, Jhi]`. -/
theorem bulkSeam_d (hm : 1 ≤ m) (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c) {rs : ℕ}
    (hrs : StdAssump Fz P (m / 2) rs) :
    ∃ CD h0 : ℝ, 0 ≤ CD ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ X ∈ Set.Icc Jlo Jhi, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), Xs k = X → ∀ i : ℤ, i ∈ bulkWindow CL N → i + 1 ∈ bulkWindow CL N →
          |bulkSeamD CL CR p X N i| + |bulkSeamD CL CR p X N (i + 1)| ≤ CD * (Fz.step N ^ m * Real.sqrt (Fz.step N)) := by
  obtain ⟨C1, h0, hC1, hh0, H⟩ := bulk_row_d CL CR hm hcoup hrs
  refine ⟨2 * C1, h0, by positivity, hh0, ?_⟩
  intro p hp X hX N hN hs Xs Um hE k hk i hi hi1
  have a := H p hp X hX N hN hs Xs Um hE k hk i hi
  have b := H p hp X hX N hN hs Xs Um hE k hk (i + 1) hi1
  linarith

/-- **Bulk seam, `U`** (second bound): `|U_{r,j}| + |U_{r+1,j}| <= C_U sqrt h` for every `j` with energy in `[Jlo, Jhi]`. -/
theorem bulkSeam_U (hm : 1 ≤ m) (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c) {rs : ℕ}
    (hrs : StdAssump Fz P (m / 2) rs) :
    ∃ CU h0 : ℝ, 0 ≤ CU ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ j : Fin (N + 1), Xs j ∈ Set.Icc Jlo Jhi → ∀ i : ℤ, i ∈ bulkWindow CL N → i + 1 ∈ bulkWindow CL N →
          |eigVec Um j i| + |eigVec Um j (i + 1)| ≤ 2 * CU * Real.sqrt (Fz.step N) := by
  obtain ⟨C1, h0, hC1, hh0, H⟩ := bulk_row_U CL CR hm hcoup hrs
  refine ⟨C1, h0, hC1, hh0, ?_⟩
  intro p hp N hN hs Xs Um hE j hj i hi hi1
  have a := H p hp N hN hs Xs Um hE j hj i hi
  have b := H p hp N hN hs Xs Um hE j hj (i + 1) hi1
  linarith

end Seams

/-! ### From the entry bounds to the Euclidean norm of a column block, and the far separation -/

/-- A block of at most `N + 1 = L/h` columns with entries `|a_k| + |b_k| <= C h^m sqrt h` has `||a||_2 + ||b||_2 <= 2 sqrt L C h^m`
(the paper: "`||d_i||_2 <= C h^m` since the block has `O(1/h)` columns"). -/
theorem bulkSeam_hd_of_entries {ι : Type*} [Fintype ι] (a b : ι → ℝ) (C h L : ℝ) (m N : ℕ) (hh : 0 < h) (hC : 0 ≤ C)
    (hL : h * ((N : ℝ) + 1) = L) (hcard : Fintype.card ι ≤ N + 1)
    (hab : ∀ k, |a k| + |b k| ≤ C * (h ^ m * Real.sqrt h)) :
    Real.sqrt (∑ k, a k ^ 2) + Real.sqrt (∑ k, b k ^ 2) ≤ 2 * Real.sqrt L * C * h ^ m := by
  have hcardR : (Fintype.card ι : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcard
  have hL0 : 0 ≤ L := by rw [← hL]; positivity
  have key : ∀ c : ι → ℝ, (∀ k, |c k| ≤ C * (h ^ m * Real.sqrt h)) →
      Real.sqrt (∑ k, c k ^ 2) ≤ Real.sqrt L * C * h ^ m := by
    intro c hc
    have h1 : ∑ k, c k ^ 2 ≤ L * (C * h ^ m) ^ 2 := by
      calc ∑ k, c k ^ 2 ≤ ∑ _k : ι, (C * (h ^ m * Real.sqrt h)) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← sq_abs (c k)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hc k) 2
        _ = (Fintype.card ι : ℝ) * (C * h ^ m) ^ 2 * h := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt hh.le]; ring
        _ ≤ ((N : ℝ) + 1) * (C * h ^ m) ^ 2 * h := by gcongr
        _ = L * (C * h ^ m) ^ 2 := by rw [← hL]; ring
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc ∑ k, c k ^ 2 ≤ L * (C * h ^ m) ^ 2 := h1
      _ = (Real.sqrt L * C * h ^ m) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL0]; ring
  have ha := key a fun k => (le_add_of_nonneg_right (abs_nonneg _)).trans (hab k)
  have hb := key b fun k => (le_add_of_nonneg_left (abs_nonneg _)).trans (hab k)
  linarith

/-- **The far separation `hfar`**: if the block energies `Xh k` keep a margin `eps` inside `[lo, hi]`, every `j` whose energy is
outside `[lo, hi]` is `eps`-separated from the whole block. -/
theorem bulkSeam_hfar {N : ℕ} {S : Finset (Fin (N + 1))} (X : Fin (N + 1) → ℝ) (Xh : S → ℝ) (lo hi eps : ℝ)
    (hS : ∀ k : S, lo + eps ≤ Xh k ∧ Xh k ≤ hi - eps) :
    ∀ j, ¬ (X j ∈ Set.Icc lo hi) → ∀ k : S, eps ≤ |X j - Xh k| := by
  intro j hj k
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj
  obtain ⟨h1, h2⟩ := hS k
  rcases hj with hj | hj
  · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (le_abs_self _)

/-! ### The inputs of `thb_seams_bulk_final` -/

section Inputs

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Jlo Jhi : ℝ} {m : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : BulkWeberChart Fz P Jlo Jhi m U V) (CR : BulkWeberChart (mirrorFamily Fz) P Jlo Jhi m U V)

/-- **The bulk-seam hypotheses of `lem:thb-seams`** (`thb_seams_bulk_final`: `hd`, `hd'`, `hu`) from the charts: constants
`C_U, C_D, C_d, h_0` independent of `N`, `p in P`, the block `S`, the seam family and the rows.  For a block `S` of columns whose
energies lie in `[Jlo, Jhi]` and seams `r : sigma -> Fin N` whose rows `r s`, `r s + 1` lie in the overlap window,
with `d0 s k = d_{r s, k}`, `d1 s k = d_{r s + 1, k}` (`bulkSeamD`, the profile difference at the column energy `Xs k`):
`hd'`, `hd` and `hu` (with `near j := Xs j in [Jlo, Jhi]`) hold with `h = Fz.step N`. -/
theorem bulkSeam_inputs (hm : 1 ≤ m) (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c) {rs : ℕ}
    (hrs : StdAssump Fz P (m / 2) rs) :
    ∃ CU CD Cd h0 : ℝ, 0 ≤ CU ∧ 0 ≤ CD ∧ 0 ≤ Cd ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, Xs k ∈ Set.Icc Jlo Jhi) →
        ∀ (σ : Type) (r : σ → Fin N),
          (∀ s, ((r s : ℕ) : ℤ) ∈ bulkWindow CL N ∧ ((r s : ℕ) : ℤ) + 1 ∈ bulkWindow CL N) →
          (∀ s (k : S), |bulkSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ)| + |bulkSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1)|
              ≤ CD * (Fz.step N ^ m * Real.sqrt (Fz.step N))) ∧
          (∀ s, Real.sqrt (∑ k : S, bulkSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ) ^ 2) +
              Real.sqrt (∑ k : S, bulkSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1) ^ 2) ≤ Cd * Fz.step N ^ m) ∧
          (∀ s j, Xs j ∈ Set.Icc Jlo Jhi →
              |Um (r s).castSucc j| + |Um (r s).succ j| ≤ CU * Real.sqrt (Fz.step N)) := by
  obtain ⟨CD, h1, hCD, hh1, Hd⟩ := bulkSeam_d CL CR hm hcoup hrs
  obtain ⟨CU, h2, hCU, hh2, Hu⟩ := bulkSeam_U CL CR hm hcoup hrs
  refine ⟨2 * CU, CD, 2 * Real.sqrt Fz.L * CD, min h1 h2, by positivity, hCD, by positivity, lt_min hh1 hh2, ?_⟩
  intro p hp N hN hs Xs Um hE S hS σ r hr
  have hst : 0 < Fz.step N := FormalResearch.JB.stepSize_pos Fz.L_pos N
  have hs1 : Fz.step N ≤ h1 := hs.trans (min_le_left _ _)
  have hs2 : Fz.step N ≤ h2 := hs.trans (min_le_right _ _)
  have hent : ∀ s (k : S), |bulkSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ)| +
      |bulkSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1)| ≤ CD * (Fz.step N ^ m * Real.sqrt (Fz.step N)) :=
    fun s k => Hd p hp (Xs k) (hS k k.2) N hN hs1 Xs Um hE k rfl _ (hr s).1 (hr s).2
  refine ⟨hent, fun s => ?_, fun s j hj => ?_⟩
  · have := bulkSeam_hd_of_entries (fun k : S => bulkSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ))
      (fun k : S => bulkSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1)) CD (Fz.step N) Fz.L m N hst hCD
      (step_mul_succ Fz N) (by simpa using (Finset.card_le_univ S : S.card ≤ Fintype.card (Fin (N + 1))))
      (fun k => hent s k)
    exact this
  · have := Hu p hp N hN hs2 Xs Um hE j hj _ (hr s).1 (hr s).2
    rw [eigVec_castSucc, eigVec_succ] at this
    exact this

/-- **`thb_seams_bulk_final` from the charts** (`lem:thb-seams`, bulk case, with the seam hypotheses `hd`, `hd'`, `hu` discharged by
`bulkSeam_inputs`): the constants `C_U, C_D, C_d, h_0` come from the charts alone.  The remaining hypotheses are those of
`thb_seams_bulk_final` (the local residual `hR`, `hR0`, the bond bound `ha`, the column norms `hcol`, the gaps `hX`, the closeness
`hhat`, the far separation `hfar`, smallness), with `d0 s k = d_{r s, k}` and `d1 s k = d_{r s + 1, k}` and `near j := X_j in [Jlo, Jhi]`. -/
theorem thb_seams_bulk_of_charts (hm : 1 ≤ m) (hcoup : CR.c = Fz.L - CL.c' ∧ CR.c' = Fz.L - CL.c) {rs : ℕ}
    (hrs : StdAssump Fz P (m / 2) rs) {c : ℝ} (hc : 0 < c) :
    ∃ CU CD Cd h0 : ℝ, 0 ≤ CU ∧ 0 ≤ CD ∧ 0 ≤ Cd ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
      (∀ j : Fin N, c * Fz.step N ≤ Xs j.castSucc - Xs j.succ) →
      ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, Xs k ∈ Set.Icc Jlo Jhi) → ∀ (Xh : S → ℝ),
      (∀ k : S, |Xh k - Xs k| ≤ c * Fz.step N / 4) →
      ∀ (σ : Type) [Fintype σ] (r : σ → Fin N),
        (∀ s, ((r s : ℕ) : ℤ) ∈ bulkWindow CL N ∧ ((r s : ℕ) : ℤ) + 1 ∈ bulkWindow CL N) →
      ∀ (G R0 : Matrix (Fin (N + 1)) S ℝ) (a : σ → ℝ),
        Fz.jacobiMat p N * G - G * Matrix.diagonal Xh = R0 + ∑ s, seamMat (r s) (a s)
          (fun k : S => bulkSeamD CL CR p (Xs k) N ((r s : ℕ) : ℤ))
          (fun k : S => bulkSeamD CL CR p (Xs k) N (((r s : ℕ) : ℤ) + 1)) →
      ∀ {C0 Ca cs Cg : ℝ}, 0 ≤ Ca → 0 < cs → 0 ≤ Cg → (∀ k : S, √(∑ i, G i k ^ 2) ≤ Cg) →
        ‖R0‖ ≤ C0 * Fz.step N ^ (m + 1) * (1 + ‖G‖) → (∀ s, |a s| ≤ Ca) →
        (∀ j, ¬ (Xs j ∈ Set.Icc Jlo Jhi) → ∀ k : S, cs ≤ |Xs j - Xh k|) →
        (thbCf * C0 / c + Fintype.card σ * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs))) * Fz.step N ^ m ≤ 1 / 2 →
        ‖G‖ ≤ 2 * Cg + 1 ∧ ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ ≤
          (thbCf * C0 / c + Fintype.card σ * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs))) * Fz.step N ^ m *
            (2 * Cg + 2) := by
  obtain ⟨CU, CD, Cd, h0, hCU, hCD, hCd, hh0, H⟩ := bulkSeam_inputs CL CR hm hcoup hrs
  refine ⟨CU, CD, Cd, h0, hCU, hCD, hCd, hh0, ?_⟩
  intro p hp N hN hs Xs Um hE hX S hS Xh hhat σ _ r hr G R0 a hR C0 Ca cs Cg hCa hcs hCg hcol hR0 ha hfar hsmall
  have hst : 0 < Fz.step N := FormalResearch.JB.stepSize_pos Fz.L_pos N
  obtain ⟨hd', hd, hu⟩ := H p hp N hN hs Xs Um hE S hS σ r hr
  exact thb_seams_bulk_final hc hst m hE.orth hE.eig hX hhat G R0 r a _ _ hR hCa hCd hCU hCD hcs hCg hcol hR0 ha
    hd (fun j => Xs j ∈ Set.Icc Jlo Jhi) hfar (fun s j hj => hu s j hj) (fun s k => hd' s k) hsmall


end Inputs

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkColAt_eq_prof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulkColAt_eq_prof

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.nearestRow_uNode_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.nearestRow_uNode_bounds

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.splice_rows_in_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.splice_rows_in_window

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.window_M_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.window_M_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.window_psiHatL_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.window_psiHatL_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulk_row_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulk_row_d

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulk_row_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulk_row_U

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_d

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_U

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_hd_of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_hd_of_entries

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_hfar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_hfar

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulkSeam_inputs

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_bulk_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_bulk_of_charts

end FormalResearch.JacobiEigenvectors.TheoremB
