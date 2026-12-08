module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbBulkLocal
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftSeamLo
public import FormalResearch.JacobiEigenvectors.TheoremB.Collar

/-!
# Paper J, Theorem B, Track B: local residual for soft blocks (upper and lower edges)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Section `sec:thb-proof` (*Local residual*,
soft blocks).

Discharges the residual decomposition `hR`, the local residual bound `‖R0‖ ≤ C0 h^{m+1} (1 + ‖G‖)`, and
the splice bond bound `|a_r| ≤ Ca` of `thb_seams_soft_of_charts` (`ThbSoftSeam.lean`) and
`thb_seams_softLo_of_charts` (`ThbSoftSeamLo.lean`) for a soft block `S ⊆ Fin (N + 1)` with comparison
matrix `G` built from `softColAt`.

## Method (following `thmB.tex`, *Local residual*)

1. Split `G = G_col + G_out`, where `G_col` is supported on the open collar `n_L .. n_R`
   (`n_L = n_1 + 1`, `n_1 = ⌊(u_c - η/2)/h - 1/2⌋`, `n_R = n_4 - 1`, `n_4 = ⌈(u_c + η/2)/h - 1/2⌉`).
2. Outside the collar (`G_out`), every entry is `O(e^{-c/h})` by `propThaCollar_proved` (`lem:tha-collar`),
   so `‖J G_out - G_out diag X‖ ≤ C_out e^{-c/h} / h ≤ C' h^{m+1}` via Frobenius norm.
3. Inside the collar (`G_col`), `jacobi_splice_decomp` at `r` (`|u_r - u_c| ≤ h/2`) gives
   `J G_col - G_col diag X = R_col + seamMat r a_r d_r d_{r+1}`, where `R_col` splits into:
   - the left PC half-collar defect on `n_L .. r` (bounded by `local_defect_piece_bound`),
   - the right PC half-collar defect on `r + 1 .. n_R` (bounded via row reversal + `local_defect_piece_bound`),
   - four exponentially small outer-collar boundary rows at `n_1, n_L, n_R, n_4` (bounded by `pc_ext_row`,
     `soft_norm_lb`, `soft_kappa_bound`, and one forward PC transfer step `soft_collar_step_exp`).
4. The lower soft edge (`softLo_local_residual`) follows by transport through `residual_gauge` and
   `norm_gaugeCols` (`ThbSoftSeamLo.lean`).

## Named analytic input

* `SoftRowReg C`: the chart-level PC regularity bounds on patch `2` not already in `SoftEdgeChart`
  (`|Π_+ 2| ≤ CPi`, `|Π_+ 2 (n+1) - Π_+ 2 n| ≤ CPi h`, `|defectRow 2| ≤ CD0 h^{m+1}`,
  `|defectRow 2 (n+1) - defectRow 2 n| ≤ CD1 h^{m+2}`).  All other fields of `PieceRowReg`
  (`dd = 1`, `d2 = 1`, `cas_lb`, `pp_bd` from `bondA_le`, `A_bd`, `A_step` from `AA2_ratio`, `B_bd` from `corr_PC`)
  are extracted directly from `SoftEdgeChart`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset Matrix FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.MatrixAnalysis FormalResearch.JB
open scoped Matrix.Norms.L2Operator

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Elementary exponential-absorption and Frobenius helpers -/

section Elem

/-- `e^{-c/h} / h ≤ C h^{m+1}` for all `h > 0`, `c > 0`, `m : ℕ` (from `(c/h)^{m+2}/(m+2)! ≤ e^{c/h}`). -/
lemma exp_div_h_le_pow (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → Real.exp (-c / h) / h ≤ C * h ^ (m + 1) := by
  refine ⟨((Nat.factorial (m + 2) : ℝ) / c ^ (m + 2)), by positivity, fun h hh => ?_⟩
  have hx : 0 < c / h := div_pos hc hh
  have hexp : (c / h) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) ≤ Real.exp (c / h) := by
    have hsum := Real.sum_le_exp_of_nonneg hx.le (m + 3)
    have hmem : m + 2 ∈ Finset.range (m + 3) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 2)
  have heneg : Real.exp (-c / h) = (Real.exp (c / h))⁻¹ := by
    rw [show -c / h = -(c / h) by ring, Real.exp_neg]
  rw [heneg]
  have hinv : (Real.exp (c / h))⁻¹ ≤ ((Nat.factorial (m + 2) : ℝ) / c ^ (m + 2)) * h ^ (m + 2) := by
    have h1 : (Real.exp (c / h))⁻¹ ≤ ((c / h) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hexp
    refine h1.trans (le_of_eq ?_)
    rw [inv_div, div_pow]
    field_simp
  have hdiv : (Real.exp (c / h))⁻¹ / h ≤ (((Nat.factorial (m + 2) : ℝ) / c ^ (m + 2)) * h ^ (m + 2)) / h :=
    div_le_div_of_nonneg_right hinv hh.le
  refine hdiv.trans (le_of_eq ?_)
  have hpow : h ^ (m + 2) = h ^ (m + 1) * h := pow_succ h (m + 1)
  rw [hpow]; field_simp

/-- Frobenius entrywise operator-norm bound: if `|A i k| ≤ M` for all `i : Fin (N + 1)` and `k : S`,
then `‖A‖ ≤ (N + 1) * M`. -/
lemma opNorm_le_of_entry_le {N : ℕ} {S : Finset (Fin (N + 1))} (A : Matrix (Fin (N + 1)) S ℝ) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i k, |A i k| ≤ M) :
    ‖A‖ ≤ ((N : ℝ) + 1) * M := by
  refine (l2_opNorm_le_sqrt_frobSq A).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  unfold frobSq
  have hcard : (Fintype.card S : ℝ) ≤ (N : ℝ) + 1 := by
    have : S.card ≤ N + 1 := by simpa using Finset.card_le_univ S
    simpa [Fintype.card_coe] using (Nat.cast_le (α := ℝ)).mpr this
  calc ∑ i : Fin (N + 1), ∑ k : S, A i k ^ 2
      ≤ ∑ _i : Fin (N + 1), ∑ _k : S, M ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [← sq_abs (A i k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i k) 2
    _ = ((N : ℝ) + 1) * ((Fintype.card S : ℝ) * M ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * (((N : ℝ) + 1) * M ^ 2) := by gcongr
    _ = (((N : ℝ) + 1) * M) ^ 2 := by ring

/-- One forward PC transfer step for an exponentially small exterior row:
if `dd = 1`, `|s * (A(u_n) w_0(u_n) + h B(u_n) w_1(u_n))| ≤ M`, `|s * w_1(u_n)| ≤ M`,
`A(u_n) ≥ gm > 0`, `|B(u_n)| ≤ CBc`, `|A(u_{n+1})| ≤ KA`, `|B(u_{n+1})| ≤ CBc`, `|PiP(u_n) i j| ≤ CPi`,
and `0 < h ≤ 1`, then `|s * (A(u_{n+1}) w_0(u_{n+1}) + h B(u_{n+1}) w_1(u_{n+1}))| ≤ C_step * M`. -/
lemma soft_collar_step_exp {D : LadderData} {h gm CBc KA CPi M : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hgm : 0 < gm) (hCBc : 0 ≤ CBc) (hKA : 0 ≤ KA) (hCPi : 0 ≤ CPi) (hM : 0 ≤ M)
    (hlad : SymplecticLadder (1 / 2) (D.dd 2) (D.d2 2) (D.pp 2) (D.qq 2) (D.PiP 2) (D.PiM 2) (D.wf 2) (D.ω 2))
    (hdd : ∀ s h', D.dd 2 s h' = 1)
    {n : ℤ} (hn0 : 0 ≤ n) (s : ℝ)
    (hphi : |s * D.phi h 0 2 n| ≤ M)
    (hw1 : |s * D.wf 2 0 (uNode h n) h 1| ≤ M)
    (hA0 : gm ≤ D.AA 2 (uNode h n) h) (hB0 : |D.BB 2 (uNode h n) h| ≤ CBc)
    (hA1 : |D.AA 2 (uNode h (n + 1)) h| ≤ KA) (hB1 : |D.BB 2 (uNode h (n + 1)) h| ≤ CBc)
    (hPi : ∀ i j : Fin 2, |D.PiP 2 (uNode h n) h i j| ≤ CPi) :
    |s * D.phi h 0 2 (n + 1)| ≤ (KA + CBc) * (2 * CPi * ((1 + CBc) / gm + 1)) * M := by
  have hphi_eq : ∀ k : ℤ, D.phi h 0 2 k =
      D.AA 2 (uNode h k) h * D.wf 2 0 (uNode h k) h 0 +
      h * D.BB 2 (uNode h k) h * D.wf 2 0 (uNode h k) h 1 := fun k => by
    unfold LadderData.phi ladderSeq dot vrow uNode; simp
  -- Bound `|s * w_0(u_n)| ≤ ((1 + CBc) / gm) * M`
  have hw0 : |s * D.wf 2 0 (uNode h n) h 0| ≤ ((1 + CBc) / gm) * M := by
    have heq : D.AA 2 (uNode h n) h * (s * D.wf 2 0 (uNode h n) h 0) =
        s * D.phi h 0 2 n - h * D.BB 2 (uNode h n) h * (s * D.wf 2 0 (uNode h n) h 1) := by
      rw [hphi_eq n]; ring
    have hnum : |D.AA 2 (uNode h n) h * (s * D.wf 2 0 (uNode h n) h 0)| ≤ (1 + CBc) * M := by
      rw [heq]
      calc |s * D.phi h 0 2 n - h * D.BB 2 (uNode h n) h * (s * D.wf 2 0 (uNode h n) h 1)|
          ≤ |s * D.phi h 0 2 n| + |h * D.BB 2 (uNode h n) h * (s * D.wf 2 0 (uNode h n) h 1)| := abs_sub _ _
        _ = |s * D.phi h 0 2 n| + h * |D.BB 2 (uNode h n) h| * |s * D.wf 2 0 (uNode h n) h 1| := by
            rw [abs_mul (h * _), abs_mul h, abs_of_pos hh]
        _ ≤ M + 1 * CBc * M := by
            gcongr
        _ = (1 + CBc) * M := by ring
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hgm hA0)] at hnum
    rw [div_mul_eq_mul_div, le_div_iff₀ hgm]
    calc |s * D.wf 2 0 (uNode h n) h 0| * gm
        ≤ |s * D.wf 2 0 (uNode h n) h 0| * D.AA 2 (uNode h n) h :=
          mul_le_mul_of_nonneg_left hA0 (abs_nonneg _)
      _ = D.AA 2 (uNode h n) h * |s * D.wf 2 0 (uNode h n) h 0| := mul_comm _ _
      _ ≤ (1 + CBc) * M := hnum
  -- Shift up from `n` to `n + 1`
  obtain ⟨c0, c1⟩ := shift_up_comp hlad 0 (uNode h n) h hh (isSite_uNode hn0)
  have hDp1 : Dp (D.dd 2) (uNode h n) h = 1 := hdd _ _
  rw [hDp1, one_mul, ← uNode_add_one] at c0 c1
  have hwn1 : ∀ α : Fin 2, |s * D.wf 2 0 (uNode h (n + 1)) h α| ≤ CPi * ((1 + CBc) / gm + 1) * M := by
    intro α
    have heq : s * D.wf 2 0 (uNode h (n + 1)) h α =
        D.PiP 2 (uNode h n) h α 0 * (s * D.wf 2 0 (uNode h n) h 0) +
        D.PiP 2 (uNode h n) h α 1 * (s * D.wf 2 0 (uNode h n) h 1) := by
      fin_cases α
      · simp only [Fin.zero_eta]; linear_combination s * c0
      · simp only [Fin.mk_one]; linear_combination s * c1
    rw [heq]
    calc |D.PiP 2 (uNode h n) h α 0 * (s * D.wf 2 0 (uNode h n) h 0) +
          D.PiP 2 (uNode h n) h α 1 * (s * D.wf 2 0 (uNode h n) h 1)|
        ≤ |D.PiP 2 (uNode h n) h α 0| * |s * D.wf 2 0 (uNode h n) h 0| +
          |D.PiP 2 (uNode h n) h α 1| * |s * D.wf 2 0 (uNode h n) h 1| := by
            exact (abs_add_le _ _).trans (by rw [abs_mul (D.PiP _ _ _ _ 0), abs_mul (D.PiP _ _ _ _ 1)])
      _ ≤ CPi * (((1 + CBc) / gm) * M) + CPi * M :=
          add_le_add (mul_le_mul (hPi α 0) hw0 (abs_nonneg _) hCPi)
            (mul_le_mul (hPi α 1) hw1 (abs_nonneg _) hCPi)
      _ = CPi * ((1 + CBc) / gm + 1) * M := by ring
  rw [hphi_eq (n + 1)]
  have hsplit : s * (D.AA 2 (uNode h (n + 1)) h * D.wf 2 0 (uNode h (n + 1)) h 0 +
      h * D.BB 2 (uNode h (n + 1)) h * D.wf 2 0 (uNode h (n + 1)) h 1) =
      D.AA 2 (uNode h (n + 1)) h * (s * D.wf 2 0 (uNode h (n + 1)) h 0) +
      h * D.BB 2 (uNode h (n + 1)) h * (s * D.wf 2 0 (uNode h (n + 1)) h 1) := by ring
  rw [hsplit]
  calc |D.AA 2 (uNode h (n + 1)) h * (s * D.wf 2 0 (uNode h (n + 1)) h 0) +
        h * D.BB 2 (uNode h (n + 1)) h * (s * D.wf 2 0 (uNode h (n + 1)) h 1)|
      ≤ |D.AA 2 (uNode h (n + 1)) h| * |s * D.wf 2 0 (uNode h (n + 1)) h 0| +
        h * |D.BB 2 (uNode h (n + 1)) h| * |s * D.wf 2 0 (uNode h (n + 1)) h 1| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul (D.AA 2 _ _), abs_mul (h * _), abs_mul h, abs_of_pos hh])
    _ ≤ KA * (CPi * ((1 + CBc) / gm + 1) * M) + 1 * CBc * (CPi * ((1 + CBc) / gm + 1) * M) := by
          gcongr
          · exact hwn1 0
          · exact hwn1 1
    _ ≤ (KA + CBc) * (2 * CPi * ((1 + CBc) / gm + 1)) * M := by
          have hnn : 0 ≤ (KA + CBc) * CPi * ((1 + CBc) / gm + 1) * M := by positivity
          linarith only [hnn]

end Elem

/-! ### Named analytic input `SoftRowReg` and PC `PieceRowReg` -/

section SoftPiece

/-- **Named analytic input `SoftRowReg`** (Paper J `thmB.tex`, *Local residual*, soft PC charts):
the PC patch (`patch 2`) row-variation and defect bounds not already in `SoftEdgeChart`:
`Π_+` bounded with `O(h)` row step, and `defectRow` bounded by `O(h^{m+1})` with `O(h^{m+2})`
one-step row difference on the collar rows `j1 ≤ n < NR`.  All other fields of `PieceRowReg`
(`dd = 1`, `d2 = 1`, `cas_lb`, `pp_bd`, `A_bd`, `A_step`, `B_bd`) are extracted from `SoftEdgeChart`. -/
def SoftRowReg {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) : Prop :=
  ∃ CPi CD0 CD1 : ℝ, 0 ≤ CPi ∧ 0 ≤ CD0 ∧ 0 ≤ CD1 ∧
    ∀ p ∈ P, ∀ X : ℝ, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N : ℕ, CL.N0 ≤ N →
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 2 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi) ∧
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n + 1 < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 2 (uNode (Fz.step N) (n + 1)) (Fz.step N) i j -
          (CL.chain p X N).PiP 2 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi * Fz.step N) ∧
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n ≤ (CL.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
            ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
            (uNode (Fz.step N) n) (Fz.step N) α| ≤ CD0 * Fz.step N ^ (m + 1)) ∧
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n < (CL.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
            ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
            (uNode (Fz.step N) (n + 1)) (Fz.step N) α -
          defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
            ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
            (uNode (Fz.step N) n) (Fz.step N) α| ≤ CD1 * Fz.step N ^ (m + 2))

/-- Exact `SymplecticLadder` for patch 2 of `CL.chain` (extracted from `CL.valid`, since `rescale1` is
the identity on patch 2). -/
lemma soft_ladder2 {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))
    {p : Par × ℝ} (hp : p ∈ P) {X : ℝ} (hX : |X - Fz.bandHi p| ≤ CL.δ0) {N : ℕ} (hN : CL.N0 ≤ N) :
    SymplecticLadder (1 / 2) ((CL.chain p X N).dd 2) ((CL.chain p X N).d2 2) ((CL.chain p X N).pp 2)
      ((CL.chain p X N).qq 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
      ((CL.chain p X N).wf 2) ((CL.chain p X N).ω 2) := by
  have hv := CL.valid p hp X hX N hN
  have hP := (CL.shape p hp X hX N hN).1
  have h2mem : ∀ lam : ℝ, (2 : ℕ) ∈ Finset.Icc 1 ((CL.chain p X N).rescale1 lam).P := fun _ => by
    show 2 ∈ Finset.Icc 1 (CL.chain p X N).P; rw [hP]; decide
  have hlad := hv.ladder 2 (h2mem _)
  simpa [LadderData.rescale1, LadderData.rescaleFactor] using hlad

/-- Exact defect identity for patch 2 of `CL.chain` at an interior collar row `1 ≤ n ≤ NR`. -/
lemma soft_Lop_phi2 {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))
    {p : Par × ℝ} (hp : p ∈ P) {X : ℝ} (hX : |X - Fz.bandHi p| ≤ CL.δ0) {N : ℕ} (hN : CL.N0 ≤ N)
    {n : ℤ} (hn1 : 1 ≤ n) (hnR : n ≤ (CL.chain p X N).NR) :
    Lop (Fz.bondA p N) (Fz.diagQ p N X) ((CL.chain p X N).phi (Fz.step N) 0 2) n =
      defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
          ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
          (uNode (Fz.step N) n) (Fz.step N) 0 *
        (CL.chain p X N).wf 2 0 (uNode (Fz.step N) n) (Fz.step N) 0 +
      defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
          ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
          (uNode (Fz.step N) n) (Fz.step N) 1 *
        (CL.chain p X N).wf 2 0 (uNode (Fz.step N) n) (Fz.step N) 1 := by
  set D := CL.chain p X N
  set h := Fz.step N
  have hv := CL.valid p hp X hX N hN
  have hP := (CL.shape p hp X hX N hN).1
  have h2mem : ∀ lam : ℝ, (2 : ℕ) ∈ Finset.Icc 1 (D.rescale1 lam).P := fun _ => by
    show 2 ∈ Finset.Icc 1 D.P; rw [hP]; decide
  have hlad := soft_ladder2 CL hp hX hN
  have hA_eq : ∀ k ∈ Finset.Icc (-1 : ℤ) D.NR, bondUp (D.dd 2) (D.pp 2) (uNode h k) h = Fz.bondA p N k := fun k hk => by
    have h1 := hv.A_eq 2 (h2mem _) k hk
    have h2 := CL.A_bond p hp X hX N hN k hk
    rw [← h2]; simpa [LadderData.rescale1, ladderA, uNode] using h1
  have hQ_eq : ∀ k ∈ Finset.Icc (0 : ℤ) D.NR, D.qq 2 (uNode h k) h = Fz.diagQ p N X k := fun k hk => by
    have h1 := hv.Q_eq 2 (h2mem _) k hk
    have h2 := CL.Q_diag p hp X hX N hN k hk
    rw [← h2]; simpa [LadderData.rescale1, ladderQ, uNode] using h1
  have hLop_eq : Lop (Fz.bondA p N) (Fz.diagQ p N X) (D.phi h 0 2) n =
      siteLop (D.dd 2) (D.pp 2) (D.qq 2) (D.AA 2) (D.BB 2) (D.wf 2) 0 (uNode h n) h := by
    have hbridge := (Lop_seq_eq_siteLop (D.dd 2) (D.pp 2) (D.qq 2) (D.AA 2) (D.BB 2) (D.wf 2) 0 (1 / 2) h n).symm
    have hbridge' : siteLop (D.dd 2) (D.pp 2) (D.qq 2) (D.AA 2) (D.BB 2) (D.wf 2) 0 (uNode h n) h =
        Lop (fun k : ℤ => bondUp (D.dd 2) (D.pp 2) (uNode h k) h)
          (fun k : ℤ => D.qq 2 (uNode h k) h)
          (fun k : ℤ => dot (vrow (D.AA 2) (D.BB 2) (uNode h k) h) (D.wf 2 0 (uNode h k) h)) n := hbridge
    rw [hbridge']
    unfold Lop
    have hn_mem : n ∈ Finset.Icc (-1 : ℤ) D.NR := Finset.mem_Icc.mpr ⟨by omega, hnR⟩
    have hn1_mem : n - 1 ∈ Finset.Icc (-1 : ℤ) D.NR := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hn0_mem : n ∈ Finset.Icc (0 : ℤ) D.NR := Finset.mem_Icc.mpr ⟨by omega, hnR⟩
    rw [← hA_eq n hn_mem, ← hA_eq (n - 1) hn1_mem, ← hQ_eq n hn0_mem]
    rfl
  rw [hLop_eq]
  exact defect_identity_interior hlad (D.AA 2) (D.BB 2) 0 (uNode h n) h hv.h_pos (isSitePos_uNode hn1)

/-- Build `PieceRowReg` on patch 2 of `CL.chain` on `n_lo .. n_hi` (`0 ≤ j1 ≤ n_lo < n_hi < NR`,
`|u_n - u_c| ≤ 2 η`) from `SoftRowReg CL` and `SoftEdgeChart` fields. -/
lemma soft_pieceRowReg {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))
    {CPi CD0 CD1 CAl : ℝ} (hCPi : 0 ≤ CPi) (hCD0 : 0 ≤ CD0) (hCD1 : 0 ≤ CD1) (hCAl : 0 ≤ CAl)
    (hAA2 : ∀ p ∈ P, ∀ X, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N, CL.N0 ≤ N → ∀ k : ℤ, 0 ≤ k → k + 1 ≤ (N : ℤ) →
      |uNode (Fz.step N) k - CL.uc p| ≤ 2 * CL.η → |uNode (Fz.step N) (k + 1) - CL.uc p| ≤ 2 * CL.η →
        (CL.chain p X N).AA 2 (uNode (Fz.step N) (k + 1)) (Fz.step N) ≤
          (1 + CAl * Fz.step N) * (CL.chain p X N).AA 2 (uNode (Fz.step N) k) (Fz.step N) ∧
        (CL.chain p X N).AA 2 (uNode (Fz.step N) k) (Fz.step N) ≤
          (1 + CAl * Fz.step N) * (CL.chain p X N).AA 2 (uNode (Fz.step N) (k + 1)) (Fz.step N))
    (hreg : ∀ p ∈ P, ∀ X, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N, CL.N0 ≤ N →
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 2 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi) ∧
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n + 1 < (CL.chain p X N).NR → ∀ i j : Fin 2,
        |(CL.chain p X N).PiP 2 (uNode (Fz.step N) (n + 1)) (Fz.step N) i j -
          (CL.chain p X N).PiP 2 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPi * Fz.step N) ∧
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n ≤ (CL.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
            ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
            (uNode (Fz.step N) n) (Fz.step N) α| ≤ CD0 * Fz.step N ^ (m + 1)) ∧
      (∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n < (CL.chain p X N).NR → ∀ α : Fin 2,
        |defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
            ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
            (uNode (Fz.step N) (n + 1)) (Fz.step N) α -
          defectRow ((CL.chain p X N).pp 2) ((CL.chain p X N).qq 2) ((CL.chain p X N).AA 2)
            ((CL.chain p X N).BB 2) ((CL.chain p X N).PiP 2) ((CL.chain p X N).PiM 2)
            (uNode (Fz.step N) n) (Fz.step N) α| ≤ CD1 * Fz.step N ^ (m + 2)))
    {p : Par × ℝ} (hp : p ∈ P) {N : ℕ} (hN : CL.N0 ≤ N)
    {κ : Type*} (X : κ → ℝ) (hX : ∀ k, |X k - Fz.bandHi p| ≤ CL.δ0)
    {n_lo n_hi : ℤ} (hlo0 : 0 ≤ n_lo) (hspan : n_lo < n_hi) (hhiN : n_hi ≤ (N : ℤ))
    (hj1 : ∀ k, (CL.chain p (X k) N).jj 1 ≤ n_lo)
    (hNR : ∀ k, n_hi < (CL.chain p (X k) N).NR)
    (hcol : ∀ n : ℤ, n_lo ≤ n → n ≤ n_hi → |uNode (Fz.step N) n - CL.uc p| ≤ 2 * CL.η) :
    PieceRowReg (fun k => CL.chain p (X k) N) 2 (fun _ _ => 1) (Fz.step N) m n_lo n_hi
      CL.cs.cm (max CL.CA 1) 1 (max CL.cs.KA (CAl * CL.cs.KA)) CL.CBc CPi CD0 CD1 := by
  have hh : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have h2mem : ∀ k (lam : ℝ), (2 : ℕ) ∈ Finset.Icc 1 ((CL.chain p (X k) N).rescale1 lam).P := fun k _ => by
    show 2 ∈ Finset.Icc 1 (CL.chain p (X k) N).P; rw [(CL.shape p hp (X k) (hX k) N hN).1]; decide
  have h3mem : ∀ k (lam : ℝ), (3 : ℕ) ∈ Finset.Icc 1 ((CL.chain p (X k) N).rescale1 lam).P := fun k _ => by
    show 3 ∈ Finset.Icc 1 (CL.chain p (X k) N).P; rw [(CL.shape p hp (X k) (hX k) N hN).1]; decide
  have hjj3 : ∀ k, (CL.chain p (X k) N).jj 3 = (CL.chain p (X k) N).NR - 1 := fun k => by
    have hv := CL.valid p hp (X k) (hX k) N hN
    have hP := (CL.shape p hp (X k) (hX k) N hN).1
    have := hv.jj_last
    simpa [LadderData.rescale1, hP] using this
  have hA_bd_all : ∀ k, ∀ n : ℤ, n_lo ≤ n → n ≤ n_hi →
      |(CL.chain p (X k) N).AA 2 (uNode (Fz.step N) n) (Fz.step N)| ≤ CL.cs.KA := fun k n hn0 hnhi => by
    have hv := CL.valid p hp (X k) (hX k) N hN
    have hsh := CL.shared_PC p hp (X k) (hX k) N hN
    by_cases hle : n ≤ (CL.chain p (X k) N).jj 2 + 1
    · have hmem : n ∈ Finset.Icc (max ((CL.chain p (X k) N).jj 1) 0) ((CL.chain p (X k) N).jj 2 + 1) :=
        Finset.mem_Icc.mpr ⟨max_le ((hj1 k).trans hn0) (hlo0.trans hn0), hle⟩
      simpa [LadderData.rescale1, uNode] using hv.A_bd 2 (h2mem k _) n hmem
    · have hmem : n ∈ Finset.Icc (max ((CL.chain p (X k) N).jj 2) 0) ((CL.chain p (X k) N).jj 3 + 1) := by
        rw [hjj3 k]; have := hNR k; exact Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩
      have h3 := hv.A_bd 3 (h3mem k _) n hmem
      simpa [LadderData.rescale1, uNode, hsh.2.2.2.2.2.2.2.2.1] using h3
  refine
    { hh := hh
      hlo_nonneg := hlo0
      hspan := hspan
      hcm := CL.cs.cm_pos
      hCp := lt_of_lt_of_le one_pos (le_max_right _ _)
      hω := one_pos
      hCA := le_max_of_le_left CL.cs.KA_nonneg
      hCB := CL.consts_pos4.2
      hCPi := hCPi
      hCD0 := hCD0
      hCD1 := hCD1
      ladder := fun k => soft_ladder2 CL hp (hX k) hN
      dd_eq := fun k => by funext s h'; exact (CL.shared_PC p hp (X k) (hX k) N hN).1 s h'
      cas_lb := fun k n hn0 hnhi => by
        have hv := CL.valid p hp (X k) (hX k) N hN
        have hsh := CL.shared_PC p hp (X k) (hX k) N hN
        by_cases hle : n ≤ (CL.chain p (X k) N).jj 2 + 1
        · have hmem : n ∈ Finset.Icc (max ((CL.chain p (X k) N).jj 1) 0) ((CL.chain p (X k) N).jj 2 + 1) :=
            Finset.mem_Icc.mpr ⟨max_le ((hj1 k).trans hn0) (hlo0.trans hn0), hle⟩
          simpa [LadderData.rescale1, uNode] using hv.cas_lb 2 (h2mem k _) n hmem
        · have hmem : n ∈ Finset.Icc (max ((CL.chain p (X k) N).jj 2) 0) ((CL.chain p (X k) N).jj 3 + 1) := by
            rw [hjj3 k]; have := hNR k; exact Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩
          have h3 := hv.cas_lb 3 (h3mem k _) n hmem
          simpa [LadderData.rescale1, uNode, hsh.2.2.2.1, hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1,
            hsh.2.2.2.2.2.2.2.2.2] using h3
      pp_bd := fun k n hn0 hnhi => by
        have hv := CL.valid p hp (X k) (hX k) N hN
        have hsh := CL.shared_PC p hp (X k) (hX k) N hN
        have hmem : n ∈ Finset.Icc (-1 : ℤ) (CL.chain p (X k) N).NR := by
          have := hNR k; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hAeq : (CL.chain p (X k) N).pp 2 (uNode (Fz.step N) n + Fz.step N / 2) (Fz.step N) = Fz.bondA p N n := by
          have h1 := hv.A_eq 2 (h2mem k _) n hmem
          have h2 := CL.A_bond p hp (X k) (hX k) N hN n hmem
          rw [← h2]; simpa [LadderData.rescale1, ladderA, bondUp, Dp, uNode, hsh.1] using h1
        rw [hAeq, abs_of_nonneg (by unfold SymbolFamily.bondA; split_ifs <;> positivity)]
        exact (CL.bondA_le p hp N hN n).trans (le_max_left _ _)
      dd_up := fun _ _ _ => ⟨one_pos, le_rfl⟩
      dd_dn_last := ⟨one_pos, le_rfl⟩
      d2_ne := fun k _ _ _ => by
        unfold Dp; rw [(CL.d2_PC p hp (X k) (hX k) N hN).1]; exact one_ne_zero
      A_bd := fun k n hn0 hnhi => (hA_bd_all k n hn0 hnhi).trans (le_max_left _ _)
      A_step := fun k n hn0 hnhi => by
        have hrat := hAA2 p hp (X k) (hX k) N hN n (by omega) (by omega)
          (hcol n hn0 hnhi.le) (hcol (n + 1) (by omega) (by omega))
        have hA0_pos : 0 ≤ (CL.chain p (X k) N).AA 2 (uNode (Fz.step N) n) (Fz.step N) :=
          CL.consts_pos4.1.le.trans (CL.corr_PC p hp (X k) (hX k) N hN n (by omega) (by omega) (hcol n hn0 hnhi.le)).1
        have hA1_pos : 0 ≤ (CL.chain p (X k) N).AA 2 (uNode (Fz.step N) (n + 1)) (Fz.step N) :=
          CL.consts_pos4.1.le.trans (CL.corr_PC p hp (X k) (hX k) N hN (n + 1) (by omega) (by omega) (hcol (n + 1) (by omega) (by omega))).1
        have hA0_le : (CL.chain p (X k) N).AA 2 (uNode (Fz.step N) n) (Fz.step N) ≤ CL.cs.KA :=
          (abs_of_nonneg hA0_pos) ▸ hA_bd_all k n hn0 hnhi.le
        have hA1_le : (CL.chain p (X k) N).AA 2 (uNode (Fz.step N) (n + 1)) (Fz.step N) ≤ CL.cs.KA :=
          (abs_of_nonneg hA1_pos) ▸ hA_bd_all k (n + 1) (by omega) (by omega)
        have hstep : |(CL.chain p (X k) N).AA 2 (uNode (Fz.step N) (n + 1)) (Fz.step N) -
            (CL.chain p (X k) N).AA 2 (uNode (Fz.step N) n) (Fz.step N)| ≤ CAl * CL.cs.KA * Fz.step N := by
          have hch : 0 ≤ CAl * Fz.step N := mul_nonneg hCAl hh.le
          rw [abs_le]; constructor
          · nlinarith only [hrat.2, hA1_le, hch]
          · nlinarith only [hrat.1, hA0_le, hch]
        exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
      B_bd := fun k n hn0 hnhi =>
        (CL.corr_PC p hp (X k) (hX k) N hN n (by omega) (by omega) (hcol n hn0 hnhi)).2
      PiP_bd := fun k n hn0 hnhi i j =>
        (hreg p hp (X k) (hX k) N hN).1 n ((hj1 k).trans hn0) (lt_trans hnhi (hNR k)) i j
      PiP_step := fun k n hn0 hnhi i j =>
        (hreg p hp (X k) (hX k) N hN).2.1 n ((hj1 k).trans hn0) (lt_trans hnhi (hNR k)) i j
      def_bd := fun k n hn0 hnhi α =>
        (hreg p hp (X k) (hX k) N hN).2.2.1 n ((hj1 k).trans hn0) (hnhi.trans (hNR k).le) α
      def_step := fun k n hn0 hnhi α =>
        (hreg p hp (X k) (hX k) N hN).2.2.2 n ((hj1 k).trans hn0) (lt_trans hnhi (hNR k)) α }

end SoftPiece

/-! ### Uniform diagonal bound, half-collar residual, and collar decomposition -/

section SoftDecomp

/-- Uniform bound on `|Fz.diagQ p N X i|` for `p ∈ P`, `|X - Fz.bandHi p| ≤ δ0`, `Fz.step N ≤ 1`. -/
lemma soft_diagQ_bound {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {Kd r0 : ℕ}
    (hr0 : StdAssump Fz P Kd r0) (δ0 : ℝ) (hδ0 : 0 ≤ δ0) :
    ∃ CQ : ℝ, 0 ≤ CQ ∧ ∀ p ∈ P, ∀ N : ℕ, Fz.step N ≤ 1 → ∀ X : ℝ, |X - Fz.bandHi p| ≤ δ0 →
      ∀ i : Fin (N + 1), |Fz.diagQ p N X (i : ℤ)| ≤ CQ := by
  have hcr := coreReg_of_EK hr0.1 hr0.2.1
  obtain ⟨MB, hMB⟩ := (hcr.compact.prod isCompact_Icc).exists_bound_of_continuousOn hcr.regB
  obtain ⟨MG, hMG⟩ := jet_bound hcr.compact hcr.regG (k := 0) (by omega)
  obtain ⟨C0, hC0⟩ := hcr.rem
  obtain ⟨g, _, hUp⟩ := upHyp_of_hypOn hr0.2.2
  set MB' := max MB 0
  set MG' := max MG 0
  set C0' := max C0 0
  set Mhi := MB' + 2 * Real.sqrt (Fz.L ^ 2 * MG')
  refine ⟨(MB' + C0') + Mhi + δ0, by positivity, fun p hp N hN1 X hX i => ?_⟩
  have hh0 : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have hL : Fz.step N * ((N : ℝ) + 1) = Fz.L := step_mul_succ Fz N
  have hui : uNode (Fz.step N) (i : ℤ) ∈ Set.Icc (0 : ℝ) Fz.L := by
    refine ⟨?_, ?_⟩
    · unfold uNode; positivity
    · unfold uNode
      have hiN : ((i : ℕ) : ℝ) + 1 / 2 ≤ (N : ℝ) + 1 := by
        have : ((i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        linarith
      calc (((i : ℤ) : ℝ) + 1 / 2) * Fz.step N = (((i : ℕ) : ℝ) + 1 / 2) * Fz.step N := by norm_cast
        _ ≤ ((N : ℝ) + 1) * Fz.step N := mul_le_mul_of_nonneg_right hiN hh0.le
        _ = Fz.L := by linarith
  have hB0 : |Fz.B 0 p (uNode (Fz.step N) (i : ℤ))| ≤ MB' := by
    have := hMB (p, uNode (Fz.step N) (i : ℤ)) ⟨hp, hui⟩
    exact (by simpa using this : |Fz.B 0 p (uNode (Fz.step N) (i : ℤ))| ≤ MB).trans (le_max_left _ _)
  have hBrem : |Fz.entryB p N (i : ℤ) - Fz.B 0 p (uNode (Fz.step N) (i : ℤ))| ≤ C0' := by
    have h1 := (hC0 p hp N hN1 (uNode (Fz.step N) (i : ℤ)) hui).2
    have hpow : Fz.step N ^ 2 ≤ 1 := pow_le_one₀ hh0.le hN1
    have hEq : Fz.entryB p N (i : ℤ) = Fz.Bh p (Fz.step N) (uNode (Fz.step N) (i : ℤ)) := by
      unfold SymbolFamily.entryB uNode; rfl
    rw [hEq]
    calc |Fz.Bh p (Fz.step N) (uNode (Fz.step N) (i : ℤ)) - Fz.B 0 p (uNode (Fz.step N) (i : ℤ))|
        ≤ C0 * Fz.step N ^ 2 := h1
      _ ≤ C0' * 1 := mul_le_mul (le_max_left _ _) hpow (by positivity) (le_max_right _ _)
      _ = C0' := mul_one _
  have hBent : |Fz.entryB p N (i : ℤ)| ≤ MB' + C0' := by
    calc |Fz.entryB p N (i : ℤ)|
        = |(Fz.entryB p N (i : ℤ) - Fz.B 0 p (uNode (Fz.step N) (i : ℤ))) +
            Fz.B 0 p (uNode (Fz.step N) (i : ℤ))| := by ring_nf
      _ ≤ |Fz.entryB p N (i : ℤ) - Fz.B 0 p (uNode (Fz.step N) (i : ℤ))| +
            |Fz.B 0 p (uNode (Fz.step N) (i : ℤ))| := abs_add_le _ _
      _ ≤ C0' + MB' := add_le_add hBrem hB0
      _ = MB' + C0' := add_comm _ _
  have hhi : |Fz.bandHi p| ≤ Mhi := by
    obtain ⟨_, uc, huc0, hucL, hucEq⟩ := hUp p hp
    have huc_mem : uc ∈ Set.Icc (0 : ℝ) Fz.L := ⟨huc0.le, hucL.le⟩
    have hfeq : fPlus Fz.L (Fz.G 0 p) (Fz.B 0 p) uc = Fz.bandHi p := (hucEq uc huc_mem).2 rfl
    rw [← hfeq]; unfold fPlus E0
    have hBu : |Fz.B 0 p uc| ≤ MB' :=
      (by simpa using hMB (p, uc) ⟨hp, huc_mem⟩ : |Fz.B 0 p uc| ≤ MB).trans (le_max_left _ _)
    have hGu : Fz.G 0 p uc ≤ MG' := by
      have h0 := hMG p hp uc huc_mem
      rw [iteratedDerivWithin_zero] at h0
      exact (le_abs_self _).trans (h0.trans (le_max_left _ _))
    have hE_le : uc * (Fz.L - uc) * Fz.G 0 p uc ≤ Fz.L ^ 2 * MG' := by
      have hprod : uc * (Fz.L - uc) ≤ Fz.L ^ 2 := by nlinarith only [huc0, hucL]
      have hprod0 : 0 ≤ uc * (Fz.L - uc) := by nlinarith only [huc0, hucL]
      calc uc * (Fz.L - uc) * Fz.G 0 p uc ≤ uc * (Fz.L - uc) * MG' := mul_le_mul_of_nonneg_left hGu hprod0
        _ ≤ Fz.L ^ 2 * MG' := mul_le_mul_of_nonneg_right hprod (le_max_right _ _)
    have hsq : Real.sqrt (uc * (Fz.L - uc) * Fz.G 0 p uc) ≤ Real.sqrt (Fz.L ^ 2 * MG') :=
      Real.sqrt_le_sqrt hE_le
    calc |Fz.B 0 p uc + 2 * Real.sqrt (uc * (Fz.L - uc) * Fz.G 0 p uc)|
        ≤ |Fz.B 0 p uc| + |2 * Real.sqrt (uc * (Fz.L - uc) * Fz.G 0 p uc)| := abs_add_le _ _
      _ = |Fz.B 0 p uc| + 2 * Real.sqrt (uc * (Fz.L - uc) * Fz.G 0 p uc) := by
          rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sqrt (uc * (Fz.L - uc) * Fz.G 0 p uc) by positivity)]
      _ ≤ MB' + 2 * Real.sqrt (Fz.L ^ 2 * MG') := by linarith only [hBu, hsq]
  have hQ : Fz.diagQ p N X (i : ℤ) = (X - Fz.bandHi p) - (Fz.entryB p N (i : ℤ) - Fz.bandHi p) := by
    unfold SymbolFamily.diagQ; ring
  rw [hQ]
  calc |(X - Fz.bandHi p) - (Fz.entryB p N (i : ℤ) - Fz.bandHi p)|
      ≤ |X - Fz.bandHi p| + |Fz.entryB p N (i : ℤ) - Fz.bandHi p| := abs_sub _ _
    _ ≤ |X - Fz.bandHi p| + (|Fz.entryB p N (i : ℤ)| + |Fz.bandHi p|) := by
        gcongr; exact abs_sub _ _
    _ ≤ (MB' + C0') + Mhi + δ0 := by linarith only [hBent, hhi, hX]

/-- Half-collar residual bound for one PC chart `CL` on rows `r_lo .. r_hi`:
`‖R_half‖ ≤ C_half * h^{m+1} * ‖F_half‖`. -/
lemma soft_half_residual_le {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ} (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))
    (hreg : SoftRowReg CL) :
    ∃ C_half : ℝ, 0 ≤ C_half ∧
      ∀ p ∈ P, ∀ N : ℕ, CL.N0 ≤ N → Fz.step N ≤ 1 →
        ∀ (S : Finset (Fin (N + 1))) (X : S → ℝ), (∀ k : S, |X k - Fz.bandHi p| ≤ CL.δ0) →
        ∀ (r_lo r_hi : ℤ), 1 ≤ r_lo → r_lo < r_hi → r_hi ≤ (N : ℤ) →
          (∀ k : S, (CL.chain p (X k) N).jj 1 ≤ r_lo) →
          (∀ k : S, r_hi < (CL.chain p (X k) N).NR) →
          (∀ n : ℤ, r_lo ≤ n → n ≤ r_hi → |uNode (Fz.step N) n - CL.uc p| ≤ 2 * CL.η) →
          ∀ (s : S → ℝ) (F R : Matrix (Fin (N + 1)) S ℝ),
            (∀ i : Fin (N + 1), ∀ k : S, r_lo ≤ (i : ℤ) → (i : ℤ) ≤ r_hi →
              F i k = s k * (CL.chain p (X k) N).phi (Fz.step N) 0 2 (i : ℤ)) →
            (∀ i : Fin (N + 1), ∀ k : S,
              R i k = if r_lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ r_hi
                then s k * Lop (Fz.bondA p N) (Fz.diagQ p N (X k)) ((CL.chain p (X k) N).phi (Fz.step N) 0 2) (i : ℤ)
                else 0) →
            ‖R‖ ≤ C_half * Fz.step N ^ (m + 1) * ‖F‖ := by
  obtain ⟨CPi, CD0, CD1, hCPi, hCD0, hCD1, Hreg⟩ := hreg
  obtain ⟨CAl, hCAl, hAA2⟩ := CL.AA2_ratio
  set Cp := max CL.CA 1
  set CA := max CL.cs.KA (CAl * CL.cs.KA)
  set Cg := glueConst Fz.L CL.cs.cm Cp 1 CA CL.CBc CPi
  set C_half := (CD0 + Fz.L * CD1) * Cg
  have hCg : 0 ≤ Cg := glueConst_nonneg Fz.L_pos.le CL.cs.cm_pos (lt_of_lt_of_le one_pos (le_max_right _ _))
    one_pos (le_max_of_le_left CL.cs.KA_nonneg) CL.consts_pos4.2 hCPi
  refine ⟨C_half, by have := Fz.L_pos; positivity, ?_⟩
  intro p hp N hN hh1 S X hX r_lo r_hi hlo1 hspan hhiN hj1 hNR hcol s F R hF hR
  have hh : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have hL : Fz.step N * ((N : ℝ) + 1) = Fz.L := step_mul_succ Fz N
  have hlen : ((r_hi - r_lo : ℤ) : ℝ) * Fz.step N ≤ Fz.L := by
    have hle : ((r_hi - r_lo : ℤ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : r_hi - r_lo ≤ (N : ℤ) + 1)
    calc ((r_hi - r_lo : ℤ) : ℝ) * Fz.step N ≤ ((N : ℝ) + 1) * Fz.step N := mul_le_mul_of_nonneg_right hle hh.le
      _ = Fz.L := by linarith
  have hPR := soft_pieceRowReg CL hCPi hCD0 hCD1 hCAl hAA2 Hreg hp hN X hX (by omega) hspan hhiN hj1 hNR hcol
  set nLen : ℕ := (r_hi - r_lo).toNat + 1
  have hnLen : (nLen : ℤ) = r_hi - r_lo + 1 := by
    have := Int.toNat_of_nonneg (show 0 ≤ r_hi - r_lo by omega); omega
  set F_loc : Matrix (Fin nLen) S ℝ := Matrix.of fun i k =>
    (CL.chain p (X k) N).AA 2 (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) *
        (s k * (CL.chain p (X k) N).wf 2 0 (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) 0) +
      Fz.step N * (CL.chain p (X k) N).BB 2 (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) *
        (s k * (CL.chain p (X k) N).wf 2 0 (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) 1)
  set R_loc : Matrix (Fin nLen) S ℝ := Matrix.of fun i k =>
    defectRow ((CL.chain p (X k) N).pp 2) ((CL.chain p (X k) N).qq 2) ((CL.chain p (X k) N).AA 2)
          ((CL.chain p (X k) N).BB 2) ((CL.chain p (X k) N).PiP 2) ((CL.chain p (X k) N).PiM 2)
          (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) 0 *
        (s k * (CL.chain p (X k) N).wf 2 0 (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) 0) +
      defectRow ((CL.chain p (X k) N).pp 2) ((CL.chain p (X k) N).qq 2) ((CL.chain p (X k) N).AA 2)
          ((CL.chain p (X k) N).BB 2) ((CL.chain p (X k) N).PiP 2) ((CL.chain p (X k) N).PiM 2)
          (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) 1 *
        (s k * (CL.chain p (X k) N).wf 2 0 (uNode (Fz.step N) (r_lo + (i : ℤ))) (Fz.step N) 1)
  have hloc := local_defect_piece_bound hPR hh1 hlen Fz.L_pos.le s
  have hR_le : ‖R‖ ≤ ‖R_loc‖ := by
    let f : Fin nLen → Fin (N + 1) := fun i => ⟨(r_lo + (i : ℤ)).toNat, by
      have hi : (i : ℕ) < nLen := i.isLt
      omega⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : (f i : ℕ) = (f j : ℕ) := congrArg Fin.val hij
      ext; dsimp [f] at hval; omega
    refine norm_zeroPadRows_le f hf_inj R R_loc (fun i k => ?_) (fun i k hi => ?_)
    · rw [hR (f i) k]
      have hfi : ((f i : ℕ) : ℤ) = r_lo + (i : ℤ) := Int.toNat_of_nonneg (by omega)
      have hmem : r_lo ≤ ((f i : ℕ) : ℤ) ∧ ((f i : ℕ) : ℤ) ≤ r_hi := by
        have hi : (i : ℕ) < nLen := i.isLt
        omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), hfi]
      have h1 : 1 ≤ r_lo + (i : ℤ) := by omega
      have h2 : r_lo + (i : ℤ) ≤ (CL.chain p (X k) N).NR := by
        have := hNR k; have hi : (i : ℕ) < nLen := i.isLt; omega
      rw [soft_Lop_phi2 CL hp (hX k) hN h1 h2]
      dsimp only [R_loc, Matrix.of_apply]; ring
    · rw [hR i k, ite_eq_right_iff.mpr]
      rintro ⟨hlo, hhi⟩
      exact absurd (show f ⟨((i : ℤ) - r_lo).toNat, by omega⟩ = i by ext; dsimp [f]; omega) (hi _)
  have hF_le : ‖F_loc‖ ≤ ‖F‖ := by
    let f : Fin nLen → Fin (N + 1) := fun i => ⟨(r_lo + (i : ℤ)).toNat, by
      have hi : (i : ℕ) < nLen := i.isLt
      omega⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : (f i : ℕ) = (f j : ℕ) := congrArg Fin.val hij
      ext; dsimp [f] at hval; omega
    have heq : F_loc = F.submatrix f id := by
      ext i k
      simp only [Matrix.submatrix_apply, id_eq]
      have hfi : ((f i : ℕ) : ℤ) = r_lo + (i : ℤ) := Int.toNat_of_nonneg (by omega)
      have hmem1 : r_lo ≤ ((f i : ℕ) : ℤ) := by omega
      have hmem2 : ((f i : ℕ) : ℤ) ≤ r_hi := by have := i.isLt; omega
      rw [hF (f i) k hmem1 hmem2, hfi]
      dsimp only [F_loc, Matrix.of_apply]
      unfold LadderData.phi ladderSeq dot vrow uNode; simp; ring
    rw [heq]
    exact norm_submatrix_le_of_injective F f id hf_inj Function.injective_id
  calc ‖R‖ ≤ ‖R_loc‖ := hR_le
    _ ≤ C_half * Fz.step N ^ (m + 1) * ‖F_loc‖ := hloc
    _ ≤ C_half * Fz.step N ^ (m + 1) * ‖F‖ :=
        mul_le_mul_of_nonneg_left hF_le (by have := Fz.L_pos; positivity)

/-- Pure algebraic collar decomposition for a Jacobi matrix `J` and a spliced comparison matrix `G`
that agrees with `fL` on `n1 + 1 .. r` and with `fR` on `r + 1 .. n4 - 1`:
`J G - G diag X = (R_out + R_L + R_R + R_bdry) + seamMat r (a r) d_r d_{r+1}`. -/
lemma soft_collar_decomp {Par' : Type*} {F : SymbolFamily Par'} {μ : Par'} {N : ℕ} {S : Finset (Fin (N + 1))}
    (X : S → ℝ) (r : Fin N) (n1 n4 : ℤ)
    (hn1 : 0 ≤ n1) (hL_lt : n1 + 1 < (r : ℤ)) (hR_lt : (r : ℤ) + 1 < n4 - 1) (hn4 : n4 ≤ (N : ℤ))
    (fL fR : S → ℤ → ℝ) (G : Matrix (Fin (N + 1)) S ℝ)
    (hG : ∀ i : Fin (N + 1), ∀ k : S, n1 + 1 ≤ (i : ℤ) → (i : ℤ) ≤ n4 - 1 →
      G i k = if (i : ℤ) ≤ (r : ℤ) then fL k (i : ℤ) else fR k (i : ℤ)) :
    let J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := F.jacobiMat μ N
    let G_out : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
      if n1 + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ n4 - 1 then 0 else G i k
    let R_out : Matrix (Fin (N + 1)) S ℝ := J * G_out - G_out * Matrix.diagonal X
    let R_L : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
      if n1 + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (r : ℤ) then Lop (F.bondA μ N) (F.diagQ μ N (X k)) (fL k) (i : ℤ) else 0
    let R_R : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
      if (r : ℤ) + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ n4 - 1 then Lop (F.bondA μ N) (F.diagQ μ N (X k)) (fR k) (i : ℤ) else 0
    let R_bdry : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
      (if (i : ℤ) = n1 then F.bondA μ N n1 * fL k (n1 + 1) else 0) +
      (if (i : ℤ) = n1 + 1 then -F.bondA μ N n1 * fL k n1 else 0) +
      (if (i : ℤ) = n4 - 1 then -F.bondA μ N (n4 - 1) * fR k n4 else 0) +
      (if (i : ℤ) = n4 then F.bondA μ N (n4 - 1) * fR k (n4 - 1) else 0)
    J * G - G * Matrix.diagonal X =
      (R_out + R_L + R_R + R_bdry) +
        seamMat r (F.bondA μ N (r : ℤ)) (fun k => fL k (r : ℤ) - fR k (r : ℤ))
          (fun k => fL k ((r : ℤ) + 1) - fR k ((r : ℤ) + 1)) := by
  intro J G_out R_out R_L R_R R_bdry
  let G_col : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
    if n1 + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ n4 - 1 then G i k else 0
  have hGsplit : G = G_col + G_out := by
    ext i k; simp only [Matrix.add_apply, G_col, G_out, Matrix.of_apply]; split_ifs <;> ring
  have hLHS : J * G - G * Matrix.diagonal X = (J * G_col - G_col * Matrix.diagonal X) + R_out := by
    rw [hGsplit, Matrix.mul_add, Matrix.add_mul]; dsimp only [R_out]; abel
  rw [hLHS]
  suffices hcol : J * G_col - G_col * Matrix.diagonal X =
      (R_L + R_R + R_bdry) +
        seamMat r (F.bondA μ N (r : ℤ)) (fun k => fL k (r : ℤ) - fR k (r : ℤ))
          (fun k => fL k ((r : ℤ) + 1) - fR k ((r : ℤ) + 1)) by
    rw [hcol]; abel
  ext i k
  dsimp only [J]
  rw [jacobiMat_mul_sub_diag_apply]
  have hGcol_val : ∀ j : Fin (N + 1), G_col j k =
      if n1 + 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ n4 - 1 then
        (if (j : ℤ) ≤ (r : ℤ) then fL k (j : ℤ) else fR k (j : ℤ))
      else 0 := fun j => by
    simp only [G_col, Matrix.of_apply]
    by_cases h : n1 + 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ n4 - 1
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact hG j k h.1 h.2
    · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h), ite_eq_right_iff.mpr (fun hn => absurd hn h)]
  simp only [Matrix.add_apply, R_L, R_R, R_bdry, seamMat, Matrix.of_apply, Lop]
  have hcast : (i = r.castSucc ↔ (i : ℤ) = (r : ℤ)) := by
    constructor
    · intro h; subst h; simp
    · intro h; ext; exact_mod_cast h
  have hsucc : (i = r.succ ↔ (i : ℤ) = (r : ℤ) + 1) := by
    constructor
    · intro h; subst h; simp
    · intro h; ext; exact_mod_cast h
  simp only [hcast, hsucc]
  set m : ℤ := (i : ℤ)
  have hm0 : 0 ≤ m := by omega
  have hmN : m ≤ (N : ℤ) := by omega
  have hcur : (if hn : 0 ≤ m ∧ m ≤ (N : ℤ) then G_col ⟨m.toNat, by omega⟩ k else 0) =
      if n1 + 1 ≤ m ∧ m ≤ n4 - 1 then (if m ≤ (r : ℤ) then fL k m else fR k m) else 0 := by
    have h1 : 0 ≤ m ∧ m ≤ (N : ℤ) := ⟨hm0, hmN⟩
    simp only [h1]
    have heq : (⟨m.toNat, by omega⟩ : Fin (N + 1)) = i := by ext; simp [m]
    rw [heq]; exact hGcol_val i
  have hprev : (if hn : 0 ≤ m - 1 ∧ m - 1 ≤ (N : ℤ) then G_col ⟨(m - 1).toNat, by omega⟩ k else 0) =
      if n1 + 2 ≤ m ∧ m ≤ n4 then (if m - 1 ≤ (r : ℤ) then fL k (m - 1) else fR k (m - 1)) else 0 := by
    by_cases h1 : 0 ≤ m - 1 ∧ m - 1 ≤ (N : ℤ)
    · simp only [h1, hGcol_val]
      have hcast' : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := Int.toNat_of_nonneg h1.1
      rw [hcast']
      by_cases h2 : n1 + 2 ≤ m ∧ m ≤ n4
      · simp [h2, show n1 + 1 ≤ m - 1 ∧ m - 1 ≤ n4 - 1 by omega]
      · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | rfl
  have hnext : (if hn : 0 ≤ m + 1 ∧ m + 1 ≤ (N : ℤ) then G_col ⟨(m + 1).toNat, by omega⟩ k else 0) =
      if n1 ≤ m ∧ m ≤ n4 - 2 then (if m + 1 ≤ (r : ℤ) then fL k (m + 1) else fR k (m + 1)) else 0 := by
    by_cases h1 : 0 ≤ m + 1 ∧ m + 1 ≤ (N : ℤ)
    · simp only [h1, hGcol_val]
      have hcast' : (((m + 1).toNat : ℕ) : ℤ) = m + 1 := Int.toNat_of_nonneg h1.1
      rw [hcast']
      by_cases h2 : n1 ≤ m ∧ m ≤ n4 - 2
      · simp [h2, show n1 + 1 ≤ m + 1 ∧ m + 1 ≤ n4 - 1 by omega]
      · split_ifs <;> first | omega | rfl
    · split_ifs <;> first | omega | rfl
  rw [hcur, hprev, hnext]
  by_cases hc1 : m < n1
  · simp [show ¬(n1 ≤ m) by omega, show ¬(n1 + 1 ≤ m) by omega, show ¬(n1 + 2 ≤ m) by omega,
          show ¬((r : ℤ) + 1 ≤ m) by omega, show m ≠ n1 by omega, show m ≠ n1 + 1 by omega,
          show m ≠ n4 - 1 by omega, show m ≠ n4 by omega, show m ≠ (r : ℤ) by omega,
          show m ≠ (r : ℤ) + 1 by omega]
  by_cases hc2 : m = n1
  · rw [hc2]
    simp [show n1 ≤ n4 - 2 by omega, show n1 + 1 ≤ (r : ℤ) by omega,
          show ¬(n1 + 1 ≤ n1) by omega, show ¬(n1 + 2 ≤ n1) by omega, show ¬((r : ℤ) + 1 ≤ n1) by omega,
          show n1 ≠ n1 + 1 by omega, show n1 ≠ n4 - 1 by omega, show n1 ≠ n4 by omega,
          show n1 ≠ (r : ℤ) by omega, show n1 ≠ (r : ℤ) + 1 by omega]
  by_cases hc3 : m = n1 + 1
  · rw [hc3]
    simp [show n1 ≤ n1 + 1 by omega, show n1 + 1 ≤ n4 - 2 by omega, show n1 + 1 + 1 ≤ (r : ℤ) by omega,
          show n1 + 1 ≤ n4 - 1 by omega, show n1 + 1 ≤ (r : ℤ) by omega,
          show ¬(n1 + 2 ≤ n1 + 1) by omega, show ¬((r : ℤ) + 1 ≤ n1 + 1) by omega,
          show n1 + 1 ≠ n1 by omega, show n1 + 1 ≠ n4 - 1 by omega, show n1 + 1 ≠ n4 by omega,
          show n1 + 1 ≠ (r : ℤ) by omega, show n1 + 1 ≠ (r : ℤ) + 1 by omega]
    ring
  by_cases hc4 : m < (r : ℤ)
  · simp [show n1 ≤ m by omega, show m ≤ n4 - 2 by omega, show m + 1 ≤ (r : ℤ) by omega,
          show n1 + 1 ≤ m by omega, show m ≤ n4 - 1 by omega, show m ≤ (r : ℤ) by omega,
          show n1 + 2 ≤ m by omega, show m ≤ n4 by omega, show m - 1 ≤ (r : ℤ) by omega,
          show ¬((r : ℤ) + 1 ≤ m) by omega, show m ≠ n1 by omega, show m ≠ n1 + 1 by omega,
          show m ≠ n4 - 1 by omega, show m ≠ n4 by omega, show m ≠ (r : ℤ) by omega,
          show m ≠ (r : ℤ) + 1 by omega]
  by_cases hc5 : m = (r : ℤ)
  · rw [hc5]
    simp [show n1 ≤ (r : ℤ) by omega, show (r : ℤ) ≤ n4 - 2 by omega, show ¬((r : ℤ) + 1 ≤ (r : ℤ)) by omega,
          show n1 + 1 ≤ (r : ℤ) by omega, show (r : ℤ) ≤ n4 - 1 by omega,
          show n1 + 2 ≤ (r : ℤ) by omega, show (r : ℤ) ≤ n4 by omega, show (r : ℤ) - 1 ≤ (r : ℤ) by omega,
          show (r : ℤ) ≠ n1 by omega, show (r : ℤ) ≠ n1 + 1 by omega,
          show (r : ℤ) ≠ n4 - 1 by omega, show (r : ℤ) ≠ n4 by omega, show (r : ℤ) ≠ (r : ℤ) + 1 by omega]
    ring
  by_cases hc6 : m = (r : ℤ) + 1
  · rw [hc6]
    simp [show n1 ≤ (r : ℤ) + 1 by omega, show (r : ℤ) + 1 ≤ n4 - 2 by omega,
          show ¬((r : ℤ) + 1 + 1 ≤ (r : ℤ)) by omega, show ¬((r : ℤ) + 1 ≤ (r : ℤ)) by omega,
          show n1 + 1 ≤ (r : ℤ) + 1 by omega, show (r : ℤ) + 1 ≤ n4 - 1 by omega,
          show n1 + 2 ≤ (r : ℤ) + 1 by omega, show (r : ℤ) + 1 ≤ n4 by omega,
          show (r : ℤ) + 1 ≠ n1 by omega, show (r : ℤ) + 1 ≠ n1 + 1 by omega,
          show (r : ℤ) + 1 ≠ n4 - 1 by omega, show (r : ℤ) + 1 ≠ n4 by omega, show (r : ℤ) + 1 ≠ (r : ℤ) by omega]
    ring
  by_cases hc7 : m < n4 - 1
  · simp [show n1 ≤ m by omega, show m ≤ n4 - 2 by omega, show ¬(m + 1 ≤ (r : ℤ)) by omega,
          show n1 + 1 ≤ m by omega, show m ≤ n4 - 1 by omega, show ¬(m ≤ (r : ℤ)) by omega,
          show n1 + 2 ≤ m by omega, show m ≤ n4 by omega, show ¬(m - 1 ≤ (r : ℤ)) by omega,
          show (r : ℤ) + 1 ≤ m by omega, show m ≠ n1 by omega, show m ≠ n1 + 1 by omega,
          show m ≠ n4 - 1 by omega, show m ≠ n4 by omega, show m ≠ (r : ℤ) by omega,
          show m ≠ (r : ℤ) + 1 by omega]
  by_cases hc8 : m = n4 - 1
  · rw [hc8]
    simp [show ¬(n4 - 1 ≤ n4 - 2) by omega, show n1 + 1 ≤ n4 - 1 by omega,
          show ¬(n4 - 1 ≤ (r : ℤ)) by omega, show n1 + 2 ≤ n4 - 1 by omega, show n4 - 1 ≤ n4 by omega,
          show ¬(n4 - 1 - 1 ≤ (r : ℤ)) by omega, show (r : ℤ) + 1 ≤ n4 - 1 by omega,
          show n4 - 1 ≠ n1 by omega, show n4 - 1 ≠ n1 + 1 by omega, show n4 - 1 ≠ n4 by omega,
          show n4 - 1 ≠ (r : ℤ) by omega, show n4 - 1 ≠ (r : ℤ) + 1 by omega]
    ring
  by_cases hc9 : m = n4
  · rw [hc9]
    simp [show ¬(n4 ≤ n4 - 2) by omega, show ¬(n4 ≤ n4 - 1) by omega, show ¬(n4 ≤ (r : ℤ)) by omega,
          show n1 + 2 ≤ n4 by omega, show ¬(n4 - 1 ≤ (r : ℤ)) by omega,
          show n4 ≠ n1 by omega, show n4 ≠ n1 + 1 by omega, show n4 ≠ n4 - 1 by omega,
          show n4 ≠ (r : ℤ) by omega, show n4 ≠ (r : ℤ) + 1 by omega]
  · simp [show ¬(m ≤ n4 - 2) by omega, show ¬(m ≤ n4 - 1) by omega, show ¬(m ≤ n4) by omega,
          show ¬(m ≤ (r : ℤ)) by omega,
          show m ≠ n1 by omega, show m ≠ n1 + 1 by omega, show m ≠ n4 - 1 by omega, show m ≠ n4 by omega,
          show m ≠ (r : ℤ) by omega, show m ≠ (r : ℤ) + 1 by omega]

end SoftDecomp


end FormalResearch.JacobiEigenvectors.TheoremB

end
