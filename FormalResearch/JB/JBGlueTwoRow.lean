module

public import Mathlib
public import FormalResearch.JB.JBDefs
public import FormalResearch.JB.JBGlue

/-!
# Paper J, Theorem B: two-row reconstruction of the model carriers (`lem:thb-glue`, current form)

Source: Paper J, `/home/user/QIprojects/Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Lemma `lem:thb-glue`
(equations `eq:thb-T`, `eq:thb-T1`); proof in `app_thmB.tex`, "Proof of Lemma lem:thb-glue".

Encoding of the paper's data (rows `Fin R` are the interval `I`, re-indexed; columns `κ` are the column set `Σ`):
* `y_nk = (Y_nk, Yt_nk)` (`Yt` is the paper's `Ỹ`), `F_nk = v_nk y_nk` with `v_nk = (v1_nk, v2_nk)`.
* For each row `n` the chosen direction is `up n` (`τ(n) = +1`, otherwise `τ(n) = -1`), and `nb n` is the
  neighbour `n + τ(n)`; the paper's `n + τ(n) ∈ I` is the existence of `nb n : Fin R`, encoded by the two
  hypotheses `hnb_up`, `hnb_dn`.  `nb` does not depend on the column.
* The transfer `ω_n y_{nb n,k} = Π_nk y_nk` for the chosen sign, with `Π_nk = [[π11, π12],[π21, π22]]`, and
  `0 < ω_n ≤ ω_max`, where `ω n` is the paper's `ω^{τ(n)}_n`.
* `twoRowM` is the paper's `M^{τ(n)}_{nk}` of `eq:thb-T`: first row `v_nk`, second row `v_{nb n,k} Π_nk`.
  `N n k` is its inverse: `N n k * M n k = 1`.
* Schur bounds: for each sign, the four entries of the inverse restricted to that sign's row mask have
  Schur bound `K` (eight masked bounds `hSu`, `hSd`; the paper's `K_S`).

**Statement** (`jb_glue_two_row`): `‖Y‖ + ‖Yt‖ ≤ 4 * K * (1 + ωmax) * ‖F‖`, the paper's constant `4 K_S (1 + ω_max)`.
The proof follows the paper: `M y = (F_nk, ω_n F_{nb n,k})`, so `y = N M y` splits into two masked partial row
shifts of `F` (each of norm `≤ ωmax ‖F‖` by `norm_wShift_le`), and each of the four masked Schur multipliers
contributes `≤ K ‖F‖` or `≤ K ωmax ‖F‖`.

More general than the paper: the column type `κ` is any finite type (the single-column case is `κ = Unit`),
and the transfer is taken per column with arbitrary `Π_nk`.  Not formalised: the Casoratian/determinant
argument that produces the invertibility and Schur bounds of the model carriers (only the bound is used).
For `R = 1` the hypotheses `hnb_up`, `hnb_dn` are contradictory, so the lemma is vacuous there (the paper
requires two rows).  Satisfiability of the hypotheses for `R ≥ 2` is not checked (no witness is given).
-/

@[expose] public section

namespace FormalResearch.JB

open Matrix
open scoped Matrix.Norms.L2Operator

variable {R : ℕ}

/-- The paper's `M^{τ(n)}_{nk}` (`eq:thb-T`): first row `v_nk = (v1 n k, v2 n k)`, second row
`v_{nb n,k} Π_nk`, where `Π_nk = [[π11, π12], [π21, π22]]` (so `(v_m Π)_1 = v1_m π11 + v2_m π21`,
`(v_m Π)_2 = v1_m π12 + v2_m π22` with `m = nb n`). -/
def jbTwoRowM {κ : Type*} (v1 v2 π11 π12 π21 π22 : Matrix (Fin R) κ ℝ) (nb : Fin R → Fin R)
    (n : Fin R) (k : κ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v1 n k, v2 n k;
    v1 (nb n) k * π11 n k + v2 (nb n) k * π21 n k, v1 (nb n) k * π12 n k + v2 (nb n) k * π22 n k]

/-- The upward partial map `n ↦ nb n` on the rows with `up n` (mask of `τ = +1`). -/
def jbMaskUp (up : Fin R → Prop) [DecidablePred up] (nb : Fin R → Fin R) : Fin R → Option (Fin R) :=
  fun n => if up n then some (nb n) else none

/-- The downward partial map `n ↦ nb n` on the rows with `¬ up n` (mask of `τ = -1`). -/
def jbMaskDown (up : Fin R → Prop) [DecidablePred up] (nb : Fin R → Fin R) : Fin R → Option (Fin R) :=
  fun n => if up n then none else some (nb n)

theorem jbMaskUp_inj (up : Fin R → Prop) [DecidablePred up] (nb : Fin R → Fin R)
    (hnb : ∀ n, up n → (nb n).val = n.val + 1) :
    ∀ n n' m, jbMaskUp up nb n = some m → jbMaskUp up nb n' = some m → n = n' := by
  intro n n' m h1 h2
  unfold jbMaskUp at h1 h2
  split_ifs at h1 h2 with ha hb
  · have e : nb n = nb n' := (Option.some.inj h1).trans (Option.some.inj h2).symm
    have h3 := congrArg Fin.val e
    have h4 := hnb n ha
    have h5 := hnb n' hb
    apply Fin.ext
    omega

theorem jbMaskDown_inj (up : Fin R → Prop) [DecidablePred up] (nb : Fin R → Fin R)
    (hnb : ∀ n, ¬ up n → (nb n).val + 1 = n.val) :
    ∀ n n' m, jbMaskDown up nb n = some m → jbMaskDown up nb n' = some m → n = n' := by
  intro n n' m h1 h2
  unfold jbMaskDown at h1 h2
  split_ifs at h1 h2 with ha hb
  · have e : nb n = nb n' := (Option.some.inj h1).trans (Option.some.inj h2).symm
    have h3 := congrArg Fin.val e
    have h4 := hnb n ha
    have h5 := hnb n' hb
    apply Fin.ext
    omega

section Proof

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Weighted partial-shift bound `‖wShift ω σ Y‖ ≤ ωmax ‖Y‖` under the row bounds `0 < ω n ≤ ωmax`
(the case `ωmax < 0` has no rows, so both sides vanish). -/
theorem jb_wShift_bound {ω : Fin R → ℝ} {σ : Fin R → Option (Fin R)} {ωmax : ℝ}
    (hσ : ∀ n n' m, σ n = some m → σ n' = some m → n = n')
    (hω : ∀ n, 0 < ω n ∧ ω n ≤ ωmax) (Y : Matrix (Fin R) κ ℝ) :
    ‖wShift ω σ Y‖ ≤ ωmax * ‖Y‖ := by
  by_cases h0 : 0 ≤ ωmax
  · exact norm_wShift_le ω σ hσ h0 (fun n => by rw [abs_of_pos (hω n).1]; exact (hω n).2) Y
  · have hR : IsEmpty (Fin R) := ⟨fun n => h0 (((hω n).1).le.trans (hω n).2)⟩
    have e1 : wShift ω σ Y = 0 := Subsingleton.elim _ _
    have e2 : Y = 0 := Subsingleton.elim _ _
    rw [e1, e2]; simp

omit [Fintype κ] [DecidableEq κ] in
/-- The split of a neighbour observation into its two masked parts:
`ω_n F_{nb n, k} = (W⁺F)_{nk} + (W⁻F)_{nk}`, since exactly one mask contains row `n`. -/
theorem jb_wShift_split (up : Fin R → Prop) [DecidablePred up] (nb : Fin R → Fin R)
    (ω : Fin R → ℝ) (F : Matrix (Fin R) κ ℝ) (n : Fin R) (k : κ) :
    ω n * F (nb n) k = wShift ω (jbMaskUp up nb) F n k + wShift ω (jbMaskDown up nb) F n k := by
  by_cases h : up n <;> simp [wShift, jbMaskUp, jbMaskDown, h]

/-- Four masked Schur multipliers: `X = G1 ⊙ F + G2 ⊙ Wu + (G3 ⊙ F + G4 ⊙ Wd)` with
`‖Wu‖, ‖Wd‖ ≤ ωmax ‖F‖` gives `‖X‖ ≤ 2 K (1 + ωmax) ‖F‖`. -/
theorem jb_norm_four_le {K ωmax : ℝ} (G1 G2 G3 G4 F Wu Wd X : Matrix (Fin R) κ ℝ)
    (h1 : FormalResearch.JB.IsSchurBdd G1 K) (h2 : FormalResearch.JB.IsSchurBdd G2 K)
    (h3 : FormalResearch.JB.IsSchurBdd G3 K) (h4 : FormalResearch.JB.IsSchurBdd G4 K)
    (hWu : ‖Wu‖ ≤ ωmax * ‖F‖) (hWd : ‖Wd‖ ≤ ωmax * ‖F‖)
    (hX : X = G1 ⊙ F + G2 ⊙ Wu + (G3 ⊙ F + G4 ⊙ Wd)) :
    ‖X‖ ≤ 2 * K * (1 + ωmax) * ‖F‖ := by
  have hK : 0 ≤ K := h1.1
  have e1 := h1.2 F
  have e2 := h2.2 Wu
  have e3 := h3.2 F
  have e4 := h4.2 Wd
  have e2' : K * ‖Wu‖ ≤ K * (ωmax * ‖F‖) := mul_le_mul_of_nonneg_left hWu hK
  have e4' : K * ‖Wd‖ ≤ K * (ωmax * ‖F‖) := mul_le_mul_of_nonneg_left hWd hK
  have htri : ‖X‖ ≤ ‖G1 ⊙ F‖ + ‖G2 ⊙ Wu‖ + (‖G3 ⊙ F‖ + ‖G4 ⊙ Wd‖) := by
    rw [hX]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  nlinarith only [htri, e1, e2, e3, e4, e2', e4']

end Proof

section Glue

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Two-row reconstruction of the model carriers** (Paper J, `lem:thb-glue`, `eq:thb-T1`).
Rows `Fin R` (the interval `I`), columns `κ` (the set `Σ`).  For each row the chosen neighbour is `nb n`
(`up n` means `τ(n) = +1`), with `hnb_up`, `hnb_dn` encoding `n + τ(n) ∈ I`.  `F = v1 ⊙ Y + v2 ⊙ Yt`,
the transfers `ω_n Y_{nb n,k} = π11 Y_nk + π12 Yt_nk`, `ω_n Yt_{nb n,k} = π21 Y_nk + π22 Yt_nk` with
`0 < ω_n ≤ ωmax`; `N n k` is the inverse of `M^{τ(n)}_{nk} = jbTwoRowM ...` (`N * M = 1`); on each row mask
the four entries of `N` have Schur bound `K`.  Then `‖Y‖ + ‖Yt‖ ≤ 4 K (1 + ωmax) ‖F‖`. -/
theorem jb_glue_two_row (up : Fin R → Prop) [DecidablePred up] (nb : Fin R → Fin R)
    (hnb_up : ∀ n, up n → (nb n).val = n.val + 1)
    (hnb_dn : ∀ n, ¬ up n → (nb n).val + 1 = n.val)
    (ω : Fin R → ℝ) {ωmax : ℝ} (hω : ∀ n, 0 < ω n ∧ ω n ≤ ωmax)
    (v1 v2 Y Yt F π11 π12 π21 π22 : Matrix (Fin R) κ ℝ)
    (hF : F = v1 ⊙ Y + v2 ⊙ Yt)
    (htr1 : ∀ n k, ω n * Y (nb n) k = π11 n k * Y n k + π12 n k * Yt n k)
    (htr2 : ∀ n k, ω n * Yt (nb n) k = π21 n k * Y n k + π22 n k * Yt n k)
    (N : Fin R → κ → Matrix (Fin 2) (Fin 2) ℝ)
    (hN : ∀ n k, N n k * jbTwoRowM v1 v2 π11 π12 π21 π22 nb n k = 1)
    {K : ℝ}
    (hSu : ∀ a b : Fin 2, FormalResearch.JB.IsSchurBdd
      (Matrix.of fun n k => if up n then N n k a b else 0) K)
    (hSd : ∀ a b : Fin 2, FormalResearch.JB.IsSchurBdd
      (Matrix.of fun n k => if up n then 0 else N n k a b) K) :
    ‖Y‖ + ‖Yt‖ ≤ 4 * K * (1 + ωmax) * ‖F‖ := by
  have hFpt : ∀ n k, F n k = v1 n k * Y n k + v2 n k * Yt n k := by
    intro n k; rw [hF]; simp [hadamard_apply]
  -- the pointwise inversion: y_nk = N_nk (F_nk, ω_n F_{nb n,k})
  have hrow : ∀ n k,
      Y n k = N n k 0 0 * F n k + N n k 0 1 * (ω n * F (nb n) k) ∧
      Yt n k = N n k 1 0 * F n k + N n k 1 1 * (ω n * F (nb n) k) := by
    intro n k
    set M := jbTwoRowM v1 v2 π11 π12 π21 π22 nb n k with hMdef
    have hM00 : M 0 0 = v1 n k := by simp [hMdef, jbTwoRowM]
    have hM01 : M 0 1 = v2 n k := by simp [hMdef, jbTwoRowM]
    have hM10 : M 1 0 = v1 (nb n) k * π11 n k + v2 (nb n) k * π21 n k := by
      simp [hMdef, jbTwoRowM]
    have hM11 : M 1 1 = v1 (nb n) k * π12 n k + v2 (nb n) k * π22 n k := by
      simp [hMdef, jbTwoRowM]
    have hNM := hN n k
    rw [← hMdef] at hNM
    have e00 : N n k 0 0 * M 0 0 + N n k 0 1 * M 1 0 = 1 := by
      have := congrFun (congrFun hNM 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have e01 : N n k 0 0 * M 0 1 + N n k 0 1 * M 1 1 = 0 := by
      have := congrFun (congrFun hNM 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have e10 : N n k 1 0 * M 0 0 + N n k 1 1 * M 1 0 = 0 := by
      have := congrFun (congrFun hNM 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have e11 : N n k 1 0 * M 0 1 + N n k 1 1 * M 1 1 = 1 := by
      have := congrFun (congrFun hNM 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    -- first observation: the row `v_nk`; second: `v_{nb n,k} Π_nk y_nk = ω_n F_{nb n,k}`
    have hFn : M 0 0 * Y n k + M 0 1 * Yt n k = F n k := by
      rw [hM00, hM01, hFpt n k]
    have hFm : M 1 0 * Y n k + M 1 1 * Yt n k = ω n * F (nb n) k := by
      rw [hM10, hM11, hFpt (nb n) k]
      linear_combination (-(v1 (nb n) k)) * htr1 n k + (-(v2 (nb n) k)) * htr2 n k
    constructor
    · linear_combination (-Y n k) * e00 + (-Yt n k) * e01 + N n k 0 0 * hFn + N n k 0 1 * hFm
    · linear_combination (-Y n k) * e10 + (-Yt n k) * e11 + N n k 1 0 * hFn + N n k 1 1 * hFm
  have hWu := jb_wShift_bound (ω := ω) (σ := jbMaskUp up nb)
    (jbMaskUp_inj up nb hnb_up) hω F
  have hWd := jb_wShift_bound (ω := ω) (σ := jbMaskDown up nb)
    (jbMaskDown_inj up nb hnb_dn) hω F
  -- decomposition of Y and Yt into the four masked terms
  have hXY : Y = (Matrix.of fun n k => if up n then N n k 0 0 else 0) ⊙ F
      + (Matrix.of fun n k => if up n then N n k 0 1 else 0) ⊙ wShift ω (jbMaskUp up nb) F
      + ((Matrix.of fun n k => if up n then 0 else N n k 0 0) ⊙ F
      + (Matrix.of fun n k => if up n then 0 else N n k 0 1) ⊙ wShift ω (jbMaskDown up nb) F) := by
    ext n k
    by_cases h : up n
    · simp [h, wShift, jbMaskUp, jbMaskDown, hadamard_apply, (hrow n k).1]
    · simp [h, wShift, jbMaskUp, jbMaskDown, hadamard_apply, (hrow n k).1]
  have hXYt : Yt = (Matrix.of fun n k => if up n then N n k 1 0 else 0) ⊙ F
      + (Matrix.of fun n k => if up n then N n k 1 1 else 0) ⊙ wShift ω (jbMaskUp up nb) F
      + ((Matrix.of fun n k => if up n then 0 else N n k 1 0) ⊙ F
      + (Matrix.of fun n k => if up n then 0 else N n k 1 1) ⊙ wShift ω (jbMaskDown up nb) F) := by
    ext n k
    by_cases h : up n
    · simp [h, wShift, jbMaskUp, jbMaskDown, hadamard_apply, (hrow n k).2]
    · simp [h, wShift, jbMaskUp, jbMaskDown, hadamard_apply, (hrow n k).2]
  have b1 := jb_norm_four_le _ _ _ _ F _ _ _ (hSu 0 0) (hSu 0 1) (hSd 0 0) (hSd 0 1) hWu hWd hXY
  have b2 := jb_norm_four_le _ _ _ _ F _ _ _ (hSu 1 0) (hSu 1 1) (hSd 1 0) (hSd 1 1) hWu hWd hXYt
  linarith

end Glue

/-- info: 'FormalResearch.JB.jb_glue_two_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JB.jb_glue_two_row

end FormalResearch.JB
