module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftSeamAux
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSeams
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbBulkSeam
public import FormalResearch.JacobiEigenvectors.TheoremB.SpliceSoft
public import FormalResearch.JacobiEigenvectors.TheoremB.CollarGlue
public import FormalResearch.JacobiEigenvectors.TheoremA.SoftW2Proved
public import FormalResearch.JacobiEigenvectors.TheoremA.SoftMflat2
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZero

/-!
# Paper J, Theorem B, proof of `thm:B`, "Soft seam": the first seam bound and the chart-side lemmas (part of `ThbSoftSeam.lean`)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, proof of `thm:B`, paragraph **Soft seam** (`eq:thb-seam-weights`, line 1).
Claim class: **proved** (no premise beyond the statements' own: `ParabolicCylinderFacts`, `1 ≤ m`, `SoftMirror`, `StdAssump`).

## Statements formalised

* `softSeamD`: the seam difference `d_i = (ψ̂^L_i - κ̂ ψ̂^R_i) / N̂` of the soft block at energy `X` (splice-independent normaliser `N̂ = softNorm`).
* `softSeam_label`: the quantisation label `|a_k + k + 1/2| ≤ C h^m` of a soft column (`prop:tha-W2` (3), through `propThaW2_proved`).
* `softEnv_window_le`: the envelope numerator on the collar window, `V_n ≤ C (|λ_L|/κ_bal) M_bal(a, Z_n)` (`soft_match`, `eig_exact_data`, `molv_win_two`).
* `softSeam_d1` (**first soft bound, `hd1`**): for the fold rows `n_0, n_0 + 1` (`|u_{n_0} - u_c| ≤ h/2`) and a column `k` with `|X_k - X_s^+| ≤ δ₀`,
  `|d_{n_0,k}| + |d_{n_0+1,k}| ≤ C h^m h^{1/4} p_k^{-1/4}`, `p_k = 1 + k`.
* `pc_seg_env`: the envelopes `|ũ|+|ṽ| ≤ C p_k^{-1/4}`, `|∂_Z ũ|+|∂_Z ṽ| ≤ C p_k^{1/4}` of the balanced pair on the oscillatory segment (the paper's
  displayed bounds, from `lem:cha-PCenv` through `envelope_conj3` and `k₂ ≍ p_k`).
* `corrRow`, `softSeam_corr_step`: the corrected row map `𝒞 w = A w + hB √h ∂_Z w` and its one-step difference at the fold,
  `|𝒞w(n_0+1) - 𝒞w(n_0)| ≤ D √h p_k^{1/4}` for `w` with the envelopes above.

## Differences from the paper

* Rows: any `n_0` with `|u_{n_0} - u_c| ≤ h/2` (the paper takes `r = n_c`, which is such a row, `nearestRow_close`).
* The paper bounds the adjacent difference by differentiating the reflection identity twice (`w'' = (Z²/4 + a) w`, `h p_k = O(1)`) and integrating over a lattice step;
  `softSeam_corr_step` uses only first derivatives, since the corrector terms carry an extra `h^{3/2}` and the corrector rows are bounded (`corr_PC`, `wm_AA_le`).
* The constants are existential and uniform in `N, p ∈ P, k`, as the statements read.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA
open scoped Classical Matrix.Norms.L2Operator
open Matrix FormalResearch.MatrixAnalysis

variable {Par : Type*} [TopologicalSpace Par]

section Defs

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- The seam difference of the soft block, `d_i = (F_L - F_R)_i = (ψ̂^L_i - κ̂ ψ̂^R_i) / N̂` with the splice-independent normaliser
`N̂ = softNorm` (proof of `thm:B`, "Soft seam"). -/
def softSeamD (p : Par × ℝ) (X : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  (CL.psiHatL p X N i - softKappa CL CR p X N * softSeqR CR p X N i) / softNorm CL CR p X N

end Defs

/-! ### Small real lemmas -/

lemma rpow_quarter_sq {h : ℝ} (hh : 0 < h) : (h ^ (1 / 4 : ℝ)) ^ 2 = h ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
  norm_num

lemma rpow_neg_half {h : ℝ} (hh : 0 < h) : h ^ (-(1 : ℝ) / 2) = ((h ^ (1 / 4 : ℝ)) ^ 2)⁻¹ := by
  rw [rpow_quarter_sq hh, ← Real.rpow_neg hh.le]
  norm_num

/-- From `c T² h^{-1/2} ≤ N̂²` (`N̂ > 0`): `T ≤ N̂ h^{1/4} / √c`. -/
lemma T_le_of_norm_lb {h c T N : ℝ} (hh : 0 < h) (hc : 0 < c) (hN : 0 ≤ N)
    (hlb : c * (T ^ 2 * h ^ (-(1 : ℝ) / 2)) ≤ N ^ 2) : T ≤ N * h ^ (1 / 4 : ℝ) / Real.sqrt c := by
  have hy : 0 < h ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hh _
  rw [rpow_neg_half hh] at hlb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsc2 := Real.sq_sqrt hc.le
  rw [le_div_iff₀ hsc]
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  have h1 : c * T ^ 2 ≤ N ^ 2 * (h ^ (1 / 4 : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hlb (sq_nonneg (h ^ (1 / 4 : ℝ)))
    have e : c * (T ^ 2 * ((h ^ (1 / 4 : ℝ)) ^ 2)⁻¹) * (h ^ (1 / 4 : ℝ)) ^ 2 = c * T ^ 2 := by
      field_simp
    linarith only [this, e]
  calc (T * Real.sqrt c) ^ 2 = c * T ^ 2 := by rw [mul_pow, hsc2]; ring
    _ ≤ N ^ 2 * (h ^ (1 / 4 : ℝ)) ^ 2 := h1
    _ = (N * h ^ (1 / 4 : ℝ)) ^ 2 := by ring


section Label

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- **The quantisation label of a soft column** (`prop:tha-W2` (3), Step 0 of `app_thmA`): `|a_k + k + 1/2| ≤ C h^m` for the column `k` of
the eigen-system with `|X_k - X_s^+| ≤ δ₀`; `a_k = CL.aOf p X_k N` is the parabolic-cylinder parameter. -/
theorem softSeam_label {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    {r : ℕ} (hr : StdAssump Fz P (q / 2) r) :
    ∃ Cc h0 : ℝ, 0 ≤ Cc ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), |Xs k - Fz.bandHi p| ≤ CL.δ0 →
          |CL.aOf p (Xs k) N + (((k : ℕ) : ℝ) + 1 / 2)| ≤ Cc * Fz.step N ^ m := by
  obtain ⟨Cz, hz0, hz0p, Hz⟩ := stepZero Fz P (q / 2) r hr
  obtain ⟨Cc, h0, clam, Clam, h0p, hclam, H⟩ := propThaW2_proved CL CR Cz cPC CPC hf hm (fun h _ _ => le_rfl) hM r hr
  refine ⟨|Cc|, min h0 hz0, abs_nonneg _, lt_min h0p hz0p, ?_⟩
  intro p hp N hN hstep Xs Um hE k hX
  have hs0 : Fz.step N ≤ h0 := hstep.trans (min_le_left _ _)
  have hsz : Fz.step N ≤ hz0 := hstep.trans (min_le_right _ _)
  have hh0 : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  obtain ⟨-, hB, -⟩ := H p hp N hN hs0
  have hS0 : ∀ i, Xs i ≤ Fz.bandHi p + Cz * Fz.step N ^ 2 := fun i => (Hz p hp N hsz Xs Um hE i).2
  have hb := hB Xs Um hE hS0 k hX
  simp only [mul_one] at hb
  set S := CL.muS 0 p (Fz.bandHi p - Xs k) + ∑ s ∈ Finset.Icc 1 (q / 2), Fz.step N ^ (2 * s) * CL.muS s p (Fz.bandHi p - Xs k) with hS
  have hdef : CL.aOf p (Xs k) N = -(1 / Fz.step N) * S := rfl
  have e : CL.aOf p (Xs k) N + (((k : ℕ) : ℝ) + 1 / 2) = -(1 / Fz.step N) * (S - (((k : ℕ) : ℝ) + 1 / 2) * Fz.step N) := by
    rw [hdef]; field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / Fz.step N)]
  calc 1 / Fz.step N * |S - (((k : ℕ) : ℝ) + 1 / 2) * Fz.step N| ≤ 1 / Fz.step N * (Cc * Fz.step N ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Cc * Fz.step N ^ m := by rw [pow_succ]; field_simp
    _ ≤ |Cc| * Fz.step N ^ m := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end Label

section EnvWin

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- **The envelope numerator on the window** (`V_n ≤ C T M_bal`, `T = |λ_L| κ_bal^{-1}`): on a window row both branches of `softEnv` are `≤ C_PC e^{c}`
times `κ_bal^{-1} M_bal` times `|λ_L|` resp. `|κ̂ λ_R| ≤ (1+D_k) C_k |λ_L|` (`soft_match`, `molv_win_two`); `a ≤ 1`. -/
theorem softEnv_window_le {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR) :
    ∃ CE h0 : ℝ, 0 ≤ CE ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), |Xs k - Fz.bandHi p| ≤ CL.δ0 → CL.aOf p (Xs k) N ≤ 1 →
          ∀ n ∈ softWindow CL p (Xs k) N, softEnvNum CL CR p (Xs k) N n ≤
            CE * (|CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N)) * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := by
  have hLm : ∀ h : ℝ, 0 < h → h ≤ 1 → 1 ≤ (fun _ : ℝ => (1 : ℝ)) h := fun _ _ _ => le_rfl
  obtain ⟨Ck, Dk, cn, h0b, h0bp, hCk, hDk, hcn, Hm⟩ := soft_match CL CR hf hm hLm hM 1
  have hCPC : 0 ≤ CPC := le_trans hf.cPC_pos.le hf.cPC_le
  refine ⟨(1 + (1 + Dk) * Ck) * (CPC * Real.exp (cWt 1)),
    min (min h0b (asmH0 CL)) (min CL.softH1 (min CR.softH1 (min CL.η CR.η))), by positivity,
    lt_min (lt_min h0bp (asmH0_pos CL)) (lt_min CL.softH1_pos (lt_min CR.softH1_pos
      (lt_min CL.consts_pos.2.1 CR.consts_pos.2.1))), ?_⟩
  intro p hp N hN hstep Xs Um hE k hX ha n hn
  have hN1 : CL.N0 ≤ N := (le_max_left _ _).trans hN
  have hN2 : CR.N0 ≤ N := (le_max_right _ _).trans hN
  have hA := hstep.trans (min_le_left _ _)
  have hB := hstep.trans (min_le_right _ _)
  have sb : Fz.step N ≤ h0b := hA.trans (min_le_left _ _)
  have sA : Fz.step N ≤ asmH0 CL := hA.trans (min_le_right _ _)
  have s1 : Fz.step N ≤ CL.softH1 := hB.trans (min_le_left _ _)
  have s1R : Fz.step N ≤ CR.softH1 := hB.trans ((min_le_right _ _).trans (min_le_left _ _))
  have sη : Fz.step N ≤ CL.η := hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have sηR : Fz.step N ≤ CR.η := hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ψL, ψ', κ, hJL, hsL, hJR, hsR, hrel⟩ := eig_exact_data CL CR hM hp hN1 hN2 s1 s1R sη sηR Xs Um hE k hX
  obtain ⟨-, -, -, h4, -⟩ := Hm p hp N hN1 sb (Xs k) hX ha ψL ψ' κ hJL hsL hJR hsR hrel
  have hκ := kappaBal_pos (CL.aOf p (Xs k) N)
  have hcol := soft_win_loc CL hp hX sA hn
  have hη := CL.consts_pos.2.1
  have hnZ : |CL.Zof p (Xs k) N n| ≤ rhoWin (CL.aOf p (Xs k) N) := (Finset.mem_filter.mp hn).2
  have hb1 : ¬ (uNode (Fz.step N) n ≤ CL.uc p - CL.η / 2) := by
    intro h; have := abs_lt.mp hcol; linarith
  have hMn0 : 0 ≤ Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := Mbal_nonneg' _ _
  have hT0 : 0 ≤ |CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N) := div_nonneg (abs_nonneg _) hκ.le
  have hE0 : 0 ≤ CPC * Real.exp (cWt 1) := by positivity
  have hL0 : 0 ≤ |CL.lamL p (Xs k) N| := abs_nonneg _
  unfold softEnvNum
  rw [ite_eq_right hb1]
  by_cases hZ : CL.Zof p (Xs k) N n ≤ 0
  · rw [ite_eq_left hZ]
    have hmo := (molv_win_two hf 1 (CL.aOf p (Xs k) N) (-(CL.Zof p (Xs k) N n)) ha (by rw [abs_neg]; exact hnZ)).2
    rw [TheoremA.Mbal_neg] at hmo
    calc |CL.lamL p (Xs k) N| * Molv U V (CL.aOf p (Xs k) N) (-(CL.Zof p (Xs k) N n)) ≤
          |CL.lamL p (Xs k) N| * (CPC * Real.exp (cWt 1) * ((kappaBal (CL.aOf p (Xs k) N))⁻¹ * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n))) :=
          mul_le_mul_of_nonneg_left hmo hL0
      _ = (CPC * Real.exp (cWt 1)) * (|CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N)) * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := by
          field_simp
      _ ≤ (1 + (1 + Dk) * Ck) * (CPC * Real.exp (cWt 1)) * (|CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N)) * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := by
          have : 0 ≤ (CPC * Real.exp (cWt 1)) * (|CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N)) * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := by positivity
          nlinarith [mul_nonneg (mul_nonneg hDk hCk) this, mul_nonneg hCk this]
  · push Not at hZ
    have hb3 : uNode (Fz.step N) n < CL.uc p + CL.η / 2 := by have := abs_lt.mp hcol; linarith
    rw [ite_eq_right (not_le.mpr hZ), ite_eq_left hb3]
    have hmo := (molv_win_two hf 1 (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) ha hnZ).2
    rw [abs_mul] at *
    calc |softKappa CL CR p (Xs k) N| * |CR.lamL p (Xs k) N| * Molv U V (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) ≤
          ((1 + Dk) * Ck * |CL.lamL p (Xs k) N|) * (CPC * Real.exp (cWt 1) * ((kappaBal (CL.aOf p (Xs k) N))⁻¹ * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n))) :=
          mul_le_mul h4 hmo (TheoremA.molv_nonneg hf _ _) (by positivity)
      _ = ((1 + Dk) * Ck) * (CPC * Real.exp (cWt 1)) * (|CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N)) * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := by
          field_simp
      _ ≤ (1 + (1 + Dk) * Ck) * (CPC * Real.exp (cWt 1)) * (|CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N)) * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := by
          have : 0 ≤ (CPC * Real.exp (cWt 1)) * (|CL.lamL p (Xs k) N| / kappaBal (CL.aOf p (Xs k) N)) * Mbal (CL.aOf p (Xs k) N) (CL.Zof p (Xs k) N n) := by positivity
          nlinarith [mul_nonneg (mul_nonneg hDk hCk) this, mul_nonneg hCk this]

end EnvWin

/-- Algebra of the first seam bound: `|m| ≤ C ε T M` and `T ≤ N̂ y / s` give `|m / N̂| ≤ C ε (y / s) M`. -/
lemma d_row_bound {ε T Nn M mm y s Cs : ℝ} (hNn : 0 < Nn) (hT : T ≤ Nn * y / s)
    (hCs : 0 ≤ Cs) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hmm : |mm| ≤ Cs * ε * T * M) :
    |mm / Nn| ≤ Cs * ε * (y / s) * M := by
  rw [abs_div, abs_of_pos hNn, div_le_iff₀ hNn]
  have h1 : Cs * ε * T * M ≤ Cs * ε * (Nn * y / s) * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (mul_nonneg hCs hε)) hM
  calc |mm| ≤ Cs * ε * T * M := hmm
    _ ≤ Cs * ε * (Nn * y / s) * M := h1
    _ = Cs * ε * (y / s) * M * Nn := by ring

section SeamD

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- **Soft seam, first bound `|d_{r,k}| + |d_{r+1,k}| ≤ C h^{m+1/4} p_k^{-1/4}`** (`eq:thb-seam-weights`, line 1), for the fold rows `n_0, n_0 + 1`
(`|u_{n_0} - u_c| ≤ h/2`, e.g. `n_0 = nearestRow h u_c`) and a column `k` of the eigen-system with `|X_k - X_s^+| ≤ δ₀`, `p_k = 1 + k`.
From the window matching `|ψ̂^L - κ̂ ψ̂^R| ≤ C h^m T M_bal` (`prop:tha-splice` (b)), the normalisation `N̂ ≥ c T h^{-1/4}` (`soft_norm_lb`),
the fold geometry (`fold_pair`), the label (`softSeam_label`) and `M_bal ≍ p^{-1/4}` there (`Mbal_fold_le`). -/
theorem softSeam_d1 {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    {r : ℕ} (hr : StdAssump Fz P (q / 2) r) :
    ∃ Cd1 h0 : ℝ, 0 ≤ Cd1 ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), |Xs k - Fz.bandHi p| ≤ CL.δ0 → ∀ n0 : ℤ, |uNode (Fz.step N) n0 - CL.uc p| ≤ Fz.step N / 2 →
          |softSeamD CL CR p (Xs k) N n0| + |softSeamD CL CR p (Xs k) N (n0 + 1)| ≤
            Cd1 * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (((1 + (k : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨Cc, h1, hCc, h1p, HL⟩ := softSeam_label CL CR hf hm hM hr
  obtain ⟨Cs, h2, h2p, HS⟩ := propThaSpliceSoft_proved (cPC := cPC) (CPC := CPC) CL CR hf hm hM r hr
  obtain ⟨cn, h3, hcn, h3p, HN⟩ := soft_norm_lb CL CR hf r hr
  obtain ⟨Cp, h4, hCp, h4p, HF⟩ := fold_pair CL CL.delta0_small
  refine ⟨4 * |Cs| / Real.sqrt cn, min (min (min h1 h2) (min h3 h4)) (min 1 (1 / (4 * (Cc + 1)))), by positivity,
    lt_min (lt_min (lt_min h1p h2p) (lt_min h3p h4p)) (lt_min one_pos (by positivity)), ?_⟩
  intro p hp N hN hstep Xs Um hE k hX n0 hn0
  have hN1 : CL.N0 ≤ N := (le_max_left _ _).trans hN
  have hA := hstep.trans (min_le_left _ _)
  have hB := hstep.trans (min_le_right _ _)
  have s1 : Fz.step N ≤ h1 := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : Fz.step N ≤ h2 := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : Fz.step N ≤ h3 := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : Fz.step N ≤ h4 := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have s5 : Fz.step N ≤ 1 := hB.trans (min_le_left _ _)
  have s6 : Fz.step N ≤ 1 / (4 * (Cc + 1)) := hB.trans (min_le_right _ _)
  have hh0 : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have hlab := HL p hp N hN s1 Xs Um hE k hX
  have hεh : Fz.step N ^ m ≤ Fz.step N := pow_le_of_le_one hh0.le s5 (by omega)
  have hlab' : |CL.aOf p (Xs k) N + (((k : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4 := by
    refine hlab.trans ?_
    have : Cc * Fz.step N ^ m ≤ Cc * Fz.step N := mul_le_mul_of_nonneg_left hεh hCc
    have h2' : Cc * Fz.step N ≤ Cc * (1 / (4 * (Cc + 1))) := mul_le_mul_of_nonneg_left s6 hCc
    have h3' : Cc * (1 / (4 * (Cc + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith only [this, h2', h3']
  have ha : CL.aOf p (Xs k) N ≤ 1 := by
    have := (abs_le.1 hlab').2
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [this, hk0]
  obtain ⟨hΩ0, hΩ1, hZ0, hZ1, hCpb⟩ := HF p hp (Xs k) hX N hN1 s4 ha n0 hn0
  obtain ⟨-, HSn⟩ := HS p hp (Xs k) hX N hN s2 ha
  obtain ⟨⟨-, hmatch⟩, -⟩ := HSn n0 hΩ0 Xs Um hE k rfl
  have hnorm := HN p hp N hN1 s3 (Xs k) hX ha
  set a := CL.aOf p (Xs k) N with hadef
  set T := |CL.lamL p (Xs k) N| / kappaBal a with hT
  have hκ := kappaBal_pos a
  have hT0 : 0 ≤ T := div_nonneg (abs_nonneg _) hκ.le
  have hNn0 : 0 ≤ softNorm CL CR p (Xs k) N := Real.sqrt_nonneg _
  have hTle := T_le_of_norm_lb hh0 hcn hNn0 hnorm
  have hy : 0 < Fz.step N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hh0 _
  have hsc : 0 < Real.sqrt cn := Real.sqrt_pos.2 hcn
  have hc0 : 0 ≤ Cp * Real.sqrt (Fz.step N) := by
    have := hCp.le; positivity
  have ekk : (((1 + (k : ℕ) : ℕ) : ℝ)) = 1 + ((k : ℕ) : ℝ) := by push_cast; ring
  have hrow : ∀ n : ℤ, n ∈ softWindow CL p (Xs k) N → |CL.Zof p (Xs k) N n| ≤ Real.sqrt (max (-a) 0) + Cp * Real.sqrt (Fz.step N) →
      |softSeamD CL CR p (Xs k) N n| ≤ (|Cs| / Real.sqrt cn) * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (2 * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) := by
    intro n hn hZ
    have hM1 := Mbal_fold_le hlab' hc0 hCpb hZ
    have hm1 := hmatch n hn
    simp only [] at hm1
    have hM0 : 0 ≤ Mbal a (CL.Zof p (Xs k) N n) := Mbal_nonneg' _ _
    have hε0 : 0 ≤ Fz.step N ^ m := pow_nonneg hh0.le _
    unfold softSeamD
    rcases hNn0.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, abs_zero]
      have : 0 ≤ (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      positivity
    · have hmm : |CL.psiHatL p (Xs k) N n - softKappa CL CR p (Xs k) N * softSeqR CR p (Xs k) N n| ≤
          |Cs| * Fz.step N ^ m * T * Mbal a (CL.Zof p (Xs k) N n) := by
        refine hm1.trans ?_
        have e : Cs * Fz.step N ^ m * |CL.lamL p (Xs k) N| * (kappaBal a)⁻¹ * Mbal a (CL.Zof p (Xs k) N n) =
            Cs * Fz.step N ^ m * T * Mbal a (CL.Zof p (Xs k) N n) := by rw [hT]; ring
        rw [e]
        have h5 : 0 ≤ Fz.step N ^ m * T * Mbal a (CL.Zof p (Xs k) N n) := by positivity
        calc Cs * Fz.step N ^ m * T * Mbal a (CL.Zof p (Xs k) N n) = Cs * (Fz.step N ^ m * T * Mbal a (CL.Zof p (Xs k) N n)) := by ring
          _ ≤ |Cs| * (Fz.step N ^ m * T * Mbal a (CL.Zof p (Xs k) N n)) := mul_le_mul_of_nonneg_right (le_abs_self Cs) h5
          _ = |Cs| * Fz.step N ^ m * T * Mbal a (CL.Zof p (Xs k) N n) := by ring
      have := d_row_bound hpos hTle (abs_nonneg Cs) hε0 hM0 hmm
      refine this.trans ?_
      have h2 : |Cs| * Fz.step N ^ m * (Fz.step N ^ (1 / 4 : ℝ) / Real.sqrt cn) * Mbal a (CL.Zof p (Xs k) N n) ≤
          |Cs| * Fz.step N ^ m * (Fz.step N ^ (1 / 4 : ℝ) / Real.sqrt cn) * (2 * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hM1 (by positivity)
      refine h2.trans (le_of_eq ?_)
      field_simp
  have r0 := hrow n0 hΩ0 hZ0
  have r1 := hrow (n0 + 1) hΩ1 hZ1
  rw [ekk]
  have e2 : 4 * |Cs| / Real.sqrt cn * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) =
      (|Cs| / Real.sqrt cn) * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (2 * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) +
      (|Cs| / Real.sqrt cn) * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (2 * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) := by ring
  rw [e2]
  exact add_le_add r0 r1

end SeamD

section PCSeg

variable {U V : ℝ → ℝ → ℝ}

/-- `pcPlus` and `pcMinus` are differentiable (all components). -/
lemma pcPlus_diff {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (a : ℝ) (i : Fin 2) :
    Differentiable ℝ (pcPlus U V a i) := by
  have hU : Differentiable ℝ (U a) := (hf.slice_U a).differentiable (by simp)
  have hV : Differentiable ℝ (V a) := (hf.slice_V a).differentiable (by simp)
  fin_cases i
  · show Differentiable ℝ (pcPlus U V a 0)
    rw [wm_pcPlus0]; exact hU.const_mul _
  · show Differentiable ℝ (pcPlus U V a 1)
    by_cases ha : a ≤ 0
    · have : pcPlus U V a 1 = fun z => Real.sqrt (Real.pi / 2) * (kappaBal a)⁻¹ * V a z := by
        funext z; simp [pcPlus, ha, vt]
      rw [this]; exact hV.const_mul _
    · have : pcPlus U V a 1 = fun z => kappaBal a * U a (-z) := by
        funext z; simp [pcPlus, ha]
      rw [this]; exact (hU.comp differentiable_neg).const_mul _

lemma pcMinus_zero_diff {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (a : ℝ) :
    Differentiable ℝ (pcMinus U V a 0) := by
  rw [wm_pcMinus0]; exact (wm_diff_two hf a).2

/-- **The envelopes of the balanced pair and of their `Z`-derivatives on the oscillatory segment** (`lem:cha-PCenv`, used in the proof of `thm:B`,
"Soft seam": `|ũ| + |ṽ| ≤ C p_k^{-1/4}`, `|∂_Z ũ| + |∂_Z ṽ| ≤ C p_k^{1/4}`): for `|a + (k + 1/2)| ≤ 1/4` and `|z| ≤ √A + 2/5` (`A = max(-a, 0)`),
for both pairs `pcPlus = (ũ, ṽ)` and `pcMinus` and both components, `|y| ≤ 2 C₁ (1+k)^{-1/4}` and `|y'| ≤ 2 C₁ (1+k)^{1/4}` with `C₁ = winCB CPC 1`
(from `envelope_conj3` and `k₂ ≍ p`). -/
theorem pc_seg_env {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) {a : ℝ} {k : ℕ}
    (hlab : |a + (((k : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4) {z : ℝ} (hz : |z| ≤ Real.sqrt (max (-a) 0) + 2 / 5) (i : Fin 2) :
    (|pcPlus U V a i z| ≤ 2 * winCB CPC 1 * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) ∧
      |deriv (pcPlus U V a i) z| ≤ 2 * winCB CPC 1 * (1 + (k : ℝ)) ^ (1 / 4 : ℝ)) ∧
    (|pcMinus U V a i z| ≤ 2 * winCB CPC 1 * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) ∧
      |deriv (pcMinus U V a i) z| ≤ 2 * winCB CPC 1 * (1 + (k : ℝ)) ^ (1 / 4 : ℝ)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlab' := abs_le.1 hlab
  have ha : a ≤ 1 := by linarith only [hlab'.2, hk0]
  have hA : max (-a) 0 = -a := max_eq_left (by linarith only [hlab'.2, hk0])
  have hA14 : (1 : ℝ) / 4 ≤ -a := by linarith only [hlab'.2, hk0]
  have hsA : (2 : ℝ) / 5 ≤ Real.sqrt (-a) := by
    rw [show (2 : ℝ) / 5 = Real.sqrt ((2 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA14])
  have hwin : |z| ≤ winR a := by
    refine hz.trans ?_
    unfold winR rhoWin
    rw [hA] at *
    have h1 : 0 ≤ (1 + -a) ^ (-(1 : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
    linarith only [hsA, h1]
  have hC : 0 ≤ winCB CPC 1 := by
    unfold winCB
    have : 0 ≤ CPC := le_trans hf.cPC_pos.le hf.cPC_le
    positivity
  have hM := Mbal_fold_le hlab (by norm_num : (0 : ℝ) ≤ 2 / 5) le_rfl hz
  have hQ := sqrtk2_Mbal_fold_le hlab (by norm_num : (0 : ℝ) ≤ 2 / 5) le_rfl hz
  obtain ⟨⟨p1, p2⟩, ⟨m1, m2⟩⟩ := envelope_conj3 hf 1 a z ha hwin i
  have e2 : ∀ w : ℝ, w ≤ winCB CPC 1 * Real.sqrt (k2 a z) * Mbal a z → w ≤ 2 * winCB CPC 1 * (1 + (k : ℝ)) ^ (1 / 4 : ℝ) := by
    intro w hw
    refine hw.trans ?_
    calc winCB CPC 1 * Real.sqrt (k2 a z) * Mbal a z = winCB CPC 1 * (Real.sqrt (k2 a z) * Mbal a z) := by ring
      _ ≤ winCB CPC 1 * (2 * (1 + (k : ℝ)) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hQ hC
      _ = _ := by ring
  have e1 : ∀ w : ℝ, w ≤ winCB CPC 1 * Mbal a z → w ≤ 2 * winCB CPC 1 * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    intro w hw
    refine hw.trans ?_
    calc winCB CPC 1 * Mbal a z ≤ winCB CPC 1 * (2 * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hM hC
      _ = _ := by ring
  exact ⟨⟨e1 _ p1, e2 _ p2⟩, ⟨e1 _ m1, e2 _ m2⟩⟩

end PCSeg

section Step

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))

/-- The corrected row map `𝒞 w` of the paper's "Soft seam" at row `n`: `A^{[m]}_n w(Z_n) + (h B^{[m]}_n)(√h w'(Z_n))` (the patch-2 corrector rows).
`phi_2^{(α)} = 𝒞 (pcMinus α)` (`wm_phi2_decomp`). -/
def corrRow (p : Par × ℝ) (X : ℝ) (N : ℕ) (n : ℤ) (w : ℝ → ℝ) : ℝ :=
  (CL.chain p X N).AA 2 (uNode (Fz.step N) n) (Fz.step N) * w (CL.Zof p X N n) +
    (Fz.step N * (CL.chain p X N).BB 2 (uNode (Fz.step N) n) (Fz.step N)) * (Real.sqrt (Fz.step N) * deriv w (CL.Zof p X N n))

/-- **One lattice step of the corrected map at the fold** (the derivative bound `|∂_Z ũ| ≤ C p^{1/4}` of the paper, turned into the adjacent-row difference
`≤ C √h p^{1/4}`): if `w` is differentiable with `|w| ≤ E p^{-1/4}`, `|w'| ≤ E p^{1/4}` on `|z| ≤ √A + 2/5`, `p = 1 + k`, then
`|𝒞w(n_0 + 1) - 𝒞w(n_0)| ≤ D √h p^{1/4}`, `D = E (C_l K_A + K_A d_+ + 2 C_B)` (`AA2_ratio`, `wm_AA_le`, `Zof_succ_le`, `corr_PC`, `corr_step_diff`). -/
theorem softSeam_corr_step (E : ℝ) (hE : 0 ≤ E) :
    ∃ D h0 : ℝ, 0 ≤ D ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ X, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N : ℕ, CL.N0 ≤ N → Fz.step N ≤ h0 → ∀ k : ℕ,
      |CL.aOf p X N + (((k : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4 → ∀ n0 : ℤ, |uNode (Fz.step N) n0 - CL.uc p| ≤ Fz.step N / 2 →
      ∀ w : ℝ → ℝ, Differentiable ℝ w →
        (∀ z : ℝ, |z| ≤ Real.sqrt (max (-CL.aOf p X N) 0) + 2 / 5 →
          |w z| ≤ E * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) ∧ |deriv w z| ≤ E * (1 + (k : ℝ)) ^ (1 / 4 : ℝ)) →
        |corrRow CL p X N (n0 + 1) w - corrRow CL p X N n0 w| ≤ D * (Real.sqrt (Fz.step N) * (1 + (k : ℝ)) ^ (1 / 4 : ℝ)) := by
  obtain ⟨CAl, hCAl, HA⟩ := CL.AA2_ratio
  obtain ⟨Cp, h4, hCp, h4p, HF⟩ := fold_pair CL CL.delta0_small
  have hη := CL.consts_pos.2.1
  have hKA := CL.cs.KA_nonneg
  have hCB := CL.consts_pos4.2
  have hdp : 0 < CL.dp := lt_of_lt_of_le CL.consts_pos.2.2.1 CL.consts_pos.2.2.2.1
  refine ⟨E * (CAl * CL.cs.KA + CL.cs.KA * CL.dp + 2 * CL.CBc), min (min h4 (asmH0 CL)) (min (CL.η / 3) 1), by positivity,
    lt_min (lt_min h4p (asmH0_pos CL)) (lt_min (by positivity) one_pos), ?_⟩
  intro p hp X hX N hN hstep k hlab n0 hn0 w hw hwb
  have hh0 : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have s4 : Fz.step N ≤ h4 := hstep.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sA : Fz.step N ≤ asmH0 CL := hstep.trans ((min_le_left _ _).trans (min_le_right _ _))
  have sη : Fz.step N ≤ CL.η / 3 := hstep.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s1 : Fz.step N ≤ 1 := hstep.trans ((min_le_right _ _).trans (min_le_right _ _))
  have sW : Fz.step N ≤ winH1 CL := sA.trans (min_le_left _ _)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlab' := abs_le.1 hlab
  have ha : CL.aOf p X N ≤ 1 := by linarith only [hlab'.2, hk0]
  obtain ⟨hΩ0, hΩ1, hZ0, hZ1, hCpb⟩ := HF p hp X hX N hN s4 ha n0 hn0
  have hx0 := abs_le.mp hn0
  have hu1 : uNode (Fz.step N) (n0 + 1) = uNode (Fz.step N) n0 + Fz.step N := by unfold uNode; push_cast; ring
  have hxx1 : |uNode (Fz.step N) (n0 + 1) - CL.uc p| ≤ CL.η / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hxx0 : |uNode (Fz.step N) n0 - CL.uc p| ≤ CL.η / 2 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨hZm, hZd⟩ := Zof_succ_le CL hp hX N hxx0 hxx1
  have hcol0 := soft_win_loc CL hp hX sA hΩ0
  have hcol1 := soft_win_loc CL hp hX sA hΩ1
  obtain ⟨h00, hN0, -, hj0, hNR0, hc0, -⟩ := wm_rowfacts CL hp hX hN sW hΩ0 hcol0
  obtain ⟨h01, hN1, -, hj1, hNR1, hc1, -⟩ := wm_rowfacts CL hp hX hN sW hΩ1 hcol1
  have hA0 := wm_AA_le CL hp hX hN hj0.le hNR0
  have hA1 := wm_AA_le CL hp hX hN hj1.le hNR1
  obtain ⟨-, hB0⟩ := CL.corr_PC p hp X hX N hN n0 h00 hN0 hc0
  obtain ⟨-, hB1⟩ := CL.corr_PC p hp X hX N hN (n0 + 1) h01 hN1 hc1
  obtain ⟨hr1, hr2⟩ := HA p hp X hX N hN n0 h00 (by omega) hc0 hc1
  set A0 := (CL.chain p X N).AA 2 (uNode (Fz.step N) n0) (Fz.step N) with hA0def
  set A1 := (CL.chain p X N).AA 2 (uNode (Fz.step N) (n0 + 1)) (Fz.step N) with hA1def
  have hΔA : |A1 - A0| ≤ CAl * Fz.step N * CL.cs.KA := by
    have e0 := (abs_le.1 hA0).2
    have e1 := (abs_le.1 hA1).2
    have hc : 0 ≤ CAl * Fz.step N := by positivity
    have t1 : A1 - A0 ≤ CAl * Fz.step N * CL.cs.KA := by nlinarith only [hr1, e0, hc]
    have t2 : A0 - A1 ≤ CAl * Fz.step N * CL.cs.KA := by nlinarith only [hr2, e1, hc]
    rw [abs_le]; constructor <;> linarith only [t1, t2]
  have hmemZ : ∀ z ∈ Set.uIcc (CL.Zof p X N n0) (CL.Zof p X N (n0 + 1)), |z| ≤ Real.sqrt (max (-CL.aOf p X N) 0) + 2 / 5 := by
    intro z hz
    have hb : |CL.Zof p X N n0| ≤ Real.sqrt (max (-CL.aOf p X N) 0) + 2 / 5 := hZ0.trans (by linarith)
    have hb1 : |CL.Zof p X N (n0 + 1)| ≤ Real.sqrt (max (-CL.aOf p X N) 0) + 2 / 5 := hZ1.trans (by linarith)
    rcases Set.mem_uIcc.1 hz with ⟨l, u⟩ | ⟨l, u⟩
    · rw [abs_le] at hb hb1 ⊢; constructor <;> linarith [hb.1, hb1.1, hb.2, hb1.2]
    · rw [abs_le] at hb hb1 ⊢; constructor <;> linarith [hb.1, hb1.1, hb.2, hb1.2]
  have hstepd := corr_step_diff (A0 := A0) (A1 := A1) (B0 := (CL.chain p X N).BB 2 (uNode (Fz.step N) n0) (Fz.step N))
    (B1 := (CL.chain p X N).BB 2 (uNode (Fz.step N) (n0 + 1)) (Fz.step N)) (h := Fz.step N)
    (Z0 := CL.Zof p X N n0) (Z1 := CL.Zof p X N (n0 + 1))
    (E0 := E * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ))) (E1 := E * (1 + (k : ℝ)) ^ (1 / 4 : ℝ)) hw
    (fun z hz => hwb z (hmemZ z hz))
  unfold corrRow
  refine hstepd.trans ?_
  have hp1 : 1 ≤ 1 + (k : ℝ) := by linarith
  have hq1 : 1 ≤ (1 + (k : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
  have hq2 : (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
  have hq0 : 0 ≤ (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  set Q := (1 + (k : ℝ)) ^ (1 / 4 : ℝ) with hQ
  set R := (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) with hR
  have hsq : 0 ≤ Real.sqrt (Fz.step N) := Real.sqrt_nonneg _
  have hsq1 : Fz.step N ≤ Real.sqrt (Fz.step N) := by
    have := Real.sqrt_le_sqrt s1
    have h2 : Real.sqrt (Fz.step N) * Real.sqrt (Fz.step N) = Fz.step N := Real.mul_self_sqrt hh0.le
    nlinarith only [h2, hsq, this, Real.sqrt_one]
  have hsq2 : Real.sqrt (Fz.step N) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt s1
  have hAbs0 : |A0| ≤ CL.cs.KA := hA0
  have hB0' : |Fz.step N * (CL.chain p X N).BB 2 (uNode (Fz.step N) n0) (Fz.step N)| ≤ Fz.step N * CL.CBc := by
    rw [abs_mul, abs_of_pos hh0]; exact mul_le_mul_of_nonneg_left hB0 hh0.le
  have hB1' : |Fz.step N * (CL.chain p X N).BB 2 (uNode (Fz.step N) (n0 + 1)) (Fz.step N)| ≤ Fz.step N * CL.CBc := by
    rw [abs_mul, abs_of_pos hh0]; exact mul_le_mul_of_nonneg_left hB1 hh0.le
  have hdZ : |CL.Zof p X N (n0 + 1) - CL.Zof p X N n0| ≤ CL.dp * Real.sqrt (Fz.step N) := by
    rw [abs_of_nonneg (by linarith)]; exact hZd
  have hU0 : 0 ≤ E * (Real.sqrt (Fz.step N) * Q) := by positivity
  have t1 : |A1 - A0| * (E * R) ≤ CAl * CL.cs.KA * (E * (Real.sqrt (Fz.step N) * Q)) := by
    calc |A1 - A0| * (E * R) ≤ (CAl * Fz.step N * CL.cs.KA) * (E * R) :=
          mul_le_mul_of_nonneg_right hΔA (by positivity)
      _ = CAl * CL.cs.KA * E * (Fz.step N * R) := by ring
      _ ≤ CAl * CL.cs.KA * E * (Real.sqrt (Fz.step N) * Q) := by
          have : Fz.step N * R ≤ Real.sqrt (Fz.step N) * Q := mul_le_mul hsq1 (hq2.trans hq1) hq0 hsq
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = CAl * CL.cs.KA * (E * (Real.sqrt (Fz.step N) * Q)) := by ring
  have t2 : |A0| * (|CL.Zof p X N (n0 + 1) - CL.Zof p X N n0| * (E * Q)) ≤
      CL.cs.KA * CL.dp * (E * (Real.sqrt (Fz.step N) * Q)) := by
    calc |A0| * (|CL.Zof p X N (n0 + 1) - CL.Zof p X N n0| * (E * Q)) ≤ CL.cs.KA * ((CL.dp * Real.sqrt (Fz.step N)) * (E * Q)) :=
          mul_le_mul hAbs0 (mul_le_mul_of_nonneg_right hdZ (by positivity)) (by positivity) hKA
      _ = CL.cs.KA * CL.dp * (E * (Real.sqrt (Fz.step N) * Q)) := by ring
  have t3 : |Fz.step N * (CL.chain p X N).BB 2 (uNode (Fz.step N) (n0 + 1)) (Fz.step N)| * (Real.sqrt (Fz.step N) * (E * Q)) ≤
      CL.CBc * (E * (Real.sqrt (Fz.step N) * Q)) := by
    calc _ ≤ (Fz.step N * CL.CBc) * (Real.sqrt (Fz.step N) * (E * Q)) := mul_le_mul_of_nonneg_right hB1' (by positivity)
      _ = Fz.step N * (CL.CBc * (E * (Real.sqrt (Fz.step N) * Q))) := by ring
      _ ≤ 1 * (CL.CBc * (E * (Real.sqrt (Fz.step N) * Q))) := mul_le_mul_of_nonneg_right s1 (by positivity)
      _ = _ := by ring
  have t4 : |Fz.step N * (CL.chain p X N).BB 2 (uNode (Fz.step N) n0) (Fz.step N)| * (Real.sqrt (Fz.step N) * (E * Q)) ≤
      CL.CBc * (E * (Real.sqrt (Fz.step N) * Q)) := by
    calc _ ≤ (Fz.step N * CL.CBc) * (Real.sqrt (Fz.step N) * (E * Q)) := mul_le_mul_of_nonneg_right hB0' (by positivity)
      _ = Fz.step N * (CL.CBc * (E * (Real.sqrt (Fz.step N) * Q))) := by ring
      _ ≤ 1 * (CL.CBc * (E * (Real.sqrt (Fz.step N) * Q))) := mul_le_mul_of_nonneg_right s1 (by positivity)
      _ = _ := by ring
  have e : E * (CAl * CL.cs.KA + CL.cs.KA * CL.dp + 2 * CL.CBc) * (Real.sqrt (Fz.step N) * Q) =
      CAl * CL.cs.KA * (E * (Real.sqrt (Fz.step N) * Q)) + CL.cs.KA * CL.dp * (E * (Real.sqrt (Fz.step N) * Q)) +
        CL.CBc * (E * (Real.sqrt (Fz.step N) * Q)) + CL.CBc * (E * (Real.sqrt (Fz.step N) * Q)) := by ring
  rw [e]
  linarith only [t1, t2, t3, t4]

end Step

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.rpow_quarter_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.rpow_quarter_sq

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.rpow_neg_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.rpow_neg_half

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.T_le_of_norm_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.T_le_of_norm_lb

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeam_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeam_label

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softEnv_window_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softEnv_window_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.d_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.d_row_bound

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeam_d1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeam_d1

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.pcPlus_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.pcPlus_diff

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.pcMinus_zero_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.pcMinus_zero_diff

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.pc_seg_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.pc_seg_env

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeam_corr_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeam_corr_step

end FormalResearch.JacobiEigenvectors.TheoremB

end
