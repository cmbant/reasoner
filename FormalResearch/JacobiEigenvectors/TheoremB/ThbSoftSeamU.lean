module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftSeamCore

/-!
# Paper J, Theorem B, proof of `thm:B`, "Soft seam": the eigenvector bounds (part of `ThbSoftSeam.lean`)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, proof of `thm:B`, paragraph **Soft seam** (`eq:thb-seam-weights`, lines 3 and 4: "the last two lines follow by
the same bounds on a single normalised recessive profile on the two rows, plus the pointwise comparison with the exact eigenvector").  Claim class: **proved**.

## Statements formalised

* `u_rows_alg`, `hm_B1_le`, `rpow_quarter_mul_sqrt`: the real arithmetic (two glue norms within `ε ≤ 1/2` of `N̂`; `h^m h^{1/4} p^{-1/4} ≤ h^{3/4} p^{1/4}`).
* `psiHatL_corr`: on the collar window `ψ̂^L_n = (λ_L/κ_bal) 𝒞(pcMinus 0)(n)` (`psiHatL_of_gt`, `wm_phi2_decomp`).
* `softSeam_U` (**`hu1`, `hu2`**): for the fold rows `n_0, n_0+1` and a column `k` with `|X_k - X_s^+| ≤ δ₀`:
  `|U_{n_0,k}| + |U_{n_0+1,k}| ≤ C h^{1/4} p_k^{-1/4}` and `|U_{n_0+1,k} - U_{n_0,k}| ≤ C h^{3/4} p_k^{1/4}`; via `prop:tha-splice` (b) with the splices `n_0` and `n_0+1`.

## Differences from the paper

* No mirror premise is needed here (only the left chart enters: both rows are *left* rows of a splice).
* The paper's `|ψ̂^L_{n_0+1}| |1/Ĝ_{n_0+1} - 1/Ĝ_{n_0}|` term (splice-dependent glue norms) is made explicit and is `O(h^m)` relative.
* The paper states the bounds for all `j` in an enlarged soft interval; here `near j := |X_j - X_s^+| ≤ δ₀` with `δ₀` the chart threshold (`SoftEdgeChart.δ0`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA
open scoped Classical Matrix.Norms.L2Operator
open Matrix FormalResearch.MatrixAnalysis

variable {Par : Type*} [TopologicalSpace Par]

section Alg

/-- **Algebra of the splice-dependent normaliser.**  If the two glue norms are within `ε ≤ 1/2` (relatively) of the common normaliser, i.e.
`g_i = G_i / N̂`, `|g_i - 1| ≤ ε`, and `u_i = b_i / g_i + O(e_i)`, then the two rows satisfy the sum bound and the difference bound below. -/
lemma u_rows_alg {g0 g1 ε b0 b1 u0 u1 e0 e1 : ℝ} (hε : ε ≤ 1 / 2)
    (h0 : |g0 - 1| ≤ ε) (h1 : |g1 - 1| ≤ ε)
    (hu0 : |u0 - b0 / g0| ≤ e0) (hu1 : |u1 - b1 / g1| ≤ e1) :
    |u0| + |u1| ≤ 2 * (|b0| + |b1|) + e0 + e1 ∧ |u1 - u0| ≤ 2 * |b1 - b0| + 8 * ε * |b1| + e0 + e1 := by
  have hg0 : 1 / 2 ≤ g0 := by have := (abs_le.1 h0).1; linarith
  have hg1 : 1 / 2 ≤ g1 := by have := (abs_le.1 h1).1; linarith
  have hp0 : 0 < g0 := by linarith
  have hp1 : 0 < g1 := by linarith
  have hb : ∀ (b g : ℝ), 1 / 2 ≤ g → |b / g| ≤ 2 * |b| := by
    intro b g hg
    have hgp : 0 < g := by linarith
    rw [abs_div, abs_of_pos hgp, div_le_iff₀ hgp]
    nlinarith [abs_nonneg b]
  have b0' := hb b0 g0 hg0
  have b1' := hb b1 g1 hg1
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h0
  constructor
  · have e0' : |u0| ≤ |b0 / g0| + e0 := by
      have := abs_sub_abs_le_abs_sub u0 (b0 / g0)
      linarith
    have e1' : |u1| ≤ |b1 / g1| + e1 := by
      have := abs_sub_abs_le_abs_sub u1 (b1 / g1)
      linarith
    linarith
  · have key : b1 / g1 - b0 / g0 = (b1 - b0) / g0 + b1 * ((g0 - g1) / (g0 * g1)) := by
      field_simp
      ring
    have t1 : |(b1 - b0) / g0| ≤ 2 * |b1 - b0| := hb _ _ hg0
    have hgg : 1 / 4 ≤ g0 * g1 := by nlinarith
    have hgd : |g0 - g1| ≤ 2 * ε := by
      have := abs_sub_le g0 1 g1
      rw [abs_sub_comm 1 g1] at this
      linarith
    have t2 : |(g0 - g1) / (g0 * g1)| ≤ 8 * ε := by
      rw [abs_div, abs_of_pos (mul_pos hp0 hp1), div_le_iff₀ (mul_pos hp0 hp1)]
      nlinarith
    have t3 : |b1 * ((g0 - g1) / (g0 * g1))| ≤ 8 * ε * |b1| := by
      rw [abs_mul]
      nlinarith [abs_nonneg b1, abs_nonneg ((g0 - g1) / (g0 * g1))]
    have hd : |b1 / g1 - b0 / g0| ≤ 2 * |b1 - b0| + 8 * ε * |b1| := by
      rw [key]; exact (abs_add_le _ _).trans (add_le_add t1 t3)
    have e : u1 - u0 = (u1 - b1 / g1) - (u0 - b0 / g0) + (b1 / g1 - b0 / g0) := by ring
    rw [e]
    calc |(u1 - b1 / g1) - (u0 - b0 / g0) + (b1 / g1 - b0 / g0)|
        ≤ |(u1 - b1 / g1) - (u0 - b0 / g0)| + |b1 / g1 - b0 / g0| := abs_add_le _ _
      _ ≤ (|u1 - b1 / g1| + |u0 - b0 / g0|) + |b1 / g1 - b0 / g0| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith

/-- `h^m · h^{1/4} p^{-1/4} ≤ h^{3/4} p^{1/4}` for `0 < h ≤ 1`, `p ≥ 1`, `m ≥ 1`. -/
lemma hm_B1_le {h p : ℝ} {m : ℕ} (hh : 0 < h) (hh1 : h ≤ 1) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    h ^ m * (h ^ (1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ))) ≤ h ^ (3 / 4 : ℝ) * p ^ (1 / 4 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have h1 : h ^ m ≤ h := pow_le_of_le_one hh.le hh1 (by omega)
  have h2 : p ^ (-(1 / 4 : ℝ)) ≤ p ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have h3 : h * h ^ (1 / 4 : ℝ) ≤ h ^ (3 / 4 : ℝ) := by
    have : h * h ^ (1 / 4 : ℝ) = h ^ (5 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hh, Real.rpow_one]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  have h4 : 0 ≤ h ^ (1 / 4 : ℝ) := Real.rpow_nonneg hh.le _
  have h5 : 0 ≤ p ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hp0.le _
  calc h ^ m * (h ^ (1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ))) ≤ h * (h ^ (1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg h4 h5)
    _ = (h * h ^ (1 / 4 : ℝ)) * p ^ (-(1 / 4 : ℝ)) := by ring
    _ ≤ h ^ (3 / 4 : ℝ) * p ^ (1 / 4 : ℝ) :=
        mul_le_mul h3 h2 h5 (Real.rpow_nonneg hh.le _)

lemma rpow_quarter_mul_sqrt {h : ℝ} (hh : 0 < h) : h ^ (1 / 4 : ℝ) * Real.sqrt h = h ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]; norm_num

end Alg

section UBounds

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- **`ψ̂^L` is the corrected balanced pair on the collar window**: for `n ∈ Ω`, `ψ̂^L_n = (λ_L / κ_bal) · 𝒞(ũ-reflected)(n)` with the corrected row map
`corrRow` applied to `pcMinus 0` (`psiHatL_of_gt`, `wm_phi2_decomp`). -/
lemma psiHatL_corr {p : Par × ℝ} (hp : p ∈ P) {X : ℝ} (hX : |X - Fz.bandHi p| ≤ CL.δ0) {N : ℕ} (hN : CL.N0 ≤ N)
    (hs : Fz.step N ≤ asmH0 CL) {n : ℤ} (hn : n ∈ softWindow CL p X N) :
    CL.psiHatL p X N n =
      (CL.lamL p X N / kappaBal (CL.aOf p X N)) * corrRow CL p X N n (pcMinus U V (CL.aOf p X N) 0) := by
  have hs1 : Fz.step N ≤ winH1 CL := hs.trans (min_le_left _ _)
  have hcol := soft_win_loc CL hp hX hs hn
  obtain ⟨-, -, -, hj1, hNR, -, -⟩ := wm_rowfacts CL hp hX hN hs1 hn hcol
  obtain ⟨hcl, -⟩ := abs_lt.mp hcol
  have hgt : CL.uc p - CL.η / 2 < uNode (Fz.step N) n := by
    have := CL.consts_pos.2.1; linarith
  rw [psiHatL_of_gt CL p X N hgt, wm_phi2_decomp CL hp hX hN (n := n) hj1.le (by omega) 0]
  unfold corrRow
  ring

/-- **Soft seam, `U` bounds** (`eq:thb-seam-weights`, lines 2 and 3 of the proof of `thm:B`, "Soft seam"): for the fold rows `n_0, n_0 + 1`
and a column `k` of the eigen-system with `|X_k - X_s^+| ≤ δ₀`, `p_k = 1 + k`:
`|U_{n_0,k}| + |U_{n_0+1,k}| ≤ C h^{1/4} p_k^{-1/4}` and `|U_{n_0+1,k} - U_{n_0,k}| ≤ C h^{3/4} p_k^{1/4}`.

Proof: `prop:tha-splice` (b) with the splices `n_s = n_0` and `n_s = n_0 + 1` (so that both rows are *left* rows, `U_{n} = ψ̂^L_n / Ĝ_{n} + O(h^m V_n / N̂)`), the glue norms `Ĝ_n = N̂ (1 + O(h^m))`,
`N̂ ≥ c T h^{-1/4}` (`soft_norm_lb`), `|ψ̂^L| ≤ K T M_bal` (`soft_win_psihat`), the window envelope `V_n ≤ C T M_bal` (`softEnv_window_le`), `M_bal ≤ 2 p^{-1/4}` on the fold (`Mbal_fold_le`),
and, for the difference, one lattice step of the corrected map `ψ̂^L = (λ_L/κ_bal) 𝒞 ũ` (`softSeam_corr_step`, envelopes `pc_seg_env`); the term `ψ̂^L_{n_0+1} (1/Ĝ_{n_0+1} - 1/Ĝ_{n_0})` is `O(h^m)` relative.
More general than the paper: no `r = nearestRow` (any `n_0` with `|u_{n_0} - u_c| ≤ h/2`), and uniform in `N, p, k` as stated; the paper's `h^{3/4}p^{1/4}` bound for the difference is obtained here from `|∂_Z ũ| ≤ C p^{1/4}` and
the `h`-order corrector terms only (no second differentiation of the reflection identity). -/
theorem softSeam_U {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    {r : ℕ} (hr : StdAssump Fz P (q / 2) r) :
    ∃ Cu1 Cu2 h0 : ℝ, 0 ≤ Cu1 ∧ 0 ≤ Cu2 ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), |Xs k - Fz.bandHi p| ≤ CL.δ0 → ∀ n0 : ℤ, |uNode (Fz.step N) n0 - CL.uc p| ≤ Fz.step N / 2 →
          n0 ∈ rowsOf N → n0 + 1 ∈ rowsOf N →
          |eigVec Um k n0| + |eigVec Um k (n0 + 1)| ≤
              Cu1 * (Fz.step N ^ (1 / 4 : ℝ) * (((1 + (k : ℕ) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) ∧
          |eigVec Um k (n0 + 1) - eigVec Um k n0| ≤
              Cu2 * (Fz.step N ^ (3 / 4 : ℝ) * (((1 + (k : ℕ) : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) := by
  obtain ⟨Cc, h1, hCc, h1p, HL⟩ := softSeam_label CL CR hf hm hM hr
  obtain ⟨Cs, h2, h2p, HS⟩ := propThaSpliceSoft_proved (cPC := cPC) (CPC := CPC) CL CR hf hm hM r hr
  obtain ⟨cn, h3, hcn, h3p, HN⟩ := soft_norm_lb CL CR hf r hr
  obtain ⟨Cp, h4, hCp, h4p, HF⟩ := fold_pair CL CL.delta0_small
  obtain ⟨CE, h5, hCE, h5p, HE⟩ := softEnv_window_le CL CR hf hm hM
  obtain ⟨K, hK0, HK⟩ := soft_win_psihat (C := CL) hf 1
  have hC0 : 0 ≤ 2 * winCB CPC 1 := by
    unfold winCB
    have : 0 ≤ CPC := le_trans hf.cPC_pos.le hf.cPC_le
    positivity
  obtain ⟨D, h6, hD, h6p, HD⟩ := softSeam_corr_step CL (2 * winCB CPC 1) hC0
  have hsc : 0 < Real.sqrt cn := Real.sqrt_pos.2 hcn
  refine ⟨(8 * K + 4 * |Cs| * CE) / Real.sqrt cn,
    (2 * D + 16 * |Cs| * K + 4 * |Cs| * CE) / Real.sqrt cn,
    min (min (min (min h1 h2) (min h3 h4)) (min h5 h6))
      (min (asmH0 CL) (min 1 (min (1 / (4 * (Cc + 1))) (1 / (2 * (|Cs| + 1)))))),
    by positivity, by positivity,
    lt_min (lt_min (lt_min (lt_min h1p h2p) (lt_min h3p h4p)) (lt_min h5p h6p))
      (lt_min (asmH0_pos CL) (lt_min one_pos (lt_min (by positivity) (by positivity)))), ?_⟩
  intro p hp N hN hstep Xs Um hE k hX n0 hn0 hr0 hr1
  have hN1 : CL.N0 ≤ N := (le_max_left _ _).trans hN
  have hA := hstep.trans (min_le_left _ _)
  have hB := hstep.trans (min_le_right _ _)
  have s1 : Fz.step N ≤ h1 := hA.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s2 : Fz.step N ≤ h2 := hA.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s3 : Fz.step N ≤ h3 := hA.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s4 : Fz.step N ≤ h4 := hA.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have s5 : Fz.step N ≤ h5 := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s6 : Fz.step N ≤ h6 := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have sA : Fz.step N ≤ asmH0 CL := hB.trans (min_le_left _ _)
  have s7 : Fz.step N ≤ 1 := hB.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s8 : Fz.step N ≤ 1 / (4 * (Cc + 1)) := hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s9 : Fz.step N ≤ 1 / (2 * (|Cs| + 1)) := hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hh0 : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  set h := Fz.step N with hhdef
  have hlab := HL p hp N hN s1 Xs Um hE k hX
  have hεh : h ^ m ≤ h := pow_le_of_le_one hh0.le s7 (by omega)
  have hlab' : |CL.aOf p (Xs k) N + (((k : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4 := by
    refine hlab.trans ?_
    have : Cc * h ^ m ≤ Cc * h := mul_le_mul_of_nonneg_left hεh hCc
    have h2' : Cc * h ≤ Cc * (1 / (4 * (Cc + 1))) := mul_le_mul_of_nonneg_left s8 hCc
    have h3' : Cc * (1 / (4 * (Cc + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith only [this, h2', h3']
  have ha : CL.aOf p (Xs k) N ≤ 1 := by
    have := (abs_le.1 hlab').2
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [this, hk0]
  obtain ⟨hΩ0, hΩ1, hZ0, hZ1, hCpb⟩ := HF p hp (Xs k) hX N hN1 s4 ha n0 hn0
  obtain ⟨-, HSn⟩ := HS p hp (Xs k) hX N hN s2 ha
  have hnorm := HN p hp N hN1 s3 (Xs k) hX ha
  set a := CL.aOf p (Xs k) N with hadef
  set T := |CL.lamL p (Xs k) N| / kappaBal a with hT
  set Nh := softNorm CL CR p (Xs k) N with hNh
  have hκ := kappaBal_pos a
  have hT0 : 0 ≤ T := div_nonneg (abs_nonneg _) hκ.le
  have hNn0 : 0 ≤ Nh := Real.sqrt_nonneg _
  have hTle := T_le_of_norm_lb hh0 hcn hNn0 hnorm
  have hy : 0 < h ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hh0 _
  have hc0 : 0 ≤ Cp * Real.sqrt h := by have := hCp.le; positivity
  have ekk : (((1 + (k : ℕ) : ℕ) : ℝ)) = 1 + ((k : ℕ) : ℝ) := by push_cast; ring
  have hp1 : (1 : ℝ) ≤ 1 + ((k : ℕ) : ℝ) := by have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  have hpp : 0 < 1 + ((k : ℕ) : ℝ) := by linarith
  have hε0 : 0 ≤ |Cs| * h ^ m := by positivity
  have hεle : |Cs| * h ^ m ≤ 1 / 2 := by
    have e1 : |Cs| * h ^ m ≤ |Cs| * h := mul_le_mul_of_nonneg_left hεh (abs_nonneg _)
    have e2 : |Cs| * h ≤ |Cs| * (1 / (2 * (|Cs| + 1))) := mul_le_mul_of_nonneg_left s9 (abs_nonneg _)
    have e3 : |Cs| * (1 / (2 * (|Cs| + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg Cs]
    linarith only [e1, e2, e3]
  -- the comparison at the two splices
  obtain ⟨⟨hnc0, -⟩, hcm0⟩ := HSn n0 hΩ0 Xs Um hE k rfl
  obtain ⟨⟨hnc1, -⟩, hcm1⟩ := HSn (n0 + 1) hΩ1 Xs Um hE k rfl
  have hCsle : Cs * h ^ m ≤ |Cs| * h ^ m := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hh0.le _)
  set G0 := glueNormAt (CL.psiHatL p (Xs k) N) (softSeqR CR p (Xs k) N) (softWindow CL p (Xs k) N) (rowsOf N) n0 with hG0
  set G1 := glueNormAt (CL.psiHatL p (Xs k) N) (softSeqR CR p (Xs k) N) (softWindow CL p (Xs k) N) (rowsOf N) (n0 + 1) with hG1
  have hNne : Nh ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hnc0
    norm_num at hnc0
    linarith only [hnc0, hCsle, hεle]
  have hNpos : 0 < Nh := lt_of_le_of_ne hNn0 (Ne.symm hNne)
  have hTN : T / Nh ≤ h ^ (1 / 4 : ℝ) / Real.sqrt cn := by
    rw [div_le_iff₀ hNpos]
    calc T ≤ Nh * h ^ (1 / 4 : ℝ) / Real.sqrt cn := hTle
      _ = h ^ (1 / 4 : ℝ) / Real.sqrt cn * Nh := by ring
  have hq0 : 0 ≤ (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hpp.le _
  have hB0 : 0 ≤ h ^ (1 / 4 : ℝ) * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) := by positivity
  -- row bounds
  have hrowb : ∀ n : ℤ, n ∈ softWindow CL p (Xs k) N →
      |CL.Zof p (Xs k) N n| ≤ Real.sqrt (max (-a) 0) + Cp * Real.sqrt h →
      |CL.psiHatL p (Xs k) N n / Nh| ≤ (2 * K / Real.sqrt cn) * (h ^ (1 / 4 : ℝ) * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) ∧
      softEnvNum CL CR p (Xs k) N n / Nh ≤ (2 * CE / Real.sqrt cn) * (h ^ (1 / 4 : ℝ) * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) := by
    intro n hn hZ
    have hM1 := Mbal_fold_le hlab' hc0 hCpb hZ
    have hM0 : 0 ≤ Mbal a (CL.Zof p (Xs k) N n) := Mbal_nonneg' _ _
    have hψ := HK p hp N hN1 sA (Xs k) hX ha n hn
    have hV := HE p hp N hN (hstep.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) Xs Um hE k hX ha n hn
    constructor
    · rw [abs_div, abs_of_pos hNpos]
      calc |CL.psiHatL p (Xs k) N n| / Nh ≤ (K * T * Mbal a (CL.Zof p (Xs k) N n)) / Nh :=
            div_le_div_of_nonneg_right hψ hNpos.le
        _ = K * (T / Nh) * Mbal a (CL.Zof p (Xs k) N n) := by ring
        _ ≤ K * (h ^ (1 / 4 : ℝ) / Real.sqrt cn) * (2 * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) := by
            gcongr
        _ = _ := by field_simp
    · calc softEnvNum CL CR p (Xs k) N n / Nh ≤ (CE * T * Mbal a (CL.Zof p (Xs k) N n)) / Nh :=
            div_le_div_of_nonneg_right hV hNpos.le
        _ = CE * (T / Nh) * Mbal a (CL.Zof p (Xs k) N n) := by ring
        _ ≤ CE * (h ^ (1 / 4 : ℝ) / Real.sqrt cn) * (2 * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ))) := by
            gcongr
        _ = _ := by field_simp
  obtain ⟨hb0, he0⟩ := hrowb n0 hΩ0 hZ0
  obtain ⟨hb1, he1⟩ := hrowb (n0 + 1) hΩ1 hZ1
  -- the two rows as perturbations of `b / g`
  have hrow : ∀ (n : ℤ) (G : ℝ), G = glueNormAt (CL.psiHatL p (Xs k) N) (softSeqR CR p (Xs k) N) (softWindow CL p (Xs k) N) (rowsOf N) n →
      n ∈ rowsOf N →
      |eigVec Um k n - splicedVec (CL.psiHatL p (Xs k) N) (softSeqR CR p (Xs k) N) (softWindow CL p (Xs k) N) (rowsOf N) n n| ≤
        Cs * h ^ m * softEnv CL CR p (Xs k) N n →
      |eigVec Um k n - (CL.psiHatL p (Xs k) N n / Nh) / (G / Nh)| ≤ |Cs| * h ^ m * (softEnvNum CL CR p (Xs k) N n / Nh) := by
    intro n G hG hn hc
    have e1 : splicedVec (CL.psiHatL p (Xs k) N) (softSeqR CR p (Xs k) N) (softWindow CL p (Xs k) N) (rowsOf N) n n =
        CL.psiHatL p (Xs k) N n / G := by
      unfold splicedVec; rw [ite_eq_left le_rfl, hG]
    have e2 : (CL.psiHatL p (Xs k) N n / Nh) / (G / Nh) = CL.psiHatL p (Xs k) N n / G := by
      rw [div_div_div_cancel_right₀ hNne]
    rw [e2, ← e1]
    refine hc.trans ?_
    rw [softEnv_eq]
    have hV0 : 0 ≤ softEnvNum CL CR p (Xs k) N n / Nh := div_nonneg (softEnvNum_nonneg hf CL CR p (Xs k) N n) hNpos.le
    exact mul_le_mul_of_nonneg_right hCsle hV0
  have hr0' := hrow n0 G0 rfl hr0 (hcm0 n0 hr0)
  have hr1' := hrow (n0 + 1) G1 rfl hr1 (hcm1 (n0 + 1) hr1)
  have hg0 : |G0 / Nh - 1| ≤ |Cs| * h ^ m := hnc0.trans hCsle
  have hg1 : |G1 / Nh - 1| ≤ |Cs| * h ^ m := hnc1.trans hCsle
  obtain ⟨alg1, alg2⟩ := u_rows_alg hεle hg0 hg1 hr0' hr1'
  have hB1 := hm_B1_le (m := m) hh0 s7 hp1 hm
  have hm1 : h ^ m ≤ 1 := pow_le_one₀ hh0.le s7
  have hsq : Real.sqrt cn ≠ 0 := hsc.ne'
  rw [ekk]
  set Bk := h ^ (1 / 4 : ℝ) * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) with hBk
  set Z2 := h ^ (3 / 4 : ℝ) * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ) with hZ2
  have hCs0 : 0 ≤ |Cs| := abs_nonneg _
  have hc1 : 0 ≤ 2 * K / Real.sqrt cn := by positivity
  have hc2 : 0 ≤ 2 * CE / Real.sqrt cn := by positivity
  -- error terms
  have eE : ∀ env : ℝ, env ≤ (2 * CE / Real.sqrt cn) * Bk →
      |Cs| * h ^ m * env ≤ |Cs| * h ^ m * ((2 * CE / Real.sqrt cn) * Bk) :=
    fun env he => mul_le_mul_of_nonneg_left he (mul_nonneg hCs0 (pow_nonneg hh0.le _))
  have eE1 : ∀ env : ℝ, env ≤ (2 * CE / Real.sqrt cn) * Bk →
      |Cs| * h ^ m * env ≤ |Cs| * ((2 * CE / Real.sqrt cn) * Bk) := by
    intro env he
    refine (eE env he).trans ?_
    have : |Cs| * h ^ m ≤ |Cs| * 1 := mul_le_mul_of_nonneg_left hm1 hCs0
    have h2 := mul_le_mul_of_nonneg_right this (mul_nonneg hc2 hB0)
    linarith only [h2]
  have eE2 : ∀ env : ℝ, env ≤ (2 * CE / Real.sqrt cn) * Bk →
      |Cs| * h ^ m * env ≤ |Cs| * ((2 * CE / Real.sqrt cn) * Z2) := by
    intro env he
    refine (eE env he).trans ?_
    calc |Cs| * h ^ m * ((2 * CE / Real.sqrt cn) * Bk) = |Cs| * (2 * CE / Real.sqrt cn) * (h ^ m * Bk) := by ring
      _ ≤ |Cs| * (2 * CE / Real.sqrt cn) * Z2 := mul_le_mul_of_nonneg_left hB1 (mul_nonneg hCs0 hc2)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have e0' := eE1 _ he0
    have e1' := eE1 _ he1
    have h0 := hb0
    have h1 := hb1
    have eq1 : (8 * K + 4 * |Cs| * CE) / Real.sqrt cn * Bk =
        4 * ((2 * K / Real.sqrt cn) * Bk) + 2 * (|Cs| * ((2 * CE / Real.sqrt cn) * Bk)) := by
      field_simp; ring
    rw [eq1]
    linarith only [alg1, e0', e1', h0, h1]
  · have e0' := eE2 _ he0
    have e1' := eE2 _ he1
    -- the difference of the comparison sequence
    have hw := pcMinus_zero_diff hf a
    have hwb : ∀ z : ℝ, |z| ≤ Real.sqrt (max (-a) 0) + 2 / 5 →
        |pcMinus U V a 0 z| ≤ 2 * winCB CPC 1 * (1 + ((k : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) ∧
          |deriv (pcMinus U V a 0) z| ≤ 2 * winCB CPC 1 * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
      fun z hz => (pc_seg_env hf hlab' hz 0).2
    have hstepc := HD p hp (Xs k) hX N hN1 s6 (k : ℕ) hlab' n0 hn0 (pcMinus U V a 0) hw hwb
    have hψ0 := psiHatL_corr CL hp hX hN1 sA hΩ0
    have hψ1 := psiHatL_corr CL hp hX hN1 sA hΩ1
    have hdiff : |CL.psiHatL p (Xs k) N (n0 + 1) / Nh - CL.psiHatL p (Xs k) N n0 / Nh| ≤
        (2 * 0 + D / Real.sqrt cn) * Z2 := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, hψ0, hψ1, ← mul_sub, abs_mul,
        abs_div, abs_of_pos hκ]
      have e : |CL.lamL p (Xs k) N| / kappaBal a * |corrRow CL p (Xs k) N (n0 + 1) (pcMinus U V a 0) -
          corrRow CL p (Xs k) N n0 (pcMinus U V a 0)| / Nh =
          (T / Nh) * |corrRow CL p (Xs k) N (n0 + 1) (pcMinus U V a 0) - corrRow CL p (Xs k) N n0 (pcMinus U V a 0)| := by
        rw [hT]; ring
      rw [e]
      calc (T / Nh) * |corrRow CL p (Xs k) N (n0 + 1) (pcMinus U V a 0) - corrRow CL p (Xs k) N n0 (pcMinus U V a 0)|
          ≤ (h ^ (1 / 4 : ℝ) / Real.sqrt cn) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) :=
            mul_le_mul hTN hstepc (abs_nonneg _) (by positivity)
        _ = (2 * 0 + D / Real.sqrt cn) * Z2 := by
            rw [hZ2, ← rpow_quarter_mul_sqrt hh0]; field_simp; ring
    have eq2 : (2 * D + 16 * |Cs| * K + 4 * |Cs| * CE) / Real.sqrt cn * Z2 =
        2 * ((2 * 0 + D / Real.sqrt cn) * Z2) + 8 * (|Cs| * ((2 * K / Real.sqrt cn) * Z2)) +
          2 * (|Cs| * ((2 * CE / Real.sqrt cn) * Z2)) := by
      field_simp; ring
    have hbd : 8 * (|Cs| * h ^ m) * |CL.psiHatL p (Xs k) N (n0 + 1) / Nh| ≤ 8 * (|Cs| * ((2 * K / Real.sqrt cn) * Z2)) := by
      calc 8 * (|Cs| * h ^ m) * |CL.psiHatL p (Xs k) N (n0 + 1) / Nh|
          ≤ 8 * (|Cs| * h ^ m) * ((2 * K / Real.sqrt cn) * Bk) :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ = 8 * (|Cs| * (2 * K / Real.sqrt cn)) * (h ^ m * Bk) := by ring
        _ ≤ 8 * (|Cs| * (2 * K / Real.sqrt cn)) * Z2 := mul_le_mul_of_nonneg_left hB1 (by positivity)
        _ = _ := by ring
    rw [eq2]
    linarith only [alg2, e0', e1', hdiff, hbd]

end UBounds

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.u_rows_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.u_rows_alg

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.hm_B1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.hm_B1_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.rpow_quarter_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.rpow_quarter_mul_sqrt

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.psiHatL_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.psiHatL_corr

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeam_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeam_U

end FormalResearch.JacobiEigenvectors.TheoremB
