module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftSeamU

/-!
# Paper J, Theorem B, proof of `thm:B`, "Soft seam": the difference bound for `d` (part of `ThbSoftSeam.lean`)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, proof of `thm:B`, paragraph **Soft seam** (the displayed reflection identity
`F_L - F_R = s_L κ_bal^{-1}[(-sin πa_k - s_R/s_L) 𝒞ũ + √(2/π) cos(πa_k) 𝒞ṽ]` and `eq:thb-seam-weights`, line 2).
Claim class: **proved under an explicit named premise**, `SoftMirrorCorr` (see below).

## Statements formalised

* `pc_reflect_fun`, `pc_reflect_deriv`, `abs_cos_le_of_label`: the exact reflection identity (`eq:tha-conn`) for the first component of the `-` pair as a combination of the `+` pair,
  its derivative form, and `|cos πa| ≤ π |a + k + 1/2|`.
* `SoftMirrorCorr` (**premise**): the patch-2 corrector rows of the mirror chart are the mirror images of those of the left chart on the collar window,
  `A^R_{N-n} = A_n`, `B^R_{N-n} = -B_n`.  The paper uses this silently (it writes `F_L = s_L 𝒞 U(a,-Z)` and `F_R = s_R 𝒞 U(a,Z)` with the same `𝒞`); `SoftMirror` does not
  contain it.  It is a field the mirror constructor of the cores has to supply (`PLAN.md`, Phase I(d)); it is not a restatement of any seam bound.
* `softSeqR_corr`, `psiHatL_comb`, `corr_plus_le`: `ψ̂^R_{N-n} = (λ_R/κ_bal) 𝒞ũ(n)`, `ψ̂^L_n = (λ_L/κ_bal)(-sin πa 𝒞ũ + √(2/π) cos πa 𝒞ṽ)(n)`, and `|𝒞ũ|, |𝒞ṽ| ≤ C M_bal` on `Ω`.
* `coef_alg`: the ℓ²-orthogonality argument in real arithmetic: since `κ̂` is the least-squares ratio on `Ω`, the mismatch is orthogonal to `ψ̂^R ∝ 𝒞ũ`, so
  `|λ_L α - κ̂ λ_R| ≤ √C_r |λ_L β|` from `‖𝒞ṽ‖² ≤ C_r ‖𝒞ũ‖²`.
* `softSeam_d2` (**`hd2`**): `|d_{n_0+1,k} - d_{n_0,k}| ≤ C h^m h^{3/4} p_k^{1/4}`.

## Differences from the paper

* The coefficient bound `|λ_L α - κ̂ λ_R| ≤ C h^m |λ_L|` is proved by orthogonality (`κ̂ = ∑ψ̂^Lψ̂^R / ∑(ψ̂^R)²`) and the window masses (`soft_win_mass`, `soft_win_massw`), instead of
  the ℓ² mismatch estimate `‖F_L - F_R‖ ≤ C h^m` and a lower bound for `‖𝒞ũ‖`; it needs `λ_R ≠ 0` (`soft_lamL_lower`).
* The second derivative of the reflection identity is not used.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA
open scoped Classical Matrix.Norms.L2Operator
open Matrix FormalResearch.MatrixAnalysis

variable {Par : Type*} [TopologicalSpace Par]

section Reflect

variable {U V : ℝ → ℝ → ℝ}

/-- **The exact reflection identity** (`eq:tha-conn`, `a ≤ 0`): `ũ(a, -Z) = -sin(πa) ũ(a, Z) + √(2/π) cos(πa) ṽ(a, Z)`, i.e. the first component of the `-` pair is a combination of the
`+` pair. -/
lemma pc_reflect_fun {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) {a : ℝ} (ha : a ≤ 0) :
    pcMinus U V a 0 = fun z => (-Real.sin (Real.pi * a)) * pcPlus U V a 0 z +
      (Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a)) * pcPlus U V a 1 z := by
  have hG : 0 < Real.Gamma (1 / 2 - a) := Real.Gamma_pos_of_pos (by linarith)
  have hkdef : kappaBal a = Real.Gamma (1 / 2 - a) ^ (-(1 : ℝ) / 2) := by
    unfold kappaBal
    simp [ha]
  have hkkG : kappaBal a * kappaBal a * Real.Gamma (1 / 2 - a) = 1 := by
    rw [hkdef, ← Real.rpow_add hG]
    have : -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hG.ne'
  have hk := kappaBal_pos a
  have hsq1 : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  have hkG : kappaBal a * Real.Gamma (1 / 2 - a) = (kappaBal a)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination hkkG)
  funext z
  simp only [pcMinus, pcPlus, ha, ite_true, ut, vt]
  rw [hf.reflect a ha z]
  linear_combination (Real.cos (Real.pi * a) * V a z) * hkG
    - (Real.cos (Real.pi * a) * (kappaBal a)⁻¹ * V a z) * hsq1

/-- The derivative form of the reflection identity. -/
lemma pc_reflect_deriv {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) {a : ℝ} (ha : a ≤ 0) (z : ℝ) :
    deriv (pcMinus U V a 0) z = (-Real.sin (Real.pi * a)) * deriv (pcPlus U V a 0) z +
      (Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a)) * deriv (pcPlus U V a 1) z := by
  rw [pc_reflect_fun hf ha]
  exact (((pcPlus_diff hf a 0 z).hasDerivAt.const_mul _).add ((pcPlus_diff hf a 1 z).hasDerivAt.const_mul _)).deriv

/-- `|cos(π a)| ≤ π |a + k + 1/2|`. -/
lemma abs_cos_le_of_label (a : ℝ) (k : ℕ) : |Real.cos (Real.pi * a)| ≤ Real.pi * |a + ((k : ℝ) + 1 / 2)| := by
  have e : Real.pi * a = (Real.pi * (a + ((k : ℝ) + 1 / 2)) - Real.pi / 2) - (k : ℝ) * Real.pi := by ring
  rw [e, Real.cos_sub_nat_mul_pi, Real.cos_sub_pi_div_two, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_mul, abs_of_pos Real.pi_pos]

end Reflect

section Mirror

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- **Premise `SoftMirrorCorr`: the correctors of the mirror chart are the mirror images of those of the left chart** (proof of `thm:B`, "Soft seam"; the paper
writes `F_L = s_L 𝒞 U(a_k, -Z)` and `F_R = s_R 𝒞 U(a_k, Z)` with *the same* corrected row map `𝒞`, and so uses this silently).  On the collar rows `n ∈ Ω`
the patch-2 corrector rows of the right chain at the mirror row `N - n` are `A^R_{N-n} = A_n` and `B^R_{N-n} = -B_n` (the `A`-corrector is even and the `B`-corrector odd under `u ↦ L - u`).
`SoftMirror` constrains only `u_c`, `ζ`, `μ_{2r}`, `η`, `δ₀`, `N₀`, not the corrector rows, hence this is a separate field of the mirror constructor of the cores
(`PLAN.md` Phase I(d)); it is *not* a restatement of any seam bound. -/
def SoftMirrorCorr : Prop :=
  ∀ p ∈ P, ∀ X : ℝ, |X - Fz.bandHi p| ≤ CL.δ0 → ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → ∀ n ∈ softWindow CL p X N,
    (CR.chain p X N).AA 2 (uNode (Fz.step N) ((N : ℤ) - n)) (Fz.step N) = (CL.chain p X N).AA 2 (uNode (Fz.step N) n) (Fz.step N) ∧
    (CR.chain p X N).BB 2 (uNode (Fz.step N) ((N : ℤ) - n)) (Fz.step N) = -(CL.chain p X N).BB 2 (uNode (Fz.step N) n) (Fz.step N)

/-- The right comparison sequence on the window is `(λ_R/κ_bal)` times the *left* corrected map of `ũ`: `ψ̂^R_{N-n} = (λ_R/κ_bal) 𝒞ũ(n)`
(`psiHatL_corr` for `CR`, `Zof_mirror`, `aOf_mirror`, `SoftMirrorCorr`, `pcMinus_zero_eq`). -/
lemma softSeqR_corr (hM : SoftMirror CL CR) (hMC : SoftMirrorCorr CL CR) {p : Par × ℝ} (hp : p ∈ P) {X : ℝ}
    (hX : |X - Fz.bandHi p| ≤ CL.δ0) {N : ℕ} (hN : max CL.N0 CR.N0 ≤ N)
    (hsR : Fz.step N ≤ asmH0 CR) {n : ℤ} (hn : n ∈ softWindow CL p X N) :
    softSeqR CR p X N n =
      (CR.lamL p X N / kappaBal (CL.aOf p X N)) * corrRow CL p X N n (pcPlus U V (CL.aOf p X N) 0) := by
  have hN1 : CL.N0 ≤ N := (le_max_left _ _).trans hN
  have hn' := (window_reflect hM hp X N n).mp hn
  obtain ⟨hNR, hXR⟩ := mirror_ctx hM hp hX hN1
  obtain ⟨hAA, hBB⟩ := hMC p hp X hX N hN n hn
  unfold softSeqR
  rw [psiHatL_corr CR hp hXR hNR hsR hn']
  unfold corrRow
  rw [aOf_mirror hM hp X N, Zof_mirror hM hp X N n]
  have e1 : (CR.chain p X N).AA 2 (uNode ((mirrorFamily Fz).step N) ((N : ℤ) - n)) ((mirrorFamily Fz).step N) =
      (CL.chain p X N).AA 2 (uNode (Fz.step N) n) (Fz.step N) := hAA
  have e2 : (CR.chain p X N).BB 2 (uNode ((mirrorFamily Fz).step N) ((N : ℤ) - n)) ((mirrorFamily Fz).step N) =
      -(CL.chain p X N).BB 2 (uNode (Fz.step N) n) (Fz.step N) := hBB
  rw [e1, e2, pcMinus_zero_eq, deriv_comp_neg]
  simp only [neg_neg, show (mirrorFamily Fz).step N = Fz.step N from rfl]
  ring

end Mirror

section Coef

/-- **The ℓ²-orthogonality argument, in real arithmetic.**  `κ̂` is the least-squares ratio, so `κ̂ λ_R SS = λ_L (α SS + β ST)` (`SS = ‖𝒞ũ‖²`, `ST = ⟨𝒞ũ, 𝒞ṽ⟩`);
with `TT = ‖𝒞ṽ‖² ≤ C_r SS` the coefficient of `𝒞ũ` in the mismatch is `|λ_L α - κ̂ λ_R| ≤ √C_r |λ_L β|`. -/
lemma coef_alg {lamL lamR kh α β SS TT ST Cr : ℝ} (hSS : 0 < SS) (hCr : 0 ≤ Cr) (hTT : TT ≤ Cr * SS)
    (hST : ST ^ 2 ≤ SS * TT) (horth : kh * lamR * SS = lamL * (α * SS + β * ST)) :
    |lamL * α - kh * lamR| ≤ Real.sqrt Cr * |lamL * β| := by
  have e : (lamL * α - kh * lamR) * SS = -(lamL * β) * ST := by linear_combination (-1 : ℝ) * horth
  have h2 : ((lamL * α - kh * lamR) * SS) ^ 2 ≤ ((lamL * β) ^ 2 * Cr) * SS ^ 2 := by
    rw [e, neg_mul, neg_sq, mul_pow]
    calc (lamL * β) ^ 2 * ST ^ 2 ≤ (lamL * β) ^ 2 * (SS * TT) := mul_le_mul_of_nonneg_left hST (sq_nonneg _)
      _ ≤ (lamL * β) ^ 2 * (SS * (Cr * SS)) := by gcongr
      _ = ((lamL * β) ^ 2 * Cr) * SS ^ 2 := by ring
  have h3 : (lamL * α - kh * lamR) ^ 2 ≤ (lamL * β) ^ 2 * Cr := by
    rw [mul_pow] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hCr, sq_abs]
  linarith only [h3]

end Coef

section Window

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))

/-- On the collar window `ψ̂^L = (λ_L/κ_bal) 𝒞(ũ-reflected)` is, by the exact reflection identity, a combination of the corrected `+` pair:
`ψ̂^L_n = (λ_L/κ_bal) (-sin(πa) 𝒞ũ(n) + √(2/π) cos(πa) 𝒞ṽ(n))` (for `a ≤ 0`; `psiHatL_corr`, `pc_reflect_fun`, `pc_reflect_deriv`). -/
lemma psiHatL_comb {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) {p : Par × ℝ} (hp : p ∈ P) {X : ℝ}
    (hX : |X - Fz.bandHi p| ≤ CL.δ0) {N : ℕ} (hN : CL.N0 ≤ N) (hs : Fz.step N ≤ asmH0 CL)
    (ha : CL.aOf p X N ≤ 0) {n : ℤ} (hn : n ∈ softWindow CL p X N) :
    CL.psiHatL p X N n = (CL.lamL p X N / kappaBal (CL.aOf p X N)) *
      ((-Real.sin (Real.pi * CL.aOf p X N)) * corrRow CL p X N n (pcPlus U V (CL.aOf p X N) 0) +
        (Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * CL.aOf p X N)) * corrRow CL p X N n (pcPlus U V (CL.aOf p X N) 1)) := by
  rw [psiHatL_corr CL hp hX hN hs hn]
  congr 1
  unfold corrRow
  have hv := congrFun (pc_reflect_fun hf ha) (CL.Zof p X N n)
  rw [hv, pc_reflect_deriv hf ha]
  ring

/-- **The corrected `+` pair on the window**: `|𝒞 y_i (n)| ≤ C M_bal(a, Z_n)`, `C = K_A C₁ + C_B C₁ C_Λ` (as for `soft_win_psihat`). -/
lemma corr_plus_le {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) {p : Par × ℝ} (hp : p ∈ P) {X : ℝ}
    (hX : |X - Fz.bandHi p| ≤ CL.δ0) {N : ℕ} (hN : CL.N0 ≤ N) (hs : Fz.step N ≤ asmH0 CL)
    (ha : CL.aOf p X N ≤ 1) {n : ℤ} (hn : n ∈ softWindow CL p X N) (i : Fin 2) :
    |corrRow CL p X N n (pcPlus U V (CL.aOf p X N) i)| ≤
      (CL.cs.KA * winCB CPC 1 + CL.CBc * winCB CPC 1 * winCLam CL) * Mbal (CL.aOf p X N) (CL.Zof p X N n) := by
  have hCPC : 0 < CPC := lt_of_lt_of_le hf.cPC_pos hf.cPC_le
  have hC1 : 0 < winCB CPC 1 := by unfold winCB; positivity
  have hh0 : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have hh1 : Fz.step N ≤ 1 := hs.trans (asmH0_le_one CL)
  have hs1 : Fz.step N ≤ winH1 CL := hs.trans (min_le_left _ _)
  have hcol := soft_win_loc CL hp hX hs hn
  obtain ⟨h0, hNn, hZ, hj1, hNR, hc2, hkz⟩ := wm_rowfacts CL hp hX hN hs1 hn hcol
  obtain ⟨-, hBB⟩ := CL.corr_PC p hp X hX N hN n h0 hNn hc2
  have hAA := wm_AA_le CL hp hX hN hj1.le hNR
  have hz' : |CL.Zof p X N n| ≤ winR (CL.aOf p X N) := hZ.trans (by unfold winR; linarith [ell_nonneg' (CL.aOf p X N)])
  obtain ⟨⟨p1, p2⟩, -⟩ := envelope_conj3 hf 1 (CL.aOf p X N) (CL.Zof p X N n) ha hz' i
  have hM0 := Mbal_nonneg' (CL.aOf p X N) (CL.Zof p X N n)
  have hKA := CL.cs.KA_nonneg
  have hLam := winCLam_nonneg CL
  have e1 : |(CL.chain p X N).AA 2 (uNode (Fz.step N) n) (Fz.step N) * pcPlus U V (CL.aOf p X N) i (CL.Zof p X N n)| ≤
      CL.cs.KA * (winCB CPC 1 * Mbal (CL.aOf p X N) (CL.Zof p X N n)) := by
    rw [abs_mul]; exact mul_le_mul hAA p1 (abs_nonneg _) hKA
  have e2 := wm_err (Fz.step N) _ (CL.CBc) (winCB CPC 1) (winCLam CL) (k2 (CL.aOf p X N) (CL.Zof p X N n))
    (Mbal (CL.aOf p X N) (CL.Zof p X N n)) (deriv (pcPlus U V (CL.aOf p X N) i) (CL.Zof p X N n)) hh0 hBB hkz hLam
    (le_trans zero_le_one (win_k2_ge_one _ _)) p2 hC1.le hM0
  have h3 : Fz.step N * (CL.CBc * winCB CPC 1 * winCLam CL) * Mbal (CL.aOf p X N) (CL.Zof p X N n) ≤
      (CL.CBc * winCB CPC 1 * winCLam CL) * Mbal (CL.aOf p X N) (CL.Zof p X N n) := by
    have : 0 ≤ (CL.CBc * winCB CPC 1 * winCLam CL) * Mbal (CL.aOf p X N) (CL.Zof p X N n) := by
      have := CL.consts_pos4.2; positivity
    nlinarith
  unfold corrRow
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ CL.cs.KA * (winCB CPC 1 * Mbal (CL.aOf p X N) (CL.Zof p X N n)) +
        (CL.CBc * winCB CPC 1 * winCLam CL) * Mbal (CL.aOf p X N) (CL.Zof p X N n) := by linarith only [e1, e2, h3]
    _ = _ := by ring

end Window

section D2

variable {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart Fz P m q U V (fun _ => 1)) (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))

/-- **Soft seam, second bound `|d_{r+1,k} - d_{r,k}| ≤ C h^{m+3/4} p_k^{1/4}`** (`eq:thb-seam-weights`, line 1b), for the fold rows `n_0, n_0 + 1`.
By the exact reflection identity the mismatch `ψ̂^L - κ̂ ψ̂^R` on the window is `κ_bal^{-1}[(λ_L α - κ̂ λ_R) 𝒞ũ + λ_L β 𝒞ṽ]`, `α = -sin πa`, `β = √(2/π) cos πa`
(this uses `SoftMirrorCorr`: the same corrected row map `𝒞` on both sides); `|β| ≤ π |a + k + 1/2| ≤ C h^m` (label) and, because `κ̂` is the least-squares ratio, the
mismatch is ℓ²(Ω)-orthogonal to `ψ̂^R ∝ 𝒞ũ`, which gives `|λ_L α - κ̂ λ_R| ≤ C |λ_L β|` from the window masses (`soft_win_mass`, `soft_win_massw`).  One lattice step of `𝒞ũ`, `𝒞ṽ`
costs `√h p^{1/4}` (`softSeam_corr_step`); then `T/N̂ ≤ h^{1/4}/√c` (`soft_norm_lb`).
More general than the paper: any fold row `n_0` with `|u_{n_0} - u_c| ≤ h/2`; the coefficient `|λ_L α - κ̂ λ_R| ≤ C h^m |λ_L|` is *proved* here by orthogonality (the paper argues via the
ℓ² mismatch bound and a lower bound for the window norm of `𝒞ũ`); the second derivative of the reflection identity is not needed. -/
theorem softSeam_d2 {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    (hMC : SoftMirrorCorr CL CR) {r : ℕ} (hr : StdAssump Fz P (q / 2) r) :
    ∃ Cd2 h0 : ℝ, 0 ≤ Cd2 ∧ 0 < h0 ∧ ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
        ∀ k : Fin (N + 1), |Xs k - Fz.bandHi p| ≤ CL.δ0 → ∀ n0 : ℤ, |uNode (Fz.step N) n0 - CL.uc p| ≤ Fz.step N / 2 →
          |softSeamD CL CR p (Xs k) N (n0 + 1) - softSeamD CL CR p (Xs k) N n0| ≤
            Cd2 * (Fz.step N ^ m * Fz.step N ^ (3 / 4 : ℝ) * (((1 + (k : ℕ) : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) := by
  obtain ⟨Cc, h1, hCc, h1p, HL⟩ := softSeam_label CL CR hf hm hM hr
  obtain ⟨cn, h3, hcn, h3p, HN⟩ := soft_norm_lb CL CR hf r hr
  obtain ⟨Cp, h4, hCp, h4p, HF⟩ := fold_pair CL CL.delta0_small
  obtain ⟨c0, h5, hc0, h5p, HM0⟩ := soft_win_mass CR hf 1
  obtain ⟨cW, CW, h6, hcW, h6p, HW⟩ := soft_win_massw CL hf 1
  obtain ⟨clam, h7, hclam, h7p, HLam⟩ := soft_lamL_lower CR hf hm
  have hC0 : 0 ≤ 2 * winCB CPC 1 := by
    unfold winCB
    have : 0 ≤ CPC := le_trans hf.cPC_pos.le hf.cPC_le
    positivity
  obtain ⟨D, h8, hD, h8p, HD⟩ := softSeam_corr_step CL (2 * winCB CPC 1) hC0
  have hCPC : 0 < CPC := lt_of_lt_of_le hf.cPC_pos hf.cPC_le
  have hC1 : 0 < winCB CPC 1 := by unfold winCB; positivity
  have hKA := CL.cs.KA_nonneg
  have hCBc : 0 ≤ CL.CBc := CL.consts_pos4.2
  have hLam0 := winCLam_nonneg CL
  set CT : ℝ := CL.cs.KA * winCB CPC 1 + CL.CBc * winCB CPC 1 * winCLam CL with hCT
  have hCT0 : 0 ≤ CT := by rw [hCT]; positivity
  set Cr : ℝ := CT ^ 2 / c0 with hCr
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  have hsc : 0 < Real.sqrt cn := Real.sqrt_pos.2 hcn
  refine ⟨(Real.sqrt Cr + 1) * Real.pi * Cc * D / Real.sqrt cn,
    min h1 (min h3 (min h4 (min h5 (min h6 (min h7 (min h8 (min (asmH0 CL) (min (asmH0 CR)
      (min 1 (1 / (4 * (Cc + 1)))))))))))),
    by positivity, ?_, ?_⟩
  · simp only [lt_min_iff]
    exact ⟨h1p, h3p, h4p, h5p, h6p, h7p, h8p, asmH0_pos CL, asmH0_pos CR, one_pos, by positivity⟩
  intro p hp N hN hstep Xs Um hE k hX n0 hn0
  simp only [le_min_iff] at hstep
  obtain ⟨s1, s3, s4, s5, s6, s7, s8, sAL, sAR, s9, s10⟩ := hstep
  have hN1 : CL.N0 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hNR, hXR⟩ := mirror_ctx hM hp hX hN1
  have hh0 : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  set h := Fz.step N with hhdef
  have hlab := HL p hp N hN s1 Xs Um hE k hX
  have hεh : h ^ m ≤ h := pow_le_of_le_one hh0.le s9 (by omega)
  have hlab' : |CL.aOf p (Xs k) N + (((k : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4 := by
    refine hlab.trans ?_
    have : Cc * h ^ m ≤ Cc * h := mul_le_mul_of_nonneg_left hεh hCc
    have h2' : Cc * h ≤ Cc * (1 / (4 * (Cc + 1))) := mul_le_mul_of_nonneg_left s10 hCc
    have h3' : Cc * (1 / (4 * (Cc + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith only [this, h2', h3']
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  have ha : CL.aOf p (Xs k) N ≤ 1 := by
    have := (abs_le.1 hlab').2
    linarith only [this, hk0]
  have ha0 : CL.aOf p (Xs k) N ≤ 0 := by
    have := (abs_le.1 hlab').2
    linarith only [this, hk0]
  have haR : CR.aOf p (Xs k) N = CL.aOf p (Xs k) N := aOf_mirror hM hp (Xs k) N
  obtain ⟨hΩ0, hΩ1, hZ0, hZ1, hCpb⟩ := HF p hp (Xs k) hX N hN1 s4 ha n0 hn0
  set a := CL.aOf p (Xs k) N with hadef
  set T := |CL.lamL p (Xs k) N| / kappaBal a with hT
  set Nh := softNorm CL CR p (Xs k) N with hNh
  set Ω := softWindow CL p (Xs k) N with hΩ
  have hκ := kappaBal_pos a
  have hκ0 : kappaBal a ≠ 0 := hκ.ne'
  have hT0 : 0 ≤ T := div_nonneg (abs_nonneg _) hκ.le
  have hNn0 : 0 ≤ Nh := Real.sqrt_nonneg _
  have hy : 0 < h ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hh0 _
  -- the sums over the window
  set S : ℤ → ℝ := fun n => corrRow CL p (Xs k) N n (pcPlus U V a 0) with hS
  set Tt : ℤ → ℝ := fun n => corrRow CL p (Xs k) N n (pcPlus U V a 1) with hTt
  set α : ℝ := -Real.sin (Real.pi * a) with hα
  set β : ℝ := Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) with hβ
  have hcomb : ∀ n ∈ Ω, CL.psiHatL p (Xs k) N n = (CL.lamL p (Xs k) N / kappaBal a) * (α * S n + β * Tt n) :=
    fun n hn => psiHatL_comb CL hf hp hX hN1 sAL ha0 hn
  have hRc : ∀ n ∈ Ω, softSeqR CR p (Xs k) N n = (CR.lamL p (Xs k) N / kappaBal a) * S n :=
    fun n hn => softSeqR_corr CL CR hM hMC hp hX hN sAR hn
  -- `λ_R ≠ 0`
  have hlamR : CR.lamL p (Xs k) N ≠ 0 := by
    have := HLam p hp (Xs k) hXR N hNR s7
    have h1' : 0 < clam * (softLam CR p (Xs k) N * kappaBal (CR.aOf p (Xs k) N)) :=
      mul_pos hclam (mul_pos (softLam_pos CR _ _ _) (kappaBal_pos _))
    intro h0
    rw [h0, abs_zero] at this
    linarith only [this, h1']
  have hg0 : CR.lamL p (Xs k) N / kappaBal a ≠ 0 := div_ne_zero hlamR hκ0
  have hg2 : 0 < (CR.lamL p (Xs k) N / kappaBal a) ^ 2 := by positivity
  -- lower bound of `SS = ‖𝒞ũ‖²`
  have hSS : c0 * wmMass CL p (Xs k) N ≤ ∑ n ∈ Ω, (S n) ^ 2 := by
    have h5' : Fz.step N ≤ min h5 (asmH0 CR) := le_min s5 sAR
    have hm1 := HM0 p hp N hNR h5' (Xs k) hXR (by rw [haR]; exact ha)
    rw [haR, wmMass_mirror hM hp (Xs k) N] at hm1
    have hsum := sum_window_reflect hM hp (Xs k) N (fun j : ℤ => CR.psiHatL p (Xs k) N j ^ 2)
    have e1 : ∑ n ∈ Ω, (softSeqR CR p (Xs k) N n) ^ 2 =
        (CR.lamL p (Xs k) N / kappaBal a) ^ 2 * ∑ n ∈ Ω, (S n) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [hRc n hn]; ring
    have e2 : ∑ j ∈ softWindow CR p (Xs k) N, CR.psiHatL p (Xs k) N j ^ 2 =
        ∑ n ∈ Ω, (softSeqR CR p (Xs k) N n) ^ 2 := hsum.symm
    rw [e2, e1] at hm1
    have e3 : (|CR.lamL p (Xs k) N| / kappaBal a) ^ 2 = (CR.lamL p (Xs k) N / kappaBal a) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    rw [e3] at hm1
    refine le_of_mul_le_mul_left ?_ hg2
    linarith only [hm1]
  have hWm := HW p hp N hN1 s6 (Xs k) hX ha
  have hhp : 0 < h ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hh0 _
  have hwm0 : 0 < wmMass CL p (Xs k) N := lt_of_lt_of_le (by positivity) hWm.1
  have hSSpos : 0 < ∑ n ∈ Ω, (S n) ^ 2 := lt_of_lt_of_le (by positivity) hSS
  -- upper bound of `TT = ‖𝒞ṽ‖²`
  have hTT : ∑ n ∈ Ω, (Tt n) ^ 2 ≤ CT ^ 2 * wmMass CL p (Xs k) N := by
    unfold wmMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have h1' := corr_plus_le CL hf hp hX hN1 sAL ha hn 1
    have h2' : |Tt n| ^ 2 ≤ (CT * Mbal a (CL.Zof p (Xs k) N n)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
    rw [sq_abs, mul_pow] at h2'
    exact h2'
  have hTTle : ∑ n ∈ Ω, (Tt n) ^ 2 ≤ Cr * ∑ n ∈ Ω, (S n) ^ 2 := by
    refine hTT.trans ?_
    rw [hCr, div_mul_eq_mul_div, le_div_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left hSS (sq_nonneg CT)
    linarith only [this]
  have hST := Finset.sum_mul_sq_le_sq_mul_sq Ω S Tt
  -- the least-squares identity
  have hkdef : softKappa CL CR p (Xs k) N = (∑ n ∈ Ω, CL.psiHatL p (Xs k) N n * softSeqR CR p (Xs k) N n) /
      ∑ n ∈ Ω, softSeqR CR p (Xs k) N n ^ 2 := rfl
  have hnum : ∑ n ∈ Ω, CL.psiHatL p (Xs k) N n * softSeqR CR p (Xs k) N n =
      ((CL.lamL p (Xs k) N / kappaBal a) * (CR.lamL p (Xs k) N / kappaBal a)) *
        (α * ∑ n ∈ Ω, (S n) ^ 2 + β * ∑ n ∈ Ω, S n * Tt n) := by
    have hpw : ∀ n ∈ Ω, CL.psiHatL p (Xs k) N n * softSeqR CR p (Xs k) N n =
        ((CL.lamL p (Xs k) N / kappaBal a) * (CR.lamL p (Xs k) N / kappaBal a)) *
          (α * (S n) ^ 2 + β * (S n * Tt n)) := by
      intro n hn
      rw [hcomb n hn, hRc n hn]; ring
    rw [Finset.sum_congr rfl hpw, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hden : ∑ n ∈ Ω, softSeqR CR p (Xs k) N n ^ 2 =
      (CR.lamL p (Xs k) N / kappaBal a) ^ 2 * ∑ n ∈ Ω, (S n) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hRc n hn]; ring
  have horth : softKappa CL CR p (Xs k) N * CR.lamL p (Xs k) N * ∑ n ∈ Ω, (S n) ^ 2 =
      CL.lamL p (Xs k) N * (α * ∑ n ∈ Ω, (S n) ^ 2 + β * ∑ n ∈ Ω, S n * Tt n) := by
    rw [hkdef, hnum, hden]
    have := hSSpos.ne'
    field_simp
  have hcoef := coef_alg hSSpos hCr0 hTTle hST horth
  have hrow : ∀ n ∈ Ω, CL.psiHatL p (Xs k) N n - softKappa CL CR p (Xs k) N * softSeqR CR p (Xs k) N n =
      (kappaBal a)⁻¹ * ((CL.lamL p (Xs k) N * α - softKappa CL CR p (Xs k) N * CR.lamL p (Xs k) N) * S n +
        (CL.lamL p (Xs k) N * β) * Tt n) := by
    intro n hn
    rw [hcomb n hn, hRc n hn]
    field_simp
    ring
  have hSstep : |S (n0 + 1) - S n0| ≤ D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) :=
    HD p hp (Xs k) hX N hN1 s8 (k : ℕ) hlab' n0 hn0 (pcPlus U V a 0) (pcPlus_diff hf a 0)
      (fun z hz => (pc_seg_env hf hlab' hz 0).1)
  have hTstep : |Tt (n0 + 1) - Tt n0| ≤ D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) :=
    HD p hp (Xs k) hX N hN1 s8 (k : ℕ) hlab' n0 hn0 (pcPlus U V a 1) (pcPlus_diff hf a 1)
      (fun z hz => (pc_seg_env hf hlab' hz 1).1)
  have hDX : 0 ≤ D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) := by positivity
  have hβ' : |β| ≤ Real.pi * Cc * h ^ m := by
    have hsq : Real.sqrt (2 / Real.pi) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hb1 : |β| ≤ |Real.cos (Real.pi * a)| := by
      rw [hβ, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans_eq (one_mul _)
    have hb2 := abs_cos_le_of_label a (k : ℕ)
    have hb3 : Real.pi * |a + (((k : ℕ) : ℝ) + 1 / 2)| ≤ Real.pi * (Cc * h ^ m) :=
      mul_le_mul_of_nonneg_left hlab Real.pi_pos.le
    calc |β| ≤ Real.pi * (Cc * h ^ m) := hb1.trans (hb2.trans hb3)
      _ = _ := by ring
  have hnumb : |(CL.psiHatL p (Xs k) N (n0 + 1) - softKappa CL CR p (Xs k) N * softSeqR CR p (Xs k) N (n0 + 1)) -
      (CL.psiHatL p (Xs k) N n0 - softKappa CL CR p (Xs k) N * softSeqR CR p (Xs k) N n0)| ≤
      T * (|β| * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))))) := by
    rw [hrow _ hΩ1, hrow _ hΩ0]
    set c1 := CL.lamL p (Xs k) N * α - softKappa CL CR p (Xs k) N * CR.lamL p (Xs k) N with hc1
    have e : (kappaBal a)⁻¹ * (c1 * S (n0 + 1) + (CL.lamL p (Xs k) N * β) * Tt (n0 + 1)) -
        (kappaBal a)⁻¹ * (c1 * S n0 + (CL.lamL p (Xs k) N * β) * Tt n0) =
        (kappaBal a)⁻¹ * (c1 * (S (n0 + 1) - S n0) + (CL.lamL p (Xs k) N * β) * (Tt (n0 + 1) - Tt n0)) := by ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hκ)]
    have hlb : |CL.lamL p (Xs k) N * β| = |CL.lamL p (Xs k) N| * |β| := abs_mul _ _
    have t1 : |c1 * (S (n0 + 1) - S n0) + (CL.lamL p (Xs k) N * β) * (Tt (n0 + 1) - Tt n0)| ≤
        (Real.sqrt Cr * |CL.lamL p (Xs k) N * β|) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) +
          |CL.lamL p (Xs k) N * β| * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul hcoef hSstep (abs_nonneg _) (by positivity)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hTstep (abs_nonneg _)
    calc (kappaBal a)⁻¹ * |c1 * (S (n0 + 1) - S n0) + (CL.lamL p (Xs k) N * β) * (Tt (n0 + 1) - Tt n0)|
        ≤ (kappaBal a)⁻¹ * ((Real.sqrt Cr * |CL.lamL p (Xs k) N * β|) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) +
          |CL.lamL p (Xs k) N * β| * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left t1 (inv_pos.2 hκ).le
      _ = T * (|β| * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))))) := by
          rw [hlb, hT]; field_simp
  have ekk : (((1 + (k : ℕ) : ℕ) : ℝ)) = 1 + ((k : ℕ) : ℝ) := by push_cast; ring
  rw [ekk]
  unfold softSeamD
  rw [← sub_div, ← hNh]
  have hDXY : 0 ≤ |β| * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ)))) := by positivity
  rcases hNn0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, abs_zero]; positivity
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hTle := T_le_of_norm_lb hh0 hcn hNn0 (HN p hp N hN1 s3 (Xs k) hX ha)
    have hY : |β| * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ)))) ≤
        (Real.pi * Cc * h ^ m) * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ)))) :=
      mul_le_mul_of_nonneg_right hβ' (by positivity)
    have hc' : 0 ≤ Nh * h ^ (1 / 4 : ℝ) / Real.sqrt cn := by positivity
    calc _ ≤ T * (|β| * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))))) := hnumb
      _ ≤ (Nh * h ^ (1 / 4 : ℝ) / Real.sqrt cn) *
          (|β| * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))))) :=
          mul_le_mul_of_nonneg_right hTle hDXY
      _ ≤ (Nh * h ^ (1 / 4 : ℝ) / Real.sqrt cn) *
          ((Real.pi * Cc * h ^ m) * ((Real.sqrt Cr + 1) * (D * (Real.sqrt h * (1 + ((k : ℕ) : ℝ)) ^ (1 / 4 : ℝ))))) :=
          mul_le_mul_of_nonneg_left hY hc'
      _ = _ := by
          rw [← rpow_quarter_mul_sqrt hh0]
          field_simp

end D2

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.pc_reflect_fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.pc_reflect_fun

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.pc_reflect_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.pc_reflect_deriv

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.abs_cos_le_of_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.abs_cos_le_of_label

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeqR_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeqR_corr

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.coef_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.coef_alg

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.psiHatL_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.psiHatL_comb

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.corr_plus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.corr_plus_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeam_d2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeam_d2

end FormalResearch.JacobiEigenvectors.TheoremB
