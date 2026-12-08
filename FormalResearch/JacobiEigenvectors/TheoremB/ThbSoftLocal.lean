module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftLocalAux

/-!
# Paper J, Theorem B, Track B: local residual for soft blocks (upper and lower edges)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Section `sec:thb-proof` (*Local residual*,
soft blocks).

Discharges the residual decomposition `hR`, the local residual bound `‖R0‖ ≤ C0 h^{m+1} (1 + ‖G‖)`, and
the splice bond bound `|a_r| ≤ Ca` of `thb_seams_soft_of_charts` (`ThbSoftSeam.lean`) and
`thb_seams_softLo_of_charts` (`ThbSoftSeamLo.lean`) for a soft block `S ⊆ Fin (N + 1)` with comparison
matrix `G` built from `softColAt`.

## Headlines proved here (axiom-guarded)

* `soft_local_residual`: upper soft edge (`thb_seams_soft_of_charts` inputs).
* `softLo_local_residual`: lower soft edge (`thb_seams_softLo_of_charts` inputs), transported from
  `soft_local_residual` for `negFamily Fz` via `residual_gauge` and `norm_gaugeCols`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset Matrix FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.MatrixAnalysis FormalResearch.JB
open scoped Matrix.Norms.L2Operator

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Per-column exponential bounds at the four outer collar rows -/

section BdryHelper

/-- Exponential bounds on `fL n1`, `fL (n1 + 1)`, `fR n4`, `fR (n4 - 1)` for a single column `X`
with `|X - bandHi p| ≤ CL.δ0` and `aOf ≤ 1`. -/
lemma soft_bdry_col_bounds {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ}
    (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))
    (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))
    {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hM : SoftMirror CL CR)
    {CPiL CPiR C_col c_col cn Ck c_b M_b : ℝ}
    (hCPiL0 : 0 ≤ CPiL) (hCPiR0 : 0 ≤ CPiR) (hcn0 : 0 < cn) (hCk0 : 0 ≤ Ck)
    (hMb0 : 0 ≤ M_b) (hMb1 : C_col ≤ M_b) (hMb2 : Ck * extB CR CPC / Real.sqrt cn ≤ M_b)
    (hcb1 : c_b ≤ c_col) (hcb2 : c_b ≤ softCQ CR)
    {p : Par × ℝ} (hp : p ∈ P) {N : ℕ} (hN1 : CL.N0 ≤ N) (hN2 : CR.N0 ≤ N)
    (s_one : Fz.step N ≤ 1) (s_η8 : Fz.step N ≤ CL.η / 8)
    (s_winR : Fz.step N ≤ winH1 CR) (s_softR : Fz.step N ≤ CR.softH2)
    {X : ℝ} (hX : |X - Fz.bandHi p| ≤ CL.δ0)
    (hnorm : cn * ((|CL.lamL p X N| / kappaBal (CL.aOf p X N)) ^ 2 * Fz.step N ^ (-(1 : ℝ) / 2)) ≤
      softNorm CL CR p X N ^ 2)
    (hkb : |softKappa CL CR p X N * CR.lamL p X N| ≤ Ck * |CL.lamL p X N|)
    (hcol2 : |CL.lamL p X N| / softNorm CL CR p X N *
      |(CL.chain p X N).phi (Fz.step N) 0 2 ⌊(CL.uc p - CL.η / 2) / Fz.step N - 1 / 2⌋ / kappaBal (CL.aOf p X N)|
      ≤ C_col * Real.exp (-c_col / Fz.step N))
    (hcol3 : |CL.lamL p X N| / softNorm CL CR p X N *
      |(CL.chain p X N).wf 2 0 (uNode (Fz.step N) ⌊(CL.uc p - CL.η / 2) / Fz.step N - 1 / 2⌋) (Fz.step N) 1| /
      kappaBal (CL.aOf p X N) ≤ C_col * Real.exp (-c_col / Fz.step N))
    (hcol4 : |softKappa CL CR p X N * CR.lamL p X N| / softNorm CL CR p X N *
      |(CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - ⌈(CL.uc p + CL.η / 2) / Fz.step N - 1 / 2⌉) /
      kappaBal (CL.aOf p X N)| ≤ C_col * Real.exp (-c_col / Fz.step N))
    (hPiL : ∀ n : ℤ, (CL.chain p X N).jj 1 ≤ n → n < (CL.chain p X N).NR → ∀ i j : Fin 2,
      |(CL.chain p X N).PiP 2 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPiL)
    (hPiR : ∀ n : ℤ, (CR.chain p X N).jj 1 ≤ n → n < (CR.chain p X N).NR → ∀ i j : Fin 2,
      |(CR.chain p X N).PiP 2 (uNode (Fz.step N) n) (Fz.step N) i j| ≤ CPiR) :
    let n1 : ℤ := ⌊(CL.uc p - CL.η / 2) / Fz.step N - 1 / 2⌋
    let n4 : ℤ := ⌈(CL.uc p + CL.η / 2) / Fz.step N - 1 / 2⌉
    let sL : ℝ := CL.lamL p X N / kappaBal (CL.aOf p X N) / softNorm CL CR p X N
    let sR : ℝ := softKappa CL CR p X N * CR.lamL p X N / kappaBal (CR.aOf p X N) / softNorm CL CR p X N
    let CstepL := (CL.cs.KA + CL.CBc) * (2 * CPiL * ((1 + CL.CBc) / CL.gm + 1))
    let CstepR := (CR.cs.KA + CR.CBc) * (2 * CPiR * ((1 + CR.CBc) / CR.gm + 1))
    |sL * (CL.chain p X N).phi (Fz.step N) 0 2 n1| ≤ M_b * Real.exp (-c_b / Fz.step N) ∧
    |sL * (CL.chain p X N).phi (Fz.step N) 0 2 (n1 + 1)| ≤ CstepL * (M_b * Real.exp (-c_b / Fz.step N)) ∧
    |sR * (CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - n4)| ≤ M_b * Real.exp (-c_b / Fz.step N) ∧
    |sR * (CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - (n4 - 1))| ≤ CstepR * (M_b * Real.exp (-c_b / Fz.step N)) := by
  intro n1 n4 sL sR CstepL CstepR
  have hh : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have hL : Fz.step N * ((N : ℝ) + 1) = Fz.L := step_mul_succ Fz N
  have hηL := CL.consts_pos.2.1
  have hηR := CR.consts_pos.2.1
  have hη_eq : CR.η = CL.η := hM.2.2.2.1
  have hδ_eq : CR.δ0 = CL.δ0 := hM.2.2.2.2.1
  have hucR : CR.uc p = Fz.L - CL.uc p := hM.1 p hp
  have hnorm_nn : 0 ≤ softNorm CL CR p X N := Real.sqrt_nonneg _
  have hκL_pos : 0 < kappaBal (CL.aOf p X N) := kappaBal_pos _
  have hκR_eq : kappaBal (CR.aOf p X N) = kappaBal (CL.aOf p X N) := by rw [aOf_mirror hM hp X N]
  have hexp_col : Real.exp (-c_col / Fz.step N) ≤ Real.exp (-c_b / Fz.step N) :=
    exp_mono_c c_col c_b (Fz.step N) hh hcb1
  have hexp_cQR : Real.exp (-(softCQ CR / Fz.step N)) ≤ Real.exp (-c_b / Fz.step N) := by
    have := exp_mono_c (softCQ CR) c_b (Fz.step N) hh hcb2
    rwa [show -(softCQ CR / Fz.step N) = -softCQ CR / Fz.step N by ring]
  have hEb0 : 0 ≤ M_b * Real.exp (-c_b / Fz.step N) := by positivity
  -- Left row `n1` and `n1 + 1`
  have hL1 : |sL * (CL.chain p X N).phi (Fz.step N) 0 2 n1| ≤ M_b * Real.exp (-c_b / Fz.step N) := by
    have heq : |sL * (CL.chain p X N).phi (Fz.step N) 0 2 n1| =
        |CL.lamL p X N| / softNorm CL CR p X N *
        |(CL.chain p X N).phi (Fz.step N) 0 2 n1 / kappaBal (CL.aOf p X N)| := by
      simp only [sL, abs_mul, abs_div, abs_of_nonneg hnorm_nn, abs_of_pos hκL_pos]; ring
    rw [heq]
    exact hcol2.trans (mul_le_mul hMb1 hexp_col (Real.exp_pos _).le hMb0)
  have hLw1 : |sL * (CL.chain p X N).wf 2 0 (uNode (Fz.step N) n1) (Fz.step N) 1| ≤
      M_b * Real.exp (-c_b / Fz.step N) := by
    have heq : |sL * (CL.chain p X N).wf 2 0 (uNode (Fz.step N) n1) (Fz.step N) 1| =
        |CL.lamL p X N| / softNorm CL CR p X N *
        |(CL.chain p X N).wf 2 0 (uNode (Fz.step N) n1) (Fz.step N) 1| / kappaBal (CL.aOf p X N) := by
      simp only [sL, abs_mul, abs_div, abs_of_nonneg hnorm_nn, abs_of_pos hκL_pos]; ring
    rw [heq]
    exact hcol3.trans (mul_le_mul hMb1 hexp_col (Real.exp_pos _).le hMb0)
  have hL2 : |sL * (CL.chain p X N).phi (Fz.step N) 0 2 (n1 + 1)| ≤ CstepL * (M_b * Real.exp (-c_b / Fz.step N)) := by
    obtain ⟨jL0, jLN, jL1, _, jLlo, jLhi⟩ :=
      ext_left_row CL hp hX hN1 (by linarith only [s_η8, hηL]) (j := n1) rfl
    have hu1 : uNode (Fz.step N) (n1 + 1) = uNode (Fz.step N) n1 + Fz.step N := by
      unfold uNode; push_cast; ring
    have hn1_lt_NR : n1 < (CL.chain p X N).NR := by
      have := row_le_chainNR CL hp hX hN1 (k := n1 + 1) (by linarith only [hu1, jLhi, s_η8, hηL])
      omega
    have hcol0 : |uNode (Fz.step N) n1 - CL.uc p| ≤ 2 * CL.η :=
      abs_le.mpr ⟨jLlo, by linarith only [jLhi, hηL]⟩
    have hcol1 : |uNode (Fz.step N) (n1 + 1) - CL.uc p| ≤ 2 * CL.η := by
      rw [hu1, abs_le]; constructor <;> linarith only [jLlo, jLhi, s_η8, hηL, hh]
    have hcorr0 := CL.corr_PC p hp X hX N hN1 n1 jL0 jLN hcol0
    have hn1_leN : n1 + 1 ≤ (N : ℤ) := by
      have huc_in := CL.ucη_in p hp
      have hltL : uNode (Fz.step N) (n1 + 1) < Fz.L := by linarith only [hu1, jLhi, huc_in.2, s_η8, hηL]
      have h1 : (((n1 + 1 : ℤ) : ℝ) + 1 / 2) * Fz.step N < ((N : ℝ) + 1) * Fz.step N := by
        unfold uNode at hltL; linarith only [hltL, hL]
      have h2 : ((n1 + 1 : ℤ) : ℝ) < (N : ℝ) + 1 := by nlinarith only [h1, hh]
      exact Int.lt_add_one_iff.mp (by exact_mod_cast h2)
    have hcorr1 := CL.corr_PC p hp X hX N hN1 (n1 + 1) (by omega) hn1_leN hcol1
    have hA1 : |(CL.chain p X N).AA 2 (uNode (Fz.step N) (n1 + 1)) (Fz.step N)| ≤ CL.cs.KA := by
      have hv := CL.valid p hp X hX N hN1
      have hP := (CL.shape p hp X hX N hN1).1
      have h2mem : ∀ lam : ℝ, (2 : ℕ) ∈ Finset.Icc 1 ((CL.chain p X N).rescale1 lam).P := fun _ => by
        show 2 ∈ Finset.Icc 1 (CL.chain p X N).P; rw [hP]; decide
      have h3mem : ∀ lam : ℝ, (3 : ℕ) ∈ Finset.Icc 1 ((CL.chain p X N).rescale1 lam).P := fun _ => by
        show 3 ∈ Finset.Icc 1 (CL.chain p X N).P; rw [hP]; decide
      have hjj3 : (CL.chain p X N).jj 3 = (CL.chain p X N).NR - 1 := by
        simpa [LadderData.rescale1, hP] using hv.jj_last
      have hsh := CL.shared_PC p hp X hX N hN1
      by_cases hle : n1 + 1 ≤ (CL.chain p X N).jj 2 + 1
      · have hmem : n1 + 1 ∈ Finset.Icc (max ((CL.chain p X N).jj 1) 0) ((CL.chain p X N).jj 2 + 1) :=
          Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), hle⟩
        simpa [LadderData.rescale1, uNode] using hv.A_bd 2 (h2mem _) (n1 + 1) hmem
      · have hmem : n1 + 1 ∈ Finset.Icc (max ((CL.chain p X N).jj 2) 0) ((CL.chain p X N).jj 3 + 1) := by
          rw [hjj3]; exact Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩
        have h3 := hv.A_bd 3 (h3mem _) (n1 + 1) hmem
        simpa [LadderData.rescale1, uNode, hsh.2.2.2.2.2.2.2.2.1] using h3
    exact soft_collar_step_exp hh s_one CL.consts_pos4.1 CL.consts_pos4.2 CL.cs.KA_nonneg hCPiL0 hEb0
      (soft_ladder2 CL hp hX hN1) (CL.shared_PC p hp X hX N hN1).1
      jL0 sL hL1 hLw1 hcorr0.1 hcorr0.2 hA1 hcorr1.2 (fun i j => hPiL n1 jL1 hn1_lt_NR i j)
  -- Right row `N - n4` and `(N - n4) + 1 = N - (n4 - 1)`
  have hR1 : |sR * (CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - n4)| ≤ M_b * Real.exp (-c_b / Fz.step N) := by
    have heq : |sR * (CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - n4)| =
        |softKappa CL CR p X N * CR.lamL p X N| / softNorm CL CR p X N *
        |(CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - n4) / kappaBal (CL.aOf p X N)| := by
      simp only [sR, hκR_eq, abs_mul, abs_div, abs_of_nonneg hnorm_nn, abs_of_pos hκL_pos]; ring
    rw [heq]
    exact hcol4.trans (mul_le_mul hMb1 hexp_col (Real.exp_pos _).le hMb0)
  have hX' : |X - (mirrorFamily Fz).bandHi p| ≤ CR.δ0 := by rw [bandHi_mirror, hδ_eq]; exact hX
  have hn4_mir : (N : ℤ) - n4 = ⌊(CR.uc p - CR.η / 2) / (mirrorFamily Fz).step N - 1 / 2⌋ := by
    rw [floor_mirror N (Fz.step N) (CL.uc p) CL.η Fz.L hh hL, hucR, hη_eq]; rfl
  obtain ⟨jR0, jRN, jR1, jRR, jRlo, jRhi⟩ :=
    ext_left_row CR hp hX' hN2 (by show Fz.step N ≤ CR.η / 2; rw [hη_eq]; linarith only [s_η8, hηL])
      (j := (N : ℤ) - n4) hn4_mir
  have hRw1 : |sR * (CR.chain p X N).wf 2 0 (uNode (Fz.step N) ((N : ℤ) - n4)) (Fz.step N) 1| ≤
      M_b * Real.exp (-c_b / Fz.step N) := by
    have hhR : (mirrorFamily Fz).step N ≤ min (winH1 CR) (min CR.softH2 1) :=
      le_min s_winR (le_min s_softR s_one)
    have hpR2 := (pc_ext_row CR hf hp hX' hN2 hhR jR0 jRN jR1 jRR jRlo jRhi).2
    have hT0 : 0 ≤ |CL.lamL p X N| / kappaBal (CL.aOf p X N) := div_nonneg (abs_nonneg _) hκL_pos.le
    have hpow_ge : 1 ≤ Fz.step N ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hh.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hh _)).mpr (Real.rpow_le_one hh.le s_one (by norm_num))
    have hnb1 : cn * (|CL.lamL p X N| / kappaBal (CL.aOf p X N)) ^ 2 ≤ softNorm CL CR p X N ^ 2 := by
      have hsq0 : 0 ≤ (|CL.lamL p X N| / kappaBal (CL.aOf p X N)) ^ 2 := sq_nonneg _
      have h1 : (|CL.lamL p X N| / kappaBal (CL.aOf p X N)) ^ 2 ≤
          (|CL.lamL p X N| / kappaBal (CL.aOf p X N)) ^ 2 * Fz.step N ^ (-(1 : ℝ) / 2) :=
        le_mul_of_one_le_right hsq0 hpow_ge
      exact (mul_le_mul_of_nonneg_left h1 hcn0.le).trans hnorm
    have hrat : |CL.lamL p X N| / kappaBal (CL.aOf p X N) / softNorm CL CR p X N ≤ 1 / Real.sqrt cn :=
      ratio_le _ _ cn hcn0 hT0 hnorm_nn hnb1
    have hsR_le : |sR| ≤ Ck / Real.sqrt cn := by
      have h1 : |sR| = |softKappa CL CR p X N * CR.lamL p X N| /
          (kappaBal (CL.aOf p X N) * softNorm CL CR p X N) := by
        simp only [sR, hκR_eq, abs_div, abs_of_pos hκL_pos, abs_of_nonneg hnorm_nn]; ring
      rw [h1]
      have hd0 : 0 ≤ kappaBal (CL.aOf p X N) * softNorm CL CR p X N := mul_nonneg hκL_pos.le hnorm_nn
      have h2 : |softKappa CL CR p X N * CR.lamL p X N| / (kappaBal (CL.aOf p X N) * softNorm CL CR p X N) ≤
          Ck * (|CL.lamL p X N| / kappaBal (CL.aOf p X N) / softNorm CL CR p X N) := by
        rw [show Ck * (|CL.lamL p X N| / kappaBal (CL.aOf p X N) / softNorm CL CR p X N) =
            (Ck * |CL.lamL p X N|) / (kappaBal (CL.aOf p X N) * softNorm CL CR p X N) by ring]
        exact div_le_div_of_nonneg_right hkb hd0
      calc |softKappa CL CR p X N * CR.lamL p X N| / (kappaBal (CL.aOf p X N) * softNorm CL CR p X N)
          ≤ Ck * (|CL.lamL p X N| / kappaBal (CL.aOf p X N) / softNorm CL CR p X N) := h2
        _ ≤ Ck * (1 / Real.sqrt cn) := mul_le_mul_of_nonneg_left hrat hCk0
        _ = Ck / Real.sqrt cn := by ring
    rw [abs_mul]
    calc |sR| * |(CR.chain p X N).wf 2 0 (uNode (Fz.step N) ((N : ℤ) - n4)) (Fz.step N) 1|
        ≤ (Ck / Real.sqrt cn) * (extB CR CPC * Real.exp (-(softCQ CR / Fz.step N))) :=
          mul_le_mul hsR_le hpR2 (abs_nonneg _) (by positivity)
      _ = (Ck * extB CR CPC / Real.sqrt cn) * Real.exp (-(softCQ CR / Fz.step N)) := by ring
      _ ≤ M_b * Real.exp (-c_b / Fz.step N) :=
          mul_le_mul hMb2 hexp_cQR (Real.exp_pos _).le hMb0
  have hR2 : |sR * (CR.chain p X N).phi (Fz.step N) 0 2 ((N : ℤ) - (n4 - 1))| ≤
      CstepR * (M_b * Real.exp (-c_b / Fz.step N)) := by
    have hstep_eq : (N : ℤ) - (n4 - 1) = ((N : ℤ) - n4) + 1 := by ring
    rw [hstep_eq]
    have hu1 : uNode ((mirrorFamily Fz).step N) (((N : ℤ) - n4) + 1) =
        uNode ((mirrorFamily Fz).step N) ((N : ℤ) - n4) + Fz.step N := by
      have hst : (mirrorFamily Fz).step N = Fz.step N := rfl
      rw [hst]; unfold uNode; push_cast; ring
    have hn4_lt_NR : (N : ℤ) - n4 < (CR.chain p X N).NR := by
      have := row_le_chainNR CR hp hX' hN2 (k := ((N : ℤ) - n4) + 1) (by linarith only [hu1, jRhi, s_η8, hηL, hη_eq])
      omega
    have hcol0 : |uNode ((mirrorFamily Fz).step N) ((N : ℤ) - n4) - CR.uc p| ≤ 2 * CR.η :=
      abs_le.mpr ⟨jRlo, by linarith only [jRhi, hηR]⟩
    have hcol1 : |uNode ((mirrorFamily Fz).step N) (((N : ℤ) - n4) + 1) - CR.uc p| ≤ 2 * CR.η := by
      rw [hu1, abs_le]; constructor <;> linarith only [jRlo, jRhi, s_η8, hηL, hη_eq, hh]
    have hcorr0 := CR.corr_PC p hp X hX' N hN2 ((N : ℤ) - n4) jR0 jRN hcol0
    have hn4_leN : ((N : ℤ) - n4) + 1 ≤ (N : ℤ) := by
      have huc_in := CR.ucη_in p hp
      have hltL : uNode ((mirrorFamily Fz).step N) (((N : ℤ) - n4) + 1) < (mirrorFamily Fz).L := by
        linarith only [hu1, jRhi, huc_in.2, s_η8, hηL, hη_eq]
      have hst : (mirrorFamily Fz).step N = Fz.step N := rfl
      have hLm : (mirrorFamily Fz).L = Fz.L := rfl
      rw [hst, hLm] at hltL
      have h1 : (((((N : ℤ) - n4) + 1 : ℤ) : ℝ) + 1 / 2) * Fz.step N < ((N : ℝ) + 1) * Fz.step N := by
        unfold uNode at hltL; linarith only [hltL, hL]
      have h2 : ((((N : ℤ) - n4) + 1 : ℤ) : ℝ) < (N : ℝ) + 1 := by nlinarith only [h1, hh]
      exact Int.lt_add_one_iff.mp (by exact_mod_cast h2)
    have hcorr1 := CR.corr_PC p hp X hX' N hN2 (((N : ℤ) - n4) + 1) (by omega) hn4_leN hcol1
    have hA1 : |(CR.chain p X N).AA 2 (uNode (Fz.step N) (((N : ℤ) - n4) + 1)) (Fz.step N)| ≤ CR.cs.KA := by
      have hv := CR.valid p hp X hX' N hN2
      have hP := (CR.shape p hp X hX' N hN2).1
      have h2mem : ∀ lam : ℝ, (2 : ℕ) ∈ Finset.Icc 1 ((CR.chain p X N).rescale1 lam).P := fun _ => by
        show 2 ∈ Finset.Icc 1 (CR.chain p X N).P; rw [hP]; decide
      have h3mem : ∀ lam : ℝ, (3 : ℕ) ∈ Finset.Icc 1 ((CR.chain p X N).rescale1 lam).P := fun _ => by
        show 3 ∈ Finset.Icc 1 (CR.chain p X N).P; rw [hP]; decide
      have hjj3 : (CR.chain p X N).jj 3 = (CR.chain p X N).NR - 1 := by
        simpa [LadderData.rescale1, hP] using hv.jj_last
      have hsh := CR.shared_PC p hp X hX' N hN2
      have hst : (mirrorFamily Fz).step N = Fz.step N := rfl
      by_cases hle : ((N : ℤ) - n4) + 1 ≤ (CR.chain p X N).jj 2 + 1
      · have hmem : ((N : ℤ) - n4) + 1 ∈ Finset.Icc (max ((CR.chain p X N).jj 1) 0) ((CR.chain p X N).jj 2 + 1) :=
          Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), hle⟩
        simpa [LadderData.rescale1, uNode, hst] using hv.A_bd 2 (h2mem _) (((N : ℤ) - n4) + 1) hmem
      · have hmem : ((N : ℤ) - n4) + 1 ∈ Finset.Icc (max ((CR.chain p X N).jj 2) 0) ((CR.chain p X N).jj 3 + 1) := by
          rw [hjj3]; exact Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩
        have h3 := hv.A_bd 3 (h3mem _) (((N : ℤ) - n4) + 1) hmem
        simpa [LadderData.rescale1, uNode, hst, hsh.2.2.2.2.2.2.2.2.1] using h3
    exact soft_collar_step_exp hh s_one CR.consts_pos4.1 CR.consts_pos4.2 CR.cs.KA_nonneg hCPiR0 hEb0
      (soft_ladder2 CR hp hX' hN2) (CR.shared_PC p hp X hX' N hN2).1
      jR0 sR hR1 hRw1 hcorr0.1 hcorr0.2 hA1 hcorr1.2 (fun i j => hPiR ((N : ℤ) - n4) jR1 hn4_lt_NR i j)
  exact ⟨hL1, hL2, hR1, hR2⟩

end BdryHelper

/-! ### Headlines: `soft_local_residual` (upper edge) and `softLo_local_residual` (lower edge) -/

section Headlines

/-- **Paper J, Theorem B, Track B — Local residual for the upper soft block** (`thmB.tex`,
Section `sec:thb-proof`, *Local residual*, soft block).

Discharges the residual decomposition `hR`, the local residual bound
`‖R0‖ ≤ C0 h^{m+1} (1 + ‖G‖)`, and the splice bond bound `|a_r| ≤ Ca` of
`thb_seams_soft_of_charts` (`ThbSoftSeam.lean`) for a soft block `S ⊆ Fin (N + 1)` with
comparison matrix `G i k = softColAt CL CR p (Xs k) N r i`. -/
theorem soft_local_residual {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ}
    (CL : SoftEdgeChart Fz P m q U V (fun _ => 1))
    (CR : SoftEdgeChart (mirrorFamily Fz) P m q U V (fun _ => 1))
    {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    {r0 : ℕ} (hr0 : StdAssump Fz P (q / 2) r0)
    (hregL : SoftRowReg CL) (hregR : SoftRowReg CR) :
    ∃ C0 Ca h0 : ℝ, 0 ≤ C0 ∧ 0 ≤ Ca ∧ 0 < h0 ∧
      ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        IsEigenSystem (Fz.jacobiMat p N) Xs Um →
      ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, |Xs k - Fz.bandHi p| ≤ CL.δ0) →
      ∀ (r : Fin N), |uNode (Fz.step N) ((r : ℕ) : ℤ) - CL.uc p| ≤ Fz.step N / 2 →
        let G : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
          softColAt CL CR p (Xs k) N ((r : ℕ) : ℤ) (i : ℤ)
        ∃ R0 : Matrix (Fin (N + 1)) S ℝ,
          Fz.jacobiMat p N * G - G * Matrix.diagonal (fun k : S => Xs k) =
            R0 + seamMat r (Fz.bondA p N ((r : ℕ) : ℤ))
              (fun k : S => softSeamD CL CR p (Xs k) N ((r : ℕ) : ℤ))
              (fun k : S => softSeamD CL CR p (Xs k) N (((r : ℕ) : ℤ) + 1)) ∧
          ‖R0‖ ≤ C0 * Fz.step N ^ (m + 1) * (1 + ‖G‖) ∧
          |Fz.bondA p N ((r : ℕ) : ℤ)| ≤ Ca := by
  obtain ⟨C_L, hCL0, H_L⟩ := soft_half_residual_le CL hregL
  obtain ⟨C_R, hCR0, H_R⟩ := soft_half_residual_le CR hregR
  obtain ⟨CPiL, _, _, hCPiL0, _, _, HregL⟩ := hregL
  obtain ⟨CPiR, _, _, hCPiR0, _, _, HregR⟩ := hregR
  obtain ⟨CQ, hCQ0, HQ⟩ := soft_diagQ_bound hr0 CL.δ0 CL.consts_pos.1.le
  obtain ⟨C_col, c_col, h_col, hCcol0, hccol0, hhcol0, Hcol⟩ :=
    propThaCollar_proved (cPC := cPC) (CPC := CPC) CL CR hf hm hM r0 hr0
  obtain ⟨cn, h_norm, hcn0, hhnorm0, Hnorm⟩ := soft_norm_lb CL CR hf r0 hr0
  obtain ⟨Ck, h_kap, hCk0, hhkap0, Hkap⟩ := soft_kappa_bound CL CR hM hf
  obtain ⟨Cc, h_lab, hCc0, hhlab0, Hlab⟩ := softSeam_label CL CR hf hm hM hr0
  obtain ⟨_, h_fold, _, hhfold0, Hfold⟩ := fold_pair CL CL.delta0_small
  have hcQR0 : 0 < softCQ CR := softCQ_pos CR
  set c_b := min c_col (softCQ CR)
  have hcb0 : 0 < c_b := lt_min hccol0 hcQR0
  obtain ⟨Cexp1, hCexp1, Hexp1⟩ := exp_div_h_le_pow m hccol0
  obtain ⟨Cexp2, hCexp2, Hexp2⟩ := exp_div_h_le_pow m hcb0
  set B_R := extB CR CPC
  have hBR0 : 0 ≤ B_R := extB_nonneg CR hf
  set M_b := max C_col (Ck * B_R / Real.sqrt cn)
  have hMb0 : 0 ≤ M_b := le_max_of_le_left hCcol0.le
  set CstepL := (CL.cs.KA + CL.CBc) * (2 * CPiL * ((1 + CL.CBc) / CL.gm + 1))
  set CstepR := (CR.cs.KA + CR.CBc) * (2 * CPiR * ((1 + CR.CBc) / CR.gm + 1))
  have hCstepL0 : 0 ≤ CstepL := by
    have := CL.cs.KA_nonneg; have := CL.consts_pos4.1; have := CL.consts_pos4.2; positivity
  have hCstepR0 : 0 ≤ CstepR := by
    have := CR.cs.KA_nonneg; have := CR.consts_pos4.1; have := CR.consts_pos4.2; positivity
  have hCA0 : 0 ≤ CL.CA := CL.consts_pos3.1
  set C_out := Fz.L * ((2 * CL.CA + CQ) * C_col) * Cexp1
  set C_bdry := Fz.L * (CL.CA * (2 + CstepL + CstepR) * M_b) * Cexp2
  have hCout0 : 0 ≤ C_out := by have := Fz.L_pos; positivity
  have hCbdry0 : 0 ≤ C_bdry := by have := Fz.L_pos; positivity
  set C0 := max (C_out + C_bdry) (C_L + C_R)
  have hηL := CL.consts_pos.2.1
  have hηR := CR.consts_pos.2.1
  have hη_eq : CR.η = CL.η := hM.2.2.2.1
  have hδ_eq : CR.δ0 = CL.δ0 := hM.2.2.2.2.1
  have hh0_pos : 0 < min (min (min h_col h_norm) (min h_kap h_lab))
      (min (min h_fold (min (asmH0 CL) (min (winH1 CR) CR.softH2)))
        (min (min 1 (CL.η / 8)) (1 / (4 * (Cc + 1))))) := by
    have hasm : 0 < asmH0 CL := asmH0_pos CL
    have hwR : 0 < winH1 CR := winH1_pos CR
    have hsR : 0 < CR.softH2 := CR.softH2_pos
    exact lt_min (lt_min (lt_min hhcol0 hhnorm0) (lt_min hhkap0 hhlab0))
      (lt_min (lt_min hhfold0 (lt_min hasm (lt_min hwR hsR)))
        (lt_min (lt_min one_pos (by positivity)) (by positivity)))
  refine ⟨C0, CL.CA,
    min (min (min h_col h_norm) (min h_kap h_lab))
      (min (min h_fold (min (asmH0 CL) (min (winH1 CR) CR.softH2)))
        (min (min 1 (CL.η / 8)) (1 / (4 * (Cc + 1))))),
    le_max_of_le_left (add_nonneg hCout0 hCbdry0), hCA0, hh0_pos, ?_⟩
  intro p hp N hN hstep Xs Um hE S hS r hr
  have hN1 : CL.N0 ≤ N := (le_max_left _ _).trans hN
  have hN2 : CR.N0 ≤ N := (le_max_right _ _).trans hN
  have hh : 0 < Fz.step N := SoftEdgeChart.step_pos (F := Fz) N
  have hL : Fz.step N * ((N : ℝ) + 1) = Fz.L := step_mul_succ Fz N
  have hA := hstep.trans (min_le_left _ _)
  have hB := hstep.trans (min_le_right _ _)
  have s_col : Fz.step N ≤ h_col := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_norm : Fz.step N ≤ h_norm := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s_kap : Fz.step N ≤ h_kap := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s_lab : Fz.step N ≤ h_lab := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have s_fold : Fz.step N ≤ h_fold := hB.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s_asm : Fz.step N ≤ asmH0 CL := hB.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s_winR : Fz.step N ≤ winH1 CR := hB.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have s_softR : Fz.step N ≤ CR.softH2 := hB.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have s_one : Fz.step N ≤ 1 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s_η8 : Fz.step N ≤ CL.η / 8 := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have s_cc : Fz.step N ≤ 1 / (4 * (Cc + 1)) := hB.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha_le : ∀ k : S, CL.aOf p (Xs k) N ≤ 1 := fun k => by
    have hlab := Hlab p hp N hN s_lab Xs Um hE k.1 (hS k.1 k.2)
    have hεh : Fz.step N ^ m ≤ Fz.step N := pow_le_of_le_one hh.le s_one (by omega)
    have hlab' : |CL.aOf p (Xs k) N + (((k.1 : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 4 := by
      refine hlab.trans ?_
      have h1 : Cc * Fz.step N ^ m ≤ Cc * Fz.step N := mul_le_mul_of_nonneg_left hεh hCc0
      have h2 : Cc * Fz.step N ≤ Cc * (1 / (4 * (Cc + 1))) := mul_le_mul_of_nonneg_left s_cc hCc0
      have h3 : Cc * (1 / (4 * (Cc + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCc0]
      linarith only [h1, h2, h3]
    have hk0 : (0 : ℝ) ≤ ((k.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [(abs_le.mp hlab').2, hk0]
  have hr_win : ∀ k : S, ((r : ℕ) : ℤ) ∈ softWindow CL p (Xs k) N := fun k =>
    (Hfold p hp (Xs k) (hS k.1 k.2) N hN1 s_fold (ha_le k) ((r : ℕ) : ℤ) hr).1
  set n1 : ℤ := ⌊(CL.uc p - CL.η / 2) / Fz.step N - 1 / 2⌋
  set n4 : ℤ := ⌈(CL.uc p + CL.η / 2) / Fz.step N - 1 / 2⌉
  have hucR : CR.uc p = Fz.L - CL.uc p := hM.1 p hp
  have hn4_mir : (N : ℤ) - n4 = ⌊(CR.uc p - CR.η / 2) / (mirrorFamily Fz).step N - 1 / 2⌋ := by
    rw [floor_mirror N (Fz.step N) (CL.uc p) CL.η Fz.L hh hL, hucR, hη_eq]; rfl
  have hu_n1_le : uNode (Fz.step N) n1 ≤ CL.uc p - CL.η / 2 := by
    have hfl : (n1 : ℝ) ≤ (CL.uc p - CL.η / 2) / Fz.step N - 1 / 2 := Int.floor_le _
    unfold uNode
    have heq : ((CL.uc p - CL.η / 2) / Fz.step N - 1 / 2 + 1 / 2) * Fz.step N = CL.uc p - CL.η / 2 := by
      field_simp; ring
    rw [← heq]; exact mul_le_mul_of_nonneg_right (by linarith only [hfl]) hh.le
  have hu_n1_gt : CL.uc p - CL.η / 2 < uNode (Fz.step N) (n1 + 1) := by
    have hfl : (CL.uc p - CL.η / 2) / Fz.step N - 1 / 2 < (n1 : ℝ) + 1 := Int.lt_floor_add_one _
    unfold uNode; push_cast
    have heq : ((CL.uc p - CL.η / 2) / Fz.step N - 1 / 2 + 1 / 2) * Fz.step N = CL.uc p - CL.η / 2 := by
      field_simp; ring
    rw [← heq]; exact mul_lt_mul_of_pos_right (by linarith only [hfl]) hh
  have hu_n4_ge : CL.uc p + CL.η / 2 ≤ uNode (Fz.step N) n4 := by
    have hcl : (CL.uc p + CL.η / 2) / Fz.step N - 1 / 2 ≤ (n4 : ℝ) := Int.le_ceil _
    unfold uNode
    have heq : ((CL.uc p + CL.η / 2) / Fz.step N - 1 / 2 + 1 / 2) * Fz.step N = CL.uc p + CL.η / 2 := by
      field_simp; ring
    rw [← heq]; exact mul_le_mul_of_nonneg_right (by linarith only [hcl]) hh.le
  have hu_n4_lt : uNode (Fz.step N) (n4 - 1) < CL.uc p + CL.η / 2 := by
    have hcl : (n4 : ℝ) - 1 < (CL.uc p + CL.η / 2) / Fz.step N - 1 / 2 := by
      have := Int.ceil_lt_add_one ((CL.uc p + CL.η / 2) / Fz.step N - 1 / 2); linarith
    unfold uNode; push_cast
    have heq : ((CL.uc p + CL.η / 2) / Fz.step N - 1 / 2 + 1 / 2) * Fz.step N = CL.uc p + CL.η / 2 := by
      field_simp; ring
    rw [← heq]; exact mul_lt_mul_of_pos_right (by linarith only [hcl]) hh
  have hn1_ge0 : 0 ≤ n1 := by
    have huc_in := CL.ucη_in p hp
    have hu_n1_lo : CL.uc p - CL.η / 2 - Fz.step N < uNode (Fz.step N) n1 := by
      have : uNode (Fz.step N) (n1 + 1) = uNode (Fz.step N) n1 + Fz.step N := by unfold uNode; push_cast; ring
      linarith only [hu_n1_gt, this]
    have hpos : 0 < uNode (Fz.step N) n1 := by linarith only [hu_n1_lo, huc_in.1, s_η8, hηL]
    have h1 : (0 : ℝ) < ((n1 : ℝ) + 1 / 2) * Fz.step N := by simpa [uNode] using hpos
    have h2 : (-1 : ℝ) < (n1 : ℝ) := by nlinarith only [h1, hh]
    have h3 : (-1 : ℤ) < n1 := by exact_mod_cast h2
    omega
  have hn4_leN : n4 ≤ (N : ℤ) := by
    have huc_in := CL.ucη_in p hp
    have hu_n4_hi : uNode (Fz.step N) n4 < CL.uc p + CL.η / 2 + Fz.step N := by
      have : uNode (Fz.step N) n4 = uNode (Fz.step N) (n4 - 1) + Fz.step N := by unfold uNode; push_cast; ring
      linarith only [hu_n4_lt, this]
    have hltL : uNode (Fz.step N) n4 < Fz.L := by linarith only [hu_n4_hi, huc_in.2, s_η8, hηL]
    have h1 : ((n4 : ℝ) + 1 / 2) * Fz.step N < ((N : ℝ) + 1) * Fz.step N := by
      unfold uNode at hltL; linarith only [hltL, hL]
    have h2 : (n4 : ℝ) < (N : ℝ) + 1 := by nlinarith only [h1, hh]
    exact Int.lt_add_one_iff.mp (by exact_mod_cast h2)
  have hL_lt : n1 + 1 < ((r : ℕ) : ℤ) := by
    have hu_n1_step : uNode (Fz.step N) (n1 + 1) = uNode (Fz.step N) n1 + Fz.step N := by unfold uNode; push_cast; ring
    have hr_lo : CL.uc p - Fz.step N / 2 ≤ uNode (Fz.step N) ((r : ℕ) : ℤ) := by linarith only [(abs_le.mp hr).1]
    have hlt : uNode (Fz.step N) (n1 + 1) < uNode (Fz.step N) ((r : ℕ) : ℤ) := by
      linarith only [hu_n1_le, hu_n1_step, hr_lo, s_η8, hηL]
    unfold uNode at hlt
    have hlt' : ((n1 + 1 : ℤ) : ℝ) < (((r : ℕ) : ℤ) : ℝ) := by nlinarith only [hlt, hh]
    exact_mod_cast hlt'
  have hR_lt : ((r : ℕ) : ℤ) + 1 < n4 - 1 := by
    have hu_n4_step : uNode (Fz.step N) n4 = uNode (Fz.step N) (n4 - 1) + Fz.step N := by unfold uNode; push_cast; ring
    have hr_hi : uNode (Fz.step N) ((r : ℕ) : ℤ) ≤ CL.uc p + Fz.step N / 2 := by linarith only [(abs_le.mp hr).2]
    have hr1_eq : uNode (Fz.step N) (((r : ℕ) : ℤ) + 1) = uNode (Fz.step N) ((r : ℕ) : ℤ) + Fz.step N := by
      unfold uNode; push_cast; ring
    have hlt : uNode (Fz.step N) (((r : ℕ) : ℤ) + 1) < uNode (Fz.step N) (n4 - 1) := by
      linarith only [hu_n4_ge, hu_n4_step, hr_hi, hr1_eq, s_η8, hηL]
    unfold uNode at hlt
    have hlt' : ((((r : ℕ) : ℤ) + 1 : ℤ) : ℝ) < ((n4 - 1 : ℤ) : ℝ) := by nlinarith only [hlt, hh]
    exact_mod_cast hlt'
  intro G
  let sL : S → ℝ := fun k => CL.lamL p (Xs k) N / kappaBal (CL.aOf p (Xs k) N) / softNorm CL CR p (Xs k) N
  let sR : S → ℝ := fun k => softKappa CL CR p (Xs k) N * CR.lamL p (Xs k) N /
    kappaBal (CR.aOf p (Xs k) N) / softNorm CL CR p (Xs k) N
  let fL : S → ℤ → ℝ := fun k n => sL k * (CL.chain p (Xs k) N).phi (Fz.step N) 0 2 n
  let fR : S → ℤ → ℝ := fun k n => sR k * (CR.chain p (Xs k) N).phi (Fz.step N) 0 2 ((N : ℤ) - n)
  have hG_col : ∀ i : Fin (N + 1), ∀ k : S, n1 + 1 ≤ (i : ℤ) → (i : ℤ) ≤ n4 - 1 →
      G i k = if (i : ℤ) ≤ ((r : ℕ) : ℤ) then fL k (i : ℤ) else fR k (i : ℤ) := by
    intro i k hi1 hi2
    show softColAt CL CR p (Xs k) N ((r : ℕ) : ℤ) (i : ℤ) = _
    unfold softColAt glueVecAt
    by_cases hir : (i : ℤ) ≤ ((r : ℕ) : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hir h), ite_eq_left_iff.mpr (fun h => absurd hir h)]
      have hu_gt : CL.uc p - CL.η / 2 < uNode (Fz.step N) (i : ℤ) :=
        lt_of_lt_of_le hu_n1_gt (SoftEdgeChart.uNode_mono_le hh.le hi1)
      have hψ : CL.psiHatL p (Xs k) N (i : ℤ) =
          CL.lamL p (Xs k) N * ((CL.chain p (Xs k) N).phi (Fz.step N) 0 2 (i : ℤ) / kappaBal (CL.aOf p (Xs k) N)) := by
        unfold SoftEdgeChart.psiHatL
        exact ite_eq_right_iff.mpr (fun h => absurd hu_gt (not_lt.mpr h))
      change CL.psiHatL p (Xs k) N (i : ℤ) / softNorm CL CR p (Xs k) N = fL k (i : ℤ)
      rw [hψ]; simp only [fL, sL]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hir), ite_eq_right_iff.mpr (fun h => absurd h hir)]
      have hu_lt : uNode (Fz.step N) (i : ℤ) < CL.uc p + CL.η / 2 :=
        lt_of_le_of_lt (SoftEdgeChart.uNode_mono_le hh.le hi2) hu_n4_lt
      have hu_mir : CR.uc p - CR.η / 2 < uNode ((mirrorFamily Fz).step N) ((N : ℤ) - (i : ℤ)) := by
        have hm_eq : uNode ((mirrorFamily Fz).step N) ((N : ℤ) - (i : ℤ)) = Fz.L - uNode (Fz.step N) (i : ℤ) := by
          unfold uNode; change (((N : ℤ) - (i : ℤ) : ℤ) + 1 / 2) * Fz.step N = Fz.L - (((i : ℤ) : ℝ) + 1 / 2) * Fz.step N
          push_cast; linarith only [hL]
        rw [hm_eq, hucR, hη_eq]; linarith only [hu_lt]
      have hψ : softSeqR CR p (Xs k) N (i : ℤ) =
          CR.lamL p (Xs k) N * ((CR.chain p (Xs k) N).phi (Fz.step N) 0 2 ((N : ℤ) - (i : ℤ)) /
            kappaBal (CR.aOf p (Xs k) N)) := by
        unfold softSeqR SoftEdgeChart.psiHatL
        exact ite_eq_right_iff.mpr (fun h => absurd hu_mir (not_lt.mpr h))
      change softKappa CL CR p (Xs k) N * softSeqR CR p (Xs k) N (i : ℤ) / softNorm CL CR p (Xs k) N = fR k (i : ℤ)
      rw [hψ]; simp only [fR, sR]; ring
  have hseam_eq : ∀ n : ℤ, n1 + 1 ≤ n → n ≤ n4 - 1 → ∀ k : S,
      fL k n - fR k n = softSeamD CL CR p (Xs k) N n := by
    intro n hn1 hn2 k
    have hu_gt : CL.uc p - CL.η / 2 < uNode (Fz.step N) n :=
      lt_of_lt_of_le hu_n1_gt (SoftEdgeChart.uNode_mono_le hh.le hn1)
    have hu_lt : uNode (Fz.step N) n < CL.uc p + CL.η / 2 :=
      lt_of_le_of_lt (SoftEdgeChart.uNode_mono_le hh.le hn2) hu_n4_lt
    have hu_mir : CR.uc p - CR.η / 2 < uNode ((mirrorFamily Fz).step N) ((N : ℤ) - n) := by
      have hm_eq : uNode ((mirrorFamily Fz).step N) ((N : ℤ) - n) = Fz.L - uNode (Fz.step N) n := by
        unfold uNode; change (((N : ℤ) - n : ℤ) + 1 / 2) * Fz.step N = Fz.L - ((n : ℝ) + 1 / 2) * Fz.step N
        push_cast; linarith only [hL]
      rw [hm_eq, hucR, hη_eq]; linarith only [hu_lt]
    have hψL : CL.psiHatL p (Xs k) N n =
        CL.lamL p (Xs k) N * ((CL.chain p (Xs k) N).phi (Fz.step N) 0 2 n / kappaBal (CL.aOf p (Xs k) N)) := by
      unfold SoftEdgeChart.psiHatL; exact ite_eq_right_iff.mpr (fun h => absurd hu_gt (not_lt.mpr h))
    have hψR : softSeqR CR p (Xs k) N n =
        CR.lamL p (Xs k) N * ((CR.chain p (Xs k) N).phi (Fz.step N) 0 2 ((N : ℤ) - n) /
          kappaBal (CR.aOf p (Xs k) N)) := by
      unfold softSeqR SoftEdgeChart.psiHatL; exact ite_eq_right_iff.mpr (fun h => absurd hu_mir (not_lt.mpr h))
    unfold softSeamD; rw [hψL, hψR]; simp only [fL, fR, sL, sR]; ring
  have hdec := soft_collar_decomp (F := Fz) (μ := p) (N := N) (fun k : S => Xs k) r n1 n4
    hn1_ge0 hL_lt hR_lt hn4_leN fL fR G hG_col
  dsimp only at hdec
  set G_out : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
    if n1 + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ n4 - 1 then 0 else G i k
  set R_out : Matrix (Fin (N + 1)) S ℝ := Fz.jacobiMat p N * G_out - G_out * Matrix.diagonal (fun k : S => Xs k)
  set R_L : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
    if n1 + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ ((r : ℕ) : ℤ) then Lop (Fz.bondA p N) (Fz.diagQ p N (Xs k)) (fL k) (i : ℤ) else 0
  set R_R : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
    if ((r : ℕ) : ℤ) + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ n4 - 1 then Lop (Fz.bondA p N) (Fz.diagQ p N (Xs k)) (fR k) (i : ℤ) else 0
  set R_bdry : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
    (if (i : ℤ) = n1 then Fz.bondA p N n1 * fL k (n1 + 1) else 0) +
    (if (i : ℤ) = n1 + 1 then -Fz.bondA p N n1 * fL k n1 else 0) +
    (if (i : ℤ) = n4 - 1 then -Fz.bondA p N (n4 - 1) * fR k n4 else 0) +
    (if (i : ℤ) = n4 then Fz.bondA p N (n4 - 1) * fR k (n4 - 1) else 0)
  -- Bound 1: `‖R_out‖ ≤ C_out * h^{m+1}`
  have hGout_bd : ∀ i : Fin (N + 1), ∀ k : S, |G_out i k| ≤ C_col * Real.exp (-c_col / Fz.step N) := by
    intro i k
    simp only [G_out, Matrix.of_apply]
    by_cases hmem : n1 + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ n4 - 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), abs_zero]; positivity
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)]
      have hfar : CL.η / 2 ≤ |uNode (Fz.step N) (i : ℤ) - CL.uc p| := by
        rcases not_and_or.mp hmem with h1 | h2
        · have hi_le : (i : ℤ) ≤ n1 := by omega
          have hu : uNode (Fz.step N) (i : ℤ) ≤ CL.uc p - CL.η / 2 :=
            (SoftEdgeChart.uNode_mono_le hh.le hi_le).trans hu_n1_le
          rw [abs_of_nonpos (by linarith only [hu, hηL])]; linarith only [hu]
        · have hi_ge : n4 ≤ (i : ℤ) := by omega
          have hu : CL.uc p + CL.η / 2 ≤ uNode (Fz.step N) (i : ℤ) :=
            hu_n4_ge.trans (SoftEdgeChart.uNode_mono_le hh.le hi_ge)
          rw [abs_of_nonneg (by linarith only [hu, hηL])]; linarith only [hu]
      have hi_rows : ((i : ℕ) : ℤ) ∈ rowsOf N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hi_nwin : ((i : ℕ) : ℤ) ∉ softWindow CL p (Xs k) N := fun hw => by
        have hloc := soft_win_loc CL hp (hS k.1 k.2) s_asm hw
        exact absurd hloc (not_lt.mpr (by linarith only [hfar, hηL]))
      have hiff := soft_split_agree CL hp (hS k.1 k.2) s_asm (hr_win k) hi_rows hi_nwin
      have hG_eq : G i k = softVec CL CR p (Xs k) N (i : ℤ) := by
        show softColAt CL CR p (Xs k) N ((r : ℕ) : ℤ) (i : ℤ) = softVec CL CR p (Xs k) N (i : ℤ)
        unfold softColAt softVec glueVecAt glueVec
        by_cases hir : (i : ℤ) ≤ ((r : ℕ) : ℤ)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hir h), ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hir) h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hir),
              ite_eq_right_iff.mpr (fun h => absurd h (mt hiff.mpr hir))]
      rw [hG_eq]
      have h1 := (Hcol p hp (Xs k) (hS k.1 k.2) N hN s_col (ha_le k)).1 Xs Um hE k.1 rfl (i : ℤ) hi_rows hfar
      linarith only [h1, abs_nonneg (eigVec Um k.1 (i : ℤ))]
  have hRout_bd : ‖R_out‖ ≤ C_out * Fz.step N ^ (m + 1) := by
    have hent : ∀ i : Fin (N + 1), ∀ k : S,
        |R_out i k| ≤ (2 * CL.CA + CQ) * C_col * Real.exp (-c_col / Fz.step N) := by
      intro i k
      dsimp only [R_out]
      rw [jacobiMat_mul_sub_diag_apply]
      have ha1 : |Fz.bondA p N (i : ℤ)| ≤ CL.CA := by
        rw [abs_of_nonneg (by unfold SymbolFamily.bondA; split_ifs <;> positivity)]
        exact CL.bondA_le p hp N hN1 (i : ℤ)
      have ha2 : |Fz.bondA p N ((i : ℤ) - 1)| ≤ CL.CA := by
        rw [abs_of_nonneg (by unfold SymbolFamily.bondA; split_ifs <;> positivity)]
        exact CL.bondA_le p hp N hN1 ((i : ℤ) - 1)
      have hq : |Fz.diagQ p N (Xs k) (i : ℤ)| ≤ CQ := HQ p hp N s_one (Xs k) (hS k.1 k.2) i
      set E := C_col * Real.exp (-c_col / Fz.step N)
      have hg0 : |if hn : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) then G_out ⟨((i : ℤ)).toNat, by omega⟩ k else 0| ≤ E := by
        split_ifs
        · exact hGout_bd _ k
        · rw [abs_zero]; positivity
      have hg1 : |if hn : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then G_out ⟨((i : ℤ) + 1).toNat, by omega⟩ k else 0| ≤ E := by
        split_ifs
        · exact hGout_bd _ k
        · rw [abs_zero]; positivity
      have hg2 : |if hn : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then G_out ⟨((i : ℤ) - 1).toNat, by omega⟩ k else 0| ≤ E := by
        split_ifs
        · exact hGout_bd _ k
        · rw [abs_zero]; positivity
      have h1 := mul_le_mul ha1 hg1 (abs_nonneg _) hCA0
      have h2 := mul_le_mul ha2 hg2 (abs_nonneg _) hCA0
      have h3 := mul_le_mul hq hg0 (abs_nonneg _) hCQ0
      have htri1 := abs_sub
        (Fz.bondA p N (i : ℤ) * (if hn : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then G_out ⟨((i : ℤ) + 1).toNat, by omega⟩ k else 0) +
          Fz.bondA p N ((i : ℤ) - 1) * (if hn : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then G_out ⟨((i : ℤ) - 1).toNat, by omega⟩ k else 0))
        (Fz.diagQ p N (Xs k) (i : ℤ) * (if hn : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) then G_out ⟨((i : ℤ)).toNat, by omega⟩ k else 0))
      have htri2 := abs_add_le
        (Fz.bondA p N (i : ℤ) * (if hn : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then G_out ⟨((i : ℤ) + 1).toNat, by omega⟩ k else 0))
        (Fz.bondA p N ((i : ℤ) - 1) * (if hn : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then G_out ⟨((i : ℤ) - 1).toNat, by omega⟩ k else 0))
      rw [abs_mul, abs_mul] at htri2
      rw [abs_mul (Fz.diagQ _ _ _ _)] at htri1
      unfold Lop; dsimp only [E] at h1 h2 h3
      linarith only [htri1, htri2, h1, h2, h3]
    have hM0 : 0 ≤ (2 * CL.CA + CQ) * C_col * Real.exp (-c_col / Fz.step N) := by positivity
    have hN1_eq : ((N : ℝ) + 1) = Fz.L / Fz.step N := by rw [eq_div_iff hh.ne']; linarith only [hL]
    calc ‖R_out‖ ≤ ((N : ℝ) + 1) * ((2 * CL.CA + CQ) * C_col * Real.exp (-c_col / Fz.step N)) :=
          opNorm_le_of_entry_le R_out hM0 hent
      _ = Fz.L * ((2 * CL.CA + CQ) * C_col) * (Real.exp (-c_col / Fz.step N) / Fz.step N) := by
          rw [hN1_eq]; ring
      _ ≤ Fz.L * ((2 * CL.CA + CQ) * C_col) * (Cexp1 * Fz.step N ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (Hexp1 (Fz.step N) hh) (by have := Fz.L_pos; positivity)
      _ = C_out * Fz.step N ^ (m + 1) := by ring
  -- Bound 2: `‖R_L‖ ≤ C_L * h^{m+1} * ‖G‖`
  have hRL_bd : ‖R_L‖ ≤ C_L * Fz.step N ^ (m + 1) * ‖G‖ := by
    have hj1L : ∀ k : S, (CL.chain p (Xs k) N).jj 1 ≤ n1 + 1 := fun k => by
      have := (ext_left_row CL hp (hS k.1 k.2) hN1 (by linarith only [s_η8, hηL]) (j := n1) rfl).2.2.1
      omega
    have hNRL : ∀ k : S, ((r : ℕ) : ℤ) < (CL.chain p (Xs k) N).NR := fun k => by
      have hr1_le : uNode (Fz.step N) (((r : ℕ) : ℤ) + 1) ≤ CL.uc p + CL.η / 2 := by
        have hstep1 : uNode (Fz.step N) (((r : ℕ) : ℤ) + 1) = uNode (Fz.step N) ((r : ℕ) : ℤ) + Fz.step N := by
          unfold uNode; push_cast; ring
        linarith only [hstep1, (abs_le.mp hr).2, s_η8, hηL]
      have hle := row_le_chainNR CL hp (hS k.1 k.2) hN1 (k := ((r : ℕ) : ℤ) + 1) (by linarith only [hr1_le, hηL])
      omega
    have hcolL : ∀ n : ℤ, n1 + 1 ≤ n → n ≤ ((r : ℕ) : ℤ) → |uNode (Fz.step N) n - CL.uc p| ≤ 2 * CL.η := by
      intro n hn1 hn2
      have hlo : CL.uc p - CL.η / 2 < uNode (Fz.step N) n :=
        lt_of_lt_of_le hu_n1_gt (SoftEdgeChart.uNode_mono_le hh.le hn1)
      have hhi : uNode (Fz.step N) n ≤ CL.uc p + Fz.step N / 2 :=
        (SoftEdgeChart.uNode_mono_le hh.le hn2).trans (by linarith only [(abs_le.mp hr).2])
      rw [abs_le]; constructor <;> linarith only [hlo, hhi, s_η8, hηL]
    refine H_L p hp N hN1 s_one S (fun k => Xs k) (fun k => hS k.1 k.2) (n1 + 1) ((r : ℕ) : ℤ)
      (by omega) hL_lt (by omega) hj1L hNRL hcolL sL G R_L ?_ ?_
    · intro i k hi1 hi2
      rw [hG_col i k hi1 (by omega), ite_eq_left_iff.mpr (fun h => absurd hi2 h)]
    · intro i k
      simp only [R_L, Matrix.of_apply]
      by_cases hmem : n1 + 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ ((r : ℕ) : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), ite_eq_left_iff.mpr (fun h => absurd hmem h)]
        exact Lop_const_mul _ _ _ (sL k) (i : ℤ)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem), ite_eq_right_iff.mpr (fun h => absurd h hmem)]
  -- Bound 3: `‖R_R‖ ≤ C_R * h^{m+1} * ‖G‖`
  have hRR_bd : ‖R_R‖ ≤ C_R * Fz.step N ^ (m + 1) * ‖G‖ := by
    have hX' : ∀ k : S, |Xs k - (mirrorFamily Fz).bandHi p| ≤ CR.δ0 := fun k => by
      rw [bandHi_mirror, hδ_eq]; exact hS k.1 k.2
    have hj1R : ∀ k : S, (CR.chain p (Xs k) N).jj 1 ≤ (N : ℤ) - (n4 - 1) := fun k => by
      have h1 := (ext_left_row CR hp (hX' k) hN2 (by show Fz.step N ≤ CR.η / 2; rw [hη_eq]; linarith only [s_η8, hηL])
        (j := (N : ℤ) - n4) hn4_mir).2.2.1
      omega
    have hNRR : ∀ k : S, (N : ℤ) - (((r : ℕ) : ℤ) + 1) < (CR.chain p (Xs k) N).NR := fun k => by
      have hm_eq : uNode ((mirrorFamily Fz).step N) ((N : ℤ) - ((r : ℕ) : ℤ)) =
          Fz.L - uNode (Fz.step N) ((r : ℕ) : ℤ) := by
        unfold uNode; change (((N : ℤ) - ((r : ℕ) : ℤ) : ℤ) + 1 / 2) * Fz.step N =
          Fz.L - ((((r : ℕ) : ℤ) : ℝ) + 1 / 2) * Fz.step N
        push_cast; linarith only [hL]
      have hle_u : uNode ((mirrorFamily Fz).step N) ((N : ℤ) - ((r : ℕ) : ℤ)) ≤ CR.uc p + CR.η / 2 := by
        rw [hm_eq, hucR, hη_eq]; linarith only [(abs_le.mp hr).1, s_η8, hηL]
      have hle := row_le_chainNR CR hp (hX' k) hN2 (k := (N : ℤ) - ((r : ℕ) : ℤ)) (by linarith only [hle_u, hηR])
      omega
    have hcolR : ∀ n : ℤ, (N : ℤ) - (n4 - 1) ≤ n → n ≤ (N : ℤ) - (((r : ℕ) : ℤ) + 1) →
        |uNode ((mirrorFamily Fz).step N) n - CR.uc p| ≤ 2 * CR.η := by
      intro n hn1 hn2
      have hm_eq : uNode ((mirrorFamily Fz).step N) n = Fz.L - uNode (Fz.step N) ((N : ℤ) - n) := by
        unfold uNode; change ((n : ℝ) + 1 / 2) * Fz.step N = Fz.L - ((((N : ℤ) - n : ℤ) : ℝ) + 1 / 2) * Fz.step N
        push_cast; linarith only [hL]
      have hlo : CL.uc p - Fz.step N / 2 ≤ uNode (Fz.step N) ((N : ℤ) - n) :=
        (show CL.uc p - Fz.step N / 2 ≤ uNode (Fz.step N) ((r : ℕ) : ℤ) by linarith only [(abs_le.mp hr).1]).trans
          (SoftEdgeChart.uNode_mono_le hh.le (by omega))
      have hhi : uNode (Fz.step N) ((N : ℤ) - n) < CL.uc p + CL.η / 2 :=
        lt_of_le_of_lt (SoftEdgeChart.uNode_mono_le hh.le (by omega)) hu_n4_lt
      rw [hm_eq, hucR, hη_eq, abs_le]; constructor <;> linarith only [hlo, hhi, s_η8, hηL]
    let Grev : Matrix (Fin (N + 1)) S ℝ := G.submatrix Fin.rev id
    let Rrev : Matrix (Fin (N + 1)) S ℝ := R_R.submatrix Fin.rev id
    have hGrev_norm : ‖Grev‖ = ‖G‖ := norm_submatrix_equiv G Fin.revPerm (Equiv.refl S)
    have hRrev_norm : ‖Rrev‖ = ‖R_R‖ := norm_submatrix_equiv R_R Fin.revPerm (Equiv.refl S)
    have hrev_val : ∀ i : Fin (N + 1), ((Fin.rev i : ℕ) : ℤ) = (N : ℤ) - (i : ℤ) := fun i => by
      simp only [Fin.val_rev]; omega
    have hRrev_le : ‖Rrev‖ ≤ C_R * (mirrorFamily Fz).step N ^ (m + 1) * ‖Grev‖ := by
      refine H_R p hp N hN2 s_one S (fun k => Xs k) hX' ((N : ℤ) - (n4 - 1)) ((N : ℤ) - (((r : ℕ) : ℤ) + 1))
        (by omega) (by omega) (by omega) hj1R hNRR hcolR sR Grev Rrev ?_ ?_
      · intro i k hi1 hi2
        simp only [Grev, Matrix.submatrix_apply, id_eq]
        rw [hG_col (Fin.rev i) k (by rw [hrev_val]; omega) (by rw [hrev_val]; omega),
            ite_eq_right_iff.mpr (fun h => by rw [hrev_val] at h; omega)]
        simp only [fR, hrev_val]
        have heq : (N : ℤ) - ((N : ℤ) - (i : ℤ)) = (i : ℤ) := by ring
        rw [heq]; rfl
      · intro i k
        simp only [Rrev, R_R, Matrix.submatrix_apply, id_eq, Matrix.of_apply, hrev_val]
        by_cases hmem : (N : ℤ) - (n4 - 1) ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) - (((r : ℕ) : ℤ) + 1)
        · rw [ite_eq_left_iff.mpr (fun h => absurd (show ((r : ℕ) : ℤ) + 1 ≤ (N : ℤ) - (i : ℤ) ∧ (N : ℤ) - (i : ℤ) ≤ n4 - 1 by omega) h),
              ite_eq_left_iff.mpr (fun h => absurd hmem h)]
          rw [show Lop (Fz.bondA p N) (Fz.diagQ p N (Xs k)) (fR k) ((N : ℤ) - (i : ℤ)) =
                sR k * Lop (Fz.bondA p N) (Fz.diagQ p N (Xs k))
                  (fun n => (CR.chain p (Xs k) N).phi (Fz.step N) 0 2 ((N : ℤ) - n)) ((N : ℤ) - (i : ℤ)) from
                Lop_const_mul _ _ _ (sR k) _]
          congr 1
          have hmir := Lop_mirror_seq (F := Fz) p N (Xs k) ((CR.chain p (Xs k) N).phi (Fz.step N) 0 2) ((N : ℤ) - (i : ℤ))
          have hsub : (N : ℤ) - ((N : ℤ) - (i : ℤ)) = (i : ℤ) := by ring
          rw [hsub] at hmir
          exact hmir
        · rw [ite_eq_right_iff.mpr (fun h => absurd (show (N : ℤ) - (n4 - 1) ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) - (((r : ℕ) : ℤ) + 1) by omega) hmem),
              ite_eq_right_iff.mpr (fun h => absurd h hmem)]
    rw [← hRrev_norm, ← hGrev_norm]; exact hRrev_le
  -- Bound 4: `‖R_bdry‖ ≤ C_bdry * h^{m+1}`
  have hRbdry_bd : ‖R_bdry‖ ≤ C_bdry * Fz.step N ^ (m + 1) := by
    have ha_n1 : |Fz.bondA p N n1| ≤ CL.CA := by
      rw [abs_of_nonneg (by unfold SymbolFamily.bondA; split_ifs <;> positivity)]
      exact CL.bondA_le p hp N hN1 n1
    have ha_n4 : |Fz.bondA p N (n4 - 1)| ≤ CL.CA := by
      rw [abs_of_nonneg (by unfold SymbolFamily.bondA; split_ifs <;> positivity)]
      exact CL.bondA_le p hp N hN1 (n4 - 1)
    have hent : ∀ i : Fin (N + 1), ∀ k : S,
        |R_bdry i k| ≤ CL.CA * (2 + CstepL + CstepR) * (M_b * Real.exp (-c_b / Fz.step N)) := by
      intro i k
      have hcolk := Hcol p hp (Xs k) (hS k.1 k.2) N hN s_col (ha_le k)
      have hX'k : |Xs k - (mirrorFamily Fz).bandHi p| ≤ CR.δ0 := by rw [bandHi_mirror, hδ_eq]; exact hS k.1 k.2
      obtain ⟨hL1, hL2, hR1, hR2⟩ := soft_bdry_col_bounds CL CR hf hM hCPiL0 hCPiR0 hcn0 hCk0
        hMb0 (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) (min_le_right _ _)
        hp hN1 hN2 s_one s_η8 s_winR s_softR (hS k.1 k.2)
        (Hnorm p hp N hN1 s_norm (Xs k) (hS k.1 k.2) (ha_le k))
        (Hkap p hp N hN1 s_kap (Xs k) (hS k.1 k.2) (ha_le k))
        hcolk.2.1 hcolk.2.2.1 hcolk.2.2.2
        (HregL p hp (Xs k) (hS k.1 k.2) N hN1).1
        (HregR p hp (Xs k) hX'k N hN2).1
      simp only [R_bdry, Matrix.of_apply]
      set Eb := M_b * Real.exp (-c_b / Fz.step N)
      have ht1 : |if (i : ℤ) = n1 then Fz.bondA p N n1 * fL k (n1 + 1) else 0| ≤ CL.CA * (CstepL * Eb) := by
        split_ifs
        · rw [abs_mul]; exact mul_le_mul ha_n1 hL2 (abs_nonneg _) hCA0
        · rw [abs_zero]; positivity
      have ht2 : |if (i : ℤ) = n1 + 1 then -Fz.bondA p N n1 * fL k n1 else 0| ≤ CL.CA * Eb := by
        split_ifs
        · rw [abs_mul, abs_neg]; exact mul_le_mul ha_n1 hL1 (abs_nonneg _) hCA0
        · rw [abs_zero]; positivity
      have ht3 : |if (i : ℤ) = n4 - 1 then -Fz.bondA p N (n4 - 1) * fR k n4 else 0| ≤ CL.CA * Eb := by
        split_ifs
        · rw [abs_mul, abs_neg]; exact mul_le_mul ha_n4 hR1 (abs_nonneg _) hCA0
        · rw [abs_zero]; positivity
      have ht4 : |if (i : ℤ) = n4 then Fz.bondA p N (n4 - 1) * fR k (n4 - 1) else 0| ≤ CL.CA * (CstepR * Eb) := by
        split_ifs
        · rw [abs_mul]; exact mul_le_mul ha_n4 hR2 (abs_nonneg _) hCA0
        · rw [abs_zero]; positivity
      have hsum1 := abs_add_le
        ((if (i : ℤ) = n1 then Fz.bondA p N n1 * fL k (n1 + 1) else 0) +
          (if (i : ℤ) = n1 + 1 then -Fz.bondA p N n1 * fL k n1 else 0) +
          (if (i : ℤ) = n4 - 1 then -Fz.bondA p N (n4 - 1) * fR k n4 else 0))
        (if (i : ℤ) = n4 then Fz.bondA p N (n4 - 1) * fR k (n4 - 1) else 0)
      have hsum2 := abs_add_le
        ((if (i : ℤ) = n1 then Fz.bondA p N n1 * fL k (n1 + 1) else 0) +
          (if (i : ℤ) = n1 + 1 then -Fz.bondA p N n1 * fL k n1 else 0))
        (if (i : ℤ) = n4 - 1 then -Fz.bondA p N (n4 - 1) * fR k n4 else 0)
      have hsum3 := abs_add_le
        (if (i : ℤ) = n1 then Fz.bondA p N n1 * fL k (n1 + 1) else 0)
        (if (i : ℤ) = n1 + 1 then -Fz.bondA p N n1 * fL k n1 else 0)
      linarith only [hsum1, hsum2, hsum3, ht1, ht2, ht3, ht4]
    have hM0 : 0 ≤ CL.CA * (2 + CstepL + CstepR) * (M_b * Real.exp (-c_b / Fz.step N)) := by positivity
    have hN1_eq : ((N : ℝ) + 1) = Fz.L / Fz.step N := by rw [eq_div_iff hh.ne']; linarith only [hL]
    calc ‖R_bdry‖ ≤ ((N : ℝ) + 1) * (CL.CA * (2 + CstepL + CstepR) * (M_b * Real.exp (-c_b / Fz.step N))) :=
          opNorm_le_of_entry_le R_bdry hM0 hent
      _ = Fz.L * (CL.CA * (2 + CstepL + CstepR) * M_b) * (Real.exp (-c_b / Fz.step N) / Fz.step N) := by
          rw [hN1_eq]; ring
      _ ≤ Fz.L * (CL.CA * (2 + CstepL + CstepR) * M_b) * (Cexp2 * Fz.step N ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (Hexp2 (Fz.step N) hh) (by have := Fz.L_pos; positivity)
      _ = C_bdry * Fz.step N ^ (m + 1) := by ring
  refine ⟨R_out + R_L + R_R + R_bdry, ?_, ?_, ?_⟩
  · rw [hdec]
    congr 1
    have hd0 : (fun k : S => fL k ((r : ℕ) : ℤ) - fR k ((r : ℕ) : ℤ)) =
        (fun k : S => softSeamD CL CR p (Xs k) N ((r : ℕ) : ℤ)) :=
      funext (hseam_eq ((r : ℕ) : ℤ) (by omega) (by omega))
    have hd1 : (fun k : S => fL k (((r : ℕ) : ℤ) + 1) - fR k (((r : ℕ) : ℤ) + 1)) =
        (fun k : S => softSeamD CL CR p (Xs k) N (((r : ℕ) : ℤ) + 1)) :=
      funext (hseam_eq (((r : ℕ) : ℤ) + 1) (by omega) (by omega))
    rw [hd0, hd1]
  · have htri : ‖R_out + R_L + R_R + R_bdry‖ ≤ ‖R_out‖ + ‖R_L‖ + ‖R_R‖ + ‖R_bdry‖ := by
      calc ‖R_out + R_L + R_R + R_bdry‖
          ≤ ‖R_out + R_L + R_R‖ + ‖R_bdry‖ := norm_add_le _ _
        _ ≤ (‖R_out + R_L‖ + ‖R_R‖) + ‖R_bdry‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ((‖R_out‖ + ‖R_L‖) + ‖R_R‖) + ‖R_bdry‖ := by gcongr; exact norm_add_le _ _
        _ = ‖R_out‖ + ‖R_L‖ + ‖R_R‖ + ‖R_bdry‖ := by ring
    have hpow0 : 0 ≤ Fz.step N ^ (m + 1) := pow_nonneg hh.le _
    have hG0 : 0 ≤ ‖G‖ := norm_nonneg G
    have h1 : (C_out + C_bdry) * Fz.step N ^ (m + 1) ≤ C0 * Fz.step N ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0
    have h2 : (C_L + C_R) * Fz.step N ^ (m + 1) * ‖G‖ ≤ C0 * Fz.step N ^ (m + 1) * ‖G‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow0) hG0
    linarith only [htri, hRout_bd, hRL_bd, hRR_bd, hRbdry_bd, h1, h2]
  · rw [abs_of_nonneg (by unfold SymbolFamily.bondA; split_ifs <;> positivity)]
    exact CL.bondA_le p hp N hN1 ((r : ℕ) : ℤ)

/-- **Paper J, Theorem B, Track B — Local residual for the lower soft block** (`thmB.tex`,
Section `sec:thb-proof`, *Local residual*, lower soft block).

Discharges the residual decomposition `hR`, the local residual bound
`‖R0‖ ≤ C0 h^{m+1} (1 + ‖G‖)`, and the splice bond bound `|a_r| ≤ Ca` of
`thb_seams_softLo_of_charts` (`ThbSoftSeamLo.lean`) by transporting `soft_local_residual`
for `negFamily Fz` through `residual_gauge` and `norm_gaugeCols`. -/
theorem softLo_local_residual {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ}
    {U V : ℝ → ℝ → ℝ}
    (CL : SoftEdgeChart (negFamily Fz) P m q U V (fun _ => 1))
    (CR : SoftEdgeChart (mirrorFamily (negFamily Fz)) P m q U V (fun _ => 1))
    {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    {r0 : ℕ} (hr0 : StdAssump (negFamily Fz) P (q / 2) r0)
    (hregL : SoftRowReg CL) (hregR : SoftRowReg CR) :
    ∃ C0 Ca h0 : ℝ, 0 ≤ C0 ∧ 0 ≤ Ca ∧ 0 < h0 ∧
      ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
        IsEigenSystem (Fz.jacobiMat p N) Xs Um →
      ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, |Xs k - Fz.bandLo p| ≤ CL.δ0) →
      ∀ (r : Fin N), |uNode (Fz.step N) ((r : ℕ) : ℤ) - CL.uc p| ≤ Fz.step N / 2 →
        let G : Matrix (Fin (N + 1)) S ℝ := Matrix.of fun i k =>
          (-1 : ℝ) ^ ((i : ℕ) : ℤ) * softColAt CL CR p (-Xs k) N ((r : ℕ) : ℤ) (i : ℤ)
        ∃ R0 : Matrix (Fin (N + 1)) S ℝ,
          Fz.jacobiMat p N * G - G * Matrix.diagonal (fun k : S => Xs k) =
            R0 + seamMat r (Fz.bondA p N ((r : ℕ) : ℤ))
              (fun k : S => softSeamDLo0 CL CR p (Xs k) N (r : ℕ))
              (fun k : S => softSeamDLo1 CL CR p (Xs k) N (r : ℕ)) ∧
          ‖R0‖ ≤ C0 * Fz.step N ^ (m + 1) * (1 + ‖G‖) ∧
          |Fz.bondA p N ((r : ℕ) : ℤ)| ≤ Ca := by
  obtain ⟨C0, Ca, h0, hC0, hCa, hh0, H⟩ := soft_local_residual CL CR hf hm hM hr0 hregL hregR
  refine ⟨C0, Ca, h0, hC0, hCa, hh0, ?_⟩
  intro p hp N hN hs Xs Um hE S hS r hr G
  have hS' : ∀ k ∈ revCols S, |negX Xs k - (negFamily Fz).bandHi p| ≤ CL.δ0 := fun k hk => by
    rw [near_neg]; exact hS _ (mem_revCols.1 hk)
  obtain ⟨R0', hR', hR0', ha'⟩ := H p hp N hN hs (negX Xs) (negU Um) hE.neg (revCols S) hS' r hr
  set G' : Matrix (Fin (N + 1)) (revCols S) ℝ := Matrix.of fun i k =>
    softColAt CL CR p (negX Xs k) N ((r : ℕ) : ℤ) (i : ℤ)
  have hG_eq : G' = gaugeCols G := by
    ext i k
    simp only [G', gaugeCols_apply, G, Matrix.of_apply, negX_revColEquiv, zpow_natCast]
    change softColAt CL CR p (-Xs (revColEquiv S k)) N ((r : ℕ) : ℤ) (i : ℤ) =
      gsg i.val * (gsg i.val * softColAt CL CR p (-Xs (revColEquiv S k)) N ((r : ℕ) : ℤ) (i : ℤ))
    rw [← mul_assoc, gsg_sq, one_mul]
  have hR_back := residual_gauge ((negFamily Fz).jacobiMat p N) G' R0' (fun k : revCols S => negX Xs k)
    (fun _ : Unit => r) (fun _ => Fz.bondA p N ((r : ℕ) : ℤ))
    (fun _ k => softSeamD CL CR p (negX Xs k) N ((r : ℕ) : ℤ))
    (fun _ k => softSeamD CL CR p (negX Xs k) N (((r : ℕ) : ℤ) + 1))
    (fun _ k => gsg r.val * softSeamD CL CR p (negX Xs (revColEquiv (revCols S) k)) N ((r : ℕ) : ℤ))
    (fun _ k => -(gsg r.val) * softSeamD CL CR p (negX Xs (revColEquiv (revCols S) k)) N (((r : ℕ) : ℤ) + 1))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by simpa [Fintype.sum_unique, negFamily_bondA] using hR')
  let eS : S ≃ revCols (revCols S) := Equiv.subtypeEquivRight (fun j => by simp [mem_revCols])
  let R0 : Matrix (Fin (N + 1)) S ℝ := (-gaugeCols R0').submatrix id eS
  have hG_back : (gaugeCols G').submatrix id eS = G := by
    ext i k
    rw [hG_eq]
    simp only [Matrix.submatrix_apply, id_eq, gaugeCols_apply]
    have hke : revColEquiv S (revColEquiv (revCols S) (eS k)) = k := by
      ext; simp [revColEquiv, eS]
    rw [hke, ← mul_assoc, gsg_sq, one_mul]
  have hnegConj' : negConj ((negFamily Fz).jacobiMat p N) = Fz.jacobiMat p N := by
    rw [jacobiMat_neg]
    ext i j
    simp only [negConj, Matrix.of_apply]
    have hi := gsg_sq i.val
    have hj := gsg_sq j.val
    have : -(gsg i.val * -(gsg i.val * Fz.jacobiMat p N i j * gsg j.val) * gsg j.val) =
        (gsg i.val * gsg i.val) * (gsg j.val * gsg j.val) * Fz.jacobiMat p N i j := by ring
    rw [this, hi, hj, one_mul, one_mul]
  refine ⟨R0, ?_, ?_, ?_⟩
  · ext i k
    have h := congrFun (congrFun hR_back i) (eS k)
    rw [hnegConj'] at h
    have h1 : ((Fz.jacobiMat p N * gaugeCols G') i (eS k)) = (Fz.jacobiMat p N * G) i k := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := congrFun (congrFun hG_back l) k
      simp only [Matrix.submatrix_apply, id_eq] at this
      rw [this]
    have h2 : (gaugeCols G' * Matrix.diagonal (fun k' : revCols (revCols S) => -negX Xs (revColEquiv (revCols S) k'))) i (eS k) =
        (G * Matrix.diagonal (fun k' : S => Xs k')) i k := by
      simp only [Matrix.mul_diagonal]
      have hGik := congrFun (congrFun hG_back i) k
      simp only [Matrix.submatrix_apply, id_eq] at hGik
      rw [hGik]
      have hXk : -negX Xs (revColEquiv (revCols S) (eS k)) = Xs k := by
        simp [negX, revColEquiv, eS]
      rw [hXk]
    simp only [Matrix.sub_apply, Matrix.add_apply, Fintype.sum_unique] at h ⊢
    rw [h1, h2] at h
    rw [h]
    simp only [R0, Matrix.submatrix_apply, id_eq, seamMat, Matrix.of_apply, softSeamDLo0, softSeamDLo1]
    have hXk : negX Xs (revColEquiv (revCols S) (eS k)) = -Xs k := by
      simp [negX, revColEquiv, eS]
    rw [hXk]
  · have hR0_norm : ‖R0‖ = ‖R0'‖ := by
      calc ‖R0‖ = ‖-gaugeCols R0'‖ := norm_submatrix_equiv (-gaugeCols R0') (Equiv.refl _) eS
        _ = ‖gaugeCols R0'‖ := norm_neg _
        _ = ‖R0'‖ := norm_gaugeCols R0'
    have hG_norm : ‖G'‖ = ‖G‖ := by rw [hG_eq, norm_gaugeCols]
    rw [hR0_norm, ← hG_norm]
    exact hR0'
  · simpa [negFamily_bondA] using ha'

end Headlines

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.soft_local_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.soft_local_residual

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softLo_local_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softLo_local_residual

end FormalResearch.JacobiEigenvectors.TheoremB

end
