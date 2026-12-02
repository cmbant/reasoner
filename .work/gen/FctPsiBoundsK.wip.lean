/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctTotSplit
public import FormalResearch.SignUncertainty.FctEJCE
public import FormalResearch.SignUncertainty.FctInnerEdgeK
public import FormalResearch.SignUncertainty.FctSplittingRest
public import FormalResearch.SignUncertainty.FctSplittingLogLog
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.FctLeftTailDerivK

/-!
# Splitting identities and edge-tail error bounds for `ctWwarp` (`fct:warp-asymp` (2)-(3))

For `K4 ≥ 1`, let `(L₁, α) = (fctWarpL1, fctWarpAlpha)` be the unconditional zero pair of
`h := fctWarpSolve_uncond hK4`, with `Nc := fctNc h`.
We split `normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c ξ` into:
* `warpMainDensity h ε c ξ`: the `Φ_c(iτ)/Nc` main piece keeping `Φ̂_c(1 - iτ)` inside;
* `warpMainNoRightDensity h ε c ξ`: the same piece with `Φ̂_c(1 - iτ)` replaced by `1`;
* `warpLeftTailDensity h ε c ξ`: the left-edge tail `fctLeftTail`;
* `warpRightTailDensity h ε c ξ`: the right-edge error `fctRightTail τ := Φ̂_c(1 - iτ) - 1`.

Main bounds proved here (all unconditional in `K4 ≥ 1`):
* `fctPhiHat_one_eq_one` and `fctRightTail_bounds`: `Φ̂_c(1) = 1`, `‖fctRightTail‖ ≤ C c⁻¹ min |τ| 1`,
  and `‖∂_τ^k fctRightTail‖ ≤ C c⁻¹` for `k = 1, 2`.
* `fctPsi_imag_small_bound` & `fctPsi_imag_large_bound`: near-zero and far bounds on `c K₀(iτ, ξ) Ψ_c(iτ)`.
* `warpRightTailDensity_bound`: `|warpRightTailDensity h ε c ξ| ≤ C c^{-4/3}` for all `ξ > 0`.
* `fctLeftTail_cubic_deriv_bounds` & `fctLeftTail_global_deriv_bounds`: `O(c⁻¹ |τ|^{3-k})` on
  `|τ| ≤ 1/8` and `O(c⁻¹ (1 + |τ|))` globally (`k = 0, 1, 2`).
* `warpLeftTailDensity_global_bound`: `|warpLeftTailDensity h ε c ξ| ≤ C c^{-3/2}` for all `ξ > 0`.

Class: proved (depending only on `K4 ≥ 1`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty
open FctMoment FctCompD CtOuter

/-! ### 1. Definitions -/

lemma dcomp_ctHG_EJK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ 1 ≤ c₀ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      EJ (fun τ : ℝ => (fctDcompAtK kind) K4 c ((fctWarpAlphaK kind) h ε c) ((τ : ℂ) * Complex.I) *
        (ctHGk kind) ε ((τ : ℂ) * Complex.I)) (-(5 / 2)) 10 1 M := by
  obtain ⟨Cz, cz, hz⟩ := (fctWarpZeroK_of_solve kind) h
  obtain ⟨B, c0D, hvdata⟩ := (fctDcomp_vdataK kind) hK4 ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).2⟩
  have hkm1 : kindEps kind (-1) := by cases kind <;> simp [kindEps]
  obtain ⟨v1, -, -, -, hvB1, -⟩ := hvdata (-1) (max c0D 1) hkm1 (le_max_left _ _)
  have hB0 : 0 ≤ B 0 := (norm_nonneg _).trans (by simpa using hvB1 0 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩)
  have hB1 : 0 ≤ B 1 := (norm_nonneg _).trans (by simpa using hvB1 1 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩)
  have hB2 : 0 ≤ B 2 := (norm_nonneg _).trans (by simpa using hvB1 2 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩)
  set P : ℝ := Real.exp (B 0) * max 1 (max (B 1) (B 2 + B 1 ^ 2)) with hPdef
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨MZ1, hZE1⟩ := (ejZK kind) 1
  obtain ⟨MZm1, hZEm1⟩ := (ejZK kind) (-1)
  set MZ : ℝ := max MZ1 MZm1
  have hMZ0 : 0 ≤ MZ := le_max_of_le_left hZE1.hM
  set M : ℝ := 4 * (4 * (4 * P * MZ) * 9) * 9
  refine ⟨M, max c0D 1, by positivity, le_max_right _ _, fun ε c hε hc => ?_⟩
  obtain ⟨v, hv, hs, -, hb, hD_eq⟩ := hvdata ε c hε ((le_max_left _ _).trans hc)
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fctThetaD v) := contDiff_fctThetaD hv hs
  set G : ℝ → ℂ := fun τ => (v τ : ℂ) + Complex.I * ((fctThetaD v τ : ℝ) : ℂ)
  set G1 : ℝ → ℂ := fun τ =>
    ((iteratedDeriv 1 v τ : ℝ) : ℂ) + Complex.I * ((iteratedDeriv 1 (fctThetaD v) τ : ℝ) : ℂ)
  set G2 : ℝ → ℂ := fun τ =>
    ((iteratedDeriv 2 v τ : ℝ) : ℂ) + Complex.I * ((iteratedDeriv 2 (fctThetaD v) τ : ℝ) : ℂ)
  have hg_eq : ∀ τ : ℝ, stripCompGExt v ((τ : ℂ) * Complex.I) = G τ := fun τ => by
    rw [stripCompGExt_left]
  have hG0_bd : ∀ τ : ℝ, ‖G τ‖ ≤ B 0 := fun τ => by
    have := hb 0 (by norm_num) ((τ : ℂ) * Complex.I) ⟨by simp, by simp⟩
    simpa [iteratedDeriv_zero, hg_eq] using this
  have hG1_bd : ∀ τ : ℝ, ‖G1 τ‖ ≤ B 1 := fun τ => by
    have := hb 1 (by norm_num) ((τ : ℂ) * Complex.I) ⟨by simp, by simp⟩
    rw [stripCompGExt_left, ← iteratedDeriv_fctThetaD hv hs 1] at this
    exact this
  have hG2_bd : ∀ τ : ℝ, ‖G2 τ‖ ≤ B 2 := fun τ => by
    have := hb 2 (by norm_num) ((τ : ℂ) * Complex.I) ⟨by simp, by simp⟩
    rw [stripCompGExt_left, ← iteratedDeriv_fctThetaD hv hs 2] at this
    exact this
  have hG_cd : ContDiff ℝ 2 G :=
    (Complex.ofRealCLM.contDiff.comp (hv.of_le (by norm_num))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hθ.of_le (by norm_num))))
  have hG1_deriv : ∀ τ : ℝ, HasDerivAt G (G1 τ) τ := fun τ => by
    have h1 : HasDerivAt (fun t : ℝ => (v t : ℂ)) ((iteratedDeriv 1 v τ : ℝ) : ℂ) τ := by
      have hd := (hv.differentiable (by norm_num) τ).hasDerivAt
      simpa [Function.comp_def, iteratedDeriv_one] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd)
    have h2 : HasDerivAt (fun t : ℝ => (fctThetaD v t : ℂ))
        ((iteratedDeriv 1 (fctThetaD v) τ : ℝ) : ℂ) τ := by
      have hd := (hθ.differentiable (by norm_num) τ).hasDerivAt
      simpa [Function.comp_def, iteratedDeriv_one] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd)
    exact h1.add (h2.const_mul Complex.I)
  have hG2_deriv : ∀ τ : ℝ, HasDerivAt G1 (G2 τ) τ := fun τ => by
    have hle : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hv1 : ContDiff ℝ 1 (iteratedDeriv 1 v) := by
      simpa [iteratedDeriv_one] using (hv.of_le hle).iterate_deriv' 1 1
    have hθ1 : ContDiff ℝ 1 (iteratedDeriv 1 (fctThetaD v)) := by
      simpa [iteratedDeriv_one] using (hθ.of_le hle).iterate_deriv' 1 1
    have h1 : HasDerivAt (fun t : ℝ => ((iteratedDeriv 1 v t : ℝ) : ℂ))
        ((iteratedDeriv 2 v τ : ℝ) : ℂ) τ := by
      have hd := (hv1.differentiable one_ne_zero τ).hasDerivAt
      rw [show iteratedDeriv 2 v τ = deriv (iteratedDeriv 1 v) τ from
        congrFun (iteratedDeriv_succ (f := v) (n := 1)) τ]
      simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd)
    have h2 : HasDerivAt (fun t : ℝ => ((iteratedDeriv 1 (fctThetaD v) t : ℝ) : ℂ))
        ((iteratedDeriv 2 (fctThetaD v) τ : ℝ) : ℂ) τ := by
      have hd := (hθ1.differentiable one_ne_zero τ).hasDerivAt
      rw [show iteratedDeriv 2 (fctThetaD v) τ = deriv (iteratedDeriv 1 (fctThetaD v)) τ from
        congrFun (iteratedDeriv_succ (f := fctThetaD v) (n := 1)) τ]
      simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd)
    exact h1.add (h2.const_mul Complex.I)
  set Dtrace : ℝ → ℂ := fun τ => Complex.exp (G τ)
  have hD_cd : ContDiff ℝ 2 Dtrace := hG_cd.cexp
  have hD0 : ∀ τ : ℝ, ‖Dtrace τ‖ ≤ Real.exp (B 0) := fun τ => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hG0_bd τ))
  have hD1_eq : ∀ τ : ℝ, deriv Dtrace τ = G1 τ * Dtrace τ := fun τ => by
    have := (hG1_deriv τ).cexp
    simpa [Dtrace, mul_comm] using this.deriv
  have hD2_eq : ∀ τ : ℝ, deriv (deriv Dtrace) τ = (G2 τ + G1 τ ^ 2) * Dtrace τ := fun τ => by
    rw [funext hD1_eq]
    have hd := (hG2_deriv τ).mul ((hG1_deriv τ).cexp)
    have hrw : G2 τ * Dtrace τ + G1 τ * (Dtrace τ * G1 τ) = (G2 τ + G1 τ ^ 2) * Dtrace τ := by
      dsimp [Dtrace]; ring
    exact hd.deriv.trans hrw
  have hDe : EJ Dtrace 0 0 0 P := by
    refine ⟨hP0, hD_cd.contDiffOn, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have e0 : ejW 0 0 0 0 τ = 1 := by unfold ejW; simp
      rw [e0, mul_one]
      calc ‖Dtrace τ‖ ≤ Real.exp (B 0) := hD0 τ
        _ ≤ Real.exp (B 0) * max 1 (max (B 1) (B 2 + B 1 ^ 2)) :=
            le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left _ _)
    · have e1 : 1 ≤ ejW 0 0 0 1 τ := by
        unfold ejW; simp
        have h0 : 0 < |τ| := abs_pos.mpr hτ
        rw [Real.rpow_neg_one, ← div_eq_inv_mul, le_div_iff₀ h0]
        linarith
      rw [hD1_eq τ, norm_mul]
      calc ‖G1 τ‖ * ‖Dtrace τ‖ ≤ B 1 * Real.exp (B 0) :=
            mul_le_mul (hG1_bd τ) (hD0 τ) (norm_nonneg _) hB1
        _ = Real.exp (B 0) * B 1 := by ring
        _ ≤ P * 1 := by
            rw [mul_one, hPdef]; gcongr
            exact (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ P * ejW 0 0 0 1 τ := mul_le_mul_of_nonneg_left e1 hP0
    · have e2 : 1 ≤ ejW 0 0 0 2 τ := by
        unfold ejW; simp
        have h0 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
        rw [← div_eq_inv_mul, le_div_iff₀ h0]
        nlinarith [sq_abs τ, abs_nonneg τ]
      rw [hD2_eq τ, norm_mul]
      have hG21 : ‖G2 τ + G1 τ ^ 2‖ ≤ B 2 + B 1 ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow]
        exact add_le_add (hG2_bd τ) (pow_le_pow_left₀ (norm_nonneg _) (hG1_bd τ) 2)
      calc ‖G2 τ + G1 τ ^ 2‖ * ‖Dtrace τ‖ ≤ (B 2 + B 1 ^ 2) * Real.exp (B 0) :=
            mul_le_mul hG21 (hD0 τ) (norm_nonneg _) (by positivity)
        _ = Real.exp (B 0) * (B 2 + B 1 ^ 2) := by ring
        _ ≤ P * 1 := by
            rw [mul_one, hPdef]; gcongr
            exact (le_max_right _ _).trans (le_max_right _ _)
        _ ≤ P * ejW 0 0 0 2 τ := mul_le_mul_of_nonneg_left e2 hP0
  have hZE_u : EJ (fun τ : ℝ => (ctZK kind) ε ((τ : ℂ) * Complex.I) *
      Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) 0 10 1 MZ := by
    rcases kindEps_disj kind hε with rfl | rfl
    · refine ⟨hMZ0, hZE1.c2, ?_, ?_, ?_⟩ <;> intro τ hτ
      · exact (hZE1.b0 τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ejW_pos hτ).le)
      · exact (hZE1.b1 τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ejW_pos hτ).le)
      · exact (hZE1.b2 τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ejW_pos hτ).le)
    · refine ⟨hMZ0, hZEm1.c2, ?_, ?_, ?_⟩ <;> intro τ hτ
      · exact (hZEm1.b0 τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (ejW_pos hτ).le)
      · exact (hZEm1.b1 τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (ejW_pos hτ).le)
      · exact (hZEm1.b2 τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (ejW_pos hτ).le)
  have hbase := (((hDe.mul hZE_u).mul edgeR_EJ).mul edgeS_EJ).cast (a' := -(5 / 2)) (b' := 1)
    (by norm_num) (by norm_num)
  have heq : (fun τ : ℝ => (fctDcompAtK kind) K4 c ((fctWarpAlphaK kind) h ε c) ((τ : ℂ) * Complex.I) *
      (ctHGk kind) ε ((τ : ℂ) * Complex.I)) =
      fun τ : ℝ => Dtrace τ * ((ctZK kind) ε ((τ : ℂ) * Complex.I) *
        Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) * edgeR τ * edgeS τ := by
    funext τ
    have hd : (fctDcompAtK kind) K4 c ((fctWarpAlphaK kind) h ε c) ((τ : ℂ) * Complex.I) = Dtrace τ := by
      have := hD_eq ((τ : ℂ) * Complex.I)
      change (fctDcompK kind) K4 ((fctWarpAlphaK kind) h) ε c ((τ : ℂ) * Complex.I) = Dtrace τ
      rw [this, hg_eq]
    rw [hd, (ctHGk_edge kind)]; ring
  rw [heq]
  exact hbase

lemma fctPsi_imag_small_boundK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ ε c ξ : ℝ, kindEps kind ε → c₀ ≤ c → 0 < ξ →
      ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ c ^ (-(1 / 3 : ℝ)) →
        ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ *
          ((c : ℂ) * (fctPsiK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) ((τ : ℂ) * Complex.I))‖ ≤
          C * c * |τ| ^ (1 / 2 : ℝ) := by
  obtain ⟨MD, c0D, hMD0, hc0D, hDHG⟩ := (dcomp_ctHG_EJK kind) hK4 h
  obtain ⟨Cz, cz, hz⟩ := fctWarpZeroK_of_solve kind h
  obtain ⟨B, c0Dv, hvdata⟩ := (fctDcomp_vdataK kind) hK4 ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).2⟩
  obtain ⟨CL1, c0L1, hCL10, hc0L1, hL1_bd⟩ := (zeroPairBoundsK kind h).L1_le
  obtain ⟨Cpk, hCpk0, hCpk⟩ := FctPhiKill.norm_phiPQ_le 8 8
  set c₀ : ℝ := max (max c0D (max c0L1 c0Dv)) 8
  set M_A : ℝ := (1 + |CL1| * Cpk) * (2 ^ 10 * MD)
  set C : ℝ := 2 * M_A
  refine ⟨C, c₀, by positivity, by linarith [le_max_right (max c0D (max c0L1 c0Dv)) (8 : ℝ)], fun ε c ξ hε hc hξ τ hτ hτc => ?_⟩
  have hc8 : 8 ≤ c := (le_max_right _ _).trans hc
  have hcpos : 0 < c := by linarith
  have hL1c := hL1_bd ε c hε (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hc)
  have hEJ := hDHG ε c hε (((le_max_left _ _).trans (le_max_left _ _)).trans hc)
  set L1 := (fctWarpL1K kind) h ε c
  set α := (fctWarpAlphaK kind) h ε c
  have hK_eq : mellinK0 c ((τ : ℂ) * Complex.I) ξ * ((c : ℂ) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)) =
      (c : ℂ) * Complex.exp ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ)) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)) := by
    have hphi_dif : (c : ℂ) * mellinPhi ((τ : ℂ) * Complex.I) ξ =
        (c : ℂ) * mellinPhi ((τ : ℂ) * Complex.I) (fctXi1 L1) +
        (c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ) := by
      unfold mellinPhi
      have hxi1 : 0 < fctXi1 L1 := fctXi1_pos L1
      have hlog : Complex.log ((π : ℂ) ^ 2 * (fctXi1 L1 : ℂ)) = (L1 : ℂ) := by
        have hp : Real.log (π ^ 2 * fctXi1 L1) = L1 := by
          unfold fctXi1
          rw [mul_div_cancel₀ _ (by positivity : π ^ 2 ≠ 0), Real.log_exp]
        rw [show (π : ℂ) ^ 2 * (fctXi1 L1 : ℂ) = ((π ^ 2 * fctXi1 L1 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log (by positivity), hp]
      have hlogξ : Complex.log ((π : ℂ) ^ 2 * (ξ : ℂ)) = (Real.log (π ^ 2 * ξ) : ℂ) := by
        rw [show (π : ℂ) ^ 2 * (ξ : ℂ) = ((π ^ 2 * ξ : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log (by positivity)]
      rw [hlog, hlogξ]; push_cast; ring
    have hm_rel : mellinK0 c ((τ : ℂ) * Complex.I) ξ =
        Complex.exp ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ)) *
          mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) := by
      unfold mellinK0
      rw [hphi_dif, Complex.exp_add]
      ring
    rw [hm_rel]; ring
  have hexp_norm : ‖Complex.exp ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((c : ℂ) * ((τ : ℂ) * Complex.I) * ((Real.log (π ^ 2 * ξ) - L1 : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hpsi_eq : mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      ((τ : ℂ) * Complex.I) * ∫ s in (0 : ℝ)..1, (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I)) := by
    unfold fctPsiK fctWarpKAK
    have hne := mellinK0_ne_zero c (by simp : ((τ : ℂ) * Complex.I).re < 1) (fctXi1 L1)
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have ha_pos : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hcpos _
  have hKA_bd : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖(fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖ ≤ M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by
    intro s hs
    have hs_mem : s ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using hs
    have hs0 : 0 < s := hs_mem.1
    have hs1 : s ≤ 1 := hs_mem.2
    set t : ℝ := s * τ
    have ht_ne : t ≠ 0 := mul_ne_zero hs0.ne' hτ
    have ht_eq : (s : ℂ) * ((τ : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by push_cast [t]; ring
    rw [ht_eq]
    have ht_abs : |t| ≤ c ^ (-(1 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_pos hs0]
      calc s * |τ| ≤ 1 * |τ| := by gcongr
        _ = |τ| := one_mul _
        _ ≤ _ := hτc
    have ht_le1 : |t| ≤ 1 := ht_abs.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    unfold fctWarpKAK fctWarpAK
    have hm_le : ‖mellinK0 c ((t : ℂ) * Complex.I) (fctXi1 L1)‖ ≤ 1 :=
      (norm_mellinK0_imag_le hcpos (fctXi1_pos L1) t).2.trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num))
    have hg_bd : ‖stripG ((t : ℂ) * Complex.I)‖ ≤ t ^ 2 := by
      rw [stripG_imag_eq_neg_m ht_ne, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hankelEdgeM_nonneg (abs_nonneg t))]
      have hsq := hankelEdgeM_le_sq (abs_nonneg t)
      have hπ : Real.pi ^ 2 / 12 ≤ 1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      calc hankelEdgeM |t| ≤ Real.pi ^ 2 / 12 * |t| ^ 2 := hsq
        _ ≤ 1 * |t| ^ 2 := by gcongr
        _ = t ^ 2 := by simp [sq_abs]
    have hpk_bd : ‖(L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I)‖ ≤ |CL1| * Cpk * t ^ 2 := by
      have hp := hCpk ha_pos (by simp : 0 ≤ ((t : ℂ) * Complex.I).re)
      rw [show ‖(t : ℂ) * Complex.I‖ = |t| by simp] at hp
      have hm1 : min ((|t| / c ^ (-(1 / 12 : ℝ))) ^ 8) 1 ≤ (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8 := min_le_left _ _
      have hdiv : c ^ (-(2 / 3 : ℝ)) * (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8 = |t| ^ 8 := by
        rw [div_pow, ← Real.rpow_natCast (c ^ (-(1 / 12 : ℝ))) 8, ← Real.rpow_mul hcpos.le]
        have hpow_eq : (-(1 / 12 : ℝ)) * (8 : ℕ) = -(2 / 3 : ℝ) := by norm_num
        rw [hpow_eq]
        field_simp [(Real.rpow_pos_of_pos hcpos (-(2 / 3 : ℝ))).ne']
      have h82 : |t| ^ 8 ≤ t ^ 2 := by
        rw [← sq_abs t]
        have : |t| ^ 8 = |t| ^ 2 * |t| ^ 6 := by ring
        rw [this]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) ht_le1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hL1c' : |L1| ≤ |CL1| * c ^ (-(2 / 3 : ℝ)) :=
        hL1c.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      calc |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I)‖
          ≤ (|CL1| * c ^ (-(2 / 3 : ℝ))) * (Cpk * (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8) :=
            mul_le_mul hL1c' (hp.trans (mul_le_mul_of_nonneg_left hm1 hCpk0)) (norm_nonneg _) (by positivity)
        _ = |CL1| * Cpk * (c ^ (-(2 / 3 : ℝ)) * (|t| / c ^ (-(1 / 12 : ℝ))) ^ 8) := by ring
        _ = |CL1| * Cpk * |t| ^ 8 := by rw [hdiv]
        _ ≤ |CL1| * Cpk * t ^ 2 := mul_le_mul_of_nonneg_left h82 (by positivity)
    have hdhg_bd : ‖(fctDcompAtK kind) K4 c α ((t : ℂ) * Complex.I) * (ctHGk kind) ε ((t : ℂ) * Complex.I)‖ ≤
        2 ^ 10 * MD * |t| ^ (-(5 / 2 : ℝ)) := by
      have hb := hEJ.b0 t ht_ne
      unfold ejW at hb
      have hexp1 : Real.exp (-(π * 1 * |t|)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg Real.pi_pos.le zero_le_one) (abs_nonneg t)))
      have hp1 : (1 + |t|) ^ (10 + 0) ≤ 2 ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
      have hsub : (-(5 / 2 : ℝ)) - ((0 : ℕ) : ℝ) = -(5 / 2 : ℝ) := by norm_num
      rw [hsub] at hb
      have hrp_nn : 0 ≤ |t| ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg t) _
      calc _ ≤ MD * (|t| ^ (-(5 / 2 : ℝ)) * (1 + |t|) ^ (10 + 0) * Real.exp (-(π * 1 * |t|))) := hb
        _ ≤ MD * (|t| ^ (-(5 / 2 : ℝ)) * 2 ^ 10 * 1) := by gcongr
        _ = 2 ^ 10 * MD * |t| ^ (-(5 / 2 : ℝ)) := by ring
    have hpow_simp : t ^ 2 * |t| ^ (-(5 / 2 : ℝ)) = |t| ^ (-(1 / 2 : ℝ)) := by
      rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht_ne)]
      congr 1; norm_num
    have hsplit_t : |t| ^ (-(1 / 2 : ℝ)) = |τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
      rw [show |t| = s * |τ| by rw [abs_mul, abs_of_pos hs0],
        Real.mul_rpow hs0.le (abs_nonneg τ), mul_comm]
    rw [mul_assoc, norm_mul, norm_mul]
    calc ‖mellinK0 c ((t : ℂ) * Complex.I) (fctXi1 L1)‖ *
          (‖stripG ((t : ℂ) * Complex.I) + (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I)‖ *
          ‖(fctDcompAtK kind) K4 c α ((t : ℂ) * Complex.I) * (ctHGk kind) ε ((t : ℂ) * Complex.I)‖)
        ≤ 1 * (((1 + |CL1| * Cpk) * t ^ 2) * (2 ^ 10 * MD * |t| ^ (-(5 / 2 : ℝ)))) := by
          refine mul_le_mul hm_le (mul_le_mul ((norm_add_le _ _).trans (by linarith)) hdhg_bd
            (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = M_A * (t ^ 2 * |t| ^ (-(5 / 2 : ℝ))) := by simp only [M_A]; ring
      _ = M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by rw [hpow_simp, hsplit_t]
  have hint_s : IntervalIntegrable (fun s : ℝ => M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).const_mul
      (M_A * |τ| ^ (-(1 / 2 : ℝ)))).congr_ae (Filter.Eventually.of_forall fun s => by ring)
  have hint_KA : IntervalIntegrable (fun s : ℝ => (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))) volume 0 1 := by
    have hcont : ContinuousOn (fun s : ℝ => (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))) (Ioc 0 1) := by
      have hsub : ContinuousOn ((fctWarpKAK kind) K4 ε c L1 α) {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ z ≠ 0} :=
        fctWarpKA_continuousOn hcpos (by
          obtain ⟨v, hv, hs, -, -, hD_eq⟩ := hvdata ε c hε (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hc)
          exact (stripCompD_cont hv hs).congr fun z _ => by
            change (fctDcompK kind) K4 ((fctWarpAlphaK kind) h) ε c z = _
            exact hD_eq z)
      refine hsub.comp ((Complex.ofRealCLM.continuous.mul continuous_const).continuousOn) fun s hs => ?_
      have hs0 : 0 < s := hs.1
      refine ⟨by simp, by simp, ?_⟩
      simp [hs0.ne', hτ]
    have hcont' : ContinuousOn (fun s : ℝ => (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))) (uIoc 0 1) := by
      simpa [uIoc_of_le zero_le_one] using hcont
    exact IntervalIntegrable.mono_fun hint_s (hcont'.aestronglyMeasurable measurableSet_uIoc)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => by
        have hs_mem : s ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using hs
        have hs0 : 0 ≤ s := hs_mem.1.le
        calc ‖(fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖
            ≤ M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := hKA_bd s hs
          _ ≤ ‖M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))‖ := le_abs_self _)
  have hint_norm : ‖∫ s in (0 : ℝ)..1, (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖ ≤
      C * |τ| ^ (-(1 / 2 : ℝ)) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun s hs => hKA_bd s (by rwa [uIoc_of_le zero_le_one])) hint_s
    have hval : ∫ s in (0 : ℝ)..1, s ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
      norm_num
    have hcomp : ∫ s in (0 : ℝ)..1, M_A * (|τ| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) =
        (2 * M_A) * |τ| ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hval]; ring
    exact hbd.trans_eq hcomp
  rw [hK_eq, norm_mul, norm_mul, hexp_norm, mul_one, hpsi_eq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos, show ‖(τ : ℂ) * Complex.I‖ = |τ| by simp]
  calc c * (|τ| * ‖∫ s in (0 : ℝ)..1, (fctWarpKAK kind) K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))‖)
      ≤ c * (|τ| * (C * |τ| ^ (-(1 / 2 : ℝ)))) := by gcongr
    _ = C * c * (|τ| * |τ| ^ (-(1 / 2 : ℝ))) := by ring
    _ = C * c * |τ| ^ (1 / 2 : ℝ) := by
        congr 1
        rw [show |τ| * |τ| ^ (-(1 / 2 : ℝ)) = |τ| ^ (1 : ℝ) * |τ| ^ (-(1 / 2 : ℝ)) by simp,
          ← Real.rpow_add (abs_pos.mpr hτ)]
        congr 1; norm_num

lemma fctPsi_imag_large_boundK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ ε c ξ : ℝ, kindEps kind ε → c₀ ≤ c → 0 < ξ →
      ∀ τ : ℝ, τ ≠ 0 →
        ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ *
          ((c : ℂ) * (fctPsiK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) ((τ : ℂ) * Complex.I))‖ ≤
          C * |τ| ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ 10 * Real.exp (-(π * |τ|)) := by
  obtain ⟨MD, c0D, hMD0, hc0D, hDHG⟩ := (dcomp_ctHG_EJK kind) hK4 h
  obtain ⟨c0P, MP, _, hPhiC⟩ := fctPhiC_left_edge_bound hK4 h
  refine ⟨max MP 0 * MD, max c0D (max c0P 1), by positivity, le_max_of_le_right (le_max_right _ _),
    fun ε c ξ hε hc hξ τ hτ => ?_⟩
  set L1 := (fctWarpL1K kind) h ε c
  set α := (fctWarpAlphaK kind) h ε c
  have hEJ := hDHG ε c hε ((le_max_left _ _).trans hc)
  have hPC : ‖(fctPhiCK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)‖ ≤ max MP 0 :=
    (hPhiC ε c hε (((le_max_left c0P 1).trans (le_max_right c0D _)).trans hc) τ).trans (le_max_left MP 0)
  have hc1 : 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by linarith
  have hden_ne : (fctDcompAtK kind) K4 c α ((τ : ℂ) * Complex.I) * (ctHGk kind) ε ((τ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero ((fctDcompAt_ne_zeroK kind) _) (ctHGk_ne_zero_of_closed_band kind ε (by simp) (by simp) (by simp [hτ]))
  have hpsi_eq : (c : ℂ) * (fctPsiK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      (fctPhiCK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I) *
        ((fctDcompAtK kind) K4 c α ((τ : ℂ) * Complex.I) * (ctHGk kind) ε ((τ : ℂ) * Complex.I)) := by
    unfold fctPhiCK
    rw [div_mul_cancel₀ _ hden_ne]
  have hm_le : ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ‖ ≤ 1 :=
    (norm_mellinK0_imag_le hcpos hξ τ).2.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg τ]) (by norm_num))
  have hb0 := hEJ.b0 τ hτ
  unfold ejW at hb0
  rw [hpsi_eq, norm_mul, norm_mul]
  calc ‖mellinK0 c ((τ : ℂ) * Complex.I) ξ‖ *
        (‖(fctPhiCK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)‖ *
        ‖(fctDcompAtK kind) K4 c α ((τ : ℂ) * Complex.I) * (ctHGk kind) ε ((τ : ℂ) * Complex.I)‖)
      ≤ 1 * (max MP 0 * (MD * (|τ| ^ (-(5 / 2 : ℝ) - ((0 : ℕ) : ℝ)) * (1 + |τ|) ^ (10 + 0) * Real.exp (-(π * 1 * |τ|))))) :=
        mul_le_mul hm_le (mul_le_mul hPC hb0 (norm_nonneg _) (le_max_right _ _)) (by positivity) zero_le_one
    _ = max MP 0 * MD * |τ| ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ 10 * Real.exp (-(π * |τ|)) := by
        simp only [Nat.cast_zero, sub_zero, add_zero, mul_one]; ring

end FormalResearch.SignUncertainty
