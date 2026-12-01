/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatAmpRegA
public import FormalResearch.SignUncertainty.FctHhatProfileSqrt
public import FormalResearch.SignUncertainty.FctRayShift
public import FormalResearch.SignUncertainty.FctWarpZeroKSize

/-!
# Real-line regularity of the combined amplitude `A` of `W̃_ĥ^{warp}`, and the far band of `ĥ_c` (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

`fctHhatAmpReg_ce`: **`FctHhatAmpRegStmt h` holds for the CE datum** `h : FctWarpSolveStmtK .ce K4`: `A = e^{B_c(iτ)} D^{CE}(iτ) Φ̂_c^{CE}(1 - iτ) cosh⁻²(πτ/2) √(τ/((6/π²)m'(τ)))`
is `C²`, `A(0) = 1`, and `‖A^{(j)}(τ)‖ ≤ C e^{-|τ|}` for `j = 0, 1, 2` (product of the `Env2` envelopes of `binetEnv2`, `fctHhatD_env2`,
`fctPhiHat_edge_env2K`, `sechSqEnv2`, `hhatSqrtProfile_env2`).
`fctHhatFar_ce`: the far band `FctHhatFarStmt h` (`uct:ce-band` (1)) of `h_norm^{ĥ,warp}`, unconditionally.

Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.CohnElkies

lemma poly_exp_decay_aux {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (1 + M + M * t) * (1 + t) * Real.exp (-(π * t)) ≤ (1 + M) * Real.exp (-t) := by
  have h1 : (1 + t) ^ 2 ≤ Real.exp (2 * t) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith)
    nlinarith [sq_nonneg t]
  have h2 : Real.exp (-(π * t)) ≤ Real.exp (-(3 * t)) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
  have h3 : (1 + t) ^ 2 * Real.exp (-(π * t)) ≤ Real.exp (-t) := by
    calc (1 + t) ^ 2 * Real.exp (-(π * t)) ≤ Real.exp (2 * t) * Real.exp (-(3 * t)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  have h4 : 1 + M + M * t ≤ (1 + M) * (1 + t) := by nlinarith
  calc (1 + M + M * t) * (1 + t) * Real.exp (-(π * t)) ≤ ((1 + M) * (1 + t)) * (1 + t) * Real.exp (-(π * t)) := by
        gcongr
    _ = (1 + M) * ((1 + t) ^ 2 * Real.exp (-(π * t))) := by ring
    _ ≤ (1 + M) * Real.exp (-t) := mul_le_mul_of_nonneg_left h3 (by linarith)

theorem fctHhatAmpReg_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) : FctHhatAmpRegStmt h := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨M3, c3, hM3, hE3⟩ := fctPhiHat_edge_env2K .ce hK4 hD
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨P2, c2, hE2⟩ := fctHhatD_env2 .ce hK4 (alpha := fctWarpAlphaK .ce h) ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨M4, hM4, hE4'⟩ := hhatSqrtProfile_env2
  have hE4 := sechSqEnv2.mul hE4'
  have hP2 : 0 ≤ P2 := by
    have := (hE2 (-1) (max c2 1 + 0) (by simp [kindEps]) (by simp)).1.2 0
    exact (norm_nonneg _).trans this.1
  set K : ℝ := 4 * 4 * 4 * (4 * Real.exp 1) * P2 * (4 * (8 * π ^ 2) * M4) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1, K * (1 + M3), K * (1 + M3), K * (1 + M3), max (max c3 c2) 1, one_pos, by positivity, by positivity,
    by positivity, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hcc3 : c3 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcc2 : c2 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  obtain ⟨hE3c, hPhi1⟩ := hE3 (-1) c hε hcc3
  obtain ⟨hE2c, hD0⟩ := hE2 (-1) c hε hcc2
  have hE1 := binetEnv2 hc1
  have hA := ((hE1.mul hE2c).mul hE3c).mul hE4
  have hfun : hhatAmpCE h c = fun τ : ℝ =>
      ((Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
        fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) ((τ : ℂ) * Complex.I)) *
        fctPhiHatK .ce h (-1) c (1 - (τ : ℂ) * Complex.I)) *
        (((sechSq τ : ℝ) : ℂ) * ((hhatSqrtProfile τ : ℝ) : ℂ)) := by
    funext τ
    unfold hhatAmpCE hhatAmp sechSq fctPhiHatK
    push_cast
    ring
  rw [hfun]
  have hQ : ∀ τ : ℝ, 4 * (4 * (4 * (4 * Real.exp 1) * P2) * (1 + M3 + M3 * |τ|)) *
      (4 * (8 * π ^ 2 * Real.exp (-(π * |τ|))) * (M4 * (1 + |τ|))) ≤ K * (1 + M3) * Real.exp (-1 * |τ|) := by
    intro τ
    have := poly_exp_decay_aux hM3 (abs_nonneg τ)
    have e : 4 * (4 * (4 * (4 * Real.exp 1) * P2) * (1 + M3 + M3 * |τ|)) *
        (4 * (8 * π ^ 2 * Real.exp (-(π * |τ|))) * (M4 * (1 + |τ|))) =
        K * ((1 + M3 + M3 * |τ|) * (1 + |τ|) * Real.exp (-(π * |τ|))) := by rw [hK]; ring
    rw [e, show -1 * |τ| = -|τ| by ring]
    have h2 := mul_le_mul_of_nonneg_left this hK0
    linarith [h2]
  have hb := fun τ => (hA.2 τ)
  refine ⟨hA.1, ?_, fun τ => (hb τ).1.trans (hQ τ), fun τ => (hb τ).2.1.trans (hQ τ), fun τ => ?_⟩
  · have hs0 : sechSq 0 = 1 := by simp [sechSq]
    have hr0 : hhatSqrtProfile 0 = 1 := by simp [hhatSqrtProfile]
    have hb0 : FormalResearch.Asymptotics.binetDiff c 0 = 0 := by
      unfold FormalResearch.Asymptotics.binetDiff; simp
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, hs0, hr0, Complex.ofReal_one, hb0, Complex.exp_zero, hD0, hPhi1, one_mul]
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hb τ).2.2.trans (hQ τ)

theorem fctHhatFar_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) : FctHhatFarStmt h :=
  fctHhatFar_of_amp (fctHhatAmpReg_ce hK4 h)

/-- info: 'FormalResearch.SignUncertainty.fctHhatAmpReg_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctHhatAmpReg_ce

/-- info: 'FormalResearch.SignUncertainty.fctHhatFar_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctHhatFar_ce

end FormalResearch.SignUncertainty
