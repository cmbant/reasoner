/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatHalfDisc
public import FormalResearch.SignUncertainty.FctHhatEdge
public import FormalResearch.SignUncertainty.FctSplittingLogLog
public import FormalResearch.SignUncertainty.FctHhatFarWin
public import FormalResearch.SignUncertainty.FctHhatAmpReg
public import FormalResearch.SignUncertainty.UctOuterGrowth

/-!
# The Airy-window input `FctHhatAiryInputStmt` for the CE datum, under the left-edge hypothesis (`fct:ce-band`, component (D))

`fctHhatAiryInput_ce`: `FctHhatLeftEdgeStmt h → FctHhatAiryInputStmt h`.  The multiplier is `W = whatMul c Φ̂_c^{CE} D^{CE}` (`FctHhatW`: `StripM1`, hence
`StripW1 (3/2)`, from `HatSplitData` of `Φ̂_c^{CE}` and the compensator data); the edge factorization is `whatMul_edge`; the half-disc extension is
`fctHhatHalfDisc_ce`; the shifted-line bound uses the `log log` bound of `fct:splitting` (2) (`fctPhiHat_loglogK`, from the left-edge hypothesis) and the exponential
decay of `H_CE/G_-`.  Class: proved under `FctHhatLeftEdgeStmt`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Uniform bound `‖D_{τ₁}^{(kind)}(ζ)‖ ≤ B` on the closed strip, for large `c`. -/
theorem fctDcomp_boundK (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) {alpha : ℝ → ℝ → ℝ}
    (hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → |alpha ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ))) :
    ∃ C c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → ∀ ζ ∈ closedStrip, ‖fctDcompK kind K4 alpha ε c ζ‖ ≤ C := by
  obtain ⟨B, c₀, h⟩ := fctDcomp_vdataK_zero kind hK4 hα
  refine ⟨Real.exp (B 0), c₀, fun ε c hε hc ζ hζ => ?_⟩
  obtain ⟨v, -, -, -, hb, hD, -⟩ := h ε c hε hc
  rw [hD, Complex.norm_exp]
  have := hb 0 (by norm_num) ζ hζ
  simp only [iteratedDeriv_zero] at this
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans this)

/-- **The Airy-window input `FctHhatAiryInputStmt` for the CE datum, under the left-edge hypothesis** (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`").
The multiplier is `W = whatMul c Φ̂_c D` (`StripW1 (3/2)`), the half-disc extension is `fctHhatHalfDisc_ce`, the imaginary-edge factorization is `whatMul_edge`
(with `ξ = e^L/π²`), the continuity/decay of `A` is `fctHhatAmpReg_ce`, and the shifted-line bound (`N = 3`) is `whatMul_line_bound`.
Class: proved under `FctHhatLeftEdgeStmt h`. -/
theorem fctHhatAiryInput_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (hLE : FctHhatLeftEdgeStmt h) :
    FctHhatAiryInputStmt h := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨cO, hΦol⟩ := fctPhiHat_differentiableOnK .ce hK4 hD
  obtain ⟨cC, hΦcc⟩ := fctPhiHat_cont_cubicK .ce hK4 hD
  obtain ⟨cJ, hΦconj⟩ := fctPhiHat_conjK .ce hK4 hD
  obtain ⟨cLL, MLL, hMLL, hLL⟩ := fctPhiHat_loglogK .ce hK4 h hLE
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  have hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, kindEps .ce ε → c₀ ≤ c → |fctWarpAlphaK .ce h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨cDc, hDc⟩ := fctDcomp_compDataK .ce hK4 hα
  obtain ⟨BD, cDb, hDb⟩ := fctDcomp_boundK .ce hK4 hα
  obtain ⟨Cge, hCge⟩ := re_outerHbar_ge
  obtain ⟨r₀, C_A, cH, hr₀, hCA, hHalf⟩ := fctHhatHalfDisc_ce hK4 h
  obtain ⟨η, C₀, C₁, C₂, cA, hη, hC₀, hC₁, hC₂, hreg⟩ := fctHhatAmpReg_ce hK4 h
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  set CW : ℝ := |uctCAi| * (4 * MLL) * |BD| * (4 * π ^ 2) * Real.exp Cge * 2 with hCW
  have hCW0 : 0 ≤ CW := by positivity
  refine ⟨r₀, η, C₀, C_A, CW, max (max (max (max cO cC) (max cJ cLL)) (max (max cDc cDb) (max cH cA))) 8, 3, hr₀, hη, hC₀, hCA, hCW0, ?_⟩
  intro c hc
  have hcO : cO ≤ c := hc.trans' (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
  have hcC : cC ≤ c := hc.trans' (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
  have hcJ : cJ ≤ c := hc.trans' (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
  have hcLL : cLL ≤ c := hc.trans' (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
  have hcDc : cDc ≤ c := hc.trans' (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
  have hcDb : cDb ≤ c := hc.trans' (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
  have hcH : cH ≤ c := hc.trans' (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
  have hcA : cA ≤ c := hc.trans' (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
  have hc8 : 8 ≤ c := hc.trans' (le_max_right _ _)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨A_ext, hAcont, hAdiff, hAreal, hAbd⟩ := hHalf c hcH
  obtain ⟨hAreg_c, -, hAdecay, -, -⟩ := hreg c hcA
  have hΦ : HatSplitData (fctPhiHatK .ce h (-1) c) :=
    { hol := hΦol (-1) c hε hcO
      cont := (hΦcc (-1) c hε hcC).1
      conj := hΦconj (-1) c hε hcJ
      cubic := (hΦcc (-1) c hε hcC).2
      loglog := ⟨MLL, hMLL, hLL (-1) c hε hcLL⟩ }
  have hDd : CompData (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c) := hDc (-1) c hε hcDc
  have hcon : ∀ L τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) (Real.exp L / π ^ 2) *
        whatMul c (fctPhiHatK .ce h (-1) c) (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c) ((τ : ℂ) * Complex.I) =
      ((π ^ 2 / 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) *
        hhatAmpCE h c τ * regSqrt (1 / c) τ := by
    intro L τ
    have hξ : 0 < Real.exp L / π ^ 2 := by positivity
    have := whatMul_edge hc0 (fctPhiHatK .ce h (-1) c) (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c) hξ τ
    rw [show π ^ 2 * (Real.exp L / π ^ 2) = Real.exp L by field_simp, Real.log_exp] at this
    rw [this]
    rfl
  refine ⟨whatMul c (fctPhiHatK .ce h (-1) c) (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c), A_ext, 3 / 2, by norm_num,
    (whatMul_stripM1 hc0 hΦ hDd).toStripW1, hcon, hAreg_c.continuous, hAdecay, hAcont, hAdiff, hAreal, hAbd, fun t => ?_⟩
  have hB : ∀ ζ ∈ closedStrip, ‖fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ‖ ≤ BD := hDb (-1) c hε hcDb
  have hC : ∀ ζ ∈ closedStrip, -2 * Real.log (1 + |ζ.im|) - Cge ≤ (outerHbar ζ).re := hCge
  have hb := whatMul_line_bound hc8 hMLL (hLL (-1) c hε hcLL) hB hC t
  refine hb.trans ?_
  have hX : 0 ≤ (1 + |t|) ^ 3 := by positivity
  have hcc : c ≤ c ^ 3 := by simpa using pow_le_pow_right₀ hc1 (by norm_num : 1 ≤ 3)
  calc CW * c * (1 + |t|) ^ 3 ≤ CW * c ^ 3 * (1 + |t|) ^ 3 := by gcongr
    _ = _ := by rfl

/-- info: 'FormalResearch.SignUncertainty.fctHhatAiryInput_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctHhatAiryInput_ce

/-- **Airy window of `h_norm^{ĥ,warp}`** (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`"), under the single named left-edge hypothesis `FctHhatLeftEdgeStmt h`. -/
theorem fctHhatWin_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (hLE : FctHhatLeftEdgeStmt h) :
    FctHhatWinStmt h :=
  fctHhatWin_of_airy_input (fctHhatAiryInput_ce hK4 h hLE)

/-- info: 'FormalResearch.SignUncertainty.fctHhatWin_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctHhatWin_ce

/-- info: 'FormalResearch.SignUncertainty.fctDcomp_boundK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctDcomp_boundK

end FormalResearch.SignUncertainty
