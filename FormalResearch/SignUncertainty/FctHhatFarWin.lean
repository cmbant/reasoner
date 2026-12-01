/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatStmt

/-!
# Far band and Airy window of `h_norm^{ĥ,warp}` from `uct:ce-band` (1) (`fct:ce-band`, component (D))

Source: `constant_terms_five.tex`, `fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`" (Airy window and far band bullets), and
`constant_terms_upper.tex`, `uct:ce-band` (1) (`uct_ce_band_airy`, `uct_ce_band_far_unit`).

`FctHhatAmpRegStmt h`: the real-line regularity of the combined amplitude `A = hhatAmpCE h c` (`C²`, `A(0) = 1`, `‖A^{(j)}‖ ≤ C_j e^{-η|τ|}`,
`j ≤ 2`), which the paper derives from `fct:comp-D` (1) with `r = 2`, `(fct:Eminus-edge)` and the hyperbolic factors.
`FctHhatAiryInputStmt h`: in addition the half-disc holomorphic extension with `‖A_ext - 1‖ ≤ C_A(c^{-2/3}|z| + |z|²)`, the multiplier `W̃_ĥ^{warp}`
(`StripW1`, shifted-line polynomial bound) and the factorization `(uct:KW-hhat-edge)`.
`fctHhatFar_of_amp` and `fctHhatWin_of_airy_input` derive `FctHhatFarStmt` and `FctHhatWinStmt` from them.

Class: proved under the explicit hypotheses `FctHhatAmpRegStmt`, `FctHhatAiryInputStmt` (the amplitude and multiplier data of the CE splitting
function are not yet in Lean: the CE edge bounds of `Φ̂_c^{CE}` are the star-only `fctPhiHat_right_deriv` etc.).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Real-line regularity of the combined amplitude `A = hhatAmpCE h c` for large `c`: `C²`, `A(0) = 1`, and
`‖A^{(j)}(τ)‖ ≤ C_j e^{-η|τ|}` for `j = 0, 1, 2`. -/
def FctHhatAmpRegStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∃ η C₀ C₁ C₂ c₁ : ℝ, 0 < η ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ c : ℝ, c₁ ≤ c →
    ContDiff ℝ 2 (hhatAmpCE h c) ∧ hhatAmpCE h c 0 = 1 ∧
    (∀ τ : ℝ, ‖hhatAmpCE h c τ‖ ≤ C₀ * Real.exp (-η * |τ|)) ∧
    (∀ τ : ℝ, ‖deriv (hhatAmpCE h c) τ‖ ≤ C₁ * Real.exp (-η * |τ|)) ∧
    (∀ τ : ℝ, ‖iteratedDeriv 2 (hhatAmpCE h c) τ‖ ≤ C₂ * Real.exp (-η * |τ|))

/-- **Far band of `h_norm^{ĥ,warp}` from `uct:ce-band` (1)**: `FctHhatAmpRegStmt h → FctHhatFarStmt h`. -/
theorem fctHhatFar_of_amp {K4 : ℝ} {h : FctWarpSolveStmtK .ce K4} (hA : FctHhatAmpRegStmt h) :
    FctHhatFarStmt h := by
  obtain ⟨η, C₀, C₁, C₂, c₁, hη, hC₀, hC₁, hC₂, hreg⟩ := hA
  obtain ⟨Cf, hCf, hfar⟩ := uct_ce_band_far_unit hη hC₀ hC₁ hC₂
  refine ⟨Cf, max c₁ 60, hCf.le, le_max_right _ _, fun {c L} hc hL => ?_⟩
  have hc60 : 60 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hcd, h0, hb0, hb1, hb2⟩ := hreg c ((le_max_left _ _).trans hc)
  have hmain := hfar hc60 hL hcd h0 hb0 hb1 hb2
  have hre : (hhatWarpC h c L).re ≥ c⁻¹ * uctIflHhat (L - CtOuter.ctTheta1 (-1) / c) -
      Cf * c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) := by
    have h1 := Complex.abs_re_le_norm (hhatWarpC h c L - ((c⁻¹ * uctIflHhat (L - CtOuter.ctTheta1 (-1) / c) : ℝ) : ℂ))
    have h2 : (hhatWarpC h c L - ((c⁻¹ * uctIflHhat (L - CtOuter.ctTheta1 (-1) / c) : ℝ) : ℂ)).re =
        (hhatWarpC h c L).re - c⁻¹ * uctIflHhat (L - CtOuter.ctTheta1 (-1) / c) := by
      simp
    have h3 := le_abs_self (-( (hhatWarpC h c L - ((c⁻¹ * uctIflHhat (L - CtOuter.ctTheta1 (-1) / c) : ℝ) : ℂ)).re))
    have hmain' : ‖hhatWarpC h c L - ((c⁻¹ * uctIflHhat (L - CtOuter.ctTheta1 (-1) / c) : ℝ) : ℂ)‖ ≤
        Cf * c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) := hmain
    have h4 : |(hhatWarpC h c L - ((c⁻¹ * uctIflHhat (L - CtOuter.ctTheta1 (-1) / c) : ℝ) : ℂ)).re| ≤
        Cf * c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) := h1.trans hmain'
    rw [abs_le] at h4
    rw [h2] at h4
    linarith [h4.1]
  have hpow : Cf * c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) = Cf * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by
    rw [Real.rpow_neg hc0.le, Real.rpow_two]
    have hL0 : 0 ≤ L := by
      have : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
      linarith
    rw [Real.rpow_neg hL0, Real.rpow_two]
  rw [hpow] at hre
  have hshift : physShift (-1) c = CtOuter.ctTheta1 (-1) / c := rfl
  rw [hshift]
  linarith

/-- **The one named left-edge hypothesis of the Airy window** (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`"): the uniform
imaginary-axis (left-edge) bound `‖Φ_c^{CE}(iτ)‖ ≤ M` of the CE splitting function, in the form `fctPhiC_left_edge_bound` gives for the star kernel
(`FctLeftEdgeBound`).  Its kind-generalisation (with the log log bound it uses) is the left-edge/log log `K`-generalisation reserved for the
later lane; the Airy window's half-disc extension and `StripW1` bound for `W̃_ĥ^{warp}` need it for the whole-strip bound of `Φ̂_c^{CE}`. -/
def FctHhatLeftEdgeStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∃ c₀ M : ℝ, 0 ≤ M ∧ ∀ ε c : ℝ, kindEps .ce ε → c₀ ≤ c →
    ∀ τ : ℝ, ‖fctPhiCK .ce K4 ε c (fctWarpL1K .ce h ε c) (fctWarpAlphaK .ce h ε c) ((τ : ℂ) * Complex.I)‖ ≤ M

/-- The analytic input of the Airy window for the actual `W̃_ĥ^{warp}`: the half-disc extension of `A = hhatAmpCE h c`
(`‖A_ext - 1‖ ≤ C_A(c^{-2/3}|z| + |z|²)`, `A(τ) = A_ext(τ)` for `|τ| ≤ r₀`), an admissible multiplier `W` with the shifted-line polynomial bound, and
the imaginary-edge factorization `(uct:KW-hhat-edge)` for every `L`, with `A` continuous and exponentially decaying. -/
def FctHhatAiryInputStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∃ (r₀ η C₀ C_A C_W c₁ : ℝ) (N : ℕ), 0 < r₀ ∧ 0 < η ∧ 0 ≤ C₀ ∧ 0 ≤ C_A ∧ 0 ≤ C_W ∧ ∀ c : ℝ, c₁ ≤ c →
    ∃ (W A_ext : ℂ → ℂ) (η_W : ℝ), 0 < η_W ∧ StripW1 η_W W ∧
      (∀ L τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) (Real.exp L / π ^ 2) * W ((τ : ℂ) * Complex.I) =
        ((π ^ 2 / 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) *
          hhatAmpCE h c τ * regSqrt (1 / c) τ) ∧
      Continuous (hhatAmpCE h c) ∧ (∀ τ : ℝ, ‖hhatAmpCE h c τ‖ ≤ C₀ * Real.exp (-η * |τ|)) ∧
      ContinuousOn A_ext {z : ℂ | ‖z‖ ≤ r₀ ∧ z.im ≤ 0} ∧
      DifferentiableOn ℂ A_ext {z : ℂ | ‖z‖ < r₀ ∧ z.im < 0} ∧
      (∀ τ : ℝ, |τ| ≤ r₀ → A_ext (τ : ℂ) = hhatAmpCE h c τ) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₀ → z.im ≤ 0 → ‖A_ext z - 1‖ ≤ C_A * (c ^ (-(2 / 3 : ℝ)) * ‖z‖ + ‖z‖ ^ 2)) ∧
      (∀ t : ℝ, ‖W (((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_W * c ^ N * (1 + |t|) ^ N)

/-- **Airy window of `h_norm^{ĥ,warp}` from `uct:ce-band` (1)**: `FctHhatAiryInputStmt h → FctHhatWinStmt h`. -/
theorem fctHhatWin_of_airy_input {K4 : ℝ} {h : FctWarpSolveStmtK .ce K4} (hI : FctHhatAiryInputStmt h) :
    FctHhatWinStmt h := by
  obtain ⟨r₀, η, C₀, C_A, C_W, c₁, N, hr₀, hη, hC₀, hCA, hCW, hdata⟩ := hI
  intro U S_w hU hSw
  obtain ⟨C_U, hCU, hwin⟩ := uct_ce_band_airy (U := U) (S_w := S_w) (r₀ := r₀) (η := η) (C₀ := C₀) (C_A := C_A)
    (C_W := C_W) (N := N) hU hSw hr₀ hη hC₀ hCA hCW
  refine ⟨C_U, max c₁ 60, hCU, le_max_right _ _, fun {c L} hc hlo hhi => ?_⟩
  obtain ⟨W, A_ext, η_W, hηW, hW1, hfac, hcont, hbd, hAc, hAd, hAr, hAb, hWp⟩ := hdata c ((le_max_left _ _).trans hc)
  exact hwin (c := c) (L := L) (W := W) (A_ext := A_ext) (A := hhatAmpCE h c) (η_W := η_W)
    ((le_max_right _ _).trans hc) hηW hW1 hlo hhi (hfac L) hcont hbd hAc hAd hAr hAb hWp

/-- info: 'FormalResearch.SignUncertainty.fctHhatFar_of_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctHhatFar_of_amp

/-- info: 'FormalResearch.SignUncertainty.fctHhatWin_of_airy_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctHhatWin_of_airy_input

end FormalResearch.SignUncertainty
