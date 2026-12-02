module

public import FormalResearch.SignUncertainty.FctCeAssemblyOrigin
public import FormalResearch.SignUncertainty.FctHhatConj
public import FormalResearch.SignUncertainty.UctStripSplit

/-!
# Origin values of the CE warp multiplier (component (E), origin matching)

`(fct:Wce-warp-origins)`: `W̃_{-h}^{warp}(0) = 0` (`ctWwarpK_ce_zero`) and
`W̃_{-h}^{warp}(1) = -(π²/4)|C_Ai| c^{-1/3}`, i.e. `uctCAi (π²/4) c^{-1/3}` since `uctCAi = -|C_Ai|`.
`ctWceCorner_value` evaluates the corner from `Φ̂(1) = 1`, `D(0) = 1`, `H_CE(1) = π²/4`, `h(0) = 0`;
`ctWwarpK_ce_one_value` is the statement for the concrete `Φ̂ = fctPhiHatK .ce h`, `D = fctDcompK ..`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `H_CE(1) = π²/4`. -/
lemma uctHCE_one : uctHCE 1 = ((π ^ 2 / 4 : ℝ) : ℂ) := by
  have := uctHCE_one_add_imag 0
  simpa using this

/-- **The corner value of the CE warp multiplier** (`(fct:Wce-warp-origins)`; proved): for `Φ 1 = 1`, `D 0 = 1`,
`ctWceCorner Φ D c = uctCAi (π²/4) c^{-1/3}`, `c > 0`. -/
lemma ctWceCorner_value {Φ D : ℂ → ℂ} (hΦ : Φ 1 = 1) (hD : D 0 = 1) {c : ℝ} (hc : 0 < c) :
    ctWceCorner Φ D c = ((uctCAi * (π ^ 2 / 4) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
  unfold ctWceCorner
  rw [hΦ, hD, uctHCE_one, outerHbar_zero]
  have h1 : ((((1 / c : ℝ) : ℂ) + 0) ^ (-(1 / 2 : ℂ))) = (((1 / c) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [add_zero, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
  rw [h1, sub_zero, Complex.one_cpow, neg_zero, Complex.exp_zero]
  have h2 : c ^ (-(5 / 6 : ℝ)) * (1 / c) ^ (-(1 / 2 : ℝ)) = c ^ (-(1 / 3 : ℝ)) := by
    rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]; norm_num
  have h3 : uctCAi * c ^ (-(5 / 6 : ℝ)) * (π ^ 2 / 4 * (1 / c) ^ (-(1 / 2 : ℝ))) =
      uctCAi * (π ^ 2 / 4) * c ^ (-(1 / 3 : ℝ)) := by
    rw [← h2]; ring
  rw [← h3]; push_cast; ring

/-- **`W̃_{-h}^{warp}(1)` for the concrete CE datum** (`(fct:Wce-warp-origins)`; proved): for large `c`,
`ctWwarpK .ce Φ̂ D (-1) c 1 = uctCAi (π²/4) c^{-1/3}`. -/
theorem ctWwarpK_ce_one_value {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c 1 =
        ((uctCAi * (π ^ 2 / 4) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨c1, hc1, hΦ⟩ := fctPhiHat_one_eq_oneK .ce hK4 h
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨B, c2, hB⟩ := fctDcomp_vdataK_zero .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  refine ⟨max c1 c2, lt_of_lt_of_le zero_lt_one (hc1.trans (le_max_left _ _)), fun {c} hc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2' : c2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one (hc1.trans hc1')
  obtain ⟨v, -, -, -, -, hDv, h0⟩ := hB (-1) c hε hc2'
  simp only [ctWwarpK, ite_true]
  exact ctWceCorner_value (hΦ (-1) c hε hc1') (by rw [hDv, h0, Complex.exp_zero]) hc0

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce_one_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctWwarpK_ce_one_value

end FormalResearch.SignUncertainty
