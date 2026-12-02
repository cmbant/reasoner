/-- **Uniform left-edge bound** (`fct:splitting` (2)), star case: `fctPhiC_left_edge_boundK .star`, for the signs
`ε = ±1` of `H_*`. -/
theorem fctPhiC_left_edge_bound {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ c₀ M : ℝ, 0 ≤ M ∧ ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      ∀ τ : ℝ, ‖fctPhiC K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) ((τ : ℂ) * Complex.I)‖ ≤ M :=
  fctPhiC_left_edge_boundK .star hK4 ((FctWarpSolveStmtK_star K4).mpr h)

/-- info: 'FormalResearch.SignUncertainty.fctPhiC_left_edge_boundK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctPhiC_left_edge_boundK

/-- info: 'FormalResearch.SignUncertainty.fctPhiC_left_edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctPhiC_left_edge_bound

end FormalResearch.SignUncertainty
