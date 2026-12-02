/-- `|L₁| ≤ C c^{-2/3}` for the zero pair of the kernel `kind` (`abs_L1_of_T1` applied to the kind-indexed zero size). -/
theorem abs_fctWarpL1_leK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      |fctWarpL1K kind h ε c| ≤ C * c ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨C, c₀, hz⟩ := fctWarpZeroK_of_solve kind h
  exact abs_L1_of_T1 kind (fctWarpT1K kind h) (fctWarpL1K kind h) (fun _ _ => rfl)
    ⟨C, c₀, fun ε c hε hc => (hz ε c hε hc).1⟩

