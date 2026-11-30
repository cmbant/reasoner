module

public import FormalResearch.ModularBootstrap.FoldTip.TwoEdgeSub

/-!
# Proposition FT-Sub with unit `Υ`: the explicit remainder

For `Υ ≡ 1` the logarithmic factor of `ft_sub` vanishes, and the remainder is the explicit constant
`twoEdgeKminus Ch u_* (subK P θ a_N C_vac C_N) m`, `m = min δ_* (min η_0 1)`, whose dependence on `u_*` is only through
`|u_*|` (the form used for a uniform bound over a compact set of `u_*`, as `ft_twoEdge_lower_hb_explicit` does for the
zero-slack Hermite-Biehler data).

* `ft_sub_uniform`: every feasible threshold obeys `T ≥ ξ_* C + (|u_*|/β) C^{1/3} - twoEdgeKminus Ch u_* (subK …) m`.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.TwoEdgeBootstrap

/-- **Proposition FT-Sub with `Υ ≡ 1`, explicit remainder**: `ft_sub` with the constant
`twoEdgeKminus Ch u_* (subK P θ a_N C_vac C_N) (min δ_* (min η_0 1))` (no existential constant). -/
theorem ft_sub_uniform (Ch : FoldChart) (P : BootstrapParams) {θ aN Cvac CN : ℝ}
    {Feasible : ℝ → ℝ → Prop} {ustar C1 : ℝ}
    (hθ : 0 < θ) (haN : 0 < aN) (hCvac : 0 ≤ Cvac)
    (hu : ustar < 0) (hC1 : max Ch.C0 (tebC2 P) ≤ C1)
    (hU : ∀ C : ℝ, C1 ≤ C → |ustar| ≤ Ch.U C)
    (hcov : Ch.ChartCoverage Feasible ustar C1)
    (hviol : SubViolators Ch P θ aN Cvac CN (fun _ => 1) Feasible ustar C1) :
    ∀ C : ℝ, C1 ≤ C → ∀ T : ℝ, Feasible C T →
      Ch.ξs * C + (|ustar| / Ch.β) * C ^ (1 / 3 : ℝ) -
        twoEdgeKminus Ch ustar (subK P θ aN Cvac CN) (min P.δ_star (min P.η_0 1)) ≤ T := by
  have hKs := subK_nonneg P (CN := CN) hθ haN hCvac
  have hm : 0 ≤ min P.δ_star (min P.η_0 1) :=
    le_min P.hδ_star.le (le_min P.hη0.le zero_le_one)
  have hmain := Ch.lower_of_displacement
    (κ := fun _ => subK P θ aN Cvac CN) hu hm
    ((le_max_left _ _).trans hC1) hU (fun _ _ => hKs) hcov (by
      intro C hC T u hv
      obtain ⟨W, hWc, hWx, hWθ, hWa, hWv, hWN, hfb⟩ := hviol C hC T u hv
      have hc : tebC2 P ≤ W.c := by rw [hWc]; exact (le_max_right _ _).trans (hC1.trans hC)
      subst hWc
      have h3 := (ft_sub_feedback P W hc (Upsilon := 1) le_rfl hfb).2
      refine ⟨by rw [← hWx]; exact W.hx_ub, ?_⟩
      rw [← hWx]
      rw [hWθ, hWa, hWv, hWN, Real.log_one, add_zero, mul_one] at h3
      exact h3)
  intro C hC T hT
  exact hmain C hC T hT

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_sub_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_sub_uniform

end FormalResearch.ModularBootstrap.FoldTip
