module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound

/-!
# The continued amplitude and its derivative on the edge ray (`E3`, third clause)

For `v ≥ r`: `‖A₀(v + i/2)‖ ≤ W₀ e^{-2πv}` and `‖A₀'(v + i/2)‖ ≤ W₁ e^{-2πv}` with `A₀ = upperAmpOut δ F k`, uniformly in
`δ ∈ (0, 1/40)`, `k > 0` and the comb remainder `F` (`‖F‖ ≤ M`): sup bound `norm_upperAmpOut_le` and a Cauchy estimate.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

theorem upperAmpOut_edge_bounds {r M : ℝ} (hr : 0 < r) :
    ∃ W₀ W₁ : ℝ, 0 ≤ W₀ ∧ 0 ≤ W₁ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), 0 < k →
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ v : ℝ, r ≤ v →
        ‖upperAmpOut δ F k ((v : ℂ) + Complex.I / 2)‖ ≤ W₀ * Real.exp (-(2 * π * v)) ∧
        ‖deriv (upperAmpOut δ F k) ((v : ℂ) + Complex.I / 2)‖ ≤ W₁ * Real.exp (-(2 * π * v)) := by
  have hpi := Real.pi_pos
  set ρ₀ : ℝ := r / 2 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  obtain ⟨W, hW, hWb⟩ := norm_upperAmpOut_le (ρ₀ := ρ₀) (M := M) hρ₀0
  set R : ℝ := min (1 / 32) (r / 4) with hR
  have hR0 : 0 < R := lt_min (by norm_num) (by positivity)
  have hR1 : R ≤ 1 / 32 := min_le_left _ _
  have hR2 : R ≤ r / 4 := min_le_right _ _
  refine ⟨W * Real.exp M, W * Real.exp M * Real.exp (2 * π * R) / R, by positivity, by positivity, ?_⟩
  intro δ hδ0 hδ1 F k hk hFd hFb v hv
  have hbS : ((v : ℂ) + Complex.I / 2) ∈ outerStrip ρ₀ := by
    refine ⟨?_, ?_⟩
    · simp
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re, zero_div, add_zero]
      rw [abs_of_pos (by linarith)]; linarith
  refine ⟨?_, ?_⟩
  · have := hWb δ hδ0 hδ1 F k hk hFb _ hbS
    simpa [abs_of_pos (by linarith : 0 < v)] using this
  · have hhol := differentiableOn_upperAmpOut hρ₀0 hδ0 hδ1 hFd hk
    have hsub : closedBall ((v : ℂ) + Complex.I / 2) R ⊆ outerStrip ρ₀ := by
      intro w hw
      rw [mem_closedBall, Complex.dist_eq] at hw
      have h1 : |(w - ((v : ℂ) + Complex.I / 2)).im| ≤ R := (Complex.abs_im_le_norm _).trans hw
      have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ R := (Complex.abs_re_le_norm _).trans hw
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
        zero_add, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
        zero_div, add_zero] at h1 h2
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      refine ⟨?_, ?_⟩
      · change |w.im - 1 / 2| < 1 / 16
        rw [abs_lt]; constructor <;> linarith [h1'.1, h1'.2]
      · exact lt_of_lt_of_le (by linarith [h2'.1]) (le_abs_self _)
    have hdc : DiffContOnCl ℂ (upperAmpOut δ F k) (ball ((v : ℂ) + Complex.I / 2) R) :=
      (hhol.mono (by rw [closure_ball _ hR0.ne']; exact hsub)).diffContOnCl
    have hsph : ∀ w ∈ sphere ((v : ℂ) + Complex.I / 2) R,
        ‖upperAmpOut δ F k w‖ ≤ W * Real.exp M * Real.exp (2 * π * R) * Real.exp (-(2 * π * v)) := by
      intro w hw
      have hw' : w ∈ outerStrip ρ₀ := hsub (sphere_subset_closedBall hw)
      have := hWb δ hδ0 hδ1 F k hk hFb w hw'
      refine this.trans ?_
      have hre : v - R ≤ |w.re| := by
        rw [mem_sphere, Complex.dist_eq] at hw
        have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ R := (Complex.abs_re_le_norm _).trans (le_of_eq hw)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
          zero_div, add_zero] at h2
        have := (abs_le.mp h2).1
        have := le_abs_self w.re
        linarith
      have h3 : Real.exp (-(2 * π * |w.re|)) ≤ Real.exp (2 * π * R) * Real.exp (-(2 * π * v)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc W * Real.exp M * Real.exp (-(2 * π * |w.re|)) ≤
          W * Real.exp M * (Real.exp (2 * π * R) * Real.exp (-(2 * π * v))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc hsph
    calc _ ≤ _ := this
      _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
