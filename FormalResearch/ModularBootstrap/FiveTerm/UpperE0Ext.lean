module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Split

/-!
# FIVE-U package E0 (ii): the holomorphic extension of `Ψ_δ` across `τ = 0`

`Ψ_c = psiHol δ` is holomorphic on `ball 0 τ_0`, has real trace `psiDelta δ` on both signs of `τ` and at `0`, is bounded uniformly in
`δ`, and `‖Ψ_c'(0) - γ_0‖ ≤ C δ`.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

/-- A radius with all the properties needed: the `Rad` data and the negative-side data of `neg_data` on the whole disc. -/
lemma good_radius : ∃ ρ0 MY ρ1 : ℝ, Rad ρ0 MY ∧ 0 < ρ1 ∧ ρ0 ≤ ρ1 ∧
    ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ := by
  obtain ⟨ρ1, hρ1, hneg⟩ := neg_data
  obtain ⟨ρ0, MY, hρ0, hmax, hY, hMY, hbd, hw, hw16⟩ := radius_exists ρ1 hρ1
  exact ⟨ρ0, MY, ρ1, ⟨hρ0, hY, hbd, hMY, hw, hw16⟩, hρ1, hmax, hneg⟩

/-- **The real trace of `psiHol` is `psiDelta`.** -/
lemma psiHol_trace {δ ρ0 MY ρ1 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : Rad ρ0 MY) (hρ : ρ0 ≤ ρ1)
    (hneg : ∀ τ : ℝ, -ρ1 < τ → τ < 0 →
      ∃ x : ℝ, 0 < x ∧ x < xiStar ∧ langerTau x = τ ∧
        (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = τ * Yr τ)
    {τ : ℝ} (hτ : |τ| < ρ0) : psiHol δ (τ : ℂ) = ((psiDelta δ τ : ℝ) : ℂ) := by
  rw [psiHol_real h hτ.le]
  congr 1
  symm
  rcases lt_trichotomy τ 0 with hlt | heq | hgt
  · have h1 : -ρ1 < τ := by
      have := (abs_lt.mp hτ).1; linarith
    exact psiDelta_neg hδ0.le hδ1.le h hneg h1 hlt hτ.le
  · subst heq; exact psiDelta_zero hδ0 hδ1
  · exact psiDelta_pos h hgt (by rw [abs_of_pos hgt] at hτ; exact hτ)

/-- `‖Ψ_hol'(0) - γ_0‖ ≤ D δ`. -/
lemma psiHol_deriv_close {δ ρ0 MY : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : Rad ρ0 MY) :
    ‖deriv (psiHol δ) 0 - (gamma0 : ℂ)‖ ≤ MY ^ (1 / 2 : ℝ) / tipC / (ρ0 / 2) * δ := by
  have hψ : HasDerivAt (fun τ : ℂ => -virasoroPsiEps 0 (-τ)) (gamma0 : ℂ) 0 := by
    have h1 : HasDerivAt (virasoroPsiEps 0) (gamma0 : ℂ) (-(0 : ℂ)) := by simpa using psi0_hasDerivAt
    have h2 := h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have h3 : HasDerivAt (fun τ : ℂ => -virasoroPsiEps 0 (-τ)) (-((gamma0 : ℂ) * -1)) 0 := h2.neg
    exact h3.congr_deriv (by ring)
  have hE : HasDerivAt (Edel δ) (deriv (Edel δ) 0) 0 :=
    ((Edel_differentiableOn hδ0 hδ1 h).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self h.pos))).hasDerivAt
  have hsum := hψ.add hE
  have hev : (fun τ : ℂ => -virasoroPsiEps 0 (-τ) + Edel δ τ) =ᶠ[𝓝 (0 : ℂ)] psiHol δ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h.pos)] with τ hτ
    exact (psiHol_split h (mem_ball_zero_iff.mp hτ).le).symm
  have hfin := hsum.congr_of_eventuallyEq hev.symm
  rw [hfin.deriv, add_sub_cancel_left]
  calc _ ≤ MY ^ (1 / 2 : ℝ) / tipC * δ / (ρ0 / 2) := Edel_deriv_bound hδ0 hδ1 h
    _ = _ := by ring

/-- **`E0 (ii)`.** -/
theorem e0_extension : ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
      (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) ∧ (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) ∧
      ‖deriv Ψc 0 - (gamma0 : ℂ)‖ ≤ C * δ := by
  obtain ⟨ρ0, MY, ρ1, h, hρ1, hρ, hneg⟩ := good_radius
  have hMY := h.hMY
  have hC := tipC_pos
  set B : ℝ := MY ^ (1 / 2 : ℝ) * (psiBase.Mout + 1) / tipC with hB
  set D : ℝ := MY ^ (1 / 2 : ℝ) / tipC / (ρ0 / 2) with hD
  have hD0 : 0 ≤ D := div_nonneg (div_nonneg (Real.rpow_nonneg hMY.le _) hC.le) (half_pos h.pos).le
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (Real.rpow_nonneg hMY.le _) (by linarith [psiBase.hMout_nn])) hC.le
  refine ⟨ρ0, max B D + 1, h.pos, by positivity, fun δ hδ0 hδ4 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  refine ⟨psiHol δ, psiHol_differentiableOn hδ0.le hδ1.le h, fun τ hτ => psiHol_trace hδ0 hδ1 h hρ hneg hτ,
    fun z hz => ?_, ?_⟩
  · exact (psiHol_bound hδ0.le hδ1.le h (mem_ball_zero_iff.mp hz).le).trans
      ((le_max_left B D).trans (by linarith))
  · calc ‖deriv (psiHol δ) 0 - (gamma0 : ℂ)‖ ≤ D * δ := psiHol_deriv_close hδ0.le hδ1.le h
      _ ≤ (max B D + 1) * δ := mul_le_mul_of_nonneg_right ((le_max_right B D).trans (by linarith)) hδ0.le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
