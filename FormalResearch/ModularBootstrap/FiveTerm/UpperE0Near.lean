module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Ext

/-!
# FIVE-U package E0 (iii): decay estimates near the tip (`0 < τ ≤ ρ₀/4`) by Cauchy estimates

`psiDelta δ` is the real trace of the holomorphic `psiHol δ` on `(0, ρ₀)`, with `‖psiHol δ‖ ≤ B` on `ball 0 ρ₀`; so its first two derivatives
are bounded on `(0, ρ₀/4]` by Cauchy's estimates.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- Cauchy estimates for `f` and `f'`. -/
lemma cauchy_bounds {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ B) :
    (∀ z : ℂ, ‖z‖ ≤ R / 2 → ‖deriv f z‖ ≤ B / (R / 4)) ∧
      (∀ z : ℂ, ‖z‖ ≤ R / 4 → ‖deriv (deriv f) z‖ ≤ B / (R / 4) / (R / 4)) := by
  have h4 : 0 < R / 4 := by positivity
  have first : ∀ z : ℂ, ‖z‖ ≤ R / 2 → ‖deriv f z‖ ≤ B / (R / 4) := by
    intro z hz
    have hsub : closedBall z (R / 4) ⊆ ball (0 : ℂ) R := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < R := by linarith
    have hdc : DiffContOnCl ℂ f (ball z (R / 4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ h4.ne']
      exact hd.mono hsub
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h4 hdc (fun w hw => ?_)
    exact hb w (hsub (sphere_subset_closedBall hw))
  refine ⟨first, fun z hz => ?_⟩
  have hd' : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) R) := hd.deriv isOpen_ball
  have hsub : closedBall z (R / 4) ⊆ ball (0 : ℂ) R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < R := by linarith
  have hdc : DiffContOnCl ℂ (deriv f) (ball z (R / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ h4.ne']
    exact hd'.mono hsub
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h4 hdc (fun w hw => ?_)
  apply first
  have := mem_sphere_iff_norm.mp hw
  calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
    _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ R / 2 := by linarith

lemma deriv_eq_re {f : ℂ → ℂ} {φ : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℂ f (t : ℂ))
    (hev : φ =ᶠ[𝓝 t] fun x : ℝ => (f (x : ℂ)).re) : deriv φ t = (deriv f (t : ℂ)).re :=
  ((hf.hasDerivAt.real_of_complex).congr_of_eventuallyEq hev).deriv

/-- **Near-tip bounds.**  For `0 < τ ≤ ρ₀/4`: `|Ψ| ≤ B`, `|Ψ'| ≤ B/(ρ₀/4)`, `|Ψ''| ≤ B/(ρ₀/4)²`. -/
theorem near_bounds {δ ρ0 MY : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : Rad ρ0 MY) {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ ρ0 / 4) :
    |psiDelta δ τ| ≤ MY ^ (1 / 2 : ℝ) * (psiBase.Mout + 1) / tipC ∧
      |deriv (psiDelta δ) τ| ≤ (MY ^ (1 / 2 : ℝ) * (psiBase.Mout + 1) / tipC) / (ρ0 / 4) ∧
      |deriv (deriv (psiDelta δ)) τ| ≤ (MY ^ (1 / 2 : ℝ) * (psiBase.Mout + 1) / tipC) / (ρ0 / 4) / (ρ0 / 4) := by
  set B : ℝ := MY ^ (1 / 2 : ℝ) * (psiBase.Mout + 1) / tipC with hB
  have hd := psiHol_differentiableOn hδ0.le hδ1.le h
  have hb : ∀ z ∈ ball (0 : ℂ) ρ0, ‖psiHol δ z‖ ≤ B := fun z hz =>
    psiHol_bound hδ0.le hδ1.le h (mem_ball_zero_iff.mp hz).le
  obtain ⟨c1, c2⟩ := cauchy_bounds h.pos hd hb
  have hρ4 : τ < ρ0 := by linarith [h.pos]
  -- real trace on `(0, ρ₀)`
  have hreal : ∀ t : ℝ, 0 < t → t < ρ0 → psiHol δ (t : ℂ) = ((psiDelta δ t : ℝ) : ℂ) := fun t ht0 ht1 => by
    rw [psiHol_real h (by rw [abs_of_pos ht0]; exact ht1.le), psiDelta_pos h ht0 ht1]
  have hre : ∀ t : ℝ, 0 < t → t < ρ0 → (psiHol δ (t : ℂ)).re = psiDelta δ t := fun t ht0 ht1 => by
    rw [hreal t ht0 ht1]; simp
  have hdiffAt : ∀ t : ℝ, 0 < t → t < ρ0 → DifferentiableAt ℂ (psiHol δ) (t : ℂ) := fun t ht0 ht1 =>
    hd.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1))
  have hevIoo : ∀ t : ℝ, 0 < t → t < ρ0 → ∀ᶠ x : ℝ in 𝓝 t, 0 < x ∧ x < ρ0 := fun t ht0 ht1 =>
    Ioo_mem_nhds ht0 ht1
  have hfirst : ∀ t : ℝ, 0 < t → t < ρ0 → deriv (psiDelta δ) t = (deriv (psiHol δ) (t : ℂ)).re := by
    intro t ht0 ht1
    apply deriv_eq_re (hdiffAt t ht0 ht1)
    filter_upwards [hevIoo t ht0 ht1] with x hx
    exact (hre x hx.1 hx.2).symm
  have hdd : DifferentiableOn ℂ (deriv (psiHol δ)) (ball (0 : ℂ) ρ0) := hd.deriv isOpen_ball
  have hsecond : deriv (deriv (psiDelta δ)) τ = (deriv (deriv (psiHol δ)) (τ : ℂ)).re := by
    have hdA : DifferentiableAt ℂ (deriv (psiHol δ)) (τ : ℂ) :=
      hdd.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]; exact hρ4))
    apply deriv_eq_re hdA
    filter_upwards [hevIoo τ hτ0 hρ4] with x hx
    exact hfirst x hx.1 hx.2
  have hnτ : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
  refine ⟨?_, ?_, ?_⟩
  · have := (psiHol_bound hδ0.le hδ1.le h (τ := (τ : ℂ)) (by rw [hnτ]; linarith [h.pos]))
    rw [← hre τ hτ0 hρ4]
    exact (Complex.abs_re_le_norm _).trans this
  · rw [hfirst τ hτ0 hρ4]
    exact (Complex.abs_re_le_norm _).trans (c1 _ (by rw [hnτ]; linarith [h.pos]))
  · rw [hsecond]
    exact (Complex.abs_re_le_norm _).trans (c2 _ (by rw [hnτ]; exact hτ))

/-- **Near-tip bounds for any `D : OuterTipDatum`** (`0 < τ ≤ ρ₀/4`):
`|Ψ| ≤ B`, `|Ψ'| ≤ B/(ρ₀/4)`, `|Ψ''| ≤ B/(ρ₀/4)²`. -/
theorem near_boundsOf (D : OuterTipDatum) {δ ρ0 MY : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : RadOf D ρ0 MY) {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ ρ0 / 4) :
    |psiDeltaOf D δ τ| ≤ MY ^ (1 / 2 : ℝ) * (D.Mout + 1) / tipC ∧
      |deriv (psiDeltaOf D δ) τ| ≤ (MY ^ (1 / 2 : ℝ) * (D.Mout + 1) / tipC) / (ρ0 / 4) ∧
      |deriv (deriv (psiDeltaOf D δ)) τ| ≤ (MY ^ (1 / 2 : ℝ) * (D.Mout + 1) / tipC) / (ρ0 / 4) / (ρ0 / 4) := by
  set B : ℝ := MY ^ (1 / 2 : ℝ) * (D.Mout + 1) / tipC with hB
  have hd := psiHolOf_differentiableOn D hδ0.le hδ1.le h
  have hb : ∀ z ∈ ball (0 : ℂ) ρ0, ‖psiHolOf D δ z‖ ≤ B := fun z hz =>
    psiHolOf_bound D hδ0.le hδ1.le h (mem_ball_zero_iff.mp hz).le
  obtain ⟨c1, c2⟩ := cauchy_bounds h.pos hd hb
  have hρ4 : τ < ρ0 := by linarith [h.pos]
  have hreal : ∀ t : ℝ, 0 < t → t < ρ0 → psiHolOf D δ (t : ℂ) = ((psiDeltaOf D δ t : ℝ) : ℂ) := fun t ht0 ht1 => by
    rw [psiHolOf_real D h (by rw [abs_of_pos ht0]; exact ht1.le), psiDeltaOf_pos D h ht0 ht1]
  have hre : ∀ t : ℝ, 0 < t → t < ρ0 → (psiHolOf D δ (t : ℂ)).re = psiDeltaOf D δ t := fun t ht0 ht1 => by
    rw [hreal t ht0 ht1]; simp
  have hdiffAt : ∀ t : ℝ, 0 < t → t < ρ0 → DifferentiableAt ℂ (psiHolOf D δ) (t : ℂ) := fun t ht0 ht1 =>
    hd.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1))
  have hevIoo : ∀ t : ℝ, 0 < t → t < ρ0 → ∀ᶠ x : ℝ in 𝓝 t, 0 < x ∧ x < ρ0 := fun t ht0 ht1 =>
    Ioo_mem_nhds ht0 ht1
  have hfirst : ∀ t : ℝ, 0 < t → t < ρ0 → deriv (psiDeltaOf D δ) t = (deriv (psiHolOf D δ) (t : ℂ)).re := by
    intro t ht0 ht1
    apply deriv_eq_re (hdiffAt t ht0 ht1)
    filter_upwards [hevIoo t ht0 ht1] with x hx
    exact (hre x hx.1 hx.2).symm
  have hdd : DifferentiableOn ℂ (deriv (psiHolOf D δ)) (ball (0 : ℂ) ρ0) := hd.deriv isOpen_ball
  have hsecond : deriv (deriv (psiDeltaOf D δ)) τ = (deriv (deriv (psiHolOf D δ)) (τ : ℂ)).re := by
    have hdA : DifferentiableAt ℂ (deriv (psiHolOf D δ)) (τ : ℂ) :=
      hdd.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]; exact hρ4))
    apply deriv_eq_re hdA
    filter_upwards [hevIoo τ hτ0 hρ4] with x hx
    exact hfirst x hx.1 hx.2
  have hnτ : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
  refine ⟨?_, ?_, ?_⟩
  · have := (psiHolOf_bound D hδ0.le hδ1.le h (τ := (τ : ℂ)) (by rw [hnτ]; linarith [h.pos]))
    rw [← hre τ hτ0 hρ4]
    exact (Complex.abs_re_le_norm _).trans this
  · rw [hfirst τ hτ0 hρ4]
    exact (Complex.abs_re_le_norm _).trans (c1 _ (by rw [hnτ]; linarith [h.pos]))
  · rw [hsecond]
    exact (Complex.abs_re_le_norm _).trans (c2 _ (by rw [hnτ]; exact hτ))

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
