module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main

/-!
# FIVE-U assembly package A2, the quadratic Taylor expansion of `Ψ_δ` at `0` (Lemma C10 (3))

From `E0` (the holomorphic extension `Ψc` of `Ψ_δ`, `‖Ψc‖ ≤ C` on `|τ| < τ_0`, `‖Ψc'(0) - γ_0‖ ≤ C δ`) a Cauchy estimate for
`Ψc''` on `|τ| ≤ τ_0/4` gives, uniformly in `δ ∈ (0, 1/4)` and for real `|τ| ≤ T = τ_0/4`,
`|Ψ_δ(τ) - Ψ_δ(0) - γ_0 τ| ≤ M τ² + M δ |τ|`, together with the uniform bound `|Ψ_δ(τ)| ≤ M` for `τ > 0`
(`psi_package`).  Class: proved.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA2
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- Cauchy estimate for the derivative of a function holomorphic and bounded on `ball 0 R`, at a point `w` with
`‖w‖ + ρ < R`. -/
lemma cauchy_deriv_bound {f : ℂ → ℂ} {R B ρ : ℝ} {w : ℂ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (hB : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ B) (hρ : 0 < ρ) (hw : ‖w‖ + ρ < R) : ‖deriv f w‖ ≤ B / ρ := by
  have hsub : closedBall w ρ ⊆ ball (0 : ℂ) R := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h1 : ‖z - w‖ ≤ ρ := by
      have := mem_closedBall_iff_norm.mp hz
      exact this
    calc ‖z‖ = ‖(z - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ < R := by linarith
  have hdc : DiffContOnCl ℂ f (ball w ρ) := by
    refine ⟨hf.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball w hρ.ne']
    exact hf.continuousOn.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc
    (fun z hz => hB z (hsub (sphere_subset_closedBall hz)))

/-- Quadratic Taylor remainder at `0` from a bound on `ball 0 R`: `‖f z - f 0 - f'(0) z‖ ≤ (32 B/R²) ‖z‖²` for `‖z‖ ≤ R/4`. -/
lemma taylor_two {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hB : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ R / 4) :
    ‖f z - f 0 - deriv f 0 * z‖ ≤ 32 * B / R ^ 2 * ‖z‖ ^ 2 := by
  have hdf : DifferentiableOn ℂ (deriv f) (ball 0 R) := hf.deriv isOpen_ball
  -- first derivative bound on `ball 0 (R/2)`
  have h1 : ∀ w ∈ ball (0 : ℂ) (R / 2), ‖deriv f w‖ ≤ 4 * B / R := by
    intro w hw
    have hw' : ‖w‖ < R / 2 := mem_ball_zero_iff.mp hw
    have := cauchy_deriv_bound hf hB (ρ := R / 4) (w := w) (by positivity) (by linarith)
    calc ‖deriv f w‖ ≤ B / (R / 4) := this
      _ = 4 * B / R := by field_simp
  have hdf2 : DifferentiableOn ℂ (deriv f) (ball 0 (R / 2)) :=
    hdf.mono (ball_subset_ball (by linarith))
  have h2 : ∀ w : ℂ, ‖w‖ ≤ R / 4 → ‖deriv (deriv f) w‖ ≤ 32 * B / R ^ 2 := by
    intro w hw
    have := cauchy_deriv_bound hdf2 h1 (ρ := R / 8) (w := w) (by positivity) (by linarith)
    calc ‖deriv (deriv f) w‖ ≤ 4 * B / R / (R / 8) := this
      _ = 32 * B / R ^ 2 := by field_simp; ring
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_ball_self hR))
  set M2 : ℝ := 32 * B / R ^ 2 with hM2
  have hM2n : 0 ≤ M2 := by positivity
  have hball : ∀ w : ℂ, ‖w‖ ≤ R / 4 → w ∈ ball (0 : ℂ) R := fun w hw => by
    rw [mem_ball_zero_iff]; linarith
  -- Lipschitz bound for `f'`
  have h3 : ∀ w : ℂ, ‖w‖ ≤ R / 4 → ‖deriv f w - deriv f 0‖ ≤ M2 * ‖w‖ := by
    intro w hw
    have hconv : Convex ℝ (closedBall (0 : ℂ) (R / 4)) := convex_closedBall _ _
    have := hconv.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (C := M2)
      (fun x hx => (hdf.differentiableAt (isOpen_ball.mem_nhds (hball x (mem_closedBall_zero_iff.mp hx)))))
      (fun x hx => h2 x (mem_closedBall_zero_iff.mp hx))
      (x := 0) (y := w) (mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.mpr hw)
    simpa using this
  -- the Taylor remainder
  set g : ℂ → ℂ := fun w => f w - f 0 - deriv f 0 * w with hg
  have hgd : ∀ w : ℂ, ‖w‖ ≤ R / 4 → HasDerivAt g (deriv f w - deriv f 0) w := by
    intro w hw
    have hfd : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hball w hw))).hasDerivAt
    have h2 : HasDerivAt g (deriv f w - deriv f 0 * 1) w :=
      (hfd.sub_const (f 0)).sub ((hasDerivAt_id w).const_mul (deriv f 0))
    exact h2.congr_deriv (by ring)
  have hconv : Convex ℝ (closedBall (0 : ℂ) ‖z‖) := convex_closedBall _ _
  have hgz := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (C := M2 * ‖z‖)
    (f' := fun w => deriv f w - deriv f 0)
    (fun w hw => (hgd w ((mem_closedBall_zero_iff.mp hw).trans hz)).hasDerivWithinAt)
    (fun w hw => by
      have hw' := mem_closedBall_zero_iff.mp hw
      calc ‖deriv f w - deriv f 0‖ ≤ M2 * ‖w‖ := h3 w (hw'.trans hz)
        _ ≤ M2 * ‖z‖ := mul_le_mul_of_nonneg_left hw' hM2n)
    (x := 0) (y := z) (by simp) (by simp)
  have hg0 : g 0 = 0 := by simp [hg]
  have : ‖g z‖ ≤ M2 * ‖z‖ * ‖z‖ := by simpa [hg0] using hgz
  calc ‖f z - f 0 - deriv f 0 * z‖ = ‖g z‖ := rfl
    _ ≤ M2 * ‖z‖ * ‖z‖ := this
    _ = M2 * ‖z‖ ^ 2 := by ring

/-- **The tip chart `Ψ_δ` over `D : OuterTipDatum`: boundedness on `τ > 0` and quadratic Taylor expansion at `0`**,
uniformly in `δ ∈ (0, 1/4)`.  Source: `E0Of D` (Lemma C10 (3), `ctu:tip-window`).  Class: proved. -/
lemma psi_packageOf (D : OuterStrip.OuterTipDatum) (e0 : UpperE0.E0Of D) :
    ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      (∀ τ : ℝ, 0 < τ → |UpperE0.psiDeltaOf D δ τ| ≤ M) ∧
      ∀ τ : ℝ, |τ| ≤ T → |UpperE0.psiDeltaOf D δ τ - UpperE0.psiDeltaOf D δ 0 - D.gamma0 * τ| ≤
        M * τ ^ 2 + M * δ * |τ| := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := e0
  refine ⟨τ0 / 4, 32 * C / τ0 ^ 2 + C, by positivity, by positivity, fun δ hδ0 hδ4 => ?_⟩
  obtain ⟨⟨Ψc, hdiff, htr, hbd, hdγ⟩, hdec⟩ := h δ hδ0 hδ4
  have hM2 : 0 ≤ 32 * C / τ0 ^ 2 := by positivity
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := (hdec τ hτ).1
    have hp : (1 + τ) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc |UpperE0.psiDeltaOf D δ τ| ≤ C * (1 + τ) ^ (-(1 / 2) : ℝ) := this
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hp hC.le
      _ ≤ 32 * C / τ0 ^ 2 + C := by linarith
  · have hz : ‖(τ : ℂ)‖ ≤ τ0 / 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ
    have hlt : |τ| < τ0 := by linarith
    have hT := taylor_two hτ0 hdiff hbd hz
    rw [Complex.norm_real, Real.norm_eq_abs] at hT
    have e1 : Ψc (τ : ℂ) = (UpperE0.psiDeltaOf D δ τ : ℂ) := htr τ hlt
    have e0' : Ψc 0 = (UpperE0.psiDeltaOf D δ 0 : ℂ) := by
      have := htr 0 (by simpa using hτ0)
      simpa using this
    have hcl : ((UpperE0.psiDeltaOf D δ τ - UpperE0.psiDeltaOf D δ 0 - D.gamma0 * τ : ℝ) : ℂ) =
        (Ψc (τ : ℂ) - Ψc 0 - deriv Ψc 0 * (τ : ℂ)) + (deriv Ψc 0 - (D.gamma0 : ℂ)) * (τ : ℂ) := by
      rw [e1, e0']; push_cast; ring
    have hn : |UpperE0.psiDeltaOf D δ τ - UpperE0.psiDeltaOf D δ 0 - D.gamma0 * τ| ≤
        ‖Ψc (τ : ℂ) - Ψc 0 - deriv Ψc 0 * (τ : ℂ)‖ + ‖deriv Ψc 0 - (D.gamma0 : ℂ)‖ * |τ| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hcl]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hd := hdγ
    calc |UpperE0.psiDeltaOf D δ τ - UpperE0.psiDeltaOf D δ 0 - D.gamma0 * τ|
        ≤ ‖Ψc (τ : ℂ) - Ψc 0 - deriv Ψc 0 * (τ : ℂ)‖ + ‖deriv Ψc 0 - (D.gamma0 : ℂ)‖ * |τ| := hn
      _ ≤ 32 * C / τ0 ^ 2 * |τ| ^ 2 + C * δ * |τ| := by
        gcongr
      _ ≤ (32 * C / τ0 ^ 2 + C) * τ ^ 2 + (32 * C / τ0 ^ 2 + C) * δ * |τ| := by
        rw [sq_abs]
        have h1 : 0 ≤ C * τ ^ 2 := by positivity
        have h2 : 0 ≤ 32 * C / τ0 ^ 2 * δ * |τ| := by positivity
        nlinarith only [h1, h2]

/-- **The tip chart `Ψ_δ`: boundedness on `τ > 0` and the quadratic Taylor expansion at `0`**, uniformly in `δ ∈ (0, 1/4)`.
Source: `E0` (Lemma C10 (3), the quadratic `Ψ_δ` expansion).  Class: proved. -/
lemma psi_package (e0 : E0) : ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    (∀ τ : ℝ, 0 < τ → |psiDelta δ τ| ≤ M) ∧
    ∀ τ : ℝ, |τ| ≤ T → |psiDelta δ τ - psiDelta δ 0 - gamma0 * τ| ≤ M * τ ^ 2 + M * δ * |τ| := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := e0
  refine ⟨τ0 / 4, 32 * C / τ0 ^ 2 + C, by positivity, by positivity, fun δ hδ0 hδ4 => ?_⟩
  obtain ⟨⟨Ψc, hdiff, htr, hbd, hdγ⟩, hdec⟩ := h δ hδ0 hδ4
  have hM2 : 0 ≤ 32 * C / τ0 ^ 2 := by positivity
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := (hdec τ hτ).1
    have hp : (1 + τ) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc |psiDelta δ τ| ≤ C * (1 + τ) ^ (-(1 / 2) : ℝ) := this
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hp hC.le
      _ ≤ 32 * C / τ0 ^ 2 + C := by linarith
  · have hz : ‖(τ : ℂ)‖ ≤ τ0 / 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ
    have hlt : |τ| < τ0 := by linarith
    have hT := taylor_two hτ0 hdiff hbd hz
    rw [Complex.norm_real, Real.norm_eq_abs] at hT
    have e1 : Ψc (τ : ℂ) = (psiDelta δ τ : ℂ) := htr τ hlt
    have e0' : Ψc 0 = (psiDelta δ 0 : ℂ) := by
      have := htr 0 (by simpa using hτ0)
      simpa using this
    have hcl : ((psiDelta δ τ - psiDelta δ 0 - gamma0 * τ : ℝ) : ℂ) =
        (Ψc (τ : ℂ) - Ψc 0 - deriv Ψc 0 * (τ : ℂ)) + (deriv Ψc 0 - (gamma0 : ℂ)) * (τ : ℂ) := by
      rw [e1, e0']; push_cast; ring
    have hn : |psiDelta δ τ - psiDelta δ 0 - gamma0 * τ| ≤
        ‖Ψc (τ : ℂ) - Ψc 0 - deriv Ψc 0 * (τ : ℂ)‖ + ‖deriv Ψc 0 - (gamma0 : ℂ)‖ * |τ| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hcl]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hd := hdγ
    calc |psiDelta δ τ - psiDelta δ 0 - gamma0 * τ|
        ≤ ‖Ψc (τ : ℂ) - Ψc 0 - deriv Ψc 0 * (τ : ℂ)‖ + ‖deriv Ψc 0 - (gamma0 : ℂ)‖ * |τ| := hn
      _ ≤ 32 * C / τ0 ^ 2 * |τ| ^ 2 + C * δ * |τ| := by
        gcongr
      _ ≤ (32 * C / τ0 ^ 2 + C) * τ ^ 2 + (32 * C / τ0 ^ 2 + C) * δ * |τ| := by
        rw [sq_abs]
        have h1 : 0 ≤ C * τ ^ 2 := by positivity
        have h2 : 0 ≤ 32 * C / τ0 ^ 2 * δ * |τ| := by positivity
        nlinarith only [h1, h2]

end FormalResearch.ModularBootstrap.FiveTerm.UpperA2
