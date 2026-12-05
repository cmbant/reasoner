module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipSlit

/-!
# SPIN-Z Part L (L3b): joint holomorphy of the tip function `tipG` in `(A, Δ, z)`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, "The two tip expansions",
uniformity statement `eq:L29b`: "This gives a uniform radius on compact real sets with `A > 0` and
joint holomorphy in `(v², A, Δ)` near `(0, 1, 0)`."

We continue `tipG A Δ z` (built from `csqrt`, `log`) to complex parameters `(A, Δ)`: the five
slit-plane conditions along the chain `q, s, t, y, x, x² + Δ` are open and hold at the base point
`(A, Δ, z) = (1, 0, 0)`, so there is a polydisc around it on which the continuation `tipGc` is
jointly holomorphic (Fréchet differentiable on `ℂ × ℂ × ℂ`), hence jointly continuous and
bounded on a smaller closed polydisc.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- The tip chain with complex parameters. -/
noncomputable def tipSc (A z : ℂ) : ℂ := csqrt ((A + z) / (1 - z))
noncomputable def tipTc (A z : ℂ) : ℂ := csqrt (1 + tipSc A z ^ 2)
noncomputable def tipYc (A z : ℂ) : ℂ := tipSc A z + tipTc A z
noncomputable def tipXc (A z : ℂ) : ℂ := Complex.log (tipYc A z) / π
noncomputable def tipGc (A Δ z : ℂ) : ℂ := 4 * π * (csqrt (tipXc A z ^ 2 + Δ) + tipXc A z)

lemma tipG_eq_tipGc (A Δ : ℝ) : tipG A Δ = tipGc (A : ℂ) (Δ : ℂ) := rfl

/-- The slit-plane conditions along the chain. -/
def TipGood (A Δ z : ℂ) : Prop :=
  1 - z ≠ 0 ∧ (A + z) / (1 - z) ∈ Complex.slitPlane ∧ 1 + tipSc A z ^ 2 ∈ Complex.slitPlane ∧
    tipYc A z ∈ Complex.slitPlane ∧ tipXc A z ^ 2 + Δ ∈ Complex.slitPlane

section Chain

abbrev E3 := ℂ × ℂ × ℂ

variable {A Δ z : ℂ}

lemma csqrt_diffAt_gen {f : E3 → ℂ} {x : E3} (hf : DifferentiableAt ℂ f x)
    (h : f x ∈ Complex.slitPlane) : DifferentiableAt ℂ (fun p => csqrt (f p)) x := by
  unfold csqrt
  exact hf.cpow_const h

lemma dq (h1 : 1 - z ≠ 0) :
    DifferentiableAt ℂ (fun p : E3 => (p.1 + p.2.2) / (1 - p.2.2)) (A, Δ, z) :=
  by fun_prop (disch := simpa using h1)

lemma dS (h1 : 1 - z ≠ 0) (h2 : (A + z) / (1 - z) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun p : E3 => tipSc p.1 p.2.2) (A, Δ, z) :=
  csqrt_diffAt_gen (dq h1) h2

lemma dT (h1 : 1 - z ≠ 0) (h2 : (A + z) / (1 - z) ∈ Complex.slitPlane)
    (h3 : 1 + tipSc A z ^ 2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun p : E3 => tipTc p.1 p.2.2) (A, Δ, z) :=
  csqrt_diffAt_gen (f := fun p : E3 => 1 + tipSc p.1 p.2.2 ^ 2)
    ((differentiableAt_const _).add ((dS h1 h2).pow 2)) h3

lemma dY (h : TipGood A Δ z) :
    DifferentiableAt ℂ (fun p : E3 => tipYc p.1 p.2.2) (A, Δ, z) :=
  (dS h.1 h.2.1).add (dT h.1 h.2.1 h.2.2.1)

lemma dX (h : TipGood A Δ z) :
    DifferentiableAt ℂ (fun p : E3 => tipXc p.1 p.2.2) (A, Δ, z) :=
  by
  unfold tipXc
  have := (dY h).clog h.2.2.2.1
  fun_prop

lemma dG (h : TipGood A Δ z) :
    DifferentiableAt ℂ (fun p : E3 => tipGc p.1 p.2.1 p.2.2) (A, Δ, z) := by
  have h4 : DifferentiableAt ℂ (fun p : E3 => tipXc p.1 p.2.2 ^ 2 + p.2.1) (A, Δ, z) :=
    ((dX h).pow 2).add (by fun_prop)
  have h5 := csqrt_diffAt_gen h4 h.2.2.2.2
  unfold tipGc
  exact (differentiableAt_const _).mul (h5.add (dX h))

/-- `TipGood` is an open condition. -/
lemma tipGood_eventually (h : TipGood A Δ z) :
    ∀ᶠ p in 𝓝 ((A, Δ, z) : E3), TipGood p.1 p.2.1 p.2.2 := by
  have hopen := Complex.isOpen_slitPlane
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hh : TipGood A Δ z := ⟨h1, h2, h3, h4, h5⟩
  have e1 : ∀ᶠ p in 𝓝 ((A, Δ, z) : E3), 1 - p.2.2 ≠ 0 := by
    have : ContinuousAt (fun p : E3 => 1 - p.2.2) (A, Δ, z) := by fun_prop
    exact this.eventually_ne h1
  have e2 : ∀ᶠ p in 𝓝 ((A, Δ, z) : E3), (p.1 + p.2.2) / (1 - p.2.2) ∈ Complex.slitPlane :=
    (dq (A := A) (Δ := Δ) h1).continuousAt.eventually_mem (hopen.mem_nhds h2)
  have e3 : ∀ᶠ p in 𝓝 ((A, Δ, z) : E3), 1 + tipSc p.1 p.2.2 ^ 2 ∈ Complex.slitPlane :=
    (((differentiableAt_const (1 : ℂ)).add ((dS h1 h2).pow 2)).continuousAt).eventually_mem
      (hopen.mem_nhds h3)
  have e4 : ∀ᶠ p in 𝓝 ((A, Δ, z) : E3), tipYc p.1 p.2.2 ∈ Complex.slitPlane :=
    (dY hh).continuousAt.eventually_mem (hopen.mem_nhds h4)
  have e5 : ∀ᶠ p in 𝓝 ((A, Δ, z) : E3), tipXc p.1 p.2.2 ^ 2 + p.2.1 ∈ Complex.slitPlane :=
    ((((dX hh).pow 2).add
      (by fun_prop : DifferentiableAt ℂ (fun p : E3 => p.2.1) (A, Δ, z))).continuousAt).eventually_mem
      (hopen.mem_nhds h5)
  filter_upwards [e1, e2, e3, e4, e5] with p a1 a2 a3 a4 a5
  exact ⟨a1, a2, a3, a4, a5⟩

end Chain

lemma tipGood_base : TipGood 1 0 0 := by
  have hslit : ∀ x : ℝ, 0 < x → ((x : ℝ) : ℂ) ∈ Complex.slitPlane := fun x hx =>
    Complex.ofReal_mem_slitPlane.2 hx
  have hS : tipSc 1 0 = ((1 : ℝ) : ℂ) := by
    unfold tipSc
    have : ((1 : ℂ) + 0) / (1 - 0) = ((1 : ℝ) : ℂ) := by simp
    rw [this, csqrt_ofReal zero_le_one]; simp
  have h2 : (1 : ℂ) + tipSc 1 0 ^ 2 = ((2 : ℝ) : ℂ) := by rw [hS]; push_cast; norm_num
  have hT : tipTc 1 0 = ((√2 : ℝ) : ℂ) := by
    unfold tipTc; rw [h2, csqrt_ofReal (by norm_num)]
  have hY : tipYc 1 0 = ((1 + √2 : ℝ) : ℂ) := by
    unfold tipYc; rw [hS, hT]; push_cast; rfl
  have hypos : 0 < 1 + √2 := by positivity
  have hX : tipXc 1 0 = ((Real.log (1 + √2) / π : ℝ) : ℂ) := by
    unfold tipXc; rw [hY, ← Complex.ofReal_log hypos.le, ← Complex.ofReal_div]
  have hxpos : 0 < Real.log (1 + √2) / π := by
    have : 0 < √2 := by positivity
    exact div_pos (Real.log_pos (by linarith)) Real.pi_pos
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · have : ((1 : ℂ) + 0) / (1 - 0) = ((1 : ℝ) : ℂ) := by simp
    rw [this]; exact hslit 1 one_pos
  · rw [h2]; exact hslit 2 (by norm_num)
  · rw [hY]; exact hslit _ hypos
  · rw [hX]
    have : ((Real.log (1 + √2) / π : ℝ) : ℂ) ^ 2 + 0 = (((Real.log (1 + √2) / π) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]; exact hslit _ (by positivity)

/-- A polydisc around `(A, Δ, z) = (1, 0, 0)` on which the chain is good. -/
lemma exists_tipGood_ball : ∃ R : ℝ, 0 < R ∧ ∀ p : E3, dist p (1, 0, 0) < R →
    TipGood p.1 p.2.1 p.2.2 := by
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.1 (tipGood_eventually tipGood_base)
  exact ⟨R, hR, fun p hp => h hp⟩

/-- Cauchy–Lipschitz: a function holomorphic and bounded by `M` on `ball c (2δ)` is
`M/δ`-Lipschitz on `ball c δ`. -/
lemma lip_ball {g : ℂ → ℂ} {c : ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hd : ∀ w ∈ ball c (2 * δ), DifferentiableAt ℂ g w) (hM : ∀ w ∈ ball c (2 * δ), ‖g w‖ ≤ M)
    {a b : ℂ} (ha : a ∈ ball c δ) (hb : b ∈ ball c δ) : ‖g a - g b‖ ≤ M / δ * ‖a - b‖ := by
  have hbd : ∀ w ∈ ball c δ, ‖deriv g w‖ ≤ M / δ := by
    intro w hw
    have hsub : closedBall w δ ⊆ ball c (2 * δ) := by
      intro z hz
      rw [mem_closedBall] at hz
      rw [mem_ball] at hw ⊢
      calc dist z c ≤ dist z w + dist w c := dist_triangle _ _ _
        _ < 2 * δ := by linarith
    have hdc : DiffContOnCl ℂ g (ball w δ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hδ.ne']
      exact fun z hz => (hd z (hsub hz)).differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc
      (fun z hz => hM z (hsub (sphere_subset_closedBall hz)))
  have := (convex_ball c δ).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd x (ball_subset_ball (by linarith) hx)) hbd hb ha
  exact this

/-- Uniform bound, regularity and parameter-Lipschitz estimate for the continuation `tipGc`
near `(A, Δ, z) = (1, 0, 0)`. -/
theorem tipGc_uniform : ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧
    (∀ A Δ z : ℂ, ‖A - 1‖ ≤ ρ → ‖Δ‖ ≤ ρ → ‖z‖ ≤ ρ → ‖tipGc A Δ z‖ ≤ M) ∧
    (∀ A Δ z : ℂ, ‖A - 1‖ < ρ → ‖Δ‖ < ρ → ‖z‖ < ρ → DifferentiableAt ℂ (tipGc A Δ) z) ∧
    (∀ A Δ z : ℂ, ‖A - 1‖ < ρ / 2 → ‖Δ‖ < ρ / 2 → ‖z‖ ≤ ρ →
      ‖tipGc A Δ z - tipGc 1 0 z‖ ≤ 4 * M / ρ * (‖A - 1‖ + ‖Δ‖)) := by
  obtain ⟨R, hR, hgood⟩ := exists_tipGood_ball
  set ρ := R / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hdist : ∀ A Δ z : ℂ, ‖A - 1‖ ≤ ρ → ‖Δ‖ ≤ ρ → ‖z‖ ≤ ρ →
      dist ((A, Δ, z) : E3) (1, 0, 0) < R := by
    intro A Δ z h1 h2 h3
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_eq_norm, sub_zero]
    refine max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hcont : ContinuousOn (fun p : E3 => tipGc p.1 p.2.1 p.2.2) (closedBall (1, 0, 0) ρ) := by
    intro p hp
    have hp' : dist p (1, 0, 0) < R := by rw [mem_closedBall] at hp; linarith
    exact (dG (hgood p hp')).continuousAt.continuousWithinAt
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall ((1, 0, 0) : E3) ρ).exists_bound_of_continuousOn hcont
  set M := max M0 0 with hMdef
  have hM : ∀ A Δ z : ℂ, ‖A - 1‖ ≤ ρ → ‖Δ‖ ≤ ρ → ‖z‖ ≤ ρ → ‖tipGc A Δ z‖ ≤ M := by
    intro A Δ z h1 h2 h3
    have hmem : ((A, Δ, z) : E3) ∈ closedBall ((1, 0, 0) : E3) ρ := by
      rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
      simp only [dist_eq_norm, sub_zero]
      exact max_le h1 (max_le h2 h3)
    exact (hM0 _ hmem).trans (le_max_left _ _)
  have hdiffz : ∀ A Δ z : ℂ, ‖A - 1‖ < ρ → ‖Δ‖ < ρ → ‖z‖ < ρ →
      DifferentiableAt ℂ (tipGc A Δ) z := by
    intro A Δ z h1 h2 h3
    have := dG (hgood (A, Δ, z) (hdist A Δ z h1.le h2.le h3.le))
    exact DifferentiableAt.comp (g := fun p : E3 => tipGc p.1 p.2.1 p.2.2)
      (f := fun w : ℂ => ((A, Δ, w) : E3)) z this (by fun_prop)
  have hdiffA : ∀ A Δ z : ℂ, ‖A - 1‖ ≤ ρ → ‖Δ‖ ≤ ρ → ‖z‖ ≤ ρ →
      DifferentiableAt ℂ (fun w => tipGc w Δ z) A ∧ DifferentiableAt ℂ (fun w => tipGc A w z) Δ := by
    intro A Δ z h1 h2 h3
    have := dG (hgood (A, Δ, z) (hdist A Δ z h1 h2 h3))
    exact ⟨DifferentiableAt.comp (g := fun p : E3 => tipGc p.1 p.2.1 p.2.2)
        (f := fun w : ℂ => ((w, Δ, z) : E3)) A this (by fun_prop),
      DifferentiableAt.comp (g := fun p : E3 => tipGc p.1 p.2.1 p.2.2)
        (f := fun w : ℂ => ((A, w, z) : E3)) Δ this (by fun_prop)⟩
  refine ⟨ρ, M, hρ0, le_max_right _ _, hM, hdiffz, ?_⟩
  intro A Δ z hA hΔ hz
  have hρ2 : 0 < ρ / 2 := by positivity
  have hmemA : ∀ w ∈ ball (1 : ℂ) (2 * (ρ / 2)), ‖w - 1‖ ≤ ρ := by
    intro w hw; rw [mem_ball, dist_eq_norm] at hw; linarith
  have hmemD : ∀ w ∈ ball (0 : ℂ) (2 * (ρ / 2)), ‖w‖ ≤ ρ := by
    intro w hw; rw [mem_ball, dist_zero_right] at hw; linarith
  -- vary `A` at fixed `Δ`
  have h1 : ‖tipGc A Δ z - tipGc 1 Δ z‖ ≤ M / (ρ / 2) * ‖A - 1‖ := by
    have hΔρ : ‖Δ‖ ≤ ρ := by linarith
    refine lip_ball (g := fun w => tipGc w Δ z) (c := 1) hρ2 ?_ ?_ ?_ ?_
    · intro w hw; exact (hdiffA w Δ z (hmemA w hw) hΔρ hz).1
    · intro w hw; exact hM w Δ z (hmemA w hw) hΔρ hz
    · rw [mem_ball, dist_eq_norm]; exact hA
    · rw [mem_ball, dist_eq_norm]; simpa using hρ2
  have h2 : ‖tipGc 1 Δ z - tipGc 1 0 z‖ ≤ M / (ρ / 2) * ‖Δ‖ := by
    have := lip_ball (g := fun w => tipGc 1 w z) (c := 0) (M := M) (a := Δ) (b := 0) hρ2
      (fun w hw => (hdiffA 1 w z (by simpa using hρ0.le) (hmemD w hw) hz).2)
      (fun w hw => hM 1 w z (by simpa using hρ0.le) (hmemD w hw) hz)
      (by rw [mem_ball, dist_zero_right]; exact hΔ)
      (by rw [mem_ball, dist_zero_right]; simpa using hρ2)
    simpa using this
  have hc : M / (ρ / 2) = 2 * M / ρ := by field_simp
  calc ‖tipGc A Δ z - tipGc 1 0 z‖
      ≤ ‖tipGc A Δ z - tipGc 1 Δ z‖ + ‖tipGc 1 Δ z - tipGc 1 0 z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * M / ρ * ‖A - 1‖ + 2 * M / ρ * ‖Δ‖ := by rw [hc] at h1 h2; linarith
    _ ≤ 4 * M / ρ * (‖A - 1‖ + ‖Δ‖) := by
        have : 0 ≤ M / ρ := div_nonneg (le_max_right _ _) hρ0.le
        have e1 : 4 * M / ρ = 4 * (M / ρ) := by ring
        have e2 : 2 * M / ρ = 2 * (M / ρ) := by ring
        rw [e1, e2]
        nlinarith [norm_nonneg (A - 1), norm_nonneg Δ, mul_nonneg this (norm_nonneg (A - 1)),
          mul_nonneg this (norm_nonneg Δ)]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tipGc_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipGc_uniform

end FormalResearch.ModularBootstrap.Spin.SpinZ
