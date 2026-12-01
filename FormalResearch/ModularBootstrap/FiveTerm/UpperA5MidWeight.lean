module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv

/-! # A5 step (2): jets of the real part of a bounded holomorphic weight along a real curve

If `A` is holomorphic on `ball 0 R'` with `‖A‖ ≤ C` and `u : ℝ → ℝ` stays in `[-R'/2, R'/2]`, then
`g t = Re A(u t)` has a first and second derivative with `|g| ≤ C`, `|g'| ≤ 4C/R' |u'|`,
`|g''| ≤ 64 C/R'^2 |u'|^2 + 8 C/R' |u''|` (Cauchy estimates).  Class: proved. -/

@[expose] public section

open Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidWeight

/-- Cauchy bound for the derivative of a bounded holomorphic function on a sub-disc. -/
lemma cauchy_deriv {A : ℂ → ℂ} {R C r : ℝ} (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R))
    {z : ℂ} (hr : 0 < r) (hz : ‖z‖ + r < R) (hC : ∀ w ∈ closedBall z r, ‖A w‖ ≤ C) :
    ‖deriv A z‖ ≤ C / r := by
  have hsub : closedBall z r ⊆ ball (0 : ℂ) R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < R := by linarith
  have hd : DiffContOnCl ℂ A (ball z r) := by
    refine DifferentiableOn.diffContOnCl ?_
    exact hA.mono (fun w hw => hsub (closure_ball_subset_closedBall hw))
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd (fun w hw => hC w (sphere_subset_closedBall hw))

/-- The weight along a real curve: two derivatives and bounds. -/
theorem weight_jets {A : ℂ → ℂ} {R C : ℝ} (hR : 0 < R) (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R))
    (hC : ∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ C) {u u1 u2 : ℝ → ℝ} {S : Set ℝ}
    (hu : ∀ t ∈ S, HasDerivAt u (u1 t) t) (hu1 : ∀ t ∈ S, HasDerivAt u1 (u2 t) t)
    (hb : ∀ t ∈ S, |u t| ≤ R / 2) :
    ∃ g g1 g2 : ℝ → ℝ, (∀ t ∈ S, g t = (A ((u t : ℝ) : ℂ)).re) ∧
      (∀ t ∈ S, HasDerivAt g (g1 t) t) ∧ (∀ t ∈ S, HasDerivAt g1 (g2 t) t) ∧
      (∀ t ∈ S, |g t| ≤ C) ∧ (∀ t ∈ S, |g1 t| ≤ 4 * C / R * |u1 t|) ∧
      ∀ t ∈ S, |g2 t| ≤ 64 * C / R ^ 2 * (u1 t) ^ 2 + 8 * C / R * |u2 t| := by
  have hRd : ∀ z : ℂ, ‖z‖ ≤ R / 2 → HasDerivAt A (deriv A z) z := fun z hz =>
    (hA.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))).hasDerivAt
  have hA1 : DifferentiableOn ℂ (deriv A) (ball (0 : ℂ) R) := hA.deriv isOpen_ball
  have hB1 : ∀ z : ℂ, ‖z‖ ≤ 3 * R / 4 → ‖deriv A z‖ ≤ 8 * C / R := fun z hz => by
    have := cauchy_deriv hA (C := C) (z := z) (r := R / 8) (by positivity) (by linarith) (fun w hw =>
      hC w (by
        rw [mem_closedBall, dist_eq_norm] at hw
        rw [mem_ball_zero_iff]
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ < R := by linarith))
    refine this.trans (le_of_eq ?_); field_simp
  have hB2 : ∀ z : ℂ, ‖z‖ ≤ R / 2 → ‖deriv (deriv A) z‖ ≤ 64 * C / R ^ 2 := fun z hz => by
    have := cauchy_deriv hA1 (C := 8 * C / R) (z := z) (r := R / 8) (by positivity) (by linarith) (fun w hw => hB1 w (by
      rw [mem_closedBall, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 3 * R / 4 := by linarith))
    refine this.trans (le_of_eq ?_); field_simp; ring
  have hmemb : ∀ t ∈ S, ‖((u t : ℝ) : ℂ)‖ ≤ R / 2 := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb t ht
  have hdA : ∀ z : ℂ, ‖z‖ ≤ R / 2 → HasDerivAt A (deriv A z) z := hRd
  have hdA1 : ∀ z : ℂ, ‖z‖ ≤ R / 2 → HasDerivAt (deriv A) (deriv (deriv A) z) z := fun z hz =>
    (hA1.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))).hasDerivAt
  have hcomp : ∀ {B : ℂ → ℂ} {B' : ℂ} {s : ℝ → ℝ} {s1 t : ℝ}, HasDerivAt B B' ((s t : ℝ) : ℂ) →
      HasDerivAt s s1 t → HasDerivAt (fun t => B ((s t : ℝ) : ℂ)) (B' * (s1 : ℂ)) t := by
    intro B B' s s1 t hB hs
    have h1 := hB.comp_ofReal
    have h2 := h1.scomp t hs
    have e : s1 • B' = B' * (s1 : ℂ) := by rw [Complex.real_smul, mul_comm]
    rw [e] at h2
    exact h2
  refine ⟨fun t => (A ((u t : ℝ) : ℂ)).re, fun t => (deriv A ((u t : ℝ) : ℂ) * (u1 t : ℂ)).re,
    fun t => (deriv (deriv A) ((u t : ℝ) : ℂ) * (u1 t : ℂ) * (u1 t : ℂ) +
      deriv A ((u t : ℝ) : ℂ) * (u2 t : ℂ)).re, fun t _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcomp (hdA _ (hmemb t ht)) (hu t ht))
  · intro t ht
    have h3 := (hcomp (hdA1 _ (hmemb t ht)) (hu t ht)).mul ((hu1 t ht).ofReal_comp)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3
  · intro t ht
    exact (Complex.abs_re_le_norm _).trans (hC ((u t : ℝ) : ℂ) (by rw [mem_ball_zero_iff]; linarith [hmemb t ht]))
  · intro t ht
    have hz := hmemb t ht
    have hz1 : ‖deriv A ((u t : ℝ) : ℂ)‖ ≤ 4 * C / R := by
      have := cauchy_deriv hA (C := C) (z := ((u t : ℝ) : ℂ)) (r := R / 4) (by positivity) (by linarith)
        (fun w hw => hC w (by
          rw [mem_closedBall, dist_eq_norm] at hw
          rw [mem_ball_zero_iff]
          calc ‖w‖ = ‖(w - ((u t : ℝ) : ℂ)) + ((u t : ℝ) : ℂ)‖ := by ring_nf
            _ ≤ ‖w - ((u t : ℝ) : ℂ)‖ + ‖((u t : ℝ) : ℂ)‖ := norm_add_le _ _
            _ < R := by linarith))
      refine this.trans (le_of_eq ?_); field_simp
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
  · intro t ht
    have hz := hmemb t ht
    have hz1 : ‖deriv A ((u t : ℝ) : ℂ)‖ ≤ 8 * C / R := hB1 _ (by linarith)
    have hz2 := hB2 _ hz
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖deriv (deriv A) ((u t : ℝ) : ℂ)‖ * |u1 t| * |u1 t| ≤ 64 * C / R ^ 2 * |u1 t| * |u1 t| := by
            gcongr
        _ = 64 * C / R ^ 2 * (u1 t) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidWeight.weight_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_jets

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidWeight
