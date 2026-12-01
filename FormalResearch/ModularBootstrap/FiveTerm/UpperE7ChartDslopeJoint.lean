module

public import Mathlib

/-!
# FIVE-U package E7, part 98: joint smoothness of the divided slope `(x, y) ↦ dslope f y x`

For `f ∈ C^{m+1}` on an open convex set `U`, `(x, y) ↦ dslope f y x` is `C^m` on `U × U` (Hadamard integral
`∫_0^1 f'(x + t (y - x)) dt` and `ContDiffOn.parametric_integral`).  Generic; used for the chart kernel
`log dslope τ y x - log dslope τ̂ y x`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- Hadamard form of the divided slope on an open convex set. -/
lemma dslope_eq_integral_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : ContDiffOn ℝ 1 f U) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    dslope f y x = ∫ t in (0 : ℝ)..1, deriv f (x + t * (y - x)) := by
  by_cases hxy : x = y
  · subst hxy
    rw [dslope_same]; simp
  · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t * (y - x) ∈ U := fun t ht => by
      have := hc hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
      simpa [smul_eq_mul, sub_mul] using (by convert this using 1; ring : x + t * (y - x) ∈ U)
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => f (x + t * (y - x)))
        (deriv f (x + t * (y - x)) * (y - x)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).mul_const (y - x)).const_add x
      have h2 : DifferentiableAt ℝ f (x + t * (y - x)) :=
        (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hseg t ht))
      exact h2.hasDerivAt.comp t h1
    have hcont : ContinuousOn (fun t : ℝ => deriv f (x + t * (y - x)) * (y - x)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have hd' : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU le_rfl
      refine ContinuousOn.mul (hd'.comp (by fun_prop) hseg) continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    rw [dslope_of_ne _ hxy, slope_def_field]
    have h3 : (∫ t in (0 : ℝ)..1, deriv f (x + t * (y - x))) * (y - x) = f y - f x := hftc
    have h4 : x - y ≠ 0 := sub_ne_zero.2 hxy
    field_simp
    nlinarith [h3]

/-- **Joint smoothness of the divided slope**: `f ∈ C^{m+1}(U)` gives `(x, y) ↦ dslope f y x ∈ C^m(U × U)`. -/
theorem contDiffOn_dslope_joint {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hc : Convex ℝ U) (m : ℕ)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ => dslope f p.2 p.1) (U ×ˢ U) := by
  have hdt : ContDiffOn ℝ m (deriv f) U := hf.deriv_of_isOpen hU (by norm_cast)
  have hseg : ∀ q ∈ (U ×ˢ U) ×ˢ Icc (0 : ℝ) 1, q.1.1 + q.2 * (q.1.2 - q.1.1) ∈ U := fun q hq => by
    have := hc hq.1.1 hq.1.2 (sub_nonneg.2 hq.2.2) hq.2.1 (by ring)
    convert this using 1
    simp only [smul_eq_mul]; ring
  have hf' : ContDiffOn ℝ (m : ℕ∞) (Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) => deriv f (p.1 + t * (p.2 - p.1))))
      ((U ×ˢ U) ×ˢ Icc (0 : ℝ) 1) := by
    refine hdt.comp (f := fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1)) ?_ hseg
    exact (by fun_prop : ContDiff ℝ m (fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1))).contDiffOn
  have hI := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume)
    (f := fun (p : ℝ × ℝ) (t : ℝ) => deriv f (p.1 + t * (p.2 - p.1)))
    (u := U ×ˢ U) (hU.prod hU) (k := Icc (0 : ℝ) 1) isCompact_Icc
    (n := (m : ℕ∞)) (s₀ := Ioc (0 : ℝ) 1) Ioc_subset_Icc_self hf' (by simp)
  refine hI.congr (fun p hp => ?_)
  rw [dslope_eq_integral_of_contDiffOn hU hc (hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)) hp.1 hp.2,
    intervalIntegral.integral_of_le zero_le_one]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.contDiffOn_dslope_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_dslope_joint

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
