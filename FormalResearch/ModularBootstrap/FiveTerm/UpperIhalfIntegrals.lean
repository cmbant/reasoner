module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.Special.AiryPwsDeriv

/-!
# Weighted integrability for the Laplace–Airy kernels

A positive exponential decay rate in the Airy argument gives weighted
integrability even for damping parameters slightly below zero.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special

/-- The real weight used for the positive half-line Laplace moments. -/
noncomputable def airyLaplaceWeight (p τ s : ℝ) : ℝ := s ^ p * Real.exp (-(τ * s))

lemma airyLaplaceWeight_measurable (p τ : ℝ) : Measurable (airyLaplaceWeight p τ) := by
  unfold airyLaplaceWeight
  fun_prop

lemma airyLaplaceWeight_nonneg (p τ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ airyLaplaceWeight p τ s :=
  mul_nonneg (Real.rpow_nonneg hs _) (Real.exp_pos _).le

lemma integrableOn_airyLaplaceWeight {p τ : ℝ} (hp : -1 < p) (hτ : 0 < τ) :
    IntegrableOn (airyLaplaceWeight p τ) (Ioi 0) := by
  change IntegrableOn (fun s : ℝ => s ^ p * Real.exp (-(τ * s))) (Ioi 0)
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp one_pos hτ

/-- Absolute convergence of a weighted moment with an exponential majorant. -/
lemma integrableOn_airyLaplaceWeight_mul {f : ℝ → ℝ} (hf : Measurable f) {p τ a K : ℝ}
    (hp : -1 < p) (hτ : 0 < τ + a) (hK : ∀ s : ℝ, 0 < s → |f s| ≤ K * Real.exp (-(a * s))) :
    IntegrableOn (fun s => airyLaplaceWeight p τ s * f s) (Ioi 0) := by
  refine ((integrableOn_airyLaplaceWeight hp hτ).const_mul K).mono'
    ((airyLaplaceWeight_measurable p τ).mul hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg p τ hs0.le)]
  calc
    _ ≤ airyLaplaceWeight p τ s * (K * Real.exp (-(a * s))) :=
      mul_le_mul_of_nonneg_left (hK s hs0) (airyLaplaceWeight_nonneg p τ hs0.le)
    _ = K * airyLaplaceWeight p (τ + a) s := by
      simp only [airyLaplaceWeight, add_mul, neg_add_rev, Real.exp_add]
      ring

/-- The Airy tail bound, translated in the Airy argument. -/
lemma abs_airyAi_sub_le_exp :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s X : ℝ,
      |airyAi (s - X)| ≤ K * Real.exp ((2 / 3) * X) * Real.exp (-(2 / 3 : ℝ) * s) := by
  obtain ⟨K, hK, h⟩ := abs_airyAi_le_exp
  refine ⟨K, hK, fun s X => (h (s - X)).trans_eq ?_⟩
  rw [show -(2 / 3 : ℝ) * (s - X) = 2 / 3 * X + -(2 / 3) * s by ring,
    Real.exp_add, mul_assoc]

/-- **C11, cts:Ihalf-bnds.** All shifted Airy Laplace moments of power
greater than -1 are absolutely convergent for damping above -2/3. -/
theorem integrableOn_airyLaplaceWeight_mul_airyAi {p τ : ℝ}
    (hp : -1 < p) (hτ : -(2 / 3 : ℝ) < τ) (X : ℝ) :
    IntegrableOn (fun s => airyLaplaceWeight p τ s * airyAi (s - X)) (Ioi 0) := by
  obtain ⟨K, _, hK⟩ := abs_airyAi_sub_le_exp
  exact integrableOn_airyLaplaceWeight_mul (a := 2 / 3)
    (continuous_airyAi.measurable.comp (measurable_id.sub_const X)) hp
    (by linarith only [hτ]) (fun s _ => by simpa only [Function.comp_apply, id_eq, neg_mul] using hK s X)

private lemma rpow_mul_rpow_one {p s : ℝ} (hs : 0 < s) :
    s ^ p * s = s ^ (p + 1) := by rw [Real.rpow_add hs, Real.rpow_one]

/-- Differentiation of a shifted Laplace moment in its damping parameter
raises the power by one and changes the sign. The input bound gives a
positive decay rate in a whole neighborhood of the parameter. -/
lemma hasDerivAt_integral_airyLaplaceWeight_mul {f : ℝ → ℝ} (hf : Measurable f)
    {p τ a K : ℝ} (hp : -1 < p) (hτ : 0 < τ + a) (hK0 : 0 ≤ K)
    (hK : ∀ s : ℝ, 0 < s → |f s| ≤ K * Real.exp (-(a * s))) :
    HasDerivAt (fun t => ∫ s in Ioi 0, airyLaplaceWeight p t s * f s)
      (-(∫ s in Ioi 0, airyLaplaceWeight (p + 1) τ s * f s)) τ := by
  let lo := (τ - a) / 2
  have hlo : lo < τ := by dsimp [lo]; linarith only [hτ]
  have hlo' : 0 < lo + a := by dsimp [lo]; linarith only [hτ]
  have hp' : -1 < p + 1 := by linarith only [hp]
  have hmeas (t : ℝ) :
      Measurable (fun s => airyLaplaceWeight p t s * f s) :=
    (airyLaplaceWeight_measurable p t).mul hf
  have h' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun t s => airyLaplaceWeight p t s * f s)
    (F' := fun t s => -(airyLaplaceWeight (p + 1) t s * f s))
    (bound := fun s => K * airyLaplaceWeight (p + 1) (lo + a) s)
    (Ioi_mem_nhds hlo) (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable)
    (integrableOn_airyLaplaceWeight_mul hf hp hτ hK)
    (((airyLaplaceWeight_measurable (p + 1) τ).mul hf).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro t ht
      have hs0 : 0 < s := hs
      have ht0 : lo < t := ht
      rw [Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs0.le)]
      calc
        _ ≤ airyLaplaceWeight (p + 1) t s * (K * Real.exp (-(a * s))) :=
          mul_le_mul_of_nonneg_left (hK s hs0) (airyLaplaceWeight_nonneg _ _ hs0.le)
        _ ≤ airyLaplaceWeight (p + 1) lo s * (K * Real.exp (-(a * s))) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht0.le hs0.le)))
              (Real.rpow_nonneg hs0.le _)) (by positivity)
        _ = K * airyLaplaceWeight (p + 1) (lo + a) s := by
          simp only [airyLaplaceWeight, add_mul, neg_add_rev, Real.exp_add]
          ring)
    ((integrableOn_airyLaplaceWeight hp' hlo').const_mul K)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro t _
      have hs0 : 0 < s := hs
      have hExp := (((hasDerivAt_id' t).mul_const s).neg.exp.const_mul (s ^ p)).mul_const (f s)
      unfold airyLaplaceWeight
      convert hExp using 1
      rw [← rpow_mul_rpow_one hs0]
      simp only [Pi.neg_apply]
      ring)
  simpa only [integral_neg] using h'.2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.integrableOn_airyLaplaceWeight_mul_airyAi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_airyLaplaceWeight_mul_airyAi

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hasDerivAt_integral_airyLaplaceWeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_integral_airyLaplaceWeight_mul

end FormalResearch.ModularBootstrap.FiveTerm
