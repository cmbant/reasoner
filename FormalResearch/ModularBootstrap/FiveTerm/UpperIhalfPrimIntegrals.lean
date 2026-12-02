module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfIntegrals
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAiryBC

/-!
# The Laplace–Airy primitive and its derivative

Absolute convergence permits Fubini for the integral of Ihalf. The
subtracted term is the indicator contribution in the definition of B.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special UpperDesign

/-- The Airy tail `∫_t^∞ Ai`. -/
noncomputable def aiTail (t : ℝ) : ℝ := ∫ s in Ioi t, airyAi s

lemma aiTail_integrable_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, IntegrableOn airyAi (Ioi t) ∧ |aiTail t| ≤ K * Real.exp (-(2 / 3) * t) := by
  obtain ⟨C, hC, hA⟩ := abs_airyAi_le_exp
  refine ⟨C * (3 / 2), by positivity, fun t => ?_⟩
  have hG := (exp_neg_integrableOn_Ioi t (by norm_num : 0 < (2 / 3 : ℝ))).const_mul C
  have hb : ∀ᵐ s ∂volume.restrict (Ioi t), ‖airyAi s‖ ≤ C * Real.exp (-(2 / 3) * s) :=
    Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hA s
  refine ⟨hG.mono' continuous_airyAi.aestronglyMeasurable hb, ?_⟩
  have h := norm_integral_le_of_norm_le hG hb
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : -(2 / 3 : ℝ) < 0)] at h
  refine h.trans_eq ?_
  ring

lemma integrableOn_airyAi_tail (t : ℝ) : IntegrableOn airyAi (Ioi t) :=
  let ⟨_, _, h⟩ := aiTail_integrable_bound
  (h t).1

lemma aiTail_eq (t : ℝ) : aiTail t = aiTail 0 - ∫ x in (0 : ℝ)..t, airyAi x := by
  rcases le_total 0 t with ht | ht
  · exact (eq_sub_of_add_eq (by
      have h := integral_Ioi_sub_Ioi (integrableOn_airyAi_tail 0) ht
      change aiTail 0 - aiTail t = _ at h
      linarith only [h]))
  · rw [intervalIntegral.integral_symm]
    have h := integral_Ioi_sub_Ioi (integrableOn_airyAi_tail t) ht
    change aiTail t - aiTail 0 = _ at h
    linarith only [h]

lemma aiTail_continuous : Continuous aiTail := by
  rw [show aiTail = _ from funext aiTail_eq]
  exact continuous_const.sub
    (continuous_iff_continuousAt.mpr fun t =>
      (continuous_airyAi.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)

lemma airyPrimB_measurable : Measurable airyPrimB := by
  change Measurable (fun t : ℝ => (if 0 < t then 0 else 1) - aiTail t)
  exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).sub aiTail_continuous.measurable

/-- The second Airy primitive is continuous through the jump of the first. -/
lemma continuous_airyPrimC : Continuous airyPrimC := by
  have h : airyPrimC = fun t => min t 0 - t * aiTail t - airyAi' t := by
    funext t
    change t * ((if 0 < t then 0 else 1) - aiTail t) - airyAi' t = _
    rcases le_or_gt t 0 with ht | ht
    · simp only [not_lt.mpr ht, ite_false, min_eq_left ht]
      ring
    · simp only [ite_eq_left ht, min_eq_right ht.le]
      ring
  rw [h]
  exact ((continuous_id.min continuous_const).sub (continuous_id.mul aiTail_continuous)).sub
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_airyAi' t).continuousAt)

/-- `|airyPrimB t| ≤ K e^{-(2/3) t}` on all of `ℝ`. -/
lemma airyPrimB_abs_le_exp_all :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |airyPrimB t| ≤ K * Real.exp (-(2 / 3) * t) := by
  obtain ⟨K, hK, h⟩ := aiTail_integrable_bound
  refine ⟨1 + K, by positivity, fun t => ?_⟩
  change |(if 0 < t then 0 else 1) - aiTail t| ≤ _
  have hi : |(if 0 < t then 0 else (1 : ℝ))| ≤ Real.exp (-(2 / 3) * t) := by
    rcases le_or_gt t 0 with ht | ht
    · rw [ite_eq_right (not_lt.mpr ht), abs_one, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [ht])
    · rw [ite_eq_left ht, abs_zero]
      exact (Real.exp_pos _).le
  exact (abs_sub _ _).trans ((add_le_add hi (h t).2).trans_eq (by ring))

lemma integrableOn_airyLaplaceWeight_mul_airyPrimB {p τ : ℝ}
    (hp : -1 < p) (hτ : -(2 / 3 : ℝ) < τ) (X : ℝ) :
    IntegrableOn (fun s => airyLaplaceWeight p τ s * airyPrimB (s - X)) (Ioi 0) := by
  obtain ⟨K, _, hK⟩ := airyPrimB_abs_le_exp_all
  refine integrableOn_airyLaplaceWeight_mul (a := 2 / 3)
    (airyPrimB_measurable.comp (measurable_id.sub_const X)) hp
    (by linarith only [hτ]) (K := K * Real.exp (2 / 3 * X)) (fun s _ => ?_)
  change |airyPrimB (s - X)| ≤ _
  refine (hK (s - X)).trans_eq ?_
  rw [show -(2 / 3 : ℝ) * (s - X) = 2 / 3 * X + -(2 / 3 * s) by ring, Real.exp_add, mul_assoc]

/-- **C14, derivative of the primitive.** Its damping derivative is the
absolutely convergent weighted integral with the opposite sign. -/
theorem hasDerivAt_pprim {τ : ℝ} (v : ℝ) (hτ : -(2 / 3 : ℝ) < τ) :
    HasDerivAt (Pprim v ·)
      (-(∫ s in Ioi (0 : ℝ), airyLaplaceWeight (1 / 2) τ s *
        airyPrimB (s - 2 ^ (2 / 3 : ℝ) * v))) τ := by
  let X := (2 : ℝ) ^ (2 / 3 : ℝ) * v
  obtain ⟨K, hK0, hK⟩ := airyPrimB_abs_le_exp_all
  have h := hasDerivAt_integral_airyLaplaceWeight_mul
    (f := fun s => airyPrimB (s - X)) (τ := τ) (p := -(1 / 2)) (a := 2 / 3)
    (K := K * Real.exp (2 / 3 * X))
    (airyPrimB_measurable.comp (measurable_id.sub_const X))
    (by norm_num) (by linarith only [hτ]) (by positivity)
    (fun s _ => by
      refine (hK (s - X)).trans_eq ?_
      rw [show -(2 / 3 : ℝ) * (s - X) = 2 / 3 * X + -(2 / 3 * s) by ring, Real.exp_add, mul_assoc])
  change HasDerivAt (fun t => ∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) t s *
      airyPrimB (s - X)) _ τ
  simpa only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h

private lemma integral_airyAi_affine_tail {k : ℝ} (hk : 0 < k) (S s : ℝ) :
    (∫ u in Ioi (-S), airyAi (s + k * u)) = k⁻¹ * aiTail (s - k * S) := by
  simp_rw [add_comm s]
  rw [integral_comp_mul_left_Ioi (fun u => airyAi (u + s)) (-S) hk, smul_eq_mul]
  congr 1
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).setIntegral_preimage_emb
    (Homeomorph.addRight s).measurableEmbedding airyAi (Ioi (s - k * S))
  change (∫ x in ((· + s) ⁻¹' Ioi (s - k * S)), airyAi (x + s)) = _ at h
  rw [preimage_add_const_Ioi, show s - k * S - s = k * -S by ring] at h
  exact h

/-- **C11, cts:Ihalf-bnds, Fubini step.** Integration in the Airy argument
gives the absolutely convergent one-sided Airy tail integral. -/
theorem ihalf_integral_eq_tail {τ : ℝ} (hτ : -(2 / 3 : ℝ) < τ) (S : ℝ) :
    IntegrableOn (Ihalf · τ) (Ioi (-S)) ∧
      (∫ u in Ioi (-S), Ihalf u τ) =
        (√π / 2 ^ (2 / 3 : ℝ)) *
          ∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) τ s *
            (∫ t in Ioi (s - 2 ^ (2 / 3 : ℝ) * S), airyAi t) := by
  let k : ℝ := 2 ^ (2 / 3 : ℝ)
  let w := airyLaplaceWeight (-(1 / 2)) τ
  let F := fun p : ℝ × ℝ => w p.1 * airyAi (p.1 + k * p.2)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioi (-S))
  have hk : 0 < k := by positivity
  obtain ⟨K, hK, hA⟩ := abs_airyAi_le_exp
  have hi := integrableOn_airyLaplaceWeight (p := -(1 / 2)) (τ := τ + 2 / 3)
    (by norm_num) (by linarith only [hτ])
  have hj := (exp_neg_integrableOn_Ioi (-S) (show 0 < (2 / 3 : ℝ) * k by positivity)).const_mul K
  have hm : Measurable F :=
    ((airyLaplaceWeight_measurable _ _).comp measurable_fst).mul
      (continuous_airyAi.measurable.comp (by fun_prop))
  have hF : Integrable F (μ.prod ν) := by
    refine (hi.mul_prod hj).mono' hm.aestronglyMeasurable ?_
    have hg : Measurable (fun p : ℝ × ℝ => airyLaplaceWeight (-(1 / 2)) (τ + 2 / 3) p.1 *
        (K * Real.exp (-((2 / 3 : ℝ) * k) * p.2))) :=
      ((airyLaplaceWeight_measurable _ _).comp measurable_fst).mul (by fun_prop)
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm hg)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      change |w s * airyAi (s + k * u)| ≤ _
      rw [abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg _ _ (le_of_lt hs))]
      refine (mul_le_mul_of_nonneg_left (hA (s + k * u))
        (airyLaplaceWeight_nonneg _ _ (le_of_lt hs))).trans_eq ?_
      rw [show -(2 / 3 : ℝ) * (s + k * u) = -(2 / 3 * s) + -((2 / 3) * k) * u by ring,
        Real.exp_add]
      simp only [airyLaplaceWeight, add_mul, neg_add_rev, Real.exp_add]
      ring
  constructor
  · exact hF.integral_prod_right.const_mul _
  · change (∫ u : ℝ, √π * (∫ s : ℝ, F (s, u) ∂μ) ∂ν) = _
    rw [MeasureTheory.integral_const_mul, ← integral_prod_symm F hF, integral_prod F hF]
    rw [div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change (∫ u in Ioi (-S), w s * airyAi (s + k * u)) = k⁻¹ * (w s * aiTail (s - k * S))
    rw [MeasureTheory.integral_const_mul, integral_airyAi_affine_tail hk]
    ring

/-- **C11, cts:Ihalf-bnds, primitive identity.** The integral error in the
last E4b clause is a constant multiple of the C14 primitive Pprim. -/
theorem ihalf_integral_sub_main_eq_pprim {τ S : ℝ} (hτ : 0 < τ) (hS : 0 ≤ S) :
    (∫ u in Ioi (-S), Ihalf u τ) -
      (∫ v in Ioo (0 : ℝ) S, 2 ^ (-(1 / 3) : ℝ) * √π * v ^ (-(1 / 2) : ℝ) *
        Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) =
      -(√π / 2 ^ (2 / 3 : ℝ)) * Pprim S τ := by
  let k : ℝ := 2 ^ (2 / 3 : ℝ)
  let X := k * S
  let w := airyLaplaceWeight (-(1 / 2)) τ
  have hk : 0 < k := by positivity
  have hX : 0 ≤ X := mul_nonneg hk.le hS
  have he (s : ℝ) : w s * aiTail (s - X) =
      (Iic X).indicator w s - w s * airyPrimB (s - X) := by
    by_cases hs : s ≤ X
    · have ht : ¬ 0 < s - X := by linarith only [hs]
      rw [Set.indicator_of_mem (show s ∈ Iic X from hs)]
      change w s * aiTail (s - X) = w s - w s * ((if 0 < s - X then 0 else 1) - aiTail (s - X))
      rw [ite_eq_right ht]
      ring
    · have ht : 0 < s - X := sub_pos.mpr (lt_of_not_ge hs)
      rw [Set.indicator_of_notMem (show s ∉ Iic X from hs)]
      change w s * aiTail (s - X) = 0 - w s * ((if 0 < s - X then 0 else 1) - aiTail (s - X))
      rw [ite_eq_left ht]
      ring
  have hI := integrableOn_airyLaplaceWeight (p := -(1 / 2)) (by norm_num) hτ
  have hB := integrableOn_airyLaplaceWeight_mul_airyPrimB (p := -(1 / 2))
    (by norm_num) (show -(2 / 3 : ℝ) < τ by linarith only [hτ]) X
  have hmain : (√π / k) * (∫ s in Ioo (0 : ℝ) X, w s) =
      ∫ v in Ioo (0 : ℝ) S, 2 ^ (-(1 / 3) : ℝ) * √π * v ^ (-(1 / 2) : ℝ) *
        Real.exp (-(k * τ * v)) := by
    have hs := intervalIntegral.smul_integral_comp_mul_left (f := w) (a := 0) (b := S) k
    rw [mul_zero, smul_eq_mul] at hs
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX, ← hs]
    rw [intervalIntegral.integral_of_le hS, integral_Ioc_eq_integral_Ioo]
    have hc : √π / k * k = √π := by field_simp
    rw [← mul_assoc, hc, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
    dsimp only [w, airyLaplaceWeight]
    rw [Real.mul_rpow hk.le hv.1.le]
    have e : k ^ (-(1 / 2) : ℝ) = (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
      dsimp [k]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [e, show -(τ * (k * v)) = -(k * τ * v) by ring]
    ring
  rw [(ihalf_integral_eq_tail (by linarith only [hτ]) S).2]
  change (√π / k) * (∫ s in Ioi (0 : ℝ), w s * aiTail (s - X)) - _ =
    -(√π / k) * (∫ s in Ioi (0 : ℝ), w s * airyPrimB (s - X))
  simp_rw [he]
  rw [integral_sub (hI.indicator measurableSet_Iic) hB,
    MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, integral_Ioc_eq_integral_Ioo, ← hmain]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hasDerivAt_pprim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_pprim

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ihalf_integral_eq_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ihalf_integral_eq_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ihalf_integral_sub_main_eq_pprim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ihalf_integral_sub_main_eq_pprim

end FormalResearch.ModularBootstrap.FiveTerm
