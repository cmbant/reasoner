module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4cAllWindow

/-!
# `E4cAll`, clauses (iii): continuity in `v` and the `v`-derivative of `Pprim`

With `w(s) = s^{-1/2} e^{-τ s}`, `k = 2^{2/3}` and `X = k v`, the primitive splits as
`Pprim v τ = H(X) - G(X)` (`pprim_eq_H_sub_G`), where
* `H(X) = ∫_0^∞ 1_{s ≤ X} w(s) ds` (its derivative is `1_{X>0} w(X)`, `hasDerivAt_e4cH`), and
* `G(X) = ∫_0^∞ w(s) T(s - X) ds` with `T(t) = ∫_t^∞ Ai` (its derivative is `∫_0^∞ w(s) Ai(s - X) ds`, `hasDerivAt_e4cG`).

The identity `w(s) T(s-X) = 1_{s ≤ X} w(s) - w(s) airyPrimB(s-X)` is the one used in
`ihalf_integral_sub_main_eq_pprim`.  The derivative of `G` is by dominated differentiation; `H` is
the FTC for `X > 0`, constant `0` for `X < 0`, and continuous at `0` by dominated convergence.

Class: proved.  Consumers: the clauses (iii) of `E4cAll` (`continuous_pprim_v`, `hasDerivAt_pprim_v`).
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open UpperDesign FormalResearch.Special

/-- The Airy tail `T(t) = ∫_t^∞ Ai` (the function `aiTail` of `UpperIhalfPrimIntegrals`, private there). -/
noncomputable def e4cTail (t : ℝ) : ℝ := ∫ s in Ioi t, airyAi s

private lemma e4cTail_eq (t : ℝ) :
    e4cTail t = (∫ s in Ioi (0 : ℝ), airyAi s) - ∫ x in (0 : ℝ)..t, airyAi x := by
  unfold e4cTail
  rcases le_total 0 t with ht | ht
  · have h := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_airyAi_tail 0) ht
    linarith only [h]
  · rw [intervalIntegral.integral_symm]
    have h := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_airyAi_tail t) ht
    linarith only [h]

lemma e4cTail_hasDerivAt (t : ℝ) : HasDerivAt e4cTail (-airyAi t) t := by
  have hf : e4cTail = fun x => (∫ s in Ioi (0 : ℝ), airyAi s) - ∫ y in (0 : ℝ)..x, airyAi y :=
    funext e4cTail_eq
  rw [hf]
  exact (continuous_airyAi.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _

lemma e4cTail_continuous : Continuous e4cTail :=
  continuous_iff_continuousAt.2 fun t => (e4cTail_hasDerivAt t).continuousAt

lemma abs_e4cTail_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |e4cTail t| ≤ K * Real.exp (-(2 / 3) * t) := by
  obtain ⟨C, hC, hA⟩ := abs_airyAi_le_exp
  refine ⟨C * (3 / 2), by positivity, fun t => ?_⟩
  have hG := (exp_neg_integrableOn_Ioi t (by norm_num : (0 : ℝ) < 2 / 3)).const_mul C
  have hb : ∀ᵐ s ∂volume.restrict (Ioi t), ‖airyAi s‖ ≤ C * Real.exp (-(2 / 3) * s) :=
    Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hA s
  have h := norm_integral_le_of_norm_le hG hb
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : -(2 / 3 : ℝ) < 0)] at h
  unfold e4cTail
  refine h.trans_eq ?_
  ring

/-- The primitive identity pointwise: `w(s) T(s - X) = 1_{s ≤ X} w(s) - w(s) B(s - X)`. -/
lemma weight_tail_eq_indicator (p τ s X : ℝ) :
    airyLaplaceWeight p τ s * e4cTail (s - X) =
      (Iic X).indicator (airyLaplaceWeight p τ) s - airyLaplaceWeight p τ s * airyPrimB (s - X) := by
  unfold e4cTail airyPrimB
  by_cases hs : s ≤ X
  · have ht : ¬ 0 < s - X := not_lt.mpr (by linarith only [hs])
    rw [Set.indicator_of_mem (show s ∈ Iic X from hs), if_neg ht]
    ring
  · have ht : 0 < s - X := sub_pos.mpr (lt_of_not_ge hs)
    rw [Set.indicator_of_notMem (show s ∉ Iic X from hs), if_pos ht]
    ring

/-- The indicator part `H(X) = ∫_0^∞ 1_{s ≤ X} w(s) ds`. -/
noncomputable def e4cH (τ X : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), (Iic X).indicator (airyLaplaceWeight (-(1 / 2)) τ) s

/-- The tail part `G(X) = ∫_0^∞ w(s) T(s - X) ds`. -/
noncomputable def e4cG (τ X : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) τ s * e4cTail (s - X)

lemma integrable_w {τ : ℝ} (hτ : 0 < τ) : IntegrableOn (airyLaplaceWeight (-(1 / 2)) τ) (Ioi 0) :=
  integrableOn_airyLaplaceWeight (by norm_num) hτ

lemma integrable_w_tail {τ : ℝ} (hτ : 0 < τ) (X : ℝ) :
    IntegrableOn (fun s => airyLaplaceWeight (-(1 / 2)) τ s * e4cTail (s - X)) (Ioi 0) := by
  obtain ⟨K, _, hK⟩ := abs_e4cTail_le
  refine integrableOn_airyLaplaceWeight_mul (f := fun s => e4cTail (s - X))
    (e4cTail_continuous.measurable.comp (measurable_id.sub_const X)) (a := 2 / 3)
    (by norm_num) (by linarith only [hτ]) (K := K * Real.exp ((2 / 3) * X)) (fun s _ => ?_)
  refine (hK (s - X)).trans_eq ?_
  rw [show -(2 / 3 : ℝ) * (s - X) = (2 / 3) * X + -((2 / 3) * s) by ring, Real.exp_add]
  ring

/-- The primitive as `H - G`, with `X = 2^{2/3} v`. -/
lemma pprim_eq_H_sub_G {τ : ℝ} (hτ : 0 < τ) (v : ℝ) :
    Pprim v τ = e4cH τ ((2 : ℝ) ^ (2 / 3 : ℝ) * v) - e4cG τ ((2 : ℝ) ^ (2 / 3 : ℝ) * v) := by
  unfold e4cH e4cG
  rw [← integral_sub ((integrable_w hτ).indicator measurableSet_Iic) (integrable_w_tail hτ _)]
  unfold Pprim
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  have h := weight_tail_eq_indicator (-(1 / 2)) τ s ((2 : ℝ) ^ (2 / 3 : ℝ) * v)
  simp only [airyLaplaceWeight] at h ⊢
  linarith only [h]

/-- The tail part is differentiable with derivative `∫_0^∞ w(s) Ai(s - X) ds` (dominated differentiation). -/
lemma hasDerivAt_e4cG {τ : ℝ} (hτ : 0 < τ) (X₀ : ℝ) :
    HasDerivAt (e4cG τ) (∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) τ s * airyAi (s - X₀)) X₀ := by
  obtain ⟨C, hC, hA⟩ := abs_airyAi_sub_le_exp
  have hint2 := integrableOn_airyLaplaceWeight (p := -(1 / 2)) (τ := τ + 2 / 3) (by norm_num)
    (by linarith only [hτ])
  have hd : ∀ s X : ℝ, HasDerivAt (fun Y => airyLaplaceWeight (-(1 / 2)) τ s * e4cTail (s - Y))
      (airyLaplaceWeight (-(1 / 2)) τ s * airyAi (s - X)) X := by
    intro s X
    have h2 : HasDerivAt (fun Y => e4cTail (s - Y)) (-airyAi (s - X) * -1) X :=
      (e4cTail_hasDerivAt (s - X)).comp X ((hasDerivAt_id X).const_sub s)
    have h3 : -airyAi (s - X) * -1 = airyAi (s - X) := by ring
    rw [h3] at h2
    exact h2.const_mul _
  have hbd : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ X ∈ Metric.ball X₀ 1,
      ‖airyLaplaceWeight (-(1 / 2)) τ s * airyAi (s - X)‖ ≤
        (C * Real.exp ((2 / 3) * (X₀ + 1))) * airyLaplaceWeight (-(1 / 2)) (τ + 2 / 3) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro X hX
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs0.le)]
    have hXlt : X < X₀ + 1 := by
      have h1 := Metric.mem_ball.mp hX
      rw [Real.dist_eq] at h1
      linarith only [(abs_lt.mp h1).2]
    have hXle : Real.exp ((2 / 3) * X) ≤ Real.exp ((2 / 3) * (X₀ + 1)) :=
      Real.exp_le_exp.mpr (by linarith only [hXlt])
    have hE : 0 ≤ Real.exp (-(2 / 3 : ℝ) * s) := (Real.exp_pos _).le
    have h1 : |airyAi (s - X)| ≤ C * Real.exp ((2 / 3) * (X₀ + 1)) * Real.exp (-(2 / 3 : ℝ) * s) :=
      (hA s X).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXle hC) hE)
    have hw0 : 0 ≤ airyLaplaceWeight (-(1 / 2)) τ s := airyLaplaceWeight_nonneg _ _ hs0.le
    have hw2 : airyLaplaceWeight (-(1 / 2)) (τ + 2 / 3) s =
        airyLaplaceWeight (-(1 / 2)) τ s * Real.exp (-(2 / 3 : ℝ) * s) := by
      unfold airyLaplaceWeight
      rw [show -((τ + 2 / 3) * s) = -(τ * s) + -(2 / 3 : ℝ) * s by ring, Real.exp_add]
      ring
    rw [hw2]
    calc airyLaplaceWeight (-(1 / 2)) τ s * |airyAi (s - X)|
        ≤ airyLaplaceWeight (-(1 / 2)) τ s *
            (C * Real.exp ((2 / 3) * (X₀ + 1)) * Real.exp (-(2 / 3 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left h1 hw0
      _ = _ := by ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun X s => airyLaplaceWeight (-(1 / 2)) τ s * e4cTail (s - X))
    (F' := fun X s => airyLaplaceWeight (-(1 / 2)) τ s * airyAi (s - X))
    (bound := fun s => (C * Real.exp ((2 / 3) * (X₀ + 1))) * airyLaplaceWeight (-(1 / 2)) (τ + 2 / 3) s)
    (x₀ := X₀) (Metric.ball_mem_nhds X₀ one_pos)
    (Eventually.of_forall fun X => ((airyLaplaceWeight_measurable _ _).mul
      (e4cTail_continuous.measurable.comp (measurable_id.sub_const X))).aestronglyMeasurable)
    (integrable_w_tail hτ X₀)
    (((airyLaplaceWeight_measurable _ _).mul
      (continuous_airyAi.measurable.comp (measurable_id.sub_const X₀))).aestronglyMeasurable)
    hbd
    (hint2.const_mul _)
    (Eventually.of_forall fun s X _ => hd s X)
  exact h.2

/-- The indicator part on `X > 0`: the FTC, since `H(X) = ∫_0^X w` there. -/
lemma e4cH_eq_interval {τ X : ℝ} (hX : 0 ≤ X) :
    e4cH τ X = ∫ s in (0 : ℝ)..X, airyLaplaceWeight (-(1 / 2)) τ s := by
  unfold e4cH
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le hX]

lemma e4cH_eq_zero {τ X : ℝ} (hX : X < 0) : e4cH τ X = 0 := by
  unfold e4cH
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    Set.Ioc_eq_empty (not_lt.mpr hX.le)]
  simp

lemma continuousAt_airyLaplaceWeight {τ s : ℝ} (hs : 0 < s) :
    ContinuousAt (airyLaplaceWeight (-(1 / 2)) τ) s := by
  unfold airyLaplaceWeight
  exact (continuousAt_id.rpow_const (Or.inl hs.ne')).mul
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-(τ * s))).continuousAt

lemma hasDerivAt_e4cH_pos {τ : ℝ} (hτ : 0 < τ) {X₀ : ℝ} (h0 : 0 < X₀) :
    HasDerivAt (e4cH τ) (airyLaplaceWeight (-(1 / 2)) τ X₀) X₀ := by
  have hint : IntervalIntegrable (airyLaplaceWeight (-(1 / 2)) τ) volume 0 X₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le).2
      ((integrable_w hτ).mono_set Ioc_subset_Ioi_self)
  have hmeas : StronglyMeasurableAtFilter (airyLaplaceWeight (-(1 / 2)) τ) (𝓝 X₀) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (fun s hs => (continuousAt_airyLaplaceWeight (τ := τ) hs).continuousWithinAt) X₀ h0
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas
    (continuousAt_airyLaplaceWeight (τ := τ) h0)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds h0] with X hX
  exact e4cH_eq_interval hX.le

lemma hasDerivAt_e4cH_neg {τ : ℝ} {X₀ : ℝ} (h0 : X₀ < 0) : HasDerivAt (e4cH τ) 0 X₀ := by
  refine (hasDerivAt_const X₀ (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds h0] with X hX
  exact e4cH_eq_zero hX

lemma hasDerivAt_e4cH {τ : ℝ} (hτ : 0 < τ) {X₀ : ℝ} (h0 : X₀ ≠ 0) :
    HasDerivAt (e4cH τ) (if 0 < X₀ then airyLaplaceWeight (-(1 / 2)) τ X₀ else 0) X₀ := by
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [if_neg (not_lt.mpr hn.le)]
    exact hasDerivAt_e4cH_neg hn
  · rw [if_pos hp]
    exact hasDerivAt_e4cH_pos hτ hp

/-- `H` is continuous everywhere (dominated convergence: the indicator is locally constant in `X` at each `s ≠ X₀`). -/
lemma continuousAt_e4cH {τ : ℝ} (hτ : 0 < τ) (X₀ : ℝ) : ContinuousAt (e4cH τ) X₀ := by
  unfold e4cH
  refine continuousAt_of_dominated (bound := airyLaplaceWeight (-(1 / 2)) τ) ?_ ?_
    (integrable_w hτ) ?_
  · exact Eventually.of_forall fun X =>
      ((airyLaplaceWeight_measurable _ _).indicator measurableSet_Iic).aestronglyMeasurable
  · refine Eventually.of_forall fun X => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (norm_indicator_le_norm_self _ _).trans
      (le_of_eq (Real.norm_of_nonneg (airyLaplaceWeight_nonneg _ _ (le_of_lt hs))))
  · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ X₀ := by
      filter_upwards [(Set.countable_singleton X₀).ae_notMem volume] with s hs
      exact fun h => hs (Set.mem_singleton_iff.mpr h)
    filter_upwards [ae_restrict_of_ae hne] with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · refine ContinuousAt.congr (continuousAt_const (y := airyLaplaceWeight (-(1 / 2)) τ s)) ?_
      filter_upwards [eventually_gt_nhds hlt] with X hX
      exact (Set.indicator_of_mem (show s ∈ Iic X from hX.le) _).symm
    · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [eventually_lt_nhds hgt] with X hX
      exact (Set.indicator_of_notMem (show s ∉ Iic X from not_le.mpr hX) _).symm

/-- `v`-continuity of the primitive. -/
theorem continuous_pprim_v {τ : ℝ} (hτ : 0 < τ) : Continuous (fun v => Pprim v τ) := by
  have hfun : (fun v => Pprim v τ) = fun v => e4cH τ ((2 : ℝ) ^ (2 / 3 : ℝ) * v) -
      e4cG τ ((2 : ℝ) ^ (2 / 3 : ℝ) * v) := funext fun v => pprim_eq_H_sub_G hτ v
  rw [hfun]
  refine continuous_iff_continuousAt.2 fun v0 => ?_
  have hL : ContinuousAt (fun v : ℝ => (2 : ℝ) ^ (2 / 3 : ℝ) * v) v0 :=
    continuousAt_const.mul continuousAt_id
  exact ((continuousAt_e4cH hτ _).comp hL).sub
    (((hasDerivAt_e4cG hτ _).continuousAt).comp hL)

lemma Ihalf_neg_eq_weight (v τ : ℝ) : Ihalf (-v) τ = Real.sqrt π *
    ∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) τ s * airyAi (s - (2 : ℝ) ^ (2 / 3 : ℝ) * v) := by
  unfold Ihalf
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [airyLaplaceWeight]
  rw [show s + (2 : ℝ) ^ (2 / 3 : ℝ) * -v = s - (2 : ℝ) ^ (2 / 3 : ℝ) * v by ring]

/-- **Clause (iii) of `E4cAll`: the `v`-derivative of the primitive** (for `v ≠ 0`; the `v`-derivative
form of `ihalf_integral_sub_main_eq_pprim`). -/
theorem hasDerivAt_pprim_v {τ : ℝ} (hτ : 0 < τ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun w => Pprim w τ)
      (-((2 : ℝ) ^ (2 / 3 : ℝ) / Real.sqrt π) * (Ihalf (-v) τ - (if 0 < v then Real.sqrt π *
        ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) *
          Real.exp (-((2 : ℝ) ^ (2 / 3 : ℝ) * τ * v)) else 0))) v := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hfun : (fun w => Pprim w τ) = fun w => e4cH τ ((2 : ℝ) ^ (2 / 3 : ℝ) * w) -
      e4cG τ ((2 : ℝ) ^ (2 / 3 : ℝ) * w) := funext fun w => pprim_eq_H_sub_G hτ w
  have hX0 : (2 : ℝ) ^ (2 / 3 : ℝ) * v ≠ 0 := mul_ne_zero hk.ne' hv
  have hHd := hasDerivAt_e4cH hτ hX0
  have hGd := hasDerivAt_e4cG hτ ((2 : ℝ) ^ (2 / 3 : ℝ) * v)
  have hlin : HasDerivAt (fun w : ℝ => (2 : ℝ) ^ (2 / 3 : ℝ) * w) ((2 : ℝ) ^ (2 / 3 : ℝ)) v := by
    simpa using (hasDerivAt_id v).const_mul ((2 : ℝ) ^ (2 / 3 : ℝ))
  have h := (hHd.comp v hlin).sub (hGd.comp v hlin)
  rw [hfun]
  refine h.congr_deriv ?_
  rw [Ihalf_neg_eq_weight]
  have hsp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  by_cases hv' : 0 < v
  · have hkv : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * v := mul_pos hk hv'
    rw [if_pos hv', if_pos hkv]
    unfold airyLaplaceWeight
    have he : Real.exp (-((2 : ℝ) ^ (2 / 3 : ℝ) * τ * v)) =
        Real.exp (-(τ * ((2 : ℝ) ^ (2 / 3 : ℝ) * v))) := by ring_nf
    rw [he]
    field_simp
    ring
  · have hkv : ¬ 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * v := fun h => hv' ((mul_pos_iff_of_pos_left hk).mp h)
    rw [if_neg hv', if_neg hkv]
    field_simp
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.continuous_pprim_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_pprim_v

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hasDerivAt_pprim_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_pprim_v

end FormalResearch.ModularBootstrap.FiveTerm
