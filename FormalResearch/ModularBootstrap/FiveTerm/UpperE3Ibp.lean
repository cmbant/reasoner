module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# One integration by parts for an oscillatory integral `∫_a^∞ f e^{iΩ}` (`E3`, third clause)

If `Ω' ≥ κ > 0`, `|Ω''| ≤ Λ`, and `f, f'` are dominated by integrable `B, B'` with `B → 0`, then
`‖∫_{a}^∞ f e^{iΩ}‖ ≤ B(a)/κ + (∫ B')/κ + Λ/κ² ∫ B`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

/-- **One integration by parts** for `∫_a^∞ f e^{iΩ}` with `Ω' ≥ κ > 0`, `|Ω''| ≤ Λ`.  Class: proved. -/
theorem ibp_osc {a κ Λ : ℝ} {f f' : ℝ → ℂ} {Ω Ω' Ω'' B B' : ℝ → ℝ} (hκ : 0 < κ)
    (hf : ∀ x ∈ Ici a, HasDerivAt f (f' x) x) (hΩ : ∀ x ∈ Ici a, HasDerivAt Ω (Ω' x) x)
    (hΩ' : ∀ x ∈ Ici a, HasDerivAt Ω' (Ω'' x) x) (hκΩ : ∀ x ∈ Ici a, κ ≤ Ω' x)
    (hΛ : ∀ x ∈ Ici a, |Ω'' x| ≤ Λ) (hfB : ∀ x ∈ Ici a, ‖f x‖ ≤ B x) (hfB' : ∀ x ∈ Ici a, ‖f' x‖ ≤ B' x)
    (hBi : IntegrableOn B (Ioi a)) (hB'i : IntegrableOn B' (Ioi a)) (hB0 : Tendsto B atTop (𝓝 0)) :
    ‖∫ x in Ioi a, f x * Complex.exp (Complex.I * (Ω x : ℂ))‖ ≤
      B a / κ + (∫ x in Ioi a, B' x) / κ + Λ / κ ^ 2 * ∫ x in Ioi a, B x := by
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ a (mem_Ici.mpr le_rfl))
  have hΩ'pos : ∀ x ∈ Ici a, 0 < Ω' x := fun x hx => lt_of_lt_of_le hκ (hκΩ x hx)
  -- the primitive `v = e^{iΩ}/(iΩ')`
  set e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (Ω x : ℂ)) with he
  set v : ℝ → ℂ := fun x => e x / (Complex.I * (Ω' x : ℂ)) with hv
  have hIΩ : ∀ x ∈ Ici a, Complex.I * (Ω' x : ℂ) ≠ 0 := fun x hx =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hΩ'pos x hx).ne')
  have hed : ∀ x ∈ Ici a, HasDerivAt e (Complex.I * (Ω' x : ℂ) * e x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => Complex.I * (Ω y : ℂ)) (Complex.I * (Ω' x : ℂ)) x :=
      ((hΩ x hx).ofReal_comp).const_mul Complex.I
    have := h1.cexp
    simpa [he, mul_comm] using this
  set v' : ℝ → ℂ := fun x => e x - e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2) with hv'
  have hvd : ∀ x ∈ Ici a, HasDerivAt v (v' x) x := by
    intro x hx
    have h2 : HasDerivAt (fun y => Complex.I * (Ω' y : ℂ)) (Complex.I * (Ω'' x : ℂ)) x :=
      ((hΩ' x hx).ofReal_comp).const_mul Complex.I
    have := (hed x hx).div h2 (hIΩ x hx)
    refine this.congr_deriv ?_
    have hne : (Ω' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΩ'pos x hx).ne'
    simp only [hv']
    field_simp
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi a)), x ∈ Ici a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => Ioi_subset_Ici_self hx
  -- measurability
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi a)) :=
    (ContinuousOn.aestronglyMeasurable (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      measurableSet_Ici).mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have hΩc : ContinuousOn Ω (Ici a) := fun x hx => (hΩ x hx).continuousAt.continuousWithinAt
  have hΩ'c : ContinuousOn Ω' (Ici a) := fun x hx => (hΩ' x hx).continuousAt.continuousWithinAt
  have hec : ContinuousOn e (Ici a) := fun x hx => (hed x hx).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici a) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hf'm : AEStronglyMeasurable f' (volume.restrict (Ioi a)) := by
    have : f' =ᵐ[volume.restrict (Ioi a)] deriv f := hae.mono fun x hx => (hf x hx).deriv.symm
    exact (measurable_deriv f).aestronglyMeasurable.congr this.symm
  have hΩ''m : AEStronglyMeasurable (fun x => (Ω'' x : ℂ)) (volume.restrict (Ioi a)) := by
    have : (fun x => (Ω'' x : ℂ)) =ᵐ[volume.restrict (Ioi a)] fun x => ((deriv Ω' x : ℝ) : ℂ) :=
      hae.mono fun x hx => by
        show ((Ω'' x : ℝ) : ℂ) = ((deriv Ω' x : ℝ) : ℂ)
        rw [(hΩ' x hx).deriv]
    exact (Complex.measurable_ofReal.comp (measurable_deriv Ω')).aestronglyMeasurable.congr this.symm
  have hem : AEStronglyMeasurable e (volume.restrict (Ioi a)) :=
    (hec.aestronglyMeasurable measurableSet_Ici).mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have hΩ'm : AEStronglyMeasurable (fun x => (Ω' x : ℂ)) (volume.restrict (Ioi a)) :=
    ((Complex.continuous_ofReal.comp_continuousOn hΩ'c).aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have hqm : AEStronglyMeasurable (fun x => e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2))
      (volume.restrict (Ioi a)) :=
    ((hem.aemeasurable.mul hΩ''m.aemeasurable).div
      (aemeasurable_const.mul (hΩ'm.aemeasurable.pow_const 2))).aestronglyMeasurable
  have hv'm : AEStronglyMeasurable v' (volume.restrict (Ioi a)) := hem.sub hqm
  -- norms
  have hne1 : ∀ x ∈ Ici a, ‖e x‖ = 1 := fun x _ => by
    simp only [he]; rw [Complex.norm_exp_I_mul_ofReal]
  have hvn : ∀ x ∈ Ici a, ‖v x‖ ≤ 1 / κ := by
    intro x hx
    simp only [hv, norm_div, hne1 x hx, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hΩ'pos x hx)]
    exact one_div_le_one_div_of_le hκ (hκΩ x hx)
  have hrn : ∀ x ∈ Ici a, ‖e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2)‖ ≤ Λ / κ ^ 2 := by
    intro x hx
    simp only [norm_div, norm_mul, hne1 x hx, one_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, abs_of_pos (hΩ'pos x hx)]
    have h1 : κ ^ 2 ≤ Ω' x ^ 2 := by nlinarith only [hκΩ x hx, hκ]
    calc |Ω'' x| / Ω' x ^ 2 ≤ Λ / Ω' x ^ 2 :=
          div_le_div_of_nonneg_right (hΛ x hx) (by positivity)
      _ ≤ Λ / κ ^ 2 := div_le_div_of_nonneg_left hΛ0 (by positivity) h1
  have hv'n : ∀ x ∈ Ici a, ‖v' x‖ ≤ 1 + Λ / κ ^ 2 := by
    intro x hx
    calc ‖v' x‖ ≤ ‖e x‖ + ‖e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2)‖ := norm_sub_le _ _
      _ ≤ 1 + Λ / κ ^ 2 := by rw [hne1 x hx]; linarith [hrn x hx]
  -- integrability
  have h1 : IntegrableOn (fun x => f x * v' x) (Ioi a) := by
    refine Integrable.mono' (hBi.const_mul (1 + Λ / κ ^ 2)) (hfm.mul hv'm) ?_
    filter_upwards [hae] with x hx
    rw [norm_mul]
    calc ‖f x‖ * ‖v' x‖ ≤ B x * (1 + Λ / κ ^ 2) :=
          mul_le_mul (hfB x hx) (hv'n x hx) (norm_nonneg _) ((norm_nonneg _).trans (hfB x hx))
      _ = (1 + Λ / κ ^ 2) * B x := by ring
  have h2 : IntegrableOn (fun x => f' x * v x) (Ioi a) := by
    refine Integrable.mono' (hB'i.const_mul (1 / κ)) (hf'm.mul ((hvc.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))) ?_
    filter_upwards [hae] with x hx
    rw [norm_mul]
    calc ‖f' x‖ * ‖v x‖ ≤ B' x * (1 / κ) :=
          mul_le_mul (hfB' x hx) (hvn x hx) (norm_nonneg _) ((norm_nonneg _).trans (hfB' x hx))
      _ = 1 / κ * B' x := by ring
  have h3 : IntegrableOn (fun x => f x * (e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2))) (Ioi a) := by
    refine Integrable.mono' (hBi.const_mul (Λ / κ ^ 2)) (hfm.mul hqm) ?_
    filter_upwards [hae] with x hx
    rw [norm_mul]
    calc ‖f x‖ * ‖e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2)‖ ≤ B x * (Λ / κ ^ 2) :=
          mul_le_mul (hfB x hx) (hrn x hx) (norm_nonneg _) ((norm_nonneg _).trans (hfB x hx))
      _ = Λ / κ ^ 2 * B x := by ring
  -- boundary terms
  have hinf : Tendsto (f * v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hB0.div_const κ)
    filter_upwards [eventually_ge_atTop a] with x hx
    have hx' : x ∈ Ici a := hx
    show ‖f x * v x‖ ≤ B x / κ
    rw [norm_mul]
    calc ‖f x‖ * ‖v x‖ ≤ B x * (1 / κ) :=
          mul_le_mul (hfB x hx') (hvn x hx') (norm_nonneg _) ((norm_nonneg _).trans (hfB x hx'))
      _ = B x / κ := by ring
  have hzero : Tendsto (f * v) (𝓝[>] a) (𝓝 (f a * v a)) :=
    (((hf a (mem_Ici.mpr le_rfl)).continuousAt.mul (hvd a (mem_Ici.mpr le_rfl)).continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (u := f) (v := v) (u' := f') (v' := v')
    (fun x hx => hf x (Ioi_subset_Ici_self hx)) (fun x hx => hvd x (Ioi_subset_Ici_self hx)) h1 h2 hzero hinf
  have hsplit : (fun x => f x * Complex.exp (Complex.I * (Ω x : ℂ))) =
      fun x => f x * v' x + f x * (e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2)) := by
    funext x
    simp only [hv', he]
    ring
  have hmain : ∫ x in Ioi a, f x * Complex.exp (Complex.I * (Ω x : ℂ)) =
      (0 - f a * v a - ∫ x in Ioi a, f' x * v x) +
        ∫ x in Ioi a, f x * (e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2)) := by
    rw [hsplit, integral_add h1 h3]
    exact congrArg (· + _) key
  rw [hmain]
  have hb1 : ‖∫ x in Ioi a, f' x * v x‖ ≤ (∫ x in Ioi a, B' x) / κ := by
    have := norm_integral_le_of_norm_le (hB'i.const_mul (1 / κ)) (μ := volume.restrict (Ioi a))
      (f := fun x => f' x * v x) (by
        filter_upwards [hae] with x hx
        rw [norm_mul]
        calc ‖f' x‖ * ‖v x‖ ≤ B' x * (1 / κ) :=
              mul_le_mul (hfB' x hx) (hvn x hx) (norm_nonneg _) ((norm_nonneg _).trans (hfB' x hx))
          _ = 1 / κ * B' x := by ring)
    rw [integral_const_mul] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hb2 : ‖∫ x in Ioi a, f x * (e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2))‖ ≤
      Λ / κ ^ 2 * ∫ x in Ioi a, B x := by
    have := norm_integral_le_of_norm_le (hBi.const_mul (Λ / κ ^ 2)) (μ := volume.restrict (Ioi a))
      (f := fun x => f x * (e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2))) (by
        filter_upwards [hae] with x hx
        rw [norm_mul]
        calc ‖f x‖ * ‖e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2)‖ ≤ B x * (Λ / κ ^ 2) :=
              mul_le_mul (hfB x hx) (hrn x hx) (norm_nonneg _) ((norm_nonneg _).trans (hfB x hx))
          _ = Λ / κ ^ 2 * B x := by ring)
    rwa [integral_const_mul] at this
  have hb0 : ‖f a * v a‖ ≤ B a / κ := by
    rw [norm_mul]
    calc ‖f a‖ * ‖v a‖ ≤ B a * (1 / κ) :=
          mul_le_mul (hfB a (mem_Ici.mpr le_rfl)) (hvn a (mem_Ici.mpr le_rfl)) (norm_nonneg _)
            ((norm_nonneg _).trans (hfB a (mem_Ici.mpr le_rfl)))
      _ = B a / κ := by ring
  calc ‖(0 - f a * v a - ∫ x in Ioi a, f' x * v x) +
        ∫ x in Ioi a, f x * (e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2))‖
      ≤ ‖0 - f a * v a - ∫ x in Ioi a, f' x * v x‖ +
        ‖∫ x in Ioi a, f x * (e x * (Ω'' x : ℂ) / (Complex.I * (Ω' x : ℂ) ^ 2))‖ := norm_add_le _ _
    _ ≤ (‖f a * v a‖ + ‖∫ x in Ioi a, f' x * v x‖) + Λ / κ ^ 2 * ∫ x in Ioi a, B x := by
        refine add_le_add ?_ hb2
        calc ‖0 - f a * v a - ∫ x in Ioi a, f' x * v x‖ ≤ ‖0 - f a * v a‖ + ‖∫ x in Ioi a, f' x * v x‖ :=
              norm_sub_le _ _
          _ = _ := by rw [zero_sub, norm_neg]
    _ ≤ _ := by linarith
