module

public import Mathlib

/-!
# Paper J, Milestone M2 (part 3a): Weighted Parametric Integrals (`C^2`) and `C^3` from Partials

General calculus infrastructure for `BulkActionRegM1` (`Assembly/M2BulkPhaseS0.lean`):

* `inv_sqrt_mul_one_sub_integrable`: `s ↦ (√(s * (1 - s)))⁻¹` is `IntervalIntegrable` on `[0, 1]`.
* `hasFDerivAt_weighted_intervalIntegral`: differentiates `p ↦ ∫ s in 0..1, w s • F p s` under the
  integral sign for any integrable weight `w` and continuously differentiable `F` on `U × [0, 1]`.
* `norm_weighted_intervalIntegral_le`: `‖∫ s in 0..1, w s • F p s‖ ≤ (∫ s in 0..1, |w s|) * M`.
* `contDiffOn_weighted_intervalIntegral_C2`: `C^2` regularity and uniform `C^2` norm bound for
  `p ↦ ∫ s in 0..1, w s * Φ p s` when `Φ` is `C^2` in `p` on open `U` with `Φ, DΦ, D²Φ` jointly
  continuous on `U × [0, 1]`.
* `contDiffOn_C3_of_partials_C2`: if `f : ℝ × ℝ → ℝ` has partial derivatives `fx, ft` that are `C^2`
  on open `U`, then `f` is `C^3` on `U` with explicit `C^3` norm bound from `|f|` and `C^2` bounds
  on `fx, ft`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory

/-! ### Integrability of `(√(s * (1 - s)))⁻¹` on `[0, 1]` -/

/-- The Beta-weight `s ↦ (√(s * (1 - s)))⁻¹` is `IntervalIntegrable` on `[0, 1]`. -/
lemma inv_sqrt_mul_one_sub_integrable :
    IntervalIntegrable (fun s : ℝ => (Real.sqrt (s * (1 - s)))⁻¹) volume 0 1 := by
  have h1 : IntervalIntegrable (fun s : ℝ => (Real.sqrt (s * (1 - s)))⁻¹) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hdom : IntegrableOn (fun s : ℝ => Real.sqrt 2 * s ^ (-(1 / 2 : ℝ))) (Ioc 0 (1 / 2)) volume := by
      have hr : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
      exact hr.const_mul (Real.sqrt 2)
    have hmeas : AEStronglyMeasurable (fun s : ℝ => (Real.sqrt (s * (1 - s)))⁻¹)
        (volume.restrict (Ioc 0 (1 / 2))) := by
      have hc : ContinuousOn (fun s : ℝ => (Real.sqrt (s * (1 - s)))⁻¹) (Ioc 0 (1 / 2)) := by
        refine ContinuousOn.inv₀ ?_ fun s hs => ?_
        · fun_prop
        · exact (Real.sqrt_pos.mpr (mul_pos hs.1 (by linarith [hs.2]))).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioc
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hs_pos : 0 < s := hs.1
    have h1s : 1 / 2 ≤ 1 - s := by linarith [hs.2]
    have hmul : s / 2 ≤ s * (1 - s) := by nlinarith only [hs_pos, h1s]
    have hsq : Real.sqrt (s / 2) ≤ Real.sqrt (s * (1 - s)) := Real.sqrt_le_sqrt hmul
    have hinv : (Real.sqrt (s * (1 - s)))⁻¹ ≤ (Real.sqrt (s / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq
    refine hinv.trans_eq ?_
    rw [Real.sqrt_div hs_pos.le, inv_div, div_eq_mul_inv, Real.sqrt_eq_rpow s, ← Real.rpow_neg hs_pos.le]
  have h2 : IntervalIntegrable (fun s : ℝ => (Real.sqrt (s * (1 - s)))⁻¹) volume (1 / 2) 1 := by
    have hcomp := h1.comp_sub_left 1
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hsub0 : (1 : ℝ) - 0 = 1 := by norm_num
    rw [hsub, hsub0] at hcomp
    have heq : (fun x : ℝ => (Real.sqrt ((1 - x) * (1 - (1 - x))))⁻¹) =
        fun s : ℝ => (Real.sqrt (s * (1 - s)))⁻¹ := by funext s; congr 2; ring
    rw [heq] at hcomp
    exact hcomp.symm
  exact h1.trans h2

/-! ### Differentiating weighted `0..1` integrals -/

/-- Norm bound on a weighted `0..1` integral. -/
lemma norm_weighted_intervalIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {g : ℝ → E} {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ M) :
    ‖∫ s in (0 : ℝ)..1, w s • g s‖ ≤ (∫ s in (0 : ℝ)..1, |w s|) * max M 0 := by
  have h1 : ‖∫ s in (0 : ℝ)..1, w s • g s‖ ≤ ∫ s in (0 : ℝ)..1, |w s| * max M 0 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (hw.abs.mul_const (max M 0))
    filter_upwards with s hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left M 0)) (abs_nonneg _)
  rwa [intervalIntegral.integral_mul_const] at h1

/-- Continuity of `p ↦ ∫ s in 0..1, w s • F p s` on open `U` when `w` is `IntervalIntegrable`
and `F` is jointly continuous on `U × [0, 1]`. -/
lemma continuousOn_weighted_intervalIntegral {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {U : Set X} (hU : IsOpen U)
    {F : X → ℝ → E} (hFc : ContinuousOn (fun q : X × ℝ => F q.1 q.2) (U ×ˢ Icc 0 1)) :
    ContinuousOn (fun p => ∫ s in (0 : ℝ)..1, w s • F p s) U := by
  intro p₀ hp₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  set K0 : Set X := Metric.closedBall p₀ (r / 2)
  have hK0_sub : K0 ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  have hK0_nhds : K0 ∈ 𝓝 p₀ := Metric.closedBall_mem_nhds p₀ (half_pos hr_pos)
  have hK0_comp : IsCompact K0 := isCompact_closedBall p₀ (r / 2)
  obtain ⟨M0, hM0⟩ := (hK0_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hFc.mono (Set.prod_mono hK0_sub subset_rfl))
  have hw_meas : AEStronglyMeasurable w (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]; exact hw.1.aestronglyMeasurable
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun s => |w s| * max M0 0) ?_ ?_
    (hw.abs.mul_const (max M0 0)) ?_
  · filter_upwards [hK0_nhds] with p hp
    have hFp : ContinuousOn (F p) (Icc 0 1) :=
      hFc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hK0_sub hp, hs⟩
    have hFm : AEStronglyMeasurable (F p) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (hFp.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hw_meas.smul hFm
  · filter_upwards [hK0_nhds] with p hp
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM0 (p, s) ⟨hp, Ioc_subset_Icc_self hs⟩).trans (le_max_left _ _)) (abs_nonneg _)
  · filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hcs : ContinuousAt (fun p => F p s) p₀ :=
      ((hFc.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hp, Ioc_subset_Icc_self hs⟩).continuousAt
        (hU.mem_nhds hp₀))
    exact continuousAt_const.smul hcs

/-- Differentiating `p ↦ ∫ s in 0..1, w s • F p s` at `p₀ ∈ U` (`U` open), where `w` is an
`IntervalIntegrable` scalar weight and `F, F'` are jointly continuous on `U × [0, 1]`. -/
lemma hasFDerivAt_weighted_intervalIntegral {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {U : Set X} (hU : IsOpen U)
    {F : X → ℝ → E} {F' : X → ℝ → X →L[ℝ] E}
    (hFc : ContinuousOn (fun q : X × ℝ => F q.1 q.2) (U ×ˢ Icc 0 1))
    (hF'c : ContinuousOn (fun q : X × ℝ => F' q.1 q.2) (U ×ˢ Icc 0 1))
    (hdiff : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => F x s) (F' p s) p)
    {p₀ : X} (hp₀ : p₀ ∈ U) :
    HasFDerivAt (fun p => ∫ s in (0 : ℝ)..1, w s • F p s)
      (∫ s in (0 : ℝ)..1, w s • F' p₀ s) p₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  set K0 : Set X := Metric.closedBall p₀ (r / 2)
  have hK0_sub : K0 ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  have hK0_nhds : K0 ∈ 𝓝 p₀ := Metric.closedBall_mem_nhds p₀ (half_pos hr_pos)
  have hK0_comp : IsCompact K0 := isCompact_closedBall p₀ (r / 2)
  obtain ⟨M0, hM0⟩ := (hK0_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hFc.mono (Set.prod_mono hK0_sub subset_rfl))
  obtain ⟨M1, hM1⟩ := (hK0_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hF'c.mono (Set.prod_mono hK0_sub subset_rfl))
  have hw_meas : AEStronglyMeasurable w (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]; exact hw.1.aestronglyMeasurable
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (H := X) (E := E)
    (F := fun p s => w s • F p s) (F' := fun p s => w s • F' p s)
    (s := K0) (bound := fun s => |w s| * max M1 0) hK0_nhds ?_ ?_ ?_ ?_ (hw.abs.mul_const (max M1 0)) ?_
  · filter_upwards [hK0_nhds] with p hp
    have hFp : ContinuousOn (F p) (Icc 0 1) :=
      hFc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hK0_sub hp, hs⟩
    have hFm : AEStronglyMeasurable (F p) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (hFp.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hw_meas.smul hFm
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hFp : ContinuousOn (F p₀) (Icc 0 1) :=
      hFc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hp₀, hs⟩
    have hmeas : AEStronglyMeasurable (fun s => w s • F p₀ s) (volume.restrict (Ioc 0 1)) := by
      have hFm := (hFp.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hw' : AEStronglyMeasurable w (volume.restrict (Ioc 0 1)) := hw.1.aestronglyMeasurable
      exact hw'.smul hFm
    have hdom : IntegrableOn (fun s => |w s| * max M0 0) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hw.abs.mul_const (max M0 0)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((hM0 (p₀, s) ⟨Metric.mem_closedBall_self (half_pos hr_pos).le, Ioc_subset_Icc_self hs⟩).trans (le_max_left _ _))
      (abs_nonneg _)
  · have hF'p : ContinuousOn (F' p₀) (Icc 0 1) :=
      hF'c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hp₀, hs⟩
    have hF'm : AEStronglyMeasurable (F' p₀) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (hF'p.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hw_meas.smul hF'm
  · filter_upwards with s hs p hp
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM1 (p, s) ⟨hp, Ioc_subset_Icc_self hs⟩).trans (le_max_left _ _)) (abs_nonneg _)
  · filter_upwards with s hs p hp
    rw [uIoc_of_le zero_le_one] at hs
    exact (hdiff p (hK0_sub hp) s (Ioc_subset_Icc_self hs)).const_smul (w s)

/-- `C^2` regularity and explicit `C^2` derivative formulas for `g p := ∫ s in 0..1, w s * Φ p s`
on an open set `U ⊆ X` (`X` a proper normed space, e.g. `ℝ × ℝ` or `(ℝ × ℝ) × ℝ`). -/
theorem contDiffOn_weighted_intervalIntegral_C2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {U : Set X} (hU : IsOpen U)
    {Φ : X → ℝ → ℝ} {Φ1 : X → ℝ → X →L[ℝ] ℝ}
    {Φ2 : X → ℝ → X →L[ℝ] (X →L[ℝ] ℝ)}
    (hΦc : ContinuousOn (fun q : X × ℝ => Φ q.1 q.2) (U ×ˢ Icc 0 1))
    (hΦ1c : ContinuousOn (fun q : X × ℝ => Φ1 q.1 q.2) (U ×ˢ Icc 0 1))
    (hΦ2c : ContinuousOn (fun q : X × ℝ => Φ2 q.1 q.2) (U ×ˢ Icc 0 1))
    (hd1 : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => Φ x s) (Φ1 p s) p)
    (hd2 : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => Φ1 x s) (Φ2 p s) p) :
    let g : X → ℝ := fun p => ∫ s in (0 : ℝ)..1, w s * Φ p s
    ContDiffOn ℝ 2 g U ∧
      (∀ p ∈ U, fderiv ℝ g p = ∫ s in (0 : ℝ)..1, w s • Φ1 p s) ∧
      (∀ p ∈ U, fderiv ℝ (fderiv ℝ g) p = ∫ s in (0 : ℝ)..1, w s • Φ2 p s) := by
  intro g
  set g1 : X → X →L[ℝ] ℝ := fun p => ∫ s in (0 : ℝ)..1, w s • Φ1 p s
  set g2 : X → X →L[ℝ] (X →L[ℝ] ℝ) := fun p => ∫ s in (0 : ℝ)..1, w s • Φ2 p s
  have hg_d : ∀ p ∈ U, HasFDerivAt g (g1 p) p := fun p hp => by
    simpa only [smul_eq_mul] using hasFDerivAt_weighted_intervalIntegral hw hU hΦc hΦ1c hd1 hp
  have hg1_d : ∀ p ∈ U, HasFDerivAt g1 (g2 p) p := fun p hp =>
    hasFDerivAt_weighted_intervalIntegral hw hU hΦ1c hΦ2c hd2 hp
  have hg2_c : ContinuousOn g2 U := continuousOn_weighted_intervalIntegral hw hU hΦ2c
  have hg1_cd : ContDiffOn ℝ 1 g1 U := by
    intro p hp
    refine ((contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr ⟨g2, ⟨U, hU.mem_nhds hp, hg1_d⟩, ?_⟩).contDiffWithinAt
    change ContDiffAt ℝ 0 g2 p
    rw [contDiffAt_zero]; exact ⟨U, hU.mem_nhds hp, hg2_c⟩
  have hg_cd : ContDiffOn ℝ 2 g U := by
    intro p hp
    refine ((contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨g1, ⟨U, hU.mem_nhds hp, hg_d⟩, hg1_cd.contDiffAt (hU.mem_nhds hp)⟩).contDiffWithinAt
  have hf1 : ∀ p ∈ U, fderiv ℝ g p = g1 p := fun p hp => (hg_d p hp).fderiv
  have hf2 : ∀ p ∈ U, fderiv ℝ (fderiv ℝ g) p = g2 p := fun p hp => by
    have hcongr : fderiv ℝ g =ᶠ[𝓝 p] g1 := by filter_upwards [hU.mem_nhds hp] with q hq; exact hf1 q hq
    rw [hcongr.fderiv_eq, (hg1_d p hp).fderiv]
  exact ⟨hg_cd, hf1, hf2⟩

/-- Convenience wrapper: if `Ψ : X × ℝ → ℝ` is `ContDiffOn ℝ 2` on an open product `U ×ˢ V` with
`[0, 1] ⊆ V`, then `p ↦ ∫ s in 0..1, w s * Ψ (p, s)` is `ContDiffOn ℝ 2` on `U`. -/
theorem contDiffOn_weighted_intervalIntegral_C2_of_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {U : Set X} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hI : Icc (0 : ℝ) 1 ⊆ V)
    {Ψ : X × ℝ → ℝ} (hΨ : ContDiffOn ℝ 2 Ψ (U ×ˢ V)) :
    ContDiffOn ℝ 2 (fun p => ∫ s in (0 : ℝ)..1, w s * Ψ (p, s)) U := by
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  let inl : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
  let Φ1 : X → ℝ → X →L[ℝ] ℝ := fun p s => (fderiv ℝ Ψ (p, s)).comp inl
  let post : ((X × ℝ) →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ).flip inl
  let Φ2 : X → ℝ → X →L[ℝ] (X →L[ℝ] ℝ) := fun p s => post.comp ((fderiv ℝ (fderiv ℝ Ψ) (p, s)).comp inl)
  have hΨ1_cd : ContDiffOn ℝ 1 (fderiv ℝ Ψ) (U ×ˢ V) := by
    intro q hq
    exact ((hΨ.contDiffAt (hUV.mem_nhds hq)).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
  have hΨ2_c : ContinuousOn (fderiv ℝ (fderiv ℝ Ψ)) (U ×ˢ V) := by
    intro q hq
    exact ((hΨ1_cd.contDiffAt (hUV.mem_nhds hq)).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hsub : U ×ˢ Icc (0 : ℝ) 1 ⊆ U ×ˢ V := Set.prod_mono subset_rfl hI
  have hΦc : ContinuousOn (fun q : X × ℝ => Ψ (q.1, q.2)) (U ×ˢ Icc 0 1) := hΨ.continuousOn.mono hsub
  have hΦ1c : ContinuousOn (fun q : X × ℝ => Φ1 q.1 q.2) (U ×ˢ Icc 0 1) :=
    (post.continuous.comp_continuousOn hΨ1_cd.continuousOn).mono hsub
  have hΦ2c : ContinuousOn (fun q : X × ℝ => Φ2 q.1 q.2) (U ×ˢ Icc 0 1) :=
    (continuousOn_const.clm_comp (hΨ2_c.clm_comp continuousOn_const)).mono hsub
  have hd1 : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => Ψ (x, s)) (Φ1 p s) p := by
    intro p hp s hs
    have hq : (p, s) ∈ U ×ˢ V := ⟨hp, hI hs⟩
    have hd := (hΨ.contDiffAt (hUV.mem_nhds hq)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hin : HasFDerivAt (fun x : X => (x, s)) inl p := (hasFDerivAt_id p).prodMk (hasFDerivAt_const s p)
    exact hd.comp p hin
  have hd2 : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => Φ1 x s) (Φ2 p s) p := by
    intro p hp s hs
    have hq : (p, s) ∈ U ×ˢ V := ⟨hp, hI hs⟩
    have hd := (hΨ1_cd.contDiffAt (hUV.mem_nhds hq)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hin : HasFDerivAt (fun x : X => (x, s)) inl p := (hasFDerivAt_id p).prodMk (hasFDerivAt_const s p)
    exact (post.hasFDerivAt.comp p (hd.comp p hin))
  exact (contDiffOn_weighted_intervalIntegral_C2 hw hU hΦc hΦ1c hΦ2c hd1 hd2).1

/-! ### `C^3` regularity and norm bound on `ℝ × ℝ` from `C^2` partial derivatives -/

/-- If `f : ℝ × ℝ → ℝ` has partial derivatives `fx, ft` on open `U` that are continuous on `U`,
then `f` is Fréchet differentiable at every `p ∈ U` with derivative `fx p • fst + ft p • snd`. -/
lemma hasFDerivAt_of_continuous_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f fx ft : ℝ × ℝ → ℝ}
    (hfx : ∀ p ∈ U, HasDerivAt (fun x => f (x, p.2)) (fx p) p.1)
    (hft : ∀ p ∈ U, HasDerivAt (fun y => f (p.1, y)) (ft p) p.2)
    (hfx_c : ContinuousOn fx U)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) :
    HasFDerivAt f (fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + ft p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  -- Continuity of `fx` at `p₀` gives `δ1 > 0`
  have hfx_at : ContinuousAt fx p₀ := hfx_c.continuousAt (hU.mem_nhds hp₀)
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp hfx_at (ε / 2) (half_pos hε)
  -- Differentiability in `t` at `p₀` gives `δ2 > 0`
  have hft_o := (hasDerivAt_iff_isLittleO.mp (hft p₀ hp₀))
  rw [Asymptotics.isLittleO_iff] at hft_o
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.eventually_nhds_iff.mp (hft_o (half_pos hε))
  set δ : ℝ := min (r / 2) (min δ1 δ2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (lt_min hδ1_pos hδ2_pos)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h.1‖ < δ := lt_of_le_of_lt (norm_fst_le h) hh
  have hh2 : ‖h.2‖ < δ := lt_of_le_of_lt (norm_snd_le h) hh
  -- Term 1: `|f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1, p₀.2 + h.2) - fx p₀ * h.1| ≤ (ε / 2) * ‖h.1‖`
  have hterm1 : ‖f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1, p₀.2 + h.2) - fx p₀ * h.1‖ ≤ (ε / 2) * ‖h.1‖ := by
    let g : ℝ → ℝ := fun x => f (x, p₀.2 + h.2) - fx p₀ * x
    have hg_diff : ∀ x ∈ uIcc p₀.1 (p₀.1 + h.1), HasDerivAt g (fx (x, p₀.2 + h.2) - fx p₀) x := by
      intro x hx
      have hx_dist : ‖x - p₀.1‖ ≤ ‖h.1‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total p₀.1 (p₀.1 + h.1) with hle | hle
        · rw [uIcc_of_le hle] at hx; rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
        · rw [uIcc_of_ge hle] at hx; rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
      have hmem : (x, p₀.2 + h.2) ∈ U := by
        apply hr_sub; rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [dist_eq_norm]; exact lt_of_le_of_lt hx_dist (lt_of_lt_of_le hh1 ((min_le_left _ _).trans (by linarith)))
        · rw [dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hh2 ((min_le_left _ _).trans (by linarith))
      exact (hfx (x, p₀.2 + h.2) hmem).sub ((hasDerivAt_id x).const_mul (fx p₀) |>.congr_deriv (mul_one _))
    have hg_bd : ∀ x ∈ uIcc p₀.1 (p₀.1 + h.1), ‖fx (x, p₀.2 + h.2) - fx p₀‖ ≤ ε / 2 := by
      intro x hx
      have hx_dist : ‖x - p₀.1‖ ≤ ‖h.1‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total p₀.1 (p₀.1 + h.1) with hle | hle
        · rw [uIcc_of_le hle] at hx; rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
        · rw [uIcc_of_ge hle] at hx; rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
      have hd : dist (x, p₀.2 + h.2) p₀ < δ1 := by
        rw [Prod.dist_eq]; refine max_lt ?_ ?_
        · rw [dist_eq_norm]; exact lt_of_le_of_lt hx_dist (lt_of_lt_of_le hh1 ((min_le_right _ _).trans (min_le_left _ _)))
        · rw [dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hh2 ((min_le_right _ _).trans (min_le_left _ _))
      exact (hδ1 hd).le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg_diff x hx).hasDerivWithinAt) hg_bd (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    have heq : g (p₀.1 + h.1) - g p₀.1 = f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1, p₀.2 + h.2) - fx p₀ * h.1 := by
      dsimp only [g]; ring
    rw [heq, add_sub_cancel_left] at hmv
    exact hmv
  -- Term 2: `|f (p₀.1, p₀.2 + h.2) - f p₀ - ft p₀ * h.2| ≤ (ε / 2) * ‖h.2‖`
  have hterm2 : ‖f (p₀.1, p₀.2 + h.2) - f p₀ - ft p₀ * h.2‖ ≤ (ε / 2) * ‖h.2‖ := by
    have hd2 : dist (p₀.2 + h.2) p₀.2 < δ2 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hh2 ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [add_sub_cancel_left, smul_eq_mul, mul_comm (ft p₀)] using hδ2 hd2
  -- Combine
  have hcomb : f (p₀ + h) - f p₀ - (fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + ft p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
      (f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1, p₀.2 + h.2) - fx p₀ * h.1) +
        (f (p₀.1, p₀.2 + h.2) - f p₀ - ft p₀ * h.2) := by
    have hp_eq : p₀ + h = (p₀.1 + h.1, p₀.2 + h.2) := rfl
    rw [hp_eq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  rw [hcomb]
  calc ‖_ + _‖ ≤ ‖f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1, p₀.2 + h.2) - fx p₀ * h.1‖ +
        ‖f (p₀.1, p₀.2 + h.2) - f p₀ - ft p₀ * h.2‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖h.1‖ + (ε / 2) * ‖h.2‖ := add_le_add hterm1 hterm2
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le h) (half_pos hε).le)
          (mul_le_mul_of_nonneg_left (norm_snd_le h) (half_pos hε).le)
    _ = ε * ‖h‖ := by ring

/-- If `f : ℝ × ℝ → ℝ` has `C^2` partial derivatives `fx, ft` on open `U`, then `f` is `C^3` on `U`,
and on any `K_p ⊆ U` with `UniqueDiffOn ℝ K_p`, its `iteratedFDerivWithin` of order `i ≤ 3` is
bounded by `max Mf (2 * M)` where `‖f‖ ≤ Mf` and `‖fderiv^k fx‖, ‖fderiv^k ft‖ ≤ M` for `k ≤ 2`. -/
theorem contDiffOn_C3_of_partials_C2 {U K_p : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : K_p ⊆ U)
    (hUK : UniqueDiffOn ℝ K_p)
    {f fx ft : ℝ × ℝ → ℝ}
    (hfx : ∀ p ∈ U, HasDerivAt (fun x => f (x, p.2)) (fx p) p.1)
    (hft : ∀ p ∈ U, HasDerivAt (fun y => f (p.1, y)) (ft p) p.2)
    (hfx_cd : ContDiffOn ℝ 2 fx U) (hft_cd : ContDiffOn ℝ 2 ft U)
    {Mf M : ℝ} (_hMf0 : 0 ≤ Mf) (_hM0 : 0 ≤ M)
    (hMf : ∀ p ∈ K_p, ‖f p‖ ≤ Mf)
    (hM_x : ∀ p ∈ K_p, ‖fx p‖ ≤ M ∧ ‖fderiv ℝ fx p‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ fx) p‖ ≤ M)
    (hM_t : ∀ p ∈ K_p, ‖ft p‖ ≤ M ∧ ‖fderiv ℝ ft p‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ft) p‖ ≤ M) :
    ContDiffOn ℝ 3 f K_p ∧
      ∀ i ≤ 3, ∀ p ∈ K_p, ‖iteratedFDerivWithin ℝ i f K_p p‖ ≤ max Mf (2 * M) := by
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun p => fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + ft p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf_d : ∀ p ∈ U, HasFDerivAt f (L p) p := fun p hp =>
    hasFDerivAt_of_continuous_partials hU hfx hft hfx_cd.continuousOn hp
  have hL_cd : ContDiffOn ℝ 2 L U :=
    (hfx_cd.smul contDiffOn_const).add (hft_cd.smul contDiffOn_const)
  have hf_cd_U : ContDiffOn ℝ 3 f U := by
    intro p hp
    refine ((contDiffAt_succ_iff_hasFDerivAt (n := 2)).mpr
      ⟨L, ⟨U, hU.mem_nhds hp, hf_d⟩, hL_cd.contDiffAt (hU.mem_nhds hp)⟩).contDiffWithinAt
  refine ⟨hf_cd_U.mono hsub, fun i hi p hp => ?_⟩
  have hfeq : iteratedFDerivWithin ℝ i f K_p p = iteratedFDeriv ℝ i f p := by
    have h1 := iteratedFDerivWithin_subset hsub hUK hU.uniqueDiffOn (hf_cd_U.of_le (by exact_mod_cast hi)) hp
    rw [h1, iteratedFDerivWithin_of_isOpen i hU (hsub hp)]
  rw [hfeq]
  -- Bound `‖iteratedFDeriv ℝ i f p‖` for `i = 0, 1, 2, 3`
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa only [one_mul, ContinuousLinearMap.coe_fst'] using norm_fst_le v
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa only [one_mul, ContinuousLinearMap.coe_snd'] using norm_snd_le v
  have hL_eq : fderiv ℝ f =ᶠ[𝓝 p] L := by
    filter_upwards [hU.mem_nhds (hsub hp)] with q hq; exact (hf_d q hq).fderiv
  have hnorm_succ : ∀ (n : ℕ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ),
      ‖iteratedFDeriv ℝ (n + 1) g q‖ = ‖iteratedFDeriv ℝ n (fderiv ℝ g) q‖ := fun n g q => by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
  have hnorm2_eq : ∀ (g : ℝ × ℝ → ℝ), ‖iteratedFDeriv ℝ 2 g p‖ = ‖fderiv ℝ (fderiv ℝ g) p‖ := fun g => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hnorm_succ 1 g p, norm_iteratedFDeriv_one]
  let Ax : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let At : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hAx_le : ‖Ax‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    calc ‖Ax a‖ = ‖a‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ := norm_smul a _
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hfst (norm_nonneg a)
      _ = 1 * ‖a‖ := by ring
  have hAt_le : ‖At‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    calc ‖At a‖ = ‖a‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_smul a _
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hsnd (norm_nonneg a)
      _ = 1 * ‖a‖ := by ring
  have hL_def : L = (Ax ∘ fx) + (At ∘ ft) := rfl
  have hiter_bound : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k L p‖ ≤ 2 * M := by
    intro k hk
    have hfx_k : ContDiffAt ℝ k fx p := (hfx_cd.contDiffAt (hU.mem_nhds (hsub hp))).of_le (by exact_mod_cast hk)
    have hft_k : ContDiffAt ℝ k ft p := (hft_cd.contDiffAt (hU.mem_nhds (hsub hp))).of_le (by exact_mod_cast hk)
    have hadd : iteratedFDeriv ℝ k L p =
        Ax.compContinuousMultilinearMap (iteratedFDeriv ℝ k fx p) +
          At.compContinuousMultilinearMap (iteratedFDeriv ℝ k ft p) := by
      rw [hL_def, iteratedFDeriv_add_apply (Ax.contDiff.contDiffAt.comp p hfx_k) (At.contDiff.contDiffAt.comp p hft_k),
        Ax.iteratedFDeriv_comp_left hfx_k le_rfl, At.iteratedFDeriv_comp_left hft_k le_rfl]
    have hkx : ‖iteratedFDeriv ℝ k fx p‖ ≤ M := by
      interval_cases k
      · rw [norm_iteratedFDeriv_zero]; exact (hM_x p hp).1
      · rw [norm_iteratedFDeriv_one]; exact (hM_x p hp).2.1
      · rw [hnorm2_eq]; exact (hM_x p hp).2.2
    have hkt : ‖iteratedFDeriv ℝ k ft p‖ ≤ M := by
      interval_cases k
      · rw [norm_iteratedFDeriv_zero]; exact (hM_t p hp).1
      · rw [norm_iteratedFDeriv_one]; exact (hM_t p hp).2.1
      · rw [hnorm2_eq]; exact (hM_t p hp).2.2
    rw [hadd]
    calc ‖_ + _‖ ≤ ‖Ax.compContinuousMultilinearMap (iteratedFDeriv ℝ k fx p)‖ +
          ‖At.compContinuousMultilinearMap (iteratedFDeriv ℝ k ft p)‖ := norm_add_le _ _
      _ ≤ ‖Ax‖ * ‖iteratedFDeriv ℝ k fx p‖ + ‖At‖ * ‖iteratedFDeriv ℝ k ft p‖ :=
            add_le_add (Ax.norm_compContinuousMultilinearMap_le _) (At.norm_compContinuousMultilinearMap_le _)
      _ ≤ 1 * M + 1 * M := add_le_add (mul_le_mul hAx_le hkx (norm_nonneg _) zero_le_one)
            (mul_le_mul hAt_le hkt (norm_nonneg _) zero_le_one)
      _ = 2 * M := by ring
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact (hMf p hp).trans (le_max_left _ _)
  | succ k =>
    have hk : k ≤ 2 := by omega
    rw [hnorm_succ k f p, (hL_eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (hiter_bound k hk).trans (le_max_right _ _)

end FormalResearch.JacobiEigenvectors.TheoremA

end
