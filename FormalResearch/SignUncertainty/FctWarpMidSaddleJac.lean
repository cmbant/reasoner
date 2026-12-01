/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidSaddle
public import FormalResearch.SignUncertainty.FctCfuTheta

/-!
# Middle-band curvature cancellation and exact saddle Jacobian identity (`fct:warp-mid`)

Leaf helper module for `FctWarpMidModel.lean` and `FctWarpMidNewton.lean`:
* `mid_outerTheta_curv_le`: `|(θ_ε'(t) - θ₁^ε) / m(t) - θ_ε''(t) / m'(t)| ≤ C * t²` on `(0, 1/8]`.
* `mid_saddle_jac_eq`: at `u₀ = 2 √v`, proves `T(u₀) = τ̃₀(L)`, `Y(u₀) = S.A q`,
  `(L - θ₁^ε / c) * S.V(q, 0) = ã`, and the exact two-point Jacobian identity
  `Jfun S.V fctH (τ₁²) (q, Y(u₀)) = √((L - θ₁^ε/c) / m(τ̃₀)) * √(m'(τ̃₀) / (-Φ̃''(τ̃₀)))`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.FctSym FormalResearch.Asymptotics FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

/-- The kind-indexed `warpNu` square-root form (star: `warpNu_eq_sqrt`, definitionally). -/
lemma warpNuK_eq_sqrt (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) :
    warpNuK kind K4 ε c L1 α = Real.sqrt ((concreteInnerVK kind) K4 ε c L1 α 0 / warpTauStar) := rfl

/-! ### 1. `outerTheta` curvature cancellation bound on `(0, 1/8]` -/

private lemma mid_deriv_outerTheta_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    HasDerivAt (outerTheta ε) (ctTheta1 ε) 0 := by
  obtain ⟨th, hth, hrel, hth0, _⟩ := theta_hat hε
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Tendsto (fun x : ℝ => th (x ^ 2)) (𝓝[≠] 0) (𝓝 (th 0)) := by
    have h0 : ContinuousAt (fun x : ℝ => th (x ^ 2)) 0 :=
      hth.continuousAt.comp_of_eq ((continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).pow 2) (by norm_num)
    exact (by simpa [zero_pow (by norm_num : 2 ≠ 0)] using h0.tendsto :
      Tendsto (fun x : ℝ => th (x ^ 2)) (𝓝 0) (𝓝 (th 0))).mono_left nhdsWithin_le_nhds
  rw [hth0] at hcont
  refine hcont.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hrel, self_mem_nhdsWithin] with x hx hne
  have hne' : x ≠ 0 := hne
  rw [slope_def_field, sub_zero, outerTheta_zero, sub_zero, hx]
  field_simp [hne']

/-- `|(θ_ε'(t) - θ₁^ε)/m(t) - θ_ε''(t)/m'(t)| ≤ C_θ * t²` uniformly for `ε = ±1` and `t ∈ (0, 1/8]`. -/
lemma mid_outerTheta_curv_le :
    ∃ C_θ : ℝ, 0 ≤ C_θ ∧ ∀ {ε t : ℝ}, (ε = 1 ∨ ε = -1) → 0 < t → t ≤ 1 / 8 →
      |(deriv (outerTheta ε) t - ctTheta1 ε) / uctM t - iteratedDeriv 2 (outerTheta ε) t / uctMderiv t| ≤
        C_θ * t ^ 2 := by
  have hbound : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 8 →
      |(deriv (outerTheta ε) t - ctTheta1 ε) / uctM t - iteratedDeriv 2 (outerTheta ε) t / uctMderiv t| ≤
        B * t ^ 2 := by
    intro ε hε
    let g : ℝ → ℝ := fun x => outerTheta ε x - ctTheta1 ε * x
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      ((contDiff_outerTheta ε).of_le le_top).sub (contDiff_const.mul contDiff_id)
    have hg_odd : ∀ x, g (-x) = -g x := fun x => by
      dsimp only [g]; rw [outerTheta_neg ε x]; ring
    have hg_d1 : deriv g 0 = 0 := by
      have hd_th : deriv (outerTheta ε) 0 = ctTheta1 ε := (mid_deriv_outerTheta_zero hε).deriv
      have hd_g : HasDerivAt g (deriv (outerTheta ε) 0 - ctTheta1 ε) 0 :=
        (((contDiff_outerTheta ε).of_le le_top).differentiable (by norm_num : (⊤ : WithTop ℕ∞) ≠ 0) 0).hasDerivAt.sub
          (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ctTheta1 ε))
      rw [hd_g.deriv, hd_th, sub_self]
    have hg_d2 : iteratedDeriv 2 g 0 = 0 := by
      simpa using iteratedDeriv_even_zero_of_odd hg_odd 1
    have hg_deriv_eq : ∀ x, deriv g x = deriv (outerTheta ε) x - ctTheta1 ε := fun x => by
      have hd := (((contDiff_outerTheta ε).of_le le_top).differentiable (by norm_num : (⊤ : WithTop ℕ∞) ≠ 0) x).hasDerivAt.sub
        (by simpa using (hasDerivAt_id x).const_mul (ctTheta1 ε))
      exact hd.deriv
    have hg_d2_eq : ∀ x, iteratedDeriv 2 g x = iteratedDeriv 2 (outerTheta ε) x := fun x => by
      have hlin2 : iteratedDeriv 2 (fun y : ℝ => ctTheta1 ε * y) x = 0 := by
        rw [iteratedDeriv_succ', show deriv (fun y : ℝ => ctTheta1 ε * y) = fun _ => ctTheta1 ε by
          ext y; simp]
        simp
      have hcd_θ : ContDiffAt ℝ 2 (outerTheta ε) x :=
        (contDiff_outerTheta ε).contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ω)
      have hcd_l : ContDiffAt ℝ 2 (fun y : ℝ => ctTheta1 ε * y) x :=
        (contDiff_const.mul contDiff_id).contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ω)
      change iteratedDeriv 2 (outerTheta ε - fun y : ℝ => ctTheta1 ε * y) x = _
      rw [iteratedDeriv_sub hcd_θ hcd_l, hlin2, sub_zero]
    let qθ : ℝ → ℝ := fun x => divT2_theta1 g x / mQ x - divT_theta2 g x / mD x
    have hqθ_cd : ContDiffOn ℝ (⊤ : ℕ∞) qθ (Ioo (-1 / 4) (1 / 4)) := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (divT2_theta1 g) :=
        contDiff_hadamard_integral (continuous_const.sub continuous_id) (contDiff_iteratedDeriv_infty hg_cd 3)
      have h2_eq : divT_theta2 g = fun x => ∫ s in (0 : ℝ)..1, (1 : ℝ) * iteratedDeriv 3 g (s * x) :=
        funext fun x => by unfold divT_theta2; simp only [one_mul]
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (divT_theta2 g) := by
        rw [h2_eq]
        exact contDiff_hadamard_integral (w := fun _ => (1 : ℝ)) continuous_const
          (contDiff_iteratedDeriv_infty hg_cd 3)
      have hmQ_ne : ∀ x ∈ Ioo (-1 / 4 : ℝ) (1 / 4), mQ x ≠ 0 := fun x hx =>
        (mQ_pos_of_mem (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).ne'
      have hmD_ne : ∀ x ∈ Ioo (-1 / 4 : ℝ) (1 / 4), mD x ≠ 0 := fun x hx =>
        (mD_pos_of_mem (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).ne'
      exact (h1.contDiffOn.div contDiffOn_mQ hmQ_ne).sub (h2.contDiffOn.div contDiffOn_mD hmD_ne)
    have hqθ_even : ∀ x ∈ Ioo (-1 / 4 : ℝ) (1 / 4), qθ (-x) = qθ x := fun x hx => by
      have h3_even : ∀ u, iteratedDeriv 3 g (-u) = iteratedDeriv 3 g u := fun u => by
        have h := iteratedDeriv_odd_fn g hg_odd 3 u; norm_num at h; exact h
      have hd1 : divT2_theta1 g (-x) = divT2_theta1 g x := by
        unfold divT2_theta1; refine intervalIntegral.integral_congr fun s _ => by rw [mul_neg, h3_even]
      have hd2 : divT_theta2 g (-x) = divT_theta2 g x := by
        unfold divT_theta2; refine intervalIntegral.integral_congr fun s _ => by rw [mul_neg, h3_even]
      have hab : |x| < 1 / 4 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp only [qθ]; rw [hd1, hd2, mQ_even, mD_even hab]
    have hqθ_0 : qθ 0 = 0 := by
      have d1 : divT2_theta1 g 0 = (1 / 2 : ℝ) * iteratedDeriv 3 g 0 := by
        unfold divT2_theta1
        simp_rw [mul_zero, intervalIntegral.integral_mul_const]
        have hi : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
          rw [show (fun s : ℝ => 1 - s) = (fun s => (1 : ℝ) - id s) from rfl,
            intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
            intervalIntegral.integral_const, show (id : ℝ → ℝ) = (fun s => s) from rfl, integral_id]
          norm_num
        rw [hi]
      have d2 : divT_theta2 g 0 = iteratedDeriv 3 g 0 := by
        unfold divT_theta2; simp
      dsimp only [qθ]
      rw [d1, d2, mQ_zero, mD_zero]
      field_simp [Real.pi_ne_zero]; ring
    have hqθ_d1 : deriv qθ 0 = 0 := by
      have hcd1 : ContDiffAt ℝ 1 qθ 0 :=
        (hqθ_cd.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 4) (1 / 4)))).of_le
          (by norm_num)
      have hd_pos : HasDerivAt qθ (deriv qθ 0) 0 :=
        (hcd1.differentiableAt (by norm_num)).hasDerivAt
      have hev : (fun x => qθ (-x)) =ᶠ[𝓝 (0 : ℝ)] qθ := by
        filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 4) (1 / 4))] with x hx
        exact hqθ_even x hx
      have hd_neg : HasDerivAt (fun x => qθ (-x)) (-deriv qθ 0) 0 := by
        have hd_at : HasDerivAt qθ (deriv qθ 0) (-0 : ℝ) := by simpa only [neg_zero] using hd_pos
        have h := hd_at.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        exact h.congr_deriv (by ring)
      have heq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd_pos
      linarith only [heq]
    have hcd_q'' : ContinuousOn (iteratedDeriv 2 qθ) (Icc (-1 / 8 : ℝ) (1 / 8)) := by
      have hcd2 : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv 2 qθ) (Ioo (-1 / 4) (1 / 4)) := by
        have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv qθ) (Ioo (-1 / 4) (1 / 4)) :=
          hqθ_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
        have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv qθ)) (Ioo (-1 / 4) (1 / 4)) :=
          h1.deriv_of_isOpen isOpen_Ioo (by norm_num)
        refine h2.congr fun x hx => ?_
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hcd2.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd_q''
    refine ⟨max B 0, le_max_right _ _, fun t ht0 ht18 => ?_⟩
    have ht_14 : t < 1 / 4 := by linarith only [ht18]
    have hsub : Icc (-1 / 8 : ℝ) (1 / 8) ⊆ Ioo (-1 / 4) (1 / 4) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlip1 : ∀ x ∈ Icc (-1 / 8 : ℝ) (1 / 8), |deriv qθ x| ≤ max B 0 * |x| := fun x hx => by
      have hder_cd : ContDiffOn ℝ 1 (deriv qθ) (Ioo (-1 / 4) (1 / 4)) :=
        (hqθ_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
      have hder_diff : DifferentiableOn ℝ (deriv qθ) (Ioo (-1 / 4) (1 / 4)) :=
        hder_cd.differentiableOn (by norm_num)
      have hm := (convex_Icc (-1 / 8 : ℝ) (1 / 8)).norm_image_sub_le_of_norm_deriv_le (f := deriv qθ)
        (C := max B 0)
        (fun y hy => hder_diff.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy)))
        (fun y hy => by
          rw [Real.norm_eq_abs, show deriv (deriv qθ) y = iteratedDeriv 2 qθ y by
            rw [iteratedDeriv_succ, iteratedDeriv_one]]
          exact (Real.norm_eq_abs _ ▸ hB y hy).trans (le_max_left _ _))
        (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 / 8) (1 / 8)) hx
      simpa only [hqθ_d1, sub_zero, Real.norm_eq_abs] using hm
    have hlip0 : |qθ t| ≤ max B 0 * t ^ 2 := by
      have ht_nonneg : 0 ≤ t := ht0.le
      have hconv : Convex ℝ (Icc (0 : ℝ) t) := convex_Icc 0 t
      have hm := hconv.norm_image_sub_le_of_norm_deriv_le (f := qθ) (C := max B 0 * t)
        (fun y hy => (hqθ_cd.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioo.mem_nhds (hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩)))
        (fun y hy => by
          rw [Real.norm_eq_abs]
          have h1 := hlip1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [abs_of_nonneg hy.1] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hy.2 (le_max_right _ _)))
        ⟨le_rfl, ht_nonneg⟩ ⟨ht_nonneg, le_rfl⟩
      rw [hqθ_0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht_nonneg] at hm
      exact hm.trans_eq (by ring)
    have hrew : (deriv (outerTheta ε) t - ctTheta1 ε) / uctM t - iteratedDeriv 2 (outerTheta ε) t / uctMderiv t =
        qθ t := by
      rw [← hg_deriv_eq t, ← hg_d2_eq t, uctM_eq_sq_mul_mQ ht0, uctMderiv_eq_mul_mD ht0 ht_14]
      have hd1 := (divT2_theta1_eq_div hg_cd hg_d1 hg_d2 ht0.ne').symm
      have hd2 := (divT_theta2_eq_div hg_cd hg_d2 ht0.ne').symm
      dsimp only [qθ]
      rw [← hd1, ← hd2]
      ring
    rw [hrew]; exact hlip0
  obtain ⟨B1, hB10, h1⟩ := hbound 1 (Or.inl rfl)
  obtain ⟨Bm1, hBm10, hm1⟩ := hbound (-1) (Or.inr rfl)
  refine ⟨max B1 Bm1, le_max_of_le_left hB10, fun {ε t} hε ht0 ht18 => ?_⟩
  rcases hε with rfl | rfl
  · exact (h1 t ht0 ht18).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (hm1 t ht0 ht18).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-! ### 2. Exact saddle identification & two-point Jacobian formula at `u₀ = 2 √v` -/

lemma mid_concretePhiTilde_deriv_eqK (kind : StripKernelChoice) {K4 ε c L1 α τ : ℝ} (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) (hτ : 0 < τ) :
    deriv (fun t : ℝ => (concretePhiTildeK kind) K4 ε c t (L1, α)) τ =
      L1 - uctM τ - c⁻¹ * deriv (outerTheta ε) τ +
        c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))))) τ := by
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hcτ : τ₁ ^ 4 * c = 1 := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc0.ne'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  have h0 := hmain hK4 hc0 hτ₁ hτD hcτ (show |(0 : ℝ)| ≤ τ₁ ^ 2 by rw [abs_zero]; positivity)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv0_cs, hv1_cs, _⟩ := h0.2.2.2.1
  have hva := (fctThetaD_vAlpha_eqK kind) hK4 hc0 hτ₁ hτD hcτ
  have hv0_cd : ContDiff ℝ (⊤ : ℕ∞) (v0 kind K4 τ₁) :=
    (h0.1.1 : ContDiff ℝ (⊤ : ℕ∞) (v0Base kind τ₁)).add (contDiff_const.mul h0.1.2.1)
  have hv1_cd : ContDiff ℝ (⊤ : ℕ∞) (v1 kind K4 c τ₁) :=
    (h0.1.2.2.2.1 : ContDiff ℝ (⊤ : ℕ∞) (v1Base kind c τ₁)).add (contDiff_const.mul h0.1.2.2.2.2.1)
  have hva_cd : ContDiff ℝ (⊤ : ℕ∞) (vAlpha α τ₁) := by
    have hfn : vAlpha α τ₁ = fun s => α * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul α τ₁)
    rw [hfn]; exact contDiff_const.mul (hva 1 0).2.1
  have hva_cs : HasCompactSupport (vAlpha α τ₁) := by
    have hfn : vAlpha α τ₁ = fun s => α * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul α τ₁)
    exact hfn ▸ (hva 1 0).2.2.comp_left (mul_zero _)
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (vTotal kind K4 c α τ₁) :=
    (hv0_cd.add hv1_cd).add hva_cd
  have hv_cs : HasCompactSupport (vTotal kind K4 c α τ₁) :=
    (hv0_cs.add hv1_cs).add hva_cs
  have hth_cd := contDiff_fctThetaD hv_cd hv_cs
  have hint_hd : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, hankelEdgeM u) (uctM τ) τ := by
    have hint : IntervalIntegrable hankelEdgeM volume 0 τ :=
      (hankelEdgeM_continuousOn.mono fun x hx => by
        rw [Set.uIcc_of_le hτ.le] at hx; exact hx.1).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter hankelEdgeM (𝓝 τ) :=
      (hankelEdgeM_continuousOn.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi τ hτ
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hankelEdgeM_hasDerivAt hτ).continuousAt
  have hph_hd : HasDerivAt (fun t : ℝ => concretePhiPh t L1) (L1 - uctM τ) τ := by
    unfold concretePhiPh
    simpa only [mul_one] using ((hasDerivAt_id' τ).const_mul L1).fun_sub hint_hd
  have hth_hd : HasDerivAt (outerTheta ε) (deriv (outerTheta ε) τ) τ :=
    (((contDiff_outerTheta ε).of_le le_top).differentiable (by norm_num : (⊤ : WithTop ℕ∞) ≠ 0) τ).hasDerivAt
  have hv_hd : HasDerivAt (fctThetaD (vTotal kind K4 c α τ₁))
      (deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ) τ :=
    (hth_cd.differentiable (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) τ).hasDerivAt
  have htot : HasDerivAt (fun t : ℝ => (concretePhiTildeK kind) K4 ε c t (L1, α))
      ((L1 - uctM τ) - c⁻¹ * deriv (outerTheta ε) τ +
        1 * c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ) τ := by
    change HasDerivAt (fun t : ℝ => concretePhiPh t L1 - c⁻¹ * outerTheta ε t +
      1 * c⁻¹ * fctThetaD (vTotal kind K4 c α τ₁) t) _ τ
    exact (hph_hd.fun_sub (hth_hd.const_mul c⁻¹)).fun_add (hv_hd.const_mul (1 * c⁻¹))
  rw [htot.deriv]; ring


lemma mid_concretePhiTilde_deriv_eq {K4 ε c L1 α τ : ℝ} (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (hτ : 0 < τ) :
    deriv (fun t : ℝ => concretePhiTilde K4 ε c t (L1, α)) τ =
      L1 - uctM τ - c⁻¹ * deriv (outerTheta ε) τ +
        c⁻¹ * deriv (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) τ :=
  mid_concretePhiTilde_deriv_eqK StripKernelChoice.star hK4 hc0 hτD hτ

lemma deriv_fctPhTau_eqK (kind : StripKernelChoice) {K4 ε c L α τ : ℝ} (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose)
    (hτ : 0 < τ) :
    deriv (fun t => fctPhTau ((concretePhiTildeK kind) K4 ε c) t (L, α)) τ =
      -(uctMderiv τ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ -
        c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))))) τ) := by
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
    rw [this]; field_simp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  have h0 := hmain hK4 hc0 hτ₁ hτD hcτ (show |(0 : ℝ)| ≤ τ₁ ^ 2 by rw [abs_zero]; positivity)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv0_cs, hv1_cs, _⟩ := h0.2.2.2.1
  have hva := (fctThetaD_vAlpha_eqK kind) hK4 hc0 hτ₁ hτD hcτ
  have hv0_cd : ContDiff ℝ (⊤ : ℕ∞) (v0 kind K4 τ₁) :=
    (h0.1.1 : ContDiff ℝ (⊤ : ℕ∞) (v0Base kind τ₁)).add (contDiff_const.mul h0.1.2.1)
  have hv1_cd : ContDiff ℝ (⊤ : ℕ∞) (v1 kind K4 c τ₁) :=
    (h0.1.2.2.2.1 : ContDiff ℝ (⊤ : ℕ∞) (v1Base kind c τ₁)).add (contDiff_const.mul h0.1.2.2.2.2.1)
  have hva_cd : ContDiff ℝ (⊤ : ℕ∞) (vAlpha α τ₁) := by
    have hfn : vAlpha α τ₁ = fun s => α * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul α τ₁)
    rw [hfn]; exact contDiff_const.mul (hva 1 0).2.1
  have hva_cs : HasCompactSupport (vAlpha α τ₁) := by
    have hfn : vAlpha α τ₁ = fun s => α * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul α τ₁)
    exact hfn ▸ (hva 1 0).2.2.comp_left (mul_zero _)
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (vTotal kind K4 c α τ₁) :=
    (hv0_cd.add hv1_cd).add hva_cd
  have hv_cs : HasCompactSupport (vTotal kind K4 c α τ₁) :=
    (hv0_cs.add hv1_cs).add hva_cs
  have hth_cd : ContDiff ℝ (⊤ : ℕ∞) (fctThetaD (vTotal kind K4 c α τ₁)) :=
    contDiff_fctThetaD hv_cd hv_cs
  have hd_eq : ∀ t : ℝ, 0 < t → fctPhTau ((concretePhiTildeK kind) K4 ε c) t (L, α) =
      deriv (fun u => (concretePhiTildeK kind) K4 ε c u (L, α)) t := fun t ht => by
    unfold fctPhTau fctPh
    have hcd := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hτD).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨ht, mem_univ (L, α)⟩ : (t, (L, α)) ∈ Ioi (0 : ℝ) ×ˢ univ))
    have hd_emb : HasDerivAt (fun u : ℝ => (u, (L, α))) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (L, α))
    exact ((hcd.differentiableAt (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt t hd_emb).deriv.symm
  have hev' : (fun t => fctPhTau ((concretePhiTildeK kind) K4 ε c) t (L, α)) =ᶠ[𝓝 τ]
      fun t => L - uctM t - c⁻¹ * deriv (outerTheta ε) t +
        c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α τ₁)) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with t ht
    rw [hd_eq t ht, (mid_concretePhiTilde_deriv_eqK kind) hK4 hc0 hτD ht]
  rw [hev'.deriv_eq]
  have hd_m : HasDerivAt uctM (uctMderiv τ) τ := hasDerivAt_uctM hτ
  have hd_θ' : HasDerivAt (deriv (outerTheta ε)) (iteratedDeriv 2 (outerTheta ε) τ) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((contDiff_outerTheta ε).differentiable_iteratedDeriv 1 (by simp) τ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by rw [iteratedDeriv_one])).hasDerivAt
  have hd_th' : HasDerivAt (deriv (fctThetaD (vTotal kind K4 c α τ₁)))
      (iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hth_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedDeriv 1
      (by norm_num) τ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by rw [iteratedDeriv_one])).hasDerivAt
  have htot := (((hasDerivAt_const τ L).fun_sub hd_m).fun_sub (hd_θ'.const_mul c⁻¹)).fun_add (hd_th'.const_mul c⁻¹)
  rw [htot.deriv]; ring


lemma deriv_fctPhTau_eq {K4 ε c L α τ : ℝ} (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hτ : 0 < τ) :
    deriv (fun t => fctPhTau (concretePhiTilde K4 ε c) t (L, α)) τ =
      -(uctMderiv τ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ -
        c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) τ) :=
  deriv_fctPhTau_eqK StripKernelChoice.star hK4 hc0 hτD hτ

/-- Exact saddle identities at `u₀ = 2 √v` on the middle band (`fct:warp-mid`). -/
theorem mid_saddle_jac_eqK (kind : StripKernelChoice) {K4 ε c L Sw : ℝ} (hK4 : 1 ≤ K4) (hε : kindEps kind ε)
    (h : (FctWarpSolveStmtK kind) K4) (hg : (MidBandGeomK kind) h ε c L Sw) :
    let α := (fctWarpAlphaK kind) h ε c
    let S := (concreteBoxSK kind) K4 ε c
    let V := (concreteInnerVK kind) K4 ε c L α
    let q := (concreteEll1 ε c L, (1 : ℝ), α)
    let τ₁ := c ^ (-(1 / 4 : ℝ))
    let τ₀ := concreteTau0 ε c S (L, α)
    let v := -(winUhatK kind) K4 ε c α L
    let u₀ := 2 * Real.sqrt v
    let Φ'' := deriv (fun τ => fctPhTau ((concretePhiTildeK kind) K4 ε c) τ (L, α)) τ₀
    u₀ ∈ Ioo 0 (fctUc c) ∧
    u₀ ≤ 2.1 * Real.sqrt v ∧
    fctInnerChi outerChiIn c V u₀ = 1 ∧
    fctInnerY c u₀ = S.A q ∧
    fctInnerT c V u₀ = τ₀ ∧
    0 < L - ctTheta1 ε / c ∧
    0 < -Φ'' ∧
    L - ctTheta1 ε / c = uctM τ₀ + c⁻¹ * (deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
      c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ ∧
    -Φ'' = uctMderiv τ₀ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ₀ -
      c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ ∧
    Jfun S.V fctH (τ₁ ^ 2) (q, fctInnerY c u₀) =
      Real.sqrt ((L - ctTheta1 ε / c) / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')) := by
  intro α S V q τ₁ τ₀ v u₀ Φ''
  have hc0 := hg.hc0
  have hvalid : (concreteBoxValidK kind) K4 ε c := ⟨hK4, hε, hc0, hg.hτD_lim, hg.hK4τ⟩
  obtain ⟨_, _, _, hSΩ, hSℓ, hSr, _, hScV, hPB, hbox⟩ := (concreteBox_specK kind) hvalid
  have hp_dom : (L, α) ∈ concretePhaseDom (pbellMinK kind) ε c := hg.hdom_all L (right_mem_Icc.mpr hg.hL1_le)
  have hqΩ : q ∈ S.Ω := by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le hp_dom
  obtain ⟨hT_mono, hT_img, hT_lo, hT_deriv⟩ :=
    (fctInnerT_deriv_and_imageK kind) hc0 hg.hKV_small hg.hjets_V hqΩ hg.heq_V
  have hsv : 10 ≤ Real.sqrt v := by
    rw [show (10 : ℝ) = Real.sqrt 100 by norm_num]; exact Real.sqrt_le_sqrt hg.hv_lo
  have hu0_pos : 0 < u₀ := by dsimp only [u₀]; linarith only [hsv]
  have hu0_21 : u₀ ≤ 2.1 * Real.sqrt v := by dsimp only [u₀]; linarith only [hsv]
  have hu0_uc : u₀ < fctUc c := by
    have h1 : Real.sqrt v ≤ Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hg.hv_hi
    have hc16 : Real.sqrt (c ^ (1 / 6 : ℝ)) = c ^ ((1 : ℝ) / 12) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc0.le]; norm_num
    have h167 : Real.sqrt 1.67 < 1.3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h12_pos : 0 < c ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hc0 _
    calc u₀ = 2 * Real.sqrt v := rfl
      _ ≤ 2 * Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := by gcongr
      _ = 2 * (Real.sqrt 1.67 * c ^ ((1 : ℝ) / 12)) := by rw [Real.sqrt_mul (by norm_num), hc16]
      _ < 2 * (1.3 * c ^ ((1 : ℝ) / 12)) := by gcongr
      _ < 2.96 * c ^ ((1 : ℝ) / 12) := by linarith only [h12_pos]
      _ = fctUc c := rfl
  have hT_u0_184 : fctInnerT c V u₀ ≤ 1.84 * τ₁ := hg.hT_cut u₀ ⟨hu0_pos.le, hu0_21⟩
  have hTu0_mem_Ioo : fctInnerT c V u₀ ∈ Ioo 0 (fctInnerT c V (fctUc c)) := by
    dsimp only [V]
    rw [← hT_img]
    exact mem_image_of_mem _ ⟨hu0_pos, hu0_uc⟩
  have hT_u0_nn : 0 ≤ fctInnerT c V u₀ := hTu0_mem_Ioo.1.le
  have hchi_u0 : fctInnerChi outerChiIn c V u₀ = 1 := by
    unfold fctInnerChi fctTau1
    exact outerChiIn_cutoff.one _ (by
      rw [abs_div, abs_of_nonneg hT_u0_nn, abs_of_pos (Real.rpow_pos_of_pos hc0 _), div_le_iff₀ (Real.rpow_pos_of_pos hc0 _)]
      exact hT_u0_184.trans (by linarith [Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))]))
  -- 1. `fctInnerY c u₀ = S.A q`
  set ã := fctAtil ((concretePhiTildeK kind) K4 ε c) (concreteTau0 ε c S) (L, α)
  have hã_eq : ã = τ₁ ^ 2 * S.A q := (hbox (L, α) hp_dom).2.2.1
  have hv_def : v = fctKappa c * ã := by dsimp only [v]; unfold winUhatK; ring
  have hv_nn : 0 ≤ v := by linarith only [hg.hv_lo]
  have hYu0 : fctInnerY c u₀ = S.A q := by
    have h2 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * (4 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ (2 : ℝ)),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have hc_pow : c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    have hτ2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
      dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    calc fctInnerY c u₀
        = (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * (4 * v) := by
          unfold fctInnerY; rw [show u₀ ^ 2 = 4 * v by dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt hv_nn]; ring]
      _ = (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * (4 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (τ₁ ^ 2 * S.A q))) := by
          rw [hv_def, hã_eq]; rfl
      _ = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * (4 * (2 : ℝ) ^ (-(2 / 3 : ℝ)))) * (c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * τ₁ ^ 2) * S.A q := by ring
      _ = S.A q := by rw [h2, hτ2, hc_pow, one_mul, one_mul]
  -- 2. Phase pullback `P(u) = Q(u)` on `Ioo 0 (2.1 √v)` (where `T(u) < 2 τ₁`)
  have h21_lt_uc : 2.1 * Real.sqrt v ≤ fctUc c := by
    have h1 : Real.sqrt v ≤ Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hg.hv_hi
    have hc16 : Real.sqrt (c ^ (1 / 6 : ℝ)) = c ^ ((1 : ℝ) / 12) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc0.le]; norm_num
    have h167 : Real.sqrt 1.67 < 1.3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h12_pos : 0 < c ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hc0 _
    calc 2.1 * Real.sqrt v ≤ 2.1 * (Real.sqrt 1.67 * c ^ ((1 : ℝ) / 12)) := by
          rw [← hc16, ← Real.sqrt_mul (by norm_num)]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2.1 * (1.3 * c ^ ((1 : ℝ) / 12)) := by gcongr
      _ ≤ 2.96 * c ^ ((1 : ℝ) / 12) := by linarith only [h12_pos]
      _ = fctUc c := rfl
  let P : ℝ → ℝ := fun u => (concretePhiTildeK kind) K4 ε c (fctInnerT c V u) (L, α)
  let Q : ℝ → ℝ := fun u => c⁻¹ * (v * u - u ^ 3 / 12)
  have hPQ : EqOn P Q (Ioo 0 (2.1 * Real.sqrt v)) := fun u hu => by
    have hT_le2 : fctInnerT c V u ≤ 2 * τ₁ :=
      (hg.hT_cut u ⟨hu.1.le, hu.2.le⟩).trans (by linarith [Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))])
    have hu_Icc : u ∈ Icc 0 (fctUc c) := ⟨hu.1.le, hu.2.le.trans h21_lt_uc⟩
    have hph := (fctInnerT_phase_eqK kind) hvalid hp_dom hg.hKV_small hg.hjets_V hg.heq_V hu_Icc hT_le2
    have hvu : v = -(-fctKappa c * fctAtil ((concretePhiTildeK kind) K4 ε c) (concreteTau0 ε c S) (L, α)) := by
      dsimp only [v]; unfold winUhatK; rfl
    have hcp : c * P u = v * u - u ^ 3 / 12 := by
      calc c * P u = -((-fctKappa c * fctAtil ((concretePhiTildeK kind) K4 ε c) (concreteTau0 ε c S) (L, α)) * u + u ^ 3 / 12) := hph
        _ = v * u - u ^ 3 / 12 := by rw [hvu]; ring
    calc P u = c⁻¹ * (c * P u) := by field_simp [hc0.ne']
      _ = c⁻¹ * (v * u - u ^ 3 / 12) := by rw [hcp]
  -- 3. `fctInnerT c V u₀ = τ₀`
  have hTu0_pos : 0 < fctInnerT c V u₀ := hTu0_mem_Ioo.1
  have hτ0_pos : 0 < τ₀ := hPB.pos (L, α) hp_dom
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hTu0_eq_τ0 : fctInnerT c V u₀ = τ₀ := by
    have hA_mem := (hbox (L, α) hp_dom).2.1
    have hSA_int : S.A q ∈ Yint := ⟨by linarith only [hA_mem.1], by linarith only [hA_mem.2]⟩
    have hVY_eq : V (S.A q) = S.V (q, S.A q) := by
      dsimp only [V]; exact hg.heq_V (S.A q) ⟨hA_mem.1.le, by linarith only [hA_mem.2]⟩
    have hZ_pos : 0 < S.Z (q, S.A q) := by
      have hzd := S.Z_D (y := (q, S.A q)) ⟨hqΩ, hSA_int⟩
      have ha_pos : 0 < S.A q := hA_mem.1
      have hdsq : 0 ≤ S.D (q, S.Z (q, S.A q)) ^ 2 := sq_nonneg _
      nlinarith only [hzd, ha_pos, hdsq]
    have h2 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 * 4 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num)]; norm_num
    have hsq_eq : (fctInnerT c V u₀ / τ₁) ^ 2 = (τ₀ / τ₁) ^ 2 := by
      have hτ0_sq : (τ₀ / τ₁) ^ 2 = S.Z (q, S.A q) := by
        dsimp only [τ₀]; unfold concreteTau0
        rw [mul_div_cancel_left₀ _ hτ₁_pos.ne', Real.sq_sqrt hZ_pos.le]
      have hcτ : (c ^ (-(1 / 3 : ℝ)) / τ₁) ^ 2 = c ^ (-(1 / 6 : ℝ)) := by
        dsimp only [τ₁]
        rw [div_eq_mul_inv, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0,
          ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      have hTu0_val : fctInnerT c V u₀ / τ₁ =
          (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ)) / τ₁) * u₀ * S.V (q, S.A q) := by
        unfold fctInnerT
        have hY_eq : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u₀ ^ 2 = S.A q := hYu0
        rw [hY_eq, hVY_eq]; ring
      rw [hτ0_sq, hTu0_val, ← S.V_eq (y := (q, S.A q)) ⟨hqΩ, hSA_int⟩]
      calc ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ)) / τ₁) * (2 * Real.sqrt v) * S.V (q, S.A q)) ^ 2
          = ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 * 4 * (c ^ (-(1 / 3 : ℝ)) / τ₁) ^ 2 * (Real.sqrt v) ^ 2 *
              S.V (q, S.A q) ^ 2 := by ring
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(1 / 6 : ℝ)) * v * S.V (q, S.A q) ^ 2 := by
            rw [h2, hcτ, Real.sq_sqrt hv_nn]
        _ = S.A q * S.V (q, S.A q) ^ 2 := by
            rw [hv_def, hã_eq]
            have hpow2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
              rw [← Real.rpow_add (by norm_num)]; norm_num
            have hpowc : c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * τ₁ ^ 2 = 1 := by
              dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le,
                ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
            calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (τ₁ ^ 2 * S.A q)) *
                  S.V (q, S.A q) ^ 2
                = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) *
                    (c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * τ₁ ^ 2) * (S.A q * S.V (q, S.A q) ^ 2) := by ring
              _ = S.A q * S.V (q, S.A q) ^ 2 := by rw [hpow2, hpowc, one_mul, one_mul]
    have hdiv_eq : fctInnerT c V u₀ / τ₁ = τ₀ / τ₁ := by
      have h1 : 0 ≤ fctInnerT c V u₀ / τ₁ := (div_pos hTu0_pos hτ₁_pos).le
      have h2' : 0 ≤ τ₀ / τ₁ := (div_pos hτ0_pos hτ₁_pos).le
      nlinarith only [hsq_eq, h1, h2']
    exact (div_left_inj₀ hτ₁_pos.ne').mp hdiv_eq
  -- 4. Positivity of `L - ctTheta1 ε / c` and saddle identities for `L - ctTheta1 ε / c` and `-Φ''`
  have hLth_pos : 0 < L - ctTheta1 ε / c := by
    have h1 : 0 < concreteEll1 ε c L := lt_trans (mul_pos (pbellMin_posK kind) (Real.rpow_pos_of_pos hc0 _)) hg.hell_L.1
    unfold concreteEll1 at h1
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos (Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))))).mp h1
  have hcrit : L - ctTheta1 ε / c = uctM τ₀ + c⁻¹ * (deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
      c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ := by
    have hc0_crit : fctPhTau ((concretePhiTildeK kind) K4 ε c) τ₀ (L, α) = 0 := hPB.crit (L, α) hp_dom
    have hd_eq : fctPhTau ((concretePhiTildeK kind) K4 ε c) τ₀ (L, α) =
        deriv (fun u => (concretePhiTildeK kind) K4 ε c u (L, α)) τ₀ := by
      unfold fctPhTau fctPh
      have hcd := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hτ0_pos, mem_univ (L, α)⟩ : (τ₀, (L, α)) ∈ Ioi (0 : ℝ) ×ˢ univ))
      have hd_emb : HasDerivAt (fun u : ℝ => (u, (L, α))) ((1 : ℝ), (0 : ℝ × ℝ)) τ₀ :=
        (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ (L, α))
      exact ((hcd.differentiableAt (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt τ₀ hd_emb).deriv.symm
    rw [hd_eq, (mid_concretePhiTilde_deriv_eqK kind) hK4 hc0 hg.hτD hτ0_pos] at hc0_crit
    dsimp only [τ₁] at *
    linear_combination hc0_crit
  have hΦ2_eq : -Φ'' = uctMderiv τ₀ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ₀ -
      c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ := by
    dsimp only [Φ'']; rw [(deriv_fctPhTau_eqK kind) hK4 hc0 hg.hτD hτ0_pos]; ring
  -- 5. Compute `Φ'' * (T'(u₀))^2 = Q''(u₀) = -c⁻¹ √v`, hence `0 < -Φ''` and `T'(u₀) = √(c⁻¹ √v / (-Φ''))`
  let f : ℝ → ℝ := fun τ => (concretePhiTildeK kind) K4 ε c τ (L, α)
  let T : ℝ → ℝ := fctInnerT c V
  have hu0_mem_Ioo : u₀ ∈ Ioo 0 (2.1 * Real.sqrt v) := ⟨hu0_pos, by dsimp only [u₀]; linarith only [hsv]⟩
  have hPQ_nhd : P =ᶠ[𝓝 u₀] Q := by
    filter_upwards [isOpen_Ioo.mem_nhds hu0_mem_Ioo] with u hu
    exact hPQ hu
  have hQ_d1 : HasDerivAt Q (c⁻¹ * (v - u₀ ^ 2 / 4)) u₀ := by
    dsimp only [Q]
    have hd := ((hasDerivAt_id u₀).const_mul v).sub (((hasDerivAt_pow 3 u₀).div_const 12))
    exact (hd.const_mul c⁻¹).congr_deriv (by ring)
  have hQ_d2 : HasDerivAt (fun u => c⁻¹ * (v - u ^ 2 / 4)) (-(c⁻¹ * Real.sqrt v)) u₀ := by
    have hd : HasDerivAt (fun u : ℝ => c⁻¹ * (v - u ^ 2 / 4)) (c⁻¹ * (-(2 * u₀ / 4))) u₀ := by
      have h1 : HasDerivAt (fun u : ℝ => v - u ^ 2 / 4) (-(2 * u₀ / 4)) u₀ :=
        ((hasDerivAt_const u₀ v).sub ((hasDerivAt_pow 2 u₀).div_const 4)).congr_deriv (by ring)
      exact h1.const_mul c⁻¹
    refine hd.congr_deriv ?_
    dsimp only [u₀]; ring
  have hT_cdOn : ContDiffOn ℝ 3 T (Ioo 0 (fctUc c)) := by
    have hY_maps : MapsTo (fctInnerY c) (Ioo 0 (fctUc c)) Yint := fun u hu => by
      have hY_nn : 0 ≤ fctInnerY c u := by unfold fctInnerY; have := hu.1; positivity
      have h43 := fctB2_two_rpow_neg43_le
      have hc_pow : c ^ (-(1 / 6 : ℝ)) * (c ^ ((1 : ℝ) / 12)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
      have hu2 : u ^ 2 ≤ (2.96 * c ^ ((1 : ℝ) / 12)) ^ 2 := pow_le_pow_left₀ hu.1.le hu.2.le 2
      have hY35 : fctInnerY c u ≤ 3.5 := by
        unfold fctInnerY
        calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u ^ 2
            ≤ 0.3969 * c ^ (-(1 / 6 : ℝ)) * (2.96 * c ^ ((1 : ℝ) / 12)) ^ 2 := by gcongr
          _ = (0.3969 * 2.96 ^ 2) * (c ^ (-(1 / 6 : ℝ)) * (c ^ ((1 : ℝ) / 12)) ^ 2) := by ring
          _ = 0.3969 * 2.96 ^ 2 := by rw [hc_pow, mul_one]
          _ ≤ 3.5 := by norm_num
      exact ⟨by linarith only [hY_nn], by linarith only [hY35]⟩
    have hY_cd : ContDiff ℝ 3 (fctInnerY c) := by
      unfold fctInnerY; exact contDiff_const.mul (contDiff_id.pow 2)
    have hV_cd : ContDiffOn ℝ 3 V Yint := by dsimp only [V]; exact hg.hcd_V.of_le (by norm_num)
    have hlin_cd : ContDiffOn ℝ 3 (fun u : ℝ => (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * u) (Ioo 0 (fctUc c)) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    exact hlin_cd.mul (hV_cd.comp hY_cd.contDiffOn hY_maps)
  have hf_cdOn : ContDiffOn ℝ 3 f (Ioi 0) := by
    have h1 := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).of_le
      (by norm_num : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have hemb : ContDiffOn ℝ 3 (fun τ : ℝ => (τ, (L, α))) (Ioi 0) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact h1.comp hemb (fun τ hτ => ⟨hτ, mem_univ _⟩)
  set T'0 : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
    (V (fctInnerY c u₀) + 2 * fctInnerY c u₀ * fderiv ℝ S.V (q, fctInnerY c u₀) (0, 1))
  have hT_d1 : HasDerivAt T T'0 u₀ := by
    dsimp only [T, T'0, V, S, q]; exact (hT_deriv u₀ ⟨hu0_pos, hu0_uc⟩).1
  have hT_pos' : 0 < T'0 := (hT_deriv u₀ ⟨hu0_pos, hu0_uc⟩).2
  have hT_cont : ContinuousAt T u₀ := (hT_cdOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_uc⟩))
  have hP_d1_nhd : ∀ᶠ u in 𝓝 u₀, HasDerivAt P (deriv f (T u) * deriv T u) u := by
    have hu_pos_nhd : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo 0 (fctUc c) := isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_uc⟩
    have hT_pos_nhd : ∀ᶠ u in 𝓝 u₀, T u ∈ Ioi 0 :=
      hT_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
        have heq : T u₀ = τ₀ := hTu0_eq_τ0
        rw [heq]; exact hτ0_pos))
    filter_upwards [hu_pos_nhd, hT_pos_nhd] with u hu hTu
    have hTu_d : HasDerivAt T (deriv T u) u := by
      have h1 : HasDerivAt (fctInnerT c ((concreteInnerVK kind) K4 ε c L ((fctWarpAlphaK kind) h ε c))) _ u := (hT_deriv u hu).1
      change HasDerivAt T _ u at h1
      exact h1.congr_deriv h1.deriv.symm
    have hcd := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hTu, mem_univ (L, α)⟩ : (T u, (L, α)) ∈ Ioi (0 : ℝ) ×ˢ univ))
    have hemb : HasDerivAt (fun τ : ℝ => (τ, (L, α))) ((1 : ℝ), (0 : ℝ × ℝ)) (T u) :=
      (hasDerivAt_id (T u)).prodMk (hasDerivAt_const (T u) (L, α))
    have hf_u : HasDerivAt f (deriv f (T u)) (T u) := by
      have h1 := ((hcd.differentiableAt (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt (T u) hemb)
      exact h1.congr_deriv h1.deriv.symm
    exact (hf_u.comp u hTu_d).congr_deriv rfl
  have hf'_τ0 : deriv f τ₀ = 0 := by
    have hPd := (hP_d1_nhd.self_of_nhds).congr_of_eventuallyEq hPQ_nhd.symm
    have hval := hPd.unique hQ_d1
    have hQ0 : c⁻¹ * (v - u₀ ^ 2 / 4) = 0 := by
      dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt hv_nn]; ring
    change deriv f (T u₀) * deriv T u₀ = c⁻¹ * (v - u₀ ^ 2 / 4) at hval
    rw [show T u₀ = τ₀ from hTu0_eq_τ0, hT_d1.deriv, hQ0] at hval
    exact (mul_eq_zero.mp hval).resolve_right hT_pos'.ne'
  have hf'_d : HasDerivAt (deriv f) Φ'' τ₀ := by
    have hcd2 : ContDiffOn ℝ 2 (deriv f) (Ioi 0) := hf_cdOn.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hev_ph : (fun τ => fctPhTau ((concretePhiTildeK kind) K4 ε c) τ (L, α)) =ᶠ[𝓝 τ₀] deriv f := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ0_pos] with τ hτ
      unfold fctPhTau fctPh
      have hcd := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hτ, mem_univ (L, α)⟩ : (τ, (L, α)) ∈ Ioi (0 : ℝ) ×ˢ univ))
      have hemb : HasDerivAt (fun u : ℝ => (u, (L, α))) ((1 : ℝ), (0 : ℝ × ℝ)) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (L, α))
      exact ((hcd.differentiableAt (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt τ hemb).deriv.symm
    have hd := ((hcd2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hτ0_pos)).hasDerivAt
    dsimp only [Φ'']
    rw [hev_ph.deriv_eq]
    exact hd
  have hT'_d : HasDerivAt (deriv T) (deriv (deriv T) u₀) u₀ := by
    have hcd2 : ContDiffOn ℝ 2 (deriv T) (Ioo 0 (fctUc c)) := hT_cdOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact ((hcd2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_uc⟩)).hasDerivAt
  have hPd2 : HasDerivAt (deriv P) (Φ'' * T'0 ^ 2) u₀ := by
    have hP'_eq : deriv P =ᶠ[𝓝 u₀] fun u => deriv f (T u) * deriv T u := by
      filter_upwards [hP_d1_nhd] with u hu; exact hu.deriv
    have hhf : HasDerivAt (fun u => deriv f (T u)) (Φ'' * T'0) u₀ := by
      have h1 : HasDerivAt (deriv f) Φ'' (T u₀) := by rw [show T u₀ = τ₀ from hTu0_eq_τ0]; exact hf'_d
      exact h1.comp u₀ hT_d1
    have hmul := hhf.fun_mul hT'_d
    refine (hmul.congr_of_eventuallyEq hP'_eq).congr_deriv ?_
    rw [hT_d1.deriv, show T u₀ = τ₀ from hTu0_eq_τ0, hf'_τ0]; ring
  have hQd2_eq : deriv P =ᶠ[𝓝 u₀] fun u => c⁻¹ * (v - u ^ 2 / 4) := by
    have hQ'_nhd : deriv Q =ᶠ[𝓝 u₀] fun u => c⁻¹ * (v - u ^ 2 / 4) := by
      filter_upwards with u
      exact (((hasDerivAt_id u).const_mul v).sub ((hasDerivAt_pow 3 u).div_const 12)).const_mul c⁻¹ |>.congr_deriv (by ring) |>.deriv
    exact hPQ_nhd.deriv.trans hQ'_nhd
  have hΦ2_T2 : -Φ'' * T'0 ^ 2 = c⁻¹ * Real.sqrt v := by
    have heq := (hPd2.congr_of_eventuallyEq hQd2_eq.symm).unique hQ_d2
    linarith only [heq]
  have hΦ2_pos : 0 < -Φ'' := by
    have hR : 0 < c⁻¹ * Real.sqrt v := mul_pos (inv_pos.mpr hc0) (Real.sqrt_pos.mpr (by linarith only [hg.hv_lo]))
    have hT2_pos : 0 < T'0 ^ 2 := sq_pos_of_pos hT_pos'
    nlinarith only [hΦ2_T2, hR, hT2_pos]
  have hT'0_eq : T'0 = Real.sqrt (c⁻¹ * Real.sqrt v / (-Φ'')) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) hT_pos'.le]
    have hsq : T'0 * T'0 = T'0 ^ 2 := by ring
    have hΦ_ne : Φ'' ≠ 0 := fun h => by linarith
    rw [hsq, ← hΦ2_T2]
    field_simp [hΦ2_pos.ne', hΦ_ne]
  -- 6. Compute `ã / S.V (q, 0) = L - ctTheta1 ε / c` by `x → 0⁺`
  have hã_V0 : ã / S.V (q, 0) = L - ctTheta1 ε / c := by
    have hrr := rr_pos
    have hSV0_pos : 0 < S.V (q, 0) := by
      have := (S.V_bounds (⟨hqΩ, ⟨by norm_num, by norm_num⟩⟩ : (q, (0 : ℝ)) ∈ S.Ω ×ˢ Yint)).1
      linarith only [this]
    let d0 : ℝ := min 2 (Real.sqrt rr / (2 * τ₁))
    have hd0_pos : 0 < d0 := lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hrr) (by positivity))
    have heq_on : ∀ x ∈ Ioo (0 : ℝ) d0,
        (concretePhiTildeK kind) K4 ε c (τ₁ * x) (L, α) / (τ₁ * x) =
          τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3) := fun x hx => by
      have hx24 : x ≤ 2.4 := hx.2.le.trans ((min_le_left _ _).trans (by norm_num))
      have hbox_phi := (concreteBox_phi_idK kind) hvalid (lam := 1) (L1 := L) (α := α) hx.1.le hx24
      change τ₁ ^ 3 * _ = (concretePhiTildeK kind) K4 ε c (τ₁ * x) (L, α) at hbox_phi
      have hS_id := S.hid (q := (q, x ^ 2)) ⟨hqΩ, ⟨by linarith only [sq_nonneg x], by
        have hx2 : x < 2 := hx.2.trans_le (min_le_left _ _)
        nlinarith only [hx.1, hx2]⟩⟩
      rw [hSℓ] at hS_id
      dsimp only at hS_id
      rw [← hbox_phi, ← hSr]
      have hell : (L - ctTheta1 ε / c) / τ₁ ^ 2 = q.1 := rfl
      rw [hell]
      have hlin : τ₁ ^ 3 * (x * (q.1 - π ^ 2 / 36 * x ^ 2 + S.r (q, x ^ 2))) / (τ₁ * x) =
          τ₁ ^ 2 * (q.1 - π ^ 2 / 36 * x ^ 2 + S.r (q, x ^ 2)) := by
        field_simp [hτ₁_pos.ne', hx.1.ne']
      rw [hlin, hS_id]
    have heq_phi : ∀ x ∈ Ioo (0 : ℝ) d0,
        (concretePhiTildeK kind) K4 ε c (τ₁ * x) (L, α) / (τ₁ * x) =
          L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
            c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x)) := fun x hx => by
      have hτx_pos : 0 < τ₁ * x := mul_pos hτ₁_pos hx.1
      have hτx_lt : (τ₁ * x) ^ 2 < rr := by
        have hx_lt : x < Real.sqrt rr / (2 * τ₁) := hx.2.trans_le (min_le_right _ _)
        have h1 : τ₁ * x < Real.sqrt rr / 2 := by
          calc τ₁ * x < τ₁ * (Real.sqrt rr / (2 * τ₁)) := mul_lt_mul_of_pos_left hx_lt hτ₁_pos
            _ = Real.sqrt rr / 2 := by field_simp [hτ₁_pos.ne']
        have hsq : (τ₁ * x) ^ 2 < (Real.sqrt rr / 2) ^ 2 := pow_lt_pow_left₀ h1 hτx_pos.le (by norm_num)
        rw [div_pow, Real.sq_sqrt hrr.le] at hsq
        linarith only [hsq, hrr]
      unfold concretePhiTildeK concretePhiLambdaK
      rw [concretePhiPh_eq_ntil hτx_pos.le hτx_lt, one_mul]
      dsimp only [τ₁]
      change (L * (c ^ (-(1 / 4 : ℝ)) * x) - (c ^ (-(1 / 4 : ℝ)) * x) ^ 3 * ntil ((c ^ (-(1 / 4 : ℝ)) * x) ^ 2) -
        c⁻¹ * outerTheta ε (c ^ (-(1 / 4 : ℝ)) * x) +
        c⁻¹ * fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) (c ^ (-(1 / 4 : ℝ)) * x)) /
          (c ^ (-(1 / 4 : ℝ)) * x) = _
      have hτx_pos' : 0 < c ^ (-(1 / 4 : ℝ)) * x := hτx_pos
      field_simp [hc0.ne', hx.1.ne', hτx_pos'.ne']
    have ht_zero : Tendsto (fun x : ℝ => τ₁ * x) (𝓝[>] 0) (𝓝[≠] 0) := by
      have hcont0 : Tendsto (fun x : ℝ => τ₁ * x) (𝓝[>] 0) (𝓝 0) := by
        have h1 : ContinuousAt (fun x : ℝ => τ₁ * x) 0 := (continuous_const.mul continuous_id).continuousAt
        have h1' : Tendsto (fun x : ℝ => τ₁ * x) (𝓝 0) (𝓝 (τ₁ * 0)) := h1.tendsto
        rw [mul_zero] at h1'
        exact h1'.mono_left nhdsWithin_le_nhds
      exact tendsto_nhdsWithin_iff.mpr ⟨hcont0, eventually_nhdsWithin_of_forall fun x hx => (mul_pos hτ₁_pos hx).ne'⟩
    have hlim1 : Tendsto (fun x : ℝ => τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3))
        (𝓝[>] 0) (𝓝 (ã / S.V (q, 0))) := by
      have hO : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
      have hD_cont : ContinuousAt (fun x : ℝ => S.D (q, x ^ 2)) 0 := by
        have hD0 : ContinuousAt S.D (q, (0 : ℝ)) :=
          S.D_diff.continuousOn.continuousAt (hO.mem_nhds (⟨hqΩ, by norm_num⟩ : (q, (0 : ℝ)) ∈ S.Ω ×ˢ Ioo (-1 : ℝ) 6))
        exact hD0.comp_of_eq (continuousAt_const.prodMk ((continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).pow 2))
          (by simp)
      have hlim : ContinuousAt (fun x : ℝ => τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3)) 0 :=
        continuousAt_const.mul ((continuousAt_const.mul hD_cont).sub
          (((continuous_id.pow 2).continuousAt.mul (hD_cont.pow 3)).div_const 3))
      have hval : τ₁ ^ 2 * (S.A q * S.D (q, (0 : ℝ) ^ 2) - (0 : ℝ) ^ 2 * S.D (q, (0 : ℝ) ^ 2) ^ 3 / 3) =
          ã / S.V (q, 0) := by
        have hZ0 : S.Z (q, 0) = 0 := by
          have hveq := S.V_eq (y := (q, (0 : ℝ))) ⟨hqΩ, ⟨by norm_num, by norm_num⟩⟩
          change (0 : ℝ) * S.V (q, 0) ^ 2 = S.Z (q, 0) at hveq
          rw [zero_mul] at hveq; exact hveq.symm
        have hSV0_inv : S.D (q, 0) = (S.V (q, 0))⁻¹ := by
          change S.D (q, 0) = ((S.D (q, S.Z (q, 0)))⁻¹)⁻¹
          rw [hZ0, inv_inv]
        rw [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, sub_zero, hã_eq, hSV0_inv, div_eq_mul_inv]
        ring
      exact hval ▸ hlim.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun x : ℝ =>
          L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
            c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x)))
        (𝓝[>] 0) (𝓝 (L - ctTheta1 ε / c)) := by
      have hsq_zero : Tendsto (fun x : ℝ => (τ₁ * x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h0 : ContinuousAt (fun x : ℝ => (τ₁ * x) ^ 2) 0 := ((continuous_const.mul continuous_id).pow 2).continuousAt
        have hev0 : (τ₁ * (0 : ℝ)) ^ 2 = 0 := by ring
        have h1 : Tendsto (fun x : ℝ => (τ₁ * x) ^ 2) (𝓝 0) (𝓝 ((τ₁ * (0 : ℝ)) ^ 2)) := h0.tendsto
        rw [hev0] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hnt_zero : Tendsto (fun x : ℝ => (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hnt_at : ContinuousAt ntil 0 :=
          (contDiffOn_ntil.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (by rwa [mem_Ioo, neg_lt_zero, and_self])))
        have hcomp : Tendsto (fun x : ℝ => ntil ((τ₁ * x) ^ 2)) (𝓝[>] 0) (𝓝 (ntil 0)) :=
          hnt_at.tendsto.comp hsq_zero
        simpa only [zero_mul] using hsq_zero.mul hcomp
      have hθ_at : HasDerivAt (outerTheta ε) (ctTheta1 ε) 0 := mid_deriv_outerTheta_zero (kindEps_disj kind hε)
      have hθ_lim : Tendsto (fun x : ℝ => outerTheta ε (τ₁ * x) / (τ₁ * x)) (𝓝[>] 0) (𝓝 (ctTheta1 ε)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hθ_at).comp ht_zero
        refine hs.congr fun x => ?_
        dsimp only [Function.comp_def]
        rw [slope_def_field, sub_zero, outerTheta_zero, sub_zero]
      have hcτ : τ₁ ^ 4 * c = 1 := by
        dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
        exact inv_mul_cancel₀ hc0.ne'
      have hα_bd : |α| ≤ τ₁ ^ 2 := by
        have : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
          dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
        rw [this]; exact hg.hα
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
        (fct_comp_D_part1 kind).choose_spec
      have h0 := hmain hK4 hc0 hτ₁_pos hg.hτD hcτ hα_bd
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv_cs⟩ := h0.2.2.2.1
      have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (vTotal kind K4 c α τ₁) := h0.1.2.2.2.2.2
      have hv_even : ∀ t, vTotal kind K4 c α τ₁ (-t) =
          vTotal kind K4 c α τ₁ t := h0.2.1.2.2.2.2.2
      have hth_0 : fctThetaD (vTotal kind K4 c α τ₁) 0 = 0 := by
        have h := fctThetaD_odd hv_even 0; simp only [neg_zero] at h; linarith only [h]
      have hth_d0 : deriv (fctThetaD (vTotal kind K4 c α τ₁)) 0 = 0 := by
        rw [← iteratedDeriv_one]
        exact (h0.2.2.2.2.1 0 (by norm_num)).2.2.2.2.2.2.2
      have hth_at : HasDerivAt (fctThetaD (vTotal kind K4 c α τ₁)) 0 0 :=
        ((contDiff_fctThetaD hv_cd hv_cs).differentiable (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) 0).hasDerivAt.congr_deriv hth_d0
      have hth_lim : Tendsto (fun x : ℝ => fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x))
          (𝓝[>] 0) (𝓝 0) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hth_at).comp ht_zero
        refine hs.congr fun x => ?_
        dsimp only [Function.comp_def]
        rw [slope_def_field, sub_zero, hth_0, sub_zero]
      have htot : Tendsto (fun x : ℝ =>
          L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
            c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x)))
          (𝓝[>] 0) (𝓝 (L - 0 - c⁻¹ * ctTheta1 ε + c⁻¹ * 0)) :=
        ((tendsto_const_nhds.sub hnt_zero).sub (hθ_lim.const_mul c⁻¹)).add (hth_lim.const_mul c⁻¹)
      simpa [div_eq_mul_inv, mul_comm] using htot
    have hev_eq : (fun x : ℝ => τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3)) =ᶠ[𝓝[>] 0]
        (fun x : ℝ => L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
          c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x))) := by
      filter_upwards [Ioo_mem_nhdsGT hd0_pos] with x hx
      rw [← heq_on x hx, heq_phi x hx]
    exact tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2
  refine ⟨⟨hu0_pos, hu0_uc⟩, hu0_21, hchi_u0, hYu0, hTu0_eq_τ0, hLth_pos, hΦ2_pos, hcrit, hΦ2_eq, ?_⟩
  -- 7. Assemble `Jfun` using `(fctInner_edge_jac_eqK kind)`
  have hT_lt2 : fctInnerT c V u₀ < 2 * τ₁ :=
    (hg.hT_cut u₀ ⟨hu0_pos.le, hu0_21⟩).trans_lt (by linarith [hτ₁_pos])
  have hjac := (fctInner_edge_jac_eqK kind) hc0 hg.hτ1_14 hg.hKV_small hg.hjets_V hg.heq_V ⟨hu0_pos, hu0_uc⟩ hT_lt2
  dsimp only at hjac
  rw [hTu0_eq_τ0] at hjac
  have hSV0_pos : 0 < S.V (q, 0) := by
    have := (S.V_bounds (⟨hqΩ, ⟨by norm_num, by norm_num⟩⟩ : (q, (0 : ℝ)) ∈ S.Ω ×ˢ Yint)).1
    linarith only [this]
  have hV0_eq : V 0 = S.V (q, 0) := hg.heq_V 0 ⟨le_rfl, by norm_num⟩
  have hτs_pos : 0 < warpTauStar := by have := warpTauStar_ge; linarith
  have hnu_pos : 0 < (warpNuK kind) K4 ε c L α := by
    rw [(warpNuK_eq_sqrt kind)]; dsimp only [V] at *; rw [hV0_eq]; exact Real.sqrt_pos.mpr (div_pos hSV0_pos hτs_pos)
  have hu0_rpow_pos : 0 < u₀ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hu0_pos _
  have hJ_eq : Jfun S.V fctH (τ₁ ^ 2) (q, fctInnerY c u₀) =
      (warpN0 c * (π ^ 2 / 12) / (warpNuK kind) K4 ε c L α) * u₀ ^ (1 / 2 : ℝ) *
        Real.sqrt (uctMderiv τ₀ / (2 * uctM τ₀)) * T'0 := by
    have hinv : (u₀ ^ (-(1 / 2 : ℝ)))⁻¹ = u₀ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_neg hu0_pos.le]; norm_num
    have hmul := congrArg (fun x : ℝ => ((warpNuK kind) K4 ε c L α * u₀ ^ (-(1 / 2 : ℝ)))⁻¹ * x) hjac
    have h1 : ((warpNuK kind) K4 ε c L α * u₀ ^ (-(1 / 2 : ℝ)))⁻¹ *
        ((warpNuK kind) K4 ε c L α * u₀ ^ (-(1 / 2 : ℝ)) * Jfun S.V fctH (τ₁ ^ 2) (q, fctInnerY c u₀)) =
        Jfun S.V fctH (τ₁ ^ 2) (q, fctInnerY c u₀) := by
      rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hnu_pos hu0_rpow_pos).ne', one_mul]
    rw [← h1, ← hmul, mul_inv, hinv]
    dsimp only [T'0, V, S, q]
    ring
  rw [hJ_eq, hT'0_eq]
  have hm0_pos : 0 < uctM τ₀ := uctM_pos hτ0_pos
  have hmp0_pos : 0 < uctMderiv τ₀ := uctMderiv_pos hτ0_pos
  have hN0_pos : 0 < warpN0 c := by unfold warpN0; have := warpTauStar_ge; positivity
  have hlhs_nn : 0 ≤ (warpN0 c * (π ^ 2 / 12) / (warpNuK kind) K4 ε c L α) * u₀ ^ (1 / 2 : ℝ) *
      Real.sqrt (uctMderiv τ₀ / (2 * uctM τ₀)) * Real.sqrt (c⁻¹ * Real.sqrt v / (-Φ'')) := by
    have := Real.pi_pos; positivity
  have hrhs_nn : 0 ≤ Real.sqrt ((L - ctTheta1 ε / c) / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')) := by
    positivity
  refine (sq_eq_sq₀ hlhs_nn hrhs_nn).mp ?_
  have hu0_sqrt_sq : (u₀ ^ (1 / 2 : ℝ)) ^ 2 = u₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0_pos.le]; norm_num
  have hnu_sq : ((warpNuK kind) K4 ε c L α) ^ 2 = S.V (q, 0) / warpTauStar := by
    rw [(warpNuK_eq_sqrt kind)]
    have hV0_eq' : (concreteInnerVK kind) K4 ε c L α 0 = S.V (q, 0) := hV0_eq
    rw [hV0_eq', Real.sq_sqrt (div_nonneg hSV0_pos.le hτs_pos.le)]
  have hN0_sq : (warpN0 c * (π ^ 2 / 12)) ^ 2 * warpTauStar = c ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : warpN0 c * (π ^ 2 / 12) = (2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) / Real.sqrt warpTauStar := by
      unfold warpN0; field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hτs_pos).ne']
    rw [h1, div_pow, mul_pow, Real.sq_sqrt hτs_pos.le, div_mul_cancel₀ _ hτs_pos.ne',
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]
    norm_num; ring
  have hv_pos : 0 < v := by linarith only [hg.hv_lo]
  have hPhi_ne : -Φ'' ≠ 0 := hΦ2_pos.ne'
  have hm_ne : uctM τ₀ ≠ 0 := hm0_pos.ne'
  have hSV0_ne : S.V (q, 0) ≠ 0 := hSV0_pos.ne'
  have hc_pow : c ^ (1 / 3 : ℝ) * c⁻¹ * c ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
  have h2_pow : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hv_sq : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv_pos.le
  calc ((warpN0 c * (π ^ 2 / 12) / (warpNuK kind) K4 ε c L α) * u₀ ^ (1 / 2 : ℝ) *
          Real.sqrt (uctMderiv τ₀ / (2 * uctM τ₀)) * Real.sqrt (c⁻¹ * Real.sqrt v / (-Φ''))) ^ 2
      = ((warpN0 c * (π ^ 2 / 12)) ^ 2 / ((warpNuK kind) K4 ε c L α) ^ 2) * (u₀ ^ (1 / 2 : ℝ)) ^ 2 *
          (uctMderiv τ₀ / (2 * uctM τ₀)) * (c⁻¹ * Real.sqrt v / (-Φ'')) := by
          rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (div_nonneg hmp0_pos.le (by positivity)),
            Real.sq_sqrt (div_nonneg (mul_nonneg (inv_nonneg.mpr hc0.le) (Real.sqrt_nonneg _)) hΦ2_pos.le)]
    _ = (((warpN0 c * (π ^ 2 / 12)) ^ 2 * warpTauStar) / S.V (q, 0)) * (2 * Real.sqrt v) *
          (uctMderiv τ₀ / (2 * uctM τ₀)) * (c⁻¹ * Real.sqrt v / (-Φ'')) := by
          rw [hnu_sq, hu0_sqrt_sq]; dsimp only [u₀]; field_simp [hSV0_ne, hτs_pos.ne']
    _ = ((c ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) / S.V (q, 0)) *
          (c⁻¹ * v) * ((uctMderiv τ₀ / uctM τ₀) / (-Φ'')) := by
          rw [hN0_sq]
          have hsub : ((c ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) / S.V (q, 0)) * (2 * Real.sqrt v) *
                (uctMderiv τ₀ / (2 * uctM τ₀)) * (c⁻¹ * Real.sqrt v / (-Φ'')) =
              ((c ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) / S.V (q, 0)) *
                (c⁻¹ * (Real.sqrt v) ^ 2) * ((uctMderiv τ₀ / uctM τ₀) / (-Φ'')) := by
            field_simp [hSV0_ne, hm_ne, hPhi_ne]
          rw [hsub, hv_sq]
    _ = ((c ^ (1 / 3 : ℝ) * c⁻¹ * c ^ (2 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) *
          (ã / S.V (q, 0))) * ((uctMderiv τ₀ / uctM τ₀) / (-Φ'')) := by
          rw [hv_def]; unfold fctKappa; ring
    _ = ((L - ctTheta1 ε / c) / uctM τ₀) * (uctMderiv τ₀ / (-Φ'')) := by
          rw [hc_pow, h2_pow, one_mul, one_mul, hã_V0]; ring
    _ = (Real.sqrt ((L - ctTheta1 ε / c) / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ''))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hLth_pos.le hm0_pos.le),
            Real.sq_sqrt (div_nonneg hmp0_pos.le hΦ2_pos.le)]




/-- Exact saddle identities at `u₀ = 2 √v` on the middle band (`fct:warp-mid`). -/
theorem mid_saddle_jac_eq {K4 ε c L Sw : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1)
    (h : FctWarpSolveStmt K4) (hg : MidBandGeom h ε c L Sw) :
    let α := fctWarpAlpha h ε c
    let S := concreteBoxS K4 ε c
    let V := concreteInnerV K4 ε c L α
    let q := (concreteEll1 ε c L, (1 : ℝ), α)
    let τ₁ := c ^ (-(1 / 4 : ℝ))
    let τ₀ := concreteTau0 ε c S (L, α)
    let v := -winUhat K4 ε c α L
    let u₀ := 2 * Real.sqrt v
    let Φ'' := deriv (fun τ => fctPhTau (concretePhiTilde K4 ε c) τ (L, α)) τ₀
    u₀ ∈ Ioo 0 (fctUc c) ∧
    u₀ ≤ 2.1 * Real.sqrt v ∧
    fctInnerChi outerChiIn c V u₀ = 1 ∧
    fctInnerY c u₀ = S.A q ∧
    fctInnerT c V u₀ = τ₀ ∧
    0 < L - ctTheta1 ε / c ∧
    0 < -Φ'' ∧
    L - ctTheta1 ε / c = uctM τ₀ + c⁻¹ * (deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
      c⁻¹ * deriv (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ₀ ∧
    -Φ'' = uctMderiv τ₀ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ₀ -
      c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ₀ ∧
    Jfun S.V fctH (τ₁ ^ 2) (q, fctInnerY c u₀) =
      Real.sqrt ((L - ctTheta1 ε / c) / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')) :=
  mid_saddle_jac_eqK StripKernelChoice.star hK4 hε h hg


/-- info: 'FormalResearch.SignUncertainty.mid_outerTheta_curv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_outerTheta_curv_le
/-- info: 'FormalResearch.SignUncertainty.mid_saddle_jac_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_saddle_jac_eq
end FormalResearch.SignUncertainty
