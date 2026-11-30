/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctConcreteCfu
public import FormalResearch.SignUncertainty.FctInnerCoord
public import FormalResearch.SignUncertainty.FctInnerB1
public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.CtBoasFreeze
public import FormalResearch.SignUncertainty.UctSeedEdgeKW
public import FormalResearch.SignUncertainty.FctPhaseDom

/-!
# FctPhaseDerivK: Kind-indexed phase derivative bounds for the concrete box (`fct:warp-asymp`)

Kind-indexed copies of `concretePhiTilde_hasFDerivAt` and `concrete_thetaD_deriv_bd`: `concretePhiTildeK_hasFDerivAt kind`, `concrete_thetaD_deriv_bdK kind`, using `vTotal kind` and `fct_comp_D_part1 kind`. The star instances are the old statements (used only by the box, which is now kind-indexed).
-/
@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

lemma concretePhiTildeK_hasFDerivAt (kind : StripKernelChoice) {K4 ε c τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ_le : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose)
    (hτ : 0 < τ) (p : ℝ × ℝ) :
    let τ₁ := c ^ (-(1 / 4 : ℝ))
    let v := vTotal kind K4 c p.2 τ₁
    HasFDerivAt (fctPh (concretePhiTildeK kind K4 ε c))
      (((p.1 - hankelEdgeM τ - c⁻¹ * deriv (outerTheta ε) τ + c⁻¹ * deriv (fctThetaD v) τ) •
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        (τ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        ((c⁻¹ * fctThetaD (vAlpha 1 τ₁) τ) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (τ, p) := by
  intro τ₁ v
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num [Real.rpow_neg_one]
    rw [this]; field_simp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  have h0 := hmain hK4 hc hτ₁ hτ_le hcτ (show |(0 : ℝ)| ≤ τ₁ ^ 2 by rw [abs_zero]; positivity)
  rcases h0 with ⟨hcd0, _, _, hsupp0, _⟩
  rcases hsupp0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hv0b_cs, hv0m_cs, _, hv1b_cs, hv1m_cs, hv0_cs, hv1_cs, _⟩
  have hv0_cd : ContDiff ℝ (⊤ : ℕ∞) (v0 kind K4 τ₁) := hcd0.1.add (contDiff_const.mul hcd0.2.1)
  have hv1_cd : ContDiff ℝ (⊤ : ℕ∞) (v1 kind K4 c τ₁) := hcd0.2.2.2.1.add (contDiff_const.mul hcd0.2.2.2.2.1)
  have hv01_cd := hv0_cd.add hv1_cd
  have hv01_cs := hv0_cs.add hv1_cs
  have hva_eq := fctThetaD_vAlpha_eqK kind hK4 hc hτ₁ hτ_le hcτ
  have hv1a_cd := (hva_eq 1 0).2.1
  have hv1a_cs := (hva_eq 1 0).2.2
  have hth01_cd : ContDiff ℝ (⊤ : ℕ∞) (fctThetaD (fun s => v0 kind K4 τ₁ s +
      v1 kind K4 c τ₁ s)) := contDiff_fctThetaD hv01_cd hv01_cs
  have hthα_cd : ContDiff ℝ (⊤ : ℕ∞) (fctThetaD (vAlpha 1 τ₁)) := contDiff_fctThetaD hv1a_cd hv1a_cs
  have hva_cd : ContDiff ℝ (⊤ : ℕ∞) (vAlpha p.2 τ₁) := by
    have : vAlpha p.2 τ₁ = fun s => p.2 * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul p.2 τ₁)
    rw [this]; exact contDiff_const.mul hv1a_cd
  have hva_cs : HasCompactSupport (vAlpha p.2 τ₁) := by
    have : vAlpha p.2 τ₁ = fun s => p.2 * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul p.2 τ₁)
    rw [this]; exact hv1a_cs.comp_left (mul_zero _)
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := hv01_cd.add hva_cd
  have hv_cs : HasCompactSupport v := hv01_cs.add hva_cs
  -- Derivatives of the components at `(τ, p)`
  have hd_tau : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (τ, p) :=
    hasFDerivAt_fst
  have hd_L : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (τ, p) :=
    hasFDerivAt_fst.comp (τ, p) hasFDerivAt_snd
  have hd_A : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (τ, p) :=
    hasFDerivAt_snd.comp (τ, p) hasFDerivAt_snd
  have hd_int : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, hankelEdgeM u) (hankelEdgeM τ) τ := by
    have hint : IntervalIntegrable hankelEdgeM volume 0 τ :=
      (hankelEdgeM_continuousOn.mono fun x hx => by
        rw [Set.uIcc_of_le hτ.le] at hx; exact hx.1).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter hankelEdgeM (𝓝 τ) :=
      (hankelEdgeM_continuousOn.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi τ hτ
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hankelEdgeM_hasDerivAt hτ).continuousAt
  have hd_θ : HasDerivAt (outerTheta ε) (deriv (outerTheta ε) τ) τ :=
    ((contDiff_outerTheta ε).differentiable (by simp) τ).hasDerivAt
  have hd_th01 : HasDerivAt (fctThetaD (fun s => v0 kind K4 τ₁ s +
      v1 kind K4 c τ₁ s))
      (deriv (fctThetaD (fun s => v0 kind K4 τ₁ s +
        v1 kind K4 c τ₁ s)) τ) τ :=
    (hth01_cd.differentiable (by simp) τ).hasDerivAt
  have hd_thα : HasDerivAt (fctThetaD (vAlpha 1 τ₁)) (deriv (fctThetaD (vAlpha 1 τ₁)) τ) τ :=
    (hthα_cd.differentiable (by simp) τ).hasDerivAt
  have hlin_v : ∀ s : ℝ, fctThetaD (vTotal kind K4 c p.2 τ₁) s =
      fctThetaD (fun u => v0 kind K4 τ₁ u + v1 kind K4 c τ₁ u) s +
        p.2 * fctThetaD (vAlpha 1 τ₁) s := fun s => by
    have hlin := fctThetaD_linear hv01_cd hv01_cs hva_cd hva_cs 1 1 s
    simp only [one_mul] at hlin
    change fctThetaD (fun u => (v0 kind K4 τ₁ u +
      v1 kind K4 c τ₁ u) + vAlpha p.2 τ₁ u) s = _
    rw [hlin, (hva_eq p.2 s).1]
  have hderiv_v : deriv (fctThetaD v) τ =
      deriv (fctThetaD (fun s => v0 kind K4 τ₁ s +
        v1 kind K4 c τ₁ s)) τ + p.2 * deriv (fctThetaD (vAlpha 1 τ₁)) τ := by
    have hfn : fctThetaD v = fun s => fctThetaD (fun u => v0 kind K4 τ₁ u +
        v1 kind K4 c τ₁ u) s + p.2 * fctThetaD (vAlpha 1 τ₁) s := funext hlin_v
    rw [hfn]
    exact (hd_th01.add (hd_thα.const_mul p.2)).deriv
  have hcomb := (((hd_L.mul hd_tau).sub (hd_int.comp_hasFDerivAt (τ, p) hd_tau)).sub
    ((hd_θ.comp_hasFDerivAt (τ, p) hd_tau).const_mul c⁻¹)).add
    (((hd_th01.comp_hasFDerivAt (τ, p) hd_tau).add
      (hd_A.mul (hd_thα.comp_hasFDerivAt (τ, p) hd_tau))).const_mul c⁻¹)
  have heq : (fun q : ℝ × ℝ × ℝ =>
      q.2.1 * q.1 - (∫ u in (0 : ℝ)..q.1, hankelEdgeM u) - c⁻¹ * outerTheta ε q.1 +
        c⁻¹ * (fctThetaD (fun s => v0 kind K4 τ₁ s +
          v1 kind K4 c τ₁ s) q.1 + q.2.2 * fctThetaD (vAlpha 1 τ₁) q.1)) =
      fctPh (concretePhiTildeK kind K4 ε c) := by
    ext q
    unfold fctPh concretePhiTildeK concretePhiLambdaK concretePhiPh vTotal
    have hva_q_cd : ContDiff ℝ (⊤ : ℕ∞) (vAlpha q.2.2 τ₁) := by
      have : vAlpha q.2.2 τ₁ = fun s => q.2.2 * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul q.2.2 τ₁)
      rw [this]; exact contDiff_const.mul hv1a_cd
    have hva_q_cs : HasCompactSupport (vAlpha q.2.2 τ₁) := by
      have : vAlpha q.2.2 τ₁ = fun s => q.2.2 * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul q.2.2 τ₁)
      rw [this]; exact hv1a_cs.comp_left (mul_zero _)
    have hlin := fctThetaD_linear hv01_cd hv01_cs hva_q_cd hva_q_cs 1 1 q.1
    simp only [one_mul] at hlin
    change q.2.1 * q.1 - _ - _ + c⁻¹ * _ = q.2.1 * q.1 - _ - _ +
      1 * c⁻¹ * fctThetaD (fun s => (v0 kind K4 τ₁ s +
        v1 kind K4 c τ₁ s) + vAlpha q.2.2 τ₁ s) q.1
    rw [hlin, (hva_eq q.2.2 q.1).1, one_mul]
  rw [← heq]
  refine hcomb.congr_fderiv ?_
  ext
  · simp [hderiv_v]; ring
  · simp [hderiv_v]
  · simp [hderiv_v]

lemma concrete_thetaD_deriv_bdK (kind : StripKernelChoice) :
    ∃ (D_v τ_lim_D : ℝ), 0 ≤ D_v ∧ 0 < τ_lim_D ∧
      ∀ {K4 c α τ : ℝ}, 1 ≤ K4 → 0 < c →
        let τ₁ := c ^ (-(1 / 4 : ℝ))
        τ₁ ≤ τ_lim_D → K4 * τ₁ ^ 2 ≤ 1 → |α| ≤ 2 * τ₁ ^ 2 → 2 * τ₁ ≤ τ →
        c⁻¹ * |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ| ≤ D_v * τ₁ ^ 3 := by
  let τD := (fct_comp_D_part1 kind).choose
  obtain ⟨hτD_pos, hτD_le, _, _, _, _, _, Cth0b, Cth0m, Ctha, Cth1b, Cth1m,
    CL0b, CL0m, CLa, CL1b, CL1m, Ctail, _, _, hCth_nn, hCL_nn, hCtail_nn, hmain_D⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  set D_in : ℝ := Cth0b 1 + Cth0m 1 + Cth1b 1 + Cth1m 1 + 2 * Ctha 1
  set D_tail : ℝ := Ctail 1 * (CL0b + CL0m + CL1b + CL1m + 2 * CLa) / 144
  have hDin0 : 0 ≤ D_in := by
    have h := hCth_nn 1
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg h.1 h.2.1) h.2.2.2.1) h.2.2.2.2) (mul_nonneg (by norm_num) h.2.2.1)
  have hDtail0 : 0 ≤ D_tail := by
    have h1 := (hCtail_nn 1).1
    have h2 : 0 ≤ CL0b + CL0m + CL1b + CL1m + 2 * CLa := by
      linarith only [hCL_nn.1, hCL_nn.2.1, hCL_nn.2.2.1, hCL_nn.2.2.2.1, hCL_nn.2.2.2.2]
    exact div_nonneg (mul_nonneg h1 h2) (by norm_num)
  refine ⟨D_in + D_tail, τD, add_nonneg hDin0 hDtail0, hτD_pos, ?_⟩
  intro K4 c α τ hK4 hc τ₁ hτ₁_τD hK4t hα hτ2
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁_le1 : τ₁ ≤ 1 := (hτ₁_τD.trans hτD_le).trans (by norm_num)
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num [Real.rpow_neg_one]
    rw [this]; field_simp
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    calc c⁻¹ = τ₁ ^ 4 * c * c⁻¹ := by rw [hcτ, one_mul]
      _ = τ₁ ^ 4 := by field_simp [hc.ne']
  have hα1 := hmain_D hK4 hc hτ₁_pos hτ₁_τD hcτ (show |τ₁ ^ 2| ≤ τ₁ ^ 2 by rw [abs_of_nonneg (sq_nonneg _)])
  have hva_eq := fctThetaD_vAlpha_eqK kind hK4 hc hτ₁_pos hτ₁_τD hcτ
  rcases hα1 with ⟨hcd1, _, _, hsupp1, _, _, _, _, hth_in1, hth_tail1, _⟩
  rcases hsupp1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hv0b_cs, hv0m_cs, _, hv1b_cs, hv1m_cs, hv0_cs, hv1_cs, _⟩
  have hv0_cd : ContDiff ℝ (⊤ : ℕ∞) (v0 kind K4 τ₁) := hcd1.1.add (contDiff_const.mul hcd1.2.1)
  have hv1_cd : ContDiff ℝ (⊤ : ℕ∞) (v1 kind K4 c τ₁) := hcd1.2.2.2.1.add (contDiff_const.mul hcd1.2.2.2.2.1)
  have hv01_cd := hv0_cd.add hv1_cd
  have hv01_cs := hv0_cs.add hv1_cs
  have hv1a_cd := (hva_eq 1 0).2.1
  have hv1a_cs := (hva_eq 1 0).2.2
  have hva_cd : ContDiff ℝ (⊤ : ℕ∞) (vAlpha α τ₁) := by
    have : vAlpha α τ₁ = fun s => α * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul α τ₁)
    rw [this]; exact contDiff_const.mul hv1a_cd
  have hva_cs : HasCompactSupport (vAlpha α τ₁) := by
    have : vAlpha α τ₁ = fun s => α * vAlpha 1 τ₁ s := funext (vAlpha_eq_smul α τ₁)
    rw [this]; exact hv1a_cs.comp_left (mul_zero _)
  have hlin_fn : fctThetaD (vTotal kind K4 c α τ₁) =
      fun s => fctThetaD (v0 kind K4 τ₁) s +
        fctThetaD (v1 kind K4 c τ₁) s + α * fctThetaD (vAlpha 1 τ₁) s := by
    ext s
    have h1 := fctThetaD_linear hv0_cd hv0_cs hv1_cd hv1_cs 1 1 s
    have h2 := fctThetaD_linear hv01_cd hv01_cs hva_cd hva_cs 1 1 s
    simp only [one_mul] at h1 h2
    change fctThetaD (fun u => (v0 kind K4 τ₁ u +
      v1 kind K4 c τ₁ u) + vAlpha α τ₁ u) s = _
    rw [h2, h1, (hva_eq α s).1]
  have hcd_v0 := contDiff_fctThetaD hv0_cd hv0_cs
  have hcd_v1 := contDiff_fctThetaD hv1_cd hv1_cs
  have hcd_va := contDiff_fctThetaD hv1a_cd hv1a_cs
  have hderiv_split : deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ =
      deriv (fctThetaD (v0 kind K4 τ₁)) τ +
      deriv (fctThetaD (v1 kind K4 c τ₁)) τ + α * deriv (fctThetaD (vAlpha 1 τ₁)) τ := by
    rw [hlin_fn]
    exact (((hcd_v0.differentiable (by simp) τ).hasDerivAt.add
      (hcd_v1.differentiable (by simp) τ).hasDerivAt).add
      (((hcd_va.differentiable (by simp) τ).hasDerivAt).const_mul α)).deriv
  have htri : |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ| ≤
      |deriv (fctThetaD (v0 kind K4 τ₁)) τ| +
      |deriv (fctThetaD (v1 kind K4 c τ₁)) τ| +
      |α| * |deriv (fctThetaD (vAlpha 1 τ₁)) τ| := by
    rw [hderiv_split]
    have h1 := abs_add_le
      (deriv (fctThetaD (v0 kind K4 τ₁)) τ + deriv (fctThetaD (v1 kind K4 c τ₁)) τ)
      (α * deriv (fctThetaD (vAlpha 1 τ₁)) τ)
    have h2 := abs_add_le
      (deriv (fctThetaD (v0 kind K4 τ₁)) τ)
      (deriv (fctThetaD (v1 kind K4 c τ₁)) τ)
    rw [abs_mul] at h1
    linarith only [h1, h2]
  have hbd_deriv :
      c⁻¹ * |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ| ≤ (D_in + D_tail) * τ₁ ^ 3 := by
    have htri_mul :
        c⁻¹ * |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ| ≤
          c⁻¹ * |deriv (fctThetaD (v0 kind K4 τ₁)) τ| +
          c⁻¹ * |deriv (fctThetaD (v1 kind K4 c τ₁)) τ| +
          c⁻¹ * (|α| * |deriv (fctThetaD (vAlpha 1 τ₁)) τ|) := by
      have hc0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
      calc c⁻¹ * |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ|
          ≤ c⁻¹ * (|deriv (fctThetaD (v0 kind K4 τ₁)) τ| +
              |deriv (fctThetaD (v1 kind K4 c τ₁)) τ| +
              |α| * |deriv (fctThetaD (vAlpha 1 τ₁)) τ|) := mul_le_mul_of_nonneg_left htri hc0
        _ = _ := by ring
    rcases le_or_gt τ (12 * τ₁) with hle12 | hgt12
    · have ht12 : |τ| ≤ 12 * τ₁ := by rw [abs_of_pos (by linarith)]; exact hle12
      have hb := hth_in1 1 τ ht12
      have h0b := contDiff_fctThetaD hcd1.1 hv0b_cs
      have h0m := contDiff_fctThetaD hcd1.2.1 hv0m_cs
      have h1b := contDiff_fctThetaD hcd1.2.2.2.1 hv1b_cs
      have h1m := contDiff_fctThetaD hcd1.2.2.2.2.1 hv1m_cs
      have hv0_d : |deriv (fctThetaD (v0 kind K4 τ₁)) τ| ≤
          |deriv (fctThetaD (v0Base kind τ₁)) τ| + K4 * |deriv (fctThetaD (v0Marg τ₁)) τ| := by
        have fn : fctThetaD (v0 kind K4 τ₁) =
            fun s => fctThetaD (v0Base kind τ₁) s + K4 * fctThetaD (v0Marg τ₁) s := by
          ext s
          have hlin := fctThetaD_linear hcd1.1 hv0b_cs hcd1.2.1 hv0m_cs 1 K4 s
          simp only [one_mul] at hlin
          unfold v0
          exact hlin
        have hder := (h0b.differentiable (by simp) τ).hasDerivAt.add
          ((h0m.differentiable (by simp) τ).hasDerivAt.const_mul K4)
        have hder' : HasDerivAt (fun s => fctThetaD (v0Base kind τ₁) s +
            K4 * fctThetaD (v0Marg τ₁) s)
            (deriv (fctThetaD (v0Base kind τ₁)) τ +
              K4 * deriv (fctThetaD (v0Marg τ₁)) τ) τ := hder
        rw [fn, hder'.deriv]
        have ha := abs_add_le (deriv (fctThetaD (v0Base kind τ₁)) τ)
          (K4 * deriv (fctThetaD (v0Marg τ₁)) τ)
        rw [abs_mul, abs_of_pos (by linarith only [hK4] : 0 < K4)] at ha
        exact ha
      have hv1_d : |deriv (fctThetaD (v1 kind K4 c τ₁)) τ| ≤
          |deriv (fctThetaD (v1Base kind c τ₁)) τ| + K4 * |deriv (fctThetaD (v1Marg c τ₁)) τ| := by
        have fn : fctThetaD (v1 kind K4 c τ₁) =
            fun s => fctThetaD (v1Base kind c τ₁) s + K4 * fctThetaD (v1Marg c τ₁) s := by
          ext s
          have hlin := fctThetaD_linear hcd1.2.2.2.1 hv1b_cs hcd1.2.2.2.2.1 hv1m_cs 1 K4 s
          simp only [one_mul] at hlin
          unfold v1
          exact hlin
        have hder := (h1b.differentiable (by simp) τ).hasDerivAt.add
          ((h1m.differentiable (by simp) τ).hasDerivAt.const_mul K4)
        have hder' : HasDerivAt (fun s => fctThetaD (v1Base kind c τ₁) s +
            K4 * fctThetaD (v1Marg c τ₁) s)
            (deriv (fctThetaD (v1Base kind c τ₁)) τ +
              K4 * deriv (fctThetaD (v1Marg c τ₁)) τ) τ := hder
        rw [fn, hder'.deriv]
        have ha := abs_add_le (deriv (fctThetaD (v1Base kind c τ₁)) τ)
          (K4 * deriv (fctThetaD (v1Marg c τ₁)) τ)
        rw [abs_mul, abs_of_pos (by linarith only [hK4] : 0 < K4)] at ha
        exact ha
      have hmin1 : min 1 ((|τ| / τ₁) ^ (11 - 1)) ≤ 1 := min_le_left _ _
      have hm0b : |deriv (fctThetaD (v0Base kind τ₁)) τ| ≤ Cth0b 1 := by
        have h := hb.1; rw [iteratedDeriv_one, show τ₁ ^ ((2 : ℤ) - (1 : ℕ)) = τ₁ by norm_num] at h
        have h1 : |deriv (fctThetaD (v0Base kind τ₁)) τ| ≤ Cth0b 1 * τ₁ :=
          h.trans (mul_le_of_le_one_right (mul_nonneg (hCth_nn 1).1 hτ₁_pos.le) hmin1)
        exact h1.trans (mul_le_of_le_one_right (hCth_nn 1).1 hτ₁_le1)
      have hm0m : K4 * |deriv (fctThetaD (v0Marg τ₁)) τ| ≤ Cth0m 1 := by
        have h := hb.2.1; rw [iteratedDeriv_one, show τ₁ ^ ((4 : ℤ) - (1 : ℕ)) = τ₁ ^ 3 by norm_num] at h
        have h1 : |deriv (fctThetaD (v0Marg τ₁)) τ| ≤ Cth0m 1 * τ₁ ^ 3 :=
          h.trans (mul_le_of_le_one_right (mul_nonneg (hCth_nn 1).2.1 (pow_nonneg hτ₁_pos.le 3)) hmin1)
        have hk : K4 * τ₁ ^ 3 ≤ 1 := by
          calc K4 * τ₁ ^ 3 = (K4 * τ₁ ^ 2) * τ₁ := by ring
            _ ≤ 1 * 1 := mul_le_mul hK4t hτ₁_le1 hτ₁_pos.le zero_le_one
            _ = 1 := one_mul 1
        calc K4 * |deriv (fctThetaD (v0Marg τ₁)) τ| ≤ K4 * (Cth0m 1 * τ₁ ^ 3) := mul_le_mul_of_nonneg_left h1 (by linarith only [hK4])
          _ = Cth0m 1 * (K4 * τ₁ ^ 3) := by ring
          _ ≤ Cth0m 1 := mul_le_of_le_one_right (hCth_nn 1).2.1 hk
      have hm1b : |deriv (fctThetaD (v1Base kind c τ₁)) τ| ≤ Cth1b 1 := by
        have h := hb.2.2.2.1; rw [iteratedDeriv_one, hcinv] at h
        have hpw : τ₁ ^ 4 * τ₁ ^ ((-1 : ℤ) - (1 : ℕ)) = τ₁ ^ 2 := by
          rw [show ((-1 : ℤ) - (1 : ℕ)) = -2 by norm_num, zpow_neg,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; field_simp [hτ₁_pos.ne']
        rw [mul_assoc (Cth1b 1), hpw] at h
        have h1 : |deriv (fctThetaD (v1Base kind c τ₁)) τ| ≤ Cth1b 1 * τ₁ ^ 2 :=
          h.trans (mul_le_of_le_one_right (mul_nonneg (hCth_nn 1).2.2.2.1 (sq_nonneg _)) hmin1)
        exact h1.trans (mul_le_of_le_one_right (hCth_nn 1).2.2.2.1 (by nlinarith only [hτ₁_pos, hτ₁_le1]))
      have hm1m : K4 * |deriv (fctThetaD (v1Marg c τ₁)) τ| ≤ Cth1m 1 := by
        have h := hb.2.2.2.2; rw [iteratedDeriv_one, hcinv, show ((1 : ℤ) - (1 : ℕ)) = 0 by norm_num,
          zpow_zero, mul_one] at h
        have h1 : |deriv (fctThetaD (v1Marg c τ₁)) τ| ≤ Cth1m 1 * τ₁ ^ 4 :=
          h.trans (mul_le_of_le_one_right (mul_nonneg (hCth_nn 1).2.2.2.2 (pow_nonneg hτ₁_pos.le 4)) hmin1)
        have hk : K4 * τ₁ ^ 4 ≤ 1 := by
          calc K4 * τ₁ ^ 4 = (K4 * τ₁ ^ 2) * τ₁ ^ 2 := by ring
            _ ≤ 1 * 1 := mul_le_mul hK4t (by nlinarith only [hτ₁_pos, hτ₁_le1]) (sq_nonneg _) zero_le_one
            _ = 1 := one_mul _
        calc K4 * |deriv (fctThetaD (v1Marg c τ₁)) τ| ≤ K4 * (Cth1m 1 * τ₁ ^ 4) := mul_le_mul_of_nonneg_left h1 (by linarith only [hK4])
          _ = Cth1m 1 * (K4 * τ₁ ^ 4) := by ring
          _ ≤ Cth1m 1 := mul_le_of_le_one_right (hCth_nn 1).2.2.2.2 hk
      have hma : |α| * |deriv (fctThetaD (vAlpha 1 τ₁)) τ| ≤ 2 * Ctha 1 := by
        have h := hb.2.2.1; rw [iteratedDeriv_one] at h
        have hfn : fctThetaD (vAlpha (τ₁ ^ 2) τ₁) = fun s => τ₁ ^ 2 * fctThetaD (vAlpha 1 τ₁) s :=
          funext fun s => (hva_eq (τ₁ ^ 2) s).1
        rw [hfn, deriv_const_mul_field, abs_mul, abs_of_pos (sq_pos_of_pos hτ₁_pos),
          show τ₁ ^ ((2 : ℤ) - (1 : ℕ)) = τ₁ by norm_num, mul_assoc (Ctha 1)] at h
        have h1 : τ₁ ^ 2 * |deriv (fctThetaD (vAlpha 1 τ₁)) τ| ≤ Ctha 1 * (τ₁ ^ 2 * τ₁) :=
          h.trans (mul_le_of_le_one_right (mul_nonneg (hCth_nn 1).2.2.1 (mul_nonneg (sq_nonneg _) hτ₁_pos.le)) hmin1)
        have h2 : |deriv (fctThetaD (vAlpha 1 τ₁)) τ| ≤ Ctha 1 :=
          (le_of_mul_le_mul_left (h1.trans_eq (by ring)) (sq_pos_of_pos hτ₁_pos)).trans
            (mul_le_of_le_one_right (hCth_nn 1).2.2.1 hτ₁_le1)
        have h2t : |α| ≤ 2 := hα.trans (by nlinarith only [hτ₁_pos, hτ₁_le1])
        exact (mul_le_mul h2t h2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hin : |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ| ≤ D_in := by
        linarith only [htri, hv0_d, hv1_d, hm0b, hm0m, hm1b, hm1m, hma]
      have hτ4_le : τ₁ ^ 4 ≤ τ₁ ^ 3 := by nlinarith only [hτ₁_pos, hτ₁_le1, pow_nonneg hτ₁_pos.le 3]
      calc c⁻¹ * |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ|
          ≤ τ₁ ^ 4 * D_in := by rw [hcinv]; exact mul_le_mul_of_nonneg_left hin (pow_nonneg hτ₁_pos.le 4)
        _ ≤ τ₁ ^ 3 * (D_in + D_tail) := mul_le_mul hτ4_le (by linarith only [hDtail0]) hDin0 (pow_nonneg hτ₁_pos.le 3)
        _ = (D_in + D_tail) * τ₁ ^ 3 := by ring
    · have ht12 : 12 * τ₁ ≤ |τ| := by rw [abs_of_pos (by linarith only [hτ₁_pos, hτ2])]; exact hgt12.le
      have hb := hth_tail1 1 τ ht12
      have hexp1 : Real.exp (-(π / 2) * |τ|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, abs_nonneg τ])
      have hpow_le : |τ| ^ (-(1 + (1 : ℕ) : ℤ)) ≤ τ₁ ^ (-2 : ℤ) / 144 := by
        rw [show (-(1 + (1 : ℕ) : ℤ)) = (-2 : ℤ) by norm_num, zpow_neg, zpow_neg,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
        have h12τ : 0 < 12 * τ₁ := mul_pos (by norm_num) hτ₁_pos
        calc (|τ| ^ 2)⁻¹ ≤ ((12 * τ₁) ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos h12τ 2) (pow_le_pow_left₀ h12τ.le ht12 2)
          _ = (τ₁ ^ 2)⁻¹ / 144 := by ring
      have hfac : |τ| ^ (-(1 + (1 : ℕ) : ℤ)) * Real.exp (-(π / 2) * |τ|) ≤ τ₁ ^ (-2 : ℤ) / 144 :=
        (mul_le_mul_of_nonneg_left hexp1 (zpow_nonneg (abs_nonneg τ) _)).trans (by rw [mul_one]; exact hpow_le)
      have ht_nn : 0 ≤ Ctail 1 := (hCtail_nn 1).1
      have hc0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
      have hτ2_le1 : τ₁ ^ 2 ≤ 1 := by nlinarith only [hτ₁_pos, hτ₁_le1]
      have h0_le : c⁻¹ * |deriv (fctThetaD (v0 kind K4 τ₁)) τ| ≤
          Ctail 1 * (CL0b + CL0m) / 144 * τ₁ ^ 3 := by
        have h := hb.1; rw [iteratedDeriv_one, mul_assoc (Ctail 1 * (CL0b + K4 * CL0m) * τ₁ ^ 3)] at h
        have h1 : |deriv (fctThetaD (v0 kind K4 τ₁)) τ| ≤
            Ctail 1 * (CL0b + K4 * CL0m) * τ₁ ^ 3 * (τ₁ ^ (-2 : ℤ) / 144) :=
          h.trans (mul_le_mul_of_nonneg_left hfac
            (mul_nonneg (mul_nonneg ht_nn (add_nonneg hCL_nn.1 (mul_nonneg (by linarith only [hK4]) hCL_nn.2.1))) (pow_nonneg hτ₁_pos.le 3)))
        have heq : c⁻¹ * (Ctail 1 * (CL0b + K4 * CL0m) * τ₁ ^ 3 * (τ₁ ^ (-2 : ℤ) / 144)) =
            Ctail 1 * (CL0b * τ₁ ^ 2 + CL0m * (K4 * τ₁ ^ 2)) / 144 * τ₁ ^ 3 := by
          rw [hcinv, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
          field_simp [hτ₁_pos.ne']
        have h2 : Ctail 1 * (CL0b * τ₁ ^ 2 + CL0m * (K4 * τ₁ ^ 2)) / 144 * τ₁ ^ 3 ≤
            Ctail 1 * (CL0b + CL0m) / 144 * τ₁ ^ 3 := by
          have hCL : CL0b * τ₁ ^ 2 + CL0m * (K4 * τ₁ ^ 2) ≤ CL0b + CL0m := by
            have hA := mul_le_of_le_one_right hCL_nn.1 hτ2_le1
            have hB := mul_le_of_le_one_right hCL_nn.2.1 hK4t
            linarith only [hA, hB]
          have hC : Ctail 1 * (CL0b * τ₁ ^ 2 + CL0m * (K4 * τ₁ ^ 2)) / 144 ≤
              Ctail 1 * (CL0b + CL0m) / 144 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCL ht_nn) (by norm_num)
          exact mul_le_mul_of_nonneg_right hC (pow_nonneg hτ₁_pos.le 3)
        exact (mul_le_mul_of_nonneg_left h1 hc0).trans (heq ▸ h2)
      have h1_le : c⁻¹ * |deriv (fctThetaD (v1 kind K4 c τ₁)) τ| ≤
          Ctail 1 * (CL1b + CL1m) / 144 * τ₁ ^ 3 := by
        have h := hb.2.1; rw [iteratedDeriv_one, mul_assoc (Ctail 1 * (CL1b + K4 * CL1m) * c⁻¹)] at h
        have h1 : |deriv (fctThetaD (v1 kind K4 c τ₁)) τ| ≤
            Ctail 1 * (CL1b + K4 * CL1m) * c⁻¹ * (τ₁ ^ (-2 : ℤ) / 144) :=
          h.trans (mul_le_mul_of_nonneg_left hfac
            (mul_nonneg (mul_nonneg ht_nn (add_nonneg hCL_nn.2.2.2.1 (mul_nonneg (by linarith only [hK4]) hCL_nn.2.2.2.2))) hc0))
        have heq : c⁻¹ * (Ctail 1 * (CL1b + K4 * CL1m) * c⁻¹ * (τ₁ ^ (-2 : ℤ) / 144)) =
            Ctail 1 * (CL1b * τ₁ ^ 3 + CL1m * (K4 * τ₁ ^ 2) * τ₁) / 144 * τ₁ ^ 3 := by
          rw [hcinv, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
          field_simp [hτ₁_pos.ne']
        have h2 : Ctail 1 * (CL1b * τ₁ ^ 3 + CL1m * (K4 * τ₁ ^ 2) * τ₁) / 144 * τ₁ ^ 3 ≤
            Ctail 1 * (CL1b + CL1m) / 144 * τ₁ ^ 3 := by
          have hCL : CL1b * τ₁ ^ 3 + CL1m * (K4 * τ₁ ^ 2) * τ₁ ≤ CL1b + CL1m := by
            have hA : CL1b * τ₁ ^ 3 ≤ CL1b :=
              mul_le_of_le_one_right hCL_nn.2.2.2.1 (pow_le_one₀ hτ₁_pos.le hτ₁_le1)
            have hB : CL1m * (K4 * τ₁ ^ 2) * τ₁ ≤ CL1m := by
              have hb1 : CL1m * (K4 * τ₁ ^ 2) ≤ CL1m := mul_le_of_le_one_right hCL_nn.2.2.2.2 hK4t
              calc CL1m * (K4 * τ₁ ^ 2) * τ₁ ≤ CL1m * 1 := mul_le_mul hb1 hτ₁_le1 hτ₁_pos.le hCL_nn.2.2.2.2
                _ = CL1m := mul_one _
            linarith only [hA, hB]
          have hC : Ctail 1 * (CL1b * τ₁ ^ 3 + CL1m * (K4 * τ₁ ^ 2) * τ₁) / 144 ≤
              Ctail 1 * (CL1b + CL1m) / 144 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCL ht_nn) (by norm_num)
          exact mul_le_mul_of_nonneg_right hC (pow_nonneg hτ₁_pos.le 3)
        exact (mul_le_mul_of_nonneg_left h1 hc0).trans (heq ▸ h2)
      have ha_le : c⁻¹ * (|α| * |deriv (fctThetaD (vAlpha 1 τ₁)) τ|) ≤
          Ctail 1 * (2 * CLa) / 144 * τ₁ ^ 3 := by
        have h := hb.2.2; rw [iteratedDeriv_one] at h
        have hfn : fctThetaD (vAlpha (τ₁ ^ 2) τ₁) = fun s => τ₁ ^ 2 * fctThetaD (vAlpha 1 τ₁) s :=
          funext fun s => (hva_eq (τ₁ ^ 2) s).1
        rw [hfn, deriv_const_mul_field, abs_mul, abs_of_pos (sq_pos_of_pos hτ₁_pos),
          mul_assoc (Ctail 1 * CLa * τ₁ ^ 2 * τ₁ ^ 3)] at h
        have h1 : τ₁ ^ 2 * |deriv (fctThetaD (vAlpha 1 τ₁)) τ| ≤
            Ctail 1 * CLa * τ₁ ^ 2 * τ₁ ^ 3 * (τ₁ ^ (-2 : ℤ) / 144) :=
          h.trans (mul_le_mul_of_nonneg_left hfac
            (mul_nonneg (mul_nonneg (mul_nonneg ht_nn hCL_nn.2.2.1) (sq_nonneg τ₁)) (pow_nonneg hτ₁_pos.le 3)))
        have h2 : |deriv (fctThetaD (vAlpha 1 τ₁)) τ| ≤ Ctail 1 * CLa * τ₁ ^ 3 * (τ₁ ^ (-2 : ℤ) / 144) :=
          le_of_mul_le_mul_left (h1.trans_eq (by ring)) (sq_pos_of_pos hτ₁_pos)
        have h3 : c⁻¹ * (|α| * (Ctail 1 * CLa * τ₁ ^ 3 * (τ₁ ^ (-2 : ℤ) / 144))) ≤
            Ctail 1 * (2 * CLa) / 144 * τ₁ ^ 3 := by
          have heq : c⁻¹ * (|α| * (Ctail 1 * CLa * τ₁ ^ 3 * (τ₁ ^ (-2 : ℤ) / 144))) =
              Ctail 1 * CLa / 144 * τ₁ ^ 3 * (τ₁ ^ 2 * |α|) := by
            rw [hcinv, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
            field_simp [hτ₁_pos.ne']
          have hα_bd : τ₁ ^ 2 * |α| ≤ 2 := by
            have h2t : |α| ≤ 2 := hα.trans (by nlinarith only [hτ₁_pos, hτ₁_le1])
            calc τ₁ ^ 2 * |α| ≤ 1 * 2 := mul_le_mul hτ2_le1 h2t (abs_nonneg _) zero_le_one
              _ = 2 := one_mul 2
          rw [heq]
          calc Ctail 1 * CLa / 144 * τ₁ ^ 3 * (τ₁ ^ 2 * |α|)
              ≤ Ctail 1 * CLa / 144 * τ₁ ^ 3 * 2 :=
                mul_le_mul_of_nonneg_left hα_bd (mul_nonneg (div_nonneg (mul_nonneg ht_nn hCL_nn.2.2.1) (by norm_num)) (pow_nonneg hτ₁_pos.le 3))
            _ = Ctail 1 * (2 * CLa) / 144 * τ₁ ^ 3 := by ring
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) hc0).trans h3
      have htail : c⁻¹ * |deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ| ≤ D_tail * τ₁ ^ 3 := by
        have hsum := add_le_add (add_le_add h0_le h1_le) ha_le
        have hD : D_tail * τ₁ ^ 3 =
            Ctail 1 * (CL0b + CL0m) / 144 * τ₁ ^ 3 + Ctail 1 * (CL1b + CL1m) / 144 * τ₁ ^ 3 +
              Ctail 1 * (2 * CLa) / 144 * τ₁ ^ 3 := by
          change Ctail 1 * (CL0b + CL0m + CL1b + CL1m + 2 * CLa) / 144 * τ₁ ^ 3 = _
          ring
        linarith only [htri_mul, hsum, hD]
      exact htail.trans (mul_le_mul_of_nonneg_right (by linarith only [hDin0]) (pow_nonneg hτ₁_pos.le 3))
  exact hbd_deriv


/-- info: 'FormalResearch.SignUncertainty.concretePhiTildeK_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePhiTildeK_hasFDerivAt

/-- info: 'FormalResearch.SignUncertainty.concrete_thetaD_deriv_bdK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concrete_thetaD_deriv_bdK

end FormalResearch.SignUncertainty
