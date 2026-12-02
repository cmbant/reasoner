/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidSaddleJac
public import FormalResearch.SignUncertainty.FctTauA
public import FormalResearch.SignUncertainty.FctTau0Global

/-!
# Middle band: saddle comparisons `τ₀ ≍ √L` and individual `θ_ε` bounds (`fct:warp-mid`)

Leaf module for `mid_bleistein_coeff_bounds`:
* `mid_tau0_comp`: `τ₀ = T(2√v) ∈ (0, 1/8]`, `(1/2) √L ≤ τ₀ ≤ 2 √L`;
* `mid_outerTheta_indiv`: `|θ_ε'(τ) - θ₁^ε| ≤ B_θ m(τ)`, `|θ_ε''(τ)| ≤ B_θ m'(τ)` on `(0, 1/8]`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.FctSym FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

local notation "τs" => ((12 / π ^ 2) ^ (1 / 3 : ℝ))

/-! ### 2. Saddle comparisons on `τ₀` and `L` -/

/-- Kind-indexed: for `τ₁ ≤ 1/16`, `τ₀ = T(2√v)` satisfies `τ₀ ∈ (0, 1/8]` and `(1/2)√L ≤ τ₀ ≤ 2√L`. -/
lemma mid_tau0_compK (kind : StripKernelChoice) {K4 ε c L Sw : ℝ} (hK4 : 1 ≤ K4) (hε : kindEps kind ε)
    (h : FctWarpSolveStmtK kind K4) (hg : MidBandGeomK kind h ε c L Sw) (hτ16 : c ^ (-(1 / 4 : ℝ)) ≤ 1 / 16) :
    let α := fctWarpAlphaK kind h ε c
    let S := concreteBoxSK kind K4 ε c
    let τ₀ := concreteTau0 ε c S (L, α)
    0 < τ₀ ∧ τ₀ ≤ 1 / 8 ∧ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ ∧ τ₀ ≤ 2 * L ^ (1 / 2 : ℝ) := by
  dsimp only
  have hjac := mid_saddle_jac_eqK kind hK4 hε h hg
  dsimp only at hjac
  obtain ⟨⟨hu0_pos, hu0_uc⟩, hu0_21, _, hYu0, hTu0_τ0, _, _, _, _, _⟩ := hjac
  set α := fctWarpAlphaK kind h ε c with hαdef
  set S := concreteBoxSK kind K4 ε c with hSdef
  set τ₀ := concreteTau0 ε c S (L, α) with hτ₀def
  set v := -winUhatK kind K4 ε c α L
  have hc0 := hg.hc0
  have hL0 : 0 < L := lt_of_lt_of_le hg.hL1_pos hg.hL1_le
  have hspec := concreteBox_specK kind ⟨hK4, hε, hc0, hg.hτD_lim, hg.hK4τ⟩
  have hτ0_pos : 0 < τ₀ := hspec.2.2.2.2.2.2.2.2.1.pos (L, α) (hg.hdom_all L (right_mem_Icc.mpr hg.hL1_le))
  have hτ0_le18 : τ₀ ≤ 1 / 8 := by
    rw [← hTu0_τ0]
    have hcut : fctInnerT c (concreteInnerVK kind K4 ε c L α) (2 * Real.sqrt v) ≤ 1.84 * c ^ (-(1 / 4 : ℝ)) :=
      hg.hT_cut (2 * Real.sqrt v) ⟨hu0_pos.le, hu0_21⟩
    nlinarith only [hcut, hτ16]
  set ã := fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α)
  have hã_nn : 0 ≤ ã := (hspec.2.2.2.2.2.2.2.2.1.atil_pos (hg.hdom_all L (right_mem_Icc.mpr hg.hL1_le))).le
  have hv_def : v = 2 ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * ã := by
    dsimp only [v, ã]; unfold winUhatK fctKappa; ring
  have hsv_eq : Real.sqrt v = 2 ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) * Real.sqrt ã := by
    have h2 : ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) * Real.sqrt ã) ^ 2 = v := by
      rw [hv_def, mul_pow, mul_pow, Real.sq_sqrt hã_nn,
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]
      norm_num
    rw [← h2, Real.sqrt_sq (by positivity)]
  have hτ0_eq : τ₀ = Real.sqrt ã * concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) := by
    rw [← hTu0_τ0]
    have hdef : fctInnerT c (concreteInnerVK kind K4 ε c L α) (2 * Real.sqrt v) =
        ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * (2 * Real.sqrt v)) *
          concreteInnerVK kind K4 ε c L α (fctInnerY c (2 * Real.sqrt v)) := rfl
    rw [hdef, hYu0, hsv_eq]
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 * (2 : ℝ) ^ (-(1 / 3 : ℝ))) = 1 := by
      rw [mul_left_comm, ← Real.rpow_add (by norm_num)]; norm_num
    have hc' : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
          (2 * (2 ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) * Real.sqrt ã)) *
          concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α))
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 * (2 : ℝ) ^ (-(1 / 3 : ℝ)))) *
            (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * Real.sqrt ã *
            concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) := by ring
      _ = Real.sqrt ã * concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) := by
          rw [h2, hc', one_mul, one_mul]
  have hV_bd : (1 : ℝ) ≤ concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) ∧
      concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) ≤ 1.1 := by
    have hA := (hspec.2.2.2.2.2.2.2.2.2 (L, α) (hg.hdom_all L (right_mem_Icc.mpr hg.hL1_le))).2.1
    have hV_int := hg.hbd_V (S.A (concreteEll1 ε c L, 1, α)) ⟨by linarith only [hA.1], by linarith only [hA.2]⟩
    refine ⟨?_, hV_int.2⟩
    have hj := hg.hjets_V.2 0 (by norm_num) (S.A (concreteEll1 ε c L, 1, α))
      ⟨hA.1.le, by linarith only [hA.2]⟩
    simp only [iteratedDerivWithin_zero] at hj
    have hsm := abs_le.mp (hj.trans hg.hKV_small)
    have hsm' : -1e-3 ≤ concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) - τs ∧
        concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) - τs ≤ 1e-3 := hsm
    have hts : (1.05 : ℝ) ≤ τs := by
      have h3 : τs ^ 3 = 12 / π ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hpi : π ^ 2 < 9.93 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      by_contra hlt; push Not at hlt
      have hτpos : 0 < τs := by positivity
      have h1 : τs ^ 3 < 1.05 ^ 3 := pow_lt_pow_left₀ hlt hτpos.le (by norm_num)
      have h12 : (1.05 : ℝ) ^ 3 < 12 / π ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith only [hpi]
      linarith only [h3, h1, h12]
    linarith only [hsm'.1, hts]
  have hb := hg.hb_comp
  have hL_half_nn : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  refine ⟨hτ0_pos, hτ0_le18, ?_, ?_⟩
  · rw [hτ0_eq]
    calc (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ 0.7 * L ^ (1 / 2 : ℝ) * 1 := by linarith only [hL_half_nn]
      _ ≤ Real.sqrt ã * concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α)) :=
          mul_le_mul hb.1 hV_bd.1 (by norm_num) (by positivity)
  · rw [hτ0_eq]
    calc Real.sqrt ã * concreteInnerVK kind K4 ε c L α (S.A (concreteEll1 ε c L, 1, α))
        ≤ (1.6 * L ^ (1 / 2 : ℝ)) * 1.1 := mul_le_mul hb.2 hV_bd.2 (by linarith only [hV_bd.1]) (by positivity)
      _ ≤ 2 * L ^ (1 / 2 : ℝ) := by linarith only [hL_half_nn]

/-- For `τ₁ ≤ 1/16`, `τ₀ = T(2√v)` satisfies `τ₀ ∈ (0, 1/8]` and `(1/2)√L ≤ τ₀ ≤ 2√L`. -/
lemma mid_tau0_comp {K4 ε c L Sw : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1)
    (h : FctWarpSolveStmt K4) (hg : MidBandGeom h ε c L Sw) (hτ16 : c ^ (-(1 / 4 : ℝ)) ≤ 1 / 16) :
    let α := fctWarpAlpha h ε c
    let S := concreteBoxS K4 ε c
    let τ₀ := concreteTau0 ε c S (L, α)
    0 < τ₀ ∧ τ₀ ≤ 1 / 8 ∧ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ ∧ τ₀ ≤ 2 * L ^ (1 / 2 : ℝ) :=
  mid_tau0_compK StripKernelChoice.star hK4 hε h hg hτ16

/-! ### 3. Curvature cancellation and Bleistein parameter bounds -/

private lemma mid_deriv_outerTheta_zero' {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    HasDerivAt (outerTheta ε) (ctTheta1 ε) 0 := by
  obtain ⟨th, hth, hrel, hth0, _⟩ := CtCfu.theta_hat hε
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

/-- `|θ_ε'(τ) - θ₁^ε| ≤ B τ²` and `|θ_ε''(τ)| ≤ B τ` on `(0, 1/8]`, uniformly in `ε = ±1`. -/
lemma mid_outerTheta_small :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε τ : ℝ}, (ε = 1 ∨ ε = -1) → 0 < τ → τ ≤ 1 / 8 →
      |deriv (outerTheta ε) τ - ctTheta1 ε| ≤ B * τ ^ 2 ∧
      |iteratedDeriv 2 (outerTheta ε) τ| ≤ B * τ := by
  have hone : ∀ ε₀ : ℝ, ε₀ = 1 ∨ ε₀ = -1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 8 →
      |deriv (outerTheta ε₀) τ - ctTheta1 ε₀| ≤ B * τ ^ 2 ∧
      |iteratedDeriv 2 (outerTheta ε₀) τ| ≤ B * τ := by
    intro ε₀ hε₀
    let g : ℝ → ℝ := fun x => outerTheta ε₀ x - ctTheta1 ε₀ * x
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      ((contDiff_outerTheta ε₀).of_le le_top).sub (contDiff_const.mul contDiff_id)
    have hg_odd : ∀ x, g (-x) = -g x := fun x => by
      dsimp only [g]; rw [outerTheta_neg ε₀ x]; ring
    have hg_d1 : deriv g 0 = 0 := by
      have hd_th : deriv (outerTheta ε₀) 0 = ctTheta1 ε₀ := (mid_deriv_outerTheta_zero' hε₀).deriv
      have hd_g : HasDerivAt g (deriv (outerTheta ε₀) 0 - ctTheta1 ε₀) 0 :=
        (((contDiff_outerTheta ε₀).of_le le_top).differentiable (by norm_num : (⊤ : WithTop ℕ∞) ≠ 0) 0).hasDerivAt.sub
          (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ctTheta1 ε₀))
      rw [hd_g.deriv, hd_th, sub_self]
    have hg_d2 : iteratedDeriv 2 g 0 = 0 := by
      simpa using iteratedDeriv_even_zero_of_odd hg_odd (k := 2) (by decide)
    have hg_deriv_eq : ∀ x, deriv g x = deriv (outerTheta ε₀) x - ctTheta1 ε₀ := fun x => by
      have hd := (((contDiff_outerTheta ε₀).of_le le_top).differentiable (by norm_num : (⊤ : WithTop ℕ∞) ≠ 0) x).hasDerivAt.sub
        (by simpa using (hasDerivAt_id x).const_mul (ctTheta1 ε₀))
      exact hd.deriv
    have hg_d2_eq : ∀ x, iteratedDeriv 2 g x = iteratedDeriv 2 (outerTheta ε₀) x := fun x => by
      have hlin2 : iteratedDeriv 2 (fun y : ℝ => ctTheta1 ε₀ * y) x = 0 := by
        rw [iteratedDeriv_succ', show deriv (fun y : ℝ => ctTheta1 ε₀ * y) = fun _ => ctTheta1 ε₀ by
          ext y; simp]
        simp
      have hcd_θ : ContDiffAt ℝ 2 (outerTheta ε₀) x :=
        (contDiff_outerTheta ε₀).contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ω)
      have hcd_l : ContDiffAt ℝ 2 (fun y : ℝ => ctTheta1 ε₀ * y) x :=
        (contDiff_const.mul contDiff_id).contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ω)
      change iteratedDeriv 2 (outerTheta ε₀ - fun y : ℝ => ctTheta1 ε₀ * y) x = _
      rw [iteratedDeriv_sub hcd_θ hcd_l, hlin2, sub_zero]
    have hg3 : Continuous (iteratedDeriv 3 g) := (contDiff_iteratedDeriv_infty hg_cd 3).continuous
    obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg3.continuousOn (s := Icc (0 : ℝ) (1 / 8)))
    refine ⟨max M3 0, le_max_right _ _, fun τ hτ0 hτ18 => ?_⟩
    have hd2_cd : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 g) := contDiff_iteratedDeriv_infty hg_cd 2
    have hd1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_infty hg_cd 1
    have hD3 : ∀ y : ℝ, deriv (iteratedDeriv 2 g) y = iteratedDeriv 3 g y := fun y => by
      rw [← iteratedDeriv_succ]
    have hD2 : ∀ y : ℝ, deriv (deriv g) y = iteratedDeriv 2 g y := fun y => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    -- `|g''(s)| ≤ M3 s` on `[0, 1/8]`
    have h2 : ∀ s ∈ Icc (0 : ℝ) (1 / 8), |iteratedDeriv 2 g s| ≤ max M3 0 * s := fun s hs => by
      have hm := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv 2 g)
        (C := max M3 0)
        (fun y _ => (hd2_cd.differentiable (by simp)) y)
        (fun y hy => by
          rw [hD3 y]
          exact (hM3 y ⟨hy.1, hy.2.trans hs.2⟩).trans (le_max_left _ _))
        (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
      simp only [Real.norm_eq_abs, hg_d2, sub_zero] at hm
      rwa [abs_of_nonneg hs.1] at hm
    have hτI : τ ∈ Icc (0 : ℝ) (1 / 8) := ⟨hτ0.le, hτ18⟩
    have hm1 := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (C := max M3 0 * τ)
      (fun y _ => (hd1_cd.differentiable (by simp)) y)
      (fun y hy => by
        rw [hD2 y, Real.norm_eq_abs]
        have := h2 y ⟨hy.1, hy.2.trans hτ18⟩
        exact this.trans (mul_le_mul_of_nonneg_left hy.2 (le_max_right _ _)))
      (left_mem_Icc.mpr hτ0.le) (right_mem_Icc.mpr hτ0.le)
    simp only [Real.norm_eq_abs, hg_d1, sub_zero] at hm1
    rw [abs_of_nonneg hτ0.le] at hm1
    constructor
    · rw [← hg_deriv_eq]; calc _ ≤ _ := hm1
        _ = max M3 0 * τ ^ 2 := by ring
    · rw [← hg_d2_eq]; exact (h2 τ hτI)
  obtain ⟨B1, hB10, h1⟩ := hone 1 (Or.inl rfl)
  obtain ⟨Bm1, hBm10, hm1⟩ := hone (-1) (Or.inr rfl)
  refine ⟨max B1 Bm1, le_max_of_le_left hB10, fun {ε τ} hε ht0 ht18 => ?_⟩
  rcases hε with rfl | rfl
  · exact ⟨(h1 τ ht0 ht18).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      (h1 τ ht0 ht18).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le)⟩
  · exact ⟨(hm1 τ ht0 ht18).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
      (hm1 τ ht0 ht18).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le)⟩

/-- info: 'FormalResearch.SignUncertainty.mid_tau0_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_tau0_comp

/-- info: 'FormalResearch.SignUncertainty.mid_outerTheta_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_outerTheta_small

end FormalResearch.SignUncertainty
