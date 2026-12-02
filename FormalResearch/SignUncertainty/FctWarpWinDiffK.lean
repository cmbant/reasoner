/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinJ1
public import FormalResearch.SignUncertainty.FctWarpWinS
public import FormalResearch.SignUncertainty.FctWarpInnerRed

/-!
# Window symbol and `L`-difference bounds for `winMuMix` and `chi` (`fct:warp-win`)

Leaf helper module for `FctWarpWinInner.lean`:
* `winMuMix K4 ε c L1 L α u`: mixed inner integrand factor using CFU phase `(L, α)` and kill factor `L₁`.
* `win_comp_scale_T_diff_jc`: scaled composition difference `g(scale * T₂ u) - g(scale * T₁ u)` for `0 < scale ≤ c^{1/4}`.
* `concreteInnerV_win_props`: `ContDiffOn ℝ 10`, `FctVJets pbKV`, `[0, 1.1]` bounds, and `V₂ - V₁`/`T₂ - T₁` window differences.
* `win_E_diff_sym`, `win_K_diff_sym`, `win_muMix_diff_sym`, `win_muMix_sub_one_sym`, `win_chi_diff_sym`:
  window differences and `𝒮^{10}`/`𝒮^1` bounds for `winMuMix` and `χ`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

local notation "τs" => ((12 / π ^ 2) ^ (1 / 3 : ℝ))

/-! ### 1. Mixed window amplitude `winMuMix` -/

/-- Mixed inner integrand amplitude at phase point `(L, α)` with kill factor `L₁` (`fct:warp-win`). -/
noncomputable def winMuMixK (kind : StripKernelChoice) (K4 ε c L1 L α u : ℝ) : ℂ :=
  let S := (concreteBoxSK kind) K4 ε c
  let q := (concreteEll1 ε c L, (1 : ℝ), α)
  let τ₁ := c ^ (-(1 / 4 : ℝ))
  let T := fctInnerT c ((concreteInnerVK kind) K4 ε c L α) u
  ((Jfun S.V fctH (τ₁ ^ 2) (q, fctInnerY c u) : ℝ) : ℂ) *
    Complex.exp (-((K4 * T ^ 4 : ℝ) : ℂ) +
      ((v1 kind K4 c τ₁ T : ℝ) : ℂ) +
      ((α * T ^ 2 : ℝ) : ℂ) +
      FormalResearch.Asymptotics.binetDiff c (Complex.I * (T : ℂ))) *
    (1 - (L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) T)

lemma winMuMix_diag_eqK (kind : StripKernelChoice) {K4 ε c L1 α u : ℝ} :
    (winMuMixK kind) K4 ε c L1 L1 α u = ((concreteInnerFamilyK kind) K4 ε).mu c L1 α u := rfl

/-! ### 2. Scaled composition difference `g(scale * T₂ u) - g(scale * T₁ u)` -/

lemma tauStar_lt_107 : τs < 1.07 := by
  have hpi : 3.1415 < π := Real.pi_gt_d4
  have h12 : (12 : ℝ) / π ^ 2 < 1.07 ^ 3 := by
    rw [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
    have hsq : 3.1415 ^ 2 ≤ π ^ 2 := by nlinarith only [hpi]
    nlinarith only [hsq]
  calc τs = (12 / π ^ 2) ^ (1 / 3 : ℝ) := rfl
    _ < (1.07 ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (by positivity) h12 (by norm_num)
    _ = 1.07 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

structure WinVPropsK (kind : StripKernelChoice) (K4 ε c α L_lo L_hi : ℝ) : Prop where
  hc0 : 0 < c
  hc10000 : 10000 ≤ c
  hτD : c ^ (-(1 / 4 : ℝ)) ≤ (pbTauLimK kind)
  hK4t : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1
  hKV_small : (pbKVK kind) * c ^ (-(1 / 2 : ℝ)) ≤ 0.001
  hV0_small : (pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ)) ≤ 0.02
  hcd_lo : ContDiffOn ℝ 10 ((concreteInnerVK kind) K4 ε c L_lo α) Yint
  hcd_hi : ContDiffOn ℝ 10 ((concreteInnerVK kind) K4 ε c L_hi α) Yint
  hjets_lo : FctVJets (pbKVK kind) c ((concreteInnerVK kind) K4 ε c L_lo α)
  hjets_hi : FctVJets (pbKVK kind) c ((concreteInnerVK kind) K4 ε c L_hi α)
  hbd_lo : ∀ y ∈ Yint, 0 ≤ (concreteInnerVK kind) K4 ε c L_lo α y ∧ (concreteInnerVK kind) K4 ε c L_lo α y ≤ 1.1
  hbd_hi : ∀ y ∈ Yint, 0 ≤ (concreteInnerVK kind) K4 ε c L_hi α y ∧ (concreteInnerVK kind) K4 ε c L_hi α y ≤ 1.1
  heq_lo : ∀ y ∈ Icc (0 : ℝ) 3.5, (concreteInnerVK kind) K4 ε c L_lo α y =
    ((concreteBoxSK kind) K4 ε c).V ((concreteEll1 ε c L_lo, (1 : ℝ), α), y)
  heq_hi : ∀ y ∈ Icc (0 : ℝ) 3.5, (concreteInnerVK kind) K4 ε c L_hi α y =
    ((concreteBoxSK kind) K4 ε c).V ((concreteEll1 ε c L_hi, (1 : ℝ), α), y)

lemma clampY_mem_Yint_of_Yint {y : ℝ} (hy : y ∈ Yint) : clampY y ∈ Yint := by
  rcases le_or_gt y 3.5 with hle | hgt
  · rw [clampY_eq_self hle]; exact hy
  · exact clampY_mem_Yint ⟨by linarith only [hgt], by linarith only [hy.2]⟩

lemma winVProps_of_windowK (kind : StripKernelChoice) {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (_hSw : 1 ≤ Sw_ell) :
    ∃ c₀ : ℝ, 10000 ≤ c₀ ∧ ∀ {ε c α L_lo L_hi : ℝ},
      kindEps kind ε → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (pbTauLimK kind) → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ concreteEll1 ε c L_lo → L_lo ≤ L_hi →
      concreteEll1 ε c L_hi ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      (WinVPropsK kind) K4 ε c α L_lo L_hi := by
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (10000 : ℝ) ≤ c ∧ (32 : ℝ) ^ 4 ≤ c ∧
      Sw_ell * c ^ (-(1 / 6 : ℝ)) < 27 / 10 ∧
      (pbKVK kind) * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 ∧
      (pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ)) ≤ 0.02 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and ?_ (Eventually.and ?_ ?_)))
    · have h0 : Tendsto (fun c : ℝ => Sw_ell * c ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul Sw_ell
      exact h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 27 / 10))
    · have h0 : Tendsto (fun c : ℝ => (pbKVK kind) * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbKVK kind)
      exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 0.001))
    · have h0 : Tendsto (fun c : ℝ => (pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul ((pbcVK kind) * (pbC0K kind))
      exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 0.02))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 10000 c₀, le_max_left _ _, fun {ε c α L_lo L_hi} hε hc hτ_lim hK4t hα hell1 h12 hell2 => ?_⟩
  obtain ⟨hc10000, _, hSw_lt, hKV_small, hV0_small⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc10000]
  have hvalid : (concreteBoxValidK kind) K4 ε c := ⟨hK4, hε, hc0, hτ_lim, hK4t⟩
  set S := (concreteBoxSK kind) K4 ε c
  obtain ⟨_, _, _, hSΩ, _, _, hSε, hScV, _, _⟩ := (concreteBox_specK kind) hvalid
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hα_om : |α| < 2 * τ₁ ^ 2 := by
    rw [hτ₁_sq]; linarith only [hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
  have hO : IsOpen (S.Ω ×ˢ Yint) := S.hΩ.prod isOpen_Ioo
  have hV_sub_jc : JC 16 (S.Ω ×ˢ Yint) (fun y => S.V y - τs) ((pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ))) := by
    refine (S.out.2.2.2.2.2.2.2.2.2.1.congr ?_).mono (le_of_eq ?_)
    · intro y _; simp only [ChartSetup.V, ChartSetup.D, tauStar_eq_dStar_inv]
    · rw [hScV, hSε, hτ₁_sq]; ring
  have hV_cd : ContDiffOn ℝ 16 S.V (S.Ω ×ˢ Yint) := by
    have heq : S.V = fun y => (S.V y - τs) + τs := funext fun y => by ring
    rw [heq]; exact hV_sub_jc.1.add contDiffOn_const
  have hUd_Yint : UniqueDiffOn ℝ Yint := isOpen_Ioo.uniqueDiffOn
  have one_pt : ∀ {L : ℝ}, 0 ≤ concreteEll1 ε c L → concreteEll1 ε c L ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      ContDiffOn ℝ 10 ((concreteInnerVK kind) K4 ε c L α) Yint ∧
      FctVJets (pbKVK kind) c ((concreteInnerVK kind) K4 ε c L α) ∧
      (∀ y ∈ Yint, 0 ≤ (concreteInnerVK kind) K4 ε c L α y ∧ (concreteInnerVK kind) K4 ε c L α y ≤ 1.1) ∧
      (∀ y ∈ Icc (0 : ℝ) 3.5, (concreteInnerVK kind) K4 ε c L α y = S.V ((concreteEll1 ε c L, (1 : ℝ), α), y)) := by
    intro L hL0 hL_hi
    set q : ℝ × ℝ × ℝ := (concreteEll1 ε c L, 1, α)
    have hqΩ : q ∈ S.Ω := by
      rw [hSΩ]
      exact ⟨⟨by linarith only [hL0], by linarith only [hL_hi, hSw_lt]⟩, ⟨by norm_num, by norm_num⟩, abs_lt.mp hα_om⟩
    have hV_slice_jc : JC 16 Yint (fun y => S.V (q, y) - τs)
        (((Nat.factorial 16 : ℝ) * ((pbcVK kind) * (pbC0K kind))) * c ^ (-(1 / 2 : ℝ))) := by
      have hK_nn : 0 ≤ (pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (mul_nonneg (pbcV_nonnegK kind) (pbC0_nonnegK kind)) (by positivity)
      have hcomp := JC.comp_pair (k := 16) hUd_Yint hO.uniqueDiffOn
        (b1 := 1) (b2 := 1) hK_nn hV_sub_jc contDiffOn_const contDiffOn_id
        (fun j hj1 _ t ht => by
          change ‖iteratedFDerivWithin ℝ j (fun _ : ℝ => q) Yint t‖ ≤ 1
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hUd_Yint contDiffAt_const ht,
            iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
          simp)
        (fun j hj1 _ t ht => by
          change ‖iteratedFDerivWithin ℝ j (id : ℝ → ℝ) Yint t‖ ≤ 1
          exact norm_iteratedFDerivWithin_id_le hUd_Yint hj1 ht)
        (fun t ht => ⟨hqΩ, ht⟩)
      refine hcomp.mono (le_of_eq ?_)
      have hmax1 : max (1 : ℝ) (max 1 1) = 1 := by norm_num
      rw [hmax1, one_pow, mul_one]; ring
    have hnn : 0 ≤ (Nat.factorial 16 : ℝ) * ((pbcVK kind) * (pbC0K kind)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pbcV_nonnegK kind) (pbC0_nonnegK kind))
    have hV_jets_ex :=
      fctVJets_of_chartV.choose_spec.2 (c := c) (K₀ := (Nat.factorial 16 : ℝ) * ((pbcVK kind) * (pbC0K kind))) hc0 hnn hV_slice_jc
    have hcd : ContDiffOn ℝ 10 ((concreteInnerVK kind) K4 ε c L α) Yint := by
      have hpair : ContDiffOn ℝ 10 (fun y => (q, clampY y)) Yint :=
        contDiffOn_const.prodMk (clampY_contDiff.of_le (by norm_num)).contDiffOn
      exact (hV_cd.of_le (by norm_num)).comp hpair fun y hy => ⟨hqΩ, clampY_mem_Yint_of_Yint hy⟩
    have hbd : ∀ y ∈ Yint, 0 ≤ (concreteInnerVK kind) K4 ε c L α y ∧ (concreteInnerVK kind) K4 ε c L α y ≤ 1.1 := fun y hy => by
      have hsub := hV_sub_jc.2 0 (by norm_num) (q, clampY y) ⟨hqΩ, clampY_mem_Yint_of_Yint hy⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hsub
      have hab := abs_le.mp (hsub.trans hV0_small)
      have hτ106 : (1.06 : ℝ) ≤ τs := warpTauStar_ge
      have hτ107 : τs < 1.07 := tauStar_lt_107
      change 0 ≤ S.V (q, clampY y) ∧ S.V (q, clampY y) ≤ 1.1
      exact ⟨by linarith only [hab.1, hτ106], by linarith only [hab.2, hτ107]⟩
    exact ⟨hcd, hV_jets_ex.1, hbd, hV_jets_ex.2⟩
  have hell2_nn : 0 ≤ concreteEll1 ε c L_hi := by
    have : concreteEll1 ε c L_lo ≤ concreteEll1 ε c L_hi := by dsimp only [concreteEll1]; gcongr
    linarith only [hell1, this]
  have hell1_hi : concreteEll1 ε c L_lo ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) := by
    have : concreteEll1 ε c L_lo ≤ concreteEll1 ε c L_hi := by dsimp only [concreteEll1]; gcongr
    linarith only [this, hell2]
  obtain ⟨hcd_lo, hj_lo, hbd_lo, heq_lo⟩ := one_pt hell1 hell1_hi
  obtain ⟨hcd_hi, hj_hi, hbd_hi, heq_hi⟩ := one_pt hell2_nn hell2
  exact ⟨hc0, hc10000, hτ_lim, hK4t, hKV_small, hV0_small, hcd_lo, hcd_hi, hj_lo, hj_hi, hbd_lo, hbd_hi, heq_lo, heq_hi⟩

end FormalResearch.SignUncertainty
