/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpPairKDefs
public import FormalResearch.SignUncertainty.FctWarpMidAiry
public import FormalResearch.SignUncertainty.FctWarpAsympWin
public import FormalResearch.SignUncertainty.FctInnerFactorsB
public import FormalResearch.SignUncertainty.FctInnerJ0Scale

/-!
# Middle-band geometry, saddle Bleistein pairing, and cutoff tail (`fct:warp-mid`)

Establishes on the middle band `Sw * c^{-2/3} ≤ L ≤ 3 * physDelta c` (`900 ≤ Sw`):
* `MidBandGeom`, `mid_band_geom_props`: phase domain membership `(L, α) ∈ concretePhaseDom`,
  `concreteEll1 ε c L ∈ (pbellMin * c^{-1/2}, 2.54)`, `concreteInnerV` jet/range bounds on `[0, 3.5]`,
  `100 ≤ v ≤ 1.67 * c^{1/6}`, `v ≍ c^{2/3} L`, and `T(u) ≤ 1.84 τ₁` on `[0, 2.1 √v]`;
* `mid_J1_sub_J0_sym`: `J₁(ell, Y(u)) - J₀(ell, Y(u)) ∈ 𝒮^8_8(C c^{-3/4})` on `[0, U_c]`
  for every `ell ∈ Ioo 0 2.55`, plus the pointwise `O(c^{-3/4})` bound on `0 ≤ Y ≤ 3.5`;
* `mid_warpSqDensity_split`: exact inner/outer decomposition of `warpSqDensity` on the middle band;
* `mid_bleistein_model_lower`: Bleistein two-point quadratic approximation `(α₁, γ₁)` matched at the
  saddle `u₀ = 2 √v` (`1 + α₁ b² = Re(winMuMix(u₀))`, `γ₁ b = Im(winMuMix(u₀))`), combined with
  `bleistein_airy_energy_lower` and `mid_abel_tail_ibp` (`n = 12, p = 2`) for the cutoff tail.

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

local notation "τs" => ((12 / π ^ 2) ^ (1 / 3 : ℝ))

/-! ### 1. Middle-band geometry (`Sw * c^{-2/3} ≤ L ≤ 3 * physDelta c`) -/

/-- The kind-indexed mid-band geometry (star: `MidBandGeom`). -/
structure MidBandGeomK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c L Sw : ℝ) where
  hc0 : 0 < c
  hc15000 : 15000 ≤ c
  hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose
  hτD_lim : c ^ (-(1 / 4 : ℝ)) ≤ (pbTauLimK kind)
  hτ1_14 : c ^ (-(1 / 4 : ℝ)) ≤ 1 / 8
  hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1
  hα : |(fctWarpAlphaK kind) h ε c| ≤ c ^ (-(1 / 2 : ℝ))
  hL1_c12 : |(fctWarpL1K kind) h ε c| ≤ c ^ (-(1 / 12 : ℝ))
  hL1_bd : (fctWarpL1K kind) h ε c ≤ 8 * c ^ (-(2 / 3 : ℝ))
  hL1_pos : 0 < (fctWarpL1K kind) h ε c
  hL1_le : (fctWarpL1K kind) h ε c ≤ L
  hL1_lt : (fctWarpL1K kind) h ε c < L
  hL_frac : L / 2 ≤ L - (fctWarpL1K kind) h ε c
  hL_Sw : Sw * c ^ (-(2 / 3 : ℝ)) ≤ L
  hL_3δ : L ≤ 3 * physDelta c
  hL_ub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ))
  hell_L1 : concreteEll1 ε c ((fctWarpL1K kind) h ε c) ∈ Ioo ((pbellMinK kind) * c ^ (-(1 / 2 : ℝ))) 2.54
  hell_L : concreteEll1 ε c L ∈ Ioo ((pbellMinK kind) * c ^ (-(1 / 2 : ℝ))) 2.54
  hdom_all : ∀ x ∈ Icc ((fctWarpL1K kind) h ε c) L, (x, (fctWarpAlphaK kind) h ε c) ∈ concretePhaseDom (pbellMinK kind) ε c
  hKV_small : (pbKVK kind) * c ^ (-(1 / 2 : ℝ)) ≤ 0.001
  hV0_small : (pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ)) ≤ 0.001
  hcd_V : ContDiffOn ℝ 10 ((concreteInnerVK kind) K4 ε c L ((fctWarpAlphaK kind) h ε c)) Yint
  hjets_V : FctVJets (pbKVK kind) c ((concreteInnerVK kind) K4 ε c L ((fctWarpAlphaK kind) h ε c))
  hbd_V : ∀ y ∈ Yint, 0 ≤ (concreteInnerVK kind) K4 ε c L ((fctWarpAlphaK kind) h ε c) y ∧
    (concreteInnerVK kind) K4 ε c L ((fctWarpAlphaK kind) h ε c) y ≤ 1.1
  heq_V : ∀ y ∈ Icc (0 : ℝ) 3.5, (concreteInnerVK kind) K4 ε c L ((fctWarpAlphaK kind) h ε c) y =
    ((concreteBoxSK kind) K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), (fctWarpAlphaK kind) h ε c), y)
  hv_lo : 100 ≤ -(winUhatK kind) K4 ε c ((fctWarpAlphaK kind) h ε c) L
  hv_hi : -(winUhatK kind) K4 ε c ((fctWarpAlphaK kind) h ε c) L ≤ 1.67 * c ^ (1 / 6 : ℝ)
  hv_comp : (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L ≤
      -(winUhatK kind) K4 ε c ((fctWarpAlphaK kind) h ε c) L ∧
    -(winUhatK kind) K4 ε c ((fctWarpAlphaK kind) h ε c) L ≤
      2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L
  hT_cut : ∀ u ∈ Icc (0 : ℝ) (2.1 * Real.sqrt (-(winUhatK kind) K4 ε c ((fctWarpAlphaK kind) h ε c) L)),
    fctInnerT c ((concreteInnerVK kind) K4 ε c L ((fctWarpAlphaK kind) h ε c)) u ≤ 1.84 * c ^ (-(1 / 4 : ℝ))
  hb_comp : 0.7 * L ^ (1 / 2 : ℝ) ≤
      Real.sqrt (fctAtil ((concretePhiTildeK kind) K4 ε c) (concreteTau0 ε c ((concreteBoxSK kind) K4 ε c))
        (L, (fctWarpAlphaK kind) h ε c)) ∧
    Real.sqrt (fctAtil ((concretePhiTildeK kind) K4 ε c) (concreteTau0 ε c ((concreteBoxSK kind) K4 ε c))
        (L, (fctWarpAlphaK kind) h ε c)) ≤ 1.6 * L ^ (1 / 2 : ℝ)

/-- The star mid-band geometry: the case `kind = .star` of `MidBandGeomK` (definitionally). -/
abbrev MidBandGeom {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c L Sw : ℝ) : Prop :=
  MidBandGeomK StripKernelChoice.star h ε c L Sw

private lemma physDelta_le_pi_sq_div_12 {c : ℝ} (hc0 : 0 < c) :
    physDelta c ≤ π ^ 2 / 12 * c ^ (-(1 / 2 : ℝ)) := by
  have h1 : physDelta c ≤ π ^ 2 / 12 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    unfold physDelta; exact hankelEdgeM_le_sq (Real.rpow_pos_of_pos hc0 _).le
  have hsq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  rwa [hsq] at h1

private lemma tauStar_lt_107' : τs < 1.07 := by
  have h3 : τs ^ 3 = 12 / π ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hpi : (9.85 : ℝ) < π ^ 2 := by have := Real.pi_gt_d2; nlinarith
  have h12 : (12 : ℝ) / π ^ 2 < 1.07 ^ 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  by_contra hle; push Not at hle
  have : (1.07 : ℝ) ^ 3 ≤ τs ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
  linarith [h3, h12]

private lemma clampY_mem_Yint_of_Yint' {y : ℝ} (hy : y ∈ Yint) : clampY y ∈ Yint := by
  rcases le_or_gt y 3.5 with hle | hgt
  · rw [clampY_eq_self hle]; exact hy
  · exact clampY_mem_Yint ⟨by linarith only [hgt], by linarith only [hy.2]⟩

private lemma concreteV_one_ptK (kind : StripKernelChoice) {K4 ε c α L : ℝ} (hε : kindEps kind ε) (hc10000 : 10000 ≤ c)
    (hτ_lim : c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind) (hK4t : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1)
    (hK4 : 1 ≤ K4) (hα : |α| ≤ c ^ (-(1 / 2 : ℝ)))
    (hV0_small : pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hell_lo : 0 ≤ concreteEll1 ε c L) (hell_hi : concreteEll1 ε c L < 2.55) :
    ContDiffOn ℝ 10 (concreteInnerVK kind K4 ε c L α) Yint ∧
    FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α) ∧
    (∀ y ∈ Yint, 0 ≤ concreteInnerVK kind K4 ε c L α y ∧ concreteInnerVK kind K4 ε c L α y ≤ 1.1) ∧
    (∀ y ∈ Icc (0 : ℝ) 3.5, concreteInnerVK kind K4 ε c L α y =
      (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), y)) := by
  have hc0 : 0 < c := by linarith only [hc10000]
  have hvalid : concreteBoxValidK kind K4 ε c := ⟨hK4, hε, hc0, hτ_lim, hK4t⟩
  set S := concreteBoxSK kind K4 ε c
  obtain ⟨_, _, _, hSΩ, _, _, hSε, hScV, _, _⟩ := concreteBox_specK kind hvalid
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hα_om : |α| < 2 * τ₁ ^ 2 := by
    rw [hτ₁_sq]; linarith only [hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
  have hO : IsOpen (S.Ω ×ˢ Yint) := S.hΩ.prod isOpen_Ioo
  have hV_sub_jc : JC 16 (S.Ω ×ˢ Yint) (fun y => S.V y - τs) (pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ))) := by
    refine (S.out.2.2.2.2.2.2.2.2.2.1.congr ?_).mono (le_of_eq ?_)
    · intro y _; simp only [ChartSetup.V, ChartSetup.D, tauStar_eq_dStar_inv]
    · rw [hScV, hSε, hτ₁_sq]; ring
  have hV_cd : ContDiffOn ℝ 16 S.V (S.Ω ×ˢ Yint) := by
    have heq : S.V = fun y => (S.V y - τs) + τs := funext fun y => by ring
    rw [heq]; exact hV_sub_jc.1.add contDiffOn_const
  have hUd_Yint : UniqueDiffOn ℝ Yint := isOpen_Ioo.uniqueDiffOn
  set q : ℝ × ℝ × ℝ := (concreteEll1 ε c L, 1, α)
  have hqΩ : q ∈ S.Ω := by
    rw [hSΩ]
    exact ⟨⟨by linarith only [hell_lo], by linarith only [hell_hi]⟩, ⟨by norm_num, by norm_num⟩, abs_lt.mp hα_om⟩
  have hV_slice_jc : JC 16 Yint (fun y => S.V (q, y) - τs)
      (((Nat.factorial 16 : ℝ) * (pbcVK kind * pbC0K kind)) * c ^ (-(1 / 2 : ℝ))) := by
    have hK_nn : 0 ≤ pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) :=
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
  have hnn : 0 ≤ (Nat.factorial 16 : ℝ) * (pbcVK kind * pbC0K kind) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pbcV_nonnegK kind) (pbC0_nonnegK kind))
  have hV_jets_ex :=
    fctVJets_of_chartV.choose_spec.2 (c := c) (K₀ := (Nat.factorial 16 : ℝ) * (pbcVK kind * pbC0K kind)) hc0 hnn hV_slice_jc
  have hcd : ContDiffOn ℝ 10 (concreteInnerVK kind K4 ε c L α) Yint := by
    have hpair : ContDiffOn ℝ 10 (fun y => (q, clampY y)) Yint :=
      contDiffOn_const.prodMk (clampY_contDiff.of_le (by norm_num)).contDiffOn
    exact (hV_cd.of_le (by norm_num)).comp hpair fun y hy => ⟨hqΩ, clampY_mem_Yint_of_Yint' hy⟩
  have hbd : ∀ y ∈ Yint, 0 ≤ concreteInnerVK kind K4 ε c L α y ∧ concreteInnerVK kind K4 ε c L α y ≤ 1.1 := fun y hy => by
    have hsub := hV_sub_jc.2 0 (by norm_num) (q, clampY y) ⟨hqΩ, clampY_mem_Yint_of_Yint' hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hsub
    have hsub2 : |S.V (q, clampY y) - τs| ≤ 0.001 := hsub.trans hV0_small
    have hab := abs_le.mp hsub2
    have h106 : (1.06 : ℝ) ≤ τs := warpTauStar_ge
    change 0 ≤ S.V (q, clampY y) ∧ S.V (q, clampY y) ≤ 1.1
    exact ⟨by linarith only [hab.1, h106], by linarith only [hab.2, tauStar_lt_107']⟩
  exact ⟨hcd, hV_jets_ex.1, hbd, hV_jets_ex.2⟩

private lemma fctWarpL1_le_eightK (kind : StripKernelChoice) {K4 : ℝ} (_hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK kind K4) :
    ∃ c₀ : ℝ, 100 ≤ c₀ ∧ ∀ {ε c : ℝ}, kindEps kind ε → c₀ ≤ c →
      0 < fctWarpL1K kind h ε c ∧ fctWarpL1K kind h ε c ≤ 8 * c ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨Cz, cz, hzw⟩ := fctWarpZeroK_of_solve kind h
  let Kk : ℝ := |ctKappa 1| + |ctKappa (-1)|
  let Kd : ℝ := |ctD2star 1| + |ctD2star (-1)|
  let K_rem : ℝ := π ^ 2 * (|Cz| + Kk + |ctC1Langer| + Kd)
  have hKrem0 : 0 ≤ K_rem := by positivity
  have hceCs_15 : ceCs ≤ 3 / 2 := by
    have hpi : π ^ 2 < 9.9 := by have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith
    have h1 : ceCs ^ 3 = π ^ 2 / 3 := by
      unfold ceCs; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    by_contra hgt; push Not at hgt
    have : (3 / 2 : ℝ) ^ 3 < ceCs ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith [h1, hpi]
  have ha1_235 : |airyZero 1| < 2.35 := by
    have h1 := airyZero_one
    rw [abs_of_neg (by linarith [h1.2])]
    linarith [h1.1]
  have hπa_4 : π ^ 2 * airyOrderCoeff < 4 := by
    have heq : π ^ 2 * airyOrderCoeff = ceCs * |airyZero 1| := by
      unfold airyOrderCoeff
      have hpr : ceCs * hankelBeta1 = π ^ 2 := by
        have hpos1 : 0 ≤ ceCs * hankelBeta1 := mul_nonneg ceCs_pos.le hankelBeta1_pos.le
        have hpos2 : 0 ≤ π ^ 2 := by positivity
        have h1 : ceCs ^ 3 = π ^ 2 / 3 := by
          unfold ceCs; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have h2 : hankelBeta1 ^ 3 = 3 * π ^ 4 := by
          unfold hankelBeta1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num, Real.rpow_two, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          ring
        have hcb : (ceCs * hankelBeta1) ^ 3 = (π ^ 2) ^ 3 := by
          rw [mul_pow, h1, h2]; ring
        exact (pow_left_inj₀ hpos1 hpos2 (by norm_num : 3 ≠ 0)).mp hcb
      calc π ^ 2 * (|airyZero 1| / hankelBeta1) = (ceCs * hankelBeta1) * (|airyZero 1| / hankelBeta1) := by rw [hpr]
        _ = ceCs * |airyZero 1| := by field_simp [hankelBeta1_pos.ne']
    rw [heq]; nlinarith [ceCs_pos, ha1_235, hceCs_15]
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (100 : ℝ) ≤ c ∧ cz ≤ c ∧
      K_rem * c ^ (-(1 / 3 : ℝ)) ≤ π ^ 2 * airyOrderCoeff / 2 ∧
      π ^ 2 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)) ≤ 1 / 2 := by
    have hAi := airyOrderCoeff_pos
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and ?_ ?_))
    · have ht : Tendsto (fun c : ℝ => K_rem * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K_rem
      exact ht.eventually (Iic_mem_nhds (by have := Real.pi_pos; positivity))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul
        (π ^ 2 * airyOrderCoeff) |>.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 100 c₀, le_max_left _ _, fun {ε c} hε hc => ?_⟩
  obtain ⟨hc100, hcz, hKrem_bd, _⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc100]
  have hc1 : 1 ≤ c := by linarith only [hc100]
  have hzw_c := hzw ε c hε hcz
  have hmul : ∀ r : ℝ, c⁻¹ * c ^ r = c ^ (r - 1) := fun r => by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; ring_nf
  have e1 : c⁻¹ * c ^ (1 / 3 : ℝ) = c ^ (-(2 / 3 : ℝ)) := by rw [hmul]; norm_num
  have hεpm : ε = 1 ∨ ε = -1 := kindEps_disj kind hε
  have hk : |ctKappa ε| ≤ Kk := by rcases hεpm with rfl | rfl <;> simp [Kk]
  have hd : |ctD2star ε| ≤ Kd := by rcases hεpm with rfl | rfl <;> simp [Kd]
  have hy : π ^ 2 * fctWarpT1K kind h ε c / c - 1 = π ^ 2 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)) +
      (π ^ 2 * c⁻¹ * (fctWarpT1K kind h ε c - ctDelta5 ε c) +
        π ^ 2 * (ctKappa ε * c⁻¹ + ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ))) +
          ctD2star ε * (c⁻¹ * c ^ (-(2 / 3 : ℝ))))) := by
    unfold ctDelta5; rw [← e1]; field_simp; ring
  have hc13_1 : c⁻¹ * c ^ (-(1 / 3 : ℝ)) ≤ c⁻¹ :=
    mul_le_of_le_one_right (inv_nonneg.mpr hc0.le) (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))
  have hc23_1 : c⁻¹ * c ^ (-(2 / 3 : ℝ)) ≤ c⁻¹ :=
    mul_le_of_le_one_right (inv_nonneg.mpr hc0.le) (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))
  have hrem : |π ^ 2 * c⁻¹ * (fctWarpT1K kind h ε c - ctDelta5 ε c) +
      π ^ 2 * (ctKappa ε * c⁻¹ + ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ))) +
        ctD2star ε * (c⁻¹ * c ^ (-(2 / 3 : ℝ))))| ≤ K_rem * c⁻¹ := by
    have ht1 : |π ^ 2 * c⁻¹ * (fctWarpT1K kind h ε c - ctDelta5 ε c)| ≤ π ^ 2 * |Cz| * c⁻¹ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc π ^ 2 * c⁻¹ * |fctWarpT1K kind h ε c - ctDelta5 ε c| ≤ π ^ 2 * c⁻¹ * (Cz * c⁻¹) :=
            mul_le_mul_of_nonneg_left hzw_c.1 (by positivity)
        _ ≤ π ^ 2 * c⁻¹ * (|Cz| * 1) := by gcongr; exact le_abs_self _; exact inv_le_one_of_one_le₀ hc1
        _ = π ^ 2 * |Cz| * c⁻¹ := by ring
    have ht2 : |π ^ 2 * (ctKappa ε * c⁻¹ + ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ))) +
        ctD2star ε * (c⁻¹ * c ^ (-(2 / 3 : ℝ))))| ≤ π ^ 2 * (Kk + |ctC1Langer| + Kd) * c⁻¹ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ π ^ 2), mul_assoc (π ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri1 : |ctKappa ε * c⁻¹ + ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ)))| ≤
          |ctKappa ε * c⁻¹| + |ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ)))| := abs_add_le _ _
      have htri2 : |ctKappa ε * c⁻¹ + ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ))) + ctD2star ε * (c⁻¹ * c ^ (-(2 / 3 : ℝ)))| ≤
          |ctKappa ε * c⁻¹ + ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ)))| + |ctD2star ε * (c⁻¹ * c ^ (-(2 / 3 : ℝ)))| :=
        abs_add_le _ _
      calc |ctKappa ε * c⁻¹ + ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ))) + ctD2star ε * (c⁻¹ * c ^ (-(2 / 3 : ℝ)))|
          ≤ |ctKappa ε * c⁻¹| + |ctC1Langer * (c⁻¹ * c ^ (-(1 / 3 : ℝ)))| + |ctD2star ε * (c⁻¹ * c ^ (-(2 / 3 : ℝ)))| := by
            linarith only [htri1, htri2]
        _ ≤ Kk * c⁻¹ + |ctC1Langer| * c⁻¹ + Kd * c⁻¹ := by
            simp only [abs_mul, abs_of_pos (inv_pos.mpr hc0), abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
            gcongr
        _ = (Kk + |ctC1Langer| + Kd) * c⁻¹ := by ring
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [K_rem]; ring))
  have hc_13_23 : c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c⁻¹ := by
    rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
  have hrem_bd : K_rem * c⁻¹ ≤ π ^ 2 * airyOrderCoeff / 2 * c ^ (-(2 / 3 : ℝ)) := by
    rw [← hc_13_23, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKrem_bd (by positivity)
  set y : ℝ := π ^ 2 * fctWarpT1K kind h ε c / c - 1
  have hy_lo : π ^ 2 * airyOrderCoeff / 2 * c ^ (-(2 / 3 : ℝ)) ≤ y := by
    have := (abs_le.mp hrem).1; linarith only [hy, this, hrem_bd]
  have hy_hi : y ≤ 2 * (π ^ 2 * airyOrderCoeff) * c ^ (-(2 / 3 : ℝ)) := by
    have h1 := (abs_le.mp hrem).2
    have hhalf : π ^ 2 * airyOrderCoeff / 2 * c ^ (-(2 / 3 : ℝ)) =
        (1 / 2 : ℝ) * (π ^ 2 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ))) := by ring
    have htwo : 2 * (π ^ 2 * airyOrderCoeff) * c ^ (-(2 / 3 : ℝ)) =
        2 * (π ^ 2 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ))) := by ring
    have hnn : 0 ≤ π ^ 2 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)) := by
      have := Real.pi_pos; have := airyOrderCoeff_pos; positivity
    linarith only [hy, h1, hrem_bd, hhalf, htwo, hnn]
  have hAi := airyOrderCoeff_pos
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have h1y : 0 < 1 + y := by linarith only [hy_pos]
  have hL1_eq : fctWarpL1K kind h ε c = Real.log (1 + y) := by
    rw [show 1 + y = Real.exp (fctWarpL1K kind h ε c) by
      dsimp only [y]; unfold fctWarpT1K fctWarpL1K; field_simp [hc0.ne', Real.pi_ne_zero]; ring, Real.log_exp]
  refine ⟨?_, ?_⟩
  · rw [hL1_eq]; exact Real.log_pos (by linarith only [hy_pos])
  · rw [hL1_eq]
    have hlog_le : Real.log (1 + y) ≤ y := by
      have := Real.log_le_sub_one_of_pos h1y; linarith only [this]
    calc Real.log (1 + y) ≤ y := hlog_le
      _ ≤ 2 * (π ^ 2 * airyOrderCoeff) * c ^ (-(2 / 3 : ℝ)) := hy_hi
      _ ≤ 2 * 4 * c ^ (-(2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπa_4.le (by norm_num)) (by positivity)
      _ = 8 * c ^ (-(2 / 3 : ℝ)) := by ring

/-- Kind-indexed geometry and `V`/`T`/phase properties on the middle band `Sw c^{-2/3} ≤ L ≤ 3 δ_L` (`900 ≤ Sw`). -/
lemma mid_band_geom_propsK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) {Sw : ℝ} (hSw : 900 ≤ Sw) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      kindEps kind ε → c₀ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * physDelta c →
      MidBandGeomK kind h ε c L Sw := by
  obtain ⟨Cz, c_zw, hzw⟩ := fctWarpZeroK_of_solve kind h
  obtain ⟨KL, cL, _, _⟩ := FctSym.physL1_leK kind (fctWarpT1K kind h) ⟨Cz, c_zw, fun ε c hε hc => (hzw ε c hε hc).1⟩
  let SwL1 : ℝ := max (max KL 8) 1
  obtain ⟨M_u, c_wg, _, _, hwg⟩ := win_window_geom_propsK kind hK4 h (show (1 : ℝ) ≤ SwL1 by simp [SwL1])
  obtain ⟨c_L1, _, hL1_8⟩ := fctWarpL1_le_eightK kind hK4 h
  let Mθ : ℝ := max (|ctTheta1 1|) (|ctTheta1 (-1)|)
  have hMθ0 : 0 ≤ Mθ := by positivity
  have h3pi : 3 * (π ^ 2 / 12) ≤ 2.468 := by
    have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧ c_wg ≤ c ∧ c_zw ≤ c ∧ cL ≤ c ∧ c_L1 ≤ c ∧
      c ^ (-(1 / 4 : ℝ)) ≤ 1 / 8 ∧
      pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 ∧
      pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 ∧
      Mθ * c ^ (-(1 / 2 : ℝ)) ≤ 0.05 ∧
      c ^ (-(7 / 6 : ℝ)) ≤ 1 ∧
      c ^ (-(1 / 6 : ℝ)) ≤ 0.001 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
        (Eventually.and (eventually_ge_atTop _) (Eventually.and ?_ (Eventually.and ?_
          (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))))))))
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbKVK kind)
        |>.eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbcVK kind * pbC0K kind)
        |>.eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul Mθ
        |>.eventually (Iic_mem_nhds (by norm_num))
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 6)).eventually (Iic_mem_nhds zero_lt_one)
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 15000 c₀, le_max_left _ _, fun {ε c L} hε hc hL_Sw hL_3δ => ?_⟩
  obtain ⟨hc15, hcwg, hczw, hcL, hcL1, hτ1_14, hKV_sm, hV0_sm, hMθ_sm, hc76_1, hc16_sm⟩ :=
    hc₀ c ((le_max_right _ _).trans hc)
  set L1 := fctWarpL1K kind h ε c
  set α := fctWarpAlphaK kind h ε c
  have hL1_8' := hL1_8 hε hcL1
  have hL1_sw1 : L1 ≤ SwL1 * c ^ (-(2 / 3 : ℝ)) := by
    have : (8 : ℝ) ≤ SwL1 := (le_max_right KL 8).trans (le_max_left _ _)
    have hc23 : 0 ≤ c ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by linarith only [hc15]) _
    calc L1 ≤ 8 * c ^ (-(2 / 3 : ℝ)) := hL1_8'.2
      _ ≤ SwL1 * c ^ (-(2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right this hc23
  have hg1 := hwg hε hcwg le_rfl hL1_sw1
  have hc0 : 0 < c := hg1.hc0
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hc23_pos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hL1_lt : L1 < L := by
    have h8_900 : (8 : ℝ) < Sw := by linarith only [hSw]
    calc L1 ≤ 8 * c ^ (-(2 / 3 : ℝ)) := hL1_8'.2
      _ < Sw * c ^ (-(2 / 3 : ℝ)) := by gcongr
      _ ≤ L := hL_Sw
  have hL1_le : L1 ≤ L := hL1_lt.le
  have hL_frac : L / 2 ≤ L - L1 := by
    have h8 : 8 * c ^ (-(2 / 3 : ℝ)) ≤ Sw * c ^ (-(2 / 3 : ℝ)) / 2 := by
      have : (8 : ℝ) ≤ Sw / 2 := by linarith only [hSw]
      calc 8 * c ^ (-(2 / 3 : ℝ)) ≤ (Sw / 2) * c ^ (-(2 / 3 : ℝ)) := by gcongr
        _ = Sw * c ^ (-(2 / 3 : ℝ)) / 2 := by ring
    linarith only [hL1_8'.2, h8, hL_Sw]
  have hL_ub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := by
    have h1 := hL_3δ.trans (mul_le_mul_of_nonneg_left (physDelta_le_pi_sq_div_12 hc0) (by norm_num))
    calc L ≤ 3 * (π ^ 2 / 12 * c ^ (-(1 / 2 : ℝ))) := h1
      _ = 3 * (π ^ 2 / 12) * c ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := by gcongr
  have hεpm : ε = 1 ∨ ε = -1 := kindEps_disj kind hε
  have hθ_bd : |ctTheta1 ε| ≤ Mθ := by
    rcases hεpm with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hτ2_eq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hc12_pos : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hc_div_eq : ctTheta1 ε / c / c ^ (-(1 / 2 : ℝ)) = ctTheta1 ε * c ^ (-(1 / 2 : ℝ)) := by
    have hc12 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c⁻¹ := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hc12]
    field_simp [hc12_pos.ne']
  have hell_L_ub : concreteEll1 ε c L < 2.54 := by
    unfold concreteEll1
    rw [hτ2_eq, sub_div, hc_div_eq]
    have hL_div : L / c ^ (-(1 / 2 : ℝ)) ≤ 2.468 := (div_le_iff₀ hc12_pos).mpr hL_ub
    have hθ_ab : -ctTheta1 ε * c ^ (-(1 / 2 : ℝ)) ≤ 0.05 := by
      have hθ_ab' : |ctTheta1 ε * c ^ (-(1 / 2 : ℝ))| ≤ 0.05 := by
        rw [abs_mul, abs_of_pos hc12_pos]; exact (mul_le_mul_of_nonneg_right hθ_bd hc12_pos.le).trans hMθ_sm
      have := (abs_le.mp hθ_ab').1
      linarith only [this]
    linarith only [hL_div, hθ_ab]
  have hell_L1_lo : pbellMinK kind * c ^ (-(1 / 2 : ℝ)) < concreteEll1 ε c L1 := by
    simpa [concretePhaseDom] using (hg1.hdom_all L1 (left_mem_Icc.mpr le_rfl)).1
  have hell_mono : concreteEll1 ε c L1 ≤ concreteEll1 ε c L := by
    unfold concreteEll1; exact div_le_div_of_nonneg_right (sub_le_sub_right hL1_le _) (sq_nonneg _)
  have hell_L1_hi : concreteEll1 ε c L1 < 2.54 := lt_of_le_of_lt hell_mono hell_L_ub
  have hell_L_lo : pbellMinK kind * c ^ (-(1 / 2 : ℝ)) < concreteEll1 ε c L := lt_of_lt_of_le hell_L1_lo hell_mono
  have hdom_all : ∀ x ∈ Icc L1 L, (x, α) ∈ concretePhaseDom (pbellMinK kind) ε c := fun x hx => by
    have hx_m : concreteEll1 ε c L1 ≤ concreteEll1 ε c x ∧ concreteEll1 ε c x ≤ concreteEll1 ε c L := by
      unfold concreteEll1
      exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right hx.1 _) (sq_nonneg _),
        div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) (sq_nonneg _)⟩
    refine ⟨lt_of_lt_of_le hell_L1_lo hx_m.1, lt_of_le_of_lt hx_m.2 (by linarith only [hell_L_ub]), ?_⟩
    exact lt_of_le_of_lt hg1.hα (by linarith only [hc12_pos])
  have hV_pt := concreteV_one_ptK kind hε (by linarith only [hc15]) hg1.hτD hg1.hK4τ hK4 hg1.hα hV0_sm
    (lt_of_le_of_lt (mul_nonneg (pbellMin_posK kind).le hc12_pos.le) hell_L_lo).le
    (by linarith only [hell_L_ub])
  have hvalid : concreteBoxValidK kind K4 ε c := ⟨hK4, hε, hc0, hg1.hτD, hg1.hK4τ⟩
  set S := concreteBoxSK kind K4 ε c
  obtain ⟨_, _, _, hSΩ, _, _, _, _, hPB, hspec⟩ := concreteBox_specK kind hvalid
  let fA : ℝ → ℝ := fun x => fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (x, α)
  have hfA_deriv : ∀ x ∈ Icc L1 L, HasDerivAt fA (S.V ((concreteEll1 ε c x, (1 : ℝ), α),
      S.A (concreteEll1 ε c x, (1 : ℝ), α))) x := fun x hx => by
    have hp := hdom_all x hx
    have hfd := ((hPB.atil_contDiffAt hp).differentiableAt (by simp)).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ => (t, α)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x α)
    exact (hfd.comp_hasDerivAt x hcurve).congr_deriv (hspec (x, α) hp).2.2.2.1
  have hS_V_bds : ∀ x ∈ Icc L1 L, (100 / 95 : ℝ) ≤ S.V ((concreteEll1 ε c x, 1, α),
      S.A (concreteEll1 ε c x, 1, α)) ∧
      S.V ((concreteEll1 ε c x, 1, α), S.A (concreteEll1 ε c x, 1, α)) ≤ 100 / 92 ∧
      |S.V ((concreteEll1 ε c x, 1, α), S.A (concreteEll1 ε c x, 1, α)) - τs| ≤ 0.001 := fun x hx => by
    have hp := hdom_all x hx
    have hqΩ : (concreteEll1 ε c x, (1 : ℝ), α) ∈ S.Ω := by
      rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le hp
    have hD := S.D_bounds (q := ((concreteEll1 ε c x, (1 : ℝ), α),
        S.Z ((concreteEll1 ε c x, (1 : ℝ), α), S.A (concreteEll1 ε c x, (1 : ℝ), α))))
      ⟨hqΩ, S.Z_mem ⟨hqΩ, S.A_mem hqΩ⟩⟩
    have hV_eq : S.V ((concreteEll1 ε c x, 1, α), S.A (concreteEll1 ε c x, 1, α)) =
        (S.D ((concreteEll1 ε c x, 1, α), S.Z ((concreteEll1 ε c x, 1, α), S.A (concreteEll1 ε c x, 1, α))))⁻¹ := rfl
    have hlo : (100 / 95 : ℝ) ≤ S.V ((concreteEll1 ε c x, 1, α), S.A (concreteEll1 ε c x, 1, α)) := by
      rw [hV_eq]; rw [show (100 / 95 : ℝ) = (95 / 100)⁻¹ by norm_num]
      exact inv_anti₀ (by linarith only [hD.1]) hD.2
    have hhi : S.V ((concreteEll1 ε c x, 1, α), S.A (concreteEll1 ε c x, 1, α)) ≤ 100 / 92 := by
      rw [hV_eq]; rw [show (100 / 92 : ℝ) = (92 / 100)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hD.1
    have hdev : |S.V ((concreteEll1 ε c x, 1, α), S.A (concreteEll1 ε c x, 1, α)) - τs| ≤ 0.001 := by
      have hs := S.out.2.2.2.2.2.2.2.2.2.1.2 0 (by norm_num)
        ((concreteEll1 ε c x, (1 : ℝ), α), S.A (concreteEll1 ε c x, (1 : ℝ), α))
        ⟨hqΩ, by have := S.A_mem hqΩ; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hs
      have hScε : S.cV * S.ε ≤ 0.001 := by
        obtain ⟨_, _, _, _, _, _, hSε, hScV, _, _⟩ := concreteBox_specK kind hvalid
        rw [hScV, hSε, hτ2_eq]; linarith only [hV0_sm]
      simpa only [ChartSetup.V, ChartSetup.D, tauStar_eq_dStar_inv] using hs.trans hScε
    exact ⟨hlo, hhi, hdev⟩
  have hfA_cont : ContinuousOn fA (Icc L1 L) := fun x hx =>
    (hfA_deriv x hx).continuousAt.continuousWithinAt
  have hfA_diff : DifferentiableOn ℝ fA (interior (Icc L1 L)) := by
    rw [interior_Icc]
    exact fun x hx => (hfA_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  have hmvt_lo : (100 / 95 : ℝ) * (L - L1) ≤ fA L - fA L1 :=
    (convex_Icc L1 L).mul_sub_le_image_sub_of_le_deriv hfA_cont hfA_diff
      (fun x hx => by
        rw [interior_Icc] at hx
        have hxm : x ∈ Icc L1 L := ⟨hx.1.le, hx.2.le⟩
        rw [(hfA_deriv x hxm).deriv]; exact (hS_V_bds x hxm).1)
      L1 (left_mem_Icc.mpr hL1_le) L (right_mem_Icc.mpr hL1_le) hL1_le
  have hmvt_hi_92 : fA L - fA L1 ≤ (100 / 92 : ℝ) * (L - L1) :=
    (convex_Icc L1 L).image_sub_le_mul_sub_of_deriv_le hfA_cont hfA_diff
      (fun x hx => by
        rw [interior_Icc] at hx
        have hxm : x ∈ Icc L1 L := ⟨hx.1.le, hx.2.le⟩
        rw [(hfA_deriv x hxm).deriv]; exact (hS_V_bds x hxm).2.1)
      L1 (left_mem_Icc.mpr hL1_le) L (right_mem_Icc.mpr hL1_le) hL1_le
  have hmvt_hi : fA L - fA L1 ≤ (τs + 0.001) * (L - L1) :=
    (convex_Icc L1 L).image_sub_le_mul_sub_of_deriv_le hfA_cont hfA_diff
      (fun x hx => by
        rw [interior_Icc] at hx
        have hxm : x ∈ Icc L1 L := ⟨hx.1.le, hx.2.le⟩
        rw [(hfA_deriv x hxm).deriv]
        linarith only [(abs_le.mp (hS_V_bds x hxm).2.2).2])
      L1 (left_mem_Icc.mpr hL1_le) L (right_mem_Icc.mpr hL1_le) hL1_le
  set v := -winUhatK kind K4 ε c α L
  set v1 := -winUhatK kind K4 ε c α L1
  have hv_def : v = fctKappa c * fA L := by dsimp only [v, fA]; unfold winUhatK; ring
  have hv1_def : v1 = fctKappa c * fA L1 := by dsimp only [v1, fA, α, L1]; unfold winUhatK; ring
  have hv1_bds : 1 ≤ v1 ∧ v1 ≤ 3.4 := by
    have ha := hg1.hû1_a1
    have hzr := airyZero_one
    have : |v1 + airyZero 1| ≤ 1 := by
      have hwin : v1 + airyZero 1 = -(winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) (fctWarpL1K kind h ε c) - airyZero 1) := by
        dsimp only [v1, α, L1]; ring
      rw [hwin, abs_neg]; exact ha
    rw [abs_le] at this
    exact ⟨by linarith only [this.1, hzr.2], by linarith only [this.2, hzr.1]⟩
  have hκ_pos : 0 < fctKappa c := fctKappa_pos hc0
  have h2neg23_lo : (0.629 : ℝ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have h3 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt; push Not at hlt
    have : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 < 0.629 ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.rpow_pos_of_pos (by norm_num) _).le (by norm_num)
    norm_num at this; linarith [h3]
  have h2neg23_hi : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 0.63 := fctB2_two_rpow_neg23_le
  have hκ_mul_c23 : fctKappa c * c ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    unfold fctKappa
    rw [mul_assoc, ← Real.rpow_add hc0, add_neg_cancel, Real.rpow_zero, mul_one]
  have hv_diff_lo : (100 / 95 : ℝ) * fctKappa c * (L - L1) ≤ v - v1 := by
    calc (100 / 95 : ℝ) * fctKappa c * (L - L1) = fctKappa c * ((100 / 95 : ℝ) * (L - L1)) := by ring
      _ ≤ fctKappa c * (fA L - fA L1) := mul_le_mul_of_nonneg_left hmvt_lo hκ_pos.le
      _ = v - v1 := by rw [hv_def, hv1_def, ← mul_sub]
  have hv_lo : 100 ≤ v := by
    have hLdiff_lo : 892 * c ^ (-(2 / 3 : ℝ)) ≤ L - L1 := by
      have : Sw * c ^ (-(2 / 3 : ℝ)) - 8 * c ^ (-(2 / 3 : ℝ)) ≤ L - L1 := by linarith only [hL_Sw, hL1_8'.2]
      have h892 : (892 : ℝ) ≤ Sw - 8 := by linarith only [hSw]
      calc 892 * c ^ (-(2 / 3 : ℝ)) ≤ (Sw - 8) * c ^ (-(2 / 3 : ℝ)) := by gcongr
        _ = Sw * c ^ (-(2 / 3 : ℝ)) - 8 * c ^ (-(2 / 3 : ℝ)) := by ring
        _ ≤ L - L1 := this
    have hprod : (100 / 95 : ℝ) * 0.629 * 892 ≤ (100 / 95 : ℝ) * fctKappa c * (L - L1) := by
      calc (100 / 95 : ℝ) * 0.629 * 892 ≤ (100 / 95 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 892 := by gcongr
        _ = (100 / 95 : ℝ) * (fctKappa c * c ^ (-(2 / 3 : ℝ))) * 892 := by rw [hκ_mul_c23]
        _ = (100 / 95 : ℝ) * fctKappa c * (892 * c ^ (-(2 / 3 : ℝ))) := by ring
        _ ≤ (100 / 95 : ℝ) * fctKappa c * (L - L1) := by gcongr
    linarith only [hv_diff_lo, hprod, hv1_bds.1]
  have hL_c16 : c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hc0]; congr 1; norm_num
  have hv_hi : v ≤ 1.67 * c ^ (1 / 6 : ℝ) := by
    have hv_diff : v - v1 ≤ fctKappa c * (τs + 0.001) * (L - L1) := by
      rw [hv_def, hv1_def, ← mul_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmvt_hi hκ_pos.le
    have hLdiff_hi : L - L1 ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := by linarith only [hL_ub, hL1_8'.1]
    have hκτ : fctKappa c * (τs + 0.001) ≤ 0.6731 * c ^ (2 / 3 : ℝ) := by
      have hθ := fctB2_theta_bounds.2
      unfold fctKappa
      calc 2 ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (τs + 0.001)
          = (2 ^ (-(2 / 3 : ℝ)) * τs + 0.001 * 2 ^ (-(2 / 3 : ℝ))) * c ^ (2 / 3 : ℝ) := by ring
        _ ≤ (0.6724 + 0.001 * 0.63) * c ^ (2 / 3 : ℝ) := by gcongr
        _ = 0.67303 * c ^ (2 / 3 : ℝ) := by norm_num
        _ ≤ 0.6731 * c ^ (2 / 3 : ℝ) := by gcongr; norm_num
    have hc16_pos : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
    have h1_c16 : 3.4 ≤ 0.0034 * c ^ (1 / 6 : ℝ) := by
      have hinv : 1 ≤ 0.001 * c ^ (1 / 6 : ℝ) := by
        have hpr : c ^ (-(1 / 6 : ℝ)) * c ^ (1 / 6 : ℝ) = 1 := by
          rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero]
        calc (1 : ℝ) = c ^ (-(1 / 6 : ℝ)) * c ^ (1 / 6 : ℝ) := hpr.symm
          _ ≤ 0.001 * c ^ (1 / 6 : ℝ) := by gcongr
      linarith only [hinv]
    calc v = (v - v1) + v1 := by ring
      _ ≤ fctKappa c * (τs + 0.001) * (L - L1) + 3.4 := add_le_add hv_diff hv1_bds.2
      _ ≤ 0.6731 * c ^ (2 / 3 : ℝ) * (2.468 * c ^ (-(1 / 2 : ℝ))) + 0.0034 * c ^ (1 / 6 : ℝ) := by gcongr
      _ = (0.6731 * 2.468 + 0.0034) * c ^ (1 / 6 : ℝ) := by rw [← hL_c16]; ring
      _ ≤ 1.67 * c ^ (1 / 6 : ℝ) := by gcongr; norm_num
  have hv_comp : (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L ≤ v ∧
      v ≤ 2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by
    have hL0 : 0 < L := lt_of_lt_of_le hL1_8'.1 hL1_le
    have hκL_lo : (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L ≤ v - v1 := by
      calc (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L
          = (100 / 95 : ℝ) * fctKappa c * (L / 2) := by unfold fctKappa; ring
        _ ≤ (100 / 95 : ℝ) * fctKappa c * (L - L1) := by gcongr
        _ ≤ v - v1 := hv_diff_lo
    have hv_diff_hi : v - v1 ≤ (100 / 92 : ℝ) * fctKappa c * L := by
      calc v - v1 = fctKappa c * (fA L - fA L1) := by rw [hv_def, hv1_def, ← mul_sub]
        _ ≤ fctKappa c * ((100 / 92 : ℝ) * (L - L1)) := mul_le_mul_of_nonneg_left hmvt_hi_92 hκ_pos.le
        _ ≤ fctKappa c * ((100 / 92 : ℝ) * L) := by gcongr; linarith only [hL1_8'.1]
        _ = (100 / 92 : ℝ) * fctKappa c * L := by ring
    have hv1_half : v1 ≤ (100 / 92 : ℝ) * fctKappa c * L := by
      have hκ_lo_bd : (100 / 95 : ℝ) * fctKappa c * (L / 2) ≤ (100 / 92 : ℝ) * fctKappa c * L := by
        calc (100 / 95 : ℝ) * fctKappa c * (L / 2) ≤ (100 / 92 : ℝ) * fctKappa c * (L / 2) := by gcongr; norm_num
          _ ≤ (100 / 92 : ℝ) * fctKappa c * L := by gcongr; linarith only [hL0]
      have h50 : (50 : ℝ) ≤ (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 900 := by
        calc (50 : ℝ) ≤ (1 / 2 : ℝ) * (100 / 95) * 0.629 * 900 := by norm_num
          _ ≤ (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 900 := by gcongr
      have h50_bd : 50 ≤ (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by
        have h900L : 900 ≤ c ^ (2 / 3 : ℝ) * L := by
          have : 900 * c ^ (-(2 / 3 : ℝ)) ≤ L := by
            calc 900 * c ^ (-(2 / 3 : ℝ)) ≤ Sw * c ^ (-(2 / 3 : ℝ)) := by gcongr
              _ ≤ L := hL_Sw
          calc (900 : ℝ) = c ^ (2 / 3 : ℝ) * (900 * c ^ (-(2 / 3 : ℝ))) := by
                rw [← mul_assoc, mul_comm (c ^ (2 / 3 : ℝ)), mul_assoc, ← Real.rpow_add hc0, add_neg_cancel,
                  Real.rpow_zero, mul_one]
            _ ≤ c ^ (2 / 3 : ℝ) * L := by gcongr
        calc (50 : ℝ) ≤ (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 900 := h50
          _ ≤ (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * L) := by gcongr
          _ = _ := by ring
      have hv1_50 : v1 ≤ 50 := by linarith only [hv1_bds.2]
      calc v1 ≤ 50 := hv1_50
        _ ≤ (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := h50_bd
        _ = (100 / 95 : ℝ) * fctKappa c * (L / 2) := by unfold fctKappa; ring
        _ ≤ (100 / 92 : ℝ) * fctKappa c * L := hκ_lo_bd
    exact ⟨by linarith only [hκL_lo, hv1_bds.1], by
      have : v ≤ 2 * ((100 / 92 : ℝ) * fctKappa c * L) := by linarith only [hv_diff_hi, hv1_half]
      refine this.trans_eq ?_; unfold fctKappa; ring⟩
  have hT_cut : ∀ u ∈ Icc (0 : ℝ) (2.1 * Real.sqrt v),
      fctInnerT c (concreteInnerVK kind K4 ε c L α) u ≤ 1.84 * c ^ (-(1 / 4 : ℝ)) := fun u hu => by
    have hV_nonneg := (hV_pt.2.2.1 (fctInnerY c u) ?_).1
    · have hsv_bd : Real.sqrt v ≤ 1.3 * c ^ (1 / 12 : ℝ) := by
        have h1 : Real.sqrt v ≤ Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hv_hi
        have h2 : Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) = Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (c ^ (1 / 6 : ℝ)), ← Real.rpow_mul hc0.le]
          norm_num
        have h3 : Real.sqrt 1.67 ≤ 1.3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      have hu_uc : u ≤ fctUc c := by
        unfold fctUc
        calc u ≤ 2.1 * Real.sqrt v := hu.2
          _ ≤ 2.1 * (1.3 * c ^ (1 / 12 : ℝ)) := by gcongr
          _ = (2.1 * 1.3) * c ^ (1 / 12 : ℝ) := by ring
          _ ≤ 2.96 * c ^ (1 / 12 : ℝ) := by gcongr; norm_num
      have hVY_mem : fctInnerY c u ∈ Icc (0 : ℝ) 3.5 := fctInnerY_mem_35 hc1 ⟨hu.1, hu_uc⟩
      have hVY_abs : |concreteInnerVK kind K4 ε c L α (fctInnerY c u) - τs| ≤ 0.001 := by
        rw [hV_pt.2.2.2 _ hVY_mem]
        have hs := S.out.2.2.2.2.2.2.2.2.2.1.2 0 (by norm_num) ((concreteEll1 ε c L, (1 : ℝ), α), fctInnerY c u)
          ⟨by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le (hdom_all L (right_mem_Icc.mpr hL1_le)),
           ⟨by linarith only [hVY_mem.1], by linarith only [hVY_mem.2]⟩⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hs
        obtain ⟨_, _, _, _, _, _, hSε, hScV, _, _⟩ := concreteBox_specK kind hvalid
        have hScε : S.cV * S.ε ≤ 0.001 := by
          rw [hScV, hSε, hτ2_eq]; linarith only [hV0_sm]
        simpa only [ChartSetup.V, ChartSetup.D, tauStar_eq_dStar_inv] using hs.trans hScε
      have hVY_le : concreteInnerVK kind K4 ε c L α (fctInnerY c u) ≤ τs + 0.001 := by
        linarith only [(abs_le.mp hVY_abs).2]
      have hc_pow : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 12 : ℝ) = c ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      have h2V : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u) ≤ 0.6731 := by
        calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u)
            ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (τs + 0.001) := by gcongr
          _ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * τs + 0.001 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by ring
          _ ≤ 0.6724 + 0.001 * 0.63 := by gcongr; exact fctB2_theta_bounds.2
          _ ≤ 0.6731 := by norm_num
      have hu_bd : u ≤ 2.1 * (1.3 * c ^ (1 / 12 : ℝ)) :=
        hu.2.trans (mul_le_mul_of_nonneg_left hsv_bd (by norm_num))
      have hc13_u_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) * u := mul_nonneg (by positivity) hu.1
      have h_mul1 : c ^ (-(1 / 3 : ℝ)) * u ≤ c ^ (-(1 / 3 : ℝ)) * (2.1 * (1.3 * c ^ (1 / 12 : ℝ))) :=
        mul_le_mul_of_nonneg_left hu_bd (by positivity)
      have h_mul2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u) *
          (c ^ (-(1 / 3 : ℝ)) * u) ≤
          0.6731 * (c ^ (-(1 / 3 : ℝ)) * (2.1 * (1.3 * c ^ (1 / 12 : ℝ)))) :=
        mul_le_mul h2V h_mul1 hc13_u_nn (by norm_num)
      calc fctInnerT c (concreteInnerVK kind K4 ε c L α) u
          = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u)) *
              (c ^ (-(1 / 3 : ℝ)) * u) := by
            unfold fctInnerT fctInnerY; ring
        _ ≤ 0.6731 * (c ^ (-(1 / 3 : ℝ)) * (2.1 * (1.3 * c ^ (1 / 12 : ℝ)))) := h_mul2
        _ = (0.6731 * 2.1 * 1.3) * c ^ (-(1 / 4 : ℝ)) := by rw [← hc_pow]; ring
        _ ≤ 1.84 * c ^ (-(1 / 4 : ℝ)) := by gcongr; norm_num
    · have hsv_bd : Real.sqrt v ≤ 1.3 * c ^ (1 / 12 : ℝ) := by
        have h1 : Real.sqrt v ≤ Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hv_hi
        have h2 : Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) = Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (c ^ (1 / 6 : ℝ)), ← Real.rpow_mul hc0.le]
          norm_num
        have h3 : Real.sqrt 1.67 ≤ 1.3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      have hu_uc : u ≤ fctUc c := by
        unfold fctUc
        calc u ≤ 2.1 * Real.sqrt v := hu.2
          _ ≤ 2.1 * (1.3 * c ^ (1 / 12 : ℝ)) := by gcongr
          _ = (2.1 * 1.3) * c ^ (1 / 12 : ℝ) := by ring
          _ ≤ 2.96 * c ^ (1 / 12 : ℝ) := by gcongr; norm_num
      have h35 := fctInnerY_mem_35 hc1 ⟨hu.1, hu_uc⟩
      exact ⟨by linarith only [h35.1], by linarith only [h35.2]⟩
  have hb_comp : 0.7 * L ^ (1 / 2 : ℝ) ≤ Real.sqrt (fA L) ∧ Real.sqrt (fA L) ≤ 1.6 * L ^ (1 / 2 : ℝ) := by
    have hfA_nn : 0 ≤ fA L := (hPB.atil_pos (hdom_all L (right_mem_Icc.mpr hL1_le))).le
    have hL0 : 0 < L := lt_of_lt_of_le hL1_8'.1 hL1_le
    have hv_fA : fA L = (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * v := by
      rw [hv_def]; unfold fctKappa
      have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      have hc' : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero]
      calc fA L = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * fA L := by
            rw [h2, hc', one_mul, one_mul]
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * fA L) := by ring
    have hcancel : (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L) = L := by
      have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      have hc' : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero]
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L)
          = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * L := by ring
        _ = L := by rw [h2, hc', one_mul, one_mul]
    have hsq_lo : 0.49 * L ≤ fA L := by
      have h1 := mul_le_mul_of_nonneg_left hv_comp.1 (by positivity : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)))
      rw [← hv_fA] at h1
      have hfac : (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) *
          ((1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L) =
          ((1 / 2 : ℝ) * (100 / 95)) * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L)) := by ring
      calc 0.49 * L ≤ (1 / 2 * (100 / 95)) * L := by gcongr; norm_num
        _ = _ := by rw [hfac, hcancel]
        _ ≤ fA L := h1
    have hsq_hi : fA L ≤ 2.56 * L := by
      have h1 := mul_le_mul_of_nonneg_left hv_comp.2 (by positivity : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)))
      rw [← hv_fA] at h1
      have hfac : (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) *
          (2 * (100 / 92 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L) =
          (2 * (100 / 92 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L)) := by ring
      calc fA L ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) *
              (2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L) := h1
        _ = (2 * (100 / 92)) * L := by rw [hfac, hcancel]
        _ ≤ 2.56 * L := by gcongr; norm_num
    have hsqrt_L : Real.sqrt L = L ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
    refine ⟨?_, ?_⟩
    · rw [← hsqrt_L, show (0.7 : ℝ) * Real.sqrt L = Real.sqrt (0.49 * L) by
        rw [Real.sqrt_mul (by norm_num)]; congr 1; norm_num]
      exact Real.sqrt_le_sqrt hsq_lo
    · rw [← hsqrt_L, show (1.6 : ℝ) * Real.sqrt L = Real.sqrt (2.56 * L) by
        rw [Real.sqrt_mul (by norm_num)]; congr 1; norm_num]
      exact Real.sqrt_le_sqrt hsq_hi
  exact ⟨hc0, hc15, hg1.hτD_comp, hg1.hτD, hτ1_14, hg1.hK4τ, hg1.hα,
    hg1.hL1_c12.trans (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)),
    hL1_8'.2, hL1_8'.1, hL1_le, hL1_lt, hL_frac, hL_Sw, hL_3δ, hL_ub,
    ⟨hell_L1_lo, hell_L1_hi⟩, ⟨hell_L_lo, hell_L_ub⟩, hdom_all, hKV_sm, hV0_sm,
    hV_pt.1, hV_pt.2.1, hV_pt.2.2.1, hV_pt.2.2.2, hv_lo, hv_hi, hv_comp, hT_cut, hb_comp⟩

/-- Geometry and `V`/`T`/phase properties on the middle band `Sw c^{-2/3} ≤ L ≤ 3 δ_L` (`900 ≤ Sw`). -/
lemma mid_band_geom_props {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4)
    {Sw : ℝ} (hSw : 900 ≤ Sw) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * physDelta c →
      MidBandGeom h ε c L Sw :=
  mid_band_geom_propsK StripKernelChoice.star hK4 h hSw

/-- info: 'FormalResearch.SignUncertainty.mid_band_geom_propsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_band_geom_propsK

/-- info: 'FormalResearch.SignUncertainty.mid_band_geom_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_band_geom_props

end FormalResearch.SignUncertainty
