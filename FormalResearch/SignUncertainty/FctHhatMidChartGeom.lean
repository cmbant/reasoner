/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidSaddle
public import FormalResearch.SignUncertainty.FctWarpWinJ1K
public import FormalResearch.SignUncertainty.FctHhatMidChartOuter

/-!
# Kind-generic middle-band chart geometry for arbitrary `S_w > 0` (`fct:ce-band`, `fct:warp-mid`)

Unlike `MidBandGeom` / `mid_band_geom_props` in `FctWarpMidSaddle` (which are restricted to
`kind = .star` and `900 ≤ Sw`, yielding `100 ≤ v̂` and `L₁ < L`), `FctHhatMidStmt` quantifies
over **all** `S_w > 0` on `π² S_w c^{-2/3} ≤ L ≤ ¾ physDelta c`, where `L` can be smaller than `L₁`
and `v̂ = -û` can be arbitrarily small positive.

This module proves the kind-generic chart geometry for **every `Sw > 0`** on
`Sw * c^{-2/3} ≤ L ≤ 3 * physDelta c`:

* `MidChartGeomK kind h ε c L Sw`: carries `(L, α) ∈ concretePhaseDom (pbellMinK kind) ε c`,
  `concreteInnerVK` jets/bounds/agreement on `[0, 3.5]`, `V(0) ∈ [1.05, 1.08]`, two-sided
  `v̂ ≍ c^{2/3} L` and `√ã ≍ √L` (directly from `ChartSetup.B_comp` without using `L₁`),
  `v̂ ≤ 1.75 c^{1/6}`, and `T(u) ≤ 1.84 τ₁` on `[0, 2.05 √v̂]` (which contains the saddle `u₀ = 2 √v̂`).
* `mid_chart_geom_propsK`: constructs `MidChartGeomK kind h ε c L Sw` for every `Sw > 0` and
  `c ≥ c₀(K₄, Sw)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

local notation "τs" => ((12 / π ^ 2) ^ (1 / 3 : ℝ))

/-- Kind-generic middle-band chart geometry valid for **every `Sw > 0`** on
`Sw * c^{-2/3} ≤ L ≤ 3 * physDelta c` (no `900 ≤ Sw` or `L₁ < L` restriction). -/
structure MidChartGeomK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4)
    (ε c L Sw : ℝ) where
  hc0 : 0 < c
  hc15000 : 15000 ≤ c
  hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose
  hτD_lim : c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind
  hτ1_14 : c ^ (-(1 / 4 : ℝ)) ≤ 1 / 8
  hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1
  hα : |fctWarpAlphaK kind h ε c| ≤ c ^ (-(1 / 2 : ℝ))
  hL1_abs : |fctWarpL1K kind h ε c| ≤ 3 * c ^ (-(1 / 2 : ℝ))
  hL_Sw : Sw * c ^ (-(2 / 3 : ℝ)) ≤ L
  hL_3δ : L ≤ 3 * physDelta c
  hL_ub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ))
  hell_L : concreteEll1 ε c L ∈ Ioo (pbellMinK kind * c ^ (-(1 / 2 : ℝ))) 2.54
  hp_dom : (L, fctWarpAlphaK kind h ε c) ∈ concretePhaseDom (pbellMinK kind) ε c
  hKV_small : pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001
  hV0_small : pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001
  hcd_V : ContDiffOn ℝ 10 (concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c)) Yint
  hjets_V : FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c))
  hbd_V : ∀ y ∈ Yint, 0 ≤ concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c) y ∧
    concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c) y ≤ 1.1
  heq_V : ∀ y ∈ Icc (0 : ℝ) 3.5, concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c) y =
    (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), fctWarpAlphaK kind h ε c), y)
  hV0_lo : 1.05 ≤ concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c) 0
  hV0_hi : concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c) 0 ≤ 1.08
  hv_pos : 0 < -(winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L)
  hv_hi : -(winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L) ≤ 1.75 * c ^ (1 / 6 : ℝ)
  hv_comp : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L ≤
      -(winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L) ∧
    -(winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L) ≤
      2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L
  hb_comp : 0.7 * L ^ (1 / 2 : ℝ) ≤
      Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c))
        (L, fctWarpAlphaK kind h ε c)) ∧
    Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c))
        (L, fctWarpAlphaK kind h ε c)) ≤ 1.6 * L ^ (1 / 2 : ℝ)
  hT_cut : ∀ u ∈ Icc (0 : ℝ) (2.05 * Real.sqrt (-(winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L))),
    fctInnerT c (concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c)) u ≤ 1.84 * c ^ (-(1 / 4 : ℝ))

private lemma physDelta_le_pi_sq_div_12' {c : ℝ} (hc0 : 0 < c) :
    physDelta c ≤ π ^ 2 / 12 * c ^ (-(1 / 2 : ℝ)) := by
  have h1 : physDelta c ≤ π ^ 2 / 12 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    unfold physDelta; exact hankelEdgeM_le_sq (Real.rpow_pos_of_pos hc0 _).le
  have hsq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  rwa [hsq] at h1

private lemma tauStar_lt_107'' : τs < 1.07 := by
  have h3 : τs ^ 3 = 12 / π ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hpi : (9.85 : ℝ) < π ^ 2 := by have := Real.pi_gt_d2; nlinarith
  have h12 : (12 : ℝ) / π ^ 2 < 1.07 ^ 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  by_contra hle; push Not at hle
  have : (1.07 : ℝ) ^ 3 ≤ τs ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
  linarith [h3, h12]

private lemma clampY_mem_Yint_of_Yint'' {y : ℝ} (hy : y ∈ Yint) : clampY y ∈ Yint := by
  rcases le_or_gt y 3.5 with hle | hgt
  · rw [clampY_eq_self hle]; exact hy
  · exact clampY_mem_Yint ⟨by linarith only [hgt], by linarith only [hy.2]⟩

/-- Kind-generic one-point chart `V` properties (`ContDiffOn`, `FctVJets`, range `[0, 1.1]`,
agreement with `S.V` on `[0, 3.5]`, and `V(0) ∈ [1.05, 1.08]`). -/
lemma concreteVK_one_pt (kind : StripKernelChoice) {K4 ε c α L : ℝ}
    (hε : kindEps kind ε) (hc10000 : 10000 ≤ c)
    (hτ_lim : c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind) (hK4t : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1)
    (hK4 : 1 ≤ K4) (hα : |α| ≤ c ^ (-(1 / 2 : ℝ)))
    (hV0_small : pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hell_lo : 0 ≤ concreteEll1 ε c L) (hell_hi : concreteEll1 ε c L < 2.55) :
    ContDiffOn ℝ 10 (concreteInnerVK kind K4 ε c L α) Yint ∧
    FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α) ∧
    (∀ y ∈ Yint, 0 ≤ concreteInnerVK kind K4 ε c L α y ∧ concreteInnerVK kind K4 ε c L α y ≤ 1.1) ∧
    (∀ y ∈ Icc (0 : ℝ) 3.5, concreteInnerVK kind K4 ε c L α y =
      (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), y)) ∧
    1.05 ≤ concreteInnerVK kind K4 ε c L α 0 ∧
    concreteInnerVK kind K4 ε c L α 0 ≤ 1.08 := by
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
    fctVJets_of_chartV.choose_spec.2 (c := c) (K₀ := (Nat.factorial 16 : ℝ) * (pbcVK kind * pbC0K kind))
      hc0 hnn hV_slice_jc
  have hcd : ContDiffOn ℝ 10 (concreteInnerVK kind K4 ε c L α) Yint := by
    have hpair : ContDiffOn ℝ 10 (fun y => (q, clampY y)) Yint :=
      contDiffOn_const.prodMk (clampY_contDiff.of_le (by norm_num)).contDiffOn
    exact (hV_cd.of_le (by norm_num)).comp hpair fun y hy => ⟨hqΩ, clampY_mem_Yint_of_Yint'' hy⟩
  have hbd : ∀ y ∈ Yint, 0 ≤ concreteInnerVK kind K4 ε c L α y ∧ concreteInnerVK kind K4 ε c L α y ≤ 1.1 := fun y hy => by
    have hsub := hV_sub_jc.2 0 (by norm_num) (q, clampY y) ⟨hqΩ, clampY_mem_Yint_of_Yint'' hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hsub
    have hsub2 : |S.V (q, clampY y) - τs| ≤ 0.001 := hsub.trans hV0_small
    have hab := abs_le.mp hsub2
    have h106 : (1.06 : ℝ) ≤ τs := warpTauStar_ge
    change 0 ≤ S.V (q, clampY y) ∧ S.V (q, clampY y) ≤ 1.1
    exact ⟨by linarith only [hab.1, h106], by linarith only [hab.2, tauStar_lt_107'']⟩
  have hV0_abs : |concreteInnerVK kind K4 ε c L α 0 - τs| ≤ 0.001 := by
    have h0Y : (0 : ℝ) ∈ Yint := by norm_num [Yint]
    have hsub := hV_sub_jc.2 0 (by norm_num) (q, clampY 0) ⟨hqΩ, clampY_mem_Yint_of_Yint'' h0Y⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hsub
    change |S.V (q, clampY 0) - τs| ≤ 0.001
    exact hsub.trans hV0_small
  have hV0_ab := abs_le.mp hV0_abs
  have h106 : (1.06 : ℝ) ≤ τs := warpTauStar_ge
  exact ⟨hcd, hV_jets_ex.1, hbd, hV_jets_ex.2,
    by linarith only [hV0_ab.1, h106],
    by linarith only [hV0_ab.2, tauStar_lt_107'']⟩

/-- Kind-generic middle-band chart geometry for **every `Sw > 0`** on
`Sw * c^{-2/3} ≤ L ≤ 3 * physDelta c`. -/
theorem mid_chart_geom_propsK (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) {Sw : ℝ} (hSw : 0 < Sw) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      kindEps kind ε → c₀ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * physDelta c →
      MidChartGeomK kind h ε c L Sw := by
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve kind h
  obtain ⟨KL, cL, _, hL1_bd⟩ := FctSym.physL1_leK kind (fctWarpT1K kind h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).1⟩
  let Mθ : ℝ := max (|ctTheta1 1|) (|ctTheta1 (-1)|)
  have hMθ0 : 0 ≤ Mθ := by positivity
  have h3pi : 3 * (π ^ 2 / 12) ≤ 2.468 := by
    have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith
  have hτD_pos : 0 < (fct_comp_D_part1 kind).choose := (fct_comp_D_part1 kind).choose_spec.1
  have hτlim_pos : 0 < pbTauLimK kind := pbTauLim_posK kind
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧ cz ≤ c ∧ cL ≤ c ∧
      (30 * pbC0K kind + 1) ^ 2 ≤ c ∧
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose ∧
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind ∧
      c ^ (-(1 / 4 : ℝ)) ≤ 1 / 8 ∧
      K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1 ∧
      |Cz| * c ^ (-(1 / 6 : ℝ)) ≤ 1 ∧
      |KL| * c ^ (-(1 / 6 : ℝ)) ≤ 3 ∧
      pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 ∧
      pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 ∧
      Mθ * c ^ (-(1 / 2 : ℝ)) ≤ 0.01 ∧
      (pbellMinK kind + Mθ) * c ^ (-(1 / 3 : ℝ)) < Sw / 4 := by
    have hK40 : 0 < K4 := by linarith only [hK4]
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_
      (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_
      (Eventually.and ?_ ?_))))))))))))
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (Iic_mem_nhds hτD_pos)
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (Iic_mem_nhds hτlim_pos)
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K4
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds zero_lt_one)
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul |Cz|
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds zero_lt_one)
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul |KL|
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbKVK kind)
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbcVK kind * pbC0K kind)
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul Mθ
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (pbellMinK kind + Mθ)
      rw [mul_zero] at ht; exact ht.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 15000 c₀, le_max_left _ _, fun {ε c L} hε hc hL_Sw hL_3δ => ?_⟩
  obtain ⟨hc15, hcz, hcL, hcC0, hτD, hτD_lim, hτ1_14, hK4c, hCz_sm, hKL_sm, hKV_sm, hV0_sm, hMθ_sm, hSw_dom⟩ :=
    hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ2_eq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hK4τ : K4 * τ₁ ^ 2 ≤ 1 := by rw [hτ2_eq]; exact hK4c
  have hc12_pos : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hc23_pos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  set α := fctWarpAlphaK kind h ε c
  set L1 := fctWarpL1K kind h ε c
  have hα_bd : |α| ≤ c ^ (-(1 / 2 : ℝ)) := by
    have h1 := (hCz ε c hε hcz).2
    have he : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc |α| ≤ Cz * c ^ (-(2 / 3 : ℝ)) := h1
      _ ≤ |Cz| * c ^ (-(2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) hc23_pos.le
      _ = (|Cz| * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [he]; ring
      _ ≤ 1 * c ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hCz_sm hc12_pos.le
      _ = c ^ (-(1 / 2 : ℝ)) := one_mul _
  have hL1_abs : |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) := by
    have hL1eq : FctSym.physL1 (fctWarpT1K kind h) ε c = L1 := by
      unfold FctSym.physL1; exact physL1_fctWarpT1K kind h hc0
    have h1 : |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) := by rw [← hL1eq]; exact hL1_bd ε c hε hcL
    have he : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc |L1| ≤ |KL| * c ^ (-(2 / 3 : ℝ)) := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hc23_pos.le)
      _ = (|KL| * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [he]; ring
      _ ≤ 3 * c ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hKL_sm hc12_pos.le
  have hL_ub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := by
    have h1 := hL_3δ.trans (mul_le_mul_of_nonneg_left (physDelta_le_pi_sq_div_12' hc0) (by norm_num))
    calc L ≤ 3 * (π ^ 2 / 12 * c ^ (-(1 / 2 : ℝ))) := h1
      _ = 3 * (π ^ 2 / 12) * c ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := by gcongr
  have hθ_bd : |ctTheta1 ε| ≤ Mθ := by
    rcases kindEps_disj kind hε with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hc_div_eq : ctTheta1 ε / c / c ^ (-(1 / 2 : ℝ)) = ctTheta1 ε * c ^ (-(1 / 2 : ℝ)) := by
    have hc12 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c⁻¹ := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hc12]; field_simp [hc12_pos.ne']
  have hθ_c_lt : |ctTheta1 ε| / c < L / 4 := by
    have he : c⁻¹ = c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    have hpmin : 0 < pbellMinK kind := pbellMin_posK kind
    have hMθ_lt : Mθ * c ^ (-(1 / 3 : ℝ)) < Sw / 4 := by
      have : Mθ * c ^ (-(1 / 3 : ℝ)) ≤ (pbellMinK kind + Mθ) * c ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hpmin]) (Real.rpow_nonneg hc0.le _)
      linarith only [this, hSw_dom]
    calc |ctTheta1 ε| / c = |ctTheta1 ε| * c⁻¹ := div_eq_mul_inv _ _
      _ ≤ Mθ * c⁻¹ := mul_le_mul_of_nonneg_right hθ_bd (inv_nonneg.mpr hc0.le)
      _ = (Mθ * c ^ (-(1 / 3 : ℝ))) * c ^ (-(2 / 3 : ℝ)) := by rw [he]; ring
      _ < (Sw / 4) * c ^ (-(2 / 3 : ℝ)) := mul_lt_mul_of_pos_right hMθ_lt hc23_pos
      _ = Sw * c ^ (-(2 / 3 : ℝ)) / 4 := by ring
      _ ≤ L / 4 := by linarith only [hL_Sw]
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos hSw hc23_pos) hL_Sw
  have hL_shift_lo : (3 / 4 : ℝ) * L < L - ctTheta1 ε / c := by
    have : ctTheta1 ε / c ≤ |ctTheta1 ε| / c := div_le_div_of_nonneg_right (le_abs_self _) hc0.le
    linarith only [hθ_c_lt, this]
  have hL_shift_hi : L - ctTheta1 ε / c < (5 / 4 : ℝ) * L := by
    have : -(ctTheta1 ε / c) ≤ |ctTheta1 ε| / c := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) hc0.le
    linarith only [hθ_c_lt, this]
  have hell_L_lo : pbellMinK kind * c ^ (-(1 / 2 : ℝ)) < concreteEll1 ε c L := by
    unfold concreteEll1
    rw [hτ2_eq, lt_div_iff₀ hc12_pos]
    have hprod : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c⁻¹ := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    have he : c⁻¹ = c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    have hp_lt : (pbellMinK kind + Mθ) / c < L := by
      calc (pbellMinK kind + Mθ) / c = (pbellMinK kind + Mθ) * c⁻¹ := div_eq_mul_inv _ _
        _ = ((pbellMinK kind + Mθ) * c ^ (-(1 / 3 : ℝ))) * c ^ (-(2 / 3 : ℝ)) := by rw [he]; ring
        _ < (Sw / 4) * c ^ (-(2 / 3 : ℝ)) := mul_lt_mul_of_pos_right hSw_dom hc23_pos
        _ ≤ Sw * c ^ (-(2 / 3 : ℝ)) := by
            have : Sw / 4 ≤ Sw := by linarith only [hSw]
            exact mul_le_mul_of_nonneg_right this hc23_pos.le
        _ ≤ L := hL_Sw
    have hθ_le : ctTheta1 ε / c ≤ Mθ / c := div_le_div_of_nonneg_right ((le_abs_self _).trans hθ_bd) hc0.le
    calc pbellMinK kind * c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ))
        = pbellMinK kind * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ))) := by ring
      _ = pbellMinK kind / c := by rw [hprod, div_eq_mul_inv]
      _ = (pbellMinK kind + Mθ) / c - Mθ / c := by ring
      _ < L - ctTheta1 ε / c := by linarith only [hp_lt, hθ_le]
  have hell_L_ub : concreteEll1 ε c L < 2.54 := by
    unfold concreteEll1
    rw [hτ2_eq, sub_div, hc_div_eq]
    have hL_div : L / c ^ (-(1 / 2 : ℝ)) ≤ 2.468 := (div_le_iff₀ hc12_pos).mpr hL_ub
    have hθ_ab : -ctTheta1 ε * c ^ (-(1 / 2 : ℝ)) ≤ 0.01 := by
      have hθ_ab' : |ctTheta1 ε * c ^ (-(1 / 2 : ℝ))| ≤ 0.01 := by
        rw [abs_mul, abs_of_pos hc12_pos]; exact (mul_le_mul_of_nonneg_right hθ_bd hc12_pos.le).trans hMθ_sm
      linarith only [(abs_le.mp hθ_ab').1]
    linarith only [hL_div, hθ_ab]
  have hp_dom : (L, α) ∈ concretePhaseDom (pbellMinK kind) ε c :=
    ⟨hell_L_lo, by linarith only [hell_L_ub], lt_of_le_of_lt hα_bd (by linarith only [hc12_pos])⟩
  have hell_nonneg : 0 ≤ concreteEll1 ε c L :=
    (mul_nonneg (pbellMin_posK kind).le hc12_pos.le).trans hell_L_lo.le
  have hV_pt := concreteVK_one_pt kind hε (by linarith only [hc15]) hτD_lim hK4τ hK4 hα_bd hV0_sm
    hell_nonneg (by linarith only [hell_L_ub])
  -- Now bound `S.A q` directly via `S.B_comp` and `S.d_dev` (no `L₁` needed!)
  have hvalid : concreteBoxValidK kind K4 ε c := ⟨hK4, hε, hc0, hτD_lim, hK4τ⟩
  set S := concreteBoxSK kind K4 ε c
  obtain ⟨_, _, _, hSΩ, hSℓ, hSr, hSε, hScV, _, hspec⟩ := concreteBox_specK kind hvalid
  set q : ℝ × ℝ × ℝ := (concreteEll1 ε c L, (1 : ℝ), α)
  have hqΩ : q ∈ S.Ω := by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le hp_dom
  have hSε_bd : 15 * S.ε ≤ 1 / 2 := by
    have h1 : 30 * pbC0K kind + 1 ≤ c ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hcC0
    have hpos : (0 : ℝ) < 30 * pbC0K kind + 1 := by linarith only [pbC0_nonnegK kind]
    rw [hSε, hτ2_eq, Real.rpow_neg hc0.le]
    have h2 : pbC0K kind * (c ^ (1 / 2 : ℝ))⁻¹ ≤ 1 / 30 := by
      calc pbC0K kind * (c ^ (1 / 2 : ℝ))⁻¹ ≤ pbC0K kind * (30 * pbC0K kind + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hpos h1) (pbC0_nonnegK kind)
        _ ≤ 1 / 30 := by rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]; linarith only
    linarith only [h2]
  have hr0 : ∀ p ∈ S.Ω, S.r (p, 0) = 0 := fun p _ => by rw [hSr]; simp only [CfuTheta.r]; norm_num
  have hρ_bd : ∀ p ∈ S.Ω, ∀ z ∈ Ioo (-1 : ℝ) 6, |rhoF S.r (p, z)| ≤ 1 / 2 * |z| :=
    fun p hp z hz => rho_bound_of_15K kind hSε_bd hr0 hp hz
  have hα_om : |α| < 2 * τ₁ ^ 2 := by rw [hτ2_eq]; linarith only [hα_bd, hc12_pos]
  have hzp : S.ZeroPath q := by
    refine ⟨hqΩ, by rw [hSℓ]; exact hell_nonneg, (1, 0, 0), by simp [Prod.norm_def], fun t ht => ?_⟩
    rw [hSℓ] at ht
    have hsub : q - t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (concreteEll1 ε c L - t, (1 : ℝ), α) := by
      dsimp only [q]; ext <;> simp
    rw [hsub, hSℓ]
    refine ⟨?_, rfl⟩
    rw [hSΩ]
    exact ⟨⟨by linarith only [ht.1, ht.2, hell_nonneg], by linarith only [ht.1, hell_L_ub]⟩,
      ⟨by norm_num, by norm_num⟩, abs_lt.mp hα_om⟩
  have hB_comp := S.B_comp hρ_bd hzp
  rw [hSℓ] at hB_comp
  have hB_abs := abs_le.mp hB_comp
  have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
  have h12_lo : (1.20 : ℝ) < 12 / π ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hpi_hi, Real.pi_pos]
  have h12_hi : 12 / π ^ 2 < (1.22 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hpi_lo]
  have hB_lo : (1.19 : ℝ) * concreteEll1 ε c L ≤ S.B q := by nlinarith only [hB_abs.1, h12_lo, hell_nonneg]
  have hB_hi : S.B q ≤ (1.23 : ℝ) * concreteEll1 ε c L := by nlinarith only [hB_abs.2, h12_hi, hell_nonneg]
  have hd_abs := abs_le.mp (S.d_dev hqΩ)
  have hd_lo : (92 / 100 : ℝ) ≤ S.d q := by linarith only [hd_abs.1, dStar_bounds.1]
  have hd_hi : S.d q ≤ (95 / 100 : ℝ) := by linarith only [hd_abs.2, dStar_bounds.2]
  have hd2_lo : (0.84 : ℝ) ≤ S.d q ^ 2 := by nlinarith only [hd_lo]
  have hd2_hi : S.d q ^ 2 ≤ (0.903 : ℝ) := by nlinarith only [hd_lo, hd_hi]
  have hSA_eq : S.A q = S.d q ^ 2 * S.B q := rfl
  have hSA_lo : (0.99 : ℝ) * concreteEll1 ε c L ≤ S.A q := by
    rw [hSA_eq]; nlinarith only [hd2_lo, hB_lo, hell_nonneg]
  have hSA_hi : S.A q ≤ (1.111 : ℝ) * concreteEll1 ε c L := by
    rw [hSA_eq]; nlinarith only [hd2_hi, hB_lo, hB_hi, hell_nonneg]
  set ã := fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α)
  have hã_eq : ã = τ₁ ^ 2 * S.A q := (hspec (L, α) hp_dom).2.2.1
  have hell_mul : τ₁ ^ 2 * concreteEll1 ε c L = L - ctTheta1 ε / c := by
    dsimp only [τ₁]; unfold concreteEll1; field_simp [(sq_pos_of_pos hτ₁_pos).ne']
  have hã_lo : (0.74 : ℝ) * L ≤ ã := by
    rw [hã_eq]
    calc (0.74 : ℝ) * L ≤ 0.99 * ((3 / 4 : ℝ) * L) := by nlinarith only [hL_pos]
      _ ≤ 0.99 * (L - ctTheta1 ε / c) := by nlinarith only [hL_shift_lo]
      _ = τ₁ ^ 2 * (0.99 * concreteEll1 ε c L) := by rw [← hell_mul]; ring
      _ ≤ τ₁ ^ 2 * S.A q := mul_le_mul_of_nonneg_left hSA_lo (sq_nonneg _)
  have hã_hi : ã ≤ (1.39 : ℝ) * L := by
    rw [hã_eq]
    calc τ₁ ^ 2 * S.A q ≤ τ₁ ^ 2 * (1.111 * concreteEll1 ε c L) := mul_le_mul_of_nonneg_left hSA_hi (sq_nonneg _)
      _ = 1.111 * (L - ctTheta1 ε / c) := by rw [← hell_mul]; ring
      _ ≤ 1.111 * ((5 / 4 : ℝ) * L) := by nlinarith only [hL_shift_hi]
      _ ≤ 1.39 * L := by nlinarith only [hL_pos]
  set v := -(winUhatK kind K4 ε c α L)
  have hv_def : v = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * ã := by
    dsimp only [v]; unfold winUhatK fctKappa; ring
  have h2c_pos : 0 < (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) := by positivity
  have hv_comp : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L ≤ v ∧
      v ≤ 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by
    rw [hv_def]
    constructor
    · calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L
          = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * (0.5 * L) := by ring
        _ ≤ ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * ã :=
            mul_le_mul_of_nonneg_left (by linarith only [hã_lo, hL_pos]) h2c_pos.le
    · calc ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * ã
          ≤ ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * (2 * L) :=
            mul_le_mul_of_nonneg_left (by linarith only [hã_hi, hL_pos]) h2c_pos.le
        _ = 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by ring
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_comp.1
  have hv_hi : v ≤ 1.75 * c ^ (1 / 6 : ℝ) := by
    have hL_c16 : c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hell_248 : concreteEll1 ε c L ≤ 2.478 := by
      unfold concreteEll1
      rw [hτ2_eq, sub_div, hc_div_eq]
      have hL_div : L / c ^ (-(1 / 2 : ℝ)) ≤ 2.468 := (div_le_iff₀ hc12_pos).mpr hL_ub
      have hθ_ab : -ctTheta1 ε * c ^ (-(1 / 2 : ℝ)) ≤ 0.01 := by
        have hθ_ab' : |ctTheta1 ε * c ^ (-(1 / 2 : ℝ))| ≤ 0.01 := by
          rw [abs_mul, abs_of_pos hc12_pos]; exact (mul_le_mul_of_nonneg_right hθ_bd hc12_pos.le).trans hMθ_sm
        linarith only [(abs_le.mp hθ_ab').1]
      linarith only [hL_div, hθ_ab]
    have hSA_276 : S.A q ≤ 2.76 := by nlinarith only [hSA_hi, hell_248]
    have h2neg : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 0.63 := fctB2_two_rpow_neg23_le
    rw [hv_def, hã_eq, hτ2_eq]
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (c ^ (-(1 / 2 : ℝ)) * S.A q)
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * S.A q) * (c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (0.63 * 2.76) * c ^ (1 / 6 : ℝ) := by
          rw [hL_c16]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h2neg hSA_276 (by nlinarith only [hSA_lo, hell_nonneg]) (by norm_num))
            (Real.rpow_nonneg hc0.le _)
      _ ≤ 1.75 * c ^ (1 / 6 : ℝ) := by gcongr; norm_num
  have hb_comp : 0.7 * L ^ (1 / 2 : ℝ) ≤ Real.sqrt ã ∧ Real.sqrt ã ≤ 1.6 * L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow L]
    refine ⟨?_, ?_⟩
    · rw [show (0.7 : ℝ) * Real.sqrt L = Real.sqrt (0.49 * L) by
        rw [Real.sqrt_mul (by norm_num)]; congr 1; norm_num]
      exact Real.sqrt_le_sqrt (by linarith only [hã_lo, hL_pos])
    · rw [show (1.6 : ℝ) * Real.sqrt L = Real.sqrt (2.56 * L) by
        rw [Real.sqrt_mul (by norm_num)]; congr 1; norm_num]
      exact Real.sqrt_le_sqrt (by linarith only [hã_hi, hL_pos])
  have hT_cut : ∀ u ∈ Icc (0 : ℝ) (2.05 * Real.sqrt v),
      fctInnerT c (concreteInnerVK kind K4 ε c L α) u ≤ 1.84 * τ₁ := fun u hu => by
    have hsv_bd : Real.sqrt v ≤ 1.323 * c ^ (1 / 12 : ℝ) := by
      have h1 : Real.sqrt v ≤ Real.sqrt (1.75 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hv_hi
      have h2 : Real.sqrt (1.75 * c ^ (1 / 6 : ℝ)) = Real.sqrt 1.75 * c ^ (1 / 12 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (c ^ (1 / 6 : ℝ)), ← Real.rpow_mul hc0.le]; norm_num
      have h3 : Real.sqrt 1.75 ≤ 1.323 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    have hu_uc : u ≤ fctUc c := by
      unfold fctUc
      calc u ≤ 2.05 * Real.sqrt v := hu.2
        _ ≤ 2.05 * (1.323 * c ^ (1 / 12 : ℝ)) := by gcongr
        _ = (2.05 * 1.323) * c ^ (1 / 12 : ℝ) := by ring
        _ ≤ 2.96 * c ^ (1 / 12 : ℝ) := by gcongr; norm_num
    have hVY_mem : fctInnerY c u ∈ Icc (0 : ℝ) 3.5 := fctInnerY_mem_35 hc1 ⟨hu.1, hu_uc⟩
    have hVY_abs : |concreteInnerVK kind K4 ε c L α (fctInnerY c u) - τs| ≤ 0.001 := by
      rw [hV_pt.2.2.2.1 _ hVY_mem]
      have hs := S.out.2.2.2.2.2.2.2.2.2.1.2 0 (by norm_num) (q, fctInnerY c u)
        ⟨hqΩ, ⟨by linarith only [hVY_mem.1], by linarith only [hVY_mem.2]⟩⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hs
      have hScε : S.cV * S.ε ≤ 0.001 := by rw [hScV, hSε, hτ2_eq]; linarith only [hV0_sm]
      simpa only [ChartSetup.V, ChartSetup.D, tauStar_eq_dStar_inv] using hs.trans hScε
    have hVY_le : concreteInnerVK kind K4 ε c L α (fctInnerY c u) ≤ τs + 0.001 := by
      linarith only [(abs_le.mp hVY_abs).2]
    have hc_pow : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 12 : ℝ) = c ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h2V : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u) ≤ 0.6731 := by
      calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u)
          ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (τs + 0.001) := by gcongr
        _ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * τs + 0.001 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by ring
        _ ≤ 0.6724 + 0.001 * 0.63 := by gcongr; exact fctB2_theta_bounds.2; exact fctB2_two_rpow_neg23_le
        _ ≤ 0.6731 := by norm_num
    have hu_bd : u ≤ 2.05 * (1.323 * c ^ (1 / 12 : ℝ)) :=
      hu.2.trans (mul_le_mul_of_nonneg_left hsv_bd (by norm_num))
    have h_mul2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u) *
        (c ^ (-(1 / 3 : ℝ)) * u) ≤
        0.6731 * (c ^ (-(1 / 3 : ℝ)) * (2.05 * (1.323 * c ^ (1 / 12 : ℝ)))) :=
      mul_le_mul h2V (mul_le_mul_of_nonneg_left hu_bd (by positivity))
        (mul_nonneg (by positivity) hu.1) (by norm_num)
    calc fctInnerT c (concreteInnerVK kind K4 ε c L α) u
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * concreteInnerVK kind K4 ε c L α (fctInnerY c u)) *
            (c ^ (-(1 / 3 : ℝ)) * u) := by unfold fctInnerT fctInnerY; ring
      _ ≤ 0.6731 * (c ^ (-(1 / 3 : ℝ)) * (2.05 * (1.323 * c ^ (1 / 12 : ℝ)))) := h_mul2
      _ = (0.6731 * 2.05 * 1.323) * τ₁ := by dsimp only [τ₁]; rw [← hc_pow]; ring
      _ ≤ 1.84 * τ₁ := by gcongr; norm_num
  exact ⟨hc0, hc15, hτD, hτD_lim, hτ1_14, hK4τ, hα_bd, hL1_abs, hL_Sw, hL_3δ, hL_ub,
    ⟨hell_L_lo, hell_L_ub⟩, hp_dom, hKV_sm, hV0_sm,
    hV_pt.1, hV_pt.2.1, hV_pt.2.2.1, hV_pt.2.2.2.1, hV_pt.2.2.2.2.1, hV_pt.2.2.2.2.2,
    hv_pos, hv_hi, hv_comp, hb_comp, hT_cut⟩

/-- info: 'FormalResearch.SignUncertainty.mid_chart_geom_propsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_chart_geom_propsK

end FormalResearch.SignUncertainty
