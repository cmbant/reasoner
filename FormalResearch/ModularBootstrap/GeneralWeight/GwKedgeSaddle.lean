module

public import FormalResearch.ModularBootstrap.GeneralWeight.GwHalfCubic
public import FormalResearch.ModularBootstrap.GeneralWeight.KedgeOuter
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeSaddle

/-!
# General-Weight Edge Saddle Deformation and Tail Join (`cts:Kedge-signed`, Step A6.2)

Connects the real oscillatory integral `gwKedgeEps prob.w (nullAmp prob) c' (c' ^ (-2)) x'` at
`x' = (virXPrime (a : ℂ)).re` (`|a| < a_cut`) to the half-cubic Airy contour operator
`fsOpCh (fsChain hR1 hRR hUR) u (fun w => (gwHalfCubic prob hw).B c' a (lam * w))` up to
`O(c' ^ (-3 / 2))`, reusing:
* `kedge_head_seg_join` and `fsOpCh_ray_tail_le` (`FiveTerm/LowerKedgeSaddle`),
* `phiDual_tail_ibp2` (`FiveTerm/LowerKedgeTailIBP`),
* `gwKedgeAmp0_oscAmpBound` and `gwKedgeAmp0_differentiableAt` (`GeneralWeight/KedgeOuter`),
* `gwHalfCubic` (`GeneralWeight/GwHalfCubic`).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.CtSd
open FormalResearch.SignUncertainty.CtOsc
open FormalResearch.SignUncertainty.FineOrderSigned
open FormalResearch.SignUncertainty.FineOrderSigned.HalfCubicInternal

noncomputable section

/-! ### 1. Local real saddle box `GwSaddlePack` -/

/-- Fixed `c'`-independent local CFU box `[0, 2 * s_cut] × (-a_cut, a_cut)` for `(prob, hw)`. -/
structure GwSaddlePack (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) where
  s_cut : ℝ
  a_cut : ℝ
  v_lo : ℝ
  T1_lo : ℝ
  T1_hi : ℝ
  δ_lo : ℝ
  hs_pos : 0 < s_cut
  ha_pos : 0 < a_cut
  hv_pos : 0 < v_lo
  hT1_lo : 0 < T1_lo
  hT1_hi : T1_lo ≤ T1_hi
  hδ_pos : 0 < δ_lo
  hs_lt_s1 : s_cut ≤ (gwHalfCubic prob hw).s₁ / 2
  h3s_lt : 3 * s_cut < gwR0 prob hw
  ha_shrunk : a_cut ≤ (gwHalfCubic prob hw).rAShrunk
  ha_sq : a_cut ≤ s_cut ^ 2 / 32
  hx'_min : ∀ {a : ℝ}, |a| < a_cut →
    xiStar / 2 ≤ (virXPrime (a : ℂ)).re ∧ (virXPrime (a : ℂ)).im = 0
  hT_props : ∀ {a : ℝ}, |a| < a_cut →
    let T : ℝ → ℝ := fun s => (virV (s : ℂ) (a : ℂ)).re
    let T1 : ℝ → ℝ := fun s => (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re
    T 0 = 0 ∧
    (∀ s ∈ Icc 0 (2 * s_cut), HasDerivAt T (T1 s) s ∧ T1_lo ≤ T1 s ∧ T1 s ≤ T1_hi ∧
      (virV (s : ℂ) (a : ℂ)).im = 0 ∧ (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0) ∧
    (∀ s ∈ Ioc 0 (2 * s_cut), 0 < T s) ∧
    v_lo ≤ T s_cut ∧
    (∀ s ∈ Icc 0 (2 * s_cut), phiDual (T s) (virXPrime (a : ℂ)).re = a * s + s ^ 3 / 3) ∧
    δ_lo ≤ (4 * π / 3) * (edgeF (T s_cut) - (virXPrime (a : ℂ)).re) ∧
    (∀ s ∈ Ioc 0 (2 * s_cut),
      gwThetaOutC prob hw (T s : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY (edgeF (T s)) : ℂ))) : ℂ) ∧
      virMGeo (s : ℂ) (a : ℂ) =
        (((√(2 * π / 3) * √(edgeF' (T s) / s) * T1 s *
          ((1 - Real.exp (-4 * π * edgeF (T s))) /
            (1 - Real.exp (-4 * π * (virXPrime (a : ℂ)).re))) ^ 2 : ℝ) : ℂ)))

private lemma gwSaddleSetup (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    Nonempty (GwSaddlePack prob hw) := by
  let d := gwHalfCubic prob hw
  let gp := gwPoly prob hw
  have hmgeo_ev := virMGeo_ofReal_pos
  have hth_ev := gwThetaOutC_ofReal_nonneg prob hw
  have hphi_ev := virPhiDualC_virV_eq
  have hv_cd : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 2 (fun q : ℂ × ℂ => virV q.1 q.2) p ∧
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) p ∧
      virV (starRingEnd ℂ p.1) (starRingEnd ℂ p.2) = starRingEnd ℂ (virV p.1 p.2) := by
    have hcd1 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
        ContDiffAt ℂ 1 (fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) p :=
      (contDiffAt_virDerivS.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).eventually (by simp)
    exact contDiffAt2_virV.and (hcd1.and virV_conj)
  have hd_bounds : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      (virD0⁻¹ / 2 : ℝ) ≤ (deriv (fun σ => virV σ p.2) p.1).re ∧
      (deriv (fun σ => virV σ p.2) p.1).re ≤ 2 * virD0⁻¹ := by
    have hc : ContinuousAt (fun q : ℂ × ℂ => (deriv (fun σ => virV σ q.2) q.1).re) ((0 : ℂ), (0 : ℂ)) :=
      Complex.continuous_re.continuousAt.comp contDiffAt_virDerivS.continuousAt
    have h0 : (deriv (fun σ => virV σ 0) 0).re = virD0⁻¹ := by
      rw [virDerivS_zero_zero, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hlo : (virD0⁻¹ / 2 : ℝ) < (deriv (fun σ => virV σ 0) 0).re := by
      rw [h0]; have := inv_pos.mpr virD0_pos; linarith
    have hhi : (deriv (fun σ => virV σ 0) 0).re < 2 * virD0⁻¹ := by
      rw [h0]; have := inv_pos.mpr virD0_pos; linarith
    exact ((hc.eventually (isOpen_Ioi.mem_nhds hlo)).and (hc.eventually (isOpen_Iio.mem_nhds hhi))).mono
      fun _ h => ⟨h.1.le, h.2.le⟩
  have hv_strip : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), |(virV p.1 p.2).im| < 1 / 2 := by
    have hc : ContinuousAt (fun q : ℂ × ℂ => |(virV q.1 q.2).im|) ((0 : ℂ), (0 : ℂ)) :=
      continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp contDiffAt_virV.continuousAt)
    have h0 : |(virV 0 0).im| < 1 / 2 := by rw [virV_zero_zero]; norm_num
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  have hcomb := hv_cd.and (hd_bounds.and (hv_strip.and hphi_ev))
  rw [nhds_prod_eq] at hcomb
  obtain ⟨U1, hU1, U2, hU2, hprod⟩ := Filter.eventually_prod_iff.mp hcomb
  obtain ⟨rU1, hrU1, hball1⟩ := Metric.mem_nhds_iff.mp hU1
  obtain ⟨rU2, hrU2, hball2⟩ := Metric.mem_nhds_iff.mp hU2
  have hmgeo_prod := hmgeo_ev
  rw [nhds_prod_eq] at hmgeo_prod
  obtain ⟨M1, hM1, M2, hM2, hMprod⟩ := Filter.eventually_prod_iff.mp hmgeo_prod
  obtain ⟨rM1, hrM1, hMball1⟩ := Metric.mem_nhds_iff.mp hM1
  obtain ⟨rM2, hrM2, hMball2⟩ := Metric.mem_nhds_iff.mp hM2
  obtain ⟨rT, hrT, hTball⟩ := Metric.eventually_nhds_iff_ball.mp hth_ev
  have hx'_ev : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), xiStar / 2 ≤ (virXPrime a).re ∧
      virXPrime (starRingEnd ℂ a) = starRingEnd ℂ (virXPrime a) := by
    have hc : ContinuousAt (fun a : ℂ => (virXPrime a).re) 0 :=
      Complex.continuous_re.continuousAt.comp contDiffAt_virXPrime.continuousAt
    have h0 : xiStar / 2 < (virXPrime 0).re := by
      rw [virXPrime_zero, Complex.ofReal_re]; linarith [xiStar_pos]
    exact ((hc.eventually (isOpen_Ioi.mem_nhds h0)).mono fun _ h => h.le).and virXPrime_conj
  obtain ⟨rX, hrX, hXball⟩ := Metric.eventually_nhds_iff_ball.mp hx'_ev
  -- Choose `s_cut` small enough for all constraints
  set T1_lo : ℝ := virD0⁻¹ / 2
  set T1_hi : ℝ := 2 * virD0⁻¹
  have hT1_lo : 0 < T1_lo := by dsimp [T1_lo]; have := virD0_pos; positivity
  have hT1_hi : T1_lo ≤ T1_hi := by dsimp [T1_lo, T1_hi]; have := inv_pos.mpr virD0_pos; linarith
  have hT1_hi_pos : 0 < T1_hi := hT1_lo.trans_le hT1_hi
  have hr0_pos : 0 < gwR0 prob hw := half_pos gp.hrs
  set s_cut : ℝ := min (min (d.s₁ / 2) (gwR0 prob hw / 4))
    (min (min (rU1 / 4) (rM1 / 4)) (rT / (4 * T1_hi)))
  have hs_pos : 0 < s_cut :=
    lt_min (lt_min (half_pos d.hs₁) (div_pos hr0_pos (by norm_num)))
      (lt_min (lt_min (div_pos hrU1 (by norm_num)) (div_pos hrM1 (by norm_num)))
        (div_pos hrT (mul_pos (by norm_num) hT1_hi_pos)))
  have hs_lt_s1 : s_cut ≤ d.s₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h3s_lt : 3 * s_cut < gwR0 prob hw := by
    have h1 : s_cut ≤ gwR0 prob hw / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h2s_U1 : 2 * s_cut < rU1 := by
    have h1 : s_cut ≤ rU1 / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  have h2s_M1 : 2 * s_cut < rM1 := by
    have h1 : s_cut ≤ rM1 / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have h2s_T : 2 * s_cut * T1_hi < rT := by
    have h1 : s_cut ≤ rT / (4 * T1_hi) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : s_cut * (4 * T1_hi) ≤ rT := (le_div_iff₀ (mul_pos (by norm_num) hT1_hi_pos)).mp h1
    nlinarith
  set v_lo : ℝ := T1_lo * s_cut
  have hv_pos : 0 < v_lo := mul_pos hT1_lo hs_pos
  have hedge_gap : xiStar < edgeF v_lo := by
    rw [← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv_pos.le hv_pos
  -- Choose `a_cut` small enough so `(virXPrime a).re ≤ (xiStar + edgeF v_lo) / 2`
  have hx'_hi_ev : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), (virXPrime a).re < (xiStar + edgeF v_lo) / 2 := by
    have hc : ContinuousAt (fun a : ℂ => (virXPrime a).re) 0 :=
      Complex.continuous_re.continuousAt.comp contDiffAt_virXPrime.continuousAt
    have h0 : (virXPrime 0).re < (xiStar + edgeF v_lo) / 2 := by
      rw [virXPrime_zero, Complex.ofReal_re]; linarith
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  obtain ⟨rG, hrG, hGball⟩ := Metric.eventually_nhds_iff_ball.mp hx'_hi_ev
  set a_cut : ℝ := min (min d.rAShrunk (s_cut ^ 2 / 32)) (min (min rU2 rM2) (min rX rG))
  have ha_pos : 0 < a_cut :=
    lt_min (lt_min d.rAShrunk_pos (by positivity)) (lt_min (lt_min hrU2 hrM2) (lt_min hrX hrG))
  set δ_lo : ℝ := (4 * π / 3) * ((edgeF v_lo - xiStar) / 2)
  have hδ_pos : 0 < δ_lo := by
    have hgap : 0 < edgeF v_lo - xiStar := sub_pos.mpr hedge_gap
    dsimp [δ_lo]; have := Real.pi_pos; positivity
  refine ⟨⟨s_cut, a_cut, v_lo, T1_lo, T1_hi, δ_lo, hs_pos, ha_pos, hv_pos, hT1_lo, hT1_hi, hδ_pos,
    hs_lt_s1, h3s_lt, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    ?_, ?_⟩⟩
  · intro a ha
    have haX : (a : ℂ) ∈ ball (0 : ℂ) rX := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨hre, hconj⟩ := hXball (a : ℂ) haX
    rw [Complex.conj_ofReal] at hconj
    exact ⟨hre, Complex.conj_eq_iff_im.mp hconj.symm⟩
  · intro a ha
    have haU2 : (a : ℂ) ∈ ball (0 : ℂ) rU2 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have haM2 : a ∈ ball (0 : ℝ) rM2 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have haG : (a : ℂ) ∈ ball (0 : ℂ) rG := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have haX : (a : ℂ) ∈ ball (0 : ℂ) rX := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hx'_im : (virXPrime (a : ℂ)).im = 0 := by
      have hconj := (hXball (a : ℂ) haX).2
      rw [Complex.conj_ofReal] at hconj
      exact Complex.conj_eq_iff_im.mp hconj.symm
    let T : ℝ → ℝ := fun s => (virV (s : ℂ) (a : ℂ)).re
    let T1 : ℝ → ℝ := fun s => (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re
    have hT0 : T 0 = 0 := by
      dsimp [T]
      have hodd := virV_neg 0 (a : ℂ)
      rw [neg_zero] at hodd
      have hv0 : virV 0 (a : ℂ) = 0 := by
        have h2 : (2 : ℂ) * virV 0 (a : ℂ) = 0 := by linear_combination hodd
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      simp [hv0]
    have hT_box : ∀ s ∈ Icc 0 (2 * s_cut), HasDerivAt T (T1 s) s ∧ T1_lo ≤ T1 s ∧ T1 s ≤ T1_hi ∧
        (virV (s : ℂ) (a : ℂ)).im = 0 ∧ (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0 := by
      intro s hs
      have hsU1 : (s : ℂ) ∈ ball (0 : ℂ) rU1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact hs.2.trans_lt h2s_U1
      have hp := hprod (hball1 hsU1) (hball2 haU2)
      have hV_diff : DifferentiableAt ℂ (fun σ => virV σ (a : ℂ)) (s : ℂ) :=
        (hp.1.1.differentiableAt (by simp)).comp (g := fun q : ℂ × ℂ => virV q.1 q.2)
          (f := fun σ => (σ, (a : ℂ))) (s : ℂ) (differentiableAt_id.prodMk (differentiableAt_const _))
      have hdT : HasDerivAt T (T1 s) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hV_diff.hasDerivAt.comp_ofReal)
      have hV_im : (virV (s : ℂ) (a : ℂ)).im = 0 := by
        have hc := hp.1.2.2
        simp only [Complex.conj_ofReal] at hc
        exact Complex.conj_eq_iff_im.mp hc.symm
      have hD_im : (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0 := by
        have hev_im : (fun t : ℝ => (virV (t : ℂ) (a : ℂ)).im) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds s (sub_pos.mpr (hs.2.trans_lt h2s_U1))] with t ht
          have htU1 : (t : ℂ) ∈ ball (0 : ℂ) rU1 := by
            rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
            have hdist : |t - s| < rU1 - s := by simpa [Real.dist_eq] using ht
            have hab : |t| ≤ |t - s| + |s| := by
              calc |t| = |(t - s) + s| := by ring_nf
                _ ≤ |t - s| + |s| := abs_add_le _ _
            rw [abs_of_nonneg hs.1] at hab
            linarith only [hdist, hab]
          have hpt := hprod (hball1 htU1) (hball2 haU2)
          have hc := hpt.1.2.2; simp only [Complex.conj_ofReal] at hc
          exact Complex.conj_eq_iff_im.mp hc.symm
        have hd_im : HasDerivAt (fun t : ℝ => (virV (t : ℂ) (a : ℂ)).im)
            (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im s :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hV_diff.hasDerivAt.comp_ofReal)
        exact hd_im.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_im)
      exact ⟨hdT, hp.2.1.1, hp.2.1.2, hV_im, hD_im⟩
    have hT_mvt : ∀ s ∈ Icc 0 (2 * s_cut), T1_lo * s ≤ T s ∧ T s ≤ T1_hi * s := by
      intro s hs
      have hd : ∀ t ∈ Icc (0 : ℝ) s, HasDerivWithinAt T (T1 t) (Icc 0 s) t := fun t ht =>
        (hT_box t ⟨ht.1, ht.2.trans hs.2⟩).1.hasDerivWithinAt
      have hlo := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 s)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hT_box t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).1.differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hT_box t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).1.deriv]
          exact (hT_box t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).2.1)
        0 ⟨le_rfl, hs.1⟩ s ⟨hs.1, le_rfl⟩ hs.1
      have hhi := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 s)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hT_box t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).1.differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hT_box t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).1.deriv]
          exact (hT_box t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).2.2.1)
        0 ⟨le_rfl, hs.1⟩ s ⟨hs.1, le_rfl⟩ hs.1
      rw [hT0, sub_zero, sub_zero] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hTpos : ∀ s ∈ Ioc 0 (2 * s_cut), 0 < T s := fun s hs =>
      lt_of_lt_of_le (mul_pos hT1_lo hs.1) (hT_mvt s ⟨hs.1.le, hs.2⟩).1
    have hv_lo_cut : v_lo ≤ T s_cut := (hT_mvt s_cut ⟨hs_pos.le, by linarith⟩).1
    have hphi_real : ∀ s ∈ Icc 0 (2 * s_cut), phiDual (T s) (virXPrime (a : ℂ)).re = a * s + s ^ 3 / 3 := by
      intro s hs
      have hsU1 : (s : ℂ) ∈ ball (0 : ℂ) rU1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact hs.2.trans_lt h2s_U1
      have hp := hprod (hball1 hsU1) (hball2 haU2)
      have hV_c : virV (s : ℂ) (a : ℂ) = (T s : ℂ) := Complex.ext rfl (hT_box s hs).2.2.2.1
      have hX_c : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hx'_im
      have hph := hp.2.2.2
      rw [hV_c, hX_c, virPhiDualC_ofReal] at hph
      have hre := congrArg Complex.re hph
      rw [Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re] at hre
      exact hre
    have hδ_cut : δ_lo ≤ (4 * π / 3) * (edgeF (T s_cut) - (virXPrime (a : ℂ)).re) := by
      have hF_ge : edgeF v_lo ≤ edgeF (T s_cut) :=
        edgeF_strictMonoOn.monotoneOn hv_pos.le (hv_pos.trans_le hv_lo_cut).le hv_lo_cut
      have hx'_lt : (virXPrime (a : ℂ)).re < (xiStar + edgeF v_lo) / 2 := hGball (a : ℂ) haG
      have hdiff : (edgeF v_lo - xiStar) / 2 ≤ edgeF (T s_cut) - (virXPrime (a : ℂ)).re := by linarith
      dsimp [δ_lo]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    refine ⟨hT0, hT_box, hTpos, hv_lo_cut, hphi_real, hδ_cut, fun s hs => ?_⟩
    have hTs_pos : 0 < T s := hTpos s hs
    have hTs_lt : T s < rT := by
      have h1 := (hT_mvt s ⟨hs.1.le, hs.2⟩).2
      have h2 : T1_hi * s ≤ T1_hi * (2 * s_cut) := mul_le_mul_of_nonneg_left hs.2 (by linarith)
      linarith
    have hTs_ball : T s ∈ ball (0 : ℝ) rT := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hTs_pos]; exact hTs_lt
    have hsM1 : s ∈ ball (0 : ℝ) rM1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hs.1.le]; exact hs.2.trans_lt h2s_M1
    refine ⟨hTball (T s) hTs_ball hTs_pos.le, ?_⟩
    have hm := hMprod (hMball1 hsM1) (hMball2 haM2) hs.1
    exact hm.2.2.2.2.2

/-! ### 2. Main general-weight saddle equivalence `gw_kedge_saddle` -/

/-- **General-weight saddle equivalence (`gw_kedge_saddle`, `cts:Kedge-signed`)**:
`O(c' ^ (-3 / 2))` equivalence between `gwKedgeEps prob.w (nullAmp prob) c' (c' ^ (-2)) (virXPrime a).re`
and `fsOpCh (fsChain hR1 hRR hUR) u (fun w => (gwHalfCubic prob hw).B c' a (lam * w))`
uniformly on `|a| < a_cut`. -/
theorem gw_kedge_saddle (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ a_cut c₀ C_ext : ℝ, 0 < a_cut ∧ a_cut ≤ (gwHalfCubic prob hw).rAShrunk ∧ 2 ≤ c₀ ∧
      (gwHalfCubic prob hw).n₀ ≤ c₀ ∧ 0 ≤ C_ext ∧
      ∀ {c' a : ℝ}, c₀ ≤ c' → |a| < a_cut →
        let d := gwHalfCubic prob hw
        let lam := c' ^ (-(1 / 3 : ℝ))
        let R_c := d.s₁ / lam
        let R₀ := HalfCubicInternal.Rs d / lam
        let u := d.uReal c' a
        ∀ (hR1 : 1 ≤ R_c) (hRR : R_c < R₀) (hUR : CtSd.kap * |u| ≤ R_c ^ 2 / 16),
          |gwKedgeEps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) (virXPrime (a : ℂ)).re -
            fsOpCh (fsChain hR1 hRR hUR) u (fun w => d.B c' a ((lam : ℂ) * w))| ≤
            C_ext * c' ^ (-(3 / 2 : ℝ)) := by
  let d := gwHalfCubic prob hw
  let gp := gwPoly prob hw
  obtain ⟨p⟩ := gwSaddleSetup prob hw
  obtain ⟨K0, K1, K2, L1, L2, hK0, hK1, hK2, hL1, hL2, hOsc_spec⟩ :=
    gwKedgeAmp0_oscAmpBound prob p.hv_pos
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  let c₀ : ℝ := max 2 (max d.n₀ (max (p.s_cut⁻¹ ^ 3) (32 * d.M_ψ / p.s_cut ^ 2 + 1)))
  have hc₀2 : 2 ≤ c₀ := le_max_left _ _
  have hc₀n : d.n₀ ≤ c₀ := (le_max_left d.n₀ _).trans (le_max_right (2 : ℝ) _)
  let Cb : ℝ := gp.M_G0 * (1 + virPoly.K_b) * Real.exp (3 * p.s_cut * d.M_ψ)
  have hCb : 0 ≤ Cb := by have := gp.hMG0; have := virPoly.hKb; positivity
  let scaleMax : ℝ := √(2 / 3) * q₀⁻¹
  let tailQ : ℝ := L2 / p.δ_lo ^ 2 + (3 / 2 : ℝ) * K1 / p.δ_lo ^ 2 +
    (1 / 2 : ℝ) * K0 * ((2 * π) / edgeF' p.v_lo) / p.δ_lo ^ 2 +
    (4 * π / 3) * K0 / p.δ_lo ^ 3
  have hF'v0 : 0 < edgeF' p.v_lo := edgeF'_pos p.hv_pos
  have htailQ_nn : 0 ≤ tailQ := by have := p.hδ_pos; dsimp [tailQ]; positivity
  let C_seg : ℝ := (1 / √π) * ((16 * (2 * Cb) / p.s_cut ^ (3 / 2 : ℝ) +
    1024 * (2 * Cb) / p.s_cut ^ (9 / 2 : ℝ)) * (32 / p.s_cut ^ (9 / 2 : ℝ)) +
    320000 * (2 * Cb) / p.s_cut ^ (9 / 2 : ℝ))
  let C_tail : ℝ := scaleMax * tailQ
  let M_B : ℝ := d.M_E + Rs d * d.M_O
  have hMB_nn : 0 ≤ M_B := add_nonneg d.hM_E (mul_nonneg (Real.sqrt_nonneg _) d.hM_O)
  let C_ray : ℝ := (128 / (3 * √π * p.s_cut ^ (9 / 2 : ℝ))) * M_B
  refine ⟨p.a_cut, c₀, C_seg + C_tail + C_ray, p.ha_pos, p.ha_shrunk, hc₀2, hc₀n,
    by have := p.hs_pos; have := Real.sqrt_pos.mpr Real.pi_pos; dsimp [C_seg, C_tail, C_ray, scaleMax]; positivity, ?_⟩
  intro c' a hc' ha d' lam R_c R₀ u hRc1 hRcR hURc
  have hc2 : 2 ≤ c' := hc₀2.trans hc'
  have hc1 : 1 ≤ c' := by linarith
  have hcpos : 0 < c' := by linarith
  have hcn0 : d.n₀ ≤ c' := hc₀n.trans hc'
  have hε_pos : 0 < c' ^ (-2 : ℝ) := Real.rpow_pos_of_pos hcpos _
  have hε_le : c' ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hcpos.le, Real.rpow_natCast,
      one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    nlinarith
  have hε_mem : c' ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hε_pos, by linarith⟩
  obtain ⟨hlam_pos, hlam_le1, hlam2, hlam3, _, _, _⟩ := rpow_lam_rels hc1
  have hlc : c' * lam ^ 3 = 1 := by dsimp [lam]; rw [hlam3, mul_inv_cancel₀ hcpos.ne']
  have hcs : p.s_cut⁻¹ ^ 3 ≤ c' :=
    ((le_max_left (p.s_cut⁻¹ ^ 3) _).trans ((le_max_right d.n₀ _).trans (le_max_right (2 : ℝ) _))).trans hc'
  have hRcut1 : 1 ≤ p.s_cut / lam := by
    rw [le_div_iff₀ hlam_pos, one_mul]
    have h1 : lam ^ 3 ≤ p.s_cut ^ 3 := by
      rw [hlam3]
      have hinv := (inv_le_inv₀ hcpos (pow_pos (inv_pos.mpr p.hs_pos) 3)).mpr hcs
      simpa [inv_pow] using hinv
    exact (pow_le_pow_iff_left₀ hlam_pos.le p.hs_pos.le (by norm_num : 3 ≠ 0)).mp h1
  let rr : ℝ := Real.sqrt (p.s_cut / lam)
  have hrr : 0 < rr := Real.sqrt_pos.mpr (by linarith)
  have hrr1 : 1 ≤ rr := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hRcut1
  have hrr2 : rr ^ 2 = p.s_cut / lam := Real.sq_sqrt (by positivity)
  have hsR : p.s_cut = lam * rr ^ 2 := by rw [hrr2, mul_div_cancel₀ _ hlam_pos.ne']
  have hRcut_lt : rr ^ 2 < 2 * rr ^ 2 := by linarith [pow_pos hrr 2]
  have hs_le_d : p.s_cut ≤ d.s₁ := by linarith [p.hs_lt_s1, d.hs₁]
  have hRcut_Rc : rr ^ 2 ≤ R_c := by rw [hrr2]; exact div_le_div_of_nonneg_right hs_le_d hlam_pos.le
  have hRcut_R₀ : rr ^ 2 < R₀ := hRcut_Rc.trans_lt hRcR
  have hRcut_pow9 : 1 / rr ^ 9 = p.s_cut ^ (-(9 / 2 : ℝ)) * c' ^ (-(3 / 2 : ℝ)) := by
    have hrc_eq : rr ^ 2 = p.s_cut * c' ^ (1 / 3 : ℝ) := by
      have hl : lam⁻¹ = c' ^ (1 / 3 : ℝ) := by
        have h1 : (c' ^ (1 / 3 : ℝ)) ^ 3 = c' := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le]; norm_num
        have h2 : (lam⁻¹) ^ 3 = c' := by
          rw [inv_pow, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hlc
        exact (pow_left_inj₀ (inv_nonneg.2 hlam_pos.le) (by positivity) (by norm_num : 3 ≠ 0)).mp (h2.trans h1.symm)
      rw [hrr2, div_eq_mul_inv, hl]
    have hrr9 : rr ^ 9 = (rr ^ 2) ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast rr 2, ← Real.rpow_mul hrr.le]; norm_num
    rw [hrr9, hrc_eq, Real.mul_rpow p.hs_pos.le (by positivity), ← Real.rpow_mul hcpos.le]
    rw [show (1 / 3 : ℝ) * (9 / 2 : ℝ) = 3 / 2 by norm_num]
    rw [one_div, mul_inv, ← Real.rpow_neg p.hs_pos.le, ← Real.rpow_neg hcpos.le]
  have hRcut_pow3 : 1 / rr ^ 3 ≤ p.s_cut ^ (-(3 / 2 : ℝ)) := by
    have hrr3 : rr ^ 3 = (rr ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast rr 2, ← Real.rpow_mul hrr.le]; norm_num
    have h1 : p.s_cut ^ (3 / 2 : ℝ) ≤ (rr ^ 2) ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow p.hs_pos.le ?_ (by norm_num)
      rw [hrr2, le_div_iff₀ hlam_pos]
      calc p.s_cut * lam ≤ p.s_cut * 1 := mul_le_mul_of_nonneg_left hlam_le1 p.hs_pos.le
        _ = p.s_cut := mul_one _
    rw [hrr3, one_div, Real.rpow_neg p.hs_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos p.hs_pos _) h1
  have hk0 : 0 < CtSd.kap := kap_pos
  let Ua : ℝ := a / (CtSd.kap * lam ^ 2)
  have hUa_eq : a = CtSd.kap * Ua * lam ^ 2 := by
    dsimp [Ua]
    have hden_ne : CtSd.kap * lam ^ 2 ≠ 0 := mul_ne_zero hk0.ne' (pow_ne_zero 2 hlam_pos.ne')
    calc a = (a / (CtSd.kap * lam ^ 2)) * (CtSd.kap * lam ^ 2) := (div_mul_cancel₀ a hden_ne).symm
      _ = CtSd.kap * (a / (CtSd.kap * lam ^ 2)) * lam ^ 2 := by ring
  have hMψ_cut : c'⁻¹ * d.M_ψ ≤ p.s_cut ^ 2 / 32 := by
    have hcψ : 32 * d.M_ψ / p.s_cut ^ 2 + 1 ≤ c' :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc'
    have h1 : 32 * d.M_ψ / p.s_cut ^ 2 ≤ c' := by linarith only [hcψ]
    rw [div_le_iff₀ (sq_pos_of_pos p.hs_pos)] at h1
    rw [inv_mul_eq_div, div_le_div_iff₀ hcpos (by norm_num : (0 : ℝ) < 32)]
    nlinarith only [h1]
  have ha_hc_mem : (a : ℂ) ∈ ball (0 : ℂ) d.r_a := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ha.trans_le (p.ha_shrunk.trans d.rAShrunk_lt.le)
  have ha_gp_mem : (a : ℂ) ∈ ball (0 : ℂ) gp.r_a := ball_subset_ball (min_le_left _ _) ha_hc_mem
  have hψ_im : (d.ψ c' (a : ℂ)).im = 0 :=
    d.hψ_real c' a hc1 (ha.trans_le (p.ha_shrunk.trans d.rAShrunk_lt.le))
  have hψ_nm : ‖d.ψ c' (a : ℂ)‖ ≤ d.M_ψ := d.hψ_bd c' (a : ℂ) hc1 ha_hc_mem
  have hUa_cut : CtSd.kap * |Ua| ≤ (rr ^ 2) ^ 2 / 16 := by
    have hden : 0 < CtSd.kap * lam ^ 2 := mul_pos hk0 (pow_pos hlam_pos 2)
    have h1 : CtSd.kap * |Ua| * lam ^ 2 = |a| := by
      dsimp [Ua]; rw [abs_div, abs_of_pos hden]
      calc CtSd.kap * (|a| / (CtSd.kap * lam ^ 2)) * lam ^ 2
          = (|a| / (CtSd.kap * lam ^ 2)) * (CtSd.kap * lam ^ 2) := by ring
        _ = |a| := div_mul_cancel₀ _ hden.ne'
    have ha16 : |a| ≤ p.s_cut ^ 2 / 16 := by linarith only [p.ha_sq, ha.le, sq_nonneg p.s_cut]
    rw [hsR] at ha16
    have h2 : (CtSd.kap * |Ua|) * lam ^ 2 ≤ ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by
      rw [h1]
      calc |a| ≤ (lam * rr ^ 2) ^ 2 / 16 := ha16
        _ = ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 (pow_pos hlam_pos 2)
  have hu_cut : CtSd.kap * |u| ≤ (rr ^ 2) ^ 2 / 16 := by
    have hu_rel : CtSd.kap * u * lam ^ 2 = a + c'⁻¹ * (d.ψ c' (a : ℂ)).re := by
      dsimp [u, HalfCubicData.uReal, HalfCubicData.aHat]
      rw [hlam2]
      simp only [CtSd.kap, CtAiry.kap, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have h2eq : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      have hceq : c' ^ (2 / 3 : ℝ) * c' ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hcpos]; norm_num
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c' ^ (2 / 3 : ℝ) *
            (a + c'⁻¹ * (d.ψ c' (a : ℂ)).re)) * c' ^ (-(2 / 3 : ℝ))
          = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c' ^ (2 / 3 : ℝ) * c' ^ (-(2 / 3 : ℝ))) *
              (a + c'⁻¹ * (d.ψ c' (a : ℂ)).re) := by ring
        _ = a + c'⁻¹ * (d.ψ c' (a : ℂ)).re := by rw [h2eq, hceq, one_mul, one_mul]
    have h1 : CtSd.kap * |u| * lam ^ 2 = |a + c'⁻¹ * (d.ψ c' (a : ℂ)).re| := by
      have h2 := congrArg abs hu_rel
      rw [abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (sq_pos_of_pos hlam_pos)] at h2
      exact h2
    have h2 : |a + c'⁻¹ * (d.ψ c' (a : ℂ)).re| ≤ p.s_cut ^ 2 / 16 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
      have hre : |(d.ψ c' (a : ℂ)).re| ≤ d.M_ψ := (Complex.abs_re_le_norm _).trans hψ_nm
      have ha32 : |a| ≤ p.s_cut ^ 2 / 32 := ha.le.trans p.ha_sq
      have hpm : c'⁻¹ * |(d.ψ c' (a : ℂ)).re| ≤ p.s_cut ^ 2 / 32 :=
        (mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr hcpos.le)).trans hMψ_cut
      linarith
    rw [hsR] at h2; rw [← h1] at h2
    have h3 : (CtSd.kap * |u|) * lam ^ 2 ≤ ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by
      calc CtSd.kap * |u| * lam ^ 2 ≤ (lam * rr ^ 2) ^ 2 / 16 := h2
        _ = ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by ring
    exact le_of_mul_le_mul_right h3 (pow_pos hlam_pos 2)
  have hRcut1_rr : 1 ≤ rr ^ 2 := by rwa [hrr2]
  have hu_cut_d : CtSd.kap * |u| ≤ (p.s_cut / lam) ^ 2 / 16 := by rwa [← hrr2]
  have hRcut_R0_d : p.s_cut / lam < Rs d / lam := by rwa [← hrr2]
  let ch_cut : Chain3 (2 * rr ^ 2) (((rr ^ 2 : ℝ) : ℂ) * d6) := fsChain hRcut1_rr hRcut_lt hu_cut
  let ch_cut_d : Chain3 R₀ (((p.s_cut / lam : ℝ) : ℂ) * d6) := fsChain hRcut1 hRcut_R0_d hu_cut_d
  have hch_congr : fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w)) =
      fsOpCh ch_cut_d u (fun w => d.B c' a ((lam : ℂ) * w)) := by
    dsimp [ch_cut, ch_cut_d]; unfold fsOpCh Chain3.intE fsChain
    split_ifs <;> simp [Chain3.int, chainA, chainB, lineInt, hrr2]
  -- Complex symbol `gs` on `ball 0 (3 * p.s_cut)`
  let gs : ℂ → ℂ := fun z =>
    gwPhaseFactor prob hw z (a : ℂ) * virEb c' z (a : ℂ) *
      Complex.exp (Complex.I * z * d.ψ c' (a : ℂ))
  have h3s_gp : 3 * p.s_cut < gp.r_s := p.h3s_lt.trans (half_lt_self gp.hrs)
  have hgs_diff : DifferentiableOn ℂ gs (ball 0 (3 * p.s_cut)) := by
    have hsub : ball (0 : ℂ) (3 * p.s_cut) ⊆ ball (0 : ℂ) gp.r_s := ball_subset_ball h3s_gp.le
    refine (((gp.hG_s _ ha_gp_mem).mono hsub).mul
      ((virPoly.hEb_s c' hc1 _ (ball_subset_ball gp.hra_le_vir ha_gp_mem)).mono
        (hsub.trans (ball_subset_ball gp.hrs_le_vir)))).mul ?_
    exact Complex.differentiable_exp.comp_differentiableOn
      ((differentiableOn_id.const_mul Complex.I).mul_const _)
  have hgs_bd : ∀ z ∈ ball (0 : ℂ) (3 * p.s_cut), ‖gs z‖ ≤ Cb := by
    intro z hz
    have hz_gp : z ∈ ball (0 : ℂ) gp.r_s := ball_subset_ball h3s_gp.le hz
    have hG := gp.hG_bd z hz_gp (a : ℂ) ha_gp_mem
    have hEb : ‖virEb c' z (a : ℂ)‖ ≤ 1 + virPoly.K_b := by
      have h1 := virPoly.hEb_bd c' z (a : ℂ) hc1 (ball_subset_ball gp.hrs_le_vir hz_gp)
        (ball_subset_ball gp.hra_le_vir ha_gp_mem)
      have hcinv : c'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      have hkb : virPoly.K_b * c'⁻¹ ≤ virPoly.K_b := by
        simpa using mul_le_mul_of_nonneg_left hcinv virPoly.hKb
      have htri := norm_sub_norm_le (virEb c' z (a : ℂ)) (1 : ℂ)
      rw [norm_one] at htri; linarith only [h1, hkb, htri]
    have hE_ψ : ‖Complex.exp (Complex.I * z * d.ψ c' (a : ℂ))‖ ≤ Real.exp (3 * p.s_cut * d.M_ψ) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.2
      calc (Complex.I * z * d.ψ c' (a : ℂ)).re ≤ ‖Complex.I * z * d.ψ c' (a : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖d.ψ c' (a : ℂ)‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        _ ≤ (3 * p.s_cut) * d.M_ψ := mul_le_mul (mem_ball_zero_iff.mp hz).le hψ_nm (norm_nonneg _)
            (mul_pos (by norm_num) p.hs_pos).le
    dsimp [gs, Cb]; rw [norm_mul, norm_mul]
    have h0 := mul_le_mul hG hEb (norm_nonneg _) gp.hMG0
    exact mul_le_mul h0 hE_ψ (norm_nonneg _) (mul_nonneg gp.hMG0 (add_nonneg zero_le_one virPoly.hKb))
  -- Scale `C_scale`, real amplitude `B_τ`, and `T` properties
  obtain ⟨hx'_lo, hx'_im⟩ := p.hx'_min ha
  let x' : ℝ := (virXPrime (a : ℂ)).re
  have hqx'_ge : q₀ ≤ nullAmp prob x' := (hq_bds hx'_lo).1
  have hqx'_pos : 0 < nullAmp prob x' := lt_of_lt_of_le hq0_pos hqx'_ge
  let C_scale : ℂ := Complex.exp (Complex.I * (π : ℂ) / 4) *
    (((√(2 * c' / 3) * (nullAmp prob x')⁻¹ : ℝ)) : ℂ)
  have hCscale_norm : ‖C_scale‖ ≤ scaleMax * c' ^ (1 / 2 : ℝ) := by
    have hexp_n : ‖Complex.exp (Complex.I * (π : ℂ) / 4)‖ = 1 := by
      rw [show Complex.I * (π : ℂ) / 4 = (((π / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsq_eq : √(2 * c' / 3) = √(2 / 3) * c' ^ (1 / 2 : ℝ) := by
      rw [show 2 * c' / 3 = (2 / 3) * c' by ring, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow c']
    dsimp [C_scale, scaleMax]
    rw [norm_mul, hexp_n, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsq_eq]
    have hinv_le : (nullAmp prob x')⁻¹ ≤ q₀⁻¹ := inv_anti₀ hq0_pos hqx'_ge
    calc √(2 / 3) * c' ^ (1 / 2 : ℝ) * (nullAmp prob x')⁻¹
        ≤ √(2 / 3) * c' ^ (1 / 2 : ℝ) * q₀⁻¹ := by gcongr
      _ = √(2 / 3) * q₀⁻¹ * c' ^ (1 / 2 : ℝ) := by ring
  let T : ℝ → ℝ := fun s => (virV (s : ℂ) (a : ℂ)).re
  let T1 : ℝ → ℝ := fun s => (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re
  obtain ⟨hT0, hT_s, hTpos, hv_lo_cut, hphi_real, hδ_at_cut, hm_th⟩ := p.hT_props ha
  let v₁ : ℝ := T p.s_cut
  have hv₁_pos : 0 < v₁ := hTpos p.s_cut ⟨p.hs_pos, by linarith only [p.hs_pos]⟩
  have hx'_lt_v1 : x' < edgeF v₁ := by
    have hpos_d : 0 < (4 * π / 3) * (edgeF v₁ - x') := p.hδ_pos.trans_le hδ_at_cut
    have h4pi : 0 < 4 * π / 3 := div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num)
    linarith [(mul_pos_iff_of_pos_left h4pi).mp hpos_d]
  -- Real integral rewrite and split at `v₁`
  let B_τ : ℝ → ℂ := fun v => C_scale * gwKedgeAmp0 prob (c' ^ (-2 : ℝ)) v
  have hint_real : IntegrableOn (fun v => B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi 0) := by
    have h0 : IntegrableOn (fun v => Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
        gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v) (Ioi 0) :=
      (gwKedgeEps_integrable_and_tau_eq prob c' hε_mem hx'_lo).1.const_mul _
    refine h0.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp [B_τ, C_scale]; unfold gwKedgeEpsIntegrand gwKedgeAmp0
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
  have hint_Ioc : IntegrableOn (fun v => B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioc 0 v₁) :=
    hint_real.mono_set Ioc_subset_Ioi_self
  have hint_Ioi : IntegrableOn (fun v => B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi v₁) :=
    hint_real.mono_set (Ioi_subset_Ioi hv₁_pos.le)
  have hsplit_int :
      Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v =
      (∫ v in (0 : ℝ)..v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) +
        ∫ v in Ioi v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) := by
    have heq_Ioi : Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v =
        ∫ v in Ioi (0 : ℝ), B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      dsimp [B_τ, C_scale]; unfold gwKedgeEpsIntegrand gwKedgeAmp0
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
    have huni : Ioi (0 : ℝ) = Ioc 0 v₁ ∪ Ioi v₁ := by
      ext v; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro hv; exact le_or_gt v v₁ |>.imp (fun h => ⟨hv, h⟩) id
      · rintro (⟨h, _⟩ | h); exact h; exact hv₁_pos.trans h
    rw [heq_Ioi, huni, MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
      intervalIntegral.integral_of_le hv₁_pos.le]
  -- Tail double-IBP on `gwKedgeAmp0 prob` then scale by `C_scale`
  obtain ⟨F1, F2, hOscB, hK0_bd, hK1_bd, hK2_bd, hL1_bd, hL2_bd⟩ := hOsc_spec hε_mem
  have hint_Bamp_Ioi : IntegrableOn (fun v => gwKedgeAmp0 prob (c' ^ (-2 : ℝ)) v *
      Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi v₁) := by
    have hCne : C_scale ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (by positivity))
    have hi : IntegrableOn (fun v => C_scale⁻¹ * (B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)))) (Ioi v₁) :=
      hint_Ioi.const_mul C_scale⁻¹
    refine hi.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp [B_τ]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hCne, one_mul]
  obtain ⟨hibp_eq, _, hibp_norm⟩ := phiDual_tail_ibp2 p.hv_pos hv_lo_cut hcpos hx'_lt_v1 hOscB hint_Bamp_Ioi
  let ϕ1 : ℝ → ℝ := fun v => (4 * π / 3) * (edgeF v - x')
  let ϕ2 : ℝ → ℝ := fun v => (4 * π / 3) * edgeF' v
  let ϕ3 : ℝ → ℝ := fun v => (4 * π / 3) * edgeF'' v
  let B_τ' : ℝ → ℂ := fun v => C_scale * F1 v
  have htail_Bτ : ∫ v in Ioi v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) =
      -(1 / (Complex.I * (c' : ℂ))) *
        (B_τ v₁ / (ϕ1 v₁ : ℂ) * Complex.exp (Complex.I * ((c' * phiDual v₁ x' : ℝ) : ℂ))) +
      (1 / (Complex.I * (c' : ℂ))) ^ 2 *
        (ibpH B_τ B_τ' ϕ1 ϕ2 v₁ / (ϕ1 v₁ : ℂ) * Complex.exp (Complex.I * ((c' * phiDual v₁ x' : ℝ) : ℂ))) +
      (1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale *
        ∫ v in Ioi v₁, ibpQ (gwKedgeAmp0 prob (c' ^ (-2 : ℝ))) F1 F2 ϕ1 ϕ2 ϕ3 v *
          Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) := by
    have hsc : ∫ v in Ioi v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) =
        C_scale * ∫ v in Ioi v₁, gwKedgeAmp0 prob (c' ^ (-2 : ℝ)) v *
          Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_; dsimp [B_τ]; ring
    rw [hsc, hibp_eq]; dsimp [B_τ, B_τ', ibpH]; ring
  -- Verify `hBT` on `(0, 2 * p.s_cut]`
  have hBT : ∀ s ∈ Ioc (0 : ℝ) (2 * p.s_cut),
      (C_scale * gwKedgeAmp0 prob (c' ^ (-2 : ℝ)) (T s)) * ((T1 s : ℝ) : ℂ) =
      (((√(c' / π) : ℝ) : ℂ) * Complex.exp (Complex.I * (π / 4 : ℝ))) * csr (s : ℂ) * gs (s : ℂ) := by
    intro s hs
    have hsI : s ∈ Icc 0 (2 * p.s_cut) := ⟨hs.1.le, hs.2⟩
    have hTs_pos : 0 < T s := hTpos s hs
    have hV_c : virV (s : ℂ) (a : ℂ) = (T s : ℂ) := Complex.ext rfl (hT_s s hsI).2.2.2.1
    have hX_c : virXPrime (a : ℂ) = (x' : ℂ) := Complex.ext rfl hx'_im
    have hy_c : yVirC (virV (s : ℂ) (a : ℂ)) = (lowerY (edgeF (T s)) : ℂ) := by
      rw [hV_c]; exact yVirC_ofReal_nonneg hTs_pos.le
    obtain ⟨hth_eq, hmgeo_eq⟩ := hm_th s hs
    have hExp_cancel : Complex.exp (Complex.I * (gwThetaOutC prob hw (virV (s : ℂ) (a : ℂ)) - (s : ℂ) * gwPsi prob hw 0 (a : ℂ))) *
        Complex.exp (-Complex.I * (s : ℂ) * (virPsi c' (a : ℂ) - virPsi 0 (a : ℂ))) *
        Complex.exp (Complex.I * (s : ℂ) * d.ψ c' (a : ℂ)) =
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (lowerY (edgeF (T s)) : ℂ))) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hV_c, hth_eq]
      have hsub := gwPsi_sub_zero prob hw hc2 (a : ℂ)
      change Complex.exp (Complex.I * ((Complex.arg _ : ℝ) - (s : ℂ) * gwPsi prob hw 0 (a : ℂ)) +
          -Complex.I * (s : ℂ) * (virPsi c' (a : ℂ) - virPsi 0 (a : ℂ)) +
          Complex.I * (s : ℂ) * gwPsi prob hw c' (a : ℂ)) = _
      congr 1; linear_combination Complex.I * (s : ℂ) * hsub
    have hcsr_s : csr (s : ℂ) = (√s : ℂ) := by
      unfold csr
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hs.1.le, Real.sqrt_eq_rpow]
    have hsqrt_F' : √s * √(edgeF' (T s) / s) = √(edgeF' (T s)) := by
      rw [Real.sqrt_div (edgeF'_pos hTs_pos).le, mul_comm, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs.1).ne']
    have hsqrt_c : √(c' / π) * √(2 * π / 3) = √(2 * c' / 3) := by
      rw [← Real.sqrt_mul (div_nonneg hcpos.le Real.pi_pos.le)]
      congr 1; field_simp [Real.pi_pos.ne']
    have hAmp_eq : gwAmpRatio prob (s : ℂ) (a : ℂ) =
        ((nullAmp prob (edgeF (T s)) / nullAmp prob x' *
          ((1 - Real.exp (-4 * π * x')) / (1 - Real.exp (-4 * π * edgeF (T s)))) ^ 2 : ℝ) : ℂ) := by
      unfold gwAmpRatio
      rw [hV_c, virEdgeFC_ofReal, hX_c, nullPolyExpC_ofReal, nullPolyExpC_ofReal]
      have h1 : (-4 * (π : ℂ) * (x' : ℂ)) = ((-4 * π * x' : ℝ) : ℂ) := by push_cast; ring
      have h2 : (-4 * (π : ℂ) * (edgeF (T s) : ℂ)) = ((-4 * π * edgeF (T s) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      unfold nullAmp; push_cast; ring
    have h1e_pos : 0 < 1 - Real.exp (-4 * π * edgeF (T s)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      have hge : xiStar ≤ edgeF (T s) := by
        rw [← edgeF_zero]; exact edgeF_strictMonoOn.monotoneOn le_rfl hTs_pos.le hTs_pos.le
      nlinarith only [Real.pi_pos, xiStar_pos, hge]
    have h1x_pos : 0 < 1 - Real.exp (-4 * π * x') := by
      rw [sub_pos, Real.exp_lt_one_iff]; nlinarith only [Real.pi_pos, xiStar_pos, hx'_lo]
    have hmgeo_amp : virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ) =
        ((√(2 * π / 3) * √(edgeF' (T s) / s) * T1 s * (nullAmp prob (edgeF (T s)) / nullAmp prob x') : ℝ) : ℂ) := by
      rw [hmgeo_eq, hAmp_eq, ← Complex.ofReal_mul]; congr 1
      set A : ℝ := 1 - Real.exp (-4 * π * edgeF (T s))
      set B : ℝ := 1 - Real.exp (-4 * π * x')
      have hAB : (A / B) ^ 2 * (B / A) ^ 2 = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ h1x_pos.ne', div_self h1e_pos.ne', one_pow]
      change (√(2 * π / 3) * √(edgeF' (T s) / s) * T1 s * (A / B) ^ 2) *
          (nullAmp prob (edgeF (T s)) / nullAmp prob x' * (B / A) ^ 2) = _
      calc (√(2 * π / 3) * √(edgeF' (T s) / s) * T1 s * (A / B) ^ 2) *
            (nullAmp prob (edgeF (T s)) / nullAmp prob x' * (B / A) ^ 2)
          = (√(2 * π / 3) * √(edgeF' (T s) / s) * T1 s * (nullAmp prob (edgeF (T s)) / nullAmp prob x')) *
              ((A / B) ^ 2 * (B / A) ^ 2) := by ring
        _ = _ := by rw [hAB, mul_one]
    have hgs_eq_s : gs (s : ℂ) = (virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ)) *
        lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF (T s)) : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (lowerY (edgeF (T s)) : ℂ))) : ℂ)) := by
      dsimp [gs]; unfold gwPhaseFactor virEb
      simp only [hc2, ↓reduceIte]; rw [hy_c]
      calc (virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ) *
              Complex.exp (Complex.I * (gwThetaOutC prob hw (virV (s : ℂ) (a : ℂ)) - (s : ℂ) * gwPsi prob hw 0 (a : ℂ)))) *
            (lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF (T s)) : ℂ)) ^ 2 *
              Complex.exp (-Complex.I * (s : ℂ) * (virPsi c' (a : ℂ) - virPsi 0 (a : ℂ)))) *
            Complex.exp (Complex.I * (s : ℂ) * d.ψ c' (a : ℂ))
          = (virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ)) *
              lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF (T s)) : ℂ)) ^ 2 *
              (Complex.exp (Complex.I * (gwThetaOutC prob hw (virV (s : ℂ) (a : ℂ)) - (s : ℂ) * gwPsi prob hw 0 (a : ℂ))) *
                Complex.exp (-Complex.I * (s : ℂ) * (virPsi c' (a : ℂ) - virPsi 0 (a : ℂ))) *
                Complex.exp (Complex.I * (s : ℂ) * d.ψ c' (a : ℂ))) := by ring
        _ = _ := by rw [hExp_cancel]
    rw [hgs_eq_s, hmgeo_amp, hcsr_s]
    dsimp [C_scale]; unfold gwKedgeAmp0
    have hpi4 : Complex.I * (π : ℂ) / 4 = Complex.I * ((π / 4 : ℝ) : ℂ) := by push_cast; ring
    have hreal_id : √(2 * c' / 3) * (nullAmp prob x')⁻¹ * (nullAmp prob (edgeF (T s)) * √(edgeF' (T s))) * T1 s =
        √(c' / π) * √s * (√(2 * π / 3) * √(edgeF' (T s) / s) * T1 s * (nullAmp prob (edgeF (T s)) / nullAmp prob x')) := by
      rw [← hsqrt_c, ← hsqrt_F']; ring
    rw [hpi4]
    calc Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * ((√(2 * c' / 3) * (nullAmp prob x')⁻¹ : ℝ) : ℂ) *
            (lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF (T s)) : ℂ)) ^ 2 *
              Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
                (Complex.I * (lowerY (edgeF (T s)) : ℂ))) : ℂ)) *
              ((nullAmp prob (edgeF (T s)) * √(edgeF' (T s)) : ℝ) : ℂ)) * ((T1 s : ℝ) : ℂ)
        = Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
            ((√(2 * c' / 3) * (nullAmp prob x')⁻¹ * (nullAmp prob (edgeF (T s)) * √(edgeF' (T s))) * T1 s : ℝ) : ℂ) *
            lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF (T s)) : ℂ)) ^ 2 *
            Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
              (Complex.I * (lowerY (edgeF (T s)) : ℂ))) : ℂ)) := by push_cast; ring
      _ = _ := by rw [hreal_id]; push_cast; ring
  -- Call `kedge_head_seg_join`
  obtain ⟨R_head, hjoin_head, hRhead_bd⟩ := kedge_head_seg_join p.hs_pos p.hT1_lo hCb
    (fun hε v hv => gwKedgeAmp0_differentiableAt prob hε hv) hc1 (ha.le.trans p.ha_sq)
    hT0 (fun s hs => ⟨(hT_s s hs).1, (hT_s s hs).2.1⟩) hTpos hv_lo_cut hphi_real
    hrr hrr1 hlam_pos hlam2 hlam3 hlc hRcut1 hrr2 hsR hRcut_lt hRcut1_rr hRcut_pow9 hRcut_pow3
    hUa_eq hUa_cut hu_cut hψ_im
    (fun z hz => by rw [gwHalfCubic_B_eq prob hw hc1 ha_hc_mem (hz.trans p.h3s_lt)])
    hgs_diff hgs_bd hBT hε_mem hOscB hint_Ioc
  set chint := ch_cut.intE u (fun w => csr w * d.B c' a ((lam : ℂ) * w))
  let N1 : ℂ := ((1 / √π : ℝ) : ℂ) * Complex.exp (Complex.I * (π / 4 : ℝ))
  set Qtail := ∫ v in Ioi v₁, ibpQ (gwKedgeAmp0 prob (c' ^ (-2 : ℝ))) F1 F2 ϕ1 ϕ2 ϕ3 v *
    Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))
  have hjoin : Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
      ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v =
      N1 * chint + (R_head + (1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale * Qtail)) := by
    rw [hsplit_int, htail_Bτ]
    linear_combination hjoin_head
  have hfsOp : -(N1 * chint).re = fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w)) := by
    unfold fsOpCh; dsimp [N1, chint]; rw [mul_assoc, Complex.re_ofReal_mul]; ring
  set Rest := R_head + (1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale * Qtail)
  have hdiff1 : gwKedgeEps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
      fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w)) = -Rest.re := by
    unfold gwKedgeEps
    have hre_lhs : -(√(2 * c' / 3)) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v).re =
        -(Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v).re := by
      have he : Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v =
          ((√(2 * c' / 3) : ℝ) : ℂ) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v) := by ring
      rw [he, Complex.re_ofReal_mul]; ring
    rw [hre_lhs, hjoin, Complex.add_re, ← hfsOp]; ring
  have hRest_bd : ‖Rest‖ ≤ (C_seg + C_tail) * c' ^ (-(3 / 2 : ℝ)) := by
    have hIc2 : ‖(1 / (Complex.I * (c' : ℂ))) ^ 2‖ = c' ^ (-2 : ℝ) := by
      rw [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hcpos, one_div, inv_pow,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hcpos.le, Real.rpow_natCast]
    have hQtail_bd : ‖Qtail‖ ≤ tailQ := by
      refine hibp_norm.trans ?_
      have hδ_le : p.δ_lo ≤ ϕ1 v₁ := hδ_at_cut
      have h1 : hOscB.L2 / ϕ1 v₁ ^ 2 ≤ L2 / p.δ_lo ^ 2 :=
        div_le_div₀ hL2 hL2_bd (sq_pos_of_pos p.hδ_pos) (pow_le_pow_left₀ p.hδ_pos.le hδ_le 2)
      have h2 : (3 / 2 : ℝ) * hOscB.K1 / ϕ1 v₁ ^ 2 ≤ (3 / 2 : ℝ) * K1 / p.δ_lo ^ 2 :=
        div_le_div₀ (by positivity) (by linarith only [hK1_bd]) (sq_pos_of_pos p.hδ_pos) (pow_le_pow_left₀ p.hδ_pos.le hδ_le 2)
      have h3 : (1 / 2 : ℝ) * hOscB.K0 * (2 * π / edgeF' p.v_lo) / ϕ1 v₁ ^ 2 ≤
          (1 / 2 : ℝ) * K0 * (2 * π / edgeF' p.v_lo) / p.δ_lo ^ 2 :=
        div_le_div₀ (by positivity) (by
          have hpi : 0 < 2 * π / edgeF' p.v_lo := div_pos (mul_pos (by norm_num) Real.pi_pos) hF'v0
          nlinarith only [hpi, hK0_bd]) (sq_pos_of_pos p.hδ_pos) (pow_le_pow_left₀ p.hδ_pos.le hδ_le 2)
      have h4 : (4 * π / 3) * hOscB.K0 / ϕ1 v₁ ^ 3 ≤ (4 * π / 3) * K0 / p.δ_lo ^ 3 :=
        div_le_div₀ (by positivity) (by nlinarith only [Real.pi_pos, hK0_bd]) (pow_pos p.hδ_pos 3)
          (pow_le_pow_left₀ p.hδ_pos.le hδ_le 3)
      dsimp [tailQ]; linarith only [h1, h2, h3, h4]
    have hc_mul_pow : c' ^ (-2 : ℝ) * c' ^ (1 / 2 : ℝ) = c' ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hcpos]; norm_num
    have ht4 : ‖(1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale * Qtail)‖ ≤ C_tail * c' ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, hIc2]
      calc c' ^ (-2 : ℝ) * (‖C_scale‖ * ‖Qtail‖)
          ≤ c' ^ (-2 : ℝ) * (scaleMax * c' ^ (1 / 2 : ℝ) * tailQ) := by gcongr
        _ = (scaleMax * tailQ) * (c' ^ (-2 : ℝ) * c' ^ (1 / 2 : ℝ)) := by ring
        _ = C_tail * c' ^ (-(3 / 2 : ℝ)) := by rw [hc_mul_pow]
    dsimp [Rest, C_seg]
    exact (norm_add_le _ _).trans (by linarith only [hRhead_bd, ht4])
  have hB_c : ContinuousOn (fun w : ℂ => d.B c' a ((lam : ℂ) * w)) (ball 0 R₀) := by
    intro w hw
    have hwn : ‖(lam : ℂ) * w‖ ^ 2 < d.r_q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have h1 : lam * ‖w‖ < Rs d := by
        have hlt : ‖w‖ < Rs d / lam := mem_ball_zero_iff.mp hw
        calc lam * ‖w‖ < lam * (Rs d / lam) := mul_lt_mul_of_pos_left hlt hlam_pos
          _ = Rs d := mul_div_cancel₀ _ hlam_pos.ne'
      calc (lam * ‖w‖) ^ 2 < Rs d ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
        _ = rsSq d := (radii_chain d).2.2.2.2.2.2.2.2.2.2
        _ < d.r_q := by
            have rc := radii_chain d
            linarith only [rc.2.2.2.2.1, rc.2.2.2.2.2.1, rc.2.2.2.2.2.2.1,
              rc.2.2.2.2.2.2.2.1, rc.2.2.2.2.2.2.2.2.1]
    have hq_mem : ((lam : ℂ) * w) ^ 2 ∈ ball (0 : ℂ) d.r_q := by
      simpa [mem_ball_zero_iff, norm_pow] using hwn
    have hdE := ((d.hE_q c' (a : ℂ) hc1 ha_hc_mem _ hq_mem).differentiableAt
      (isOpen_ball.mem_nhds hq_mem)).continuousAt
    have hdO := ((d.hO_q c' (a : ℂ) hc1 ha_hc_mem _ hq_mem).differentiableAt
      (isOpen_ball.mem_nhds hq_mem)).continuousAt
    have hsq : ContinuousAt (fun z : ℂ => ((lam : ℂ) * z) ^ 2) w := by fun_prop
    refine ((hdE.comp_of_eq hsq rfl).add ((by fun_prop : ContinuousAt (fun z : ℂ => Complex.I * ((lam : ℂ) * z)) w).mul
      (hdO.comp_of_eq hsq rfl))).continuousWithinAt
  have hB_bd : ∀ w ∈ ball (0 : ℂ) R₀, ‖d.B c' a ((lam : ℂ) * w)‖ ≤ M_B := fun w hw => by
    have hlt : ‖(lam : ℂ) * w‖ < Rs d := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have hwlt : ‖w‖ < Rs d / lam := mem_ball_zero_iff.mp hw
      have := mul_lt_mul_of_pos_left hwlt hlam_pos
      rwa [mul_div_cancel₀ _ hlam_pos.ne'] at this
    have hwn : ‖(lam : ℂ) * w‖ ^ 2 < d.r_q :=
      (pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)).trans
        (by rw [(radii_chain d).2.2.2.2.2.2.2.2.2.2]; have rc := radii_chain d
            linarith only [rc.2.2.2.2.1, rc.2.2.2.2.2.1, rc.2.2.2.2.2.2.1, rc.2.2.2.2.2.2.2.1, rc.2.2.2.2.2.2.2.2.1])
    have hq_mem : ((lam : ℂ) * w) ^ 2 ∈ ball (0 : ℂ) d.r_q := by
      simpa [mem_ball_zero_iff, norm_pow] using hwn
    have hE := d.hE_bd c' (((lam : ℂ) * w) ^ 2) (a : ℂ) hc1 hq_mem ha_hc_mem
    have hO := d.hO_bd c' (((lam : ℂ) * w) ^ 2) (a : ℂ) hc1 hq_mem ha_hc_mem
    unfold HalfCubicData.B
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have : ‖(lam : ℂ) * w‖ * ‖d.O c' (((lam : ℂ) * w) ^ 2) (a : ℂ)‖ ≤ Rs d * d.M_O :=
      mul_le_mul hlt.le hO (norm_nonneg _) (Real.sqrt_nonneg _)
    dsimp [M_B]; linarith only [hE, this]
  have hray := fsOpCh_ray_tail_le p.hs_pos hs_le_d hc1 hlam_pos hlc hRcut1 hRcut_R0_d hu_cut_d
    hRc1 hRcR hURc hMB_nn hB_c hB_bd
  rw [← hch_congr] at hray
  have h1 : |gwKedgeEps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
      fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))| ≤ (C_seg + C_tail) * c' ^ (-(3 / 2 : ℝ)) := by
    rw [hdiff1, abs_neg]
    exact (Complex.abs_re_le_norm Rest).trans hRest_bd
  have htri : |gwKedgeEps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
      fsOpCh (fsChain hRc1 hRcR hURc) u (fun w => d.B c' a ((lam : ℂ) * w))| ≤
      |gwKedgeEps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
        fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))| +
      |fsOpCh (fsChain hRc1 hRcR hURc) u (fun w => d.B c' a ((lam : ℂ) * w)) -
        fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))| := by
    refine (abs_sub_le _ (fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))) _).trans_eq ?_
    congr 1; exact abs_sub_comm _ _
  calc _ ≤ (C_seg + C_tail) * c' ^ (-(3 / 2 : ℝ)) + C_ray * c' ^ (-(3 / 2 : ℝ)) :=
        htri.trans (add_le_add h1 (by simpa [C_ray] using hray))
    _ = (C_seg + C_tail + C_ray) * c' ^ (-(3 / 2 : ℝ)) := by ring

end
end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_kedge_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_kedge_saddle
