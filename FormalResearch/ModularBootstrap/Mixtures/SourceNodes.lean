module

public import FormalResearch.ModularBootstrap.Mixtures.SourceQuadLine
public import FormalResearch.ModularBootstrap.Mixtures.SourceArc
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBBand
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuantC1Airy
public import FormalResearch.TwoEdgeBootstrap.Bootstrap
public import FormalResearch.TwoEdgeBootstrap.WeakFeedback

/-!
# Node-Sum Bounds and `BootstrapHBInstance` Construction for Signed Common Sources

Adapts `virasoroBootstrapParamsFor`, `virasoro_band_sums_le`, `virasoro_pnodes_lb_and_theta`,
`virasoro_uT_range_of_violator`, `virasoro_sigma_arc_of_scale`, and `virasoro_bootstrapHB_of_YVFor`
from `ConcreteBootstrap.BootstrapHB` to `C : CommonSource` (`C.src`) with `Q : LemmaQSrcData C`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open Crossing PoissonJensen TipFront ConcreteBootstrap FixedWeightTip FixedWeightBand WeightAxioms
open FormalResearch.ModularBootstrap.Chart

/-! ### Section 1: Concrete `BootstrapParams` for `CommonSource` -/

/-- Concrete `BootstrapParams` for `(P, Q) = (1, 0)` on `C : CommonSource` at scale `b > 0`. -/
noncomputable def bootstrapParamsForSrc {C : CommonSource} (Q : LemmaQSrcData C)
    (b : ℝ) (hb : 0 < b)
    (C_fb : ℝ) (hC_fb : 1 ≤ C_fb)
    (C_gap κ_gap : ℝ) (_hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap) :
    BootstrapParams where
  b := b
  C_a := max virasoroArcCovConst (4 * Real.exp (6 / 5) + 3 * Q.C0)
  C_unc := Q.arcUncConst
  C_1 := quantC1C1
  w_star := quantC1WStar
  κ_star := quantC1KappaStar
  C_α := 0
  C_fb := C_fb
  D_1 := 1
  η_0 := quantC1Eta0
  δ_star := quantC1DeltaStar
  κ := κ_gap
  C_0 := max 1 C_gap
  C_L := 5 * C_fb
  γ := 1
  k_0 := 5
  hb := hb
  hCa := le_trans virasoroArcCovConst_pos.le (le_max_left _ _)
  hCunc := Q.arcUncConst_pos.le
  hC1 := quantC1C1_pos
  hw_star := quantC1WStar_pos
  hκ_star := quantC1KappaStar_pos
  hCα := le_rfl
  hCfb := hC_fb
  hD1 := zero_le_one
  hη0 := quantC1Eta0_pos
  hδ_star := quantC1DeltaStar_pos
  hκ := hκ_gap
  hC0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  hCL := by linarith
  hγ := zero_le_one
  hk0 := by omega

/-! ### Section 2: Unconditional Band-Moment Bounds (`B_1 ≤ 1`, `B_2 ≤ 2`) -/

/-- Unconditional band bounds with vacuum slack `η` at the level-one cutoff `A_thr = virasoroAThr`
(`band_sums_le_src_thr_slack`): `B₁ ≤ 1`, `B₂ ≤ 2 + η`. Zero slack is `band_sums_le_src`. -/
lemma band_sums_le_src_slack {C : CommonSource} (Q : LemmaQSrcData C) {c' R T η : ℝ}
    (hc' : Q.cQ ≤ c') (hR_thr : virasoroAThr ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hdl : deltaLobeSrc C.src Q.r_1 c' g < 1 / 2)
    (hT_lo : virasoroDeltaChart c' 0 ≤ T)
    (hT_hi : T ≤ virasoroDeltaChart c' (-virasoroAThr)) :
    bandB1Src C.src c' R T g ≤ 1 ∧ bandB2Src C.src c' R g ≤ 2 + η :=
  band_sums_le_src_thr_slack Q virasoroAThr_pos hc' hR_thr hR_ub hg hdl hT_lo hT_hi

/-- Unconditional band bounds `B₁ ≤ 1`, `B₂ ≤ 2` at the level-one cutoff `A_thr = virasoroAThr`
(`band_sums_le_src_thr`): the case `η = 0` of `band_sums_le_src_slack`. -/
lemma band_sums_le_src {C : CommonSource} (Q : LemmaQSrcData C) {c' R T : ℝ}
    (hc' : Q.cQ ≤ c') (hR_thr : virasoroAThr ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsWeaklyFeasible (c' / 12) T g)
    (hdl : deltaLobeSrc C.src Q.r_1 c' g < 1 / 2)
    (hT_lo : virasoroDeltaChart c' 0 ≤ T)
    (hT_hi : T ≤ virasoroDeltaChart c' (-virasoroAThr)) :
    bandB1Src C.src c' R T g ≤ 1 ∧ bandB2Src C.src c' R g ≤ 2 := by
  obtain ⟨h1, h2⟩ := band_sums_le_src_slack Q hc' hR_thr hR_ub (Q.isSlackZero hc' hg) hdl hT_lo hT_hi
  exact ⟨h1, by linarith [h2]⟩

/-! ### Section 3: Node-Sum Lower Bounds (`hP_nodes_lb_hb` and `P_theta_bound`) -/

private lemma psiTildeSrc_real_mv_sub {src : ShiftSource} {c' R_dom : ℝ} {g : ℝ → ℝ}
    (hΨ_an : AnalyticOnNhd ℂ (psiTildeSrc src c' g) (closedBall (0 : ℂ) R_dom))
    (_hΨ_real : ∀ x ∈ Icc (-R_dom) R_dom, (psiTildeSrc src c' g (x : ℂ)).im = 0)
    {a b : ℝ} (hab : a ≤ b) (ha : -R_dom ≤ a) (hb : b ≤ R_dom) (C₁ : ℝ) (_hC1_nn : 0 ≤ C₁)
    (hder : ∀ x ∈ Icc a b, ‖deriv (psiTildeSrc src c' g) (x : ℂ)‖ ≤ C₁) :
    |(psiTildeSrc src c' g (b : ℂ)).re - (psiTildeSrc src c' g (a : ℂ)).re| ≤ C₁ * (b - a) := by
  have hΨ_diff : ∀ t ∈ Icc a b,
      HasDerivAt (fun x : ℝ => (psiTildeSrc src c' g (x : ℂ)).re)
        ((deriv (psiTildeSrc src c' g) (t : ℂ)).re) t := by
    intro t ht
    have ht_ball : (t : ℂ) ∈ closedBall (0 : ℂ) R_dom := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc : HasDerivAt (psiTildeSrc src c' g) (deriv (psiTildeSrc src c' g) (t : ℂ)) (t : ℂ) :=
      (hΨ_an (t : ℂ) ht_ball).differentiableAt.hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc.comp_ofReal
  have hcont_der : ContinuousOn (fun t : ℝ => (deriv (psiTildeSrc src c' g) (t : ℂ)).re) (Icc a b) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine hΨ_an.deriv.continuousOn.comp continuous_ofReal.continuousOn fun t ht => ?_
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hftc : (psiTildeSrc src c' g (b : ℂ)).re - (psiTildeSrc src c' g (a : ℂ)).re =
      ∫ t in a..b, (deriv (psiTildeSrc src c' g) (t : ℂ)).re :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hΨ_diff t (Set.uIcc_of_le hab ▸ ht))
      (hcont_der.intervalIntegrable_of_Icc hab)).symm
  have h_norm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t : ℝ => (deriv (psiTildeSrc src c' g) (t : ℂ)).re) (μ := volume) hab
  rw [← hftc, Real.norm_eq_abs] at h_norm
  have hint_bd : ∫ t in a..b, ‖(deriv (psiTildeSrc src c' g) (t : ℂ)).re‖ ≤ ∫ _ in a..b, C₁ := by
    refine intervalIntegral.integral_mono_on hab
      ((continuous_norm.comp_continuousOn hcont_der).intervalIntegrable_of_Icc hab)
      intervalIntegrable_const fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hder t ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_bd
  have hle := h_norm.trans hint_bd
  linarith [hle]

private lemma pnodes_lower_aux_src {C : CommonSource} (Q : LemmaQSrcData C)
    {c' R T ℓ η : ℝ} {N : ℕ}
    (hc' : Q.cQ ≤ c') (hR_48 : 48 ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hT_hi : T ≤ virasoroDeltaChart c' (-virasoroAThr))
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_a1 : T < virasoroDeltaChart c' (airyZero 1))
    (hB2 : QuantC1B2Holds (psiTildeSrc C.src c' g) (virasoroUT c' T))
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -airyZero n < R))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_le : ℓ ≤ min quantC1DeltaStar (min quantC1Eta0 1))
    (k : ℕ) (_hk_ub : (k : ℝ) ≤ R / 5) :
    (1 + airyZero 1 / R) ^ (k + 1) *
        (psiTildeSrc C.src c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re / quantC1WStar ≤
      pNodesSrc C.src c' R ℓ g k N := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hR_pos : 0 < R := by linarith
  have hA2_nn : 0 ≤ Q.AC c' ^ 2 := sq_nonneg _
  obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
  obtain ⟨ha2_lo, ha2_hi⟩ := airyZero_two
  have hAThr_eq : virasoroAThr = -airyZero 1 + 1 := by
    unfold virasoroAThr; rw [abs_of_neg (by linarith)]
  have hu_mem := Q.UT_between hc'_pos
    (by linarith : -(Q.AC c' ^ 2) ≤ -virasoroAThr)
    (le_rfl : Q.AC c' ^ 2 ≤ Q.AC c' ^ 2)
    (by linarith : -virasoroAThr ≤ Q.AC c' ^ 2) hT_A2 hT_hi
  set u_T := virasoroUT c' T
  have ha1_lt_uT : airyZero 1 < u_T := by
    by_contra hle
    have := (Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith [hu_mem.1.1], hu_mem.1.2⟩ ⟨by linarith, by linarith⟩ (not_lt.mp hle)
    linarith [hT_a1, hu_mem.2]
  have huT_le_a1_half : u_T ≤ airyZero 1 + 1 / 2 := by
    have h1 := hB2.1
    have h2 : min quantC1DeltaStar (min quantC1Eta0 1) ≤ 1 / 2 :=
      (min_le_left _ _).trans quantC1DeltaStar_le
    linarith
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]
    refine ⟨le_rfl, (hN 1 le_rfl).mpr (by linarith)⟩
  have h_sum_split : pNodesSrc C.src c' R ℓ g k N =
      (shiftedFunSrc C.src c' R ℓ g k (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 +
      ∑ n ∈ (Finset.Icc 1 N).erase 1,
        (shiftedFunSrc C.src c' R ℓ g k (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 := by
    unfold pNodesSrc; exact (Finset.add_sum_erase _ _ h1_mem).symm
  have h_tail_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).erase 1,
      (shiftedFunSrc C.src c' R ℓ g k (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 := by
    refine Finset.sum_nonneg fun n hn => ?_
    rw [Finset.mem_erase, Finset.mem_Icc] at hn
    have hn2 : 2 ≤ n := by omega
    have han_negR : -R < airyZero n := by
      have := (hN n hn.2.1).mp hn.2.2; linarith
    have han_le_a2 : airyZero n ≤ airyZero 2 := airyZero_anti (by omega) (by omega : 2 ≤ n)
    have hℓ_half : ℓ ≤ 1 / 2 := hℓ_le.trans ((min_le_left _ _).trans quantC1DeltaStar_le)
    have harg_le : airyZero n + ℓ ≤ u_T := by linarith
    have harg_abs : |airyZero n + ℓ| ≤ Q.AC c' ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hT_le_Δ : T ≤ virasoroDeltaChart c' (airyZero n + ℓ) := by
      rw [← hu_mem.2]
      exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
        (abs_le.mp harg_abs) ⟨by linarith [hu_mem.1.1], by linarith [hu_mem.1.2]⟩ harg_le
    have hΨ_nn : 0 ≤ (psiTildeSrc C.src c' g ((airyZero n + ℓ : ℝ) : ℂ)).re :=
      (Q.part3 hc' hg).1 (airyZero n + ℓ) harg_abs hT_le_Δ
    have hpow_nn : 0 ≤ (1 + airyZero n / R) ^ (k + 1) := by
      refine pow_nonneg ?_ _
      rw [show (1 : ℝ) + airyZero n / R = (R + airyZero n) / R by field_simp [hR_pos.ne'] ]
      exact div_nonneg (by linarith) hR_pos.le
    have hrew : (shiftedFunSrc C.src c' R ℓ g k (airyZero n : ℂ)).re =
        (1 + airyZero n / R) ^ (k + 1) *
          (psiTildeSrc C.src c' g ((airyZero n + ℓ : ℝ) : ℂ)).re := by
      unfold shiftedFunSrc
      have h1 : ((1 + (airyZero n : ℂ) / (R : ℂ)) ^ (k + 1)) =
          (((1 + airyZero n / R) ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, show (airyZero n : ℂ) + (ℓ : ℂ) = ((airyZero n + ℓ : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [hrew]
    exact div_nonneg (mul_nonneg hpow_nn hΨ_nn) (sq_nonneg _)
  have h1_rew : (shiftedFunSrc C.src c' R ℓ g k (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 =
      (1 + airyZero 1 / R) ^ (k + 1) *
        (psiTildeSrc C.src c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re / quantC1WStar := by
    unfold shiftedFunSrc quantC1WStar
    have h1 : ((1 + (airyZero 1 : ℂ) / (R : ℂ)) ^ (k + 1)) =
        (((1 + airyZero 1 / R) ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, show (airyZero 1 : ℂ) + (ℓ : ℂ) = ((airyZero 1 + ℓ : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  linarith [h_sum_split, h_tail_nn, h1_rew]

lemma pnodes_lb_and_thetaSrc {C : CommonSource} (Q : LemmaQSrcData C)
    {c' R T η : ℝ} {N : ℕ}
    (hc' : Q.cQ ≤ c') (hR_48 : 48 ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hT_hi : T ≤ virasoroDeltaChart c' (-virasoroAThr))
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) ≤ T)
    (hT_a1 : T < virasoroDeltaChart c' (airyZero 1))
    (hB2 : QuantC1B2Holds (psiTildeSrc C.src c' g) (virasoroUT c' T))
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -airyZero n < R))
    (P : BootstrapParams)
    (hP_C1 : P.C_1 = quantC1C1) (hP_w : P.w_star = quantC1WStar)
    (hP_κ : P.κ_star = quantC1KappaStar) (hP_δ : P.δ_star = quantC1DeltaStar)
    (hP_η : P.η_0 = quantC1Eta0) (_hP_k0 : P.k_0 = 5) :
    (∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 →
      ℓ ∈ Icc (P.D_1 * c' ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
      -tebLambdaN P 0 * ℓ - P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤ pNodesSrc C.src c' R ℓ g k N) ∧
    (∀ k : ℕ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 →
      tebThetaHB P 0 * (virasoroUT c' T - airyZero 1) ∈
        Icc (P.D_1 * c' ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
      (P.κ_star / (4 * P.w_star)) * (virasoroUT c' T - airyZero 1) -
        P.C_α * R ^ (3 / 2 : ℝ) * 0 ≤
        pNodesSrc C.src c' R (tebThetaHB P 0 * (virasoroUT c' T - airyZero 1)) g k N) := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hR_pos : 0 < R := by linarith
  obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
  have hAThr_eq : virasoroAThr = -airyZero 1 + 1 := by
    unfold virasoroAThr; rw [abs_of_neg (by linarith)]
  have hu_mem := Q.UT_between hc'_pos
    (by linarith : -(Q.AC c' ^ 2) ≤ -virasoroAThr)
    (le_rfl : Q.AC c' ^ 2 ≤ Q.AC c' ^ 2)
    (by linarith : -virasoroAThr ≤ Q.AC c' ^ 2) hT_A2 hT_hi
  set u_T := virasoroUT c' T
  have ha1_lt_uT : airyZero 1 < u_T := by
    by_contra hle
    have := (Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith [hu_mem.1.1], hu_mem.1.2⟩ ⟨by linarith, by linarith⟩ (not_lt.mp hle)
    linarith [hT_a1, hu_mem.2]
  have hbase_nn : 0 ≤ 1 + airyZero 1 / R := by
    rw [show (1 : ℝ) + airyZero 1 / R = (R + airyZero 1) / R by field_simp [hR_pos.ne'] ]
    exact div_nonneg (by linarith) hR_pos.le
  have hbase_le1 : 1 + airyZero 1 / R ≤ 1 := by
    have : airyZero 1 / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR_pos.le
    linarith
  have hΨ_an_R : AnalyticOnNhd ℂ (psiTildeSrc C.src c' g) (closedBall (0 : ℂ) (Q.AC c' ^ 2)) :=
    (Q.analytic hc' hg.1).mono fun z hz => Q.closedBall_subset_psiDom hc'_pos hz
  have hM_pos := hg.2.1
  have hΨ_real_R : ∀ x ∈ Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2),
      (psiTildeSrc C.src c' g (x : ℂ)).im = 0 :=
    fun x hx => (Q.part2 hc' hg.1 hM_pos).2.1 x (abs_le.mpr hx) |>.1
  have ha1_abs : |airyZero 1| ≤ Q.AC c' ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hT_le_Δa1 : T ≤ virasoroDeltaChart c' (airyZero 1) := hT_a1.le
  have hΨ_a1_nn : 0 ≤ (psiTildeSrc C.src c' g (airyZero 1 : ℂ)).re :=
    (Q.part3 hc' hg).1 (airyZero 1) ha1_abs hT_le_Δa1
  refine ⟨?_, ?_⟩
  · intro k ℓ _ hkR hℓ_mem
    have hℓ_nn : 0 ≤ ℓ := (mul_nonneg P.hD1 (Real.rpow_nonneg hc'_pos.le _)).trans hℓ_mem.1
    have hℓ_le' : ℓ ≤ min quantC1DeltaStar (min quantC1Eta0 1) := by
      simpa only [hP_δ, hP_η] using hℓ_mem.2
    have h_mv := psiTildeSrc_real_mv_sub hΨ_an_R hΨ_real_R (a := airyZero 1) (b := airyZero 1 + ℓ)
      (by linarith) (by linarith) (by linarith [hℓ_le'.trans (min_le_left _ _), quantC1DeltaStar_le])
      quantC1C1 quantC1C1_pos.le
      fun x hx => (hB2.2 x ⟨by linarith [hx.1, quantC1DeltaStar_pos],
        by linarith [hx.2, hℓ_le'.trans (min_le_left _ _)]⟩).1
    have hΨ_lb : -quantC1C1 * ℓ ≤ (psiTildeSrc C.src c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re := by
      have h1 := (abs_le.mp h_mv).1
      linarith
    have hpow_le1 : (1 + airyZero 1 / R) ^ (k + 1) ≤ 1 := pow_le_one₀ hbase_nn hbase_le1
    have hw_pos : 0 < quantC1WStar := quantC1WStar_pos
    have hterm_lb : -(quantC1C1 / quantC1WStar) * ℓ ≤
        (1 + airyZero 1 / R) ^ (k + 1) *
          (psiTildeSrc C.src c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re / quantC1WStar := by
      have hmul : (1 + airyZero 1 / R) ^ (k + 1) * (-quantC1C1 * ℓ) ≤
          (1 + airyZero 1 / R) ^ (k + 1) *
            (psiTildeSrc C.src c' g ((airyZero 1 + ℓ : ℝ) : ℂ)).re :=
        mul_le_mul_of_nonneg_left hΨ_lb (pow_nonneg hbase_nn _)
      have h2 : -(quantC1C1 * ℓ) ≤ (1 + airyZero 1 / R) ^ (k + 1) * (-quantC1C1 * ℓ) := by
        have h3 : 0 ≤ quantC1C1 * ℓ := mul_nonneg quantC1C1_pos.le hℓ_nn
        nlinarith only [hpow_le1, h3]
      have h4 : -(quantC1C1 * ℓ) / quantC1WStar = -(quantC1C1 / quantC1WStar) * ℓ := by ring
      rw [← h4]
      exact div_le_div_of_nonneg_right (h2.trans hmul) hw_pos.le
    have hΛ_ge : quantC1C1 / quantC1WStar ≤ tebLambdaN P 0 := by
      unfold tebLambdaN
      rw [hP_C1, hP_w, add_zero]
      have : 0 ≤ quantC1C1 / quantC1WStar := div_nonneg quantC1C1_pos.le hw_pos.le
      linarith [show 2 * quantC1C1 * (1 / quantC1WStar) = 2 * (quantC1C1 / quantC1WStar) by ring]
    have h_main := pnodes_lower_aux_src Q hc' hR_48 hR_ub hg hT_hi hT_A2 hT_a1 hB2 hN hℓ_nn hℓ_le' k hkR
    have hΛ_mul : -tebLambdaN P 0 * ℓ ≤ -(quantC1C1 / quantC1WStar) * ℓ := by
      nlinarith only [hΛ_ge, hℓ_nn]
    linarith [hΛ_mul, hterm_lb, h_main]
  · intro k hk0 hkR hℓ_mem
    set θ := tebThetaHB P 0
    have hθ_pos : 0 < θ := tebThetaHB_pos P le_rfl
    have hθ_half : θ ≤ 1 / 2 := tebThetaHB_le_half P 0
    have hθ_le1 : θ ≤ 1 := hθ_half.trans (by norm_num)
    have hℓ_nn : 0 ≤ θ * (u_T - airyZero 1) :=
      (mul_nonneg P.hD1 (Real.rpow_nonneg hc'_pos.le _)).trans hℓ_mem.1
    have hℓ_le' : θ * (u_T - airyZero 1) ≤ min quantC1DeltaStar (min quantC1Eta0 1) := by
      simpa only [hP_δ, hP_η] using hℓ_mem.2
    have hsec := quantC1B2_secant_lower (R_dom := Q.AC c' ^ 2)
      (by rw [abs_of_neg (by linarith)]; linarith) hΨ_an_R ha1_lt_uT
      ((Q.part3 hc' hg).1 u_T (abs_le.mpr ⟨by linarith [hu_mem.1.1], by linarith [hu_mem.1.2]⟩)
        (by rw [hu_mem.2]))
      hB2 hθ_pos.le hθ_le1
    have h1θ : (1 / 2 : ℝ) ≤ 1 - θ := by linarith
    have h_psi_lb : quantC1KappaStar * (u_T - airyZero 1) ≤
        (psiTildeSrc C.src c' g ((airyZero 1 + θ * (u_T - airyZero 1) : ℝ) : ℂ)).re := by
      have h1 : quantC1KappaStar * (u_T - airyZero 1) ≤ 2 * quantC1KappaStar * (1 - θ) * (u_T - airyZero 1) := by
        have hk := quantC1KappaStar_pos.le
        have hx : 0 ≤ u_T - airyZero 1 := by linarith
        nlinarith [mul_nonneg hk hx]
      exact h1.trans hsec
    have hR_bd : -2.35 / R ≤ airyZero 1 / R := div_le_div_of_nonneg_right (by linarith) hR_pos.le
    have h_pow_lb : (1 / 4 : ℝ) ≤ (1 + airyZero 1 / R) ^ (k + 1) := by
      have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ airyZero 1 / R from by
        have : (0 : ℝ) ≤ 2.35 / R := by positivity
        linarith) (k + 1)
      have hk1 : ((k : ℝ) + 1) ≤ R / 5 + 1 := by linarith
      have hnp : airyZero 1 / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR_pos.le
      have hmul : (R / 5 + 1) * (airyZero 1 / R) ≤ ((k : ℝ) + 1) * (airyZero 1 / R) :=
        mul_le_mul_of_nonpos_right hk1 hnp
      have hsimp : (R / 5 + 1) * (airyZero 1 / R) = airyZero 1 / 5 + airyZero 1 / R := by
        field_simp [hR_pos.ne']
      have h48 : (-2.35 : ℝ) / 48 ≤ -2.35 / R := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR_48
      have hbnd : (1 / 4 : ℝ) ≤ 1 + ((k : ℝ) + 1) * (airyZero 1 / R) := by
        linarith [ha1_lo]
      have hpb : (1 + ((k : ℝ) + 1) * (airyZero 1 / R)) ≤ (1 + airyZero 1 / R) ^ (k + 1) := by
        simpa [mul_comm] using hbern
      linarith
    have hterm_lb : (P.κ_star / (4 * P.w_star)) * (u_T - airyZero 1) ≤
        (1 + airyZero 1 / R) ^ (k + 1) *
          (psiTildeSrc C.src c' g ((airyZero 1 + θ * (u_T - airyZero 1) : ℝ) : ℂ)).re /
          quantC1WStar := by
      rw [hP_κ, hP_w]
      have hkn : 0 ≤ quantC1KappaStar * (u_T - airyZero 1) :=
        mul_nonneg quantC1KappaStar_pos.le (by linarith)
      have h1 : (1 / 4 : ℝ) * (quantC1KappaStar * (u_T - airyZero 1)) ≤
          (1 + airyZero 1 / R) ^ (k + 1) *
            (psiTildeSrc C.src c' g ((airyZero 1 + θ * (u_T - airyZero 1) : ℝ) : ℂ)).re :=
        mul_le_mul h_pow_lb h_psi_lb hkn (pow_nonneg hbase_nn _)
      calc (quantC1KappaStar / (4 * quantC1WStar)) * (u_T - airyZero 1)
          = ((1 / 4 : ℝ) * (quantC1KappaStar * (u_T - airyZero 1))) / quantC1WStar := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 quantC1WStar_pos.le
    have h_main := pnodes_lower_aux_src Q hc' hR_48 hR_ub hg hT_hi hT_A2 hT_a1 hB2 hN hℓ_nn hℓ_le'
      k hkR
    linarith [hterm_lb, h_main]

/-! ### Section 4: Constructing `BootstrapHBInstance` from `YVInputAtForSrcThr` -/

lemma uT_range_of_violator_src {C : CommonSource} (Q : LemmaQSrcData C) {c' R T η : ℝ}
    (hc' : Q.cQ ≤ c') (hR_thr : virasoroAThr ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) < T)
    (hT_a1 : T < virasoroDeltaChart c' (airyZero 1))
    (hB2 : QuantC1B2Holds (psiTildeSrc C.src c' g) (virasoroUT c' T)) :
    airyZero 1 < virasoroUT c' T ∧
    virasoroUT c' T ≤ -1 ∧
    virasoroDeltaChart c' (-1) ≤ T ∧
    virasoroDeltaChart c' 0 ≤ T ∧
    T ≤ virasoroDeltaChart c' (-virasoroAThr) ∧
    T ≤ virasoroDeltaChart c' (-R) := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have hAThr_lt : virasoroAThr < 3.4 := by
    obtain ⟨ha1, ha2⟩ := airyZero_one
    unfold virasoroAThr; rw [abs_of_neg (by linarith)]; linarith
  have hA2_ge4 : 4 ≤ Q.AC c' ^ 2 := by linarith [virasoroAThr_gt_two]
  have huT_Ioo : virasoroUT c' T ∈ Ioo (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2) :=
    (Q.part3 hc' hg).2.2.1
      (hT_a1.trans ((Q.deltaChart_strictAnti hc'_pos)
        ⟨le_rfl, by linarith⟩
        ⟨by linarith [airyZero_one.1], by linarith [airyZero_one.2]⟩
        (by linarith [airyZero_one.1])))
      hT_A2
  have hu_mem := Q.UT_between hc'_pos
    (by linarith [huT_Ioo.1]) (by linarith [huT_Ioo.2])
    (by linarith [huT_Ioo.1, huT_Ioo.2] : -(Q.AC c' ^ 2) ≤ Q.AC c' ^ 2)
    hT_A2.le
    (hT_a1.le.trans ((Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith, by linarith⟩
      ⟨by linarith [airyZero_one.1], by linarith [airyZero_one.2]⟩
      (by linarith [airyZero_one.1])))
  set u_T := virasoroUT c' T
  have hΔ_uT : virasoroDeltaChart c' u_T = T := hu_mem.2
  have ha1_lt_uT : airyZero 1 < u_T := by
    by_contra hle
    have := (Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨huT_Ioo.1.le, huT_Ioo.2.le⟩
      ⟨by linarith [airyZero_one.1], by linarith [airyZero_one.2]⟩
      (not_lt.mp hle)
    linarith [hΔ_uT]
  have huT_le_m1 : u_T ≤ -1 := by
    have := (hB2.1).trans ((min_le_left _ _).trans quantC1DeltaStar_le)
    linarith [airyZero_one.2]
  have hT_lo_m1 : virasoroDeltaChart c' (-1) ≤ T := by
    rw [← hΔ_uT]
    exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨huT_Ioo.1.le, huT_Ioo.2.le⟩ ⟨by linarith, by linarith⟩ huT_le_m1
  have hT_lo_0 : virasoroDeltaChart c' 0 ≤ T := by
    rw [← hΔ_uT]
    exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨huT_Ioo.1.le, huT_Ioo.2.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hT_hi_AThr : T ≤ virasoroDeltaChart c' (-virasoroAThr) := by
    rw [← hΔ_uT]
    have hAThr_eq : virasoroAThr = -airyZero 1 + 1 := by
      unfold virasoroAThr; rw [abs_of_neg (by linarith [airyZero_one.2])]
    exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith, by linarith [virasoroAThr_pos]⟩ ⟨huT_Ioo.1.le, huT_Ioo.2.le⟩
      (by linarith [ha1_lt_uT, hAThr_eq])
  have hT_hi_R : T ≤ virasoroDeltaChart c' (-R) :=
    hT_hi_AThr.trans ((Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith [virasoroAThr_pos, sq_nonneg (Q.AC c')], by linarith [virasoroAThr_pos, sq_nonneg (Q.AC c')]⟩
      ⟨by linarith [virasoroAThr_pos, sq_nonneg (Q.AC c')], by linarith [virasoroAThr_pos]⟩ (by linarith))
  exact ⟨ha1_lt_uT, huT_le_m1, hT_lo_m1, hT_lo_0, hT_hi_AThr, hT_hi_R⟩

lemma sigma_arc_of_scale_src {C : CommonSource} (Q : LemmaQSrcData C)
    {b c' R : ℝ} (hb_pos : 0 < b) (hc'_ge1 : 1 ≤ c')
    (hR_ub_b : R + 1 ≤ chartACAt b c' ^ 2)
    (hς_arc : Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1) :
    Q.sigma c' * (3 * π * √R * c' ^ (-(1 / 12 : ℝ)) + 1) ≤ 1 := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
  have hsig_nn := Q.sigma_nonneg hc'_ge1
  have hR_le_ac : R ≤ 2 * b ^ 2 * c' ^ (2 / 3 : ℝ) := by
    rw [← chartACAt_sq b c' hc'_pos.le]; linarith [hR_ub_b]
  have hsqrtR : √R ≤ √2 * b * c' ^ (1 / 3 : ℝ) := by
    calc √R ≤ √(2 * b ^ 2 * c' ^ (2 / 3 : ℝ)) := Real.sqrt_le_sqrt hR_le_ac
      _ = √(chartACAt b c' ^ 2) := by rw [chartACAt_sq b c' hc'_pos.le]
      _ = chartACAt b c' := Real.sqrt_sq (chartACAt_pos hb_pos hc'_pos).le
      _ = √2 * b * c' ^ (1 / 3 : ℝ) := rfl
  have hc14 : c' ^ (1 / 3 : ℝ) * c' ^ (-(1 / 12 : ℝ)) = c' ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hc'_pos]; norm_num
  have h3pi : 3 * π * √R * c' ^ (-(1 / 12 : ℝ)) + 1 ≤
      3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1 := by
    calc 3 * π * √R * c' ^ (-(1 / 12 : ℝ)) + 1
        ≤ 3 * π * (√2 * b * c' ^ (1 / 3 : ℝ)) * c' ^ (-(1 / 12 : ℝ)) + 1 := by gcongr
      _ = 3 * π * √2 * b * (c' ^ (1 / 3 : ℝ) * c' ^ (-(1 / 12 : ℝ))) + 1 := by ring
      _ = 3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1 := by rw [hc14]
  exact (mul_le_mul_of_nonneg_left h3pi hsig_nn).trans hς_arc

/-- **Weak Airy instance with vacuum slack** (`wone:slack`, Steps 1-4 of `wone:ftlfw` for `m₀ = 1`): a
`BootstrapWeakCore` at scale `0 < b ≤ Q.bV` for any `C.src` violator `T < Δ(a₁)` at sufficiently large `c'`
and any test `g` with `IsSlackFeasible (c'/12) T η g`, where `η ≤ C_vac c'^{-1/3}` is the vacuum error,
assuming `YVInputAtForSrcThr C.src virasoroAThr b (psiTildeSrc C.src) C_fb c_YV`.  The single-`θ`
data are `θ = tebThetaHB P 0`, `a_N = κ*/(4w*)`, `C_N = tebLambdaN P 0`. -/
noncomputable def bootstrapWeak_of_YVForSrc {C : CommonSource} (Q : LemmaQSrcData C)
    {b C_fb c_YV C_gap κ_gap C_vac : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ Q.bV)
    (hC_fb : 1 ≤ C_fb) (_hc_YV : 10000 ≤ c_YV)
    (hYVat : YVInputAtForSrcThr C.src virasoroAThr b (psiTildeSrc C.src) C_fb c_YV)
    (hC_gap : 0 < C_gap) (hκ_gap : 0 < κ_gap) (hC_vac : 0 ≤ C_vac)
    {c' T η : ℝ} (hc'_Q : Q.cQ ≤ c') (hc'_YV : c_YV ≤ c')
    (h_c12 : (3 * π) ^ (12 : ℕ) ≤ c')
    (h_b48 : 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    (hς_half : Q.sigma c' ≤ 1 / 2)
    (hς_arc : Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hη_nn : 0 ≤ η) (hη_ub : η ≤ C_vac * c' ^ (-(1 / 3 : ℝ))) (hη1 : η ≤ 1)
    (hdl_bd : deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c'))
    (hdl_half : deltaLobeSrc C.src Q.r_1 c' g < 1 / 2)
    (hT_A2 : virasoroDeltaChart c' (Q.AC c' ^ 2) < T)
    (hT_a1 : T < virasoroDeltaChart c' (airyZero 1))
    (hB2 : QuantC1B2Holds (psiTildeSrc C.src c' g) (virasoroUT c' T)) :
    let P := bootstrapParamsForSrc Q b hb_pos C_fb hC_fb C_gap κ_gap hC_gap hκ_gap
    { I : BootstrapWeakCore P //
      I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
      I.c = c' ∧ I.x_tilde = virasoroUT c' T - airyZero 1 ∧ I.C_N = tebLambdaN P 0 ∧
      I.θ = tebThetaHB P 0 ∧ I.a_N = P.κ_star / (4 * P.w_star) ∧ I.C_vac = C_vac } := by
  intro P
  have hc'_10000 : 10000 ≤ c' := Q.c'_ge_10000 hc'_Q
  have hc'_pos : 0 < c' := by linarith
  have hc'_ge1 : 1 ≤ c' := by linarith
  have hA2_le : chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 := Q.ACAt_sq_le hb_pos.le hb_le hc'_pos.le
  let k₀ : ℕ := ⌈b ^ 2 * c' ^ (2 / 3 : ℝ)⌉₊
  have hk₀_ge48 : 48 ≤ k₀ := by
    dsimp [k₀]
    have : (48 : ℝ) ≤ (⌈b ^ 2 * c' ^ (2 / 3 : ℝ)⌉₊ : ℝ) := h_b48.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h_circ := good_circle_exists k₀ (by omega : 10 ≤ k₀)
  let R : ℝ := Classical.choose h_circ
  have hR_spec := Classical.choose_spec h_circ
  have hR_lb : (k₀ : ℝ) ≤ R := hR_spec.1
  have hR_le_k : R ≤ (k₀ : ℝ) + 1 := hR_spec.2.1
  have hR_low := hR_spec.2.2
  have hR_48 : 48 ≤ R := (by exact_mod_cast hk₀_ge48 : (48 : ℝ) ≤ k₀).trans hR_lb
  have hR_pos : 0 < R := by linarith
  have hR_bv : b ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R := (Nat.le_ceil _).trans hR_lb
  have hR_ub_ceil : R ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) + 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ))
    linarith
  have hR_ub_2b : R ≤ 2 * b ^ 2 * c' ^ (2 / 3 : ℝ) + 1 := by linarith
  have hR_ub_b : R + 1 ≤ chartACAt b c' ^ 2 := by
    rw [chartACAt_sq b c' hc'_pos.le]; linarith
  have hR_ub : R + 1 ≤ Q.AC c' ^ 2 := hR_ub_b.trans hA2_le
  have hAThr_lt : virasoroAThr < 3.4 := by
    obtain ⟨ha1, ha2⟩ := airyZero_one
    unfold virasoroAThr; rw [abs_of_neg (by linarith)]; linarith
  have hR_thr : virasoroAThr ≤ R := by linarith
  have h_good_ai : ∀ u : ℂ, ‖u‖ = R → airyAiC u ≠ 0 := by
    intro u hu h0
    have h1 := hR_low u hu
    rw [h0, norm_zero] at h1
    have h2 : 0 < 1 / (25 * π) * (1 + R) ^ (-(1 / 2 : ℝ)) * airyEnv u := by
      have := airyEnv_pos u
      have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + R) (-(1 / 2 : ℝ))
      positivity
    linarith
  have hN_ex := airy_circleData hR_pos h_good_ai
  let N : ℕ := Classical.choose hN_ex
  have hN_spec := Classical.choose_spec hN_ex
  have hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -airyZero n < R) := hN_spec.1
  have hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R := hN_spec.2
  have hRp : ∀ w : ℂ, ‖w‖ = R → 0 ≤ w.im →
      ‖(airyBiC w - I * airyAiC w) / airyAiC w‖ * airyEnv w ≤ 30 * √π :=
    fun w hw him => airy_Rplus_bound him (hw ▸ hR_low w hw)
  have hRm : ∀ w : ℂ, ‖w‖ = R → w.im ≤ 0 →
      ‖(airyBiC w + I * airyAiC w) / airyAiC w‖ * airyEnv w ≤ 30 * √π :=
    fun w hw him => airy_Rminus_bound him (hw ▸ hR_low w hw)
  obtain ⟨ha1_lt_uT, huT_le_m1, hT_lo_m1, hT_lo_0, hT_hi_AThr, hT_hi_R⟩ :=
    uT_range_of_violator_src Q hc'_Q hR_thr hR_ub hg hT_A2 hT_a1 hB2
  set u_T := virasoroUT c' T
  have hB_sums := band_sums_le_src_slack Q hc'_Q hR_thr hR_ub hg hdl_half hT_lo_0 hT_hi_AThr
  have hB1_nn : 0 ≤ bandB1Src C.src c' R T g :=
    bandB1Src_nonneg_thr Q virasoroAThr_pos.le hc'_Q hR_thr (by linarith) hg hT_lo_0 hT_hi_R
  have hB2_nn : 0 ≤ bandB2Src C.src c' R g :=
    bandB2Src_nonneg_thr Q virasoroAThr_pos hc'_Q hR_thr (by linarith) hg hT_hi_R
  set B_1 := bandB1Src C.src c' R T g
  set B_2 := bandB2Src C.src c' R g
  set L := C_fb * (c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1)
  have hL_lb : 1 ≤ L := by
    have h1 : 1 ≤ c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1 := by
      have : 0 ≤ c' ^ (1 / 3 : ℝ) * (B_1 + B_2) :=
        mul_nonneg (Real.rpow_nonneg hc'_pos.le _) (by linarith)
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C_fb * (c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1) := mul_le_mul hC_fb h1 zero_le_one (by linarith)
  have hL_ub : L ≤ P.C_L * c' ^ P.γ := by
    have hc13_le : c' ^ (1 / 3 : ℝ) ≤ c' := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have h1 : c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1 ≤ 5 * c' := by
      have hB3_le : B_1 + B_2 ≤ 4 := by linarith [hB_sums.1, hB_sums.2, hη1]
      calc c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1
          ≤ c' * 4 + c' := add_le_add (mul_le_mul hc13_le hB3_le (by linarith) hc'_pos.le) hc'_ge1
        _ = 5 * c' := by ring
    dsimp [L, P, bootstrapParamsForSrc]
    rw [Real.rpow_one]
    calc C_fb * (c' ^ (1 / 3 : ℝ) * (B_1 + B_2) + 1)
        ≤ C_fb * (5 * c') := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 5 * C_fb * c' := by ring
  have hς_arc' := sigma_arc_of_scale_src Q hb_pos hc'_ge1 hR_ub_b hς_arc
  have hYV_env : YVEnvBound (psiTildeSrc C.src c' g) c' R L :=
    hYVat hc'_YV hR_thr hR_bv hR_ub_b hg hT_lo_0 hT_hi_AThr
  have hPN := pnodes_lb_and_thetaSrc Q hc'_Q hR_48 hR_ub hg hT_hi_AThr hT_A2.le hT_a1 hB2 hN
    P rfl rfl rfl rfl rfl rfl
  refine ⟨{
    c := c'
    R := R
    a := √R
    B_1 := B_1
    B_2 := B_2
    L := L
    x_tilde := u_T - airyZero 1
    r_inf := 0
    C_err := C_gap
    hc := by linarith
    ha_lb := by
      calc P.b * c' ^ (1 / 3 : ℝ)
          = √(b ^ 2 * c' ^ (2 / 3 : ℝ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb_pos.le,
              show c' ^ (2 / 3 : ℝ) = (c' ^ (1 / 3 : ℝ)) ^ 2 by
                rw [← Real.rpow_natCast (c' ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc'_pos.le]; norm_num,
              Real.sqrt_sq (Real.rpow_nonneg hc'_pos.le _)]
            rfl
        _ ≤ √R := Real.sqrt_le_sqrt hR_bv
    ha_sq := Real.sq_sqrt hR_pos.le
    hR_ub := hR_ub_2b
    hB1 := hB1_nn
    hB2 := hB2_nn
    hL_lb := hL_lb
    hL_ub := hL_ub
    hx_pos := by linarith
    hx_ub := hB2.1
    hr_inf_nn := le_rfl
    hr_inf_ub := by have := P.hC0; positivity
    hC_err_nn := hC_gap.le
    hC_err_ub := le_max_right _ _
    B_1k := fun k => bandB1kSrc C.src c' R T g k
    B_2' := fun _ => B_2
    P_nodes := fun k ℓ => pNodesSrc C.src c' R ℓ g k N
    I_line := fun k ℓ => ∫ x in (-R)..R, (shiftedFunSrc C.src c' R ℓ g k (x : ℂ)).re
    Arc_cov := fun k ℓ => virasoroArcCov c' R T L ℓ g k
    Arc_unc := Q.arcUncConst * c' ^ (-(3 / 8 : ℝ))
    hB1k_nn := fun k _ _ => bandB1kSrc_nonneg Q hc'_Q hR_pos.le (by linarith) hg hT_A2.le
      hT_hi_R (by linarith [huT_le_m1]) k
    hB2'_nn := fun _ _ _ => hB2_nn
    hB_sum := fun k _ _ => by
      have := bandB1Src_le_B1k Q hc'_Q hR_pos (by linarith) hg hT_lo_0 hT_hi_R k
      linarith
    hP_le := fun k ℓ hk0 _ hℓ_mem => by
      have hℓ_nn : 0 ≤ ℓ := (mul_nonneg P.hD1 (Real.rpow_nonneg hc'_pos.le _)).trans hℓ_mem.1
      have hℓ_half : ℓ ≤ 1 / 2 := hℓ_mem.2.trans ((min_le_left _ _).trans quantC1DeltaStar_le)
      exact quad_arc_boundSrc Q hc'_Q h_c12 hς_arc'
        ((by norm_num : (10 : ℝ) ≤ 48).trans hR_48) hR_ub (zero_le_one.trans hL_lb)
        hℓ_nn hℓ_half hg hYV_env hD hRp hRm hk0
    hArc_cov := fun k ℓ hk0 _ hℓ_mem => by
      have hℓ_pos : 0 < ℓ := by
        have hpos : 0 < P.D_1 * c' ^ (-(1 / 3 : ℝ)) := by
          have : P.D_1 = 1 := rfl
          rw [this]; positivity
        exact lt_of_lt_of_le hpos hℓ_mem.1
      have hle := virasoroArcCov_le (c' := c') (T := T)
        ((by norm_num : (10 : ℝ) ≤ 48).trans hR_48) (zero_le_one.trans hL_lb) hℓ_pos g hk0
      have hCa : virasoroArcCovConst ≤ P.C_a := le_max_left _ _
      refine hle.trans ?_
      gcongr
    hArc_unc := le_rfl
    hI_line_vac := fun k ℓ hk0 hkR hℓ_mem => by
      have hℓ_nn : 0 ≤ ℓ := (mul_nonneg P.hD1 (Real.rpow_nonneg hc'_pos.le _)).trans hℓ_mem.1
      have hℓ_half : ℓ ≤ 1 / 2 := hℓ_mem.2.trans ((min_le_left _ _).trans quantC1DeltaStar_le)
      have hlb := line_boundSrc_slack Q hc'_Q (Q.sigma_nonneg hc'_ge1) hς_half
        (by linarith) hR_ub hℓ_nn hℓ_half hg hT_lo_m1 hT_hi_AThr hk0 hkR
      have hCa : 4 * Real.exp (6 / 5) + 3 * Q.C0 ≤ P.C_a := le_max_right _ _
      have h_ca_term : (4 * Real.exp (6 / 5) + 3 * Q.C0) * ((k : ℝ) + 1) / R ≤
          P.C_a * ((k : ℝ) + 1) / R := by gcongr
      have h_exp_le : deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * c' * Real.exp (-P.κ * c') := by
        have hκ_eq : P.κ = κ_gap := rfl
        rw [hκ_eq]
        calc deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c') := hdl_bd
          _ = 1 * (C_gap * Real.exp (-κ_gap * c')) := (one_mul _).symm
          _ ≤ c' * (C_gap * Real.exp (-κ_gap * c')) :=
              mul_le_mul_of_nonneg_right hc'_ge1 (mul_nonneg hC_gap.le (Real.exp_pos _).le)
          _ = C_gap * c' * Real.exp (-κ_gap * c') := by ring
      linarith
    C_vac := C_vac
    η_vac := η
    C_N := tebLambdaN P 0
    θ := tebThetaHB P 0
    a_N := P.κ_star / (4 * P.w_star)
    hCvac := hC_vac
    hη_vac_nn := hη_nn
    hη_vac_ub := hη_ub
    hCN := tebLambdaN_nonneg P (le_refl (0 : ℝ))
    hθ_pos := tebThetaHB_pos P (le_refl (0 : ℝ))
    hθ_half := tebThetaHB_le_half P 0
    haN_pos := by
      show 0 < quantC1KappaStar / (4 * quantC1WStar)
      exact div_pos quantC1KappaStar_pos (mul_pos (by norm_num) quantC1WStar_pos)
    hP_nodes_lb := fun k ℓ hk0 hkR hℓ_mem => by
      simpa using hPN.1 k ℓ hk0 hkR hℓ_mem
    hP_theta_lb := fun k hk0 hkR hℓ_mem => by
      simpa using hPN.2 k hk0 hkR hℓ_mem
  }, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.band_sums_le_src_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.band_sums_le_src_slack

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.band_sums_le_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.band_sums_le_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.bootstrapWeak_of_YVForSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.bootstrapWeak_of_YVForSrc

end FormalResearch.ModularBootstrap.Mixtures
