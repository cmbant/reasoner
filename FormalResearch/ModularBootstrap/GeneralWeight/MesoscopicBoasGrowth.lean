module

public import FormalResearch.ModularBootstrap.GeneralWeight.LeadingCardyHankel
public import FormalResearch.ModularBootstrap.GeneralWeight.NearThresholdC1
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasGrowth

/-!
# General-Weight Mesoscopic Boas Function and Strip Growth Bound (`cts:h-growth`, `ctu:s4`, Step A8a)

Defines the mesoscopic cutoff `gwZetaMin c = (2 / (3π)) c^{1/2}` (corresponding to `v₀ = c^{1/3}`)
and the general-weight normalized holomorphic Boas function
`gwBoasH prob c g ζ = M[g]⁻¹ hankelContinuationW prob.w c g (bOfZeta c ζ) exp((2π/3) c bOfZeta c ζ)`,
and proves:

* `differentiableOn_gwBoasH`: holomorphy on `zetaStrip c`.
* `gwBoasH_conj`: conjugation symmetry `gwBoasH (conj ζ) = conj (gwBoasH ζ)`.
* `gwBoasH_ofReal_nonneg`: for `prob.IsWeaklyFeasible (c / 12) T g` with
  `T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar)` and `u ≥ (1 / 4) * gwZetaMin c`,
  `gwBoasH prob c g u` is real and nonnegative.
* `gwBoasH_strip_sup`: `‖gwBoasH prob c g ζ‖ ≤ C_e exp((2π/3) c (bOfZeta c ζ).re)` from
  `generalWeight_strip_bounds` (`ctu:strip` (1)).
* `gwBoasH_strip_pj`: pointwise Poisson–Jensen bound on `1 ≤ |Im ζ| ≤ 2 log c` using the
  polynomial-prefactor domination `besselI0 (c L(x)) ≤ C_{w,Q} V(c x^2 / 3)` on `x ≥ ξ_*`.
* `gwBoasH_growth`: uniform strip growth bound
  `‖gwBoasH prob c g ζ‖ ≤ C c² ‖1 + ζ / c‖³ exp(2π |Im ζ|)` on
  `{ζ | (3/8) gwZetaMin c ≤ Re ζ ∧ |Im ζ| ≤ 2 log c}`.
-/

@[expose] public section

open Real Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Integration
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.Mixtures

noncomputable section

/-! ### 1. Definitions, holomorphy, and conjugation symmetry -/

/-- Mesoscopic minimum conformal coordinate `ζ_min(c) = (2 / (3π)) c^{1/2}` corresponding to
`v₀ = c^{1/3}` (`vOfZeta (gwZetaMin c) = c^{1/3}`). -/
def gwZetaMin (c : ℝ) : ℝ := (2 / (3 * π)) * c ^ (1 / 2 : ℝ)

lemma gwZetaMin_pos {c : ℝ} (hc : 0 < c) : 0 < gwZetaMin c := by
  unfold gwZetaMin; positivity

/-- General-weight normalized holomorphic Boas function
`H_c(ζ) = M[g]⁻¹ G_w(b(ζ)) exp((2π/3) c b(ζ))`. -/
def gwBoasH (prob : FixedWeightProblem) (c : ℝ) (g : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  ((prob.cardyNorm (c / 12) g : ℝ) : ℂ)⁻¹ *
    hankelContinuationW prob.w c g (bOfZeta c ζ) *
    Complex.exp (((2 * π / 3 : ℝ) : ℂ) * (c : ℂ) * bOfZeta c ζ)

theorem differentiableOn_gwBoasH (prob : FixedWeightProblem) :
    ∃ c₀ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        DifferentiableOn ℂ (gwBoasH prob c g) (zetaStrip c) := by
  obtain ⟨c_d, hc_d, hdiff⟩ := differentiableOn_hankelContinuationW prob
  refine ⟨c_d, hc_d, fun {c} hc {g} hg => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (hc_d.trans hc))
  have hG : DifferentiableOn ℂ (hankelContinuationW prob.w c g) {b : ℂ | |b.im| < 1 / 2} :=
    hdiff hc hg
  have hb : DifferentiableOn ℂ (bOfZeta c) (zetaStrip c) := differentiableOn_bOfZeta hc0
  have hcomp : DifferentiableOn ℂ (fun ζ => hankelContinuationW prob.w c g (bOfZeta c ζ)) (zetaStrip c) :=
    hG.comp hb (fun ζ hζ => (bOfZeta_mem hc0 hζ).2)
  have hexp : DifferentiableOn ℂ
      (fun ζ => Complex.exp (((2 * π / 3 : ℝ) : ℂ) * (c : ℂ) * bOfZeta c ζ)) (zetaStrip c) :=
    (hb.const_mul _).cexp
  exact (hcomp.const_mul _).mul hexp

private lemma besselSC_conj (n : ℕ) (z : ℂ) :
    besselSC n (starRingEnd ℂ z) = starRingEnd ℂ (besselSC n z) := by
  rw [besselSC_eq_tsum, besselSC_eq_tsum]
  have hs : Summable fun j : ℕ => z ^ j / ((Nat.factorial j : ℂ) * (Nat.factorial (j + n) : ℂ)) := by
    refine Summable.of_norm ?_
    have h1 := summable_besselTerm n (norm_nonneg z)
    refine h1.congr fun j => ?_
    unfold besselTerm
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [show (fun j : ℕ => (starRingEnd ℂ z) ^ j / ((Nat.factorial j : ℂ) * (Nat.factorial (j + n) : ℂ))) =
      fun j : ℕ => starRingEnd ℂ (z ^ j / ((Nat.factorial j : ℂ) * (Nat.factorial (j + n) : ℂ))) by
    ext j; simp only [map_div₀, map_pow, map_mul, map_natCast]]
  exact Complex.conjCLE.map_tsum.symm

private lemma kernelKC_conj (w : ℕ) (α t : ℂ) :
    kernelKC w (starRingEnd ℂ α) (starRingEnd ℂ t) = starRingEnd ℂ (kernelKC w α t) := by
  unfold kernelKC
  rw [map_mul, map_pow, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, ← besselSC_conj]
  congr 2
  simp [map_mul, map_pow, map_ofNat, Complex.conj_ofReal]

lemma hankelContinuationW_conj (prob : FixedWeightProblem) :
    ∃ c₀ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∀ {b : ℂ}, |b.im| ≤ 1 / 2 →
          hankelContinuationW prob.w c g (starRingEnd ℂ b) =
            starRingEnd ℂ (hankelContinuationW prob.w c g b) := by
  obtain ⟨c₀, hc₀, hint_W⟩ := hankelContinuationW_integrable prob
  refine ⟨c₀, hc₀, fun {c} hc {g} hg {b} hb => ?_⟩
  have hf_int := hint_W hc hg hb
  unfold hankelContinuationW
  rw [map_mul, map_mul, map_neg, map_ofNat, Complex.conj_ofReal]
  have hfun : (fun t : ℝ => (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * (starRingEnd ℂ b) ^ 2 / 3) (t : ℂ)) =
      fun t : ℝ => starRingEnd ℂ ((g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) := by
    ext t
    rw [map_mul, Complex.conj_ofReal, ← kernelKC_conj]
    congr 1
    · simp [map_div₀, map_mul, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]
  rw [hfun]
  congr 1
  exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf_int

lemma gwBoasH_conj (prob : FixedWeightProblem) :
    ∃ c₀ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∀ {ζ : ℂ}, ζ ∈ zetaStrip c →
          gwBoasH prob c g (starRingEnd ℂ ζ) = starRingEnd ℂ (gwBoasH prob c g ζ) := by
  obtain ⟨c₀, hc₀, hconj⟩ := hankelContinuationW_conj prob
  refine ⟨c₀, hc₀, fun {c} hc {g} hg {ζ} hζ => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (hc₀.trans hc))
  have hbim : |(bOfZeta c ζ).im| ≤ 1 / 2 := (bOfZeta_mem hc0 hζ).2.le
  unfold gwBoasH
  rw [bOfZeta_conj hc0 hζ, hconj hc hg hbim]
  rw [map_mul, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-! ### 2. Real-line nonnegativity on `u ≥ (1 / 4) * gwZetaMin c` -/

lemma gwBoasH_ofReal_nonneg (prob : FixedWeightProblem) :
    ∃ c₀ : ℝ, max 10000 (24 * prob.totalShift) ≤ c₀ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {T : ℝ} {g : ℝ → ℝ},
        prob.IsWeaklyFeasible (c / 12) T g →
        T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) →
        ∀ {u : ℝ}, (1 / 4 : ℝ) * gwZetaMin c ≤ u →
          (gwBoasH prob c g (u : ℂ)).im = 0 ∧ 0 ≤ (gwBoasH prob c g (u : ℂ)).re := by
  let a₀ : ℝ := -(airyZero 1 - quantC1DeltaStar)
  have ha0_pos : 0 < a₀ := by
    dsimp [a₀]; linarith [airyZero_neg 1, quantC1DeltaStar_pos]
  let A_hi : ℝ := a₀ + 1
  have hAhi_pos : 0 < A_hi := by dsimp [A_hi]; linarith
  let C_x : ℝ := 2 * (cStar * A_hi + chartParams.C_xi * A_hi ^ 2 + 1)
  have hCx_pos : 0 < C_x := by
    have := cStar_pos; have := chartParams.hCxi_nn; dsimp [C_x]; positivity
  let C_N : ℝ := (1 / 2 : ℝ) * Real.sqrt (9 * kTip ^ 2 + 16 / 9) * (15 * C_x) * Real.sqrt (15 * C_x) + 1
  have hCN_pos : 0 < C_N := by
    dsimp [C_N]
    have h1 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (9 * kTip ^ 2 + 16 / 9) * (15 * C_x) * Real.sqrt (15 * C_x) := by positivity
    linarith
  have hev_AC : ∀ᶠ c : ℝ in atTop, A_hi ≤ virasoroAC c ^ 2 := by
    have h1 : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (by have := virasoroBV_pos; positivity)
    filter_upwards [eventually_ge_atTop (1 : ℝ), h1.eventually_ge_atTop A_hi] with c hc1 hA
    rwa [virasoroAC_sq c (by linarith)]
  have hev_r : ∀ᶠ c : ℝ in atTop, 15 * C_x * c ^ (-(2 / 3 : ℝ)) ≤ 1 := by
    have ht : Tendsto (fun c : ℝ => 15 * C_x * c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (15 * C_x)
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev_zeta : ∀ᶠ c : ℝ in atTop, C_N < (1 / 4 : ℝ) * gwZetaMin c := by
    have ht : Tendsto (fun c : ℝ => (1 / 4 : ℝ) * gwZetaMin c) atTop atTop := by
      unfold gwZetaMin
      exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop
        (by positivity)).const_mul_atTop (by norm_num)
    exact ht.eventually_gt_atTop C_N
  obtain ⟨c₁, hc₁⟩ := eventually_atTop.mp (hev_AC.and (hev_r.and hev_zeta))
  refine ⟨max (max 10000 (24 * prob.totalShift)) c₁, le_max_left _ _,
    fun {c} hc {T g} hwf hT_hi {u} hu_lo => ?_⟩
  have hc10 : 10000 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨hAC, hr1, hzeta_gt⟩ := hc₁ c ((le_max_right _ _).trans hc)
  have hu_pos : 0 < u := lt_of_lt_of_le hCN_pos (hzeta_gt.le.trans hu_lo)
  set x := (bOfZeta c (u : ℂ)).re
  obtain ⟨hb_im, hb_re, hb_cum⟩ := bOfZeta_ofReal hc0 hu_pos
  have hb_eq : bOfZeta c (u : ℂ) = (x : ℂ) := Complex.ext rfl hb_im
  -- Positive Cardy norm
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := by
    have hnn : 0 ≤ prob.cardyNorm (c / 12) g :=
      prob.cardyNorm_nonneg (by linarith [prob.totalShift_nonneg]) g
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      obtain ⟨t, ht0, hgt⟩ := hwf.2.1
      rcases ht0.eq_or_lt with rfl | ht_pos
      · have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
          (hwf.1.cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
            (testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hwf.1 h0.symm s hs).symm)
        exact hgt (tendsto_nhds_unique hlim hlim0)
      · exact hgt (testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hwf.1 h0.symm t ht_pos)
    · exact hpos
  -- Show `T ≤ c * x^2 / 3`
  have hT_le_t : T ≤ c * x ^ 2 / 3 := by
    by_cases hT_small : T ≤ c * xiStar ^ 2 / 3
    · have hxi_lt : xiStar ^ 2 < x ^ 2 := by nlinarith only [xiStar_pos, hb_re]
      have h1 : c * xiStar ^ 2 / 3 < c * x ^ 2 / 3 := by gcongr
      linarith only [hT_small, h1]
    · have hT_gt : c * xiStar ^ 2 / 3 < T := not_le.mp hT_small
      have hΔ_err := virasoro_deltaChart_err hc0
        (show |airyZero 1 - quantC1DeltaStar| ≤ virasoroAC c ^ 2 by
          rw [show airyZero 1 - quantC1DeltaStar = -a₀ by dsimp [a₀]; ring,
            abs_neg, abs_of_pos ha0_pos]
          exact (show a₀ ≤ A_hi by dsimp [A_hi]; linarith).trans hAC)
      have hΔ_ub : virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) ≤
          xiBar * c + cStar * c ^ (1 / 3 : ℝ) * a₀ +
            chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * a₀ ^ 2 := by
        have h1 := (abs_le.mp hΔ_err).2
        have h2 : -(cStar * c ^ (1 / 3 : ℝ) * (airyZero 1 - quantC1DeltaStar)) =
            cStar * c ^ (1 / 3 : ℝ) * a₀ := by dsimp [a₀]; ring
        have h3 : (airyZero 1 - quantC1DeltaStar) ^ 2 = a₀ ^ 2 := by dsimp [a₀]; ring
        linarith only [h1, h2, h3]
      have hcm13_le : c ^ (-(1 / 3 : ℝ)) ≤ c ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      have hT_ub : T ≤ xiBar * c + (C_x / 2) * c ^ (1 / 3 : ℝ) := by
        have hCxi_nn := chartParams.hCxi_nn
        have hcstar := cStar_pos
        have hc13_nn : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc0.le _
        have ha_le : a₀ ≤ A_hi := by dsimp [A_hi]; linarith
        have ha2_le : a₀ ^ 2 ≤ A_hi ^ 2 := pow_le_pow_left₀ ha0_pos.le ha_le 2
        have h1 : cStar * c ^ (1 / 3 : ℝ) * a₀ ≤ cStar * A_hi * c ^ (1 / 3 : ℝ) := by
          calc cStar * c ^ (1 / 3 : ℝ) * a₀ ≤ cStar * c ^ (1 / 3 : ℝ) * A_hi := by gcongr
            _ = cStar * A_hi * c ^ (1 / 3 : ℝ) := by ring
        have h2 : chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * a₀ ^ 2 ≤
            chartParams.C_xi * A_hi ^ 2 * c ^ (1 / 3 : ℝ) := by
          calc chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * a₀ ^ 2
              ≤ chartParams.C_xi * c ^ (1 / 3 : ℝ) * A_hi ^ 2 := by gcongr
            _ = chartParams.C_xi * A_hi ^ 2 * c ^ (1 / 3 : ℝ) := by ring
        have h_simp : C_x / 2 * c ^ (1 / 3 : ℝ) =
            (cStar * A_hi + chartParams.C_xi * A_hi ^ 2 + 1) * c ^ (1 / 3 : ℝ) := by
          dsimp [C_x]; ring
        linarith only [hT_hi, hΔ_ub, h1, h2, h_simp, hc13_nn]
      set xT := Real.sqrt (3 * T / c)
      have hT_pos : 0 < T := lt_of_le_of_lt (by positivity) hT_gt
      have hxT_sq : xT ^ 2 = 3 * T / c := Real.sq_sqrt (by positivity)
      have hxT_gt : xiStar < xT := by
        rw [← Real.sqrt_sq xiStar_pos.le]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        rw [lt_div_iff₀ hc0]; linarith only [hT_gt]
      have hdiff_sq : xT ^ 2 - xiStar ^ 2 ≤ (3 * C_x / 2) * c ^ (-(2 / 3 : ℝ)) := by
        have hxi3 : 3 * xiBar = xiStar ^ 2 := by unfold xiBar; ring
        have h1 : 3 * T ≤ xiStar ^ 2 * c + (3 * C_x / 2) * c ^ (1 / 3 : ℝ) := by
          have : 3 * (xiBar * c) = xiStar ^ 2 * c := by rw [← mul_assoc, hxi3]
          linarith only [hT_ub, this]
        have h2 : 3 * T / c ≤ xiStar ^ 2 + (3 * C_x / 2) * c ^ (-(2 / 3 : ℝ)) := by
          rw [div_le_iff₀ hc0]
          have hrp : c ^ (-(2 / 3 : ℝ)) * c = c ^ (1 / 3 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one c]
            rw [← Real.rpow_add hc0]; norm_num
          have : (xiStar ^ 2 + 3 * C_x / 2 * c ^ (-(2 / 3 : ℝ))) * c =
              xiStar ^ 2 * c + 3 * C_x / 2 * (c ^ (-(2 / 3 : ℝ)) * c) := by ring
          rw [this, hrp]; exact h1
        linarith only [hxT_sq, h2]
      have hxT_diff : xT - xiStar ≤ 15 * C_x * c ^ (-(2 / 3 : ℝ)) := by
        have hsum_ge : 1 / 10 ≤ xT + xiStar := by linarith [xiStar_gt_005, hxT_gt]
        have hprod : (xT - xiStar) * (xT + xiStar) = xT ^ 2 - xiStar ^ 2 := by ring
        have h1 : (xT - xiStar) * (1 / 10) ≤ (xT - xiStar) * (xT + xiStar) :=
          mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hxT_gt.le)
        linarith only [h1, hprod, hdiff_sq]
      set rT : ℝ := xT - xiStar
      have hrT_pos : 0 < rT := sub_pos.mpr hxT_gt
      have hrT_le1 : rT ≤ 1 := hxT_diff.trans hr1
      -- `cumulN xT ≤ (1/2) √(9 kTip^2 + 16/9) * rT^{3/2}`
      have hcum_ub : cumulN xT ≤ (1 / 2 : ℝ) * Real.sqrt (9 * kTip ^ 2 + 16 / 9) * (rT * Real.sqrt rT) := by
        have hρ_ub : ∀ s ∈ Icc xiStar xT, rhoU s ≤ Real.sqrt (9 * kTip ^ 2 + 16 / 9) * Real.sqrt rT := by
          intro s hs
          have hs_diff : s - xiStar ≤ rT := by dsimp [rT]; linarith only [hs.2]
          have hsq : rhoU s ^ 2 ≤ (9 * kTip ^ 2 + 16 / 9) * rT := by
            have h1 := (rhoU_sq_bounds (r := s - xiStar) (sub_nonneg.mpr hs.1)).2
            rw [add_sub_cancel] at h1
            calc rhoU s ^ 2 ≤ 9 * kTip ^ 2 * (s - xiStar) + 16 / 9 * (s - xiStar) ^ 2 := h1
              _ ≤ 9 * kTip ^ 2 * rT + 16 / 9 * rT := by
                  have hnn : 0 ≤ s - xiStar := sub_nonneg.mpr hs.1
                  have hsq_le : (s - xiStar) ^ 2 ≤ rT := by nlinarith only [hnn, hs_diff, hrT_le1]
                  have hk2 : 0 ≤ 9 * kTip ^ 2 := by positivity
                  nlinarith only [hs_diff, hsq_le, hk2]
              _ = (9 * kTip ^ 2 + 16 / 9) * rT := by ring
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.le_sqrt_of_sq_le hsq
        have hcum_le : cumulN xT ≤ (1 / 2 : ℝ) * (xT - xiStar) * (Real.sqrt (9 * kTip ^ 2 + 16 / 9) * Real.sqrt rT) := by
          unfold cumulN
          have hint1 : IntervalIntegrable rhoU volume xiStar xT :=
            (continuousOn_rhoU.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hxT_gt.le
          have hint2 : IntervalIntegrable (fun _ : ℝ => Real.sqrt (9 * kTip ^ 2 + 16 / 9) * Real.sqrt rT) volume xiStar xT :=
            intervalIntegrable_const
          have hm := intervalIntegral.integral_mono_on hxT_gt.le hint1 hint2 hρ_ub
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          linarith only [hm]
        dsimp [rT] at hcum_le ⊢
        linarith only [hcum_le]
      have hcum_c : c * cumulN xT < C_N := by
        have hsqrt_le : Real.sqrt rT ≤ Real.sqrt (15 * C_x) * c ^ (-(1 / 3 : ℝ)) := by
          have h1 : Real.sqrt rT ≤ Real.sqrt (15 * C_x * c ^ (-(2 / 3 : ℝ))) := Real.sqrt_le_sqrt hxT_diff
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (c ^ (-(2 / 3 : ℝ))), ← Real.rpow_mul hc0.le] at h1
          rw [show (-(2 / 3 : ℝ)) * (1 / 2 : ℝ) = -(1 / 3 : ℝ) by norm_num] at h1
          exact h1
        have hpow : c * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) = 1 := by
          rw [← Real.rpow_add hc0, show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one, mul_inv_cancel₀ hc0.ne']
        have hprod : c * (rT * Real.sqrt rT) ≤ 15 * C_x * Real.sqrt (15 * C_x) := by
          calc c * (rT * Real.sqrt rT)
              ≤ c * ((15 * C_x * c ^ (-(2 / 3 : ℝ))) * (Real.sqrt (15 * C_x) * c ^ (-(1 / 3 : ℝ)))) := by
                gcongr
            _ = (15 * C_x * Real.sqrt (15 * C_x)) * (c * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)))) := by ring
            _ = 15 * C_x * Real.sqrt (15 * C_x) := by rw [hpow, mul_one]
        calc c * cumulN xT
            ≤ c * ((1 / 2 : ℝ) * Real.sqrt (9 * kTip ^ 2 + 16 / 9) * (rT * Real.sqrt rT)) := by gcongr
          _ = (1 / 2 : ℝ) * Real.sqrt (9 * kTip ^ 2 + 16 / 9) * (c * (rT * Real.sqrt rT)) := by ring
          _ ≤ (1 / 2 : ℝ) * Real.sqrt (9 * kTip ^ 2 + 16 / 9) * (15 * C_x * Real.sqrt (15 * C_x)) := by gcongr
          _ < C_N := by dsimp [C_N]; linarith
      have hcum_lt : cumulN xT < cumulN x := by
        have h1 : c * cumulN xT < c * cumulN x := by linarith only [hcum_c, hzeta_gt, hu_lo, hb_cum]
        exact (mul_lt_mul_iff_right₀ hc0).mp h1
      have hxT_lt_x : xT < x := by
        by_contra hle
        exact hcum_lt.not_ge (cumulN_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hb_re.le)
          (Set.mem_Ici.mpr hxT_gt.le) (not_lt.mp hle))
      have hsq : xT ^ 2 < x ^ 2 := sq_lt_sq' (by linarith [xiStar_pos, hxT_gt]) hxT_lt_x
      rw [hxT_sq] at hsq
      have h1 : 3 * T < x ^ 2 * c := (div_lt_iff₀ hc0).mp hsq
      linarith only [h1]
  have hg_nonneg : 0 ≤ g (c * x ^ 2 / 3) := hwf.2.2.2 _ hT_le_t
  unfold gwBoasH
  rw [hb_eq, hankelContinuationW_ofReal prob.hw hc0 hwf.1.cont hwf.1.int_lift hwf.1.fourier_odd x]
  have hreal_eq : ((prob.cardyNorm (c / 12) g : ℝ) : ℂ)⁻¹ *
        (g (c * x ^ 2 / 3) : ℂ) * Complex.exp (((2 * π / 3 : ℝ) : ℂ) * (c : ℂ) * (x : ℂ)) =
      (((prob.cardyNorm (c / 12) g)⁻¹ * g (c * x ^ 2 / 3) *
        Real.exp ((2 * π / 3) * c * x) : ℝ) : ℂ) := by
    rw [show (((2 * π / 3 : ℝ) : ℂ) * (c : ℂ) * (x : ℂ)) = (((2 * π / 3 * c * x : ℝ) : ℂ)) by
        push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; ring
  rw [hreal_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le) hg_nonneg) (Real.exp_pos _).le⟩

/-! ### 3. Strip sup bound and general-weight `I₀` slit-mass bound -/

theorem gwBoasH_strip_sup (prob : FixedWeightProblem) :
    ∃ c₀ C_e : ℝ, max 10000 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C_e ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        0 < prob.cardyNorm (c / 12) g →
        ∀ {ζ : ℂ}, ζ ∈ zetaStrip c →
          ‖gwBoasH prob c g ζ‖ ≤ C_e * Real.exp ((2 * π / 3) * c * (bOfZeta c ζ).re) := by
  obtain ⟨c_e, C_e, _, hc_e, hC_e, _, h_edge⟩ := generalWeight_strip_bounds prob
  refine ⟨max (max 10000 (24 * prob.totalShift)) c_e, C_e, le_max_left _ _, hC_e,
    fun {c} hc {g} hg hM_pos {ζ} hζ => ?_⟩
  have hc0 : 0 < c := by linarith [(le_max_left _ _).trans ((le_max_left _ _).trans hc)]
  have hc_e' : c_e ≤ c := (le_max_right _ _).trans hc
  have hG_sup := (h_edge hc_e' hg).2.2 (bOfZeta c ζ) (bOfZeta_mem hc0 hζ).2.le
  unfold gwBoasH
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
    Complex.norm_exp]
  have hexp_re : (((2 * π / 3 : ℝ) : ℂ) * (c : ℂ) * bOfZeta c ζ).re =
      (2 * π / 3) * c * (bOfZeta c ζ).re := by simp [Complex.mul_re]
  rw [hexp_re]
  calc (prob.cardyNorm (c / 12) g)⁻¹ * ‖hankelContinuationW prob.w c g (bOfZeta c ζ)‖ *
        Real.exp ((2 * π / 3) * c * (bOfZeta c ζ).re)
      ≤ (prob.cardyNorm (c / 12) g)⁻¹ * (C_e * prob.cardyNorm (c / 12) g) *
          Real.exp ((2 * π / 3) * c * (bOfZeta c ζ).re) := by gcongr
    _ = C_e * Real.exp ((2 * π / 3) * c * (bOfZeta c ζ).re) := by field_simp [hM_pos.ne']

/-- Polynomial-prefactor slit domination: for every `prob : FixedWeightProblem`,
`∫_{ξ_*}^∞ |g(c t^2 / 3)| I₀(c L(t)) dt ≤ C_slit c⁻¹ M[g]`. -/
private lemma gw_eSlitMass (prob : FixedWeightProblem) :
    ∃ c₀ C_slit : ℝ, max 10000 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C_slit ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        IntegrableOn (fun t : ℝ => |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t)) (Ioi xiStar) ∧
        ∫ t in Ioi xiStar, |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t) ≤
          C_slit * c⁻¹ * prob.cardyNorm (c / 12) g := by
  obtain ⟨CV, hCV, hV⟩ := generalWeight_cardyV_leading prob xiStar_pos
  obtain ⟨CI, hCI_nn, hI0⟩ := besselI_asymptotic_real 0
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob xiStar_pos
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * xiStar))
  let L₀ : ℝ := 2 * π * xiStar / 3
  have hL0_pos : 0 < L₀ := by dsimp [L₀]; positivity [xiStar_pos]
  let c₀ : ℝ := max (max 10000 (24 * prob.totalShift)) (max (2 * CV) (CI / L₀))
  let C_V : ℝ := 4 / ((2 * xiStar) ^ (prob.w - 1) * q₀)
  have hCV_pos : 0 < C_V := by dsimp [C_V]; positivity [xiStar_pos]
  let C_slit : ℝ := (3 / (2 * xiStar)) * C_V
  refine ⟨c₀, C_slit, le_max_left _ _, by dsimp [C_slit]; positivity [xiStar_pos],
    fun {c} hc {g} hg => ?_⟩
  have hc10 : 10000 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hc_2CV : 2 * CV ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc_CI : CI / L₀ ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hcm : max 1 (24 * prob.totalShift) ≤ c := max_le hc1 hcS
  -- Pointwise domination `besselI0 (c * besselL t) ≤ C_V * prob.cardyV (c / 12) (c * t^2 / 3)` for `t ≥ xiStar`
  have hI0_le_V : ∀ {t : ℝ}, xiStar ≤ t →
      Bessel.besselI0 (c * Bessel.besselL t) ≤ C_V * prob.cardyV (c / 12) (c * t ^ 2 / 3) := by
    intro t ht
    have ht0 : 0 < t := xiStar_pos.trans_le ht
    let z : ℝ := c * (2 * π * t / 3)
    have hz_pos : 0 < z := by dsimp [z]; positivity
    have hI0_eq : Bessel.besselI0 (c * Bessel.besselL t) = besselI 0 z := by
      unfold Bessel.besselI0 besselI besselS besselTerm Bessel.besselL
      simp only [pow_zero, one_mul, add_zero]
      congr 1
    have hCI_le1 : CI / z ≤ 1 := by
      rw [div_le_one hz_pos]
      have h1 : CI ≤ c * L₀ := (div_le_iff₀ hL0_pos).mp hc_CI
      have h2 : c * L₀ ≤ z := by dsimp [z, L₀]; gcongr
      linarith
    have hI_hi : besselI 0 z ≤ 2 * besselAs z := by
      have h1 := (abs_le.mp ((hI0 hz_pos).trans hCI_le1)).2
      exact (div_le_iff₀ (besselAs_pos hz_pos)).mp (by linarith)
    have hV_lo : (1 / 2) * cardyLeading prob c t ≤ prob.cardyV (c / 12) (c * t ^ 2 / 3) := by
      have hCV_half : CV / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
      have h1 := (abs_le.mp ((hV hcm ht).trans hCV_half)).1
      exact (le_div_iff₀ (cardyLeading_pos prob hc0 ht0)).mp (by linarith)
    have hpow_ge : (2 * xiStar) ^ (prob.w - 1) ≤ (2 * t) ^ (prob.w - 1) :=
      pow_le_pow_left₀ (by positivity [xiStar_pos]) (by linarith) _
    have hq_ge : q₀ ≤ nullAmp prob t := (hq_bds ht).1
    have hlead_ge : (2 * xiStar) ^ (prob.w - 1) * q₀ * besselAs z ≤ cardyLeading prob c t := by
      unfold cardyLeading
      have hAs := (besselAs_pos hz_pos).le
      calc (2 * xiStar) ^ (prob.w - 1) * q₀ * besselAs z
          = (2 * xiStar) ^ (prob.w - 1) * besselAs z * q₀ := by ring
        _ ≤ (2 * t) ^ (prob.w - 1) * besselAs z * nullAmp prob t := by gcongr
    rw [hI0_eq]
    calc besselI 0 z ≤ 2 * besselAs z := hI_hi
      _ = C_V * ((1 / 2) * ((2 * xiStar) ^ (prob.w - 1) * q₀ * besselAs z)) := by
          dsimp [C_V]; field_simp [hq0_pos.ne', (pow_pos (mul_pos two_pos xiStar_pos) (prob.w - 1)).ne']; ring
      _ ≤ C_V * ((1 / 2) * cardyLeading prob c t) := by gcongr
      _ ≤ C_V * prob.cardyV (c / 12) (c * t ^ 2 / 3) := by gcongr
  -- Change of variables `s = c * t^2 / 3` on `Ioi xiStar`
  let φ : ℝ → ℝ := fun t => c * t ^ 2 / 3
  let φ' : ℝ → ℝ := fun t => (2 * c / 3) * t
  have hφ_deriv : ∀ t ∈ Ioi xiStar, HasDerivWithinAt φ (φ' t) (Ioi xiStar) t := fun t _ => by
    have h : HasDerivAt φ (φ' t) t := by
      dsimp [φ, φ']; exact (((hasDerivAt_id t).pow 2).const_mul c |>.div_const 3).congr_deriv (by simp; ring)
    exact h.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi xiStar) := fun t₁ ht₁ t₂ ht₂ heq => by
    dsimp [φ] at heq
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by
      have h1 : c * t₁ ^ 2 = c * t₂ ^ 2 := by linarith
      exact mul_left_cancel₀ hc0.ne' h1
    nlinarith [xiStar_pos.trans (mem_Ioi.mp ht₁), xiStar_pos.trans (mem_Ioi.mp ht₂)]
  have hφ_img : φ '' Ioi xiStar = Ioi (c * xiStar ^ 2 / 3) := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩
      dsimp [φ]; rw [mem_Ioi] at ht ⊢
      have hsq : xiStar ^ 2 < t ^ 2 := sq_lt_sq' (by linarith [xiStar_pos]) ht
      nlinarith
    · intro hs
      have hs0 : 0 < s := lt_of_le_of_lt (by positivity) (mem_Ioi.mp hs)
      refine ⟨Real.sqrt (3 * s / c), ?_, ?_⟩
      · rw [mem_Ioi, Real.lt_sqrt xiStar_pos.le, lt_div_iff₀ hc0]; linarith [mem_Ioi.mp hs]
      · dsimp [φ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
  have hV_int_img : IntegrableOn (fun s => |g s| * prob.cardyV (c / 12) s) (Ioi (c * xiStar ^ 2 / 3)) :=
    hg.int_cardy.mono_set (Ioi_subset_Ioi (by positivity))
  have hV_pull : IntegrableOn (fun t => |φ' t| * (|g (φ t)| * prob.cardyV (c / 12) (φ t))) (Ioi xiStar) := by
    have h := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj (g := fun s => |g s| * prob.cardyV (c / 12) s)).mp (hφ_img ▸ hV_int_img)
    simpa [smul_eq_mul] using h
  have hcont_V : Continuous (prob.cardyV (c / 12)) := by
    have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
      ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
  have hmeas_lhs : AEStronglyMeasurable (fun t : ℝ => |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t))
      (volume.restrict (Ioi xiStar)) :=
    (((hg.cont.comp_continuous (by fun_prop) (fun t => by change 0 ≤ c * t ^ 2 / 3; positivity)).abs).mul
      (PoissonJensen.continuous_besselI0.comp (continuous_const.mul (by unfold Bessel.besselL; fun_prop)))).aestronglyMeasurable
  have hpt_dom : ∀ t ∈ Ioi xiStar,
      ‖|g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t)‖ ≤
        (C_slit * c⁻¹) * (|φ' t| * (|g (φ t)| * prob.cardyV (c / 12) (φ t))) := fun t ht => by
    have ht_gt : xiStar < t := mem_Ioi.mp ht
    have ht_pos : 0 < t := xiStar_pos.trans ht_gt
    have hφ'_ge : (2 * c * xiStar / 3) ≤ |φ' t| := by
      dsimp [φ']; rw [abs_of_pos (by positivity)]; nlinarith
    have hI0_nn : 0 ≤ Bessel.besselI0 (c * Bessel.besselL t) := zero_le_one.trans (Bessel.one_le_besselI0 _)
    have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ t) :=
      prob.cardyV_nonneg (by linarith [prob.totalShift_nonneg]) (by dsimp [φ]; positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hI0_nn)]
    have h1 : |g (φ t)| * Bessel.besselI0 (c * Bessel.besselL t) ≤
        C_V * (|g (φ t)| * prob.cardyV (c / 12) (φ t)) := by
      have := hI0_le_V ht_gt.le
      calc |g (φ t)| * Bessel.besselI0 (c * Bessel.besselL t)
          ≤ |g (φ t)| * (C_V * prob.cardyV (c / 12) (φ t)) := by gcongr
        _ = C_V * (|g (φ t)| * prob.cardyV (c / 12) (φ t)) := by ring
    have h2 : C_V ≤ (C_slit * c⁻¹) * |φ' t| := by
      dsimp [C_slit]
      have hfac : (3 / (2 * xiStar)) * C_V * c⁻¹ * (2 * c * xiStar / 3) = C_V := by
        field_simp [hc0.ne', xiStar_pos.ne']
      calc C_V = (3 / (2 * xiStar) * C_V * c⁻¹) * (2 * c * xiStar / 3) := hfac.symm
        _ ≤ (3 / (2 * xiStar) * C_V * c⁻¹) * |φ' t| := mul_le_mul_of_nonneg_left hφ'_ge (by positivity [xiStar_pos])
    calc |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t)
        ≤ C_V * (|g (φ t)| * prob.cardyV (c / 12) (φ t)) := h1
      _ ≤ ((C_slit * c⁻¹) * |φ' t|) * (|g (φ t)| * prob.cardyV (c / 12) (φ t)) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (abs_nonneg _) hV_nn)
      _ = (C_slit * c⁻¹) * (|φ' t| * (|g (φ t)| * prob.cardyV (c / 12) (φ t))) := by ring
  have hint_lhs : IntegrableOn (fun t : ℝ => |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t))
      (Ioi xiStar) :=
    (hV_pull.const_mul (C_slit * c⁻¹)).mono' hmeas_lhs (ae_restrict_of_forall_mem measurableSet_Ioi hpt_dom)
  refine ⟨hint_lhs, ?_⟩
  have hmono := setIntegral_mono_on hint_lhs (hV_pull.const_mul (C_slit * c⁻¹)) measurableSet_Ioi
    (fun t ht => by
      have h := hpt_dom t ht
      rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans (Bessel.one_le_besselI0 _)))] at h)
  rw [integral_const_mul] at hmono
  have hcov : ∫ t in Ioi xiStar, |φ' t| * (|g (φ t)| * prob.cardyV (c / 12) (φ t)) =
      ∫ s in Ioi (c * xiStar ^ 2 / 3), |g s| * prob.cardyV (c / 12) s := by
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    simp only [smul_eq_mul]
  have hsub : ∫ s in Ioi (c * xiStar ^ 2 / 3), |g s| * prob.cardyV (c / 12) s ≤
      prob.cardyNorm (c / 12) g := by
    unfold FixedWeightProblem.cardyNorm
    exact setIntegral_mono_set hg.int_cardy
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg (by linarith [prob.totalShift_nonneg]) (mem_Ioi.mp hs).le))
      (Ioi_subset_Ioi (by positivity)).eventuallySubset
  rw [hcov] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hsub (by dsimp [C_slit]; positivity [xiStar_pos]))

/-! ### 4. Boundary non-vanishing a.e. and Poisson–Jensen strip bound (`1 ≤ |Im ζ| ≤ 2 log c`) -/

private lemma analytic_strip_bdy_ne_zero_ae {f : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ f {w : ℂ | |w.im| < 1 / 2})
    {b : ℂ} (hb_im : |b.im| < 1 / 2) (hb_ne : f b ≠ 0) :
    ∀ᵐ σ : ℝ ∂(volume.restrict slitPreimage), f (slitBoundaryMap σ : ℂ) ≠ 0 := by
  have hpre : IsPreconnected {w : ℂ | |w.im| < 1 / 2} := by
    have hconv : Convex ℝ {w : ℂ | |w.im| < 1 / 2} := by
      intro x hx y hy a b ha hb _
      change |x.im| < 1 / 2 at hx; change |y.im| < 1 / 2 at hy; change |(a • x + b • y).im| < 1 / 2
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
        _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (1 / 2) + b * (1 / 2) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · rw [zero_add] at *; subst ‹b = 1›; simpa using hy
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
              (mul_le_mul_of_nonneg_left hy.le hb)
        _ = 1 / 2 := by linarith
    exact hconv.isPreconnected
  have hz_re_cnt : {r : ℝ | f (r : ℂ) = 0}.Countable := by
    have heq : {r : ℝ | f (r : ℂ) = 0} =
        ⋃ n : ℕ, {r : ℝ | r ∈ Icc (-(n : ℝ)) n ∧ f (r : ℂ) = 0} := by
      ext r; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_Icc]
      refine ⟨fun hr => ?_, fun ⟨_, _, hr⟩ => hr⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |r|
      exact ⟨n, ⟨by linarith [abs_le.mp hn], by linarith [abs_le.mp hn]⟩, hr⟩
    rw [heq]
    have hfin : ∀ n : ℕ, {r : ℝ | r ∈ Icc (-(n : ℝ)) n ∧ f (r : ℂ) = 0}.Finite := by
      intro n; by_contra hinf; rw [Set.not_finite] at hinf
      obtain ⟨r₀, _, hacc⟩ := hinf.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ hr => hr.1)
      have hfreq : ∃ᶠ z in 𝓝[≠] (r₀ : ℂ), f z = 0 := by
        rw [Filter.frequently_iff]; intro U hU
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
        obtain ⟨V, hV, hVU⟩ := hU; obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hV
        rw [accPt_iff_frequently] at hacc
        obtain ⟨r, ⟨hr_ne, hr_mem⟩, hr_ball⟩ := (hacc.and_eventually (Metric.ball_mem_nhds r₀ hε_pos)).exists
        rw [Real.dist_eq] at hr_ball
        have hr_ball' : (r : ℂ) ∈ Metric.ball (r₀ : ℂ) ε := by
          simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] using hr_ball
        exact ⟨(r : ℂ), hVU ⟨hball hr_ball', fun he => hr_ne (Complex.ofReal_injective he)⟩, hr_mem.2⟩
      exact hb_ne (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre (by simp : (r₀ : ℂ) ∈ _) hfreq hb_im)
    exact Set.countable_iUnion fun n => (hfin n).countable
  have hσ_cnt : {σ : ℝ | σ ∈ slitPreimage ∧ f (slitBoundaryMap σ : ℂ) = 0}.Countable := by
    have hsub : {σ : ℝ | σ ∈ slitPreimage ∧ f (slitBoundaryMap σ : ℂ) = 0} ⊆
        ⋃ r ∈ {r : ℝ | f (r : ℂ) = 0}, {σ : ℝ | σ ∈ slitPreimage ∧ slitBoundaryMap σ = r} :=
      fun σ ⟨hσ, h0⟩ => mem_iUnion₂.mpr ⟨slitBoundaryMap σ, h0, hσ, rfl⟩
    exact (hz_re_cnt.biUnion fun r _ => (slitBoundaryMap_preimage_finite r).countable).mono hsub
  unfold slitPreimage
  rw [ae_restrict_iff' (measurableSet_Ioo.union measurableSet_Ioi)]
  filter_upwards [compl_mem_ae_iff.mpr (hσ_cnt.measure_zero volume)] with σ hσ hmem h0
  exact hσ ⟨hmem, h0⟩

private lemma gwBoasH_strip_pj_pos (prob : FixedWeightProblem) {c C_e C_slit : ℝ}
    (hc10000 : 10000 ≤ c) (hCe : 0 < C_e) (hCslit : 0 < C_slit)
    {g : ℝ → ℝ} (hg : TestClass prob (c / 12) g)
    (hM_pos : 0 < prob.cardyNorm (c / 12) g)
    (hdiff : DifferentiableOn ℂ (hankelContinuationW prob.w c g) {b : ℂ | |b.im| < 1 / 2})
    (hcont : ContinuousOn (hankelContinuationW prob.w c g) {b : ℂ | |b.im| ≤ 1 / 2})
    (hedge_all : ∀ {b : ℂ}, |b.im| ≤ 1 / 2 →
      ‖hankelContinuationW prob.w c g b‖ ≤ C_e * prob.cardyNorm (c / 12) g)
    (heS_int : IntegrableOn (fun t : ℝ => |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t)) (Ioi xiStar))
    (heS_le : ∫ t in Ioi xiStar, |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t) ≤
      C_slit * c⁻¹ * prob.cardyNorm (c / 12) g)
    {w : ℂ} (hw : w ∈ zetaStrip c) (hre_w : 0 < w.re) (him1_w : 1 ≤ w.im)
    (hbim_le : |(bOfZeta c w).im| ≤ 1 / 4) (hwG : hankelContinuationW prob.w c g (bOfZeta c w) ≠ 0) :
    let C_log : ℝ := max 0 (Real.log (2 * C_slit)) + 1 + max 0 (Real.log C_e) + 4 +
      (1 / 2 : ℝ) * Real.log (2 * π / 3) + (1 / 2 : ℝ) * Real.log 2 + 35
    let C₁ : ℝ := Real.exp C_log * (16 * 16)
    ‖gwBoasH prob c g w‖ ≤ C₁ * c ^ 2 * ‖1 + w / (c : ℂ)‖ ^ 3 * Real.exp (2 * π * w.im) := by
  intro C_log C₁
  have hc0 : 0 < c := by linarith
  have hc8 : 8 ≤ c := by linarith
  set b := bOfZeta c w
  have hb_mem : b ∈ lowerBoasRightDom := bOfZeta_mem hc0 hw
  have hbw_im_pos : 0 < b.im := by
    rcases lt_trichotomy b.im 0 with hn | hz | hp
    · have hneg : (zetaRight c b).im < 0 := by
        have hb_conj : starRingEnd ℂ b ∈ lowerBoasRightDom :=
          ⟨by simpa using hb_mem.1, by simpa using hb_mem.2⟩
        have hpos_conj := zetaRight_im_pos_of_im_pos hc0 hb_conj (by simpa using hn)
        have hc := congrArg Complex.im (zetaRight_conj hb_mem (c' := c))
        simp only [Complex.conj_im] at hc; linarith only [hpos_conj, hc]
      rw [zetaRight_bOfZeta hc0 hw] at hneg; linarith
    · have heq : b = (b.re : ℂ) := Complex.ext rfl hz
      have hzr : (zetaRight c b).im = 0 := by rw [heq, zetaRight_ofReal hb_mem.1]; simp
      rw [zetaRight_bOfZeta hc0 hw] at hzr; linarith
    · exact hp
  have hb_strip : b ∈ slitStrip := ⟨hb_mem.2, fun ⟨him, _⟩ => hbw_im_pos.ne' him⟩
  obtain ⟨z₀, hz₀_uhp, hz₀_eq⟩ := confB_surjOn hb_strip
  have hz₀_im : 0 < z₀.im := hz₀_uhp
  set x₀ := z₀.re; set y₀ := z₀.im
  set M := prob.cardyNorm (c / 12) g
  let F : ℂ → ℂ := fun z => (M⁻¹ : ℂ) * hankelContinuationW prob.w c g (confB z)
  let F_bdy : ℝ → ℂ := fun σ => (M⁻¹ : ℂ) * hankelContinuationW prob.w c g (confB (σ : ℂ))
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := fun z hz =>
    (hdiff.comp (fun u hu => (hasDerivAt_confB hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (confB_mem_slitStrip hu).1) z hz).const_mul _
  have hF_bd : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ C_e := fun z hz => by
    have hbd := hedge_all (confB_mem_slitStrip hz).1.le
    dsimp [F]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
    calc M⁻¹ * ‖hankelContinuationW prob.w c g (confB z)‖ ≤ M⁻¹ * (C_e * M) := by gcongr
      _ = C_e := by field_simp [hM_pos.ne']
  have hF_bdy : ∀ᵐ σ : ℝ ∂volume, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝 (F_bdy σ)) := by
    have hnull : volume ({-1, 0, 1} : Set ℝ) = 0 := ({-1, 0, 1} : Set ℝ).toFinite.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with σ hnot
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hcontB := confB_continuousWithinAt_real hnot.2.1 hnot.2.2 hnot.1
    have htB : Tendsto confB (𝓝[{z : ℂ | 0 < z.im}] (σ : ℂ)) (𝓝[{b : ℂ | |b.im| ≤ 1 / 2}] (confB (σ : ℂ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hcontB.tendsto.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => hz.le), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (confB_mem_slitStrip hz).1.le
    have hcb_mem : confB (σ : ℂ) ∈ {b : ℂ | |b.im| ≤ 1 / 2} := by
      rcases lt_trichotomy σ (-1) with hm | rfl | hm1
      · simp [confB_real_im_of_lt_neg_one hm]
      · exact absurd rfl hnot.1
      · rcases lt_trichotomy σ 0 with h0 | rfl | h0
        · simp [confB_real_im_of_mem_Ioo_neg_one_zero ⟨hm1, h0⟩]
        · exact absurd rfl hnot.2.1
        · rcases lt_trichotomy σ 1 with h1 | rfl | h1
          · simp [confB_real_im_of_mem_Ioo_zero_one ⟨h0, h1⟩]
          · exact absurd rfl hnot.2.2
          · simp [confB_real_im_of_one_lt h1]
    exact tendsto_const_nhds.mul ((hcont.continuousWithinAt hcb_mem).tendsto.comp htB)
  have hFz₀_ne : F z₀ ≠ 0 := by
    dsimp [F]; rw [hz₀_eq]; exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne')) hwG
  obtain ⟨hPJ_int, hPJ_le⟩ := halfPlane_poissonJensen hCe hF_diff hF_bd hF_bdy hz₀_im hFz₀_ne
  change Integrable (fun σ => Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ) at hPJ_int
  change Real.log ‖F z₀‖ ≤ ∫ σ, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ at hPJ_le
  have hslit_confB : ∀ σ ∈ slitPreimage, confB (σ : ℂ) = (slitBoundaryMap σ : ℂ) := by
    intro σ hσ
    rcases hσ with (hIoo : σ ∈ Ioo (-1) 0) | (hIoi : 1 < σ)
    · exact Complex.ext (confB_real_re hIoo.2.ne (by linarith [hIoo.2]) hIoo.1.ne')
        (confB_real_im_of_mem_Ioo_neg_one_zero hIoo)
    · exact Complex.ext (confB_real_re (by linarith) hIoi.ne' (by linarith))
        (confB_real_im_of_one_lt hIoi)
  have hdisj : Disjoint slitPreimage edgePreimage := by
    rw [Set.disjoint_left]; intro σ h1 h2
    rcases h1 with h1 | (h1 : 1 < σ)
    · rcases h2 with (h2 : σ < -1) | h2
      · linarith [h1.1]
      · linarith [h1.2, h2.1]
    · rcases h2 with (h2 : σ < -1) | h2
      · linarith
      · linarith [h2.2]
  have hunion_ae : (slitPreimage ∪ edgePreimage : Set ℝ) =ᵐ[volume] univ := by
    have hnull : volume ({-1, 0, 1} : Set ℝ) = 0 := ({-1, 0, 1} : Set ℝ).toFinite.measure_zero volume
    refine Filter.eventuallyEqSet_iff'.2 ?_
    change ∀ᵐ σ ∂volume, (σ ∈ slitPreimage ∪ edgePreimage) = (σ ∈ (univ : Set ℝ))
    rw [ae_iff]; refine measure_mono_null (fun σ hσ => ?_) hnull
    by_contra hnot; apply hσ; apply propext
    simp only [mem_union, slitPreimage, edgePreimage, mem_Ioo, mem_Ioi, mem_Iio, mem_univ, iff_true]
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    rcases lt_or_gt_of_ne hnot.1 with hm | hm
    · exact Or.inr (Or.inl hm)
    · rcases lt_or_gt_of_ne hnot.2.1 with h0 | h0
      · exact Or.inl (Or.inl ⟨hm, h0⟩)
      · rcases lt_or_gt_of_ne hnot.2.2 with h1 | h1
        · exact Or.inr (Or.inr ⟨h0, h1⟩)
        · exact Or.inl (Or.inr h1)
  have hpk_int : Integrable (poissonKernel x₀ y₀) := integrable_poissonKernel x₀ hz₀_im
  set m : ℝ := slitMass x₀ y₀
  have hm_pos : 0 < m := by
    have hi : 0 < ∫ σ in Ioo (-1 : ℝ) 0, poissonKernel x₀ y₀ σ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun σ => poissonKernel_nonneg (x := x₀) hz₀_im.le σ)
        hpk_int.integrableOn).mpr ?_
      have hsupp : Function.support (poissonKernel x₀ y₀) ∩ Ioo (-1 : ℝ) 0 = Ioo (-1) 0 := by
        ext σ; simp [poissonKernel_pos (x := x₀) hz₀_im σ |>.ne']
      rw [hsupp, Real.volume_Ioo]; norm_num
    exact hi.trans_le (setIntegral_mono_set hpk_int.integrableOn
      (Eventually.of_forall fun σ => poissonKernel_nonneg (x := x₀) hz₀_im.le σ)
      (ae_of_all _ fun _ hσ => Set.subset_union_left hσ))
  have hm_le : m ≤ 1 := by
    calc slitMass x₀ y₀ ≤ ∫ σ, poissonKernel x₀ y₀ σ :=
          setIntegral_le_integral hpk_int (Eventually.of_forall fun σ => poissonKernel_nonneg (x := x₀) hz₀_im.le σ)
      _ = 1 := integral_poissonKernel x₀ hz₀_im
  have htot : m + ∫ σ in edgePreimage, poissonKernel x₀ y₀ σ = 1 := by
    unfold m slitMass
    rw [← setIntegral_union hdisj (measurableSet_Iio.union measurableSet_Ioo)
      hpk_int.integrableOn hpk_int.integrableOn, setIntegral_congr_set hunion_ae, setIntegral_univ,
      integral_poissonKernel x₀ hz₀_im]
  have hsplit_eq : ∫ σ : ℝ, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ =
      (∫ σ in slitPreimage, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ) +
        (∫ σ in edgePreimage, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae]
    exact setIntegral_union hdisj (measurableSet_Iio.union measurableSet_Ioo)
      hPJ_int.integrableOn hPJ_int.integrableOn
  have hedge_le : ∫ σ in edgePreimage, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ ≤
      (1 - m) * max 0 (Real.log C_e) := by
    have hpt : ∀ σ ∈ edgePreimage,
        Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ ≤ max 0 (Real.log C_e) * poissonKernel x₀ y₀ σ := by
      intro σ hσ
      have hbim_σ : |(confB (σ : ℂ)).im| ≤ 1 / 2 := by
        rcases hσ with (h : σ < -1) | ⟨h0, h1⟩
        · rw [confB_real_im_of_lt_neg_one h]; norm_num
        · rw [confB_real_im_of_mem_Ioo_zero_one ⟨h0, h1⟩]; norm_num
      have hbd_σ : ‖F_bdy σ‖ ≤ C_e := by
        dsimp [F_bdy]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
        calc M⁻¹ * ‖hankelContinuationW prob.w c g (confB (σ : ℂ))‖
            ≤ M⁻¹ * (C_e * M) := by gcongr; exact hedge_all hbim_σ
          _ = C_e := by field_simp [hM_pos.ne']
      have hP0 := poissonKernel_nonneg (x := x₀) hz₀_im.le σ
      rcases eq_or_lt_of_le (norm_nonneg (F_bdy σ)) with he0 | hpos
      · simp [← he0]; positivity
      · exact mul_le_mul_of_nonneg_right ((Real.log_le_log hpos hbd_σ).trans (le_max_right _ _)) hP0
    have hm1 := setIntegral_mono_on hPJ_int.integrableOn (hpk_int.integrableOn.const_mul _)
      (measurableSet_Iio.union measurableSet_Ioo) hpt
    rw [integral_const_mul] at hm1
    change ∫ σ in edgePreimage, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ ≤
      max 0 (Real.log C_e) * ∫ σ in edgePreimage, poissonKernel x₀ y₀ σ at hm1
    have hce_nn : 0 ≤ max 0 (Real.log C_e) := le_max_left _ _
    nlinarith only [hm1, htot, hce_nn]
  let φ : ℝ → ℝ := fun t => (|g (c * t ^ 2 / 3)| / M) * Bessel.besselI0 (c * Bessel.besselL t)
  have hφ_cont : Continuous φ :=
    ((hg.cont.comp_continuous (by fun_prop) (fun t => by change 0 ≤ c * t ^ 2 / 3; positivity)).abs.div_const M).mul
      (PoissonJensen.continuous_besselI0.comp (continuous_const.mul (by unfold Bessel.besselL; fun_prop)))
  have hφ_nn : ∀ t ∈ Ioi xiStar, 0 ≤ φ t := fun _ _ =>
    mul_nonneg (div_nonneg (abs_nonneg _) hM_pos.le) (zero_le_one.trans (Bessel.one_le_besselI0 _))
  have hφ_int : IntegrableOn φ (Ioi xiStar) :=
    IntegrableOn.congr_fun (heS_int.div_const M) (fun t _ => by dsimp [φ]; ring) measurableSet_Ioi
  have hIφ_le : 2 * ∫ t in Ioi xiStar, φ t ≤ 2 * C_slit * c⁻¹ := by
    have heq : ∫ t in Ioi xiStar, φ t =
        (∫ t in Ioi xiStar, |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t)) / M := by
      rw [← integral_div]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp [φ]; ring
    rw [heq]
    calc 2 * ((∫ t in Ioi xiStar, |g (c * t ^ 2 / 3)| * Bessel.besselI0 (c * Bessel.besselL t)) / M)
        ≤ 2 * ((C_slit * c⁻¹ * M) / M) := by gcongr
      _ = 2 * C_slit * c⁻¹ := by field_simp [hM_pos.ne']
  obtain ⟨hf_pull_int, hf_pull_eq⟩ :=
    setIntegral_slitPreimage_div_slitDensity (x := x₀) hz₀_im hφ_cont.measurable hφ_nn hφ_int
  let K_val : ℝ → ℝ := fun σ => Bessel.besselI0 (c * Bessel.besselL |slitBoundaryMap σ|)
  let f : ℝ → ℝ := fun σ => φ |slitBoundaryMap σ| / slitDensity x₀ y₀ σ
  have hK_pos : ∀ σ : ℝ, 0 < K_val σ := fun _ => lt_of_lt_of_le zero_lt_one (Bessel.one_le_besselI0 _)
  have hf_eq_Fbdy : ∀ σ ∈ slitPreimage, f σ = ‖F_bdy σ‖ * K_val σ / slitDensity x₀ y₀ σ := fun σ hσ => by
    dsimp [f, φ, K_val, F_bdy]
    rw [hslit_confB σ hσ, hankelContinuationW_ofReal prob.hw hc0 hg.cont hg.int_lift hg.fourier_odd (slitBoundaryMap σ),
      norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hM_pos, sq_abs]; ring
  have hG_ne_ae := analytic_strip_bdy_ne_zero_ae
    (hdiff.analyticOnNhd (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    hb_mem.2 hwG
  have hf_pos_ae : ∀ᵐ σ ∂(volume.restrict slitPreimage), 0 < f σ := by
    filter_upwards [hG_ne_ae, slitDensity_pos_ae (x := x₀) hz₀_im,
      ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioi)] with σ hG hω hσ
    rw [hf_eq_Fbdy σ hσ]
    have hF_pos : 0 < ‖F_bdy σ‖ := by
      dsimp [F_bdy]; rw [hslit_confB σ hσ]
      exact norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne')) hG)
    exact div_pos (mul_pos hF_pos (hK_pos σ)) hω
  obtain ⟨hlogB_int, hlogB_le⟩ := setIntegral_log_slitBoundaryMap_le_of_confB hz₀_im
  have hident := identification_integrand_integrable x₀ hz₀_im
  have hlogK_int : IntegrableOn (fun σ => Real.log (K_val σ) * poissonKernel x₀ y₀ σ) slitPreimage := by
    have hmeas_K : AEStronglyMeasurable (fun σ => Real.log (K_val σ) * poissonKernel x₀ y₀ σ)
        (volume.restrict slitPreimage) :=
      ((Real.measurable_log.comp (PoissonJensen.continuous_besselI0.measurable.comp (measurable_const.mul
        ((by unfold Bessel.besselL; fun_prop : Continuous Bessel.besselL).measurable.comp
          measurable_slitBoundaryMap.abs)))).mul
        (continuous_poissonKernel x₀ hz₀_im).measurable).aestronglyMeasurable
    refine ((hident.const_mul (c + 1 / 2)).add
      (hpk_int.integrableOn.const_mul (4 + (1 / 2 : ℝ) * (|Real.log c| + |Real.log (2 * π * xiStar / 3)|)))).mono'
      hmeas_K ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioi)] with σ hσ
    have hge : xiStar ≤ |slitBoundaryMap σ| := by
      rcases hσ with hIoo | hIoi
      · exact (xiStar_le_slitBoundaryMap hIoo).trans (le_abs_self _)
      · linarith [slitBoundaryMap_le_neg_xiStar hIoi, neg_abs_le (slitBoundaryMap σ)]
    have hasy := Bessel.log_besselK_asymptotic hc8 hge
    rw [show Bessel.besselK (c / 12) (c * |slitBoundaryMap σ| ^ 2 / 3) = K_val σ by
      simpa [K_val] using Bessel.besselK_shift (c' := c) (x := |slitBoundaryMap σ|) (j := 0) hc0
        (xiStar_pos.trans_le hge).le] at hasy
    have hbL : Bessel.besselL |slitBoundaryMap σ| = slitL (slitBoundaryMap σ) := rfl
    rw [hbL] at hasy
    have hL_ge : 2 * π * xiStar / 3 ≤ slitL (slitBoundaryMap σ) := by unfold slitL; gcongr
    have hL_pos : 0 < slitL (slitBoundaryMap σ) := lt_of_lt_of_le (by positivity [xiStar_pos]) hL_ge
    have hlogL : |Real.log (slitL (slitBoundaryMap σ))| ≤
        |Real.log (2 * π * xiStar / 3)| + slitL (slitBoundaryMap σ) := by
      have h1 := Real.log_le_log (by positivity [xiStar_pos]) hL_ge
      have h2 := Real.log_le_sub_one_of_pos hL_pos
      rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log (2 * π * xiStar / 3)), abs_nonneg (Real.log (2 * π * xiStar / 3))]
    have hlogcL : |Real.log (c * slitL (slitBoundaryMap σ))| ≤
        |Real.log c| + |Real.log (2 * π * xiStar / 3)| + slitL (slitBoundaryMap σ) := by
      rw [Real.log_mul hc0.ne' hL_pos.ne']
      linarith only [abs_add_le (Real.log c) (Real.log (slitL (slitBoundaryMap σ))), hlogL]
    have hlogK_bd : |Real.log (K_val σ)| ≤ (c + 1 / 2) * slitL (slitBoundaryMap σ) +
        (4 + (1 / 2 : ℝ) * (|Real.log c| + |Real.log (2 * π * xiStar / 3)|)) := by
      have h1 : |Real.log (K_val σ)| ≤ |c * slitL (slitBoundaryMap σ) - 1 / 2 * Real.log (c * slitL (slitBoundaryMap σ))| + 4 :=
        by linarith [abs_sub_abs_le_abs_sub (Real.log (K_val σ)) (c * slitL (slitBoundaryMap σ) - 1 / 2 * Real.log (c * slitL (slitBoundaryMap σ)))]
      have h2 : |c * slitL (slitBoundaryMap σ) - 1 / 2 * Real.log (c * slitL (slitBoundaryMap σ))| ≤
          c * slitL (slitBoundaryMap σ) + 1 / 2 * |Real.log (c * slitL (slitBoundaryMap σ))| := by
        calc _ ≤ |c * slitL (slitBoundaryMap σ)| + |1 / 2 * Real.log (c * slitL (slitBoundaryMap σ))| := abs_sub _ _
          _ = c * slitL (slitBoundaryMap σ) + 1 / 2 * |Real.log (c * slitL (slitBoundaryMap σ))| := by
              rw [abs_of_pos (mul_pos hc0 hL_pos), abs_mul, abs_of_pos (by norm_num)]
      linarith
    have hP0 := poissonKernel_nonneg (x := x₀) hz₀_im.le σ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
    exact (mul_le_mul_of_nonneg_right hlogK_bd hP0).trans_eq (by simp only [Pi.add_apply]; ring)
  have hlogω_int : IntegrableOn (fun σ => Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ) slitPreimage :=
    (integrableOn_poisson_mul_log_slitDensity x₀ hz₀_im).congr_fun
      (fun _ _ => by dsimp only; ring) (measurableSet_Ioo.union measurableSet_Ioi)
  have hlogf_eq_ae : ∀ᵐ σ ∂(volume.restrict slitPreimage),
      Real.log (f σ) * poissonKernel x₀ y₀ σ = Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ -
        Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ +
        Real.log (K_val σ) * poissonKernel x₀ y₀ σ := by
    filter_upwards [hG_ne_ae, slitDensity_pos_ae (x := x₀) hz₀_im,
      ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioi)] with σ hG hω hσ
    rw [hf_eq_Fbdy σ hσ]
    have hF_pos : 0 < ‖F_bdy σ‖ := by
      dsimp [F_bdy]; rw [hslit_confB σ hσ]
      exact norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne')) hG)
    rw [Real.log_div (mul_pos hF_pos (hK_pos σ)).ne' hω.ne', Real.log_mul hF_pos.ne' (hK_pos σ).ne']; ring
  have hlogf_int : IntegrableOn (fun σ => Real.log (f σ) * poissonKernel x₀ y₀ σ) slitPreimage :=
    ((hPJ_int.integrableOn.sub hlogω_int).add hlogK_int).congr (by filter_upwards [hlogf_eq_ae] with σ h; exact h.symm)
  have hjensen := log_integral_jensen_slit_local hz₀_im (by positivity)
    hf_pos_ae hf_pull_int hlogf_int (hf_pull_eq.le.trans hIφ_le)
  have hB_eq : Real.log (2 * C_slit * c⁻¹) = Real.log (2 * C_slit) - Real.log c := by
    rw [Real.log_mul (by positivity) (inv_ne_zero hc0.ne'), Real.log_inv]; ring
  have hm_cs : m * Real.log (2 * C_slit) ≤ max 0 (Real.log (2 * C_slit)) := by
    calc m * Real.log (2 * C_slit) ≤ m * max 0 (Real.log (2 * C_slit)) :=
          mul_le_mul_of_nonneg_left (le_max_right 0 _) hm_pos.le
      _ ≤ 1 * max 0 (Real.log (2 * C_slit)) := mul_le_mul_of_nonneg_right hm_le (le_max_left _ _)
      _ = max 0 (Real.log (2 * C_slit)) := one_mul _
  rw [hB_eq, mul_sub] at hjensen
  have hjensen2 : ∫ σ in slitPreimage, Real.log (f σ) * poissonKernel x₀ y₀ σ ≤
      max 0 (Real.log (2 * C_slit)) - m * Real.log c + (1 - m) := by linarith only [hjensen, hm_cs]
  have hdecomp : ∫ σ in slitPreimage, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ =
      (∫ σ in slitPreimage, Real.log (f σ) * poissonKernel x₀ y₀ σ) +
        (∫ σ in slitPreimage, Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ) -
        (∫ σ in slitPreimage, Real.log (K_val σ) * poissonKernel x₀ y₀ σ) := by
    have hadd := integral_add (hlogf_int.add hlogω_int) hlogK_int.neg
    have hadd2 := integral_add hlogf_int hlogω_int
    have heq_f : ∀ᵐ σ ∂(volume.restrict slitPreimage),
        Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ =
          Real.log (f σ) * poissonKernel x₀ y₀ σ +
            Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ -
            Real.log (K_val σ) * poissonKernel x₀ y₀ σ := by
      filter_upwards [hlogf_eq_ae] with σ h; linarith
    calc ∫ σ in slitPreimage, Real.log ‖F_bdy σ‖ * poissonKernel x₀ y₀ σ
        = ∫ σ in slitPreimage,
            (Real.log (f σ) * poissonKernel x₀ y₀ σ +
              Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ) +
              -(Real.log (K_val σ) * poissonKernel x₀ y₀ σ) :=
            integral_congr_ae (by filter_upwards [heq_f] with σ h; linarith)
      _ = (∫ σ in slitPreimage, Real.log (f σ) * poissonKernel x₀ y₀ σ +
              Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ) +
            ∫ σ in slitPreimage, -(Real.log (K_val σ) * poissonKernel x₀ y₀ σ) := hadd
      _ = _ := by rw [hadd2, integral_neg, sub_eq_add_neg]
  have hentropy : ∫ σ in slitPreimage, Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ ≤
      slitEntropy x₀ y₀ := by
    calc ∫ σ in slitPreimage, Real.log (slitDensity x₀ y₀ σ) * poissonKernel x₀ y₀ σ
        = ∫ σ in slitPreimage, poissonKernel x₀ y₀ σ * Real.log (slitDensity x₀ y₀ σ) :=
          integral_congr_ae (Eventually.of_forall fun σ => by ring)
      _ ≤ slitEntropy x₀ y₀ := setIntegral_poisson_mul_log_slitDensity_le_entropy x₀ hz₀_im
  have hlogK_lb : -(∫ σ in slitPreimage, Real.log (K_val σ) * poissonKernel x₀ y₀ σ) ≤
      c * majorant2D b + ((1 / 2 : ℝ) * Real.log c + 4 + (1 / 2 : ℝ) * Real.log (2 * π / 3)) * m +
        (1 / 2 : ℝ) * (Real.log (|b.re| + 3 / 2) + Real.log 2) := by
    let rhs1 : ℝ → ℝ := fun σ => c * (slitL (slitBoundaryMap σ) * poissonKernel x₀ y₀ σ)
    let rhs2 : ℝ → ℝ := fun σ =>
      (1 / 2 * Real.log c + 4 + 1 / 2 * Real.log (2 * π / 3)) * poissonKernel x₀ y₀ σ
    let rhs3 : ℝ → ℝ := fun σ => (1 / 2 : ℝ) * (Real.log |slitBoundaryMap σ| * poissonKernel x₀ y₀ σ)
    let rhs : ℝ → ℝ := fun σ => rhs1 σ - rhs2 σ - rhs3 σ
    have hr12 : IntegrableOn (fun σ => rhs1 σ - rhs2 σ) slitPreimage :=
      (hident.const_mul c).sub (hpk_int.integrableOn.const_mul _)
    have hrhs_int : IntegrableOn rhs slitPreimage := hr12.sub (hlogB_int.const_mul _)
    have hpt : ∀ σ ∈ slitPreimage, rhs σ ≤ Real.log (K_val σ) * poissonKernel x₀ y₀ σ := by
      intro σ hσ
      have hge : xiStar ≤ |slitBoundaryMap σ| := by
        rcases hσ with hIoo | hIoi
        · exact (xiStar_le_slitBoundaryMap hIoo).trans (le_abs_self _)
        · linarith [slitBoundaryMap_le_neg_xiStar hIoi, neg_abs_le (slitBoundaryMap σ)]
      have hasy := (abs_le.mp (Bessel.log_besselK_asymptotic hc8 hge)).1
      rw [show Bessel.besselK (c / 12) (c * |slitBoundaryMap σ| ^ 2 / 3) = K_val σ by
        simpa [K_val] using Bessel.besselK_shift (c' := c) (x := |slitBoundaryMap σ|) (j := 0) hc0
          (xiStar_pos.trans_le hge).le] at hasy
      have hL_eq : Bessel.besselL |slitBoundaryMap σ| = (2 * π / 3) * |slitBoundaryMap σ| := by
        unfold Bessel.besselL; ring
      have hL_slit : slitL (slitBoundaryMap σ) = (2 * π / 3) * |slitBoundaryMap σ| := by
        unfold slitL; ring
      have hlogcL : Real.log (c * Bessel.besselL |slitBoundaryMap σ|) =
          Real.log c + Real.log (2 * π / 3) + Real.log |slitBoundaryMap σ| := by
        have habs_pos : 0 < |slitBoundaryMap σ| := xiStar_pos.trans_le hge
        rw [hL_eq, Real.log_mul hc0.ne' (by positivity), Real.log_mul (by positivity) habs_pos.ne']; ring
      rw [hlogcL, hL_eq, ← hL_slit] at hasy
      have hP0 := poissonKernel_nonneg (x := x₀) hz₀_im.le σ
      have hK_low : c * slitL (slitBoundaryMap σ) -
          (1 / 2 * Real.log c + 4 + 1 / 2 * Real.log (2 * π / 3)) -
          (1 / 2) * Real.log |slitBoundaryMap σ| ≤ Real.log (K_val σ) := by linarith only [hasy]
      calc rhs σ
          = (c * slitL (slitBoundaryMap σ) -
              (1 / 2 * Real.log c + 4 + 1 / 2 * Real.log (2 * π / 3)) -
              (1 / 2) * Real.log |slitBoundaryMap σ|) * poissonKernel x₀ y₀ σ := by
            dsimp [rhs, rhs1, rhs2, rhs3]; ring
        _ ≤ Real.log (K_val σ) * poissonKernel x₀ y₀ σ := mul_le_mul_of_nonneg_right hK_low hP0
    have hmono := setIntegral_mono_on hrhs_int hlogK_int (measurableSet_Ioo.union measurableSet_Ioi) hpt
    have hrhs_eval : ∫ σ in slitPreimage, rhs σ =
        c * (∫ σ in slitPreimage, slitL (slitBoundaryMap σ) * poissonKernel x₀ y₀ σ) -
          (1 / 2 * Real.log c + 4 + 1 / 2 * Real.log (2 * π / 3)) * m -
          (1 / 2 : ℝ) * (∫ σ in slitPreimage, Real.log |slitBoundaryMap σ| * poissonKernel x₀ y₀ σ) := by
      change ∫ σ in slitPreimage, (rhs1 σ - rhs2 σ) - rhs3 σ = _
      rw [integral_sub hr12 (hlogB_int.const_mul _),
        integral_sub (hident.const_mul c) (hpk_int.integrableOn.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    rw [hrhs_eval] at hmono
    have hharm : -∫ σ in slitPreimage, slitL (slitBoundaryMap σ) * poissonKernel x₀ y₀ σ = majorant2D b := by
      rw [← hz₀_eq]; exact (harmonicMajorantIdentification_complex hz₀_im).symm
    have hharm_eq : ∫ σ in slitPreimage, slitL (slitBoundaryMap σ) * poissonKernel x₀ y₀ σ = -majorant2D b := by
      linarith only [hharm]
    rw [hharm_eq] at hmono
    rw [hz₀_eq] at hlogB_le
    linarith only [hmono, hlogB_le]
  have hslit_ent : slitEntropy x₀ y₀ ≤ 35 + 2 * Real.log (1 / |b.im|) :=
    slitEntropy_le_of_confB hz₀_im hz₀_eq hb_mem.1 hbim_le hbw_im_pos.ne'
  have hF_log : Real.log ‖F z₀‖ = Real.log ‖hankelContinuationW prob.w c g b‖ - Real.log M := by
    dsimp [F]; rw [hz₀_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
      Real.log_mul (inv_ne_zero hM_pos.ne') (norm_ne_zero_iff.mpr hwG), Real.log_inv]; ring
  rw [hF_log, hsplit_eq] at hPJ_le
  have hlogG_le : Real.log (M⁻¹ * ‖hankelContinuationW prob.w c g b‖) ≤
      c * majorant2D b + (1 / 2 * Real.log c * m - m * Real.log c) +
        (1 / 2 : ℝ) * Real.log (|b.re| + 3 / 2) + 2 * Real.log (1 / |b.im|) + C_log := by
    rw [Real.log_mul (inv_ne_zero hM_pos.ne') (norm_ne_zero_iff.mpr hwG), Real.log_inv]
    have h1_m : (1 - m) * max 0 (Real.log C_e) ≤ max 0 (Real.log C_e) := by
      have hce0 : 0 ≤ max 0 (Real.log C_e) := le_max_left _ _
      nlinarith only [hm_pos, hm_le, hce0]
    have h4m : (4 + 1 / 2 * Real.log (2 * π / 3)) * m ≤ 4 + 1 / 2 * Real.log (2 * π / 3) := by
      have hpi3 : 1 ≤ 2 * π / 3 := by linarith only [Real.pi_gt_three]
      have hnn : 0 ≤ 4 + 1 / 2 * Real.log (2 * π / 3) := by
        have := Real.log_nonneg hpi3; positivity
      nlinarith only [hm_pos, hm_le, hnn]
    have hdistrib : (1 / 2 * Real.log c + 4 + 1 / 2 * Real.log (2 * π / 3)) * m =
        1 / 2 * Real.log c * m + (4 + 1 / 2 * Real.log (2 * π / 3)) * m := by ring
    dsimp [C_log]
    linarith only [hPJ_le, hedge_le, hdecomp, hjensen2, hentropy, hlogK_lb, hslit_ent, h1_m, h4m, hdistrib, hm_pos]
  have hmaj_eq : c * majorant2D b + (2 * π / 3) * c * b.re = 2 * π * w.im := by
    have hm_eq := majorantUExt_bOfZeta hc0 hw
    have huext : majorantUExt b = majorant2D b := by
      unfold majorantUExt
      rw [ite_eq_right hb_mem.2.ne, ite_eq_right (fun h => hbw_im_pos.ne' h.1)]
    rw [huext] at hm_eq
    rw [abs_of_pos (by linarith : 0 < w.im)] at hm_eq
    linarith only [hm_eq]
  obtain ⟨_, habs_b, hb1_le, _⟩ := bOfZeta_re_bounds hc0 hw hre_w.le
  have hbim_inv : 1 / |b.im| ≤ (8 / 3 : ℝ) * c * ‖1 + w / (c : ℂ)‖ := by
    have hle_im := zetaRight_im_abs_le hc0 hb_mem
    rw [zetaRight_bOfZeta hc0 hw, abs_of_pos (by linarith : 0 < w.im)] at hle_im
    have h1 : 1 ≤ (2 * c / 3) * |b.im| * (b.re + 1) := him1_w.trans hle_im
    rw [div_le_iff₀ (abs_pos.mpr hbw_im_pos.ne')]
    calc 1 ≤ (2 * c / 3) * |b.im| * (b.re + 1) := h1
      _ ≤ (2 * c / 3) * |b.im| * (4 * ‖1 + w / (c : ℂ)‖) := by gcongr
      _ = (8 / 3 : ℝ) * c * ‖1 + w / (c : ℂ)‖ * |b.im| := by ring
  have hnorm1 : 1 ≤ ‖1 + w / (c : ℂ)‖ := by
    have h1 : (1 + w / (c : ℂ)).re = 1 + w.re / c := by simp [Complex.div_ofReal_re]
    linarith only [h1, Complex.re_le_norm (1 + w / (c : ℂ)), div_nonneg hre_w.le hc0.le]
  have hlog_bim : 2 * Real.log (1 / |b.im|) ≤
      2 * Real.log (8 / 3) + 2 * Real.log c + 2 * Real.log ‖1 + w / (c : ℂ)‖ := by
    have h1 : Real.log (1 / |b.im|) ≤ Real.log ((8 / 3 : ℝ) * c * ‖1 + w / (c : ℂ)‖) :=
      Real.log_le_log (one_div_pos.mpr (abs_pos.mpr hbw_im_pos.ne')) hbim_inv
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hc0.ne'] at h1
    linarith only [h1]
  have hlog_bre : (1 / 2 : ℝ) * Real.log (|b.re| + 3 / 2) ≤
      (1 / 2 : ℝ) * Real.log 4 + Real.log ‖1 + w / (c : ℂ)‖ := by
    have h1 : Real.log (|b.re| + 3 / 2) ≤ Real.log (4 * ‖1 + w / (c : ℂ)‖) :=
      Real.log_le_log (by linarith only [abs_nonneg b.re]) habs_b
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith only [h1, Real.log_nonneg hnorm1]
  have hm_c_nn : 1 / 2 * Real.log c * m - m * Real.log c ≤ 0 := by
    nlinarith only [hm_pos, Real.log_nonneg (by linarith : 1 ≤ c)]
  have hC1_eq : Real.exp (C_log + 2 * Real.log (8 / 3) + 1 / 2 * Real.log 4) ≤ C₁ := by
    have h1 : Real.exp (2 * Real.log (8 / 3)) = (8 / 3 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) * Real.log (8 / 3) = ((2 : ℕ) : ℝ) * Real.log (8 / 3) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : Real.exp (1 / 2 * Real.log 4) = 2 := by
      rw [show (1 / 2 : ℝ) * Real.log 4 = Real.log (2 : ℝ) by
        rw [show (4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) by norm_num, Real.log_pow]; norm_num; ring,
        Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h1, h2]
    dsimp [C₁]; nlinarith only [Real.exp_pos C_log]
  have hlog_H : Real.log ‖gwBoasH prob c g w‖ ≤
      Real.log C₁ + 2 * Real.log c + 3 * Real.log ‖1 + w / (c : ℂ)‖ + 2 * π * w.im := by
    have hH_norm : ‖gwBoasH prob c g w‖ =
        M⁻¹ * ‖hankelContinuationW prob.w c g b‖ * Real.exp ((2 * π / 3) * c * b.re) := by
      unfold gwBoasH
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
        Complex.norm_exp, show (((2 * π / 3 : ℝ) : ℂ) * (c : ℂ) * b).re = (2 * π / 3) * c * b.re by
          simp [Complex.mul_re]]
    have hH_log : Real.log ‖gwBoasH prob c g w‖ =
        Real.log (M⁻¹ * ‖hankelContinuationW prob.w c g b‖) + (2 * π / 3) * c * b.re := by
      rw [hH_norm, Real.log_mul (mul_pos (inv_pos.mpr hM_pos) (norm_pos_iff.mpr hwG)).ne'
        (Real.exp_pos _).ne', Real.log_exp]
    have hC_log : C_log + 2 * Real.log (8 / 3) + 1 / 2 * Real.log 4 ≤ Real.log C₁ := by
      calc C_log + 2 * Real.log (8 / 3) + 1 / 2 * Real.log 4
          = Real.log (Real.exp (C_log + 2 * Real.log (8 / 3) + 1 / 2 * Real.log 4)) := (Real.log_exp _).symm
        _ ≤ Real.log C₁ := Real.log_le_log (Real.exp_pos _) hC1_eq
    linarith only [hH_log, hlogG_le, hmaj_eq, hlog_bim, hlog_bre, hm_c_nn, hC_log]
  have hH_pos : 0 < ‖gwBoasH prob c g w‖ := by
    unfold gwBoasH
    exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne')) hwG)
      (Complex.exp_ne_zero _))
  rw [← Real.exp_log hH_pos]
  calc Real.exp (Real.log ‖gwBoasH prob c g w‖)
      ≤ Real.exp (Real.log C₁ + 2 * Real.log c + 3 * Real.log ‖1 + w / (c : ℂ)‖ + 2 * π * w.im) :=
        Real.exp_le_exp.mpr hlog_H
    _ = C₁ * c ^ 2 * ‖1 + w / (c : ℂ)‖ ^ 3 * Real.exp (2 * π * w.im) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by dsimp [C₁]; positivity),
          show (2 : ℝ) * Real.log c = ((2 : ℕ) : ℝ) * Real.log c by norm_num,
          show (3 : ℝ) * Real.log ‖1 + w / (c : ℂ)‖ = ((3 : ℕ) : ℝ) * Real.log ‖1 + w / (c : ℂ)‖ by norm_num,
          ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity)]

theorem gwBoasH_strip_pj (prob : FixedWeightProblem) :
    ∃ c₀ C₁ : ℝ, max 10000 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C₁ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        0 < prob.cardyNorm (c / 12) g →
        ∀ {ζ : ℂ}, 0 < ζ.re → 1 ≤ |ζ.im| → |ζ.im| ≤ 2 * Real.log c →
          ζ ∈ zetaStrip c ∧
            ‖gwBoasH prob c g ζ‖ ≤ C₁ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 * Real.exp (2 * π * |ζ.im|) := by
  obtain ⟨c_e, C_e, _, _, hC_e, _, h_edge⟩ := generalWeight_strip_bounds prob
  obtain ⟨c_sl, C_slit, _, hCslit, h_slit⟩ := gw_eSlitMass prob
  obtain ⟨c_d, _, hdiff_W⟩ := differentiableOn_hankelContinuationW prob
  obtain ⟨c_ct, _, hcont_W⟩ := continuousOn_hankelContinuationW prob
  obtain ⟨c_cj, _, hconj_W⟩ := hankelContinuationW_conj prob
  obtain ⟨c_ch, _, hconj_H⟩ := gwBoasH_conj prob
  have hev_bim : ∀ᶠ c : ℝ in atTop, 2 * Real.log c < c / 48000 := by
    have ht := (Real.isLittleO_log_id_atTop).bound (c := 1 / 96001) (by positivity)
    filter_upwards [eventually_gt_atTop (1 : ℝ), ht] with c hc1 hlog
    dsimp at hlog
    rw [abs_of_nonneg (Real.log_pos hc1).le, abs_of_nonneg (by linarith)] at hlog
    linarith
  obtain ⟨c_lim, hc_lim⟩ := eventually_atTop.mp hev_bim
  let C_log : ℝ := max 0 (Real.log (2 * C_slit)) + 1 + max 0 (Real.log C_e) + 4 +
    (1 / 2 : ℝ) * Real.log (2 * π / 3) + (1 / 2 : ℝ) * Real.log 2 + 35
  let C₁ : ℝ := Real.exp C_log * (16 * 16)
  let c₀ : ℝ := max (max 10000 (24 * prob.totalShift))
    (max (max c_e c_sl) (max (max c_d c_ct) (max (max c_cj c_ch) c_lim)))
  refine ⟨c₀, C₁, le_max_left _ _, by positivity, fun {c} hc {g} hg hM_pos {ζ} hre him1 him2 => ?_⟩
  have hc10000 : 10000 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc_r : max (max c_e c_sl) (max (max c_d c_ct) (max (max c_cj c_ch) c_lim)) ≤ c :=
    (le_max_right _ _).trans hc
  have hc_e' : c_e ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc_r)
  have hc_sl' : c_sl ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc_r)
  have hc_d' : c_d ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc_r))
  have hc_ct' : c_ct ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc_r))
  have hc_cj' : c_cj ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc_r)))
  have hc_ch' : c_ch ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc_r)))
  have hc_lim' : c_lim ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc_r))
  have hc0 : 0 < c := by linarith
  have hζ_mem : ζ ∈ zetaStrip c := mem_zetaStrip_of_log_im hc10000 hre him2
  refine ⟨hζ_mem, ?_⟩
  have hbim_of : ∀ {w : ℂ}, w ∈ zetaStrip c → |w.im| ≤ 2 * Real.log c → |(bOfZeta c w).im| ≤ 1 / 4 := by
    intro w hw him_w
    set b := bOfZeta c w
    have hb_mem := bOfZeta_mem hc0 hw
    by_contra hgt
    have h14 : 1 / 4 < |b.im| := not_le.mp hgt
    have hnorm_ge : 1 / 4 ≤ ‖b - (xiStar : ℂ)‖ := by
      have him_abs := Complex.abs_im_le_norm (b - (xiStar : ℂ))
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him_abs
      exact h14.le.trans him_abs
    have hsq_ge : 1 / 2 ≤ Real.sqrt (‖b - (xiStar : ℂ)‖ * (1 + b.re)) := by
      have hre1 : 1 ≤ 1 + b.re := by linarith [hb_mem.1, xiStar_pos]
      have : 1 / 4 ≤ ‖b - (xiStar : ℂ)‖ * (1 + b.re) := by nlinarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      exact Real.sqrt_le_sqrt this
    have hge_im := zetaRight_im_abs_ge hc0 hb_mem
    rw [zetaRight_bOfZeta hc0 hw] at hge_im
    have hbad : c / 48000 ≤ |w.im| := by
      have : (c / 6000) * (1 / 4) * (1 / 2) ≤ (c / 6000) * |b.im| *
          Real.sqrt (‖b - (xiStar : ℂ)‖ * (1 + b.re)) := by gcongr
      linarith
    linarith [hc_lim c hc_lim']
  by_cases hG0 : hankelContinuationW prob.w c g (bOfZeta c ζ) = 0
  · have hb0 : gwBoasH prob c g ζ = 0 := by unfold gwBoasH; rw [hG0, mul_zero, zero_mul]
    rw [hb0, norm_zero]; positivity
  · obtain ⟨heS_int, heS_le⟩ := h_slit hc_sl' hg
    rcases le_or_gt 0 ζ.im with him_nn | him_neg
    · have him1_pos : 1 ≤ ζ.im := by rwa [abs_of_nonneg him_nn] at him1
      rw [abs_of_nonneg him_nn]
      exact gwBoasH_strip_pj_pos prob hc10000 hC_e hCslit hg hM_pos (hdiff_W hc_d' hg) (hcont_W hc_ct' hg)
        (fun hb => (h_edge hc_e' hg).2.2 _ hb) heS_int heS_le hζ_mem hre him1_pos (hbim_of hζ_mem him2) hG0
    · set ζ' := starRingEnd ℂ ζ
      have hζ'_mem : ζ' ∈ zetaStrip c := conj_mem_zetaStrip hζ_mem
      have hre' : 0 < ζ'.re := by simpa [ζ'] using hre
      have him1' : 1 ≤ ζ'.im := by
        have : ζ'.im = -ζ.im := by simp [ζ']
        rw [this]; rw [abs_of_neg him_neg] at him1; exact him1
      have him2' : |ζ'.im| ≤ 2 * Real.log c := by simpa [ζ', abs_neg] using him2
      have hG0' : hankelContinuationW prob.w c g (bOfZeta c ζ') ≠ 0 := by
        intro h0
        have hconj := hconj_W hc_cj' hg (bOfZeta_mem hc0 hζ_mem).2.le
        rw [← bOfZeta_conj hc0 hζ_mem, h0] at hconj
        exact hG0 (by simpa using congrArg (starRingEnd ℂ) hconj.symm)
      have hbd' := gwBoasH_strip_pj_pos prob hc10000 hC_e hCslit hg hM_pos (hdiff_W hc_d' hg) (hcont_W hc_ct' hg)
        (fun hb => (h_edge hc_e' hg).2.2 _ hb) heS_int heS_le hζ'_mem hre' him1' (hbim_of hζ'_mem him2') hG0'
      have hconj_n : ‖gwBoasH prob c g ζ‖ = ‖gwBoasH prob c g ζ'‖ := by
        dsimp [ζ']; rw [hconj_H hc_ch' hg hζ_mem, Complex.norm_conj]
      have hconj_fac : ‖1 + ζ' / (c : ℂ)‖ = ‖1 + ζ / (c : ℂ)‖ := by
        have : 1 + ζ' / (c : ℂ) = starRingEnd ℂ (1 + ζ / (c : ℂ)) := by
          simp [ζ', map_add, map_div₀, Complex.conj_ofReal]
        rw [this, Complex.norm_conj]
      have him_eq : ζ'.im = |ζ.im| := by simp [ζ', abs_of_neg him_neg]
      rw [hconj_n, ← him_eq, ← hconj_fac]
      exact hbd'

/-! ### 5. Uniform strip growth bound across `|Im ζ| ≤ 2 log c` (`cts:h-growth`) -/

/-- **General-weight uniform Boas strip growth bound (`cts:h-growth`, `ctu:s4`)**:
`‖gwBoasH prob c g ζ‖ ≤ C c² ‖1 + ζ / c‖³ exp(2π |Im ζ|)` across
`{ζ | (3/8) gwZetaMin c ≤ Re ζ ∧ |Im ζ| ≤ 2 log c}`. -/
theorem gwBoasH_growth (prob : FixedWeightProblem) :
    ∃ cc₀ C : ℝ, max 10000 (24 * prob.totalShift) ≤ cc₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, cc₀ ≤ c → ∀ {g : ℝ → ℝ},
        TestClass prob (c / 12) g → 0 < prob.cardyNorm (c / 12) g →
        ∀ {ζ : ℂ}, (3 / 8 : ℝ) * gwZetaMin c ≤ ζ.re → |ζ.im| ≤ 2 * Real.log c →
          ζ ∈ zetaStrip c ∧
            ‖gwBoasH prob c g ζ‖ ≤ C * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 * Real.exp (2 * π * |ζ.im|) := by
  obtain ⟨c_pj, C₁, _, hC₁, h_pj⟩ := gwBoasH_strip_pj prob
  obtain ⟨c_sup, C_e, _, hC_e, h_sup⟩ := gwBoasH_strip_sup prob
  obtain ⟨c_dh, _, hdiff_H⟩ := differentiableOn_gwBoasH prob
  have hev_damp : ∀ᶠ c : ℝ in atTop,
      20 * c * Real.exp (-((π / 4 : ℝ) * ((1 / 8 : ℝ) * gwZetaMin c))) ≤ 1 := by
    have hpow : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hpow.eventually_ge_atTop (20 * 6 * 48 ^ 3 : ℝ)] with c hc1 hc12
    have hc0 : 0 < c := by linarith
    have hu_eq : (π / 4 : ℝ) * ((1 / 8 : ℝ) * gwZetaMin c) = c ^ (1 / 2 : ℝ) / 48 := by
      unfold gwZetaMin; field_simp [Real.pi_pos.ne']; ring
    have hu_nn : 0 ≤ c ^ (1 / 2 : ℝ) / 48 := by positivity
    have hexp_cube : (c ^ (1 / 2 : ℝ) / 48) ^ 3 / 6 ≤ Real.exp (c ^ (1 / 2 : ℝ) / 48) := by
      have hsum := Real.sum_le_exp_of_nonneg hu_nn 4
      have hterm := Finset.single_le_sum (f := fun i => (c ^ (1 / 2 : ℝ) / 48) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num : 3 < 4))
      simpa [Nat.factorial] using hterm.trans hsum
    have hcube_eq : (c ^ (1 / 2 : ℝ)) ^ 3 = c * c ^ (1 / 2 : ℝ) := by
      rw [pow_succ, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hc0.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have h20 : 20 * c ≤ Real.exp (c ^ (1 / 2 : ℝ) / 48) := by
      have h1 : 20 * c ≤ (c ^ (1 / 2 : ℝ) / 48) ^ 3 / 6 := by
        rw [div_pow, hcube_eq]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6), le_div_iff₀ (by positivity : (0 : ℝ) < 48 ^ 3)]
        nlinarith only [hc12, hc0]
      exact h1.trans hexp_cube
    rw [hu_eq, Real.exp_neg]
    exact mul_inv_le_one_of_le₀ h20 (Real.exp_pos _).le
  obtain ⟨c_damp, hc_damp⟩ := eventually_atTop.mp hev_damp
  let M₀ : ℝ := max (C₁ * Real.exp (2 * π)) (max C_e 1)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  let cc₀ : ℝ := max (max 10000 (24 * prob.totalShift)) (max (max c_pj c_sup) (max c_dh c_damp))
  refine ⟨cc₀, M₀ * Real.exp 1, le_max_left _ _, by positivity,
    fun {c} hc {g} hg hM_pos {ζ} hζ_re hζ_im => ?_⟩
  have hc10000 : 10000 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc_r : max (max c_pj c_sup) (max c_dh c_damp) ≤ c := (le_max_right _ _).trans hc
  have hcpj_le : c_pj ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc_r)
  have hcsup_le : c_sup ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc_r)
  have hcdh_le : c_dh ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc_r)
  have hcdamp_le : c_damp ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc_r)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hζ_pos : 0 < ζ.re := lt_of_lt_of_le (mul_pos (by norm_num) (gwZetaMin_pos hc0)) hζ_re
  have hζ_mem : ζ ∈ zetaStrip c := mem_zetaStrip_of_log_im hc10000 hζ_pos hζ_im
  refine ⟨hζ_mem, ?_⟩
  by_cases him1 : 1 ≤ |ζ.im|
  · have hbd := (h_pj hcpj_le hg hM_pos hζ_pos him1 hζ_im).2
    have hC₁_le : C₁ ≤ M₀ * Real.exp 1 := by
      have h1 : C₁ ≤ C₁ * Real.exp (2 * π) :=
        le_mul_of_one_le_right hC₁.le (Real.one_le_exp (by positivity))
      exact h1.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hM₀_pos.le (Real.one_le_exp zero_le_one)))
    exact hbd.trans (by gcongr)
  · have him_lt1 : |ζ.im| < 1 := not_le.mp him1
    set ζ₁ : ℝ := (1 / 4 : ℝ) * gwZetaMin c
    have hζ₁_pos : 0 < ζ₁ := mul_pos (by norm_num) (gwZetaMin_pos hc0)
    have hζ₁_le_c : ζ₁ ≤ c := by
      have h12 : c ^ (1 / 2 : ℝ) ≤ c := by
        calc c ^ (1 / 2 : ℝ) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
          _ = c := Real.rpow_one c
      have hpi : 2 / (3 * π) ≤ 1 :=
        (div_le_one (by positivity [Real.pi_pos])).mpr (by linarith only [Real.pi_gt_three])
      have h12_pos : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc0 (1 / 2)
      dsimp [ζ₁, gwZetaMin]; nlinarith only [h12, hpi, h12_pos]
    have hdiff_ζ : (1 / 8 : ℝ) * gwZetaMin c ≤ ζ.re - ζ₁ := by dsimp [ζ₁]; linarith only [hζ_re]
    have hstep_η : ∀ η : ℝ, 0 < η → η ≤ 1 →
        ‖gwBoasH prob c g ζ‖ ≤ M₀ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 *
          Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁))) +
            η * Real.exp ((π / 4 : ℝ) * ζ.re)) := by
      intro η hη_pos _
      let B_T : ℝ := 2 * π + (7 * π / 3 : ℝ) * c + max 0 (Real.log C_e)
      have hBT_pos : 0 < B_T := by have := Real.pi_pos; dsimp [B_T]; positivity
      let T : ℝ := max (max (ζ.re + 1) (2 * ζ₁ + 1)) ((128 / (η * π ^ 2)) * B_T + 1)
      have hT_ge1 : 1 ≤ T := le_trans (by linarith [hζ₁_pos]) ((le_max_right _ _).trans (le_max_left _ _))
      have hT_gt_ζ : ζ.re < T := by linarith [(le_max_left _ _).trans (le_max_left _ _ : max (ζ.re + 1) (2 * ζ₁ + 1) ≤ T)]
      let E : ℂ → ℂ := fun w =>
        (20 * c : ℂ) * Complex.exp (-((π / 4 : ℝ) : ℂ) * (w - (ζ₁ : ℂ))) +
          (η : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * w)
      let D : ℂ → ℂ := fun w => (c : ℂ) ^ 2 * (1 + w / (c : ℂ)) ^ 3 * Complex.exp (E w)
      let Φ : ℂ → ℂ := fun w => gwBoasH prob c g w / D w
      have hE_re : ∀ w : ℂ,
          (E w).re = 20 * c * Real.exp (-(π / 4) * (w.re - ζ₁)) * Real.cos ((π / 4) * w.im) +
            η * Real.exp ((π / 4) * w.re) * Real.cos ((π / 4) * w.im) := fun w => by
        have h1 : (-((π / 4 : ℝ) : ℂ) * (w - (ζ₁ : ℂ))).re = -(π / 4) * (w.re - ζ₁) := by simp [Complex.sub_re]
        have h2 : (-((π / 4 : ℝ) : ℂ) * (w - (ζ₁ : ℂ))).im = -((π / 4) * w.im) := by simp [Complex.sub_im]
        have h3 : (((π / 4 : ℝ) : ℂ) * w).re = (π / 4) * w.re := by simp
        have h4 : (((π / 4 : ℝ) : ℂ) * w).im = (π / 4) * w.im := by simp
        dsimp [E]
        rw [show (20 : ℂ) * (c : ℂ) = ((20 * c : ℝ) : ℂ) by push_cast; ring,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_re, Complex.exp_re,
          h1, h2, h3, h4, Real.cos_neg]; ring
      have hE_re_lb : ∀ w : ℂ, |w.im| ≤ 1 →
          10 * c * Real.exp (-(π / 4) * (w.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * w.re) ≤ (E w).re := fun w hw => by
        rw [hE_re]; nlinarith only [cos_pi_quarter_ge_half hw,
          show 0 ≤ 20 * c * Real.exp (-(π / 4) * (w.re - ζ₁)) by positivity,
          show 0 ≤ η * Real.exp ((π / 4) * w.re) by positivity]
      have hE_re_ub : ∀ w : ℂ,
          (E w).re ≤ 20 * c * Real.exp (-(π / 4) * (w.re - ζ₁)) + η * Real.exp ((π / 4) * w.re) := fun w => by
        rw [hE_re]; nlinarith only [Real.cos_le_one ((π / 4 : ℝ) * w.im),
          show 0 ≤ 20 * c * Real.exp (-(π / 4) * (w.re - ζ₁)) by positivity,
          show 0 ≤ η * Real.exp ((π / 4) * w.re) by positivity]
      let U : Set ℂ := {w : ℂ | ζ₁ < w.re ∧ w.re < T ∧ -1 < w.im ∧ w.im < 1}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)))
      have hU_bdd : Bornology.IsBounded U :=
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := T + 1)).subset fun w hw => by
          rw [Metric.mem_ball, dist_zero_right]
          have hre_abs : |w.re| ≤ T := by rw [abs_of_pos (hζ₁_pos.trans hw.1)]; exact hw.2.1.le
          linarith only [Complex.norm_le_abs_re_add_abs_im w, hre_abs, abs_lt.mpr hw.2.2]
      have hcl_sub : closure U ⊆ {w : ℂ | ζ₁ ≤ w.re ∧ w.re ≤ T ∧ -1 ≤ w.im ∧ w.im ≤ 1} :=
        closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)
          ((isClosed_le continuous_const Complex.continuous_re).inter
            ((isClosed_le Complex.continuous_re continuous_const).inter
              ((isClosed_le continuous_const Complex.continuous_im).inter
                (isClosed_le Complex.continuous_im continuous_const))))
      have hcl_strip : closure U ⊆ zetaStrip c := fun w hw => by
        have hm := hcl_sub hw
        refine mem_zetaStrip_of_log_im hc10000 (lt_of_lt_of_le hζ₁_pos hm.1) ?_
        have h1log : (1 : ℝ) ≤ 2 * Real.log c := by
          have : 1 ≤ Real.log c := by rw [Real.le_log_iff_exp_le hc0]; linarith only [Real.exp_one_lt_d9, hc10000]
          linarith only [this]
        exact (abs_le.mpr ⟨hm.2.2.1, hm.2.2.2⟩).trans h1log
      have hD_diff : DifferentiableOn ℂ D (zetaStrip c) := by
        have hlin : DifferentiableOn ℂ (fun w => 1 + w / (c : ℂ)) (zetaStrip c) :=
          (differentiable_const 1 |>.add (differentiable_id.div_const _)).differentiableOn
        have hE_diff : DifferentiableOn ℂ E (zetaStrip c) := by
          have h1 : Differentiable ℂ (fun w : ℂ =>
              (20 * c : ℂ) * Complex.exp (-((π / 4 : ℝ) : ℂ) * (w - (ζ₁ : ℂ)))) :=
            ((differentiable_id.sub_const _).const_mul _).cexp.const_mul _
          have h2 : Differentiable ℂ (fun w : ℂ => (η : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * w)) :=
            (differentiable_id.const_mul _).cexp.const_mul _
          exact (h1.add h2).differentiableOn
        exact ((hlin.pow 3).const_mul _).mul hE_diff.cexp
      have hD_ne : ∀ w ∈ zetaStrip c, D w ≠ 0 := fun w hw => by
        have h1_pos : (1 : ℝ) ≤ ‖1 + w / (c : ℂ)‖ := by
          have hre_1 : (1 + w / (c : ℂ)).re = 1 + w.re / c := by simp [Complex.div_ofReal_re]
          exact (by linarith only [hre_1, div_nonneg hw.1.le hc0.le] : 1 ≤ (1 + w / (c : ℂ)).re).trans
            (Complex.re_le_norm _)
        have h1_ne : (1 + w / (c : ℂ)) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1_pos; linarith
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc0.ne'))
          (pow_ne_zero 3 h1_ne)) (Complex.exp_ne_zero _)
      have hΦ_diff : DifferentiableOn ℂ Φ (zetaStrip c) := (hdiff_H hcdh_le hg).div hD_diff hD_ne
      have hdiffU : DiffContOnCl ℂ Φ U :=
        ⟨hΦ_diff.mono (subset_trans subset_closure hcl_strip), hΦ_diff.continuousOn.mono hcl_strip⟩
      have hbd_fr : ∀ z ∈ frontier U, ‖Φ z‖ ≤ M₀ := by
        intro z hz
        have hzm := hcl_sub hz.1
        have hz_not : ¬ (ζ₁ < z.re ∧ z.re < T ∧ -1 < z.im ∧ z.im < 1) := fun h =>
          hz.2 (hU_open.interior_eq.symm ▸ h)
        have hD_lb : c ^ 2 * ‖1 + z / (c : ℂ)‖ ^ 3 *
              Real.exp (10 * c * Real.exp (-(π / 4) * (z.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * z.re)) ≤
            ‖D z‖ := by
          dsimp [D]
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hc0, Complex.norm_exp]
          gcongr; exact hE_re_lb z (abs_le.mpr ⟨hzm.2.2.1, hzm.2.2.2⟩)
        have hnorm_1 : 1 ≤ ‖1 + z / (c : ℂ)‖ := by
          have h1 : (1 + z / (c : ℂ)).re = 1 + z.re / c := by simp [Complex.div_ofReal_re]
          linarith only [h1, Complex.re_le_norm (1 + z / (c : ℂ)), div_nonneg (lt_of_lt_of_le hζ₁_pos hzm.1).le hc0.le]
        have hcase : z.re = ζ₁ ∨ z.re = T ∨ |z.im| = 1 := by
          by_contra h; push Not at h
          exact hz_not ⟨lt_of_le_of_ne hzm.1 (Ne.symm h.1), lt_of_le_of_ne hzm.2.1 h.2.1,
            lt_of_le_of_ne hzm.2.2.1 (fun he => h.2.2 (by rw [← he, abs_neg, abs_one])),
            lt_of_le_of_ne hzm.2.2.2 (fun he => h.2.2 (by rw [he, abs_one]))⟩
        rcases hcase with hleft | hright | hhoriz
        · have hz_mem := hcl_strip hz.1
          have hsup_z := h_sup hcsup_le hg hM_pos hz_mem
          obtain ⟨_, _, _, hbre_rt⟩ := bOfZeta_re_bounds hc0 hz_mem (lt_of_lt_of_le hζ₁_pos hzm.1).le
          have hbre_le4 : (bOfZeta c z).re ≤ 4 := by
            have h1 : 3 * (z.re / c) + 1 / 2 ≤ 4 := by
              rw [hleft]; have : ζ₁ / c ≤ 1 := (div_le_one hc0).mpr hζ₁_le_c; linarith only [this]
            have h2 : Real.sqrt (3 * (z.re / c) + 1 / 2) ≤ 2 := by
              calc Real.sqrt (3 * (z.re / c) + 1 / 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith only [h1])
                _ = 2 := Real.sqrt_sq (by norm_num)
            linarith only [hbre_rt, h2]
          have h2pi3_le10 : (2 * π / 3) * c * (bOfZeta c z).re ≤ 10 * c := by
            have hpi : 2 * π / 3 ≤ 2.1 := by linarith only [Real.pi_lt_d4]
            have hpos_b : 0 ≤ (bOfZeta c z).re := (xiStar_pos.trans (bOfZeta_mem hc0 hz_mem).1).le
            have h1 : (2 * π / 3) * (bOfZeta c z).re ≤ 10 := by nlinarith only [hpi, hbre_le4, hpos_b]
            nlinarith only [h1, hc0]
          have hexp_d_ge : Real.exp (10 * c) ≤
              Real.exp (10 * c * Real.exp (-(π / 4) * (z.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * z.re)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [hleft, sub_self, mul_zero, Real.exp_zero, mul_one]
            linarith only [show 0 ≤ (η / 2) * Real.exp ((π / 4) * ζ₁) by positivity]
          have hD_pos : 0 < ‖D z‖ := norm_pos_iff.mpr (hD_ne z hz_mem)
          dsimp [Φ]; rw [norm_div, div_le_iff₀ hD_pos]
          calc ‖gwBoasH prob c g z‖ ≤ C_e * Real.exp ((2 * π / 3) * c * (bOfZeta c z).re) := hsup_z
            _ ≤ C_e * Real.exp (10 * c) := by gcongr
            _ ≤ M₀ * (c ^ 2 * 1 ^ 3 * Real.exp (10 * c)) := by
                have hce_m : C_e ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
                have hc2_ge1 : 1 ≤ c ^ 2 := by nlinarith only [hc1]
                calc C_e * Real.exp (10 * c) ≤ M₀ * (1 * Real.exp (10 * c)) := by nlinarith only [hce_m, Real.exp_pos (10 * c)]
                  _ ≤ M₀ * (c ^ 2 * 1 ^ 3 * Real.exp (10 * c)) := by
                      have := mul_le_mul_of_nonneg_left hc2_ge1 (Real.exp_pos (10 * c)).le
                      nlinarith only [hM₀_pos, this]
            _ ≤ M₀ * (c ^ 2 * ‖1 + z / (c : ℂ)‖ ^ 3 *
                Real.exp (10 * c * Real.exp (-(π / 4) * (z.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * z.re))) := by gcongr
            _ ≤ M₀ * ‖D z‖ := by gcongr
        · have hz_mem := hcl_strip hz.1
          have hsup_z := h_sup hcsup_le hg hM_pos hz_mem
          obtain ⟨_, _, _, hbre_rt⟩ := bOfZeta_re_bounds hc0 hz_mem (lt_of_lt_of_le hζ₁_pos hzm.1).le
          have hrt_ub : Real.sqrt (3 * (T / c) + 1 / 2) ≤ 3 * (T / c) + 3 / 2 := by
            have h0 : 0 ≤ 3 * (T / c) + 1 / 2 := by positivity
            rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [h0]⟩
          have hl_ub : Real.log C_e + (2 * π / 3) * c * (bOfZeta c z).re ≤ (η / 2) * Real.exp ((π / 4) * T) := by
            have hb_sub : (bOfZeta c z).re ≤ 3 * (T / c) + 7 / 2 := by rw [hright] at hbre_rt; linarith only [hbre_rt, hrt_ub]
            have hlin_b : (2 * π / 3) * c * (bOfZeta c z).re ≤ 2 * π * T + (7 * π / 3) * c := by
              have h1 : (2 * π / 3) * c * (3 * (T / c) + 7 / 2) = 2 * π * T + (7 * π / 3) * c := by field_simp [hc0.ne']
              have h2 : (2 * π / 3) * c * (bOfZeta c z).re ≤ (2 * π / 3) * c * (3 * (T / c) + 7 / 2) := by gcongr
              linarith only [h1, h2]
            have hexp_T : (η * π ^ 2 / 128) * T ^ 2 ≤ (η / 2) * Real.exp ((π / 4) * T) := by
              have h1 : (π / 8) * T ≤ Real.exp ((π / 8) * T) := by linarith only [Real.add_one_le_exp ((π / 8) * T)]
              have h2 : ((π / 8) * T) ^ 2 ≤ Real.exp ((π / 8) * T) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
              have h3 : Real.exp ((π / 8) * T) ^ 2 = Real.exp ((π / 4) * T) := by rw [← Real.exp_nat_mul]; congr 1; ring
              have h4 : (η / 2) * ((π / 8) * T) ^ 2 = (η * π ^ 2 / 128) * T ^ 2 := by ring
              nlinarith only [h2, h3, h4, hη_pos]
            have hBT_le : B_T * T ≤ (η * π ^ 2 / 128) * T ^ 2 := by
              have hT_bd : (128 / (η * π ^ 2)) * B_T ≤ T := by
                linarith only [(le_max_right _ _ : (128 / (η * π ^ 2)) * B_T + 1 ≤ T)]
              have hpi_ne : η * π ^ 2 ≠ 0 := by positivity
              have h1 : B_T ≤ (η * π ^ 2 / 128) * T := by
                rw [← div_le_iff₀' (by positivity : (0 : ℝ) < η * π ^ 2 / 128)]
                calc B_T / (η * π ^ 2 / 128) = (128 / (η * π ^ 2)) * B_T := by field_simp [hpi_ne]
                  _ ≤ T := hT_bd
              nlinarith only [h1, hT_ge1]
            have hBT_ge : Real.log C_e + 2 * π * T + (7 * π / 3) * c ≤ B_T * T := by
              have hlog_le : Real.log C_e ≤ max 0 (Real.log C_e) := le_max_right _ _
              dsimp [B_T]
              have h1 : 1 * ((7 * π / 3) * c + max 0 (Real.log C_e)) ≤ T * ((7 * π / 3) * c + max 0 (Real.log C_e)) :=
                mul_le_mul_of_nonneg_right hT_ge1 (by have := Real.pi_pos; positivity)
              nlinarith only [hlog_le, h1]
            linarith only [hlin_b, hBT_ge, hBT_le, hexp_T]
          have hCe_eq : C_e * Real.exp ((2 * π / 3) * c * (bOfZeta c z).re) =
              Real.exp (Real.log C_e + (2 * π / 3) * c * (bOfZeta c z).re) := by
            rw [Real.exp_add, Real.exp_log hC_e]
          have hexp_d_ge : Real.exp ((η / 2) * Real.exp ((π / 4) * T)) ≤
              Real.exp (10 * c * Real.exp (-(π / 4) * (z.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * z.re)) := by
            refine Real.exp_le_exp.mpr ?_; rw [hright]
            linarith only [show 0 ≤ 10 * c * Real.exp (-(π / 4) * (T - ζ₁)) by positivity]
          have hD_pos : 0 < ‖D z‖ := norm_pos_iff.mpr (hD_ne z hz_mem)
          dsimp [Φ]; rw [norm_div, div_le_iff₀ hD_pos]
          calc ‖gwBoasH prob c g z‖ ≤ C_e * Real.exp ((2 * π / 3) * c * (bOfZeta c z).re) := hsup_z
            _ = Real.exp (Real.log C_e + (2 * π / 3) * c * (bOfZeta c z).re) := hCe_eq
            _ ≤ Real.exp ((η / 2) * Real.exp ((π / 4) * T)) := Real.exp_le_exp.mpr hl_ub
            _ ≤ M₀ * (c ^ 2 * 1 ^ 3 * Real.exp ((η / 2) * Real.exp ((π / 4) * T))) := by
                have h1m : 1 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
                have hc2_ge1 : 1 ≤ c ^ 2 := by nlinarith only [hc1]
                calc Real.exp ((η / 2) * Real.exp ((π / 4) * T))
                    ≤ M₀ * (1 * Real.exp ((η / 2) * Real.exp ((π / 4) * T))) := by
                      nlinarith only [h1m, Real.exp_pos ((η / 2) * Real.exp ((π / 4) * T))]
                  _ ≤ M₀ * (c ^ 2 * 1 ^ 3 * Real.exp ((η / 2) * Real.exp ((π / 4) * T))) := by
                      have := mul_le_mul_of_nonneg_left hc2_ge1 (Real.exp_pos ((η / 2) * Real.exp ((π / 4) * T))).le
                      simp only [one_pow, mul_one]
                      exact mul_le_mul_of_nonneg_left (by linarith only [this]) hM₀_pos.le
            _ ≤ M₀ * (c ^ 2 * ‖1 + z / (c : ℂ)‖ ^ 3 *
                Real.exp (10 * c * Real.exp (-(π / 4) * (z.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * z.re))) := by gcongr
            _ ≤ M₀ * ‖D z‖ := by gcongr
        · have hz_pos : 0 < z.re := lt_of_lt_of_le hζ₁_pos hzm.1
          have h1log : 1 ≤ 2 * Real.log c := by
            have : 1 ≤ Real.log c := by rw [Real.le_log_iff_exp_le hc0]; linarith only [Real.exp_one_lt_d9, hc10000]
            linarith only [this]
          have hpj_z := (h_pj hcpj_le hg hM_pos hz_pos (by linarith only [hhoriz]) (by linarith only [hhoriz, h1log])).2
          rw [hhoriz, mul_one] at hpj_z
          have hexp_ge1 : 1 ≤ Real.exp (10 * c * Real.exp (-(π / 4) * (z.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * z.re)) :=
            Real.one_le_exp (by positivity)
          have hD_pos : 0 < ‖D z‖ := norm_pos_iff.mpr (hD_ne z (hcl_strip hz.1))
          dsimp [Φ]; rw [norm_div, div_le_iff₀ hD_pos]
          calc ‖gwBoasH prob c g z‖ ≤ C₁ * Real.exp (2 * π) * (c ^ 2 * ‖1 + z / (c : ℂ)‖ ^ 3) := by linarith only [hpj_z]
            _ ≤ M₀ * (c ^ 2 * ‖1 + z / (c : ℂ)‖ ^ 3 * 1) := by
                have hcm : C₁ * Real.exp (2 * π) ≤ M₀ := le_max_left _ _
                have hn_nn : 0 ≤ c ^ 2 * ‖1 + z / (c : ℂ)‖ ^ 3 := by positivity
                nlinarith only [hcm, hn_nn]
            _ ≤ M₀ * (c ^ 2 * ‖1 + z / (c : ℂ)‖ ^ 3 *
                Real.exp (10 * c * Real.exp (-(π / 4) * (z.re - ζ₁)) + (η / 2) * Real.exp ((π / 4) * z.re))) := by gcongr
            _ ≤ M₀ * ‖D z‖ := by gcongr
      have hζ_U : ζ ∈ U := ⟨by dsimp [ζ₁]; linarith only [hζ_re, gwZetaMin_pos hc0], hT_gt_ζ,
        (abs_lt.mp him_lt1).1, (abs_lt.mp him_lt1).2⟩
      have hΦ_ζ := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiffU hbd_fr (subset_closure hζ_U)
      have hD_ζ_pos : 0 < ‖D ζ‖ := norm_pos_iff.mpr (hD_ne ζ hζ_mem)
      dsimp [Φ] at hΦ_ζ; rw [norm_div, div_le_iff₀ hD_ζ_pos] at hΦ_ζ
      have hD_ub : ‖D ζ‖ ≤ c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 *
          Real.exp (20 * c * Real.exp (-(π / 4) * (ζ.re - ζ₁)) + η * Real.exp ((π / 4) * ζ.re)) := by
        dsimp [D]
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
          Complex.norm_exp]
        gcongr; exact hE_re_ub ζ
      exact hΦ_ζ.trans (mul_le_mul_of_nonneg_left hD_ub hM₀_pos.le |>.trans_eq (by ring))
    have hlim : ‖gwBoasH prob c g ζ‖ ≤ M₀ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 *
        Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁)))) := by
      have htend : Tendsto (fun η : ℝ => M₀ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 *
            Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁))) +
              η * Real.exp ((π / 4 : ℝ) * ζ.re)))
          (𝓝[>] 0) (𝓝 (M₀ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 *
            Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁)))))) := by
        have h1 : Continuous (fun η : ℝ => M₀ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 *
            Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁))) +
              η * Real.exp ((π / 4 : ℝ) * ζ.re))) := by fun_prop
        simpa using (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with η hη
      exact hstep_η η hη.1 hη.2.le
    have hdamp_1 : 20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁))) ≤ 1 := by
      have h1 : Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁))) ≤
          Real.exp (-((π / 4 : ℝ) * ((1 / 8 : ℝ) * gwZetaMin c))) :=
        Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos, hdiff_ζ])
      calc 20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁)))
          ≤ 20 * c * Real.exp (-((π / 4 : ℝ) * ((1 / 8 : ℝ) * gwZetaMin c))) := by gcongr
        _ ≤ 1 := hc_damp c hcdamp_le
    have hexp_1 : Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁)))) ≤
        Real.exp 1 * Real.exp (2 * π * |ζ.im|) := by
      calc Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁))))
          ≤ Real.exp 1 := Real.exp_le_exp.mpr hdamp_1
        _ ≤ Real.exp 1 * Real.exp (2 * π * |ζ.im|) :=
            le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity))
    calc ‖gwBoasH prob c g ζ‖
        ≤ M₀ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 *
            Real.exp (20 * c * Real.exp (-((π / 4 : ℝ) * (ζ.re - ζ₁)))) := hlim
      _ ≤ M₀ * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 * (Real.exp 1 * Real.exp (2 * π * |ζ.im|)) := by gcongr
      _ = M₀ * Real.exp 1 * c ^ 2 * ‖1 + ζ / (c : ℂ)‖ ^ 3 * Real.exp (2 * π * |ζ.im|) := by ring

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gwBoasH_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gwBoasH_growth
