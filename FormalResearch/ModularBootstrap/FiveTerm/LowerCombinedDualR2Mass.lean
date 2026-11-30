module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Win
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasBandBridge
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeOuter

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- Continuity of `t ↦ virasoroUT c t` on the band `[Δ_c(b), Δ_c(a)]`. -/
lemma virasoroUT_continuousOn_band {c a b : ℝ} (hc0 : 0 < c) (hab : a ≤ b)
    (ha_bd : -(virasoroAC c ^ 2) ≤ a) (hb_bd : b ≤ virasoroAC c ^ 2) :
    ContinuousOn (virasoroUT c) (Icc (virasoroDeltaChart c b) (virasoroDeltaChart c a)) := by
  intro t ht
  have hbt := virasoroUT_between hc0 ha_bd hb_bd hab ht.1 ht.2
  have hu' : virasoroUT c t ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
    ⟨ha_bd.trans hbt.1.1, hbt.1.2.trans hb_bd⟩
  have hdiv := virasoroDeltaChart_div_mem hc0 (abs_le.mpr hu')
  have h1_d : |virasoroDeltaChart c (virasoroUT c t) / c - xiBar| ≤ virasoroChartR0 :=
    abs_le.mpr ⟨by linarith only [hdiv.1], by linarith only [hdiv.2]⟩
  have hξ_open : ((t / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
    rw [← hbt.2, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h1_d.trans_lt
      (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
  unfold virasoroUT virasoroUChart
  have hcomp := (virasoroUInf_an _ hξ_open).continuousAt.comp_of_eq
    (Complex.continuous_ofReal.comp (continuous_id.div_const c)).continuousAt rfl
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)).continuousWithinAt

lemma virasoroDualW_bdd {c t : ℝ} (hc : 10000 ≤ c) (ht : c * (xiStar / 2) ^ 2 / 3 ≤ t) :
    |virasoroDualW c t| ≤ 200 * c ^ 3 := by
  have hxi := xiStar_pos
  have hc0 : 0 < c := by linarith only [hc]
  have hx : xiStar / 2 ≤ √(3 * t / c) := by
    refine (Real.le_sqrt' (by positivity)).2 ?_
    rw [le_div_iff₀ hc0]; linarith only [ht]
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc]
  obtain ⟨hK, hK1⟩ := virasoro_kedgeEps_unif_bound (c' := c) hε hx
  have hlog : Real.log (2 / c ^ (-2 : ℝ)) ≤ 2 * c ^ 2 := by
    have : 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp
    rw [this]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * c ^ 2)
    linarith only [h1]
  have hsq : √(2 * c / 3) ≤ c := by
    rw [Real.sqrt_le_left hc0.le]; nlinarith only [hc]
  have hKb : |virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t / c))| ≤ 56 * c ^ 3 := by
    refine hK.trans ?_
    have hl0 : 0 ≤ Real.log (2 / c ^ (-2 : ℝ)) := Real.log_nonneg (by
      rw [show 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 by rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp]
      nlinarith only [hc])
    calc √(2 * c / 3) * (28 * Real.log (2 / c ^ (-2 : ℝ))) ≤ c * (28 * (2 * c ^ 2)) := by
          gcongr
      _ = 56 * c ^ 3 := by ring
  have hK1b : |virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t / c))| ≤ 56 * c ^ 3 := by
    refine hK1.trans ?_
    have hl0 : 0 ≤ Real.log (2 / c ^ (-2 : ℝ)) := Real.log_nonneg (by
      rw [show 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 by rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp]
      nlinarith only [hc])
    calc √(2 * c / 3) * (28 * Real.log (2 / c ^ (-2 : ℝ))) ≤ c * (28 * (2 * c ^ 2)) := by
          gcongr
      _ = 56 * c ^ 3 := by ring
  have hω := virasoroOmega_bdd hx
  have hx1 : (1 : ℝ) / 10 ≤ √(3 * t / c) := by linarith [Bessel.one_fifth_le_xiStar]
  have hc3 : 0 ≤ c ^ 3 := by positivity
  have h1 : |1 - virasoroOmega (√(3 * t / c)) / c| ≤ 2 := by
    have : |virasoroOmega (√(3 * t / c)) / c| ≤ 1 := by
      rw [abs_div, abs_of_pos hc0, div_le_one hc0]; linarith only [hω, hc]
    calc |1 - virasoroOmega (√(3 * t / c)) / c| ≤ |(1 : ℝ)| + |virasoroOmega (√(3 * t / c)) / c| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith only [this]
  have h2 : |3 / (16 * π * √(3 * t / c) * c)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    have hpx : 3 / 10 ≤ π * √(3 * t / c) := by nlinarith only [hx1, Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_right hpx hc0.le
    nlinarith only [this, hc]
  unfold virasoroDualW
  calc |(1 - virasoroOmega (√(3 * t / c)) / c) * virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t / c)) +
        (3 / (16 * π * √(3 * t / c) * c)) * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t / c))|
      ≤ |1 - virasoroOmega (√(3 * t / c)) / c| * |virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t / c))| +
        |3 / (16 * π * √(3 * t / c) * c)| * |virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t / c))| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ 2 * (56 * c ^ 3) + 1 * (56 * c ^ 3) := by gcongr
    _ ≤ 200 * c ^ 3 := by nlinarith only [hc3]

/-- On the outer band `x ≥ ξ_* + δ`, `virasoroDualW - s_c` is `O(c⁻¹)` (`cts:Kedge-outer`). -/
lemma dual_outer_est {δ : ℝ} (hδ : 0 < δ) :
    ∃ cc D : ℝ, 10000 ≤ cc ∧ 0 ≤ D ∧ ∀ {c t₁ : ℝ} {m : ℝ → ℝ}, cc ≤ c →
      xiStar + δ ≤ √(3 * t₁ / c) → IntegrableOn m (Ioi t₁) →
        |∫ t in Ioi t₁, m t * (virasoroDualW c t - lowerSc Gout c (√(3 * t / c)))| ≤
          D * c⁻¹ * ∫ t in Ioi t₁, |m t| := by
  obtain ⟨c₀, C_k, hc₀, hCk, hk⟩ := virasoro_kedge_outer_of_delta hδ
  refine ⟨max c₀ 10000, 2 * C_k + 100 * (1 + C_k), le_max_right _ _, by positivity,
    fun {c t₁ m} hc hx₁ hm => ?_⟩
  have hc_0 : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc10000 : 10000 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc10000]
  have hxi := xiStar_pos
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hpt : ∀ t ∈ Ioi t₁, |virasoroDualW c t - lowerSc Gout c (√(3 * t / c))| ≤ (2 * C_k + 100 * (1 + C_k)) * c⁻¹ := by
    intro t ht
    have ht1 : t₁ < t := ht
    have hxt : xiStar + δ ≤ √(3 * t / c) :=
      hx₁.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [ht1]) hc0.le))
    obtain ⟨hkd, hk1⟩ := hk (c' := c) (ε := c ^ (-2 : ℝ)) (x' := √(3 * t / c)) hc_0 hε hxt
    have hgt : xiStar < √(3 * t / c) := by linarith only [hxt, hδ]
    have hW := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) hgt
    have hsin := Real.abs_sin_le_one (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
      2 * π * c * cumulN (√(3 * t / c)))
    have hs_bd : |lowerSc Gout c (√(3 * t / c))| ≤ 1 := by
      unfold lowerSc; rw [abs_mul, abs_of_nonneg hW.1]
      calc _ ≤ 1 * 1 := mul_le_mul hW.2 hsin (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hω := virasoroOmega_bdd (by linarith only [hgt, hxi] : xiStar / 2 ≤ √(3 * t / c))
    set x := √(3 * t / c) with hx
    set K := virasoroKedgeEps c (c ^ (-2 : ℝ)) x
    set K1 := virasoroKedge1Eps c (c ^ (-2 : ℝ)) x
    set s := lowerSc Gout c x
    have hkd' : |K - s| ≤ C_k / c := hkd
    have hK_bd : |K| ≤ 1 + C_k := by
      have h1 : |K| ≤ |s| + |K - s| := by
        calc |K| = |s + (K - s)| := by ring_nf
          _ ≤ |s| + |K - s| := abs_add_le _ _
      have : C_k / c ≤ C_k := by rw [div_le_iff₀ hc0]; nlinarith only [hCk, hc10000]
      linarith only [h1, hs_bd, hkd', this]
    have hxpos : 0 < x := by linarith [hgt, hxi]
    have hβ : |3 / (16 * π * x * c)| ≤ c⁻¹ := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      have hx5 : (1 : ℝ) / 5 ≤ x := by linarith [Bessel.one_fifth_le_xiStar, hgt, hδ]
      have hpx : 3 / 5 ≤ π * x := by nlinarith only [hx5, Real.pi_gt_three]
      have : 3 ≤ 16 * (π * x) := by linarith only [hpx]
      calc 3 = 3 * (c⁻¹ * c) := by field_simp
        _ ≤ 16 * (π * x) * (c⁻¹ * c) := by gcongr
        _ = c⁻¹ * (16 * π * x * c) := by ring
    have hform : virasoroDualW c t - s = (K - s) - (virasoroOmega x / c) * K +
        (3 / (16 * π * x * c)) * K1 := by
      show (1 - virasoroOmega x / c) * K + (3 / (16 * π * x * c)) * K1 - s = _
      ring
    rw [hform]
    have h1 : |(K - s) - (virasoroOmega x / c) * K + (3 / (16 * π * x * c)) * K1| ≤
        |K - s| + |virasoroOmega x / c| * |K| + |3 / (16 * π * x * c)| * |K1| := by
      calc _ ≤ |(K - s) - (virasoroOmega x / c) * K| + |(3 / (16 * π * x * c)) * K1| := abs_add_le _ _
        _ ≤ (|K - s| + |(virasoroOmega x / c) * K|) + |(3 / (16 * π * x * c)) * K1| := by
            gcongr; exact abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have hωc : |virasoroOmega x / c| ≤ 100 * c⁻¹ := by
      rw [abs_div, abs_of_pos hc0, div_eq_mul_inv]; gcongr
    have hCk1 : |K1| ≤ C_k := hk1
    have e1 : |K - s| ≤ C_k * c⁻¹ := by rw [← div_eq_mul_inv]; exact hkd'
    calc _ ≤ _ := h1
      _ ≤ C_k * c⁻¹ + 100 * c⁻¹ * (1 + C_k) + c⁻¹ * C_k := by gcongr
      _ ≤ (2 * C_k + 100 * (1 + C_k)) * c⁻¹ := by nlinarith only [inv_pos.2 hc0, hCk]
  have hint : Integrable (fun t => (2 * C_k + 100 * (1 + C_k)) * c⁻¹ * |m t|) (volume.restrict (Ioi t₁)) :=
    (hm.norm.const_mul _)
  calc |∫ t in Ioi t₁, m t * (virasoroDualW c t - lowerSc Gout c (√(3 * t / c)))|
      = ‖∫ t in Ioi t₁, m t * (virasoroDualW c t - lowerSc Gout c (√(3 * t / c)))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi t₁, (2 * C_k + 100 * (1 + C_k)) * c⁻¹ * |m t| := by
        refine norm_integral_le_of_norm_le hint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        calc |m t| * |virasoroDualW c t - lowerSc Gout c (√(3 * t / c))|
            ≤ |m t| * ((2 * C_k + 100 * (1 + C_k)) * c⁻¹) := mul_le_mul_of_nonneg_left (hpt t ht) (abs_nonneg _)
          _ = _ := by ring
    _ = (2 * C_k + 100 * (1 + C_k)) * c⁻¹ * ∫ t in Ioi t₁, |m t| := integral_const_mul _ _

/-- `x(t) - ξ_* ≤ C c^{-2/3} |ũ(t)|` on the band `Δ_c(0) ≤ t ≤ Δ_c(-R_b)`. -/
lemma xt_sub_xi_le :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ {c Rb t : ℝ}, 0 < c → 0 ≤ Rb → Rb ≤ virasoroAC c ^ 2 →
      virasoroDeltaChart c 0 ≤ t → t ≤ virasoroDeltaChart c (-Rb) →
        √(3 * t / c) - xiStar ≤ Cx * c ^ (-(2 / 3 : ℝ)) * |virasoroUT c t| := by
  obtain ⟨Cd, hCd, hlip⟩ := virasoroDeltaChart_lip
  have hxi := xiStar_pos
  refine ⟨3 * Cd / xiStar, by positivity, fun {c Rb t} hc hRb hRbA ht0 htΞ => ?_⟩
  have hA2 : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  have hbt := virasoroUT_between hc (a := -Rb) (b := 0) (by linarith only [hRbA]) hA2 (by linarith only [hRb])
    ht0 htΞ
  have hut := hbt.1
  have hΔt := hbt.2
  have hΔ0 : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
    rw [virasoroDeltaChart_zero]; unfold xiBar; ring
  have hlip' := hlip hc (abs_le.2 ⟨by linarith only [hut.1, hRbA], hut.2.trans hA2⟩ : |virasoroUT c t| ≤ virasoroAC c ^ 2)
    (by rw [abs_zero]; exact hA2 : |(0 : ℝ)| ≤ virasoroAC c ^ 2)
  rw [sub_zero] at hlip'
  have hxt_ge : xiStar ≤ √(3 * t / c) := by
    rw [← Real.sqrt_sq hxi.le]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hc]; rw [hΔ0] at ht0; linarith only [ht0]
  have hxt_sq : √(3 * t / c) ^ 2 = 3 * t / c := Real.sq_sqrt (by
    have : 0 ≤ t := by rw [hΔ0] at ht0; nlinarith only [ht0, hxi, hc]
    positivity)
  have hdiff : √(3 * t / c) - xiStar ≤ (3 * t / c - xiStar ^ 2) / xiStar := by
    rw [le_div_iff₀ hxi]
    nlinarith only [hxt_sq, hxt_ge, hxi]
  have h3 : 3 * t / c - xiStar ^ 2 = 3 * (virasoroDeltaChart c (virasoroUT c t) - virasoroDeltaChart c 0) / c := by
    rw [hΔt, hΔ0]; field_simp
  have hpow : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
    rw [show c ^ (-(2 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) by
      rw [← Real.rpow_add hc]; norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  calc √(3 * t / c) - xiStar ≤ (3 * t / c - xiStar ^ 2) / xiStar := hdiff
    _ = 3 * (virasoroDeltaChart c (virasoroUT c t) - virasoroDeltaChart c 0) / c / xiStar := by rw [h3]
    _ ≤ 3 * (Cd * c ^ (1 / 3 : ℝ) * |virasoroUT c t|) / c / xiStar := by
        have : virasoroDeltaChart c (virasoroUT c t) - virasoroDeltaChart c 0 ≤
            Cd * c ^ (1 / 3 : ℝ) * |virasoroUT c t| := (le_abs_self _).trans hlip'
        gcongr
    _ = 3 * Cd / xiStar * c ^ (-(2 / 3 : ℝ)) * |virasoroUT c t| := by
        rw [← hpow]; field_simp

end
end FormalResearch.ModularBootstrap.FiveTerm
