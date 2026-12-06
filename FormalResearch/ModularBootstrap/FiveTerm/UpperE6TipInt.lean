module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipSites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SSize

/-!
# FIVE-U package E6, step S2 (the tip integral in `y`-form)

The tip piece of `thetaPot_split` is `T_tip(x) = ∫_{ξ_*}^{χ^sh_1} 2 M_c'(y) log |T_y(x)| dy`.  Its mass and absolute mass:
`tip_basic`: with `Y = χ^sh_1`, `Y - ξ_* ≤ (5/2) λ`, `M_c(Y) = 3/4`, `∫_{(ξ_*,Y]} 2 M_c' = 3/2` and
`∫_{(ξ_*,Y]} |2 M_c'| ≤ C_a` (absolute `C_a`), from `|δφ'| ≤ C r^{-1/2}` and `c N(Y) ≤ 9/8`.
Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 UpperE2 OuterStrip

lemma integrableOn_rpow_neg_half_shift {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun y : ℝ => (y - a) ^ (-(1 : ℝ) / 2)) (Ioc a b) := by
  have h : IntervalIntegrable (fun s : ℝ => s ^ (-(1 : ℝ) / 2)) MeasureTheory.volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := h.comp_sub_right a
  have h3 : IntervalIntegrable (fun y : ℝ => (y - a) ^ (-(1 : ℝ) / 2)) MeasureTheory.volume a b := by
    simpa using h2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h3

lemma integral_rpow_neg_half_shift {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Ioc a b, (y - a) ^ (-(1 : ℝ) / 2) = 2 * √(b - a) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun s : ℝ => s ^ (-(1 : ℝ) / 2)) a,
    integral_rpow (Or.inl (by norm_num))]
  have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 2 + 1) = 0 := by
    rw [Real.zero_rpow (by norm_num)]
  simp only [sub_self, h0, sub_zero]
  have : (b - a) ^ (-(1 : ℝ) / 2 + 1) = √(b - a) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [this]; norm_num; ring

/-- **Tip mass and absolute mass.** -/
theorem tip_basicOf (D : OuterStripDatum) (P : CutoffParams) : ∃ Ca c1 : ℝ, 0 ≤ Ca ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    xiStar < chiShOf D P c 1 ∧ chiShOf D P c 1 - xiStar ≤ 5 / 2 * lam c ∧ chiShOf D P c 1 - xiStar ≤ 1 ∧
    McOf D P c (chiShOf D P c 1) = 3 / 4 ∧
    IntegrableOn (fun y : ℝ => 2 * deriv (McOf D P c) y) (Ioc xiStar (chiShOf D P c 1)) ∧
    ∫ y in Ioc xiStar (chiShOf D P c 1), 2 * deriv (McOf D P c) y = 3 / 2 ∧
    ∫ y in Ioc xiStar (chiShOf D P c 1), |2 * deriv (McOf D P c) y| ≤ Ca := by
  obtain ⟨K, hK, c1s, hc1s, hsz⟩ := chiShOf_sizes D P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D P
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf D
  have hk := kTip_pos
  have hpi := Real.pi_pos
  refine ⟨9 / 4 + 2 * C4 / π, max (max c1s c1q) (max (4 / kTip) ((16 * P.Kδ) ^ 2 + 1)), by positivity,
    ?_, fun c hc => ?_⟩
  · have := hc1s.trans ((le_max_left c1s c1q).trans (le_max_left _ (max (4 / kTip) ((16 * P.Kδ) ^ 2 + 1))))
    exact this
  have hc1 : c1s ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : c1q ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3 : 4 / kTip ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  have h1c : (1 : ℝ) ≤ kTip / 4 * c := by
    have : 4 / kTip ≤ c := hc3
    rw [div_le_iff₀ hk] at this
    linarith
  obtain ⟨hlt, -, hrR, hr1, -⟩ := hsz c hc1 1 le_rfl h1c
  obtain ⟨-, -, -, hcN⟩ := hq c hc2 1 le_rfl
  obtain ⟨-, hM1, -⟩ := chiShOf_spec D P hc0 (le_refl (1 : ℝ))
  set x1 := chiShOf D P c 1 with hx1
  have hepsA : epsA c 1 = lam c := by unfold epsA; simp
  rw [hepsA] at hrR
  have hM1' : McOf D P c x1 = 3 / 4 := by rw [hM1]; norm_num
  have hint : IntegrableOn (fun y : ℝ => 2 * deriv (McOf D P c) y) (Ioc xiStar x1) :=
    (integrableOn_deriv_McOf_Ioc D P rfl hδ0 hδ1).const_mul 2
  have hmass : ∫ y in Ioc xiStar x1, 2 * deriv (McOf D P c) y = 3 / 2 := by
    have := integral_two_deriv_McOf D P (c := c) (x := x1) rfl hδ0 hδ1 hlt
    rw [hM1'] at this; linarith
  refine ⟨hlt, hrR, hr1, hM1', hint, hmass, ?_⟩
  -- the absolute mass
  have hrhoI : IntegrableOn rhoU (Ioc xiStar x1) := by
    have h0 : IntegrableOn rhoU (Icc xiStar x1) :=
      (continuousOn_rhoU.mono (fun y (hy : y ∈ Icc xiStar x1) => show y ∈ Ici xiStar from hy.1)).integrableOn_Icc
    exact h0.mono_set Ioc_subset_Icc_self
  set H : ℝ → ℝ := fun y => c * rhoU y + C4 / π * (y - xiStar) ^ (-(1 : ℝ) / 2) with hH
  have hHI : IntegrableOn H (Ioc xiStar x1) :=
    (hrhoI.const_mul c).add ((integrableOn_rpow_neg_half_shift hlt.le).const_mul (C4 / π))
  have hdom : ∀ y ∈ Ioc xiStar x1, |2 * deriv (McOf D P c) y| ≤ H y := by
    intro y hy
    have hy1 : xiStar < y := hy.1
    have hyR : y - xiStar ≤ x1 - xiStar := by linarith [hy.2]
    have hr1' : y - xiStar ≤ 1 := hyR.trans hr1
    have hd4 := (h4 (delta P c) hδ0 hδ1 y hy1).1
    rw [min_eq_left hr1'] at hd4
    have hexp : Real.exp (-(D.decayRateX * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := xiStar_pos; have := D.hDecayRateX_pos; nlinarith)
    have hd4' : |deriv (D.dphi (delta P c)) y| ≤ C4 * (y - xiStar) ^ (-(1 : ℝ) / 2) := by
      calc _ ≤ C4 * (y - xiStar) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * y)) := hd4
        _ ≤ C4 * (y - xiStar) ^ (-(1 : ℝ) / 2) * 1 := by
            apply mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := mul_one _
    rw [two_deriv_McOf D P c hy1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hc0.le (rhoU_nonneg y)), abs_div, abs_of_pos hpi, hH]
    simp only
    have : |deriv (D.dphi (delta P c)) y| / π ≤ C4 / π * (y - xiStar) ^ (-(1 : ℝ) / 2) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hd4' hpi.le
    linarith
  have hρint : ∫ y in Ioc xiStar x1, rhoU y = 2 * cumulN x1 := by
    unfold cumulN
    rw [← intervalIntegral.integral_of_le hlt.le]; ring
  have hHval : ∫ y in Ioc xiStar x1, H y = c * (2 * cumulN x1) + C4 / π * (2 * √(x1 - xiStar)) := by
    simp only [hH]
    rw [integral_add (hrhoI.const_mul c) ((integrableOn_rpow_neg_half_shift hlt.le).const_mul (C4 / π)),
      integral_const_mul, integral_const_mul, hρint, integral_rpow_neg_half_shift hlt.le]
  have hcN' : c * cumulN x1 ≤ 9 / 8 := by
    have := hcN
    norm_num at this
    linarith
  have hsq : √(x1 - xiStar) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hr1
  calc ∫ y in Ioc xiStar x1, |2 * deriv (McOf D P c) y| ≤ ∫ y in Ioc xiStar x1, H y :=
        setIntegral_mono_on hint.abs hHI measurableSet_Ioc hdom
    _ = c * (2 * cumulN x1) + C4 / π * (2 * √(x1 - xiStar)) := hHval
    _ ≤ 9 / 4 + 2 * C4 / π := by
        have h1 : c * (2 * cumulN x1) ≤ 9 / 4 := by linarith
        have h2 : C4 / π * (2 * √(x1 - xiStar)) ≤ 2 * C4 / π := by
          have : 0 ≤ C4 / π := by positivity
          calc C4 / π * (2 * √(x1 - xiStar)) ≤ C4 / π * 2 := by
                apply mul_le_mul_of_nonneg_left (by linarith) this
            _ = 2 * C4 / π := by ring
        linarith

/-- **Tip mass and absolute mass** (Virasoro specialisation). -/
theorem tip_basic (P : CutoffParams) : ∃ Ca c1 : ℝ, 0 ≤ Ca ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    xiStar < chiSh P c 1 ∧ chiSh P c 1 - xiStar ≤ 5 / 2 * lam c ∧ chiSh P c 1 - xiStar ≤ 1 ∧
    Mc P c (chiSh P c 1) = 3 / 4 ∧
    IntegrableOn (fun y : ℝ => 2 * deriv (Mc P c) y) (Ioc xiStar (chiSh P c 1)) ∧
    ∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y = 3 / 2 ∧
    ∫ y in Ioc xiStar (chiSh P c 1), |2 * deriv (Mc P c) y| ≤ Ca :=
  tip_basicOf virasoroOuterStripDatum P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_basic

lemma continuousOn_tau_Icc : ContinuousOn langerTau (Ici xiStar) :=
  (contDiffOn_langerTau 0).continuousOn.mono (fun _y hy => lt_of_lt_of_le xiStar_pos hy)

lemma continuousOn_dtau_Icc : ContinuousOn (deriv langerTau) (Ici xiStar) := by
  have h1 : ContDiffOn ℝ 1 (deriv langerTau) (Ioi 0) :=
    (contDiffOn_langerTau 2).deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact h1.continuousOn.mono (fun y hy => lt_of_lt_of_le xiStar_pos hy)

/-- **Integration by parts in the tip**: `∫ 2 M_c' τ = 2 M_c(Y) τ(Y) - 2 ∫ M_c τ'`. -/
lemma tip_tau_ibpOf (D : OuterStripDatum) (P : CutoffParams) {c Y : ℝ} (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    (hY : xiStar < Y) :
    ∫ y in Ioc xiStar Y, 2 * deriv (McOf D P c) y * langerTau y =
      2 * McOf D P c Y * langerTau Y - 2 * ∫ y in Ioc xiStar Y, McOf D P c y * deriv langerTau y := by
  obtain ⟨-, -, hDτ, -⟩ := tau_c2
  have hsub : Icc xiStar Y ⊆ Ici xiStar := fun y hy => hy.1
  have hMc : ContinuousOn (McOf D P c) (Icc xiStar Y) := (continuousOn_McOf D P c).mono hsub
  have hτ : ContinuousOn langerTau (Icc xiStar Y) := continuousOn_tau_Icc.mono hsub
  have hdτ : ContinuousOn (deriv langerTau) (Icc xiStar Y) := continuousOn_dtau_Icc.mono hsub
  have hMI : IntegrableOn (deriv (McOf D P c)) (Ioc xiStar Y) := integrableOn_deriv_McOf_Ioc D P rfl hδ0 hδ1
  have hMI' : IntegrableOn (deriv (McOf D P c)) (Icc xiStar Y) := (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hMI
  have h1 : IntegrableOn (fun y => deriv (McOf D P c) y * langerTau y) (Icc xiStar Y) :=
    hMI'.mul_continuousOn hτ isCompact_Icc
  have h2 : IntegrableOn (fun y => McOf D P c y * deriv langerTau y) (Icc xiStar Y) :=
    (hMc.mul hdτ).integrableOn_Icc
  have hint : IntervalIntegrable (fun y => deriv (McOf D P c) y * langerTau y + McOf D P c y * deriv langerTau y)
      MeasureTheory.volume xiStar Y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hY.le).mpr (h1.add h2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hY.le (hMc.mul hτ)
    (fun y hy => (((hasDerivAt_McOf D P c hy.1).mul
      (hDτ y hy.1.le).1)).hasDerivWithinAt.congr_deriv (by
        rw [deriv_McOf D P c hy.1])) hint
  have hsplit := intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hY.le).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hY.le).mpr h2)
  rw [hsplit] at hftc
  simp only [Pi.mul_apply, McOf_xiStar, langerTau_xiStar, zero_mul, sub_zero] at hftc
  rw [← intervalIntegral.integral_of_le hY.le, ← intervalIntegral.integral_of_le hY.le]
  have e : ∫ y in xiStar..Y, 2 * deriv (McOf D P c) y * langerTau y =
      2 * ∫ y in xiStar..Y, deriv (McOf D P c) y * langerTau y := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; ring
  rw [e]
  linarith

lemma tip_tau_ibp (P : CutoffParams) {c Y : ℝ} (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    (hY : xiStar < Y) :
    ∫ y in Ioc xiStar Y, 2 * deriv (Mc P c) y * langerTau y =
      2 * Mc P c Y * langerTau Y - 2 * ∫ y in Ioc xiStar Y, Mc P c y * deriv langerTau y :=
  tip_tau_ibpOf virasoroOuterStripDatum P hδ0 hδ1 hY

lemma continuousOn_cumulN_Ici : ContinuousOn cumulN (Ici xiStar) := continuousOn_cumulN

/-- `∫ M_c τ' = c k_tip (2/5) τ(Y)^{5/2} + ∫ (δφ/2π) τ'` (`N = k_tip τ^{3/2}`, FTC for `τ^{5/2}`). -/
lemma tip_Mc_dtauOf (D : OuterStripDatum) (P : CutoffParams) (c : ℝ) {Y : ℝ} (hY : xiStar < Y) :
    ∫ y in Ioc xiStar Y, McOf D P c y * deriv langerTau y =
      c * kTip * (2 / 5) * langerTau Y ^ (5 / 2 : ℝ) +
        ∫ y in Ioc xiStar Y, D.dphi (delta P c) y / (2 * π) * deriv langerTau y := by
  obtain ⟨-, -, hDτ, -⟩ := tau_c2
  have hk := kTip_pos
  have hsub : Icc xiStar Y ⊆ Ici xiStar := fun y hy => hy.1
  have hτ : ContinuousOn langerTau (Icc xiStar Y) := continuousOn_tau_Icc.mono hsub
  have hdτ : ContinuousOn (deriv langerTau) (Icc xiStar Y) := continuousOn_dtau_Icc.mono hsub
  have hτ32 : ContinuousOn (fun y => langerTau y ^ (3 / 2 : ℝ)) (Icc xiStar Y) :=
    hτ.rpow_const (fun y _ => Or.inr (by norm_num))
  have hτ52 : ContinuousOn (fun y => langerTau y ^ (5 / 2 : ℝ)) (Icc xiStar Y) :=
    hτ.rpow_const (fun y _ => Or.inr (by norm_num))
  have hdphi : ContinuousOn (D.dphi (delta P c)) (Icc xiStar Y) := (continuousOn_dphiOf D _).mono hsub
  have hA : ContinuousOn (fun y => c * kTip * (2 / 5) * ((5 / 2) * (langerTau y ^ (3 / 2 : ℝ)) *
      deriv langerTau y)) (Icc xiStar Y) :=
    continuousOn_const.mul ((continuousOn_const.mul hτ32).mul hdτ)
  have hB : ContinuousOn (fun y => D.dphi (delta P c) y / (2 * π) * deriv langerTau y) (Icc xiStar Y) :=
    (hdphi.div_const _).mul hdτ
  have hpt : ∀ y ∈ Icc xiStar Y, McOf D P c y * deriv langerTau y =
      c * kTip * (2 / 5) * ((5 / 2) * (langerTau y ^ (3 / 2 : ℝ)) * deriv langerTau y) +
        D.dphi (delta P c) y / (2 * π) * deriv langerTau y := by
    intro y hy
    unfold McOf
    rw [cumulN_eq_kTip_mul_langerTau hy.1]
    ring
  have hIA : IntervalIntegrable (fun y => c * kTip * (2 / 5) * ((5 / 2) * (langerTau y ^ (3 / 2 : ℝ)) *
      deriv langerTau y)) MeasureTheory.volume xiStar Y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hY.le).mpr hA.integrableOn_Icc
  have hIB : IntervalIntegrable (fun y => D.dphi (delta P c) y / (2 * π) * deriv langerTau y)
      MeasureTheory.volume xiStar Y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hY.le).mpr hB.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hY.le, ← intervalIntegral.integral_of_le hY.le]
  have h1 : ∫ y in xiStar..Y, McOf D P c y * deriv langerTau y =
      ∫ y in xiStar..Y, (c * kTip * (2 / 5) * ((5 / 2) * (langerTau y ^ (3 / 2 : ℝ)) * deriv langerTau y) +
        D.dphi (delta P c) y / (2 * π) * deriv langerTau y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hY.le] at hy
    exact hpt y hy
  rw [h1, intervalIntegral.integral_add hIA hIB]
  congr 1
  rw [intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hY.le hτ52
    (f' := fun y => (5 / 2) * (langerTau y ^ (3 / 2 : ℝ)) * deriv langerTau y)
    (fun y hy => by
      have hτpos : langerTau y ≠ 0 := (langerTau_pos_of_gt hy.1).ne'
      have := ((hDτ y hy.1.le).1.rpow_const (p := (5 / 2 : ℝ)) (Or.inl hτpos))
      refine this.hasDerivWithinAt.congr_deriv ?_
      norm_num; ring)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hY.le).mpr
      ((continuousOn_const.mul hτ32).mul hdτ).integrableOn_Icc)
  rw [langerTau_xiStar, Real.zero_rpow (by norm_num), sub_zero] at hftc
  have hI : ∫ y in xiStar..Y, (5 / 2 : ℝ) * (langerTau y ^ (3 / 2 : ℝ)) * deriv langerTau y =
      langerTau Y ^ (5 / 2 : ℝ) := hftc
  rw [hI]

lemma tip_Mc_dtau (P : CutoffParams) (c : ℝ) {Y : ℝ} (hY : xiStar < Y) :
    ∫ y in Ioc xiStar Y, Mc P c y * deriv langerTau y =
      c * kTip * (2 / 5) * langerTau Y ^ (5 / 2 : ℝ) +
        ∫ y in Ioc xiStar Y, dphi (delta P c) y / (2 * π) * deriv langerTau y :=
  tip_Mc_dtauOf virasoroOuterStripDatum P c hY

lemma lam_mul_sqrt {c : ℝ} (hc : 0 < c) : lam c * √(lam c) = (kTip * c)⁻¹ := by
  have hk := kTip_pos
  have hkc : 0 < kTip * c := mul_pos hk hc
  have h1 : lam c = ((kTip * c) ^ (-(1 / 3) : ℝ)) ^ 2 := by
    unfold lam lambdaComb
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkc.le]; norm_num
  have h2 : √(lam c) = (kTip * c) ^ (-(1 / 3) : ℝ) := by
    rw [h1, Real.sqrt_sq (Real.rpow_nonneg hkc.le _)]
  rw [h2, h1, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hkc.le, ← Real.rpow_neg_one]
  norm_num

lemma lam_mul_cc_le {c : ℝ} (hc : 1 ≤ c) : lam c * c ^ (-(2 / 3) : ℝ) ≤ kTip ^ (-(2 / 3) : ℝ) * c⁻¹ := by
  have hk := kTip_pos
  have hc0 : 0 < c := by linarith
  unfold lam lambdaComb
  rw [Real.mul_rpow hk.le hc0.le, mul_assoc, ← Real.rpow_add hc0]
  have : c ^ (-(2 / 3) + -(2 / 3) : ℝ) ≤ c⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have h2 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk _
  exact mul_le_mul_of_nonneg_left this h2.le

/-- **The linear tip moment**: `∫_{(ξ_*,χ^sh_1]} 2 M_c' τ = (9/10) λ (3/4)^{2/3} + O(1/c)`
(`(9/10)(3/4)^{2/3} = 2 ∫_{1/4}^1 (a - 1/4)^{2/3} da`). -/
theorem tip_tau_evalOf (D : OuterTipDatum) (P : CutoffParams) : ∃ Ct c1 : ℝ, 0 ≤ Ct ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * langerTau y) -
        9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ Ct * c⁻¹ := by
  obtain ⟨Ca, c1a, hCa, hc1a, hbasic⟩ := tip_basicOf D.toOuterStripDatum P
  obtain ⟨C1, hC1, hs⟩ := dphiOf_abs_le_sqrt D.toOuterStripDatum
  obtain ⟨Bt, hBt, hDτ, hbτ⟩ := tau_c2
  obtain ⟨Cs, hCs, c1s, hc1s, hsite⟩ := sigmaHatOf_site_error D P
  obtain ⟨B, c1h, hB, hc1h, hchart⟩ := tauHatOf_tip_chart D P
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hKd := P.Kδ_pos
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  have hk23p : 0 < k23 := Real.rpow_pos_of_pos hk _
  refine ⟨(9 / 10) * (Cs * k23 + B) + (2 * (1 + Bt) * C1 / π + 5 * C1 * Bt / π) / kTip,
    max (max c1a c1s) (max c1h ((16 * P.Kδ) ^ 2 + 1)), by positivity, ?_, fun c hc => ?_⟩
  · exact hc1a.trans ((le_max_left _ _).trans (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨hca, hcs⟩, hch, hc4⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  obtain ⟨hlt, hRl, hR1, hMY, -, -, -⟩ := hbasic c hca
  set Y := chiShOf D.toOuterStripDatum P c 1 with hY
  set R := Y - xiStar with hR
  have hR0 : 0 < R := sub_pos.mpr hlt
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  set T := langerTau Y with hT
  have hTpos : 0 < T := langerTau_pos_of_gt hlt
  have hTR : T ≤ (1 + Bt) * R := by
    have := (hbτ Y hlt.le (by linarith)).2.2.2
    rw [← hR] at this
    have h2 : Bt * R ^ 2 ≤ Bt * R := by
      have : R ^ 2 ≤ R := by nlinarith only [hR0, hR1]
      exact mul_le_mul_of_nonneg_left this hBt.le
    have := (abs_le.1 this).2
    nlinarith only [this, h2]
  -- the identity
  have hibp := tip_tau_ibpOf D.toOuterStripDatum P (c := c) hδ0 hδ1 hlt
  have hMc := tip_Mc_dtauOf D.toOuterStripDatum P c hlt
  set E2 := ∫ y in Ioc xiStar Y, D.toOuterStripDatum.dphi (delta P c) y / (2 * π) * deriv langerTau y with hE2
  set e1 := D.toOuterStripDatum.dphi (delta P c) Y / (2 * π) with he1
  have hN : c * kTip * T ^ (3 / 2 : ℝ) = 3 / 4 - e1 := by
    have h1 : cumulN Y = kTip * T ^ (3 / 2 : ℝ) := cumulN_eq_kTip_mul_langerTau hlt.le
    have h2 : McOf D.toOuterStripDatum P c Y = c * cumulN Y + D.toOuterStripDatum.dphi (delta P c) Y / (2 * π) := rfl
    rw [h1] at h2
    linarith only [h2, hMY]
  have hT52 : T ^ (5 / 2 : ℝ) = T * T ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hTpos.le (by norm_num)]; norm_num
  have hval : ∫ y in Ioc xiStar Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * langerTau y =
      9 / 10 * T + 4 / 5 * T * e1 - 2 * E2 := by
    rw [hibp, hMc, hMY, hT52]
    have : c * kTip * (2 / 5) * (T * T ^ (3 / 2 : ℝ)) = 2 / 5 * T * (c * kTip * T ^ (3 / 2 : ℝ)) := by ring
    rw [this, hN]; ring
  rw [hval]
  -- bounds
  have hTphi : |T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ Cs * k23 * c⁻¹ + B * c⁻¹ := by
    obtain ⟨T1, T2, hch⟩ := hchart c hch
    have h1 := (hch Y hlt (by linarith)).2.2.2.2
    have h2 := (hsite c hcs 1 le_rfl).2
    have e1' : tauHatOf D P c Y = lam c * sigmaHatOf D P c Y := tauHatOf_eq_lam_mul D P hc0 Y
    have hs1 : Special.airySitePhi 1 = (3 / 4 : ℝ) ^ (2 / 3 : ℝ) := by unfold Special.airySitePhi; norm_num
    rw [hs1, Real.one_rpow, mul_one] at h2
    have h3 : |lam c * sigmaHatOf D P c Y - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ lam c * (Cs * c ^ (-(2 / 3) : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_of_pos hlam0]
      exact mul_le_mul_of_nonneg_left h2 hlam0.le
    have h4 : lam c * (Cs * c ^ (-(2 / 3) : ℝ)) ≤ Cs * k23 * c⁻¹ := by
      have := lam_mul_cc_le hc1'.le
      calc lam c * (Cs * c ^ (-(2 / 3) : ℝ)) = Cs * (lam c * c ^ (-(2 / 3) : ℝ)) := by ring
        _ ≤ Cs * (k23 * c⁻¹) := mul_le_mul_of_nonneg_left this hCs.le
        _ = _ := by ring
    have h5 : T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) =
        (T - tauHatOf D P c Y) + (lam c * sigmaHatOf D P c Y - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [e1']; ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm] at h1
    linarith only [h1, h3, h4]
  -- e1, E2 bounds
  have hsqR : √R ≤ 2 * √(lam c) := by
    rw [show (2 : ℝ) * √(lam c) = √(4 * lam c) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [hRl, hlam0])
  have hsq0 : 0 ≤ √R := Real.sqrt_nonneg _
  have hsl0 : 0 ≤ √(lam c) := Real.sqrt_nonneg _
  have hz := lam_mul_sqrt hc0
  have he1b : |e1| ≤ C1 * √R / (2 * π) := by
    rw [he1, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
    exact div_le_div_of_nonneg_right (hs _ Y hδ0.le (by linarith) hlt) (by positivity)
  have hE2b : |E2| ≤ C1 * √R / (2 * π) * Bt * R := by
    have hb : ∀ y ∈ Ioc xiStar Y, ‖D.toOuterStripDatum.dphi (delta P c) y / (2 * π) * deriv langerTau y‖ ≤
        C1 * √R / (2 * π) * Bt := by
      intro y hy
      have hy1 : xiStar < y := hy.1
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
      have a1 : |D.toOuterStripDatum.dphi (delta P c) y| ≤ C1 * √R := by
        refine (hs _ y hδ0.le (by linarith) hy1).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hy.2])) hC1.le
      have a2 : |deriv langerTau y| ≤ Bt := (hbτ y hy1.le (by linarith [hy.2])).1
      exact mul_le_mul (div_le_div_of_nonneg_right a1 (by positivity)) a2 (abs_nonneg _) (by positivity)
    have hfin1 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Ioc xiStar Y) < ⊤ := by simp
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin1 hb
    rw [Real.volume_real_Ioc_of_le hlt.le, ← hR] at hnorm
    rw [hE2, ← Real.norm_eq_abs]
    exact hnorm
  -- assembly
  have hz' : lam c * √(lam c) = kTip⁻¹ * c⁻¹ := by rw [hz, mul_inv]
  have hc0' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have P1 : 9 / 10 * |T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ 9 / 10 * (Cs * k23 + B) * c⁻¹ := by
    have : |T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ (Cs * k23 + B) * c⁻¹ := by linarith only [hTphi]
    linarith only [this]
  have P2 : |4 / 5 * T * e1| ≤ 2 * (1 + Bt) * C1 / π * (kTip⁻¹ * c⁻¹) := by
    have hT0 : 0 ≤ T := hTpos.le
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / 5 * T)]
    have a1 : 4 / 5 * T ≤ 4 / 5 * ((1 + Bt) * (5 / 2 * lam c)) := by
      have : (1 + Bt) * R ≤ (1 + Bt) * (5 / 2 * lam c) := mul_le_mul_of_nonneg_left hRl (by positivity)
      linarith only [hTR, this]
    have a2 : |e1| ≤ C1 * (2 * √(lam c)) / (2 * π) :=
      he1b.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqR hC1.le) (by positivity))
    calc 4 / 5 * T * |e1| ≤ 4 / 5 * ((1 + Bt) * (5 / 2 * lam c)) * (C1 * (2 * √(lam c)) / (2 * π)) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = 2 * (1 + Bt) * C1 / π * (lam c * √(lam c)) := by field_simp; ring
      _ = _ := by rw [hz']
  have P3 : 2 * |E2| ≤ 5 * C1 * Bt / π * (kTip⁻¹ * c⁻¹) := by
    have a1 : C1 * √R / (2 * π) * Bt * R ≤ C1 * (2 * √(lam c)) / (2 * π) * Bt * (5 / 2 * lam c) := by
      apply mul_le_mul _ hRl hR0.le (by positivity)
      apply mul_le_mul_of_nonneg_right _ hBt.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqR hC1.le) (by positivity)
    have : C1 * (2 * √(lam c)) / (2 * π) * Bt * (5 / 2 * lam c) = 5 / 2 * C1 * Bt / π * (lam c * √(lam c)) := by
      field_simp
    rw [this, hz'] at a1
    have h5 := hE2b.trans a1
    exact (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have e : 9 / 10 * T + 4 / 5 * T * e1 - 2 * E2 - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) =
      9 / 10 * (T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) + 4 / 5 * T * e1 + (-2) * E2 := by ring
  rw [e]
  have h3 := abs_add_three (9 / 10 * (T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ))) (4 / 5 * T * e1) ((-2) * E2)
  have q1 : |9 / 10 * (T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ))| =
      9 / 10 * |T - lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
  have q2 : |(-2 : ℝ) * E2| = 2 * |E2| := by
    rw [abs_mul]; norm_num
  rw [q1, q2] at h3
  have hsum : 9 / 10 * (Cs * k23 + B) * c⁻¹ + 2 * (1 + Bt) * C1 / π * (kTip⁻¹ * c⁻¹) +
      5 * C1 * Bt / π * (kTip⁻¹ * c⁻¹) =
      ((9 / 10) * (Cs * k23 + B) + (2 * (1 + Bt) * C1 / π + 5 * C1 * Bt / π) / kTip) * c⁻¹ := by
    ring
  linarith only [h3, P1, P2, P3, hsum]

/-- **The linear tip moment** (Virasoro specialisation). -/
theorem tip_tau_eval (P : CutoffParams) : ∃ Ct c1 : ℝ, 0 ≤ Ct ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    |(∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * langerTau y) -
        9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ Ct * c⁻¹ :=
  tip_tau_evalOf virasoroOuterTipDatum P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_tau_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_tau_eval

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
