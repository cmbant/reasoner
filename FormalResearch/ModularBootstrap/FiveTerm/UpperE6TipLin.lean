module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipInt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAiryMoment
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1AiryJ

/-!
# FIVE-U package E6, step S2 (the linear moment, claim S2L)

The linear moment of the tip sum rule in the coordinate `τ̂`:
`Λ := τ̂(χ'_1) + 2 ∑_{k=2}^K τ̂(χ̃_k) - ∫_{(ξ_*,χ^sh_1]} 2 M_c' τ̂ - 2 ∫_1^{K+1/2} τ̂(χ^sh_a) da = -λ|a_1|/κ + λ d/κ + O(1/c)`.

Inputs: `τ̂(χ̃_k) = λ s_Ai(k) = λ |a_k|/κ` (`mid_point`, `abs_airyZero_eq`), `τ̂(χ'_1) = λ(|a_1| + d)/κ`
(`tauHatInv_spec`), `|σ̂(χ^sh_a) - Φ_a| ≤ C c^{-2/3} a^{-2/3}` (`sigmaHat_site_error`), the Airy moment
(`airyLinearMoment`) and the tip integral (`tip_tau_eval`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

/-- `∫_{1/4}^1 (a - 1/4)^{2/3} da = (9/20)(3/4)^{2/3}`. -/
lemma int_phi_tip : ∫ a in (1 / 4 : ℝ)..1, (a - 1 / 4) ^ (2 / 3 : ℝ) = 9 / 20 * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (2 / 3 : ℝ)) (1 / 4 : ℝ),
    integral_rpow (Or.inl (by norm_num))]
  have h0 : (0 : ℝ) ^ (2 / 3 + 1 : ℝ) = 0 := by rw [Real.zero_rpow (by norm_num)]
  have h1 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
  have h2 : (3 / 4 : ℝ) ^ (2 / 3 + 1 : ℝ) = (3 / 4) * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  simp only [sub_self, h0, sub_zero, h1, h2]
  norm_num; ring

lemma lam_mul_cm13 {c : ℝ} (hc : 0 < c) :
    lam c * c ^ (-(1 / 3) : ℝ) = kTip ^ (-(2 / 3) : ℝ) * c⁻¹ := by
  have hk := kTip_pos
  unfold lam lambdaComb
  rw [Real.mul_rpow hk.le hc.le, mul_assoc, ← Real.rpow_add hc,
    show (-(2 / 3) + -(1 / 3) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- **`τ̂` along the quantile curve against `λ Φ_a`**: for `1 ≤ b ≤ k_tip c/4`,
`a ↦ τ̂(χ^sh_a)` is continuous on `[1, b]` and
`|∫_1^b τ̂(χ^sh_a) da - λ ∫_1^b (a - 1/4)^{2/3} da| ≤ 3 C_s λ c^{-2/3} b^{1/3}`. -/
theorem tauHatOf_curve_int (D : OuterTipDatum) (P : CutoffParams) : ∃ Cs c1 : ℝ, 0 < Cs ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ b : ℝ, 1 ≤ b → b ≤ kTip / 4 * c →
      IntervalIntegrable (fun a => tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) volume 1 b ∧
      |(∫ a in (1 : ℝ)..b, tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) -
          lam c * ∫ a in (1 : ℝ)..b, (a - 1 / 4) ^ (2 / 3 : ℝ)| ≤
        3 * Cs * lam c * c ^ (-(2 / 3) : ℝ) * b ^ (1 / 3 : ℝ) := by
  obtain ⟨Cs, hCs, c1s, hc1s, hsite⟩ := sigmaHatOf_site_error D P
  obtain ⟨c1b, hc1b, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  have hKd := P.Kδ_pos
  refine ⟨Cs, max (max c1s c1b) ((16 * P.Kδ) ^ 2 + 1), hCs, ?_, fun c hc b hb1 hbc => ?_⟩
  · exact hc1s.trans ((le_max_left _ _).trans (le_max_left _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcb⟩, hc4⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hk := kTip_pos
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hjet := (hcal c hcb).1
  have hcontχ : ContinuousOn (chiShOf D.toOuterStripDatum P c) (Icc 1 b) := fun a ha =>
    (hjet a (by linarith [ha.1])).1.continuousAt.continuousWithinAt
  have hgt : ∀ a ∈ Icc (1 : ℝ) b, xiStar < chiShOf D.toOuterStripDatum P c a := fun a ha =>
    (chiShOf_spec D.toOuterStripDatum P hc0 ha.1).1
  have hcontτ : ContinuousOn (fun a => tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) (Icc 1 b) :=
    (continuousOn_tauHatOf D P c).comp hcontχ (fun a ha => hgt a ha)
  have hII : IntervalIntegrable (fun a => tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) volume 1 b :=
    (hcontτ.intervalIntegrable_of_Icc hb1)
  have hΦc : Continuous (fun a : ℝ => (a - 1 / 4) ^ (2 / 3 : ℝ)) :=
    (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hΦI : IntervalIntegrable (fun a : ℝ => (a - 1 / 4) ^ (2 / 3 : ℝ)) volume 1 b :=
    hΦc.intervalIntegrable _ _
  refine ⟨hII, ?_⟩
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hII (hΦI.const_mul _)]
  have hrp : IntervalIntegrable (fun a : ℝ => a ^ (-(2 / 3) : ℝ)) volume 1 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 1) (b := b) hb1
    (f := fun a => tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) - lam c * (a - 1 / 4) ^ (2 / 3 : ℝ))
    (g := fun a => lam c * Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))
    (Filter.Eventually.of_forall fun a ha => by
      obtain ⟨hs0, hs1⟩ := hsite c hcs a ha.1.le
      have h1 : tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) - lam c * (a - 1 / 4) ^ (2 / 3 : ℝ) =
          lam c * (sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a) - airySitePhi a) := by
        rw [UpperE1.tauHatOf_eq_lam_mul D P hc0]; unfold airySitePhi; ring
      rw [Real.norm_eq_abs, h1, abs_mul, abs_of_pos hlam0]
      calc lam c * |sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a) - airySitePhi a| ≤ lam c * (Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) :=
            mul_le_mul_of_nonneg_left hs1 hlam0.le
        _ = _ := by ring)
    (hrp.const_mul _)
  rw [Real.norm_eq_abs] at hbd
  refine hbd.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  have hb13 : 0 ≤ b ^ (-(2 / 3) + 1 : ℝ) := Real.rpow_nonneg (by linarith) _
  have e1 : (-(2 / 3) + 1 : ℝ) = 1 / 3 := by norm_num
  rw [e1, Real.one_rpow]
  have hpos : 0 ≤ lam c * Cs * c ^ (-(2 / 3) : ℝ) := by
    have := Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)
    positivity
  have : (b ^ (1 / 3 : ℝ) - 1) / (1 / 3) ≤ 3 * b ^ (1 / 3 : ℝ) := by
    have : (0 : ℝ) ≤ b ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  calc lam c * Cs * c ^ (-(2 / 3) : ℝ) * ((b ^ (1 / 3 : ℝ) - 1) / (1 / 3)) ≤
        lam c * Cs * c ^ (-(2 / 3) : ℝ) * (3 * b ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left this hpos
    _ = _ := by ring

theorem tauHat_curve_int (P : CutoffParams) : ∃ Cs c1 : ℝ, 0 < Cs ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ b : ℝ, 1 ≤ b → b ≤ kTip / 4 * c →
      IntervalIntegrable (fun a => tauHat P c (chiSh P c a)) volume 1 b ∧
      |(∫ a in (1 : ℝ)..b, tauHat P c (chiSh P c a)) -
          lam c * ∫ a in (1 : ℝ)..b, (a - 1 / 4) ^ (2 / 3 : ℝ)| ≤
        3 * Cs * lam c * c ^ (-(2 / 3) : ℝ) * b ^ (1 / 3 : ℝ) := by
  obtain ⟨Cs, c1, hCs, hc1, h⟩ := tauHatOf_curve_int virasoroOuterTipDatum P
  refine ⟨Cs, c1, hCs, hc1, fun c hc b hb1 hbc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hcongr : ∀ a ∈ uIcc (1 : ℝ) b, tauHatOf virasoroOuterTipDatum P c (chiSh P c a) = tauHat P c (chiSh P c a) :=
    fun a _ => tauHatOf_virasoro P c (chiShOf_ge_xiStar virasoroOuterStripDatum P hc0 a)
  obtain ⟨hi, hbd⟩ := h c hc b hb1 hbc
  change IntervalIntegrable (fun a => tauHatOf virasoroOuterTipDatum P c (chiSh P c a)) volume 1 b at hi
  change |(∫ a in (1 : ℝ)..b, tauHatOf virasoroOuterTipDatum P c (chiSh P c a)) -
      lam c * ∫ a in (1 : ℝ)..b, (a - 1 / 4) ^ (2 / 3 : ℝ)| ≤
    3 * Cs * lam c * c ^ (-(2 / 3) : ℝ) * b ^ (1 / 3 : ℝ) at hbd
  refine ⟨hi.congr (fun a ha => hcongr a (uIoc_subset_uIcc ha)), ?_⟩
  rwa [intervalIntegral.integral_congr hcongr] at hbd

/-- **The tip integral against `τ̂`**: integrable, and `= (9/10) λ (3/4)^{2/3} + O(1/c)`. -/
theorem tip_tauhatOf (D : OuterTipDatum) (P : CutoffParams) : ∃ Ct c1 : ℝ, 0 ≤ Ct ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) (Ioc xiStar (chiShOf D.toOuterStripDatum P c 1)) ∧
    |(∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) -
        9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ Ct * c⁻¹ := by
  obtain ⟨Ca, c1a, hCa, hc1a, hbasic⟩ := tip_basicOf D.toOuterStripDatum P
  obtain ⟨Ct0, c1t, hCt0, hc1t, htau⟩ := tip_tau_evalOf D P
  obtain ⟨B, c1h, hB, hc1h, hchart⟩ := tauHatOf_tip_chart D P
  refine ⟨Ct0 + B * Ca, max (max c1a c1t) c1h, by positivity,
    hc1a.trans ((le_max_left _ _).trans (le_max_left _ _)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hca, hct⟩, hch⟩ := hc
  have hc0 : 0 < c := by linarith [(hc1a.trans hca)]
  obtain ⟨hlt, hRl, hR1, hMY, hint, hmass, habs⟩ := hbasic c hca
  obtain ⟨T1, T2, hch'⟩ := hchart c hch
  set Y := chiShOf D.toOuterStripDatum P c 1 with hY
  have hsub : Icc xiStar Y ⊆ Ici xiStar := fun y hy => hy.1
  have hτ : ContinuousOn langerTau (Icc xiStar Y) := continuousOn_tau_Icc.mono hsub
  have hint' : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y) (Icc xiStar Y) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hint
  have h1 : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * langerTau y) (Ioc xiStar Y) :=
    (hint'.mul_continuousOn hτ isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hgc : ContinuousOn (fun y => tauHatOf D P c y - langerTau y) (Ioc xiStar Y) :=
    ((continuousOn_tauHatOf D P c).mono Ioc_subset_Ioi_self).sub (continuousOn_tau_Icc.mono
      (fun y hy => (le_of_lt hy.1)))
  have hgb : ∀ y ∈ Ioc xiStar Y, |tauHatOf D P c y - langerTau y| ≤ B * c⁻¹ := fun y hy =>
    (hch' y hy.1 (by linarith [hy.2])).2.2.2.2
  have h2 : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * (tauHatOf D P c y - langerTau y)) (Ioc xiStar Y) :=
    Integrable.mul_bdd (c := B * c⁻¹) hint (hgc.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => by
        rw [Real.norm_eq_abs]; exact hgb y hy))
  have hsplit : (fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) =
      fun y => 2 * deriv (McOf D.toOuterStripDatum P c) y * langerTau y +
        2 * deriv (McOf D.toOuterStripDatum P c) y * (tauHatOf D P c y - langerTau y) := by ext y; ring
  rw [hsplit]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2]
  have hb2 : |∫ y in Ioc xiStar Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * (tauHatOf D P c y - langerTau y)| ≤ B * c⁻¹ * Ca := by
    rw [← Real.norm_eq_abs]
    have hmeas : Integrable (fun y => B * c⁻¹ * |2 * deriv (McOf D.toOuterStripDatum P c) y|) (volume.restrict (Ioc xiStar Y)) :=
      hint.abs.const_mul _
    refine (norm_integral_le_of_norm_le hmeas (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_))).trans ?_
    · rw [Real.norm_eq_abs, abs_mul]
      calc |2 * deriv (McOf D.toOuterStripDatum P c) y| * |tauHatOf D P c y - langerTau y| ≤ |2 * deriv (McOf D.toOuterStripDatum P c) y| * (B * c⁻¹) :=
            mul_le_mul_of_nonneg_left (hgb y hy) (abs_nonneg _)
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left habs (by positivity)
  have hb1 := htau c hct
  have e : (∫ y in Ioc xiStar Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * langerTau y) +
      (∫ y in Ioc xiStar Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * (tauHatOf D P c y - langerTau y)) -
      9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) =
      ((∫ y in Ioc xiStar Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * langerTau y) - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) +
      (∫ y in Ioc xiStar Y, 2 * deriv (McOf D.toOuterStripDatum P c) y * (tauHatOf D P c y - langerTau y)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [hb1, hb2]

theorem tip_tauhat (P : CutoffParams) : ∃ Ct c1 : ℝ, 0 ≤ Ct ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    IntegrableOn (fun y => 2 * deriv (Mc P c) y * tauHat P c y) (Ioc xiStar (chiSh P c 1)) ∧
    |(∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * tauHat P c y) -
        9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ Ct * c⁻¹ := by
  obtain ⟨Ct, c1, hCt, hc1, h⟩ := tip_tauhatOf virasoroOuterTipDatum P
  refine ⟨Ct, c1, hCt, hc1, fun c hc => ?_⟩
  obtain ⟨hi, hbd⟩ := h c hc
  change IntegrableOn (fun y => 2 * deriv (Mc P c) y * tauHatOf virasoroOuterTipDatum P c y) (Ioc xiStar (chiSh P c 1)) at hi
  change |(∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * tauHatOf virasoroOuterTipDatum P c y) -
      9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| ≤ Ct * c⁻¹ at hbd
  have hcongr : Set.EqOn (fun y => 2 * deriv (Mc P c) y * tauHatOf virasoroOuterTipDatum P c y)
      (fun y => 2 * deriv (Mc P c) y * tauHat P c y) (Ioc xiStar (chiSh P c 1)) := by
    intro y hy; dsimp only; rw [tauHatOf_virasoro P c hy.1.le]
  refine ⟨hi.congr_fun hcongr measurableSet_Ioc, ?_⟩
  rwa [setIntegral_congr_fun measurableSet_Ioc hcongr] at hbd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_tauhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_tauhat

lemma abs_sub_sub_two_le (x y z : ℝ) : |x - y - 2 * z| ≤ |x| + |y| + 2 * |z| := by
  have h1 := abs_sub (x - y) (2 * z)
  have h2 := abs_sub x y
  have h3 : |2 * z| = 2 * |z| := by rw [abs_mul]; norm_num
  linarith


lemma moment_err {lam c K M Cm k23 MK : ℝ} (hlam0 : 0 < lam) (hc0 : 0 < c) (hM : 1 ≤ M) (hK0 : 0 < K)
    (hKc : c ≤ M * K) (hMKb : |MK| ≤ Cm * K ^ (-(1 / 3) : ℝ))
    (hlc : lam * c ^ (-(1 / 3) : ℝ) = k23 * c⁻¹) : |lam * MK| ≤ |Cm| * M * k23 * c⁻¹ := by
  rw [abs_mul, abs_of_pos hlam0]
  have hM0 : 0 < M := by linarith
  have h1 : K ^ (-(1 / 3) : ℝ) ≤ M * c ^ (-(1 / 3) : ℝ) := by
    have hcM : c / M ≤ K := by rw [div_le_iff₀ hM0]; linarith
    calc K ^ (-(1 / 3) : ℝ) ≤ (c / M) ^ (-(1 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hc0 hM0) hcM (by norm_num)
      _ = M ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ) := by
          rw [Real.div_rpow hc0.le hM0.le, Real.rpow_neg hM0.le, Real.rpow_neg hc0.le]
          field_simp
      _ ≤ M * c ^ (-(1 / 3) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hc0.le _)
          calc M ^ (1 / 3 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
            _ = M := Real.rpow_one M
  calc lam * |MK| ≤ lam * (Cm * K ^ (-(1 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hMKb hlam0.le
    _ ≤ lam * (|Cm| * (M * c ^ (-(1 / 3) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hlam0.le
        exact mul_le_mul (le_abs_self Cm) h1 (Real.rpow_nonneg hK0.le _) (abs_nonneg _)
    _ = |Cm| * M * (lam * c ^ (-(1 / 3) : ℝ)) := by ring
    _ = |Cm| * M * k23 * c⁻¹ := by rw [hlc]; ring

lemma curve_err {lam c b Nn2 Cs k23 Jt J : ℝ} (hlam0 : 0 < lam) (hc0 : 0 < c) (hCs : 0 < Cs)
    (hNn2 : 1 ≤ Nn2) (hb1 : 1 ≤ b) (hb : b ≤ Nn2 * c)
    (hcur : |Jt - lam * J| ≤ 3 * Cs * lam * c ^ (-(2 / 3) : ℝ) * b ^ (1 / 3 : ℝ))
    (hlc : lam * c ^ (-(1 / 3) : ℝ) = k23 * c⁻¹) : 2 * |Jt - lam * J| ≤ 6 * Cs * Nn2 * k23 * c⁻¹ := by
  have hb13 : b ^ (1 / 3 : ℝ) ≤ Nn2 * c ^ (1 / 3 : ℝ) := by
    calc b ^ (1 / 3 : ℝ) ≤ (Nn2 * c) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by linarith) hb (by norm_num)
      _ = Nn2 ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := Real.mul_rpow (by linarith) hc0.le
      _ ≤ Nn2 * c ^ (1 / 3 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hc0.le _)
          calc Nn2 ^ (1 / 3 : ℝ) ≤ Nn2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNn2 (by norm_num)
            _ = Nn2 := Real.rpow_one _
  have hcc : c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hcp := Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)
  calc 2 * |Jt - lam * J| ≤ 2 * (3 * Cs * lam * c ^ (-(2 / 3) : ℝ) * b ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcur (by norm_num)
    _ ≤ 2 * (3 * Cs * lam * c ^ (-(2 / 3) : ℝ) * (Nn2 * c ^ (1 / 3 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left hb13
        positivity
    _ = 6 * Cs * Nn2 * (lam * (c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ))) := by ring
    _ = 6 * Cs * Nn2 * k23 * c⁻¹ := by rw [hcc, hlc]; ring

lemma Icc_one_eq (K : ℕ) (hK : 1 ≤ K) : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- **Claim S2L, the linear moment in the coordinate `τ̂`.** -/
theorem tip_linear_momentOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (M : ℝ) (hM : 1 ≤ M) :
    ∃ Cl c1 : ℝ, 0 ≤ Cl ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ K : ℕ, 2 ≤ K → K ≤ Nsplit P c → c ≤ M * K →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
      |(tauHatOf D P c (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) -
          (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) -
          2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb)| ≤ Cl * c⁻¹ := by
  obtain ⟨Ct, c1t, hCt, hc1t, htip⟩ := tip_tauhatOf D P
  obtain ⟨Cs, c1s, hCs, hc1s, hcur⟩ := tauHatOf_curve_int D P
  obtain ⟨Cm, hCm⟩ := airyLinearMoment
  obtain ⟨c1d, hc1d, hmid⟩ := mid_pointOf D P hν
  obtain ⟨c1i, hc1i, hinv⟩ := tauHatInvOf_spec D P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  have hKd := P.Kδ_pos
  set Nn2 : ℝ := 2 * max 1 P.ν0 with hNn2
  have hNn2' : 1 ≤ Nn2 := by
    have : 1 ≤ max 1 P.ν0 := le_max_left _ _
    linarith
  have hNnν : P.ν0 ≤ max 1 P.ν0 := le_max_right _ _
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  have hk23p : 0 < k23 := Real.rpow_pos_of_pos hk _
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  refine ⟨|Cm| * M * k23 + Ct + 6 * Cs * Nn2 * k23, max (max (max c1t c1s) (max c1d c1i))
    (max c1l (max ((16 * P.Kδ) ^ 2 + 1) (20 / kTip))), by positivity, ?_, fun c hc K hK2 hKN hKc d hd => ?_⟩
  · exact hc1t.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcs⟩, hcd, hci⟩, hcl, hc4, hc20⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hkc20 : 20 ≤ kTip * c := by
    rw [div_le_iff₀ hk] at hc20; linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  have hKr : (K : ℝ) ≤ P.ν0 * c := by
    have h1 : (K : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hKN
    have h2 : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    linarith
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hb1 : (1 : ℝ) ≤ (K : ℝ) + 1 / 2 := by linarith
  have hbc : (K : ℝ) + 1 / 2 ≤ kTip / 4 * c := by nlinarith only [hKr, hν10, hkc20, hk, hc0]
  -- the first site
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
  have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
    rw [mul_div_assoc]; nlinarith
  have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
    rw [mul_div_assoc]; nlinarith
  have hchi1 : tauHatOf D P c (chi1Of D P c d) = lam c * (|airyZero 1| + d) / kappaComb :=
    (hinv c hci _ hs1 hs2).2.2
  -- the comb sites
  have hsites : ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) =
      lam c * ∑ k ∈ Finset.Icc 2 K, |airyZero k| / kappaComb := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk' => ?_
    obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk'
    have := (hmid c hcd k hk2 (hkK.trans hKN)).2.1
    rw [this, abs_airyZero_eq k (by omega)]
    field_simp
  -- the tip and the curve
  obtain ⟨-, hI⟩ := htip c hct
  obtain ⟨hIIcur, hcur'⟩ := hcur c hcs ((K : ℝ) + 1 / 2) hb1 hbc
  set I := ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y with hIdef
  set Jt := ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) with hJt
  set J := ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), (a - 1 / 4) ^ (2 / 3 : ℝ) with hJ
  -- the Airy moment
  have hAiry := hCm K (by omega)
  have hsplit : ∫ a in (1 / 4 : ℝ)..((K : ℝ) + 1 / 2), (a - 1 / 4) ^ (2 / 3 : ℝ) =
      9 / 20 * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) + J := by
    have hΦc : Continuous (fun a : ℝ => (a - 1 / 4) ^ (2 / 3 : ℝ)) :=
      (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
    rw [← int_phi_tip, hJ, intervalIntegral.integral_add_adjacent_intervals (hΦc.intervalIntegrable _ _)
      (hΦc.intervalIntegrable _ _)]
  rw [hsplit, Icc_one_eq K (by omega), Finset.sum_insert (by simp)] at hAiry
  set S2 := ∑ k ∈ Finset.Icc 2 K, |airyZero k| / kappaComb with hS2
  set MK := 2 * (|airyZero 1| / kappaComb + S2) - 2 * (9 / 20 * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) + J) with hMK
  have hMKb : |MK| ≤ Cm * (K : ℝ) ^ (-(1 / 3) : ℝ) := by
    exact hAiry
  -- the identity
  have hid : (tauHatOf D P c (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) - I - 2 * Jt) -
      (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb) =
      lam c * MK - (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) -
        2 * (Jt - lam c * J) := by
    rw [hchi1, hsites, hMK]
    field_simp
    ring
  rw [hid]
  -- bounds
  have e1 : |lam c * MK| ≤ |Cm| * M * k23 * c⁻¹ :=
    moment_err hlam0 hc0 hM (by linarith) hKc hMKb (lam_mul_cm13 hc0)
  have hKb : (K : ℝ) + 1 / 2 ≤ Nn2 * c := by
    have : P.ν0 * c ≤ max 1 P.ν0 * c := mul_le_mul_of_nonneg_right hNnν hc0.le
    have h2 : (1 : ℝ) / 2 ≤ max 1 P.ν0 * c := by
      have : (1 : ℝ) ≤ max 1 P.ν0 := le_max_left _ _
      nlinarith only [this, hc1']
    rw [hNn2]; linarith
  have e2 : 2 * |Jt - lam c * J| ≤ 6 * Cs * Nn2 * k23 * c⁻¹ :=
    curve_err hlam0 hc0 hCs hNn2' hb1 hKb hcur' (lam_mul_cm13 hc0)
  have h4 := add_le_add (add_le_add e1 hI) e2
  refine (abs_sub_sub_two_le _ _ _).trans ?_
  calc _ ≤ |Cm| * M * k23 * c⁻¹ + Ct * c⁻¹ + 6 * Cs * Nn2 * k23 * c⁻¹ := h4
    _ = _ := by ring

/-- **Claim S2L, the linear moment in the coordinate `τ̂`** (Virasoro specialisation). -/
theorem tip_linear_moment (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (M : ℝ) (hM : 1 ≤ M) :
    ∃ Cl c1 : ℝ, 0 ≤ Cl ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ K : ℕ, 2 ≤ K → K ≤ Nsplit P c → c ≤ M * K →
      ∀ d : ℝ, |d| ≤ 1 / 100 →
      |(tauHat P c (chi1 P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, tauHat P c (chiTilde P c k) -
          (∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * tauHat P c y) -
          2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHat P c (chiSh P c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb)| ≤ Cl * c⁻¹ := by
  obtain ⟨Cl, c1, hCl, hc1, h⟩ := tip_linear_momentOf virasoroOuterTipDatum P hν M hM
  obtain ⟨c1m, hc1m, hmid⟩ := mid_point P hν
  obtain ⟨c1i, hc1i, hinv⟩ := tauHatInv_spec P
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  refine ⟨Cl, max (max c1 c1m) (max c1i c1l), hCl, le_trans hc1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc K hK2 hKN hKc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcc, hcm⟩, hci, hcl⟩ := hc
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P hc0
  have h1 := h c hcc K hK2 hKN hKc d hd
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
  have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by rw [mul_div_assoc]; nlinarith
  have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by rw [mul_div_assoc]; nlinarith
  have hchi1_ge : xiStar ≤ chi1 P c d := by
    have hinv1 := (hinv c hci _ hs1 hs2).1
    have hC1 := c1K0_pos
    have : 0 < lam c / (4 * (1 + c1K0)) := by positivity
    change xiStar + lam c / (4 * (1 + c1K0)) < chi1 P c d at hinv1
    linarith
  have ht1 : tauHatOf virasoroOuterTipDatum P c (chi1Of virasoroOuterTipDatum P c d) = tauHat P c (chi1 P c d) := by
    rw [chi1Of_virasoro, tauHatOf_virasoro P c hchi1_ge]
  have hsum : ∑ k ∈ Finset.Icc 2 K, tauHatOf virasoroOuterTipDatum P c (chiTildeOf virasoroOuterTipDatum P c ↑k) =
      ∑ k ∈ Finset.Icc 2 K, tauHat P c (chiTilde P c ↑k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
    rw [hfun, tauHatOf_virasoro P c (hmid c hcm k hk2 (hkK.trans hKN)).1.le]
  have hint1 : ∫ y in Ioc xiStar (chiShOf virasoroOuterTipDatum.toOuterStripDatum P c 1),
        2 * deriv (McOf virasoroOuterTipDatum.toOuterStripDatum P c) y * tauHatOf virasoroOuterTipDatum P c y =
      ∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * tauHat P c y := by
    change ∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * tauHatOf virasoroOuterTipDatum P c y = _
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      change 2 * deriv (Mc P c) y * tauHatOf virasoroOuterTipDatum P c y = 2 * deriv (Mc P c) y * tauHat P c y
      rw [tauHatOf_virasoro P c hy.1.le]
  have hint2 : ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2),
        tauHatOf virasoroOuterTipDatum P c (chiShOf virasoroOuterTipDatum.toOuterStripDatum P c a) =
      ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHat P c (chiSh P c a) := by
    change ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf virasoroOuterTipDatum P c (chiSh P c a) = _
    exact intervalIntegral.integral_congr fun a _ =>
      tauHatOf_virasoro P c (chiShOf_ge_xiStar virasoroOuterStripDatum P hc0 a)
  rw [ht1, hsum, hint1, hint2] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tauHat_curve_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_curve_int

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tip_linear_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_linear_moment

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
