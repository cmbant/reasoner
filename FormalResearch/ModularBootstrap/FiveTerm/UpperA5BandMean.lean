module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Density
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Ibp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Mc

/-!
# C14: undetuned band mean and the oscillatory integral
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandMean

open UpperDesign UpperA5Slit UpperA5Density UpperE3 OuterStrip FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Comb

/-- The normalized mean-density prefactor before integrating in the slit coordinate. -/
noncomputable def slitBandScale (c : ℝ) : ℝ := c ^ (-(1 / 3) : ℝ) / cStar * alphaC

/-- The slit amplitude after multiplication by the Jacobian `dy/dx`. -/
noncomputable def slitBandDensity (y : ℝ) : ℝ := (1 - y ^ 2) / y ^ 2 * slitJacobian y

/-- The amplitude of the cosine in the undetuned comb. -/
noncomputable def slitOscDensity (c x : ℝ) : ℝ :=
  slitBandDensity (yOfX x) * (1 + epsTip c x)

/-- The geometric factor and the mean height in the undetuned comb. -/
noncomputable def slitMeanDensity (c x : ℝ) : ℝ :=
  slitOscDensity c x + slitBandDensity (yOfX x) * qSlit (yOfX x)

private theorem slitBandDensity_smooth : ContDiffOn ℝ 1 slitBandDensity (Ioi 0) := by
  have hrad : ContDiff ℝ 1 (fun y : ℝ => 1 + 6 * y ^ 2 + y ^ 4) := by fun_prop
  have hs : ContDiffOn ℝ 1 (fun y : ℝ => √(1 + 6 * y ^ 2 + y ^ 4)) (Ioi 0) :=
    hrad.contDiffOn.sqrt fun y _ => by positivity
  have hnum : ContDiff ℝ 1 (fun y : ℝ => π * (1 - y ^ 2)) := by fun_prop
  have hden : ContDiff ℝ 1 (fun y : ℝ => 4 * √2 * y) := by fun_prop
  have hj : ContDiffOn ℝ 1 slitJacobian (Ioi 0) :=
    (hnum.contDiffOn.mul hs).div hden.contDiffOn fun y (hy : 0 < y) => by positivity
  have hn : ContDiff ℝ 1 (fun y : ℝ => 1 - y ^ 2) := by fun_prop
  have hd : ContDiff ℝ 1 (fun y : ℝ => y ^ 2) := by fun_prop
  exact (hn.contDiffOn.div hd.contDiffOn fun y (hy : 0 < y) => pow_ne_zero _ hy.ne').mul hj

private theorem slitDipole_smooth :
    ContDiffOn ℝ 1 (fun y : ℝ => 1 / y ^ 2 - y ^ 2) (Ioi 0) := by
  have hd : ContDiff ℝ 1 (fun y : ℝ => y ^ 2) := by fun_prop
  exact (contDiffOn_const.div hd.contDiffOn fun y (hy : 0 < y) => pow_ne_zero _ hy.ne').sub hd.contDiffOn

theorem c14_band_density_bounds {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : ℝ, 1 ≤ c → ∀ x : ℝ, xiStar + r ≤ x →
      0 ≤ slitBandDensity (yOfX x) ∧
      slitBandDensity (yOfX x) ≤ B * Real.exp (-(π * x)) ∧
      |slitOscDensity c x| ≤ B * Real.exp (-(π * x)) ∧
      |deriv (slitOscDensity c) x| ≤ B * Real.exp (-(π * x)) := by
  obtain ⟨B₀, hB₀, hdec₀⟩ := band_profile_decay hr slitBandDensity_smooth (by
    unfold slitBandDensity
    norm_num)
  let f : ℝ → ℝ := fun y => slitBandDensity y * (1 / y ^ 2 - y ^ 2)
  have hf : ContDiffOn ℝ 1 f (Ioi 0) := slitBandDensity_smooth.mul slitDipole_smooth
  obtain ⟨B₁, hB₁, hdec₁⟩ := band_profile_decay hr hf (by unfold f; norm_num)
  let K : ℝ := |airyZero 1| / betaTip * (π / (2 * √2))
  have hK : 0 ≤ K := by unfold K; have := betaTip_pos; positivity
  refine ⟨B₀ + K * B₁, by positivity, fun c hc x hx => ?_⟩
  let k : ℝ := |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2))
  have hcp : 0 < c := zero_lt_one.trans_le hc
  have hk : 0 ≤ k := by unfold k; have := betaTip_pos; positivity
  have hkK : k ≤ K := by
    have hpow := Real.one_le_rpow hc (by norm_num : 0 ≤ (2 / 3 : ℝ))
    unfold k K
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (abs_nonneg _) betaTip_pos (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow betaTip_pos.le))
      (by positivity)
  have hxt (z : ℝ) (hz : xiStar + r ≤ z) : xiStar < z := (lt_add_of_pos_right xiStar hr).trans_le hz
  have hpos : 0 ≤ slitBandDensity (yOfX x) := by
    obtain ⟨hy₀, hy₁⟩ := UpperE1.yOfX_mem (hxt x hx)
    have hgap : 0 ≤ 1 - yOfX x ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hy₁.le hy₀.le, hy₁]
    unfold slitBandDensity slitJacobian
    exact mul_nonneg (div_nonneg hgap (sq_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hgap) (Real.sqrt_nonneg _)) (by positivity))
  have hdecomp : ∀ z : ℝ,
      slitOscDensity c z = slitBandDensity (yOfX z) + k * f (yOfX z) := by
    intro z
    rw [slitOscDensity, ← slitTipFactor_eq_epsTip]
    unfold slitTipFactor k f
    ring
  have hd₀ (z : ℝ) (hz : xiStar < z) : DifferentiableAt ℝ (fun u => slitBandDensity (yOfX u)) z :=
    ((slitBandDensity_smooth.differentiableOn (by norm_num) _ (UpperE1.yOfX_mem hz).1).differentiableAt
      (Ioi_mem_nhds (UpperE1.yOfX_mem hz).1)).comp z (hasDerivAt_yOfX_a5 hz).differentiableAt
  have hd₁ : DifferentiableAt ℝ (fun u => f (yOfX u)) x :=
    ((hf.differentiableOn (by norm_num) _ (UpperE1.yOfX_mem (hxt x hx)).1).differentiableAt
      (Ioi_mem_nhds (UpperE1.yOfX_mem (hxt x hx)).1)).comp x (hasDerivAt_yOfX_a5 (hxt x hx)).differentiableAt
  have hbound {a b : ℝ} (ha : |a| ≤ B₀ * Real.exp (-(π * x))) (hb : |b| ≤ B₁ * Real.exp (-(π * x))) :
      |a + k * b| ≤ (B₀ + K * B₁) * Real.exp (-(π * x)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hk, add_mul, mul_assoc K B₁]
    exact add_le_add ha (mul_le_mul hkK hb (abs_nonneg _) hK)
  refine ⟨hpos, ?_, ?_, ?_⟩
  · rw [← abs_of_nonneg hpos]
    exact (hdec₀ x hx).1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.exp_pos _).le)
  · rw [hdecomp]
    exact hbound (hdec₀ x hx).1 (hdec₁ x hx).1
  · have hd := (hd₀ x (hxt x hx)).hasDerivAt.add (hd₁.hasDerivAt.const_mul k)
    have hd' : HasDerivAt (fun z => slitBandDensity (yOfX z) + k * f (yOfX z)) _ x := hd
    rw [funext hdecomp, hd'.deriv]
    exact hbound (hdec₀ x hx).2 (hdec₁ x hx).2

theorem slitMeanDensity_continuousOn (c : ℝ) :
    ContinuousOn (slitMeanDensity c) (Ioi xiStar) := by
  have hy : ContinuousOn yOfX (Ioi xiStar) := fun x hx =>
    (hasDerivAt_yOfX_a5 hx).continuousAt.continuousWithinAt
  have hyMap : MapsTo yOfX (Ioi xiStar) (Ioi (0 : ℝ)) := fun x hx => (UpperE1.yOfX_mem hx).1
  have hb := slitBandDensity_smooth.continuousOn.comp hy hyMap
  have ht : ContinuousOn (epsTip c) (Ioi xiStar) := by
    rw [show epsTip c = fun x => slitTipFactor c (yOfX x) from
      funext fun x => (slitTipFactor_eq_epsTip c x).symm]
    exact (slitDipole_smooth.continuousOn.const_mul _).comp hy hyMap
  have hq : Continuous qSlit := by
    unfold qSlit
    exact (continuous_const.mul (continuous_id.pow 2)).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun y => show ((1 : ℝ) + y ^ 2) ^ 2 ≠ 0 by positivity)
  unfold slitMeanDensity slitOscDensity
  exact (hb.mul (continuousOn_const.add ht)).add (hb.mul (hq.comp_continuousOn hy))

/-- The mean band density integrates to the negative of the slit primitives evaluated at the split. -/
theorem c14_band_mean_Ioi {c r s : ℝ} (hc : 1 ≤ c) (hr : 0 < r) (hs : xiStar + r ≤ s) :
    (∫ x in Ioi s, slitBandScale c * slitMeanDensity c x) = -slitVacuumMain c (yOfX s) := by
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hscale : 0 ≤ slitBandScale c := by unfold slitBandScale; have := cStar_pos; have := alphaC_pos; positivity
  have hxpos : ∀ x ∈ Ici s, xiStar < x := fun x hx => (lt_add_of_pos_right xiStar hr).trans_le (hs.trans hx)
  have hder : ∀ x ∈ Ici s,
      HasDerivAt (fun z => slitVacuumMain c (yOfX z)) (slitBandScale c * slitMeanDensity c x) x := by
    intro x hx
    let y := yOfX x
    have hy : 0 < y := (UpperE1.yOfX_mem (hxpos x hx)).1
    have h₁ := (hasDerivAt_bandRegularPrimitive hy).const_mul (slitBandScale c)
    have h₂ := (hasDerivAt_bandTipPrimitive hy).const_mul (3 * |airyZero 1| / (16 * c))
    refine ((h₁.add h₂).comp x (hasDerivAt_yOfX_a5 (hxpos x hx))).congr_deriv ?_
    unfold slitMeanDensity slitOscDensity slitBandDensity
    rw [← slitTipFactor_eq_epsTip, ← slit_tip_coefficient hc₀]
    unfold slitTipFactor slitBandScale
    rw [show yOfX x = y from rfl]
    field_simp [hy.ne']
    ring
  have hlim : Tendsto (fun z => slitVacuumMain c (yOfX z)) atTop (𝓝 0) := by
    have h₁ := ((hasDerivAt_bandRegularPrimitive (y := 1) one_pos).continuousAt.tendsto.comp
      tendsto_yOfX_one).const_mul (slitBandScale c)
    have h₂ := ((hasDerivAt_bandTipPrimitive (y := 1) one_pos).continuousAt.tendsto.comp
      tendsto_yOfX_one).const_mul (3 * |airyZero 1| / (16 * c))
    have hzero : slitVacuumMain c 1 = 0 := by
      unfold slitVacuumMain bandRegularPrimitive bandTipPrimitive
      norm_num
    rw [← hzero]
    exact h₁.add h₂
  obtain ⟨B, hB, hdec⟩ := c14_band_density_bounds hr
  have hi : IntegrableOn (fun x => slitBandScale c * slitMeanDensity c x) (Ioi s) := by
    refine ((integrableOn_exp_mul_Ioi (a := -π) (neg_neg_of_pos Real.pi_pos) s).const_mul
      (slitBandScale c * (2 * B))).mono' ?_ ?_
    · exact ((slitMeanDensity_continuousOn c).mono
        (fun x (hx : x ∈ Ioi s) => hxpos x hx.le)).const_mul _ |>.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨hA₀, hA, hosc, -⟩ := hdec c hc x (hs.trans hx.le)
      obtain ⟨hy₀, hy₁⟩ := UpperE1.yOfX_mem (hxpos x hx.le)
      have hq₀ : 0 ≤ qSlit (yOfX x) := (sq_nonneg _).trans (qSlit_bounds hy₀ hy₁).1
      have hq := (qSlit_bounds hy₀ hy₁).2.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hscale, neg_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hscale
      unfold slitMeanDensity
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hA₀, abs_of_nonneg hq₀]
      have hm := mul_le_mul hA hq hq₀ (by positivity : 0 ≤ B * Real.exp (-(π * x)))
      linarith only [hm, hosc]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hi hlim, zero_sub]

theorem slitOscDensity_differentiableAt (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    DifferentiableAt ℝ (slitOscDensity c) x := by
  have hy := (UpperE1.yOfX_mem hx).1
  have hf := (slitBandDensity_smooth.differentiableOn (by norm_num) _ hy).differentiableAt (Ioi_mem_nhds hy)
  have ht := (slitDipole_smooth.differentiableOn (by norm_num) _ hy).differentiableAt (Ioi_mem_nhds hy)
  have hd := (hasDerivAt_yOfX_a5 hx).differentiableAt
  unfold slitOscDensity
  rw [show epsTip c = fun x => slitTipFactor c (yOfX x) from
      funext fun x => (slitTipFactor_eq_epsTip c x).symm]
  exact (hf.comp x hd).mul (((hasDerivAt_const x (1 : ℝ)).differentiableAt.add ((ht.const_mul _).comp x hd)))

/-- General-weight oscillatory band integral bound (`cts:upper-vac`, `ctu:upper-transfer`):
one integration by parts against `McOf D`, using the two ray derivative bounds from `E1Of`. -/
theorem c14_band_phase_boundOf (D : OuterStripDatum) {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : CutoffParams) (c s : ℝ), 1 ≤ c → xiStar + r ≤ s →
      (∀ x : ℝ, s ≤ x →
        C⁻¹ * (c * (1 + x)) ≤ deriv (UpperE1.McOf D P c) x ∧
        |deriv (deriv (UpperE1.McOf D P c)) x| ≤ C * c) →
      |∫ x in Ioi s, slitOscDensity c x * Real.cos (2 * π * UpperE1.McOf D P c x + π / 2)| ≤ K / c := by
  obtain ⟨B, hB, hdec⟩ := c14_band_density_bounds hr
  let J := B / π
  let κ₀ := 2 * π / C
  let Λ₀ := 2 * π * C
  have hCp := zero_lt_one.trans_le hC
  have hκ₀ : 0 < κ₀ := by unfold κ₀; positivity
  have hΛ₀ : 0 ≤ Λ₀ := by unfold Λ₀; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨(B + J) / κ₀ + Λ₀ / κ₀ ^ 2 * J, by positivity, fun P c s hc hs hphase => ?_⟩
  have hcp : 0 < c := zero_lt_one.trans_le hc
  have hsx : 0 < s := xiStar_pos.trans_le ((le_add_of_nonneg_right hr.le).trans hs)
  let G : ℝ → ℝ := fun x => B * Real.exp (-(π * x))
  let Ω : ℝ → ℝ := fun x => 2 * π * UpperE1.McOf D P c x + π / 2
  let Ω₁ := fun x => 2 * π * deriv (UpperE1.McOf D P c) x
  let Ω₂ := fun x => 2 * π * deriv (deriv (UpperE1.McOf D P c)) x
  let f : ℝ → ℂ := fun x => (slitOscDensity c x : ℂ)
  let f' : ℝ → ℂ := fun x => ((deriv (slitOscDensity c) x : ℝ) : ℂ)
  have hxpos (x : ℝ) (hx : x ∈ Ici s) : xiStar < x :=
    (lt_add_of_pos_right xiStar hr).trans_le (hs.trans hx)
  have hf : ∀ x ∈ Ici s, HasDerivAt f (f' x) x := fun x hx =>
    (slitOscDensity_differentiableAt c (hxpos x hx)).hasDerivAt.ofReal_comp
  have hΩ : ∀ x ∈ Ici s, HasDerivAt Ω (Ω₁ x) x := fun x hx =>
    (((UpperE1.hasDerivAt_McOf D P c (hxpos x hx)).differentiableAt.hasDerivAt).const_mul _).add_const _
  have hΩ₁ : ∀ x ∈ Ici s, HasDerivAt Ω₁ (Ω₂ x) x := fun x hx =>
    ((UpperE1.hasDerivAt_deriv_McOf D P c (hxpos x hx)).differentiableAt.hasDerivAt).const_mul _
  have hlo : ∀ x ∈ Ici s, κ₀ * c ≤ Ω₁ x := by
    intro x hx
    have hcx : 0 ≤ x := (xiStar_pos.trans (hxpos x hx)).le
    have hh := mul_le_mul_of_nonneg_left (hphase x hx).1 (show 0 ≤ 2 * π by positivity)
    have hh' := mul_nonneg (show 0 ≤ 2 * π / C * c by positivity) hcx
    unfold κ₀ Ω₁
    rw [div_eq_mul_inv] at hh' ⊢
    linarith only [hh, hh']
  have hhi : ∀ x ∈ Ici s, |Ω₂ x| ≤ Λ₀ * c := by
    intro x hx
    unfold Ω₂ Λ₀
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π)]
    calc (2 * π) * |deriv (deriv (UpperE1.McOf D P c)) x| ≤ (2 * π) * (C * c) :=
      mul_le_mul_of_nonneg_left (hphase x hx).2 (by positivity)
      _ = _ := by ring
  have hG : IntegrableOn G (Ioi s) := by
    simpa only [G, neg_mul, IntegrableOn] using
      (integrableOn_exp_mul_Ioi (a := -π) (neg_neg_of_pos Real.pi_pos) s).const_mul B
  have hG₀ : Tendsto G atTop (𝓝 0) := by
    have hg := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop Real.pi_pos))
    simpa only [G, Function.comp_apply, id_eq, mul_zero] using hg.const_mul B
  have hGbd : ∀ x ∈ Ici s, ‖f x‖ ≤ G x := fun x hx => by
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    exact (hdec c hc x (hs.trans hx)).2.2.1
  have hGbd' : ∀ x ∈ Ici s, ‖f' x‖ ≤ G x := fun x hx => by
    simp only [f', Complex.norm_real, Real.norm_eq_abs]
    exact (hdec c hc x (hs.trans hx)).2.2.2
  have hosc := ibp_osc (mul_pos hκ₀ hcp) hf hΩ hΩ₁ hlo hhi hGbd hGbd' hG hG hG₀
  let L : ℝ → ℂ := fun x => f x * Complex.exp (Complex.I * (Ω x : ℂ))
  have hi : IntegrableOn L (Ioi s) := by
    refine hG.mono' ?_ ?_
    · have hcf : ContinuousOn f (Ici s) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
      have hcL : ContinuousOn L (Ici s) := hcf.mul
          (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (fun x hx => (hΩ x hx).continuousAt.continuousWithinAt))))
      exact (hcL.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [L, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact hGbd x hx.le
  have heq : ∀ x : ℝ, (L x).re = slitOscDensity c x * Real.cos (Ω x) := by
    intro x
    simp only [L, f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      mul_zero, sub_zero, zero_add, Real.exp_zero]
  have hG₁ : G s ≤ B := by
    unfold G
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hsx.le))) hB
  have hint : (∫ x in Ioi s, G x) ≤ J := by
    unfold G J
    simp only [integral_const_mul, ← neg_mul, integral_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos)]
    have hh : Real.exp (-π * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg Real.pi_pos.le hsx.le])
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ B / π by positivity)
    rw [show B * (-Real.exp (-π * s) / -π) = B / π * Real.exp (-π * s) by ring]
    simpa only [mul_one] using h
  change |∫ x in Ioi s, slitOscDensity c x * Real.cos (Ω x)| ≤ _
  rw [← (show (∫ x in Ioi s, (L x).re) = _ from setIntegral_congr_fun measurableSet_Ioi (fun x _ => heq x))]
  change |∫ x in Ioi s, RCLike.re (L x)| ≤ _
  rw [integral_re hi]
  refine (Complex.abs_re_le_norm _).trans (hosc.trans ?_)
  have h₁ := div_le_div_of_nonneg_right hG₁ (mul_pos hκ₀ hcp).le
  have h₂ := div_le_div_of_nonneg_right hint (mul_pos hκ₀ hcp).le
  have h₃ := mul_le_mul_of_nonneg_left hint
    (show 0 ≤ Λ₀ * c / (κ₀ * c) ^ 2 by positivity)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  field_simp [hκ₀.ne', hcp.ne']

/-- One integration by parts, with the two ray bounds from E1. -/
theorem c14_band_phase_bound {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : CutoffParams) (c s : ℝ), 1 ≤ c → xiStar + r ≤ s →
      (∀ x : ℝ, s ≤ x →
        C⁻¹ * (c * (1 + x)) ≤ deriv (Mc P c) x ∧
        |deriv (deriv (Mc P c)) x| ≤ C * c) →
      |∫ x in Ioi s, slitOscDensity c x * Real.cos (2 * π * Mc P c x + π / 2)| ≤ K / c :=
  c14_band_phase_boundOf virasoroOuterStripDatum hr hC

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandMean.c14_band_density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_density_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandMean.c14_band_mean_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_mean_Ioi

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandMean.c14_band_phase_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_phase_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandMean.c14_band_phase_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_phase_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandMean
