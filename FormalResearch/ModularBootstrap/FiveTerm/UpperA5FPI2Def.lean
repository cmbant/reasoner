module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTDecomp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical

/-! # A5 defect: the `I2` density against the slit tail `T'_q`

For `x` in the tip region (`ξ_* < x`, `x - ξ_* < r`) with `τ(x) = (λ/κ) w`, `x' = (λ/κ)/τ'(x)`, the density `k Φ w^{-1/2}`
with `Φ = pw(x) C_pre(x) c^{1/3} x'` differs from `T'_q` by at most `(ρ(1+C δ') + C δ') T'_q` where `ρ` bounds
`|windowCardyRelative|` and `C δ'` is the E4 tip clause.  `T'_q ≤ 4 p₁ y'(w)` integrates to at most `4 p₁`.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def

open UpperDesign UpperA5Slit UpperA5Density UpperA5BandMean UpperA5FPTDecomp UpperA5WindowDensity UpperA5WindowCardy
  UpperA5WindowPhysical UpperA5FPGfin UpperE3 FormalResearch.ModularBootstrap FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb OuterStrip

theorem kGfin_eq : kGfin = 2 ^ (-(1 / 3) : ℝ) * √π := by
  unfold kGfin
  rw [← Real.rpow_mul (by norm_num), show (2 / 3 : ℝ) * (-(1 / 2)) = -(1 / 3) by norm_num]
  ring

theorem Tq_nonneg {c y x' : ℝ} (hc : 0 < c) (hy : 0 < y) (hy1 : y < 1) (hx' : 0 ≤ x') : 0 ≤ Tq c y x' := by
  unfold Tq slitBandScale qSlit slitJacobian
  have h1 : 0 < 1 - y ^ 2 := by nlinarith only [hy, hy1]
  have := cStar_pos
  have := alphaC_pos
  positivity

/-- Nonnegativity of `windowCardyDensityOf D` on `c > 0`, `x > 0` (`cts:upper-vac`, `ctu:V-exp`). -/
theorem wCDOf_nonneg (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 ≤ windowCardyDensityOf D c x := by
  have hF := FcOf_pos D hc
  have hQ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * x))) := UpperA5WindowCardy.nullPoly_exp_pos D.prob hx
  have hS : 0 ≤ Real.sqrt (2 * π * (c * Lfun x)) := Real.sqrt_nonneg _
  unfold windowCardyDensityOf
  positivity

theorem wCD_nonneg {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : 0 ≤ windowCardyDensity c x := by
  rw [← windowCardyDensityOf_virasoro]
  exact wCDOf_nonneg virasoroUpperDatum hc hx

/-- **General-weight pointwise `I2` defect** in the tip region (`cts:upper-vac`, `ctu:upper-transfer`),
comparing against the weight-free slit tail `Tq`. -/
theorem i2_pointwiseOf (D : UpperDatum) :
    ∃ r : ℝ, 0 < r ∧ ∀ {c x w ρ Cδ Cpre : ℝ}, 0 < c → xiStar < x → x - xiStar < r → 0 < w →
      langerTau x = lam c / kappaComb * w → |windowCardyRelativeOf D c x| ≤ ρ →
      |Cpre - windowCpreLimitOf D x| ≤ Cδ * |windowCpreLimitOf D x| → 0 ≤ Cδ →
      |kGfin * (windowPhysicalWeightOf D c x * Cpre * c ^ (1 / 3 : ℝ) *
          (lam c / kappaComb * (deriv langerTau x)⁻¹)) * w ^ (-(1 / 2) : ℝ) -
        Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹)| ≤
        (ρ * (1 + Cδ) + Cδ) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) := by
  obtain ⟨r, hr, hslit⟩ := window_transform_slit_densityOf D
  refine ⟨r, hr, ?_⟩
  intro c x w ρ Cδ Cpre hc hx hxr hw hτ hrel hC hCδ
  have hxp := xiStar_pos.trans hx
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hT' : 0 < deriv langerTau x := deriv_langerTau_pos hxp
  have hx'0 : 0 ≤ lam c / kappaComb * (deriv langerTau x)⁻¹ := by positivity
  set x' := lam c / kappaComb * (deriv langerTau x)⁻¹ with hx'
  have hκτ : kappaComb * (langerTau x / lam c) = w := by rw [hτ]; field_simp
  have hs := hslit hc hx hxr
  rw [hκτ] at hs
  have hy := UpperE1.yOfX_mem hx
  have hTq : Tq c (yOfX x) x' = windowCardyDensityOf D c x * (windowCpreLimitOf D x * c ^ (1 / 3 : ℝ) *
      (2 ^ (-(1 / 3) : ℝ) * √π * w ^ (-(1 / 2) : ℝ))) * x' := by
    rw [hs]; unfold Tq slitBandScale; ring
  set N : ℝ := windowCardyDensityOf D c x * c ^ (1 / 3 : ℝ) * kGfin * w ^ (-(1 / 2) : ℝ) * x' with hN
  have hN0 : 0 ≤ N := by
    have := wCDOf_nonneg D hc hxp
    have := kGfin_nonneg
    have : 0 ≤ w ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hw.le _
    have : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc.le _
    rw [hN]; positivity
  have hTqN : Tq c (yOfX x) x' = N * windowCpreLimitOf D x := by
    rw [hTq, hN, kGfin_eq]; ring
  have hTq0 : 0 ≤ Tq c (yOfX x) x' := Tq_nonneg hc hy.1 hy.2 hx'0
  have hlhs : kGfin * (windowPhysicalWeightOf D c x * Cpre * c ^ (1 / 3 : ℝ) * x') * w ^ (-(1 / 2) : ℝ) =
      N * ((1 + windowCardyRelativeOf D c x) * Cpre) := by
    unfold windowPhysicalWeightOf; rw [hN]; ring
  rw [hlhs, hTqN]
  have hCpre : |Cpre| ≤ |windowCpreLimitOf D x| * (1 + Cδ) := by
    have := abs_sub_abs_le_abs_sub Cpre (windowCpreLimitOf D x)
    nlinarith only [this, hC]
  have h1 : |(1 + windowCardyRelativeOf D c x) * Cpre - windowCpreLimitOf D x| ≤
      (ρ * (1 + Cδ) + Cδ) * |windowCpreLimitOf D x| := by
    have e : (1 + windowCardyRelativeOf D c x) * Cpre - windowCpreLimitOf D x =
        windowCardyRelativeOf D c x * Cpre + (Cpre - windowCpreLimitOf D x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h2 : |windowCardyRelativeOf D c x| * |Cpre| ≤ ρ * (|windowCpreLimitOf D x| * (1 + Cδ)) :=
      mul_le_mul hrel hCpre (abs_nonneg _) ((abs_nonneg _).trans hrel)
    nlinarith only [h2, hC]
  have e2 : N * ((1 + windowCardyRelativeOf D c x) * Cpre) - N * windowCpreLimitOf D x =
      N * ((1 + windowCardyRelativeOf D c x) * Cpre - windowCpreLimitOf D x) := by ring
  rw [e2, abs_mul, abs_of_nonneg hN0]
  calc N * |(1 + windowCardyRelativeOf D c x) * Cpre - windowCpreLimitOf D x|
      ≤ N * ((ρ * (1 + Cδ) + Cδ) * |windowCpreLimitOf D x|) := mul_le_mul_of_nonneg_left h1 hN0
    _ = (ρ * (1 + Cδ) + Cδ) * (N * |windowCpreLimitOf D x|) := by ring
    _ = (ρ * (1 + Cδ) + Cδ) * |N * windowCpreLimitOf D x| := by rw [abs_mul, abs_of_nonneg hN0]
    _ = _ := by
      rw [← hTqN, abs_of_nonneg hTq0]

/-- **Pointwise `I2` defect** in the tip region. -/
theorem i2_pointwise : ∃ r : ℝ, 0 < r ∧ ∀ {c x w ρ Cδ Cpre : ℝ}, 0 < c → xiStar < x → x - xiStar < r → 0 < w →
    langerTau x = lam c / kappaComb * w → |windowCardyRelative c x| ≤ ρ →
    |Cpre - windowCpreLimit x| ≤ Cδ * |windowCpreLimit x| → 0 ≤ Cδ →
    |kGfin * (windowPhysicalWeight c x * Cpre * c ^ (1 / 3 : ℝ) * (lam c / kappaComb * (deriv langerTau x)⁻¹)) *
        w ^ (-(1 / 2) : ℝ) - Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹)| ≤
      (ρ * (1 + Cδ) + Cδ) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) := by
  simpa only [windowPhysicalWeightOf_virasoro, windowCardyRelativeOf_virasoro,
    windowCpreLimitOf_virasoro] using i2_pointwiseOf virasoroUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def.i2_pointwiseOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i2_pointwiseOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def.i2_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i2_pointwise

theorem Tq_le {c y x' : ℝ} (hc : 0 < c) (hy : 0 < y) (hy1 : y < 1) (hx' : 0 ≤ x') :
    Tq c y x' ≤ 4 * slitBandScale c * (slitJacobian y * x') := by
  have h1 : 0 < 1 - y ^ 2 := by nlinarith only [hy, hy1]
  have hJ : 0 ≤ slitJacobian y := by
    unfold slitJacobian; positivity
  have hs : 0 ≤ slitBandScale c := by
    unfold slitBandScale; have := cStar_pos; have := alphaC_pos; positivity
  have hq : (1 - y ^ 2) * qSlit y / y ^ 2 ≤ 4 := by
    unfold qSlit
    rw [show (1 - y ^ 2) * (4 * y ^ 2 / (1 + y ^ 2) ^ 2) / y ^ 2 = 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 by
      field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg y, h1]
  unfold Tq
  have h2 : (1 - y ^ 2) * qSlit y / y ^ 2 * slitJacobian y ≤ 4 * slitJacobian y :=
    mul_le_mul_of_nonneg_right hq hJ
  calc slitBandScale c * ((1 - y ^ 2) * qSlit y / y ^ 2 * slitJacobian y) * x'
      ≤ slitBandScale c * (4 * slitJacobian y) * x' := by gcongr
    _ = _ := by ring

/-- `T'_q` is integrable and its integral is at most `4 p₁` (`p₁ = slitBandScale c`): it is dominated by `4 p₁ y'(w)`. -/
theorem Tq_int {c : ℝ} (hc : 0 < c) {xf x' : ℝ → ℝ} {W : ℝ} (hW : 0 < W) (hxc : ContinuousOn xf (Icc 0 W))
    (hx : ∀ w ∈ Ioc 0 W, HasDerivAt xf (x' w) w) (hxi : ∀ w ∈ Ioc 0 W, xiStar < xf w)
    (hx'0 : ∀ w ∈ Ioc 0 W, 0 ≤ x' w) (hx'c : ContinuousOn x' (Ioc 0 W)) (h0 : xf 0 = xiStar) :
    IntervalIntegrable (fun w => Tq c (yOfX (xf w)) (x' w)) MeasureTheory.volume 0 W ∧
      ∫ w in (0 : ℝ)..W, Tq c (yOfX (xf w)) (x' w) ≤ 4 * slitBandScale c := by
  set g : ℝ → ℝ := fun w => yOfX (xf w) with hg
  set g' : ℝ → ℝ := fun w => slitJacobian (yOfX (xf w)) * x' w with hg'
  have hgc : ContinuousOn g (Icc 0 W) := UpperE7.continuous_yOfX.comp_continuousOn hxc
  have hgd : ∀ w ∈ Ioo 0 W, HasDerivAt g (g' w) w := fun w hw =>
    (hasDerivAt_yOfX_a5 (hxi w (Ioo_subset_Ioc_self hw))).comp w (hx w (Ioo_subset_Ioc_self hw))
  have hy : ∀ w ∈ Ioc 0 W, 0 < yOfX (xf w) ∧ yOfX (xf w) < 1 := fun w hw => UpperE1.yOfX_mem (hxi w hw)
  have hg'0 : ∀ w ∈ Ioo 0 W, 0 ≤ g' w := by
    intro w hw
    have := hy w (Ioo_subset_Ioc_self hw)
    have h1 : 0 ≤ slitJacobian (yOfX (xf w)) := by
      have h2 : 0 < 1 - yOfX (xf w) ^ 2 := by nlinarith only [this.1, this.2]
      unfold slitJacobian; have := this.1; positivity
    exact mul_nonneg h1 (hx'0 w (Ioo_subset_Ioc_self hw))
  have hgi : IntervalIntegrable g' MeasureTheory.volume 0 W := by
    have := integrableOn_deriv_of_nonneg hgc hgd hg'0
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hW.le).2 this
  have hs : 0 ≤ slitBandScale c := by
    unfold slitBandScale; have := cStar_pos; have := alphaC_pos; positivity
  have hTc : ContinuousOn (fun w => Tq c (yOfX (xf w)) (x' w)) (Ioc 0 W) := by
    have hy' : ContinuousOn (fun w => yOfX (xf w)) (Ioc 0 W) := hgc.mono Ioc_subset_Icc_self
    refine ContinuousOn.mul (continuousOn_const.mul ?_) hx'c
    unfold qSlit slitJacobian
    refine ContinuousOn.mul (ContinuousOn.div ?_ (hy'.pow 2) fun w hw => (pow_pos (hy w hw).1 2).ne') ?_
    · refine ContinuousOn.mul (continuousOn_const.sub (hy'.pow 2)) ?_
      exact ContinuousOn.div (continuousOn_const.mul (hy'.pow 2)) ((continuousOn_const.add (hy'.pow 2)).pow 2)
        fun w hw => by have := (hy w hw).1; positivity
    · refine ContinuousOn.div ?_ (continuousOn_const.mul hy') fun w hw => by have := (hy w hw).1; positivity
      exact (continuousOn_const.mul (continuousOn_const.sub (hy'.pow 2))).mul
        (((continuousOn_const.add (continuousOn_const.mul (hy'.pow 2))).add (hy'.pow 4)).sqrt)
  have hdom : ∀ w ∈ Ioc 0 W, Tq c (yOfX (xf w)) (x' w) ≤ 4 * slitBandScale c * g' w := fun w hw =>
    Tq_le hc (hy w hw).1 (hy w hw).2 (hx'0 w hw)
  have hint : IntervalIntegrable (fun w => Tq c (yOfX (xf w)) (x' w)) MeasureTheory.volume 0 W := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hW.le]
    refine MeasureTheory.Integrable.mono' (g := fun w => 4 * slitBandScale c * g' w)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hW.le).1 (hgi.const_mul _)) ?_ ?_
    · exact hTc.aestronglyMeasurable measurableSet_Ioc
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun w hw => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Tq_nonneg hc (hy w hw).1 (hy w hw).2 (hx'0 w hw))]
      exact hdom w hw
  refine ⟨hint, ?_⟩
  have hle : ∫ w in (0 : ℝ)..W, Tq c (yOfX (xf w)) (x' w) ≤ ∫ w in (0 : ℝ)..W, 4 * slitBandScale c * g' w := by
    refine intervalIntegral.integral_mono_on hW.le hint (hgi.const_mul _) fun w hw => ?_
    rcases eq_or_lt_of_le hw.1 with h | h
    · subst h
      simp only [hg', h0, yOfX_xiStar, Tq, qSlit, slitJacobian]
      simp
    · exact hdom w ⟨h, hw.2⟩
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW.le hgc hgd hgi]
  have h0' : g 0 = 0 := by simp only [hg, h0, yOfX_xiStar]
  have hW1 : g W < 1 := (hy W ⟨hW, le_rfl⟩).2
  rw [h0']
  nlinarith only [hW1, hs]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def.Tq_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Tq_int

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def
