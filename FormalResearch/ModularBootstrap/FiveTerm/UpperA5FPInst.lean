module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatchData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTLaurent
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacroBound

/-! # A5 defect: the `fp_matching` instance on the chart `x(w)`

For the chart `x(w) = G(s w)` (`s = λ/κ`), a continuous density `Φ` with `|k Φ w^{-1/2} - T'_q| ≤ η T'_q` on `(0,W]`, and `W ≥ 1`,
`s' W ≤ τ₁`: there is a `C²` amplitude `Au` equal to the comb weight on `(0,W]` with
`|FP(Au, W) + ∫_0^W k Φ w^{-1/2} - T(W)| ≤` (the macro defect integral) `+ 4 η p₁ +` (the two boundary corrections), `T(W) = slitVacuumMain c (y(x(W)))`.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPInst

open FiveTerm.UpperDesign UpperA5Slit UpperA5Density UpperA5BandMean UpperA5FPTDecomp UpperA5FPMacro UpperA5FPMatch
  UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPGfin UpperA5FPI2Def FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb FiveTerm.OuterStrip UpperA5FPQtJet UpperA5FPConst

theorem Udet_ne_zero {δ y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    Udet δ y ≠ 0 := by
  have hsl := UpperA5Detuning.norm_mEps_slit_near_one (δ := δ) ⟨hy0, hy1⟩ hδ0 (by linarith only [hδ4])
  have hy2 : y ^ 2 < 1 := by nlinarith only [hy0, hy1]
  have h2 : 2 * δ * y ^ 2 ≤ 1 / 2 := by nlinarith only [hδ4, hy2, hδ0, mul_nonneg hδ0.le (sq_nonneg y)]
  have := (abs_le.mp hsl).1
  unfold Udet
  intro h0
  rw [h0] at this
  linarith only [this, h2]

theorem yOfX_cont : Continuous yOfX := by
  unfold yOfX
  refine Real.continuous_sqrt.comp (Continuous.div ?_ ?_ (fun x => ?_))
  · fun_prop
  · fun_prop
  · have := Real.cosh_pos (π * x)
    have : (0 : ℝ) < √2 := by positivity
    positivity

/-- Continuity of `T'` along a chart. -/
theorem T'_cont {c : ℝ} {xf x' : ℝ → ℝ} {S : Set ℝ} (hxc : ContinuousOn xf S) (hx'c : ContinuousOn x' S)
    (hxi : ∀ w ∈ S, xiStar < xf w) :
    ContinuousOn (fun w => Treg c (yOfX (xf w)) (x' w) + Treg c (yOfX (xf w)) (x' w) * epsTip c (xf w) +
      Tq c (yOfX (xf w)) (x' w)) S := by
  have hy : ContinuousOn (fun w => yOfX (xf w)) S := (yOfX_cont.comp_continuousOn hxc)
  have hy0 : ∀ w ∈ S, yOfX (xf w) ≠ 0 := fun w hw => (UpperE1.yOfX_mem (hxi w hw)).1.ne'
  have hJ : ContinuousOn (fun w => slitJacobian (yOfX (xf w))) S := by
    unfold slitJacobian
    refine ContinuousOn.div ?_ ?_ (fun w hw => ?_)
    · refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · exact (continuousOn_const.sub (hy.pow 2))
      · exact (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_const.add (continuousOn_const.mul (hy.pow 2))).add (hy.pow 4)))
    · exact continuousOn_const.mul hy
    · have := hy0 w hw
      positivity
  have hE : ContinuousOn (fun w => epsTip c (xf w)) S := by
    unfold epsTip
    refine continuousOn_const.mul ?_
    refine ContinuousOn.sub ?_ (hy.pow 2)
    simp only [zpow_neg, zpow_ofNat]
    exact (hy.pow 2).inv₀ (fun w hw => pow_ne_zero 2 (hy0 w hw))
  have hA : ContinuousOn (fun w => (1 - yOfX (xf w) ^ 2) / yOfX (xf w) ^ 2 * slitJacobian (yOfX (xf w))) S :=
    (((continuousOn_const.sub (hy.pow 2)).div (hy.pow 2) (fun w hw => pow_ne_zero 2 (hy0 w hw))).mul hJ)
  have hB : ContinuousOn (fun w => (1 - yOfX (xf w) ^ 2) * qSlit (yOfX (xf w)) / yOfX (xf w) ^ 2 *
      slitJacobian (yOfX (xf w))) S := by
    have hq : ContinuousOn (fun w => qSlit (yOfX (xf w))) S := by
      unfold qSlit
      refine ContinuousOn.div (continuousOn_const.mul (hy.pow 2)) ((continuousOn_const.add (hy.pow 2)).pow 2)
        (fun w hw => ?_)
      have := hy0 w hw
      positivity
    exact ((((continuousOn_const.sub (hy.pow 2)).mul hq).div (hy.pow 2) (fun w hw => pow_ne_zero 2 (hy0 w hw))).mul hJ)
  unfold Treg Tq
  exact (((continuousOn_const.mul hA).mul hx'c).add (((continuousOn_const.mul hA).mul hx'c).mul hE)).add
    ((continuousOn_const.mul hB).mul hx'c)


theorem x'_cont {c : ℝ} {xf : ℝ → ℝ} {S : Set ℝ} (hxc : ContinuousOn xf S) (hxi : ∀ w ∈ S, xiStar < xf w) :
    ContinuousOn (fun w => lam c / kappaComb * (deriv langerTau (xf w))⁻¹) S := by
  have hd : ContinuousOn (deriv langerTau) (Ioi 0) :=
    (contDiffOn_langerTau 1).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h1 : ContinuousOn (fun w => deriv langerTau (xf w)) S :=
    hd.comp hxc (fun w hw => (xiStar_pos.trans (hxi w hw) : (0 : ℝ) < xf w))
  exact continuousOn_const.mul (h1.inv₀ (fun w hw => (deriv_langerTau_pos (xiStar_pos.trans (hxi w hw))).ne'))

theorem fp_instance : ∃ L τ1 r0 : ℝ, 1 ≤ L ∧ 0 < τ1 ∧ 0 < r0 ∧
    ∀ (P : CutoffParams) {c : ℝ}, 0 < c → 0 < delta P c → delta P c ≤ 1 / 4 → lam c / kappaComb < r0 →
      ∀ s' : ℝ, lam c / kappaComb ≤ s' → delta P c ≤ s' → L * s' ≤ 1 / 2 →
      ∀ {W : ℝ}, 1 ≤ W → s' * W ≤ τ1 → ∀ {xf Φ : ℝ → ℝ} {η : ℝ}, 0 ≤ η →
        ContinuousOn xf (Icc 0 W) → xf 0 = xiStar →
        (∀ w ∈ Ioc 0 W, xf w = langerTauInv (lam c / kappaComb * w)) →
        (∀ w ∈ Ioc 0 W, HasDerivAt xf (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) w) → Continuous Φ →
        (∀ w ∈ Ioc 0 W, |kGfin * Φ w * w ^ (-(1 / 2) : ℝ) -
            Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹)| ≤
          η * Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹)) →
        ∃ Au : ℝ → ℝ, ContDiff ℝ 2 Au ∧
          (∀ w ∈ Ioc 0 W, Au w = UpperA5WindowCombQuad.windowCombWeight P c (langerTauInv (lam c / kappaComb * w))) ∧
          |airyWindowFinitePart Au (Au 0) (deriv Au 0) W + (∫ v in (0 : ℝ)..W, kGfin * Φ v * v ^ (-(1 / 2) : ℝ)) -
              slitVacuumMain c (yOfX (xf W))| ≤
            2 * (1 / (2 * π)) * (55 * L ^ 2 * s' ^ 2) + 2 * (1 / (2 * π)) * (30 * L ^ 3 * s' ^ 2) +
              2 * (1 / (2 * π)) * (15 * L ^ 3 * delta P c * s') * Real.sqrt W + η * (4 * slitBandScale c) +
              2 / 3 * ((1 / (2 * π)) * (4 * L ^ 3 * s')) * W ^ (-(3 / 2) : ℝ) +
              2 * ((1 / (2 * π)) * (15 * L ^ 3 * s' ^ 2)) * W ^ (-(1 / 2) : ℝ) := by
  obtain ⟨L, τ1, hL, hτ1, hτ1', hmac⟩ := UpperA5FPMacroBound.macro_defect
  obtain ⟨r0, hr0, hTL⟩ := UpperA5FPTLaurent.T_laurent
  refine ⟨L, τ1, r0, hL, hτ1, hr0, fun P c hc hδ0 hδ4 hsr s' hss' hδs' hLs W hW1 hsW xf Φ η hη hxc hx0 hxinv hxd hΦc hD2 => ?_⟩
  have hW0 : 0 < W := by linarith only [hW1]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hs0 : 0 < lam c / kappaComb := div_pos hl hκ
  have ha : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  obtain ⟨MT, hMT⟩ := hTL hc hsr
  obtain ⟨Q, ε, hQ, hεint, hεbound, hεpt, hQ0, hQ1, ⟨Au, hAu2, hAuw, hAu0, hQ0', hQ1'⟩, hid⟩ :=
    hmac P hc hδ0 hδ4 s' hss' hδs' hLs (a := 1 / (2 * π)) (w1 := 1) (W := W) ha one_pos hW1 hsW
  obtain ⟨Bq, hBq⟩ := UpperA5FPMatchData.taylor_C2 hAu2
  obtain ⟨hc1eq, hc2eq⟩ := UpperA5FPMatchData.c12_chart hc hQ0' hQ1'
  -- chart facts
  have hxi : ∀ w ∈ Ioc (0 : ℝ) W, xiStar < xf w := fun w hw => by
    rw [hxinv w hw]; exact UpperE0.langerTauInv_gt (mul_pos hs0 hw.1)
  have hτ : ∀ w ∈ Ioc (0 : ℝ) W, langerTau (xf w) = lam c / kappaComb * w := fun w hw => by
    rw [hxinv w hw]; exact langerTau_langerTauInv (mul_pos hs0 hw.1).le
  have hx'0 : ∀ w ∈ Ioc (0 : ℝ) W, 0 ≤ lam c / kappaComb * (deriv langerTau (xf w))⁻¹ := fun w hw => by
    have := deriv_langerTau_pos (xiStar_pos.trans (hxi w hw))
    positivity
  have hxcI : ContinuousOn xf (Ioc 0 W) := hxc.mono Ioc_subset_Icc_self
  have hx'c := x'_cont (c := c) hxcI hxi
  obtain ⟨hTqi, hTqint⟩ := Tq_int hc hW0 hxc hxd hxi hx'0 hx'c hx0
  have hεtot : IntervalIntegrable (fun w => ε w + η * Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹))
      volume 0 W := hεint.add (hTqi.const_mul η)
  have hTd : ∀ w ∈ Ioc (0 : ℝ) W, HasDerivAt (fun w => slitVacuumMain c (yOfX (xf w)))
      (Treg c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) +
        Treg c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) * epsTip c (xf w) +
        Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹)) w :=
    fun w hw => T_hasDerivAt hc (hxd w hw) (hxi w hw)
  have hTc := T'_cont (c := c) hxcI hx'c hxi
  have hLau : ∀ w ∈ Ioc (0 : ℝ) 1, |slitVacuumMain c (yOfX (xf w)) -
      ((kappaComb / lam c) ^ (3 / 2 : ℝ) * (3 * |airyZero 1| / (16 * c) * (-(1 / 3) * (√q0 * q0)⁻¹))) *
        w ^ (-(3 / 2) : ℝ) -
      ((kappaComb / lam c) ^ (1 / 2 : ℝ) *
        (c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (-(√q0)⁻¹) +
          3 * |airyZero 1| / (16 * c) * ((√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹))) *
        w ^ (-(1 / 2) : ℝ)| ≤ MT * w ^ (1 / 2 : ℝ) := fun w hw => by
    rw [hxinv w ⟨hw.1, hw.2.trans hW1⟩]; exact hMT w hw
  have hz : -airyZero 1 = |airyZero 1| := by rw [abs_of_neg (airyZero_neg 1)]
  have hn : ∀ w ∈ Ioc (0 : ℝ) W, |Au w * airyWindowDensity w + kGfin * Φ w * w ^ (-(1 / 2) : ℝ) -
      (Treg c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) +
        Treg c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) * epsTip c (xf w) +
        Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹)) -
      (Au 0 * ((-airyZero 1) / (2 * π)) + 3 / 2 *
        ((kappaComb / lam c) ^ (3 / 2 : ℝ) * (3 * |airyZero 1| / (16 * c) * (-(1 / 3) * (√q0 * q0)⁻¹)))) *
        w ^ (-(5 / 2) : ℝ) -
      (Au 0 * (1 / (2 * π)) + deriv Au 0 * ((-airyZero 1) / (2 * π)) + 1 / 2 *
        ((kappaComb / lam c) ^ (1 / 2 : ℝ) *
          (c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (-(√q0)⁻¹) +
            3 * |airyZero 1| / (16 * c) * ((√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹))) ) *
        w ^ (-(3 / 2) : ℝ)| ≤
      ε w + η * Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) := by
    intro w hw
    have hX := hxinv w hw
    have hU := Udet_ne_zero (UpperE1.yOfX_mem (hxi w hw)).1 (UpperE1.yOfX_mem (hxi w hw)).2 hδ0 hδ4
    have hTr := Treg_eq P hc (hxi w hw) hw.1 (hτ w hw) hU
    have hid' := hid w hw
    rw [← hX] at hid'
    rw [hTr]
    have hAw := hAuw w hw
    rw [← hX] at hAw
    have key : Au w * airyWindowDensity w + kGfin * Φ w * w ^ (-(1 / 2) : ℝ) -
        (Ggeo P c (xf w) * (1 / (2 * π)) * w ^ (-(3 / 2) : ℝ) / Udet (delta P c) (yOfX (xf w)) +
          Ggeo P c (xf w) * (1 / (2 * π)) * w ^ (-(3 / 2) : ℝ) / Udet (delta P c) (yOfX (xf w)) * epsTip c (xf w) +
          Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹)) -
        (Au 0 * ((-airyZero 1) / (2 * π)) + 3 / 2 *
          ((kappaComb / lam c) ^ (3 / 2 : ℝ) * (3 * |airyZero 1| / (16 * c) * (-(1 / 3) * (√q0 * q0)⁻¹)))) *
          w ^ (-(5 / 2) : ℝ) -
        (Au 0 * (1 / (2 * π)) + deriv Au 0 * ((-airyZero 1) / (2 * π)) + 1 / 2 *
          ((kappaComb / lam c) ^ (1 / 2 : ℝ) *
            (c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (-(√q0)⁻¹) +
              3 * |airyZero 1| / (16 * c) * ((√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹))) ) *
          w ^ (-(3 / 2) : ℝ) =
        (1 / (2 * π) * w ^ (-(5 / 2) : ℝ) * Q w - 1 / (2 * π) * Q 0 * w ^ (-(5 / 2) : ℝ) -
          1 / (2 * π) * deriv Q 0 * w ^ (-(3 / 2) : ℝ)) +
        (kGfin * Φ w * w ^ (-(1 / 2) : ℝ) - Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹)) := by
      rw [hc1eq, hc2eq, hAw]
      unfold airyWindowDensity
      rw [hz]
      linear_combination hid'
    rw [key]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hD2 w hw))
    exact hεpt w hw
  have hfp := fp_matching (Au := Au) (Φ := Φ) (T := fun w => slitVacuumMain c (yOfX (xf w)))
    (ε := fun w => ε w + η * Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹))
    hW0 hAu2.continuous hΦc hBq hTd hTc hLau hn hεtot
  rw [hc1eq, hc2eq] at hfp
  refine ⟨Au, hAu2, hAuw, ?_⟩
  have hint : (∫ w in (0 : ℝ)..W, (ε w + η * Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹))) =
      (∫ w in (0 : ℝ)..W, ε w) + η * ∫ w in (0 : ℝ)..W, Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) := by
    rw [intervalIntegral.integral_add hεint (hTqi.const_mul η), intervalIntegral.integral_const_mul]
  rw [hint] at hfp
  have hW32 : 0 ≤ W ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hW0.le _
  have hW12 : 0 ≤ W ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hW0.le _
  have hQ0a : |1 / (2 * π) * Q 0| ≤ 1 / (2 * π) * (4 * L ^ 3 * s') := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hQ0 ha
  have hQ1a : |1 / (2 * π) * deriv Q 0| ≤ 1 / (2 * π) * (15 * L ^ 3 * s' ^ 2) := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hQ1 ha
  have hcorr : |2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) + 2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ)| ≤
      2 / 3 * ((1 / (2 * π)) * (4 * L ^ 3 * s')) * W ^ (-(3 / 2) : ℝ) +
        2 * ((1 / (2 * π)) * (15 * L ^ 3 * s' ^ 2)) * W ^ (-(1 / 2) : ℝ) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hW32, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ0a (by norm_num)) hW32
    · rw [abs_mul, abs_mul, abs_of_nonneg hW12, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ1a (by norm_num)) hW12
  have hbd := hεbound
  simp only [Real.sqrt_one, mul_one, Real.one_rpow] at hbd
  have hT4 : η * ∫ w in (0 : ℝ)..W, Tq c (yOfX (xf w)) (lam c / kappaComb * (deriv langerTau (xf w))⁻¹) ≤
      η * (4 * slitBandScale c) := mul_le_mul_of_nonneg_left hTqint hη
  set Z := airyWindowFinitePart Au (Au 0) (deriv Au 0) W + (∫ v in (0 : ℝ)..W, kGfin * Φ v * v ^ (-(1 / 2) : ℝ)) -
    slitVacuumMain c (yOfX (xf W)) with hZ
  have h1 : |Z + (2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) + 2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ))| ≤
      (∫ w in (0 : ℝ)..W, ε w) + η * (4 * slitBandScale c) := by
    have := hfp
    rw [show Z + (2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) + 2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ)) =
      airyWindowFinitePart Au (Au 0) (deriv Au 0) W + (∫ v in (0 : ℝ)..W, kGfin * Φ v * v ^ (-(1 / 2) : ℝ)) -
        slitVacuumMain c (yOfX (xf W)) + 2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) +
          2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ) by rw [hZ]; ring]
    linarith only [this, hT4]
  have h2 : |Z| ≤ |Z + (2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) + 2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ))| +
      |2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) + 2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ)| := by
    have := abs_sub (Z + (2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) + 2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ)))
      (2 / 3 * (1 / (2 * π) * Q 0) * W ^ (-(3 / 2) : ℝ) + 2 * (1 / (2 * π) * deriv Q 0) * W ^ (-(1 / 2) : ℝ))
    simpa using this
  linarith only [h1, h2, hcorr, hbd]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPInst.fp_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp_instance

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPInst
