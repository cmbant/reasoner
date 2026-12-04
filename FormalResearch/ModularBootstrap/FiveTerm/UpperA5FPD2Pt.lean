module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Band
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Lower
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSizes

/-! # A5 defect: the pointwise I2 defect `|D2| ≤ η T'_q` of size `O(log c / c)`

On the window `ξ_* < x ≤ ξ_* + 1` with `τ(x) = (λ/κ) w`, `|κ σ̂(x) - w| ≤ e0 = O(c^{-1/3})` and the E4 clauses on `C_pre` (tip clause, band clause for `x ≥ χ₁`),
`|k Φ w^{-1/2} - T'_q| ≤ K_η (log c / c) T'_q` with `K_η` depending only on the cutoff parameters, `C` and the bound `K_e` of `e0 c^{1/3}`.  Tip region
`x - ξ_* < r`: `i2_pointwise`; band `x ≥ ξ_* + r`: `i2_band` with `w ≥ (4/5) r β c^{2/3}` (`τ(x) ≥ (4/5)(x - ξ_*)`), so `χ₁ ≤ x` (`chi1_le_of_sigma`).
Class: proved. -/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPD2Pt

open UpperDesign UpperA5Slit UpperA5Density UpperA5BandMean UpperA5FPTDecomp UpperA5WindowDensity UpperA5WindowCardy
  UpperA5WindowPhysical UpperA5FPGfin UpperA5FPI2Def UpperA5FPI2Band UpperA5FPMacro UpperE3 FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb OuterStrip
  UpperA5FPSizes

/-- `|√(v/w) - 1| ≤ |v - w|/w`, in the `rpow` form of `i2_band`. -/
theorem sqrt_ratio_le {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    |v ^ (1 / 2 : ℝ) * w ^ (-(1 / 2) : ℝ) - 1| ≤ |v - w| / w := by
  rw [← Real.sqrt_eq_rpow, Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow]
  have hsv := Real.sqrt_pos.mpr hv
  have hsw := Real.sqrt_pos.mpr hw
  have e1 : √v * (√w)⁻¹ - 1 = (√v - √w) / √w := by field_simp
  rw [e1, abs_div, abs_of_pos hsw]
  have e2 : v - w = (√v - √w) * (√v + √w) := by
    have := Real.sq_sqrt hv.le
    have := Real.sq_sqrt hw.le
    nlinarith only [this, ‹√v ^ 2 = v›]
  have h3 : |√v - √w| * √w ≤ |v - w| := by
    rw [e2, abs_mul, abs_of_pos (add_pos hsv hsw)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hsv]) (abs_nonneg _)
  rw [div_le_div_iff₀ hsw hw]
  have : w = √w * √w := (Real.mul_self_sqrt hw.le).symm
  nlinarith only [h3, this, abs_nonneg (√v - √w), hsw]

/-- Four-factor product of small deviations. -/
theorem prod4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 2 * (a + b + c + d) ≤ 1) :
    (1 + a) * (1 + b) * (1 + c) * (1 + d) - 1 ≤ 2 * (a + b + c + d) := by
  have step : ∀ {u e : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ e → (1 + u) * (1 + e) - 1 ≤ u + 2 * e := fun {u e} hu hu1 he => by
    nlinarith only [mul_nonneg he (sub_nonneg.mpr hu1)]
  have h1 := step (u := a) ha (by linarith only [hs, ha, hb, hc, hd]) hb
  have h2 := step (u := (1 + a) * (1 + b) - 1) (by nlinarith only [ha, hb, mul_nonneg ha hb])
    (by linarith only [h1, hs, ha, hb, hc, hd]) hc
  have h3 := step (u := (1 + a) * (1 + b) * (1 + c) - 1) (by nlinarith only [ha, hb, hc, mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hc, mul_nonneg ha hc, mul_nonneg hb hc])
    (by linarith only [h1, h2, hs, ha, hb, hc, hd]) hd
  linarith only [h1, h2, h3, ha]


theorem d2_pointOf (D : UpperDatum) (P : CutoffParams) {σf chif : ℝ → ℝ → ℝ}
    (hchi : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ y : ℝ, xiStar < y → |airyZero 1| + d ≤ kappaComb * σf c y → chif c d ≤ y)
    {C Ke : ℝ} (hC : 1 ≤ C) (hKe : 0 ≤ Ke) :
    ∃ Kη c0 : ℝ, 0 ≤ Kη ∧ ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ Cpre : ℝ → ℝ,
      ∀ {x w e0 : ℝ}, xiStar < x → x ≤ xiStar + 1 → 0 < w →
        langerTau x = lam c / kappaComb * w → 0 ≤ e0 → e0 ≤ Ke * c ^ (-(1 / 3) : ℝ) →
        |kappaComb * σf c x - w| ≤ e0 →
        |Cpre x - windowCpreLimitOf D x| ≤ C * (delta P c + c⁻¹) * |windowCpreLimitOf D x| →
        (chif c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * σf c x) ^ (-(1 / 2) : ℝ)) -
              combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹) *
              (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x)) →
        |kGfin * (windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) * (lam c / kappaComb * (deriv langerTau x)⁻¹)) *
              w ^ (-(1 / 2) : ℝ) - Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹)| ≤
          Kη * (Real.log c / c) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) := by
  obtain ⟨r, hr, hip⟩ := i2_pointwiseOf D
  obtain ⟨C1, cr, hC1, hcr1, hcard⟩ := window_cardy_c1Of D (a := xiStar) (b := xiStar + 1) xiStar_pos (by linarith)
  obtain ⟨y0, hy0, hyl⟩ := UpperE8.yOfX_lower hr
  obtain ⟨c1, hc11, hchi⟩ := hchi
  have hβ := betaTip_pos
  have hKδ := P.Kδ_pos
  set wr : ℝ := 4 / 5 * r * betaTip with hwr
  have hwr0 : 0 < wr := by positivity
  set Mtip : ℝ := 2 * C1 + C * (P.Kδ + 1) with hMtip
  set Mband : ℝ := (4 + (y0 ^ 2)⁻¹) * P.Kδ + C * (1 + 2 / wr) + C1 + Ke / wr with hMband
  have hMtip0 : 0 < Mtip := by positivity
  have hMband0 : 0 < Mband := by positivity
  have hMall : 0 < Mtip + Mband := by positivity
  have hev : ∀ᶠ c : ℝ in atTop, cr ≤ c ∧ c1 ≤ c ∧ (16 * P.Kδ) ^ 2 + 3 ≤ c ∧
      2 * Ke + |airyZero 1| + 2 ≤ wr * c ^ (2 / 3 : ℝ) ∧ (Mtip + Mband) * (Real.log c / c) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop cr, eventually_ge_atTop c1, eventually_ge_atTop ((16 * P.Kδ) ^ 2 + 3),
      rpow_ge (M := 2 * Ke + |airyZero 1| + 2) hwr0 (by norm_num : (0 : ℝ) < 2 / 3),
      log_div_le (ε := 1 / (2 * (Mtip + Mband))) (by positivity)] with c h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, h4, ?_⟩
    calc (Mtip + Mband) * (Real.log c / c) ≤ (Mtip + Mband) * (1 / (2 * (Mtip + Mband))) :=
          mul_le_mul_of_nonneg_left h5 hMall.le
      _ = 1 / 2 := by field_simp
  obtain ⟨c0, hc0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max Mtip (2 * Mband), c0, le_max_of_le_left hMtip0.le, fun c hc d hd Cpre x w e0 hx hx1 hw hτ he0 he0K hv htip hband => ?_⟩
  obtain ⟨hcr, hc1c, hc3', hbig, hsm⟩ := hc0 c hc
  have hKδ0 : 0 ≤ (16 * P.Kδ) ^ 2 := sq_nonneg _
  have hc3 : 3 ≤ c := by linarith only [hc3', hKδ0]
  have hc0' : 0 < c := by linarith only [hc3]
  have hc1' : 1 < c := by linarith only [hc3]
  have hlog1 := one_le_log hc3
  have hLg0 : 0 ≤ Real.log c / c := div_nonneg (by linarith only [hlog1]) hc0'.le
  have hcinv : c⁻¹ ≤ Real.log c / c := by
    rw [← one_div]; exact div_le_div_of_nonneg_right hlog1 hc0'.le
  have hs : lam c / kappaComb = (betaTip * c ^ (2 / 3 : ℝ))⁻¹ := UpperA5FPRange.lam_div_kappa hc0'
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0' _
  have hs0 : 0 < lam c / kappaComb := by rw [hs]; positivity
  have hτ' : 0 < deriv langerTau x := deriv_langerTau_pos (xiStar_pos.trans hx)
  have hx'0 : 0 ≤ lam c / kappaComb * (deriv langerTau x)⁻¹ := by positivity
  obtain ⟨hy0x, hy1x⟩ := UpperE1.yOfX_mem hx
  have hTq := Tq_nonneg hc0' hy0x hy1x hx'0
  have hδ0 := UpperE1.delta_pos P hc1'
  have hδ4 : delta P c < 1 / 4 := UpperE1.delta_lt_quarter P (by linarith only [hc3'])
  have hδeq : delta P c = P.Kδ * (Real.log c / c) := by
    unfold delta; rw [Real.rpow_neg_one]; ring
  have hmallLg : Mtip * (Real.log c / c) ≤ 1 / 2 := by
    nlinarith only [hsm, mul_nonneg hMband0.le hLg0]
  have hbLg : Mband * (Real.log c / c) ≤ 1 / 2 := by
    nlinarith only [hsm, mul_nonneg hMtip0.le hLg0]
  have hrel : |windowCardyRelativeOf D c x| ≤ C1 / c := by
    have := (hcard c hcr x ⟨hx.le, hx1⟩).2
    linarith only [this, abs_nonneg (deriv (windowCardyRelativeOf D c) x)]
  have hC1c : C1 / c ≤ C1 * (Real.log c / c) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith only [hlog1, hC1]) hc0'.le
  by_cases hlt : x - xiStar < r
  · -- tip region
    have hCδ0 : 0 ≤ C * (delta P c + c⁻¹) := by positivity
    have hcd := hip hc0' hx hlt hw hτ hrel htip hCδ0
    have hCδ : C * (delta P c + c⁻¹) ≤ C * (P.Kδ + 1) * (Real.log c / c) := by
      rw [hδeq]
      have : P.Kδ * (Real.log c / c) + c⁻¹ ≤ (P.Kδ + 1) * (Real.log c / c) := by nlinarith only [hcinv]
      calc C * (P.Kδ * (Real.log c / c) + c⁻¹) ≤ C * ((P.Kδ + 1) * (Real.log c / c)) :=
            mul_le_mul_of_nonneg_left this (by linarith only [hC])
        _ = _ := by ring
    have hCδ1 : C * (delta P c + c⁻¹) ≤ 1 / 2 := by
      have : C * (P.Kδ + 1) * (Real.log c / c) ≤ Mtip * (Real.log c / c) :=
        mul_le_mul_of_nonneg_right (by simp only [hMtip]; linarith only [hC1]) hLg0
      linarith only [hCδ, this, hmallLg]
    have hcoef : C1 / c * (1 + C * (delta P c + c⁻¹)) + C * (delta P c + c⁻¹) ≤
        max Mtip (2 * Mband) * (Real.log c / c) := by
      have h1 : C1 / c * (1 + C * (delta P c + c⁻¹)) ≤ 2 * C1 * (Real.log c / c) := by
        calc C1 / c * (1 + C * (delta P c + c⁻¹)) ≤ C1 / c * 2 :=
              mul_le_mul_of_nonneg_left (by linarith only [hCδ1]) (by positivity)
          _ ≤ C1 * (Real.log c / c) * 2 := by nlinarith only [hC1c]
          _ = _ := by ring
      calc _ ≤ 2 * C1 * (Real.log c / c) + C * (P.Kδ + 1) * (Real.log c / c) := by linarith only [h1, hCδ]
        _ = Mtip * (Real.log c / c) := by simp only [hMtip]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hLg0
    refine hcd.trans ?_
    calc _ ≤ max Mtip (2 * Mband) * (Real.log c / c) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) :=
          mul_le_mul_of_nonneg_right hcoef hTq
      _ = _ := by ring
  · -- band region
    push Not at hlt
    have hτge : 4 / 5 * r ≤ langerTau x := by
      have := UpperE1.langerTau_ge_lin hx.le
      linarith only [this, hlt]
    have hwe : w = langerTau x * (betaTip * c ^ (2 / 3 : ℝ)) := by
      rw [hτ, hs]; field_simp
    have hwlow : wr * c ^ (2 / 3 : ℝ) ≤ w := by
      rw [hwe, hwr]
      have : 0 ≤ betaTip * c ^ (2 / 3 : ℝ) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hτge this]
    have hc13 : c ^ (-(1 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hc3]) (by norm_num)
    have he0Ke : e0 ≤ Ke := he0K.trans (by nlinarith only [hc13, hKe])
    have hw2 : 2 * e0 ≤ w := by linarith only [hbig, hwlow, he0Ke, hKe, abs_nonneg (airyZero 1)]
    have hvh : w / 2 ≤ kappaComb * σf c x := by
      have := (abs_le.mp hv).1; linarith only [this, hw2]
    have hvh0 : 0 < kappaComb * σf c x := by linarith only [hvh, hw]
    have hchi1 : chif c d ≤ x := by
      refine hchi c hc1c d hd x hx ?_
      have := abs_le.mp hd
      have hwa : 2 * Ke + |airyZero 1| + 2 ≤ w := hbig.trans hwlow
      have hv1 := (abs_le.mp hv).1
      linarith only [hv1, hwa, hKe, this.2, he0Ke]
    have hband' := hband hchi1
    have hyx : y0 ≤ yOfX x := hyl x (by linarith only [hlt])
    have hy1 : y0 ^ 2 ≤ yOfX x ^ 2 := by nlinarith only [hyx, hy0]
    have hMA := UpperA5Detuning.norm_mEps_arc_near_one hy0 hyx hδ0 (by linarith only [hδ4])
    have hU : Udet (delta P c) (yOfX x) ≠ 0 := by
      have hsl := UpperA5Detuning.norm_mEps_slit_near_one (δ := delta P c) ⟨hy0x, hy1x⟩ hδ0 (by linarith only [hδ4])
      have hy2 : yOfX x ^ 2 < 1 := by nlinarith only [hy0x, hy1x]
      have h2 : 2 * delta P c * yOfX x ^ 2 ≤ 1 / 2 := by
        nlinarith only [hδ4, hy2, hδ0, mul_nonneg hδ0.le (sq_nonneg (yOfX x))]
      have := (abs_le.mp hsl).1
      unfold Udet
      intro h0
      rw [h0] at this
      linarith only [this, h2]
    have hE1pos : 0 < C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹) := by positivity
    have he2 : |(kappaComb * σf c x) ^ (1 / 2 : ℝ) * w ^ (-(1 / 2) : ℝ) - 1| ≤ e0 / w :=
      (sqrt_ratio_le hvh0 hw).trans (div_le_div_of_nonneg_right (by
        have := (abs_le.mp hv); rw [abs_le]; constructor <;> linarith only [this.1, this.2]) hw.le)
    have hband2 := i2_bandOf D P hc0' hx hw hvh0 hτ hU hMA hE1pos hband' hrel he2
    -- sizes of the four deviations
    have hcc : c ^ (-(1 / 3) : ℝ) * (c ^ (2 / 3 : ℝ))⁻¹ = c⁻¹ := by
      rw [← Real.rpow_neg hc0'.le, ← Real.rpow_add hc0', ← Real.rpow_neg_one]; norm_num
    have ha1 : (4 + (y0 ^ 2)⁻¹) * delta P c ≤ (4 + (y0 ^ 2)⁻¹) * P.Kδ * (Real.log c / c) := by
      rw [hδeq]; nlinarith only [le_refl ((4 + (y0 ^ 2)⁻¹) * P.Kδ * (Real.log c / c))]
    have hvlow : wr / 2 * c ^ (2 / 3 : ℝ) ≤ kappaComb * σf c x := by
      linarith only [hvh, hwlow]
    have ha2 : C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹) ≤
        C * (1 + 2 / wr) * (Real.log c / c) := by
      have hinv : (kappaComb * σf c x)⁻¹ ≤ (wr / 2 * c ^ (2 / 3 : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hvlow
      have h1 : c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹ ≤ 2 / wr * c⁻¹ := by
        calc _ ≤ c ^ (-(1 / 3) : ℝ) * (wr / 2 * c ^ (2 / 3 : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 2 / wr * (c ^ (-(1 / 3) : ℝ) * (c ^ (2 / 3 : ℝ))⁻¹) := by field_simp
          _ = _ := by rw [hcc]
      have h2 : c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹ ≤ (1 + 2 / wr) * (Real.log c / c) := by
        nlinarith only [h1, hcinv, show 0 ≤ 2 / wr by positivity]
      calc _ ≤ C * ((1 + 2 / wr) * (Real.log c / c)) := mul_le_mul_of_nonneg_left h2 (by linarith only [hC])
        _ = _ := by ring
    have ha4 : e0 / w ≤ Ke / wr * (Real.log c / c) := by
      rw [div_le_iff₀ hw]
      have h1 : e0 ≤ Ke * c ^ (-(1 / 3) : ℝ) := he0K
      have h2 : Ke / wr * (Real.log c / c) * w ≥ Ke / wr * c⁻¹ * (wr * c ^ (2 / 3 : ℝ)) := by
        have : Ke / wr * c⁻¹ ≤ Ke / wr * (Real.log c / c) := mul_le_mul_of_nonneg_left hcinv (by positivity)
        nlinarith only [mul_le_mul this hwlow (by positivity) (by positivity)]
      have h3 : Ke / wr * c⁻¹ * (wr * c ^ (2 / 3 : ℝ)) = Ke * c ^ (-(1 / 3) : ℝ) := by
        have : c⁻¹ * c ^ (2 / 3 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hc0']; norm_num
        calc _ = Ke * (c⁻¹ * c ^ (2 / 3 : ℝ)) := by field_simp
          _ = _ := by rw [this]
      linarith only [h1, h2, h3]
    have hMAnn : 0 ≤ (4 + (y0 ^ 2)⁻¹) * delta P c := by positivity
    have hE1nn : 0 ≤ C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹) := hE1pos.le
    have hρnn : 0 ≤ C1 / c := by positivity
    have he2nn : 0 ≤ e0 / w := div_nonneg he0 hw.le
    have hS : (4 + (y0 ^ 2)⁻¹) * delta P c + C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹) +
        C1 / c + e0 / w ≤ Mband * (Real.log c / c) := by
      have : Mband * (Real.log c / c) = (4 + (y0 ^ 2)⁻¹) * P.Kδ * (Real.log c / c) +
          C * (1 + 2 / wr) * (Real.log c / c) + C1 * (Real.log c / c) + Ke / wr * (Real.log c / c) := by
        simp only [hMband]; ring
      linarith only [this, ha1, ha2, hC1c, ha4]
    have hp4 := prod4_le hMAnn hE1nn hρnn he2nn (by linarith only [hS, hbLg])
    have hTq2 : ((1 + (4 + (y0 ^ 2)⁻¹) * delta P c) *
          (1 + C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf c x)⁻¹)) * (1 + C1 / c) * (1 + e0 / w) - 1) ≤
        max Mtip (2 * Mband) * (Real.log c / c) := by
      calc _ ≤ 2 * (Mband * (Real.log c / c)) := by linarith only [hp4, hS]
        _ = (2 * Mband) * (Real.log c / c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hLg0
    refine hband2.trans ?_
    calc _ ≤ max Mtip (2 * Mband) * (Real.log c / c) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) :=
          mul_le_mul_of_nonneg_right hTq2 hTq
      _ = _ := by ring


theorem d2_point (P : CutoffParams) {C Ke : ℝ} (hC : 1 ≤ C) (hKe : 0 ≤ Ke) :
    ∃ Kη c0 : ℝ, 0 ≤ Kη ∧ ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ Cpre : ℝ → ℝ,
      ∀ {x w e0 : ℝ}, xiStar < x → x ≤ xiStar + 1 → 0 < w →
        langerTau x = lam c / kappaComb * w → 0 ≤ e0 → e0 ≤ Ke * c ^ (-(1 / 3) : ℝ) →
        |kappaComb * sigmaHat P c x - w| ≤ e0 →
        |Cpre x - windowCpreLimit x| ≤ C * (delta P c + c⁻¹) * |windowCpreLimit x| →
        (chi1 P c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * sigmaHat P c x) ^ (-(1 / 2) : ℝ)) -
              combAmp (delta P c) x * Rdel (delta P c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P c x)⁻¹) *
              (combAmp (delta P c) x * Rdel (delta P c) x)) →
        |kGfin * (windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) * (lam c / kappaComb * (deriv langerTau x)⁻¹)) *
              w ^ (-(1 / 2) : ℝ) - Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹)| ≤
          Kη * (Real.log c / c) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) := by
  obtain ⟨Kη, c0, hKη, h⟩ := d2_pointOf virasoroUpperDatum P (σf := fun c => sigmaHat P c) (chif := fun c d => chi1 P c d)
    (UpperA5Chi1Le.chi1_le_of_sigma P) hC hKe
  refine ⟨Kη, c0, hKη, fun c hc d hd Cpre x w e0 hx hx1 hw hτ he0 he0K hv htip hband => ?_⟩
  have h2 := h c hc d hd Cpre hx hx1 hw hτ he0 he0K hv htip hband
  simpa only [windowPhysicalWeightOf_virasoro] using h2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPD2Pt.d2_pointOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms d2_pointOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPD2Pt.d2_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms d2_point

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPD2Pt
