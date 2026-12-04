module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def

/-! # A5 defect: the `I2` density against `T'_q` in the band

For `ξ_* < x` with `τ(x) = (λ/κ) w` and the E4 band clause `|C_pre c^{1/3} κ_0 v̂^{-1/2} - combAmp R_δ| ≤ E1 combAmp R_δ` (`v̂ = κ σ̂(x)`), the exact identity
`pw combAmp R_δ x' = T'_q A_arc` (`window_density_unshifted`, `macro_identity`, `R_δ = q A_arc/U`) gives
`|k Φ w^{-1/2} - T'_q| ≤ ((1+M_A)(1+E1)(1+ρ)(1+e2) - 1) T'_q` with `ρ ≥ |rel|`, `|A_arc - 1| ≤ M_A`, `|v̂^{1/2} w^{-1/2} - 1| ≤ e2`.
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Band

open UpperDesign UpperA5Slit UpperA5Density UpperA5BandMean UpperA5FPTDecomp UpperA5WindowDensity UpperA5WindowCardy
  UpperA5WindowPhysical UpperA5FPGfin UpperA5FPI2Def UpperA5FPMacro UpperE3 FormalResearch.ModularBootstrap FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb OuterStrip

theorem wcd_comb_ROf (D : UpperDatum) (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) {x' : ℝ}
    (hU : Udet (delta P c) (yOfX x) ≠ 0) :
    windowCardyDensityOf D c x * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x) * x' =
      Tq c (yOfX x) x' * ‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ := by
  have hmain : windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x =
      slitBandScale c * ((1 - yOfX x ^ 2) / yOfX x ^ 2 * slitJacobian (yOfX x)) * Udet (delta P c) (yOfX x) :=
    (density_combAmp_invariant D hc hx).trans
      ((window_density_unshifted P hc hx).trans (macro_identity P hc hx))
  have hR : Rdel (delta P c) x = qSlit (yOfX x) * ‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ /
      Udet (delta P c) (yOfX x) := rfl
  unfold Tq
  rw [hR, show windowCardyDensityOf D c x * (combAmpOf D.toOuterStripDatum (delta P c) x * (qSlit (yOfX x) *
      ‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ / Udet (delta P c) (yOfX x))) * x' =
      (windowCardyDensityOf D c x * combAmpOf D.toOuterStripDatum (delta P c) x) * (qSlit (yOfX x) *
      ‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ / Udet (delta P c) (yOfX x)) * x' by ring, hmain]
  field_simp


theorem wcd_comb_R (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) {x' : ℝ}
    (hU : Udet (delta P c) (yOfX x) ≠ 0) :
    windowCardyDensity c x * (UpperDesign.combAmp (delta P c) x * Rdel (delta P c) x) * x' =
      Tq c (yOfX x) x' * ‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ := by
  simpa only [windowCardyDensityOf_virasoro, combAmpOf_virasoro, virasoroUpperDatum_toOuterStripDatum] using
    wcd_comb_ROf virasoroUpperDatum P hc hx (x' := x') hU

theorem dev_mul {a b s t : ℝ} (ha : |a - 1| ≤ s) (hb : |b - 1| ≤ t) : |a * b - 1| ≤ (1 + s) * (1 + t) - 1 := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans ha
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hb
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e]
  calc _ ≤ |(a - 1) * (b - 1) + (a - 1)| + |b - 1| := abs_add_le _ _
    _ ≤ |(a - 1) * (b - 1)| + |a - 1| + |b - 1| := by gcongr; exact abs_add_le _ _
    _ ≤ s * t + s + t := by rw [abs_mul]; gcongr
    _ = _ := by ring

theorem i2_bandOf (D : UpperDatum) (P : CutoffParams) {c x w vh Cpre ρ E1 MA e2 : ℝ} (hc : 0 < c) (hx : xiStar < x) (hw : 0 < w)
    (hvh : 0 < vh) (hτ : langerTau x = lam c / kappaComb * w) (hU : Udet (delta P c) (yOfX x) ≠ 0)
    (hA : |‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ - 1| ≤ MA) (hE1 : 0 < E1)
    (hband : |Cpre * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * √π * vh ^ (-(1 / 2) : ℝ)) -
        combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x| ≤
      E1 * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x))
    (hrel : |windowCardyRelativeOf D c x| ≤ ρ) (he2 : |vh ^ (1 / 2 : ℝ) * w ^ (-(1 / 2) : ℝ) - 1| ≤ e2) :
    |kGfin * (windowPhysicalWeightOf D c x * Cpre * c ^ (1 / 3 : ℝ) * (lam c / kappaComb * (deriv langerTau x)⁻¹)) *
        w ^ (-(1 / 2) : ℝ) - Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹)| ≤
      ((1 + MA) * (1 + E1) * (1 + ρ) * (1 + e2) - 1) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) := by
  have hxp := xiStar_pos.trans hx
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hT' : 0 < deriv langerTau x := deriv_langerTau_pos hxp
  have hy := UpperE1.yOfX_mem hx
  set x' := lam c / kappaComb * (deriv langerTau x)⁻¹ with hx'
  have hx'0 : 0 ≤ x' := by positivity
  have hTq0 : 0 ≤ Tq c (yOfX x) x' := Tq_nonneg hc hy.1 hy.2 hx'0
  have hwcd0 : 0 ≤ windowCardyDensityOf D c x := wCDOf_nonneg D hc hxp
  set cAR := combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x with hcAR
  set A := ‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ with hAdef
  have hA0 : 0 ≤ A := norm_nonneg _
  have hcAR0 : 0 ≤ cAR := by
    have := (abs_nonneg _).trans hband
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using this) hE1
  set S := vh ^ (1 / 2 : ℝ) * w ^ (-(1 / 2) : ℝ) with hS
  set B1 := Cpre * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * √π * vh ^ (-(1 / 2) : ℝ)) with hB1
  set d1 := B1 - cAR with hd1
  have hv : vh ^ (-(1 / 2) : ℝ) * vh ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hvh]; norm_num
  have hE : kGfin * (windowPhysicalWeightOf D c x * Cpre * c ^ (1 / 3 : ℝ) * x') * w ^ (-(1 / 2) : ℝ) =
      (cAR + d1) * S * ((1 + windowCardyRelativeOf D c x) * (windowCardyDensityOf D c x * x')) := by
    rw [kGfin_eq, show cAR + d1 = B1 by rw [hd1]; ring, hB1, hS]
    unfold windowPhysicalWeightOf
    linear_combination (-(Cpre * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * √π) * w ^ (-(1 / 2) : ℝ) *
      ((1 + windowCardyRelativeOf D c x) * (windowCardyDensityOf D c x * x')))) * hv
  have hid := wcd_comb_ROf D P hc hx (x' := x') hU
  set pwx := windowCardyDensityOf D c x * x' with hpwx
  have hid' : cAR * (windowCardyDensityOf D c x * x') = Tq c (yOfX x) x' * A := by
    rw [← hid, hcAR]; ring
  have hD : kGfin * (windowPhysicalWeightOf D c x * Cpre * c ^ (1 / 3 : ℝ) * x') * w ^ (-(1 / 2) : ℝ) -
      Tq c (yOfX x) x' = Tq c (yOfX x) x' * (A * (1 + windowCardyRelativeOf D c x) * S - 1) +
        d1 * S * ((1 + windowCardyRelativeOf D c x) * (windowCardyDensityOf D c x * x')) := by
    rw [hE]
    linear_combination (S * (1 + windowCardyRelativeOf D c x)) * hid'
  rw [hD]
  have hAb : |A| ≤ 1 + MA := by
    have := abs_sub_abs_le_abs_sub A 1
    rw [abs_one] at this; linarith only [this, hA]
  have hrb : |1 + windowCardyRelativeOf D c x| ≤ 1 + ρ := by
    calc _ ≤ |(1 : ℝ)| + |windowCardyRelativeOf D c x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_one]; linarith only [hrel]
  have hSb : |S| ≤ 1 + e2 := by
    have := abs_sub_abs_le_abs_sub S 1
    rw [abs_one] at this; linarith only [this, he2]
  clear_value S d1
  have hMA : 0 ≤ MA := (abs_nonneg _).trans hA
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hrel
  have he2' : 0 ≤ e2 := (abs_nonneg _).trans he2
  -- first term
  have t1 : |A * (1 + windowCardyRelativeOf D c x) * S - 1| ≤ (1 + MA) * (1 + ρ) * (1 + e2) - 1 := by
    have hr1 : |(1 + windowCardyRelativeOf D c x) - 1| ≤ ρ := by rw [add_sub_cancel_left]; exact hrel
    have h1 := dev_mul hA hr1
    have h2 := dev_mul h1 he2
    calc _ ≤ _ := h2
      _ = _ := by ring
  -- second term
  have t2 : |d1 * S * ((1 + windowCardyRelativeOf D c x) * (windowCardyDensityOf D c x * x'))| ≤
      E1 * ((1 + MA) * (1 + ρ) * (1 + e2)) * Tq c (yOfX x) x' := by
    have hd1b : |d1| ≤ E1 * cAR := hband
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hwcd0 hx'0)]
    have hP : 0 ≤ windowCardyDensityOf D c x * x' := mul_nonneg hwcd0 hx'0
    calc |d1| * |S| * (|1 + windowCardyRelativeOf D c x| * (windowCardyDensityOf D c x * x'))
        ≤ (E1 * cAR) * (1 + e2) * ((1 + ρ) * (windowCardyDensityOf D c x * x')) := by gcongr
      _ = E1 * (1 + e2) * (1 + ρ) * (cAR * (windowCardyDensityOf D c x * x')) := by ring
      _ = E1 * (1 + e2) * (1 + ρ) * (Tq c (yOfX x) x' * A) := by rw [hid']
      _ ≤ E1 * (1 + e2) * (1 + ρ) * (Tq c (yOfX x) x' * (1 + MA)) := by
          gcongr
          exact (le_abs_self A).trans hAb
      _ = _ := by ring
  calc _ ≤ |Tq c (yOfX x) x' * (A * (1 + windowCardyRelativeOf D c x) * S - 1)| +
      |d1 * S * ((1 + windowCardyRelativeOf D c x) * (windowCardyDensityOf D c x * x'))| := abs_add_le _ _
    _ ≤ Tq c (yOfX x) x' * ((1 + MA) * (1 + ρ) * (1 + e2) - 1) +
        E1 * ((1 + MA) * (1 + ρ) * (1 + e2)) * Tq c (yOfX x) x' := by
        rw [abs_mul, abs_of_nonneg hTq0]
        gcongr
    _ = _ := by ring


theorem i2_band (P : CutoffParams) {c x w vh Cpre ρ E1 MA e2 : ℝ} (hc : 0 < c) (hx : xiStar < x) (hw : 0 < w)
    (hvh : 0 < vh) (hτ : langerTau x = lam c / kappaComb * w) (hU : Udet (delta P c) (yOfX x) ≠ 0)
    (hA : |‖mEps (delta P c) (starRingEnd ℂ (wPt (yOfX x)))‖ - 1| ≤ MA) (hE1 : 0 < E1)
    (hband : |Cpre * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * √π * vh ^ (-(1 / 2) : ℝ)) -
        UpperDesign.combAmp (delta P c) x * Rdel (delta P c) x| ≤
      E1 * (UpperDesign.combAmp (delta P c) x * Rdel (delta P c) x))
    (hrel : |windowCardyRelative c x| ≤ ρ) (he2 : |vh ^ (1 / 2 : ℝ) * w ^ (-(1 / 2) : ℝ) - 1| ≤ e2) :
    |kGfin * (windowPhysicalWeight c x * Cpre * c ^ (1 / 3 : ℝ) * (lam c / kappaComb * (deriv langerTau x)⁻¹)) *
        w ^ (-(1 / 2) : ℝ) - Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹)| ≤
      ((1 + MA) * (1 + E1) * (1 + ρ) * (1 + e2) - 1) * Tq c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) := by
  have h := i2_bandOf virasoroUpperDatum P hc hx hw hvh hτ hU hA hE1
    (by simpa only [combAmpOf_virasoro, virasoroUpperDatum_toOuterStripDatum] using hband)
    (by simpa only [windowCardyRelativeOf_virasoro] using hrel) he2
  simpa only [windowCardyDensityOf_virasoro, windowCardyRelativeOf_virasoro, windowPhysicalWeightOf_virasoro,
    combAmpOf_virasoro, virasoroUpperDatum_toOuterStripDatum] using h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Band.i2_bandOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i2_bandOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Band.i2_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i2_band

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Band
