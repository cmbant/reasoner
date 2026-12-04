module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Point
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA2

/-!
# FIVE-U assembly A1, step 1: `hankelAmp = combAmp · R_δ`

For `x > ξ_*`, the Hankel amplitude `2 |F_δ(e^{-iψ})| (|b_x|/(x F'(v_x)))^{1/2}` of `E3` equals the comb amplitude
`2 |F_δ(iy)| T_{ξ_*}^{-3/2}` of `E6` times the edge ratio `R_δ(x)`: `|K_edge(y)| = (|b_x|/(x F'(v_x)))^{1/2} y³`
(`x = x(y)`, `F'(v_x) = 2y/(1+y²)`), `|K_edge F_δ(e^{-iψ})| = R_δ |F_δ(iy)|` (`fDelta_edge_ratio`) and `T_{ξ_*} = y²`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.Special UpperE3

lemma norm_Kedge {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖Kedge y‖ = (‖(vOf y : ℂ) + Complex.I / 2‖ / (xOf y * (2 * y / (1 + y ^ 2)))) ^ (1 / 2 : ℝ) * y ^ 3 := by
  have hy0 := hy.1
  have hκ : 0 < xOf y * (2 * y / (1 + y ^ 2)) := by
    have := xOf_pos hy
    positivity
  unfold Kedge
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_wPt, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hy0.le, norm_cpow_half, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hκ.le]

/-- General-weight Hankel-to-comb amplitude ratio identity (`cts:coupling`, `ctu:qy`, `ctu:upper-transfer`):
for every `D : UpperDatum`, `x > ξ_*`, `0 < δ < 1`, `hankelAmpOf D δ x = combAmpOf D.toOuterStripDatum δ x * Rdel δ x`. -/
theorem hankelAmpOf_eq_comb (D : UpperDatum) {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    hankelAmpOf D δ x = combAmpOf D.toOuterStripDatum δ x * Rdel δ x := by
  obtain ⟨hy, hv, hF'⟩ := edge_data hx
  set y : ℝ := yOfX x with hydef
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hxy : xOf y = x := UpperE8.xOf_yOfX hx
  have hx0 : 0 < x := hxy ▸ xOf_pos hy
  have hW : 0 < D.Wslit y := D.hWslit_pos y hy
  have hG0 : D.Gout (starRingEnd ℂ (wPt y)) ≠ 0 := goutOf_conj_wPt_ne D hy
  have hG0n : 0 < ‖D.Gout (starRingEnd ℂ (wPt y))‖ := norm_pos_iff.mpr hG0
  -- Take norms of the coupling identity `D.Gout(i y) * KedgeW w y = D.Gout(conj(wPt y)) * wPt y * (2y²/(1+y²))`
  have hcoup := congrArg norm (D.hgout_coupling y hy)
  have hGiy : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
    rw [D.gout_polar y hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW.le, Complex.norm_exp]; simp
  set b : ℂ := (vOf y : ℂ) + Complex.I / 2 with hbdef
  set S : ℝ := (‖b‖ / (x * (2 * y / (1 + y ^ 2)))) ^ (1 / 2 : ℝ) with hSdef
  have hS0 : 0 < S := by
    have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr (by intro h; have := congrArg Complex.im h; simp [hbdef] at this)
    positivity
  have hKW : ‖Mixtures.KedgeW D.prob.w y‖ = S * y ^ 3 * (‖b‖ / x) ^ (D.prob.w - 1) := by
    unfold Mixtures.KedgeW
    rw [norm_mul, norm_Kedge hy, hxy, norm_pow, slitVal_eq_negI_b hy, hxy, norm_div, norm_mul,
      norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  rw [norm_mul, hGiy, hKW, norm_mul, norm_mul, norm_wPt_eq_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * y ^ 2 / (1 + y ^ 2))] at hcoup
  -- `‖1 + (conj (wPt y))^2‖ = 2(1 - y²)/(1 + y²)`
  have h1z : ‖1 + (starRingEnd ℂ (wPt y)) ^ 2‖ = 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    have hzw : starRingEnd ℂ (wPt y) * wPt y = 1 := by rw [mul_comm]; exact wPt_mul_conj y
    have hkey : (1 + (starRingEnd ℂ (wPt y)) ^ 2) * wPt y = ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by
      have h1 : (1 + (starRingEnd ℂ (wPt y)) ^ 2) * wPt y = wPt y + starRingEnd ℂ (wPt y) := by
        linear_combination starRingEnd ℂ (wPt y) * hzw
      rw [h1, Complex.add_conj, re_wPt]; push_cast; ring
    have hn := congrArg norm hkey
    rw [norm_mul, norm_wPt_eq_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - y ^ 2) / (1 + y ^ 2))] at hn
    exact hn
  have hfd : ‖fDelta D.Gout δ (starRingEnd ℂ (wPt y))‖ =
      ‖mEps δ (starRingEnd ℂ (wPt y))‖ * (2 * (1 - y ^ 2) / (1 + y ^ 2) / ‖D.Gout (starRingEnd ℂ (wPt y))‖) := by
    unfold fDelta fStar
    rw [norm_mul, norm_div, h1z]
  have hA : hankelAmpOf D δ x = 2 * ‖fDelta D.Gout δ (starRingEnd ℂ (wPt y))‖ *
      (‖b‖ / x) ^ (D.prob.w - 1) * S := by
    unfold hankelAmpOf bx
    rw [← hydef, hv, hF', ← hv]
  rw [combAmpOf_mul_Rdel D hδ0 hδ1 hx, ← hydef, hA, hfd]
  have hP0 : 0 < (‖b‖ / x) ^ (D.prob.w - 1) := by
    have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr (by intro h; have := congrArg Complex.im h; simp [hbdef] at this)
    positivity
  have hGeq : ‖D.Gout (starRingEnd ℂ (wPt y))‖ =
      D.Wslit y * S * y ^ 3 * (‖b‖ / x) ^ (D.prob.w - 1) / (2 * y ^ 2 / (1 + y ^ 2)) := by
    rw [eq_div_iff (by positivity : (2 * y ^ 2 / (1 + y ^ 2)) ≠ 0)]
    linarith only [hcoup]
  rw [hGeq]
  field_simp [hW.ne', hS0.ne', hP0.ne', hy0.ne', hy2.ne']
  ring

theorem hankelAmp_eq_comb {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    hankelAmp δ x = combAmp δ x * Rdel δ x := by
  rw [← hankelAmpOf_virasoro, ← combAmpOf_virasoro]
  exact hankelAmpOf_eq_comb virasoroUpperDatum hx hδ0 hδ1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.hankelAmpOf_eq_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelAmpOf_eq_comb

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.hankelAmp_eq_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelAmp_eq_comb

end FormalResearch.ModularBootstrap.FiveTerm.UpperA1
