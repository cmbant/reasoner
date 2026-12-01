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

theorem hankelAmp_eq_comb {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    hankelAmp δ x = combAmp δ x * Rdel δ x := by
  have hG : OuterDatum Wslit Kedge g1Vir Gout := g1Out_eq_g1Vir ▸ gout_outerDatum_g1Out
  obtain ⟨hy, hv, hF'⟩ := edge_data hx
  have hy0 := hy.1
  have hxy : xOf (yOfX x) = x := UpperE8.xOf_yOfX hx
  have hedge := (fDelta_edge_ratio hG hy hδ0 hδ1).2
  rw [norm_mul, norm_Kedge hy, hxy] at hedge
  have hA : hankelAmp δ x = 2 * ‖fDelta Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ *
      (‖(vOf (yOfX x) : ℂ) + Complex.I / 2‖ / (x * (2 * yOfX x / (1 + yOfX x ^ 2)))) ^ (1 / 2 : ℝ) := by
    unfold hankelAmp bx
    rw [← hF', hv]
  have hT : (TXi x) ^ (-(3 / 2) : ℝ) = (yOfX x ^ 3)⁻¹ := by
    rw [TXi_eq hx, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_neg_one,
      ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have hy3 : 0 < yOfX x ^ 3 := by positivity
  unfold combAmp Rdel
  rw [hT, hA]
  set S := (‖(vOf (yOfX x) : ℂ) + Complex.I / 2‖ / (x * (2 * yOfX x / (1 + yOfX x ^ 2)))) ^ (1 / 2 : ℝ)
  set Fc := ‖fDelta Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖
  set Fi := ‖fDelta Gout δ (Complex.I * (yOfX x : ℂ))‖
  have : S * Fc = detuneR δ (yOfX x) * Fi / yOfX x ^ 3 := by
    rw [eq_div_iff hy3.ne']
    linarith only [hedge]
  calc 2 * Fc * S = 2 * (S * Fc) := by ring
    _ = _ := by rw [this]; field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.hankelAmp_eq_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelAmp_eq_comb

end FormalResearch.ModularBootstrap.FiveTerm.UpperA1
