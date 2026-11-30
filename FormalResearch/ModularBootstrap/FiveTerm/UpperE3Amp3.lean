module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Point3

/-!
# The `k`-frozen amplitude (`E3`, third clause)

`Aamp δ F k b_x = upperAmpOut δ F k b_x = P (1 + ε_k)` with `P` free of `k`, so that against `A₀ = upperAmpOut δ F c`:
`‖A_k - A₀‖ ≤ 2‖A₀‖/c`, `‖A_k‖ ≤ 2‖A₀‖` (`ε_k = ε_H(k b_x)`, `‖ε_k‖ ≤ 1/(2k) ≤ 1/(2c)`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

lemma A_cmp {δ c x : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ10 : δ < 1 / 10) (hx : xiStar < x) (hc : 1 ≤ c) :
    ‖Aamp δ F (4 * π * c * x / 3) (bX x) - upperAmpOut δ F c (bX x)‖ ≤ 2 * ‖upperAmpOut δ F c (bX x)‖ / c ∧
      ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ ≤ 2 * ‖upperAmpOut δ F c (bX x)‖ := by
  have hc0 : 0 < c := by linarith
  have hkc : c ≤ 4 * π * c * x / 3 := one_le_k hc hx
  have hk0 : 0 < 4 * π * c * x / 3 := by linarith
  have hb : bX x = (edgeV x : ℂ) + Complex.I / 2 := rfl
  have hbB : ((edgeV x : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
    change |((edgeV x : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
  have hlt : ((edgeV x : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by
    have := (etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
    linarith
  have h1 : Aamp δ F (4 * π * c * x / 3) (bX x) = upperAmpOut δ F (4 * π * c * x / 3) (bX x) := by
    rw [hb, Aamp_eq_upperAmp hδ0 hδ10 hbB hlt, upperAmp_eq_upperAmpOut hδ0 hδ10]
  rw [h1]
  set P : ℂ := (1 - ((1 - δ : ℝ) : ℂ) * zetaD (bX x)) ^ (-(1 / 2 : ℂ)) *
    (ampFix (bX x) * Complex.exp (F (bX x)) * (bX x) ^ (1 / 2 : ℂ)) with hP
  set εk := hankelEps ((((4 * π * c * x / 3 : ℝ)) : ℂ) * bX x) with hεk
  set εc := hankelEps ((c : ℂ) * bX x) with hεc
  have hAk : upperAmpOut δ F (4 * π * c * x / 3) (bX x) = P * (1 + εk) := by
    unfold upperAmpOut smoothAmp; rw [hP, hεk]; ring
  have hAc : upperAmpOut δ F c (bX x) = P * (1 + εc) := by
    unfold upperAmpOut smoothAmp; rw [hP, hεc]; ring
  rw [hAk, hAc]
  have hek := norm_hankelEps_edge_le hk0 (edgeV x)
  have hec := norm_hankelEps_edge_le hc0 (edgeV x)
  rw [← hb] at hek hec
  have hk2 : 1 / (2 * (4 * π * c * x / 3)) ≤ 1 / (2 * c) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc2 : 1 / (2 * c) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlow : 1 / 2 ≤ ‖1 + εc‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-εc)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith [hec.1]
  have hP0 := norm_nonneg P
  have hn1 : ‖P * (εk - εc)‖ = ‖P‖ * ‖εk - εc‖ := norm_mul _ _
  have hn2 : ‖P * (1 + εc)‖ = ‖P‖ * ‖1 + εc‖ := norm_mul _ _
  have hn3 : ‖P * (1 + εk)‖ = ‖P‖ * ‖1 + εk‖ := norm_mul _ _
  constructor
  · have e1 : P * (1 + εk) - P * (1 + εc) = P * (εk - εc) := by ring
    rw [e1, hn1, hn2]
    have h2 : ‖εk - εc‖ ≤ 1 / c := by
      calc ‖εk - εc‖ ≤ ‖εk‖ + ‖εc‖ := norm_sub_le _ _
        _ ≤ 1 / (2 * c) + 1 / (2 * c) := add_le_add (hek.1.trans hk2) hec.1
        _ = 1 / c := by field_simp; ring
    have h3 : ‖P‖ ≤ 2 * (‖P‖ * ‖1 + εc‖) := by nlinarith
    calc ‖P‖ * ‖εk - εc‖ ≤ ‖P‖ * (1 / c) := mul_le_mul_of_nonneg_left h2 hP0
      _ = ‖P‖ / c := by ring
      _ ≤ 2 * (‖P‖ * ‖1 + εc‖) / c := div_le_div_of_nonneg_right h3 hc0.le
  · rw [hn3, hn2]
    have : ‖1 + εk‖ ≤ 1 := hek.2
    nlinarith

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
