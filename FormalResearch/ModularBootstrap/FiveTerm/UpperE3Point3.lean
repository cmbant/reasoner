module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Point
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst

/-!
# Complex form of the pointwise Region-II descent (`E3`, third clause)

`-ĥ e^{c'L} = (2/√(x F'(v_x))) (Re (A(b_x) e^{iΩ_x}) + ‖A(b_x)‖ err)` with `Ω_x = 2π c' N(x) - π/2`, and the comparison of the
amplitude `A = A_k` with the `k`-frozen continuation `A₀ = A_c`: `A_k = A_c (1+ε_k)/(1+ε_c)`, `‖A_k - A_c‖ ≤ 2‖A_c‖/c'`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

/-- The descent in complex form. -/
lemma pt_main {δ c x err H r : ℝ} {F : ℂ → ℂ} {C₃ C₄ : ℝ}
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hx : xiStar < x) (hc : 0 < c)
    (hH : -H = Real.sqrt (2 * c / (3 * x)) * r)
    (hr : r = 2 * ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
      (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
        Complex.arg (Aamp δ F (4 * π * c * x / 3) (bX x))) + err)) :
    -H = 2 / √(x * edgeF' (edgeV x)) *
      ((Aamp δ F (4 * π * c * x / 3) (bX x) *
          Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re +
        ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ * err) := by
  set A := Aamp δ F (4 * π * c * x / 3) (bX x) with hA
  have hsat := saddle_phase (c := c) hΦ hx
  have hpref := prefactor_eq (a := ‖A‖) hx hc
  have hΩ : c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 =
      2 * π * c * cumulN x - π / 2 := by rw [hsat]
  rw [hΩ] at hr
  have hRe : (A * Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re =
      ‖A‖ * Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I A]
    rw [mul_assoc, ← Complex.exp_add]
    have : (Complex.arg A : ℂ) * Complex.I + Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ) =
        ((Complex.arg A + (2 * π * c * cumulN x - π / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [add_comm (Complex.arg A)]
  rw [hRe, hH, hr]
  calc Real.sqrt (2 * c / (3 * x)) * (2 * ‖A‖ * √(2 * π / (c * alphaX x)) *
        (Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) + err))
      = (Real.sqrt (2 * c / (3 * x)) * (2 * ‖A‖ * √(2 * π / (c * alphaX x)))) *
        (Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) + err) := by ring
    _ = _ := by rw [hpref]; ring

/-! ### General-weight complex form and algebraic pointwise remainder -/

/-- General-weight descent in complex form (`cts:SDV-upper`, `ctu:upper-transfer`). -/
lemma pt_mainOf (D : UpperDatum) {δ c x err H r : ℝ} {F : ℂ → ℂ} {C₃ C₄ : ℝ}
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hx : xiStar < x) (hc : 0 < c)
    (hH : -H = (Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1)) * r)
    (hr : r = 2 * ‖AampOf D δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
      (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
        Complex.arg (AampOf D δ F (4 * π * c * x / 3) (bX x))) + err)) :
    -H = (2 / √(x * edgeF' (edgeV x)) / x ^ (D.prob.w - 1)) *
      ((AampOf D δ F (4 * π * c * x / 3) (bX x) *
          Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re +
        ‖AampOf D δ F (4 * π * c * x / 3) (bX x)‖ * err) := by
  set A := AampOf D δ F (4 * π * c * x / 3) (bX x) with hA
  have hsat := saddle_phase (c := c) hΦ hx
  have hpref := prefactor_eq (a := ‖A‖) hx hc
  have hΩ : c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 =
      2 * π * c * cumulN x - π / 2 := by rw [hsat]
  rw [hΩ] at hr
  have hRe : (A * Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re =
      ‖A‖ * Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I A]
    rw [mul_assoc, ← Complex.exp_add]
    have : (Complex.arg A : ℂ) * Complex.I + Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ) =
        ((Complex.arg A + (2 * π * c * cumulN x - π / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [add_comm (Complex.arg A)]
  rw [hRe, hH, hr]
  calc (Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1)) *
        (2 * ‖A‖ * √(2 * π / (c * alphaX x)) *
          (Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) + err))
      = (Real.sqrt (2 * c / (3 * x)) * (2 * ‖A‖ * √(2 * π / (c * alphaX x)))) / x ^ (D.prob.w - 1) *
        (Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) + err) := by ring
    _ = _ := by rw [hpref]; ring

/-- Algebraic pointwise remainder at general weight `p` (`x^{-p} · (2x)^p = 2^p`,
arbitrary amplitude bound `|Q| ≤ MQ`, comparison constant `CA`). -/
lemma pt_EOf (p : ℕ) {Hh V ec en c x Q MQ rV m sq D Dr err Cer CV CA : ℝ} {A A₀ e : ℂ}
    (hc : 1 ≤ c) (hx : 0 < x) (hec : ec * en = 1)
    (hH : -(Hh * ec) = (m / x ^ p) * ((A * e).re + ‖A‖ * err))
    (hVw : V * en = (2 * x) ^ p * (Q + rV) / sq) (hsq : 0 < sq)
    (hms : m * ((2 * c * x / 3) / sq) = Real.sqrt c * Real.sqrt D / π)
    (he : ‖e‖ = 1) (hMQ : 0 ≤ MQ) (hQ : |Q| ≤ MQ) (hrV : |rV| ≤ CV / c) (hCV0 : 0 ≤ CV) (hCV : CV ≤ c)
    (herr : |err| ≤ Cer / c) (_hCer0 : 0 ≤ Cer) (_hCA0 : 0 ≤ CA)
    (hAA : ‖A - A₀‖ ≤ CA * ‖A₀‖ / c) (hAn : ‖A‖ ≤ 3 * ‖A₀‖)
    (hD : 0 < D) (hDDr : D ≤ Dr) :
    |Hh * V * (2 * c * x / 3) -
        (-Real.sqrt c * ((((2 : ℝ) ^ p * Q * Real.sqrt D / π : ℝ) : ℂ) * A₀ * e).re)| ≤
      (2 : ℝ) ^ p * (Real.sqrt Dr / π) * (MQ * CA + 3 * CV + 3 * (MQ + 1) * Cer) * ‖A₀‖ / Real.sqrt c := by
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsc2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  set RA : ℝ := (A * e).re with hRA
  set R0 : ℝ := (A₀ * e).re with hR0
  have hxp_cancel : (2 * x) ^ p / x ^ p = (2 : ℝ) ^ p := by
    rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero p hx.ne')]
  have hG : Hh * V * (2 * c * x / 3) =
      -((2 : ℝ) ^ p * (Real.sqrt c * Real.sqrt D / π)) * ((Q + rV) * (RA + ‖A‖ * err)) := by
    have h1 : Hh * V = (Hh * ec) * (V * en) := by
      calc Hh * V = Hh * V * (ec * en) := by rw [hec, mul_one]
        _ = _ := by ring
    rw [h1, show Hh * ec = -((m / x ^ p) * (RA + ‖A‖ * err)) by rw [← hH]; ring, hVw]
    have hstep : -((m / x ^ p) * (RA + ‖A‖ * err)) * ((2 * x) ^ p * (Q + rV) / sq) * (2 * c * x / 3) =
        -((2 * x) ^ p / x ^ p) * (m * ((2 * c * x / 3) / sq)) * ((Q + rV) * (RA + ‖A‖ * err)) := by
      field_simp [hsq.ne', pow_ne_zero p hx.ne']
    rw [hstep, hxp_cancel, hms]; ring
  have hmain : ((((2 : ℝ) ^ p * Q * Real.sqrt D / π : ℝ) : ℂ) * A₀ * e).re =
      (2 : ℝ) ^ p * Q * Real.sqrt D / π * R0 := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [hG, hmain]
  have hdiff : |RA - R0| ≤ CA * ‖A₀‖ / c := by
    have : RA - R0 = ((A - A₀) * e).re := by rw [hRA, hR0, sub_mul, Complex.sub_re]
    rw [this]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, he, mul_one]; exact hAA
  have hRAb : |RA| ≤ 3 * ‖A₀‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, he, mul_one]; exact hAn
  have hrVc : CV / c ≤ 1 := (div_le_one hc0).mpr hCV
  have hQr : |Q + rV| ≤ MQ + 1 :=
    (abs_add_le _ _).trans (add_le_add hQ (hrV.trans hrVc))
  have hA0 : 0 ≤ ‖A₀‖ := norm_nonneg _
  have hbr : |Q * (RA - R0) + rV * RA + (Q + rV) * (‖A‖ * err)| ≤
      ‖A₀‖ / c * (MQ * CA + 3 * CV + 3 * (MQ + 1) * Cer) := by
    have t1 : |Q * (RA - R0)| ≤ MQ * (CA * ‖A₀‖ / c) := by
      rw [abs_mul]; exact mul_le_mul hQ hdiff (abs_nonneg _) hMQ
    have t2 : |rV * RA| ≤ CV / c * (3 * ‖A₀‖) := by
      rw [abs_mul]; exact mul_le_mul hrV hRAb (abs_nonneg _) (by positivity)
    have t3 : |(Q + rV) * (‖A‖ * err)| ≤ (MQ + 1) * (3 * ‖A₀‖ * (Cer / c)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg A)]
      exact mul_le_mul hQr (mul_le_mul hAn herr (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    calc _ ≤ |Q * (RA - R0) + rV * RA| + |(Q + rV) * (‖A‖ * err)| := abs_add_le _ _
      _ ≤ |Q * (RA - R0)| + |rV * RA| + |(Q + rV) * (‖A‖ * err)| := by
          have := abs_add_le (Q * (RA - R0)) (rV * RA); linarith
      _ ≤ MQ * (CA * ‖A₀‖ / c) + CV / c * (3 * ‖A₀‖) + (MQ + 1) * (3 * ‖A₀‖ * (Cer / c)) := by linarith
      _ = ‖A₀‖ / c * (MQ * CA + 3 * CV + 3 * (MQ + 1) * Cer) := by field_simp
  have hgoal : -((2 : ℝ) ^ p * (Real.sqrt c * Real.sqrt D / π)) * ((Q + rV) * (RA + ‖A‖ * err)) -
      (-Real.sqrt c * ((2 : ℝ) ^ p * Q * Real.sqrt D / π * R0)) =
      -((2 : ℝ) ^ p * (Real.sqrt c * Real.sqrt D / π)) * (Q * (RA - R0) + rV * RA + (Q + rV) * (‖A‖ * err)) := by
    ring
  rw [hgoal, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hsDle : Real.sqrt D ≤ Real.sqrt Dr := Real.sqrt_le_sqrt hDDr
  calc (2 : ℝ) ^ p * (Real.sqrt c * Real.sqrt D / π) * |Q * (RA - R0) + rV * RA + (Q + rV) * (‖A‖ * err)|
      ≤ (2 : ℝ) ^ p * (Real.sqrt c * Real.sqrt Dr / π) * (‖A₀‖ / c * (MQ * CA + 3 * CV + 3 * (MQ + 1) * Cer)) := by
        refine mul_le_mul ?_ hbr (abs_nonneg _) (by positivity)
        gcongr
    _ = (2 : ℝ) ^ p * (Real.sqrt Dr / π) * (MQ * CA + 3 * CV + 3 * (MQ + 1) * Cer) * ‖A₀‖ / Real.sqrt c := by
        have h2 : Real.sqrt c ^ 2 = c := by rw [pow_two]; exact hsc2
        field_simp; rw [h2]; ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
