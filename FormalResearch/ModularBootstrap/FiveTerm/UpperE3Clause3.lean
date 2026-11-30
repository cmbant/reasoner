module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Assemble
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3AmpDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Amp3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3VRep
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3PtE
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3AmpDecay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton

/-!
# `E3`, third clause: the signed band integral `|∫_{t ≥ t(x_split)} ĥ_0 V| ≤ C c'^{-4/3} F_c` (`cts:SDV-upper`)

The change of variables `t = c'x²/3` turns the integral into `∫_{x ≥ x_s} g(c'x²/3)(2c'x/3) dx` with
`g(c'x²/3)(2c'x/3) = -√c' Re(W e^{iΩ}) + E`, `W = ρ̃ A₀(b_x)`, `Ω = 2π c' N(x) - π/2` (`ρ̃ = Q √ρ_U'/π`,
`A₀ = upperAmpOut δ F c'` the `k`-frozen continuation of the amplitude), `|E| ≤ K_E c'^{-1/2} e^{-πx}`.  One integration by
parts (`ibp_osc`, `Ω' ≥ (4π/3) c' gap`, `|Ω''| ≤ π c' ρ_U'(x_g)`) gives `O(c'^{-1/2})`, and `c'^{-4/3} F_c = const · c'^{-1/2}`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Membership

lemma exp_poly_le {x : ℝ} (hx : 0 ≤ x) : (1 + x) * Real.exp (-(2 * π * x)) ≤ Real.exp (-(π * x)) := by
  have hpi := Real.pi_gt_three
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) * Real.exp (-(2 * π * x)) ≤ Real.exp x * Real.exp (-(2 * π * x)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (x + -(2 * π * x)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(π * x)) := Real.exp_le_exp.mpr (by nlinarith)

lemma exp2_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(2 * π * x)) ≤ Real.exp (-(π * x)) :=
  Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])

lemma Qfun_mem {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Qfun x ∧ Qfun x ≤ 1 := by
  have h1 : Real.exp (-(4 * π * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h2 := Real.exp_pos (-(4 * π * x))
  refine ⟨sq_nonneg _, ?_⟩
  unfold Qfun; nlinarith

lemma target_eq {c : ℝ} (hc : 0 < c) : c ^ (-(4 / 3) : ℝ) * FcVir c = FcConst / Real.sqrt c := by
  rw [FcVir_eq hc, ← mul_assoc, mul_comm (c ^ (-(4 / 3) : ℝ)) FcConst, mul_assoc, ← Real.rpow_add hc,
    Real.sqrt_eq_rpow, show (-(4 / 3 : ℝ) + 5 / 6) = -(1 / 2) by norm_num, Real.rpow_neg hc.le]
  ring

lemma edgeV_ge' {x : ℝ} (hx : xiStar < x) : x - xiStar ≤ edgeV x := by
  rw [edgeV_eq_rhoU hx.le]
  have := rhoU_ge_linear_of_ge hx.le
  linarith

/-- The pointwise remainder bound of the band integrand. -/
lemma pt_bound {P : UpperParams} {c d x δ gap err Cer CV W₀ Dr : ℝ} {F : ℂ → ℂ} {C₃ C₄ : ℝ}
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hgap : 0 < gap) (hx : xiStar + gap ≤ x)
    (hc : 1 ≤ c) (hCVdef : CV = 96 + 60 / (xiStar + gap)) (hCV : CV ≤ c) (hCV' : 48 + 4 / (xiStar + gap) ≤ c)
    (hδ0 : 0 < δ) (hδ10 : δ < 1 / 10)
    (hH : -(hhatProf P c d x * Real.exp (c * Lfun x)) = Real.sqrt (2 * c / (3 * x)) *
        (2 * ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
          (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
            Complex.arg (Aamp δ F (4 * π * c * x / 3) (bX x))) + err)))
    (herr : |err| ≤ Cer / c) (hCer0 : 0 ≤ Cer)
    (hAb : ∀ v : ℝ, gap ≤ v → ‖upperAmpOut δ F c ((v : ℂ) + Complex.I / 2)‖ ≤ W₀ * Real.exp (-(2 * π * v)))
    (hW₀ : 0 ≤ W₀) (hDr : Dr = rhoUDeriv (xiStar + gap)) :
    |hhatProf P c d x * Vker c (c * x ^ 2 / 3) * (2 * c * x / 3) -
        (-Real.sqrt c * ((((rhoT x : ℝ) : ℂ)) * upperAmpOut δ F c (bX x) *
          Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re)| ≤
      Real.sqrt Dr / π * (2 + 2 * CV + 4 * Cer) * (9 * W₀ * Real.exp (-(π * x))) / Real.sqrt c := by
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hxs : xiStar < x := by linarith
  have hx0 : 0 < x := lt_trans xiStar_pos hxs
  have hxg : 0 < xiStar + gap := by linarith [xiStar_pos]
  have hpm := pt_main (δ := δ) (c := c) (x := x) (err := err) hΦ hxs hc0 hH rfl
  obtain ⟨hAA, hAn⟩ := A_cmp (δ := δ) (F := F) hδ0 hδ10 hxs hc
  obtain ⟨rV, hrV, hVw⟩ := V_rep (c := c) (x := x) (xs := xiStar + gap) hxg hx (by linarith)
  have hms := weight_ms hxs hc0
  have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hxs)
  have hDDr : rhoUDeriv x ≤ Dr := by
    rw [hDr]
    exact rhoUDeriv_strictAntiOn.antitoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hxs) hx
  have hQ := Qfun_mem hx0.le
  have hLpos : 0 < c * Lfun x := by unfold Lfun; positivity
  have hsq : 0 < √(2 * π * (c * Lfun x)) := Real.sqrt_pos.mpr (by positivity)
  have hCV0 : 0 ≤ CV := by rw [hCVdef]; positivity
  rw [← hCVdef] at hrV
  have key := pt_E (Hh := hhatProf P c d x) (V := Vker c (c * x ^ 2 / 3)) (ec := Real.exp (c * Lfun x))
    (en := Real.exp (-(c * Lfun x))) (c := c) (x := x) (Q := Qfun x) (rV := rV)
    (m := 2 / √(x * edgeF' (edgeV x))) (sq := √(2 * π * (c * Lfun x))) (D := rhoUDeriv x) (Dr := Dr) (err := err)
    (Cer := Cer) (CV := CV) (A := Aamp δ F (4 * π * c * x / 3) (bX x))
    (A₀ := upperAmpOut δ F c (bX x)) (e := Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ)))
    hc (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) hpm hVw hsq hms
    (by rw [Complex.norm_exp_I_mul_ofReal]) hQ.1 hQ.2 hrV hCV0 hCV herr hCer0 hAA hAn hD hDDr
  have hvg : gap ≤ edgeV x := by
    have := edgeV_ge' hxs; linarith
  have hA0 : ‖upperAmpOut δ F c (bX x)‖ ≤ 9 * W₀ * Real.exp (-(π * x)) := by
    have h1 := hAb (edgeV x) hvg
    have h2 := edgeV_ge hxs
    have h3 : Real.exp (-(2 * π * edgeV x)) ≤ 9 * Real.exp (-(2 * π * x)) := by
      have h2' : -(2 * π * edgeV x) ≤ -(2 * π * x) + 2 * Real.log 3 := by
        have : 2 * π * (x - Real.log 3 / π) ≤ 2 * π * edgeV x := by
          apply mul_le_mul_of_nonneg_left h2; positivity
        have e : 2 * π * (x - Real.log 3 / π) = 2 * π * x - 2 * Real.log 3 := by field_simp
        linarith
      calc Real.exp (-(2 * π * edgeV x)) ≤ Real.exp (-(2 * π * x) + 2 * Real.log 3) := Real.exp_le_exp.mpr h2'
        _ = 9 * Real.exp (-(2 * π * x)) := by
            rw [Real.exp_add, show (2 : ℝ) * Real.log 3 = Real.log 9 by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
            ring
    calc ‖upperAmpOut δ F c (bX x)‖ ≤ W₀ * Real.exp (-(2 * π * edgeV x)) := h1
      _ ≤ W₀ * (9 * Real.exp (-(2 * π * x))) := mul_le_mul_of_nonneg_left h3 hW₀
      _ ≤ W₀ * (9 * Real.exp (-(π * x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp2_le hx0.le) (by norm_num)) hW₀
      _ = 9 * W₀ * Real.exp (-(π * x)) := by ring
  have hrt : (((rhoT x : ℝ) : ℂ)) = (((Qfun x * Real.sqrt (rhoUDeriv x) / π : ℝ) : ℂ)) := rfl
  rw [hrt]
  refine key.trans ?_
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hK : 0 ≤ Real.sqrt Dr / π * (2 + 2 * CV + 4 * Cer) := by
    have : 0 ≤ Cer := hCer0
    positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA0 hK) hsc.le

lemma exp_edge_le {x : ℝ} (hxs : xiStar < x) : Real.exp (-(2 * π * edgeV x)) ≤ 9 * Real.exp (-(2 * π * x)) := by
  have hpi := Real.pi_pos
  have h2 := edgeV_ge hxs
  have h2' : -(2 * π * edgeV x) ≤ -(2 * π * x) + 2 * Real.log 3 := by
    have : 2 * π * (x - Real.log 3 / π) ≤ 2 * π * edgeV x := by
      apply mul_le_mul_of_nonneg_left h2; positivity
    have e : 2 * π * (x - Real.log 3 / π) = 2 * π * x - 2 * Real.log 3 := by field_simp
    linarith
  calc Real.exp (-(2 * π * edgeV x)) ≤ Real.exp (-(2 * π * x) + 2 * Real.log 3) := Real.exp_le_exp.mpr h2'
    _ = 9 * Real.exp (-(2 * π * x)) := by
        rw [Real.exp_add, show (2 : ℝ) * Real.log 3 = Real.log 9 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
        ring

/-- Derivative and bounds of the weight `W(x) = ρ̃(x) A₀(b_x)` on the ray. -/
lemma W_data {δ c x gap Kρ W₀ W₁ Dr : ℝ} {F : ℂ → ℂ} (hgap : 0 < gap) (hx : xiStar + gap ≤ x) (hc0 : 0 < c)
    (hδ0 : 0 < δ) (hδ40 : δ < 1 / 40) (hFd : DifferentiableOn ℂ F (bandUpper (1 / 8)))
    (hAb : ∀ v : ℝ, gap ≤ v → ‖upperAmpOut δ F c ((v : ℂ) + Complex.I / 2)‖ ≤ W₀ * Real.exp (-(2 * π * v)) ∧
      ‖deriv (upperAmpOut δ F c) ((v : ℂ) + Complex.I / 2)‖ ≤ W₁ * Real.exp (-(2 * π * v)))
    (hρ : ∀ y : ℝ, xiStar + gap ≤ y → |rhoT y| ≤ Kρ ∧ |rhoT' y| ≤ Kρ * (1 + y))
    (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (hKρ : 0 ≤ Kρ) (hDr : Dr = rhoUDeriv (xiStar + gap)) :
    ∃ W' : ℂ, HasDerivAt (fun y : ℝ => ((rhoT y : ℝ) : ℂ) * upperAmpOut δ F c (bX y)) W' x ∧
      ‖((rhoT x : ℝ) : ℂ) * upperAmpOut δ F c (bX x)‖ ≤ 9 * Kρ * W₀ * Real.exp (-(π * x)) ∧
      ‖W'‖ ≤ 9 * Kρ * (W₀ + W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) := by
  have hpi := Real.pi_pos
  have hxs : xiStar < x := by linarith
  have hx0 : 0 < x := lt_trans xiStar_pos hxs
  have hvg : gap ≤ edgeV x := by have := edgeV_ge' hxs; linarith
  have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hxs)
  have hDDr : rhoUDeriv x ≤ Dr := by
    rw [hDr]
    exact rhoUDeriv_strictAntiOn.antitoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hxs) hx
  have hbX : bX x = (edgeV x : ℂ) + Complex.I / 2 := rfl
  have hbS : bX x ∈ outerStrip (gap / 2) := by
    refine ⟨?_, ?_⟩
    · simp [bX]
    · have : (bX x).re = edgeV x := by simp [bX]
      rw [this, abs_of_pos (by linarith)]; linarith
  have hhol := differentiableOn_upperAmpOut (ρ₀ := gap / 2) (by positivity) hδ0 hδ40 hFd hc0
  have hdA : HasDerivAt (upperAmpOut δ F c) (deriv (upperAmpOut δ F c) (bX x)) (bX x) :=
    (hhol.differentiableAt ((isOpen_outerStrip _).mem_nhds hbS)).hasDerivAt
  have hbd : HasDerivAt (fun y : ℝ => bX y) (((3 / 4 * rhoUDeriv x : ℝ) : ℂ)) x := by
    have := ((hasDerivAt_edgeV hxs).ofReal_comp).add_const (Complex.I / 2)
    exact this
  have hcomp := hdA.scomp x hbd
  have hρd := (hasDerivAt_rhoT hxs).ofReal_comp
  have hprod := hρd.mul hcomp
  have h9 := exp_edge_le hxs
  have h9' : Real.exp (-(2 * π * edgeV x)) ≤ 9 * Real.exp (-(π * x)) :=
    h9.trans (mul_le_mul_of_nonneg_left (exp2_le hx0.le) (by norm_num))
  obtain ⟨hA, hdA'⟩ := hAb (edgeV x) hvg
  obtain ⟨hρ1, hρ2⟩ := hρ x hx
  have hA9 : ‖upperAmpOut δ F c (bX x)‖ ≤ W₀ * (9 * Real.exp (-(2 * π * x))) :=
    hA.trans (mul_le_mul_of_nonneg_left h9 hW₀)
  have hdA9 : ‖deriv (upperAmpOut δ F c) (bX x)‖ ≤ W₁ * (9 * Real.exp (-(π * x))) :=
    hdA'.trans (mul_le_mul_of_nonneg_left h9' hW₁)
  refine ⟨_, hprod, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |rhoT x| * ‖upperAmpOut δ F c (bX x)‖ ≤ Kρ * (W₀ * (9 * Real.exp (-(π * x)))) :=
          mul_le_mul hρ1 (hA.trans (mul_le_mul_of_nonneg_left h9' hW₀)) (norm_nonneg _) hKρ
      _ = 9 * Kρ * W₀ * Real.exp (-(π * x)) := by ring
  · simp only [Function.comp, smul_eq_mul]
    have hn1 : ‖((rhoT' x : ℝ) : ℂ) * upperAmpOut δ F c (bX x)‖ ≤ 9 * Kρ * W₀ * Real.exp (-(π * x)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |rhoT' x| * ‖upperAmpOut δ F c (bX x)‖ ≤ (Kρ * (1 + x)) * (W₀ * (9 * Real.exp (-(2 * π * x)))) :=
            mul_le_mul hρ2 hA9 (norm_nonneg _) (by positivity)
        _ = 9 * Kρ * W₀ * ((1 + x) * Real.exp (-(2 * π * x))) := by ring
        _ ≤ 9 * Kρ * W₀ * Real.exp (-(π * x)) :=
            mul_le_mul_of_nonneg_left (exp_poly_le hx0.le) (by positivity)
    have hn2 : ‖((rhoT x : ℝ) : ℂ) * (((3 / 4 * rhoUDeriv x : ℝ) : ℂ) * deriv (upperAmpOut δ F c) (bX x))‖ ≤
        9 * Kρ * (W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 3 / 4 * rhoUDeriv x)]
      have h34 : 3 / 4 * rhoUDeriv x ≤ 3 / 4 * Dr := by linarith
      have hD34 : 0 ≤ 3 / 4 * rhoUDeriv x := by linarith
      have hDr34 : 0 ≤ 3 / 4 * Dr := by linarith
      calc |rhoT x| * ((3 / 4 * rhoUDeriv x) * ‖deriv (upperAmpOut δ F c) (bX x)‖)
          ≤ Kρ * ((3 / 4 * Dr) * (W₁ * (9 * Real.exp (-(π * x))))) :=
            mul_le_mul hρ1 (mul_le_mul h34 hdA9 (norm_nonneg _) hDr34) (mul_nonneg hD34 (norm_nonneg _)) hKρ
        _ = 9 * Kρ * (W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 9 * Kρ * W₀ * Real.exp (-(π * x)) + 9 * Kρ * (W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) :=
          add_le_add hn1 hn2
      _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
