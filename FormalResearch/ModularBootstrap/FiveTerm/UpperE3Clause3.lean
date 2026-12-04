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
  FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.Crossing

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

lemma integrableOn_exp_pi (K a : ℝ) : IntegrableOn (fun x : ℝ => K * Real.exp (-(π * x))) (Ioi a) := by
  have := (integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) a).const_mul K
  have h : (fun x : ℝ => K * Real.exp (-(π * x))) = fun x => K * Real.exp (-π * x) := by
    funext x; rw [neg_mul]
  rw [h]; exact this

lemma integral_exp_pi (K : ℝ) {a : ℝ} :
    ∫ x in Ioi a, K * Real.exp (-(π * x)) = K * Real.exp (-(π * a)) / π := by
  have hpi := Real.pi_pos
  have := integral_exp_mul_Ioi (a := -π) (by linarith) a
  rw [integral_const_mul]
  simp only [neg_mul] at this ⊢
  rw [this]
  field_simp

lemma integral_exp_pi_le (K : ℝ) (hK : 0 ≤ K) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, K * Real.exp (-(π * x)) ≤ K / π := by
  rw [integral_exp_pi K]
  have hpi := Real.pi_pos
  have : Real.exp (-(π * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc K * Real.exp (-(π * a)) / π ≤ K * 1 / π :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hK) hpi.le
    _ = K / π := by rw [mul_one]

/-- **`E3`, third clause, conditional on the integrability inputs** (which `e3_clause2` supplies). -/
theorem e3_clause3_cond (h₁ : E1) (h₂ : E2) :
    UniformEst fun _ C P c d =>
      IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t)
        (Ici (c / 3 * xsplit P.toCutoffParams c ^ 2)) →
      Integrable (radialLift 1 (envProfile c (h0Vir P c d))) →
      |∫ t in Ici (c / 3 * xsplit P.toCutoffParams c ^ 2),
          hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t| ≤
        C * c ^ (-(4 / 3) : ℝ) * FcVir c := by
  obtain ⟨rc, hrc, hcomb⟩ := e3_comb_rep h₁ h₂
  choose! Kst Cer hKst using e3_descent_clean
  obtain ⟨C₃, C₄, hΦall⟩ := edgePhaseData_blaschke
  have hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke := hΦall _ (by norm_num) (by norm_num)
  refine ⟨rc, hrc, fun rs hrs hsr => ?_⟩
  obtain ⟨Rc, hRc, hcP⟩ := hcomb rs hrs hsr
  refine ⟨⟨min Rc.ν0max (kTip / 10), fun ν => max (Rc.Kmin ν) (Kst (xsplitGap ν)), Rc.CIlin, Rc.n0min⟩,
    lt_min hRc (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  have hPc : Rc.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), (le_max_left _ _).trans hP0.2⟩
  have hν10 : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  have hKδ : Kst (xsplitGap P0.ν0) ≤ P0.Kδ := (le_max_right _ _).trans hP0.2
  obtain ⟨C_c, hC_c, hcP'⟩ := hcP P0 hPc
  have hr : 0 < xsplitGap P0.ν0 := xsplitGap_pos P0.ν0_pos
  obtain ⟨-, hCer0, hdesc⟩ := hKst (xsplitGap P0.ν0) hr
  obtain ⟨n₀, hn₀1, hn₀⟩ := hdesc P0.Kδ hKδ
  obtain ⟨c₃, hc₃1, hc₃⟩ := xsplit_ge_explicit P0 hν10
  have hCc0 : 0 < C_c := by linarith
  obtain ⟨cl, hcl1, hcl⟩ := UpperE1.lam_le_of_large (show 0 < 1 / C_c by positivity)
  obtain ⟨c₄, hc₄⟩ := eventually_atTop.mp ((tendsto_K_log_div (K := P0.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)))
  have hpi := Real.pi_pos
  -- constants (depending on `P0.ν0` only)
  set gap : ℝ := xsplitGap P0.ν0 with hgap
  obtain ⟨W₀, W₁, hW₀, hW₁, hAb⟩ := upperAmpOut_edge_bounds (r := gap) (M := 1) hr
  obtain ⟨Kρ, hKρ, hρb⟩ := rhoT_bounds hr
  set xg : ℝ := xiStar + gap with hxgdef
  have hxg : 0 < xg := by have := xiStar_pos; positivity
  set Dr : ℝ := rhoUDeriv xg with hDrdef
  have hDr0 : 4 / 3 < Dr := rhoUDeriv_ge (by linarith)
  set CV : ℝ := 96 + 60 / xg with hCVdef
  have hCV0 : 0 ≤ CV := by positivity
  set κ0 : ℝ := 4 * π / 3 * gap with hκ0
  have hκ00 : 0 < κ0 := by positivity
  set Λ0 : ℝ := π * Dr with hΛ0
  set K₁ : ℝ := 9 * Kρ * W₀ with hK₁
  set K₂ : ℝ := 9 * Kρ * (W₀ + W₁ * (3 / 4 * Dr)) with hK₂
  set KE : ℝ := Real.sqrt Dr / π * (2 + 2 * CV + 4 * Cer gap) * (9 * W₀) with hKE
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hKE0 : 0 ≤ KE := by positivity
  set Kfin : ℝ := K₁ / κ0 + K₂ / (π * κ0) + Λ0 * K₁ / (π * κ0 ^ 2) + KE / π with hKfin
  refine ⟨max 1 (Kfin / FcConst), le_max_left _ _, fun P hP hPR D hD => ?_⟩
  subst hP
  obtain ⟨c₂, hc₂⟩ := hcP' P rfl ⟨hPc, hPR.2.1, hPR.2.2⟩ D hD
  refine ⟨max (max (max (max c₂ c₃) c₄) (max (max n₀ cl) 1)) (max CV (48 + 4 / xg)), fun c hc d hd => ?_⟩
  intro hint hlift
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hc)))
  have hc3 : c₃ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hc)))
  have hc4 : c₄ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcn : n₀ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hc)))
  have hccl : cl ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hc)))
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hcCV : CV ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcCV' : 48 + 4 / xg ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  obtain ⟨-, hδ0, hδ10, hlam1, F, hF, hFb, hFherm, hFre, hrep⟩ := hc₂ c hc2 d hd
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hsmall : C_c * lam c ≤ 1 := by
    have := hcl c hccl
    calc C_c * lam c ≤ C_c * (1 / C_c) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 := by
          have : C_c ≠ 0 := by linarith
          field_simp
  have hFD := combData_of_small hF hFb hFherm hsmall
  have hδ40 : delta P.toCutoffParams c < 1 / 40 := by rw [hδK]; exact hc₄ c hc4
  set δ : ℝ := delta P.toCutoffParams c with hδdef
  set xs : ℝ := xsplit P.toCutoffParams c with hxsdef
  have hxsg : xg ≤ xs := hc₃ c hc3
  have hxs0 : 0 < xs := lt_of_lt_of_le hxg hxsg
  have hFb1 : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ 1 := fun b hb => (hFD.bd b hb.le).1
  have hAb' := fun v hv => hAb δ hδ0 hδ40 F c hc0 hF hFb1 v hv
  -- the descent identity at every `x ≥ x_s`
  have hHx : ∀ x : ℝ, xs ≤ x → ∃ err : ℝ, |err| ≤ Cer gap / c ∧
      -(hhatProf P c d x * Real.exp (c * Lfun x)) = Real.sqrt (2 * c / (3 * x)) *
        (2 * ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
          (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
            Complex.arg (Aamp δ F (4 * π * c * x / 3) (bX x))) + err)) := by
    intro x hx
    have hrx : xiStar + gap ≤ x := hxsg.trans hx
    have hxs' : xiStar < x := by linarith
    have hx0 : 0 < x := lt_trans xiStar_pos hxs'
    obtain ⟨err, herr, hedge⟩ := hn₀ (δ := δ) (n := c) (x := x) (k := 4 * π * c * x / 3)
      (F := F) hcn hδK hrx rfl hFD
    refine ⟨err, herr, ?_⟩
    have hrep' := hrep x hx0
    have hI : (∫ v : ℝ, starRingEnd ℂ (upperAmp δ F (4 * π * c * x / 3) ((v : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ))) =
        ∫ v : ℝ, starRingEnd ℂ (Aamp δ F (4 * π * c * x / 3) ((v : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
        change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
      have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by
        have := (etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1
        simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
        linarith
      simp only [Aamp_eq_upperAmp hδ0 hδ10 hb hlt]
    have hrep'' := hrep'
    rw [hI] at hrep''
    have hR := rep_eq_of_real hΦ (by norm_num : (0 : ℝ) ≤ 1 / 32) hrep'' hedge
    rw [← neg_mul]; exact hR
  -- the decomposition of the integrand
  set Ωf : ℝ → ℝ := fun x => 2 * π * c * cumulN x - π / 2 with hΩf
  set Wf : ℝ → ℂ := fun y => ((rhoT y : ℝ) : ℂ) * upperAmpOut δ F c (bX y) with hWf
  set Eb : ℝ → ℝ := fun x => KE / Real.sqrt c * Real.exp (-(π * x)) with hEbdef
  set Ef : ℝ → ℝ := fun x => hhatProf P c d x * Vker c (c * x ^ 2 / 3) * (2 * c * x / 3) -
      (-Real.sqrt c * (Wf x * Complex.exp (Complex.I * (Ωf x : ℂ))).re) with hEf
  have hEb : ∀ x ∈ Ici xs, |Ef x| ≤ Eb x := by
    intro x hx
    obtain ⟨err, herr, hH⟩ := hHx x hx
    have := pt_bound (P := P) (c := c) (d := d) (x := x) (δ := δ) (gap := gap) (err := err) (Cer := Cer gap)
      (CV := CV) (W₀ := W₀) (Dr := Dr) (F := F) hΦ hr (hxsg.trans hx) hc1 hCVdef hcCV hcCV' hδ0 hδ10 hH herr
      hCer0 (fun v hv => (hAb' v hv).1) hW₀ hDrdef
    refine this.trans (le_of_eq ?_)
    simp only [hEbdef, hKE]
    ring
  have hWd : ∀ x ∈ Ici xs, ∃ W' : ℂ, HasDerivAt Wf W' x ∧ ‖Wf x‖ ≤ K₁ * Real.exp (-(π * x)) ∧
      ‖W'‖ ≤ K₂ * Real.exp (-(π * x)) := by
    intro x hx
    obtain ⟨W', h1, h2, h3⟩ := W_data (δ := δ) (c := c) (x := x) (gap := gap) (Kρ := Kρ) (W₀ := W₀) (W₁ := W₁)
      (Dr := Dr) (F := F) hr (hxsg.trans hx) hc0 hδ0 hδ40 hF hAb' (fun y hy => hρb y hy) hW₀ hW₁ hKρ hDrdef
    exact ⟨W', h1, h2, h3⟩
  choose! W' hW'd hW'b hW'b2 using hWd
  have hΩd : ∀ x ∈ Ici xs, HasDerivAt Ωf (π * c * rhoU x) x := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    have := ((hasDerivAt_cumulN hxs').const_mul (2 * π * c)).sub_const (π / 2)
    exact this.congr_deriv (by ring)
  have hΩ'd : ∀ x ∈ Ici xs, HasDerivAt (fun y => π * c * rhoU y) (π * c * rhoUDeriv x) x := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    exact (hasDerivAt_rhoU hxs').const_mul (π * c)
  have hκ : ∀ x ∈ Ici xs, κ0 * c ≤ π * c * rhoU x := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    have h1 := rhoU_ge_linear_of_ge hxs'.le
    have h2 : gap ≤ x - xiStar := by have := hxsg.trans hx; linarith
    have h3 : 0 ≤ π * c := by positivity
    calc κ0 * c = π * c * (4 / 3 * gap) := by rw [hκ0]; ring
      _ ≤ π * c * rhoU x := mul_le_mul_of_nonneg_left (by linarith) h3
  have hΛ : ∀ x ∈ Ici xs, |π * c * rhoUDeriv x| ≤ Λ0 * c := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hxs')
    have hDDr : rhoUDeriv x ≤ Dr :=
      rhoUDeriv_strictAntiOn.antitoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hxs') (hxsg.trans hx)
    rw [abs_of_nonneg (by positivity)]
    calc π * c * rhoUDeriv x ≤ π * c * Dr := mul_le_mul_of_nonneg_left hDDr (by positivity)
      _ = Λ0 * c := by rw [hΛ0]; ring
  have hg_cont : ContinuousOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t)
      (Ici 0) := by
    have hint' : Integrable (radialLift srcVir.w (envProfile c (h0Vir P c d))) := hlift
    exact (continuousOn_hankelTransform (by norm_num [srcVir]) hint').mul (continuous_Vker c).continuousOn
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(π * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpi))
  have hBw0 : Tendsto (fun x : ℝ => K₁ * Real.exp (-(π * x))) atTop (𝓝 0) := by
    simpa using hexp0.const_mul K₁
  have hdet := clause3_det (c := c) (xs := xs) (κ := κ0 * c) (Λ := Λ0 * c)
    (g := fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) (E := Ef)
    (Bw := fun x => K₁ * Real.exp (-(π * x))) (Bw' := fun x => K₂ * Real.exp (-(π * x))) (Eb := Eb)
    (Ω := Ωf) (Ω' := fun x => π * c * rhoU x) (Ω'' := fun x => π * c * rhoUDeriv x) (W := Wf) (W' := W')
    hc0 hxs0 (by positivity) hg_cont hint hW'd hΩd hΩ'd hκ hΛ hW'b hW'b2 (integrableOn_exp_pi K₁ xs)
    (integrableOn_exp_pi K₂ xs) hBw0 (integrableOn_exp_pi (KE / Real.sqrt c) xs)
    (fun x hx => by simp only [hEf, hhatProf]; ring) hEb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
  have hxs_nn : 0 ≤ xs := hxs0.le
  have i1 := integral_exp_pi_le K₁ hK₁0 hxs_nn
  have i2 := integral_exp_pi_le K₂ hK₂0 hxs_nn
  have i3 := integral_exp_pi_le (KE / Real.sqrt c) (by positivity) hxs_nn
  have b1 : K₁ * Real.exp (-(π * xs)) ≤ K₁ := by
    have : Real.exp (-(π * xs)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hpi.le hxs_nn])
    exact mul_le_of_le_one_right hK₁0 this
  have hκc : 0 < κ0 * c := by positivity
  have step : Real.sqrt c * (K₁ * Real.exp (-(π * xs)) / (κ0 * c) +
        (∫ x in Ioi xs, K₂ * Real.exp (-(π * x))) / (κ0 * c) +
        Λ0 * c / (κ0 * c) ^ 2 * ∫ x in Ioi xs, K₁ * Real.exp (-(π * x))) +
      ∫ x in Ioi xs, Eb x ≤
      Real.sqrt c * (K₁ / (κ0 * c) + (K₂ / π) / (κ0 * c) + Λ0 * c / (κ0 * c) ^ 2 * (K₁ / π)) +
        (KE / Real.sqrt c) / π :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (div_le_div_of_nonneg_right b1 hκc.le)
      (div_le_div_of_nonneg_right i2 hκc.le)) (mul_le_mul_of_nonneg_left i1 (by positivity))) hsc.le) i3
  have key : ∀ s : ℝ, 0 < s → s * (K₁ / (κ0 * s ^ 2) + (K₂ / π) / (κ0 * s ^ 2) +
      Λ0 * s ^ 2 / (κ0 * s ^ 2) ^ 2 * (K₁ / π)) + (KE / s) / π = Kfin / s := by
    intro s hs
    rw [hKfin]
    field_simp
  have hkey := key (Real.sqrt c) hsc
  rw [hsc2] at hkey
  have hFc := FcConst_pos
  have hCmax : Kfin ≤ max 1 (Kfin / FcConst) * FcConst := by
    calc Kfin = Kfin / FcConst * FcConst := by field_simp
      _ ≤ max 1 (Kfin / FcConst) * FcConst :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hFc.le
  refine hdet.trans ?_
  rw [mul_assoc (max 1 (Kfin / FcConst)), target_eq hc0]
  refine step.trans ?_
  rw [hkey, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hCmax hsc.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause3_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause3_cond

/-! ### General-weight third clause (`D : UpperDatum`) -/

lemma FcOf_eq (D : UpperDatum) {c : ℝ} (hc : 0 < c) :
    FcOf D c = FcConstOf D * c ^ (5 / 6 : ℝ) := by
  have hk := kTip_pos
  have hkc : 0 < kTip * c := mul_pos hk hc
  have hL : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos hkc _
  have hL32 : (lam c) ^ (3 / 2 : ℝ) = (kTip * c)⁻¹ := by
    unfold lam lambdaComb
    rw [← Real.rpow_mul hkc.le, show (-(2 / 3 : ℝ)) * (3 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have h1 : (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) =
      (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) := by
    rw [show 2 * Real.sqrt 2 / (π * lam c) = (2 * Real.sqrt 2 / π) / lam c by field_simp,
      Real.div_rpow (by positivity) hL.le, hL32]
    field_simp
  have h2 : lam c * (kTip * c) = (kTip * c) ^ (1 / 3 : ℝ) := by
    unfold lam lambdaComb
    conv_rhs => rw [show (1 / 3 : ℝ) = (-(2 / 3) : ℝ) + 1 by norm_num, Real.rpow_add hkc, Real.rpow_one]
  have h3 : (kTip * c) ^ (1 / 3 : ℝ) * Real.sqrt c = kTip ^ (1 / 3 : ℝ) * c ^ (5 / 6 : ℝ) := by
    rw [Real.mul_rpow hk.le hc.le, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hc]; norm_num
  unfold FcOf FcConstOf
  rw [h1]
  have : (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) * (Real.sqrt c * lam c / (Real.sqrt 3 * π)) =
      (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * ((kTip * c) ^ (1 / 3 : ℝ) * Real.sqrt c) / (Real.sqrt 3 * π) := by
    rw [← h2]; ring
  calc _ = ((2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) * (Real.sqrt c * lam c / (Real.sqrt 3 * π))) *
        (2 * xiStar) ^ (D.prob.w - 1) * Real.sqrt xiStar *
        D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) * (4 * π * Real.sqrt kappaComb) := by ring
    _ = _ := by rw [this, h3]; ring

lemma FcConstOf_pos (D : UpperDatum) : 0 < FcConstOf D := by
  have hk := kTip_pos
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hQ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) :=
    D.prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  unfold FcConstOf
  positivity

lemma FcOf_pos (D : UpperDatum) {c : ℝ} (hc : 0 < c) : 0 < FcOf D c := by
  rw [FcOf_eq D hc]
  exact mul_pos (FcConstOf_pos D) (Real.rpow_pos_of_pos hc _)

lemma target_eqOf (D : UpperDatum) {c : ℝ} (hc : 0 < c) :
    c ^ (-(4 / 3) : ℝ) * FcOf D c = FcConstOf D / Real.sqrt c := by
  rw [FcOf_eq D hc, ← mul_assoc, mul_comm (c ^ (-(4 / 3) : ℝ)) (FcConstOf D), mul_assoc,
    ← Real.rpow_add hc, Real.sqrt_eq_rpow, show (-(4 / 3 : ℝ) + 5 / 6) = -(1 / 2) by norm_num,
    Real.rpow_neg hc.le]
  ring

/-- General-weight scaled null-polynomial amplitude `A_D(x) = 2^{w-1} Q(e^{-4πx})`. -/
noncomputable def nullAmpScaled (D : UpperDatum) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x)))

/-- Explicit derivative of `nullAmpScaled D`. -/
noncomputable def nullAmpScaled' (D : UpperDatum) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (D.prob.w - 1) *
    ∑ l : Fin D.prob.m,
      (∏ j ∈ Finset.univ.erase l, (1 - Real.exp (-(4 * π * D.prob.μ j * x)))) *
        (4 * π * D.prob.μ l * Real.exp (-(4 * π * D.prob.μ l * x)))

lemma nullPoly_exp_eq_prod (prob : FixedWeightProblem) (x : ℝ) :
    prob.nullPoly (Real.exp (-(4 * π * x))) =
      ∏ l : Fin prob.m, (1 - Real.exp (-(4 * π * prob.μ l * x))) := by
  unfold FixedWeightProblem.nullPoly
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Real.exp_mul]
  congr 2; ring

lemma hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    refine (hfa.mul hfs).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    rw [mul_comm (f' a) (∏ i ∈ s, f i x)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

lemma hasDerivAt_nullAmpScaled (D : UpperDatum) (x : ℝ) :
    HasDerivAt (nullAmpScaled D) (nullAmpScaled' D x) x := by
  have heq : nullAmpScaled D = fun t =>
      (2 : ℝ) ^ (D.prob.w - 1) * ∏ l : Fin D.prob.m, (1 - Real.exp (-(4 * π * D.prob.μ l * t))) := by
    funext t; unfold nullAmpScaled; rw [nullPoly_exp_eq_prod]
  rw [heq]
  have hfac : ∀ l ∈ (Finset.univ : Finset (Fin D.prob.m)),
      HasDerivAt (fun t : ℝ => 1 - Real.exp (-(4 * π * D.prob.μ l * t)))
        (4 * π * D.prob.μ l * Real.exp (-(4 * π * D.prob.μ l * x))) x := by
    intro l _
    have h1 : HasDerivAt (fun t : ℝ => -(4 * π * D.prob.μ l * t)) (-(4 * π * D.prob.μ l)) x := by
      have he : (fun t : ℝ => -(4 * π * D.prob.μ l * t)) = fun t => (-(4 * π * D.prob.μ l)) * t := by
        funext t; ring
      rw [he]
      simpa using (hasDerivAt_id x).const_mul (-(4 * π * D.prob.μ l))
    have h2 := h1.exp.const_sub 1
    exact h2.congr_deriv (by ring)
  exact (hasDerivAt_finset_prod_real Finset.univ _ _ x hfac).const_mul ((2 : ℝ) ^ (D.prob.w - 1))

lemma nullAmpScaled_bounds (D : UpperDatum) {x : ℝ} (hx : 0 ≤ x) :
    |nullAmpScaled D x| ≤ (2 : ℝ) ^ (D.prob.w - 1) ∧
    |nullAmpScaled' D x| ≤ (2 : ℝ) ^ (D.prob.w - 1) * (4 * π * D.prob.totalShift) := by
  have hpi := Real.pi_pos
  have h2p : 0 ≤ (2 : ℝ) ^ (D.prob.w - 1) := by positivity
  have hq0 : 0 < Real.exp (-(4 * π * x)) := Real.exp_pos _
  have hq1 : Real.exp (-(4 * π * x)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hQ0 : 0 ≤ D.prob.nullPoly (Real.exp (-(4 * π * x))) := by
    rw [nullPoly_exp_eq_prod]
    refine Finset.prod_nonneg fun l _ => ?_
    have hμ := D.prob.hμ l
    have : Real.exp (-(4 * π * D.prob.μ l * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith
  have hQ1 : D.prob.nullPoly (Real.exp (-(4 * π * x))) ≤ 1 := D.prob.nullPoly_le_one hq0.le hq1
  constructor
  · unfold nullAmpScaled
    rw [abs_of_nonneg (mul_nonneg h2p hQ0)]
    exact mul_le_of_le_one_right h2p hQ1
  · unfold nullAmpScaled'
    rw [abs_mul, abs_of_nonneg h2p]
    refine mul_le_mul_of_nonneg_left ?_ h2p
    calc |∑ l : Fin D.prob.m, (∏ j ∈ Finset.univ.erase l, (1 - Real.exp (-(4 * π * D.prob.μ j * x)))) *
            (4 * π * D.prob.μ l * Real.exp (-(4 * π * D.prob.μ l * x)))|
        ≤ ∑ l : Fin D.prob.m, |(∏ j ∈ Finset.univ.erase l, (1 - Real.exp (-(4 * π * D.prob.μ j * x)))) *
            (4 * π * D.prob.μ l * Real.exp (-(4 * π * D.prob.μ l * x)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin D.prob.m, (4 * π * D.prob.μ l) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hμl := D.prob.hμ l
          have hex_l : Real.exp (-(4 * π * D.prob.μ l * x)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hprod0 : 0 ≤ ∏ j ∈ Finset.univ.erase l, (1 - Real.exp (-(4 * π * D.prob.μ j * x))) :=
            Finset.prod_nonneg fun j _ => by
              have hμj := D.prob.hμ j
              linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ 4 * π * D.prob.μ j * x by positivity))]
          have hprod1 : ∏ j ∈ Finset.univ.erase l, (1 - Real.exp (-(4 * π * D.prob.μ j * x))) ≤ 1 :=
            Finset.prod_le_one₀
              (fun j _ => by
                have hμj := D.prob.hμ j
                linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ 4 * π * D.prob.μ j * x by positivity))])
              (fun j _ => by linarith [Real.exp_pos (-(4 * π * D.prob.μ j * x))])
          rw [abs_of_nonneg (mul_nonneg hprod0 (by positivity))]
          have hterm : 4 * π * D.prob.μ l * Real.exp (-(4 * π * D.prob.μ l * x)) ≤ 4 * π * D.prob.μ l :=
            mul_le_of_le_one_right (by positivity) hex_l
          calc (∏ j ∈ Finset.univ.erase l, (1 - Real.exp (-(4 * π * D.prob.μ j * x)))) *
                (4 * π * D.prob.μ l * Real.exp (-(4 * π * D.prob.μ l * x)))
              ≤ 1 * (4 * π * D.prob.μ l) := mul_le_mul hprod1 hterm (by positivity) zero_le_one
            _ = 4 * π * D.prob.μ l := one_mul _
      _ = 4 * π * D.prob.totalShift := by
          unfold FixedWeightProblem.totalShift; rw [← Finset.mul_sum]

/-- Pointwise remainder bound of the general-weight band integrand. -/
lemma pt_boundOf (D : UpperDatum) {P : UpperParams} {c d x δ gap err Cer CV CA W₀ Dr : ℝ}
    {F : ℂ → ℂ} {C₃ C₄ : ℝ}
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hgap : 0 < gap) (hx : xiStar + gap ≤ x)
    (hc : 1 ≤ c) (hCV0 : 0 ≤ CV) (hCV : CV ≤ c) (hCA0 : 0 ≤ CA)
    (hδ0 : 0 < δ) (hδ10 : δ < 1 / 10)
    (hH : -(hhatProfOf D P c d x * Real.exp (c * Lfun x)) =
        (Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1)) *
          (2 * ‖AampOf D δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
            (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
              Complex.arg (AampOf D δ F (4 * π * c * x / 3) (bX x))) + err)))
    (herr : |err| ≤ Cer / c) (hCer0 : 0 ≤ Cer)
    (hAA : ‖AampOf D δ F (4 * π * c * x / 3) (bX x) - upperAmpOutOf D δ F c (bX x)‖ ≤
        CA * ‖upperAmpOutOf D δ F c (bX x)‖ / c)
    (hAn : ‖AampOf D δ F (4 * π * c * x / 3) (bX x)‖ ≤ 3 * ‖upperAmpOutOf D δ F c (bX x)‖)
    (hVw : ∃ rV : ℝ, |rV| ≤ CV / c ∧
        VkerOf D c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) =
          (2 * x) ^ (D.prob.w - 1) * (D.prob.nullPoly (Real.exp (-(4 * π * x))) + rV) /
            √(2 * π * (c * Lfun x)))
    (hAb : ∀ v : ℝ, gap ≤ v → ‖upperAmpOutOf D δ F c ((v : ℂ) + Complex.I / 2)‖ ≤ W₀ * Real.exp (-(2 * π * v)))
    (hW₀ : 0 ≤ W₀) (hDr : Dr = rhoUDeriv (xiStar + gap)) :
    |hhatProfOf D P c d x * VkerOf D c (c * x ^ 2 / 3) * (2 * c * x / 3) -
        (-Real.sqrt c * (((rhoTOf (nullAmpScaled D) x : ℝ) : ℂ) * upperAmpOutOf D δ F c (bX x) *
          Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re)| ≤
      (2 : ℝ) ^ (D.prob.w - 1) * (Real.sqrt Dr / π) * (CA + 3 * CV + 6 * Cer) *
        (9 * W₀ * Real.exp (-(π * x))) / Real.sqrt c := by
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hxs : xiStar < x := by linarith
  have hx0 : 0 < x := lt_trans xiStar_pos hxs
  have hpm := pt_mainOf D (δ := δ) (c := c) (x := x) (err := err) hΦ hxs hc0 hH rfl
  obtain ⟨rV, hrV, hVw'⟩ := hVw
  have hms := weight_ms hxs hc0
  have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hxs)
  have hDDr : rhoUDeriv x ≤ Dr := by
    rw [hDr]; exact rhoUDeriv_strictAntiOn.antitoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hxs) hx
  have hQ : |D.prob.nullPoly (Real.exp (-(4 * π * x)))| ≤ 1 := by
    have hq0 : 0 < Real.exp (-(4 * π * x)) := Real.exp_pos _
    have hq1 : Real.exp (-(4 * π * x)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    rw [abs_of_pos (D.prob.nullPoly_pos hq0.le hq1)]
    exact D.prob.nullPoly_le_one hq0.le hq1.le
  have hLpos : 0 < c * Lfun x := by unfold Lfun; positivity
  have hsq : 0 < √(2 * π * (c * Lfun x)) := Real.sqrt_pos.mpr (by positivity)
  have key := pt_EOf (D.prob.w - 1) (Hh := hhatProfOf D P c d x) (V := VkerOf D c (c * x ^ 2 / 3))
    (ec := Real.exp (c * Lfun x)) (en := Real.exp (-(c * Lfun x))) (c := c) (x := x)
    (Q := D.prob.nullPoly (Real.exp (-(4 * π * x)))) (MQ := 1) (rV := rV)
    (m := 2 / √(x * edgeF' (edgeV x))) (sq := √(2 * π * (c * Lfun x))) (D := rhoUDeriv x) (Dr := Dr)
    (err := err) (Cer := Cer) (CV := CV) (CA := CA)
    (A := AampOf D δ F (4 * π * c * x / 3) (bX x)) (A₀ := upperAmpOutOf D δ F c (bX x))
    (e := Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ)))
    hc hx0 (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) hpm hVw' hsq hms
    (by rw [Complex.norm_exp_I_mul_ofReal]) zero_le_one hQ hrV hCV0 hCV herr hCer0 hCA0 hAA hAn hD hDDr
  have hvg : gap ≤ edgeV x := by have := edgeV_ge' hxs; linarith
  have hA0 : ‖upperAmpOutOf D δ F c (bX x)‖ ≤ 9 * W₀ * Real.exp (-(π * x)) := by
    have h1 := hAb (edgeV x) hvg
    have h9 := exp_edge_le hxs
    calc ‖upperAmpOutOf D δ F c (bX x)‖ ≤ W₀ * Real.exp (-(2 * π * edgeV x)) := h1
      _ ≤ W₀ * (9 * Real.exp (-(2 * π * x))) := mul_le_mul_of_nonneg_left h9 hW₀
      _ ≤ W₀ * (9 * Real.exp (-(π * x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp2_le hx0.le) (by norm_num)) hW₀
      _ = 9 * W₀ * Real.exp (-(π * x)) := by ring
  have hrt : (((rhoTOf (nullAmpScaled D) x : ℝ) : ℂ)) =
      (((2 : ℝ) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) *
          Real.sqrt (rhoUDeriv x) / π : ℝ) : ℂ) := by
    unfold rhoTOf nullAmpScaled; rfl
  rw [hrt]
  refine key.trans ?_
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hcoef : 1 * CA + 3 * CV + 3 * (1 + 1) * Cer = CA + 3 * CV + 6 * Cer := by ring
  rw [hcoef]
  have hK : 0 ≤ (2 : ℝ) ^ (D.prob.w - 1) * (Real.sqrt Dr / π) * (CA + 3 * CV + 6 * Cer) := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA0 hK) hsc.le

/-- Derivative and bounds of the general-weight ray weight
`W_D(x) = rhoTOf (nullAmpScaled D) x · upperAmpOutOf D δ F c (b_x)`. -/
lemma W_dataOf (D : UpperDatum) {δ c x gap Kρ W₀ W₁ Dr : ℝ} {F : ℂ → ℂ} (hgap : 0 < gap)
    (hx : xiStar + gap ≤ x) (hc0 : 0 < c) (hδ0 : 0 < δ) (hδ40 : δ < 1 / 40)
    (hFd : DifferentiableOn ℂ F (bandUpper (1 / 8)))
    (hAb : ∀ v : ℝ, gap ≤ v → ‖upperAmpOutOf D δ F c ((v : ℂ) + Complex.I / 2)‖ ≤ W₀ * Real.exp (-(2 * π * v)) ∧
      ‖deriv (upperAmpOutOf D δ F c) ((v : ℂ) + Complex.I / 2)‖ ≤ W₁ * Real.exp (-(2 * π * v)))
    (hρ : ∀ y : ℝ, xiStar + gap ≤ y → |rhoTOf (nullAmpScaled D) y| ≤ Kρ ∧
      |rhoTOf' (nullAmpScaled D) (nullAmpScaled' D) y| ≤ Kρ * (1 + y))
    (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (hKρ : 0 ≤ Kρ) (hDr : Dr = rhoUDeriv (xiStar + gap)) :
    ∃ W' : ℂ, HasDerivAt (fun y : ℝ => ((rhoTOf (nullAmpScaled D) y : ℝ) : ℂ) * upperAmpOutOf D δ F c (bX y)) W' x ∧
      ‖((rhoTOf (nullAmpScaled D) x : ℝ) : ℂ) * upperAmpOutOf D δ F c (bX x)‖ ≤ 9 * Kρ * W₀ * Real.exp (-(π * x)) ∧
      ‖W'‖ ≤ 9 * Kρ * (W₀ + W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) := by
  have hpi := Real.pi_pos
  have hxs : xiStar < x := by linarith
  have hx0 : 0 < x := lt_trans xiStar_pos hxs
  have hvg : gap ≤ edgeV x := by have := edgeV_ge' hxs; linarith
  have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hxs)
  have hDDr : rhoUDeriv x ≤ Dr := by
    rw [hDr]; exact rhoUDeriv_strictAntiOn.antitoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hxs) hx
  have hbS : bX x ∈ outerStrip (gap / 2) := by
    refine ⟨by simp [bX], ?_⟩
    have : (bX x).re = edgeV x := by simp [bX]
    rw [this, abs_of_pos (by linarith)]; linarith
  have hhol := differentiableOn_upperAmpOutOf D (ρ₀ := gap / 2) (by positivity) hδ0 hδ40 hFd hc0
  have hdA : HasDerivAt (upperAmpOutOf D δ F c) (deriv (upperAmpOutOf D δ F c) (bX x)) (bX x) :=
    (hhol.differentiableAt ((isOpen_outerStrip _).mem_nhds hbS)).hasDerivAt
  have hbd : HasDerivAt (fun y : ℝ => bX y) (((3 / 4 * rhoUDeriv x : ℝ) : ℂ)) x :=
    ((hasDerivAt_edgeV hxs).ofReal_comp).add_const (Complex.I / 2)
  have hcomp := hdA.scomp x hbd
  have hρd := (hasDerivAt_rhoTOf hxs (hasDerivAt_nullAmpScaled D x)).ofReal_comp
  have hprod := hρd.mul hcomp
  have h9 := exp_edge_le hxs
  have h9' : Real.exp (-(2 * π * edgeV x)) ≤ 9 * Real.exp (-(π * x)) :=
    h9.trans (mul_le_mul_of_nonneg_left (exp2_le hx0.le) (by norm_num))
  obtain ⟨hA, hdA'⟩ := hAb (edgeV x) hvg
  obtain ⟨hρ1, hρ2⟩ := hρ x hx
  have hA9 : ‖upperAmpOutOf D δ F c (bX x)‖ ≤ W₀ * (9 * Real.exp (-(2 * π * x))) :=
    hA.trans (mul_le_mul_of_nonneg_left h9 hW₀)
  have hdA9 : ‖deriv (upperAmpOutOf D δ F c) (bX x)‖ ≤ W₁ * (9 * Real.exp (-(π * x))) :=
    hdA'.trans (mul_le_mul_of_nonneg_left h9' hW₁)
  refine ⟨_, hprod, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |rhoTOf (nullAmpScaled D) x| * ‖upperAmpOutOf D δ F c (bX x)‖
        ≤ Kρ * (W₀ * (9 * Real.exp (-(π * x)))) :=
          mul_le_mul hρ1 (hA.trans (mul_le_mul_of_nonneg_left h9' hW₀)) (norm_nonneg _) hKρ
      _ = 9 * Kρ * W₀ * Real.exp (-(π * x)) := by ring
  · simp only [Function.comp, smul_eq_mul]
    have hn1 : ‖((rhoTOf' (nullAmpScaled D) (nullAmpScaled' D) x : ℝ) : ℂ) * upperAmpOutOf D δ F c (bX x)‖ ≤
        9 * Kρ * W₀ * Real.exp (-(π * x)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |rhoTOf' (nullAmpScaled D) (nullAmpScaled' D) x| * ‖upperAmpOutOf D δ F c (bX x)‖
          ≤ (Kρ * (1 + x)) * (W₀ * (9 * Real.exp (-(2 * π * x)))) :=
            mul_le_mul hρ2 hA9 (norm_nonneg _) (by positivity)
        _ = 9 * Kρ * W₀ * ((1 + x) * Real.exp (-(2 * π * x))) := by ring
        _ ≤ 9 * Kρ * W₀ * Real.exp (-(π * x)) :=
            mul_le_mul_of_nonneg_left (exp_poly_le hx0.le) (by positivity)
    have hn2 : ‖((rhoTOf (nullAmpScaled D) x : ℝ) : ℂ) *
          (((3 / 4 * rhoUDeriv x : ℝ) : ℂ) * deriv (upperAmpOutOf D δ F c) (bX x))‖ ≤
        9 * Kρ * (W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 3 / 4 * rhoUDeriv x)]
      have h34 : 3 / 4 * rhoUDeriv x ≤ 3 / 4 * Dr := by linarith
      have hD34 : 0 ≤ 3 / 4 * rhoUDeriv x := by linarith
      have hDr34 : 0 ≤ 3 / 4 * Dr := by linarith
      calc |rhoTOf (nullAmpScaled D) x| * ((3 / 4 * rhoUDeriv x) * ‖deriv (upperAmpOutOf D δ F c) (bX x)‖)
          ≤ Kρ * ((3 / 4 * Dr) * (W₁ * (9 * Real.exp (-(π * x))))) :=
            mul_le_mul hρ1 (mul_le_mul h34 hdA9 (norm_nonneg _) hDr34) (mul_nonneg hD34 (norm_nonneg _)) hKρ
        _ = 9 * Kρ * (W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 9 * Kρ * W₀ * Real.exp (-(π * x)) + 9 * Kρ * (W₁ * (3 / 4 * Dr)) * Real.exp (-(π * x)) :=
          add_le_add hn1 hn2
      _ = _ := by ring

/-- **`E3`, third clause at general weight, conditional on the integrability inputs**
(`cts:SDV-upper`, `ctu:upper-transfer`). -/
theorem e3_clause3_condOf (D : UpperDatum) (h₁ : UpperE1.E1Of D) (h₂ : UpperE2.E2Of D) :
    UniformEst fun _ C P c d =>
      IntegrableOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t)
        (Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2)) →
      Integrable (radialLift D.prob.w (envProfile c (h0Of D P c d))) →
      |∫ t in Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2),
          hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t| ≤
        C * c ^ (-(4 / 3) : ℝ) * FcOf D c := by
  obtain ⟨rc, hrc, hcomb⟩ := e3_comb_repOf D h₁ h₂
  choose! Kst Cer hKst using e3_descent_cleanOf D
  obtain ⟨C₃, C₄, hΦall⟩ := edgePhaseData_blaschke
  have hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke := hΦall _ (by norm_num) (by norm_num)
  obtain ⟨cA, CA, hcA8, hCA0, hAcmp⟩ := A_cmpOf D
  refine ⟨rc, hrc, fun rs hrs hsr => ?_⟩
  obtain ⟨Rc, hRc, hcP⟩ := hcomb rs hrs hsr
  refine ⟨⟨min Rc.ν0max (kTip / 10), fun ν => max (Rc.Kmin ν) (Kst (xsplitGap ν)), Rc.CIlin, Rc.n0min⟩,
    lt_min hRc (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  have hPc : Rc.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), (le_max_left _ _).trans hP0.2⟩
  have hν10 : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  have hKδ : Kst (xsplitGap P0.ν0) ≤ P0.Kδ := (le_max_right _ _).trans hP0.2
  obtain ⟨C_c, hC_c, hcP'⟩ := hcP P0 hPc
  have hr : 0 < xsplitGap P0.ν0 := xsplitGap_pos P0.ν0_pos
  obtain ⟨-, hCer0, hdesc⟩ := hKst (xsplitGap P0.ν0) hr
  obtain ⟨n₀, hn₀1, hn₀⟩ := hdesc P0.Kδ hKδ
  obtain ⟨c₃, hc₃1, hc₃⟩ := xsplitOf_ge_explicit D.toOuterTipDatum P0 hν10
  have hCc0 : 0 < C_c := by linarith
  obtain ⟨cl, hcl1, hcl⟩ := UpperE1.lam_le_of_large (show 0 < 1 / C_c by positivity)
  obtain ⟨c₄, hc₄⟩ := eventually_atTop.mp ((tendsto_K_log_div (K := P0.Kδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)))
  have hpi := Real.pi_pos
  set gap : ℝ := xsplitGap P0.ν0 with hgap
  obtain ⟨k₀, W₀, W₁, hk₀8, hW₀, hW₁, hAb⟩ := upperAmpOutOf_edge_bounds D (r := gap) (M := 1) hr
  have hS0 : 0 ≤ D.prob.totalShift := by
    unfold FixedWeightProblem.totalShift; exact Finset.sum_nonneg fun l _ => (D.prob.hμ l).le
  obtain ⟨Kρ, hKρ, hρb⟩ := rhoTOf_bounds (A := nullAmpScaled D) (A' := nullAmpScaled' D)
    (MA := (2 : ℝ) ^ (D.prob.w - 1)) (MAp := (2 : ℝ) ^ (D.prob.w - 1) * (4 * π * D.prob.totalShift))
    hr (by positivity) (by positivity) fun x hx =>
      nullAmpScaled_bounds D (by linarith [xiStar_pos])
  set xg : ℝ := xiStar + gap with hxgdef
  have hxg : 0 < xg := by have := xiStar_pos; positivity
  obtain ⟨CV, hCV0, hVrep⟩ := V_repOf D.prob hxg
  set Dr : ℝ := rhoUDeriv xg with hDrdef
  have hDr0 : 4 / 3 < Dr := rhoUDeriv_ge (by linarith)
  set κ0 : ℝ := 4 * π / 3 * gap with hκ0
  have hκ00 : 0 < κ0 := by positivity
  set Λ0 : ℝ := π * Dr with hΛ0
  set K₁ : ℝ := 9 * Kρ * W₀ with hK₁
  set K₂ : ℝ := 9 * Kρ * (W₀ + W₁ * (3 / 4 * Dr)) with hK₂
  set KE : ℝ := (2 : ℝ) ^ (D.prob.w - 1) * (Real.sqrt Dr / π) * (CA + 3 * CV + 6 * Cer gap) * (9 * W₀) with hKE
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hKE0 : 0 ≤ KE := by positivity
  set Kfin : ℝ := K₁ / κ0 + K₂ / (π * κ0) + Λ0 * K₁ / (π * κ0 ^ 2) + KE / π with hKfin
  refine ⟨max 1 (Kfin / FcConstOf D), le_max_left _ _, fun P hP hPR Dom hDom => ?_⟩
  subst hP
  obtain ⟨c₂, hc₂⟩ := hcP' P rfl ⟨hPc, hPR.2.1, hPR.2.2⟩ Dom hDom
  refine ⟨max (max (max (max c₂ c₃) c₄) (max (max n₀ cl) (max k₀ cA)))
      (max CV (max 1 (24 * D.prob.totalShift))), fun c hc d hd => ?_⟩
  intro hint hlift
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hc)))
  have hc3 : c₃ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hc)))
  have hc4 : c₄ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcn : n₀ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hc)))
  have hccl : cl ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hc)))
  have hck0 : k₀ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hc)))
  have hccA : cA ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hc)))
  have hcCV : CV ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcV24 : max 1 (24 * D.prob.totalShift) ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcV24
  have hc0 : 0 < c := by linarith
  obtain ⟨-, hδ0, hδ10, hlam1, F, hF, hFb, hFherm, hFre, hrep⟩ := hc₂ c hc2 d hd
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hsmall : C_c * lam c ≤ 1 := by
    have := hcl c hccl
    calc C_c * lam c ≤ C_c * (1 / C_c) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  have hFD := combData_of_small hF hFb hFherm hsmall
  have hδ40 : delta P.toCutoffParams c < 1 / 40 := by rw [hδK]; exact hc₄ c hc4
  set δ : ℝ := delta P.toCutoffParams c with hδdef
  set xs : ℝ := UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c with hxsdef
  have hxsg : xg ≤ xs := hc₃ c hc3
  have hxs0 : 0 < xs := lt_of_lt_of_le hxg hxsg
  have hFb1 : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ 1 := fun b hb => (hFD.bd b hb.le).1
  have hAb' := fun v hv => hAb δ hδ0 hδ40 F c hck0 hF hFb1 v hv
  have hHx : ∀ x : ℝ, xs ≤ x → ∃ err : ℝ, |err| ≤ Cer gap / c ∧
      -(hhatProfOf D P c d x * Real.exp (c * Lfun x)) =
        (Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1)) *
          (2 * ‖AampOf D δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
            (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
              Complex.arg (AampOf D δ F (4 * π * c * x / 3) (bX x))) + err)) := by
    intro x hx
    have hrx : xiStar + gap ≤ x := hxsg.trans hx
    have hxs' : xiStar < x := by linarith
    have hx0 : 0 < x := lt_trans xiStar_pos hxs'
    obtain ⟨err, herr, hedge⟩ := hn₀ (δ := δ) (n := c) (x := x) (k := 4 * π * c * x / 3)
      (F := F) hcn hδK hrx rfl hFD
    refine ⟨err, herr, ?_⟩
    have hrep' := hrep x hx0
    have hI : (∫ v : ℝ, starRingEnd ℂ (upperAmpOf D δ F (4 * π * c * x / 3) ((v : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ))) =
        ∫ v : ℝ, starRingEnd ℂ (AampOf D δ F (4 * π * c * x / 3) ((v : ℂ) + Complex.I / 2)) *
          Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hb : ((v : ℂ) + Complex.I / 2) ∈ bandUpper (1 / 16) := by
        change |((v : ℂ) + Complex.I / 2).im - 1 / 2| < 1 / 16; simp
      have hlt : ((v : ℂ) + Complex.I / 2).im < 1 / 2 + etaDelta δ := by
        have := (etaDelta_mem hδ0 (by linarith : δ < 1 / 4)).1
        simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
        linarith
      simp only [AampOf_eq_upperAmpOf D hδ0 hδ10 hb hlt]
    rw [hI] at hrep'
    have hR := rep_eq_of_real_div_pow (D.prob.w - 1) hΦ (by norm_num : (0 : ℝ) ≤ 1 / 32) hx0 hrep' hedge
    rw [← neg_mul]; exact hR
  set Ωf : ℝ → ℝ := fun x => 2 * π * c * cumulN x - π / 2 with hΩf
  set Wf : ℝ → ℂ := fun y => ((rhoTOf (nullAmpScaled D) y : ℝ) : ℂ) * upperAmpOutOf D δ F c (bX y) with hWf
  set Eb : ℝ → ℝ := fun x => KE / Real.sqrt c * Real.exp (-(π * x)) with hEbdef
  set Ef : ℝ → ℝ := fun x => hhatProfOf D P c d x * VkerOf D c (c * x ^ 2 / 3) * (2 * c * x / 3) -
      (-Real.sqrt c * (Wf x * Complex.exp (Complex.I * (Ωf x : ℂ))).re) with hEf
  have hEb : ∀ x ∈ Ici xs, |Ef x| ≤ Eb x := by
    intro x hx
    obtain ⟨err, herr, hH⟩ := hHx x hx
    have hrx : xiStar + gap ≤ x := hxsg.trans hx
    have hxs' : xiStar < x := by linarith
    obtain ⟨hAA, hAn⟩ := hAcmp (F := F) hδ0 hδ10 hxs' hccA
    have hVw := hVrep hcV24 hrx
    have := pt_boundOf D (P := P) (c := c) (d := d) (x := x) (δ := δ) (gap := gap) (err := err)
      (Cer := Cer gap) (CV := CV) (CA := CA) (W₀ := W₀) (Dr := Dr) (F := F)
      hΦ hr hrx hc1 hCV0 hcCV hCA0 hδ0 hδ10 hH herr hCer0 hAA hAn hVw
      (fun v hv => (hAb' v hv).1) hW₀ hDrdef
    refine this.trans (le_of_eq ?_)
    simp only [hEbdef, hKE]; ring
  have hWd : ∀ x ∈ Ici xs, ∃ W' : ℂ, HasDerivAt Wf W' x ∧ ‖Wf x‖ ≤ K₁ * Real.exp (-(π * x)) ∧
      ‖W'‖ ≤ K₂ * Real.exp (-(π * x)) := by
    intro x hx
    obtain ⟨W', h1, h2, h3⟩ := W_dataOf D (δ := δ) (c := c) (x := x) (gap := gap) (Kρ := Kρ)
      (W₀ := W₀) (W₁ := W₁) (Dr := Dr) (F := F) hr (hxsg.trans hx) hc0 hδ0 hδ40 hF hAb'
      (fun y hy => hρb y hy) hW₀ hW₁ hKρ hDrdef
    exact ⟨W', h1, h2, h3⟩
  choose! W' hW'd hW'b hW'b2 using hWd
  have hΩd : ∀ x ∈ Ici xs, HasDerivAt Ωf (π * c * rhoU x) x := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    have := ((hasDerivAt_cumulN hxs').const_mul (2 * π * c)).sub_const (π / 2)
    exact this.congr_deriv (by ring)
  have hΩ'd : ∀ x ∈ Ici xs, HasDerivAt (fun y => π * c * rhoU y) (π * c * rhoUDeriv x) x := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    exact (hasDerivAt_rhoU hxs').const_mul (π * c)
  have hκ : ∀ x ∈ Ici xs, κ0 * c ≤ π * c * rhoU x := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    have h1 := rhoU_ge_linear_of_ge hxs'.le
    have h2 : gap ≤ x - xiStar := by have := hxsg.trans hx; linarith
    have h3 : 0 ≤ π * c := by positivity
    calc κ0 * c = π * c * (4 / 3 * gap) := by rw [hκ0]; ring
      _ ≤ π * c * rhoU x := mul_le_mul_of_nonneg_left (by linarith) h3
  have hΛ : ∀ x ∈ Ici xs, |π * c * rhoUDeriv x| ≤ Λ0 * c := by
    intro x hx
    have hxs' : xiStar < x := by have := hxsg.trans hx; linarith
    have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hxs')
    have hDDr : rhoUDeriv x ≤ Dr :=
      rhoUDeriv_strictAntiOn.antitoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hxs') (hxsg.trans hx)
    rw [abs_of_nonneg (by positivity)]
    calc π * c * rhoUDeriv x ≤ π * c * Dr := mul_le_mul_of_nonneg_left hDDr (by positivity)
      _ = Λ0 * c := by rw [hΛ0]; ring
  have hg_cont : ContinuousOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t)
      (Ici 0) :=
    (continuousOn_hankelTransform D.prob.hw hlift).mul (continuous_VkerOf D c).continuousOn
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(π * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpi))
  have hBw0 : Tendsto (fun x : ℝ => K₁ * Real.exp (-(π * x))) atTop (𝓝 0) := by
    simpa using hexp0.const_mul K₁
  have hdet := clause3_det (c := c) (xs := xs) (κ := κ0 * c) (Λ := Λ0 * c)
    (g := fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t) (E := Ef)
    (Bw := fun x => K₁ * Real.exp (-(π * x))) (Bw' := fun x => K₂ * Real.exp (-(π * x))) (Eb := Eb)
    (Ω := Ωf) (Ω' := fun x => π * c * rhoU x) (Ω'' := fun x => π * c * rhoUDeriv x) (W := Wf) (W' := W')
    hc0 hxs0 (by positivity) hg_cont hint hW'd hΩd hΩ'd hκ hΛ hW'b hW'b2 (integrableOn_exp_pi K₁ xs)
    (integrableOn_exp_pi K₂ xs) hBw0 (integrableOn_exp_pi (KE / Real.sqrt c) xs)
    (fun x hx => by simp only [hEf, hhatProfOf]; ring) hEb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
  have hxs_nn : 0 ≤ xs := hxs0.le
  have i1 := integral_exp_pi_le K₁ hK₁0 hxs_nn
  have i2 := integral_exp_pi_le K₂ hK₂0 hxs_nn
  have i3 := integral_exp_pi_le (KE / Real.sqrt c) (by positivity) hxs_nn
  have b1 : K₁ * Real.exp (-(π * xs)) ≤ K₁ := by
    have : Real.exp (-(π * xs)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hpi.le hxs_nn])
    exact mul_le_of_le_one_right hK₁0 this
  have hκc : 0 < κ0 * c := by positivity
  have step : Real.sqrt c * (K₁ * Real.exp (-(π * xs)) / (κ0 * c) +
        (∫ x in Ioi xs, K₂ * Real.exp (-(π * x))) / (κ0 * c) +
        Λ0 * c / (κ0 * c) ^ 2 * ∫ x in Ioi xs, K₁ * Real.exp (-(π * x))) +
      ∫ x in Ioi xs, Eb x ≤
      Real.sqrt c * (K₁ / (κ0 * c) + (K₂ / π) / (κ0 * c) + Λ0 * c / (κ0 * c) ^ 2 * (K₁ / π)) +
        (KE / Real.sqrt c) / π :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (div_le_div_of_nonneg_right b1 hκc.le)
      (div_le_div_of_nonneg_right i2 hκc.le)) (mul_le_mul_of_nonneg_left i1 (by positivity))) hsc.le) i3
  have key : ∀ s : ℝ, 0 < s → s * (K₁ / (κ0 * s ^ 2) + (K₂ / π) / (κ0 * s ^ 2) +
      Λ0 * s ^ 2 / (κ0 * s ^ 2) ^ 2 * (K₁ / π)) + (KE / s) / π = Kfin / s := by
    intro s hs; rw [hKfin]; field_simp
  have hkey := key (Real.sqrt c) hsc
  rw [hsc2] at hkey
  have hFc := FcConstOf_pos D
  have hCmax : Kfin ≤ max 1 (Kfin / FcConstOf D) * FcConstOf D := by
    calc Kfin = Kfin / FcConstOf D * FcConstOf D := by field_simp
      _ ≤ max 1 (Kfin / FcConstOf D) * FcConstOf D :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hFc.le
  refine hdet.trans ?_
  rw [mul_assoc (max 1 (Kfin / FcConstOf D)), target_eqOf D hc0]
  refine step.trans ?_
  rw [hkey, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hCmax hsc.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause3_condOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause3_condOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
