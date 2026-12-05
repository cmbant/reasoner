module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZTipZero

/-!
# SPIN-Z Part L (L3b): the critical cubic coefficient `c₃(ξ_*, 0) = -32/(3π)`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, "The critical cubic
coefficient".  At `A = 1`, `Δ = 0`: `f(v) = 8 arsinh √((1+v²)/(1-v²))`, `f(0) = 8 log(1+√2)`,
`f₂ = G'(0) = 4√2`.  The paper's integration by parts is replaced by an explicit antiderivative
`critAnti` of `3 H - g/v²` (`H = (g - f₂ v²)/v⁴`), with `critAnti(0⁺) = 0` and
`critAnti(1⁻) = 12√2 - 16`; hence `3 c₃ + c₁ = -32/π` and, with `c₁ = 12 C₁(ξ_*, 0) = 0`,
`c₃ = -32/(3π)` (`tipC3_xiStar`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- `f(0)` at `A = 1`, `Δ = 0`. -/
noncomputable def critF0 : ℝ := 8 * Real.log (1 + √2)
/-- `g(v) = f(v) - f(0)` at `A = 1`, `Δ = 0`, in logarithmic form. -/
noncomputable def critGr (v : ℝ) : ℝ :=
  8 * (Real.log (√(1 + v ^ 2) + √2) - Real.log (1 - v ^ 2) / 2) - critF0

lemma hasDerivAt_critGr {v : ℝ} (hv : |v| < 1) :
    HasDerivAt critGr (8 * √2 * v / ((1 - v ^ 2) * √(1 + v ^ 2))) v := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [abs_lt.1 hv]
  have hr0 : 0 < √(1 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ht0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have ht2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : HasDerivAt (fun v : ℝ => √(1 + v ^ 2)) (v / √(1 + v ^ 2)) v := by
    have := ((hasDerivAt_pow 2 v).const_add 1).sqrt (by positivity)
    convert this using 1
    field_simp
    norm_num
    ring
  have ha : HasDerivAt (fun v : ℝ => Real.log (√(1 + v ^ 2) + √2))
      (v / √(1 + v ^ 2) / (√(1 + v ^ 2) + √2)) v := (hs.add_const _).log (by positivity)
  have hb : HasDerivAt (fun v : ℝ => Real.log (1 - v ^ 2)) (-(2 * v) / (1 - v ^ 2)) v := by
    have := ((hasDerivAt_pow 2 v).const_sub 1).log (by positivity)
    convert this using 1
    simp
  have := ((ha.sub (hb.div_const 2)).const_mul 8).sub_const critF0
  refine this.congr_deriv ?_
  field_simp
  linear_combination v * hr2 - v * ht2

lemma critGr_eq_log {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    Real.arsinh (√((1 + v ^ 2) / (1 - v ^ 2))) =
      Real.log (√(1 + v ^ 2) + √2) - Real.log (1 - v ^ 2) / 2 := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  have hr0 : 0 < √(1 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ht0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hq0 : 0 < √(1 - v ^ 2) := Real.sqrt_pos.2 h1
  have hs : √((1 + v ^ 2) / (1 - v ^ 2)) = √(1 + v ^ 2) / √(1 - v ^ 2) :=
    Real.sqrt_div (by positivity) _
  have hs2 : 1 + (√((1 + v ^ 2) / (1 - v ^ 2))) ^ 2 = 2 / (1 - v ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]; field_simp; ring
  have hs3 : √(1 + (√((1 + v ^ 2) / (1 - v ^ 2))) ^ 2) = √2 / √(1 - v ^ 2) := by
    rw [hs2, Real.sqrt_div (by norm_num)]
  rw [Real.arsinh, hs3, hs, ← add_div, Real.log_div (by positivity) hq0.ne', Real.log_sqrt h1.le]

lemma tipF_one_zero {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) : tipF 1 0 v = critGr v + critF0 := by
  rw [tipF_eq hv0 hv1, add_zero, Real.sqrt_sq (slitX_nonneg_of_mem (A := 1) (v := v))]
  unfold critGr
  have : slitX 1 v = Real.arsinh (√((1 + v ^ 2) / (1 - v ^ 2))) / π := rfl
  rw [this, critGr_eq_log hv0 hv1]
  field_simp
  ring

lemma tipG_one_zero_real {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    tipG 1 0 ((v : ℂ) ^ 2) = ((critGr v + critF0 : ℝ) : ℂ) := by
  rw [tipG_real zero_le_one le_rfl hv0 hv1, ← tipF_eq hv0 hv1, tipF_one_zero hv0 hv1]

lemma critGr_zero : critGr 0 = 0 := by
  unfold critGr critF0
  simp

noncomputable def critPhi (w : ℝ) : ℝ := 8 * (Real.log (√(1 + w) + √2) - Real.log (1 - w) / 2)

lemma critPhi_eq {w : ℝ} (hw0 : 0 ≤ w) : critGr (√w) + critF0 = critPhi w := by
  unfold critGr critPhi; rw [Real.sq_sqrt hw0]; ring

lemma hasDerivAt_critPhi_zero : HasDerivAt critPhi (4 * √2) 0 := by
  have ht0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have ht2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : HasDerivAt (fun w : ℝ => √(1 + w)) (1 / (2 * √(1 + 0))) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).sqrt (by norm_num)
    simpa using this
  have ha : HasDerivAt (fun w : ℝ => Real.log (√(1 + w) + √2))
      (1 / (2 * √(1 + 0)) / (√(1 + 0) + √2)) 0 := (hs.add_const _).log (by positivity)
  have hb : HasDerivAt (fun w : ℝ => Real.log (1 - w)) (-1 / (1 - 0)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
    simpa using this
  have := (ha.sub (hb.div_const 2)).const_mul 8
  refine this.congr_deriv ?_
  simp only [add_zero, Real.sqrt_one, sub_zero, mul_one, div_one]
  field_simp
  nlinarith [ht2]

lemma deriv_tipG_one_zero : deriv (tipG 1 0) 0 = ((4 * √2 : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℂ (tipG 1 0) 0 :=
    (tipG_eventually_diff (A := 1) (Δ := 0) one_pos le_rfl).self_of_nhds
  have h1 : HasDerivAt (fun w : ℝ => tipG 1 0 (w : ℂ)) (deriv (tipG 1 0) 0) (0 : ℝ) := by
    have := hd.hasDerivAt
    simpa using this.comp_ofReal (z := (0 : ℝ))
  have h2 : HasDerivAt (fun w : ℝ => ((critPhi w : ℝ) : ℂ)) ((4 * √2 : ℝ) : ℂ) (0 : ℝ) :=
    hasDerivAt_critPhi_zero.ofReal_comp
  have heq : (fun w : ℝ => ((critPhi w : ℝ) : ℂ)) =ᶠ[𝓝[≥] (0 : ℝ)] (fun w : ℝ => tipG 1 0 (w : ℂ)) := by
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with w hw
    have := tipG_one_zero_real (v := √w) (Real.sqrt_nonneg w) (by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hw.1 hw.2)
    have e : ((√w : ℝ) : ℂ) ^ 2 = (w : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hw.1]
    rw [e] at this
    rw [this, critPhi_eq hw.1]
  have h3 : HasDerivWithinAt (fun w : ℝ => tipG 1 0 (w : ℂ)) ((4 * √2 : ℝ) : ℂ) (Ici 0) 0 :=
    h2.hasDerivWithinAt.congr_of_eventuallyEq heq.symm (heq.eq_of_nhdsWithin (mem_Ici.2 le_rfl)).symm
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt h3

lemma tipG_one_zero_zero : tipG 1 0 0 = (critF0 : ℂ) := by
  have := tipG_one_zero_real (v := 0) le_rfl zero_lt_one
  simpa [critGr_zero] using this

/-- Explicit antiderivative of `3 (g - 4√2 v²)/v⁴ - g/v²`. -/
noncomputable def critAnti (v : ℝ) : ℝ :=
  -((1 - v ^ 2) / v ^ 3) * critGr v - 8 * √2 * (√(1 + v ^ 2) / v) + 12 * √2 / v

noncomputable def critInt (v : ℝ) : ℝ := 3 * (critGr v - 4 * √2 * v ^ 2) / v ^ 4 - critGr v / v ^ 2

lemma hasDerivAt_critAnti {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt critAnti (critInt v) v := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  have hr0 : 0 < √(1 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hg := hasDerivAt_critGr (v := v) (by rw [abs_of_pos hv0]; exact hv1)
  have hps : HasDerivAt (fun v : ℝ => (1 - v ^ 2) / v ^ 3) ((v ^ 2 - 3) / v ^ 4) v := by
    have h := ((hasDerivAt_pow 2 v).const_sub 1).div (hasDerivAt_pow 3 v) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hq : HasDerivAt (fun v : ℝ => √(1 + v ^ 2) / v) (-1 / (√(1 + v ^ 2) * v ^ 2)) v := by
    have hs : HasDerivAt (fun v : ℝ => √(1 + v ^ 2)) (v / √(1 + v ^ 2)) v := by
      have := ((hasDerivAt_pow 2 v).const_add 1).sqrt (by positivity)
      convert this using 1
      field_simp
      norm_num
      ring
    have h := hs.div (hasDerivAt_id v) hv0.ne'
    refine h.congr_deriv ?_
    have hr2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id]
    field_simp
    linarith [hr2]
  have hinv : HasDerivAt (fun v : ℝ => 12 * √2 / v) (-(12 * √2) / v ^ 2) v := by
    have := (hasDerivAt_inv hv0.ne').const_mul (12 * √2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv])
    field_simp
  have := (((hps.neg).mul hg).sub (hq.const_mul (8 * √2))).add hinv
  refine this.congr_deriv ?_
  unfold critInt
  have hne : 1 - v ^ 2 ≠ 0 := h1.ne'
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma tipH_crit {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    tipH (tipG 1 0) (tipF 1 0) v = (((critGr v - 4 * √2 * v ^ 2) / v ^ 4 : ℝ) : ℂ) := by
  unfold tipH
  rw [tipF_one_zero hv0.le hv1, tipG_one_zero_zero, deriv_tipG_one_zero]
  push_cast
  ring

lemma e0_crit {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (((tipF 1 0 v : ℝ) : ℂ) - tipG 1 0 0) / (v : ℂ) ^ 2 = ((critGr v / v ^ 2 : ℝ) : ℂ) := by
  rw [tipF_one_zero hv0.le hv1, tipG_one_zero_zero]
  push_cast
  ring

lemma critGr_quartic : ∃ r C : ℝ, 0 < r ∧ r < 1 ∧
    ∀ v ∈ Ioc (0 : ℝ) r, |critGr v - 4 * √2 * v ^ 2| ≤ C * v ^ 4 := by
  obtain ⟨r, M, N, h⟩ := exists_tipHyp_of_A (A := 1) (Δ := 0) one_pos le_rfl
  refine ⟨r, tipMK r M, h.r_pos, h.r_lt, fun v hv => ?_⟩
  have hv1 : v < 1 := lt_of_le_of_lt hv.2 h.r_lt
  have hn : ‖(v : ℂ) ^ 2‖ ≤ r ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1]; nlinarith [hv.1, hv.2]
  have hK := h.norm_K_le (z := (v : ℂ) ^ 2) (by nlinarith [h.rho_pos])
  rw [← h.tipH_near hv, tipH_crit hv.1 hv1, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by have := hv.1; positivity : (0 : ℝ) < v ^ 4), div_le_iff₀ (by have := hv.1; positivity)]
    at hK
  exact hK

lemma integrableOn_critInt : IntegrableOn critInt (Ioo 0 1) := by
  obtain ⟨r, M, N, h⟩ := exists_tipHyp_of_A (A := 1) (Δ := 0) one_pos le_rfl
  have h1 := h.integrableOn_H.re
  have h2 := h.integrableOn_e0.re
  refine IntegrableOn.congr_fun ((h1.const_mul 3).sub h2) (fun v hv => ?_) measurableSet_Ioo
  have hv1 : v < 1 := hv.2
  simp only [Pi.sub_apply, RCLike.re_to_complex]
  rw [tipH_crit hv.1 hv1, e0_crit hv.1 hv1, Complex.ofReal_re, Complex.ofReal_re]
  unfold critInt
  ring

lemma tendsto_critAnti_one : Tendsto critAnti (𝓝[<] 1) (𝓝 (12 * √2 - 16)) := by
  have ht0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have ht2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨ml, hmlc, hmleq⟩ : ∃ ml : ℝ → ℝ, ContinuousAt ml 1 ∧
      ∀ v, ml v = (1 - v ^ 2) * Real.log (1 - v ^ 2) :=
    ⟨_, (Real.continuous_mul_log.comp (by fun_prop : Continuous fun v : ℝ => 1 - v ^ 2)).continuousAt,
      fun _ => rfl⟩
  obtain ⟨lg, hlgc, hlgeq⟩ : ∃ lg : ℝ → ℝ, ContinuousAt lg 1 ∧
      ∀ v, lg v = Real.log (√(1 + v ^ 2) + √2) :=
    ⟨_, ContinuousAt.log (by fun_prop) (by positivity), fun _ => rfl⟩
  set Hc : ℝ → ℝ := fun v => -((1 - v ^ 2) / v ^ 3) * (8 * lg v - critF0) +
    4 * (1 / v ^ 3) * ml v - 8 * √2 * (√(1 + v ^ 2) / v) + 12 * √2 / v with hHc
  have hc : ContinuousAt Hc 1 := by
    simp only [hHc]
    fun_prop (disch := norm_num)
  have hval : Hc 1 = 12 * √2 - 16 := by
    simp only [hHc, hmleq, hlgeq]
    have : √(1 + (1 : ℝ) ^ 2) = √2 := by norm_num
    rw [this]
    simp
    nlinarith [ht2]
  have heq : critAnti =ᶠ[𝓝[<] 1] Hc := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with v hv
    simp only [critAnti, critGr, hHc, hmleq, hlgeq]
    ring
  rw [← hval]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

lemma tendsto_critAnti_zero : Tendsto critAnti (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, C, hr0, hr1, hC⟩ := critGr_quartic
  have ht0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hbound : ∀ v ∈ Ioc (0 : ℝ) r, ‖critAnti v‖ ≤ (8 * √2 + |C|) * v := by
    intro v hv
    have hv0 := hv.1
    have hv1 : v < 1 := lt_of_le_of_lt hv.2 hr1
    have h1 : 0 < 1 - v ^ 2 := by nlinarith
    have hrr : 1 ≤ √(1 + v ^ 2) := by
      exact (Real.le_sqrt' one_pos).2 (by nlinarith)
    have hru : √(1 + v ^ 2) ≤ 1 + v ^ 2 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (v ^ 2)]
    set e := critGr v - 4 * √2 * v ^ 2 with he
    have hid : critAnti v = 8 * √2 * (1 - √(1 + v ^ 2)) / v + 4 * √2 * v - (1 - v ^ 2) / v ^ 3 * e := by
      unfold critAnti
      rw [he]
      field_simp
      ring
    have he' : |e| ≤ |C| * v ^ 4 := (hC v hv).trans (by gcongr; exact le_abs_self C)
    have t1 : |8 * √2 * (1 - √(1 + v ^ 2)) / v| ≤ 4 * √2 * v := by
      rw [abs_div, abs_of_pos hv0, div_le_iff₀ hv0, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 8 * √2),
        abs_of_nonpos (by linarith)]
      nlinarith
    have t3 : |(1 - v ^ 2) / v ^ 3 * e| ≤ |C| * v := by
      rw [abs_mul, abs_div, abs_of_pos h1, abs_of_pos (by positivity : (0:ℝ) < v ^ 3)]
      calc (1 - v ^ 2) / v ^ 3 * |e| ≤ 1 / v ^ 3 * (|C| * v ^ 4) := by
            gcongr
            · nlinarith
        _ = |C| * v := by field_simp
    rw [Real.norm_eq_abs, hid]
    have t2 : |4 * √2 * v| = 4 * √2 * v := abs_of_pos (by positivity)
    calc _ ≤ |8 * √2 * (1 - √(1 + v ^ 2)) / v| + |4 * √2 * v| + |(1 - v ^ 2) / v ^ 3 * e| := by
          refine (abs_sub _ _).trans ?_
          have := abs_add_le (8 * √2 * (1 - √(1 + v ^ 2)) / v) (4 * √2 * v)
          linarith
      _ ≤ _ := by nlinarith
  have hlim : Tendsto (fun v : ℝ => (8 * √2 + |C|) * v) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun v : ℝ => (8 * √2 + |C|) * v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT hr0] with v hv using hbound v hv

lemma integral_critInt : ∫ v in Ioo (0 : ℝ) 1, critInt v = 12 * √2 - 16 := by
  have hint := integrableOn_critInt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one : (0 : ℝ) < 1)
    (fun x hx => hasDerivAt_critAnti hx.1 hx.2)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint)
    tendsto_critAnti_zero tendsto_critAnti_one
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  rw [h]; ring

/-- At `A = 1`, `Δ = 0`: `3 c₃ + c₁ = -32/π`, i.e. `(π/2)(3 c₃ + c₁) = -16`. -/
theorem tip_three_c3_add_c1 :
    3 * tipC3 (tipG 1 0) (tipF 1 0) + tipC1 (tipG 1 0) (tipF 1 0) = ((-32 / π : ℝ) : ℂ) := by
  obtain ⟨r, M, N, h⟩ := exists_tipHyp_of_A (A := 1) (Δ := 0) one_pos le_rfl
  have hH := h.integrableOn_H.re
  have he := h.integrableOn_e0.re
  have hHr : IntegrableOn (fun v : ℝ => (critGr v - 4 * √2 * v ^ 2) / v ^ 4) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun hH (fun v hv => ?_) measurableSet_Ioo
    simp only [RCLike.re_to_complex]
    rw [tipH_crit hv.1 hv.2, Complex.ofReal_re]
  have her : IntegrableOn (fun v : ℝ => critGr v / v ^ 2) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun he (fun v hv => ?_) measurableSet_Ioo
    simp only [RCLike.re_to_complex]
    rw [e0_crit hv.1 hv.2, Complex.ofReal_re]
  have hI1 : tipI1 (tipG 1 0) (tipF 1 0) =
      ((∫ v in Ioo (0 : ℝ) 1, (critGr v - 4 * √2 * v ^ 2) / v ^ 4 : ℝ) : ℂ) := by
    unfold tipI1
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv => tipH_crit hv.1 hv.2
  have hI0 : tipI0 (tipG 1 0) (tipF 1 0) =
      ((∫ v in Ioo (0 : ℝ) 1, critGr v / v ^ 2 : ℝ) : ℂ) := by
    unfold tipI0
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv => e0_crit hv.1 hv.2
  have hkey : 3 * (∫ v in Ioo (0 : ℝ) 1, (critGr v - 4 * √2 * v ^ 2) / v ^ 4) -
      ∫ v in Ioo (0 : ℝ) 1, critGr v / v ^ 2 = 12 * √2 - 16 := by
    rw [← integral_critInt, ← integral_const_mul, ← integral_sub (hHr.const_mul 3) her]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv => by unfold critInt; ring
  have hkeyC : (3 : ℂ) * ((∫ v in Ioo (0 : ℝ) 1, (critGr v - 4 * √2 * v ^ 2) / v ^ 4 : ℝ) : ℂ) -
      ((∫ v in Ioo (0 : ℝ) 1, critGr v / v ^ 2 : ℝ) : ℂ) = 12 * (√2 : ℝ) - 16 := by
    exact_mod_cast hkey
  unfold tipC1 tipC3
  rw [hI1, hI0, tipG_one_zero_zero, deriv_tipG_one_zero]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast at hkeyC ⊢
  field_simp
  linear_combination 2 * hkeyC

/-- **`eq:L29b`, critical cubic coefficient:** `c₃(ξ_*, 0) = -32/(3π)` (`A = sinh²(π ξ_*) = 1`,
`Δ = 0`), using `c₁ = 12 C₁^{orig}(ξ_*, 0) = 0`. -/
theorem tipC3_xiStar :
    tipC3 (tipG (aOfBt xiStar) 0) (tipF (aOfBt xiStar) 0) = ((-32 / (3 * π) : ℝ) : ℂ) := by
  have hA : aOfBt xiStar = 1 := by
    unfold aOfBt; rw [sinh_pi_mul_xiStar]; norm_num
  have hc1 : tipC1 (tipG (aOfBt xiStar) 0) (tipF (aOfBt xiStar) 0) = 0 := by
    rw [tipC1_eq xiStar_pos le_rfl, szC1_zero xiStar_pos, sinh_pi_mul_xiStar, Real.log_one]
    simp
  have h3 := tip_three_c3_add_c1
  rw [← hA] at h3
  rw [hc1, add_zero] at h3
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast at h3 ⊢
  field_simp at h3 ⊢
  linear_combination h3


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_critGr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_critGr

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.deriv_tipG_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_tipG_one_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_critInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_critInt

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_three_c3_add_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_three_c3_add_c1

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tipC3_xiStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipC3_xiStar

end FormalResearch.ModularBootstrap.Spin.SpinZ
