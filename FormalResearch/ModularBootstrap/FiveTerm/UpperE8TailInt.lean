module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Local
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8FTail
public import FormalResearch.Special.AiryCftSignUncertainty

/-!
# FIVE-U package E8, part 26: integrals of the envelope on the positive axis, and `∫ f_* = 0` (inputs for `E8 (v)`)

* `tail_pos`: a continuous `g` with `|g(u)| ≤ K e(u)` on `[R, ∞)`, `R ≥ 10`, is integrable on `(R, ∞)` with `|∫| ≤ K R^{-2}`
  (`e(u) = exp(-(4/3) u^{3/2}) ≤ exp(-(4/3) √R u)`);
* `fAiry_env`: `‖f_*(u)‖ ≤ C (1 + |u|)^{-3/2} e(u)` (the double zero of `Ai²` at `a_1` cancels the pole; compactness near `a_1`);
* `fAiry_integral_zero`: `f_*` is integrable on `ℝ` with `∫ f_* = 0` (Airy quadrature `airy_quadrature`, `f_*(a_n) = 0`);
* `fAiry_neg_tail`: `∫_{(-∞,-R]} Re f_* = ∫_R^∞ Ai(-t)²/(t - |a_1|) dt`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- The envelope on `[R, ∞)`: integrable, with integral `≤ R^{-2}`. -/
lemma exp_tail {R : ℝ} (hR : 10 ≤ R) :
    IntegrableOn (fun u : ℝ => Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))) (Ioi R) ∧
      ∫ u in Ioi R, Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) ≤ R ^ (-2 : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hs : 0 < √R := Real.sqrt_pos.mpr hR0
  set a : ℝ := -(4 / 3 * √R) with ha
  have ha0 : a < 0 := by rw [ha]; linarith
  have hdom : ∀ u ∈ Ioi R, Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) ≤ Real.exp (a * u) := by
    intro u hu
    have hu' : R < u := hu
    refine Real.exp_le_exp.mpr ?_
    have h1 : √R * u ≤ u ^ (3 / 2 : ℝ) := by
      rw [airyRpow_three_halves_eq (by linarith)]
      have : √R ≤ √u := Real.sqrt_le_sqrt hu'.le
      nlinarith [Real.sqrt_nonneg R]
    rw [ha]; nlinarith only [h1]
  have hint := integrableOn_exp_mul_Ioi ha0 R
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))) (volume.restrict (Ioi R)) := by
    refine Continuous.aestronglyMeasurable ?_
    exact Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
  have hI : IntegrableOn (fun u : ℝ => Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))) (Ioi R) :=
    Integrable.mono' hint hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hdom u hu))
  refine ⟨hI, ?_⟩
  have hle := setIntegral_mono_on hI hint measurableSet_Ioi hdom
  rw [integral_exp_mul_Ioi ha0 R] at hle
  refine hle.trans ?_
  -- `-exp(aR)/a = exp(-(4/3) R^{3/2}) / ((4/3)√R) ≤ R^{-2}`
  have hy : 4 / 3 * √R * R = 4 / 3 * R ^ (3 / 2 : ℝ) := by
    rw [airyRpow_three_halves_eq hR0]; ring
  have hexp : Real.exp (a * R) ≤ 1 / (4 / 3 * √R * R) := by
    have h1 : a * R = -(4 / 3 * √R * R) := by rw [ha]; ring
    rw [h1, Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    have := Real.add_one_le_exp (4 / 3 * √R * R)
    linarith
  have hb : 0 < 4 / 3 * √R := by positivity
  have hneg : -Real.exp (a * R) / a = Real.exp (a * R) / (4 / 3 * √R) := by
    rw [ha]; field_simp
  rw [hneg]
  calc Real.exp (a * R) / (4 / 3 * √R) ≤ (1 / (4 / 3 * √R * R)) / (4 / 3 * √R) :=
        div_le_div_of_nonneg_right hexp hb.le
    _ = 9 / 16 * (1 / R ^ 2) := by
        have : (√R) ^ 2 = R := Real.sq_sqrt hR0.le
        field_simp
        nlinarith only [this]
    _ ≤ R ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hR0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
        have : 0 ≤ 1 / R ^ 2 := by positivity
        nlinarith only [this]

/-- A continuous function bounded by `K e(u)` on `[R, ∞)`: integrable with integral `≤ K R^{-2}`. -/
lemma tail_pos {g : ℝ → ℝ} (hg : Continuous g) {K R : ℝ} (hR : 10 ≤ R) (hK : 0 ≤ K)
    (hb : ∀ u : ℝ, R ≤ u → |g u| ≤ K * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ))) :
    IntegrableOn g (Ioi R) ∧ |∫ u in Ioi R, g u| ≤ K * R ^ (-2 : ℝ) := by
  obtain ⟨hI, hv⟩ := exp_tail hR
  have hKI := hI.const_mul K
  have hgI : IntegrableOn g (Ioi R) :=
    Integrable.mono' hKI hg.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
      rw [Real.norm_eq_abs]; exact hb u (le_of_lt hu)))
  refine ⟨hgI, ?_⟩
  calc |∫ u in Ioi R, g u| ≤ ∫ u in Ioi R, ‖g u‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi R, K * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) :=
        setIntegral_mono_on hgI.norm hKI measurableSet_Ioi fun u hu => by
          rw [Real.norm_eq_abs]; exact hb u (le_of_lt hu)
    _ = K * ∫ u in Ioi R, Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := integral_const_mul _ _
    _ ≤ K * R ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hv hK


/-- `f_*` has the Airy envelope `C (1+|u|)^{-3/2} e(u)`. -/
lemma fAiry_env : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, ‖fAiry u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u := by
  set α : ℝ := |airyZero 1| with hα
  have hα0 : 0 ≤ α := abs_nonneg _
  have hcont : ContinuousOn (fun u : ℂ => ‖fAiry u‖) (Metric.closedBall (airyZero 1 : ℂ) 1) :=
    (fAiry_differentiable.continuous.norm).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (airyZero 1 : ℂ) 1).exists_bound_of_continuousOn hcont
  set M' : ℝ := |M| with hM'
  have hM'0 : 0 ≤ M' := abs_nonneg _
  set B : ℝ := 2 + α with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  set L : ℝ := Real.exp ((4 / 3) * (1 + (α + 1)) ^ 3) * B ^ (3 / 2 : ℝ) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨9 * B + M' * L, by positivity, fun u => ?_⟩
  have he := airyEnv_pos u
  have hu1 : 0 ≤ (1 + ‖u‖) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  by_cases hfar : 1 ≤ ‖(airyZero 1 : ℂ) - u‖
  · have hAi := airyAiC_norm_sq_le u
    have hx : ‖(airyZero 1 : ℂ) - u‖ ≤ ‖(airyZero 1 : ℂ) - u‖ := le_rfl
    have hu : 1 + ‖u‖ ≤ B * ‖(airyZero 1 : ℂ) - u‖ := by
      have h1 : ‖u‖ ≤ α + ‖(airyZero 1 : ℂ) - u‖ := by
        have := norm_le_norm_add_norm_sub' u (airyZero 1 : ℂ)
        have e : ‖(airyZero 1 : ℂ)‖ = α := by rw [hα, Complex.norm_real, Real.norm_eq_abs]
        rw [e, norm_sub_rev] at this; linarith
      nlinarith only [h1, hfar, hα0]
    have hxp : 0 < ‖(airyZero 1 : ℂ) - u‖ := by linarith
    have hp1 : 0 < 1 + ‖u‖ := by positivity
    have hnorm : ‖fAiry u‖ = ‖airyAiC u‖ ^ 2 / ‖(airyZero 1 : ℂ) - u‖ := by
      unfold fAiry; rw [norm_div, norm_pow]
    rw [hnorm]
    have e1 : (1 + ‖u‖) ^ (-(1 / 2) : ℝ) = (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * (1 + ‖u‖) := by
      rw [show (-(1 / 2) : ℝ) = -(3 / 2) + 1 by norm_num, Real.rpow_add hp1, Real.rpow_one]
    calc ‖airyAiC u‖ ^ 2 / ‖(airyZero 1 : ℂ) - u‖
        ≤ (9 * (1 + ‖u‖) ^ (-(1 / 2) : ℝ) * airyEnv u) / ‖(airyZero 1 : ℂ) - u‖ :=
          div_le_div_of_nonneg_right hAi hxp.le
      _ = 9 * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u * ((1 + ‖u‖) / ‖(airyZero 1 : ℂ) - u‖) := by
          rw [e1]; field_simp
      _ ≤ 9 * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u * B := by
          gcongr
          rw [div_le_iff₀ hxp]; exact hu
      _ ≤ (9 * B + M' * L) * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u := by
          have : 0 ≤ M' * L * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := by positivity
          nlinarith only [this]
  · have hnear := not_le.mp hfar
    have hball : (airyZero 1 : ℂ) - u ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; exact hnear.le
    have hu' : u ∈ Metric.closedBall (airyZero 1 : ℂ) 1 := by
      rw [mem_closedBall_iff_norm, norm_sub_rev]; exact hnear.le
    have h1 : ‖fAiry u‖ ≤ M' := by
      have := hM u hu'
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_abs_self _)
    have hnu : ‖u‖ ≤ α + 1 := by
      have := norm_le_norm_add_norm_sub' u (airyZero 1 : ℂ)
      have e : ‖(airyZero 1 : ℂ)‖ = α := by rw [hα, Complex.norm_real, Real.norm_eq_abs]
      rw [e, norm_sub_rev] at this; linarith
    have h2 := airyEnv_ge_of_norm_le hnu
    have h3 : (1 + ‖u‖) ^ (-(3 / 2) : ℝ) ≥ (B) ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hB]; linarith) (by norm_num)
    have hBp : 0 < B ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h4 : (B) ^ (-(3 / 2) : ℝ) = 1 / B ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_neg (by linarith), one_div]
    have hLe : M' ≤ M' * L * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := by
      have h5 : L * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) ≥ 1 := by
        have : (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u ≥ (1 / B ^ (3 / 2 : ℝ)) * Real.exp (-(4 / 3) * (1 + (α + 1)) ^ 3) := by
          rw [← h4]; exact mul_le_mul h3 h2 (by positivity) hu1
        calc L * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u)
            ≥ L * ((1 / B ^ (3 / 2 : ℝ)) * Real.exp (-(4 / 3) * (1 + (α + 1)) ^ 3)) :=
              mul_le_mul_of_nonneg_left this hL0
          _ = 1 := by
              rw [hL]; field_simp; rw [mul_comm, ← Real.exp_add]; simp
      nlinarith only [h5, hM'0]
    have hfin : M' * L * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) ≤
        (9 * B + M' * L) * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u := by
      have : 0 ≤ 9 * B * ((1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) := by positivity
      nlinarith only [this]
    exact h1.trans (hLe.trans hfin)


/-- On the real axis `f_*(u) = Ai(u)²/(a_1 - u)` (real). -/
lemma fAiry_ofReal (u : ℝ) : fAiry (u : ℂ) = ((airyAi u ^ 2 / (airyZero 1 - u) : ℝ) : ℂ) := by
  unfold fAiry
  rw [airyAiC_ofReal]; push_cast; rfl

/-- `f_*` is integrable on `ℝ` and `∫ f_* = 0`. -/
theorem fAiry_integral_zero :
    Integrable (fun x : ℝ => fAiry (x : ℂ)) ∧ ∫ x : ℝ, fAiry (x : ℂ) = 0 := by
  obtain ⟨C, hC, hb⟩ := fAiry_env
  have hq := airy_quadrature fAiry_differentiable hC (by norm_num : (-(3 / 2 : ℝ)) < -1) hb
  refine ⟨airy_integrable_real fAiry_differentiable hC (by norm_num : (-(3 / 2 : ℝ)) < -1) hb, ?_⟩
  have h0 : HasSum (fun n : ℕ => fAiry (airyZero (n + 1) : ℂ) / (deriv airyAiC (airyZero (n + 1) : ℂ)) ^ 2) 0 := by
    convert hasSum_zero using 2 with n
    rw [fAiry_at_zero]; simp
  exact hq.unique h0

/-- The real part of `f_*` on `(-∞, -R]`: `∫_{(-∞,-R]} Re f_* = ∫_R^∞ Ai(-t)²/(t - |a_1|) dt`. -/
lemma fAiry_neg_tail (R : ℝ) :
    ∫ u in Iic (-R), (fAiry (u : ℂ)).re = ∫ t in Ioi R, airyAi (-t) ^ 2 / (t - -airyZero 1) := by
  rw [← integral_comp_neg_Ioi R (fun u : ℝ => (fAiry (u : ℂ)).re)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [fAiry_ofReal, Complex.ofReal_re]
  congr 1; ring

/-- `|Re f_*(u)| ≤ 9 e(u)` for real `u ≥ 1`... in the form used on the positive axis (`u ≥ 10`). -/
lemma fAiry_pos_le {u : ℝ} (hu : 10 ≤ u) : |(fAiry (u : ℂ)).re| ≤ 9 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have h1 := airyAiC_norm_sq_le (u : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, airyEnv_ofReal_nonneg hu0.le] at h1
  have h2 : (1 + u) ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h3 : ‖fAiry (u : ℂ)‖ ≤ 9 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by
    unfold fAiry
    rw [norm_div, norm_pow]
    have hx : 1 ≤ ‖(airyZero 1 : ℂ) - u‖ := by
      have : ‖(airyZero 1 : ℂ) - u‖ = |airyZero 1 - u| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [this]
      have := airyZero_neg 1
      rw [abs_of_neg (by linarith)]; linarith
    have he := Real.exp_pos (-(4 / 3) * u ^ (3 / 2 : ℝ))
    calc ‖airyAiC (u : ℂ)‖ ^ 2 / ‖(airyZero 1 : ℂ) - u‖ ≤ ‖airyAiC (u : ℂ)‖ ^ 2 :=
          div_le_self (by positivity) hx
      _ ≤ 9 * (1 + u) ^ (-(1 / 2) : ℝ) * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := h1
      _ ≤ 9 * 1 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  exact (abs_re_le_norm _).trans h3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.tail_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_pos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.fAiry_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fAiry_env

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.fAiry_integral_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fAiry_integral_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.fAiry_pos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fAiry_pos_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
