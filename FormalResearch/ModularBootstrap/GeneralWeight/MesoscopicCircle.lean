module

public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQ
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge
public import FormalResearch.ModularBootstrap.FiveTerm.LowerGoodCircle
public import FormalResearch.ModularBootstrap.FiveTerm.LowerGoodWtilde
public import FormalResearch.SignUncertainty.AiryEtaUnfold
public import FormalResearch.SignUncertainty.CtDyadicArea
public import FormalResearch.SignUncertainty.CtDyadicRadius

/-!
# Mesoscopic good Airy circle with `O(1)` circle mass (`ctu:main`, Step A3)

Envelope-to-circle theorem for any fixed-weight problem `prob : FixedWeightProblem` and any
shifted Airy chart `phi` (satisfying `LowerChart c0 γ0 c1 phi uhat`, with no sign condition on `c0`
and no violator hypothesis on `g`):

* `mesoscopic_good_circle`: for all sufficiently large `c` and every weakly feasible `(T, g)`
  (`prob.IsWeaklyFeasible (c / 12) T g`), there exist `N : ℕ` and
  `R ∈ [c^{1/2} / 100, (9 / 400) * c^{1/2}]` such that `LowerGoodCircle N R` and
  `lowerEta prob phi c g R ≤ C_η` (with `C_η` depending only on `prob` and the chart constants).

The proof sets `A := c^{1/4}`, `r₀ := A / 10 = c^{1/4} / 10` (i.e. `c1_eff = (1/10) c^{-1/12}`),
bounds the semicircle arc mass `hdArcMass A G ≤ 8 C₀ e` from `LemmaQSrcData.part2` (since
`σ_c A ~ c^{-1/12} log c → 0` and `(1 - e^{2iθ})²` cancels `(A sin θ)⁻¹`) and the diameter
second moment `∫_{-A}^A t² ‖G(t)‖ dt ≤ A²` from `LemmaQSrcData.part3`, and then directly invokes
`airy_eta_le_arcs`, `ct_area_of_zeta`, `lowerGood_wtilde_props`, `lowerGood_wtilde_inv_norm_area_le`,
`markov_lintegral`, `lowerGoodSet_measure`, and `lowerGood_circle_of_phase`.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Set Metric intervalIntegral
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.SignUncertainty
open FormalResearch.HalfDiscCauchy

noncomputable section

/-- The mesoscopic radius range `R ∈ [c^{1/2} / 100, (9 / 400) * c^{1/2}]`. -/
def MesoscopicRadiusRange (c R : ℝ) : Prop :=
  c ^ (1 / 2 : ℝ) / 100 ≤ R ∧ R ≤ (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ)

private lemma norm_one_sub_exp_two_I_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * (θ : ℂ) * I)‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hce : Complex.exp (2 * (θ : ℂ) * I) = (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I := by
    rw [show 2 * (θ : ℂ) * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I (2 * θ)
  rw [hce]
  have hre : (1 - ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I)).re = 1 - Real.cos (2 * θ) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have him : (1 - ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I)).im = -Real.sin (2 * θ) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_sub]
  rw [hre, him]
  have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    have := Real.cos_two_mul θ
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith only [this, hsc]
  have hsc2 := Real.sin_sq_add_cos_sq (2 * θ)
  have halg : (1 - Real.cos (2 * θ)) * (1 - Real.cos (2 * θ)) + -Real.sin (2 * θ) * -Real.sin (2 * θ) =
      2 * (1 - Real.cos (2 * θ)) := by nlinarith only [hsc2]
  rw [halg, hcos]; ring

private lemma neg_sq_not_neg_real_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    ¬ ((-(w ^ 2)).im = 0 ∧ (-(w ^ 2)).re ≤ 0) := by
  intro ⟨him, hre⟩
  have h1 : (-(w ^ 2)).im = -(2 * w.re * w.im) := by
    simp [sq, Complex.mul_im]; ring
  have h2 : (-(w ^ 2)).re = w.im ^ 2 - w.re ^ 2 := by
    simp [sq, Complex.mul_re]
  rw [h1] at him
  have hwre : w.re = 0 := by nlinarith only [him, hw]
  rw [h2, hwre] at hre
  nlinarith only [hre, hw]

private lemma ofProblem_src_eq (prob : FixedWeightProblem) :
    (CommonSource.ofProblem prob).src = ShiftSource.ofProblem prob := rfl

private lemma psiTildeSrc_commonSource_ofProblem (prob : FixedWeightProblem) :
    psiTildeSrc (CommonSource.ofProblem prob).src = psiTilde prob :=
  psiTildeSrc_ofProblem prob

/-- Analyticity of `airyGReg (psiTilde prob c g) A` on `closedBall 0 A` when `A² ≤ Q.AC c²`. -/
private lemma mesoscopic_GReg_analytic (prob : FixedWeightProblem)
    (Q : LemmaQSrcData (CommonSource.ofProblem prob))
    {c A : ℝ} {g : ℝ → ℝ}
    (hcQ : Q.cQ ≤ c) (hA : 0 < A) (hA_ub : A ^ 2 ≤ Q.AC c ^ 2)
    (hg : TestClass prob (c / 12) g) :
    AnalyticOnNhd ℂ (airyGReg (psiTilde prob c g) A) (closedBall (0 : ℂ) A) := by
  have hc0 : 0 < c := by linarith only [Q.hcQ_10000, hcQ]
  have han : AnalyticOnNhd ℂ (psiTilde prob c g) (psiDom c) := by
    have h := Q.analytic hcQ ((ofProblem_testClass_iff prob).mpr hg)
    rw [ofProblem_src_eq, psiTildeSrc_ofProblem] at h
    exact h
  intro w hw
  have hw_norm : ‖w‖ ≤ A := mem_closedBall_zero_iff.mp hw
  have hneg_mem : -(w ^ 2) ∈ psiDom c :=
    Q.closedBall_subset_psiDom hc0 (by
      rw [mem_closedBall_zero_iff, norm_neg, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans hA_ub)
  have hpsi_an : AnalyticAt ℂ (fun z : ℂ => psiTilde prob c g (-(z ^ 2))) w :=
    (han (-(w ^ 2)) hneg_mem).comp (f := fun z : ℂ => -(z ^ 2)) ((analyticAt_id.pow 2).neg)
  have hAc : (A : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hA 2).ne'
  have htap_an : AnalyticAt ℂ (fun z : ℂ => (1 - z ^ 2 / (A : ℂ) ^ 2) ^ 2 * z) w :=
    ((analyticAt_const.sub ((analyticAt_id.pow 2).div analyticAt_const hAc)).pow 2).mul analyticAt_id
  have hexp_an : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)) w :=
    (analyticAt_const.mul (analyticAt_id.pow 3)).cexp
  exact (htap_an.mul hpsi_an).mul hexp_an

/-- Semicircle arc-mass bound for `airyGReg (psiTilde prob c g) A` from `LemmaQSrcData.part2`:
when `A² ≤ Q.AC c²` and `generalSigma Q.D.p_e c * A ≤ 1`,
`hdArcMass A (airyGReg (psiTilde prob c g) A) ≤ 8 * Q.C0 * Real.exp 1`. -/
private lemma mesoscopic_arcMass_le (prob : FixedWeightProblem)
    (Q : LemmaQSrcData (CommonSource.ofProblem prob))
    {c A : ℝ} {g : ℝ → ℝ}
    (hcQ : Q.cQ ≤ c) (hA : 0 < A) (hA_ub : A ^ 2 ≤ Q.AC c ^ 2)
    (hσA : generalSigma Q.D.p_e c * A ≤ 1)
    (hg : TestClass prob (c / 12) g) (hM : 0 < prob.cardyNorm (c / 12) g) :
    hdArcMass A (airyGReg (psiTilde prob c g) A) ≤ 8 * Q.C0 * Real.exp 1 := by
  have hg_src : TestClass (CommonSource.ofProblem prob).src (c / 12) g :=
    (ofProblem_testClass_iff prob).mpr hg
  have hM_src : 0 < (CommonSource.ofProblem prob).src.cardyNorm (c / 12) g := by
    rw [ofProblem_src_eq, ofProblem_cardyNorm]; exact hM
  obtain ⟨-, -, hp2⟩ := Q.part2 hcQ hg_src hM_src
  have hσ_nn : 0 ≤ generalSigma Q.D.p_e c :=
    generalSigma_nonneg Q.D.hp_e_nn (by linarith only [Q.hcQ_10000, hcQ])
  have hpt : ∀ θ ∈ Icc (0 : ℝ) π,
      ‖airyGReg (psiTilde prob c g) A ((A : ℂ) * Complex.exp (θ * I))‖ * A ≤
        4 * Q.C0 * Real.exp 1 * Real.sin θ := by
    intro θ hθ
    set w : ℂ := (A : ℂ) * Complex.exp (θ * I)
    have hwn : ‖w‖ = A := SignUncertainty.norm_arc hA θ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have htap : ‖(1 : ℂ) - w ^ 2 / (A : ℂ) ^ 2‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
      have hw2 : w ^ 2 / (A : ℂ) ^ 2 = Complex.exp (2 * (θ : ℂ) * I) := by
        dsimp [w]
        have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
        rw [mul_pow, ← Complex.exp_nat_mul]
        field_simp [hAc]
        congr 1; ring
      rw [hw2, norm_one_sub_exp_two_I_sq]
    rcases eq_or_lt_of_le hsin_nn with hsin0 | hsin_pos
    · have htap0 : ‖(1 : ℂ) - w ^ 2 / (A : ℂ) ^ 2‖ = 0 := by
        have h1 : ‖(1 : ℂ) - w ^ 2 / (A : ℂ) ^ 2‖ ^ 2 = 0 := by rw [htap, ← hsin0]; ring
        exact (pow_eq_zero_iff two_ne_zero).mp h1
      have hG0 : ‖airyGReg (psiTilde prob c g) A w‖ = 0 := by
        unfold airyGReg
        simp [htap0]
      rw [hG0, zero_mul, ← hsin0, mul_zero]
    · have hw_im : 0 < w.im := by rw [im_arc]; exact mul_pos hA hsin_pos
      have hu_mem : -(w ^ 2) ∈ closedBall (0 : ℂ) (Q.AC c ^ 2) := by
        rw [mem_closedBall_zero_iff, norm_neg, norm_pow, hwn]; exact hA_ub
      have hu_cut := neg_sq_not_neg_real_of_im_pos hw_im
      have hψ := hp2 (-(w ^ 2)) hu_mem hu_cut
      rw [psiTildeSrc_commonSource_ofProblem] at hψ
      obtain ⟨hre_sq, henv_sq⟩ := lowerGood_airyEnv_neg_sq_of_im_pos hw_im
      have hu_norm : ‖-(w ^ 2)‖ ^ (-(1 / 2 : ℝ)) = A⁻¹ := by
        rw [norm_neg, norm_pow, hwn, ← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le]
        norm_num; exact Real.rpow_neg_one A
      have hexp_le : Real.exp (generalSigma Q.D.p_e c * w.im) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        have hwim_le : w.im ≤ A := by
          rw [im_arc]; nlinarith [Real.sin_le_one θ, hA]
        calc generalSigma Q.D.p_e c * w.im ≤ generalSigma Q.D.p_e c * A :=
              mul_le_mul_of_nonneg_left hwim_le hσ_nn
          _ ≤ 1 := hσA
      have hG_norm : ‖airyGReg (psiTilde prob c g) A w‖ =
          ‖(1 : ℂ) - w ^ 2 / (A : ℂ) ^ 2‖ ^ 2 * A * ‖psiTilde prob c g (-(w ^ 2))‖ *
            ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ := by
        unfold airyGReg
        rw [norm_mul, norm_mul, norm_mul, norm_pow, hwn]
      rw [hG_norm, htap]
      have hcancel : airyEnv (-(w ^ 2)) * ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ = 1 := by
        rw [henv_sq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]
      have hψ_mul : ‖psiTilde prob c g (-(w ^ 2))‖ * ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ ≤
          Q.C0 * Real.exp 1 * A⁻¹ * (A * Real.sin θ)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right hψ (norm_nonneg (Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)))
        rw [hre_sq, hu_norm] at h1
        have h2 : Q.C0 * airyEnv (-(w ^ 2)) * Real.exp (generalSigma Q.D.p_e c * w.im) * A⁻¹ * w.im⁻¹ *
              ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ =
            Q.C0 * (airyEnv (-(w ^ 2)) * ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖) *
              Real.exp (generalSigma Q.D.p_e c * w.im) * A⁻¹ * w.im⁻¹ := by ring
        rw [h2, hcancel, mul_one] at h1
        have hwim_eq : w.im = A * Real.sin θ := im_arc A θ
        rw [hwim_eq] at h1
        have hC0 : 0 ≤ Q.C0 := Q.hC0.le
        have hAinv : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
        have hsinv : 0 ≤ (A * Real.sin θ)⁻¹ := inv_nonneg.mpr (mul_pos hA hsin_pos).le
        exact h1.trans (by
          have hexp' : Real.exp (generalSigma Q.D.p_e c * (A * Real.sin θ)) ≤ Real.exp 1 := by
            rwa [← hwim_eq]
          gcongr)
      calc 4 * Real.sin θ ^ 2 * A * ‖psiTilde prob c g (-(w ^ 2))‖ *
              ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ * A
          = 4 * Real.sin θ ^ 2 * A ^ 2 *
              (‖psiTilde prob c g (-(w ^ 2))‖ * ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖) := by ring
        _ ≤ 4 * Real.sin θ ^ 2 * A ^ 2 * (Q.C0 * Real.exp 1 * A⁻¹ * (A * Real.sin θ)⁻¹) := by
              gcongr
        _ = 4 * Q.C0 * Real.exp 1 * Real.sin θ := by
              field_simp [hA.ne', hsin_pos.ne']
  have hG_cont : ContinuousOn (airyGReg (psiTilde prob c g) A) (closedBall (0 : ℂ) A) :=
    (mesoscopic_GReg_analytic prob Q hcQ hA hA_ub hg).continuousOn
  have hint_L : IntervalIntegrable
      (fun θ : ℝ => ‖airyGReg (psiTilde prob c g) A ((A : ℂ) * Complex.exp (θ * I))‖ * A)
      volume 0 π := by
    refine (ContinuousOn.mul (hG_cont.norm.comp (by fun_prop) fun θ _ => ?_)
      continuousOn_const).intervalIntegrable_of_Icc Real.pi_pos.le
    rw [mem_closedBall_zero_iff, SignUncertainty.norm_arc hA θ]
  have hint_R : IntervalIntegrable (fun θ : ℝ => 4 * Q.C0 * Real.exp 1 * Real.sin θ) volume 0 π :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 π
  have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hint_L hint_R hpt
  have hsin_int : ∫ θ in (0 : ℝ)..π, 4 * Q.C0 * Real.exp 1 * Real.sin θ = 8 * Q.C0 * Real.exp 1 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]; ring
  exact hmono.trans_eq hsin_int

/-- Diameter second-moment bound for `airyGReg (psiTilde prob c g) A` from `LemmaQSrcData.part3`:
`∫ t in (-A)..A, t² ‖G(t)‖ dt ≤ A²`. -/
private lemma mesoscopic_diam_moment_le (prob : FixedWeightProblem)
    (Q : LemmaQSrcData (CommonSource.ofProblem prob))
    {c A T : ℝ} {g : ℝ → ℝ}
    (hcQ : Q.cQ ≤ c) (hA : 0 < A) (hA_ub : A ^ 2 ≤ Q.AC c ^ 2)
    (hg : prob.IsWeaklyFeasible (c / 12) T g) :
    ∫ t in (-A)..A, t ^ 2 * ‖airyGReg (psiTilde prob c g) A (t : ℂ)‖ ≤ A * A := by
  have hc0 : 0 < c := by linarith only [Q.hcQ_10000, hcQ]
  have hg_src : (CommonSource.ofProblem prob).src.IsWeaklyFeasible (c / 12) T g :=
    (ofProblem_isWeaklyFeasible_iff prob).mpr hg
  have hsf : (CommonSource.ofProblem prob).src.IsSlackFeasible (c / 12) T 0 g := Q.isSlackZero hcQ hg_src
  have hL1 : ∫ u in (-(Q.AC c ^ 2))..(Q.AC c ^ 2), ‖psiTilde prob c g (u : ℂ)‖ ≤ 1 := by
    have h := (Q.part3 hcQ hsf).2.1
    rw [ofProblem_src_eq, psiTildeSrc_ofProblem] at h
    exact h
  have han : AnalyticOnNhd ℂ (psiTilde prob c g) (psiDom c) := by
    have h := Q.analytic hcQ hg_src.1
    rw [ofProblem_src_eq, psiTildeSrc_ofProblem] at h
    exact h
  have hΨ_contQ : ContinuousOn (psiTilde prob c g) (closedBall (0 : ℂ) (Q.AC c ^ 2)) :=
    han.continuousOn.mono (Q.closedBall_subset_psiDom hc0)
  have hΨ_contA : ContinuousOn (psiTilde prob c g) (closedBall (0 : ℂ) (A ^ 2)) :=
    hΨ_contQ.mono (closedBall_subset_closedBall hA_ub)
  have hG_cont : ContinuousOn (airyGReg (psiTilde prob c g) A) (closedBall (0 : ℂ) A) :=
    airyGReg_continuousOn hA le_rfl hΨ_contA
  have hpt : ∀ t ∈ Icc (-A) A,
      t ^ 2 * ‖airyGReg (psiTilde prob c g) A (t : ℂ)‖ ≤
        A ^ 2 * (|t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖) := by
    intro t ht
    have ht_abs : |t| ≤ A := abs_le.mpr ht
    have ht2_le : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
    have htap : ‖(1 : ℂ) - (t : ℂ) ^ 2 / (A : ℂ) ^ 2‖ ≤ 1 := by
      rw [show (1 : ℂ) - (t : ℂ) ^ 2 / (A : ℂ) ^ 2 = ((1 - t ^ 2 / A ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
          have : t ^ 2 / A ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hA)).mpr ht2_le
          linarith)]
      have : 0 ≤ t ^ 2 / A ^ 2 := div_nonneg (sq_nonneg t) (sq_nonneg A)
      linarith
    have hexp : ‖Complex.exp ((4 / 3 : ℂ) * I * (t : ℂ) ^ 3)‖ = 1 := by
      rw [show (4 / 3 : ℂ) * I * (t : ℂ) ^ 3 = (((4 / 3 : ℝ) * t ^ 3 : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hG_eq : ‖airyGReg (psiTilde prob c g) A (t : ℂ)‖ =
        ‖(1 : ℂ) - (t : ℂ) ^ 2 / (A : ℂ) ^ 2‖ ^ 2 * |t| *
          ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ * 1 := by
      unfold airyGReg
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hexp]
      congr 2; push_cast; ring
    rw [hG_eq, mul_one]
    have htap2 : ‖(1 : ℂ) - (t : ℂ) ^ 2 / (A : ℂ) ^ 2‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) htap 2; simpa using this
    have h1 : ‖(1 : ℂ) - (t : ℂ) ^ 2 / (A : ℂ) ^ 2‖ ^ 2 * |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ ≤
        |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ := by
      have : 0 ≤ |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      nlinarith
    exact mul_le_mul ht2_le h1 (by positivity) (sq_nonneg A)
  have hint_L : IntervalIntegrable (fun t : ℝ => t ^ 2 * ‖airyGReg (psiTilde prob c g) A (t : ℂ)‖) volume (-A) A := by
    refine ((continuous_pow 2).continuousOn.mul (hG_cont.norm.comp continuous_ofReal.continuousOn fun t ht => ?_))
      |>.intervalIntegrable_of_Icc (by linarith)
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
  have hcont_R : ContinuousOn (fun t : ℝ => |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖) (Icc (-A) A) := by
    refine continuous_abs.continuousOn.mul (hΨ_contA.norm.comp (by fun_prop) fun t ht => ?_)
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg t)]
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
  have hint_R : IntervalIntegrable (fun t : ℝ => A ^ 2 * (|t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖)) volume (-A) A :=
    (continuousOn_const.mul hcont_R).intervalIntegrable_of_Icc (by linarith)
  have hmono := intervalIntegral.integral_mono_on (by linarith) hint_L hint_R hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsplit : ∫ t in (-A)..A, |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ =
      2 * ∫ t in (0 : ℝ)..A, t * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ := by
    have hi1 : IntervalIntegrable (fun t : ℝ => |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖) volume (-A) 0 :=
      (hcont_R.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun t : ℝ => |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖) volume 0 A :=
      (hcont_R.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hA.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hneg : ∫ t in (-A)..(0 : ℝ), |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ =
        ∫ t in (0 : ℝ)..A, t * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -A) (b := 0)
        (fun t : ℝ => |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖)
      simp only [neg_neg, neg_zero, abs_neg, neg_sq] at hcomp
      rw [hcomp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hA.le] at ht
      rw [abs_of_nonneg ht.1]
    have hpos : ∫ t in (0 : ℝ)..A, |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ =
        ∫ t in (0 : ℝ)..A, t * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hA.le] at ht; rw [abs_of_nonneg ht.1]
    rw [hneg, hpos]; ring
  have hsub : 2 * ∫ t in (0 : ℝ)..A, t * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ =
      ∫ u in (-(A ^ 2))..(0 : ℝ), ‖psiTilde prob c g (u : ℂ)‖ := by
    have hcov := intervalIntegral.integral_comp_mul_deriv'
      (a := 0) (b := A) (f := fun t : ℝ => -(t ^ 2)) (f' := fun t : ℝ => -(2 * t))
      (g := fun u : ℝ => ‖psiTilde prob c g (u : ℂ)‖)
      (fun t _ => ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring))
      (by fun_prop)
      (by
        refine hΨ_contA.norm.comp continuous_ofReal.continuousOn fun u hu => ?_
        rcases hu with ⟨t, ht, rfl⟩
        rw [uIcc_of_le hA.le] at ht
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg t)]
        exact pow_le_pow_left₀ ht.1 ht.2 2)
    simp only [zero_pow two_ne_zero, neg_zero, Function.comp_apply] at hcov
    rw [intervalIntegral.integral_symm (-(A ^ 2)) 0] at hcov
    have h2 : ∫ t in (0 : ℝ)..A, ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ * -(2 * t) =
        -(2 * ∫ t in (0 : ℝ)..A, t * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    linarith [hcov, h2]
  have hle_L1 : ∫ u in (-(A ^ 2))..(0 : ℝ), ‖psiTilde prob c g (u : ℂ)‖ ≤
      ∫ u in (-(Q.AC c ^ 2))..(Q.AC c ^ 2), ‖psiTilde prob c g (u : ℂ)‖ := by
    have hcont_r : ContinuousOn (fun u : ℝ => ‖psiTilde prob c g (u : ℂ)‖) (Icc (-(Q.AC c ^ 2)) (Q.AC c ^ 2)) :=
      hΨ_contQ.norm.comp continuous_ofReal.continuousOn fun u hu => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu
    have hQA2_nn : 0 ≤ Q.AC c ^ 2 := sq_nonneg _
    have hA2_nn : 0 ≤ A ^ 2 := sq_nonneg A
    have hi1 : IntervalIntegrable (fun u : ℝ => ‖psiTilde prob c g (u : ℂ)‖) volume (-(Q.AC c ^ 2)) (-(A ^ 2)) :=
      (hcont_r.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun u : ℝ => ‖psiTilde prob c g (u : ℂ)‖) volume (-(A ^ 2)) 0 :=
      (hcont_r.mono (Icc_subset_Icc (by linarith) hQA2_nn)).intervalIntegrable_of_Icc (by linarith)
    have hi3 : IntervalIntegrable (fun u : ℝ => ‖psiTilde prob c g (u : ℂ)‖) volume 0 (Q.AC c ^ 2) :=
      (hcont_r.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hQA2_nn
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hnn1 : 0 ≤ ∫ u in (-(Q.AC c ^ 2))..(-(A ^ 2)), ‖psiTilde prob c g (u : ℂ)‖ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
    have hnn3 : 0 ≤ ∫ u in (0 : ℝ)..(Q.AC c ^ 2), ‖psiTilde prob c g (u : ℂ)‖ :=
      intervalIntegral.integral_nonneg hQA2_nn fun _ _ => norm_nonneg _
    linarith
  calc ∫ t in (-A)..A, t ^ 2 * ‖airyGReg (psiTilde prob c g) A (t : ℂ)‖
      ≤ A ^ 2 * ∫ t in (-A)..A, |t| * ‖psiTilde prob c g ((-(t ^ 2) : ℝ) : ℂ)‖ := hmono
    _ = A ^ 2 * ∫ u in (-(A ^ 2))..(0 : ℝ), ‖psiTilde prob c g (u : ℂ)‖ := by rw [hsplit, hsub]
    _ ≤ A ^ 2 * 1 := mul_le_mul_of_nonneg_left (hle_L1.trans hL1) (sq_nonneg A)
    _ = A * A := by ring

private lemma mesoscopic_markov_select {r₀ K_id K_wt K_M C_env Cφ A : ℝ}
    {F1 F2 : ℝ → ℝ≥0∞}
    (hr10 : 10 ≤ r₀) (hA_pos : 0 < A) (hK_id_pos : 0 < K_id) (hK_wt_pos : 0 < K_wt)
    (hK_M : K_M = 2 * (2 * K_id + 8 * Real.exp Cφ * K_wt))
    (hK_M_pos : 0 < K_M) (hC_env_le : C_env ≤ Cφ)
    (hF1_aem : AEMeasurable F1 (volume.restrict (Ioc r₀ (3 / 2 * r₀))))
    (hF2_aem : AEMeasurable F2 (volume.restrict (Ioc r₀ (3 / 2 * r₀))))
    (hArea_id : ∫⁻ r in Ioc r₀ (3 / 2 * r₀), F1 r ≤ ENNReal.ofReal (K_id * A))
    (hArea_wt : ∫⁻ r in Ioc r₀ (3 / 2 * r₀), F2 r ≤ ENNReal.ofReal (K_wt * A)) :
    ∃ r ∈ lowerGoodSet r₀,
      ENNReal.ofReal 2 * (ENNReal.ofReal 2 * F1 r + ENNReal.ofReal (8 * Real.exp C_env) * F2 r) ≤
        ENNReal.ofReal (2 * (K_M * A + 1) / (r₀ / 36)) := by
  have hr₀_pos : 0 < r₀ := by linarith only [hr10]
  have hK_id_nn : 0 ≤ K_id * A := mul_nonneg hK_id_pos.le hA_pos.le
  let H : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal 2 * (ENNReal.ofReal 2 * F1 r + ENNReal.ofReal (8 * Real.exp C_env) * F2 r)
  have hH_int : ∫⁻ r in Icc r₀ (3 / 2 * r₀), H r ≤ ENNReal.ofReal (K_M * A + 1) := by
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
    have hcomb_aem : AEMeasurable (fun r => ENNReal.ofReal 2 * F1 r + ENNReal.ofReal (8 * Real.exp C_env) * F2 r)
        (volume.restrict (Ioc r₀ (3 / 2 * r₀))) :=
      (hF1_aem.const_mul _).add (hF2_aem.const_mul _)
    have hexp_le : Real.exp C_env ≤ Real.exp Cφ := Real.exp_le_exp.mpr hC_env_le
    have hexp_nn : 0 ≤ 8 * Real.exp C_env := by positivity
    calc ∫⁻ r in Ioc r₀ (3 / 2 * r₀), H r
        = ENNReal.ofReal 2 * ((ENNReal.ofReal 2 * ∫⁻ r in Ioc r₀ (3 / 2 * r₀), F1 r) +
            ENNReal.ofReal (8 * Real.exp C_env) * ∫⁻ r in Ioc r₀ (3 / 2 * r₀), F2 r) := by
          rw [lintegral_const_mul'' _ hcomb_aem, lintegral_add_left' (hF1_aem.const_mul _),
            lintegral_const_mul'' _ hF1_aem, lintegral_const_mul'' _ hF2_aem]
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal 2 * ENNReal.ofReal (K_id * A) +
            ENNReal.ofReal (8 * Real.exp C_env) * ENNReal.ofReal (K_wt * A)) := by gcongr
      _ = ENNReal.ofReal (2 * (2 * (K_id * A) + 8 * Real.exp C_env * (K_wt * A))) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hexp_nn,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (K_M * A + 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 * (2 * (K_id * A) + 8 * Real.exp C_env * (K_wt * A)) ≤ K_M * A := by
            rw [hK_M]; nlinarith [mul_pos hK_wt_pos hA_pos]
          linarith
  exact markov_lintegral (lowerGoodSet_measurable r₀) (fun _ hr => hr.1) H
    (by positivity) (by positivity) (lowerGoodSet_measure hr10) (lowerGoodSet_finite_measure r₀) hH_int

private lemma mesoscopic_area_id {G : ℂ → ℂ} {r₀ A K_sig K_id : ℝ}
    (hr₀_pos : 0 < r₀) (hA9 : 9 * r₀ ≤ A) (hAr₀ : A / r₀ = 10)
    (hK_id : K_id = 7 * K_sig + 8 * (9 * π / 2) * 10 / π)
    (hG_hc : ContinuousOn G (closedHalfDisc A)) (hG_hd : DifferentiableOn ℂ G (openHalfDisc A))
    (hSig : hdArcMass A G ≤ (K_sig * A) / A) (hS2 : ∫ t in (-A)..A, t ^ 2 * ‖G (t : ℂ)‖ ≤ A * A) :
    ∫⁻ r in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
      ENNReal.ofReal (r * ‖G ((r : ℂ) * Complex.exp (φ * I))‖) ≤ ENNReal.ofReal (K_id * A) := by
  have hid_in : ∀ r ∈ Ioc r₀ (3 / 2 * r₀), ∀ φ ∈ Ioo (0 : ℝ) π,
      (id ((r : ℂ) * Complex.exp (φ * I))) ∈ openHalfDisc A ∧
      r₀ / 4 ≤ ‖id ((r : ℂ) * Complex.exp (φ * I))‖ ∧
      ‖id ((r : ℂ) * Complex.exp (φ * I))‖ ≤ A / 4 := fun r hr φ hφ => by
    have hr0 : 0 < r := lt_trans hr₀_pos hr.1
    have hnorm : ‖(r : ℂ) * Complex.exp (φ * I)‖ = r := SignUncertainty.norm_arc hr0 φ
    refine ⟨⟨by rw [id_eq, hnorm]; linarith only [hr.2, hA9, hr₀_pos], ?_⟩,
      by rw [id_eq, hnorm]; linarith only [hr.1, hr₀_pos],
      by rw [id_eq, hnorm]; linarith only [hr.2, hA9, hr₀_pos]⟩
    rw [id_eq, im_arc]; exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
  refine (ct_area_of_zeta hr₀_pos hA9 (by positivity) hG_hc hG_hd hSig hS2
    id continuousOn_id hid_in (fun t _ => ct_inv_norm_area_id hr₀_pos t)).trans ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : 8 * (9 * π / 2) * A * A / (π * r₀) = 8 * (9 * π / 2) * (A / r₀) / π * A := by ring
  rw [h1, hAr₀, hK_id]; ring

private lemma mesoscopic_area_wt {G : ℂ → ℂ} {phi : ℝ → ℂ → ℂ}
    {c1_eff c Cφ r₀ A K_sig K_wt : ℝ}
    (hr10 : 10 ≤ r₀) (hCφ : 0 ≤ Cφ) (hc0 : 0 < c)
    (h_err : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ r₀ ^ 2 / 256)
    (h_der : Cφ * c ^ (-1 : ℝ) ≤ 1 / 4)
    (hρ_eff : ∃ ρ : ℝ, lowerRmax c1_eff c < ρ ∧ DifferentiableOn ℂ (phi c) (ball 0 ρ))
    (him_eff : ∀ x : ℝ, |x| ≤ lowerRmax c1_eff c → (phi c (x : ℂ)).im = 0)
    (hcl_eff : ∀ u : ℂ, ‖u‖ ≤ lowerRmax c1_eff c →
      ‖phi c u - u‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) ∧ ‖deriv (phi c) u - 1‖ ≤ Cφ * c ^ (-1 : ℝ))
    (hr₀_eq : r₀ = c1_eff * c ^ (1 / 3 : ℝ))
    (hA9 : 9 * r₀ ≤ A) (hAr₀ : A / r₀ = 10)
    (hK_wt : K_wt = 7 * K_sig + 8 * (72 * π) * 10 / π)
    (hG_hc : ContinuousOn G (closedHalfDisc A)) (hG_hd : DifferentiableOn ℂ G (openHalfDisc A))
    (hSig : hdArcMass A G ≤ (K_sig * A) / A) (hS2 : ∫ t in (-A)..A, t ^ 2 * ‖G (t : ℂ)‖ ≤ A * A) :
    ContinuousOn (lowerGoodWtilde phi c) {w : ℂ | r₀ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * r₀} ∧
    (∀ r ∈ Ioc r₀ (3 / 2 * r₀), ∀ φ ∈ Ioo (0 : ℝ) π,
      lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I)) ∈ openHalfDisc A ∧
      r₀ / 4 ≤ ‖lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I))‖ ∧
      ‖lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I))‖ ≤ A / 4) ∧
    ∫⁻ r in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
      ENNReal.ofReal (r * ‖G (lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I)))‖) ≤
      ENNReal.ofReal (K_wt * A) := by
  have hr₀_pos : 0 < r₀ := by linarith only [hr10]
  obtain ⟨h_main, h_im, _, _, _, _⟩ :=
    lowerGood_wtilde_props hr10 hCφ h_err h_der hρ_eff him_eff hcl_eff hr₀_eq hc0
  have hwt_cont := lowerGood_wtilde_continuousOn hr10 h_err hcl_eff hρ_eff hr₀_eq hc0
  have hζwt : ∀ r ∈ Ioc r₀ (3 / 2 * r₀), ∀ φ ∈ Ioo (0 : ℝ) π,
      lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I)) ∈ openHalfDisc A ∧
      r₀ / 4 ≤ ‖lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I))‖ ∧
      ‖lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I))‖ ≤ A / 4 := fun r hr φ hφ => by
    have hr0 : 0 < r := lt_trans hr₀_pos hr.1
    set w : ℂ := (r : ℂ) * Complex.exp (φ * I)
    have hwn : ‖w‖ = r := SignUncertainty.norm_arc hr0 φ
    have hwp := h_main w (by rw [hwn]; linarith only [hr.1, hr₀_pos]) (by rw [hwn]; linarith only [hr.2, hr₀_pos])
    have hw_im : 0 < w.im := by rw [im_arc]; exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
    have hwt_im : 0 < (lowerGoodWtilde phi c w).im := h_im w (by rw [hwn]; exact hr.1.le) (by rw [hwn]; exact hr.2) hw_im
    exact ⟨⟨by linarith only [hwp.2.2.2.1, hA9, hr₀_pos], hwt_im⟩,
      hwp.2.2.2.2, by linarith only [hwp.2.2.2.1, hA9, hr₀_pos]⟩
  refine ⟨hwt_cont, hζwt, ?_⟩
  refine (ct_area_of_zeta hr₀_pos hA9 (by positivity) hG_hc hG_hd hSig hS2
    (lowerGoodWtilde phi c) hwt_cont hζwt
    (fun t _ => lowerGood_wtilde_inv_norm_area_le hr10 hCφ h_err h_der hρ_eff him_eff hcl_eff hr₀_eq hc0 t)).trans ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : 8 * (72 * π) * A * A / (π * r₀) = 8 * (72 * π) * (A / r₀) / π * A := by ring
  rw [h1, hAr₀, hK_wt]; ring

/-- Core circle-selection step at a single charge `c` with abstract `Ψ`, `G`, `A`, `r₀`, `c1_eff`. -/
private lemma mesoscopic_circle_core (prob : FixedWeightProblem)
    {phi : ℝ → ℂ → ℂ} {Ψ G : ℂ → ℂ} {c c1_eff r₀ A B Cφ K_sig K_id K_wt K_M C_env C_η : ℝ} {g : ℝ → ℝ}
    (hc0 : 0 < c) (hCφ : 0 ≤ Cφ) (hA_pos : 0 < A) (hr10 : 10 ≤ r₀)
    (hr₀_def : r₀ = A / 10) (hr₀_eq : r₀ = c1_eff * c ^ (1 / 3 : ℝ))
    (hA2 : A ^ 2 = c ^ (1 / 2 : ℝ)) (hA_ub : A ^ 2 ≤ B)
    (hK_id : K_id = 7 * K_sig + 8 * (9 * π / 2) * 10 / π)
    (hK_wt : K_wt = 7 * K_sig + 8 * (72 * π) * 10 / π)
    (hK_M : K_M = 2 * (2 * K_id + 8 * Real.exp Cφ * K_wt))
    (hC_η : C_η = 720 * (K_M + 1))
    (hK_id_pos : 0 < K_id) (hK_wt_pos : 0 < K_wt) (hK_M_pos : 0 < K_M)
    (hC_env : C_env = 5 * c1_eff * Cφ) (hC_env_le : C_env ≤ Cφ)
    (h_err : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ r₀ ^ 2 / 256)
    (h_der : Cφ * c ^ (-1 : ℝ) ≤ 1 / 4)
    (hρ_eff : ∃ ρ : ℝ, lowerRmax c1_eff c < ρ ∧ DifferentiableOn ℂ (phi c) (ball 0 ρ))
    (him_eff : ∀ x : ℝ, |x| ≤ lowerRmax c1_eff c → (phi c (x : ℂ)).im = 0)
    (hcl_eff : ∀ u : ℂ, ‖u‖ ≤ lowerRmax c1_eff c →
      ‖phi c u - u‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) ∧ ‖deriv (phi c) u - 1‖ ≤ Cφ * c ^ (-1 : ℝ))
    (hΨ_eq : Ψ = psiTilde prob c g) (hG_eq : G = airyGReg Ψ A)
    (hΨ_cont : ContinuousOn Ψ (closedBall (0 : ℂ) B))
    (hG_c : ContinuousOn G (closedBall (0 : ℂ) A))
    (hG_hc : ContinuousOn G (closedHalfDisc A))
    (hG_hd : DifferentiableOn ℂ G (openHalfDisc A))
    (hSig : hdArcMass A G ≤ (K_sig * A) / A)
    (hS2 : ∫ t in (-A)..A, t ^ 2 * ‖G (t : ℂ)‖ ≤ A * A) :
    ∃ (N : ℕ) (R : ℝ), LowerGoodCircle N R ∧ MesoscopicRadiusRange c R ∧
      lowerEta prob phi c g R ≤ C_η := by
  have hr₀_pos : 0 < r₀ := by linarith only [hr10]
  have hA9 : 9 * r₀ ≤ A := by rw [hr₀_def]; linarith only [hA_pos]
  have hAr₀ : A / r₀ = 10 := by rw [hr₀_def]; field_simp [hA_pos.ne']
  have hArea_id := mesoscopic_area_id hr₀_pos hA9 hAr₀ hK_id hG_hc hG_hd hSig hS2
  obtain ⟨hwt_cont, hζwt, hArea_wt⟩ := mesoscopic_area_wt hr10 hCφ hc0 h_err h_der hρ_eff him_eff hcl_eff
    hr₀_eq hA9 hAr₀ hK_wt hG_hc hG_hd hSig hS2
  have heta_arcs := airy_eta_le_arcs hr10 hCφ h_err h_der hc0 hr₀_eq hA9 hA_ub hΨ_cont
    hρ_eff him_eff hcl_eff hC_env
  let F1 : ℝ → ℝ≥0∞ := fun r => ∫⁻ φ in Ioo (0 : ℝ) π,
    ENNReal.ofReal (r * ‖G ((r : ℂ) * Complex.exp (φ * I))‖)
  let F2 : ℝ → ℝ≥0∞ := fun r => ∫⁻ φ in Ioo (0 : ℝ) π,
    ENNReal.ofReal (r * ‖G (lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I)))‖)
  have hF1_aem : AEMeasurable F1 (volume.restrict (Ioc r₀ (3 / 2 * r₀))) :=
    ct_lint_aem hG_c continuousOn_id hr₀_pos fun r hr φ hφ =>
      mem_closedBall_zero_iff.mpr (by
        rw [id_eq, SignUncertainty.norm_arc (lt_trans hr₀_pos hr.1) φ]
        linarith only [hr.2, hA9, hr₀_pos])
  have hF2_aem : AEMeasurable F2 (volume.restrict (Ioc r₀ (3 / 2 * r₀))) :=
    ct_lint_aem hG_c hwt_cont hr₀_pos fun r hr φ hφ =>
      mem_closedBall_zero_iff.mpr (le_trans (hζwt r hr φ hφ).2.2 (by linarith only [hA_pos]))
  obtain ⟨r, hr_good, hr_H⟩ := mesoscopic_markov_select hr10 hA_pos hK_id_pos hK_wt_pos hK_M hK_M_pos
    hC_env_le hF1_aem hF2_aem hArea_id hArea_wt
  have hr_Icc : r ∈ Icc r₀ (3 / 2 * r₀) := hr_good.1
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr_Icc.1
  obtain ⟨m, hm⟩ := hr_good.2
  obtain ⟨N, hN_good⟩ := lowerGood_circle_of_phase (hr10.trans hr_Icc.1) m hm
  have hRange : MesoscopicRadiusRange c (r ^ 2) := by
    refine ⟨?_, ?_⟩
    · have h1 : r₀ ^ 2 = c ^ (1 / 2 : ℝ) / 100 := by rw [hr₀_def, div_pow, hA2]; norm_num
      rw [← h1]; exact pow_le_pow_left₀ hr₀_pos.le hr_Icc.1 2
    · have h1 : (3 / 2 * r₀) ^ 2 = (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) := by
        rw [hr₀_def, mul_pow, div_pow, div_pow, hA2]; ring
      rw [← h1]; exact pow_le_pow_left₀ hr_pos.le hr_Icc.2 2
  obtain ⟨hc1_int, hc2_int, heta_le⟩ := heta_arcs r hr_Icc
  have h_eta_eq : lowerEta prob phi c g (r ^ 2) = airyEta Ψ (phi c) (r ^ 2) := by
    rw [hΨ_eq]; unfold lowerEta airyEta lowerF SignUncertainty.airyF; rfl
  have hr_ofReal_eta : ENNReal.ofReal (lowerEta prob phi c g (r ^ 2)) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal 2 * F1 r + ENNReal.ofReal (8 * Real.exp C_env) * F2 r) := by
    rw [← hG_eq] at heta_le hc1_int hc2_int
    rw [h_eta_eq]
    have h1 := ENNReal.ofReal_le_ofReal heta_le
    have hnn1 : ∀ φ : ℝ, 0 ≤ r * ‖G ((r : ℂ) * Complex.exp (φ * I))‖ :=
      fun _ => mul_nonneg hr_pos.le (norm_nonneg _)
    have hnn2 : ∀ φ : ℝ, 0 ≤ r * ‖G (lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I)))‖ :=
      fun _ => mul_nonneg hr_pos.le (norm_nonneg _)
    have h_i1 : ENNReal.ofReal (∫ φ in (0 : ℝ)..π, r * ‖G ((r : ℂ) * Complex.exp (φ * I))‖) = F1 r :=
      ofReal_integral_eq_lintegral_Ioo hc1_int hnn1
    have h_i2 : ENNReal.ofReal (∫ φ in (0 : ℝ)..π,
        r * ‖G (lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I)))‖) = F2 r :=
      ofReal_integral_eq_lintegral_Ioo hc2_int hnn2
    have h_int1_nn : 0 ≤ ∫ φ in (0 : ℝ)..π, r * ‖G ((r : ℂ) * Complex.exp (φ * I))‖ :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun φ _ => hnn1 φ
    have h_int2_nn : 0 ≤ ∫ φ in (0 : ℝ)..π,
        r * ‖G (lowerGoodWtilde phi c ((r : ℂ) * Complex.exp (φ * I)))‖ :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun φ _ => hnn2 φ
    have hexp_nn : 0 ≤ 8 * Real.exp C_env := by positivity
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (mul_nonneg (by norm_num) h_int1_nn) (mul_nonneg hexp_nn h_int2_nn),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hexp_nn, h_i1, h_i2]
  have heta_real : lowerEta prob phi c g (r ^ 2) ≤ 2 * (K_M * A + 1) / (r₀ / 36) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hr_ofReal_eta.trans hr_H)
  have heta_le_C : 2 * (K_M * A + 1) / (r₀ / 36) ≤ C_η := by
    have hA_ge1 : 1 ≤ A := by linarith only [hr10, hr₀_def]
    rw [hr₀_def, hC_η]
    have heq : 2 * (K_M * A + 1) / (A / 10 / 36) = 720 * (K_M + 1 / A) := by
      field_simp [hA_pos.ne']; ring
    rw [heq]
    have h1A : 1 / A ≤ 1 := (div_le_one hA_pos).mpr hA_ge1
    nlinarith
  exact ⟨N, r ^ 2, hN_good, hRange, heta_real.trans heta_le_C⟩

/-- **Step A3 (`mesoscopic_good_circle`)**: for any fixed-weight problem `prob` and any shifted
Airy chart `LowerChart c0 γ0 c1 phi uhat` (with `0 < c1` and arbitrary `c0 : ℝ`), there exist
`cc, C_η > 0` such that for every `c ≥ cc` and every weakly feasible `(T, g)` (no violator
hypothesis!), there exist `N : ℕ` and `R ∈ [c^{1/2} / 100, (9 / 400) * c^{1/2}]` with
`LowerGoodCircle N R` and `lowerEta prob phi c g R ≤ C_η`. -/
theorem mesoscopic_good_circle (prob : FixedWeightProblem)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hc1_pos : 0 < c1) (hchart : LowerChart c0 γ0 c1 phi uhat) :
    ∃ cc C_η : ℝ, 0 < cc ∧ 0 < C_η ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c → prob.IsWeaklyFeasible (c / 12) T g →
        ∃ (N : ℕ) (R : ℝ), LowerGoodCircle N R ∧ MesoscopicRadiusRange c R ∧
          lowerEta prob phi c g R ≤ C_η := by
  let C : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  obtain ⟨c_ch, Cφ, hCφ, hch⟩ := hchart
  let K_sig : ℝ := 8 * Q.C0 * Real.exp 1
  let K_id : ℝ := 7 * K_sig + 8 * (9 * π / 2) * 10 / π
  let K_wt : ℝ := 7 * K_sig + 8 * (72 * π) * 10 / π
  let K_M : ℝ := 2 * (2 * K_id + 8 * Real.exp Cφ * K_wt)
  let C_η : ℝ := 720 * (K_M + 1)
  have hK_sig_pos : 0 < K_sig := by dsimp [K_sig]; have := Q.hC0; positivity
  have hK_id_pos : 0 < K_id := by dsimp [K_id]; positivity
  have hK_wt_pos : 0 < K_wt := by dsimp [K_wt]; positivity
  have hK_M_pos : 0 < K_M := by dsimp [K_M]; positivity
  have hC_η_pos : 0 < C_η := by dsimp [C_η]; positivity
  have hσA_lim : Tendsto (fun c : ℝ => generalSigma Q.D.p_e c * c ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun c : ℝ => Real.log c / c ^ (1 / 12 : ℝ)) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12) |>.tendsto_div_nhds_zero
    have hmul : Tendsto (fun c : ℝ => generalEnvC1 Q.D.p_e * (Real.log c / c ^ (1 / 12 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog.const_mul (generalEnvC1 Q.D.p_e)
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => ?_)
    unfold generalSigma
    rw [div_eq_mul_inv, ← Real.rpow_neg hc.le]
    have hrp : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 4 : ℝ) = c ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc]; norm_num
    calc generalEnvC1 Q.D.p_e * (Real.log c * c ^ (-(1 / 12 : ℝ)))
        = generalEnvC1 Q.D.p_e * (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 4 : ℝ)) * Real.log c := by
          rw [hrp]; ring
      _ = generalEnvC1 Q.D.p_e * c ^ (-(1 / 3 : ℝ)) * Real.log c * c ^ (1 / 4 : ℝ) := by ring
  have hev : ∀ᶠ c : ℝ in atTop,
      Q.cQ ≤ c ∧ c_ch ≤ c ∧ 1 ≤ c ∧
      10 ≤ c ^ (1 / 4 : ℝ) / 10 ∧
      c ^ (1 / 2 : ℝ) ≤ Q.AC c ^ 2 ∧
      generalSigma Q.D.p_e c * c ^ (1 / 4 : ℝ) ≤ 1 ∧
      (1 / 25 : ℝ) * c ^ (1 / 2 : ℝ) ≤ lowerRmax c1 c ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ (c ^ (1 / 4 : ℝ) / 10) ^ 2 / 256 ∧
      Cφ * c ^ (-1 : ℝ) ≤ 1 / 4 ∧
      (1 / 2 : ℝ) * c ^ (-(1 / 12 : ℝ)) ≤ 1 := by
    have h14 : Tendsto (fun c : ℝ => c ^ (1 / 4 : ℝ) / 10) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hm1 : Tendsto (fun c : ℝ => Cφ * c ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul Cφ
    have hm12 : Tendsto (fun c : ℝ => (1 / 2 : ℝ) * c ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).const_mul (1 / 2 : ℝ)
    filter_upwards [eventually_ge_atTop Q.cQ, eventually_ge_atTop c_ch, eventually_ge_atTop (1 : ℝ),
      h14.eventually_ge_atTop 10,
      h16.eventually_ge_atTop (max ((2 * Q.bV ^ 2)⁻¹) ((1 / 25 : ℝ) / (4 * c1 ^ 2))),
      hσA_lim.eventually (Iic_mem_nhds zero_lt_one),
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 100 / 256)),
      hm1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hm12.eventually (Iic_mem_nhds zero_lt_one)] with
        c hQ hch_c hc1 hr10 hc16 hσA h_err0 h_der h_env
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hQA : c ^ (1 / 2 : ℝ) ≤ Q.AC c ^ 2 := by
      rw [Q.AC_sq c hc0.le, hrp23]
      have h1 : (2 * Q.bV ^ 2)⁻¹ ≤ c ^ (1 / 6 : ℝ) := (le_max_left _ _).trans hc16
      have hb : 0 < 2 * Q.bV ^ 2 := mul_pos two_pos (sq_pos_of_pos Q.bV_pos)
      have h2 : 1 ≤ (2 * Q.bV ^ 2) * c ^ (1 / 6 : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hb.le
        rwa [mul_inv_cancel₀ hb.ne'] at this
      have hc12 : 0 ≤ c ^ (1 / 2 : ℝ) := Real.rpow_nonneg hc0.le _
      nlinarith
    have hRmax : (1 / 25 : ℝ) * c ^ (1 / 2 : ℝ) ≤ lowerRmax c1 c := by
      unfold lowerRmax
      rw [hrp23]
      have h1 : (1 / 25 : ℝ) / (4 * c1 ^ 2) ≤ c ^ (1 / 6 : ℝ) := (le_max_right _ _).trans hc16
      have hb : 0 < 4 * c1 ^ 2 := by positivity
      have h2 : (1 / 25 : ℝ) ≤ (4 * c1 ^ 2) * c ^ (1 / 6 : ℝ) := (div_le_iff₀ hb).mp h1 |> fun h => by linarith
      have hc12 : 0 ≤ c ^ (1 / 2 : ℝ) := Real.rpow_nonneg hc0.le _
      nlinarith
    have h_err : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ (c ^ (1 / 4 : ℝ) / 10) ^ 2 / 256 := by
      have hsq : (100 : ℝ) ≤ (c ^ (1 / 4 : ℝ) / 10) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hr10 2
        linarith
      linarith
    exact ⟨hQ, hch_c, hc1, hr10, hQA, hσA, hRmax, h_err, h_der, h_env⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  refine ⟨max cc 1, C_η, by positivity, hC_η_pos, fun {c T g} hc hwf => ?_⟩
  obtain ⟨hQ, hch_c, hc1, hr10, hQA, hσA, hRmax, h_err, h_der, h_env⟩ :=
    hcc c ((le_max_left cc 1).trans hc)
  have hc0 : 0 < c := by linarith
  have hRmax_eff : lowerRmax ((1 / 10 : ℝ) * c ^ (-(1 / 12 : ℝ))) c = (1 / 25 : ℝ) * c ^ (1 / 2 : ℝ) := by
    unfold lowerRmax
    rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 12 : ℝ))) 2, ← Real.rpow_mul hc0.le]
    have hrp : c ^ (-(1 / 12 : ℝ) * 2) * c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc 4 * ((1 / 10 : ℝ) ^ 2 * c ^ (-(1 / 12 : ℝ) * 2)) * c ^ (2 / 3 : ℝ)
        = (4 * (1 / 10 : ℝ) ^ 2) * (c ^ (-(1 / 12 : ℝ) * 2) * c ^ (2 / 3 : ℝ)) := by ring
      _ = (1 / 25 : ℝ) * c ^ (1 / 2 : ℝ) := by rw [hrp]; ring
  have hRmax_le : lowerRmax ((1 / 10 : ℝ) * c ^ (-(1 / 12 : ℝ))) c ≤ lowerRmax c1 c :=
    hRmax_eff.symm ▸ hRmax
  obtain ⟨⟨ρ, hρR, hdiff_phi⟩, him_phi, hcl_phi, -, -⟩ := hch c hch_c
  set A : ℝ := c ^ (1 / 4 : ℝ)
  set r₀ : ℝ := A / 10
  set c1_eff : ℝ := (1 / 10 : ℝ) * c ^ (-(1 / 12 : ℝ))
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hc0 _
  have hA2 : A ^ 2 = c ^ (1 / 2 : ℝ) := by
    dsimp [A]; rw [← Real.rpow_natCast (c ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hc0.le]; norm_num
  have hA_ub : A ^ 2 ≤ Q.AC c ^ 2 := hA2.symm ▸ hQA
  have hr₀_eq : r₀ = c1_eff * c ^ (1 / 3 : ℝ) := by
    dsimp [r₀, c1_eff, A]
    have hrp : c ^ (-(1 / 12 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    linarith [show (1 / 10 : ℝ) * c ^ (-(1 / 12 : ℝ)) * c ^ (1 / 3 : ℝ) =
      (1 / 10 : ℝ) * (c ^ (-(1 / 12 : ℝ)) * c ^ (1 / 3 : ℝ)) by ring, hrp]
  have hC_env_le : 5 * c1_eff * Cφ ≤ Cφ := by
    have h1 : 5 * c1_eff = (1 / 2 : ℝ) * c ^ (-(1 / 12 : ℝ)) := by dsimp [c1_eff]; ring
    rw [h1]; nlinarith [h_env, hCφ]
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := by
    have h := Q.cardyNorm_pos hQ ((ofProblem_isWeaklyFeasible_iff prob).mpr hwf)
    rwa [ofProblem_src_eq, ofProblem_cardyNorm] at h
  have hΨ_cont : ContinuousOn (psiTilde prob c g) (closedBall (0 : ℂ) (Q.AC c ^ 2)) := by
    have han := Q.analytic hQ ((ofProblem_testClass_iff prob).mpr hwf.1)
    rw [ofProblem_src_eq, psiTildeSrc_ofProblem] at han
    exact han.continuousOn.mono (Q.closedBall_subset_psiDom hc0)
  have hG_an : AnalyticOnNhd ℂ (airyGReg (psiTilde prob c g) A) (closedBall (0 : ℂ) A) :=
    mesoscopic_GReg_analytic prob Q hQ hA_pos hA_ub hwf.1
  have hG_c : ContinuousOn (airyGReg (psiTilde prob c g) A) (closedBall (0 : ℂ) A) := hG_an.continuousOn
  have hG_hc : ContinuousOn (airyGReg (psiTilde prob c g) A) (closedHalfDisc A) :=
    hG_c.mono fun _ hw => mem_closedBall_zero_iff.mpr hw.1
  have hG_hd : DifferentiableOn ℂ (airyGReg (psiTilde prob c g) A) (openHalfDisc A) :=
    fun z hz => (hG_an z (mem_closedBall_zero_iff.mpr hz.1.le)).differentiableAt.differentiableWithinAt
  have hSig : hdArcMass A (airyGReg (psiTilde prob c g) A) ≤ (K_sig * A) / A := by
    rw [mul_div_cancel_right₀ _ hA_pos.ne']
    exact mesoscopic_arcMass_le prob Q hQ hA_pos hA_ub hσA hwf.1 hM_pos
  have hS2 : ∫ t in (-A)..A, t ^ 2 * ‖airyGReg (psiTilde prob c g) A (t : ℂ)‖ ≤ A * A :=
    mesoscopic_diam_moment_le prob Q hQ hA_pos hA_ub hwf
  exact mesoscopic_circle_core prob hc0 hCφ hA_pos hr10 rfl hr₀_eq hA2 hA_ub
    rfl rfl rfl rfl hK_id_pos hK_wt_pos hK_M_pos rfl hC_env_le h_err h_der
    ⟨ρ, lt_of_le_of_lt hRmax_le hρR, hdiff_phi⟩
    (fun x hx => him_phi x (hx.trans hRmax_le))
    (fun u hu => hcl_phi u (hu.trans hRmax_le))
    rfl rfl hΨ_cont hG_c hG_hc hG_hd hSig hS2

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.mesoscopic_good_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.mesoscopic_good_circle
