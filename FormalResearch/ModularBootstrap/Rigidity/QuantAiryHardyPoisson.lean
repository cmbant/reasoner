module

public import FormalResearch.ModularBootstrap.Blowup.NormLimitCore
public import FormalResearch.ModularBootstrap.FiveTerm.LowerGoodArea
public import FormalResearch.SignUncertainty.CtHalfDiscPoisson

/-!
# Finite-Disc Hardy Unfolding and Half-Disc Poisson Bound (`TE.0'`, local Hardy unfolding)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), eqs. `(74)`, `(84)`, at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `r_∞ = 0`) for
type-(II) transported densities (`Blowup.DensityHyp`).

Main declarations:
* `quantHardyOmega`, `quantHardyJ`: the unfolded upper-half-disc multiplier
  `Ω(z) = (1 - z²/A²)² z exp((4/3) i z³ + i (ς + A^{-1/2}) z)` and `J(z) = Ω(z) F(-z²)`.
* `quantHardyJ_norm_of_im_pos`: exact modulus identity `(teb:J-mod)` (eq. `(74)`) on `Im z > 0`.
* `quantHardyJ_diam_integral_le`: real-diameter `L¹` bound `∫_{-A}^A ‖J(t)‖ dt ≤ 1` from `hF.l1`.
* `quantHardyJ_poisson_le`: half-disc Poisson bound `(teb:J-poisson)` (eq. `(84)`) with explicit
  type-(II) semicircle remainder `12 π C₀ A⁻² Im z` on `‖z‖ ≤ A / 4`, `Im z > 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.CtHalfDiscPoisson
open FormalResearch.HalfDiscCauchy

/-- Unfolding weight `Ω(z) = (1 - z²/A²)² z exp((4/3) i z³ + i (ς + A^{-1/2}) z)`
(`teb:quant_c1_hb`). -/
noncomputable def quantHardyOmega (A ς : ℝ) (z : ℂ) : ℂ :=
  (1 - z ^ 2 / (A : ℂ) ^ 2) ^ 2 * z *
    Complex.exp ((4 / 3 : ℂ) * I * z ^ 3 + I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * z)

/-- Unfolded upper-half-disc function `J(z) = Ω(z) F(-z²)`
(`teb:quant_c1_hb`). -/
noncomputable def quantHardyJ (F : ℂ → ℂ) (A ς : ℝ) (z : ℂ) : ℂ :=
  quantHardyOmega A ς z * F (-(z ^ 2))

/-- Analyticity of `quantHardyOmega A ς` on `ℂ` for `A ≠ 0`. -/
lemma quantHardyOmega_analyticAt {A ς : ℝ} (hA : A ≠ 0) (z : ℂ) :
    AnalyticAt ℂ (quantHardyOmega A ς) z := by
  have hAc : (A : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 hA
  have hpre : AnalyticAt ℂ (fun w : ℂ => (1 - w ^ 2 / (A : ℂ) ^ 2) ^ 2 * w) z :=
    ((analyticAt_const.sub ((analyticAt_id.pow 2).div analyticAt_const hAc)).pow 2).mul
      analyticAt_id
  have hexp : AnalyticAt ℂ
      (fun w : ℂ => Complex.exp ((4 / 3 : ℂ) * I * w ^ 3 +
        I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * w)) z :=
    (((analyticAt_const.mul (analyticAt_id.pow 3)).add
      (analyticAt_const.mul analyticAt_id))).cexp
  exact hpre.mul hexp

/-- Analyticity of `quantHardyJ F A ς` on `closedBall 0 A` when `F` is analytic on
`closedBall 0 (A²)`. -/
lemma quantHardyJ_analyticOnNhd {F : ℂ → ℂ} {A : ℝ} (ς : ℝ) (hA0 : 0 < A)
    (hAn : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) (A ^ 2))) :
    AnalyticOnNhd ℂ (quantHardyJ F A ς) (closedBall (0 : ℂ) A) := by
  intro z hz
  have hneg_mem : -(z ^ 2) ∈ closedBall (0 : ℂ) (A ^ 2) := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) 2
  exact (quantHardyOmega_analyticAt hA0.ne' z).mul
    ((hAn _ hneg_mem).comp_of_eq ((analyticAt_id.pow 2).neg) rfl)

lemma quantHardy_norm_exp_polar {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ‖(r : ℂ) * Complex.exp (φ * I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma quantHardy_im_exp_polar (r φ : ℝ) :
    ((r : ℂ) * Complex.exp (φ * I)).im = r * Real.sin φ := by
  rw [Complex.exp_mul_I]; simp [Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma quantHardy_pDiam_nonneg_on_Icc {A t : ℝ} {z : ℂ} (hz : z ∈ openHalfDisc A)
    (ht : t ∈ Icc (-A) A) : 0 ≤ pDiam A z t := by
  unfold pDiam
  have hzA : Complex.normSq z ≤ A ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hz.1.le 2
  have htA : t ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
  have hz2 : 0 ≤ z.im := hz.2.le
  have hpi := Real.pi_pos
  exact div_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (by linarith only [hzA]) (by linarith only [htA])))
    (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-- **Modulus identity `(teb:J-mod)` on the open upper half-plane**
(`CFT/common/two_edge_bootstrap.tex`, eq. `(74)`): for `Im z > 0`,
`‖J(z)‖ = ‖1 - z²/A²‖² ‖z‖ (‖F(-z²)‖ / airyEnv(-z²)) exp(-(ς + A^{-1/2}) Im z)`. -/
theorem quantHardyJ_norm_of_im_pos (F : ℂ → ℂ) (A ς : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖quantHardyJ F A ς z‖ =
      ‖1 - z ^ 2 / (A : ℂ) ^ 2‖ ^ 2 * ‖z‖ * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2))) *
        Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * z.im)) := by
  have henv := (lowerGood_airyEnv_neg_sq_of_im_pos hz).2
  have henv_pos : 0 < airyEnv (-(z ^ 2)) := airyEnv_pos _
  have hexp_split : ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3 +
      I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * z)‖ =
      (airyEnv (-(z ^ 2)))⁻¹ * Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * z.im)) := by
    rw [Complex.exp_add, norm_mul, Complex.norm_exp (I * _ * z)]
    have h1 : ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖ = (airyEnv (-(z ^ 2)))⁻¹ := by
      rw [henv, inv_inv]
    have h2 : (I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * z).re =
        -((ς + A ^ (-(1 / 2 : ℝ))) * z.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [h1, h2]
  unfold quantHardyJ quantHardyOmega
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hexp_split]
  field_simp [henv_pos.ne']

/-- **Diameter `L¹` bound for `quantHardyJ`** (`teb:quant_c1_hb`): for any `DensityHyp C₀ (A²) ς η_tr F uT` (`0 < A`), `∫_{-A}^A ‖J(t)‖ dt ≤ 1`. -/
theorem quantHardyJ_diam_integral_le {C₀ A ς η_tr uT : ℝ} {F : ℂ → ℂ}
    (hA0 : 0 < A) (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT) :
    ∫ t in (-A)..A, ‖quantHardyJ F A ς (t : ℂ)‖ ≤ 1 := by
  have hanJ := quantHardyJ_analyticOnNhd ς hA0 hF.analytic
  have hcontJ : ContinuousOn (fun t : ℝ => ‖quantHardyJ F A ς (t : ℂ)‖) (Icc (-A) A) :=
    (hanJ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ht).norm
  have hpt : ∀ t ∈ Icc (-A) A,
      ‖quantHardyJ F A ς (t : ℂ)‖ ≤ |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ := by
    intro t ht
    have ht_abs : |t| ≤ A := abs_le.mpr ht
    have hpre : ‖(1 - (t : ℂ) ^ 2 / (A : ℂ) ^ 2) ^ 2‖ ≤ 1 := by
      have h1 : (1 - (t : ℂ) ^ 2 / (A : ℂ) ^ 2) = (((1 - t ^ 2 / A ^ 2 : ℝ) : ℂ)) := by
        push_cast; ring
      rw [h1, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have ht2 : 0 ≤ t ^ 2 / A ^ 2 := by positivity
      have ht2_le : t ^ 2 / A ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hA0 2), ← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
      have habs : |1 - t ^ 2 / A ^ 2| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [ht2_le], by linarith only [ht2]⟩
      exact pow_le_one₀ (abs_nonneg _) habs
    have hexp : ‖Complex.exp ((4 / 3 : ℂ) * I * (t : ℂ) ^ 3 +
        I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((4 / 3 : ℂ) * I * (t : ℂ) ^ 3 +
          I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]
      rw [hre, Real.exp_zero]
    unfold quantHardyJ quantHardyOmega
    rw [norm_mul, norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hneg_eq : -((t : ℂ) ^ 2) = ((-(t ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hneg_eq]
    calc ‖(1 - (t : ℂ) ^ 2 / (A : ℂ) ^ 2) ^ 2‖ * |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖
        ≤ 1 * |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpre (abs_nonneg t))
            (norm_nonneg _)
      _ = |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ := by ring
  have hcont_rhs : ContinuousOn (fun t : ℝ => |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖) (Icc (-A) A) := by
    refine continuous_abs.continuousOn.mul ?_
    refine hF.norm_cont.comp (by fun_prop) fun t ht => ?_
    have ht2 : t ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
    exact ⟨by linarith only [ht2], by linarith only [sq_nonneg t, sq_nonneg A]⟩
  have hmono : ∫ t in (-A)..A, ‖quantHardyJ F A ς (t : ℂ)‖ ≤
      ∫ t in (-A)..A, |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ :=
    intervalIntegral.integral_mono_on (by linarith only [hA0] : -A ≤ A)
      (hcontJ.intervalIntegrable_of_Icc (by linarith only [hA0]))
      (hcont_rhs.intervalIntegrable_of_Icc (by linarith only [hA0])) hpt
  have h_half : ∫ t in (0 : ℝ)..A, t * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ =
      (1 / 2 : ℝ) * ∫ u in (-(A ^ 2))..0, ‖F (u : ℂ)‖ := by
    have hderiv : ∀ t ∈ Set.uIcc 0 A, HasDerivAt (fun s : ℝ => -(s ^ 2)) (-2 * t) t :=
      fun t _ => ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring)
    have hcont_u : ContinuousOn (fun u : ℝ => ‖F (u : ℂ)‖)
        ((fun s : ℝ => -(s ^ 2)) '' Set.uIcc 0 A) := by
      refine hF.norm_cont.mono ?_
      rintro u ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le hA0.le] at ht
      have ht2 : t ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      exact ⟨by linarith only [ht2], by linarith only [sq_nonneg A, sq_nonneg t]⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv
      ((continuous_const.mul continuous_id).continuousOn) hcont_u
    simp only [Function.comp_def, neg_zero, zero_pow two_ne_zero] at hcomp
    have hcomp' : ∫ t in (0 : ℝ)..A, ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ * (-2 * t) =
        -(∫ u in (-(A ^ 2))..0, ‖F (u : ℂ)‖) := by
      rw [hcomp, intervalIntegral.integral_symm (-(A ^ 2)) 0]
    have h_eq : (fun t : ℝ => t * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖) =
        fun t => -(1 / 2 : ℝ) * (‖F ((-(t ^ 2) : ℝ) : ℂ)‖ * (-2 * t)) := by
      ext t; ring
    rw [h_eq, intervalIntegral.integral_const_mul, hcomp']
    ring
  have h_even : ∫ t in (-A)..0, |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ =
      ∫ t in (0 : ℝ)..A, t * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun t : ℝ => |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖) (a := 0) (b := A)
    simp only [neg_zero, abs_neg, neg_sq] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hA0.le] at ht
    rw [abs_of_nonneg ht.1]
  have h_pos : ∫ t in (0 : ℝ)..A, |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ =
      ∫ t in (0 : ℝ)..A, t * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hA0.le] at ht
    rw [abs_of_nonneg ht.1]
  have hsplit : (∫ t in (-A)..0, |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖) +
        (∫ t in (0 : ℝ)..A, |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖) =
      ∫ t in (-A)..A, |t| * ‖F ((-(t ^ 2) : ℝ) : ℂ)‖ :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_rhs.mono (Icc_subset_Icc le_rfl hA0.le)).intervalIntegrable_of_Icc (by linarith only [hA0]))
      ((hcont_rhs.mono (Icc_subset_Icc (by linarith only [hA0]) le_rfl)).intervalIntegrable_of_Icc hA0.le)
  have h_sub_l1 : ∫ u in (-(A ^ 2))..0, ‖F (u : ℂ)‖ ≤ 1 := by
    refine le_trans ?_ hF.l1
    exact intervalIntegral.integral_mono_interval le_rfl (by nlinarith only [hA0])
      (sq_nonneg A) (Eventually.of_forall fun _ => norm_nonneg _)
      (hF.norm_cont.intervalIntegrable_of_Icc (by nlinarith only [hA0]))
  linarith only [hmono, hsplit, h_even, h_pos, h_half, h_sub_l1]

lemma quantHardyJ_diam_lintegral_le {C₀ A ς η_tr uT : ℝ} {F : ℂ → ℂ}
    (hA0 : 0 < A) (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT) :
    ∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖quantHardyJ F A ς (t : ℂ)‖ ≤ 1 := by
  have hanJ := quantHardyJ_analyticOnNhd ς hA0 hF.analytic
  have hcontJ : ContinuousOn (fun t : ℝ => ‖quantHardyJ F A ς (t : ℂ)‖) (Icc (-A) A) :=
    (hanJ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ht).norm
  have hint : IntegrableOn (fun t : ℝ => ‖quantHardyJ F A ς (t : ℂ)‖) (Ioo (-A) A) :=
    hcontJ.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => norm_nonneg _),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith only [hA0])]
  simpa using ENNReal.ofReal_le_ofReal (quantHardyJ_diam_integral_le hA0 hF)

/-- **Half-disc Poisson bound `(teb:J-poisson)` for `quantHardyJ`**
(`teb:quant_c1_hb`, eq. `(84)`): for any
`DensityHyp C₀ (A²) ς η_tr F uT` (`0 < C₀`, `0 < A`, `0 ≤ ς`) and `z ∈ openHalfDisc A` with
`‖z‖ ≤ A / 4`, `‖J(z)‖ ≤ ∫_{-A}^A pDiam A z t ‖J(t)‖ dt + 12 π C₀ A⁻² Im z`. -/
theorem quantHardyJ_poisson_le {C₀ A ς η_tr uT : ℝ} {F : ℂ → ℂ}
    (hC0 : 0 < C₀) (hA0 : 0 < A) (_hς0 : 0 ≤ ς)
    (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT)
    {z : ℂ} (hz : z ∈ openHalfDisc A) (hz4 : ‖z‖ ≤ A / 4) :
    ‖quantHardyJ F A ς z‖ ≤
      (∫ t in (-A)..A, pDiam A z t * ‖quantHardyJ F A ς (t : ℂ)‖) +
        12 * π * C₀ * A ^ (-2 : ℝ) * z.im := by
  set J : ℂ → ℂ := quantHardyJ F A ς
  have hanJ := quantHardyJ_analyticOnNhd ς hA0 hF.analytic
  have hcont : ContinuousOn J (closedHalfDisc A) :=
    hanJ.continuousOn.mono fun _ hw => mem_closedBall_zero_iff.mpr hw.1
  have hdiff : DifferentiableOn ℂ J (openHalfDisc A) :=
    hanJ.differentiableOn.mono fun _ hw => mem_closedBall_zero_iff.mpr hw.1.le
  have hpois := ct_halfDisc_poisson hA0 hz hcont hdiff
  have harc_cont : ContinuousOn
      (fun θ : ℝ => pArc A z θ * ‖J ((A : ℂ) * Complex.exp (θ * I))‖) (Icc 0 π) := by
    have hp_cont : ContinuousOn (fun θ : ℝ => pArc A z θ) (Icc 0 π) := by
      unfold pArc
      refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul (by fun_prop) (by fun_prop))
        fun θ _ => ?_
      have hw1 : ‖(A : ℂ) * Complex.exp (θ * I)‖ = A := quantHardy_norm_exp_polar hA0 θ
      have hw2 : ‖(A : ℂ) * Complex.exp (-(θ : ℂ) * I)‖ = A := by
        rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring]
        exact quantHardy_norm_exp_polar hA0 (-θ)
      have hD1 := normSq_sub_arc_ge hA0 hz4 _ hw1
      have hD2 := normSq_sub_arc_ge hA0 hz4 _ hw2
      have hpos : 0 < (3 * A / 4) ^ 2 := by positivity
      exact (mul_pos (lt_of_lt_of_le hpos hD1) (lt_of_lt_of_le hpos hD2)).ne'
    have hJ_arc : ContinuousOn (fun θ : ℝ => ‖J ((A : ℂ) * Complex.exp (θ * I))‖) (Icc 0 π) :=
      (hanJ.continuousOn.comp (by fun_prop) fun θ _ => by
        rw [mem_closedBall_zero_iff, quantHardy_norm_exp_polar hA0 θ]).norm
    exact hp_cont.mul hJ_arc
  rw [hpois]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ => (pDiam A z t : ℂ) * J (t : ℂ)) (by linarith only [hA0])).trans_eq
      (intervalIntegral.integral_congr fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith only [hA0])] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (quantHardy_pDiam_nonneg_on_Icc hz ht)]
  · have hi := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun θ : ℝ => (pArc A z θ : ℂ) * J ((A : ℂ) * Complex.exp (θ * I))) Real.pi_pos.le
    have hi_eq : ∫ θ in (0 : ℝ)..π, ‖(pArc A z θ : ℂ) * J ((A : ℂ) * Complex.exp (θ * I))‖ =
        ∫ θ in (0 : ℝ)..π, pArc A z θ * ‖J ((A : ℂ) * Complex.exp (θ * I))‖ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hp0 := (pArc_le hA0 hz.2 hz4 hθ.1 hθ.2).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    rw [hi_eq] at hi
    refine hi.trans ?_
    have hmono : ∫ θ in (0 : ℝ)..π, pArc A z θ * ‖J ((A : ℂ) * Complex.exp (θ * I))‖ ≤
        ∫ _ in (0 : ℝ)..π, (12 * C₀ * A ^ (-2 : ℝ) * z.im) :=
      intervalIntegral.integral_mono_on Real.pi_pos.le
        (harc_cont.intervalIntegrable_of_Icc Real.pi_pos.le) intervalIntegrable_const fun θ hθ => by
        have hp_le := (pArc_le hA0 hz.2 hz4 hθ.1 hθ.2).2
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
        by_cases hsin0 : Real.sin θ = 0
        · have hp0 : pArc A z θ = 0 := by
            have hp_nn := (pArc_le hA0 hz.2 hz4 hθ.1 hθ.2).1
            rw [hsin0, mul_zero] at hp_le
            linarith only [hp_nn, hp_le]
          rw [hp0, zero_mul]
          have hz_im := hz.2.le
          positivity
        · have hsin_pos : 0 < Real.sin θ := lt_of_le_of_ne hsin_nn (Ne.symm hsin0)
          set w : ℂ := (A : ℂ) * Complex.exp (θ * I)
          set u : ℂ := -(w ^ 2)
          have hw_im : w.im = A * Real.sin θ := quantHardy_im_exp_polar A θ
          have hw_im_pos : 0 < w.im := by rw [hw_im]; positivity
          have hw_norm : ‖w‖ = A := quantHardy_norm_exp_polar hA0 θ
          have hu_norm : ‖u‖ = A ^ 2 := by dsimp [u]; rw [norm_neg, norm_pow, hw_norm]
          have hu_re_sqrt : (u ^ (1 / 2 : ℂ)).re = A * Real.sin θ := by
            dsimp [u]; rw [(lowerGood_airyEnv_neg_sq_of_im_pos hw_im_pos).1, hw_im]
          have h_pre_norm : ‖1 - w ^ 2 / (A : ℂ) ^ 2‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
            have hw2 : w ^ 2 / (A : ℂ) ^ 2 = Complex.exp (2 * θ * I) := by
              dsimp [w]
              rw [mul_pow, mul_div_cancel_left₀ _ (by exact_mod_cast (pow_pos hA0 2).ne'),
                ← Complex.exp_nat_mul]
              congr 1; push_cast; ring
            rw [hw2]
            have h1 : ‖1 - Complex.exp (2 * θ * I)‖ = 2 * Real.sin θ := by
              have e : 1 - Complex.exp (2 * θ * I) =
                  Complex.exp (θ * I) * (Complex.exp (-(θ : ℂ) * I) - Complex.exp (θ * I)) := by
                rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
                simp [show (θ : ℂ) * I + (θ : ℂ) * I = 2 * θ * I by ring]
              rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
              have e2 : Complex.exp (-(θ : ℂ) * I) - Complex.exp (θ * I) =
                  ((-2 * Real.sin θ : ℝ) : ℂ) * I := by
                rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
                  Complex.exp_mul_I, Complex.exp_mul_I]
                simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
                push_cast; ring
              rw [e2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_mul, abs_neg, abs_two, abs_of_nonneg hsin_nn]
            rw [h1]; ring
          have hu_not_cut : ¬ (u.im = 0 ∧ u.re ≤ 0) := by
            intro ⟨him, hre⟩
            have hu_ne : u ≠ 0 := by
              intro h0; rw [h0, norm_zero] at hu_norm; nlinarith only [hu_norm, hA0]
            have hre0 : (u ^ (1 / 2 : ℂ)).re = 0 := by
              have harg := Complex.arg_eq_pi_iff.mpr
                ⟨lt_of_le_of_ne hre (fun h => hu_ne (Complex.ext h him)), him⟩
              rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.exp_re]
              have : (Complex.log u * (1 / 2 : ℂ)).im = π / 2 := by
                simp [Complex.log_im, harg]; ring
              rw [this, Real.cos_pi_div_two, mul_zero]
            rw [hu_re_sqrt] at hre0
            nlinarith only [hre0, mul_pos hA0 hsin_pos]
          have hu_mem : u ∈ closedBall (0 : ℂ) (A ^ 2) := by
            rw [mem_closedBall_zero_iff, hu_norm]
          have henv_u := hF.env u hu_mem hu_not_cut
          have henv_pos := airyEnv_pos u
          have hF_ratio : ‖F u‖ / airyEnv u ≤
              C₀ * Real.exp (ς * w.im) * A ^ (-2 : ℝ) * (Real.sin θ)⁻¹ := by
            rw [div_le_iff₀ henv_pos]
            have hu_pow : ‖u‖ ^ (-(1 / 2 : ℝ)) = A ^ (-1 : ℝ) := by
              rw [hu_norm, ← Real.rpow_natCast A 2, ← Real.rpow_mul hA0.le]; norm_num
            have hre_inv : ((u ^ (1 / 2 : ℂ)).re)⁻¹ = A ^ (-1 : ℝ) * (Real.sin θ)⁻¹ := by
              rw [hu_re_sqrt, mul_inv, Real.rpow_neg_one]
            have hA2 : A ^ (-1 : ℝ) * A ^ (-1 : ℝ) = A ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hA0]; norm_num
            calc ‖F u‖
                ≤ C₀ * airyEnv u * Real.exp (ς * (u ^ (1 / 2 : ℂ)).re) *
                    ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹ := henv_u
              _ = C₀ * Real.exp (ς * w.im) * (A ^ (-1 : ℝ) * A ^ (-1 : ℝ)) *
                    (Real.sin θ)⁻¹ * airyEnv u := by
                  rw [hu_pow, hre_inv, hu_re_sqrt, ← hw_im]; ring
              _ = C₀ * Real.exp (ς * w.im) * A ^ (-2 : ℝ) * (Real.sin θ)⁻¹ * airyEnv u := by
                  rw [hA2]
          have hJ_w : ‖J w‖ ≤ 4 * C₀ * A ^ (-1 : ℝ) * Real.sin θ := by
            dsimp [J]
            rw [quantHardyJ_norm_of_im_pos F A ς hw_im_pos, h_pre_norm, hw_norm]
            change 4 * Real.sin θ ^ 2 * A * (‖F u‖ / airyEnv u) *
                Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * w.im)) ≤ _
            have hexp_prod : Real.exp (ς * w.im) *
                Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * w.im)) ≤ 1 := by
              rw [← Real.exp_add, Real.exp_le_one_iff]
              have h1 : 0 ≤ A ^ (-(1 / 2 : ℝ)) * w.im := by positivity
              linarith only [h1]
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hF_ratio (show 0 ≤ 4 * Real.sin θ ^ 2 * A by positivity))
              (Real.exp_pos (-((ς + A ^ (-(1 / 2 : ℝ))) * w.im))).le
            have hA_mul : A * A ^ (-2 : ℝ) = A ^ (-1 : ℝ) := by
              nth_rewrite 1 [← Real.rpow_one A]
              rw [← Real.rpow_add hA0]; norm_num
            calc 4 * Real.sin θ ^ 2 * A * (‖F u‖ / airyEnv u) *
                  Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * w.im))
                ≤ 4 * Real.sin θ ^ 2 * A *
                    (C₀ * Real.exp (ς * w.im) * A ^ (-2 : ℝ) * (Real.sin θ)⁻¹) *
                    Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * w.im)) := h1
              _ = (4 * C₀ * (A * A ^ (-2 : ℝ)) * Real.sin θ) *
                    (Real.exp (ς * w.im) * Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * w.im))) := by
                  field_simp [hsin_pos.ne']
              _ ≤ (4 * C₀ * A ^ (-1 : ℝ) * Real.sin θ) * 1 := by
                  rw [hA_mul]
                  exact mul_le_mul_of_nonneg_left hexp_prod (by positivity)
              _ = 4 * C₀ * A ^ (-1 : ℝ) * Real.sin θ := mul_one _
          have hz_im := hz.2.le
          have hsin_sq : Real.sin θ ^ 2 ≤ 1 := pow_le_one₀ hsin_nn (Real.sin_le_one θ)
          have hA_div : (z.im / A) * A ^ (-1 : ℝ) = A ^ (-2 : ℝ) * z.im := by
            rw [Real.rpow_neg_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hA0.le, Real.rpow_natCast]
            field_simp [hA0.ne']
          calc pArc A z θ * ‖J w‖
              ≤ (3 * (z.im / A) * Real.sin θ) * (4 * C₀ * A ^ (-1 : ℝ) * Real.sin θ) :=
                mul_le_mul hp_le hJ_w (norm_nonneg _) (by positivity)
            _ = 12 * C₀ * ((z.im / A) * A ^ (-1 : ℝ)) * Real.sin θ ^ 2 := by ring
            _ = 12 * C₀ * A ^ (-2 : ℝ) * z.im * Real.sin θ ^ 2 := by rw [hA_div]; ring
            _ ≤ 12 * C₀ * A ^ (-2 : ℝ) * z.im * 1 :=
                mul_le_mul_of_nonneg_left hsin_sq (by positivity)
            _ = 12 * C₀ * A ^ (-2 : ℝ) * z.im := mul_one _
    refine hmono.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring

/-! ### Guards -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.quantHardyJ_norm_of_im_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantHardyJ_norm_of_im_pos

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.quantHardyJ_diam_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantHardyJ_diam_integral_le

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.quantHardyJ_poisson_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantHardyJ_poisson_le

end FormalResearch.ModularBootstrap.Rigidity
