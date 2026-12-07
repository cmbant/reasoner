module

public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedSource
public import FormalResearch.ModularBootstrap.Crossing.MehlerOddMoment

/-!
# One-sided crossing sum rule and weak duality for general `(H_{w, λ})`

Proves Lemma FW-X (part 1, one-sided crossing inequality) and weak duality
(`le_constrainedThreshold_of_crossingMeasure_dom`) for any general dominated source
`D : DominatedSource` (arbitrary finite signed Borel measure `λ` on `[0, S_λ]`), by applying
`lemma_fwA_part2_unconditional` (`Crossing/MehlerOddMoment.lean`) to the radial lifts
`nuLiftD D meas` and `rhoLiftD D`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform RealInnerProductSpace ENNReal

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight

namespace DominatedSource

variable (D : DominatedSource)

lemma restrict_Ici_eq_self (meas : D.CrossingMeasure) :
    meas.ν.restrict (Ici 0) = meas.ν := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have : ∀ᵐ t ∂meas.ν, t ∉ Iio 0 := measure_eq_zero_iff_ae_notMem.1 meas.supp_nonneg
  filter_upwards [this] with t ht using not_lt.1 ht

private lemma rpow_sq_mul_exp_le_exp_dom (b d u : ℝ) (hu : 0 ≤ u) :
    (1 + u ^ 2) ^ |b| * Real.exp (|d| * u) ≤
      Real.exp ((2 * (Nat.ceil |b| : ℝ) + |d|) * u) := by
  let k : ℕ := Nat.ceil |b|
  have hk : |b| ≤ (k : ℝ) := Nat.le_ceil |b|
  have h1 : (1 + u ^ 2) ^ |b| ≤ (1 + u ^ 2) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [sq_nonneg u]) hk
  have h2 : (1 + u ^ 2) ^ (k : ℝ) = (1 + u ^ 2) ^ k := Real.rpow_natCast _ k
  have h3 : (1 + u ^ 2) ^ k ≤ (Real.exp u) ^ (2 * k) := by
    have h1u : 1 + u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith only [hu]
    have hexp : 1 + u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    calc (1 + u ^ 2) ^ k ≤ ((1 + u) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h1u k
      _ = (1 + u) ^ (2 * k) := by rw [← pow_mul]
      _ ≤ (Real.exp u) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hexp (2 * k)
  have h4 : (Real.exp u) ^ (2 * k) = Real.exp (2 * (k : ℝ) * u) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (1 + u ^ 2) ^ |b| * Real.exp (|d| * u)
      ≤ Real.exp (2 * (k : ℝ) * u) * Real.exp (|d| * u) :=
        mul_le_mul_of_nonneg_right (h1.trans (h2 ▸ h3.trans h4.le)) (Real.exp_pos _).le
    _ = Real.exp ((2 * (k : ℝ) + |d|) * u) := by rw [← Real.exp_add]; congr 1; ring

private lemma integrable_exp_linear_sub_gaussian_dom (w : ℕ) (D₁ : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : RadialSpace w => Real.exp (D₁ * ‖u‖ - π * c * ‖u‖ ^ 2)) := by
  have hcomp : ∀ u : RadialSpace w,
      Real.exp (D₁ * ‖u‖ - π * c * ‖u‖ ^ 2) ≤
        Real.exp (D₁ ^ 2 / (2 * π * c)) * Real.exp (-π * (c / 2) * ‖u‖ ^ 2) := fun u => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (π * c / 2) * (‖u‖ - D₁ / (π * c)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hid : D₁ * ‖u‖ - π * c * ‖u‖ ^ 2 + (π * c / 2) * (‖u‖ - D₁ / (π * c)) ^ 2 =
        D₁ ^ 2 / (2 * π * c) + -π * (c / 2) * ‖u‖ ^ 2 := by
      have hpc : π * c ≠ 0 := (mul_pos Real.pi_pos hc).ne'
      field_simp; ring
    linarith only [hsq, hid]
  have hg := (integral_exp_neg_pi_mul_norm_sq w (half_pos hc)).1.const_mul
    (Real.exp (D₁ ^ 2 / (2 * π * c)))
  refine hg.mono' (by fun_prop : Continuous fun u : RadialSpace w =>
      Real.exp (D₁ * ‖u‖ - π * c * ‖u‖ ^ 2)).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hcomp u

private lemma exp_linear_sub_gaussian_bound_dom (D₁ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → Real.exp (D₁ * u - π * c * u ^ 2) ≤ K := by
  refine ⟨Real.exp (D₁ ^ 2 / (4 * π * c)), Real.exp_pos _, fun u _ => Real.exp_le_exp.mpr ?_⟩
  have hsq : 0 ≤ (2 * π * c * u - D₁) ^ 2 := sq_nonneg _
  have hpc : 0 < 4 * π * c := by positivity
  rw [le_div_iff₀ hpc]
  nlinarith only [hsq]

private lemma mehlerKernel_mul_euclideanWeight_integrable_dom {w : ℕ} (b d : ℝ)
    {r : ℝ} (hr12 : 1 / 2 ≤ r) (hr1 : r < 1) (x : RadialSpace w) :
    Integrable (fun y : RadialSpace w => mehlerKernel w r x y * euclideanWeight b d y) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2_nn : 0 ≤ (1 - r) / 2 := by linarith only [h1r_pos]
  have hrp_nn : 0 ≤ ((1 - r) / 2) ^ (-(w : ℝ)) := Real.rpow_nonneg h1r2_nn _
  have h2b_nn : 0 ≤ (2 : ℝ) ^ |b| := (Real.rpow_pos_of_pos (by norm_num) _).le
  let D₁ : ℝ := 2 * (Nat.ceil |b| : ℝ) + |d|
  let g_dom : RadialSpace w → ℝ := fun y =>
    (2 : ℝ) ^ |b| * euclideanWeight b d x * ((1 - r) / 2) ^ (-(w : ℝ)) *
      Real.exp (D₁ * ‖y - x‖ - π / (1 - r) * ‖y - x‖ ^ 2)
  have hg_dom_int : Integrable g_dom := by
    have h1 := (integrable_exp_linear_sub_gaussian_dom w D₁ (one_div_pos.mpr h1r_pos)).comp_sub_right x
    have heq : g_dom = fun y => ((2 : ℝ) ^ |b| * euclideanWeight b d x * ((1 - r) / 2) ^ (-(w : ℝ))) *
        Real.exp (D₁ * ‖y - x‖ - π * (1 / (1 - r)) * ‖y - x‖ ^ 2) := by
      ext y; dsimp [g_dom]; congr 2; ring
    rw [heq]; exact h1.const_mul _
  have hW_cont : Continuous (euclideanWeight b d : RadialSpace w → ℝ) := by
    unfold euclideanWeight
    refine Continuous.mul (continuous_iff_continuousAt.mpr fun y =>
      ContinuousAt.rpow (continuousAt_const.add ((continuous_norm.pow 2).continuousAt))
        continuousAt_const (Or.inl (by positivity))) (by fun_prop)
  refine hg_dom_int.mono'
    ((continuous_mehlerKernel w r).comp (Continuous.prodMk continuous_const continuous_id)
      |>.mul hW_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mehlerKernel_nonneg w hr1 x y)
    (euclideanWeight_pos b d y).le)]
  have hk := mehlerKernel_le_half_gaussian w hr12 hr1 x y
  rw [norm_sub_rev x y] at hk
  have hw := euclideanWeight_ratio_le b d x y
  have hexp := rpow_sq_mul_exp_le_exp_dom b d ‖y - x‖ (norm_nonneg _)
  have hw' : euclideanWeight b d y ≤ (2 : ℝ) ^ |b| * euclideanWeight b d x * Real.exp (D₁ * ‖y - x‖) :=
    hw.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg h2b_nn (euclideanWeight_pos b d x).le))
  calc mehlerKernel w r x y * euclideanWeight b d y
      ≤ (((1 - r) / 2) ^ (-(w : ℝ)) * Real.exp (-π / (1 - r) * ‖y - x‖ ^ 2)) *
          ((2 : ℝ) ^ |b| * euclideanWeight b d x * Real.exp (D₁ * ‖y - x‖)) :=
        mul_le_mul hk hw' (euclideanWeight_pos b d y).le (mul_nonneg hrp_nn (Real.exp_pos _).le)
    _ = g_dom y := by
        dsimp [g_dom]
        rw [show (((1 - r) / 2) ^ (-(w : ℝ)) * Real.exp (-π / (1 - r) * ‖y - x‖ ^ 2)) *
            ((2 : ℝ) ^ |b| * euclideanWeight b d x * Real.exp (D₁ * ‖y - x‖)) =
            (2 : ℝ) ^ |b| * euclideanWeight b d x * ((1 - r) / 2) ^ (-(w : ℝ)) *
              (Real.exp (D₁ * ‖y - x‖) * Real.exp (-π / (1 - r) * ‖y - x‖ ^ 2)) by ring]
        rw [← Real.exp_add]; congr 2; ring

/-- Finiteness of a crossing measure on bounded subsets of `[0, ∞)`. -/
lemma crossingMeasure_Ici_sub_lt_top (meas : D.CrossingMeasure) {S : Set ℝ} {R : ℝ}
    (hS : S ⊆ Icc 0 R) : meas.ν S < ⊤ := by
  let B : ℝ := Real.exp (-2 * π * 1 * R)
  have hB_pos : 0 < B := Real.exp_pos _
  have hfin := meas.finite_laplace one_pos
  have hlin_lt : (∫⁻ t in Ici 0, ENNReal.ofReal (Real.exp (-2 * π * 1 * t)) ∂meas.ν) < ⊤ := by
    have h1 : (∫⁻ t in Ici 0, ‖Real.exp (-2 * π * 1 * t)‖ₑ ∂meas.ν) < ⊤ := hfin.2
    have hcongr : (∫⁻ t in Ici 0, ‖Real.exp (-2 * π * 1 * t)‖ₑ ∂meas.ν) =
        ∫⁻ t in Ici 0, ENNReal.ofReal (Real.exp (-2 * π * 1 * t)) ∂meas.ν :=
      lintegral_congr_ae (ae_of_all _ fun t => Real.eNorm_of_nonneg (Real.exp_pos _).le)
    rwa [hcongr] at h1
  have hsub_ge : S ⊆ {t ∈ Ici 0 | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))} := by
    intro t ht
    have ht_icc := hS ht
    refine ⟨ht_icc.1, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
    nlinarith only [Real.pi_pos, ht_icc.2]
  have hae : AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-2 * π * 1 * t)))
      (meas.ν.restrict (Ici 0)) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-2 * π * 1 * t))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hae (ENNReal.ofReal B)
  have hmeas_ge : meas.ν S ≤ (meas.ν.restrict (Ici 0))
      {t : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))} := by
    have h1 := measure_mono (μ := meas.ν) hsub_ge
    have hmeas_set : MeasurableSet {t : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))} :=
      measurableSet_le measurable_const (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
    rwa [Measure.restrict_apply hmeas_set, Set.inter_comm]
  have hmul_lt : ENNReal.ofReal B * meas.ν S < ⊤ :=
    (by gcongr : ENNReal.ofReal B * meas.ν S ≤ ENNReal.ofReal B * (meas.ν.restrict (Ici 0))
      {t : ℝ | ENNReal.ofReal B ≤ ENNReal.ofReal (Real.exp (-2 * π * 1 * t))}).trans_lt
      (hmarkov.trans_lt hlin_lt)
  rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
  · exact hlt
  · exfalso; have hle0 : B ≤ 0 := ENNReal.ofReal_eq_zero.mp h0; linarith only [hB_pos, hle0]
  · simp [h0]

/-- Pushforward of `meas.ν.restrict (Ici 0)` onto `ℝ^{2w}` along `embedRadial`. -/
noncomputable def nuLiftD (meas : D.CrossingMeasure) : Measure (RadialSpace D.w) :=
  Measure.map (embedRadial D.w D.hw) (meas.ν.restrict (Ici 0))

lemma nuLiftD_sigmaFinite (meas : D.CrossingMeasure) : SigmaFinite (D.nuLiftD meas) := by
  refine ⟨⟨{
    set := fun n => Metric.ball (0 : RadialSpace D.w) (n : ℝ)
    set_mem := fun _ => Set.mem_univ _
    finite := fun n => by
      unfold nuLiftD
      rw [Measure.map_apply (measurable_embedRadial D.w D.hw) measurableSet_ball,
        Measure.restrict_apply (measurableSet_ball.preimage (measurable_embedRadial D.w D.hw))]
      refine D.crossingMeasure_Ici_sub_lt_top meas (R := (n : ℝ) ^ 2 / 2) ?_
      intro t ⟨ht_ball, ht_nn⟩
      refine ⟨ht_nn, ?_⟩
      have hlt : ‖embedRadial D.w D.hw t‖ < (n : ℝ) := by
        simpa [Metric.mem_ball, dist_zero_right] using ht_ball
      have hsq : 2 * t ≤ (n : ℝ) ^ 2 := by
        rw [← norm_embedRadial_sq D.hw ht_nn]
        exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      linarith only [hsq]
    spanning := Metric.iUnion_ball_nat 0
  }⟩⟩

lemma nuLiftD_gauss (meas : D.CrossingMeasure) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : RadialSpace D.w => Real.exp (-ε * ‖x‖ ^ 2)) (D.nuLiftD meas) := by
  unfold nuLiftD
  rw [integrable_map_measure (by fun_prop : Continuous fun x : RadialSpace D.w =>
      Real.exp (-ε * ‖x‖ ^ 2)).aestronglyMeasurable
    (measurable_embedRadial D.w D.hw).aemeasurable]
  have hlap := meas.finite_laplace (div_pos hε Real.pi_pos)
  refine hlap.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  dsimp only [Function.comp_def]
  rw [norm_embedRadial_sq D.hw (Set.mem_Ici.mp ht)]
  congr 1; field_simp

lemma integrable_nuLiftD_iff (meas : D.CrossingMeasure) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) :
    Integrable (radialLiftReal D.w h) (D.nuLiftD meas) ↔ IntegrableOn h (Ici 0) meas.ν := by
  unfold nuLiftD IntegrableOn
  rw [integrable_map_measure (continuous_radialLiftReal_of_continuousOn hh).aestronglyMeasurable
    (measurable_embedRadial D.w D.hw).aemeasurable]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact radialLiftReal_embedRadial D.hw h (Set.mem_Ici.mp ht)

lemma integral_nuLiftD (meas : D.CrossingMeasure) {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    ∫ x : RadialSpace D.w, radialLiftReal D.w h x ∂(D.nuLiftD meas) =
      ∫ t in Ici (0 : ℝ), h t ∂meas.ν := by
  unfold nuLiftD
  rw [integral_map (measurable_embedRadial D.w D.hw).aemeasurable
    (continuous_radialLiftReal_of_continuousOn hh).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact radialLiftReal_embedRadial D.hw h (Set.mem_Ici.mp ht)

/-- Reference Cardy measure `ϱ(‖x‖²/2) dx` on `ℝ^{2w}`. -/
noncomputable def rhoLiftD : Measure (RadialSpace D.w) :=
  volume.withDensity (fun x : RadialSpace D.w => ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2)))

lemma integral_rhoDensity_dom (h : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin (2 * D.w)), h (‖x‖ ^ 2 / 2) * D.rhoDensity (‖x‖ ^ 2 / 2) =
      ∫ t in Ioi (0 : ℝ), h t * D.cardyDensity t := by
  have h1 := integral_radialLiftReal D.hw (fun t => h t * D.rhoDensity t)
  rw [h1]
  have hfac_ne : ((D.w - 1).factorial : ℝ) ≠ 0 := by positivity
  have hpi_ne : (2 * π) ^ D.w ≠ 0 := by positivity
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  unfold rhoDensity cardyDensity
  rw [D.cardyV_eq_pow_mul_reduced]
  field_simp

lemma rhoLiftD_gauss {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : RadialSpace D.w => Real.exp (-ε * ‖x‖ ^ 2)) D.rhoLiftD := by
  unfold rhoLiftD
  have hmeas : Measurable (fun x : RadialSpace D.w => ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))) :=
    (ENNReal.continuous_ofReal.comp (D.continuous_rhoDensity.comp
      ((continuous_norm.pow 2).div_const 2))).measurable
  rw [integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨C, hC_pos, hrho_le⟩ := D.rhoDensity_le_cardyWeight
  let b : ℝ := -((D.w - 1 : ℝ) / 2 + 1 / 4)
  let d : ℝ := 2 * Real.sqrt 2 * π * Real.sqrt D.a
  let C₁ : ℝ := 2 * (Nat.ceil |b| : ℝ) + |d|
  obtain ⟨K₁, _, hK₁⟩ := exp_linear_sub_gaussian_bound_dom C₁ (div_pos (div_pos hε two_pos) Real.pi_pos)
  have hint_g := (integral_exp_neg_pi_mul_norm_sq D.w (div_pos (div_pos hε two_pos) Real.pi_pos)).1
  have heq_dens : (fun x : RadialSpace D.w =>
      (ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))).toReal • Real.exp (-ε * ‖x‖ ^ 2)) =
      fun x => D.rhoDensity (‖x‖ ^ 2 / 2) * Real.exp (-ε * ‖x‖ ^ 2) := by
    ext x
    rw [ENNReal.toReal_ofReal (D.rhoDensity_nonneg (by positivity)), smul_eq_mul]
  rw [heq_dens]
  have hcont_f : Continuous (fun x : RadialSpace D.w =>
      D.rhoDensity (‖x‖ ^ 2 / 2) * Real.exp (-ε * ‖x‖ ^ 2)) :=
    (D.continuous_rhoDensity.comp ((continuous_norm.pow 2).div_const 2)).mul
      (by fun_prop : Continuous fun x : RadialSpace D.w => Real.exp (-ε * ‖x‖ ^ 2))
  refine (hint_g.const_mul (C * K₁)).mono' hcont_f.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hrho_nn : 0 ≤ D.rhoDensity (‖x‖ ^ 2 / 2) := D.rhoDensity_nonneg (by positivity)
  rw [Real.norm_of_nonneg (mul_nonneg hrho_nn (Real.exp_pos _).le)]
  have h1 : D.rhoDensity (‖x‖ ^ 2 / 2) ≤ C * euclideanWeight b d x := by
    have hraw := hrho_le (‖x‖ ^ 2 / 2) (by positivity)
    rwa [← euclideanWeight_eq_cardyWeight b d x] at hraw
  have h2 := rpow_sq_mul_exp_le_exp_dom b d ‖x‖ (norm_nonneg x)
  have hb_nonpos : b ≤ 0 := by
    have hw1 : (1 : ℝ) ≤ (D.w : ℝ) := by exact_mod_cast D.hw
    dsimp [b]; linarith only [hw1]
  have hw_le : euclideanWeight b d x ≤ Real.exp (C₁ * ‖x‖) := by
    have h1pow : (1 + ‖x‖ ^ 2) ^ b ≤ (1 + ‖x‖ ^ 2) ^ |b| :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [sq_nonneg ‖x‖])
        (hb_nonpos.trans (abs_nonneg b))
    have hde : Real.exp (d * ‖x‖) ≤ Real.exp (|d| * ‖x‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self d) (norm_nonneg x))
    calc euclideanWeight b d x = (1 + ‖x‖ ^ 2) ^ b * Real.exp (d * ‖x‖) := rfl
      _ ≤ (1 + ‖x‖ ^ 2) ^ |b| * Real.exp (|d| * ‖x‖) :=
          mul_le_mul h1pow hde (Real.exp_pos _).le (Real.rpow_pos_of_pos (by positivity) _).le
      _ ≤ Real.exp (C₁ * ‖x‖) := h2
  have hK₁_le := hK₁ ‖x‖ (norm_nonneg x)
  have hexp_split : Real.exp (C₁ * ‖x‖) * Real.exp (-ε * ‖x‖ ^ 2) ≤
      K₁ * Real.exp (-π * (ε / 2 / π) * ‖x‖ ^ 2) := by
    calc Real.exp (C₁ * ‖x‖) * Real.exp (-ε * ‖x‖ ^ 2)
        = Real.exp (C₁ * ‖x‖ + -ε * ‖x‖ ^ 2) := (Real.exp_add _ _).symm
      _ = Real.exp ((C₁ * ‖x‖ - π * (ε / 2 / π) * ‖x‖ ^ 2) +
            (-π * (ε / 2 / π) * ‖x‖ ^ 2)) := by
          congr 1; field_simp; ring
      _ = Real.exp (C₁ * ‖x‖ - π * (ε / 2 / π) * ‖x‖ ^ 2) *
            Real.exp (-π * (ε / 2 / π) * ‖x‖ ^ 2) := Real.exp_add _ _
      _ ≤ K₁ * Real.exp (-π * (ε / 2 / π) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hK₁_le (Real.exp_pos _).le
  calc D.rhoDensity (‖x‖ ^ 2 / 2) * Real.exp (-ε * ‖x‖ ^ 2)
      ≤ (C * Real.exp (C₁ * ‖x‖)) * Real.exp (-ε * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hw_le hC_pos.le))
          (Real.exp_pos _).le
    _ = C * (Real.exp (C₁ * ‖x‖) * Real.exp (-ε * ‖x‖ ^ 2)) := by ring
    _ ≤ C * (K₁ * Real.exp (-π * (ε / 2 / π) * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_split hC_pos.le
    _ = C * K₁ * Real.exp (-π * (ε / 2 / π) * ‖x‖ ^ 2) := by ring

lemma integrable_rhoLiftD_of_cardy {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    (hint : IntegrableOn (fun t => |h t| * D.cardyV t) (Ioi 0)) :
    Integrable (radialLiftReal D.w h) D.rhoLiftD := by
  unfold rhoLiftD
  have hmeas : Measurable (fun x : RadialSpace D.w => ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))) :=
    (ENNReal.continuous_ofReal.comp (D.continuous_rhoDensity.comp
      ((continuous_norm.pow 2).div_const 2))).measurable
  rw [integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : RadialSpace D.w =>
      (ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))).toReal • radialLiftReal D.w h x) =
      fun x => D.rhoDensity (‖x‖ ^ 2 / 2) * h (‖x‖ ^ 2 / 2) := by
    ext x; rw [ENNReal.toReal_ofReal (D.rhoDensity_nonneg (by positivity)), smul_eq_mul]; rfl
  rw [heq]
  have hint_rad : Integrable (radialLift D.w (fun t => D.rhoDensity t * h t)) := by
    rw [integrable_radialLift_iff D.hw]
    let c₀ : ℝ := ((D.w - 1).factorial : ℝ) / (2 * π) ^ D.w * (2 * π)
    have h1 : IntegrableOn (fun t => c₀ * (|h t| * D.cardyV t)) (Ioi 0) := hint.const_mul c₀
    have hcont_t : ContinuousOn (fun t => t ^ (D.w - 1) * (D.rhoDensity t * h t)) (Ioi 0) :=
      ((continuous_id.pow _).continuousOn.mul
        (D.continuous_rhoDensity.continuousOn.mul hh)).mono Ioi_subset_Ici_self
    refine h1.mono' (hcont_t.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos ht_pos _),
      abs_of_nonneg (D.rhoDensity_nonneg ht_pos.le)]
    have heq_t : t ^ (D.w - 1) * D.rhoDensity t = c₀ * D.cardyV t := by
      unfold rhoDensity; rw [D.cardyV_eq_pow_mul_reduced]; dsimp [c₀]; ring
    rw [← mul_assoc, heq_t]
    exact le_of_eq (by ring)
  exact (integrable_radialLift_iff_real D.w _).mp hint_rad |>.congr (Eventually.of_forall fun _ => rfl)

lemma integral_rhoLiftD (h : ℝ → ℝ) :
    ∫ x : RadialSpace D.w, radialLiftReal D.w h x ∂D.rhoLiftD =
      ∫ t in Ioi (0 : ℝ), h t * D.cardyDensity t := by
  unfold rhoLiftD
  have hmeas : Measurable (fun x : RadialSpace D.w => ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))) :=
    (ENNReal.continuous_ofReal.comp (D.continuous_rhoDensity.comp
      ((continuous_norm.pow 2).div_const 2))).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : RadialSpace D.w =>
      (ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))).toReal • radialLiftReal D.w h x) =
      fun x => h (‖x‖ ^ 2 / 2) * D.rhoDensity (‖x‖ ^ 2 / 2) := by
    ext x; rw [ENNReal.toReal_ofReal (D.rhoDensity_nonneg (by positivity)), smul_eq_mul, mul_comm]; rfl
  rw [heq]
  exact D.integral_rhoDensity_dom h

lemma integral_rhoLiftD_eq_neg_gVac (g : ℝ → ℝ) :
    ∫ x : RadialSpace D.w, radialLiftReal D.w g x ∂D.rhoLiftD = -D.gVac g := by
  rw [D.integral_rhoLiftD g]
  unfold gVac cardyDensity
  have heq : (fun t => g t * (2 * π * D.cardyV t)) = fun t => (2 * π) * (g t * D.cardyV t) := by
    ext t; ring
  rw [heq, integral_const_mul]; ring

private lemma tendsto_mehlerMean_rhoLiftD {g : ℝ → ℝ} (hg : D.TestClass g) :
    Tendsto (fun r => ∫ x : RadialSpace D.w, mehlerMean D.w r (radialLiftReal D.w g) x ∂D.rhoLiftD)
      (𝓝[<] 1) (𝓝 (∫ x : RadialSpace D.w, radialLiftReal D.w g x ∂D.rhoLiftD)) := by
  let f : RadialSpace D.w → ℝ := radialLiftReal D.w g
  let rhoTil : RadialSpace D.w → ℝ := fun x => D.rhoDensity (‖x‖ ^ 2 / 2)
  have hrho_cont : Continuous rhoTil :=
    D.continuous_rhoDensity.comp ((continuous_norm.pow 2).div_const 2)
  have hrho_nn : ∀ x, 0 ≤ rhoTil x := fun x => D.rhoDensity_nonneg (by positivity)
  obtain ⟨hf_cont, hf_bd⟩ := radialLift_bounded_continuous_of_fourier_odd hg.int_lift hg.fourier_odd
  let B : ℝ := ∫ y : RadialSpace D.w, ‖radialLift D.w g y‖
  have hB_nn : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  let b : ℝ := -((D.w - 1 : ℝ) / 2 + 1 / 4)
  let d : ℝ := 2 * Real.sqrt 2 * π * Real.sqrt D.a
  obtain ⟨C_hi, hC_hi_pos, hrho_hi⟩ := D.rhoDensity_le_cardyWeight
  obtain ⟨c_lo, T₀, hc_lo_pos, _, hrho_lo⟩ := D.rhoDensity_ge_cardyWeight_large
  obtain ⟨C', _, hW_stab⟩ := mehlerMean_euclideanWeight_le D.w b d
  have hrho_dom : ∀ x : RadialSpace D.w, |rhoTil x| ≤ C_hi * euclideanWeight b d x := fun x => by
    rw [abs_of_nonneg (hrho_nn x)]
    exact (hrho_hi (‖x‖ ^ 2 / 2) (by positivity)).trans_eq (by rw [euclideanWeight_eq_cardyWeight])
  have hf_rho_int : Integrable (fun y : RadialSpace D.w => |f y| * rhoTil y) volume := by
    have h1 := D.integrable_rhoLiftD_of_cardy hg.cont.abs (by simpa only [abs_abs] using hg.int_cardy)
    change Integrable (fun x : RadialSpace D.w => |g (‖x‖ ^ 2 / 2)|) D.rhoLiftD at h1
    unfold rhoLiftD at h1
    have hmeas : Measurable (fun x : RadialSpace D.w => ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))) :=
      (ENNReal.continuous_ofReal.comp hrho_cont).measurable
    rw [integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only [rhoTil]; rw [ENNReal.toReal_ofReal (hrho_nn x), smul_eq_mul, mul_comm]; rfl
  have hf_W_int : Integrable (fun y : RadialSpace D.w => |f y| * euclideanWeight b d y) volume := by
    let R₀ : ℝ := Real.sqrt (2 * T₀)
    let M_in : ℝ := B * (1 + R₀ ^ 2) ^ |b| * Real.exp (|d| * R₀)
    let g_maj : RadialSpace D.w → ℝ := fun y =>
      (1 / c_lo) * (|f y| * rhoTil y) +
        Set.indicator (Metric.closedBall (0 : RadialSpace D.w) R₀) (fun _ => M_in) y
    have hmaj_int : Integrable g_maj volume :=
      (hf_rho_int.const_mul _).add ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (C := M_in) (hs := measure_closedBall_lt_top.ne)))
    have hW_cont : Continuous (euclideanWeight b d : RadialSpace D.w → ℝ) := by
      unfold euclideanWeight
      refine Continuous.mul (continuous_iff_continuousAt.mpr fun y =>
        ContinuousAt.rpow (continuousAt_const.add ((continuous_norm.pow 2).continuousAt))
          continuousAt_const (Or.inl (by positivity))) (by fun_prop)
    refine hmaj_int.mono' (hf_cont.abs.mul hW_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (euclideanWeight_pos b d y).le)]
    rcases le_or_gt ‖y‖ R₀ with hy_in | hy_out
    · have hmem : y ∈ Metric.closedBall (0 : RadialSpace D.w) R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_in
      have h1pow : (1 + ‖y‖ ^ 2) ^ b ≤ (1 + R₀ ^ 2) ^ |b| := by
        have hb_nn : b ≤ 0 := by
          have hw1 : (1 : ℝ) ≤ (D.w : ℝ) := by exact_mod_cast D.hw
          dsimp [b]; linarith only [hw1]
        calc (1 + ‖y‖ ^ 2) ^ b ≤ (1 + ‖y‖ ^ 2) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [sq_nonneg ‖y‖]) hb_nn
          _ = 1 := Real.rpow_zero _
          _ ≤ (1 + R₀ ^ 2) ^ |b| := Real.one_le_rpow (by linarith only [sq_nonneg R₀]) (abs_nonneg b)
      have hexp_le : Real.exp (d * ‖y‖) ≤ Real.exp (|d| * R₀) :=
        Real.exp_le_exp.mpr (calc d * ‖y‖ ≤ |d| * ‖y‖ :=
            mul_le_mul_of_nonneg_right (le_abs_self d) (norm_nonneg y)
          _ ≤ |d| * R₀ := mul_le_mul_of_nonneg_left hy_in (abs_nonneg d))
      have hW_le : euclideanWeight b d y ≤ (1 + R₀ ^ 2) ^ |b| * Real.exp (|d| * R₀) :=
        mul_le_mul h1pow hexp_le (Real.exp_pos _).le (by positivity)
      have h1 : |f y| * euclideanWeight b d y ≤ M_in := by
        calc |f y| * euclideanWeight b d y ≤ B * ((1 + R₀ ^ 2) ^ |b| * Real.exp (|d| * R₀)) :=
              mul_le_mul (hf_bd y) hW_le (euclideanWeight_pos b d y).le hB_nn
          _ = M_in := by dsimp [M_in]; ring
      have hnonneg : 0 ≤ (1 / c_lo) * (|f y| * rhoTil y) :=
        mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (hrho_nn y))
      dsimp [g_maj]; rw [Set.indicator_of_mem hmem]; linarith only [h1, hnonneg]
    · have hnot : y ∉ Metric.closedBall (0 : RadialSpace D.w) R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy_out
      have ht_ge : T₀ ≤ ‖y‖ ^ 2 / 2 := by
        have hsq : R₀ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy_out.le 2
        rw [Real.sq_sqrt (by positivity)] at hsq; linarith only [hsq]
      have hcardy_le := hrho_lo (‖y‖ ^ 2 / 2) ht_ge
      rw [← euclideanWeight_eq_cardyWeight] at hcardy_le
      have hW_le : euclideanWeight b d y ≤ (1 / c_lo) * rhoTil y := by
        rw [one_div_mul_eq_div, le_div_iff₀ hc_lo_pos, mul_comm]; exact hcardy_le
      dsimp [g_maj]; rw [Set.indicator_of_notMem hnot, add_zero]
      calc |f y| * euclideanWeight b d y ≤ |f y| * ((1 / c_lo) * rhoTil y) :=
            mul_le_mul_of_nonneg_left hW_le (abs_nonneg _)
        _ = (1 / c_lo) * (|f y| * rhoTil y) := by ring
  have hAr_bound : ∀ {r : ℝ}, 1 / 2 ≤ r → r < 1 → ∀ y : RadialSpace D.w,
      mehlerMean D.w r rhoTil y ≤ C_hi * C' * euclideanWeight b d y := fun {r} hr1 hr2 y => by
    have h1 : mehlerMean D.w r rhoTil y ≤ C_hi * mehlerMean D.w r (euclideanWeight b d) y := by
      unfold mehlerMean
      rw [← integral_const_mul]
      refine integral_mono
        ((mehlerKernel_mul_euclideanWeight_integrable_dom b d hr1 hr2 y).const_mul C_hi |>.mono'
          (((continuous_mehlerKernel D.w r).comp
            (Continuous.prodMk continuous_const continuous_id)).mul hrho_cont).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (mehlerKernel_nonneg D.w hr2 y x) (hrho_nn x)),
              ← mul_assoc, mul_comm C_hi (mehlerKernel D.w r y x), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (by simpa [abs_of_nonneg (hrho_nn x)] using hrho_dom x)
              (mehlerKernel_nonneg D.w hr2 y x)))
        ((mehlerKernel_mul_euclideanWeight_integrable_dom b d hr1 hr2 y).const_mul C_hi)
        (fun x => by
          rw [← mul_assoc, mul_comm C_hi (mehlerKernel D.w r y x), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simpa [abs_of_nonneg (hrho_nn x)] using hrho_dom x)
            (mehlerKernel_nonneg D.w hr2 y x))
    have hst := hW_stab ⟨hr1, hr2⟩ y
    nlinarith only [h1, hst, hC_hi_pos]
  have hint_eval : (fun r => ∫ x : RadialSpace D.w, mehlerMean D.w r f x ∂D.rhoLiftD) =ᶠ[𝓝[<] 1]
      (fun r => ∫ y : RadialSpace D.w, f y * mehlerMean D.w r rhoTil y ∂volume) := by
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hr1 : r < 1 := hr.2
    have hrew : ∫ x : RadialSpace D.w, mehlerMean D.w r f x ∂D.rhoLiftD =
        ∫ x : RadialSpace D.w, mehlerMean D.w r f x * rhoTil x ∂volume := by
      unfold rhoLiftD
      have hmeas : Measurable (fun x : RadialSpace D.w => ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))) :=
        (ENNReal.continuous_ofReal.comp hrho_cont).measurable
      rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [rhoTil]; rw [ENNReal.toReal_ofReal (hrho_nn x), smul_eq_mul, mul_comm]
    rw [hrew]
    have hprod_int : Integrable (Function.uncurry fun x y : RadialSpace D.w =>
        (mehlerKernel D.w r x y * f y) * rhoTil x) (volume.prod volume) := by
      have haesm : AEStronglyMeasurable (Function.uncurry fun x y : RadialSpace D.w =>
          (mehlerKernel D.w r x y * f y) * rhoTil x) (volume.prod volume) :=
        (((continuous_mehlerKernel D.w r).mul (hf_cont.comp continuous_snd)).mul
          (hrho_cont.comp continuous_fst)).aestronglyMeasurable
      rw [integrable_prod_iff' haesm]
      refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
      · have hW := mehlerKernel_mul_euclideanWeight_integrable_dom b d hr.1 hr1 y
        have hcont_x : Continuous (fun x : RadialSpace D.w =>
            mehlerKernel D.w r x y * f y * rhoTil x) :=
          (((continuous_mehlerKernel D.w r).comp (continuous_id.prodMk continuous_const)).mul
            continuous_const).mul hrho_cont
        refine (hW.const_mul (|f y| * C_hi)).mono' hcont_x.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mehlerKernel_nonneg D.w hr1 x y),
          mehlerKernel_symm D.w r x y]
        calc mehlerKernel D.w r y x * |f y| * |rhoTil x|
            ≤ mehlerKernel D.w r y x * |f y| * (C_hi * euclideanWeight b d x) :=
              mul_le_mul_of_nonneg_left (hrho_dom x)
                (mul_nonneg (mehlerKernel_nonneg D.w hr1 y x) (abs_nonneg _))
          _ = |f y| * C_hi * (mehlerKernel D.w r y x * euclideanWeight b d x) := by ring
      · have heq_y : (fun y : RadialSpace D.w =>
            ∫ x : RadialSpace D.w, ‖(Function.uncurry fun x y : RadialSpace D.w =>
              mehlerKernel D.w r x y * f y * rhoTil x) (x, y)‖) =
            fun y => |f y| * mehlerMean D.w r rhoTil y := by
          ext y
          have hker_rho : ∀ x, ‖mehlerKernel D.w r x y * f y * rhoTil x‖ =
              |f y| * (mehlerKernel D.w r y x * rhoTil x) := fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mehlerKernel_nonneg D.w hr1 x y),
              abs_of_nonneg (hrho_nn x), mehlerKernel_symm D.w r x y]; ring
          simp_rw [Function.uncurry_apply_pair, hker_rho, integral_const_mul]; rfl
        rw [heq_y]
        have haesm_Ar : AEStronglyMeasurable (mehlerMean D.w r rhoTil) volume :=
          (((continuous_mehlerKernel D.w r).mul (hrho_cont.comp continuous_snd)).aestronglyMeasurable).integral_prod_right'
        refine (hf_W_int.const_mul (C_hi * C')).mono' (hf_cont.abs.aestronglyMeasurable.mul haesm_Ar)
          (Eventually.of_forall fun y => ?_)
        have hAr_nn : 0 ≤ mehlerMean D.w r rhoTil y :=
          integral_nonneg fun x => mul_nonneg (mehlerKernel_nonneg D.w hr1 y x) (hrho_nn x)
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hAr_nn)]
        calc |f y| * mehlerMean D.w r rhoTil y
            ≤ |f y| * (C_hi * C' * euclideanWeight b d y) :=
              mul_le_mul_of_nonneg_left (hAr_bound hr.1 hr1 y) (abs_nonneg _)
          _ = C_hi * C' * (|f y| * euclideanWeight b d y) := by ring
    have hswap := integral_integral_swap hprod_int
    calc ∫ x : RadialSpace D.w, mehlerMean D.w r f x * rhoTil x
        = ∫ x : RadialSpace D.w, ∫ y : RadialSpace D.w,
            mehlerKernel D.w r x y * f y * rhoTil x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          unfold mehlerMean; exact (integral_mul_const (rhoTil x) _).symm
      _ = ∫ y : RadialSpace D.w, ∫ x : RadialSpace D.w,
            mehlerKernel D.w r x y * f y * rhoTil x := hswap
      _ = ∫ y : RadialSpace D.w, f y * mehlerMean D.w r rhoTil y := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          have heq_x : (fun x => mehlerKernel D.w r x y * f y * rhoTil x) =
              fun x => f y * (mehlerKernel D.w r y x * rhoTil x) := by
            ext x; rw [mehlerKernel_symm D.w r x y]; ring
          dsimp only; rw [heq_x, integral_const_mul]; rfl
  have hdom_tend : Tendsto (fun r => ∫ y : RadialSpace D.w, f y * mehlerMean D.w r rhoTil y ∂volume)
      (𝓝[<] 1) (𝓝 (∫ y : RadialSpace D.w, f y * rhoTil y ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun r y => f y * mehlerMean D.w r rhoTil y)
      (f := fun y => f y * rhoTil y)
      (bound := fun y => (C_hi * C') * (|f y| * euclideanWeight b d y)) ?_ ?_ (hf_W_int.const_mul _) ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r _
      exact hf_cont.aestronglyMeasurable.mul
        (((continuous_mehlerKernel D.w r).mul (hrho_cont.comp continuous_snd)).aestronglyMeasurable).integral_prod_right'
    · filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      filter_upwards with y
      have hAr_nn : 0 ≤ mehlerMean D.w r rhoTil y :=
        integral_nonneg fun x => mul_nonneg (mehlerKernel_nonneg D.w hr.2 y x) (hrho_nn x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hAr_nn]
      calc |f y| * mehlerMean D.w r rhoTil y
          ≤ |f y| * (C_hi * C' * euclideanWeight b d y) :=
            mul_le_mul_of_nonneg_left (hAr_bound hr.1 hr.2 y) (abs_nonneg _)
        _ = (C_hi * C') * (|f y| * euclideanWeight b d y) := by ring
    · filter_upwards with y
      exact tendsto_const_nhds.mul (tendsto_mehlerMean_of_continuous_weight hrho_cont hC_hi_pos.le hrho_dom y)
  have hrho_target : ∫ y : RadialSpace D.w, f y * rhoTil y ∂volume =
      ∫ x : RadialSpace D.w, radialLiftReal D.w g x ∂D.rhoLiftD := by
    unfold rhoLiftD
    have hmeas : Measurable (fun x : RadialSpace D.w => ENNReal.ofReal (D.rhoDensity (‖x‖ ^ 2 / 2))) :=
      (ENNReal.continuous_ofReal.comp hrho_cont).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [rhoTil]; rw [ENNReal.toReal_ofReal (hrho_nn x), smul_eq_mul, mul_comm]
  rw [hrho_target] at hdom_tend
  exact hdom_tend.congr' hint_eval.symm

/-- **One-sided crossing sum rule (`Lemma FW-X`(1))** for any general dominated source
`D : DominatedSource` (`(H_{w, λ})`). -/
theorem lemma_fwX_one_sided_dom (meas : D.CrossingMeasure)
    {g : ℝ → ℝ} (hg : D.TestClass g) {T : ℝ} (hT_nn : ∀ t, T ≤ t → 0 ≤ g t) :
    IntegrableOn g (Ici 0) meas.ν ∧ D.gVac g + ∫ t in Ici (0 : ℝ), g t ∂meas.ν ≤ 0 := by
  have : SigmaFinite (D.nuLiftD meas) := D.nuLiftD_sigmaFinite meas
  have : SigmaFinite D.rhoLiftD :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have h_thermal : ∀ {β : ℝ}, 0 < β →
      ∫ x : RadialSpace D.w, radialLiftReal D.w (thermalDiff D.w β) x ∂(D.nuLiftD meas) =
        ∫ x : RadialSpace D.w, radialLiftReal D.w (thermalDiff D.w β) x ∂D.rhoLiftD := by
    intro β hβ
    rw [D.integral_nuLiftD meas (by unfold thermalDiff; fun_prop :
        Continuous (thermalDiff D.w β)).continuousOn,
      D.integral_rhoLiftD, meas.crossing hβ]
  have hf_rho := D.integrable_rhoLiftD_of_cardy hg.cont hg.int_cardy
  have htend_rho := D.tendsto_mehlerMean_rhoLiftD hg
  let R : ℝ := Real.sqrt (2 * max T 0)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hneg_supp : ∀ y : RadialSpace D.w, R < ‖y‖ → max (-radialLiftReal D.w g y) 0 = 0 := by
    intro y hy
    have hsq : R ^ 2 < ‖y‖ ^ 2 := pow_lt_pow_left₀ hy hR_nn two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    have ht_ge : T ≤ ‖y‖ ^ 2 / 2 := le_trans (le_max_left T 0) (by linarith only [hsq])
    have hgy_nn : 0 ≤ g (‖y‖ ^ 2 / 2) := hT_nn _ ht_ge
    change max (-g (‖y‖ ^ 2 / 2)) 0 = 0
    exact max_eq_right (by linarith only [hgy_nn])
  obtain ⟨hint_nu, hle⟩ := lemma_fwA_part2_unconditional (D.nuLiftD meas) D.rhoLiftD
    (fun hε => D.nuLiftD_gauss meas hε) (fun hε => D.rhoLiftD_gauss hε)
    h_thermal hg.cont hg.int_lift hg.fourier_odd hf_rho hR_nn hneg_supp htend_rho
  rw [D.integrable_nuLiftD_iff meas hg.cont] at hint_nu
  rw [D.integral_nuLiftD meas hg.cont, D.integral_rhoLiftD_eq_neg_gVac g] at hle
  exact ⟨hint_nu, by linarith only [hle]⟩

/-- **Weak duality (`ds:D1`)** for any general dominated source `D : DominatedSource`:
a crossing measure supported on `F ∪ [τ, ∞)` bounds `τ ≤ T_F`. -/
theorem le_constrainedThreshold_of_crossingMeasure_dom {F : Set ℝ}
    (hne : (D.constrainedGaps F).Nonempty) {τ : ℝ}
    (meas : D.CrossingMeasure) (hν : meas.ν (F ∪ Ici τ)ᶜ = 0) :
    τ ≤ D.constrainedThreshold F := by
  by_contra hlt
  push Not at hlt
  obtain ⟨τ', ⟨_, g, htc, hvac, hnn⟩, hτ'τ⟩ := exists_lt_of_csInf_lt hne hlt
  have hsub : F ∪ Ici τ ⊆ F ∪ Ici τ' := union_subset_union_right F (Ici_subset_Ici.2 hτ'τ.le)
  obtain ⟨_, hle⟩ := D.lemma_fwX_one_sided_dom meas htc (T := τ) fun t ht =>
    hnn t (hsub (Or.inr ht))
  rw [D.restrict_Ici_eq_self meas] at hle
  have hae : 0 ≤ᵐ[meas.ν] g := by
    have hmem : ∀ᵐ y ∂meas.ν, y ∉ (F ∪ Ici τ)ᶜ := measure_eq_zero_iff_ae_notMem.1 hν
    exact hmem.mono fun y hy => hnn y (hsub (Set.notMem_compl_iff.1 hy))
  have h0 : 0 ≤ ∫ t, g t ∂meas.ν := integral_nonneg_of_ae hae
  linarith only [hle, h0, hvac]

end DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.lemma_fwX_one_sided_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.lemma_fwX_one_sided_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.le_constrainedThreshold_of_crossingMeasure_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.le_constrainedThreshold_of_crossingMeasure_dom

end FormalResearch.ModularBootstrap.Duality
