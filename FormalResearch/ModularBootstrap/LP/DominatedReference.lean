module

public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedCrossing
public import FormalResearch.ModularBootstrap.LP.DerivLimitII

/-!
# Reference measure, source analyticity, and `ds:LP`(i) for `(H_{w, λ})`

`CFT/modular_bootstrap/paper/dual_spectrum.tex`, Section `ds:LPsec` (Theorem LP `ds:LP`, part (i)),
and `dual_spectrum_limit.tex`, Section `dsl:LPproof`, for any general dominated source
`D : DominatedSource` (`(H_{w, λ})`, arbitrary finite real signed Borel measure `λ` on `[0, S_λ]`).

* `refMeasD`: the Cardy reference measure `μ_C = e^{-2πt} ρ_C(t) dt` on `(0, ∞)` for `D`, with
  exponential moments `e^{ct}` for all `c < 2π` (`integrable_exp_refD`) and vacuum pairing
  `(e^{-2πt} p)_vac = -∫ p dμ_C` (`gVac_expPolyD`).
* `analyticOnNhd_srcFun_dom`: `D.srcFun` is real-analytic on `ℝ` (hence on `(0, ∞)`), proved via
  Mathlib's `ProbabilityTheory.analyticAt_mgf` on the compactly supported Jordan parts `λ⁺, λ⁻`.
* `OddFeasibleD`: finite odd-Laguerre feasibility on `X` for `D`.
* `not_oddFeasibleD_of_crossingMeasure` / `ds_LP_b_imp_a_dom`: `ds:LP`(i), `(b) ⇒ (a)`, for every
  subset `X ⊆ ℝ`.
* `exists_crossingMeasure_of_not_oddFeasibleD`: `ds:LP`(i), `(a) ⇒ (b)`, for every closed
  `X ⊆ [T₀, ∞)` with `T₀ > 0`.
* `ds_LP_i_dom`: the complete equivalence `ds:LP`(i) for every `D : DominatedSource`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology ProbabilityTheory
open scoped ENNReal
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality

namespace FormalResearch.ModularBootstrap.LP

/-! ### Reference measure `μ_C = e^{-2πt} ρ_C(t) dt` for `DominatedSource` -/

/-- The reference density `e^{-2πt} ρ_C(t)` for a dominated source `D`. -/
noncomputable def refDensityD (D : DominatedSource) (t : ℝ) : ℝ :=
  Real.exp (-2 * π * t) * D.cardyDensity t

lemma measurable_refDensityD (D : DominatedSource) : Measurable (refDensityD D) := by
  unfold refDensityD DominatedSource.cardyDensity
  exact (Continuous.mul (by fun_prop) (continuous_const.mul D.continuous_cardyV)).measurable

/-- The Cardy reference measure `μ_C = e^{-2πt} ρ_C(t) dt` on `(0, ∞)` for `D`. -/
noncomputable def refMeasD (D : DominatedSource) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (refDensityD D t)

lemma refMeasD_Iio (D : DominatedSource) : refMeasD D (Iio 0) = 0 := by
  unfold refMeasD
  rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hdisj : (Iio (0 : ℝ)) ∩ Ioi 0 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun h => h.le
  rw [hdisj]; simp

lemma refMeasD_ae_nonneg (D : DominatedSource) : ∀ᵐ t ∂(refMeasD D), 0 ≤ t := by
  have h : ∀ᵐ t ∂(refMeasD D), t ∉ Iio 0 := measure_eq_zero_iff_ae_notMem.1 (refMeasD_Iio D)
  filter_upwards [h] with t ht using not_lt.1 ht

lemma refDensityD_nonneg (D : DominatedSource) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ refDensityD D t := by
  unfold refDensityD DominatedSource.cardyDensity
  have hV := D.cardyV_nonneg ht
  have hpi := Real.pi_pos
  positivity

lemma integral_refMeasD (D : DominatedSource) (g : ℝ → ℝ) :
    ∫ t, g t ∂refMeasD D =
      ∫ t in Ioi 0, Real.exp (-2 * π * t) * D.cardyDensity t * g t := by
  unfold refMeasD
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_refDensityD D).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (refDensityD_nonneg D (mem_Ioi.1 ht).le)]
  rfl

lemma integrable_refMeasD_iff (D : DominatedSource) (g : ℝ → ℝ) :
    Integrable g (refMeasD D) ↔
      IntegrableOn (fun t => Real.exp (-2 * π * t) * D.cardyDensity t * g t) (Ioi 0) := by
  unfold refMeasD
  rw [integrable_withDensity_iff_integrable_smul' (measurable_refDensityD D).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (refDensityD_nonneg D (mem_Ioi.1 ht).le)]
  rfl

/-- `μ_C` has an `e^{ct}` moment for every `c < 2π`. -/
lemma integrable_exp_refD (D : DominatedSource) {c : ℝ} (hc : c < 2 * π) :
    Integrable (fun t => Real.exp (c * t)) (refMeasD D) := by
  rw [integrable_refMeasD_iff]
  have hβ : 0 < (2 * π - c) / (2 * π) := div_pos (by linarith only [hc]) (by positivity)
  have h := (D.cardyV_laplace hβ).1
  have h2 : IntegrableOn (fun t => 2 * π * (D.cardyV t *
      Real.exp (-2 * π * ((2 * π - c) / (2 * π)) * t))) (Ioi 0) := h.const_mul (2 * π)
  refine (integrableOn_congr_fun (fun t _ => ?_) measurableSet_Ioi).1 h2
  unfold DominatedSource.cardyDensity
  have e : Real.exp (-2 * π * t) * Real.exp (c * t) =
      Real.exp (-2 * π * ((2 * π - c) / (2 * π)) * t) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hmul : Real.exp (-2 * π * t) * (2 * π * D.cardyV t) * Real.exp (c * t) =
      2 * π * (D.cardyV t * (Real.exp (-2 * π * t) * Real.exp (c * t))) := by ring
  rw [hmul, e]

lemma integrable_exp_refD_pi (D : DominatedSource) :
    Integrable (fun t => Real.exp (π * t)) (refMeasD D) :=
  integrable_exp_refD D (by linarith only [Real.pi_pos])

/-- Every element of `O_N` is `μ_C`-integrable for `D`. -/
lemma integrable_oddSpan_refD (D : DominatedSource) {N : ℕ} {p : ℝ → ℝ}
    (hp : p ∈ oddSpan (D.w : ℝ) N) : Integrable p (refMeasD D) := by
  have hw : 0 < (D.w : ℝ) := by exact_mod_cast D.hw
  refine Submodule.span_induction (p := fun p _ => Integrable p (refMeasD D)) ?_ ?_ ?_ ?_ hp
  · rintro f ⟨k, hk, -, rfl⟩
    refine Integrable.mono'
      ((integrable_exp_refD_pi D).const_mul ((2 * momM ((1 + (D.w : ℝ)) / π) * k) ^ k))
      (continuous_lagP _ k).aestronglyMeasurable ?_
    filter_upwards [refMeasD_ae_nonneg D] with t ht
    rw [Real.norm_eq_abs]
    exact (lagP_oddFam hw).abs_le_exp hk ht
  · exact integrable_zero _ _ _
  · intro f g _ _ hf hg; exact hf.add hg
  · intro c f _ hf; exact hf.smul c

lemma integrable_OCall_refD (D : DominatedSource) {f : C(ℝ, ℝ)} (hf : f ∈ OCall (D.w : ℝ)) :
    Integrable (f : ℝ → ℝ) (refMeasD D) := by
  obtain ⟨N, hN⟩ := exists_N_of_mem_OCall hf
  exact integrable_oddSpan_refD D (coe_mem_oddSpan_of_mem_OC hN)

/-- `(e^{-2πt} p)_vac = -∫ p dμ_C` for `D : DominatedSource`. -/
lemma gVac_expPolyD (D : DominatedSource) (p : ℝ → ℝ) :
    D.gVac (fun t => Real.exp (-2 * π * t) * p t) = -∫ t, p t ∂refMeasD D := by
  rw [integral_refMeasD]
  unfold DominatedSource.gVac DominatedSource.cardyDensity
  have hfun : ∀ t : ℝ, Real.exp (-2 * π * t) * p t * D.cardyV t =
      (Real.exp (-2 * π * t) * (2 * π * D.cardyV t) * p t) / (2 * π) := fun t => by
    field_simp
  simp_rw [hfun]
  rw [integral_div]
  field_simp

/-- `∫ Ξ_β d(e^{2πt} μ_C) = ∫_{(0,∞)} Ξ_β ρ_C dt` for `D : DominatedSource`. -/
lemma integral_xiW_expTilt_refD' (D : DominatedSource) (β : ℝ) :
    ∫ t, xiW (D.w : ℝ) β t ∂expTilt (refMeasD D) =
      ∫ t in Ioi 0, thermalDiff D.w β t * D.cardyDensity t := by
  rw [integral_expTilt, integral_refMeasD]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hexp : Real.exp (-2 * π * t) * Real.exp (2 * π * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  calc Real.exp (-2 * π * t) * D.cardyDensity t * (Real.exp (2 * π * t) * xiW (D.w : ℝ) β t)
      = (Real.exp (-2 * π * t) * Real.exp (2 * π * t)) *
          (D.cardyDensity t * xiW (D.w : ℝ) β t) := by ring
    _ = thermalDiff D.w β t * D.cardyDensity t := by
        rw [hexp]; unfold thermalDiff xiW; ring

/-- `∫ Ξ_β d(e^{2πt} μ_C) = β^{-w} v(1/β) - v(β)` for `D : DominatedSource`. -/
lemma integral_xiW_expTilt_refD (D : DominatedSource) {β : ℝ} (hβ : 0 < β) :
    ∫ t, xiW (D.w : ℝ) β t ∂expTilt (refMeasD D) =
      β ^ (-(D.w : ℝ)) * D.srcFun (1 / β) - D.srcFun β := by
  rw [integral_xiW_expTilt_refD']
  have h1 : ∫ t in Ioi 0, thermalDiff D.w β t * D.cardyDensity t =
      -(D.gVac (thermalDiff D.w β)) := by
    unfold DominatedSource.gVac DominatedSource.cardyDensity
    have hfun : ∀ t : ℝ, thermalDiff D.w β t * (2 * π * D.cardyV t) =
        2 * π * (thermalDiff D.w β t * D.cardyV t) := fun t => by ring
    simp_rw [hfun]
    rw [integral_const_mul]; ring
  rw [h1, D.gVac_thermalDiff hβ, one_div]
  ring

/-! ### Real-analyticity of `D.srcFun` -/

private lemma analyticAt_laplace_compact_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : ℝ} (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 S) (b : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => ∫ r, Real.exp (-2 * π * r * x) ∂μ) b := by
  let X : ℝ → ℝ := fun r => -2 * π * r
  have hint_all : ∀ t : ℝ, Integrable (fun r => Real.exp (t * X r)) μ := fun t => by
    have hcont : Continuous fun r : ℝ => Real.exp (t * X r) := by dsimp [X]; fun_prop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine (integrable_const B).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hsupp] with r hr using hB r hr
  have huniv : integrableExpSet X μ = Set.univ := by
    ext t; simp [integrableExpSet, hint_all t]
  have hmem : b ∈ interior (integrableExpSet X μ) := by rw [huniv, interior_univ]; trivial
  have hmgf : AnalyticAt ℝ (mgf X μ) b := analyticAt_mgf hmem
  have heq : mgf X μ = fun x : ℝ => ∫ r, Real.exp (-2 * π * r * x) ∂μ := by
    ext x
    unfold mgf
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp [X]; congr 1; ring
  rwa [heq] at hmgf

/-- The source function `D.srcFun` of any `DominatedSource` is real-analytic on `(0, ∞)`
(in fact on all of `ℝ`). -/
theorem analyticOnNhd_srcFun_dom (D : DominatedSource) :
    AnalyticOnNhd ℝ D.srcFun (Ioi 0) := by
  intro b _
  have h1 : AnalyticAt ℝ (fun x : ℝ => Real.exp (2 * π * D.a * x)) b :=
    analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  have h2 : AnalyticAt ℝ (fun x : ℝ => ∫ r, Real.exp (-2 * π * r * x) ∂D.posPart) b :=
    analyticAt_laplace_compact_measure D.posPart D.ae_mem_Icc_posPart b
  have h3 : AnalyticAt ℝ (fun x : ℝ => ∫ r, Real.exp (-2 * π * r * x) ∂D.negPart) b :=
    analyticAt_laplace_compact_measure D.negPart D.ae_mem_Icc_negPart b
  have heq : D.srcFun = fun x => Real.exp (2 * π * D.a * x) *
      ((∫ r, Real.exp (-2 * π * r * x) ∂D.posPart) -
        (∫ r, Real.exp (-2 * π * r * x) ∂D.negPart)) := by
    ext x; rfl
  rw [heq]
  exact h1.mul (h2.sub h3)

/-! ### Finite odd-Laguerre feasibility and `ds:LP`(i) for `DominatedSource` -/

/-- A finite odd-Laguerre test on `X` for `D : DominatedSource`:
`p ∈ O_N`, `g = e^{-2πt} p ≥ 0` on `X`, and `g_vac > 0`. -/
def OddFeasibleD (D : DominatedSource) (N : ℕ) (X : Set ℝ) (p : ℝ → ℝ) : Prop :=
  p ∈ oddSpan (D.w : ℝ) N ∧ (∀ t ∈ X, 0 ≤ Real.exp (-2 * π * t) * p t) ∧
    0 < D.gVac (fun t => Real.exp (-2 * π * t) * p t)

lemma OddFeasibleD.p_nonneg {D : DominatedSource} {N : ℕ} {X : Set ℝ} {p : ℝ → ℝ}
    (h : OddFeasibleD D N X p) {t : ℝ} (ht : t ∈ X) : 0 ≤ p t :=
  nonneg_of_mul_nonneg_right (h.2.1 t ht) (Real.exp_pos _)

lemma OddFeasibleD.mono_N {D : DominatedSource} {M N : ℕ} (hMN : M ≤ N) {X : Set ℝ}
    {p : ℝ → ℝ} (h : OddFeasibleD D M X p) : OddFeasibleD D N X p :=
  ⟨oddSpan_mono _ hMN h.1, h.2.1, h.2.2⟩

lemma OddFeasibleD.mono_X {D : DominatedSource} {N : ℕ} {X Y : Set ℝ} (hYX : Y ⊆ X)
    {p : ℝ → ℝ} (h : OddFeasibleD D N X p) : OddFeasibleD D N Y p :=
  ⟨h.1, fun t ht => h.2.1 t (hYX ht), h.2.2⟩

lemma crossing_lapFin_dom {D : DominatedSource} (meas : D.CrossingMeasure) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t => Real.exp (-2 * π * β * t)) meas.ν := by
  have h := meas.finite_laplace hβ
  rwa [IntegrableOn, D.restrict_Ici_eq_self meas] at h

/-- **`ds:LP`(i), `(b) ⇒ (a)`** for any `D : DominatedSource`: a crossing measure carried by `X`
excludes every finite odd-Laguerre test on `X` (for every subset `X ⊆ ℝ`). -/
theorem not_oddFeasibleD_of_crossingMeasure (D : DominatedSource)
    (meas : D.CrossingMeasure) {X : Set ℝ} (hX : meas.ν Xᶜ = 0) (N : ℕ) (p : ℝ → ℝ) :
    ¬ OddFeasibleD D N X p := by
  rintro ⟨hp, hnn, hvac⟩
  have hw : 0 < (D.w : ℝ) := by exact_mod_cast D.hw
  set θ : ℝ := 1 / 2 with hθ
  have hθ0 : 0 < θ := by norm_num [hθ]
  have hθ1 : θ < 1 := by norm_num [hθ]
  have hs0 := sTheta_pos hθ0 hθ1
  set ν := meas.ν with hν
  set νC := expTilt (refMeasD D) with hνC
  have hint : Integrable (fun t => Real.exp (-2 * π * sTheta θ * t)) ν :=
    crossing_lapFin_dom meas hs0
  have hs1 : sTheta θ < 1 := by unfold sTheta; rw [hθ]; norm_num
  have hint' : Integrable (fun t => Real.exp (-2 * π * sTheta θ * t)) νC := by
    rw [hνC, integrable_expTilt_iff]
    have h := integrable_exp_refD D (c := 2 * π * (1 - sTheta θ)) (by nlinarith only [Real.pi_pos, hs0])
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  have hcross : ∀ β, sTheta θ < β → β < 1 / sTheta θ →
      ∫ t, xiW (D.w : ℝ) β t ∂ν = ∫ t, xiW (D.w : ℝ) β t ∂νC := by
    intro β h1 _
    have hβ0 : 0 < β := hs0.trans h1
    have h := meas.crossing hβ0
    rw [D.restrict_Ici_eq_self meas] at h
    rw [hνC, integral_xiW_expTilt_refD' D β]
    exact h
  have hmom := (ds_cay_iff hw hθ0 hθ1 meas.supp_nonneg
    (by rw [hνC]; exact expTilt_apply_eq_zero (refMeasD_Iio D)) hint hint').1 hcross
  have hmain : ∀ q ∈ oddSpan (D.w : ℝ) N,
      Integrable (fun t => Real.exp (-2 * π * t) * q t) ν ∧
      Integrable (fun t => Real.exp (-2 * π * t) * q t) νC ∧
      ∫ t, Real.exp (-2 * π * t) * q t ∂ν = ∫ t, Real.exp (-2 * π * t) * q t ∂νC := by
    intro q hq
    refine Submodule.span_induction (p := fun q _ =>
      Integrable (fun t => Real.exp (-2 * π * t) * q t) ν ∧
      Integrable (fun t => Real.exp (-2 * π * t) * q t) νC ∧
      ∫ t, Real.exp (-2 * π * t) * q t ∂ν = ∫ t, Real.exp (-2 * π * t) * q t ∂νC) ?_ ?_ ?_ ?_ hq
    · rintro f ⟨k, hk, -, rfl⟩
      have h1 := (ds_cay_series hw hθ0 hθ1 meas.supp_nonneg hint (ϖ := 0) (β := 1)
        (by simpa using hθ0) (by norm_num)).1 k
      have h2 := (ds_cay_series hw hθ0 hθ1
        (by rw [hνC]; exact expTilt_apply_eq_zero (refMeasD_Iio D))
        hint' (ϖ := 0) (β := 1) (by simpa using hθ0) (by norm_num)).1 k
      have e : (fun t => Real.exp (-2 * π * t) * lagP (D.w : ℝ) k t) =
          fun t => ((-1) ^ k * (k.factorial : ℝ) / (4 * π) ^ k) * lagPsi (D.w : ℝ) k t :=
        funext fun t => exp_mul_lagP_eq _ k t
      rw [e]
      refine ⟨h1.const_mul _, h2.const_mul _, ?_⟩
      rw [integral_const_mul, integral_const_mul, hmom k hk]
    · simp
    · rintro f g _ _ ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
      simp only [Pi.add_apply, mul_add]
      exact ⟨hf1.add hg1, hf2.add hg2, by rw [integral_add hf1 hg1, integral_add hf2 hg2, hf3, hg3]⟩
    · rintro c f _ ⟨hf1, hf2, hf3⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      have e : ∀ t, Real.exp (-2 * π * t) * (c * f t) = c * (Real.exp (-2 * π * t) * f t) :=
        fun t => by ring
      simp_rw [e]
      exact ⟨hf1.const_mul c, hf2.const_mul c, by rw [integral_const_mul, integral_const_mul, hf3]⟩
  obtain ⟨-, -, heq⟩ := hmain p hp
  have hνCint : ∫ t, Real.exp (-2 * π * t) * p t ∂νC = ∫ t, p t ∂refMeasD D := by
    rw [hνC, integral_expTilt]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hge : 0 ≤ ∫ t, Real.exp (-2 * π * t) * p t ∂ν := by
    refine integral_nonneg_of_ae ?_
    have hmem : ∀ᵐ t ∂ν, t ∉ Xᶜ := measure_eq_zero_iff_ae_notMem.1 hX
    filter_upwards [hmem] with t ht
    exact hnn t (by simpa using ht)
  rw [heq, hνCint] at hge
  have hvac_eq := gVac_expPolyD D p
  linarith only [hge, hvac, hvac_eq]

private noncomputable def LrefD (D : DominatedSource) : OCall (D.w : ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ t, (f.1 : C(ℝ, ℝ)) t ∂refMeasD D
  map_add' f g := integral_add (integrable_OCall_refD D f.2) (integrable_OCall_refD D g.2)
  map_smul' c _ := integral_const_mul c _

private lemma integral_refD_nonneg_of_noFeasible (D : DominatedSource) {X : Set ℝ}
    (hno : ∀ N p, ¬ OddFeasibleD D N X p) {N : ℕ} {p : ℝ → ℝ}
    (hp : p ∈ oddSpan (D.w : ℝ) N) (hnn : ∀ t ∈ X, 0 ≤ p t) : 0 ≤ ∫ t, p t ∂refMeasD D := by
  by_contra hneg
  push Not at hneg
  refine hno N p ⟨hp, fun t ht => mul_nonneg (Real.exp_pos _).le (hnn t ht), ?_⟩
  rw [gVac_expPolyD D]
  linarith only [hneg]

private lemma exists_functionalD (D : DominatedSource) {X : Set ℝ}
    (hno : ∀ N p, ¬ OddFeasibleD D N X p) (t : C(X, ℝ)) (htx : ∀ x : X, t x = x.1) :
    ∃ L : polyUnion (oddV (D.w : ℝ) t) →ₗ[ℝ] ℝ,
      (∀ (f : C(ℝ, ℝ)) (hf : f ∈ OCall (D.w : ℝ)),
        L ⟨compT t f, compT_mem_polyUnion _ hf⟩ = ∫ s, f s ∂refMeasD D) ∧
      ∀ v, (∀ x, 0 ≤ v.1 x) → 0 ≤ L v := by
  set ι' : OCall (D.w : ℝ) →ₗ[ℝ] C(X, ℝ) := (compT t).comp (OCall (D.w : ℝ)).subtype with hι'
  have hker : LinearMap.ker ι' ≤ LinearMap.ker (LrefD D) := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    obtain ⟨N, hN⟩ := exists_N_of_mem_OCall f.2
    have hzero : ∀ x : X, f.1 x.1 = 0 := fun x => by
      have h := congrArg (fun q : C(X, ℝ) => q x) hf
      simpa [hι', htx] using h
    have hp := coe_mem_oddSpan_of_mem_OC hN
    have h1 := integral_refD_nonneg_of_noFeasible D hno hp (fun s hs => by
      rw [show f.1 s = 0 from hzero ⟨s, hs⟩])
    have h2 := integral_refD_nonneg_of_noFeasible D hno (Submodule.neg_mem _ hp) (fun s hs => by
      simp only [Pi.neg_apply]; rw [show f.1 s = 0 from hzero ⟨s, hs⟩]; simp)
    simp only [Pi.neg_apply, integral_neg] at h2
    show ∫ s, (f.1 : C(ℝ, ℝ)) s ∂refMeasD D = 0
    linarith only [h1, h2]
  let L₀ : LinearMap.range ι' →ₗ[ℝ] ℝ :=
    ((LinearMap.ker ι').liftQ (LrefD D) hker).comp ι'.quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ (f : OCall (D.w : ℝ)) (h : ι' f ∈ LinearMap.range ι'),
      L₀ ⟨ι' f, h⟩ = LrefD D f := fun f _ => by
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L : polyUnion (oddV (D.w : ℝ) t) →ₗ[ℝ] ℝ :=
    L₀.comp (Submodule.inclusion (polyUnion_oddV_le_range t))
  refine ⟨L, fun f hf => ?_, fun v hv => ?_⟩
  · exact hL₀ ⟨f, hf⟩ _
  · obtain ⟨f, hf⟩ := polyUnion_oddV_le_range t v.2
    obtain ⟨N, hN⟩ := exists_N_of_mem_OCall f.2
    have hLv : L v = LrefD D f := by
      have heq : (⟨v.1, polyUnion_oddV_le_range t v.2⟩ : LinearMap.range ι') = ⟨ι' f, ⟨f, rfl⟩⟩ :=
        Subtype.ext hf.symm
      show L₀ ⟨v.1, polyUnion_oddV_le_range t v.2⟩ = _
      rw [heq]; exact hL₀ f _
    rw [hLv]
    have hp := coe_mem_oddSpan_of_mem_OC hN
    refine integral_refD_nonneg_of_noFeasible D hno hp (fun s hs => ?_)
    have h := hv ⟨s, hs⟩
    rw [← hf] at h
    simpa [hι', htx] using h

/-- **`ds:LP`(i), `(a) ⇒ (b)`** for any `D : DominatedSource`: for a closed `X ⊆ [T₀, ∞)` with
`T₀ > 0`, if no finite odd-Laguerre test is feasible on `X`, there exists a crossing measure
`meas : D.CrossingMeasure` carried by `X`. -/
theorem exists_crossingMeasure_of_not_oddFeasibleD (D : DominatedSource) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {X : Set ℝ} (hXc : IsClosed X) (hX : X ⊆ Ici T₀)
    (hno : ∀ N p, ¬ OddFeasibleD D N X p) :
    ∃ meas : D.CrossingMeasure, meas.ν Xᶜ = 0 := by
  have hw : 0 < (D.w : ℝ) := by exact_mod_cast D.hw
  obtain ⟨t, htx⟩ : ∃ t : C(X, ℝ), ∀ x : X, t x = x.1 :=
    ⟨⟨fun x : X => x.1, continuous_subtype_val⟩, fun _ => rfl⟩
  obtain ⟨L, hLf, hLpos⟩ := exists_functionalD D hno t htx
  obtain ⟨N₀, p₀, hp₀, hp₀1⟩ := positive_ray hw hT₀
  obtain ⟨f₀, hf₀, hf₀p⟩ := exists_mem_OC_of_mem_oddSpan hp₀
  have hmaj : ∃ (N : ℕ) (f : C(ℝ, ℝ)) (η : ℝ), Odd N ∧ f ∈ OC (D.w : ℝ) N ∧ 0 < η ∧
      ∀ x : X, η ≤ f (t x) :=
    ⟨2 * N₀ + 1, f₀, 1, ⟨N₀, rfl⟩, OC_mono _ (by omega) hf₀, one_pos, fun x => by
      rw [htx x, show f₀ x.1 = p₀ x.1 from congrFun hf₀p x.1]
      exact hp₀1 _ (hX x.2)⟩
  have hT := oddV_hyp hw hT₀.le (t := t) (fun x => by rw [htx x]; exact hX x.2)
    (by
      have hval : (t : X → ℝ) = Subtype.val := funext htx
      rw [hval]; exact hXc.isClosedEmbedding_subtypeVal.isProperMap) hmaj
  have hodd : RefOdd (lagPC (D.w : ℝ)) t (oddV (D.w : ℝ) t) (refMeasD D) L := by
    intro v j hj hvj
    have hmem : lagPC (D.w : ℝ) j ∈ OCall (D.w : ℝ) := Submodule.subset_span ⟨j, hj, rfl⟩
    have h := hLf _ hmem
    have hv : v = ⟨compT t (lagPC (D.w : ℝ) j), compT_mem_polyUnion _ hmem⟩ := Subtype.ext hvj
    rw [hv, h]
  have : LocallyCompactSpace X := hXc.locallyCompactSpace
  obtain ⟨μ, _, _, hrep, ε, hε, hexp⟩ := poly_compact_ref hT (refMeasD D) (refMeasD_Iio D)
    (integrable_exp_refD_pi D) L hLpos hodd
  have hmeas : Measurable (fun x : X => x.1) := measurable_subtype_coe
  set μ₁ : Measure ℝ := μ.map (fun x : X => x.1) with hμ₁
  have hμ₁X : μ₁ Xᶜ = 0 := by
    rw [hμ₁, Measure.map_apply hmeas hXc.measurableSet.compl]
    have hemp : (fun x : X => x.1) ⁻¹' Xᶜ = ∅ := by ext x; simp
    rw [hemp, measure_empty]
  have hμ₁T : μ₁ (Iio T₀) = 0 := by
    rw [hμ₁, Measure.map_apply hmeas measurableSet_Iio]
    have hemp : (fun x : X => x.1) ⁻¹' Iio T₀ = ∅ := by ext x; simp [not_lt.2 (hX x.2)]
    rw [hemp, measure_empty]
  have hμ₁0 : μ₁ (Iio 0) = 0 := measure_mono_null (Iio_subset_Iio hT₀.le) hμ₁T
  have hexp₁ : Integrable (fun s => Real.exp (ε * s)) μ₁ := by
    rw [hμ₁, integrable_map_measure (by fun_prop) hmeas.aemeasurable]
    refine hexp.congr (Eventually.of_forall fun x => ?_)
    simp [htx x]
  have hodd₁ : ∀ k, Odd k → ∫ s, lagP (D.w : ℝ) k s ∂μ₁ = ∫ s, lagP (D.w : ℝ) k s ∂refMeasD D := by
    intro k hk
    rw [hμ₁, integral_map hmeas.aemeasurable (continuous_lagP _ k).aestronglyMeasurable]
    have h1 := hrep ⟨pc (lagPC (D.w : ℝ)) k t, hT.pc_mem hk⟩
    rw [hodd ⟨pc (lagPC (D.w : ℝ)) k t, hT.pc_mem hk⟩ k hk rfl] at h1
    have h2 : ∫ x : X, lagP (D.w : ℝ) k x.1 ∂μ = ∫ x : X, (pc (lagPC (D.w : ℝ)) k t) x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by simp [htx x])
    rw [h2]; exact h1
  set ε' : ℝ := min ε π with hε'
  have hε'0 : 0 < ε' := lt_min hε Real.pi_pos
  obtain ⟨θ, hθ0, hθ1, hf, _, hcr⟩ := tilt_crossing hw hμ₁0 (refMeasD_Iio D) hε'0
    (integrable_exp_mono hμ₁0 hexp₁ (min_le_left _ _))
    (integrable_exp_refD D (c := ε') (by linarith only [min_le_right ε π, Real.pi_pos])) hodd₁
  set ν : Measure ℝ := expTilt μ₁ with hν
  have hνIio : ν (Iio 0) = 0 := expTilt_apply_eq_zero hμ₁0
  have hs0 := sTheta_pos hθ0 hθ1
  have hs1 : sTheta θ < 1 := by unfold sTheta; rw [div_lt_one (by linarith only [hθ0])]; linarith only [hθ0]
  have hcross : ∀ β, sTheta θ < β → β < 1 / sTheta θ →
      lapZ ν β + D.srcFun β = β ^ (-(D.w : ℝ)) * (lapZ ν (1 / β) + D.srcFun (1 / β)) := by
    intro β h1 h2
    have hβ0 : 0 < β := hs0.trans h1
    have hinv : sTheta θ < 1 / β := by
      rw [lt_div_iff₀ hβ0]
      have h2' := (lt_div_iff₀ hs0).1 h2
      linarith only [h2']
    have h := hcr β h1 h2
    rw [integral_xiW_lapZ (hf.mono hνIio h1.le) (hf.mono hνIio hinv.le),
      integral_xiW_expTilt_refD D hβ0] at h
    linarith only [h]
  obtain ⟨hall, hid⟩ := ds_cont (analyticOnNhd_srcFun_dom D) hνIio hs0 hs1 hf hcross
  refine ⟨⟨ν, hνIio, fun {β} hβ => ?_, fun {β} hβ => ?_⟩, ?_⟩
  · exact (hall β hβ).integrableOn
  · have hrestr : ν.restrict (Ici 0) = ν := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have h : ∀ᵐ t ∂ν, t ∉ Iio 0 := measure_eq_zero_iff_ae_notMem.1 hνIio
      filter_upwards [h] with t ht using not_lt.1 ht
    rw [hrestr, ← integral_xiW_expTilt_refD' D β]
    show ∫ t, xiW (D.w : ℝ) β t ∂ν = _
    rw [integral_xiW_lapZ (hall β hβ) (hall (1 / β) (by positivity)), integral_xiW_expTilt_refD D hβ]
    have h := hid β hβ
    linarith only [h]
  · show ν Xᶜ = 0
    exact expTilt_apply_eq_zero hμ₁X

/-- **Theorem LP (`ds:LP`(i))** for every general dominated source `D : DominatedSource`
(`(H_{w, λ})` of `dual_spectrum.tex`): for a closed `X ⊆ [T₀, ∞)` with `T₀ > 0`, no finite
odd-Laguerre test `g = e^{-2πt} p` (`p ∈ ⋃ O_N`) is nonnegative on `X` with `g_vac > 0` if and
only if there is a crossing measure carried by `X`. -/
theorem ds_LP_i_dom (D : DominatedSource) {T₀ : ℝ} (hT₀ : 0 < T₀) {X : Set ℝ}
    (hXc : IsClosed X) (hX : X ⊆ Ici T₀) :
    (∀ N p, ¬ OddFeasibleD D N X p) ↔ ∃ meas : D.CrossingMeasure, meas.ν Xᶜ = 0 :=
  ⟨exists_crossingMeasure_of_not_oddFeasibleD D hT₀ hXc hX,
    fun ⟨meas, hν⟩ N p => not_oddFeasibleD_of_crossingMeasure D meas hν N p⟩

/-- **Theorem LP (`ds:LP`(i), `(b) ⇒ (a)`)** for every general dominated source `D : DominatedSource`
and every subset `X ⊆ ℝ`. -/
theorem ds_LP_b_imp_a_dom (D : DominatedSource) (meas : D.CrossingMeasure) {X : Set ℝ}
    (hν : meas.ν Xᶜ = 0) : ∀ N p, ¬ OddFeasibleD D N X p :=
  fun N p => not_oddFeasibleD_of_crossingMeasure D meas hν N p

/-- info: 'FormalResearch.ModularBootstrap.LP.analyticOnNhd_srcFun_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.analyticOnNhd_srcFun_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_i_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_i_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_b_imp_a_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_b_imp_a_dom

end FormalResearch.ModularBootstrap.LP
