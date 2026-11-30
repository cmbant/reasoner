module

public import FormalResearch.ModularBootstrap.Integrality.HBReservePLimit
public import FormalResearch.ModularBootstrap.Integrality.ReserveVarSource

/-!
# Pairing a test with a crossing measure on a Cardy window (`int:hb-reserve`, terminal atom and shell)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), proofs of (a) and of the matching upper bound. For a crossing
measure `ν` of a `CommonSource` with Cardy-normalised window measure `μ_ν = spectralMeasureSrc` (`pmix:win-meas`),
`(1/2π) ∫ g dν` is `∫ g V J` against `μ_ν`; the pairing inequality `pmix:crossing`(a)(1) then turns a pointwise
bound `g ≥ K w` on a Cardy window `A` (`w = spectralWeightSrc`) into a bound `K μ_ν(A) ≤ -g_vac`, and a pointwise
bound `g ≥ -K w` on the shell into the upper bound on the reserve.

* `spectralMeasureSrc_apply`: `μ_ν(A) = ∫⁻_{W_A} w dν`, `W_A = {t > 0 | u(t) ∈ A}`.
* `hb_pair_lower`: `K μ_ν(A) ≤ -g_vac` from `g ≥ K w` on the part of `[τ, ∞)` in `A`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight

/-- `μ_ν(A) = ∫⁻_{W_A} w dν` with `W_A = {t > 0 | u(t) ∈ A}`. -/
lemma spectralMeasureSrc_apply (src : ShiftSource) (c : ℝ) (ν : Measure ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    spectralMeasureSrc src c ν A =
      ∫⁻ t in (uAiry c ⁻¹' A) ∩ Ioi 0, ENNReal.ofReal (spectralWeightSrc src c t) ∂ν := by
  unfold spectralMeasureSrc
  rw [Measure.map_apply (continuous_uAiry c).measurable hA,
    withDensity_apply _ ((continuous_uAiry c).measurable hA), Measure.restrict_restrict
      ((continuous_uAiry c).measurable hA)]
  rfl

/-- The set `{t > 0 | u(t) ∈ A}` is measurable. -/
lemma measurableSet_window (c : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet ((uAiry c ⁻¹' A) ∩ Ioi 0) :=
  ((continuous_uAiry c).measurable hA).inter measurableSet_Ioi

/-- **Pairing, lower bound on a window** (`pmix:crossing`(a)(1)): if `g ≥ K w` on the part of `[τ, ∞)`
whose Airy coordinate lies in `A`, `g ≥ 0` on the support `F ∪ [τ, ∞)` of `ν`, and `F` avoids the window,
then `K μ_ν(A) ≤ -g_vac`. -/
lemma hb_pair_lower (C : CommonSource) {c : ℝ} (hc : 0 < c) (hc12 : 12 * C.a₀ ≤ c)
    (meas : SourceCrossingMeasure C.src (c / 12)) {F : Set ℝ} {τ : ℝ}
    (hsupp : meas.ν (F ∪ Ici τ)ᶜ = 0) {g : ℝ → ℝ} (hg : TestClass C.src (c / 12) g)
    (hgnn : ∀ t ∈ F ∪ Ici τ, 0 ≤ g t) (hterm : ∃ T : ℝ, ∀ t, T ≤ t → 0  ≤ g t)
    {A : Set ℝ} (hA : MeasurableSet A) {K : ℝ}
    (hF : ∀ z ∈ F, uAiry c z ∉ A)
    (hwin : ∀ t, τ ≤ t → 0 < t → uAiry c t ∈ A → K * spectralWeightSrc C.src c t ≤ g t)
    (hfin : spectralMeasureSrc C.src c meas.ν A < ⊤) :
    K * (spectralMeasureSrc C.src c meas.ν A).toReal ≤ -C.src.gVac (c / 12) g := by
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  obtain ⟨hint, hle⟩ := (pmix_crossing_a hAt meas hg).1 hterm
  have hae : ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici τ :=
    (measure_eq_zero_iff_ae_notMem.1 hsupp).mono fun t ht => not_not.1 ht
  have hnn : 0 ≤ᵐ[meas.ν] g := hae.mono fun t ht => hgnn t ht
  set W := (uAiry c ⁻¹' A) ∩ Ioi 0 with hW
  have hWm : MeasurableSet W := measurableSet_window c hA
  have hμ := spectralMeasureSrc_apply C.src c meas.ν hA
  rw [← hW] at hμ
  have hsw_nn : ∀ t ∈ W, 0 ≤ spectralWeightSrc C.src c t := fun t ht =>
    (spectralWeightSrc_pos hc hc12 ht.2).le
  have hsw_meas : Measurable (spectralWeightSrc C.src c) := measurable_spectralWeightSrc C.src c
  have hsw_nn_ae : 0 ≤ᵐ[meas.ν.restrict W] spectralWeightSrc C.src c :=
    ae_restrict_of_forall_mem hWm hsw_nn
  have hsw_int : Integrable (spectralWeightSrc C.src c) (meas.ν.restrict W) := by
    refine ⟨hsw_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hsw_nn_ae]
    rw [hμ] at hfin
    exact hfin
  have hsw_eq : ∫ t in W, spectralWeightSrc C.src c t ∂meas.ν =
      (spectralMeasureSrc C.src c meas.ν A).toReal := by
    rw [hμ, integral_eq_lintegral_of_nonneg_ae hsw_nn_ae hsw_meas.aestronglyMeasurable]
  -- the pointwise comparison on the window
  have hcmp : ∀ᵐ t ∂(meas.ν.restrict W), K * spectralWeightSrc C.src c t ≤ g t := by
    refine (ae_restrict_iff' hWm).2 ?_
    filter_upwards [hae] with t ht htW
    rcases ht with ht | ht
    · exact absurd htW.1 (hF t ht)
    · exact hwin t ht htW.2 htW.1
  have h1 : ∫ t in W, K * spectralWeightSrc C.src c t ∂meas.ν ≤ ∫ t in W, g t ∂meas.ν :=
    integral_mono_ae (hsw_int.const_mul K) hint.integrableOn hcmp
  have h2 : ∫ t in W, g t ∂meas.ν ≤ ∫ t, g t ∂meas.ν := setIntegral_le_integral hint hnn
  rw [integral_const_mul, hsw_eq] at h1
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_pair_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_pair_lower


/-- **`g` in terms of the transported density** (source analogue of `gs_div_two_pi_eq_jacRatio`): for `t > 0`
in the chart disc, `g(t) = 2π M[g] · w(t) · jacRatio(c, t) · Re Ψ̃(u_T(t))`. -/
lemma src_g_eq_jac (C : CommonSource) {c t : ℝ} (hc : 0 < c) (hc12 : 12 * C.a₀ ≤ c)
    {g : ℝ → ℝ} (hg : TestClass C.src (c / 12) g) (hM : 0 < C.src.cardyNorm (c / 12) g)
    (ht : 0 < t) (hu_vac : |chartUT c t| ≤ virasoroAC c ^ 2)
    (hΔ : virasoroDeltaChart c (chartUT c t) = t) :
    g t = 2 * Real.pi * C.src.cardyNorm (c / 12) g *
      (spectralWeightSrc C.src c t * jacRatio c t *
        (psiTildeSrc C.src c g (chartUT c t : ℂ)).re) := by
  obtain ⟨_, _, hder⟩ := virasoroDeltaChart_deriv_abs_bounds
  have hder_pos : 0 < -deriv (virasoroDeltaChart c) (chartUT c t) :=
    lt_of_lt_of_le (mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc _)) (hder hc hu_vac).1
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  have hV_pos : 0 < C.src.cardyV (c / 12) t := hAt.pos_V ht
  have hJ_pos : 0 < jAiry c t := jAiry_pos hc ht
  rw [psiTildeSrc_re_ofReal C.src hc hg hu_vac, hΔ]
  unfold spectralWeightSrc jacRatio
  field_simp [neg_ne_zero.mp hder_pos.ne', hV_pos.ne', hJ_pos.ne', hM.ne', Real.pi_ne_zero]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.src_g_eq_jac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_g_eq_jac

end FormalResearch.ModularBootstrap.Integrality
