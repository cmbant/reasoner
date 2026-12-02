module

public import FormalResearch.ModularBootstrap.SlitStrip.EntropyAndDeficit
public import FormalResearch.Complex.HardyPoint

/-!
# The Poisson representation of a bounded holomorphic function on the upper half-plane

Generic complex analysis (no CFT content).  `halfPlane_poisson_repr`: if `G` is holomorphic on
`{0 < Im z}`, continuous on its closure and bounded there, then for every `z₀` with `0 < Im z₀`
`G z₀ = ∫ t : ℝ, P_{z₀}(t) G(t)` with `P_{z₀} = poissonKernel (Re z₀) (Im z₀)` the Poisson kernel of
`SlitStrip/EntropyAndDeficit`.  Taking real parts gives the Poisson formula for the bounded harmonic
function `Re G`.

Proof.  The divided difference `K z = (G z - G z₀) / ((z - z₀)(z - conj z₀))` is holomorphic on the
half-plane (`dslope`), continuous on the closure, bounded, and on the real line
`|K t| ≤ 2 C / ((t - x₀)² + y₀²)` is integrable; `hardy_integral_zero` gives `∫ K = 0`, and
`1/((t - z₀)(t - conj z₀)) = (π / y₀) P_{z₀}(t)` with `∫ P = 1` (`integral_poissonKernel`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.PoissonJensen

open FormalResearch.ModularBootstrap FormalResearch.Hardy

/-- The divided difference `((G z - G z₀)/(z - z₀)) / (z - conj z₀)`. -/
noncomputable def poissonDiv (G : ℂ → ℂ) (z₀ z : ℂ) : ℂ :=
  dslope G z₀ z / (z - starRingEnd ℂ z₀)

lemma sub_conj_ne_zero {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz : 0 ≤ z.im) : z - starRingEnd ℂ z₀ ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma closure_upper : closure {z : ℂ | 0 < z.im} = {z : ℂ | 0 ≤ z.im} := closure_setOfPred_lt_im 0

lemma dslope_continuousOn {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G {z : ℂ | 0 < z.im}) {z₀ : ℂ}
    (hz₀ : 0 < z₀.im) : ContinuousOn (dslope G z₀) {z : ℂ | 0 ≤ z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : {z : ℂ | 0 < z.im} ∈ 𝓝 z₀ := hopen.mem_nhds hz₀
  intro z hz
  by_cases hzz : z = z₀
  · subst hzz
    exact (continuousAt_dslope_same.mpr (hG.differentiableOn.differentiableAt hmem)).continuousWithinAt
  · refine (continuousWithinAt_dslope_of_ne hzz).mpr ?_
    have := hG.continuousOn z (by rw [closure_upper]; exact hz)
    rwa [closure_upper] at this

lemma poissonDiv_diffContOnCl {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G {z : ℂ | 0 < z.im}) {z₀ : ℂ}
    (hz₀ : 0 < z₀.im) : DiffContOnCl ℂ (poissonDiv G z₀) {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : {z : ℂ | 0 < z.im} ∈ 𝓝 z₀ := hopen.mem_nhds hz₀
  have hd : DifferentiableOn ℂ (dslope G z₀) {z : ℂ | 0 < z.im} :=
    (differentiableOn_dslope hmem).mpr hG.differentiableOn
  refine ⟨?_, ?_⟩
  · exact hd.div (differentiableOn_id.sub_const _) (fun z hz => sub_conj_ne_zero hz₀ (le_of_lt hz))
  · rw [closure_upper]
    exact (dslope_continuousOn hG hz₀).div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_conj_ne_zero hz₀ hz)


lemma poissonDiv_real {G : ℂ → ℂ} {z₀ : ℂ} (hz₀ : 0 < z₀.im) (t : ℝ) :
    poissonDiv G z₀ t =
      ((π / z₀.im : ℝ) : ℂ) * (poissonKernel z₀.re z₀.im t : ℂ) * (G t - G z₀) := by
  have hne : (t : ℂ) ≠ z₀ := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((t : ℂ) - z₀) * ((t : ℂ) - starRingEnd ℂ z₀) = (((t - z₀.re) ^ 2 + z₀.im ^ 2 : ℝ) : ℂ) := by
    have : ((t : ℂ) - z₀) * ((t : ℂ) - starRingEnd ℂ z₀) =
        (t : ℂ) ^ 2 - t * (z₀ + starRingEnd ℂ z₀) + z₀ * starRingEnd ℂ z₀ := by ring
    rw [this, Complex.add_conj, Complex.mul_conj, Complex.normSq_apply]
    push_cast; ring
  have hpos : (0 : ℝ) < (t - z₀.re) ^ 2 + z₀.im ^ 2 := by positivity
  have hposC : (((t - z₀.re) ^ 2 + z₀.im ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold poissonDiv poissonKernel
  rw [dslope_of_ne _ hne, slope_def_field, div_div, h2]
  have hy : (z₀.im : ℂ) ≠ 0 := by exact_mod_cast hz₀.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  push_cast at hposC
  field_simp

lemma poissonDiv_bound {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G {z : ℂ | 0 < z.im}) {C : ℝ}
    (hC : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ C) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖poissonDiv G z₀ z‖ ≤ B := by
  have hcomp : IsCompact (Metric.closedBall z₀ 1 ∩ {z : ℂ | 0 ≤ z.im}) :=
    (isCompact_closedBall z₀ 1).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    ((dslope_continuousOn hG hz₀).mono inter_subset_right)
  refine ⟨max B (2 * C) / z₀.im, fun z hz => ?_⟩
  have hden : z₀.im ≤ ‖z - starRingEnd ℂ z₀‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp; rw [abs_of_nonneg (by linarith)]; linarith
  have hnum : ‖dslope G z₀ z‖ ≤ max B (2 * C) := by
    by_cases hball : z ∈ Metric.closedBall z₀ 1
    · exact (hB z ⟨hball, hz⟩).trans (le_max_left _ _)
    · have hz1 : 1 < ‖z - z₀‖ := by
        rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hball; exact hball
      have hne : z ≠ z₀ := by rintro rfl; simp at hz1; linarith
      rw [dslope_of_ne _ hne, slope_def_field, norm_div]
      have h1 : ‖G z - G z₀‖ ≤ 2 * C := by
        have := hC z hz; have := hC z₀ hz₀.le
        calc ‖G z - G z₀‖ ≤ ‖G z‖ + ‖G z₀‖ := norm_sub_le _ _
          _ ≤ 2 * C := by linarith
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ 2 * C := le_trans (norm_nonneg _) h1
      nlinarith
  unfold poissonDiv
  rw [norm_div]
  have hBnn : 0 ≤ max B (2 * C) := le_trans (norm_nonneg _) hnum
  calc ‖dslope G z₀ z‖ / ‖z - starRingEnd ℂ z₀‖ ≤ max B (2 * C) / ‖z - starRingEnd ℂ z₀‖ := by
        gcongr
    _ ≤ max B (2 * C) / z₀.im := by gcongr

lemma poisson_integrable {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G {z : ℂ | 0 < z.im}) {C : ℝ}
    (hC : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ C) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    Integrable (fun t : ℝ => (poissonKernel z₀.re z₀.im t : ℂ) * G t) := by
  have hpkint := integrable_poissonKernel z₀.re hz₀
  have hGc : Continuous (fun t : ℝ => G t) := by
    have := hG.continuousOn
    rw [closure_upper] at this
    exact this.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  refine Integrable.mono' (hpkint.mul_const C) ?_ (Eventually.of_forall fun t => ?_)
  · exact (Complex.continuous_ofReal.comp (continuous_poissonKernel _ hz₀)).aestronglyMeasurable.mul
      hGc.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hz₀.le t)]
    exact mul_le_mul_of_nonneg_left (hC _ (by simp)) (poissonKernel_nonneg hz₀.le t)

/-- **Poisson representation on the upper half-plane.**  `G` holomorphic on `{0 < Im z}`, continuous
on the closure and bounded there: `G z₀ = ∫ P_{z₀}(t) G(t) dt` for every `Im z₀ > 0`. -/
theorem halfPlane_poisson_repr {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G {z : ℂ | 0 < z.im}) {C : ℝ}
    (hC : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ C) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    G z₀ = ∫ t : ℝ, (poissonKernel z₀.re z₀.im t : ℂ) * G t := by
  have hpkint := integrable_poissonKernel z₀.re hz₀
  have hint1 := poisson_integrable hG hC hz₀
  have hint2 : Integrable (fun t : ℝ => (poissonKernel z₀.re z₀.im t : ℂ) * G z₀) := by
    have := hpkint.ofReal (𝕜 := ℂ)
    exact this.mul_const _
  have hintK : Integrable (fun t : ℝ => poissonDiv G z₀ t) := by
    have : (fun t : ℝ => poissonDiv G z₀ t) =
        fun t => ((π / z₀.im : ℝ) : ℂ) * ((poissonKernel z₀.re z₀.im t : ℂ) * G t -
          (poissonKernel z₀.re z₀.im t : ℂ) * G z₀) := by
      ext t; rw [poissonDiv_real hz₀]; ring
    rw [this]
    exact (hint1.sub hint2).const_mul _
  obtain ⟨B, hB⟩ := poissonDiv_bound hG hC hz₀
  have h0 := hardy_integral_zero (poissonDiv_diffContOnCl hG hz₀) (C := B) (m := 0)
    (fun z hz => by simpa using hB z hz) hintK
  have h1 : ∫ t : ℝ, poissonDiv G z₀ t =
      ((π / z₀.im : ℝ) : ℂ) * ((∫ t : ℝ, (poissonKernel z₀.re z₀.im t : ℂ) * G t) -
        ∫ t : ℝ, (poissonKernel z₀.re z₀.im t : ℂ) * G z₀) := by
    rw [← integral_sub hint1 hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [poissonDiv_real hz₀]; ring
  have h2 : ∫ t : ℝ, (poissonKernel z₀.re z₀.im t : ℂ) * G z₀ = G z₀ := by
    rw [integral_mul_const, integral_complex_ofReal, integral_poissonKernel _ hz₀]; simp
  rw [h1, h2] at h0
  have hne : ((π / z₀.im : ℝ) : ℂ) ≠ 0 := by
    have : (π / z₀.im : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hne
  · exact (sub_eq_zero.mp h).symm

/-- Real part: the Poisson formula for the bounded harmonic function `Re G`. -/
theorem halfPlane_poisson_re {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G {z : ℂ | 0 < z.im}) {C : ℝ}
    (hC : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ C) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    (G z₀).re = ∫ t : ℝ, poissonKernel z₀.re z₀.im t * (G t).re := by
  have h := congrArg Complex.re (halfPlane_poisson_repr hG hC hz₀)
  have h2 := integral_re (poisson_integrable hG hC hz₀)
  simp only [RCLike.re_to_complex] at h2
  rw [← h2] at h
  simpa [Complex.re_ofReal_mul] using h

/-- info: 'FormalResearch.ModularBootstrap.PoissonJensen.halfPlane_poisson_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.PoissonJensen.halfPlane_poisson_repr

/-- info: 'FormalResearch.ModularBootstrap.PoissonJensen.halfPlane_poisson_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.PoissonJensen.halfPlane_poisson_re

end FormalResearch.ModularBootstrap.PoissonJensen
