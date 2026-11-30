module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Pieces
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Contour

/-!
# Reality of the integrand on the axis `Re b = 0` below the branch point (`E3`)

Edge reflection `f(-v + i/2) = conj f(v + i/2)` extends by the identity theorem to the whole open strip
`|Im b - 1/2| < h` where `f` is analytic: `f(-conj z) = conj (f z)`.  On the axis `z = t i` this says `f(t i)` is real,
so the vertical piece of the dipped contour contributes only an imaginary number, which is killed by taking `2 Re`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

/-- Reflection principle for differentiability: `u ↦ conj (g (conj u))` (as in `UpperCfuAmplitude`). -/
lemma differentiableAt_conj_conj' {g : ℂ → ℂ} {u : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ u)) :
    DifferentiableAt ℂ (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) u := by
  have h := hg.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h
  have hc : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝[≠] u) (𝓝[≠] (starRingEnd ℂ u)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => hw (by simpa using congrArg (starRingEnd ℂ) h)
  have h2 := (Complex.continuous_conj.continuousAt.tendsto.comp (h.comp hc))
  refine (hasDerivAt_iff_tendsto_slope.mpr (h2.congr' ?_)).differentiableAt
  filter_upwards with w
  simp only [Function.comp, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

/-- Analytic continuation of edge reflection to the strip `|Im z - 1/2| < h`. -/
lemma reflect_strip {f : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ z : ℂ, |z.im - 1 / 2| < h → AnalyticAt ℂ f z)
    (hrefl : ∀ v : ℝ, f ((-v : ℂ) + Complex.I / 2) = starRingEnd ℂ (f ((v : ℂ) + Complex.I / 2))) :
    ∀ z : ℂ, |z.im - 1 / 2| < h → f (-(starRingEnd ℂ z)) = starRingEnd ℂ (f z) := by
  let D : Set ℂ := {z : ℂ | |z.im - 1 / 2| < h}
  have hDopen : IsOpen D :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hDconv : Convex ℝ D := by
    intro a ha b hb s t hs ht hst
    show |(s • a + t • b).im - 1 / 2| < h
    have ha' : |a.im - 1 / 2| < h := ha
    have hb' : |b.im - 1 / 2| < h := hb
    have him : (s • a + t • b).im - 1 / 2 = s * (a.im - 1 / 2) + t * (b.im - 1 / 2) := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have : s + t = 1 := hst
      nlinarith
    rw [him]
    rcases hs.eq_or_lt with hs0 | hs0
    · have : t = 1 := by linarith
      subst this; rw [← hs0]; simpa using hb'
    · calc |s * (a.im - 1 / 2) + t * (b.im - 1 / 2)|
          ≤ |s * (a.im - 1 / 2)| + |t * (b.im - 1 / 2)| := abs_add_le _ _
        _ = s * |a.im - 1 / 2| + t * |b.im - 1 / 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ < s * h + t * h := by
            have h1 : s * |a.im - 1 / 2| < s * h := mul_lt_mul_of_pos_left ha' hs0
            have h2 : t * |b.im - 1 / 2| ≤ t * h := mul_le_mul_of_nonneg_left hb'.le ht
            linarith
        _ = h := by rw [← add_mul, hst, one_mul]
  have hanalytic : AnalyticOnNhd ℂ f D := fun z hz => hf z hz
  let G : ℂ → ℂ := fun z => starRingEnd ℂ (f (-(starRingEnd ℂ z)))
  have hdiff : ∀ w : ℂ, |w.im - 1 / 2| < h → DifferentiableAt ℂ (fun v => f (-v)) (starRingEnd ℂ w) := by
    intro w hw
    have him : |(-(starRingEnd ℂ w)).im - 1 / 2| < h := by simpa using hw
    have hA : AnalyticAt ℂ f (-(starRingEnd ℂ w)) := hf _ him
    have h1 : DifferentiableAt ℂ (fun v : ℂ => -v) (starRingEnd ℂ w) := differentiableAt_id.neg
    exact DifferentiableAt.comp (starRingEnd ℂ w) (g := f) hA.differentiableAt h1
  have hG : AnalyticOnNhd ℂ G D :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      (differentiableAt_conj_conj' (g := fun v => f (-v)) (hdiff w hw)).differentiableWithinAt) hDopen
  have hI2 : (Complex.I / 2 : ℂ) ∈ D := by
    show |(Complex.I / 2 : ℂ).im - 1 / 2| < h
    simpa using hh
  have hfreq : ∃ᶠ z in 𝓝[≠] (Complex.I / 2 : ℂ), f z = G z := by
    have hT : Tendsto (fun t : ℝ => (t : ℂ) + Complex.I / 2) (𝓝[≠] 0) (𝓝[≠] (Complex.I / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => (t : ℂ) + Complex.I / 2 := by fun_prop
        exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.tendsto 0)
      · filter_upwards [self_mem_nhdsWithin] with t ht h
        exact ht (by simpa using h)
    refine hT.frequently (Eventually.frequently (Eventually.of_forall fun t => ?_))
    have h1 := hrefl t
    have e : -(starRingEnd ℂ ((t : ℂ) + Complex.I / 2)) = (-t : ℂ) + Complex.I / 2 := by
      rw [map_add, Complex.conj_ofReal, map_div₀, Complex.conj_I, map_ofNat]; ring
    simp only [G, e, h1, Complex.conj_conj]
  have heq := hanalytic.eqOn_of_preconnected_of_frequently_eq hG hDconv.isPreconnected hI2 hfreq
  intro z hz
  have := heq hz
  simp only [G] at this
  rw [this, Complex.conj_conj]

/-- On the axis the integrand is real. -/
lemma im_axis_eq_zero {f : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ z : ℂ, |z.im - 1 / 2| < h → AnalyticAt ℂ f z)
    (hrefl : ∀ v : ℝ, f ((-v : ℂ) + Complex.I / 2) = starRingEnd ℂ (f ((v : ℂ) + Complex.I / 2)))
    {t : ℝ} (ht : |t - 1 / 2| < h) : (f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im = 0 := by
  have hz : |(((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I).im - 1 / 2| < h := by simpa using ht
  have := reflect_strip hh hf hrefl _ hz
  have e : -(starRingEnd ℂ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [e] at this
  have := congrArg Complex.im this
  simp only [Complex.conj_im] at this
  linarith

/-- The vertical piece on the axis is purely imaginary, so has real part `0`. -/
lemma re_vert_axis {f : ℂ → ℂ} {h ud : ℝ} (hh : 0 < h) (hud : ud < h)
    (hf : ∀ z : ℂ, |z.im - 1 / 2| < h → AnalyticAt ℂ f z)
    (hrefl : ∀ v : ℝ, f ((-v : ℂ) + Complex.I / 2) = starRingEnd ℂ (f ((v : ℂ) + Complex.I / 2)))
    (hud0 : 0 ≤ ud) :
    (Complex.I * ∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = 0 := by
  have hreal : ∀ t ∈ uIcc (1 / 2 : ℝ) (1 / 2 + ud),
      f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        (((f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have him := im_axis_eq_zero hh hf hrefl (t := t) (by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact Complex.ext (by simp) (by simpa using him)
  have hint : ∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (((∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), (f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re : ℝ)) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr hreal
  rw [hint]
  simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.re_vert_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.re_vert_axis

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
