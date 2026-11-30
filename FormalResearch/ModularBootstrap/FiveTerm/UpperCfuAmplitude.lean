module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuRegulariser
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly
public import FormalResearch.ModularBootstrap.Upper.Hankel.EdgeRepresentation

/-!
# The reflected Region-I amplitude in the exact CFU chart

C11 (2), `cts:regI-vdC`, lines 966-975. The conjugated Hankel amplitude splits as
`(1 - (1-δ) ζ_D)^{-1/2} · Ĝ` with `Ĝ` holomorphic and bounded near `b = i/2`
(the smooth part of the stripped envelope, the comb remainder `e^F`, `e^{-3/2 φ_{ξ_*}}`
and the Hankel factor); the first factor is the regulariser of `UpperCfuRegulariser`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Hankel

/-- Reflection principle for differentiability: `u ↦ conj (g (conj u))`. -/
lemma differentiableAt_conj_conj {g : ℂ → ℂ} {u : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ u)) :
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

lemma differentiableOn_hankelEps : DifferentiableOn ℂ hankelEps {z : ℂ | 0 < z.im} := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => hankelR (-Complex.I * w)) z := by
    refine (differentiableOn_hankelR.differentiableAt ?_).comp z (by fun_prop)
    exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hz)
  unfold hankelEps
  exact ((h1.sub (differentiableAt_const _)).div_const _).differentiableWithinAt

/-- The Region-I amplitude whose conjugate enters the Hankel formula `upperCfu_hankel_of_edgeHyp`. -/
noncomputable def upperAmp (δ : ℝ) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  EeExt δ b * Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) *
    b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))

/-- The `δ`-independent smooth part of the stripped envelope together with the nominal comb phase. -/
noncomputable def ampFix (b : ℂ) : ℂ :=
  (1 + zetaD b ^ 2) ^ 2 / (R4cStrip b * Complex.exp (logGhatRefl b)) *
    Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b))

private lemma ball_half_subset_band {ρ : ℝ} (hρ : ρ ≤ 1 / 32) :
    closedBall (Complex.I / 2) ρ ⊆ bandUpper (1 / 8) := by
  intro b hb
  have h1 : ‖b - Complex.I / 2‖ ≤ ρ := by simpa [dist_eq_norm] using hb
  have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
  have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
  rw [h3] at h2
  change |b.im - 1 / 2| < 1 / 8
  linarith

private lemma band_subset_imStrip' : bandUpper (1 / 8) ⊆ imStrip := fun b hb => by
  have := abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma ampFix_eq (δ : ℝ) (b : ℂ) :
    ampFix b = EsmExt δ b * Complex.exp (DeltaPhi δ b) * Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b)) := by
  unfold ampFix EsmExt
  have : Complex.exp (-DeltaPhi δ b) * Complex.exp (DeltaPhi δ b) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-((1 + zetaD b ^ 2) ^ 2 / (R4cStrip b * Complex.exp (logGhatRefl b)) *
    Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b)))) * this

lemma differentiableOn_ampFix : DifferentiableOn ℂ ampFix (bandUpper (1 / 8)) := by
  have hδ0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hδ1 : (1 / 20 : ℝ) < 1 / 4 := by norm_num
  have h1 := differentiableOn_EsmExt hδ0 hδ1
  have h2 := (differentiableOn_DeltaPhi_imStrip hδ0 hδ1).mono band_subset_imStrip'
  have h3 : DifferentiableOn ℂ (fun b => phiY xiStar b) (bandUpper (1 / 8)) := fun b hb =>
    (hasDerivAt_phiY (band_subset_imStrip' hb)).differentiableAt.differentiableWithinAt
  refine DifferentiableOn.congr ((h1.mul h2.cexp).mul ((differentiableOn_const _).mul h3).neg.cexp)
    fun b _ => ampFix_eq (1 / 20) b

lemma exists_ampFix_bound : ∃ M : ℝ, ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M :=
  (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (differentiableOn_ampFix.continuousOn.mono (ball_half_subset_band le_rfl))

/-- Factorisation of the amplitude: regulariser times a smooth factor. -/
lemma upperAmp_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (F : ℂ → ℂ) (k : ℝ) {b : ℂ}
    (hb : b ∈ bandUpper (1 / 16)) (hlt : b.im < 1 / 2 + etaDelta δ) :
    upperAmp δ F k b = (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) *
      (ampFix b * Complex.exp (F b) * b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))) := by
  obtain ⟨_, _, hfac⟩ := EeExt_factor_EsmExt hδ0 hδ1
  unfold upperAmp
  rw [hfac b hb hlt, ampFix_eq δ b]
  have e : DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b =
      DeltaPhi δ b + (-((3 / 2 : ℂ) * phiY xiStar b)) + F b := by ring
  rw [e, Complex.exp_add, Complex.exp_add]
  ring

end FormalResearch.ModularBootstrap.FiveTerm
