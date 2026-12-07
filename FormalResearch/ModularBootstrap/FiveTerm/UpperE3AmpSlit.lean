module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3AmpBase

/-!
# The slit factor `g = (1 - (1-δ) ζ_D)^{-1/2}` as a `LocalAmp` (`E3`, `cts:SDV-upper`)

Cauchy bounds `‖ζ_D'‖ ≤ 384`, `‖ζ_D''‖ ≤ 49152` on `|Im b - 1/2| ≤ 1/16` (from `‖ζ_D‖ ≤ 3` on `|Im b - 1/2| < 3/32`), and
on any set `S` on which `‖1 - a ζ_D‖ ≥ c > 0` and `1 - a ζ_D ∈ slitPlane`: `LocalAmp S M_g M_g' g`,
`M_g = (a/2)·384/c`, `M_g' = (a/2)(49152/c + a·384²/c²)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- One Cauchy step. -/
lemma cauchy1 {f : ℂ → ℂ} {U : Set ℂ} (_hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {b : ℂ} {ρ B : ℝ}
    (hρ : 0 < ρ) (hball : closedBall b ρ ⊆ U) (hB : ∀ z ∈ closedBall b ρ, ‖f z‖ ≤ B) :
    ‖deriv f b‖ ≤ B / ρ := by
  have hd : DiffContOnCl ℂ f (ball b ρ) :=
    (hf.mono (closure_ball_subset_closedBall.trans hball)).diffContOnCl
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd (fun z hz => hB z (sphere_subset_closedBall hz))

/-- Two Cauchy steps. -/
lemma cauchy2 {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {b : ℂ} {ρ B : ℝ}
    (hρ : 0 < ρ) (hball : closedBall b (2 * ρ) ⊆ U) (hB : ∀ z ∈ closedBall b (2 * ρ), ‖f z‖ ≤ B) :
    ‖deriv f b‖ ≤ B / ρ ∧ ‖deriv (deriv f) b‖ ≤ B / ρ / ρ := by
  have hsub : ∀ z ∈ closedBall b ρ, closedBall z ρ ⊆ closedBall b (2 * ρ) := fun z hz w hw => by
    rw [mem_closedBall, dist_eq_norm] at *
    have : ‖w - b‖ ≤ ‖w - z‖ + ‖z - b‖ := by
      have := norm_add_le (w - z) (z - b)
      rwa [show w - z + (z - b) = w - b by ring] at this
    have hz' : ‖z - b‖ ≤ ρ := by simpa [dist_eq_norm] using hz
    linarith
  have h1 : ∀ z ∈ closedBall b ρ, ‖deriv f z‖ ≤ B / ρ := fun z hz =>
    cauchy1 hU hf hρ ((hsub z hz).trans hball) (fun w hw => hB w (hsub z hz hw))
  refine ⟨h1 b (mem_closedBall_self hρ.le), ?_⟩
  exact cauchy1 hU (hf.deriv hU) hρ ((closedBall_subset_closedBall (by linarith)).trans hball) h1

/-- Cauchy bounds for `ζ_D`. -/
lemma zetaD_deriv_bounds {b : ℂ} (hb : |b.im - 1 / 2| ≤ 1 / 16) :
    ‖deriv zetaD b‖ ≤ 3 / (1 / 128) ∧ ‖deriv (deriv zetaD) b‖ ≤ 3 / (1 / 128) / (1 / 128) := by
  have hU : IsOpen (bandUpper (3 / 32)) := isOpen_bandUpper _
  have hdiff : DifferentiableOn ℂ zetaD (bandUpper (3 / 32)) :=
    differentiableOn_zetaD_imStrip.mono fun z hz =>
      mem_imStrip_of_abs_le (ε := 3 / 32) (by norm_num) (le_of_lt hz)
  have hmem : ∀ z ∈ closedBall b (2 * (1 / 128)), z ∈ bandUpper (3 / 32) := fun z hz => by
    have h1 : ‖z - b‖ ≤ 2 * (1 / 128) := by simpa [dist_eq_norm] using hz
    have h2 : |z.im - b.im| ≤ 2 * (1 / 128) := by
      have := Complex.abs_im_le_norm (z - b)
      rw [Complex.sub_im] at this
      exact this.trans h1
    show |z.im - 1 / 2| < 3 / 32
    have h3 := abs_le.mp h2
    have h4 := abs_le.mp hb
    rw [abs_lt]; constructor <;> linarith
  exact cauchy2 hU hdiff (by norm_num) hmem (fun z hz => norm_zetaD_le_three (hmem z hz))

/-- The slit factor. -/
noncomputable def gSlit (a : ℝ) (b : ℂ) : ℂ := (1 - (a : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ))

lemma norm_gSlit {a : ℝ} {b : ℂ} (_h : 1 - (a : ℂ) * zetaD b ≠ 0) :
    ‖gSlit a b‖ = ‖1 - (a : ℂ) * zetaD b‖ ^ (-(1 / 2 : ℝ)) := by
  unfold gSlit
  have := norm_cpow_real (1 - (a : ℂ) * zetaD b) (-(1 / 2 : ℝ))
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
  exact this

lemma norm_gSlit_le {a c : ℝ} {b : ℂ} (hc : 0 < c) (h : c ≤ ‖1 - (a : ℂ) * zetaD b‖) :
    ‖gSlit a b‖ ≤ c ^ (-(1 / 2 : ℝ)) := by
  have hne : 1 - (a : ℂ) * zetaD b ≠ 0 := norm_pos_iff.mp (hc.trans_le h)
  rw [norm_gSlit hne]
  exact Real.rpow_le_rpow_of_nonpos hc h (by norm_num)

lemma analyticAt_gSlit {a : ℝ} {b : ℂ} (hb : b ∈ imStrip) (hs : 1 - (a : ℂ) * zetaD b ∈ Complex.slitPlane) :
    AnalyticAt ℂ (gSlit a) b := by
  have hz : AnalyticAt ℂ zetaD b :=
    differentiableOn_zetaD_imStrip.analyticAt (isOpen_imStrip.mem_nhds hb)
  exact (analyticAt_const.sub (analyticAt_const.mul hz)).cpow analyticAt_const hs

lemma gSlit_ne_zero {a : ℝ} {b : ℂ} (hs : 1 - (a : ℂ) * zetaD b ∈ Complex.slitPlane) :
    gSlit a b ≠ 0 := by
  unfold gSlit
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs)]
  exact Complex.exp_ne_zero _

/-- Log-derivative of the slit factor. -/
lemma logDeriv_gSlit {a : ℝ} {b : ℂ} (hb : b ∈ imStrip) (hs : 1 - (a : ℂ) * zetaD b ∈ Complex.slitPlane) :
    deriv (gSlit a) b / gSlit a b = (a / 2 : ℂ) * deriv zetaD b / (1 - (a : ℂ) * zetaD b) := by
  have hz : HasDerivAt zetaD (deriv zetaD b) b :=
    (differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hb)).hasDerivAt
  have hG : HasDerivAt (fun w => 1 - (a : ℂ) * zetaD w) (-((a : ℂ) * deriv zetaD b)) b := by
    simpa using (hz.const_mul (a : ℂ)).const_sub 1
  have hg := hG.cpow_const (c := -(1 / 2 : ℂ)) hs
  have hG0 : 1 - (a : ℂ) * zetaD b ≠ 0 := Complex.slitPlane_ne_zero hs
  have hg0 := gSlit_ne_zero hs
  change HasDerivAt (gSlit a) _ b at hg
  rw [hg.deriv]
  have e : (1 - (a : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ) - 1) =
      gSlit a b / (1 - (a : ℂ) * zetaD b) := by
    unfold gSlit
    rw [Complex.cpow_sub _ _ hG0, Complex.cpow_one]
  rw [e]
  field_simp

lemma analyticOnNhd_zetaD : AnalyticOnNhd ℂ zetaD imStrip :=
  differentiableOn_zetaD_imStrip.analyticOnNhd isOpen_imStrip

/-- **`LocalAmp` of the slit factor** on a set where `‖1 - a ζ_D‖ ≥ c` and `1 - a ζ_D` is in the slit plane. -/
theorem localAmp_gSlit {a c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c) {S : Set ℂ}
    (hS : ∀ b ∈ S, |b.im - 1 / 2| ≤ 1 / 16) (hG : ∀ b ∈ S, c ≤ ‖1 - (a : ℂ) * zetaD b‖)
    (hsl : ∀ b ∈ S, 1 - (a : ℂ) * zetaD b ∈ Complex.slitPlane) :
    LocalAmp S (1 / 2 * (3 / (1 / 128)) / c)
      (1 / 2 * ((3 / (1 / 128) / (1 / 128)) / c + (3 / (1 / 128)) ^ 2 / c ^ 2)) (gSlit a) := by
  have himS : ∀ b ∈ S, b ∈ imStrip := fun b hb => mem_imStrip_of_abs_le (ε := 1 / 16) (by norm_num) (hS b hb)
  have hGne : ∀ b ∈ S, 1 - (a : ℂ) * zetaD b ≠ 0 := fun b hb => Complex.slitPlane_ne_zero (hsl b hb)
  have hB1 : ∀ b ∈ S, ‖(a / 2 : ℂ) * deriv zetaD b / (1 - (a : ℂ) * zetaD b)‖ ≤
      1 / 2 * (3 / (1 / 128)) / c := by
    intro b hb
    have h1 := (zetaD_deriv_bounds (hS b hb)).1
    rw [norm_div, norm_mul]
    have : ‖(a / 2 : ℂ)‖ = a / 2 := by
      rw [show (a / 2 : ℂ) = ((a / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [this, div_le_div_iff₀ (norm_pos_iff.mpr (hGne b hb)) hc]
    have h2 := hG b hb
    have h3 : 0 ≤ ‖deriv zetaD b‖ := norm_nonneg _
    have h4 : 0 ≤ ‖1 - (a : ℂ) * zetaD b‖ := norm_nonneg _
    nlinarith [mul_le_mul h1 h2 hc.le (by positivity), mul_nonneg ha h3]
  refine ⟨fun b hb => analyticAt_gSlit (himS b hb) (hsl b hb), fun b hb => gSlit_ne_zero (hsl b hb),
    fun b hb => ?_, fun b hb => ?_⟩
  · rw [logDeriv_gSlit (himS b hb) (hsl b hb)]; exact hB1 b hb
  · have hev : (fun z => deriv (gSlit a) z / gSlit a z) =ᶠ[𝓝 b]
        (fun z => (a / 2 : ℂ) * deriv zetaD z / (1 - (a : ℂ) * zetaD z)) := by
      have hcont : ContinuousAt (fun z => 1 - (a : ℂ) * zetaD z) b :=
        (analyticAt_const.sub (analyticAt_const.mul (analyticOnNhd_zetaD b (himS b hb)))).continuousAt
      filter_upwards [isOpen_imStrip.mem_nhds (himS b hb),
        hcont.eventually (Complex.isOpen_slitPlane.mem_nhds (hsl b hb))] with z hz1 hz2
      exact logDeriv_gSlit hz1 hz2
    rw [hev.deriv_eq]
    have hz : HasDerivAt zetaD (deriv zetaD b) b :=
      (differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds (himS b hb))).hasDerivAt
    have hz' : HasDerivAt (deriv zetaD) (deriv (deriv zetaD) b) b :=
      ((analyticOnNhd_zetaD.deriv b (himS b hb)).differentiableAt).hasDerivAt
    have hGd : HasDerivAt (fun w => 1 - (a : ℂ) * zetaD w) (-((a : ℂ) * deriv zetaD b)) b := by
      simpa using (hz.const_mul (a : ℂ)).const_sub 1
    have hq : HasDerivAt (fun z => (a / 2 : ℂ) * deriv zetaD z / (1 - (a : ℂ) * zetaD z))
        (((a / 2 : ℂ) * deriv (deriv zetaD) b * (1 - (a : ℂ) * zetaD b) -
          (a / 2 : ℂ) * deriv zetaD b * -((a : ℂ) * deriv zetaD b)) / (1 - (a : ℂ) * zetaD b) ^ 2) b :=
      (hz'.const_mul (a / 2 : ℂ)).div hGd (hGne b hb)
    rw [hq.deriv]
    have hb1 := zetaD_deriv_bounds (hS b hb)
    have hcb := hG b hb
    have hGne' := hGne b hb
    set G := 1 - (a : ℂ) * zetaD b with hGdef
    have e : ((a / 2 : ℂ) * deriv (deriv zetaD) b * G - (a / 2 : ℂ) * deriv zetaD b * -((a : ℂ) * deriv zetaD b)) / G ^ 2 =
        (a / 2 : ℂ) * (deriv (deriv zetaD) b / G) + (a / 2 : ℂ) * (a : ℂ) * (deriv zetaD b / G) ^ 2 := by
      field_simp
      ring
    rw [e]
    have hna : ‖(a / 2 : ℂ)‖ = a / 2 := by
      rw [show (a / 2 : ℂ) = ((a / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have hna' : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    have hGpos : 0 < ‖G‖ := norm_pos_iff.mpr hGne'
    have q2 : ‖deriv (deriv zetaD) b / G‖ ≤ (3 / (1 / 128) / (1 / 128)) / c := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hb1.2 hc hcb
    have q1 : ‖deriv zetaD b / G‖ ≤ (3 / (1 / 128)) / c := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hb1.1 hc hcb
    calc ‖(a / 2 : ℂ) * (deriv (deriv zetaD) b / G) + (a / 2 : ℂ) * (a : ℂ) * (deriv zetaD b / G) ^ 2‖
        ≤ ‖(a / 2 : ℂ)‖ * ‖deriv (deriv zetaD) b / G‖ + ‖(a / 2 : ℂ)‖ * ‖(a : ℂ)‖ * ‖deriv zetaD b / G‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow, norm_mul]
      _ ≤ (1 / 2) * ((3 / (1 / 128) / (1 / 128)) / c) + (1 / 2) * 1 * ((3 / (1 / 128)) / c) ^ 2 := by
          rw [hna, hna']
          have h12 : a / 2 ≤ 1 / 2 := by linarith
          have h0 : 0 ≤ ‖deriv zetaD b / G‖ := norm_nonneg _
          have h0' : 0 ≤ ‖deriv (deriv zetaD) b / G‖ := norm_nonneg _
          gcongr
      _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
