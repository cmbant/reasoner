module

public import FormalResearch.ModularBootstrap.Duality.Primal.StripLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Evenness and real-analyticity in the fixed-charge strip bound (`dsl:strip-fixed`(a))

`G(b) = g(c̃ b²/3)` is even and holomorphic on the strip `|Im b| < 1/2`, hence a holomorphic function
of `z = b²` on the parabolic region `Im z² < Re z + 1/4` (`exists_sq_extension`: principal square
root off `(-∞, 0]` and `i·(−z)^{1/2}` off `[0, ∞)`, then Riemann removability at `z = 0`).  This
region contains `(-1/4, ∞)`, so `g` extends real-analytically to `(-c̃/12, ∞)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FixedWeight

open Crossing WeightAxioms

/-- The parabolic region `{z : (Im z)² < Re z + 1/4}`, the image of the strip `|Im b| < 1/2` under
`b ↦ b²`. -/
def sqRegion : Set ℂ := {z : ℂ | z.im ^ 2 < z.re + 1 / 4}

lemma isOpen_sqRegion : IsOpen sqRegion :=
  isOpen_lt (by fun_prop) (by fun_prop)

lemma sq_mem_sqRegion_iff (b : ℂ) : b ^ 2 ∈ sqRegion ↔ |b.im| < 1 / 2 := by
  have e : (b ^ 2).re + 1 / 4 - (b ^ 2).im ^ 2 = (1 - 4 * b.im ^ 2) * (b.re ^ 2 + 1 / 4) := by
    simp only [pow_two, Complex.mul_re, Complex.mul_im]; ring
  have hpos : 0 < b.re ^ 2 + 1 / 4 := by positivity
  show (b ^ 2).im ^ 2 < (b ^ 2).re + 1 / 4 ↔ _
  rw [abs_lt]
  constructor
  · intro h
    have h1 : 0 < (1 - 4 * b.im ^ 2) * (b.re ^ 2 + 1 / 4) := by linarith
    have h2 : 0 < 1 - 4 * b.im ^ 2 := (pos_iff_pos_of_mul_pos h1).2 hpos
    constructor <;> nlinarith
  · intro h
    have h2 : 0 < 1 - 4 * b.im ^ 2 := by nlinarith [h.1, h.2]
    have := mul_pos h2 hpos
    linarith

lemma ofReal_mem_sqRegion {t : ℝ} (ht : -(1 / 4 : ℝ) < t) : (t : ℂ) ∈ sqRegion := by
  show (t : ℂ).im ^ 2 < (t : ℂ).re + 1 / 4
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

/-- Principal square root. -/
noncomputable def csq (z : ℂ) : ℂ := z ^ (((2 : ℕ) : ℂ)⁻¹)

lemma csq_sq (z : ℂ) : csq z ^ 2 = z := Complex.cpow_nat_inv_pow z two_ne_zero

/-- **A holomorphic even function on the strip is a holomorphic function of `b²`.** -/
theorem exists_sq_extension {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G openStrip)
    (he : ∀ b ∈ openStrip, G (-b) = G b) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H sqRegion ∧ ∀ b ∈ openStrip, H (b ^ 2) = G b := by
  set H : ℂ → ℂ := fun z => G (csq z) with hH
  have hroot : ∀ z ∈ sqRegion, ∀ b : ℂ, b ^ 2 = z → b ∈ openStrip ∧ H z = G b := by
    intro z hz b hb
    have hbs : b ∈ openStrip := by
      rw [← hb] at hz
      exact (sq_mem_sqRegion_iff b).1 hz
    refine ⟨hbs, ?_⟩
    have h1 : csq z ^ 2 = b ^ 2 := by rw [csq_sq, hb]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · simp only [hH, h]
    · simp only [hH, h]
      exact he b hbs
  have hstrip : ∀ b ∈ openStrip, H (b ^ 2) = G b := fun b hb =>
    (hroot (b ^ 2) ((sq_mem_sqRegion_iff b).2 hb) b rfl).2
  have hdA : ∀ b ∈ openStrip, DifferentiableAt ℂ G b := fun b hb =>
    hd.differentiableAt (isOpen_openStrip.mem_nhds hb)
  -- differentiability off the nonpositive axis
  have hdiff1 : ∀ z ∈ sqRegion, z ∈ slitPlane → DifferentiableAt ℂ H z := by
    intro z hz hslit
    have hc : DifferentiableAt ℂ csq z :=
      differentiableAt_id.cpow (differentiableAt_const _) hslit
    have hb := (hroot z hz (csq z) (csq_sq z)).1
    exact (hdA _ hb).comp z hc
  -- differentiability off the nonnegative axis
  have hdiff2 : ∀ z ∈ sqRegion, -z ∈ slitPlane → DifferentiableAt ℂ H z := by
    intro z hz hslit
    have hc : DifferentiableAt ℂ (fun z => Complex.I * csq (-z)) z := by
      refine (differentiableAt_const _).mul ?_
      have : DifferentiableAt ℂ csq (-z) :=
        differentiableAt_id.cpow (differentiableAt_const _) hslit
      exact this.comp z differentiableAt_id.neg
    have hsq : (Complex.I * csq (-z)) ^ 2 = z := by
      rw [mul_pow, csq_sq, Complex.I_sq]; ring
    have hb := (hroot z hz _ hsq).1
    have h1 : DifferentiableAt ℂ (fun z => G (Complex.I * csq (-z))) z := (hdA _ hb).comp z hc
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_sqRegion.mem_nhds hz] with w hw
    have hsqw : (Complex.I * csq (-w)) ^ 2 = w := by
      rw [mul_pow, csq_sq, Complex.I_sq]; ring
    exact (hroot w hw _ hsqw).2
  have hdiffne : ∀ z ∈ sqRegion, z ≠ 0 → DifferentiableAt ℂ H z := by
    intro z hz hz0
    by_cases hs : z ∈ slitPlane
    · exact hdiff1 z hz hs
    · refine hdiff2 z hz ?_
      rw [Complex.mem_slitPlane_iff] at hs
      push Not at hs
      obtain ⟨hre0, him⟩ := hs
      have hre : z.re < 0 := lt_of_le_of_ne hre0 (fun h => hz0 (Complex.ext h him))
      rw [Complex.mem_slitPlane_iff]
      left
      simp only [Complex.neg_re]
      linarith
  refine ⟨H, fun z hz => ?_, hstrip⟩
  by_cases hz0 : z = 0
  · subst hz0
    have hpunct : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H w := by
      have : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ sqRegion := isOpen_sqRegion.mem_nhds hz
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hw0
      exact hdiffne w hw hw0
    have hcsq : ContinuousAt csq 0 := by
      unfold csq
      refine continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) ?_
      simp
    have hcsq0 : csq 0 = 0 := by
      unfold csq
      exact Complex.zero_cpow (by norm_num)
    have hG0 : ContinuousAt G (csq 0) := by
      rw [hcsq0]
      exact (hdA 0 (by simp [openStrip])).continuousAt
    exact analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunct
      (hG0.comp hcsq)
  · have hdo : DifferentiableOn ℂ H (sqRegion \ {0}) := fun w hw =>
      (hdiffne w hw.1 hw.2).differentiableWithinAt
    exact hdo.analyticAt ((isOpen_sqRegion.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩)

/-- `G(-b) = G(b)`: the Hankel continuation depends on `b` only through `b²`. -/
lemma hankelContinuationW_neg (w : ℕ) (c' : ℝ) (g : ℝ → ℝ) (b : ℂ) :
    hankelContinuationW w c' g (-b) = hankelContinuationW w c' g b := by
  simp only [hankelContinuationW, neg_sq]

/-- **Real-analytic extension from the strip** (any source): if `G` is holomorphic and even on
`|Im b| < 1/2` and `G(√(3t/c̃)) = g(t)` for `t ≥ 0`, then `g|_{[0,∞)}` is the restriction of a
real-analytic function on `(-c̃/12, ∞)`, namely `t ↦ Re H(3t/c̃)` with `G(b) = H(b²)`. -/
theorem exists_analytic_extension_of_strip {G : ℂ → ℂ} {g : ℝ → ℝ} {cTilde : ℝ}
    (hc_pos : 0 < cTilde) (hd : DifferentiableOn ℂ G openStrip)
    (he : ∀ b ∈ openStrip, G (-b) = G b)
    (hreal : ∀ t : ℝ, 0 ≤ t → G ((stripCoord cTilde t : ℝ) : ℂ) = (g t : ℂ)) :
    ∃ ĝ : ℝ → ℝ, AnalyticOnNhd ℝ ĝ (Ioi (-(cTilde / 12))) ∧ ∀ t : ℝ, 0 ≤ t → ĝ t = g t := by
  obtain ⟨H, hHan, hHG⟩ := exists_sq_extension hd he
  refine ⟨fun t => (H (((3 * t / cTilde : ℝ)) : ℂ)).re, fun t ht => ?_, fun t ht => ?_⟩
  · have hmem : (((3 * t / cTilde : ℝ)) : ℂ) ∈ sqRegion := by
      refine ofReal_mem_sqRegion ?_
      have : -(cTilde / 12) < t := ht
      have h3 : -(1 / 4 : ℝ) < 3 * t / cTilde := by
        rw [lt_div_iff₀ hc_pos]; linarith
      exact h3
    have h1 : AnalyticAt ℝ H (((3 * t / cTilde : ℝ)) : ℂ) := (hHan _ hmem).restrictScalars
    have hlin : AnalyticAt ℝ (fun t : ℝ => 3 * t / cTilde) t := by fun_prop
    have hof : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) (3 * t / cTilde) :=
      Complex.ofRealCLM.analyticAt _
    have h3 : AnalyticAt ℝ (fun t : ℝ => (((3 * t / cTilde : ℝ)) : ℂ)) t :=
      AnalyticAt.comp (g := fun x : ℝ => (x : ℂ)) (f := fun t : ℝ => 3 * t / cTilde) hof hlin
    have h4 : AnalyticAt ℝ (fun t : ℝ => H (((3 * t / cTilde : ℝ)) : ℂ)) t :=
      AnalyticAt.comp (g := H) (f := fun t : ℝ => (((3 * t / cTilde : ℝ)) : ℂ)) h1 h3
    exact AnalyticAt.comp (g := fun z : ℂ => z.re) (f := fun t : ℝ => H (((3 * t / cTilde : ℝ)) : ℂ))
      (Complex.reCLM.analyticAt _) h4
  · have hb : ((stripCoord cTilde t : ℝ) : ℂ) ∈ openStrip := by
      simp [openStrip]
    have hsq : ((stripCoord cTilde t : ℝ) : ℂ) ^ 2 = (((3 * t / cTilde : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_pow]
      unfold stripCoord
      rw [Real.sq_sqrt (by positivity)]
    have := hHG _ hb
    rw [hsq, hreal t ht] at this
    show (H (((3 * t / cTilde : ℝ)) : ℂ)).re = g t
    rw [this]
    simp

/-- **`dsl:strip-fixed`(a), evenness and real-analyticity** at every fixed charge `c̃ > 0`,
`12 S ≤ c̃`: `G(b) = g(c̃ b² / 3)` is even, and `g|_{[0,∞)}` is the restriction of a real-analytic
function `ĝ` on `(-c̃/12, ∞)`, namely `ĝ(t) = Re H(3t/c̃)` with `G(b) = H(b²)` (`exists_sq_extension`).
Together with `dsl_strip_fixed_a` (holomorphy on `|Im b| < 1/2`, continuity on the closed strip,
sup bound) this is the whole of `dsl:strip-fixed`(a). -/
theorem dsl_strip_fixed_a_analytic (prob : FixedWeightProblem) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    (hc : 12 * prob.totalShift ≤ cTilde) {g : ℝ → ℝ} (hg : TestClass prob (cTilde / 12) g) :
    (∀ b : ℂ, hankelContinuationW prob.w cTilde g (-b) = hankelContinuationW prob.w cTilde g b) ∧
    ∃ ĝ : ℝ → ℝ, AnalyticOnNhd ℝ ĝ (Ioi (-(cTilde / 12))) ∧ ∀ t : ℝ, 0 ≤ t → ĝ t = g t := by
  refine ⟨hankelContinuationW_neg _ _ _, ?_⟩
  refine exists_analytic_extension_of_strip hc_pos
    (differentiableOn_hankelContinuationW_fixed prob hc_pos hc hg)
    (fun b _ => hankelContinuationW_neg _ _ _ b) (fun t ht => ?_)
  rw [hankel_ofReal_testClass hc_pos hg, stripCoord_sq hc_pos ht]

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.dsl_strip_fixed_a_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.dsl_strip_fixed_a_analytic

end FormalResearch.ModularBootstrap.FixedWeight
