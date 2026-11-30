module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink

/-!
# `a(x)` is `C²` near the tip with bounded derivatives (`ETauReg`, `ECsubReg`)

`UpperTipLink.upperTip_chart` gives `a(x)` `C¹` with `|a'| ≤ 1/κ`.  `x' = virXPrime` is `C^∞` at `0`
(`contDiffAt_virXPrime`), so the local inverse of `Re x'` is `C²` (`ContDiffAt.to_localInverse` with `n = 2`).  On a closed
ball inside the `C²` neighbourhood `a''` is continuous, hence bounded.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.SignUncertainty.CtChart

lemma virXPrimeRe_contDiffAt_two : ContDiffAt ℝ 2 virXPrimeRe 0 := by
  have h0 : ContDiffAt ℂ 2 virXPrime 0 := contDiffAt_virXPrime.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : ContDiffAt ℝ 2 virXPrime ((fun a : ℝ => (a : ℂ)) 0) := by
    simpa using h0.restrict_scalars ℝ
  have h2 : ContDiffAt ℝ 2 (fun a : ℝ => virXPrime (a : ℂ)) 0 :=
    h1.comp 0 Complex.ofRealCLM.contDiff.contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp 0 h2

/-- `a(x)` is `C²` on a neighbourhood of the tip. -/
lemma aOfX_contDiffAt_two : ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x - xiStar| < r → ContDiffAt ℝ 2 aOfX x := by
  obtain ⟨a₃, κ, r, ha₃pos, hκ, hr, H, hanti, -⟩ := aOfX_chart
  have hf := virXPrimeRe_contDiffAt_two
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by simp
  have hd0 : HasDerivAt virXPrimeRe (deriv virXPrime ((0 : ℝ) : ℂ)).re 0 := (H 0 (by simpa using ha₃pos)).1
  have hdne : (deriv virXPrime ((0 : ℝ) : ℂ)).re ≠ 0 := by
    have := (H 0 (by simpa using ha₃pos)).2.1
    linarith
  have hf' := hd0.hasFDerivAt_equiv hdne
  set L : ℝ → ℝ := hf.localInverse hf' hn with hL
  have hLc : ContDiffAt ℝ 2 L (virXPrimeRe 0) := hf.to_localInverse hf' hn
  have hL0 : L (virXPrimeRe 0) = 0 := hf.localInverse_apply_image hf' hn
  have hstrict := hf.hasStrictFDerivAt hf' hn
  have hright : ∀ᶠ y in 𝓝 (virXPrimeRe 0), virXPrimeRe (L y) = y := hstrict.eventually_right_inverse
  have hLcont : ContinuousAt L (virXPrimeRe 0) := hstrict.localInverse_continuousAt
  have hLsmall : ∀ᶠ y in 𝓝 (virXPrimeRe 0), |L y| < a₃ := by
    have := hLcont.eventually (Metric.ball_mem_nhds (L (virXPrimeRe 0)) ha₃pos)
    filter_upwards [this] with y hy
    rw [Real.dist_eq, hL0, sub_zero] at hy
    exact hy
  have hcd : ∀ᶠ y in 𝓝 (virXPrimeRe 0), ContDiffAt ℝ 2 L y := hLc.eventually (by simp)
  have hEq : ∀ᶠ y in 𝓝 (virXPrimeRe 0), aOfX y = L y := by
    filter_upwards [hright, hLsmall] with y hy1 hy2
    exact aOfX_eq_of_unique hanti.injOn hy2 hy1
  have hEq2 : ∀ᶠ y in 𝓝 (virXPrimeRe 0), ∀ᶠ z in 𝓝 y, aOfX z = L z := hEq.eventually_nhds
  have hall := hcd.and hEq2
  obtain ⟨r', hr', Hr⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨r', hr', fun x hx => ?_⟩
  have hx' : dist x (virXPrimeRe 0) < r' := by rw [Real.dist_eq, virXPrimeRe_zero]; exact hx
  obtain ⟨h3, h4⟩ := Hr hx'
  exact h3.congr_of_eventuallyEq h4

/-- **The chart `a(x)` near the tip, `C²` form.**  There are `r, κ, B > 0` such that for `|x - ξ_*| < r`: `a` is `C²` at `x`,
`κ |a(x)| ≤ |x - ξ_*|`, `|a'(x)| ≤ 1/κ`, `|a''(x)| ≤ B`.  Class: proved. -/
theorem aOfX_c2 : ∃ r κ B : ℝ, 0 < r ∧ 0 < κ ∧ 0 ≤ B ∧ ∀ x : ℝ, |x - xiStar| < r →
    ContDiffAt ℝ 2 aOfX x ∧ κ * |aOfX x| ≤ |x - xiStar| ∧ |deriv aOfX x| ≤ 1 / κ ∧
      |deriv (deriv aOfX) x| ≤ B := by
  obtain ⟨r₁, κ, a₁, hr₁, hκ, ha₁, H1⟩ := upperTip_chart
  obtain ⟨r₂, hr₂, H2⟩ := aOfX_contDiffAt_two
  set r₃ : ℝ := min r₁ r₂ with hr₃
  have hr₃pos : 0 < r₃ := lt_min hr₁ hr₂
  have hopen : IsOpen (ball xiStar r₃) := isOpen_ball
  have hcd : ContDiffOn ℝ 2 aOfX (ball xiStar r₃) := by
    intro x hx
    have hx' : |x - xiStar| < r₃ := by simpa [Real.dist_eq] using hx
    exact (H2 x (hx'.trans_le (min_le_right _ _))).contDiffWithinAt
  have hd1 : ContDiffOn ℝ 1 (deriv aOfX) (ball xiStar r₃) :=
    hcd.deriv_of_isOpen hopen (by norm_num)
  have hc2 : ContinuousOn (deriv (deriv aOfX)) (ball xiStar r₃) :=
    hd1.continuousOn_deriv_of_isOpen hopen le_rfl
  have hK : IsCompact (closedBall xiStar (r₃ / 2)) := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hc2.mono (closedBall_subset_ball (half_lt_self hr₃pos)))
  refine ⟨r₃ / 2, κ, max B 0, half_pos hr₃pos, hκ, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : |x - xiStar| < r₁ := by
    have : r₃ / 2 ≤ r₁ := (half_le_self hr₃pos.le).trans (min_le_left _ _)
    linarith
  have hx2 : |x - xiStar| < r₂ := by
    have : r₃ / 2 ≤ r₂ := (half_le_self hr₃pos.le).trans (min_le_right _ _)
    linarith
  obtain ⟨-, h2, -, -, -, h6, -⟩ := H1 x hx1
  refine ⟨H2 x hx2, h2, h6, ?_⟩
  have hxm : x ∈ closedBall xiStar (r₃ / 2) := by
    rw [mem_closedBall, Real.dist_eq]; exact hx.le
  exact (hB x hxm).trans (le_max_left _ _)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.aOfX_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aOfX_c2

end FormalResearch.ModularBootstrap.FiveTerm
