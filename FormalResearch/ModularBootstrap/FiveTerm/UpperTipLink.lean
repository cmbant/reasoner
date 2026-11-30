module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiUpTau

/-!
# The CFU parameter `a(x)` near the tip (C11 (2), `cts:regI-vdC`; `E0 (i)`, `E4`)

`aOfX x` is the real solution of `x'(a) = x` of smallest modulus, with `x' = virXPrime` the Virasoro saddle frequency.
Here:

* `deriv virXPrime 0 = -(π/(2√2))/D_0² < 0` (real), so `a ↦ Re x'(a)` is strictly decreasing near `0` with derivative
  `≤ -κ < 0` (`virXPrime_deriv_zero`, `virXPrimeRe_strictAntiOn`);
* `aOfX x` is the local inverse of `Re x'` on `|x - ξ_*| ≤ r` (`aOfX_eq_localInverse`), so `E0 (i)` holds
  (`upperTip_E0_chart`: `|aOfX x| ≤ a_*`, `x'(aOfX x) = x`, `aOfX x < 0` for `x > ξ_*`);
* the tip link `a(x) = -K τ(x)` exactly for `x ≥ ξ_*` (`K = 2^{2/3} β_tip`, `τ = langerTau`; `aOfX_eq_neg_scale_langerTau`);
* `aOfX` is `C¹` on `|x - ξ_*| ≤ r` with `|a'(x)| ≤ 2/κ` (`aOfX_contDiffAt`, `aOfX_deriv_bound`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.SignUncertainty.CtChart
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The real-variable restriction `a ↦ Re x'(a)` of the saddle frequency. -/
noncomputable def virXPrimeRe (a : ℝ) : ℝ := (virXPrime (a : ℂ)).re

lemma virXPrimeRe_zero : virXPrimeRe 0 = xiStar := by
  simp [virXPrimeRe, virXPrime_zero]

lemma virXPrime_contDiffAt_one : ContDiffAt ℂ 1 virXPrime 0 :=
  contDiffAt_virXPrime.of_le (by exact_mod_cast le_top)

lemma virXPrime_eventually_hasDerivAt : ∀ᶠ a in 𝓝 (0 : ℂ), HasDerivAt virXPrime (deriv virXPrime a) a := by
  filter_upwards [virXPrime_contDiffAt_one.eventually (by simp)] with a ha
  exact (ha.differentiableAt (by simp)).hasDerivAt

lemma virXPrimeRe_contDiffAt_one : ContDiffAt ℝ 1 virXPrimeRe 0 := by
  have h1 : ContDiffAt ℝ 1 virXPrime ((fun a : ℝ => (a : ℂ)) 0) := by
    simpa using virXPrime_contDiffAt_one.restrict_scalars ℝ
  have h2 : ContDiffAt ℝ 1 (fun a : ℝ => virXPrime (a : ℂ)) 0 :=
    h1.comp 0 Complex.ofRealCLM.contDiff.contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp 0 h2

/-- `x'(a)` is real for real `a` near `0` (conjugation symmetry). -/
lemma virXPrime_real_eventually : ∀ᶠ a : ℝ in 𝓝 0, (virXPrime (a : ℂ)).im = 0 := by
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [hta.eventually virXPrime_conj] with a ha
  rw [Complex.conj_ofReal] at ha
  exact Complex.conj_eq_iff_im.mp ha.symm

/-- `β'(0) = -1/D_0²` for the inverse `β = virBetaOfA` of `virAC`. -/
lemma hasDerivAt_virBetaOfA_zero : HasDerivAt virBetaOfA (-(1 / ((virD0 : ℝ) : ℂ) ^ 2)) 0 := by
  have hb : DifferentiableAt ℂ virBetaOfA 0 := contDiffAt_virBetaOfA.differentiableAt (by simp)
  have hA : HasDerivAt virAC (-((virD0 : ℝ) : ℂ) ^ 2) (virBetaOfA 0) := by
    rw [virBetaOfA_zero]; exact hasDerivAt_virAC_zero
  have hcomp : HasDerivAt (fun a => virAC (virBetaOfA a)) (-((virD0 : ℝ) : ℂ) ^ 2 * deriv virBetaOfA 0) 0 :=
    hA.comp 0 hb.hasDerivAt
  have hid : HasDerivAt (fun a : ℂ => virAC (virBetaOfA a)) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [virAC_virBetaOfA] with a ha using ha)
  have h1 : -((virD0 : ℝ) : ℂ) ^ 2 * deriv virBetaOfA 0 = 1 := hcomp.unique hid
  have hD : ((virD0 : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 virD0C_ne
  have : deriv virBetaOfA 0 = -(1 / ((virD0 : ℝ) : ℂ) ^ 2) := by
    rw [show -(1 / ((virD0 : ℝ) : ℂ) ^ 2) = -1 / ((virD0 : ℝ) : ℂ) ^ 2 by ring, eq_div_iff hD]
    linear_combination (-1 : ℂ) * h1
  rw [← this]; exact hb.hasDerivAt

/-- `deriv x'(0) = -(π/(2√2))/D_0²`. -/
lemma virXPrime_deriv_zero :
    HasDerivAt virXPrime (((π / (2 * √2) : ℝ) : ℂ) * (-(1 / ((virD0 : ℝ) : ℂ) ^ 2))) 0 := by
  have hF : HasDerivAt virF1 (deriv virF1 0) (virBetaOfA 0) := by
    rw [virBetaOfA_zero]
    exact (analyticAt_virF1.differentiableAt).hasDerivAt
  have hb := hasDerivAt_virBetaOfA_zero
  have hFc : HasDerivAt (fun a => virF1 (virBetaOfA a)) _ 0 := hF.comp 0 hb.differentiableAt.hasDerivAt
  have h := (hasDerivAt_const (0 : ℂ) (xiStar : ℂ)).add (hb.mul hFc)
  have h' : HasDerivAt virXPrime _ 0 := h
  refine h'.congr_deriv ?_
  simp [virBetaOfA_zero, virF1_zero]
  ring

lemma virXPrimeRe_deriv_zero_neg : (deriv virXPrime 0).re < 0 := by
  rw [virXPrime_deriv_zero.deriv]
  have hD := virD0_pos
  have hπ : 0 < π / (2 * √2) := by positivity
  have : (((π / (2 * √2) : ℝ) : ℂ) * (-(1 / ((virD0 : ℝ) : ℂ) ^ 2))) =
      ((-(π / (2 * √2) / virD0 ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]
  have : 0 < π / (2 * √2) / virD0 ^ 2 := by positivity
  linarith

/-- Local structure of `a ↦ Re x'(a)`: derivative `≤ -κ < 0`, real values, on `|a| < a₁`. -/
lemma virXPrimeRe_local : ∃ a₁ κ : ℝ, 0 < a₁ ∧ 0 < κ ∧ ∀ a : ℝ, |a| < a₁ →
    HasDerivAt virXPrimeRe (deriv virXPrime (a : ℂ)).re a ∧ (deriv virXPrime (a : ℂ)).re ≤ -κ ∧
      (virXPrime (a : ℂ)).im = 0 := by
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hg : ContinuousAt (fun a : ℝ => (deriv virXPrime (a : ℂ)).re) 0 := by
    have h1 : ContinuousAt (deriv virXPrime) (((0 : ℝ) : ℂ)) := by
      simpa using (analyticAt_of_cd contDiffAt_virXPrime).deriv.continuousAt
    exact Complex.continuous_re.continuousAt.comp (h1.comp Complex.continuous_ofReal.continuousAt)
  have hneg := virXPrimeRe_deriv_zero_neg
  set κ : ℝ := -(deriv virXPrime 0).re / 2 with hκ
  have hκpos : 0 < κ := by rw [hκ]; linarith
  have hev1 : ∀ᶠ a : ℝ in 𝓝 0, (deriv virXPrime (a : ℂ)).re ≤ -κ := by
    have := hg.eventually_lt (continuousAt_const (y := (deriv virXPrime 0).re / 2))
      (by simp only [Complex.ofReal_zero]; linarith)
    filter_upwards [this] with a ha
    rw [hκ]; linarith
  have hev2 : ∀ᶠ a : ℝ in 𝓝 0, HasDerivAt virXPrimeRe (deriv virXPrime (a : ℂ)).re a := by
    filter_upwards [hta.eventually virXPrime_eventually_hasDerivAt] with a ha
    exact ha.real_of_complex
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and virXPrime_real_eventually))
  refine ⟨ε, κ, hε, hκpos, fun a ha => ?_⟩
  have := H (y := a) (by rw [Real.dist_eq, sub_zero]; exact ha)
  exact ⟨this.2.1, this.1, this.2.2⟩

lemma virXPrimeRe_strictAntiOn : ∃ a₁ κ : ℝ, 0 < a₁ ∧ 0 < κ ∧ StrictAntiOn virXPrimeRe (Ioo (-a₁) a₁) := by
  obtain ⟨a₁, κ, ha₁, hκ, H⟩ := virXPrimeRe_local
  refine ⟨a₁, κ, ha₁, hκ, ?_⟩
  have hmem : ∀ a ∈ Ioo (-a₁) a₁, |a| < a₁ := fun a ha => abs_lt.mpr ha
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro a ha
    exact (H a (hmem a ha)).1.continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    have h := H a (hmem a ha)
    rw [h.1.deriv]
    linarith [h.2.1]

/-- The minimal-modulus preimage is the unique small one: if `Re x'` is injective on `(-a₁, a₁)` and `a₀` is a preimage of
`x` in it, then `aOfX x = a₀`. -/
lemma aOfX_eq_of_unique {a₁ a₀ x : ℝ} (hinj : InjOn virXPrimeRe (Ioo (-a₁) a₁)) (h0 : |a₀| < a₁)
    (hx : virXPrimeRe a₀ = x) : aOfX x = a₀ := by
  have hS : {a : ℝ | (virXPrime (a : ℂ)).re = x ∧ ∀ b : ℝ, (virXPrime (b : ℂ)).re = x → |a| ≤ |b|} = {a₀} := by
    ext a
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨ha, hmin⟩
      have hlt : |a| < a₁ := lt_of_le_of_lt (hmin a₀ hx) h0
      exact hinj (abs_lt.mp hlt) (abs_lt.mp h0) (ha.trans hx.symm)
    · rintro rfl
      refine ⟨hx, fun b hb => ?_⟩
      by_cases hb1 : |b| < a₁
      · rw [hinj (abs_lt.mp hb1) (abs_lt.mp h0) (hb.trans hx.symm)]
      · exact h0.le.trans (not_lt.mp hb1)
  unfold aOfX
  rw [hS]
  exact csInf_singleton _

/-- Quantitative monotonicity from the derivative bound: `κ (b - a) ≤ Re x'(a) - Re x'(b)` for `-a₁ < a ≤ b < a₁`. -/
lemma virXPrimeRe_sub_ge {a₁ κ : ℝ}
    (H : ∀ a : ℝ, |a| < a₁ → HasDerivAt virXPrimeRe (deriv virXPrime (a : ℂ)).re a ∧
      (deriv virXPrime (a : ℂ)).re ≤ -κ ∧ (virXPrime (a : ℂ)).im = 0)
    {a b : ℝ} (ha : |a| < a₁) (hb : |b| < a₁) (hab : a ≤ b) :
    κ * (b - a) ≤ virXPrimeRe a - virXPrimeRe b := by
  rcases hab.lt_or_eq with hlt | rfl
  · have hsub : ∀ c ∈ Icc a b, |c| < a₁ := fun c hc => by
      rw [abs_lt] at ha hb ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hcont : ContinuousOn virXPrimeRe (Icc a b) := fun c hc => (H c (hsub c hc)).1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ virXPrimeRe (Ioo a b) := fun c hc =>
      (H c (hsub c (Ioo_subset_Icc_self hc))).1.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope virXPrimeRe hlt hcont hdiff
    have h := H c (hsub c (Ioo_subset_Icc_self hc))
    rw [h.1.deriv] at hcd
    have hba : 0 < b - a := sub_pos.mpr hlt
    have : virXPrimeRe b - virXPrimeRe a = (deriv virXPrime (c : ℂ)).re * (b - a) := by
      rw [hcd]; field_simp
    nlinarith only [this, h.2.1, hba]
  · simp

/-- **The chart `a(x)` near the tip.**  There are `a₁, κ, r > 0` such that on `|x - ξ_*| < r`: `aOfX x` is the local
inverse of `Re x'`, `|aOfX x| < a₁`, `Re x'(aOfX x) = x`, `aOfX` is `C¹` at `x`, and `a ↦ Re x'(a)` has derivative `≤ -κ`
and strictly decreases on `(-a₁, a₁)`. -/
lemma aOfX_chart : ∃ a₁ κ r : ℝ, 0 < a₁ ∧ 0 < κ ∧ 0 < r ∧
    (∀ a : ℝ, |a| < a₁ → HasDerivAt virXPrimeRe (deriv virXPrime (a : ℂ)).re a ∧
      (deriv virXPrime (a : ℂ)).re ≤ -κ ∧ (virXPrime (a : ℂ)).im = 0) ∧
    StrictAntiOn virXPrimeRe (Ioo (-a₁) a₁) ∧
    ∀ x : ℝ, |x - xiStar| < r → |aOfX x| < a₁ ∧ virXPrimeRe (aOfX x) = x ∧ ContDiffAt ℝ 1 aOfX x ∧
      κ * |aOfX x| ≤ |x - xiStar| ∧ HasDerivAt aOfX (1 / (deriv virXPrime ((aOfX x : ℝ) : ℂ)).re) x := by
  obtain ⟨a₁, κ, ha₁, hκ, H⟩ := virXPrimeRe_local
  obtain ⟨a₂, κ₂, ha₂, hκ₂, hanti₂⟩ := virXPrimeRe_strictAntiOn
  set a₃ : ℝ := min a₁ a₂ with ha₃
  have ha₃pos : 0 < a₃ := lt_min ha₁ ha₂
  have hanti : StrictAntiOn virXPrimeRe (Ioo (-a₃) a₃) :=
    hanti₂.mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have hf := virXPrimeRe_contDiffAt_one
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  have hd0 : HasDerivAt virXPrimeRe (deriv virXPrime ((0 : ℝ) : ℂ)).re 0 := (H 0 (by simpa using ha₁)).1
  have hdne : (deriv virXPrime ((0 : ℝ) : ℂ)).re ≠ 0 := by
    have := (H 0 (by simpa using ha₁)).2.1
    linarith
  have hf' := hd0.hasFDerivAt_equiv hdne
  set L : ℝ → ℝ := hf.localInverse hf' hn with hL
  have hLc : ContDiffAt ℝ 1 L (virXPrimeRe 0) := hf.to_localInverse hf' hn
  have hL0 : L (virXPrimeRe 0) = 0 := hf.localInverse_apply_image hf' hn
  have hstrict := hf.hasStrictFDerivAt hf' hn
  have hright : ∀ᶠ y in 𝓝 (virXPrimeRe 0), virXPrimeRe (L y) = y := hstrict.eventually_right_inverse
  have hLcont : ContinuousAt L (virXPrimeRe 0) := hstrict.localInverse_continuousAt
  have hLsmall : ∀ᶠ y in 𝓝 (virXPrimeRe 0), |L y| < a₃ := by
    have := hLcont.eventually (Metric.ball_mem_nhds (L (virXPrimeRe 0)) ha₃pos)
    filter_upwards [this] with y hy
    rw [Real.dist_eq, hL0, sub_zero] at hy
    exact hy
  have hcd : ∀ᶠ y in 𝓝 (virXPrimeRe 0), ContDiffAt ℝ 1 L y := hLc.eventually (by simp)
  have hEq : ∀ᶠ y in 𝓝 (virXPrimeRe 0), aOfX y = L y := by
    filter_upwards [hright, hLsmall] with y hy1 hy2
    exact aOfX_eq_of_unique hanti.injOn hy2 hy1
  have hEq2 : ∀ᶠ y in 𝓝 (virXPrimeRe 0), ∀ᶠ z in 𝓝 y, aOfX z = L z := hEq.eventually_nhds
  have hall := hright.and (hLsmall.and (hcd.and hEq2))
  obtain ⟨r, hr, Hr⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨a₃, κ, r, ha₃pos, hκ, hr, fun a ha => H a (lt_of_lt_of_le ha (min_le_left _ _)), hanti, fun x hx => ?_⟩
  have hx' : dist x (virXPrimeRe 0) < r := by rw [Real.dist_eq, virXPrimeRe_zero]; exact hx
  obtain ⟨h1, h2, h3, h4⟩ := Hr hx'
  have hEqx : aOfX x = L x := h4.self_of_nhds
  have hfall : ∀ y : ℝ, |y - xiStar| < r → virXPrimeRe (aOfX y) = y := by
    intro y hy
    have hy' : dist y (virXPrimeRe 0) < r := by rw [Real.dist_eq, virXPrimeRe_zero]; exact hy
    obtain ⟨g1, -, -, g4⟩ := Hr hy'
    rw [g4.self_of_nhds]; exact g1
  have hax : |aOfX x| < a₃ := by rw [hEqx]; exact h2
  have hfx : virXPrimeRe (aOfX x) = x := by rw [hEqx]; exact h1
  have hcdx : ContDiffAt ℝ 1 aOfX x := h3.congr_of_eventuallyEq h4
  refine ⟨hax, hfx, hcdx, ?_, ?_⟩
  · have hH : ∀ a : ℝ, |a| < a₃ → HasDerivAt virXPrimeRe (deriv virXPrime (a : ℂ)).re a ∧
        (deriv virXPrime (a : ℂ)).re ≤ -κ ∧ (virXPrime (a : ℂ)).im = 0 :=
      fun a ha => H a (lt_of_lt_of_le ha (min_le_left _ _))
    have h0 : |(0 : ℝ)| < a₃ := by simpa using ha₃pos
    rcases le_total 0 (aOfX x) with hp | hp
    · have := virXPrimeRe_sub_ge hH h0 hax hp
      rw [virXPrimeRe_zero, hfx] at this
      have hxl : x - xiStar ≤ 0 := by nlinarith only [this, hκ, hp]
      rw [abs_of_nonneg hp, abs_of_nonpos hxl]; linarith only [this]
    · have := virXPrimeRe_sub_ge hH hax h0 hp
      rw [virXPrimeRe_zero, hfx] at this
      have hxl : 0 ≤ x - xiStar := by nlinarith only [this, hκ, hp]
      rw [abs_of_nonpos hp, abs_of_nonneg hxl]; linarith only [this]
  · have hdA : HasDerivAt aOfX (deriv aOfX x) x := (hcdx.differentiableAt (by simp)).hasDerivAt
    have hHa := (H (aOfX x) (lt_of_lt_of_le hax (min_le_left _ _))).1
    have hcomp : HasDerivAt (fun y => virXPrimeRe (aOfX y)) ((deriv virXPrime ((aOfX x : ℝ) : ℂ)).re * deriv aOfX x) x :=
      hHa.comp x hdA
    have hid : HasDerivAt (fun y : ℝ => virXPrimeRe (aOfX y)) 1 x :=
      (hasDerivAt_id x).congr_of_eventuallyEq (by
        have : ∀ᶠ y in 𝓝 x, |y - xiStar| < r := by
          have hm : ball xiStar r ∈ 𝓝 x :=
            Metric.isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using hx)
          filter_upwards [hm] with y hy
          simpa [Real.dist_eq] using hy
        filter_upwards [this] with y hy
        exact hfall y hy)
    have h1 := hcomp.unique hid
    have hne : (deriv virXPrime ((aOfX x : ℝ) : ℂ)).re ≠ 0 := by
      have := (H (aOfX x) (lt_of_lt_of_le hax (min_le_left _ _))).2.1
      linarith
    have hder : deriv aOfX x = 1 / (deriv virXPrime ((aOfX x : ℝ) : ℂ)).re := by
      rw [eq_div_iff hne]; linarith only [h1]
    rw [← hder]; exact hdA

/-- **The tip chart `a(x)` (E0 (i), tip link, `C¹` control).**  There are `r, κ, a₁ > 0` such that for `|x - ξ_*| < r`:
`|a(x)| < a₁` and `κ |a(x)| ≤ |x - ξ_*|`; `x'(a(x)) = x`; `a(x) < 0` for `x > ξ_*`; `a` is `C¹` at `x` with
`|a'(x)| ≤ 1/κ`; and for `x ≥ ξ_*` the exact tip link `a(x) = -K τ(x)`, `K = 2^{2/3} β_tip`, `τ = langerTau`
(`= tauPhase` on `x ≥ ξ_*`).  Class: proved. -/
theorem upperTip_chart : ∃ r κ a₁ : ℝ, 0 < r ∧ 0 < κ ∧ 0 < a₁ ∧ ∀ x : ℝ, |x - xiStar| < r →
    |aOfX x| < a₁ ∧ κ * |aOfX x| ≤ |x - xiStar| ∧ virXPrime ((aOfX x : ℝ) : ℂ) = (x : ℂ) ∧
      (xiStar < x → aOfX x < 0) ∧ ContDiffAt ℝ 1 aOfX x ∧ |deriv aOfX x| ≤ 1 / κ ∧
      (xiStar ≤ x → aOfX x = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * langerTau x) := by
  obtain ⟨a₁, κ, r, ha₁, hκ, hr, H, hanti, Hx⟩ := aOfX_chart
  obtain ⟨Y, hY, hev⟩ := Metric.eventually_nhds_iff.mp (virV_saddle_real.and (eventually_const.mpr True.intro))
  have hε : ∀ a : ℝ, |a| < Y → a < 0 →
      tauPhase (virXPrime (a : ℂ)).re = -a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) := by
    intro a ha han
    have := (hev (y := a) (by rw [Real.dist_eq, sub_zero]; exact ha)).1
    exact (this han).2.2.2
  have hK : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip := by
    have := betaTip_pos; positivity
  refine ⟨min r (κ * Y), κ, a₁, lt_min hr (mul_pos hκ hY), hκ, ha₁, fun x hx => ?_⟩
  have hxr : |x - xiStar| < r := lt_of_lt_of_le hx (min_le_left _ _)
  have hxY : |x - xiStar| < κ * Y := lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hx x hxr
  have hH := H (aOfX x) h1
  have hay : |aOfX x| < Y := by
    by_contra hcon
    push Not at hcon
    nlinarith only [h4, hxY, hcon, hκ]
  have hneg : xiStar < x → aOfX x < 0 := by
    intro hxx
    by_contra hcon
    push Not at hcon
    have h0 : (0 : ℝ) ∈ Ioo (-a₁) a₁ := ⟨by linarith, ha₁⟩
    have hai : aOfX x ∈ Ioo (-a₁) a₁ := abs_lt.mp h1
    rcases hcon.lt_or_eq with hlt | heq
    · have := hanti h0 hai hlt
      rw [virXPrimeRe_zero, h2] at this
      linarith
    · rw [← heq, virXPrimeRe_zero] at h2
      linarith
  refine ⟨h1, h4, ?_, hneg, h3, ?_, ?_⟩
  · apply Complex.ext
    · simpa [virXPrimeRe] using h2
    · simpa using hH.2.2
  · rw [h5.deriv, abs_div, abs_one]
    have hd := hH.2.1
    have : κ ≤ |(deriv virXPrime ((aOfX x : ℝ) : ℂ)).re| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    exact one_div_le_one_div_of_le hκ this
  · intro hxx
    rcases lt_or_eq_of_le hxx with hlt | heq
    · have han := hneg hlt
      have ht := hε (aOfX x) hay han
      have hre : (virXPrime ((aOfX x : ℝ) : ℂ)).re = x := h2
      rw [hre, ← langerTau_eq_tauPhase hxx] at ht
      rw [eq_div_iff hK.ne'] at ht
      linarith only [ht]
    · subst heq
      have h0 : aOfX xiStar = 0 := by
        have h4' : κ * |aOfX xiStar| ≤ 0 := by simpa using h4
        have habs : |aOfX xiStar| ≤ 0 := by nlinarith only [h4', hκ, abs_nonneg (aOfX xiStar)]
        exact abs_nonpos_iff.mp habs
      rw [h0]
      have : langerTau xiStar = 0 := by
        rw [langerTau_eq_tauPhase le_rfl]
        simp [tauPhase, Upper.Comb.cumulN]
      rw [this]; simp

/-- **`E0 (i)`** (`UpperEstimates.E0`, first conjunct, stated verbatim): the CFU chart `a(x)` solves `x'(a) = x` on
`|x - ξ_*| ≤ r_0`, `|a| ≤ a_*`, and `a(x) < 0` for `x > ξ_*`.  Class: proved. -/
theorem upperTip_E0_chart : ∃ r0 astar : ℝ, 0 < r0 ∧ 0 < astar ∧ ∀ x : ℝ, |x - xiStar| ≤ r0 →
    |aOfX x| ≤ astar ∧ virXPrime ((aOfX x : ℝ) : ℂ) = (x : ℂ) ∧ (xiStar < x → aOfX x < 0) := by
  obtain ⟨r, κ, a₁, hr, hκ, ha₁, H⟩ := upperTip_chart
  refine ⟨r / 2, a₁, half_pos hr, ha₁, fun x hx => ?_⟩
  obtain ⟨h1, -, h3, h4, -⟩ := H x (lt_of_le_of_lt hx (half_lt_self hr))
  exact ⟨h1.le, h3, h4⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperTip_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperTip_chart

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperTip_E0_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperTip_E0_chart

end FormalResearch.ModularBootstrap.FiveTerm
