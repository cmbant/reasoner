module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpLimitB0
public import FormalResearch.ModularBootstrap.FiveTerm.UpperOddPartParam

/-!
# The odd part of the limit amplitude vanishes on the saddle line `q = -a` for complex `a` (`cts:regI-vdC`; Lemma BC, step L3c)

* `oddPartI_sub`: linearity of `oddPartI` on holomorphic functions;
* `differentiableOn_oddPartI_param`: for `H` jointly `C¹` the odd part `a ↦ Õ(H(·, a))(q(a))` is holomorphic (parametric Cauchy integral);
* `ampB0_oddPartI_zero`: `Õ_0(-a; a) = oddPartI (ampB0 · a) (-a) = 0` for all complex `‖a‖ < ρ_g` (the real case `a < 0` is
  `ampB0_oddPartI_saddle`; the identity theorem in `a` extends it).
Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.EvenPartParam

/-- `oddKernel` is linear on functions holomorphic near `0`. -/
lemma oddKernel_sub {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (w : ℂ) :
    oddKernel (fun s => f s - g s) w = oddKernel f w - oddKernel g w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    have hn : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) →
        DifferentiableAt ℂ (fun w => h w - h (-w)) 0 := by
      intro h hh
      have h1 : DifferentiableAt ℂ h 0 := hh.differentiableAt (isOpen_ball.mem_nhds h0)
      have h2 : DifferentiableAt ℂ (fun w => h (-w)) 0 := by
        have : DifferentiableAt ℂ h (-0) := by simpa using h1
        exact this.comp (0 : ℂ) differentiableAt_id.neg
      exact h1.sub h2
    unfold oddKernel
    rw [dslope_same, dslope_same, dslope_same]
    have e : (fun w => (f w - g w) - (f (-w) - g (-w))) =
        fun w => (f w - f (-w)) - (g w - g (-w)) := by funext w; ring
    have hd := (hn f hf).hasDerivAt.sub (hn g hg).hasDerivAt
    have hd' : deriv (fun w => (f w - f (-w)) - (g w - g (-w))) 0 =
        deriv (fun w => f w - f (-w)) 0 - deriv (fun w => g w - g (-w)) 0 := hd.deriv
    rw [e, hd']
    ring
  · unfold oddKernel
    rw [dslope_of_ne _ hw, dslope_of_ne _ hw, dslope_of_ne _ hw, slope_def_field, slope_def_field, slope_def_field]
    simp only [sub_zero, neg_zero, sub_self]
    ring

/-- **Linearity of `oddPartI`.**  Class: proved. -/
theorem oddPartI_sub {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (q : ℂ) :
    oddPartI (fun s => f s - g s) q = oddPartI f q - oddPartI g q := by
  unfold oddPartI oddPart
  rw [oddKernel_sub hr hf hg]
  ring

/-- **The odd part of a jointly `C¹` family is holomorphic in the parameter**, at a holomorphic evaluation point `q(a)`
with `‖q(a)‖ < ρ²`.  Class: proved. -/
theorem differentiableOn_oddPartI_param {H : ℂ → ℂ → ℂ} {r ρ ra : ℝ} {q : ℂ → ℂ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hH : ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < ra → ContDiffAt ℂ 1 (fun p : ℂ × ℂ => H p.1 p.2) (s, a))
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) ra)) (hqb : ∀ a ∈ ball (0 : ℂ) ra, ‖q a‖ < ρ ^ 2) :
    DifferentiableOn ℂ (fun a => oddPartI (fun s => H s a) (q a)) (ball (0 : ℂ) ra) := by
  have hHd : ∀ a ∈ ball (0 : ℂ) ra, DifferentiableOn ℂ (fun s => H s a) (ball (0 : ℂ) r) := by
    intro a ha s hs
    have h := hH s a (mem_ball_zero_iff.mp hs) (mem_ball_zero_iff.mp ha)
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => H p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => H p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  intro a₀ ha₀
  have hq₀ := hqb a₀ ha₀
  have hVcd : ContDiffAt ℂ 1 (fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
      H (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1))) (q a₀, a₀) := by
    refine contDiffAt_cauchyOddP (H := fun p : ℂ × ℂ => H p.1 p.2) hρ hq₀ ?_
    intro t
    exact hH (cpt ρ (t : ℂ)) a₀ (by rw [norm_cpt ρ hρ.le]; exact hρr) (mem_ball_zero_iff.mp ha₀)
  have hqd : DifferentiableAt ℂ (fun a : ℂ => (q a, a)) a₀ :=
    (hq.differentiableAt (isOpen_ball.mem_nhds ha₀)).prodMk differentiableAt_id
  have hcomp := DifferentiableAt.comp (g := fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
      H (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
    (f := fun a : ℂ => (q a, a)) a₀ (hVcd.differentiableAt (by simp)) hqd
  refine ((hcomp.const_mul (-Complex.I)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds ha₀] with a ha
  unfold oddPartI
  rw [← cauchyOdd_eq hρ hρr (hHd a ha) (hqb a ha)]
  rfl

/-- **`Õ_0(-a; a) = 0` for every complex `a`** near `0`: the odd part of the limit amplitude vanishes on the saddle line.
Class: proved (real `a < 0` from `ampB0_oddPartI_saddle`, then the identity theorem in `a`). -/
theorem ampB0_oddPartI_zero : ∃ ρg : ℝ, 0 < ρg ∧ ∀ a : ℂ, ‖a‖ < ρg →
    oddPartI (fun s => ampB0 s a) (-a) = 0 := by
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0_smooth
  obtain ⟨ε, hε, hsad⟩ := ampB0_oddPartI_saddle
  set ρ : ℝ := r₃ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r₃ := by rw [hρ]; linarith
  set ρg : ℝ := min r₃ (ρ ^ 2) with hρg
  have hρgpos : 0 < ρg := lt_min hr₃ (by positivity)
  refine ⟨ρg, hρgpos, ?_⟩
  have hgd : DifferentiableOn ℂ (fun a => oddPartI (fun s => ampB0 s a) (-a)) (ball (0 : ℂ) ρg) := by
    refine differentiableOn_oddPartI_param (H := ampB0) (r := r₃) (ρ := ρ) (ra := ρg) (q := fun a => -a) hρ0 hρr
      (fun s a hs ha => (h₃ s a hs (ha.trans_le (min_le_left _ _))).2)
      (differentiableOn_id.neg) (fun a ha => ?_)
    rw [norm_neg]; exact (mem_ball_zero_iff.mp ha).trans_le (min_le_right _ _)
  have han : AnalyticOnNhd ℂ (fun a => oddPartI (fun s => ampB0 s a) (-a)) (ball (0 : ℂ) ρg) :=
    hgd.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), oddPartI (fun s => ampB0 s z) (-z) = 0 := by
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        show (x : ℂ) ≠ 0
        exact_mod_cast (ne_of_lt hx)
    have h1 := hmap.eventually hcon
    have h2 : ∀ᶠ x : ℝ in 𝓝[<] (0 : ℝ), oddPartI (fun s => ampB0 s (x : ℂ)) (-(x : ℂ)) = 0 := by
      have hnb : Ioo (-(min ε ρg)) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by
        have := lt_min hε hρgpos; linarith)
      filter_upwards [hnb] with x hx
      have hx' : x < 0 := hx.2
      have hxa : |x| < ε := by
        rw [abs_of_neg hx']; have := hx.1; have := min_le_left ε ρg; linarith
      exact (hsad x hx' hxa).2
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact hx1 hx2
  intro a ha
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) ρg).isPreconnected
    (mem_ball_self hρgpos) hfreq (mem_ball_zero_iff.mpr ha)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.oddPartI_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oddPartI_sub

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.differentiableOn_oddPartI_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms differentiableOn_oddPartI_param

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB0_oddPartI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB0_oddPartI_zero

end FormalResearch.ModularBootstrap.FiveTerm
