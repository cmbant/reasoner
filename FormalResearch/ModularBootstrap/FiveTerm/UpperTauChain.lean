module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperSigmaHol
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandBe

/-!
# Cauchy estimates and the real chain rule for `x ↦ Re g(u(x))` (`ETauReg`)

* `norm_deriv_le_of_ball`, `real_chain_bounds`: if `g` is holomorphic and bounded by `M` on `ball 0 ρ` and `u` is a real `C²` function
  with `|u| < ρ/4`, then `H = Re g ∘ u` is `C²` with `|H'| ≤ (2M/ρ)|u'|` and `|H''| ≤ (8M/ρ²) |u'|² + (2M/ρ) |u''|`;
* `sigmaHol_complex_bound`: `‖σ̃(a, β)‖ ≤ C ‖β‖` on a complex bidisc, and `σ̃(·, β)` holomorphic there.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- Cauchy estimate on a ball: `g` holomorphic and bounded by `M` on `ball 0 ρ`, `‖z‖ + R < ρ`: `‖g'(z)‖ ≤ M/R`. -/
lemma norm_deriv_le_of_ball {g : ℂ → ℂ} {ρ M R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hb : ∀ z ∈ ball (0 : ℂ) ρ, ‖g z‖ ≤ M) {z : ℂ} (hR : 0 < R) (hz : ‖z‖ + R < ρ) : ‖deriv g z‖ ≤ M / R := by
  have hsub : closedBall z R ⊆ ball (0 : ℂ) ρ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    linarith
  have hd : DiffContOnCl ℂ g (ball z R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hR.ne']
    exact hg.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd
    (fun w hw => hb w (hsub (sphere_subset_closedBall hw)))

/-- `deriv f` is differentiable where `f` is `C²`. -/
lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  obtain ⟨s, hs, hcds⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨t, hts, ht, hxt⟩ := _root_.mem_nhds_iff.mp hs
  have hdu1 : ContDiffOn ℝ 1 (deriv f) t := (hcds.mono hts).deriv_of_isOpen ht (by norm_num)
  exact ((hdu1.differentiableOn (by norm_num)) x hxt).differentiableAt (ht.mem_nhds hxt)

/-- `t ↦ Re g(t)` is `C²` on the real points of the ball. -/
lemma contDiffAt_re_comp {g : ℂ → ℂ} {ρ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ)) {t : ℝ} (ht : |t| < ρ) :
    ContDiffAt ℝ 2 (fun s : ℝ => (g (s : ℂ)).re) t := by
  have hmem : ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht
  have ha : AnalyticAt ℂ g (t : ℂ) := hg.analyticOnNhd isOpen_ball _ hmem
  have h0 : ContDiffAt ℂ 2 g (t : ℂ) := ha.contDiffAt
  have h1 : ContDiffAt ℝ 2 g ((fun a : ℝ => (a : ℂ)) t) := by
    simpa using h0.restrict_scalars ℝ
  have h2 : ContDiffAt ℝ 2 (fun a : ℝ => g (a : ℂ)) t := h1.comp t Complex.ofRealCLM.contDiff.contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp t h2

/-- **Real chain rule with Cauchy bounds.** -/
theorem real_chain_bounds {g : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hb : ∀ z ∈ ball (0 : ℂ) ρ, ‖g z‖ ≤ M)
    {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) (hux : |u x| < ρ / 4) :
    ContDiffAt ℝ 2 (fun y => (g (u y : ℂ)).re) x ∧
      |deriv (fun y => (g (u y : ℂ)).re) x| ≤ 2 * M / ρ * |deriv u x| ∧
      |deriv (deriv (fun y => (g (u y : ℂ)).re)) x| ≤
        8 * M / ρ ^ 2 * |deriv u x| ^ 2 + 2 * M / ρ * |deriv (deriv u) x| := by
  set r0 : ℝ → ℝ := fun s => (g (s : ℂ)).re with hr0def
  set r1 : ℝ → ℝ := fun s => (deriv g (s : ℂ)).re with hr1def
  set r2 : ℝ → ℝ := fun s => (deriv (deriv g) (s : ℂ)).re with hr2def
  have hgo : DifferentiableOn ℂ (deriv g) (ball 0 ρ) := hg.deriv isOpen_ball
  have hmem : ∀ t : ℝ, |t| < ρ → ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hD0 : ∀ t : ℝ, |t| < ρ → HasDerivAt r0 (r1 t) t := fun t ht =>
    ((hg.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).real_of_complex
  have hD1 : ∀ t : ℝ, |t| < ρ → HasDerivAt r1 (r2 t) t := fun t ht =>
    ((hgo.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).real_of_complex
  -- Cauchy bounds
  have hb1 : ∀ z ∈ ball (0 : ℂ) (ρ / 2), ‖deriv g z‖ ≤ 2 * M / ρ := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have := norm_deriv_le_of_ball hg hb (z := z) (R := ρ / 2) (half_pos hρ) (by linarith)
    calc ‖deriv g z‖ ≤ M / (ρ / 2) := this
      _ = 2 * M / ρ := by field_simp
  have hb2 : ∀ z ∈ ball (0 : ℂ) (ρ / 4), ‖deriv (deriv g) z‖ ≤ 8 * M / ρ ^ 2 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hgo' : DifferentiableOn ℂ (deriv g) (ball 0 (ρ / 2)) := hgo.mono (ball_subset_ball (by linarith))
    have := norm_deriv_le_of_ball hgo' hb1 (z := z) (R := ρ / 4) (by linarith) (by linarith : ‖z‖ + ρ / 4 < ρ / 2)
    calc ‖deriv (deriv g) z‖ ≤ 2 * M / ρ / (ρ / 4) := this
      _ = 8 * M / ρ ^ 2 := by field_simp; ring
  have hR1 : ∀ t : ℝ, |t| < ρ / 2 → |r1 t| ≤ 2 * M / ρ := fun t ht =>
    (Complex.abs_re_le_norm _).trans (hb1 _ (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht))
  have hR2 : ∀ t : ℝ, |t| < ρ / 4 → |r2 t| ≤ 8 * M / ρ ^ 2 := fun t ht =>
    (Complex.abs_re_le_norm _).trans (hb2 _ (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht))
  -- neighbourhood of `x`
  have hcu : ContinuousAt u x := hu.continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, |u y| < ρ / 4 := by
    have := hcu.eventually (Metric.ball_mem_nhds (u x) (show 0 < ρ / 4 - |u x| by linarith))
    filter_upwards [this] with y hy
    rw [Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub (u y) (u x)
    linarith
  have hcdu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hH : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z => r0 (u z)) (r1 (u y) * deriv u y) y := by
    filter_upwards [hnear, hcdu] with y hy1 hy2
    have hdu : HasDerivAt u (deriv u y) y := (hy2.differentiableAt (by simp)).hasDerivAt
    exact (hD0 (u y) (by linarith)).comp y hdu
  have hEq : deriv (fun z => r0 (u z)) =ᶠ[𝓝 x] fun y => r1 (u y) * deriv u y := by
    filter_upwards [hH] with y hy using hy.deriv
  have hx1 : deriv (fun z => r0 (u z)) x = r1 (u x) * deriv u x := hEq.self_of_nhds
  -- second derivative: `deriv u` is differentiable at `x`
  have hdu' : DifferentiableAt ℝ (deriv u) x := differentiableAt_deriv_of_contDiffAt_two hu
  have hdux : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have hd1 : HasDerivAt (fun z => r1 (u z)) (r2 (u x) * deriv u x) x :=
    (hD1 (u x) (by linarith)).comp x hdux.hasDerivAt
  have hprod : HasDerivAt (fun y => r1 (u y) * deriv u y)
      (r2 (u x) * deriv u x * deriv u x + r1 (u x) * deriv (deriv u) x) x :=
    hd1.mul hdu'.hasDerivAt
  have hx2 : deriv (deriv (fun z => r0 (u z))) x =
      r2 (u x) * deriv u x * deriv u x + r1 (u x) * deriv (deriv u) x := by
    rw [hEq.deriv_eq]; exact hprod.deriv
  have hcd : ContDiffAt ℝ 2 (fun z => r0 (u z)) x :=
    (contDiffAt_re_comp hg (by linarith)).comp x hu
  refine ⟨hcd, ?_, ?_⟩
  · rw [hx1, abs_mul]
    exact mul_le_mul_of_nonneg_right (hR1 _ (by linarith)) (abs_nonneg _)
  · rw [hx2]
    have h1 : |r2 (u x) * deriv u x * deriv u x| ≤ 8 * M / ρ ^ 2 * |deriv u x| ^ 2 := by
      rw [abs_mul, abs_mul]
      calc |r2 (u x)| * |deriv u x| * |deriv u x| = |r2 (u x)| * |deriv u x| ^ 2 := by ring
        _ ≤ 8 * M / ρ ^ 2 * |deriv u x| ^ 2 :=
          mul_le_mul_of_nonneg_right (hR2 _ hux) (sq_nonneg _)
    have h2 : |r1 (u x) * deriv (deriv u) x| ≤ 2 * M / ρ * |deriv (deriv u) x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hR1 _ (by linarith)) (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **`‖σ̃(a, β)‖ ≤ C ‖β‖` on a complex bidisc** (`σ̃(a, 0) = 0`), and `σ̃(·, β)` is holomorphic there.  Class: proved. -/
theorem sigmaHol_complex_bound : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    (∀ β : ℂ, ‖β‖ < ρ → DifferentiableOn ℂ (fun a => sigmaHol (a, β)) (ball 0 ρ)) ∧
    ∀ a β : ℂ, ‖a‖ < ρ → ‖β‖ < ρ → ‖sigmaHol (a, β)‖ ≤ C * ‖β‖ := by
  set s₀ : ℝ := 1 / virD0 * (π / (2 * √2)) with hs₀
  have hs₀pos : 0 < s₀ := by positivity [virD0_pos, Real.pi_pos]
  have hc : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => (-(Complex.I * sigmaHol q), q.1)) (0, 0) :=
    ((contDiffAt_const.mul contDiffAt_sigmaHol).neg).prodMk contDiff_fst.contDiffAt
  have h0 : ContDiffAt ℂ ∞ slitSlope ((fun q : ℂ × ℂ => (-(Complex.I * sigmaHol q), q.1)) (0, 0)) := by
    simp only [sigmaHol_zero, mul_zero, neg_zero]
    exact contDiffAt_slitSlope
  have hS : ContinuousAt (fun q : ℂ × ℂ => slitSlope (-(Complex.I * sigmaHol q), q.1)) (0, 0) :=
    (ContDiffAt.comp (g := slitSlope) (f := fun q : ℂ × ℂ => (-(Complex.I * sigmaHol q), q.1)) (0, 0) h0 hc).continuousAt
  have hS0 : (fun q : ℂ × ℂ => slitSlope (-(Complex.I * sigmaHol q), q.1)) (0, 0) = (s₀ : ℂ) := by
    simp only [sigmaHol_zero, mul_zero, neg_zero]
    exact slitSlope_zero
  have hball0 : ball (s₀ : ℂ) (s₀ / 2) ∈ 𝓝 ((fun q : ℂ × ℂ => slitSlope (-(Complex.I * sigmaHol q), q.1)) (0, 0)) := by
    rw [hS0]; exact Metric.ball_mem_nhds _ (half_pos hs₀pos)
  have hcd1 : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 sigmaHol q :=
    (contDiffAt_sigmaHol.of_le (by exact_mod_cast le_top)).eventually (by simp)
  have hev : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)),
      (dist (slitSlope (-(Complex.I * sigmaHol q), q.1)) (s₀ : ℂ) < s₀ / 2 ∧ sigmaEq (sigmaHol q, q) = 0) ∧
        DifferentiableAt ℂ sigmaHol q := by
    filter_upwards [hS.eventually hball0, sigmaHol_eq, hcd1] with q hq1 hq2 hq3
    exact ⟨⟨Metric.mem_ball.mp hq1, hq2⟩, hq3.differentiableAt (by simp)⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : ∀ a β : ℂ, ‖a‖ < ρ → ‖β‖ < ρ → dist (a, β) ((0 : ℂ), (0 : ℂ)) < ρ := by
    intro a β ha hβ
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨ha, hβ⟩
  refine ⟨ρ, 2 / s₀, hρ, by positivity, fun β hβ a ha => ?_, fun a β ha hβ => ?_⟩
  · rw [mem_ball_zero_iff] at ha
    have hd := (hball (hmem a β ha hβ)).2
    have hc2 : DifferentiableAt ℂ (fun a : ℂ => (a, β)) a := (differentiableAt_id.prodMk (differentiableAt_const β))
    exact ((hd.comp a hc2 : DifferentiableAt ℂ (fun a : ℂ => sigmaHol (a, β)) a)).differentiableWithinAt
  · obtain ⟨⟨hdist, heq⟩, -⟩ := hball (hmem a β ha hβ)
    set S : ℂ := slitSlope (-(Complex.I * sigmaHol (a, β)), (a, β).1) with hSdef
    have hSn : s₀ / 2 < ‖S‖ := by
      rw [dist_eq_norm] at hdist
      have h2 := norm_sub_norm_le (s₀ : ℂ) S
      have hn : ‖(s₀ : ℂ)‖ = s₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hs₀pos.le]
      rw [hn, norm_sub_rev] at h2
      linarith
    have hprod : sigmaHol (a, β) * S = β := by
      unfold sigmaEq at heq
      simp only at heq
      linear_combination heq
    have hnorm : ‖sigmaHol (a, β)‖ * ‖S‖ = ‖β‖ := by rw [← norm_mul, hprod]
    have hSpos : 0 < ‖S‖ := lt_trans (half_pos hs₀pos) hSn
    have : ‖sigmaHol (a, β)‖ = ‖β‖ / ‖S‖ := by field_simp; linarith
    rw [this, div_le_iff₀ hSpos]
    have h3 : 2 / s₀ * ‖β‖ * ‖S‖ ≥ 2 / s₀ * ‖β‖ * (s₀ / 2) :=
      mul_le_mul_of_nonneg_left hSn.le (by positivity)
    have e : 2 / s₀ * ‖β‖ * (s₀ / 2) = ‖β‖ := by field_simp
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.real_chain_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms real_chain_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.sigmaHol_complex_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHol_complex_bound

end FormalResearch.ModularBootstrap.FiveTerm
