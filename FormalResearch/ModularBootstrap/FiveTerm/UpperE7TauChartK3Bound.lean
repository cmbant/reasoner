module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK3Hadamard
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK3Log

/-!
# FIVE-U package E7, part 101 (K3 bound, generic layer): uniform derivative bounds for `log a - log (a + ε b)`

Generic facts used by the chart-kernel bounds `UpperE7TauChartK3Bound2`:

* `k3_dslope_add_smul`: `dslope (F + ε G) y x = dslope F y x + ε dslope G y x` when `F`, `G` are differentiable at
  the centre `y` (the centre slot of the divided slope is linear);
* `k3_hadInt_lower`, `k3_dslope_lower`: lower bounds for the Hadamard integral and the divided slope;
* `k3_dslope_deriv_differentiableAt`: `q ↦ ∂_q dslope F c q` is differentiable on the ball;
* `k3_centre_facts`: value and first two `q`-derivative bounds of `dslope F c` on a ball;
* `k3_chart_lower`, `k3_chart_val`, `k3_chart_d1`, `k3_chart_d2`, `k3_F2_bound`: for functions `a, b` with
  `1/2 ≤ a` and `ε N₀ ≤ 1/4`, the function `log a - log (a + ε b)` has value bound `4 ε N₀`, first-derivative
  bound `16 ε (M₁ N₀ + N₁ M₀)` and second-derivative bound `C ε`, all uniform in `ε ∈ (0, 1]`.

Class: proved (no hypotheses beyond those stated; no numerical input).
-/

@[expose] public section

open Filter Topology Set Metric MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.Special

/-- Linearity of the centre slot of the divided slope, at a centre where both functions are differentiable. -/
lemma k3_dslope_add_smul {F G : ℝ → ℝ} {ε y x : ℝ} (hF : DifferentiableAt ℝ F y)
    (hG : DifferentiableAt ℝ G y) :
    dslope (fun s => F s + ε * G s) y x = dslope F y x + ε * dslope G y x := by
  by_cases h : x = y
  · subst h
    have h : HasDerivAt (fun s => F s + ε * G s) (deriv F x + ε * deriv G x) x :=
      hF.hasDerivAt.add (hG.hasDerivAt.const_mul ε)
    rw [dslope_same, dslope_same, dslope_same, h.deriv]
  · simp only [dslope_of_ne _ h, slope_def_field]
    ring

/-- Lower bound for a Hadamard integral with constant weight `1`. -/
lemma k3_hadInt_lower {K : ℝ → ℝ} {c ρ q m : ℝ} (hK : ContinuousOn K (ball c ρ))
    (hKm : ∀ s ∈ ball c ρ, m ≤ K s) (hq : q ∈ ball c ρ) :
    m ≤ hadInt (fun _ => 1) K c q := by
  have hint : IntervalIntegrable (fun t => (fun _ : ℝ => (1 : ℝ)) t * K (c + t * (q - c))) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hadInt_cont_t (w := fun _ => 1) continuous_const hK hq)
  unfold hadInt
  calc m = ∫ _ in (0 : ℝ)..1, m := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t * K (c + t * (q - c)) :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
          (fun t ht => by simpa using hKm _ (hadInt_mem_ball hq ht))

/-- Lower bound for the divided slope on a ball, from a lower bound on the derivative. -/
lemma k3_dslope_lower {F : ℝ → ℝ} {c ρ q m : ℝ} (hF : ContDiffOn ℝ 1 F (ball c ρ))
    (hFm : ∀ s ∈ ball c ρ, m ≤ deriv F s) (hq : q ∈ ball c ρ) : m ≤ dslope F c q := by
  rw [dslope_eq_hadInt hF hq]
  exact k3_hadInt_lower (hF.continuousOn_deriv_of_isOpen isOpen_ball le_rfl) hFm hq

/-- The first `q`-derivative of `dslope F c` is differentiable on the ball (`C^3` input). -/
lemma k3_dslope_deriv_differentiableAt {F : ℝ → ℝ} {c ρ q : ℝ} (hF : ContDiffOn ℝ 3 F (ball c ρ))
    (hq : q ∈ ball c ρ) : DifferentiableAt ℝ (deriv (dslope F c)) q := by
  have hF2 : ContDiffOn ℝ 2 F (ball c ρ) := hF.of_le (by norm_num)
  have hK1 : ContDiffOn ℝ 2 (deriv F) (ball c ρ) := hF.deriv_of_isOpen isOpen_ball (by norm_num)
  have hK2 : ContDiffOn ℝ 1 (deriv (deriv F)) (ball c ρ) := hK1.deriv_of_isOpen isOpen_ball (by norm_num)
  have hev : deriv (dslope F c) =ᶠ[𝓝 q] hadInt (fun t => t * 1) (deriv (deriv F)) c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun x hx => (k3_dslope_hasDerivAt_q hF2 hx).deriv
  have h := hasDerivAt_hadInt (w := fun t => t * 1) (continuous_id.mul continuous_const) hK2 hq
  exact h.differentiableAt.congr_of_eventuallyEq hev

/-- Value and `q`-derivative bounds of `dslope F c` on a ball, with a lower bound. -/
lemma k3_centre_facts {F : ℝ → ℝ} {c R q M0 M1 M2 m : ℝ} (hF : ContDiffOn ℝ 3 F (ball c R))
    (hq : q ∈ ball c R) (hm : ∀ s ∈ ball c R, m ≤ deriv F s)
    (h0 : ∀ s ∈ ball c R, |deriv F s| ≤ M0) (h1 : ∀ s ∈ ball c R, |deriv (deriv F) s| ≤ M1)
    (h2 : ∀ s ∈ ball c R, |deriv (deriv (deriv F)) s| ≤ M2) :
    m ≤ dslope F c q ∧ |dslope F c q| ≤ M0 ∧ |deriv (dslope F c) q| ≤ M1 ∧
      |deriv (deriv (dslope F c)) q| ≤ M2 ∧ DifferentiableAt ℝ (dslope F c) q ∧
      DifferentiableAt ℝ (deriv (dslope F c)) q := by
  have hF1 : ContDiffOn ℝ 1 F (ball c R) := hF.of_le (by norm_num)
  have hF2 : ContDiffOn ℝ 2 F (ball c R) := hF.of_le (by norm_num)
  have hval : |dslope F c q| ≤ M0 := by
    rw [dslope_eq_hadInt hF1 hq]
    exact k3_hadInt_bound (w := fun _ => 1) (fun t _ => by simp) h0 hq
  have hd := k3_dslope_hasDerivAt_q hF2 hq
  exact ⟨k3_dslope_lower hF1 hm hq, hval, k3_dslope_q_deriv1_bound hF2 h1 hq,
    k3_dslope_q_deriv2_bound hF h2 hq, hd.differentiableAt, k3_dslope_deriv_differentiableAt hF hq⟩

/-- Lower bounds for the chart slopes: `1/4 ≤ a` and `1/4 ≤ a + ε b` on `U`. -/
lemma k3_chart_lower {U : Set ℝ} {a b : ℝ → ℝ} {ε N0 : ℝ} (hε1 : ε ≤ 1) (hε : 0 < ε)
    (hlow : ∀ s ∈ U, 1 / 2 ≤ a s) (hεN : ε * N0 ≤ 1 / 4) (hN0 : ∀ s ∈ U, |b s| ≤ N0) :
    ∀ t ∈ U, 1 / 4 ≤ a t ∧ 1 / 4 ≤ a t + ε * b t := by
  intro t ht
  have hεb : |ε * b t| ≤ N0 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans (hN0 t ht)
  have hεb' : |ε * b t| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hN0 t ht) hε.le).trans hεN
  have := abs_le.mp hεb'
  exact ⟨by linarith [hlow t ht], by linarith [hlow t ht, this.1]⟩

/-- Value bound: `|log a - log (a + ε b)| ≤ 4 (ε N₀)`. -/
theorem k3_chart_val {U : Set ℝ} {a b : ℝ → ℝ} {ε N0 : ℝ} (hε1 : ε ≤ 1) (hε : 0 < ε)
    (hlow : ∀ s ∈ U, 1 / 2 ≤ a s) (hεN : ε * N0 ≤ 1 / 4) (hN0 : ∀ s ∈ U, |b s| ≤ N0) :
    ∀ t ∈ U, |Real.log (a t) - Real.log (a t + ε * b t)| ≤ 4 * (ε * N0) := by
  intro t ht
  obtain ⟨h1, h2⟩ := k3_chart_lower hε1 hε hlow hεN hN0 t ht
  have hεb : |ε * b t| ≤ ε * N0 := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hN0 t ht) hε.le
  have := k3_logdiff_abs_le h1 h2
  linarith

/-- First derivative of `log a - log (a + ε b)` on `U`, with the bound `16 ε (M₁ N₀ + N₁ M₀)`. -/
theorem k3_chart_d1 {U : Set ℝ} {a a1 b b1 : ℝ → ℝ} {ε M0 M1 N0 N1 : ℝ} (hε1 : ε ≤ 1) (hε : 0 < ε)
    (ha : ∀ s ∈ U, HasDerivAt a (a1 s) s) (hb : ∀ s ∈ U, HasDerivAt b (b1 s) s)
    (hlow : ∀ s ∈ U, 1 / 2 ≤ a s) (hεN : ε * N0 ≤ 1 / 4)
    (hM0 : ∀ s ∈ U, |a s| ≤ M0) (hM1 : ∀ s ∈ U, |a1 s| ≤ M1)
    (hN0 : ∀ s ∈ U, |b s| ≤ N0) (hN1 : ∀ s ∈ U, |b1 s| ≤ N1) :
    ∀ t ∈ U, HasDerivAt (fun s => Real.log (a s) - Real.log (a s + ε * b s))
        (ε * (a1 t * b t - b1 t * a t) / (a t * (a t + ε * b t))) t ∧
      |ε * (a1 t * b t - b1 t * a t) / (a t * (a t + ε * b t))| ≤ 16 * ε * (M1 * N0 + N1 * M0) := by
  intro t ht
  obtain ⟨h1, h2⟩ := k3_chart_lower hε1 hε hlow hεN hN0 t ht
  have hA : a t ≠ 0 := by linarith [hlow t ht]
  have hS : a t + ε * b t ≠ 0 := by linarith
  refine ⟨k3_logdiff_hasDerivAt1 ha hb ht hA hS, ?_⟩
  have := k3_logdiff_deriv_bound1 h1 h2 (hM1 t ht) (hN0 t ht) (hN1 t ht) (hM0 t ht)
  rw [abs_of_pos hε] at this
  exact this

/-- Nonnegativity and the second-derivative numerator bound. -/
theorem k3_F2_bound {a a1 a2 b b1 b2 : ℝ} {ε M0 M1 M2 N0 N1 N2 : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ha : 1 / 4 ≤ a) (hS : 1 / 4 ≤ a + ε * b) (hM0 : |a| ≤ M0) (hM1 : |a1| ≤ M1) (hM2 : |a2| ≤ M2)
    (hN0 : |b| ≤ N0) (hN1 : |b1| ≤ N1) (hN2 : |b2| ≤ N2) :
    |ε * ((a2 * b - b2 * a) * (a * (a + ε * b)) - (a1 * b - b1 * a) * (a1 * (a + ε * b) + a * (a1 + ε * b1)))
        / (a * (a + ε * b)) ^ 2| ≤
      256 * ε * ((M2 * N0 + N2 * M0) * (M0 * (M0 + N0)) +
        (M1 * N0 + N1 * M0) * (M1 * (M0 + N0) + M0 * (M1 + N1))) := by
  have hM0' : 0 ≤ M0 := (abs_nonneg a).trans hM0
  have hM1' : 0 ≤ M1 := (abs_nonneg a1).trans hM1
  have hM2' : 0 ≤ M2 := (abs_nonneg a2).trans hM2
  have hN0' : 0 ≤ N0 := (abs_nonneg b).trans hN0
  have hN1' : 0 ≤ N1 := (abs_nonneg b1).trans hN1
  have hN2' : 0 ≤ N2 := (abs_nonneg b2).trans hN2
  -- bounds on the slopes `a + ε b`, `a1 + ε b1` and the products
  have hεb : |ε * b| ≤ N0 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans hN0
  have hεb1 : |ε * b1| ≤ N1 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans hN1
  have hS' : |a + ε * b| ≤ M0 + N0 := (abs_add_le _ _).trans (add_le_add hM0 hεb)
  have hS1' : |a1 + ε * b1| ≤ M1 + N1 := (abs_add_le _ _).trans (add_le_add hM1 hεb1)
  have hD : 1 / 16 ≤ a * (a + ε * b) := by nlinarith
  have hD2 : 1 / 256 ≤ (a * (a + ε * b)) ^ 2 := by nlinarith
  have hDb : |a * (a + ε * b)| ≤ M0 * (M0 + N0) := by
    rw [abs_mul]; exact mul_le_mul hM0 hS' (abs_nonneg _) hM0'
  have hD1b : |a1 * (a + ε * b) + a * (a1 + ε * b1)| ≤ M1 * (M0 + N0) + M0 * (M1 + N1) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hM1 hS' (abs_nonneg _) hM1'
    · rw [abs_mul]; exact mul_le_mul hM0 hS1' (abs_nonneg _) hM0'
  have hP2 : |a2 * b - b2 * a| ≤ M2 * N0 + N2 * M0 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hM2 hN0 (abs_nonneg _) hM2'
    · rw [abs_mul]; exact mul_le_mul hN2 hM0 (abs_nonneg _) hN2'
  have hP1 : |a1 * b - b1 * a| ≤ M1 * N0 + N1 * M0 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hM1 hN0 (abs_nonneg _) hM1'
    · rw [abs_mul]; exact mul_le_mul hN1 hM0 (abs_nonneg _) hN1'
  have hX : |(a2 * b - b2 * a) * (a * (a + ε * b)) - (a1 * b - b1 * a) * (a1 * (a + ε * b) + a * (a1 + ε * b1))|
      ≤ (M2 * N0 + N2 * M0) * (M0 * (M0 + N0)) + (M1 * N0 + N1 * M0) * (M1 * (M0 + N0) + M0 * (M1 + N1)) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hP2 hDb (abs_nonneg _) (add_nonneg (mul_nonneg hM2' hN0') (mul_nonneg hN2' hM0'))
    · rw [abs_mul]
      exact mul_le_mul hP1 (hD1b) (abs_nonneg _) (add_nonneg (mul_nonneg hM1' hN0') (mul_nonneg hN1' hM0'))
  have hB0 : 0 ≤ (M2 * N0 + N2 * M0) * (M0 * (M0 + N0)) +
      (M1 * N0 + N1 * M0) * (M1 * (M0 + N0) + M0 * (M1 + N1)) :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hM2' hN0') (mul_nonneg hN2' hM0'))
      (mul_nonneg hM0' (add_nonneg hM0' hN0')))
      (mul_nonneg (add_nonneg (mul_nonneg hM1' hN0') (mul_nonneg hN1' hM0'))
        (add_nonneg (mul_nonneg hM1' (add_nonneg hM0' hN0')) (mul_nonneg hM0' (add_nonneg hM1' hN1'))))
  have hDpos : 0 < (a * (a + ε * b)) ^ 2 := by linarith
  rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos hDpos, div_le_iff₀ hDpos]
  have h1 := mul_le_mul_of_nonneg_left hX hε.le
  have h2 := mul_nonneg (mul_nonneg hε.le hB0) (by linarith : (0 : ℝ) ≤ 256 * (a * (a + ε * b)) ^ 2 - 1)
  nlinarith

/-- Second derivative of `log a - log (a + ε b)` on `U`: `deriv (deriv K) t = F₂ t` and `|F₂ t| ≤ C ε`. -/
theorem k3_chart_d2 {U : Set ℝ} (hU : IsOpen U) {a a1 a2 b b1 b2 : ℝ → ℝ} {ε M0 M1 M2 N0 N1 N2 : ℝ}
    (hε1 : ε ≤ 1) (hε : 0 < ε)
    (ha : ∀ s ∈ U, HasDerivAt a (a1 s) s) (ha1 : ∀ s ∈ U, HasDerivAt a1 (a2 s) s)
    (hb : ∀ s ∈ U, HasDerivAt b (b1 s) s) (hb1 : ∀ s ∈ U, HasDerivAt b1 (b2 s) s)
    (hlow : ∀ s ∈ U, 1 / 2 ≤ a s) (hεN : ε * N0 ≤ 1 / 4)
    (hM0 : ∀ s ∈ U, |a s| ≤ M0) (hM1 : ∀ s ∈ U, |a1 s| ≤ M1) (hM2 : ∀ s ∈ U, |a2 s| ≤ M2)
    (hN0 : ∀ s ∈ U, |b s| ≤ N0) (hN1 : ∀ s ∈ U, |b1 s| ≤ N1) (hN2 : ∀ s ∈ U, |b2 s| ≤ N2) :
    ∀ t ∈ U, deriv (deriv (fun s => Real.log (a s) - Real.log (a s + ε * b s))) t =
        ε * ((a2 t * b t - b2 t * a t) * (a t * (a t + ε * b t))
          - (a1 t * b t - b1 t * a t) * (a1 t * (a t + ε * b t) + a t * (a1 t + ε * b1 t)))
          / (a t * (a t + ε * b t)) ^ 2 ∧
      |deriv (deriv (fun s => Real.log (a s) - Real.log (a s + ε * b s))) t| ≤
        256 * ε * ((M2 * N0 + N2 * M0) * (M0 * (M0 + N0)) +
          (M1 * N0 + N1 * M0) * (M1 * (M0 + N0) + M0 * (M1 + N1))) := by
  intro t ht
  obtain ⟨h1, h2⟩ := k3_chart_lower hε1 hε hlow hεN hN0 t ht
  have hA : a t ≠ 0 := by linarith [hlow t ht]
  have hS : a t + ε * b t ≠ 0 := by linarith
  have hev : deriv (fun s => Real.log (a s) - Real.log (a s + ε * b s)) =ᶠ[𝓝 t]
      fun s => ε * (a1 s * b s - b1 s * a s) / (a s * (a s + ε * b s)) :=
    Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs =>
      (k3_logdiff_hasDerivAt1 ha hb hs (by linarith [hlow s hs]) (by
        obtain ⟨p, q⟩ := k3_chart_lower hε1 hε hlow hεN hN0 s hs
        linarith)).deriv
  have h2d := k3_logdiff_hasDerivAt2 ha ha1 hb hb1 ht hA hS
  refine ⟨hev.deriv_eq.trans h2d.deriv, ?_⟩
  rw [hev.deriv_eq, h2d.deriv]
  exact k3_F2_bound hε hε1 h1 h2 (hM0 t ht) (hM1 t ht) (hM2 t ht) (hN0 t ht) (hN1 t ht) (hN2 t ht)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chart_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chart_val

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chart_d1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chart_d1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chart_d2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chart_d2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_centre_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_centre_facts

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_dslope_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_dslope_add_smul

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
