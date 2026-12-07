module

public import Mathlib

/-!
# SPIN-Z Part L (L3b): the tip expansion `eq:L29a`, `eq:L29b` (abstract form)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, "The two tip expansions".
For a real slit function `f` on `(0,1)` and `G` holomorphic in `z = v^2` near `0` with
`G(v^2) = f(v)` for small `v`, the function
`W(ζ) = (2/π)[G(-ζ²) arctan ζ - ζ ∫_0^1 (f(v) - G(-ζ²))/(v²+ζ²) dv]`
is odd and holomorphic on `|ζ| < r`, with `W(ζ) = c₁ ζ + c₃ ζ³ + O(|ζ|⁵)` and `c₁`, `c₃` the plain
integrals of the paper; the `O` constant depends only on `(r, M, N)` (sup of `G`, `L¹` norm of `f`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ


lemma arctan_neg_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : Complex.arctan (-z) = -Complex.arctan z := by
  have h1 := Complex.hasSum_arctan hz
  have h2 := Complex.hasSum_arctan (z := -z) (by simpa using hz)
  have h3 := h1.neg
  refine h2.unique ?_
  convert h3 using 1
  funext n
  rw [(odd_two_mul_add_one n).neg_pow z]; ring

/-- Taylor remainder of `arctan` -/
lemma norm_arctan_sub_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.arctan z - (z - z ^ 3 / 3)‖ ≤ ‖z‖ ^ 5 / (1 - ‖z‖ ^ 2) := by
  have h1 := Complex.hasSum_arctan hz
  have h2 := (hasSum_nat_add_iff' 2).mpr h1
  have hsum2 : ∑ i ∈ Finset.range 2, ((-1:ℂ) ^ i * z ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℂ)) =
      z - z ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum2] at h2
  rw [← h2.tsum_eq]
  have hq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hgeom : HasSum (fun n : ℕ => ‖z‖ ^ 5 * (‖z‖ ^ 2) ^ n) (‖z‖ ^ 5 / (1 - ‖z‖ ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hq).mul_left (‖z‖ ^ 5)
    simpa [div_eq_mul_inv] using this
  have hterm : ∀ n : ℕ, ‖(-1:ℂ) ^ (n + 2) * z ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1 : ℕ) : ℂ)‖ ≤
      ‖z‖ ^ 5 * (‖z‖ ^ 2) ^ n := by
    intro n
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hd : (1:ℝ) ≤ ‖((2 * (n + 2) + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
    have : ‖z‖ ^ (2 * (n + 2) + 1) = ‖z‖ ^ 5 * (‖z‖ ^ 2) ^ n := by rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [this]
    exact div_le_self (by positivity) hd
  have hs : Summable (fun n : ℕ => ‖(-1:ℂ) ^ (n + 2) * z ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1 : ℕ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom.summable
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← hgeom.tsum_eq]
  exact hs.tsum_le_tsum hterm hgeom.summable

/-- `K = (G - G(0) - G'(0) z) / z²`, the second divided difference of `G` at `0`. -/
noncomputable def tipK (G : ℂ → ℂ) : ℂ → ℂ := dslope (dslope G 0) 0

lemma tipK_diff {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball 0 (4 * ρ))) :
    DifferentiableOn ℂ (tipK G) (ball 0 (4 * ρ)) := by
  have hn : ball (0 : ℂ) (4 * ρ) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by positivity)
  exact (differentiableOn_dslope hn).2 ((differentiableOn_dslope hn).2 hG)

lemma tipK_taylor (G : ℂ → ℂ) (z : ℂ) :
    G z = G 0 + deriv G 0 * z + z ^ 2 * tipK G z := by
  have h1 := sub_smul_dslope G 0 z
  have h2 := sub_smul_dslope (dslope G 0) 0 z
  simp only [sub_zero, smul_eq_mul, dslope_same] at h1 h2
  unfold tipK
  linear_combination (-1 : ℂ) * h1 - z * h2

lemma norm_deriv_G_zero_le {G : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hG : DifferentiableOn ℂ G (ball 0 (4 * ρ))) (hM : ∀ z ∈ ball (0 : ℂ) (4 * ρ), ‖G z‖ ≤ M) :
    ‖deriv G 0‖ ≤ M / (3 * ρ) := by
  have hsub : closedBall (0 : ℂ) (3 * ρ) ⊆ ball 0 (4 * ρ) := closedBall_subset_ball (by linarith)
  have hd : DiffContOnCl ℂ G (ball 0 (3 * ρ)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by positivity)]
    exact hG.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz)))

lemma tipK_bound {G : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hG : DifferentiableOn ℂ G (ball 0 (4 * ρ))) (hM : ∀ z ∈ ball (0 : ℂ) (4 * ρ), ‖G z‖ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) (3 * ρ), ‖tipK G z‖ ≤ M / (3 * ρ ^ 2) := by
  have hsub : closedBall (0 : ℂ) (3 * ρ) ⊆ ball 0 (4 * ρ) := closedBall_subset_ball (by linarith)
  have hKd := tipK_diff hρ hG
  have hd : DiffContOnCl ℂ (tipK G) (ball 0 (3 * ρ)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by positivity)]
    exact hKd.mono hsub
  have hG1 := norm_deriv_G_zero_le hρ hG hM
  have hM0 : ‖G 0‖ ≤ M := hM 0 (by simp; positivity)
  intro z hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (3 * ρ)) isBounded_ball hd ?_
    (by rwa [closure_ball _ (by positivity)])
  intro z hz
  rw [frontier_ball _ (by positivity)] at hz
  have hzn : ‖z‖ = 3 * ρ := by simpa using hz
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzn; simp at hzn; linarith
  have htay := tipK_taylor G z
  have hKz : tipK G z = (G z - G 0 - deriv G 0 * z) / z ^ 2 := by
    field_simp; linear_combination (-1 : ℂ) * htay
  rw [hKz, norm_div, norm_pow, hzn]
  have hGz : ‖G z‖ ≤ M := hM z (hsub (sphere_subset_closedBall hz))
  have hnum : ‖G z - G 0 - deriv G 0 * z‖ ≤ 3 * M := by
    calc ‖G z - G 0 - deriv G 0 * z‖ ≤ ‖G z - G 0‖ + ‖deriv G 0 * z‖ := norm_sub_le _ _
      _ ≤ (‖G z‖ + ‖G 0‖) + ‖deriv G 0‖ * ‖z‖ := by
          gcongr; exact norm_sub_le _ _; exact (norm_mul _ _).le
      _ ≤ (M + M) + M / (3 * ρ) * (3 * ρ) := by
          have := mul_le_mul hG1 hzn.le (norm_nonneg _) ((norm_nonneg _).trans hG1)
          linarith
      _ = 3 * M := by field_simp; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ρ]


/-- Holomorphy of a parameter integral over a measurable set, with local uniform integrable
majorants (the derivative is bounded by Cauchy's estimate). -/
lemma differentiableOn_setIntegral_param {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ}
    {F : ℂ → ℝ → ℂ}
    (hmeas : ∀ ζ ∈ ball (0 : ℂ) R, AEStronglyMeasurable (F ζ) (volume.restrict s))
    (hdiff : ∀ v ∈ s, DifferentiableOn ℂ (fun ζ => F ζ v) (ball 0 R))
    (hbd : ∀ t : ℝ, t < R → ∃ B : ℝ → ℝ, Integrable B (volume.restrict s) ∧
      ∀ v ∈ s, ∀ ζ ∈ closedBall (0 : ℂ) t, ‖F ζ v‖ ≤ B v) :
    DifferentiableOn ℂ (fun ζ => ∫ v in s, F ζ v) (ball 0 R) := by
  intro ζ0 hζ0
  have hn0 : ‖ζ0‖ < R := by simpa using hζ0
  set t1 := (‖ζ0‖ + R) / 2 with ht1
  set t2 := (t1 + R) / 2 with ht2
  have h01 : ‖ζ0‖ < t1 := by rw [ht1]; linarith
  have h12 : t1 < t2 := by rw [ht2, ht1]; linarith
  have h2R : t2 < R := by rw [ht2, ht1]; linarith
  obtain ⟨B, hBi, hB⟩ := hbd t2 h2R
  set ε := t1 - ‖ζ0‖ with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set r' := t2 - t1 with hr'
  have hr'pos : 0 < r' := by rw [hr']; linarith
  have hball : ball ζ0 ε ⊆ ball 0 R := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z ζ0
    have := norm_sub_norm_le z ζ0
    have : ‖z‖ ≤ ‖ζ0‖ + ‖z - ζ0‖ := by
      have := norm_add_le ζ0 (z - ζ0); simpa using this
    linarith
  have hderiv_bd : ∀ v ∈ s, ∀ ζ ∈ ball ζ0 ε, ‖deriv (fun ζ => F ζ v) ζ‖ ≤ B v / r' := by
    intro v hv ζ hζ
    have hζn : ‖ζ‖ ≤ t1 := by
      rw [mem_ball, dist_eq_norm] at hζ
      have : ‖ζ‖ ≤ ‖ζ0‖ + ‖ζ - ζ0‖ := by
        have := norm_add_le ζ0 (ζ - ζ0); simpa [add_comm] using this
      linarith
    have hsub : closedBall ζ r' ⊆ ball 0 R := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have : ‖z‖ ≤ ‖ζ‖ + ‖z - ζ‖ := by
        have := norm_add_le ζ (z - ζ); simpa using this
      linarith
    have hd : DiffContOnCl ℂ (fun ζ => F ζ v) (ball ζ r') := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hr'pos.ne']
      exact (hdiff v hv).mono hsub
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'pos hd ?_
    intro z hz
    apply hB v hv
    rw [mem_closedBall, dist_zero_right]
    rw [mem_sphere, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖ζ‖ + ‖z - ζ‖ := by
      have := norm_add_le ζ (z - ζ); simpa using this
    linarith
  -- measurability of the derivative at ζ0 via difference quotients
  have hF'meas : AEStronglyMeasurable (fun v => deriv (fun ζ => F ζ v) ζ0)
      (volume.restrict s) := by
    let h : ℕ → ℂ := fun n => ((ε / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hmem : ∀ n, ζ0 + h n ∈ ball (0 : ℂ) R := by
      intro n
      apply hball
      rw [mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, h, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      have : ε / 2 / ((n : ℝ) + 1) ≤ ε / 2 := div_le_self (by positivity) (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
      linarith
    have hf : ∀ n, AEStronglyMeasurable (fun v => (h n)⁻¹ * (F (ζ0 + h n) v - F ζ0 v))
        (volume.restrict s) := fun n =>
      (((hmeas _ (hmem n)).sub (hmeas ζ0 hζ0))).const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop hf ?_
    rw [ae_restrict_iff' hs]
    refine Eventually.of_forall fun v hv => ?_
    have hdv : HasDerivAt (fun ζ => F ζ v) (deriv (fun ζ => F ζ v) ζ0) ζ0 :=
      (((hdiff v hv).differentiableAt (isOpen_ball.mem_nhds hζ0))).hasDerivAt
    have := hdv.tendsto_slope_zero
    have hh : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => ε / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 2)
        have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [Function.comp_def, h, div_eq_mul_inv] using h1
      · simp only [h, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact (this.comp hh)
  have hmeasF : ∀ᶠ ζ in 𝓝 ζ0, AEStronglyMeasurable (F ζ) (volume.restrict s) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hζ0) (fun ζ hζ => hmeas ζ hζ)
  have hFint : Integrable (F ζ0) (volume.restrict s) := by
    refine Integrable.mono' hBi (hmeas ζ0 hζ0) ?_
    rw [ae_restrict_iff' hs]
    exact Eventually.of_forall fun v hv => hB v hv ζ0 (by simp; linarith)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F' := fun ζ v => deriv (fun ζ => F ζ v) ζ) (bound := fun v => B v / r')
    (ball_mem_nhds ζ0 hεpos) hmeasF hFint
    hF'meas ?_ (hBi.div_const _) ?_
  · exact this.2.differentiableAt.differentiableWithinAt
  · rw [ae_restrict_iff' hs]
    exact Eventually.of_forall fun v hv ζ hζ => hderiv_bd v hv ζ hζ
  · rw [ae_restrict_iff' hs]
    exact Eventually.of_forall fun v hv ζ hζ =>
      ((hdiff v hv).differentiableAt (isOpen_ball.mem_nhds (hball hζ))).hasDerivAt


section KBounds
variable {G : ℂ → ℂ} {ρ M : ℝ}

lemma tipK_deriv_bound (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball 0 (4 * ρ)))
    (hM : ∀ z ∈ ball (0 : ℂ) (4 * ρ), ‖G z‖ ≤ M) :
    ∀ w ∈ closedBall (0 : ℂ) (2 * ρ), ‖deriv (tipK G) w‖ ≤ M / (3 * ρ ^ 2) / ρ := by
  intro w hw
  have hsub : closedBall w ρ ⊆ closedBall 0 (3 * ρ) := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall, dist_zero_right] at hw
    rw [dist_zero_right]; linarith
  have hsub2 : closedBall (0 : ℂ) (3 * ρ) ⊆ ball 0 (4 * ρ) := closedBall_subset_ball (by linarith)
  have hd : DiffContOnCl ℂ (tipK G) (ball w ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hρ.ne']
    exact (tipK_diff hρ hG).mono (hsub.trans hsub2)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd
    (fun z hz => tipK_bound hρ hG hM z (hsub (sphere_subset_closedBall hz)))

lemma tipK_lip (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball 0 (4 * ρ)))
    (hM : ∀ z ∈ ball (0 : ℂ) (4 * ρ), ‖G z‖ ≤ M) {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) (2 * ρ))
    (hb : b ∈ closedBall (0 : ℂ) (2 * ρ)) :
    ‖tipK G b - tipK G a‖ ≤ M / (3 * ρ ^ 2) / ρ * ‖b - a‖ := by
  have hsub : closedBall (0 : ℂ) (2 * ρ) ⊆ ball 0 (4 * ρ) := closedBall_subset_ball (by linarith)
  exact (convex_closedBall (0 : ℂ) (2 * ρ)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => ((tipK_diff hρ hG).differentiableAt (isOpen_ball.mem_nhds (hsub hx))))
    (tipK_deriv_bound hρ hG hM) ha hb

lemma norm_dslope_tipK_le (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball 0 (4 * ρ)))
    (hM : ∀ z ∈ ball (0 : ℂ) (4 * ρ), ‖G z‖ ≤ M) {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) (2 * ρ))
    (hb : b ∈ closedBall (0 : ℂ) (2 * ρ)) :
    ‖dslope (tipK G) a b‖ ≤ M / (3 * ρ ^ 2) / ρ := by
  by_cases hab : b = a
  · subst hab; rw [dslope_same]; exact tipK_deriv_bound hρ hG hM b hb
  · rw [dslope_of_ne _ hab, slope_def_field, norm_div]
    have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    rw [div_le_iff₀ hpos]
    exact tipK_lip hρ hG hM ha hb

lemma differentiableOn_dslope_tipK (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball 0 (4 * ρ)))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) (4 * ρ)) :
    DifferentiableOn ℂ (dslope (tipK G) a) (ball 0 (4 * ρ)) :=
  (differentiableOn_dslope (isOpen_ball.mem_nhds ha)).2 (tipK_diff hρ hG)

end KBounds

/-- `arctan` is differentiable on the open unit disc. -/
lemma differentiableAt_arctan_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ Complex.arctan z := by
  unfold Complex.arctan
  have h1 : 1 - z * I ≠ 0 := by
    intro h
    have : ‖z * I‖ = 1 := by
      have : z * I = 1 := by linear_combination -h
      rw [this]; simp
    simp at this; linarith
  have hslit : (1 + z * I) / (1 - z * I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.div_re]
    have hn : 0 < Complex.normSq (1 - z * I) := Complex.normSq_pos.2 h1
    have : 0 < (1 + z * I).re * (1 - z * I).re + (1 + z * I).im * (1 - z * I).im := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, Complex.add_im, Complex.sub_im, Complex.one_im,
        Complex.mul_im, zero_sub, zero_add, add_zero]
      have : z.re ^ 2 + z.im ^ 2 < 1 := by
        have := Complex.sq_norm z
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg z]
      nlinarith
    have e : (1 + z * I).re * (1 - z * I).re / Complex.normSq (1 - z * I) +
        (1 + z * I).im * (1 - z * I).im / Complex.normSq (1 - z * I) =
        ((1 + z * I).re * (1 - z * I).re + (1 + z * I).im * (1 - z * I).im) /
          Complex.normSq (1 - z * I) := by ring
    rw [e]; positivity
  have hd : DifferentiableAt ℂ (fun z : ℂ => (1 + z * I) / (1 - z * I)) z :=
    ((differentiableAt_const _).add (differentiableAt_id.mul_const _)).div
      ((differentiableAt_const _).sub (differentiableAt_id.mul_const _)) h1
  exact (hd.clog hslit).const_mul _

/-! ### The tip function `W` and its ingredients -/

/-- The paper's `𝒲` (`eq:L29a`) for the slit function `f` with holomorphic continuation `G`
in `z = v²`: `(2/π)[G(-ζ²) arctan ζ - ζ ∫₀¹ (f(v) - G(-ζ²))/(v² + ζ²) dv]`. -/
noncomputable def tipW (G : ℂ → ℂ) (f : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  (2 / (π : ℂ)) * (G (-ζ ^ 2) * Complex.arctan ζ -
    ζ * ∫ v in Ioo (0 : ℝ) 1, (((f v : ℝ) : ℂ) - G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2))

/-- `H(v) = (g(v) - f₂ v²) / v⁴`, `g = f - f(0)`, `f₂ = G'(0)`. -/
noncomputable def tipH (G : ℂ → ℂ) (f : ℝ → ℝ) (v : ℝ) : ℂ :=
  (((f v : ℝ) : ℂ) - G 0 - deriv G 0 * (v : ℂ) ^ 2) / (v : ℂ) ^ 4

noncomputable def tipI0 (G : ℂ → ℂ) (f : ℝ → ℝ) : ℂ :=
  ∫ v in Ioo (0 : ℝ) 1, (((f v : ℝ) : ℂ) - G 0) / (v : ℂ) ^ 2

noncomputable def tipI1 (G : ℂ → ℂ) (f : ℝ → ℝ) : ℂ := ∫ v in Ioo (0 : ℝ) 1, tipH G f v

/-- `c₁ = (2/π)[f₀ - ∫₀¹ g/v² dv]` -/
noncomputable def tipC1 (G : ℂ → ℂ) (f : ℝ → ℝ) : ℂ := (2 / (π : ℂ)) * (G 0 - tipI0 G f)

/-- `c₃ = (2/π)[-f₀/3 - f₂ + ∫₀¹ H dv]` -/
noncomputable def tipC3 (G : ℂ → ℂ) (f : ℝ → ℝ) : ℂ :=
  (2 / (π : ℂ)) * (-(G 0) / 3 - deriv G 0 + tipI1 G f)

noncomputable def tipJn (G : ℂ → ℂ) (r : ℝ) (ζ : ℂ) : ℂ :=
  ∫ v in Ioc (0 : ℝ) r, dslope (tipK G) ((v : ℂ) ^ 2) (-ζ ^ 2)

noncomputable def tipJf (G : ℂ → ℂ) (f : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : ℂ :=
  ∫ v in Ioo r 1, (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2)

/-- Hypotheses of the tip expansion: `G` holomorphic and bounded by `M` on `|z| < 4 r²`,
`f = G(v²)` on `(0, r]`, `f` integrable on `(0,1)` with `∫|f| ≤ N`, `0 < r < 1`. -/
structure TipHyp (G : ℂ → ℂ) (f : ℝ → ℝ) (r M N : ℝ) : Prop where
  r_pos : 0 < r
  r_lt : r < 1
  diff : DifferentiableOn ℂ G (ball 0 (4 * r ^ 2))
  bd : ∀ z ∈ ball (0 : ℂ) (4 * r ^ 2), ‖G z‖ ≤ M
  int : IntegrableOn f (Ioo 0 1)
  norm_le : ∫ v in Ioo (0 : ℝ) 1, |f v| ≤ N
  eq : ∀ v ∈ Ioc (0 : ℝ) r, ((f v : ℝ) : ℂ) = G ((v : ℂ) ^ 2)

namespace TipHyp
variable {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (h : TipHyp G f r M N)
include h

lemma rho_pos : 0 < r ^ 2 := by have := h.r_pos; positivity

lemma M_nonneg : 0 ≤ M := (norm_nonneg _).trans (h.bd 0 (by simp; have := h.rho_pos; positivity))

lemma norm_G0_le : ‖G 0‖ ≤ M := h.bd 0 (by simp; have := h.rho_pos; positivity)

lemma norm_G1_le : ‖deriv G 0‖ ≤ M / (3 * r ^ 2) :=
  norm_deriv_G_zero_le h.rho_pos h.diff h.bd

lemma norm_K_le {z : ℂ} (hz : ‖z‖ ≤ 3 * r ^ 2) : ‖tipK G z‖ ≤ M / (3 * (r ^ 2) ^ 2) :=
  tipK_bound h.rho_pos h.diff h.bd z (by simpa using hz)

omit h in
lemma sq_mem_closedBall_aux {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) r) {c : ℝ} (hc : r ^ 2 ≤ c) :
    ((v : ℂ) ^ 2) ∈ closedBall (0 : ℂ) c := by
  rw [mem_closedBall, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hv.1]
  have := hv.2; nlinarith [hv.1]

lemma tipH_near {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) r) : tipH G f v = tipK G ((v : ℂ) ^ 2) := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.1.ne'
  have ht := tipK_taylor G ((v : ℂ) ^ 2)
  unfold tipH
  rw [h.eq v hv]
  field_simp
  linear_combination ht

lemma e0_near {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) r) :
    (((f v : ℝ) : ℂ) - G 0) / (v : ℂ) ^ 2 = deriv G 0 + (v : ℂ) ^ 2 * tipK G ((v : ℂ) ^ 2) := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.1.ne'
  have ht := tipK_taylor G ((v : ℂ) ^ 2)
  rw [h.eq v hv]
  field_simp
  linear_combination ht

lemma aesm_ofReal_f :
    AEStronglyMeasurable (fun v : ℝ => ((f v : ℝ) : ℂ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable h.int.aestronglyMeasurable

lemma aesm_e0 : AEStronglyMeasurable (fun v : ℝ => (((f v : ℝ) : ℂ) - G 0) / (v : ℂ) ^ 2)
    (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : Measurable fun v : ℝ => ((v : ℂ) ^ 2)⁻¹ := by fun_prop
  simp only [div_eq_mul_inv]
  exact (h.aesm_ofReal_f.sub aestronglyMeasurable_const).mul h1.aestronglyMeasurable

lemma aesm_H : AEStronglyMeasurable (tipH G f) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : Measurable fun v : ℝ => ((v : ℂ) ^ 4)⁻¹ := by fun_prop
  have h2 : Measurable fun v : ℝ => deriv G 0 * (v : ℂ) ^ 2 := by fun_prop
  unfold tipH
  simp only [div_eq_mul_inv]
  exact ((h.aesm_ofReal_f.sub aestronglyMeasurable_const).sub h2.aestronglyMeasurable).mul
      h1.aestronglyMeasurable

lemma integrableOn_of_bound {φ : ℝ → ℂ} {c d : ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hb : ∀ v ∈ Ioo (0 : ℝ) 1, ‖φ v‖ ≤ c + d * |f v|) : IntegrableOn φ (Ioo 0 1) := by
  refine Integrable.mono' ((integrable_const c).add (h.int.abs.const_mul d)) hφ ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun v hv => hb v hv

lemma e0_bound {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ‖(((f v : ℝ) : ℂ) - G 0) / (v : ℂ) ^ 2‖ ≤
      (M / (3 * r ^ 2) + r ^ 2 * (M / (3 * (r ^ 2) ^ 2)) + M / r ^ 2) + (1 / r ^ 2) * |f v| := by
  have hρ := h.rho_pos
  have hM := h.M_nonneg
  have hK0 : 0 ≤ M / (3 * (r ^ 2) ^ 2) := by positivity
  by_cases hvr : v ≤ r
  · have hvm : v ∈ Ioc (0 : ℝ) r := ⟨hv.1, hvr⟩
    rw [h.e0_near hvm]
    have hn : ‖(v : ℂ) ^ 2‖ ≤ r ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1]; nlinarith [hv.1]
    have hK := h.norm_K_le (z := (v : ℂ) ^ 2) (by linarith)
    calc ‖deriv G 0 + (v : ℂ) ^ 2 * tipK G ((v : ℂ) ^ 2)‖
        ≤ ‖deriv G 0‖ + ‖(v : ℂ) ^ 2‖ * ‖tipK G ((v : ℂ) ^ 2)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ M / (3 * r ^ 2) + r ^ 2 * (M / (3 * (r ^ 2) ^ 2)) := by
          gcongr; exact h.norm_G1_le
      _ ≤ _ := by
          have : 0 ≤ M / r ^ 2 := by positivity
          have : 0 ≤ (1 / r ^ 2) * |f v| := by positivity
          linarith
  · have hv2 : r ^ 2 ≤ v ^ 2 := by nlinarith [not_le.1 hvr, h.r_pos]
    have hvpos : 0 < v ^ 2 := by nlinarith [hv.1]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1,
      div_le_iff₀ hvpos]
    have hn : ‖((f v : ℝ) : ℂ) - G 0‖ ≤ |f v| + M := by
      calc _ ≤ ‖((f v : ℝ) : ℂ)‖ + ‖G 0‖ := norm_sub_le _ _
        _ ≤ |f v| + M := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [h.norm_G0_le]
    have : (|f v| + M) ≤ ((1 / r ^ 2) * |f v| + M / r ^ 2) * v ^ 2 := by
      have hr0 : r ≠ 0 := h.r_pos.ne'
      have e : ((1 / r ^ 2) * |f v| + M / r ^ 2) * r ^ 2 = |f v| + M := by field_simp
      calc |f v| + M = ((1 / r ^ 2) * |f v| + M / r ^ 2) * r ^ 2 := e.symm
        _ ≤ _ := by gcongr
    have hA : 0 ≤ M / (3 * r ^ 2) + r ^ 2 * (M / (3 * (r ^ 2) ^ 2)) := by positivity
    have hB : ((1 / r ^ 2) * |f v| + M / r ^ 2) * v ^ 2 ≤
        ((M / (3 * r ^ 2) + r ^ 2 * (M / (3 * (r ^ 2) ^ 2)) + M / r ^ 2) + (1 / r ^ 2) * |f v|) *
          v ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    linarith

lemma H_bound {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ‖tipH G f v‖ ≤ M / (3 * (r ^ 2) ^ 2) + (M + M / (3 * r ^ 2)) / (r ^ 2) ^ 2 +
      (1 / (r ^ 2) ^ 2) * |f v| := by
  have hρ := h.rho_pos
  have hM := h.M_nonneg
  have hK0 : 0 ≤ M / (3 * (r ^ 2) ^ 2) := by positivity
  by_cases hvr : v ≤ r
  · have hvm : v ∈ Ioc (0 : ℝ) r := ⟨hv.1, hvr⟩
    rw [h.tipH_near hvm]
    have hn : ‖(v : ℂ) ^ 2‖ ≤ r ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1]; nlinarith [hv.1]
    have hK := h.norm_K_le (z := (v : ℂ) ^ 2) (by linarith)
    have : 0 ≤ (M + M / (3 * r ^ 2)) / (r ^ 2) ^ 2 := by positivity
    have : 0 ≤ (1 / (r ^ 2) ^ 2) * |f v| := by positivity
    linarith
  · have hv2 : r ^ 2 ≤ v ^ 2 := by nlinarith [not_le.1 hvr, h.r_pos]
    have hv4 : (r ^ 2) ^ 2 ≤ v ^ 4 := by nlinarith
    have hvpos : 0 < v ^ 4 := by have := hv.1; positivity
    unfold tipH
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1,
      div_le_iff₀ hvpos]
    have hv2' : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    have hn : ‖((f v : ℝ) : ℂ) - G 0 - deriv G 0 * (v : ℂ) ^ 2‖ ≤ |f v| + M + M / (3 * r ^ 2) := by
      calc _ ≤ ‖((f v : ℝ) : ℂ) - G 0‖ + ‖deriv G 0 * (v : ℂ) ^ 2‖ := norm_sub_le _ _
        _ ≤ (‖((f v : ℝ) : ℂ)‖ + ‖G 0‖) + ‖deriv G 0‖ * ‖(v : ℂ) ^ 2‖ := by
            gcongr; exact norm_sub_le _ _; exact (norm_mul _ _).le
        _ ≤ (|f v| + M) + M / (3 * r ^ 2) * 1 := by
            have e1 : ‖(v : ℂ) ^ 2‖ = v ^ 2 := by
              rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1]
            rw [Complex.norm_real, Real.norm_eq_abs, e1]
            have := h.norm_G1_le
            have := mul_le_mul h.norm_G1_le hv2' (by positivity) (by positivity)
            linarith [h.norm_G0_le]
        _ = _ := by ring
    have hB : (|f v| + M + M / (3 * r ^ 2)) ≤
        ((1 / (r ^ 2) ^ 2) * |f v| + (M + M / (3 * r ^ 2)) / (r ^ 2) ^ 2) * v ^ 4 := by
      have hr0 : r ≠ 0 := h.r_pos.ne'
      have e : ((1 / (r ^ 2) ^ 2) * |f v| + (M + M / (3 * r ^ 2)) / (r ^ 2) ^ 2) * (r ^ 2) ^ 2 =
          |f v| + M + M / (3 * r ^ 2) := by field_simp; ring
      calc _ = _ := e.symm
        _ ≤ _ := by gcongr
    have hA : ((1 / (r ^ 2) ^ 2) * |f v| + (M + M / (3 * r ^ 2)) / (r ^ 2) ^ 2) * v ^ 4 ≤
        (M / (3 * (r ^ 2) ^ 2) + (M + M / (3 * r ^ 2)) / (r ^ 2) ^ 2 +
          (1 / (r ^ 2) ^ 2) * |f v|) * v ^ 4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    linarith

lemma integrableOn_e0 : IntegrableOn (fun v : ℝ => (((f v : ℝ) : ℂ) - G 0) / (v : ℂ) ^ 2)
    (Ioo 0 1) :=
  h.integrableOn_of_bound h.aesm_e0 (fun _v hv => h.e0_bound hv)

lemma integrableOn_H : IntegrableOn (tipH G f) (Ioo 0 1) :=
  h.integrableOn_of_bound h.aesm_H (fun _v hv => h.H_bound hv)

end TipHyp

lemma dslope_comm' (f : ℂ → ℂ) (a b : ℂ) : dslope f a b = dslope f b a := by
  by_cases hab : a = b
  · rw [hab]
  · rw [dslope_of_ne _ (Ne.symm hab), dslope_of_ne _ hab, slope_comm]

lemma ae_sq_add_ne_zero (ζ : ℂ) : ∀ᵐ v : ℝ, (v : ℂ) ^ 2 + ζ ^ 2 ≠ 0 := by
  by_cases hex : ∃ v0 : ℝ, (v0 : ℂ) ^ 2 + ζ ^ 2 = 0
  · obtain ⟨v0, hv0⟩ := hex
    have hfin : {v : ℝ | (v : ℂ) ^ 2 + ζ ^ 2 = 0}.Finite := by
      refine (Set.toFinite {v0, -v0}).subset ?_
      intro v hv
      have h1 : (v : ℂ) ^ 2 = (v0 : ℂ) ^ 2 := by simp only [Set.mem_ofPred_eq] at hv; linear_combination hv - hv0
      have h2 : v ^ 2 = v0 ^ 2 := by exact_mod_cast h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
      · simp [h]
      · simp [h]
    have := hfin.measure_zero volume
    rw [ae_iff]
    simpa using this
  · push Not at hex
    exact Eventually.of_forall hex

lemma neg_sq_norm_lt {r : ℝ} {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) : ‖-ζ ^ 2‖ < r ^ 2 := by
  rw [mem_ball_zero_iff] at hζ
  rw [norm_neg, norm_pow]; nlinarith [norm_nonneg ζ]

namespace TipHyp
variable {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (h : TipHyp G f r M N)
include h

lemma tipJn_differentiableOn : DifferentiableOn ℂ (tipJn G r) (ball 0 r) := by
  have hρ := h.rho_pos
  have hr := h.r_pos
  have hsubA : ∀ c : ℝ, c ≤ 2 * r ^ 2 → closedBall (0 : ℂ) c ⊆ ball 0 (4 * r ^ 2) :=
    fun c hc => closedBall_subset_ball (by linarith)
  have hsq : ∀ v ∈ Ioc (0 : ℝ) r, ((v : ℂ) ^ 2) ∈ closedBall (0 : ℂ) (r ^ 2) := fun v hv => by
    rw [mem_closedBall, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv.1]
    nlinarith [hv.1, hv.2]
  refine differentiableOn_setIntegral_param (R := r) measurableSet_Ioc
    (F := fun ζ v => dslope (tipK G) ((v : ℂ) ^ 2) (-ζ ^ 2)) ?_ ?_ ?_
  · intro ζ hζ
    have hw : (-ζ ^ 2) ∈ ball (0 : ℂ) (4 * r ^ 2) := by
      have := neg_sq_norm_lt hζ
      rw [mem_ball_zero_iff]; linarith
    have hc := (differentiableOn_dslope_tipK hρ h.diff hw).continuousOn
    have hcont : ContinuousOn (fun v : ℝ => ((v : ℂ) ^ 2)) (Ioc 0 r) :=
      (Complex.continuous_ofReal.pow 2).continuousOn
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (hc.comp hcont (fun v hv => hsubA _ (by linarith) (hsq v hv))).congr ?_
    intro v hv
    exact dslope_comm' _ _ _
  · intro v hv
    have ha : ((v : ℂ) ^ 2) ∈ ball (0 : ℂ) (4 * r ^ 2) := hsubA _ (by linarith) (hsq v hv)
    have hd := differentiableOn_dslope_tipK hρ h.diff ha
    refine hd.comp
      (by fun_prop : Differentiable ℂ fun ζ : ℂ => -ζ ^ 2).differentiableOn ?_
    intro ζ hζ
    have := neg_sq_norm_lt hζ
    rw [mem_ball_zero_iff]; linarith
  · intro t ht
    refine ⟨fun _ => M / (3 * (r ^ 2) ^ 2) / r ^ 2, integrable_const _, ?_⟩
    intro v hv ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    have hζr : ‖ζ‖ < r := lt_of_le_of_lt hζ ht
    refine norm_dslope_tipK_le hρ h.diff h.bd ?_ ?_
    · exact closedBall_subset_closedBall (by linarith) (hsq v hv)
    · rw [mem_closedBall_zero_iff, norm_neg, norm_pow]
      nlinarith [norm_nonneg ζ]

lemma tipJf_differentiableOn : DifferentiableOn ℂ (tipJf G f r) (ball 0 r) := by
  have hρ := h.rho_pos
  have hr := h.r_pos
  have hM := h.M_nonneg
  have hsubH : IntegrableOn (tipH G f) (Ioo r 1) :=
    h.integrableOn_H.mono_set (Ioo_subset_Ioo hr.le le_rfl)
  have hden : ∀ ζ ∈ ball (0 : ℂ) r, ∀ v ∈ Ioo r 1, (v : ℂ) ^ 2 + ζ ^ 2 ≠ 0 := by
    intro ζ hζ v hv h0
    have := neg_sq_norm_lt hζ
    have h1 : ((v : ℂ) ^ 2) = -ζ ^ 2 := by linear_combination h0
    have h2 : ‖(v : ℂ) ^ 2‖ = v ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hv.1])]
    rw [h1] at h2
    nlinarith [hv.1]
  refine differentiableOn_setIntegral_param (R := r) measurableSet_Ioo
    (F := fun ζ v => (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2)) ?_ ?_ ?_
  · intro ζ hζ
    have h1 : Measurable fun v : ℝ => ((v : ℂ) ^ 2 + ζ ^ 2)⁻¹ := by fun_prop
    have h2 := (h.aesm_H.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hr.le le_rfl)
      le_rfl)).sub (aestronglyMeasurable_const (b := tipK G (-ζ ^ 2)))
    simp only [div_eq_mul_inv]
    exact h2.mul h1.aestronglyMeasurable
  · intro v hv
    have hKd : DifferentiableOn ℂ (fun ζ : ℂ => tipK G (-ζ ^ 2)) (ball 0 r) := by
      refine (tipK_diff hρ h.diff).comp
        (by fun_prop : Differentiable ℂ fun ζ : ℂ => -ζ ^ 2).differentiableOn ?_
      intro ζ hζ
      have := neg_sq_norm_lt hζ
      rw [mem_ball_zero_iff]; linarith
    refine (differentiableOn_const _ |>.sub hKd).div
      (by fun_prop : Differentiable ℂ fun ζ : ℂ => (v : ℂ) ^ 2 + ζ ^ 2).differentiableOn ?_
    intro ζ hζ
    exact hden ζ hζ v hv
  · intro t ht
    have ht0 : 0 ≤ t ∨ t < 0 := by rcases le_or_gt 0 t with h0 | h0 <;> simp [h0]
    have hdpos : 0 < r ^ 2 - t ^ 2 ∨ t < 0 := by
      rcases ht0 with h0 | h0
      · left; nlinarith
      · right; exact h0
    rcases hdpos with hd | hneg
    · refine ⟨fun v => (‖tipH G f v‖ + M / (3 * (r ^ 2) ^ 2)) / (r ^ 2 - t ^ 2), ?_, ?_⟩
      · exact ((hsubH.norm.add (integrable_const _)).div_const _)
      · intro v hv ζ hζ
        rw [mem_closedBall_zero_iff] at hζ
        have hvr : r < v := hv.1
        have hv2 : r ^ 2 < v ^ 2 := by nlinarith
        have hζ2 : ‖ζ ^ 2‖ ≤ t ^ 2 := by rw [norm_pow]; nlinarith [norm_nonneg ζ]
        have hdn : r ^ 2 - t ^ 2 ≤ ‖(v : ℂ) ^ 2 + ζ ^ 2‖ := by
          have h3 := norm_sub_norm_le ((v : ℂ) ^ 2) (-ζ ^ 2)
          rw [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith)] at h3
          nlinarith
        have hK : ‖tipK G (-ζ ^ 2)‖ ≤ M / (3 * (r ^ 2) ^ 2) :=
          h.norm_K_le (by rw [norm_neg]; nlinarith [norm_nonneg ζ])
        rw [norm_div]
        rw [div_le_div_iff₀ (by linarith) hd]
        have hnum : ‖tipH G f v - tipK G (-ζ ^ 2)‖ ≤ ‖tipH G f v‖ + M / (3 * (r ^ 2) ^ 2) :=
          (norm_sub_le _ _).trans (by linarith)
        have h0 : 0 ≤ ‖tipH G f v - tipK G (-ζ ^ 2)‖ := norm_nonneg _
        nlinarith [norm_nonneg (tipH G f v)]
    · refine ⟨fun _ => 0, integrable_zero _ _ _, ?_⟩
      intro v hv ζ hζ
      have := mem_closedBall_zero_iff.1 hζ
      linarith [norm_nonneg ζ]
end TipHyp

namespace TipHyp
variable {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (h : TipHyp G f r M N)
include h

lemma aesm_Fn {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    AEStronglyMeasurable (fun v : ℝ => dslope (tipK G) ((v : ℂ) ^ 2) (-ζ ^ 2))
      (volume.restrict (Ioc 0 r)) := by
  have hρ := h.rho_pos
  have hw : (-ζ ^ 2) ∈ ball (0 : ℂ) (4 * r ^ 2) := by
    have := neg_sq_norm_lt hζ
    rw [mem_ball_zero_iff]; linarith
  have hc := (differentiableOn_dslope_tipK hρ h.diff hw).continuousOn
  have hcont : ContinuousOn (fun v : ℝ => ((v : ℂ) ^ 2)) (Ioc 0 r) :=
    (Complex.continuous_ofReal.pow 2).continuousOn
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
  refine (hc.comp hcont (fun v hv => ?_)).congr ?_
  · exact closedBall_subset_ball (by linarith) (TipHyp.sq_mem_closedBall_aux hv le_rfl)
  · intro v hv
    exact dslope_comm' _ _ _

lemma norm_Fn_le {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) r) :
    ‖dslope (tipK G) ((v : ℂ) ^ 2) (-ζ ^ 2)‖ ≤ M / (3 * (r ^ 2) ^ 2) / r ^ 2 := by
  have hρ := h.rho_pos
  refine norm_dslope_tipK_le hρ h.diff h.bd ?_ ?_
  · exact closedBall_subset_closedBall (by linarith) (TipHyp.sq_mem_closedBall_aux hv le_rfl)
  · have := neg_sq_norm_lt hζ
    rw [mem_closedBall_zero_iff]; linarith

/-- The unified integrand `(H(v) - K(-ζ²)) / (v² + ζ²)`. -/
lemma integrableOn_Q_near {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    IntegrableOn (fun v : ℝ => (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2))
      (Ioc 0 r) ∧
    ∫ v in Ioc (0 : ℝ) r, (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2) = tipJn G r ζ := by
  have hint : IntegrableOn (fun v : ℝ => dslope (tipK G) ((v : ℂ) ^ 2) (-ζ ^ 2)) (Ioc 0 r) :=
    Integrable.mono' (integrable_const (M / (3 * (r ^ 2) ^ 2) / r ^ 2)) (h.aesm_Fn hζ)
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun v hv => h.norm_Fn_le hζ hv))
  have hae : (fun v : ℝ => (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2)) =ᵐ[volume.restrict (Ioc 0 r)]
      (fun v : ℝ => dslope (tipK G) ((v : ℂ) ^ 2) (-ζ ^ 2)) := by
    have hne := ae_sq_add_ne_zero ζ
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with v hv hvm
    rw [h.tipH_near hvm]
    have hv' : (-ζ ^ 2) ≠ (v : ℂ) ^ 2 := fun h' => hv (by linear_combination -h')
    rw [dslope_of_ne _ hv', slope_def_field]
    have : (-ζ ^ 2 - (v : ℂ) ^ 2) = -((v : ℂ) ^ 2 + ζ ^ 2) := by ring
    rw [this]
    field_simp
    ring
  exact ⟨hint.congr hae.symm, by unfold tipJn; exact integral_congr_ae hae⟩

lemma integrableOn_Q_far {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    IntegrableOn (fun v : ℝ => (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2))
      (Ioo r 1) := by
  have hr := h.r_pos
  have hρ := h.rho_pos
  have hM := h.M_nonneg
  have hsubH : IntegrableOn (tipH G f) (Ioo r 1) :=
    h.integrableOn_H.mono_set (Ioo_subset_Ioo hr.le le_rfl)
  have hn := neg_sq_norm_lt hζ
  set d := r ^ 2 - ‖ζ‖ ^ 2 with hd
  have hdpos : 0 < d := by
    rw [norm_neg, norm_pow] at hn; rw [hd]; linarith
  have h1 : Measurable fun v : ℝ => ((v : ℂ) ^ 2 + ζ ^ 2)⁻¹ := by fun_prop
  have h2 := (h.aesm_H.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hr.le le_rfl)
    le_rfl)).sub (aestronglyMeasurable_const (b := tipK G (-ζ ^ 2)))
  refine Integrable.mono' ((hsubH.norm.add (integrable_const (M / (3 * (r ^ 2) ^ 2)))).div_const d)
    (by simp only [div_eq_mul_inv]; exact h2.mul h1.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun v hv => ?_
  have hvr : r < v := hv.1
  have hv2 : r ^ 2 < v ^ 2 := by nlinarith
  have hdn : d ≤ ‖(v : ℂ) ^ 2 + ζ ^ 2‖ := by
    have h3 := norm_sub_norm_le ((v : ℂ) ^ 2) (-ζ ^ 2)
    rw [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), norm_pow] at h3
    rw [hd]; linarith
  have hK : ‖tipK G (-ζ ^ 2)‖ ≤ M / (3 * (r ^ 2) ^ 2) :=
    h.norm_K_le (by rw [norm_neg, norm_pow]; have := hn; rw [norm_neg, norm_pow] at this; linarith)
  rw [norm_div]
  have hnum : ‖tipH G f v - tipK G (-ζ ^ 2)‖ ≤ ‖tipH G f v‖ + M / (3 * (r ^ 2) ^ 2) :=
    (norm_sub_le _ _).trans (by linarith)
  calc ‖tipH G f v - tipK G (-ζ ^ 2)‖ / ‖(v : ℂ) ^ 2 + ζ ^ 2‖
      ≤ (‖tipH G f v‖ + M / (3 * (r ^ 2) ^ 2)) / d := by
        rw [div_le_div_iff₀ (by linarith) hdpos]
        have h0 : 0 ≤ ‖tipH G f v - tipK G (-ζ ^ 2)‖ := norm_nonneg _
        nlinarith [norm_nonneg (tipH G f v)]
    _ = _ := rfl

end TipHyp

namespace TipHyp
variable {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (h : TipHyp G f r M N)
include h

/-- The exact integral decomposition of `eq:L29a`'s integral
`∫ (f - f(iζ))/(v²+ζ²) = ∫ g/v² - ζ² ∫ H + ζ⁴ ∫ (H(v) - H(iζ))/(v²+ζ²)`. -/
lemma integral_split {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    ∫ v in Ioo (0 : ℝ) 1, (((f v : ℝ) : ℂ) - G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2) =
      tipI0 G f - ζ ^ 2 * tipI1 G f + ζ ^ 4 * (tipJn G r ζ + tipJf G f r ζ) := by
  have hQn := h.integrableOn_Q_near hζ
  have hQf := h.integrableOn_Q_far hζ
  have hunion : Ioc (0 : ℝ) r ∪ Ioo r 1 = Ioo 0 1 := Ioc_union_Ioo_eq_Ioo h.r_pos.le h.r_lt
  have hQ : IntegrableOn (fun v : ℝ => (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2))
      (Ioo 0 1) := by
    rw [← hunion]; exact hQn.1.union hQf
  have hsplit : ∫ v in Ioo (0 : ℝ) 1,
      (tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2) = tipJn G r ζ + tipJf G f r ζ := by
    rw [← hunion, setIntegral_union (Set.disjoint_left.2 fun x hx hy => by
      linarith [hx.2, hy.1]) measurableSet_Ioo hQn.1 hQf, hQn.2]
    rfl
  have hz := tipK_taylor G (-ζ ^ 2)
  have hae : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (((f v : ℝ) : ℂ) - G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2) =
        (((f v : ℝ) : ℂ) - G 0) / (v : ℂ) ^ 2 - ζ ^ 2 * tipH G f v +
          ζ ^ 4 * ((tipH G f v - tipK G (-ζ ^ 2)) / ((v : ℂ) ^ 2 + ζ ^ 2)) := by
    filter_upwards [ae_restrict_of_ae (ae_sq_add_ne_zero ζ),
      ae_restrict_mem measurableSet_Ioo] with v hv hvm
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hvm.1.ne'
    unfold tipH
    rw [hz]
    field_simp
    ring
  have he0 := h.integrableOn_e0
  have hH := h.integrableOn_H
  have hC : IntegrableOn (fun v : ℝ => ζ ^ 2 * tipH G f v) (Ioo 0 1) := hH.const_mul _
  have hD : IntegrableOn (fun v : ℝ => ζ ^ 4 * ((tipH G f v - tipK G (-ζ ^ 2)) /
      ((v : ℂ) ^ 2 + ζ ^ 2))) (Ioo 0 1) := hQ.const_mul _
  have hA : IntegrableOn (fun v : ℝ => (((f v : ℝ) : ℂ) - G 0) / (v : ℂ) ^ 2 -
      ζ ^ 2 * tipH G f v) (Ioo 0 1) := he0.sub hC
  rw [integral_congr_ae hae, integral_add hA hD, integral_sub he0 hC, integral_const_mul,
    integral_const_mul, hsplit]
  rfl

lemma tipW_eq {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    tipW G f ζ = (2 / (π : ℂ)) * (G (-ζ ^ 2) * Complex.arctan ζ -
      ζ * (tipI0 G f - ζ ^ 2 * tipI1 G f + ζ ^ 4 * (tipJn G r ζ + tipJf G f r ζ))) := by
  unfold tipW
  rw [h.integral_split hζ]

/-- `eq:L29a`: `𝒲` is holomorphic on `|ζ| < r`. -/
theorem tipW_differentiableOn : DifferentiableOn ℂ (tipW G f) (ball 0 r) := by
  have hρ := h.rho_pos
  have hGd : DifferentiableOn ℂ (fun ζ : ℂ => G (-ζ ^ 2)) (ball 0 r) := by
    refine h.diff.comp (by fun_prop : Differentiable ℂ fun ζ : ℂ => -ζ ^ 2).differentiableOn ?_
    intro ζ hζ
    have := neg_sq_norm_lt hζ
    rw [mem_ball_zero_iff]; linarith
  have hat : DifferentiableOn ℂ Complex.arctan (ball 0 r) := fun ζ hζ =>
    (differentiableAt_arctan_of_norm_lt_one
      (lt_trans (by simpa using hζ) h.r_lt)).differentiableWithinAt
  have hJ := h.tipJn_differentiableOn.add h.tipJf_differentiableOn
  have hrhs : DifferentiableOn ℂ (fun ζ : ℂ => (2 / (π : ℂ)) * (G (-ζ ^ 2) * Complex.arctan ζ -
      ζ * (tipI0 G f - ζ ^ 2 * tipI1 G f + ζ ^ 4 * (tipJn G r ζ + tipJf G f r ζ)))) (ball 0 r) := by
    refine (differentiableOn_const _).mul ?_
    refine (hGd.mul hat).sub (differentiableOn_id.mul ?_)
    refine ((differentiableOn_const _).sub ((differentiableOn_id.pow 2).mul (differentiableOn_const _))).add
      ((differentiableOn_id.pow 4).mul ?_)
    exact hJ
  exact hrhs.congr (fun ζ hζ => h.tipW_eq hζ)

omit h in
/-- `𝒲` is odd. -/
theorem tipW_neg {ζ : ℂ} (hζ : ‖ζ‖ < 1) : tipW G f (-ζ) = -tipW G f ζ := by
  unfold tipW
  rw [arctan_neg_of_norm_lt_one hζ]
  simp only [neg_sq]
  ring

end TipHyp

/-! ### Quantitative remainder -/

/-- Constants depending only on `(r, M, N)`. -/
noncomputable def tipMK (r M : ℝ) : ℝ := M / (3 * (r ^ 2) ^ 2)
noncomputable def tipCH (r M : ℝ) : ℝ := tipMK r M + (M + M / (3 * r ^ 2)) / (r ^ 2) ^ 2
noncomputable def tipCJ (r M N : ℝ) : ℝ :=
  tipMK r M / r ^ 2 * r + 4 / (3 * r ^ 2) * ((tipCH r M + N / (r ^ 2) ^ 2) + tipMK r M)
/-- The constant of the `O(|ζ|⁵)` remainder in `eq:L29b`. -/
noncomputable def tipCbound (r M N : ℝ) : ℝ :=
  4 / 3 * M + M / (3 * r ^ 2) + 2 * tipMK r M + tipCJ r M N

namespace TipHyp
variable {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (h : TipHyp G f r M N)
include h

lemma integral_norm_H_le : ∫ v in Ioo (0 : ℝ) 1, ‖tipH G f v‖ ≤ tipCH r M + N / (r ^ 2) ^ 2 := by
  have hρ := h.rho_pos
  have hint : IntegrableOn (fun v : ℝ => ‖tipH G f v‖) (Ioo 0 1) := h.integrableOn_H.norm
  have hb : IntegrableOn (fun v : ℝ => tipCH r M + (1 / (r ^ 2) ^ 2) * |f v|) (Ioo 0 1) :=
    (integrable_const _).add (h.int.abs.const_mul _)
  calc ∫ v in Ioo (0 : ℝ) 1, ‖tipH G f v‖
      ≤ ∫ v in Ioo (0 : ℝ) 1, (tipCH r M + (1 / (r ^ 2) ^ 2) * |f v|) :=
        setIntegral_mono_on hint hb measurableSet_Ioo fun v hv => by
          have := h.H_bound hv
          unfold tipCH tipMK; linarith
    _ = tipCH r M + (1 / (r ^ 2) ^ 2) * ∫ v in Ioo (0 : ℝ) 1, |f v| := by
        rw [integral_add (integrable_const _) (h.int.abs.const_mul _), integral_const_mul]
        simp
    _ ≤ tipCH r M + N / (r ^ 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h.norm_le (by positivity : (0 : ℝ) ≤ 1 / (r ^ 2) ^ 2)
        have e : 1 / (r ^ 2) ^ 2 * N = N / (r ^ 2) ^ 2 := by ring
        linarith

lemma norm_J_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ r / 2) :
    ‖tipJn G r ζ + tipJf G f r ζ‖ ≤ tipCJ r M N := by
  have hr := h.r_pos
  have hρ := h.rho_pos
  have hM := h.M_nonneg
  have hζb : ζ ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hq : ‖ζ‖ ^ 2 ≤ r ^ 2 / 4 := by nlinarith [norm_nonneg ζ]
  have hn : ‖tipJn G r ζ‖ ≤ tipMK r M / r ^ 2 * r := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) r)
      (f := fun v : ℝ => dslope (tipK G) ((v : ℂ) ^ 2) (-ζ ^ 2))
      (C := tipMK r M / r ^ 2) (by simp) (fun v hv => h.norm_Fn_le hζb hv)
    simpa [tipJn, Real.volume_real_Ioc_of_le hr.le] using this
  have hf : ‖tipJf G f r ζ‖ ≤ 4 / (3 * r ^ 2) * ((tipCH r M + N / (r ^ 2) ^ 2) + tipMK r M) := by
    set d := 3 * r ^ 2 / 4 with hd
    have hdpos : 0 < d := by rw [hd]; positivity
    have hsubH : IntegrableOn (tipH G f) (Ioo r 1) :=
      h.integrableOn_H.mono_set (Ioo_subset_Ioo hr.le le_rfl)
    have hbi : IntegrableOn (fun v : ℝ => (‖tipH G f v‖ + tipMK r M) / d) (Ioo r 1) :=
      (hsubH.norm.add (integrable_const _)).div_const _
    have h1 : ‖tipJf G f r ζ‖ ≤ ∫ v in Ioo r 1, (‖tipH G f v‖ + tipMK r M) / d := by
      refine norm_integral_le_of_norm_le hbi ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun v hv => ?_
      have hv2 : r ^ 2 < v ^ 2 := by nlinarith [hv.1]
      have hdn : d ≤ ‖(v : ℂ) ^ 2 + ζ ^ 2‖ := by
        have h3 := norm_sub_norm_le ((v : ℂ) ^ 2) (-ζ ^ 2)
        rw [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [hv.1]), norm_pow] at h3
        rw [hd]; linarith
      have hK : ‖tipK G (-ζ ^ 2)‖ ≤ tipMK r M :=
        h.norm_K_le (by rw [norm_neg, norm_pow]; linarith)
      rw [norm_div]
      have hnum : ‖tipH G f v - tipK G (-ζ ^ 2)‖ ≤ ‖tipH G f v‖ + tipMK r M :=
        (norm_sub_le _ _).trans (by linarith)
      have hMK : 0 ≤ tipMK r M := by unfold tipMK; positivity
      calc _ ≤ (‖tipH G f v‖ + tipMK r M) / ‖(v : ℂ) ^ 2 + ζ ^ 2‖ :=
            div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hdpos hdn
    have h2 : ∫ v in Ioo r 1, (‖tipH G f v‖ + tipMK r M) / d ≤
        ((tipCH r M + N / (r ^ 2) ^ 2) + tipMK r M) / d := by
      have hsub : ∫ v in Ioo r 1, (‖tipH G f v‖ + tipMK r M) ≤
          ∫ v in Ioo (0 : ℝ) 1, (‖tipH G f v‖ + tipMK r M) := by
        refine setIntegral_mono_set (h.integrableOn_H.norm.add (integrable_const _))
          (Eventually.of_forall fun v => by
            have : 0 ≤ tipMK r M := by unfold tipMK; positivity
            positivity) (Eventually.of_forall (Ioo_subset_Ioo hr.le le_rfl))
      rw [integral_div]
      refine div_le_div_of_nonneg_right ?_ hdpos.le
      refine hsub.trans ?_
      rw [integral_add h.integrableOn_H.norm (integrable_const _)]
      have := h.integral_norm_H_le
      have hu : (volume.restrict (Ioo (0 : ℝ) 1)).real univ = 1 := by
        simp [Measure.real]
      rw [integral_const, smul_eq_mul, hu]
      linarith
    have e : ((tipCH r M + N / (r ^ 2) ^ 2) + tipMK r M) / d =
        4 / (3 * r ^ 2) * ((tipCH r M + N / (r ^ 2) ^ 2) + tipMK r M) := by
      rw [hd]; field_simp
    linarith
  calc ‖tipJn G r ζ + tipJf G f r ζ‖ ≤ ‖tipJn G r ζ‖ + ‖tipJf G f r ζ‖ := norm_add_le _ _
    _ ≤ _ := by unfold tipCJ; linarith

end TipHyp

namespace TipHyp
variable {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (h : TipHyp G f r M N)
include h

/-- `eq:L29b` (Taylor part): `𝒲(ζ) = c₁ ζ + c₃ ζ³ + O(|ζ|⁵)` for `|ζ| ≤ r/2`, with the
explicit constant `tipCbound r M N` depending only on `(r, M, N)`. -/
theorem tipW_taylor {ζ : ℂ} (hζ : ‖ζ‖ ≤ r / 2) :
    ‖tipW G f ζ - tipC1 G f * ζ - tipC3 G f * ζ ^ 3‖ ≤ tipCbound r M N * ‖ζ‖ ^ 5 := by
  have hr := h.r_pos
  have hρ := h.rho_pos
  have hM := h.M_nonneg
  have hζb : ζ ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hq : ‖ζ‖ ≤ 1 / 2 := by linarith [h.r_lt]
  set q := ‖ζ‖ with hqdef
  have hq0 : 0 ≤ q := norm_nonneg ζ
  have hq2 : q ^ 2 ≤ 1 / 4 := by nlinarith
  have hz := tipK_taylor G (-ζ ^ 2)
  obtain ⟨e, he_eq, he⟩ : ∃ e : ℂ, Complex.arctan ζ = ζ - ζ ^ 3 / 3 + e ∧ ‖e‖ ≤ 4 / 3 * q ^ 5 := by
    refine ⟨Complex.arctan ζ - (ζ - ζ ^ 3 / 3), by ring, ?_⟩
    have := norm_arctan_sub_le (z := ζ) (by linarith)
    refine this.trans ?_
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [pow_nonneg hq0 5]
  have hJ := h.norm_J_le hζ
  set J := tipJn G r ζ + tipJf G f r ζ with hJdef
  have hid : tipW G f ζ - tipC1 G f * ζ - tipC3 G f * ζ ^ 3 =
      (2 / (π : ℂ)) * (G 0 * e + deriv G 0 * ζ ^ 5 / 3 - deriv G 0 * ζ ^ 2 * e +
        ζ ^ 4 * tipK G (-ζ ^ 2) * Complex.arctan ζ - ζ ^ 5 * J) := by
    rw [h.tipW_eq hζb, ← hJdef]
    unfold tipC1 tipC3
    rw [hz]
    rw [he_eq]
    ring
  rw [hid, norm_mul]
  have h2pi : ‖(2 / (π : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hK : ‖tipK G (-ζ ^ 2)‖ ≤ tipMK r M := by
    refine h.norm_K_le ?_
    rw [norm_neg, norm_pow]; nlinarith [h.rho_pos]
  have hA : ‖Complex.arctan ζ‖ ≤ 2 * q := by
    rw [he_eq]
    calc ‖ζ - ζ ^ 3 / 3 + e‖ ≤ ‖ζ‖ + ‖ζ ^ 3 / 3‖ + ‖e‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ q + q ^ 3 / 3 + 4 / 3 * q ^ 5 := by
          rw [norm_div, norm_pow]; simp only [Complex.norm_ofNat]
          linarith
      _ ≤ 2 * q := by nlinarith [pow_nonneg hq0 3, pow_nonneg hq0 5]
  have hG0 := h.norm_G0_le
  have hG1 := h.norm_G1_le
  have hMρ : 0 ≤ M / (3 * r ^ 2) := by positivity
  have hMK : 0 ≤ tipMK r M := by unfold tipMK; positivity
  have t1 : ‖G 0 * e‖ ≤ 4 / 3 * M * q ^ 5 := by
    rw [norm_mul]
    calc ‖G 0‖ * ‖e‖ ≤ M * (4 / 3 * q ^ 5) := mul_le_mul hG0 he (norm_nonneg _) hM
      _ = _ := by ring
  have t2 : ‖deriv G 0 * ζ ^ 5 / 3‖ ≤ M / (3 * r ^ 2) / 3 * q ^ 5 := by
    rw [norm_div, norm_mul, norm_pow]; simp only [Complex.norm_ofNat]
    calc ‖deriv G 0‖ * q ^ 5 / 3 ≤ M / (3 * r ^ 2) * q ^ 5 / 3 := by gcongr
      _ = _ := by ring
  have t3 : ‖deriv G 0 * ζ ^ 2 * e‖ ≤ M / (3 * r ^ 2) / 3 * q ^ 5 := by
    rw [norm_mul, norm_mul, norm_pow]
    have hq5 : 0 ≤ q ^ 5 := pow_nonneg hq0 5
    calc ‖deriv G 0‖ * q ^ 2 * ‖e‖ ≤ (M / (3 * r ^ 2)) * (1 / 4) * (4 / 3 * q ^ 5) := by
          gcongr
      _ = _ := by ring
  have t4 : ‖ζ ^ 4 * tipK G (-ζ ^ 2) * Complex.arctan ζ‖ ≤ 2 * tipMK r M * q ^ 5 := by
    rw [norm_mul, norm_mul, norm_pow]
    calc q ^ 4 * ‖tipK G (-ζ ^ 2)‖ * ‖Complex.arctan ζ‖ ≤ q ^ 4 * tipMK r M * (2 * q) := by
          gcongr
      _ = _ := by ring
  have t5 : ‖ζ ^ 5 * J‖ ≤ q ^ 5 * tipCJ r M N := by
    rw [norm_mul, norm_pow]
    gcongr
  have hsum : ‖G 0 * e + deriv G 0 * ζ ^ 5 / 3 - deriv G 0 * ζ ^ 2 * e +
        ζ ^ 4 * tipK G (-ζ ^ 2) * Complex.arctan ζ - ζ ^ 5 * J‖ ≤ tipCbound r M N * q ^ 5 := by
    calc _ ≤ ‖G 0 * e‖ + ‖deriv G 0 * ζ ^ 5 / 3‖ + ‖deriv G 0 * ζ ^ 2 * e‖ +
          ‖ζ ^ 4 * tipK G (-ζ ^ 2) * Complex.arctan ζ‖ + ‖ζ ^ 5 * J‖ := by
          refine (norm_sub_le _ _).trans ?_
          have := norm_sub_le (G 0 * e + deriv G 0 * ζ ^ 5 / 3) (deriv G 0 * ζ ^ 2 * e)
          have := norm_add_le (G 0 * e) (deriv G 0 * ζ ^ 5 / 3)
          have := norm_add_le (G 0 * e + deriv G 0 * ζ ^ 5 / 3 - deriv G 0 * ζ ^ 2 * e)
            (ζ ^ 4 * tipK G (-ζ ^ 2) * Complex.arctan ζ)
          linarith
      _ ≤ 4 / 3 * M * q ^ 5 + M / (3 * r ^ 2) / 3 * q ^ 5 + M / (3 * r ^ 2) / 3 * q ^ 5 +
          2 * tipMK r M * q ^ 5 + q ^ 5 * tipCJ r M N := by linarith
      _ ≤ _ := by
          unfold tipCbound
          have := pow_nonneg hq0 5
          nlinarith
  calc ‖(2 / (π : ℂ))‖ * _ ≤ 1 * (tipCbound r M N * q ^ 5) :=
        mul_le_mul h2pi hsum (norm_nonneg _) zero_le_one
    _ = _ := by ring

end TipHyp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.TipHyp.tipW_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TipHyp.tipW_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.TipHyp.tipW_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TipHyp.tipW_neg

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.TipHyp.tipW_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TipHyp.tipW_taylor

end FormalResearch.ModularBootstrap.Spin.SpinZ
