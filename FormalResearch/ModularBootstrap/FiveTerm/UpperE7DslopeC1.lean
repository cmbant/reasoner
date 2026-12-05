module

public import Mathlib

/-!
# FIVE-U package E7, part 74: the divided slope of a twice differentiable function is `C¹`

Let `f : ℝ → ℝ` be differentiable near `y` with `deriv f` differentiable at `y` (value `m`).  Then `dslope f y` has derivative `m/2` at `y`
(Peano's remainder, `slope_peano`), and `deriv (dslope f y)` is continuous at `y` (`dslope_deriv_continuousAt`).  No continuity of `f''` is used: this is what
`psiDeltaOf_d2` provides, and it is all that the removable singularities of `GPairOf`/`XiDetOf` at the chart sites need.  Class: proved.
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- **Peano remainder** for a function that is differentiable near `y` with `deriv f` differentiable at `y`. -/
theorem peano_two {f : ℝ → ℝ} {y m : ℝ} (hf : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x)
    (hf' : HasDerivAt (deriv f) m y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 y, |deriv f x - deriv f y - m * (x - y)| ≤ ε * |x - y| ∧
      |f x - f y - deriv f y * (x - y) - m / 2 * (x - y) ^ 2| ≤ ε * (x - y) ^ 2 := by
  have h1 := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hf') hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and hf)
  have hfirst : ∀ t, dist t y < r → |deriv f t - deriv f y - m * (t - y)| ≤ ε * |t - y| := by
    intro t ht
    have := (hball ht).1
    simpa [smul_eq_mul, mul_comm, Real.norm_eq_abs] using this
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun x hx => ⟨hfirst x hx, ?_⟩⟩
  set h : ℝ → ℝ := fun t => f t - f y - deriv f y * (t - y) - m / 2 * (t - y) ^ 2 with hh
  have hseg : ∀ t ∈ uIcc y x, |t - y| ≤ |x - y| := fun t ht => Set.abs_sub_left_of_mem_uIcc ht
  have hxr : |x - y| < r := by simpa [Real.dist_eq] using hx
  have hder : ∀ t ∈ uIcc y x, HasDerivWithinAt h (deriv f t - deriv f y - m * (t - y)) (uIcc y x) t := by
    intro t ht
    have htr : dist t y < r := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hseg t ht) hxr
    have h1 : HasDerivAt f (deriv f t) t := (hball htr).2.hasDerivAt
    have h2 : HasDerivAt h (deriv f t - 0 - deriv f y * (1 - 0) - m / 2 * (2 * (t - y) * (1 - 0))) t := by
      have h3 := (((h1.sub_const (f y)).sub (((hasDerivAt_id t).sub_const y).const_mul (deriv f y))).sub
        ((((hasDerivAt_id t).sub_const y).pow 2).const_mul (m / 2)))
      convert h3 using 1
      · ext t'; simp [hh]
      · simp
    have h3 : deriv f t - 0 - deriv f y * (1 - 0) - m / 2 * (2 * (t - y) * (1 - 0)) =
        deriv f t - deriv f y - m * (t - y) := by ring
    rw [h3] at h2
    exact h2.hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc y x, ‖deriv f t - deriv f y - m * (t - y)‖ ≤ ε * |x - y| := by
    intro t ht
    have htr : dist t y < r := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hseg t ht) hxr
    rw [Real.norm_eq_abs]
    exact (hfirst t htr).trans (mul_le_mul_of_nonneg_left (hseg t ht) hε.le)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc y x) Set.left_mem_uIcc Set.right_mem_uIcc
  have h0 : h y = 0 := by simp [hh]
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |f x - f y - deriv f y * (x - y) - m / 2 * (x - y) ^ 2| = |h x| := rfl
    _ ≤ ε * |x - y| * |x - y| := this
    _ = ε * (x - y) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `dslope f y` is differentiable at `y` with derivative `m / 2`. -/
theorem dslope_hasDerivAt_same {f : ℝ → ℝ} {y m : ℝ} (hf : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x)
    (hf' : HasDerivAt (deriv f) m y) : HasDerivAt (dslope f y) (m / 2) y := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [peano_two hf hf' hε] with x hx
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    rw [dslope_of_ne _ hxy, dslope_same, slope_def_field, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have : (f x - f y) / (x - y) - deriv f y - (x - y) * (m / 2) =
        (f x - f y - deriv f y * (x - y) - m / 2 * (x - y) ^ 2) / (x - y) := by field_simp
    rw [this, abs_div]
    have hpos : 0 < |x - y| := abs_pos.2 hne
    rw [div_le_iff₀ hpos]
    calc _ ≤ ε * (x - y) ^ 2 := hx.2
      _ = ε * |x - y| * |x - y| := by rw [mul_assoc, ← sq, sq_abs]

/-- **The derivative of `dslope f y` is continuous at `y`**, with value `m / 2`. -/
theorem dslope_deriv_tendsto {f : ℝ → ℝ} {y m : ℝ} (hf : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x)
    (hf' : HasDerivAt (deriv f) m y) : Tendsto (deriv (dslope f y)) (𝓝 y) (𝓝 (m / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [peano_two hf hf' hε4, hf] with x hx hfx
  rw [Real.dist_eq]
  by_cases hxy : x = y
  · subst hxy; rw [(dslope_hasDerivAt_same hf hf').deriv]; simpa using hε
  · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hev : dslope f y =ᶠ[𝓝 x] fun z => (f z - f y) / (z - y) := by
      filter_upwards [isOpen_ne.mem_nhds (show x ∈ {z : ℝ | z ≠ y} from hxy)] with z hz
      rw [dslope_of_ne _ hz, slope_def_field]
    have hd : HasDerivAt (fun z => (f z - f y) / (z - y))
        ((deriv f x * (x - y) - (f x - f y) * 1) / (x - y) ^ 2) x :=
      (hfx.hasDerivAt.sub_const (f y)).div ((hasDerivAt_id x).sub_const y) hne
    rw [hev.deriv_eq, hd.deriv]
    set h1 := deriv f x - deriv f y - m * (x - y) with hh1
    set h2 := f x - f y - deriv f y * (x - y) - m / 2 * (x - y) ^ 2 with hh2
    have hexp : (deriv f x * (x - y) - (f x - f y) * 1) / (x - y) ^ 2 - m / 2 =
        h1 / (x - y) - h2 / (x - y) ^ 2 := by field_simp; ring
    rw [hexp]
    have hpos : 0 < |x - y| := abs_pos.2 hne
    have e1 : |h1 / (x - y)| ≤ ε / 4 := by
      rw [abs_div, div_le_iff₀ hpos]; exact hx.1
    have e2 : |h2 / (x - y) ^ 2| ≤ ε / 4 := by
      rw [abs_div, abs_pow, div_le_iff₀ (by positivity), sq_abs]; exact hx.2
    calc |h1 / (x - y) - h2 / (x - y) ^ 2| ≤ |h1 / (x - y)| + |h2 / (x - y) ^ 2| := abs_sub _ _
      _ < ε := by linarith

theorem dslope_deriv_continuousAt {f : ℝ → ℝ} {y m : ℝ} (hf : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x)
    (hf' : HasDerivAt (deriv f) m y) : ContinuousAt (deriv (dslope f y)) y := by
  have := dslope_deriv_tendsto hf hf'
  rwa [ContinuousAt, (dslope_hasDerivAt_same hf hf').deriv]

/-- **`dslope f y` is `C¹` on an open set where `f` is twice differentiable**: differentiable at every `x ∈ U`, with `deriv (dslope f y)` continuous
at every `x ∈ U` (for `y ∈ U`). -/
theorem dslope_c1_at {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) {y : ℝ} (hy : y ∈ U) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ (dslope f y) x ∧ ContinuousAt (deriv (dslope f y)) x := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z := by
      filter_upwards [hU.mem_nhds hx] with z hz using (hf z hz).1
    have h2 := (hf x hx).2.hasDerivAt
    exact ⟨(dslope_hasDerivAt_same h1 h2).differentiableAt, dslope_deriv_continuousAt h1 h2⟩
  · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hnb : ∀ᶠ z in 𝓝 x, z ∈ U ∧ z ≠ y := by
      filter_upwards [hU.mem_nhds hx, isOpen_ne.mem_nhds (show x ∈ {z : ℝ | z ≠ y} from hxy)] with z h1 h2 using ⟨h1, h2⟩
    have hev : dslope f y =ᶠ[𝓝 x] fun z => (f z - f y) / (z - y) := by
      filter_upwards [hnb] with z hz
      rw [dslope_of_ne _ hz.2, slope_def_field]
    have hd : ∀ z, z ∈ U → z ≠ y → HasDerivAt (fun w => (f w - f y) / (w - y))
        ((deriv f z * (z - y) - (f z - f y) * 1) / (z - y) ^ 2) z := fun z hz hzy =>
      ((hf z hz).1.hasDerivAt.sub_const (f y)).div ((hasDerivAt_id z).sub_const y) (sub_ne_zero.2 hzy)
    refine ⟨?_, ?_⟩
    · exact hev.differentiableAt_iff.2 (hd x hx hxy).differentiableAt
    · have hev2 : deriv (dslope f y) =ᶠ[𝓝 x] fun z => (deriv f z * (z - y) - (f z - f y) * 1) / (z - y) ^ 2 := by
        have := hev.eventuallyEq_nhds
        filter_upwards [hnb, hev.eventuallyEq_nhds] with z hz hz2
        rw [hz2.deriv_eq, (hd z hz.1 hz.2).deriv]
      refine ContinuousAt.congr ?_ hev2.symm
      have hc1 : ContinuousAt (deriv f) x := (hf x hx).2.continuousAt
      have hc2 : ContinuousAt f x := (hf x hx).1.continuousAt
      exact ((hc1.mul (continuousAt_id.sub continuousAt_const)).sub
        ((hc2.sub continuousAt_const).mul continuousAt_const)).div
        ((continuousAt_id.sub continuousAt_const).pow 2) (pow_ne_zero 2 hne)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.dslope_c1_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dslope_c1_at

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
