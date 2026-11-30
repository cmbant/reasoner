module

public import FormalResearch.ModularBootstrap.Upper.Saddle.TwoSaddleContour

/-!
# The slit contour deformation of `E3` (`cts:SDV-upper`, C11 (2))

Cauchy identity for the right half-edge `∫_0^R f(v + i/2) dv` of a function `f` analytic near the closed rectangles
swept by the *dipped* five-piece contour (Paper I's contour with the middle chord lowered below the branch point near the
axis `Re b = 0`): vertical piece on the axis up to height `u_d`, horizontal piece at height `u_d` to `v₁`, vertical piece
at `v₁` up to `u₀`, horizontal chord at height `u₀` to `v₂ = v_x - u₀`, the local diagonal through `b_x`, the lower ray at
height `-u₀` and the closing vertical segment at `Re b = R`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle

private lemma abs_sub_clamp_lt' {lo hi t h : ℝ} (hlo : lo ≤ hi) (hh : 0 < h)
    (ht1 : lo - h < t) (ht2 : t < hi + h) :
    |t - min hi (max lo t)| < h := by
  rcases lt_or_ge t lo with htl | htl
  · rw [max_eq_left htl.le, min_eq_right hlo, abs_of_neg (sub_neg.mpr htl)]
    linarith
  · rcases le_or_gt t hi with hth | hth
    · rw [max_eq_right htl, min_eq_right hth, sub_self, abs_zero]
      exact hh
    · rw [max_eq_right htl, min_eq_left hth.le, abs_of_pos (sub_pos.mpr hth)]
      linarith

/-- A function analytic at every point of a closed rectangle has a primitive on an open rectangle around it. -/
lemma exists_rect_primitive {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → c ≤ z.im → z.im ≤ d → AnalyticAt ℂ f z) :
    ∃ (U : Set ℂ) (P : ℂ → ℂ),
      IsOpen U ∧
      {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} ⊆ U ∧
      ContinuousOn f U ∧
      (∀ z ∈ U, HasDerivAt P (f z) z) := by
  let K : Set ℂ := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}
  have hK_compact : IsCompact K := by
    have h := (isCompact_Icc (a := a) (b := b)).reProdIm (isCompact_Icc (a := c) (b := d))
    convert h using 1
    ext z
    simp [K, Complex.mem_reProdIm, and_assoc]
  let W : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  have hW_open : IsOpen W := isOpen_analyticAt ℂ f
  have hKW : K ⊆ W := fun z hz => hf z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  obtain ⟨ε, hε_pos, hε_thick⟩ := hK_compact.exists_thickening_subset_open hW_open hKW
  let a' : ℝ := a - ε / 2
  let b' : ℝ := b + ε / 2
  let c' : ℝ := c - ε / 2
  let d' : ℝ := d + ε / 2
  let U : Set ℂ := {z : ℂ | a' < z.re ∧ z.re < b' ∧ c' < z.im ∧ z.im < d'}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | a' < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < b'} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | c' < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < d'} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_U : K ⊆ U := fun z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := hz
    dsimp only [U, a', b', c', d']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hU_W : U ⊆ W := fun z hz => by
    apply hε_thick
    rw [Metric.mem_thickening_iff]
    let wre : ℝ := min b (max a z.re)
    let wim : ℝ := min d (max c z.im)
    let w : ℂ := (wre : ℂ) + (wim : ℂ) * Complex.I
    have hwre : w.re = wre := by simp [w]
    have hwim : w.im = wim := by simp [w]
    refine ⟨w, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hwre]; exact le_min hab (le_max_left _ _)
      · rw [hwre]; exact min_le_left _ _
      · rw [hwim]; exact le_min hcd (le_max_left _ _)
      · rw [hwim]; exact min_le_left _ _
    · rw [dist_eq_norm]
      have hre_d : |z.re - w.re| < ε / 2 := by
        rw [hwre]
        exact abs_sub_clamp_lt' hab (half_pos hε_pos) hz.1 hz.2.1
      have him_d : |z.im - w.im| < ε / 2 := by
        rw [hwim]
        exact abs_sub_clamp_lt' hcd (half_pos hε_pos) hz.2.2.1 hz.2.2.2
      calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - w.re| + |z.im - w.im| := by simp
        _ < ε / 2 + ε / 2 := add_lt_add hre_d him_d
        _ = ε := add_halves ε
  have hf_diff : DifferentiableOn ℂ f U := fun z hz => (hU_W hz).differentiableAt.differentiableWithinAt
  obtain ⟨P, hP⟩ := isExactOn_rect (a := a') (b := b') (c := c') (d := d')
    (by dsimp [a', b']; linarith) (by dsimp [c', d']; linarith) hf_diff
  exact ⟨U, P, hU_open, hK_U, hf_diff.continuousOn, hP⟩

/-- Segment integral through a primitive. -/
lemma affine_segment_integral_eq_sub' {U : Set ℂ} {f P : ℂ → ℂ}
    (hf_cont : ContinuousOn f U) (hP : ∀ z ∈ U, HasDerivAt P (f z) z)
    {z₀ dir : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ t ∈ Icc a b, z₀ + (t : ℂ) * dir ∈ U) :
    ∫ t in a..b, f (z₀ + (t : ℂ) * dir) * dir = P (z₀ + (b : ℂ) * dir) - P (z₀ + (a : ℂ) * dir) := by
  let γ : ℝ → ℂ := fun t => z₀ + (t : ℂ) * dir
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_d : ∀ t : ℝ, HasDerivAt γ dir t := fun t => by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const dir).const_add z₀
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h1
    exact h1
  have hP_cont : ContinuousOn (fun t => P (γ t)) (Icc a b) := fun t ht =>
    ((hP _ (hmem t ht)).continuousAt.comp_of_eq hγ_cont.continuousAt rfl).continuousWithinAt
  have hP_d : ∀ t ∈ Ioo a b, HasDerivAt (fun s => P (γ s)) (f (γ t) * dir) t := fun t ht =>
    (hP _ (hmem t (Ioo_subset_Icc_self ht))).comp t (hγ_d t)
  have hint : IntervalIntegrable (fun t => f (γ t) * dir) volume a b := by
    have hcont : ContinuousOn (fun t => f (γ t) * dir) (Icc a b) :=
      (hf_cont.comp hγ_cont.continuousOn hmem).mul continuousOn_const
    exact (hcont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hP_cont hP_d hint

/-- Horizontal segment at height `h`. -/
lemma hseg_h {U : Set ℂ} {f P : ℂ → ℂ}
    (hf_cont : ContinuousOn f U) (hP : ∀ z ∈ U, HasDerivAt P (f z) z)
    {a b h : ℝ} (hab : a ≤ b) (hmem : ∀ t ∈ Icc a b, (t : ℂ) + Complex.I * (h : ℂ) ∈ U) :
    ∫ v in a..b, f ((v : ℂ) + Complex.I * (h : ℂ)) =
      P ((b : ℂ) + Complex.I * (h : ℂ)) - P ((a : ℂ) + Complex.I * (h : ℂ)) := by
  have := affine_segment_integral_eq_sub' hf_cont hP (z₀ := Complex.I * (h : ℂ)) (dir := 1)
    hab (fun t ht => by simpa [add_comm] using hmem t ht)
  simp only [mul_one] at this
  have h2 : ∫ v in a..b, f ((v : ℂ) + Complex.I * (h : ℂ)) =
      ∫ v in a..b, f (Complex.I * (h : ℂ) + (v : ℂ)) :=
    intervalIntegral.integral_congr fun v _ => by simp only [add_comm]
  rw [h2, this, add_comm (Complex.I * (h : ℂ)) (b : ℂ), add_comm (Complex.I * (h : ℂ)) (a : ℂ)]

/-- Vertical segment at abscissa `x`. -/
lemma hseg_v {U : Set ℂ} {f P : ℂ → ℂ}
    (hf_cont : ContinuousOn f U) (hP : ∀ z ∈ U, HasDerivAt P (f z) z)
    {x c d : ℝ} (hcd : c ≤ d) (hmem : ∀ t ∈ Icc c d, (x : ℂ) + (t : ℂ) * Complex.I ∈ U) :
    Complex.I * ∫ t in c..d, f ((x : ℂ) + (t : ℂ) * Complex.I) =
      P ((x : ℂ) + (d : ℂ) * Complex.I) - P ((x : ℂ) + (c : ℂ) * Complex.I) := by
  have := affine_segment_integral_eq_sub' hf_cont hP (z₀ := (x : ℂ)) (dir := Complex.I) hcd hmem
  rw [← this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [mul_comm]

lemma exp_neg_I_pi_div_four_eq' :
    Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) =
      ((√2 / 2 : ℝ) : ℂ) - ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show -Complex.I * (Real.pi / 4 : ℂ) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, show -Real.pi / 4 = -(Real.pi / 4) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- **The dipped contour identity.**  For `f` analytic near the rectangles `[0,v₁] × [1/2, 1/2+u_d]` and
`[v₁,R] × [1/2-u₀, 1/2+u₀]`, `∫_0^R f(v + i/2) dv` equals the sum of the seven pieces of the dipped contour. -/
theorem contour_identity {f : ℂ → ℂ} {ud u₀ v₁ vx R : ℝ}
    (hud : 0 < ud) (hdu : ud ≤ u₀) (hv₁ : 0 ≤ v₁) (hv₂ : v₁ ≤ vx - u₀) (hu₀ : 0 < u₀)
    (hR : vx + u₀ ≤ R)
    (hdip : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ v₁ → 1 / 2 ≤ z.im → z.im ≤ 1 / 2 + ud → AnalyticAt ℂ f z)
    (hright : ∀ z : ℂ, v₁ ≤ z.re → z.re ≤ R → 1 / 2 - u₀ ≤ z.im → z.im ≤ 1 / 2 + u₀ →
      AnalyticAt ℂ f z) :
    (∫ v in (0 : ℝ)..R, f ((v : ℂ) + Complex.I / 2)) =
      Complex.I * (∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ v in (0 : ℝ)..v₁, f ((v : ℂ) + Complex.I * ((1 / 2 + ud : ℝ) : ℂ))) +
      Complex.I * (∫ t in (1 / 2 + ud : ℝ)..(1 / 2 + u₀), f ((v₁ : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ v in v₁..(vx - u₀), f ((v : ℂ) + Complex.I * ((1 / 2 + u₀ : ℝ) : ℂ))) +
      (∫ r in (-(√2 * u₀))..(√2 * u₀),
        f (((vx : ℂ) + Complex.I / 2) + (r : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) *
          Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) +
      (∫ v in (vx + u₀)..R, f ((v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ))) +
      Complex.I * (∫ t in (1 / 2 - u₀ : ℝ)..(1 / 2), f ((R : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨U₁, P₁, -, hK₁, hc₁, hP₁⟩ := exists_rect_primitive (a := 0) (b := v₁) (c := 1 / 2)
    (d := 1 / 2 + ud) hv₁ (by linarith) hdip
  obtain ⟨U₂, P₂, -, hK₂, hc₂, hP₂⟩ := exists_rect_primitive (a := v₁) (b := R) (c := 1 / 2 - u₀)
    (d := 1 / 2 + u₀) (by linarith) (by linarith) hright
  have hm1 : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ v₁ → 1 / 2 ≤ z.im → z.im ≤ 1 / 2 + ud → z ∈ U₁ :=
    fun z a b c d => hK₁ ⟨a, b, c, d⟩
  have hm2 : ∀ z : ℂ, v₁ ≤ z.re → z.re ≤ R → 1 / 2 - u₀ ≤ z.im → z.im ≤ 1 / 2 + u₀ → z ∈ U₂ :=
    fun z a b c d => hK₂ ⟨a, b, c, d⟩
  have hhalf : ∀ v : ℝ, (v : ℂ) + Complex.I / 2 = (v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ) := fun v => by
    push_cast; ring
  -- P₁ pieces
  have e1 : ∫ v in (0 : ℝ)..v₁, f ((v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) =
      P₁ ((v₁ : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) - P₁ (((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) :=
    hseg_h hc₁ hP₁ hv₁ fun t ht => hm1 _ (by simp [ht.1]) (by simpa using ht.2) (by simp <;> linarith) (by simp; linarith)
  have e2 : Complex.I * ∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      P₁ (((0 : ℝ) : ℂ) + ((1 / 2 + ud : ℝ) : ℂ) * Complex.I) - P₁ (((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) :=
    hseg_v hc₁ hP₁ (by linarith) fun t ht => hm1 _ (by simp <;> linarith) (by simpa using hv₁) (by simpa using ht.1)
      (by simpa using ht.2)
  have e3 : ∫ v in (0 : ℝ)..v₁, f ((v : ℂ) + Complex.I * ((1 / 2 + ud : ℝ) : ℂ)) =
      P₁ ((v₁ : ℂ) + Complex.I * ((1 / 2 + ud : ℝ) : ℂ)) - P₁ (((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 + ud : ℝ) : ℂ)) :=
    hseg_h hc₁ hP₁ hv₁ fun t ht => hm1 _ (by simp [ht.1]) (by simpa using ht.2) (by simp; linarith)
      (by simp <;> linarith)
  have e4 : Complex.I * ∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), f ((v₁ : ℂ) + (t : ℂ) * Complex.I) =
      P₁ ((v₁ : ℂ) + ((1 / 2 + ud : ℝ) : ℂ) * Complex.I) - P₁ ((v₁ : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) :=
    hseg_v hc₁ hP₁ (by linarith) fun t ht => hm1 _ (by simpa using hv₁) (by simp <;> linarith) (by simpa using ht.1)
      (by simpa using ht.2)
  -- P₂ pieces
  have f1 : Complex.I * ∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), f ((v₁ : ℂ) + (t : ℂ) * Complex.I) =
      P₂ ((v₁ : ℂ) + ((1 / 2 + ud : ℝ) : ℂ) * Complex.I) - P₂ ((v₁ : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) :=
    hseg_v hc₂ hP₂ (by linarith) fun t ht => hm2 _ (by simp <;> linarith) (by simp; linarith) (by simp; linarith [ht.1])
      (by simp; linarith [ht.2])
  have f2 : Complex.I * ∫ t in (1 / 2 + ud : ℝ)..(1 / 2 + u₀), f ((v₁ : ℂ) + (t : ℂ) * Complex.I) =
      P₂ ((v₁ : ℂ) + ((1 / 2 + u₀ : ℝ) : ℂ) * Complex.I) - P₂ ((v₁ : ℂ) + ((1 / 2 + ud : ℝ) : ℂ) * Complex.I) :=
    hseg_v hc₂ hP₂ (by linarith) fun t ht => hm2 _ (by simp <;> linarith) (by simp; linarith) (by simp; linarith [ht.1])
      (by simp; linarith [ht.2])
  have f3 : ∫ v in v₁..(vx - u₀), f ((v : ℂ) + Complex.I * ((1 / 2 + u₀ : ℝ) : ℂ)) =
      P₂ (((vx - u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 + u₀ : ℝ) : ℂ)) -
        P₂ ((v₁ : ℂ) + Complex.I * ((1 / 2 + u₀ : ℝ) : ℂ)) :=
    hseg_h hc₂ hP₂ hv₂ fun t ht => hm2 _ (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
      (by simp; linarith) (by simp <;> linarith)
  set D : ℂ := Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) with hDdef
  have hdir_re : D.re = √2 / 2 := by
    rw [hDdef, exp_neg_I_pi_div_four_eq']; simp
  have hdir_im : D.im = -(√2 / 2) := by
    rw [hDdef, exp_neg_I_pi_div_four_eq']; simp
  have h_s2 : (√2 * u₀) * (√2 / 2) = u₀ := by
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [hsq]
  have h_s2' : 0 < √2 / 2 := by positivity
  have f4 : ∫ r in (-(√2 * u₀))..(√2 * u₀),
        f (((vx : ℂ) + Complex.I / 2) + (r : ℂ) * D) * D =
      P₂ (((vx + u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ)) -
        P₂ (((vx - u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 + u₀ : ℝ) : ℂ)) := by
    have hl : 0 ≤ √2 * u₀ := by positivity
    have h := affine_segment_integral_eq_sub' hc₂ hP₂
      (z₀ := (vx : ℂ) + Complex.I / 2) (dir := D)
      (a := -(√2 * u₀)) (b := √2 * u₀) (by linarith) fun t ht => by
        have hre : (((vx : ℂ) + Complex.I / 2) + (t : ℂ) * D).re
            = vx + t * (√2 / 2) := by simp [hdir_re]
        have him : (((vx : ℂ) + Complex.I / 2) + (t : ℂ) * D).im
            = 1 / 2 - t * (√2 / 2) := by simp [hdir_im]; ring
        have ht1 : t * (√2 / 2) ≤ u₀ := by
          calc t * (√2 / 2) ≤ (√2 * u₀) * (√2 / 2) := mul_le_mul_of_nonneg_right ht.2 h_s2'.le
            _ = u₀ := h_s2
        have ht2 : -u₀ ≤ t * (√2 / 2) := by
          calc -u₀ = (-(√2 * u₀)) * (√2 / 2) := by rw [neg_mul, h_s2]
            _ ≤ t * (√2 / 2) := mul_le_mul_of_nonneg_right ht.1 h_s2'.le
        exact hm2 _ (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; linarith)
          (by rw [him]; linarith)
    rw [h]
    have e5 : (vx : ℂ) + Complex.I / 2 + ((√2 * u₀ : ℝ) : ℂ) * D =
        ((vx + u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hdir_re]; nlinarith [h_s2]
      · simp [hdir_im]; nlinarith [h_s2]
    have e6 : (vx : ℂ) + Complex.I / 2 + ((-(√2 * u₀) : ℝ) : ℂ) * D =
        ((vx - u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 + u₀ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hdir_re]; nlinarith [h_s2]
      · simp [hdir_im]; nlinarith [h_s2]
    push_cast at e5 e6 ⊢
    rw [e5, e6]
  have f5 : ∫ v in (vx + u₀)..R, f ((v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ)) =
      P₂ ((R : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ)) -
        P₂ (((vx + u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ)) :=
    hseg_h hc₂ hP₂ hR fun t ht => hm2 _ (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
      (by simp <;> linarith) (by simp; linarith)
  have f6 : Complex.I * ∫ t in (1 / 2 - u₀ : ℝ)..(1 / 2), f ((R : ℂ) + (t : ℂ) * Complex.I) =
      P₂ ((R : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) - P₂ ((R : ℂ) + ((1 / 2 - u₀ : ℝ) : ℂ) * Complex.I) :=
    hseg_v hc₂ hP₂ (by linarith) fun t ht => hm2 _ (by simp; linarith) (by simp <;> linarith)
      (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
  have f7 : ∫ v in v₁..(vx - u₀), f ((v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) =
      P₂ (((vx - u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) - P₂ ((v₁ : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) :=
    hseg_h hc₂ hP₂ hv₂ fun t ht => hm2 _ (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
      (by simp <;> linarith) (by simp; linarith)
  have f8 : ∫ v in (vx - u₀)..R, f ((v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) =
      P₂ ((R : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) - P₂ (((vx - u₀ : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) :=
    hseg_h hc₂ hP₂ (by linarith) fun t ht => hm2 _ (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
      (by simp <;> linarith) (by simp; linarith)
  have f9 : Complex.I * ∫ t in (1 / 2 : ℝ)..(1 / 2 + u₀), f (((vx - u₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      P₂ (((vx - u₀ : ℝ) : ℂ) + ((1 / 2 + u₀ : ℝ) : ℂ) * Complex.I) -
        P₂ (((vx - u₀ : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) :=
    hseg_v hc₂ hP₂ (by linarith) fun t ht => hm2 _ (by simp; linarith) (by simp; linarith)
      (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
  -- split the edge integral
  have hcont : ∀ {U : Set ℂ} {a b : ℝ}, ContinuousOn f U → a ≤ b →
      (∀ t ∈ Icc a b, (t : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ) ∈ U) →
      IntervalIntegrable (fun v : ℝ => f ((v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ))) volume a b :=
    fun hc hab hmem =>
      ((hc.comp (by fun_prop : Continuous fun v : ℝ => (v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)).continuousOn
        hmem).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have i1 := hcont hc₁ hv₁ fun t ht => hm1 _ (by simp [ht.1]) (by simpa using ht.2) (by simp) (by simp <;> linarith)
  have i2 := hcont hc₂ hv₂ fun t ht => hm2 _ (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
    (by simp <;> linarith) (by simp <;> linarith)
  have i3 := hcont hc₂ (by linarith : vx - u₀ ≤ R) fun t ht => hm2 _ (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
    (by simp <;> linarith) (by simp <;> linarith)
  have hsum : ∫ v in (0 : ℝ)..R, f ((v : ℂ) + Complex.I / 2) =
      (∫ v in (0 : ℝ)..v₁, f ((v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ))) +
      (∫ v in v₁..(vx - u₀), f ((v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ))) +
      (∫ v in (vx - u₀)..R, f ((v : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ))) := by
    simp only [hhalf]
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  have hI : ∀ x y : ℝ, (x : ℂ) + Complex.I * (y : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := fun x y => by ring
  simp only [hI] at e1 e3 f3 f4 f5 f7 f8 hsum ⊢
  rw [hsum]
  linear_combination e1 + f7 + f8 - e2 - e3 - f2 - f3 - f4 - f5 - f6 + e4 - f1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.contour_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contour_identity

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
