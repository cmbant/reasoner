module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZChartSqrt

/-!
# SPIN-Z Part L: the `w = √(b_t - b)` form of the tip chart

Paper: `spinning_integer_liouville.tex`, Lemma L.3a and `eq:L41` (shared chart facts).  With
`s = w²`, `ζ_{b_t}(b_t - w²) = χ(w) := w h(w²)`, `h = √V` (principal root, `Re V ≥ v₀/2`), where
`ζ² = s V(s)` (`Spin/SpinZChartSqrt`).  This module proves, for `|w|² ≤ r₀ = v₀/(64 M)`:

* `chiW_sq`, `zetaB_eq_chiW`: `χ² = ζ_{b_t}(b_t - w²)²` and `ζ_{b_t}(b_t - w²) = χ(w)` for `Re w > 0`;
* `hasDerivAt_chiW_zero`: `χ'(0) = √(2π tanh(π b_t))`;
* `chiW_divided_difference`: `|(χ(w) - χ(v))/(w - v) - χ'(0)| ≤ K max(|w|,|v|)²`;
* `chiW_re_sub_le`: `|Re χ(w) - χ'(0) Re w| ≤ K |w|² |Re w|`,

with `K = 3 L_h`, `L_h = 4M/√(v₀/2)`, uniform in `b_t` exactly as in `zetaB_chart`.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma norm_csqrt_sq (a : ℂ) : ‖csqrt a‖ ^ 2 = ‖a‖ := by rw [← norm_pow, csqrt_sq]

lemma re_csqrt_ge {a : ℂ} {m : ℝ} (ha : m ≤ a.re) : √m ≤ (csqrt a).re := by
  have h := two_mul_re_sq (csqrt a)
  rw [csqrt_sq, norm_csqrt_sq] at h
  have h1 : a.re ≤ ‖a‖ := Complex.re_le_norm a
  exact Real.sqrt_le_iff.2 ⟨csqrt_re_nonneg _, by linarith⟩

lemma norm_csqrt_sub_le {a b : ℂ} {m : ℝ} (hm : 0 < m) (ha : m ≤ a.re) (hb : m ≤ b.re) :
    ‖csqrt a - csqrt b‖ ≤ ‖a - b‖ / (2 * √m) := by
  have hsm : 0 < √m := Real.sqrt_pos.2 hm
  have hsum : 2 * √m ≤ ‖csqrt a + csqrt b‖ := by
    have h1 := re_csqrt_ge ha
    have h2 := re_csqrt_ge hb
    calc 2 * √m ≤ (csqrt a + csqrt b).re := by rw [Complex.add_re]; linarith
      _ ≤ _ := Complex.re_le_norm _
  have hprod : (csqrt a - csqrt b) * (csqrt a + csqrt b) = a - b := by
    linear_combination csqrt_sq a - csqrt_sq b
  rw [le_div_iff₀ (by positivity)]
  calc ‖csqrt a - csqrt b‖ * (2 * √m) ≤ ‖csqrt a - csqrt b‖ * ‖csqrt a + csqrt b‖ :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ‖a - b‖ := by rw [← norm_mul, hprod]

/-- `h = √V`. -/
noncomputable def chiH (bt : ℝ) (s : ℂ) : ℂ := csqrt (chartV bt s)

/-- The tip chart in the variable `w = √(b_t - b)`: `χ(w) = w √V(w²)`. -/
noncomputable def chiW (bt : ℝ) (w : ℂ) : ℂ := w * chiH bt (w ^ 2)

/-- Lipschitz constant of `h` and `K/3`. -/
noncomputable def chiLip (v0 M : ℝ) : ℝ := 4 * M / √(v0 / 2)

lemma chart_ball_facts {bt M v0 : ℝ} (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) {s : ℂ} (hs : ‖s‖ ≤ v0 / (64 * M)) :
    0 < M ∧ ‖s‖ < 1 / 8 ∧ v0 / 2 ≤ (chartV bt s).re := by
  have hpi := Real.pi_pos
  have hA : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
  have hMpos : 0 < M := by nlinarith
  have h64 : 64 * M * ‖s‖ ≤ v0 := by
    rw [le_div_iff₀ (by positivity)] at hs; linarith
  have hv2pi : v0 ≤ 2 * π := by
    have := Real.tanh_lt_one (π * bt)
    nlinarith
  have hs8 : ‖s‖ < 1 / 8 := by nlinarith [norm_nonneg s]
  exact ⟨hMpos, hs8, chartV_re_ge hM hv hs8 (by nlinarith)⟩

lemma chiH_lipschitz {bt M v0 : ℝ} (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) {s s' : ℂ} (hs : ‖s‖ ≤ v0 / (64 * M))
    (hs' : ‖s'‖ ≤ v0 / (64 * M)) :
    ‖chiH bt s - chiH bt s'‖ ≤ chiLip v0 M * ‖s - s'‖ := by
  obtain ⟨hMpos, hs8, hre⟩ := chart_ball_facts hv0 hv hM hs
  obtain ⟨-, hs8', hre'⟩ := chart_ball_facts hv0 hv hM hs'
  have h1 := norm_csqrt_sub_le (by positivity : 0 < v0 / 2) hre hre'
  have h2 := chartV_lipschitz hM hs8' hs8
  unfold chiH chiLip
  have hsq : 0 < √(v0 / 2) := Real.sqrt_pos.2 (by positivity)
  calc ‖csqrt (chartV bt s) - csqrt (chartV bt s')‖
      ≤ ‖chartV bt s - chartV bt s'‖ / (2 * √(v0 / 2)) := h1
    _ ≤ (8 * M * ‖s - s'‖) / (2 * √(v0 / 2)) := by
        apply div_le_div_of_nonneg_right h2 (by positivity)
    _ = 4 * M / √(v0 / 2) * ‖s - s'‖ := by field_simp; ring

lemma chiH_zero (bt : ℝ) (hx : 0 ≤ 2 * π * Real.tanh (π * bt)) :
    chiH bt 0 = ((√(2 * π * Real.tanh (π * bt)) : ℝ) : ℂ) := by
  unfold chiH
  rw [chartV_zero, csqrt_ofReal hx]

lemma chiH_conj {bt M v0 : ℝ} (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) {s : ℂ} (hs : ‖s‖ ≤ v0 / (64 * M)) :
    chiH bt (starRingEnd ℂ s) = starRingEnd ℂ (chiH bt s) := by
  obtain ⟨-, -, hre⟩ := chart_ball_facts hv0 hv hM hs
  unfold chiH
  rw [chartV_conj, csqrt_conj]
  exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))

lemma chiH_im_le {bt M v0 : ℝ} (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) {s : ℂ} (hs : ‖s‖ ≤ v0 / (64 * M)) :
    |(chiH bt s).im| ≤ chiLip v0 M * |s.im| := by
  have hs' : ‖starRingEnd ℂ s‖ ≤ v0 / (64 * M) := by simpa using hs
  have h := chiH_lipschitz hv0 hv hM hs hs'
  rw [chiH_conj hv0 hv hM hs] at h
  have e1 : chiH bt s - starRingEnd ℂ (chiH bt s) = ((2 * (chiH bt s).im : ℝ) : ℂ) * Complex.I :=
    Complex.sub_conj _
  have e2 : s - starRingEnd ℂ s = ((2 * s.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj _
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith


lemma chiLip_nonneg {v0 M : ℝ} (hM : 0 < M) : 0 ≤ chiLip v0 M := by
  unfold chiLip; positivity

lemma chiW_sq {bt : ℝ} (w : ℂ) : chiW bt w ^ 2 = chartSq bt (w ^ 2) := by
  unfold chiW chiH
  rw [mul_pow, csqrt_sq, ← chartV_mul]

lemma M_pos_of {bt M : ℝ} (hM : 24 * π * (1 + aOfBt bt) ≤ M) : 0 < M := by
  have hpi := Real.pi_pos
  have hA : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
  nlinarith

/-- **Divided-difference form** (`eq:L41`): `(χ(w) - χ(v))/(w - v) = χ'(0) + O(max(|w|,|v|)²)`,
`χ'(0) = √(2π tanh(π b_t))`, for `|w|, |v| ≤ μ`, `μ² ≤ v₀/(64 M)`. -/
theorem chiW_divided_difference {bt M v0 μ : ℝ} (hv0 : 0 < v0)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ M)
    (hμ : μ ^ 2 ≤ v0 / (64 * M)) {w v : ℂ} (hw : ‖w‖ ≤ μ) (hv' : ‖v‖ ≤ μ) (hwv : w ≠ v) :
    ‖(chiW bt w - chiW bt v) / (w - v) - ((√(2 * π * Real.tanh (π * bt)) : ℝ) : ℂ)‖ ≤
      3 * chiLip v0 M * μ ^ 2 := by
  have hx : 0 ≤ 2 * π * Real.tanh (π * bt) := hv0.le.trans hv
  have hMpos := M_pos_of hM
  have hL := chiLip_nonneg (v0 := v0) hMpos
  have hμ0 : 0 ≤ μ := (norm_nonneg w).trans hw
  have hw2 : ‖w ^ 2‖ ≤ v0 / (64 * M) := by
    rw [norm_pow]; nlinarith [norm_nonneg w]
  have hv2 : ‖v ^ 2‖ ≤ v0 / (64 * M) := by
    rw [norm_pow]; nlinarith [norm_nonneg v]
  have h0n : ‖(0 : ℂ)‖ ≤ v0 / (64 * M) := by
    rw [norm_zero]; positivity
  have hwv' : w - v ≠ 0 := sub_ne_zero.2 hwv
  have e : (chiW bt w - chiW bt v) / (w - v) - ((√(2 * π * Real.tanh (π * bt)) : ℝ) : ℂ) =
      (chiH bt (w ^ 2) - chiH bt 0) + v * (chiH bt (w ^ 2) - chiH bt (v ^ 2)) / (w - v) := by
    rw [chiH_zero bt hx]
    unfold chiW
    field_simp
    ring
  rw [e]
  have b1 : ‖chiH bt (w ^ 2) - chiH bt 0‖ ≤ chiLip v0 M * μ ^ 2 := by
    have := chiH_lipschitz hv0 hv hM hw2 h0n
    rw [sub_zero, norm_pow] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hL)
    nlinarith [norm_nonneg w]
  have b2 : ‖v * (chiH bt (w ^ 2) - chiH bt (v ^ 2)) / (w - v)‖ ≤ 2 * chiLip v0 M * μ ^ 2 := by
    have h1 := chiH_lipschitz hv0 hv hM hw2 hv2
    have h2 : ‖w ^ 2 - v ^ 2‖ = ‖w - v‖ * ‖w + v‖ := by
      rw [← norm_mul]; congr 1; ring
    have h3 : ‖w + v‖ ≤ 2 * μ := (norm_add_le _ _).trans (by linarith)
    have hpos : 0 < ‖w - v‖ := norm_pos_iff.2 hwv'
    rw [norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖v‖ * ‖chiH bt (w ^ 2) - chiH bt (v ^ 2)‖
        ≤ ‖v‖ * (chiLip v0 M * (‖w - v‖ * ‖w + v‖)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ μ * (chiLip v0 M * (‖w - v‖ * (2 * μ))) := by
          gcongr
      _ = 2 * chiLip v0 M * μ ^ 2 * ‖w - v‖ := by ring
  calc _ ≤ ‖chiH bt (w ^ 2) - chiH bt 0‖ + ‖v * (chiH bt (w ^ 2) - chiH bt (v ^ 2)) / (w - v)‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith

/-- **`Re χ(w) = (χ'(0) + O(|w|²)) Re w`** (`eq:L41`), for `|w|² ≤ v₀/(64 M)`. -/
theorem chiW_re_sub_le {bt M v0 : ℝ} (hv0 : 0 < v0)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ M)
    {w : ℂ} (hw : ‖w‖ ^ 2 ≤ v0 / (64 * M)) :
    |(chiW bt w).re - √(2 * π * Real.tanh (π * bt)) * w.re| ≤
      3 * chiLip v0 M * ‖w‖ ^ 2 * |w.re| := by
  have hx : 0 ≤ 2 * π * Real.tanh (π * bt) := hv0.le.trans hv
  have hMpos := M_pos_of hM
  have hL := chiLip_nonneg (v0 := v0) hMpos
  have hw2 : ‖w ^ 2‖ ≤ v0 / (64 * M) := by rw [norm_pow]; exact hw
  have h0n : ‖(0 : ℂ)‖ ≤ v0 / (64 * M) := by rw [norm_zero]; positivity
  set h := chiH bt (w ^ 2) with hh
  have hre : |h.re - √(2 * π * Real.tanh (π * bt))| ≤ chiLip v0 M * ‖w‖ ^ 2 := by
    have := chiH_lipschitz hv0 hv hM hw2 h0n
    rw [sub_zero, norm_pow, chiH_zero bt hx] at this
    have h1 : |h.re - √(2 * π * Real.tanh (π * bt))| ≤ ‖h - ((√(2 * π * Real.tanh (π * bt)) : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (h - ((√(2 * π * Real.tanh (π * bt)) : ℝ) : ℂ))
    exact h1.trans this
  have him : |h.im| ≤ chiLip v0 M * (2 * |w.re| * |w.im|) := by
    have := chiH_im_le hv0 hv hM hw2
    have e : (w ^ 2).im = 2 * w.re * w.im := sq_im w
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    exact this
  have hwi : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hwi2 : |w.im| ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hwi 2
  have e : (chiW bt w).re - √(2 * π * Real.tanh (π * bt)) * w.re =
      w.re * (h.re - √(2 * π * Real.tanh (π * bt))) - w.im * h.im := by
    unfold chiW
    rw [← hh]
    simp only [Complex.mul_re]; ring
  rw [e]
  have t1 : |w.re * (h.re - √(2 * π * Real.tanh (π * bt)))| ≤ |w.re| * (chiLip v0 M * ‖w‖ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre (abs_nonneg _)
  have t2 : |w.im * h.im| ≤ 2 * chiLip v0 M * ‖w‖ ^ 2 * |w.re| := by
    rw [abs_mul]
    calc |w.im| * |h.im| ≤ |w.im| * (chiLip v0 M * (2 * |w.re| * |w.im|)) :=
          mul_le_mul_of_nonneg_left him (abs_nonneg _)
      _ = 2 * chiLip v0 M * |w.re| * |w.im| ^ 2 := by ring
      _ ≤ 2 * chiLip v0 M * |w.re| * ‖w‖ ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ |w.re * (h.re - √(2 * π * Real.tanh (π * bt)))| + |w.im * h.im| := abs_sub _ _
    _ ≤ _ := by nlinarith only [t1, t2]


lemma chiH_differentiableAt {bt M v0 : ℝ} (hv0 : 0 < v0)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ M)
    {s : ℂ} (hs : ‖s‖ ≤ v0 / (64 * M)) : DifferentiableAt ℂ (chiH bt) s := by
  obtain ⟨-, hs8, hre⟩ := chart_ball_facts hv0 hv hM hs
  have hd : DifferentiableAt ℂ (chartV bt) s :=
    (differentiableOn_chartV bt).differentiableAt
      (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
  exact csqrt_differentiableAt hd (Complex.mem_slitPlane_iff.2 (Or.inl (by linarith)))

lemma differentiableAt_chiH_sq {bt M v0 : ℝ} (hv0 : 0 < v0)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ M)
    {w : ℂ} (hw : ‖w‖ ^ 2 ≤ v0 / (64 * M)) :
    DifferentiableAt ℂ (fun w : ℂ => chiH bt (w ^ 2)) w := by
  have h1 : DifferentiableAt ℂ (chiH bt) (w ^ 2) :=
    chiH_differentiableAt hv0 hv hM (s := w ^ 2) (by rw [norm_pow]; exact hw)
  exact DifferentiableAt.comp (g := chiH bt) (f := fun w : ℂ => w ^ 2) w h1
    (differentiableAt_pow 2)

/-- `χ` is holomorphic on `|w|² ≤ v₀/(64 M)` and `χ'(0) = √(2π tanh(π b_t))`. -/
theorem hasDerivAt_chiW_zero {bt M v0 : ℝ} (hv0 : 0 < v0)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ M) :
    HasDerivAt (chiW bt) ((√(2 * π * Real.tanh (π * bt)) : ℝ) : ℂ) 0 := by
  have hMpos := M_pos_of hM
  have hx : 0 ≤ 2 * π * Real.tanh (π * bt) := hv0.le.trans hv
  have hd : DifferentiableAt ℂ (fun w : ℂ => chiH bt (w ^ 2)) 0 :=
    differentiableAt_chiH_sq hv0 hv hM (by rw [norm_zero, zero_pow two_ne_zero]; positivity)
  have h2 : HasDerivAt (chiW bt)
      (1 * chiH bt ((0 : ℂ) ^ 2) + 0 * deriv (fun w : ℂ => chiH bt (w ^ 2)) 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).fun_mul hd.hasDerivAt
  have e : chiH bt ((0 : ℂ) ^ 2) = ((√(2 * π * Real.tanh (π * bt)) : ℝ) : ℂ) := by
    rw [show ((0 : ℂ) ^ 2) = 0 by norm_num]; exact chiH_zero bt hx
  rw [e] at h2
  simpa using h2

theorem differentiableAt_chiW {bt M v0 : ℝ} (hv0 : 0 < v0)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ M)
    {w : ℂ} (hw : ‖w‖ ^ 2 ≤ v0 / (64 * M)) : DifferentiableAt ℂ (chiW bt) w :=
  differentiableAt_id.mul (differentiableAt_chiH_sq hv0 hv hM hw)

/-- **`ζ_{b_t}(b_t - w²) = χ(w)`** for `Re w > 0`, `|w|² ≤ v₀/(64 M)` and `|w|² < b_t`. -/
theorem zetaB_eq_chiW {bt M v0 : ℝ} (hbt : 0 < bt) (hv0 : 0 < v0)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ M)
    {w : ℂ} (hwre : 0 < w.re) (hw : ‖w‖ ^ 2 ≤ v0 / (64 * M)) (hwb : ‖w‖ ^ 2 < bt) :
    zetaB (aOfBt bt) ((bt : ℂ) - w ^ 2) = chiW bt w := by
  have hx : 0 ≤ 2 * π * Real.tanh (π * bt) := hv0.le.trans hv
  have hMpos := M_pos_of hM
  have hL := chiLip_nonneg (v0 := v0) hMpos
  have hw2 : ‖w ^ 2‖ ≤ v0 / (64 * M) := by rw [norm_pow]; exact hw
  -- slit strip membership
  have hsq8 : ‖w‖ ^ 2 < 1 / 8 := by
    have h8 := (chart_ball_facts hv0 hv hM hw2).2.1
    rwa [norm_pow] at h8
  have hmem : (bt : ℂ) - w ^ 2 ∈ slitStrip bt := by
    refine ⟨?_, ?_⟩
    · have h1 := Complex.abs_im_le_norm (w ^ 2)
      rw [norm_pow] at h1
      have : |((bt : ℂ) - w ^ 2).im| = |(w ^ 2).im| := by simp
      rw [this]
      linarith
    · rintro ⟨h0, h1⟩
      have him : (w ^ 2).im = 0 := by simpa using h0
      have hwim : w.im = 0 := by
        rw [sq_im] at him
        rcases mul_eq_zero.1 him with h | h
        · linarith
        · exact h
      have hsqre : (w ^ 2).re = w.re ^ 2 := by rw [sq_re, hwim]; ring
      have hn : ‖w‖ ^ 2 = w.re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hwim]; ring
      have hre : ((bt : ℂ) - w ^ 2).re = bt - w.re ^ 2 := by simp [hsqre]
      rw [hre] at h1
      have hpos : 0 < bt - w.re ^ 2 := by linarith
      rw [abs_of_pos hpos] at h1
      nlinarith [pow_pos hwre 2]
  have hz : 0 < (zetaB (aOfBt bt) ((bt : ℂ) - w ^ 2)).re := zetaB_re_pos hbt hmem
  -- positivity of Re χ
  have hbound := chiW_re_sub_le hv0 hv hM hw
  have hq : 0 < √(v0 / 2) := Real.sqrt_pos.2 (by positivity)
  have hqq : √(v0 / 2) ^ 2 = v0 / 2 := Real.sq_sqrt (by positivity)
  have hLr : chiLip v0 M * (v0 / (64 * M)) = √(v0 / 2) / 8 := by
    unfold chiLip
    field_simp
    nlinarith [hqq]
  have hx0 : √(v0 / 2) ≤ √(2 * π * Real.tanh (π * bt)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hchi : 0 < (chiW bt w).re := by
    have h1 := (abs_le.1 hbound).1
    have h2 : 3 * chiLip v0 M * ‖w‖ ^ 2 ≤ 3 * (√(v0 / 2) / 8) := by
      rw [← hLr]
      have := mul_le_mul_of_nonneg_left hw hL
      nlinarith
    have h3 : 3 * chiLip v0 M * ‖w‖ ^ 2 * |w.re| ≤ 3 * (√(v0 / 2) / 8) * w.re := by
      rw [abs_of_pos hwre]; exact mul_le_mul_of_nonneg_right h2 hwre.le
    nlinarith [mul_pos hq hwre]
  refine eq_of_sq_eq_of_re_pos hz hchi ?_
  rw [chiW_sq, zetaB_sq_eq, sub_sub_cancel]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.chiW_divided_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiW_divided_difference

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.chiW_re_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiW_re_sub_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_chiW_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_chiW_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.differentiableAt_chiW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms differentiableAt_chiW

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_eq_chiW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zetaB_eq_chiW

end FormalResearch.ModularBootstrap.Spin.SpinZ
