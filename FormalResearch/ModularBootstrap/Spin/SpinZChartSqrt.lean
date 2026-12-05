module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZChartCover

/-!
# SPIN-Z Part L: the square-root chart lemma for `zeta_{b_t}` at the slit tip

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a (`spinnotes:L3a`),
the last paragraph of its proof (chart hypotheses of `tip_average`), and the shared chart facts of
`eq:L41`.

Write `s = b_t - b`, `A = sinh^2(pi b_t)`.  From `A - sinh^2(pi b) = sinh(pi s) sinh(pi(2 b_t - s))`
one gets `zeta_{b_t}(b)^2 = G(s) := (A - sinh^2(pi (b_t - s)))/cosh^2(pi (b_t - s))`, holomorphic
on `|s| < 1/4` with `G(0) = 0`, hence `G(s) = s V(s)` with `V = dslope G 0` holomorphic, real on `ℝ`,
`V(0) = 2 pi tanh(pi b_t) > 0`, `|G'| ≤ 24 pi (1 + A)` and so `|V| ≤ 24 pi (1+A)` on `|s| < 1/4`.
Cauchy estimates make `V` Lipschitz on `|s| < 1/8`, and `V(conj s) = conj V(s)` gives
`|Im V(s)| ≤ L |Im s|`.  Then `2 (Re zeta)^2 = |zeta|^2 + Re (zeta^2) = |s V| + Re (s V)`, which
is bounded below by `(v_1/2)(r + Re s)`, and `|s + r|^2 = 2 r (r + Re s)` on `|s| = r`.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- `zeta_{b_t}(b)^2` as a function of `s = b_t - b`. -/
noncomputable def chartSq (bt : ℝ) (s : ℂ) : ℂ :=
  (((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * ((bt : ℂ) - s)) ^ 2) /
    Complex.cosh (π * ((bt : ℂ) - s)) ^ 2

/-- The analytic factor `V = G(s)/s` of `zeta_{b_t}^2 = s V(s)`. -/
noncomputable def chartV (bt : ℝ) : ℂ → ℂ := dslope (chartSq bt) 0

lemma chartSq_zero (bt : ℝ) : chartSq bt 0 = 0 := by
  unfold chartSq aOfBt
  simp only [sub_zero]
  have : ((Real.sinh (π * bt) ^ 2 : ℝ) : ℂ) = Complex.sinh (π * (bt : ℂ)) ^ 2 := by
    rw [Complex.ofReal_pow, Complex.ofReal_sinh, Complex.ofReal_mul]
  rw [this, sub_self, zero_div]

lemma norm_cosh_ge {bt : ℝ} {s : ℂ} (hs : ‖s‖ < 1 / 4) :
    1 / 2 ≤ ‖Complex.cosh (π * ((bt : ℂ) - s))‖ := by
  have hy : |((bt : ℂ) - s).im| < 1 / 4 := by
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
    exact lt_of_le_of_lt (Complex.abs_im_le_norm s) hs
  have hre := (sinh_re_im ((bt : ℂ) - s)).2.2.1
  have hc1 : 1 ≤ Real.cosh (π * ((bt : ℂ) - s).re) := Real.one_le_cosh _
  have hcos : 1 / 2 ≤ Real.cos (π * ((bt : ℂ) - s).im) := by
    have h1 : Real.cos (π * ((bt : ℂ) - s).im) = Real.cos (π * |((bt : ℂ) - s).im|) := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
    rw [h1]
    have h2 : Real.cos (π / 4) ≤ Real.cos (π * |((bt : ℂ) - s).im|) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      nlinarith [Real.pi_pos]
    have h3 : (1 : ℝ) / 2 ≤ Real.cos (π / 4) := by
      rw [Real.cos_pi_div_four]
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have : 1 / 2 ≤ (Complex.cosh (π * ((bt : ℂ) - s))).re := by
    rw [hre]; nlinarith
  exact this.trans (Complex.re_le_norm _)


lemma hasDerivAt_chartSq {bt : ℝ} {s : ℂ} (hs : ‖s‖ < 1 / 4) :
    HasDerivAt (chartSq bt)
      (2 * π * (1 + (aOfBt bt : ℂ)) * Complex.sinh (π * ((bt : ℂ) - s)) /
        Complex.cosh (π * ((bt : ℂ) - s)) ^ 3) s := by
  have hC0 : Complex.cosh (π * ((bt : ℂ) - s)) ≠ 0 := by
    intro h
    have := norm_cosh_ge (bt := bt) hs
    rw [h, norm_zero] at this; linarith
  have hin : HasDerivAt (fun s : ℂ => (π : ℂ) * ((bt : ℂ) - s)) (-(π : ℂ)) s := by
    have := ((hasDerivAt_id s).const_sub (bt : ℂ)).const_mul (π : ℂ)
    simpa using this
  have hS := hin.csinh
  have hC := hin.ccosh
  have hnum : HasDerivAt (fun s : ℂ => ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * ((bt : ℂ) - s)) ^ 2)
      (-(2 * Complex.sinh (π * ((bt : ℂ) - s)) * (Complex.cosh (π * ((bt : ℂ) - s)) * -(π : ℂ)))) s := by
    have := (hS.pow 2).const_sub ((aOfBt bt : ℝ) : ℂ)
    simpa using this
  have hden : HasDerivAt (fun s : ℂ => Complex.cosh (π * ((bt : ℂ) - s)) ^ 2)
      (2 * Complex.cosh (π * ((bt : ℂ) - s)) * (Complex.sinh (π * ((bt : ℂ) - s)) * -(π : ℂ))) s := by
    simpa using hC.fun_pow 2
  have hdiv := hnum.div hden (pow_ne_zero 2 hC0)
  unfold chartSq
  refine hdiv.congr_deriv ?_
  set S := Complex.sinh (π * ((bt : ℂ) - s))
  set C := Complex.cosh (π * ((bt : ℂ) - s))
  have hCS : C ^ 2 = 1 + S ^ 2 := cosh_sq_eq _
  field_simp
  linear_combination S * hCS


lemma norm_deriv_chartSq_le {bt : ℝ} {s : ℂ} (hs : ‖s‖ < 1 / 4) :
    ‖2 * π * (1 + (aOfBt bt : ℂ)) * Complex.sinh (π * ((bt : ℂ) - s)) /
        Complex.cosh (π * ((bt : ℂ) - s)) ^ 3‖ ≤ 24 * π * (1 + aOfBt bt) := by
  set S := Complex.sinh (π * ((bt : ℂ) - s))
  set C := Complex.cosh (π * ((bt : ℂ) - s))
  have hA : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
  have hC := norm_cosh_ge (bt := bt) hs
  have hCpos : 0 < ‖C‖ := by linarith
  have hCS : C ^ 2 = 1 + S ^ 2 := cosh_sq_eq _
  have hS2 : ‖S‖ ^ 2 ≤ ‖C‖ ^ 2 + 1 := by
    have : S ^ 2 = C ^ 2 - 1 := by rw [hCS]; ring
    calc ‖S‖ ^ 2 = ‖S ^ 2‖ := by rw [norm_pow]
      _ = ‖C ^ 2 - 1‖ := by rw [this]
      _ ≤ ‖C ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖C‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
  have hS3 : ‖S‖ ≤ 3 * ‖C‖ := by
    have h1 : ‖S‖ ^ 2 ≤ (3 * ‖C‖) ^ 2 := by nlinarith
    exact le_of_sq_le_sq (by simpa using h1) (by positivity) |> fun h => h
  have h1A : ‖(1 + (aOfBt bt : ℂ))‖ = 1 + aOfBt bt := by
    rw [show (1 + (aOfBt bt : ℂ)) = ((1 + aOfBt bt : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, h1A]
  have hpi : ‖(π : ℂ)‖ = π := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hpi, h2, div_le_iff₀ (by positivity)]
  have h3 : 1 ≤ 4 * ‖C‖ ^ 2 := by nlinarith
  have h4 : ‖S‖ * ‖C‖ ^ 3 ≥ 0 := by positivity
  have : 2 * π * (1 + aOfBt bt) * ‖S‖ ≤ 24 * π * (1 + aOfBt bt) * ‖C‖ ^ 3 := by
    have hk : 0 ≤ 2 * π * (1 + aOfBt bt) := by positivity
    calc 2 * π * (1 + aOfBt bt) * ‖S‖ ≤ 2 * π * (1 + aOfBt bt) * (3 * ‖C‖) :=
          mul_le_mul_of_nonneg_left hS3 hk
      _ ≤ 2 * π * (1 + aOfBt bt) * (12 * ‖C‖ ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ hk
          nlinarith [pow_pos hCpos 2]
      _ = _ := by ring
  linarith


lemma differentiableOn_chartSq (bt : ℝ) : DifferentiableOn ℂ (chartSq bt) (ball 0 (1 / 4)) :=
  fun _ hs => (hasDerivAt_chartSq (by simpa using hs)).differentiableAt.differentiableWithinAt

lemma chartV_mul (bt : ℝ) (s : ℂ) : s * chartV bt s = chartSq bt s := by
  have := sub_smul_dslope (chartSq bt) 0 s
  unfold chartV
  simpa [chartSq_zero] using this

lemma differentiableOn_chartV (bt : ℝ) : DifferentiableOn ℂ (chartV bt) (ball 0 (1 / 4)) :=
  (Complex.differentiableOn_dslope (ball_mem_nhds 0 (by norm_num))).2 (differentiableOn_chartSq bt)

lemma chartV_zero (bt : ℝ) : chartV bt 0 = ((2 * π * Real.tanh (π * bt) : ℝ) : ℂ) := by
  unfold chartV
  rw [dslope_same, (hasDerivAt_chartSq (bt := bt) (s := 0) (by simp)).deriv]
  have hc : Real.cosh (π * bt) ≠ 0 := (Real.cosh_pos _).ne'
  have hc2 : Real.cosh (π * bt) ^ 2 = 1 + aOfBt bt := by
    unfold aOfBt; rw [Real.cosh_sq]; ring
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [sub_zero]
  have e1 : (aOfBt bt : ℂ) = ((Real.cosh (π * bt) ^ 2 - 1 : ℝ) : ℂ) := by
    congr 1; linarith
  have e2 : Complex.sinh (π * (bt : ℂ)) = ((Real.sinh (π * bt) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sinh, Complex.ofReal_mul]
  have e3 : Complex.cosh (π * (bt : ℂ)) = ((Real.cosh (π * bt) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cosh, Complex.ofReal_mul]
  rw [e1, e2, e3]
  have hcC : ((Real.cosh (π * bt) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hcC' : Complex.cosh (π * (bt : ℂ)) ≠ 0 := by rw [e3]; exact hcC
  push_cast
  field_simp
  ring

lemma chartSq_conj (bt : ℝ) (s : ℂ) : chartSq bt (starRingEnd ℂ s) = starRingEnd ℂ (chartSq bt s) := by
  have hπ : (π : ℂ) * ((bt : ℂ) - starRingEnd ℂ s) = starRingEnd ℂ ((π : ℂ) * ((bt : ℂ) - s)) := by
    simp [map_mul, map_sub, Complex.conj_ofReal]
  unfold chartSq
  rw [hπ, Complex.sinh_conj, Complex.cosh_conj]
  simp [map_div₀, map_sub, map_pow, Complex.conj_ofReal]

lemma chartV_conj (bt : ℝ) (s : ℂ) : chartV bt (starRingEnd ℂ s) = starRingEnd ℂ (chartV bt s) := by
  by_cases hs : s = 0
  · subst hs
    rw [map_zero, chartV_zero, Complex.conj_ofReal]
  · have hs' : starRingEnd ℂ s ≠ 0 := by simpa using hs
    have h1 := chartV_mul bt s
    have h2 := chartV_mul bt (starRingEnd ℂ s)
    rw [chartSq_conj] at h2
    have h3 : starRingEnd ℂ (s * chartV bt s) = starRingEnd ℂ (chartSq bt s) := by rw [h1]
    rw [map_mul] at h3
    exact mul_left_cancel₀ hs' (h2.trans h3.symm)

lemma norm_chartV_le {bt : ℝ} {s : ℂ} (hs : ‖s‖ < 1 / 4) :
    ‖chartV bt s‖ ≤ 24 * π * (1 + aOfBt bt) := by
  have hmem : s ∈ ball (0 : ℂ) (1 / 4) := by simpa using hs
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (f := chartSq bt) (s := ball (0 : ℂ) (1 / 4))
    (x := 0) (y := s) (C := 24 * π * (1 + aOfBt bt))
    (fun x hx => (hasDerivAt_chartSq (by simpa using hx)).differentiableAt)
    (fun x hx => by
      rw [(hasDerivAt_chartSq (by simpa using hx)).deriv]
      exact norm_deriv_chartSq_le (by simpa using hx))
    (convex_ball _ _) (by simp) hmem
  by_cases h0 : s = 0
  · subst h0
    unfold chartV
    rw [dslope_same, (hasDerivAt_chartSq (bt := bt) (s := 0) (by simp)).deriv]
    exact norm_deriv_chartSq_le (by simp)
  · have hpos : 0 < ‖s‖ := norm_pos_iff.2 h0
    have h1 := chartV_mul bt s
    rw [chartSq_zero, sub_zero, ← h1, norm_mul, sub_zero] at hb
    rw [mul_comm (24 * π * (1 + aOfBt bt))] at hb
    exact le_of_mul_le_mul_left hb hpos


/-- Cauchy estimate for `V` on `|s| < 1/8`. -/
lemma norm_deriv_chartV_le {bt M : ℝ} (hM : 24 * π * (1 + aOfBt bt) ≤ M) {s : ℂ} (hs : ‖s‖ < 1 / 8) :
    ‖deriv (chartV bt) s‖ ≤ 8 * M := by
  have hcl : closedBall s (1 / 8) ⊆ ball (0 : ℂ) (1 / 4) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by simpa using norm_add_le (w - s) s
    linarith
  have hd : DiffContOnCl ℂ (chartV bt) (ball s (1 / 8)) :=
    (differentiableOn_chartV bt).diffContOnCl_ball hcl
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := 1 / 8) (C := M)
    (f := chartV bt) (by norm_num) hd (fun z hz => by
      have hz' : ‖z‖ < 1 / 4 := by simpa using (hcl (sphere_subset_closedBall hz))
      exact (norm_chartV_le hz').trans hM)
  calc ‖deriv (chartV bt) s‖ ≤ M / (1 / 8) := this
    _ = 8 * M := by ring

lemma chartV_lipschitz {bt M : ℝ} (hM : 24 * π * (1 + aOfBt bt) ≤ M) {x y : ℂ}
    (hx : ‖x‖ < 1 / 8) (hy : ‖y‖ < 1 / 8) :
    ‖chartV bt y - chartV bt x‖ ≤ 8 * M * ‖y - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f := chartV bt) (s := ball (0 : ℂ) (1 / 8))
    (fun z hz => ?_) (fun z hz => norm_deriv_chartV_le hM (by simpa using hz)) (convex_ball _ _)
    (by simpa using hx) (by simpa using hy)
  have hz' : z ∈ ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff] at hz ⊢; linarith
  exact (differentiableOn_chartV bt).differentiableAt (isOpen_ball.mem_nhds hz')

lemma chartV_im_le {bt M : ℝ} (hM : 24 * π * (1 + aOfBt bt) ≤ M) {s : ℂ} (hs : ‖s‖ < 1 / 8) :
    |(chartV bt s).im| ≤ 8 * M * |s.im| := by
  have hs' : ‖starRingEnd ℂ s‖ < 1 / 8 := by simpa using hs
  have h := chartV_lipschitz hM hs' hs
  rw [chartV_conj] at h
  have e1 : chartV bt s - starRingEnd ℂ (chartV bt s) = ((2 * (chartV bt s).im : ℝ) : ℂ) * Complex.I :=
    Complex.sub_conj _
  have e2 : s - starRingEnd ℂ s = ((2 * s.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj _
  have h' : ‖chartV bt s - starRingEnd ℂ (chartV bt s)‖ ≤ 8 * M * ‖s - starRingEnd ℂ s‖ := h
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h'
  linarith

lemma chartV_re_ge {bt M v0 : ℝ} (hM : 24 * π * (1 + aOfBt bt) ≤ M)
    (hv : v0 ≤ 2 * π * Real.tanh (π * bt)) {s : ℂ} (hs : ‖s‖ < 1 / 8)
    (hsr : 8 * M * ‖s‖ ≤ v0 / 2) : v0 / 2 ≤ (chartV bt s).re := by
  have h := chartV_lipschitz hM (x := 0) (y := s) (by simp) hs
  rw [sub_zero] at h
  have h0 : (chartV bt 0).re = 2 * π * Real.tanh (π * bt) := by
    rw [chartV_zero, Complex.ofReal_re]
  have h1 : |(chartV bt s).re - (chartV bt 0).re| ≤ ‖chartV bt s - chartV bt 0‖ := by
    simpa using Complex.abs_re_le_norm (chartV bt s - chartV bt 0)
  have := (abs_le.1 (h1.trans h)).1
  linarith


/-- Real-variable core: `s V` with `Re V ≥ v₁`, `|Im V| ≤ L |Im s|`, `|s| = r`, `2 L r ≤ v₁/2`
has `|s V| + Re (s V) ≥ (v₁/2)(r + Re s)`. -/
lemma chart_core {s V : ℂ} {r v1 L : ℝ} (hs : ‖s‖ = r) (hv1 : v1 ≤ V.re)
    (hIm : |V.im| ≤ L * |s.im|) (hL : 0 ≤ L) (hLr : 2 * L * r ≤ v1 / 2) :
    v1 / 2 * (r + s.re) ≤ ‖s * V‖ + (s * V).re := by
  have hr : 0 ≤ r := hs ▸ norm_nonneg s
  have hre : |s.re| ≤ r := hs ▸ Complex.abs_re_le_norm s
  have hrs : 0 ≤ r + s.re := by linarith [(abs_le.1 hre).1]
  have hsq : s.re ^ 2 + s.im ^ 2 = r ^ 2 := by
    rw [← hs, Complex.sq_norm, Complex.normSq_apply]; ring
  have him2 : s.im ^ 2 ≤ 2 * r * (r + s.re) := by
    have : s.im ^ 2 = (r - s.re) * (r + s.re) := by nlinarith
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hre).2]) hrs
  have h1 : r * V.re ≤ ‖s * V‖ := by
    rw [norm_mul, hs]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm V) hr
  have h2 : (s * V).re = s.re * V.re - s.im * V.im := by simp [Complex.mul_re]
  have h3 : s.im * V.im ≤ L * s.im ^ 2 := by
    calc s.im * V.im ≤ |s.im| * |V.im| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |s.im| * (L * |s.im|) := mul_le_mul_of_nonneg_left hIm (abs_nonneg _)
      _ = L * s.im ^ 2 := by rw [← sq_abs s.im]; ring
  have h4 : L * s.im ^ 2 ≤ L * (2 * r * (r + s.re)) := mul_le_mul_of_nonneg_left him2 hL
  have h5 : v1 * (r + s.re) ≤ V.re * (r + s.re) := mul_le_mul_of_nonneg_right hv1 hrs
  have h6 : 2 * L * r * (r + s.re) ≤ v1 / 2 * (r + s.re) := mul_le_mul_of_nonneg_right hLr hrs
  rw [h2]
  nlinarith only [h1, h3, h4, h5, h6]

lemma two_mul_re_sq (z : ℂ) : 2 * z.re ^ 2 = ‖z‖ ^ 2 + (z ^ 2).re := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq_re]; ring

lemma norm_add_real_sq {s : ℂ} {r : ℝ} (hs : ‖s‖ = r) : ‖s + (r : ℂ)‖ ^ 2 = 2 * r * (r + s.re) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hsq : s.re ^ 2 + s.im ^ 2 = r ^ 2 := by
    rw [← hs, Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  nlinarith

lemma zetaB_sq_eq {bt : ℝ} {b : ℂ} :
    zetaB (aOfBt bt) b ^ 2 = chartSq bt ((bt : ℂ) - b) := by
  unfold zetaB chartSq
  rw [sub_sub_cancel, div_pow, csqrt_sq]

lemma zetaB_re_nonneg_of_real {bt : ℝ} {x : ℝ} : 0 ≤ (zetaB (aOfBt bt) (x : ℂ)).re := by
  unfold zetaB
  have : Complex.cosh (π * (x : ℂ)) = ((Real.cosh (π * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cosh, Complex.ofReal_mul]
  rw [this, Complex.div_ofReal_re]
  exact div_nonneg (csqrt_re_nonneg _) (Real.cosh_pos _).le


/-- **Square-root chart lemma** (shared by `spinnotes:L3a` / `eq:L-tip-average` and `eq:L41`).
Let `A = sinh²(π b_t)`, `ζ = zetaB A`.  Fix `v₀ > 0` with `v₀ ≤ 2π tanh(π b_t)` and `M` with
`24π(1 + A) ≤ M`.  Then for every `0 < r ≤ v₀/(64 M)` and every `b` on the circle `|b - b_t| = r`
(including the slit point `b = b_t + r`):
`Re ζ(b) ≥ (√v₀/2) |b - (b_t + r)|/(2√r)` and `|ζ(b)| ≤ √M √r`.
The constants `v₀`, `M` are monotone in `b_t`: for `b_t ∈ [β₁, β₂]` one may take
`v₀ = 2π tanh(π β₁)`, `M = 24π cosh²(π β₂)` (`zetaB_chart_uniform`). -/
theorem zetaB_chart {bt M v0 r : ℝ} (hbt : 0 < bt) (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) (hr : 0 < r) (hr0 : r ≤ v0 / (64 * M)) :
    (∀ b : ℂ, ‖b - bt‖ = r →
      √v0 / 2 * ‖b - (bt + r)‖ / (2 * √r) ≤ (zetaB (aOfBt bt) b).re) ∧
    (∀ b : ℂ, ‖b - bt‖ = r → ‖zetaB (aOfBt bt) b‖ ≤ √M * √r) := by
  have hpi := Real.pi_pos
  have hA : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
  have hMpos : 0 < M := by nlinarith
  have h64 : 64 * M * r ≤ v0 := by
    rw [le_div_iff₀ (by positivity)] at hr0; linarith
  have hv2pi : v0 ≤ 2 * π := by
    have := Real.tanh_lt_one (π * bt)
    nlinarith
  have hr8 : r < 1 / 8 := by nlinarith
  -- common facts for a point `b` on the circle
  have key : ∀ b : ℂ, ‖b - bt‖ = r →
      ‖(bt : ℂ) - b‖ = r ∧ 2 * (zetaB (aOfBt bt) b).re ^ 2 =
        ‖((bt : ℂ) - b) * chartV bt ((bt : ℂ) - b)‖ + (((bt : ℂ) - b) * chartV bt ((bt : ℂ) - b)).re ∧
      ‖zetaB (aOfBt bt) b‖ ^ 2 = r * ‖chartV bt ((bt : ℂ) - b)‖ := by
    intro b hb
    have hs : ‖(bt : ℂ) - b‖ = r := by rw [norm_sub_rev]; exact hb
    have hsq := zetaB_sq_eq (bt := bt) (b := b)
    rw [← chartV_mul] at hsq
    refine ⟨hs, ?_, ?_⟩
    · have := two_mul_re_sq (zetaB (aOfBt bt) b)
      rw [hsq] at this
      rw [this, ← norm_pow, hsq]
    · rw [← norm_pow, hsq, norm_mul, hs]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨hs, h2X, -⟩ := key b hb
    set s : ℂ := (bt : ℂ) - b with hsdef
    have hs18 : ‖s‖ < 1 / 8 := by rw [hs]; exact hr8
    -- nonnegativity of Re ζ
    have hX0 : 0 ≤ (zetaB (aOfBt bt) b).re := by
      by_cases hbm : b ∈ slitStrip bt
      · exact (zetaB_re_pos hbt hbm).le
      · have him : |b.im| < 1 / 2 := by
          have : |b.im| ≤ ‖b - bt‖ := by simpa using Complex.abs_im_le_norm (b - bt)
          linarith
        have hreal : b.im = 0 := by
          by_contra hne
          exact hbm ⟨him, fun h => hne h.1⟩
        have : b = ((b.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hreal])
        rw [this]
        exact zetaB_re_nonneg_of_real
    have hVre := chartV_re_ge hM hv hs18 (by rw [hs]; nlinarith)
    have hVim := chartV_im_le hM hs18
    have hcore := chart_core (s := s) (V := chartV bt s) (r := r) (v1 := v0 / 2) (L := 8 * M) hs hVre
      hVim (by positivity) (by nlinarith)
    have hX2 : v0 / 8 * (r + s.re) ≤ (zetaB (aOfBt bt) b).re ^ 2 := by
      linarith
    have hT : ‖b - (bt + r)‖ = ‖s + (r : ℂ)‖ := by
      rw [hsdef, ← norm_neg]; congr 1; ring
    have hT2 := norm_add_real_sq hs
    have hsr : 0 < √r := Real.sqrt_pos.2 hr
    have hsr2 : √r ^ 2 = r := Real.sq_sqrt hr.le
    have hsv : √v0 ^ 2 = v0 := Real.sq_sqrt hv0.le
    rw [hT]
    set T := ‖s + (r : ℂ)‖
    have hT0 : 0 ≤ T := norm_nonneg _
    by_contra hcon
    push Not at hcon
    have hlhs0 : 0 ≤ √v0 / 2 * T / (2 * √r) := by positivity
    have hsq' : (zetaB (aOfBt bt) b).re ^ 2 < (√v0 / 2 * T / (2 * √r)) ^ 2 := by
      exact pow_lt_pow_left₀ hcon hX0 (by norm_num)
    have heq : (√v0 / 2 * T / (2 * √r)) ^ 2 = v0 / 8 * (r + s.re) := by
      have e1 : (√v0 / 2 * T / (2 * √r)) ^ 2 = √v0 ^ 2 * T ^ 2 / (16 * √r ^ 2) := by
        field_simp; ring
      rw [e1, hsv, hsr2, hT2]
      field_simp
      ring
    linarith
  · obtain ⟨hs, -, hn⟩ := key b hb
    have hs18 : ‖(bt : ℂ) - b‖ < 1 / 4 := by rw [hs]; linarith
    have hV := norm_chartV_le (bt := bt) hs18
    have : ‖zetaB (aOfBt bt) b‖ ^ 2 ≤ M * r := by
      rw [hn]
      nlinarith [mul_le_mul_of_nonneg_left (hV.trans hM) hr.le]
    rw [← Real.sqrt_mul hMpos.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith)


lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos _)

lemma tanh_mono' {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have h := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hxy)
  rw [Real.sinh_sub] at h
  nlinarith

/-- **Square-root chart lemma, uniform form.**  For `b_t ∈ [β₁, β₂]`, `0 < β₁`, and
`0 < r ≤ 2π tanh(πβ₁) / (64 · 24π cosh²(πβ₂))`, on the circle `|b - b_t| = r`:
`Re ζ_{b_t}(b) ≥ (√v₀/2)|b - (b_t + r)|/(2√r)` and `|ζ_{b_t}(b)| ≤ √M √r`, with the constants
`v₀ = 2π tanh(πβ₁)`, `M = 24π cosh²(πβ₂)` independent of `b_t`. -/
theorem zetaB_chart_uniform {β₁ β₂ bt r : ℝ} (hβ₁ : 0 < β₁) (h1 : β₁ ≤ bt) (h2 : bt ≤ β₂)
    (hr : 0 < r)
    (hr0 : r ≤ 2 * π * Real.tanh (π * β₁) / (64 * (24 * π * Real.cosh (π * β₂) ^ 2))) :
    (∀ b : ℂ, ‖b - bt‖ = r →
      √(2 * π * Real.tanh (π * β₁)) / 2 * ‖b - (bt + r)‖ / (2 * √r) ≤
        (zetaB (aOfBt bt) b).re) ∧
    (∀ b : ℂ, ‖b - bt‖ = r →
      ‖zetaB (aOfBt bt) b‖ ≤ √(24 * π * Real.cosh (π * β₂) ^ 2) * √r) := by
  have hpi := Real.pi_pos
  have hbt : 0 < bt := hβ₁.trans_le h1
  refine zetaB_chart (v0 := 2 * π * Real.tanh (π * β₁)) hbt
    (mul_pos (mul_pos two_pos hpi) (tanh_pos_of_pos (mul_pos hpi hβ₁))) ?_ ?_ hr hr0
  · have := tanh_mono' (mul_le_mul_of_nonneg_left h1 hpi.le)
    nlinarith
  · have hc : Real.cosh (π * bt) ≤ Real.cosh (π * β₂) := by
      rw [Real.cosh_le_cosh, abs_of_pos (mul_pos hpi hbt), abs_of_pos (mul_pos hpi (hbt.trans_le h2))]
      exact mul_le_mul_of_nonneg_left h2 hpi.le
    have hsq : Real.cosh (π * bt) ^ 2 ≤ Real.cosh (π * β₂) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le hc 2
    have : 1 + aOfBt bt = Real.cosh (π * bt) ^ 2 := by
      unfold aOfBt; rw [Real.cosh_sq]; ring
    rw [this]
    nlinarith

/-- `ζ_{b_t}` is holomorphic on the disc `|b - b_t| < ρ` minus the slit `{Im b = 0, Re b ≥ b_t}`,
for `ρ ≤ min b_t (1/2)`. -/
theorem zetaB_differentiableOn_disc_slit {bt ρ : ℝ} (hbt : 0 < bt) (hρ : ρ ≤ min bt (1 / 2)) :
    DifferentiableOn ℂ (zetaB (aOfBt bt))
      (ball (bt : ℂ) ρ \ {b : ℂ | b.im = 0 ∧ bt ≤ b.re}) := by
  refine (zetaB_differentiableOn_slit hbt).mono ?_
  intro b ⟨hb, hs⟩
  rw [mem_ball, dist_eq_norm] at hb
  have hρ1 : ρ ≤ bt := hρ.trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / 2 := hρ.trans (min_le_right _ _)
  have him : |b.im| < 1 / 2 := by
    have : |b.im| ≤ ‖b - bt‖ := by simpa using Complex.abs_im_le_norm (b - bt)
    linarith
  refine ⟨him, fun ⟨h0, h1⟩ => hs ⟨h0, ?_⟩⟩
  have hre : |b.re - bt| ≤ ‖b - bt‖ := by simpa using Complex.abs_re_le_norm (b - bt)
  have hpos : 0 < b.re := by linarith [(abs_lt.1 (lt_of_le_of_lt hre hb)).1]
  rwa [abs_of_pos hpos] at h1

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zetaB_chart

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_chart_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zetaB_chart_uniform

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.zetaB_differentiableOn_disc_slit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zetaB_differentiableOn_disc_slit

end FormalResearch.ModularBootstrap.Spin.SpinZ
