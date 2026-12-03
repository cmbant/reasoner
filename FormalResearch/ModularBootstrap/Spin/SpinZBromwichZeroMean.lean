module

public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichSeries

/-!
# SPIN-Z: the zero-mean contour lemma behind `isl:eq-H9`

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(1), the subtracted identity `isl:eq-H9`, in its `N`-step form.
For `c > 0`, `S in C`, `N : ℕ` and a coefficient sequence `m` with `sum |m_n| < infinity`, put `M(q) = sum_n m_n q^n`
with `q = e^{-2 pi/z}` and `f_0(z) = z^{-1/2} e^{-2 pi S/z} M(q) (1 - e^{-2 pi N/z})` (`bromG m S N`).  On the half-plane `Re z > 0` the function `f_0` is
holomorphic (`bromG_differentiableOn`: the tsum converges uniformly there because `|q| <= 1`), and
`|f_0(z)| <= K |z|^{-3/2}` for `Re z >= c` (`bromG_norm_le`; the factor by `|1 - e^{-2 pi N/z}| <= 2 pi N/|z|`,
`SpinZBromwichExpBound`).  Hence its integral over the vertical line `Re z = c`
vanishes (`integral_bromG_line_eq_zero`, the headline).

Proof of the headline: Cauchy's theorem on the rectangle `[c, X] x [-X, X]`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) expresses the line integral over `[-X, X]` through the
three other edges, each bounded by `O(X^{-1/2})` by the decay bound; the line integral over `[-X, X]` tends to the integral
over `R` because `f_0` is integrable on the line (`integrable_bromG_line`).

Scope: this is the contour step only.  The subtracted Bromwich identity is `SpinZBromwichSubtract`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The zero-mean integrand `f_0` of `isl:eq-H9`, `N`-step form: `z^{-1/2} e^{-2 pi S/z} M(q) (1 - e^{-2 pi N/z})` with
`q = e^{-2 pi/z}` and `M(q) = sum_n m_n q^n`. -/
noncomputable def bromG (m : ℕ → ℂ) (S : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  z ^ (-(1 / 2 : ℂ)) * cexp (-(2 * π * S) / z) *
    (∑' n : ℕ, m n * cexp (-(2 * π) / z) ^ n) * (1 - cexp (-(2 * π * (N : ℂ)) / z))

lemma bromG_norm_two_pi : ‖(2 * π : ℂ)‖ = 2 * π := by
  rw [norm_mul]; simp [abs_of_pos Real.pi_pos]

/-- `|exp(-(2 pi)/z)| <= 1` on the right half-plane. -/
lemma bromG_norm_exp_le_one {z : ℂ} (hz : 0 < z.re) : ‖cexp (-(2 * π) / z)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.mpr ?_
  have hinv : 0 ≤ (1 / z).re := by
    rw [one_div, Complex.inv_re]; exact div_nonneg hz.le (Complex.normSq_nonneg _)
  rw [show -(2 * π : ℂ) / z = ((-(2 * π) : ℝ) : ℂ) * (1 / z) by push_cast; ring,
    Complex.re_ofReal_mul]
  have : 0 ≤ 2 * π * (1 / z).re := mul_nonneg (by positivity) hinv
  linarith

lemma bromG_differentiableOn {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) (S : ℂ) (N : ℕ) :
    DifferentiableOn ℂ (bromG m S N) {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ z : ℂ, 0 < z.re → z ≠ 0 := fun z hz h => by
    rw [h] at hz; simp at hz
  have hdiv : ∀ (a z : ℂ), 0 < z.re → DifferentiableAt ℂ (fun w : ℂ => a / w) z :=
    fun a z hz => (differentiableAt_const a).div differentiableAt_id (hne z hz)
  have hT : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, m n * cexp (-(2 * π) / z) ^ n)
      {z : ℂ | 0 < z.re} := by
    refine differentiableOn_tsum_of_summable_norm (F := fun n z => m n * cexp (-(2 * π) / z) ^ n)
      (u := fun n => ‖m n‖) hm (fun n => ?_) hU (fun n z hz => ?_)
    · refine DifferentiableOn.mul (differentiableOn_const _) (DifferentiableOn.pow ?_ n)
      intro z hz
      exact ((hdiv (-(2 * π)) z hz).cexp).differentiableWithinAt
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (bromG_norm_exp_le_one hz))
  intro z hz
  have hz' : 0 < z.re := hz
  have hT' : DifferentiableAt ℂ (fun w : ℂ => ∑' n : ℕ, m n * cexp (-(2 * π) / w) ^ n) z :=
    hT.differentiableAt (hU.mem_nhds hz)
  have hp : DifferentiableAt ℂ (fun w : ℂ => w ^ (-(1 / 2 : ℂ))) z :=
    DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _)
      (Complex.mem_slitPlane_iff.mpr (Or.inl hz'))
  have he : DifferentiableAt ℂ (fun w : ℂ => cexp (-(2 * π * S) / w)) z :=
    (hdiv (-(2 * π * S)) z hz').cexp
  have hq : DifferentiableAt ℂ (fun w : ℂ => 1 - cexp (-(2 * π * (N : ℂ)) / w)) z :=
    (differentiableAt_const _).sub (hdiv (-(2 * π * (N : ℂ))) z hz').cexp
  exact (((hp.mul he).mul hT').mul hq).differentiableWithinAt

/-- Uniform decay: `|f_0(z)| <= K |z|^{-3/2}` on `Re z >= c`. -/
lemma bromG_norm_le {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) (S : ℂ) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, c ≤ z.re → ‖bromG m S N z‖ ≤ K * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  have hA : 0 ≤ ∑' n : ℕ, ‖m n‖ := tsum_nonneg fun n => norm_nonneg _
  refine ⟨2 * π * N * (∑' n : ℕ, ‖m n‖) * Real.exp (2 * π * ‖S‖ / c),
    mul_nonneg (mul_nonneg (by positivity) hA) (Real.exp_pos _).le, fun z hz => ?_⟩
  have hzn : c ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hc hzn
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzre : 0 < z.re := lt_of_lt_of_le hc hz
  have h1 : ‖z ^ (-(1 / 2 : ℂ))‖ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_of_ne_zero hz0]; simp
  have h2 : ‖cexp (-(2 * π * S) / z)‖ ≤ Real.exp (2 * π * ‖S‖ / c) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_div, norm_neg, norm_mul, bromG_norm_two_pi]
    exact div_le_div_of_nonneg_left (by positivity) hc hzn
  have h3 : ‖∑' n : ℕ, m n * cexp (-(2 * π) / z) ^ n‖ ≤ ∑' n : ℕ, ‖m n‖ := by
    refine tsum_of_norm_bounded hm.hasSum (fun n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (bromG_norm_exp_le_one hzre))
  -- the sharp bound `|1 - e^{-2 pi N/z}| <= 2 pi N/|z|` (`SpinZBromwichExpBound`)
  have h4 : ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖ ≤ 2 * π * (N : ℝ) / ‖z‖ :=
    (norm_one_sub_cexp_neg_le hzre N).trans (min_le_right _ _)
  have hq32 : ‖z‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖z‖) = ‖z‖ ^ (-(3 / 2 : ℝ)) := by
    rw [show (1 / ‖z‖) = ‖z‖ ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div],
      ← Real.rpow_add hzpos]
    norm_num
  unfold bromG
  rw [norm_mul, norm_mul, norm_mul, h1]
  calc ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖cexp (-(2 * π * S) / z)‖ *
        ‖∑' n : ℕ, m n * cexp (-(2 * π) / z) ^ n‖ * ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖
      ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) * Real.exp (2 * π * ‖S‖ / c) * (∑' n : ℕ, ‖m n‖) *
          (2 * π * (N : ℝ) / ‖z‖) := by
        gcongr
    _ = (2 * π * N * (∑' n : ℕ, ‖m n‖) * Real.exp (2 * π * ‖S‖ / c)) *
          (‖z‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖z‖)) := by ring
    _ = _ := by rw [hq32]

/-- Line bound: `|f_0(c + i y)| <= K (1 + |y|)^{-3/2}`. -/
lemma bromG_norm_line_le {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) (S : ℂ) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, ‖bromG m S N ((c : ℂ) + y * I)‖ ≤ K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := bromG_norm_le hm S N hc
  set κ : ℝ := min c 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨K * κ ^ (-(3 / 2 : ℝ)), mul_nonneg hK0 (Real.rpow_nonneg hκ0.le _), fun y => ?_⟩
  set q : ℂ := (c : ℂ) + y * I with hq
  have hqre : c ≤ q.re := by simp [hq]
  have hqξ : |y| ≤ ‖q‖ := by
    have : q.im = y := by simp [hq]
    rw [← this]; exact Complex.abs_im_le_norm q
  have hqc : c ≤ ‖q‖ := hqre.trans (Complex.re_le_norm q)
  have hq1 : κ * (1 + ‖y‖) ≤ ‖q‖ := by
    rw [Real.norm_eq_abs, hκ]
    have h1 : min c 1 ≤ c := min_le_left _ _
    have h2 : min c 1 ≤ 1 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg y), abs_nonneg y]
  have hpos : 0 < κ * (1 + ‖y‖) := by positivity
  calc ‖bromG m S N q‖ ≤ K * ‖q‖ ^ (-(3 / 2 : ℝ)) := hK q hqre
    _ ≤ K * (κ * (1 + ‖y‖)) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hq1 (by norm_num)) hK0
    _ = K * κ ^ (-(3 / 2 : ℝ)) * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.mul_rpow hκ0.le (by positivity)]; ring

lemma bromG_continuous_line {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) (S : ℂ) (N : ℕ) {c : ℝ}
    (hc : 0 < c) : Continuous fun y : ℝ => bromG m S N ((c : ℂ) + y * I) := by
  refine (bromG_differentiableOn hm S N).continuousOn.comp_continuous (by fun_prop) fun y => ?_
  show 0 < ((c : ℂ) + y * I).re
  simpa using hc

/-- `f_0` is integrable on the vertical line `Re z = c`, `c > 0`. -/
lemma integrable_bromG_line {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) (S : ℂ) (N : ℕ) {c : ℝ}
    (hc : 0 < c) : Integrable fun y : ℝ => bromG m S N ((c : ℂ) + y * I) := by
  obtain ⟨K, hK0, hK⟩ := bromG_norm_line_le hm S N hc
  have hint : Integrable fun y : ℝ => K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)).const_mul K
  exact hint.mono' (bromG_continuous_line hm S N hc).aestronglyMeasurable
    (Filter.Eventually.of_forall hK)

/-- **`isl:eq-H9`, contour step, `N`-step form.**  For `c > 0`, `S in C`, `N : ℕ` and `sum |m_n| < infinity`, the integral
of `f_0(z) = z^{-1/2} e^{-2 pi S/z} M(q)(1 - e^{-2 pi N/z})` over the line `Re z = c` vanishes:
`int_R f_0(c + i y) dy = 0`.  Proof by closing the contour to the right (Cauchy on `[c, X] x [-X, X]`). -/
theorem integral_bromG_line_eq_zero {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) (S : ℂ) (N : ℕ) {c : ℝ}
    (hc : 0 < c) : ∫ y : ℝ, bromG m S N ((c : ℂ) + y * I) = 0 := by
  obtain ⟨K, hK0, hK⟩ := bromG_norm_le hm S N hc
  have hU := bromG_differentiableOn hm S N
  -- pointwise decay on the edges
  have hedge : ∀ (X : ℝ) (p : ℂ), 0 < X → c ≤ p.re → X ≤ ‖p‖ →
      ‖bromG m S N p‖ ≤ K * X ^ (-(3 / 2 : ℝ)) := fun X p hX hp hXp =>
    (hK p hp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hX hXp (by norm_num)) hK0)
  -- the three edges of the rectangle `[c, X] x [-X, X]`, each of size `O(X^{-3/2} * X)`
  have hbound : ∀ X : ℝ, c ≤ X → ‖∫ y in (-X)..X, bromG m S N ((c : ℂ) + y * I)‖ ≤
      4 * K * X ^ (-(1 / 2 : ℝ)) := by
    intro X hX
    have hX0 : 0 < X := lt_of_lt_of_le hc hX
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (bromG m S N)
      ⟨c, -X⟩ ⟨X, X⟩ (hU.mono fun p hp => lt_of_lt_of_le hc (by
        have h1 := (Complex.mem_reProdIm.mp hp).1
        rcases Set.mem_uIcc.mp h1 with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact hX.trans h))
    dsimp only at hrect
    have hbot : ‖∫ x in c..X, bromG m S N ((x : ℂ) + ((-X : ℝ) : ℂ) * I)‖ ≤
        K * X ^ (-(3 / 2 : ℝ)) * |X - c| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => hedge X _ hX0 ?_ ?_
      · rw [Set.uIoc_of_le hX] at hx
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        simp only [mul_zero, sub_zero, zero_mul, add_zero]
        exact hx.1.le
      · have h := Complex.abs_im_le_norm ((x : ℂ) + ((-X : ℝ) : ℂ) * I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at h
        rw [abs_neg, abs_of_pos hX0] at h
        exact h
    have htop : ‖∫ x in c..X, bromG m S N ((x : ℂ) + (X : ℂ) * I)‖ ≤
        K * X ^ (-(3 / 2 : ℝ)) * |X - c| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => hedge X _ hX0 ?_ ?_
      · rw [Set.uIoc_of_le hX] at hx
        simpa using hx.1.le
      · have h := Complex.abs_im_le_norm ((x : ℂ) + (X : ℂ) * I)
        simpa [abs_of_pos hX0] using h
    have hright : ‖∫ y in (-X)..X, bromG m S N ((X : ℂ) + (y : ℂ) * I)‖ ≤
        K * X ^ (-(3 / 2 : ℝ)) * |X - -X| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hedge X _ hX0 ?_ ?_
      · simpa using hX
      · have h := Complex.re_le_norm ((X : ℂ) + (y : ℂ) * I)
        simpa using h
    -- Cauchy: `I * L = bottom - top + I * R`, with `L` the line integral over `[-X, X]`
    have hL : I * (∫ y in (-X)..X, bromG m S N ((c : ℂ) + y * I)) =
        (∫ x in c..X, bromG m S N ((x : ℂ) + ((-X : ℝ) : ℂ) * I)) -
          (∫ x in c..X, bromG m S N ((x : ℂ) + (X : ℂ) * I)) +
          I * (∫ y in (-X)..X, bromG m S N ((X : ℂ) + (y : ℂ) * I)) := by
      simp only [smul_eq_mul] at hrect
      linear_combination -hrect
    have hI : ‖I * ∫ y in (-X)..X, bromG m S N ((c : ℂ) + y * I)‖ =
        ‖∫ y in (-X)..X, bromG m S N ((c : ℂ) + y * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have hIR : ‖I * ∫ y in (-X)..X, bromG m S N ((X : ℂ) + (y : ℂ) * I)‖ =
        ‖∫ y in (-X)..X, bromG m S N ((X : ℂ) + (y : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have hsub := norm_sub_le (∫ x in c..X, bromG m S N ((x : ℂ) + ((-X : ℝ) : ℂ) * I))
      (∫ x in c..X, bromG m S N ((x : ℂ) + (X : ℂ) * I))
    have hadd := norm_add_le
      ((∫ x in c..X, bromG m S N ((x : ℂ) + ((-X : ℝ) : ℂ) * I)) -
          (∫ x in c..X, bromG m S N ((x : ℂ) + (X : ℂ) * I)))
      (I * (∫ y in (-X)..X, bromG m S N ((X : ℂ) + (y : ℂ) * I)))
    rw [← hL, hI] at hadd
    have hKe : 0 ≤ K * X ^ (-(3 / 2 : ℝ)) := mul_nonneg hK0 (Real.rpow_nonneg hX0.le _)
    have habs1 : |X - c| ≤ X := by rw [abs_of_nonneg (by linarith)]; linarith
    have habs2 : |X - -X| = 2 * X := by
      rw [show X - -X = 2 * X by ring, abs_of_pos (by linarith)]
    have hpow : X ^ (-(3 / 2 : ℝ)) * X = X ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one hX0.ne']; norm_num
    have e1 : K * X ^ (-(3 / 2 : ℝ)) * |X - c| ≤ K * X ^ (-(3 / 2 : ℝ)) * X :=
      mul_le_mul_of_nonneg_left habs1 hKe
    have e2 : K * X ^ (-(3 / 2 : ℝ)) * |X - -X| = K * X ^ (-(3 / 2 : ℝ)) * (2 * X) := by
      rw [habs2]
    have e3 : K * X ^ (-(3 / 2 : ℝ)) * X = K * X ^ (-(1 / 2 : ℝ)) := by
      rw [mul_assoc, hpow]
    linarith
  -- letting `X -> infinity`: the line integrals over `[-X, X]` converge to the integral over `R`
  have hfi := integrable_bromG_line hm S N hc
  have hlim : Tendsto (fun X : ℝ => ∫ y in (-X)..X, bromG m S N ((c : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, bromG m S N ((c : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral hfi tendsto_neg_atTop_atBot tendsto_id
  have hrate : Tendsto (fun X : ℝ => 4 * K * X ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (4 * K)
    rw [mul_zero] at h
    exact h
  have hzero : Tendsto (fun X : ℝ => ∫ y in (-X)..X, bromG m S N ((c : ℂ) + y * I)) atTop
      (𝓝 0) :=
    squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨c, fun X hX => hbound X hX⟩) hrate
  exact tendsto_nhds_unique hlim hzero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_bromG_line_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integral_bromG_line_eq_zero

end FormalResearch.ModularBootstrap.Spin.SpinZ
