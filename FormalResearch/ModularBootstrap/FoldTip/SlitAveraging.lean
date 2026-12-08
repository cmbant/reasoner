module

public import FormalResearch.Special.AiryEnvCalculus
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Meromorphic.Divisor

/-!
# Subharmonic Slit Averaging for the Fold-Tip Airy Envelope

Implements the slit-averaging step shared by Lemma 2 (`ft:L2`, parts (i)–(ii)) and Lemma FT-R
(`ft:riesz`) of Paper I (`CFT/sign_uncertainty/paper/fold_tip_universality.tex`): a holomorphic
function on a closed disc `closedBall u₀ ρ` satisfying the `H2` envelope
`‖f u‖ ≤ C₀ e(u) exp(ς Re √u) (1 + ‖u‖)^{N₀} (Re √u)^{-q}` off the cut `(-∞, 0]` obeys an explicit
bound at `u₀` (including on the cut), via Jensen's formula on `sphere u₀ ρ`.

## Main results
* `re_cpow_three_halves_sub_le`: global Lipschitz bound
  `|Re u^{3/2} - Re u₀^{3/2}| ≤ 3 √(max ‖u‖ ‖u₀‖) ‖u - u₀‖` across the slit.
* `circleAverage_neg_log_abs_im_sub_le`: `circleAverage (fun z => -log |z.im - α|) 0 1 ≤ log 2`
  uniformly in `α : ℝ`.
* `slit_envelope_circle_bound`: pointwise bound at `u₀` from the `H2` envelope on `sphere u₀ ρ`.
* `slit_compact_bound`: uniform bound on any compact `K` (for Montel in `ft:L2` (i) and `[t_m, 1]`
  in `ft:riesz`).
* `slit_entire_class_bound`: for entire `f` obeying the `ς = 0` envelope off `(-∞, 0]`,
  `‖f u‖ ≤ C' (1 + ‖u‖)^{N₀ + q} e(u)` on all of `ℂ` (`ft:L2` (ii)).

Note on related modules: `FiveTerm` contains no `circleAverage` slit lemmas, and
`Spin.SpinZTipAverage` treats only the unshifted tip (`α = 0`, `-log sin(θ/2)`) on `ball 0 2`;
averaging across arbitrary points near `(-∞, 0]` requires the uniform `α ∈ ℝ` bound
`circleAverage_neg_log_abs_im_sub_le` proved here via quadratic root factorization on `|z| = 1`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special

/-! ### Global Lipschitz bound for `Re u^{3/2}` across the slit -/

/-- Purely algebraic global Lipschitz bound for `Re u^{3/2}` on all of `ℂ` (including across the
negative real cut): `|Re u^{3/2} - Re u₀^{3/2}| ≤ 3 √(max ‖u‖ ‖u₀‖) ‖u - u₀‖`. -/
theorem re_cpow_three_halves_sub_le (u u₀ : ℂ) :
    |(u ^ (3 / 2 : ℂ)).re - (u₀ ^ (3 / 2 : ℂ)).re| ≤
      3 * √(max ‖u‖ ‖u₀‖) * ‖u - u₀‖ := by
  set a := airySqrtRe u
  set b := (u ^ (1 / 2 : ℂ)).im
  set a₀ := airySqrtRe u₀
  set b₀ := (u₀ ^ (1 / 2 : ℂ)).im
  have ha : 0 ≤ a := airySqrtRe_nonneg u
  have ha₀ : 0 ≤ a₀ := airySqrtRe_nonneg u₀
  set w : ℂ := ⟨a, |b|⟩
  set w₀ : ℂ := ⟨a₀, |b₀|⟩
  have hw_norm : ‖w‖ = √‖u‖ := by
    have hsq : ‖w‖ ^ 2 = ‖u‖ := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have := airySqrtRe_sq_add u
      dsimp [w]
      have hb : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
      nlinarith only [this, hb]
    rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
  have hw₀_norm : ‖w₀‖ = √‖u₀‖ := by
    have hsq : ‖w₀‖ ^ 2 = ‖u₀‖ := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have := airySqrtRe_sq_add u₀
      dsimp [w₀]
      have hb : |b₀| * |b₀| = b₀ ^ 2 := by rw [← sq, sq_abs]
      nlinarith only [this, hb]
    rw [← hsq, Real.sqrt_sq (norm_nonneg w₀)]
  have hre_w : (w ^ 3).re = (u ^ (3 / 2 : ℂ)).re := by
    rw [re_cpow_three_halves_eq_ab]
    have hcube : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
      simp [pow_three, Complex.mul_re, Complex.mul_im]; ring
    rw [hcube]
    dsimp [w]
    rw [sq_abs]
  have hre_w₀ : (w₀ ^ 3).re = (u₀ ^ (3 / 2 : ℂ)).re := by
    rw [re_cpow_three_halves_eq_ab]
    have hcube : (w₀ ^ 3).re = w₀.re ^ 3 - 3 * w₀.re * w₀.im ^ 2 := by
      simp [pow_three, Complex.mul_re, Complex.mul_im]; ring
    rw [hcube]
    dsimp [w₀]
    rw [sq_abs]
  have hsq_diff : ‖w ^ 2 - w₀ ^ 2‖ ≤ ‖u - u₀‖ := by
    have hre_eq : (w ^ 2 - w₀ ^ 2).re = (u - u₀).re := by
      have e1 := airySqrtRe_sq_sub u
      have e2 := airySqrtRe_sq_sub u₀
      simp only [Complex.sub_re, sq, Complex.mul_re, w, w₀]
      have hb1 : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
      have hb2 : |b₀| * |b₀| = b₀ ^ 2 := by rw [← sq, sq_abs]
      nlinarith only [e1, e2, hb1, hb2]
    have him_le : |(w ^ 2 - w₀ ^ 2).im| ≤ |(u - u₀).im| := by
      have f1 := airySqrtRe_mul_im u
      have f2 := airySqrtRe_mul_im u₀
      have h1 : (w ^ 2 - w₀ ^ 2).im = 2 * a * |b| - 2 * a₀ * |b₀| := by
        simp only [Complex.sub_im, sq, Complex.mul_im, w, w₀]; ring
      have h2 : (u - u₀).im = 2 * a * b - 2 * a₀ * b₀ := by
        simp only [Complex.sub_im]; linarith only [f1, f2]
      rw [h1, h2]
      have hab1 : |2 * a * b| = 2 * a * |b| := by
        rw [abs_mul, abs_of_nonneg (by linarith only [ha])]
      have hab2 : |2 * a₀ * b₀| = 2 * a₀ * |b₀| := by
        rw [abs_mul, abs_of_nonneg (by linarith only [ha₀])]
      rw [← hab1, ← hab2]
      exact abs_abs_sub_abs_le (2 * a * b) (2 * a₀ * b₀)
    have hsq : ‖w ^ 2 - w₀ ^ 2‖ ^ 2 ≤ ‖u - u₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre_eq]
      have hsq_im : (w ^ 2 - w₀ ^ 2).im ^ 2 ≤ (u - u₀).im ^ 2 := sq_le_sq.mpr him_le
      nlinarith only [hsq_im]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  set M := max ‖w‖ ‖w₀‖
  have hM_eq : M = √(max ‖u‖ ‖u₀‖) := by
    rw [show M = max (√‖u‖) (√‖u₀‖) by dsimp only [M]; rw [hw_norm, hw₀_norm]]
    rcases le_total ‖u‖ ‖u₀‖ with h | h
    · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h)]
    · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h)]
  have hsum_ge : M ≤ ‖w + w₀‖ := by
    have hsq : M ^ 2 ≤ ‖w + w₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hw_sq : ‖w‖ ^ 2 = a ^ 2 + |b| ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [w]; ring
      have hw₀_sq : ‖w₀‖ ^ 2 = a₀ ^ 2 + |b₀| ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [w₀]; ring
      have hre_add : (w + w₀).re = a + a₀ := rfl
      have him_add : (w + w₀).im = |b| + |b₀| := rfl
      rw [hre_add, him_add]
      have hcross : 0 ≤ a * a₀ + |b| * |b₀| :=
        add_nonneg (mul_nonneg ha ha₀) (mul_nonneg (abs_nonneg b) (abs_nonneg b₀))
      dsimp only [M]
      rcases le_total ‖w‖ ‖w₀‖ with h | h
      · rw [max_eq_right h, hw₀_sq]
        nlinarith only [sq_nonneg a, sq_nonneg |b|, hcross]
      · rw [max_eq_left h, hw_sq]
        nlinarith only [sq_nonneg a₀, sq_nonneg |b₀|, hcross]
    exact (pow_le_pow_iff_left₀ (le_trans (norm_nonneg w) (le_max_left _ _))
      (norm_nonneg _) two_ne_zero).mp hsq
  have hdiff_mul : ‖w - w₀‖ * M ≤ ‖u - u₀‖ := by
    calc ‖w - w₀‖ * M ≤ ‖w - w₀‖ * ‖w + w₀‖ :=
          mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg _)
      _ = ‖(w - w₀) * (w + w₀)‖ := (norm_mul _ _).symm
      _ = ‖w ^ 2 - w₀ ^ 2‖ := by congr 1; ring
      _ ≤ ‖u - u₀‖ := hsq_diff
  have hquad : ‖w ^ 2 + w * w₀ + w₀ ^ 2‖ ≤ 3 * M ^ 2 := by
    have h1 : ‖w‖ ≤ M := le_max_left _ _
    have h2 : ‖w₀‖ ≤ M := le_max_right _ _
    calc ‖w ^ 2 + w * w₀ + w₀ ^ 2‖
        ≤ ‖w ^ 2 + w * w₀‖ + ‖w₀ ^ 2‖ := norm_add_le _ _
      _ ≤ ‖w ^ 2‖ + ‖w * w₀‖ + ‖w₀ ^ 2‖ := by linarith only [norm_add_le (w ^ 2) (w * w₀)]
      _ = ‖w‖ ^ 2 + ‖w‖ * ‖w₀‖ + ‖w₀‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
      _ ≤ M ^ 2 + M * M + M ^ 2 := by
          nlinarith only [h1, h2, norm_nonneg w, norm_nonneg w₀]
      _ = 3 * M ^ 2 := by ring
  rw [← hre_w, ← hre_w₀, ← Complex.sub_re]
  calc |((w ^ 3 - w₀ ^ 3).re)| ≤ ‖w ^ 3 - w₀ ^ 3‖ := Complex.abs_re_le_norm _
    _ = ‖(w - w₀) * (w ^ 2 + w * w₀ + w₀ ^ 2)‖ := by congr 1; ring
    _ = ‖w - w₀‖ * ‖w ^ 2 + w * w₀ + w₀ ^ 2‖ := norm_mul _ _
    _ ≤ ‖w - w₀‖ * (3 * M ^ 2) := mul_le_mul_of_nonneg_left hquad (norm_nonneg _)
    _ = 3 * M * (‖w - w₀‖ * M) := by ring
    _ ≤ 3 * M * ‖u - u₀‖ := mul_le_mul_of_nonneg_left hdiff_mul (by
          have : 0 ≤ M := le_trans (norm_nonneg w) (le_max_left _ _); linarith only [this])
    _ = 3 * √(max ‖u‖ ‖u₀‖) * ‖u - u₀‖ := by rw [hM_eq]

/-! ### Jensen's inequality on a circle and the sine-average bound -/

/-- Subharmonic mean-value inequality on a circle: if `f` is analytic on `closedBall u₀ ρ` (`ρ > 0`)
and `f u₀ ≠ 0`, then `log ‖f u₀‖ ≤ circleAverage (fun z => log ‖f z‖) u₀ ρ`. -/
theorem log_norm_le_circleAverage {f : ℂ → ℂ} {u₀ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf : AnalyticOnNhd ℂ f (closedBall u₀ ρ)) (hf0 : f u₀ ≠ 0) :
    Real.log ‖f u₀‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) u₀ ρ := by
  have hsub : closedBall u₀ |ρ| ⊆ closedBall u₀ ρ := by rw [abs_of_pos hρ]
  have hform := (hf.mono hsub).circleAverage_log_norm hf0
  rw [hform]
  have hsum_nn : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f (closedBall u₀ |ρ|) u : ℝ) *
      Real.log (ρ * ‖u₀ - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall u₀ |ρ|
    · by_cases huz : u = u₀
      · rw [huz]
        have hord : MeromorphicOn.divisor f (closedBall u₀ |ρ|) u₀ = 0 := by
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono hsub) (mem_closedBall_self (abs_nonneg ρ)),
            (hf u₀ (hsub (mem_closedBall_self (abs_nonneg ρ)))).analyticOrderAt_eq_zero.mpr hf0]
          simp
        simp [hord]
      · have hdiv_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor f (closedBall u₀ |ρ|) u : ℝ) := by
          exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono hsub)) u
        have hnorm_pos : 0 < ‖u₀ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huz))
        have hnorm_le : ‖u₀ - u‖ ≤ ρ := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hρ] at hu; exact hu
        have hlog_nn : 0 ≤ Real.log (ρ * ‖u₀ - u‖⁻¹) :=
          Real.log_nonneg (by rw [← div_eq_mul_inv, one_le_div hnorm_pos]; exact hnorm_le)
        exact mul_nonneg hdiv_nn hlog_nn
    · have hzero : MeromorphicOn.divisor f (closedBall u₀ |ρ|) u = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [hzero]
  linarith only [hsum_nn]

/-- For every `w : ℂ`, `0 ≤ circleAverage (fun z => log ‖z - w‖) 0 1`. -/
lemma circleAverage_log_norm_sub_nonneg (w : ℂ) :
    0 ≤ Real.circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 1 := by
  by_cases hw : 1 ≤ ‖w‖
  · have hg : AnalyticOnNhd ℂ (fun z : ℂ => z - w) (closedBall (0 : ℂ) 1) :=
      fun z _ => analyticAt_id.sub analyticAt_const
    have h0 : (0 : ℂ) - w ≠ 0 := by
      intro h
      have hw0 : w = 0 := by linear_combination -h
      have : ‖w‖ = 0 := by simp [hw0]
      linarith only [hw, this]
    have hjen := log_norm_le_circleAverage zero_lt_one hg h0
    have hlog : 0 ≤ Real.log ‖(0 : ℂ) - w‖ := by
      rw [zero_sub, norm_neg]; exact Real.log_nonneg hw
    linarith only [hjen, hlog]
  · push Not at hw
    have hg : AnalyticOnNhd ℂ (fun z : ℂ => (1 : ℂ) - (starRingEnd ℂ w) * z) (closedBall (0 : ℂ) 1) :=
      fun z _ => analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have h0 : (1 : ℂ) - (starRingEnd ℂ w) * 0 ≠ 0 := by simp
    have hjen := log_norm_le_circleAverage zero_lt_one hg h0
    have hlog : Real.log ‖(1 : ℂ) - (starRingEnd ℂ w) * 0‖ = 0 := by simp
    rw [hlog] at hjen
    have heq : Real.circleAverage (fun z : ℂ => Real.log ‖(1 : ℂ) - (starRingEnd ℂ w) * z‖) 0 1 =
        Real.circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 1 := by
      refine Real.circleAverage_congr_sphere fun z hz => ?_
      have hzn : ‖z‖ = 1 := by simpa [abs_of_pos zero_lt_one] using hz
      have hzc : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]; norm_num
      have hnorm_eq : ‖(1 : ℂ) - (starRingEnd ℂ w) * z‖ = ‖z - w‖ := by
        calc ‖(1 : ℂ) - (starRingEnd ℂ w) * z‖
            = ‖starRingEnd ℂ ((1 : ℂ) - (starRingEnd ℂ w) * z)‖ := (Complex.norm_conj _).symm
          _ = ‖(1 : ℂ) - w * starRingEnd ℂ z‖ := by simp
          _ = ‖z‖ * ‖(1 : ℂ) - w * starRingEnd ℂ z‖ := by rw [hzn, one_mul]
          _ = ‖z * ((1 : ℂ) - w * starRingEnd ℂ z)‖ := (norm_mul _ _).symm
          _ = ‖z - w‖ := by
              congr 1
              calc z * ((1 : ℂ) - w * starRingEnd ℂ z)
                  = z - w * (z * starRingEnd ℂ z) := by ring
                _ = z - w := by rw [hzc, mul_one]
      rw [hnorm_eq]
    linarith only [hjen, heq]

/-- `circleMap 0 1` is injective on `(0, 2π]`. -/
private lemma circleMap_zero_one_injOn : Set.InjOn (circleMap (0 : ℂ) 1) (Ioc 0 (2 * π)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.mul_re, sub_zero] at him
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, him, hkle, hpi]
    · have hkge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, him, hkge, hpi]
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact him

/-- For every `α : ℝ`, `z ↦ log |z.im - α|` is circle-integrable on the unit circle and its
negative circle average is at most `log 2`. -/
theorem circleAverage_neg_log_abs_im_sub_le (α : ℝ) :
    CircleIntegrable (fun z : ℂ => Real.log |z.im - α|) 0 1 ∧
      Real.circleAverage (fun z : ℂ => -Real.log |z.im - α|) 0 1 ≤ Real.log 2 := by
  let s : ℂ := (((1 - α ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
  have hs2 : s ^ 2 = ((1 - α ^ 2 : ℝ) : ℂ) := cpow_half_sq _
  let z₁ : ℂ := I * (α : ℂ) + s
  let z₂ : ℂ := I * (α : ℂ) - s
  have hprod : ∀ z : ℂ, z ^ 2 - 2 * I * (α : ℂ) * z - 1 = (z - z₁) * (z - z₂) := by
    intro z
    dsimp only [z₁, z₂]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    calc z ^ 2 - 2 * I * (α : ℂ) * z - 1
        = (z - I * (α : ℂ)) ^ 2 - I ^ 2 * (α : ℂ) ^ 2 - 1 := by ring
      _ = (z - I * (α : ℂ)) ^ 2 - ((1 - α ^ 2 : ℝ) : ℂ) := by rw [hI2]; push_cast; ring
      _ = (z - I * (α : ℂ)) ^ 2 - s ^ 2 := by rw [hs2]
      _ = (z - (I * (α : ℂ) + s)) * (z - (I * (α : ℂ) - s)) := by ring
  have hnorm_id : ∀ z ∈ sphere (0 : ℂ) 1, 2 * |z.im - α| = ‖z - z₁‖ * ‖z - z₂‖ := by
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa [abs_of_pos zero_lt_one] using hz
    have hzc : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]; norm_num
    have h2im : (2 * I * (z.im : ℂ)) = z - starRingEnd ℂ z := by
      have := Complex.sub_conj z
      rw [this]; push_cast; ring
    have halg : 2 * I * z * ((z.im - α : ℝ) : ℂ) = (z - z₁) * (z - z₂) := by
      rw [← hprod z]
      have hsub : ((z.im - α : ℝ) : ℂ) = (z.im : ℂ) - (α : ℂ) := by push_cast; rfl
      rw [hsub]
      calc 2 * I * z * ((z.im : ℂ) - (α : ℂ))
          = z * (2 * I * (z.im : ℂ)) - 2 * I * (α : ℂ) * z := by ring
        _ = z * (z - starRingEnd ℂ z) - 2 * I * (α : ℂ) * z := by rw [h2im]
        _ = z ^ 2 - z * starRingEnd ℂ z - 2 * I * (α : ℂ) * z := by ring
        _ = z ^ 2 - 2 * I * (α : ℂ) * z - 1 := by rw [hzc]; ring
    have hnorm := congrArg norm halg
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, hzn, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hint1 : CircleIntegrable (fun z : ℂ => Real.log ‖z - z₁‖) 0 1 := by
    have han : AnalyticOnNhd ℂ (fun z : ℂ => z - z₁) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      fun z _ => analyticAt_id.sub analyticAt_const
    exact han.meromorphicOn.circleIntegrable_log_norm
  have hint2 : CircleIntegrable (fun z : ℂ => Real.log ‖z - z₂‖) 0 1 := by
    have han : AnalyticOnNhd ℂ (fun z : ℂ => z - z₂) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      fun z _ => analyticAt_id.sub analyticAt_const
    exact han.meromorphicOn.circleIntegrable_log_norm
  have hlog_eq : ∀ z ∈ sphere (0 : ℂ) 1,
      z ≠ z₁ → z ≠ z₂ → Real.log |z.im - α| = Real.log ‖z - z₁‖ + Real.log ‖z - z₂‖ - Real.log 2 := by
    intro z hz hne1 hne2
    have h1 : ‖z - z₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne1)
    have h2 : ‖z - z₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne2)
    have hmul : 2 * |z.im - α| ≠ 0 := by rw [hnorm_id z hz]; exact mul_ne_zero h1 h2
    have habs : |z.im - α| ≠ 0 := (mul_ne_zero_iff.mp hmul).2
    have hlog := congrArg Real.log (hnorm_id z hz)
    rw [Real.log_mul two_ne_zero habs, Real.log_mul h1 h2] at hlog
    linarith only [hlog]
  have hae : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc 0 (2 * π))),
      Real.log |(circleMap (0 : ℂ) 1 θ).im - α| =
        Real.log ‖circleMap (0 : ℂ) 1 θ - z₁‖ + Real.log ‖circleMap (0 : ℂ) 1 θ - z₂‖ - Real.log 2 := by
    let bad : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * π) | circleMap 0 1 θ = z₁ ∨ circleMap 0 1 θ = z₂}
    have hfin : bad.Finite := by
      refine Set.Finite.of_finite_image (f := circleMap (0 : ℂ) 1) ?_
        (circleMap_zero_one_injOn.mono fun θ hθ => hθ.1)
      refine ((Set.finite_singleton z₁).union (Set.finite_singleton z₂)).subset ?_
      rintro _ ⟨θ, ⟨_, h⟩, rfl⟩
      exact h
    have hzero : volume bad = 0 := hfin.countable.measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with θ hθ hmem
    have hne : circleMap (0 : ℂ) 1 θ ≠ z₁ ∧ circleMap (0 : ℂ) 1 θ ≠ z₂ := by
      constructor <;> intro h <;> exact hθ ⟨hmem, by tauto⟩
    exact hlog_eq (circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one θ) hne.1 hne.2
  have hrhs_int : CircleIntegrable (fun z : ℂ => Real.log ‖z - z₁‖ + Real.log ‖z - z₂‖ - Real.log 2) 0 1 :=
    (hint1.add hint2).sub (circleIntegrable_const _ _ _)
  have hint_im : CircleIntegrable (fun z : ℂ => Real.log |z.im - α|) 0 1 := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hrhs_int
    exact hrhs_int.congr (hae.mono fun _ h => h.symm)
  refine ⟨hint_im, ?_⟩
  have havg_eq : Real.circleAverage (fun z : ℂ => Real.log |z.im - α|) 0 1 =
      Real.circleAverage (fun z : ℂ => Real.log ‖z - z₁‖ + Real.log ‖z - z₂‖ - Real.log 2) 0 1 := by
    simp only [Real.circleAverage_def, smul_eq_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
    exact integral_congr_ae hae
  have havg_split : Real.circleAverage (fun z : ℂ => Real.log ‖z - z₁‖ + Real.log ‖z - z₂‖ - Real.log 2) 0 1 =
      Real.circleAverage (fun z : ℂ => Real.log ‖z - z₁‖) 0 1 +
      Real.circleAverage (fun z : ℂ => Real.log ‖z - z₂‖) 0 1 - Real.log 2 := by
    have h1 := Real.circleAverage_sub (hint1.add hint2) (circleIntegrable_const (Real.log 2) 0 1)
    have h2 := Real.circleAverage_add hint1 hint2
    have h3 := Real.circleAverage_const (Real.log 2) (0 : ℂ) (1 : ℝ)
    exact h1.trans (by rw [h2, h3])
  have hneg : Real.circleAverage (fun z : ℂ => -Real.log |z.im - α|) 0 1 =
      -Real.circleAverage (fun z : ℂ => Real.log |z.im - α|) 0 1 := by
    simp [Real.circleAverage_def, intervalIntegral.integral_neg]
  have h1 := circleAverage_log_norm_sub_nonneg z₁
  have h2 := circleAverage_log_norm_sub_nonneg z₂
  linarith only [havg_eq, havg_split, hneg, h1, h2]

/-! ### Slit-averaging envelope bounds -/

/-- An analytic function on `closedBall u₀ ρ` with `f u₀ ≠ 0` has only finitely many zeros in
`closedBall u₀ ρ`. -/
private lemma analyticOnNhd_closedBall_zeros_finite {f : ℂ → ℂ} {u₀ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf : AnalyticOnNhd ℂ f (closedBall u₀ ρ)) (hf0 : f u₀ ≠ 0) :
    {z ∈ closedBall u₀ ρ | f z = 0}.Finite := by
  by_contra hinf
  have hcp : IsCompact (closedBall u₀ ρ) := isCompact_closedBall u₀ ρ
  let emb := Set.Infinite.natEmbedding _ hinf
  obtain ⟨z₀, hz₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcp.tendsto_subseq (fun n => (emb n).2.1)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hz₀V, hVU⟩ := hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_lim.eventually (hV_open.mem_nhds hz₀V))
    have hne : (emb (φ N) : ℂ) ≠ (emb (φ (N + 1)) : ℂ) := fun h =>
      (hφ_mono (Nat.lt_succ_self N)).ne (emb.injective (Subtype.ext h))
    by_cases h1 : (emb (φ N) : ℂ) = z₀
    · refine ⟨(emb (φ (N + 1)) : ℂ), hVU ⟨hN (N + 1) (Nat.le_succ N), ?_⟩, (emb (φ (N + 1))).2.2⟩
      intro h2; exact hne (h1.trans h2.symm)
    · exact ⟨(emb (φ N) : ℂ), hVU ⟨hN N le_rfl, h1⟩, (emb (φ N)).2.2⟩
  have hpre : IsPreconnected (closedBall u₀ ρ) := (convex_closedBall u₀ ρ).isPreconnected
  have heq0 : EqOn f 0 (closedBall u₀ ρ) :=
    hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hz₀_mem hfreq
  exact hf0 (heq0 (mem_closedBall_self hρ.le))

/-- **Slit-averaging circle bound**: if `f` is analytic on `closedBall u₀ ρ` (`ρ > 0`) and obeys
the `H2` envelope off `(-∞, 0]` on `sphere u₀ ρ` with `C₀ > 0`, `ς ≥ 0`, `N₀ ≥ 0`, `q ≥ 0`, then
`‖f u₀‖ ≤ C₀ e(u₀) exp(4 √(‖u₀‖ + ρ) ρ + ς √(‖u₀‖ + ρ)) (1 + ‖u₀‖ + ρ)^{N₀} (4 √(‖u₀‖ + ρ) / ρ)^q`. -/
theorem slit_envelope_circle_bound {f : ℂ → ℂ} {u₀ : ℂ} {ρ C₀ ς N₀ q : ℝ}
    (hρ : 0 < ρ) (hC₀ : 0 < C₀) (hς : 0 ≤ ς) (hN₀ : 0 ≤ N₀) (hq : 0 ≤ q)
    (hf : AnalyticOnNhd ℂ f (closedBall u₀ ρ))
    (henv : ∀ u ∈ sphere u₀ ρ, ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖f u‖ ≤ C₀ * airyEnv u * Real.exp (ς * airySqrtRe u) *
        (1 + ‖u‖) ^ N₀ * (airySqrtRe u) ^ (-q)) :
    ‖f u₀‖ ≤ C₀ * airyEnv u₀ *
      Real.exp (4 * √(‖u₀‖ + ρ) * ρ + ς * √(‖u₀‖ + ρ)) *
      (1 + ‖u₀‖ + ρ) ^ N₀ * (4 * √(‖u₀‖ + ρ) / ρ) ^ q := by
  have hR_pos : 0 < ‖u₀‖ + ρ := by linarith only [norm_nonneg u₀, hρ]
  have hsR_pos : 0 < √(‖u₀‖ + ρ) := Real.sqrt_pos.mpr hR_pos
  by_cases hf0 : f u₀ = 0
  · rw [hf0, norm_zero]
    have := airyEnv_pos u₀
    positivity
  · let α : ℝ := -u₀.im / ρ
    obtain ⟨hint_im, hα_avg⟩ := circleAverage_neg_log_abs_im_sub_le α
    have hjen := log_norm_le_circleAverage hρ hf hf0
    have hf_int : CircleIntegrable (fun u => Real.log ‖f u‖) u₀ ρ := by
      have hsph : sphere u₀ |ρ| ⊆ closedBall u₀ ρ := by
        rw [abs_of_pos hρ]; exact sphere_subset_closedBall
      exact (hf.mono hsph).meromorphicOn.circleIntegrable_log_norm
    have hrescale_int : CircleIntegrable (fun z => Real.log ‖f (u₀ + (ρ : ℂ) * z)‖) 0 1 := by
      have hmap : ∀ θ : ℝ, circleMap u₀ ρ θ = u₀ + (ρ : ℂ) * circleMap 0 1 θ := fun θ => by
        simp [circleMap]
      rw [CircleIntegrable] at hf_int ⊢
      exact hf_int.congr fun θ _ => by rw [hmap θ]
    have hrescale : Real.circleAverage (fun u => Real.log ‖f u‖) u₀ ρ =
        Real.circleAverage (fun z => Real.log ‖f (u₀ + (ρ : ℂ) * z)‖) 0 1 := by
      simp only [Real.circleAverage_def, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hmap : circleMap u₀ ρ θ = u₀ + (ρ : ℂ) * circleMap 0 1 θ := by
        simp [circleMap]
      rw [hmap]
    let K : ℝ := Real.log C₀ + Real.log (airyEnv u₀) +
      4 * √(‖u₀‖ + ρ) * ρ + ς * √(‖u₀‖ + ρ) +
      N₀ * Real.log (1 + ‖u₀‖ + ρ) + q * Real.log (2 * √(‖u₀‖ + ρ) / ρ)
    have hpt : ∀ z ∈ sphere (0 : ℂ) 1, z.im ≠ α → f (u₀ + (ρ : ℂ) * z) ≠ 0 →
        Real.log ‖f (u₀ + (ρ : ℂ) * z)‖ ≤ K + q * (-Real.log |z.im - α|) := by
      intro z hz hzim hfu_ne
      set u : ℂ := u₀ + (ρ : ℂ) * z
      have hzn : ‖z‖ = 1 := by simpa [abs_of_pos zero_lt_one] using hz
      have hu_sph : u ∈ sphere u₀ ρ := by
        rw [mem_sphere, dist_eq_norm]
        simp [u, abs_of_pos hρ, hzn]
      have hu_norm_le : ‖u‖ ≤ ‖u₀‖ + ρ := by
        calc ‖u‖ ≤ ‖u₀‖ + ‖(ρ : ℂ) * z‖ := norm_add_le _ _
          _ = ‖u₀‖ + ρ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hzn, mul_one]
      have hmax_le : max ‖u‖ ‖u₀‖ ≤ ‖u₀‖ + ρ := max_le hu_norm_le (by linarith only [hρ])
      have hu_sub : ‖u - u₀‖ = ρ := by
        simpa [mem_sphere, dist_eq_norm] using hu_sph
      have hu_im : u.im = ρ * (z.im - α) := by
        dsimp [u, α]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp [hρ.ne']; ring
      have hu_im_ne : u.im ≠ 0 := by
        rw [hu_im]; exact mul_ne_zero hρ.ne' (sub_ne_zero.mpr hzim)
      have hu_not_cut : ¬ (u.im = 0 ∧ u.re ≤ 0) := fun h => hu_im_ne h.1
      have hbd := henv u hu_sph hu_not_cut
      have ha_pos : 0 < airySqrtRe u := by
        have him_eq := airySqrtRe_mul_im u
        have habs : 0 < |u.im| := abs_pos.mpr hu_im_ne
        have h1 : |u.im| = 2 * airySqrtRe u * |(u ^ (1 / 2 : ℂ)).im| := by
          rw [← him_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (airySqrtRe_nonneg u)]
        have ha_ne : airySqrtRe u ≠ 0 := by
          intro h0; rw [h0, mul_zero, zero_mul] at h1; linarith only [habs, h1]
        exact lt_of_le_of_ne (airySqrtRe_nonneg u) (Ne.symm ha_ne)
      have h1u_pos : 0 < 1 + ‖u‖ := by linarith only [norm_nonneg u]
      have hrhs_pos : 0 < C₀ * airyEnv u * Real.exp (ς * airySqrtRe u) *
          (1 + ‖u‖) ^ N₀ * (airySqrtRe u) ^ (-q) := by
        have := airyEnv_pos u; positivity
      have hlog_le : Real.log ‖f u‖ ≤
          Real.log C₀ + Real.log (airyEnv u) + ς * airySqrtRe u +
            N₀ * Real.log (1 + ‖u‖) + (-q) * Real.log (airySqrtRe u) := by
        have he_pos : 0 < airyEnv u := airyEnv_pos u
        have h1 := Real.log_le_log (norm_pos_iff.mpr hfu_ne) hbd
        have hp1 : C₀ * airyEnv u ≠ 0 := (mul_pos hC₀ he_pos).ne'
        have hp2 : C₀ * airyEnv u * Real.exp (ς * airySqrtRe u) ≠ 0 :=
          (mul_pos (mul_pos hC₀ he_pos) (Real.exp_pos _)).ne'
        have hp3 : C₀ * airyEnv u * Real.exp (ς * airySqrtRe u) * (1 + ‖u‖) ^ N₀ ≠ 0 :=
          (mul_pos (mul_pos (mul_pos hC₀ he_pos) (Real.exp_pos _)) (Real.rpow_pos_of_pos h1u_pos _)).ne'
        rw [Real.log_mul hp3 (Real.rpow_pos_of_pos ha_pos _).ne',
          Real.log_mul hp2 (Real.rpow_pos_of_pos h1u_pos _).ne',
          Real.log_mul hp1 (Real.exp_pos _).ne',
          Real.log_mul hC₀.ne' he_pos.ne',
          Real.log_exp, Real.log_rpow h1u_pos, Real.log_rpow ha_pos] at h1
        linarith only [h1]
      -- Bound each term
      have henv_diff : Real.log (airyEnv u) ≤ Real.log (airyEnv u₀) + 4 * √(‖u₀‖ + ρ) * ρ := by
        unfold airyEnv
        rw [Real.log_exp, Real.log_exp]
        have hlip := re_cpow_three_halves_sub_le u u₀
        rw [hu_sub] at hlip
        have hsle : √(max ‖u‖ ‖u₀‖) ≤ √(‖u₀‖ + ρ) := Real.sqrt_le_sqrt hmax_le
        have h1 := (abs_le.mp hlip).1
        nlinarith only [h1, hsle, hρ]
      have hsqrt_le : airySqrtRe u ≤ √(‖u₀‖ + ρ) := by
        calc airySqrtRe u ≤ ‖u ^ (1 / 2 : ℂ)‖ := Complex.re_le_norm _
          _ = √‖u‖ := norm_cpow_half u
          _ ≤ √(‖u₀‖ + ρ) := Real.sqrt_le_sqrt hu_norm_le
      have hς_bd : ς * airySqrtRe u ≤ ς * √(‖u₀‖ + ρ) :=
        mul_le_mul_of_nonneg_left hsqrt_le hς
      have hN₀_bd : N₀ * Real.log (1 + ‖u‖) ≤ N₀ * Real.log (1 + ‖u₀‖ + ρ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log h1u_pos (by linarith only [hu_norm_le])) hN₀
      have him_lb : ρ * |z.im - α| / (2 * √(‖u₀‖ + ρ)) ≤ airySqrtRe u := by
        have him_eq := airySqrtRe_mul_im u
        have h2 : |u.im| = 2 * airySqrtRe u * |(u ^ (1 / 2 : ℂ)).im| := by
          rw [← him_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (airySqrtRe_nonneg u)]
        have him_le : |(u ^ (1 / 2 : ℂ)).im| ≤ √(‖u₀‖ + ρ) := by
          calc |(u ^ (1 / 2 : ℂ)).im| ≤ ‖u ^ (1 / 2 : ℂ)‖ := Complex.abs_im_le_norm _
            _ = √‖u‖ := norm_cpow_half u
            _ ≤ √(‖u₀‖ + ρ) := Real.sqrt_le_sqrt hu_norm_le
        have hu_im_abs : |u.im| = ρ * |z.im - α| := by
          rw [hu_im, abs_mul, abs_of_pos hρ]
        rw [div_le_iff₀ (by positivity : 0 < 2 * √(‖u₀‖ + ρ)), ← hu_im_abs, h2]
        nlinarith only [him_le, ha_pos]
      have hq_bd : (-q) * Real.log (airySqrtRe u) ≤
          q * Real.log (2 * √(‖u₀‖ + ρ) / ρ) + q * (-Real.log |z.im - α|) := by
        have habs_pos : 0 < |z.im - α| := abs_pos.mpr (sub_ne_zero.mpr hzim)
        have hlog_lb : Real.log (ρ * |z.im - α| / (2 * √(‖u₀‖ + ρ))) ≤ Real.log (airySqrtRe u) :=
          Real.log_le_log (by positivity) him_lb
        have hlog_rw : Real.log (ρ * |z.im - α| / (2 * √(‖u₀‖ + ρ))) =
            Real.log |z.im - α| - Real.log (2 * √(‖u₀‖ + ρ) / ρ) := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul hρ.ne' habs_pos.ne',
            Real.log_div (by positivity) hρ.ne']
          ring
        rw [hlog_rw] at hlog_lb
        nlinarith only [hq, hlog_lb]
      dsimp only [K]
      linarith only [hlog_le, henv_diff, hς_bd, hN₀_bd, hq_bd]
    -- Show the exceptional set `{θ ∈ (0, 2π] | (circleMap 0 1 θ).im = α ∨ f(u₀ + ρ circleMap 0 1 θ) = 0}` is countable
    have hzeros_fin : {w ∈ closedBall u₀ ρ | f w = 0}.Finite :=
      analyticOnNhd_closedBall_zeros_finite hρ hf hf0
    have him_eq_fin : {z ∈ sphere (0 : ℂ) 1 | z.im = α}.Finite := by
      have hsub : {z ∈ sphere (0 : ℂ) 1 | z.im = α} ⊆
          {⟨√(1 - α ^ 2), α⟩, ⟨-√(1 - α ^ 2), α⟩} := by
        intro z ⟨hz, him⟩
        have hzn : ‖z‖ = 1 := by simpa [abs_of_pos zero_lt_one] using hz
        have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hzn
          rw [Complex.sq_norm, Complex.normSq_apply] at this
          nlinarith only [this]
        have hre_sq : z.re ^ 2 = 1 - α ^ 2 := by rw [him] at hsq; linarith only [hsq]
        have hnn : 0 ≤ 1 - α ^ 2 := by linarith only [sq_nonneg z.re, hre_sq]
        have hre_eq : z.re = √(1 - α ^ 2) ∨ z.re = -√(1 - α ^ 2) := by
          have h1 : |z.re| = √(1 - α ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs, hre_sq]
          rcases eq_or_eq_neg_of_abs_eq h1 with h | h <;> tauto
        rcases hre_eq with h | h
        · left; exact Complex.ext h him
        · right; exact Complex.ext h him
      exact ((Set.finite_singleton _).union (Set.finite_singleton _)).subset hsub
    have hpre_zeros : {z ∈ sphere (0 : ℂ) 1 | f (u₀ + (ρ : ℂ) * z) = 0}.Finite := by
      let φ : ℂ → ℂ := fun w => (w - u₀) / (ρ : ℂ)
      refine (hzeros_fin.image φ).subset ?_
      intro z ⟨hz, hfz⟩
      have hzn : ‖z‖ = 1 := by simpa [abs_of_pos zero_lt_one] using hz
      have hu_mem : u₀ + (ρ : ℂ) * z ∈ closedBall u₀ ρ := by
        rw [mem_closedBall, dist_eq_norm]
        simp [abs_of_pos hρ, hzn]
      refine ⟨u₀ + (ρ : ℂ) * z, ⟨hu_mem, hfz⟩, ?_⟩
      dsimp [φ]
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      calc (u₀ + (ρ : ℂ) * z - u₀) / (ρ : ℂ) = ((ρ : ℂ) * z) / (ρ : ℂ) := by ring
        _ = z := mul_div_cancel_left₀ z hρc
    let bad : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * π) |
        (circleMap 0 1 θ).im = α ∨ f (u₀ + (ρ : ℂ) * circleMap 0 1 θ) = 0}
    have hbad_fin : bad.Finite := by
      refine Set.Finite.of_finite_image (f := circleMap (0 : ℂ) 1) ?_
        (circleMap_zero_one_injOn.mono fun θ hθ => hθ.1)
      refine (him_eq_fin.union hpre_zeros).subset ?_
      rintro _ ⟨θ, ⟨_, h⟩, rfl⟩
      have hsph : circleMap (0 : ℂ) 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
      rcases h with h | h
      · exact Or.inl ⟨hsph, h⟩
      · exact Or.inr ⟨hsph, h⟩
    have hae_le : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc 0 (2 * π))),
        Real.log ‖f (u₀ + (ρ : ℂ) * circleMap 0 1 θ)‖ ≤
          K + q * (-Real.log |(circleMap 0 1 θ).im - α|) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hbad_fin.countable.measure_zero volume)] with θ hθ hmem
      have hgood : (circleMap 0 1 θ).im ≠ α ∧ f (u₀ + (ρ : ℂ) * circleMap 0 1 θ) ≠ 0 := by
        constructor <;> intro h <;> exact hθ ⟨hmem, by tauto⟩
      exact hpt (circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one θ) hgood.1 hgood.2
    have hq_cint : CircleIntegrable (fun z : ℂ => q * (-Real.log |z.im - α|)) 0 1 := by
      simpa [CircleIntegrable] using hint_im.neg.const_mul q
    have hrhs_cint : CircleIntegrable (fun z : ℂ => K + q * (-Real.log |z.im - α|)) 0 1 :=
      (circleIntegrable_const K 0 1).add hq_cint
    have havg_le : Real.circleAverage (fun z => Real.log ‖f (u₀ + (ρ : ℂ) * z)‖) 0 1 ≤
        Real.circleAverage (fun z => K + q * (-Real.log |z.im - α|)) 0 1 := by
      simp only [Real.circleAverage_def, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
      have h1 : IntegrableOn (fun θ => Real.log ‖f (u₀ + (ρ : ℂ) * circleMap 0 1 θ)‖) (Ioc 0 (2 * π)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hrescale_int
      have h2 : IntegrableOn (fun θ => K + q * (-Real.log |(circleMap 0 1 θ).im - α|)) (Ioc 0 (2 * π)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hrhs_cint
      exact integral_mono_ae h1 h2 hae_le
    have havg_rhs : Real.circleAverage (fun z => K + q * (-Real.log |z.im - α|)) 0 1 ≤
        K + q * Real.log 2 := by
      have h1 := Real.circleAverage_add (circleIntegrable_const K 0 1) hq_cint
      have h2 := Real.circleAverage_const K (0 : ℂ) (1 : ℝ)
      have h3' : Real.circleAverage (fun w => q * (-Real.log |w.im - α|)) 0 1 =
          q * Real.circleAverage (fun w => -Real.log |w.im - α|) 0 1 := by
        simp only [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_const_mul]
        ring
      have h1' : Real.circleAverage (fun z => K + q * (-Real.log |z.im - α|)) 0 1 =
          K + Real.circleAverage (fun w => q * (-Real.log |w.im - α|)) 0 1 := by
        exact h1.trans (by rw [h2])
      rw [h1', h3']
      nlinarith only [hq, hα_avg]
    have hlog_final : Real.log ‖f u₀‖ ≤ K + q * Real.log 2 := by
      linarith only [hjen, hrescale, havg_le, havg_rhs]
    have hexp := Real.exp_le_exp.mpr hlog_final
    rw [Real.exp_log (norm_pos_iff.mpr hf0)] at hexp
    refine hexp.trans_eq ?_
    dsimp only [K]
    have hq_comb : q * Real.log (2 * √(‖u₀‖ + ρ) / ρ) + q * Real.log 2 =
        q * Real.log (4 * √(‖u₀‖ + ρ) / ρ) := by
      rw [← mul_add, ← Real.log_mul (by positivity) two_ne_zero]
      congr 2; ring
    have heq_sum : Real.log C₀ + Real.log (airyEnv u₀) +
        4 * √(‖u₀‖ + ρ) * ρ + ς * √(‖u₀‖ + ρ) +
        N₀ * Real.log (1 + ‖u₀‖ + ρ) + q * Real.log (2 * √(‖u₀‖ + ρ) / ρ) + q * Real.log 2 =
        Real.log C₀ + Real.log (airyEnv u₀) +
        (4 * √(‖u₀‖ + ρ) * ρ + ς * √(‖u₀‖ + ρ)) +
        Real.log (1 + ‖u₀‖ + ρ) * N₀ + Real.log (4 * √(‖u₀‖ + ρ) / ρ) * q := by
      linarith only [hq_comb]
    rw [heq_sum, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log hC₀, Real.exp_log (airyEnv_pos u₀),
      ← Real.rpow_def_of_pos (by linarith only [norm_nonneg u₀, hρ] : 0 < 1 + ‖u₀‖ + ρ),
      ← Real.rpow_def_of_pos (by positivity : 0 < 4 * √(‖u₀‖ + ρ) / ρ)]

/-- **Uniform bound on any disc `closedBall 0 R`** (for Montel in `ft:L2` (i) and `[t_m, 1]` in
`ft:riesz`): if `f` is analytic on `closedBall 0 (R + 1)` and satisfies the `H2` envelope off the
cut with `ς ≤ α_bar`, then `‖f u₀‖ ≤ M` on `closedBall 0 R` for an explicit constant `M`
depending only on `R, C₀, α_bar, N₀, q`. -/
theorem slit_compact_bound {f : ℂ → ℂ} {R C₀ α_bar N₀ q : ℝ}
    (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hα : 0 ≤ α_bar) (hN₀ : 0 ≤ N₀) (hq : 0 ≤ q)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) (R + 1)))
    (henv : ∀ u ∈ closedBall (0 : ℂ) (R + 1), ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖f u‖ ≤ C₀ * airyEnv u * Real.exp (α_bar * airySqrtRe u) *
        (1 + ‖u‖) ^ N₀ * (airySqrtRe u) ^ (-q)) :
    ∀ u₀ ∈ closedBall (0 : ℂ) R,
      ‖f u₀‖ ≤ C₀ * Real.exp ((4 / 3 : ℝ) * R ^ (3 / 2 : ℝ)) *
        Real.exp (4 * √(R + 1) + α_bar * √(R + 1)) *
        (2 + R) ^ N₀ * (4 * √(R + 1)) ^ q := by
  intro u₀ hu₀
  have hu₀_le : ‖u₀‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hu₀
  have hsub : closedBall u₀ 1 ⊆ closedBall (0 : ℂ) (R + 1) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [mem_closedBall_zero_iff]
    calc ‖u‖ = ‖(u - u₀) + u₀‖ := by ring_nf
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ 1 + R := by linarith only [hu, hu₀_le]
      _ = R + 1 := by ring
  have hbd := slit_envelope_circle_bound (ρ := 1) zero_lt_one hC₀ hα hN₀ hq
    (hf.mono hsub) (fun u hu hcut => henv u (hsub (sphere_subset_closedBall hu)) hcut)
  have he_le : airyEnv u₀ ≤ Real.exp ((4 / 3 : ℝ) * R ^ (3 / 2 : ℝ)) := by
    unfold airyEnv
    apply Real.exp_le_exp.mpr
    have h1 := re_cpow_three_halves_le u₀
    have h2 : ‖u₀‖ ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg u₀) hu₀_le (by norm_num)
    nlinarith only [h1, h2]
  have hs_le : √(‖u₀‖ + 1) ≤ √(R + 1) := Real.sqrt_le_sqrt (by linarith only [hu₀_le])
  have hexp_le : Real.exp (4 * √(‖u₀‖ + 1) * 1 + α_bar * √(‖u₀‖ + 1)) ≤
      Real.exp (4 * √(R + 1) + α_bar * √(R + 1)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hs_le, hα])
  have hN_le : (1 + ‖u₀‖ + 1) ^ N₀ ≤ (2 + R) ^ N₀ :=
    Real.rpow_le_rpow (by linarith only [norm_nonneg u₀]) (by linarith only [hu₀_le]) hN₀
  have hq_le : (4 * √(‖u₀‖ + 1) / 1) ^ q ≤ (4 * √(R + 1)) ^ q := by
    rw [div_one]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [hs_le]) hq
  refine hbd.trans ?_
  have := airyEnv_pos u₀
  gcongr

/-- **Global Airy class bound (`ft:L2` (ii))**: if `f` is entire and satisfies the `ς = 0` envelope
`‖f u‖ ≤ C₀ e(u) (1 + ‖u‖)^{N₀} (Re √u)^{-q}` off the cut `(-∞, 0]`, then for all `u₀ ∈ ℂ`,
`‖f u₀‖ ≤ (C₀ exp(4) 2^{N₀} 4^q) (1 + ‖u₀‖)^{N₀ + q} e(u₀)`. -/
theorem slit_entire_class_bound {f : ℂ → ℂ} {C₀ N₀ q : ℝ}
    (hC₀ : 0 < C₀) (hN₀ : 0 ≤ N₀) (hq : 0 ≤ q)
    (hf : Differentiable ℂ f)
    (henv : ∀ u : ℂ, ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖f u‖ ≤ C₀ * airyEnv u * (1 + ‖u‖) ^ N₀ * (airySqrtRe u) ^ (-q)) :
    ∀ u₀ : ℂ, ‖f u₀‖ ≤
      (C₀ * Real.exp 4 * (2 : ℝ) ^ N₀ * (4 : ℝ) ^ q) *
        (1 + ‖u₀‖) ^ (N₀ + q) * airyEnv u₀ := by
  intro u₀
  have h1u_pos : 0 < 1 + ‖u₀‖ := by linarith only [norm_nonneg u₀]
  have h1u_ge1 : 1 ≤ 1 + ‖u₀‖ := by linarith only [norm_nonneg u₀]
  let ρ : ℝ := (1 + ‖u₀‖) ^ (-(1 / 2 : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos h1u_pos _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1u_ge1 (by norm_num)
  have hρ_eq : ρ = (√(1 + ‖u₀‖))⁻¹ := by
    dsimp only [ρ]
    rw [Real.rpow_neg h1u_pos.le, Real.sqrt_eq_rpow]
  have hbd := slit_envelope_circle_bound (f := f) (u₀ := u₀) (ρ := ρ) (ς := 0)
    hρ_pos hC₀ le_rfl hN₀ hq
    (fun z _ => (hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z))
    (fun u _ hcut => by simpa [zero_mul, Real.exp_zero, mul_one] using henv u hcut)
  have hsum_le : ‖u₀‖ + ρ ≤ 1 + ‖u₀‖ := by linarith only [hρ_le1]
  have hs_le : √(‖u₀‖ + ρ) ≤ √(1 + ‖u₀‖) := Real.sqrt_le_sqrt hsum_le
  have hs_mul_ρ : √(‖u₀‖ + ρ) * ρ ≤ 1 := by
    calc √(‖u₀‖ + ρ) * ρ ≤ √(1 + ‖u₀‖) * ρ := mul_le_mul_of_nonneg_right hs_le hρ_pos.le
      _ = √(1 + ‖u₀‖) * (√(1 + ‖u₀‖))⁻¹ := by rw [hρ_eq]
      _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr h1u_pos).ne'
  have hexp_le : Real.exp (4 * √(‖u₀‖ + ρ) * ρ + 0 * √(‖u₀‖ + ρ)) ≤ Real.exp 4 := by
    apply Real.exp_le_exp.mpr
    linarith only [hs_mul_ρ]
  have hN_le : (1 + ‖u₀‖ + ρ) ^ N₀ ≤ (2 : ℝ) ^ N₀ * (1 + ‖u₀‖) ^ N₀ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h1u_pos.le]
    exact Real.rpow_le_rpow (by linarith only [norm_nonneg u₀, hρ_pos]) (by linarith only [hρ_le1, norm_nonneg u₀]) hN₀
  have hq_arg : 4 * √(‖u₀‖ + ρ) / ρ ≤ 4 * (1 + ‖u₀‖) := by
    calc 4 * √(‖u₀‖ + ρ) / ρ
        = 4 * √(‖u₀‖ + ρ) * √(1 + ‖u₀‖) := by rw [div_eq_mul_inv, hρ_eq, inv_inv]
      _ ≤ 4 * √(1 + ‖u₀‖) * √(1 + ‖u₀‖) := by
          have := Real.sqrt_nonneg (1 + ‖u₀‖); nlinarith only [hs_le, this]
      _ = 4 * (√(1 + ‖u₀‖) * √(1 + ‖u₀‖)) := by ring
      _ = 4 * (1 + ‖u₀‖) := by rw [Real.mul_self_sqrt h1u_pos.le]
  have hq_le : (4 * √(‖u₀‖ + ρ) / ρ) ^ q ≤ (4 : ℝ) ^ q * (1 + ‖u₀‖) ^ q := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) h1u_pos.le]
    exact Real.rpow_le_rpow (by positivity) hq_arg hq
  have hrpow_add : (1 + ‖u₀‖) ^ N₀ * (1 + ‖u₀‖) ^ q = (1 + ‖u₀‖) ^ (N₀ + q) :=
    (Real.rpow_add h1u_pos N₀ q).symm
  have he_pos := airyEnv_pos u₀
  calc ‖f u₀‖
      ≤ C₀ * airyEnv u₀ * Real.exp (4 * √(‖u₀‖ + ρ) * ρ + 0 * √(‖u₀‖ + ρ)) *
          (1 + ‖u₀‖ + ρ) ^ N₀ * (4 * √(‖u₀‖ + ρ) / ρ) ^ q := hbd
    _ ≤ C₀ * airyEnv u₀ * Real.exp 4 *
          ((2 : ℝ) ^ N₀ * (1 + ‖u₀‖) ^ N₀) * ((4 : ℝ) ^ q * (1 + ‖u₀‖) ^ q) := by
        gcongr
    _ = (C₀ * Real.exp 4 * (2 : ℝ) ^ N₀ * (4 : ℝ) ^ q) *
          ((1 + ‖u₀‖) ^ N₀ * (1 + ‖u₀‖) ^ q) * airyEnv u₀ := by ring
    _ = _ := by rw [hrpow_add]

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.re_cpow_three_halves_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.re_cpow_three_halves_sub_le

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.slit_envelope_circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.slit_envelope_circle_bound

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.slit_compact_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.slit_compact_bound

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.slit_entire_class_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.slit_entire_class_bound

end FormalResearch.ModularBootstrap.FoldTip
