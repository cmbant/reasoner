module

public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroBounds
public import FormalResearch.ModularBootstrap.FiveTerm.OuterRest

/-!
# Two-sided endpoint bound near `z = ±i` for `hbarA` and the Virasoro outer function `Gout` (`cts:involution` (1))

`constant_term_slit_strip.tex`, Lemma C3 (`cts:involution` (1)):
`log |G_outer(z)| + log |1 + z²| - (1/2) log (1 + |log |1 + z²||) = O(1)` near `z = ±i`,
equivalently `|G_outer(z)| ≍ |1 + z²|⁻¹ (1 + |log |1 + z²||)^{1/2}` near `z = ±i`, together with
`log |G_outer(z)| - (1/2) log |1 - z| = O(1)` near `z = 1`.

Method (elementary strip Poisson estimate, reusing `StripOuterPoisson.poissonK_moment`):
1. If `a(t) = α|t| + β log(1 + |t|) + O(1)` with `α, β ≥ 0`, then on the closed strip `0 ≤ Re ζ ≤ 1`
   the Poisson integral satisfies `Re hbarA a ζ = α|Im ζ| + β log(1 + |Im ζ|) + O(1)`
   (`re_hbarA_log_bounds`), using `1 + |t| ≤ (1 + |y|)(1 + |y - t|)` and `log(1 + u) ≤ u`.
2. On `closure Ω ∖ {±i}`, `exp(-π|Im s(z)|/2) ≤ ‖1 + z²‖ ≤ 4 exp(-π|Im s(z)|/2)` and
   `(1/3)(1 + |log ‖1 + z²‖|) ≤ 1 + |Im s(z)| ≤ 3(1 + |log ‖1 + z²‖|)`.
3. The Virasoro strip amplitude satisfies `aAmp t = (π/2)|t| + (1/2) log(1 + |t|) + O(1)` (`aAmp_exact_bounds`),
   yielding the two-sided endpoint bound `gout_near_I_two_sided` and its logarithmic form `gout_near_I_log_O1`.

All results are proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.FiveTerm

/-! ### 1. Two-sided strip Poisson bound for `α |t| + β log(1 + |t|) + O(1)` -/

lemma log_one_add_abs_le (t y : ℝ) :
    Real.log (1 + |t|) ≤ Real.log (1 + |y|) + |y - t| := by
  have ht : 0 < 1 + |t| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  have hd : 0 < 1 + |y - t| := by positivity
  have h1 : |t| ≤ |y| + |y - t| := by
    calc |t| = |y - (y - t)| := by ring_nf
      _ ≤ |y| + |y - t| := abs_sub _ _
  have h2 : 1 + |t| ≤ (1 + |y|) * (1 + |y - t|) := by
    nlinarith only [h1, mul_nonneg (abs_nonneg y) (abs_nonneg (y - t))]
  have h3 : Real.log (1 + |t|) ≤ Real.log ((1 + |y|) * (1 + |y - t|)) :=
    Real.log_le_log ht h2
  rw [Real.log_mul hy.ne' hd.ne'] at h3
  have h4 : Real.log (1 + |y - t|) ≤ |y - t| := by
    have := Real.log_le_sub_one_of_pos hd
    linarith only [this]
  linarith only [h3, h4]

lemma log_one_add_abs_ge (t y : ℝ) :
    Real.log (1 + |y|) - |y - t| ≤ Real.log (1 + |t|) := by
  have h := log_one_add_abs_le y t
  rw [abs_sub_comm] at h
  linarith only [h]

/-- Two-sided open-strip Poisson bound: if `α|t| + β log(1 + |t|) + m ≤ a(t) ≤ α|t| + β log(1 + |t|) + M`
with `α, β ≥ 0`, then `Re genH a ζ` satisfies the same bounds up to `±(α + β) κ`. -/
lemma re_genH_log_bounds {a : ℝ → ℝ} (ha : Amp a) {α β m M : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hm : ∀ t, α * |t| + β * Real.log (1 + |t|) + m ≤ a t)
    (hM : ∀ t, a t ≤ α * |t| + β * Real.log (1 + |t|) + M) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ζ ∈ strip,
      α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m - (α + β) * κ ≤ (genH a ζ).re ∧
      (genH a ζ).re ≤ α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M + (α + β) * κ := by
  obtain ⟨κ, hκ0, hκ⟩ := poissonK_moment
  refine ⟨κ, hκ0, fun ζ hζ => ?_⟩
  rw [re_genH ha hζ]
  obtain ⟨hI, hIκ⟩ := hκ ζ.re hζ.1 hζ.2
  have hI' : Integrable fun t : ℝ => |ζ.im - t| * poissonK ζ.re (ζ.im - t) := by
    simpa using hI.comp_sub_left ζ.im
  have hmom : ∫ t : ℝ, |ζ.im - t| * poissonK ζ.re (ζ.im - t) ≤ κ := by
    have h := integral_sub_left_eq_self (fun s : ℝ => |s| * poissonK ζ.re s) volume ζ.im
    rw [h]; exact hIκ
  have hKint := integrable_poissonK_comp hζ
  have hKone := integral_poissonK_comp hζ
  have hpt_lo : ∀ t : ℝ,
      (α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m) * poissonK ζ.re (ζ.im - t) -
        (α + β) * (|ζ.im - t| * poissonK ζ.re (ζ.im - t)) ≤
      a t * poissonK ζ.re (ζ.im - t) := by
    intro t
    have hKp := (poissonK_pos hζ.1 hζ.2 (ζ.im - t)).le
    have h1 : |ζ.im| - |ζ.im - t| ≤ |t| := by
      have : |ζ.im| ≤ |t| + |ζ.im - t| := by
        calc |ζ.im| = |t + (ζ.im - t)| := by ring_nf
          _ ≤ |t| + |ζ.im - t| := abs_add_le _ _
      linarith only [this]
    have h2 := log_one_add_abs_ge t ζ.im
    have h3 : α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m - (α + β) * |ζ.im - t| ≤ a t := by
      have ha1 := mul_le_mul_of_nonneg_left h1 hα
      have hb1 := mul_le_mul_of_nonneg_left h2 hβ
      linarith only [hm t, ha1, hb1]
    have := mul_le_mul_of_nonneg_right h3 hKp
    linarith only [this]
  have hpt_hi : ∀ t : ℝ,
      a t * poissonK ζ.re (ζ.im - t) ≤
      (α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M) * poissonK ζ.re (ζ.im - t) +
        (α + β) * (|ζ.im - t| * poissonK ζ.re (ζ.im - t)) := by
    intro t
    have hKp := (poissonK_pos hζ.1 hζ.2 (ζ.im - t)).le
    have h1 : |t| ≤ |ζ.im| + |ζ.im - t| := by
      calc |t| = |ζ.im - (ζ.im - t)| := by ring_nf
        _ ≤ |ζ.im| + |ζ.im - t| := abs_sub _ _
    have h2 := log_one_add_abs_le t ζ.im
    have h3 : a t ≤ α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M + (α + β) * |ζ.im - t| := by
      have ha1 := mul_le_mul_of_nonneg_left h1 hα
      have hb1 := mul_le_mul_of_nonneg_left h2 hβ
      linarith only [hM t, ha1, hb1]
    have := mul_le_mul_of_nonneg_right h3 hKp
    linarith only [this]
  constructor
  · calc α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m - (α + β) * κ
        ≤ (α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m) -
            (α + β) * ∫ t : ℝ, |ζ.im - t| * poissonK ζ.re (ζ.im - t) := by
          have := mul_le_mul_of_nonneg_left hmom (by linarith only [hα, hβ] : 0 ≤ α + β)
          linarith only [this]
      _ = ∫ t : ℝ, ((α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m) * poissonK ζ.re (ζ.im - t) -
            (α + β) * (|ζ.im - t| * poissonK ζ.re (ζ.im - t))) := by
          rw [integral_sub (hKint.const_mul _) (hI'.const_mul _),
            integral_const_mul, integral_const_mul, hKone]; ring
      _ ≤ ∫ t : ℝ, a t * poissonK ζ.re (ζ.im - t) :=
          integral_mono ((hKint.const_mul _).sub (hI'.const_mul _)) (integrable_re_genH ha hζ) hpt_lo
  · calc ∫ t : ℝ, a t * poissonK ζ.re (ζ.im - t)
        ≤ ∫ t : ℝ, ((α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M) * poissonK ζ.re (ζ.im - t) +
            (α + β) * (|ζ.im - t| * poissonK ζ.re (ζ.im - t))) :=
          integral_mono (integrable_re_genH ha hζ) ((hKint.const_mul _).add (hI'.const_mul _)) hpt_hi
      _ = (α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M) +
            (α + β) * ∫ t : ℝ, |ζ.im - t| * poissonK ζ.re (ζ.im - t) := by
          rw [integral_add (hKint.const_mul _) (hI'.const_mul _),
            integral_const_mul, integral_const_mul, hKone]; ring
      _ ≤ α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M + (α + β) * κ := by
          have := mul_le_mul_of_nonneg_left hmom (by linarith only [hα, hβ] : 0 ≤ α + β)
          linarith only [this]

/-- Two-sided closed-strip Poisson bound for the boundary extension `hbarA`. -/
theorem re_hbarA_log_bounds {a : ℝ → ℝ} (ha : Amp a) {α β m M : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hm : ∀ t, α * |t| + β * Real.log (1 + |t|) + m ≤ a t)
    (hM : ∀ t, a t ≤ α * |t| + β * Real.log (1 + |t|) + M) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ζ ∈ closedStrip,
      α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m - (α + β) * κ ≤ (hbarA a ζ).re ∧
      (hbarA a ζ).re ≤ α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M + (α + β) * κ := by
  obtain ⟨κ, hκ0, hκ⟩ := re_genH_log_bounds ha hα hβ hm hM
  refine ⟨κ, hκ0, fun ζ hζ => ?_⟩
  have := neBot_nhdsWithin_strip hζ
  have hf : Tendsto (fun ξ => (genH a ξ).re) (𝓝[strip] ζ) (𝓝 (hbarA a ζ).re) :=
    (Complex.continuous_re.tendsto _).comp (hbarA_tendsto ha hζ)
  have hcont_log : Continuous fun ξ : ℂ => Real.log (1 + |ξ.im|) :=
    ((continuous_const.add (continuous_abs.comp Complex.continuous_im)).log fun ξ =>
      (by positivity : (0 : ℝ) < 1 + |ξ.im|).ne')
  have hlo : Tendsto (fun ξ : ℂ => α * |ξ.im| + β * Real.log (1 + |ξ.im|) + m - (α + β) * κ)
      (𝓝[strip] ζ) (𝓝 (α * |ζ.im| + β * Real.log (1 + |ζ.im|) + m - (α + β) * κ)) := by
    have hc : Continuous fun ξ : ℂ => α * |ξ.im| + β * Real.log (1 + |ξ.im|) + m - (α + β) * κ :=
      (((continuous_const.mul (continuous_abs.comp Complex.continuous_im)).add
        (continuous_const.mul hcont_log)).add continuous_const).sub continuous_const
    exact (hc.tendsto ζ).mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun ξ : ℂ => α * |ξ.im| + β * Real.log (1 + |ξ.im|) + M + (α + β) * κ)
      (𝓝[strip] ζ) (𝓝 (α * |ζ.im| + β * Real.log (1 + |ζ.im|) + M + (α + β) * κ)) := by
    have hc : Continuous fun ξ : ℂ => α * |ξ.im| + β * Real.log (1 + |ξ.im|) + M + (α + β) * κ :=
      (((continuous_const.mul (continuous_abs.comp Complex.continuous_im)).add
        (continuous_const.mul hcont_log)).add continuous_const).add continuous_const
    exact (hc.tendsto ζ).mono_left nhdsWithin_le_nhds
  exact ⟨le_of_tendsto_of_tendsto hlo hf (by filter_upwards [self_mem_nhdsWithin] with ξ hξ using (hκ ξ hξ).1),
    le_of_tendsto_of_tendsto hf hhi (by filter_upwards [self_mem_nhdsWithin] with ξ hξ using (hκ ξ hξ).2)⟩

/-! ### 2. Two-sided relation between `|Im s(z)|` and `‖1 + z²‖` -/

lemma norm_cos_sq_le_exp {s : ℂ} :
    ‖Complex.cos ((π : ℂ) * s / 4)‖ ^ 2 ≤ Real.exp (π * |s.im| / 2) := by
  rw [norm_cos_sq', re_pi_mul_div_four, im_pi_mul_div_four]
  have hc : Real.cos (π * s.re / 4) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have h2 : Real.cosh (π * s.im / 2) = 1 + 2 * Real.sinh (π * s.im / 4) ^ 2 := by
    have := Real.cosh_two_mul (π * s.im / 4)
    have e : 2 * (π * s.im / 4) = π * s.im / 2 := by ring
    rw [e] at this
    rw [this, Real.cosh_sq]; ring
  have h1 : 1 ≤ Real.cosh (π * s.im / 2) := Real.one_le_cosh _
  have he := cosh_le_exp_abs (π * s.im / 2)
  have habs : |π * s.im / 2| = π * |s.im| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs] at he
  linarith only [hc, h2, h1, he]

lemma exp_neg_le_norm_one_add_sTan_sq {s : ℂ} (hs : s ∈ unitStripCl) :
    Real.exp (-(π * |s.im| / 2)) ≤ ‖1 + sTan s ^ 2‖ := by
  rw [norm_one_add_sTan_sq hs, Real.exp_neg]
  have hpos : 0 < ‖Complex.cos ((π : ℂ) * s / 4)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (cos_ne_zero_of_cl hs)) 2
  exact inv_anti₀ hpos norm_cos_sq_le_exp

/-- On `closure Ω ∖ {±i}`, `exp(π|Im s(z)|/2)` is two-sided equivalent to `‖1 + z²‖⁻¹`. -/
lemma exp_strip_equiv_norm_one_add_sq {z : ℂ} (hz : z ∈ closure halfDisc)
    (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) :
    ‖1 + z ^ 2‖⁻¹ ≤ Real.exp (π * |(sInv z).im| / 2) ∧
      Real.exp (π * |(sInv z).im| / 2) ≤ 4 * ‖1 + z ^ 2‖⁻¹ := by
  have hstrip : sInv z ∈ closedStrip := sInv_mem_closedStrip hz h1 h2
  have hsz : sTan (sInv z) = z := sTan_sInv h1 h2
  have hlo := exp_neg_le_norm_one_add_sTan_sq hstrip
  have hhi := norm_one_add_sTan_sq_le hstrip
  rw [hsz, Real.exp_neg] at hlo hhi
  have hN : 0 < ‖1 + z ^ 2‖ := by
    rw [norm_one_add_sq_eq]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
      (norm_pos_iff.mpr (fun h => h2 (eq_neg_of_add_eq_zero_left h)))
  have hE : 0 < Real.exp (π * |(sInv z).im| / 2) := Real.exp_pos _
  constructor
  · have := inv_anti₀ (inv_pos.mpr hE) hlo
    rwa [inv_inv] at this
  · rw [le_mul_inv_iff₀ hN]
    have hmul := mul_le_mul_of_nonneg_left hhi hE.le
    have : Real.exp (π * |(sInv z).im| / 2) * (4 * (Real.exp (π * |(sInv z).im| / 2))⁻¹) = 4 := by
      field_simp
    linarith only [hmul, this]

/-- On `closure Ω ∖ {±i}`, `1 + |Im s(z)|` is two-sided equivalent to `1 + |log ‖1 + z²‖|`. -/
lemma one_add_strip_im_equiv_log {z : ℂ} (hz : z ∈ closure halfDisc)
    (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) :
    (1 / 3 : ℝ) * (1 + |Real.log ‖1 + z ^ 2‖|) ≤ 1 + |(sInv z).im| ∧
      1 + |(sInv z).im| ≤ 3 * (1 + |Real.log ‖1 + z ^ 2‖|) := by
  obtain ⟨hlo, hhi⟩ := exp_strip_equiv_norm_one_add_sq hz h1 h2
  have hN : 0 < ‖1 + z ^ 2‖ := by
    rw [norm_one_add_sq_eq]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
      (norm_pos_iff.mpr (fun h => h2 (eq_neg_of_add_eq_zero_left h)))
  have hN2 : ‖1 + z ^ 2‖ ≤ 2 := by
    have hz1 := (closure_halfDisc_subset hz).1
    calc ‖1 + z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖z‖ ^ 2 := by rw [norm_one, norm_pow]
      _ ≤ 2 := by nlinarith only [hz1, norm_nonneg z]
  have hlN2 : Real.log ‖1 + z ^ 2‖ ≤ Real.log 2 := Real.log_le_log hN hN2
  have hl2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [this]
  have hl_lo : -Real.log ‖1 + z ^ 2‖ ≤ π * |(sInv z).im| / 2 := by
    have := Real.log_le_log (inv_pos.mpr hN) hlo
    rwa [Real.log_inv, Real.log_exp] at this
  have hl_hi : π * |(sInv z).im| / 2 ≤ 2 * Real.log 2 - Real.log ‖1 + z ^ 2‖ := by
    have := Real.log_le_log (Real.exp_pos _) hhi
    rw [Real.log_exp, Real.log_mul (by norm_num) (inv_pos.mpr hN).ne', Real.log_inv,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
    push_cast at this
    linarith only [this]
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi4 : π < 4 := Real.pi_lt_four
  have habs_im : 0 ≤ |(sInv z).im| := abs_nonneg _
  have habs_log : 0 ≤ |Real.log ‖1 + z ^ 2‖| := abs_nonneg _
  constructor
  · have hlog_ub : |Real.log ‖1 + z ^ 2‖| ≤ 1 + 2 * |(sInv z).im| := by
      rw [abs_le]
      constructor
      · have : π * |(sInv z).im| / 2 ≤ 2 * |(sInv z).im| := by nlinarith only [hpi4, habs_im]
        linarith only [hl_lo, this]
      · linarith only [hlN2, hl2_le, habs_im]
    linarith only [hlog_ub, habs_im]
  · have hneg_le : -Real.log ‖1 + z ^ 2‖ ≤ |Real.log ‖1 + z ^ 2‖| := neg_le_abs _
    have h1' : (3 / 2 : ℝ) * |(sInv z).im| ≤ 2 + |Real.log ‖1 + z ^ 2‖| := by
      have : (3 / 2 : ℝ) * |(sInv z).im| ≤ π * |(sInv z).im| / 2 := by nlinarith only [hpi3, habs_im]
      linarith only [this, hl_hi, hl2_le, hneg_le]
    linarith only [h1', habs_log]

lemma abs_log_strip_im_sub_log_norm_le {z : ℂ} (hz : z ∈ closure halfDisc)
    (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) :
    |Real.log (1 + |(sInv z).im|) - Real.log (1 + |Real.log ‖1 + z ^ 2‖|)| ≤ Real.log 3 := by
  obtain ⟨hlo, hhi⟩ := one_add_strip_im_equiv_log hz h1 h2
  have hA : 0 < 1 + |Real.log ‖1 + z ^ 2‖| := by positivity
  have hB : 0 < 1 + |(sInv z).im| := by positivity
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by norm_num) hA.ne', one_div, Real.log_inv] at this
    linarith only [this]
  · have := Real.log_le_log hB hhi
    rw [Real.log_mul (by norm_num) hA.ne'] at this
    linarith only [this]

/-! ### 3. Two-sided growth of `aRest`, `xT`, `bT`, `aXb`, `aAmp` -/

lemma aRest_linear_lower (t : ℝ) :
    (π / 2) * |t| - (13 / 4) * Real.log 2 ≤ OuterStrip.aRest t := by
  unfold OuterStrip.aRest
  have hpi := Real.pi_pos
  have h4 : 0 ≤ Real.log (lamT t) := Real.log_nonneg (one_le_lamT t)
  have h5 := le_log_cosh (π * t / 4)
  have h6 := le_log_cosh (π * t / 2)
  have h7 := log_cosh_le (π * t)
  have e5 : |π * t / 4| = π * |t| / 4 := by rw [abs_div, abs_mul, abs_of_pos hpi]; norm_num
  have e6 : |π * t / 2| = π * |t| / 2 := by rw [abs_div, abs_mul, abs_of_pos hpi]; norm_num
  have e7 : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos hpi]
  rw [e5] at h5; rw [e6] at h6; rw [e7] at h7
  linarith only [h4, h5, h6, h7]

lemma arsinh_ge_log_two_mul {u : ℝ} (hu : 0 < u) : Real.log (2 * u) ≤ Real.arsinh u := by
  rw [Real.arsinh]
  refine Real.log_le_log (by positivity) ?_
  have : u ≤ √(1 + u ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg u])
  linarith only [this]

lemma xT_two_sided (t : ℝ) :
    (min xiStar (1 / 2) / 2) * (1 + |t|) ≤ xT t ∧
      xT t ≤ (Real.log 3 / π + 1 / 2) * (1 + |t|) := by
  have hpi := Real.pi_pos
  have hxi := xiStar_pos
  have habs := abs_nonneg t
  constructor
  · have h1 : xiStar ≤ xT t := xiStar_le_xT t
    have h2 : |t| / 2 ≤ xT t := by
      unfold xT
      rw [le_div_iff₀ hpi]
      have hch : Real.exp (π * |t|) / 2 ≤ Real.cosh (π * t) := by
        have := exp_abs_div_two_le_cosh (π * t)
        rwa [abs_mul, abs_of_pos hpi] at this
      have hsq : Real.exp (π * |t| / 2) / √2 ≤ √(Real.cosh (π * t)) := by
        have he : Real.exp (π * |t| / 2) / √2 = √(Real.exp (π * |t|) / 2) := by
          rw [Real.sqrt_div (Real.exp_pos _).le, ← Real.exp_half]
        rw [he]
        exact Real.sqrt_le_sqrt hch
      have hpos : 0 < Real.exp (π * |t| / 2) / √2 := by positivity
      have ha1 := arsinh_ge_log_two_mul hpos
      have ha2 : Real.arsinh (Real.exp (π * |t| / 2) / √2) ≤ Real.arsinh (√(Real.cosh (π * t))) :=
        Real.arsinh_le_arsinh.mpr hsq
      have h2s : 1 ≤ 2 / √2 := by
        rw [one_le_div (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hlog : π * |t| / 2 ≤ Real.log (2 * (Real.exp (π * |t| / 2) / √2)) := by
        have hmul : Real.exp (π * |t| / 2) ≤ 2 * (Real.exp (π * |t| / 2) / √2) := by
          have : 2 * (Real.exp (π * |t| / 2) / √2) = (2 / √2) * Real.exp (π * |t| / 2) := by ring
          rw [this]
          exact le_mul_of_one_le_left (Real.exp_pos _).le h2s
        calc π * |t| / 2 = Real.log (Real.exp (π * |t| / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log (2 * (Real.exp (π * |t| / 2) / √2)) := Real.log_le_log (Real.exp_pos _) hmul
      linarith only [ha1, ha2, hlog]
    have hmin1 : min xiStar (1 / 2) ≤ xiStar := min_le_left _ _
    have hmin2 : min xiStar (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith only [h1, h2, hmin1, hmin2, habs]
  · have h := xT_le t
    have hl3 : 0 ≤ Real.log 3 / π := div_nonneg (Real.log_nonneg (by norm_num)) hpi.le
    nlinarith only [h, hl3, habs]

lemma bT_two_sided (t : ℝ) :
    (1 / 8 : ℝ) * (1 + |t|) ≤ bT t ∧
      bT t ≤ (Real.log 3 / π + 1 / 2) * (1 + |t|) := by
  have hpi := Real.pi_pos
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have habs := abs_nonneg t
  constructor
  · by_cases ht : |t| ≤ 3
    · have := bT_ge t
      linarith only [this, ht]
    · push Not at ht
      have hbv : |vT t| ≤ bT t := by
        unfold bT
        exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith only [sq_nonneg (vT t)])
      have hv_even : |vT t| = vT |t| := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg]
          unfold vT
          exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _)
            (Real.sinh_nonneg_iff.mpr (by positivity)))) hpi.le
        · rw [abs_of_nonpos h, show vT t = -vT (-t) by rw [← vT_odd, neg_neg], abs_neg, abs_of_nonneg]
          unfold vT
          exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _)
            (Real.sinh_nonneg_iff.mpr (by nlinarith only [hpi, h])))) hpi.le
      have harg : (1 : ℝ) ≤ π * |t| / 2 := by nlinarith only [hpi3, ht]
      have hexp1 : (2 : ℝ) ≤ Real.exp (π * |t| / 2) := by
        have := Real.add_one_le_exp (π * |t| / 2)
        linarith only [this, harg]
      have hsh : Real.exp (π * |t| / 2) / 4 ≤ Real.sinh (π * |t| / 2) := by
        rw [Real.sinh_eq, Real.exp_neg]
        have hinv : (Real.exp (π * |t| / 2))⁻¹ ≤ Real.exp (π * |t| / 2) / 2 := by
          rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          have : (Real.exp (π * |t| / 2) / 2)⁻¹ = 2 / Real.exp (π * |t| / 2) := by ring
          rw [this, div_le_iff₀ (Real.exp_pos _)]
          nlinarith only [hexp1]
        linarith only [hinv]
      have hsq2 : (1 : ℝ) ≤ √2 := by
        rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      have hu : Real.exp (π * |t| / 2) / 4 ≤ √2 * Real.sinh (π * |t| / 2) := by
        calc Real.exp (π * |t| / 2) / 4 ≤ Real.sinh (π * |t| / 2) := hsh
          _ = 1 * Real.sinh (π * |t| / 2) := (one_mul _).symm
          _ ≤ √2 * Real.sinh (π * |t| / 2) :=
              mul_le_mul_of_nonneg_right hsq2 (by linarith only [hsh, Real.exp_pos (π * |t| / 2)])
      have ha1 := arsinh_ge_log_two_mul (by positivity : 0 < Real.exp (π * |t| / 2) / 4)
      have ha2 : Real.arsinh (Real.exp (π * |t| / 2) / 4) ≤ Real.arsinh (√2 * Real.sinh (π * |t| / 2)) :=
        Real.arsinh_le_arsinh.mpr hu
      have hlog : Real.log (2 * (Real.exp (π * |t| / 2) / 4)) = π * |t| / 2 - Real.log 2 := by
        rw [show 2 * (Real.exp (π * |t| / 2) / 4) = Real.exp (π * |t| / 2) / 2 by ring,
          Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this]
      have hv_ge : |t| / 2 - 1 / 3 ≤ vT |t| := by
        unfold vT
        rw [le_div_iff₀ hpi]
        nlinarith only [ha1, ha2, hlog, hl2, hpi3]
      nlinarith only [hbv, hv_even, hv_ge, ht]
  · have h := bT_le t
    have hl3 : 0 ≤ Real.log 3 / π := div_nonneg (Real.log_nonneg (by norm_num)) hpi.le
    nlinarith only [h, hl3, habs]

/-- Two-sided logarithmic growth of `aXb t = (1/4) log(xT t / ξ_*) + (1/4) log(bT t / ξ_*)`. -/
lemma aXb_log_bounds :
    ∃ m M : ℝ, ∀ t : ℝ,
      (1 / 2 : ℝ) * Real.log (1 + |t|) + m ≤ OuterStrip.aXb t ∧
      OuterStrip.aXb t ≤ (1 / 2 : ℝ) * Real.log (1 + |t|) + M := by
  have hpi := Real.pi_pos
  have hxi := xiStar_pos
  set cx : ℝ := min xiStar (1 / 2) / 2
  set C0 : ℝ := Real.log 3 / π + 1 / 2
  have hcx : 0 < cx := by positivity
  have hC0 : 0 < C0 := by
    have : 0 ≤ Real.log 3 / π := div_nonneg (Real.log_nonneg (by norm_num)) hpi.le
    dsimp only [C0]; linarith only [this]
  refine ⟨(1 / 4) * Real.log cx + (1 / 4) * Real.log (1 / 8) - (1 / 2) * Real.log xiStar,
    (1 / 2) * Real.log C0 - (1 / 2) * Real.log xiStar, fun t => ?_⟩
  obtain ⟨hx1, hx2⟩ := xT_two_sided t
  obtain ⟨hb1, hb2⟩ := bT_two_sided t
  have h1t : 0 < 1 + |t| := by positivity
  have hlogx1 : Real.log cx + Real.log (1 + |t|) ≤ Real.log (xT t) := by
    rw [← Real.log_mul hcx.ne' h1t.ne']
    exact Real.log_le_log (by positivity) hx1
  have hlogx2 : Real.log (xT t) ≤ Real.log C0 + Real.log (1 + |t|) := by
    rw [← Real.log_mul hC0.ne' h1t.ne']
    exact Real.log_le_log (xT_pos t) hx2
  have hlogb1 : Real.log (1 / 8) + Real.log (1 + |t|) ≤ Real.log (bT t) := by
    rw [← Real.log_mul (by norm_num) h1t.ne']
    exact Real.log_le_log (by positivity) hb1
  have hlogb2 : Real.log (bT t) ≤ Real.log C0 + Real.log (1 + |t|) := by
    rw [← Real.log_mul hC0.ne' h1t.ne']
    exact Real.log_le_log (bT_pos t) hb2
  unfold OuterStrip.aXb
  constructor <;> linarith only [hlogx1, hlogx2, hlogb1, hlogb2]

/-- Exact two-sided asymptotic of the Virasoro strip amplitude:
`aAmp t = (π/2) |t| + (1/2) log(1 + |t|) + O(1)`. -/
theorem aAmp_exact_bounds :
    ∃ m M : ℝ, ∀ t : ℝ,
      (π / 2) * |t| + (1 / 2 : ℝ) * Real.log (1 + |t|) + m ≤ aAmp t ∧
      aAmp t ≤ (π / 2) * |t| + (1 / 2 : ℝ) * Real.log (1 + |t|) + M := by
  obtain ⟨m1, M1, hXb⟩ := aXb_log_bounds
  refine ⟨m1 - (13 / 4) * Real.log 2,
    M1 + ((1 / 2) * Real.log 2 - 2 * Real.log (1 - Real.exp (-(4 * π * xiStar)))), fun t => ?_⟩
  rw [OuterStrip.aAmp_eq_aXb_add_aRest t]
  obtain ⟨h1, h2⟩ := hXb t
  have h3 := aRest_linear_lower t
  have h4 := OuterStrip.aRest_le t
  constructor <;> linarith only [h1, h2, h3, h4]

/-! ### 4. Two-sided endpoint bounds for `Gout` near `z = ±i` and `z = 1` (`cts:involution` (1)) -/

/-- **`cts:involution` (1), two-sided endpoint bound near `z = ±i`** (multiplicative form):
`|G_outer(z)| ≍ |1 + z²|⁻¹ (1 + |log |1 + z²||)^{1/2}` near `z = ±i` on `closure Ω ∖ {±i}`. -/
theorem gout_near_I_two_sided :
    ∃ C c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ Complex.I → z ≠ -Complex.I →
      (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) →
      c * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) ≤ ‖Gout z‖ ∧
      ‖Gout z‖ ≤ C * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) := by
  obtain ⟨m, M, hamp⟩ := aAmp_exact_bounds
  have hpi := Real.pi_pos
  obtain ⟨κ, hκ0, hκ⟩ := re_hbarA_log_bounds amp_aAmp (by positivity : (0 : ℝ) ≤ π / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun t => (hamp t).1) (fun t => (hamp t).2)
  set c_e : ℝ := Real.exp (m - (π / 2 + 1 / 2) * κ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ)
  set C_e : ℝ := Real.exp (M + (π / 2 + 1 / 2) * κ) * 4 * (3 : ℝ) ^ (1 / 2 : ℝ)
  set n1 : ℝ := (11 / 12 : ℝ) ^ (1 / 2 : ℝ)
  set n2 : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  set q1 : ℝ := min ((1 / Cq) ^ (-(1 / 4) : ℝ)) (Cq ^ (-(1 / 4) : ℝ))
  set q2 : ℝ := max ((1 / Cq) ^ (-(1 / 4) : ℝ)) (Cq ^ (-(1 / 4) : ℝ))
  have hCq := Cq_pos
  have hc_e : 0 < c_e := by positivity
  have hq1 : 0 < q1 := lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hCq _)
  have hn1 : 0 < n1 := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C_e * n2 * q2, c_e * n1 * q1 / 4, 1 / 12, by positivity, by norm_num,
    fun z hz hzI hzI' hr => ?_⟩
  have hz1 : z ≠ 1 := by
    intro h; subst h
    have hsq2 : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : ‖(1 : ℂ) - Complex.I‖ = √2 := by rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    have h2 : ‖(1 : ℂ) + Complex.I‖ = √2 := by rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rcases hr with h | h <;> [rw [h1] at h; rw [h2] at h] <;> linarith only [h, hsq2]
  have hzD : z ∈ closure halfDisc \ singPts := by
    refine ⟨hz, fun h => ?_⟩
    simp only [singPts, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    tauto
  have hstrip := sInv_mem_closedStrip' hzD
  obtain ⟨hElo, hEhi⟩ := hκ (sInv z) hstrip
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_strip_equiv_norm_one_add_sq hz hzI hzI'
  obtain ⟨hlog_lo, hlog_hi⟩ := one_add_strip_im_equiv_log hz hzI hzI'
  have hLpos : 0 < 1 + |Real.log ‖1 + z ^ 2‖| := by positivity
  have hSpos : 0 < 1 + |(sInv z).im| := by positivity
  have hNpos : 0 < ‖1 + z ^ 2‖ := by
    rw [norm_one_add_sq_eq]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzI))
      (norm_pos_iff.mpr (fun h => hzI' (eq_neg_of_add_eq_zero_left h)))
  have hexp_log : Real.exp ((1 / 2 : ℝ) * Real.log (1 + |(sInv z).im|)) =
      (1 + |(sInv z).im|) ^ (1 / 2 : ℝ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hSpos]
  have hpow_lo : (1 / 3 : ℝ) ^ (1 / 2 : ℝ) * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) ≤
      (1 + |(sInv z).im|) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hLpos.le]
    exact Real.rpow_le_rpow (by positivity) hlog_lo (by norm_num)
  have hpow_hi : (1 + |(sInv z).im|) ^ (1 / 2 : ℝ) ≤
      (3 : ℝ) ^ (1 / 2 : ℝ) * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hLpos.le]
    exact Real.rpow_le_rpow hSpos.le hlog_hi (by norm_num)
  have hExp_lo : c_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) ≤
      Real.exp (hbarA aAmp (sInv z)).re := by
    have hsplit : Real.exp ((π / 2) * |(sInv z).im| + (1 / 2 : ℝ) * Real.log (1 + |(sInv z).im|) +
          m - (π / 2 + 1 / 2) * κ) =
        Real.exp (m - (π / 2 + 1 / 2) * κ) * Real.exp (π * |(sInv z).im| / 2) *
          (1 + |(sInv z).im|) ^ (1 / 2 : ℝ) := by
      rw [← hexp_log, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc c_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ)
        = Real.exp (m - (π / 2 + 1 / 2) * κ) * ‖1 + z ^ 2‖⁻¹ *
            ((1 / 3 : ℝ) ^ (1 / 2 : ℝ) * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ)) := by
          dsimp only [c_e]; ring
      _ ≤ Real.exp (m - (π / 2 + 1 / 2) * κ) * Real.exp (π * |(sInv z).im| / 2) *
            (1 + |(sInv z).im|) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = Real.exp ((π / 2) * |(sInv z).im| + (1 / 2 : ℝ) * Real.log (1 + |(sInv z).im|) +
            m - (π / 2 + 1 / 2) * κ) := hsplit.symm
      _ ≤ Real.exp (hbarA aAmp (sInv z)).re := Real.exp_le_exp.mpr hElo
  have hExp_hi : Real.exp (hbarA aAmp (sInv z)).re ≤
      C_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) := by
    have hsplit : Real.exp ((π / 2) * |(sInv z).im| + (1 / 2 : ℝ) * Real.log (1 + |(sInv z).im|) +
          M + (π / 2 + 1 / 2) * κ) =
        Real.exp (M + (π / 2 + 1 / 2) * κ) * Real.exp (π * |(sInv z).im| / 2) *
          (1 + |(sInv z).im|) ^ (1 / 2 : ℝ) := by
      rw [← hexp_log, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (hbarA aAmp (sInv z)).re
        ≤ Real.exp ((π / 2) * |(sInv z).im| + (1 / 2 : ℝ) * Real.log (1 + |(sInv z).im|) +
            M + (π / 2 + 1 / 2) * κ) := Real.exp_le_exp.mpr hEhi
      _ = Real.exp (M + (π / 2 + 1 / 2) * κ) * Real.exp (π * |(sInv z).im| / 2) *
            (1 + |(sInv z).im|) ^ (1 / 2 : ℝ) := hsplit
      _ ≤ Real.exp (M + (π / 2 + 1 / 2) * κ) * (4 * ‖1 + z ^ 2‖⁻¹) *
            ((3 : ℝ) ^ (1 / 2 : ℝ) * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = C_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) := by
          dsimp only [C_e]; ring
  -- Remaining bounded factors: `‖1 - z‖^{1/2}`, `‖1 + z‖^2`, `‖qBd z‖^{-1/4}`
  have hre : z.re < 1 / 12 := by
    rcases hr with h | h
    · have := Complex.re_le_norm (z - Complex.I); simp at this; linarith only [this, h]
    · have := Complex.re_le_norm (z + Complex.I); simp at this; linarith only [this, h]
  have hsub1 : 11 / 12 ≤ ‖1 - z‖ := by
    have : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm _
    simp at this; linarith only [this, hre]
  have hN1 : n1 ≤ ‖1 - z‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hsub1 (by norm_num)
  have hN2 : ‖1 - z‖ ^ (1 / 2 : ℝ) ≤ n2 :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_le hz) (by norm_num)
  have hqb := norm_qBd_bounds_near_I hz hzI hzI' hr
  have hQb := rpow_between (-(1 / 4) : ℝ) (by positivity : 0 < 1 / Cq) hqb.1 hqb.2
  have hDD : (1 : ℝ) ≤ ‖1 + z‖ ^ 2 ∧ ‖1 + z‖ ^ 2 ≤ 4 :=
    ⟨by nlinarith only [one_le_norm_one_add hz],
      by nlinarith only [norm_one_add_le hz, norm_nonneg (1 + z)]⟩
  have hpb := prod_bounds (E := Real.exp (hbarA aAmp (sInv z)).re * ‖1 - z‖ ^ (1 / 2 : ℝ))
    (Q := ‖qBd z‖ ^ (-(1 / 4) : ℝ)) (D := ‖1 + z‖ ^ 2)
    (e1 := c_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) * n1)
    (e2 := C_e * ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) * n2)
    (q1 := q1) (q2 := q2) (d1 := 1) (d2 := 4)
    (by positivity) hq1 one_pos
    ⟨mul_le_mul hExp_lo hN1 hn1.le (Real.exp_pos _).le,
      mul_le_mul hExp_hi hN2 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)⟩
    hQb hDD
  rw [norm_gout hzD]
  have hgeq : Real.exp (hbarA aAmp (sInv z)).re * ‖1 - z‖ ^ (1 / 2 : ℝ) / ‖1 + z‖ ^ 2 *
      ‖qBd z‖ ^ (-(1 / 4) : ℝ) =
      (Real.exp (hbarA aAmp (sInv z)).re * ‖1 - z‖ ^ (1 / 2 : ℝ)) * ‖qBd z‖ ^ (-(1 / 4) : ℝ) /
        ‖1 + z‖ ^ 2 := by ring
  rw [hgeq]
  constructor
  · exact le_trans (by ring_nf; rfl) hpb.1
  · exact hpb.2.trans_eq (by ring)

/-- **`cts:involution` (1), logarithmic form near `z = ±i`**:
`log |G_outer(z)| + log |1 + z²| - (1/2) log (1 + |log |1 + z²||) = O(1)` near `z = ±i`. -/
theorem gout_near_I_log_O1 :
    ∃ M r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ Complex.I → z ≠ -Complex.I →
      (‖z - Complex.I‖ < r ∨ ‖z + Complex.I‖ < r) →
      |Real.log ‖Gout z‖ + Real.log ‖1 + z ^ 2‖ -
        (1 / 2 : ℝ) * Real.log (1 + |Real.log ‖1 + z ^ 2‖|)| ≤ M := by
  obtain ⟨C, c, r, hc, hr, hb⟩ := gout_near_I_two_sided
  refine ⟨max |Real.log c| |Real.log C|, r, hr, fun z hz hzI hzI' hzr => ?_⟩
  obtain ⟨hlo, hhi⟩ := hb z hz hzI hzI' hzr
  have hNpos : 0 < ‖1 + z ^ 2‖ := by
    rw [norm_one_add_sq_eq]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzI))
      (norm_pos_iff.mpr (fun h => hzI' (eq_neg_of_add_eq_zero_left h)))
  have hLpos : 0 < 1 + |Real.log ‖1 + z ^ 2‖| := by positivity
  have hGpos : 0 < ‖Gout z‖ := lt_of_lt_of_le (by positivity) hlo
  have hCpos : 0 < C := by
    have hP : 0 < ‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ) := by positivity
    have hle : c * (‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ)) ≤
        C * (‖1 + z ^ 2‖⁻¹ * (1 + |Real.log ‖1 + z ^ 2‖|) ^ (1 / 2 : ℝ)) := by
      linarith only [hlo, hhi]
    exact lt_of_lt_of_le hc (le_of_mul_le_mul_right hle hP)
  have h1 : Real.log c - Real.log ‖1 + z ^ 2‖ + (1 / 2 : ℝ) * Real.log (1 + |Real.log ‖1 + z ^ 2‖|) ≤
      Real.log ‖Gout z‖ := by
    have := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (inv_pos.mpr hNpos).ne',
      Real.log_inv, Real.log_rpow hLpos] at this
    linarith only [this]
  have h2 : Real.log ‖Gout z‖ ≤
      Real.log C - Real.log ‖1 + z ^ 2‖ + (1 / 2 : ℝ) * Real.log (1 + |Real.log ‖1 + z ^ 2‖|) := by
    have := Real.log_le_log hGpos hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hCpos.ne' (inv_pos.mpr hNpos).ne',
      Real.log_inv, Real.log_rpow hLpos] at this
    linarith only [this]
  rw [abs_le]
  exact ⟨by linarith only [h1, neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
    by linarith only [h2, le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩

/-- **`cts:involution` (1), logarithmic form near `z = 1`**:
`log |G_outer(z)| - (1/2) log |1 - z| = O(1)` near `z = 1`. -/
theorem gout_near_one_log_O1 :
    ∃ M r : ℝ, 0 < r ∧ ∀ z ∈ closure halfDisc, z ≠ 1 → ‖z - 1‖ < r →
      |Real.log ‖Gout z‖ - (1 / 2 : ℝ) * Real.log ‖1 - z‖| ≤ M := by
  obtain ⟨C, c, r, hc, hr, hb⟩ := gout_near_one
  refine ⟨max |Real.log c| |Real.log C|, r, hr, fun z hz hz1 hzr => ?_⟩
  obtain ⟨hlo, hhi⟩ := hb z hz hz1 hzr
  have h1z : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
  rw [norm_sub_rev z 1] at hlo hhi
  have hGpos : 0 < ‖Gout z‖ := lt_of_lt_of_le (by positivity) hlo
  have hCpos : 0 < C := by
    have hP : 0 < ‖1 - z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h1z _
    exact lt_of_lt_of_le hc (le_of_mul_le_mul_right (hlo.trans hhi) hP)
  have h1 : Real.log c + (1 / 2 : ℝ) * Real.log ‖1 - z‖ ≤ Real.log ‖Gout z‖ := by
    have := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos h1z _).ne', Real.log_rpow h1z] at this
    linarith only [this]
  have h2 : Real.log ‖Gout z‖ ≤ Real.log C + (1 / 2 : ℝ) * Real.log ‖1 - z‖ := by
    have := Real.log_le_log hGpos hhi
    rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos h1z _).ne', Real.log_rpow h1z] at this
    linarith only [this]
  rw [abs_le]
  exact ⟨by linarith only [h1, neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
    by linarith only [h2, le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gout_near_I_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gout_near_I_two_sided

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gout_near_I_log_O1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gout_near_I_log_O1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gout_near_one_log_O1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gout_near_one_log_O1
