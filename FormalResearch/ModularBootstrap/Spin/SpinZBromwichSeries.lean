module

public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichChiral

/-!
# SPIN-Z: the Bromwich representation of the multiplied kernel `isl:eq-H8`

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(1).  For a coefficient sequence `m` with
`sum |m_n| < infinity` (the Cauchy bound `isl:eq-H4` at `rho = 2` gives this for every multiplier of
`isl:eq-H3`, `SpinZMultiplierSummable`), `S = t_L^* + k`, `q = e^{-2 pi/z}`, `z = c + i y`:
`pi sqrt(2 t) (1/(2 pi i)) int z^{-1/2} e^{2 pi t z - 2 pi S/z} (sum_n m_n q^n) (1 - q) dz
  = sum_n m_n (C_1(S + n, t) - C_1(S + n + 1, t))`
(`bromwich_series`; the right side is `K_1^{(M,k)}(w; 2t)` with `S = 2 a w^2 + k`).  Proof: `bromwich_chiral`
termwise and dominated convergence with the `n`-uniform bound `|I_n(y)| <= K (1 + |y|)^{-3/2}`
(`|q| <= 1`, `Re (n/z) >= 0`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The `n`-th term of the Bromwich integrand of `isl:eq-H8` along `z = c + i y`. -/
noncomputable def bromwichI (c t : ℝ) (S : ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
    cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
    cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n * (1 - cexp (-(2 * π) / ((c : ℂ) + y * I)))

lemma line_ne_zero {c : ℝ} (hc : 0 < c) (y : ℝ) : (c : ℂ) + y * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this; linarith

lemma continuous_bromwichI {c : ℝ} (hc : 0 < c) (t : ℝ) (S : ℂ) (n : ℕ) :
    Continuous (bromwichI c t S n) := by
  have hz : Continuous fun y : ℝ => (c : ℂ) + y * I := by fun_prop
  have hne := line_ne_zero hc
  have h1 : Continuous fun y : ℝ => ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hs : (c : ℂ) + y * I ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left; simpa using hc
    exact ContinuousAt.comp (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ)))
      (f := fun y : ℝ => (c : ℂ) + y * I) (continuousAt_cpow_const hs) hz.continuousAt
  unfold bromwichI
  have h2 : Continuous fun y : ℝ => cexp (-(2 * π) / ((c : ℂ) + y * I)) :=
    Complex.continuous_exp.comp (continuous_const.div hz hne)
  have h3 : Continuous fun y : ℝ =>
      cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) :=
    Complex.continuous_exp.comp ((continuous_const.mul hz).sub (continuous_const.div hz hne))
  exact ((h1.mul h3).mul (h2.pow n)).mul (continuous_const.sub h2)

/-- The `n`-uniform decay bound `|I_n(y)| <= K (1 + |y|)^{-3/2}`. -/
lemma norm_bromwichI_le {c : ℝ} (hc : 0 < c) (t : ℝ) (S : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (y : ℝ), ‖bromwichI c t S n y‖ ≤ K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) := by
  set κ : ℝ := min c 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨(2 * (2 * π) * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c + 2 * π / c)) *
    κ ^ (-(3 / 2 : ℝ)), by positivity, fun n y => ?_⟩
  set q : ℂ := (c : ℂ) + y * I with hq
  have hqre : q.re = c := by simp [hq]
  have hq0 : q ≠ 0 := line_ne_zero hc y
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hqc : c ≤ ‖q‖ := hqre ▸ Complex.re_le_norm q
  have hq1 : κ * (1 + ‖y‖) ≤ ‖q‖ := by
    have hqξ : |y| ≤ ‖q‖ := by
      have : q.im = y := by simp [hq]
      rw [← this]; exact Complex.abs_im_le_norm q
    rw [Real.norm_eq_abs, hκ]
    have h1 : min c 1 ≤ c := min_le_left _ _
    have h2 : min c 1 ≤ 1 := min_le_right _ _
    have h3 : 0 < min c 1 := lt_min hc one_pos
    nlinarith [abs_nonneg y]
  have hπn : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
  have hpow : ‖q ^ (-(1 / 2 : ℂ))‖ = ‖q‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_of_ne_zero hq0]; simp
  -- the exponential factor
  have hre_inv : 0 ≤ (1 / q).re := by
    rw [one_div, Complex.inv_re, hqre]; exact div_nonneg hc.le (Complex.normSq_nonneg _)
  have hE : ‖cexp (2 * π * t * q - 2 * π * S / q)‖ ≤
      Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have e1 : (2 * π * t * q).re = 2 * π * t * c := by simp [hqre]
    have e2 : (2 * π * S / q).re ≥ -(2 * π * ‖S‖ / c) := by
      have : ‖2 * π * S / q‖ ≤ 2 * π * ‖S‖ / c := by
        rw [norm_div, norm_mul, hπn]
        exact div_le_div_of_nonneg_left (by positivity) hc hqc
      have := (Complex.abs_re_le_norm (2 * π * S / q))
      linarith [neg_abs_le (2 * π * S / q).re]
    rw [Complex.sub_re, e1]; linarith
  have hqq : ‖cexp (-(2 * π) / q)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.mpr ?_
    have : -(2 * (π : ℂ)) / q = -(2 * π) * (1 / q) := by ring
    rw [show -(2 * π : ℂ) / q = ((-(2 * π) : ℝ) : ℂ) * (1 / q) by push_cast; ring,
      Complex.re_ofReal_mul]
    nlinarith [Real.pi_pos]
  set b : ℂ := -(2 * π) / q with hb
  have hbn : ‖b‖ = 2 * π / ‖q‖ := by
    rw [hb, norm_div, norm_neg, hπn]
  have hbc : ‖b‖ ≤ 2 * π / c := by
    rw [hbn]; exact div_le_div_of_nonneg_left (by positivity) hc hqc
  have h1b : ‖1 - cexp b‖ ≤ 2 * (2 * π / ‖q‖) * Real.exp (2 * π / c) := by
    rw [← norm_neg, neg_sub]
    refine (norm_exp_sub_one_le' b).trans ?_
    rw [hbn]
    gcongr
  have hq32 : ‖q‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖q‖) = ‖q‖ ^ (-(3 / 2 : ℝ)) := by
    have h : (1 / ‖q‖) = ‖q‖ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h, ← Real.rpow_add hqn]; norm_num
  have hrp : ‖q‖ ^ (-(3 / 2 : ℝ)) ≤ κ ^ (-(3 / 2 : ℝ)) * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.mul_rpow hκ0.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hq1 (by norm_num)
  have hpn : ‖q⁻¹ ^ 0‖ = 1 := by simp
  unfold bromwichI
  rw [← hq, norm_mul, norm_mul, norm_mul, norm_pow, hpow]
  have hqn1 : ‖cexp b‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hqq
  calc ‖q‖ ^ (-(1 / 2 : ℝ)) * ‖cexp (2 * π * t * q - 2 * π * S / q)‖ * ‖cexp b‖ ^ n * ‖1 - cexp b‖
      ≤ ‖q‖ ^ (-(1 / 2 : ℝ)) * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c) * 1 *
          (2 * (2 * π / ‖q‖) * Real.exp (2 * π / c)) := by
        gcongr
    _ = (2 * (2 * π) * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c + 2 * π / c)) *
          (‖q‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖q‖)) := by
        have : Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c + 2 * π / c) =
            Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c) * Real.exp (2 * π / c) := by
          rw [← Real.exp_add]
        rw [this]; field_simp
    _ ≤ (2 * (2 * π) * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c + 2 * π / c)) *
          (κ ^ (-(3 / 2 : ℝ)) * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) := by
        rw [hq32]; gcongr
    _ = _ := by ring

lemma integrable_bromwichI {c : ℝ} (hc : 0 < c) (t : ℝ) (S : ℂ) (n : ℕ) :
    Integrable (bromwichI c t S n) := by
  obtain ⟨K, -, hK⟩ := norm_bromwichI_le hc t S
  have : Integrable (fun y : ℝ => K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)).const_mul K
  exact this.mono' (continuous_bromwichI hc t S n).aestronglyMeasurable
    (Filter.Eventually.of_forall (hK n))

/-- `int I_n = (2 pi) (C_1(S+n,t) - C_1(S+n+1,t)) / (pi sqrt(2t))` (`bromwich_chiral`). -/
lemma integral_bromwichI {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) (S : ℂ) (n : ℕ) :
    ∫ y, bromwichI c t S n y =
      (2 * π : ℂ) * (chiC 1 (S + n) (t : ℂ) - chiC 1 (S + n + 1) (t : ℂ)) /
        ((π * Real.sqrt (2 * t) : ℝ) : ℂ) := by
  have h := bromwich_chiral hc (N := 1) zero_le_one (S + n) ht
  have hX : ((π * Real.sqrt (2 * t) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < π * Real.sqrt (2 * t) := by positivity
    exact_mod_cast this.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpt : ∀ y : ℝ, bromwichI c t S n y = ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * (S + n) / ((c : ℂ) + y * I)) *
        (1 - cexp (-(2 * π * ((1 : ℝ) : ℂ)) / ((c : ℂ) + y * I))) := by
    intro y
    unfold bromwichI
    set z : ℂ := (c : ℂ) + y * I
    rw [← Complex.exp_nat_mul]
    have : cexp (2 * π * t * z - 2 * π * S / z) * cexp (n * (-(2 * π) / z)) =
        cexp (2 * π * t * z - 2 * π * (S + n) / z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← this]
    simp only [Complex.ofReal_one, mul_one]
    ring
  simp only [hpt]
  have e : (S + (n : ℂ) + ((1 : ℝ) : ℂ)) = S + n + 1 := by simp
  rw [e] at h
  rw [eq_div_iff hX]
  generalize (∫ y : ℝ, ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * (S + n) / ((c : ℂ) + y * I)) *
        (1 - cexp (-(2 * π * ((1 : ℝ) : ℂ)) / ((c : ℂ) + y * I)))) = I0 at h ⊢
  calc I0 * ((π * Real.sqrt (2 * t) : ℝ) : ℂ)
      = (2 * π : ℂ) * (((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * I0)) := by
        field_simp
    _ = _ := by rw [h]

/-- **`isl:eq-H8`**: the Bromwich representation of the multiplied chiral kernel,
`pi sqrt(2t) (1/(2 pi i)) int z^{-1/2} e^{2 pi t z - 2 pi S/z} M(q) (1 - q) dz
  = sum_n m_n (C_1(S+n,t) - C_1(S+n+1,t))`, `q = e^{-2 pi/z}`, `M(q) = sum_n m_n q^n`,
`z = c + i y` (`dz = i dy`), for every `c, t > 0`, `S in C` and `sum |m_n| < infinity`.
With `S = 2 a w^2 + k` the right side is `K_1^{(M,k)}(w; 2t)`. -/
theorem bromwich_series {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (m : ℕ → ℂ)
    (hm : Summable fun n => ‖m n‖) (S : ℂ) :
    ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ y : ℝ,
      ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π) / ((c : ℂ) + y * I)))) =
      ∑' n : ℕ, m n * (chiC 1 (S + n) (t : ℂ) - chiC 1 (S + n + 1) (t : ℂ)) := by
  obtain ⟨K, hK0, hK⟩ := norm_bromwichI_le hc t S
  have hpt : ∀ y : ℝ, ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π) / ((c : ℂ) + y * I))) =
      ∑' n : ℕ, m n * bromwichI c t S n y := by
    intro y
    unfold bromwichI
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    ring
  simp only [hpt]
  have hint : Integrable (fun y : ℝ => K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)).const_mul K
  set C : ℝ := ∫ y : ℝ, K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) with hC
  have hFint : ∀ n, Integrable (fun y => m n * bromwichI c t S n y) := fun n =>
    (integrable_bromwichI hc t S n).const_mul (m n)
  have hFsum : Summable fun n => ∫ y, ‖m n * bromwichI c t S n y‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _)
      (fun n => ?_) (hm.mul_right C)
    calc ∫ y, ‖m n * bromwichI c t S n y‖ ≤ ∫ y, ‖m n‖ * (K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) := by
          refine integral_mono (hFint n).norm (hint.const_mul _) fun y => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hK n y) (norm_nonneg _)
      _ = ‖m n‖ * C := by rw [integral_const_mul]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  have hX : ((π * Real.sqrt (2 * t) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < π * Real.sqrt (2 * t) := by positivity
    exact_mod_cast this.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp_rw [integral_const_mul, integral_bromwichI hc ht S]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_series

end FormalResearch.ModularBootstrap.Spin.SpinZ
