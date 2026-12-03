module

public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichChiral
public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichExpBound

/-!
# SPIN-Z: the Bromwich representation of the multiplied kernel `isl:eq-H8`, `N`-step form

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(1); `spinning_integer_liouville.tex` L.0b.  For `N : ℕ`, a
coefficient sequence `m` with `sum |m_n| < infinity` (the Cauchy bound `isl:eq-H4` at `rho = 2` gives this for every
multiplier of `isl:eq-H3`, `SpinZMultiplierSummable`), `S = t_L^* + k`, `q = e^{-2 pi/z}`, `z = c + i y`:
`pi sqrt(2 t) (1/(2 pi i)) int z^{-1/2} e^{2 pi t z - 2 pi S/z} (sum_n m_n q^n) (1 - e^{-2 pi N/z}) dz
  = sum_n m_n (C_1(S + n, t) - C_1(S + n + N, t))`
(`bromwich_series_N`).  The case `N = 1` is `bromwich_series` (`isl:eq-H8`), where the right side is
`K_1^{(M,k)}(w; 2t)` for `S = 2 a w^2 + k`.  Proof: `bromwich_chiral` (general `N >= 0`) termwise and dominated
convergence with the `n`-uniform bound `|I_n(y)| <= K (1 + |y|)^{-3/2}` (`|q| <= 1`, `Re (n/z) >= 0`,
`|1 - e^{-2 pi N/z}| <= 2 pi N/|z|` from `SpinZBromwichExpBound`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The `n`-th term of the Bromwich integrand of `isl:eq-H8` (`N`-step form) along `z = c + i y`. -/
noncomputable def bromwichI (c t : ℝ) (S : ℂ) (N n : ℕ) (y : ℝ) : ℂ :=
  ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
    cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
    cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n *
    (1 - cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I)))

lemma line_ne_zero {c : ℝ} (hc : 0 < c) (y : ℝ) : (c : ℂ) + y * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this; linarith

lemma continuous_bromwichI {c : ℝ} (hc : 0 < c) (t : ℝ) (S : ℂ) (N n : ℕ) :
    Continuous (bromwichI c t S N n) := by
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
  have h4 : Continuous fun y : ℝ => cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I)) :=
    Complex.continuous_exp.comp (continuous_const.div hz hne)
  exact (((h1.mul h3).mul (h2.pow n)).mul (continuous_const.sub h4))

/-- The `n`-uniform decay bound `|I_n(y)| <= K (1 + |y|)^{-3/2}`. -/
lemma norm_bromwichI_le {c : ℝ} (hc : 0 < c) (t : ℝ) (S : ℂ) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (y : ℝ), ‖bromwichI c t S N n y‖ ≤ K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) := by
  set κ : ℝ := min c 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨(2 * π * N * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c)) *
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
    rw [show -(2 * π : ℂ) / q = ((-(2 * π) : ℝ) : ℂ) * (1 / q) by push_cast; ring,
      Complex.re_ofReal_mul]
    have hinv : 0 ≤ (1 / q).re := by
      rw [one_div, Complex.inv_re, hqre]; exact div_nonneg hc.le (Complex.normSq_nonneg _)
    nlinarith [Real.pi_pos]
  have hq_re : 0 < q.re := by rw [hqre]; exact hc
  have h1b : ‖1 - cexp (-(2 * π * (N : ℂ)) / q)‖ ≤ 2 * π * (N : ℝ) / ‖q‖ :=
    (norm_one_sub_cexp_neg_le hq_re N).trans (min_le_right _ _)
  have hq32 : ‖q‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖q‖) = ‖q‖ ^ (-(3 / 2 : ℝ)) := by
    have h : (1 / ‖q‖) = ‖q‖ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h, ← Real.rpow_add hqn]; norm_num
  have hrp : ‖q‖ ^ (-(3 / 2 : ℝ)) ≤ κ ^ (-(3 / 2 : ℝ)) * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.mul_rpow hκ0.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hq1 (by norm_num)
  unfold bromwichI
  rw [← hq, norm_mul, norm_mul, norm_mul, norm_pow, hpow]
  have hqn1 : ‖cexp (-(2 * π) / q)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hqq
  calc ‖q‖ ^ (-(1 / 2 : ℝ)) * ‖cexp (2 * π * t * q - 2 * π * S / q)‖ *
        ‖cexp (-(2 * π) / q)‖ ^ n * ‖1 - cexp (-(2 * π * (N : ℂ)) / q)‖
      ≤ ‖q‖ ^ (-(1 / 2 : ℝ)) * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c) * 1 *
          (2 * π * (N : ℝ) / ‖q‖) := by
        gcongr
    _ = (2 * π * N * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c)) *
          (‖q‖ ^ (-(1 / 2 : ℝ)) * (1 / ‖q‖)) := by ring
    _ ≤ (2 * π * N * Real.exp (2 * π * t * c + 2 * π * ‖S‖ / c)) *
          (κ ^ (-(3 / 2 : ℝ)) * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) := by
        rw [hq32]; gcongr
    _ = _ := by ring

lemma integrable_bromwichI {c : ℝ} (hc : 0 < c) (t : ℝ) (S : ℂ) (N n : ℕ) :
    Integrable (bromwichI c t S N n) := by
  obtain ⟨K, -, hK⟩ := norm_bromwichI_le hc t S N
  have : Integrable (fun y : ℝ => K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)).const_mul K
  exact this.mono' (continuous_bromwichI hc t S N n).aestronglyMeasurable
    (Filter.Eventually.of_forall (hK n))

/-- Division form of the normalisation `pi sqrt(2t) (1/(2 pi i)) = X / (2 pi)` used in the Bromwich identities. -/
lemma eq_div_of_mul_inv_two_pi {J D X : ℂ} (hX : X ≠ 0) (h : X * ((2 * π : ℂ)⁻¹ * J) = D) :
    J = 2 * π * D / X := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← h]; field_simp

/-- `int I_n = (2 pi) (C_1(S+n,t) - C_1(S+n+N,t)) / (pi sqrt(2t))` (`bromwich_chiral`). -/
lemma integral_bromwichI {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) (S : ℂ) (N n : ℕ) :
    ∫ y, bromwichI c t S N n y =
      (2 * π : ℂ) * (chiC 1 (S + n) (t : ℂ) - chiC 1 (S + n + N) (t : ℂ)) /
        ((π * Real.sqrt (2 * t) : ℝ) : ℂ) := by
  have h := bromwich_chiral hc (N := (N : ℝ)) (Nat.cast_nonneg N) (S + n) ht
  rw [Complex.ofReal_natCast] at h
  have hX : ((π * Real.sqrt (2 * t) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < π * Real.sqrt (2 * t) := by positivity
    exact_mod_cast this.ne'
  have hpt : ∀ y : ℝ, bromwichI c t S N n y = ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * (S + n) / ((c : ℂ) + y * I)) *
        (1 - cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I))) := by
    intro y
    unfold bromwichI
    set z : ℂ := (c : ℂ) + y * I
    rw [← Complex.exp_nat_mul]
    have : cexp (2 * π * t * z - 2 * π * S / z) * cexp (n * (-(2 * π) / z)) =
        cexp (2 * π * t * z - 2 * π * (S + n) / z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← this]
    ring
  simp only [hpt]
  exact eq_div_of_mul_inv_two_pi hX h

/-- **`isl:eq-H8`, `N`-step form**: the Bromwich representation of the multiplied chiral kernel with the factor
`1 - e^{-2 pi N/z}`, for `c, t > 0`, `N : ℕ`, `S in C` and `sum |m_n| < infinity`,
`pi sqrt(2t) (1/(2 pi i)) int z^{-1/2} e^{2 pi t z - 2 pi S/z} M(q) (1 - e^{-2 pi N/z}) dz
  = sum_n m_n (C_1(S+n,t) - C_1(S+n+N,t))`, with `z = c + i y` (`dz = i dy`), `q = e^{-2 pi/z}`,
`M(q) = sum_n m_n q^n`.  For `N = 1` this is `bromwich_series`.  (The paper's `N >= 1`; `N = 0` holds too.) -/
theorem bromwich_series_N {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (N : ℕ) (m : ℕ → ℂ)
    (hm : Summable fun n => ‖m n‖) (S : ℂ) :
    ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ y : ℝ,
      ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I)))) =
      ∑' n : ℕ, m n * (chiC 1 (S + n) (t : ℂ) - chiC 1 (S + n + N) (t : ℂ)) := by
  obtain ⟨K, hK0, hK⟩ := norm_bromwichI_le hc t S N
  have hpt : ∀ y : ℝ, ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I))) =
      ∑' n : ℕ, m n * bromwichI c t S N n y := by
    intro y
    unfold bromwichI
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    ring
  simp only [hpt]
  have hint : Integrable (fun y : ℝ => K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)).const_mul K
  set C : ℝ := ∫ y : ℝ, K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) with hC
  have hFint : ∀ n, Integrable (fun y => m n * bromwichI c t S N n y) := fun n =>
    (integrable_bromwichI hc t S N n).const_mul (m n)
  have hFsum : Summable fun n => ∫ y, ‖m n * bromwichI c t S N n y‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _)
      (fun n => ?_) (hm.mul_right C)
    calc ∫ y, ‖m n * bromwichI c t S N n y‖ ≤ ∫ y, ‖m n‖ * (K * (1 + ‖y‖) ^ (-(3 / 2 : ℝ))) := by
          refine integral_mono (hFint n).norm (hint.const_mul _) fun y => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hK n y) (norm_nonneg _)
      _ = ‖m n‖ * C := by rw [integral_const_mul]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  simp_rw [integral_const_mul, integral_bromwichI hc ht S N]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hX : ((π * Real.sqrt (2 * t) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < π * Real.sqrt (2 * t) := by positivity
    exact_mod_cast this.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **`isl:eq-H8`**: the case `N = 1` of `bromwich_series_N`, with the factor `1 - e^{-2 pi/z}` and the differences
`C_1(S+n,t) - C_1(S+n+1,t)`.  With `S = 2 a w^2 + k` the right side is `K_1^{(M,k)}(w; 2t)`. -/
theorem bromwich_series {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (m : ℕ → ℂ)
    (hm : Summable fun n => ‖m n‖) (S : ℂ) :
    ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ y : ℝ,
      ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π) / ((c : ℂ) + y * I)))) =
      ∑' n : ℕ, m n * (chiC 1 (S + n) (t : ℂ) - chiC 1 (S + n + 1) (t : ℂ)) := by
  have h := bromwich_series_N hc ht 1 m hm S
  simp only [Nat.cast_one, mul_one] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_series_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_series_N

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_series

end FormalResearch.ModularBootstrap.Spin.SpinZ
