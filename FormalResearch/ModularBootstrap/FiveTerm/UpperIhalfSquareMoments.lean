module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfCompact

/-!
# The first two moments of the Airy-square identity

Differentiating `∫₀^∞ s^{-1/2} Ai(s + 2^{2/3} x) ds = 2^{2/3} π Ai(x)²` once and twice in `x` (dominated convergence,
with the uniform bound `|Ai^{(j)}(t)| ≤ K e^{-t/2}`) gives the undamped values of `K₁` and `J_{3/2}`:
`∫ s^{-1/2} Ai'(s + 2^{2/3}x) = 2π Ai(x) Ai'(x)` and
`∫ s^{1/2} Ai(s + 2^{2/3}x) = (2π / 2^{2/3}) (Ai'(x)² - x Ai(x)²)`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special

private lemma pow_le_exp_scaled (j : ℕ) {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    y ^ j ≤ c ^ j * (j.factorial : ℝ) * Real.exp (y / c) := by
  have hb := Real.pow_div_factorial_le_exp (y / c) (by positivity) j
  have hf : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [div_pow, div_le_iff₀ hf, div_le_iff₀ (by positivity : (0 : ℝ) < c ^ j)] at hb
  linarith only [hb]

/-- A uniform exponential bound for `Ai^{(j)}` on the whole line. -/
lemma airyD_abs_le_exp_half (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |airyD j t| ≤ K * Real.exp (-(1 / 2) * t) := by
  obtain ⟨C1, hC1, h1⟩ := abs_airyD_le j
  obtain ⟨C2, hC2, h2⟩ := abs_airyD_le_poly j
  refine ⟨max (C1 * (6 ^ j * (j.factorial : ℝ) * Real.exp (1 / 6)))
      (C2 * (2 ^ j * (j.factorial : ℝ) * Real.exp (1 / 2))), by positivity, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · have hpow := pow_le_exp_scaled j (by norm_num : (0 : ℝ) < 6) (by positivity : 0 ≤ 1 + |t|)
    rw [abs_of_nonneg ht] at hpow
    calc |airyD j t| ≤ C1 * (1 + t) ^ j * Real.exp (-(2 / 3) * t) := h1 t |>.trans_eq (by rw [abs_of_nonneg ht])
      _ ≤ C1 * (6 ^ j * (j.factorial : ℝ) * Real.exp ((1 + t) / 6)) * Real.exp (-(2 / 3) * t) := by
          gcongr
      _ = (C1 * (6 ^ j * (j.factorial : ℝ) * Real.exp (1 / 6))) * Real.exp (-(1 / 2) * t) := by
          have : Real.exp ((1 + t) / 6) * Real.exp (-(2 / 3) * t) =
              Real.exp (1 / 6) * Real.exp (-(1 / 2) * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc C1 * (6 ^ j * (j.factorial : ℝ) * Real.exp ((1 + t) / 6)) * Real.exp (-(2 / 3) * t)
              = C1 * (6 ^ j * (j.factorial : ℝ)) * (Real.exp ((1 + t) / 6) * Real.exp (-(2 / 3) * t)) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hpow := pow_le_exp_scaled j (by norm_num : (0 : ℝ) < 2) (by positivity : 0 ≤ 1 + |t|)
    rw [abs_of_nonpos ht] at hpow
    calc |airyD j t| ≤ C2 * (1 + |t|) ^ j := h2 t
      _ ≤ C2 * (2 ^ j * (j.factorial : ℝ) * Real.exp ((1 + -t) / 2)) := by
          rw [abs_of_nonpos ht]
          gcongr
      _ = (C2 * (2 ^ j * (j.factorial : ℝ) * Real.exp (1 / 2))) * Real.exp (-(1 / 2) * t) := by
          have : Real.exp ((1 + -t) / 2) = Real.exp (1 / 2) * Real.exp (-(1 / 2) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Differentiation of `x ↦ ∫₀^∞ s^{-1/2} f(s + 2^{2/3} x) ds` for `f` with `f, f'` bounded by `K e^{-t/2}`. -/
lemma hasDerivAt_integral_rpow_neg_half_shift {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hfc' : Continuous f') {K : ℝ} (hK : 0 ≤ K) (hbf : ∀ t, |f t| ≤ K * Real.exp (-(1 / 2) * t))
    (hbf' : ∀ t, |f' t| ≤ K * Real.exp (-(1 / 2) * t)) (x : ℝ) :
    HasDerivAt (fun x => ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * f (s + 2 ^ (2 / 3 : ℝ) * x))
      (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * (2 ^ (2 / 3 : ℝ) * f' (s + 2 ^ (2 / 3 : ℝ) * x))) x := by
  set k : ℝ := 2 ^ (2 / 3 : ℝ) with hk
  have hk0 : 0 < k := by positivity
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hint := integrableOn_airyLaplaceWeight (p := -(1 / 2)) (τ := 1 / 2) (by norm_num) (by norm_num)
  have hmeas : ∀ x' : ℝ, Measurable (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * f (s + k * x')) := fun x' =>
    (measurable_id.pow_const _).mul (hfc.measurable.comp (measurable_id.add_const _))
  have hmeas' : ∀ x' : ℝ, Measurable (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * (k * f' (s + k * x'))) := fun x' =>
    (measurable_id.pow_const _).mul (measurable_const.mul (hfc'.measurable.comp (measurable_id.add_const _)))
  have hexp : ∀ s x' : ℝ, Real.exp (-(1 / 2) * (s + k * x')) =
      Real.exp (-(1 / 2 * s)) * Real.exp (-(1 / 2) * (k * x')) := fun s x' => by
    rw [← Real.exp_add]; congr 1; ring
  have h' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x' s => s ^ (-(1 / 2) : ℝ) * f (s + k * x'))
    (F' := fun x' s => s ^ (-(1 / 2) : ℝ) * (k * f' (s + k * x')))
    (bound := fun s => k * K * Real.exp (k * (|x| + 1) / 2) * airyLaplaceWeight (-(1 / 2)) (1 / 2) s)
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' => (hmeas x').aestronglyMeasurable)
    (by
      refine (hint.const_mul (K * Real.exp (-(1 / 2) * (k * x)))).mono' (hmeas x).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
      calc s ^ (-(1 / 2) : ℝ) * |f (s + k * x)|
          ≤ s ^ (-(1 / 2) : ℝ) * (K * Real.exp (-(1 / 2) * (s + k * x))) :=
            mul_le_mul_of_nonneg_left (hbf _) (Real.rpow_nonneg hs0.le _)
        _ = _ := by
          rw [hexp]
          simp only [airyLaplaceWeight]
          ring)
    (hmeas' x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro x' hx'
      have hs0 : 0 < s := hs
      have hx'1 : |x' - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx'
      have hx'2 : -(1 / 2) * (k * x') ≤ k * (|x| + 1) / 2 := by
        have h1 : -x' ≤ |x| + 1 := by
          have h2 := (abs_lt.mp hx'1).1
          have h3 := neg_le_abs x
          linarith only [h2, h3]
        nlinarith only [h1, hk0]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _),
        abs_of_pos hk0]
      calc s ^ (-(1 / 2) : ℝ) * (k * |f' (s + k * x')|)
          ≤ s ^ (-(1 / 2) : ℝ) * (k * (K * Real.exp (-(1 / 2) * (s + k * x')))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbf' _) hk0.le)
              (Real.rpow_nonneg hs0.le _)
        _ = (k * K * Real.exp (-(1 / 2) * (k * x'))) * airyLaplaceWeight (-(1 / 2)) (1 / 2) s := by
          rw [hexp]
          simp only [airyLaplaceWeight]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (airyLaplaceWeight_nonneg _ _ hs0.le)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx'2) (by positivity)
          )
    (hint.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro x' _
      have hd := ((hf (s + k * x')).comp x' (((hasDerivAt_id' x').const_mul k).const_add s))
      have := hd.const_mul (s ^ (-(1 / 2) : ℝ))
      refine this.congr_deriv ?_
      simp only [mul_one]
      ring)
  exact h'.2

private lemma kk_cube : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma airyD_two_eq (t : ℝ) : airyD 2 t = t * airyAi t := by
  have h1 := hasDerivAt_airyD 1 t
  rw [airyD_one] at h1
  exact h1.unique (hasDerivAt_airyAi' t)

/-- **`K₁` at `τ = 0`.** -/
theorem integral_rpow_neg_half_airyAi' (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * airyAi' (s + 2 ^ (2 / 3 : ℝ) * x)) =
      2 * π * airyAi x * airyAi' x := by
  obtain ⟨K0, hK0, hb0⟩ := airyD_abs_le_exp_half 0
  obtain ⟨K1, hK1, hb1⟩ := airyD_abs_le_exp_half 1
  set k : ℝ := 2 ^ (2 / 3 : ℝ) with hk
  have hk0 : 0 < k := by positivity
  have hcont' : Continuous airyAi' := by
    rw [← airyD_one]; exact continuous_airyD 1
  have h := hasDerivAt_integral_rpow_neg_half_shift (f := airyAi) (f' := airyAi') hasDerivAt_airyAi
    hcont' (K := max K0 K1) (le_max_of_le_left hK0)
    (fun t => by
      have := hb0 t
      rw [airyD_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    (fun t => by
      have := hb1 t
      rw [airyD_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)) x
  have hfun : (fun x => ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * airyAi (s + k * x)) =
      fun x => k * π * airyAi x ^ 2 := funext integral_rpow_neg_half_airyAi
  rw [hfun] at h
  have h2 : HasDerivAt (fun x => k * π * airyAi x ^ 2) (k * π * (2 * airyAi x * airyAi' x)) x := by
    have := ((hasDerivAt_airyAi x).pow 2).const_mul (k * π)
    refine this.congr_deriv ?_
    simp
  have h3 := h.unique h2
  have h4 : (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * (k * airyAi' (s + k * x))) =
      k * ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * airyAi' (s + k * x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    ring
  rw [h4] at h3
  have := mul_left_cancel₀ hk0.ne' (h3.trans (by ring : k * π * (2 * airyAi x * airyAi' x) =
    k * (2 * π * airyAi x * airyAi' x)))
  exact this

private lemma rpow_neg_half_mul_self {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2) : ℝ) * s = s ^ (1 / 2 : ℝ) := by
  have := Real.rpow_add hs (-(1 / 2)) 1
  rw [Real.rpow_one] at this
  rw [← this]
  norm_num

/-- **`J_{3/2}` at `τ = 0`.** -/
theorem integral_rpow_half_airyAi (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * airyAi (s + 2 ^ (2 / 3 : ℝ) * x)) =
      (2 * π / 2 ^ (2 / 3 : ℝ)) * (airyAi' x ^ 2 - x * airyAi x ^ 2) := by
  obtain ⟨K1, hK1, hb1⟩ := airyD_abs_le_exp_half 1
  obtain ⟨K2, hK2, hb2⟩ := airyD_abs_le_exp_half 2
  set k : ℝ := 2 ^ (2 / 3 : ℝ) with hk
  have hk0 : 0 < k := by positivity
  have hcont : Continuous airyAi := continuous_airyAi
  have hcont' : Continuous (fun t : ℝ => t * airyAi t) := continuous_id.mul hcont
  have h := hasDerivAt_integral_rpow_neg_half_shift (f := airyAi') (f' := fun t => t * airyAi t)
    hasDerivAt_airyAi' hcont' (K := max K1 K2) (le_max_of_le_left hK1)
    (fun t => by
      have := hb1 t
      rw [airyD_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    (fun t => by
      have := hb2 t
      rw [airyD_two_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)) x
  have hfun : (fun x => ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * airyAi' (s + k * x)) =
      fun x => 2 * π * airyAi x * airyAi' x := funext integral_rpow_neg_half_airyAi'
  rw [hfun] at h
  have h2 : HasDerivAt (fun x => 2 * π * airyAi x * airyAi' x)
      (2 * π * (airyAi' x * airyAi' x + airyAi x * (x * airyAi x))) x := by
    have := ((hasDerivAt_airyAi x).const_mul (2 * π)).mul (hasDerivAt_airyAi' x)
    refine this.congr_deriv ?_
    ring
  have h3 := h.unique h2
  -- split the moment
  have hI0 : IntegrableOn (fun s => s ^ (-(1 / 2) : ℝ) * airyAi (s + k * x)) (Ioi 0) := by
    have := integrableOn_airyLaplaceWeight_mul_airyAi (p := -(1 / 2)) (τ := 0) (by norm_num)
      (by norm_num) (-(k * x))
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [airyLaplaceWeight, zero_mul, neg_zero, Real.exp_zero, mul_one]
    ring_nf
  have hI1 : IntegrableOn (fun s => s ^ (1 / 2 : ℝ) * airyAi (s + k * x)) (Ioi 0) := by
    have := integrableOn_airyLaplaceWeight_mul_airyAi (p := 1 / 2) (τ := 0) (by norm_num)
      (by norm_num) (-(k * x))
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [airyLaplaceWeight, zero_mul, neg_zero, Real.exp_zero, mul_one]
    ring_nf
  have hsplit : (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * (k * ((s + k * x) * airyAi (s + k * x)))) =
      k * (∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * airyAi (s + k * x)) +
        k * (k * x) * ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * airyAi (s + k * x) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add (hI1.const_mul k) (hI0.const_mul (k * (k * x)))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs0 : 0 < s := hs
    have := rpow_neg_half_mul_self hs0
    rw [show s ^ (-(1 / 2) : ℝ) * (k * ((s + k * x) * airyAi (s + k * x))) =
      k * (s ^ (-(1 / 2) : ℝ) * s) * airyAi (s + k * x) +
        k * (k * x) * (s ^ (-(1 / 2) : ℝ) * airyAi (s + k * x)) by ring, this]
    ring
  rw [hsplit, integral_rpow_neg_half_airyAi] at h3
  have hk3 := kk_cube
  have hkk : k * k * k = 4 := by rw [← hk3]; ring
  -- solve for the moment
  have hJ : k * (∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * airyAi (s + k * x)) =
      2 * π * (airyAi' x ^ 2 - x * airyAi x ^ 2) := by
    have e : k * (k * x) * (k * π * airyAi x ^ 2) = 4 * π * x * airyAi x ^ 2 := by
      calc _ = (k * k * k) * (π * x * airyAi x ^ 2) := by ring
        _ = _ := by rw [hkk]; ring
    nlinarith only [h3, e]
  rw [div_mul_eq_mul_div, eq_div_iff hk0.ne']
  linarith only [hJ]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.integral_rpow_neg_half_airyAi'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_rpow_neg_half_airyAi'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.integral_rpow_half_airyAi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_rpow_half_airyAi

end FormalResearch.ModularBootstrap.FiveTerm
