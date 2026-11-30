module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpOscIbp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpVdc

/-!
# S7 (saddle regime): the normalised half-line oscillatory integral

C11 (2), `cts:regI-vdC`, remainders.  **Proved.**  For `μ ≥ 2`, `T ≥ 5/4` and an amplitude `g` on `[0,T]` with `‖g(t)‖ ≤ K t^{-1/2}`, `‖g'(t)‖ ≤ K t^{-3/2}`:
`‖∫_0^T g(t) e^{iμ(t³/3 - t)} dt‖ ≤ 60 K/√μ` (`osc_half`).  Pieces: `[0,1/μ]` trivially, `[1/μ,1/2]` and `[5/4,T]` by one integration by parts (`ibp_bound`, `|Φ'| ≥ 3/4`, resp. `≥ 9t²/25`),
and the stationary zone `[1/2,5/4]` by van der Corput (`vdC_cubic`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

lemma rpow_neg_one_half_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx]; congr 1; ring

lemma cubE_real_eq (lam ah x : ℝ) :
    cubE lam ah (x : ℂ) = Complex.exp (Complex.I * (lam : ℂ) * ((ah * x + x ^ 3 / 3 : ℝ) : ℂ)) := by
  unfold cubE; push_cast; rfl

/-- Piece `[0, b]`: trivial bound. -/
lemma osc_p1 {b K : ℝ} (hb : 0 < b) {g : ℝ → ℂ} {lam ah : ℝ}
    (hgb : ∀ t ∈ Ioc 0 b, ‖g t‖ ≤ K * t ^ (-(1 : ℝ) / 2)) :
    ‖∫ t in (0 : ℝ)..b, g t * cubE lam ah (t : ℂ)‖ ≤ 2 * K * Real.sqrt b := by
  have hrp : IntervalIntegrable (fun t : ℝ => K * t ^ (-(1 : ℝ) / 2)) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K
  refine (intervalIntegral.norm_integral_le_of_norm_le hb.le (Eventually.of_forall fun t ht => ?_) hrp).trans ?_
  · rw [norm_mul, norm_cubE_real, mul_one]; exact hgb t ht
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have e : (-(1 : ℝ) / 2 + 1) = 1 / 2 := by norm_num
    rw [e, Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
    apply le_of_eq; ring


lemma rpow_half_le_two {t : ℝ} (ht : 1 / 2 ≤ t) : t ^ (-(1 : ℝ) / 2) ≤ 2 := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  calc t ^ (-(1 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos h0 ht (by norm_num)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

lemma rpow_three_half_le_four {t : ℝ} (ht : 1 / 2 ≤ t) : t ^ (-(3 : ℝ) / 2) ≤ 4 := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  calc t ^ (-(3 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos h0 ht (by norm_num)
    _ = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 4 := by norm_num

/-- Piece `[1/μ, 1/2]`: one integration by parts, `|Φ'| ≥ 3/4`. -/
lemma osc_p2 {μ K : ℝ} (hμ : 2 ≤ μ) (hK : 0 ≤ K) {g g1 : ℝ → ℂ}
    (hgd : ∀ t ∈ Icc (1 / μ) (1 / 2), HasDerivAt g (g1 t) t) (hg1c : ContinuousOn g1 (Icc (1 / μ) (1 / 2)))
    (hgb : ∀ t ∈ Icc (1 / μ) (1 / 2), ‖g t‖ ≤ K * t ^ (-(1 : ℝ) / 2))
    (hg1b : ∀ t ∈ Icc (1 / μ) (1 / 2), ‖g1 t‖ ≤ K * t ^ (-(3 : ℝ) / 2)) :
    ‖∫ t in (1 / μ)..(1 / 2), g t * cubE μ (-1) (t : ℂ)‖ ≤ 9 * K / Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith only [hμ]
  have hab : 1 / μ ≤ 1 / 2 := by rw [div_le_div_iff₀ hμ0 (by norm_num)]; linarith only [hμ]
  have ha0 : 0 < 1 / μ := by positivity
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
  have hsq2 : 1 ≤ Real.sqrt μ := by rw [Real.one_le_sqrt]; linarith only [hμ]
  have hφ : ∀ t ∈ Icc (1 / μ) (1 / 2), t ^ 2 + (-1 : ℝ) ≠ 0 := by
    intro t ht; have := ht.2; nlinarith only [this, ht.1, ha0]
  have hlb : ∀ t ∈ Icc (1 / μ) (1 / 2), 3 / 4 ≤ |t ^ 2 + (-1 : ℝ)| := by
    intro t ht
    have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht.2, ht.1, ha0]
    rw [abs_of_neg (by linarith only [h2])]; linarith only [h2]
  set w : ℝ → ℝ := fun t => 4 / 3 * K * t ^ (-(3 : ℝ) / 2) + 32 / 9 * K * t ^ ((1 : ℝ) / 2) with hw
  have hzero : (0 : ℝ) ∉ [[1 / μ, 1 / 2]] := by
    rw [uIcc_of_le hab]; intro h; exact absurd h.1 (not_le.mpr ha0)
  have hwi : IntervalIntegrable w volume (1 / μ) (1 / 2) := by
    refine IntervalIntegrable.add ?_ ?_
    · exact (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _
    · exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hwb : ∀ t ∈ Icc (1 / μ) (1 / 2), ‖(g1 t * ((t ^ 2 + (-1 : ℝ) : ℝ) : ℂ) - g t * (2 * (t : ℂ))) /
      ((t ^ 2 + (-1 : ℝ) : ℝ) : ℂ) ^ 2‖ ≤ w t := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    have hp := hlb t ht
    set p : ℝ := t ^ 2 + (-1 : ℝ) with hpdef
    have hp0 : 0 < |p| := lt_of_lt_of_le (by norm_num) hp
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    have hn : ‖g1 t * (p : ℂ) - g t * (2 * (t : ℂ))‖ ≤ ‖g1 t‖ * |p| + ‖g t‖ * (2 * t) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        simp
    have e1 : t ^ (-(1 : ℝ) / 2) * t = t ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
    have h1 := hg1b t ht
    have h2 := hgb t ht
    -- (4/3) K t^{-3/2} |p|^2 + (32/9) K t^{1/2} |p|^2 ≥ ...
    have hX : 0 ≤ t ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    have hY : 0 ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    have hZ : 0 ≤ t ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    have hq : 3 / 4 * |p| ≤ |p| ^ 2 := by nlinarith only [hp]
    calc ‖g1 t * (p : ℂ) - g t * (2 * (t : ℂ))‖ ≤ ‖g1 t‖ * |p| + ‖g t‖ * (2 * t) := hn
      _ ≤ K * t ^ (-(3 : ℝ) / 2) * |p| + K * t ^ (-(1 : ℝ) / 2) * (2 * t) := by
          gcongr
      _ = K * t ^ (-(3 : ℝ) / 2) * |p| + 2 * K * t ^ ((1 : ℝ) / 2) := by rw [← e1]; ring
      _ ≤ (4 / 3 * K * t ^ (-(3 : ℝ) / 2) + 32 / 9 * K * t ^ ((1 : ℝ) / 2)) * |p| ^ 2 := by
          have hA : K * t ^ (-(3 : ℝ) / 2) * |p| ≤ 4 / 3 * K * t ^ (-(3 : ℝ) / 2) * |p| ^ 2 := by
            have : 0 ≤ K * t ^ (-(3 : ℝ) / 2) := mul_nonneg hK hX
            nlinarith only [mul_le_mul_of_nonneg_left hq this]
          have hB : 2 * K * t ^ ((1 : ℝ) / 2) ≤ 32 / 9 * K * t ^ ((1 : ℝ) / 2) * |p| ^ 2 := by
            have : 0 ≤ K * t ^ ((1 : ℝ) / 2) := mul_nonneg hK hY
            have h916 : 9 / 16 ≤ |p| ^ 2 := by nlinarith only [hp]
            nlinarith only [mul_le_mul_of_nonneg_left h916 this]
          nlinarith only [hA, hB]
  have hmain := ibp_bound (a := 1 / μ) (b := 1 / 2) (lam := μ) (ah := -1) hμ0 hab hgd hg1c hφ hwi hwb
  refine hmain.trans ?_
  -- evaluate
  have hsq14 : (14 : ℝ) / 10 ≤ Real.sqrt μ := by
    rw [Real.le_sqrt (by norm_num) hμ0.le]; nlinarith only [hμ]
  have hainv : (1 / μ) ^ (-(1 : ℝ) / 2) = Real.sqrt μ := by
    rw [one_div, Real.inv_rpow hμ0.le, rpow_neg_one_half_eq hμ0.le, inv_inv]
  have hI : ∫ t in (1 / μ)..(1 / 2), w t ≤ 8 / 3 * K * Real.sqrt μ + 3 * K := by
    have h1 : ∫ t in (1 / μ)..(1 / 2), t ^ (-(3 : ℝ) / 2) ≤ 2 * Real.sqrt μ := by
      rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
      have e : (-(3 : ℝ) / 2 + 1) = -(1 : ℝ) / 2 := by norm_num
      rw [e, hainv]
      have : 0 ≤ ((1 : ℝ) / 2) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
      rw [div_le_iff_of_neg (by norm_num)]
      nlinarith only [this]
    have h2 : ∫ t in (1 / μ)..(1 / 2), t ^ ((1 : ℝ) / 2) ≤ 2 / 3 := by
      rw [integral_rpow (Or.inl (by norm_num))]
      have e : ((1 : ℝ) / 2 + 1) = 3 / 2 := by norm_num
      rw [e]
      have h3 : ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      have : 0 ≤ (1 / μ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ha0.le _
      rw [div_le_iff₀ (by norm_num)]
      nlinarith only [h3, this]
    simp only [hw]
    rw [intervalIntegral.integral_add ((intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _)
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / 3 * K),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 32 / 9 * K), hK]
  have hbb : ‖g (1 / 2)‖ / |(1 / 2 : ℝ) ^ 2 + (-1 : ℝ)| ≤ 8 / 3 * K := by
    have h0 : (1 / 2 : ℝ) ∈ Icc (1 / μ) (1 / 2) := ⟨hab, le_rfl⟩
    have := hgb _ h0
    have h2 := rpow_half_le_two (le_refl (1 / 2 : ℝ))
    have hp := hlb _ h0
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hp)]
    nlinarith only [this, mul_le_mul_of_nonneg_left h2 hK, mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 8 / 3 * K)]
  have hba : ‖g (1 / μ)‖ / |(1 / μ) ^ 2 + (-1 : ℝ)| ≤ 4 / 3 * K * Real.sqrt μ := by
    have h0 : (1 / μ : ℝ) ∈ Icc (1 / μ) (1 / 2) := ⟨le_rfl, hab⟩
    have := hgb _ h0
    rw [hainv] at this
    have hp := hlb _ h0
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hp)]
    nlinarith only [this, mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 4 / 3 * K * Real.sqrt μ)]
  have hsum : ‖g (1 / 2)‖ / |(1 / 2 : ℝ) ^ 2 + (-1 : ℝ)| + ‖g (1 / μ)‖ / |(1 / μ) ^ 2 + (-1 : ℝ)| +
      ∫ t in (1 / μ)..(1 / 2), w t ≤ 4 * K * Real.sqrt μ + 6 * K := by nlinarith only [hbb, hba, hI, hK]
  calc μ⁻¹ * (‖g (1 / 2)‖ / |(1 / 2 : ℝ) ^ 2 + (-1 : ℝ)| + ‖g (1 / μ)‖ / |(1 / μ) ^ 2 + (-1 : ℝ)| +
        ∫ t in (1 / μ)..(1 / 2), w t) ≤ μ⁻¹ * (4 * K * Real.sqrt μ + 6 * K) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hμ0.le)
    _ ≤ 9 * K / Real.sqrt μ := by
        rw [show μ⁻¹ = (Real.sqrt μ * Real.sqrt μ)⁻¹ by rw [Real.mul_self_sqrt hμ0.le], inv_mul_eq_div,
          div_le_div_iff₀ (mul_pos hsq hsq) hsq]
        nlinarith only [mul_nonneg (mul_nonneg hK hsq.le) (sub_nonneg.2 hsq14), mul_nonneg hK hsq.le]


/-- Stationary zone `[1/2, 5/4]`: van der Corput. -/
lemma osc_p3 {μ K : ℝ} (hμ : 2 ≤ μ) (hK : 0 ≤ K) {g g1 : ℝ → ℂ}
    (hgd : ∀ t ∈ Icc (1 / 2 : ℝ) (5 / 4), HasDerivAt g (g1 t) t)
    (hgb : ∀ t ∈ Icc (1 / 2 : ℝ) (5 / 4), ‖g t‖ ≤ K * t ^ (-(1 : ℝ) / 2))
    (hg1b : ∀ t ∈ Icc (1 / 2 : ℝ) (5 / 4), ‖g1 t‖ ≤ K * t ^ (-(3 : ℝ) / 2)) :
    ‖∫ t in (1 / 2 : ℝ)..(5 / 4), g t * cubE μ (-1) (t : ℂ)‖ ≤ 40 * K / Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith only [hμ]
  have hc : ContinuousOn g (Icc (1 / 2 : ℝ) (5 / 4)) := fun t ht => (hgd t ht).continuousAt.continuousWithinAt
  have hlip : ∀ x ∈ Icc (1 / 2 : ℝ) (5 / 4), ∀ y ∈ Icc (1 / 2 : ℝ) (5 / 4), ‖g x - g y‖ ≤ 4 * K * |x - y| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g1) (C := 4 * K) (s := Icc (1 / 2 : ℝ) (5 / 4))
      (fun t ht => (hgd t ht).hasDerivWithinAt)
      (fun t ht => (hg1b t ht).trans (by
        have := rpow_three_half_le_four ht.1
        nlinarith only [mul_le_mul_of_nonneg_left this hK])) (convex_Icc _ _) hy hx
    rw [Real.norm_eq_abs] at this
    exact this
  have hb : ∀ x ∈ Icc (1 / 2 : ℝ) (5 / 4), ‖g x‖ ≤ 2 * K := fun x hx =>
    (hgb x hx).trans (by nlinarith only [mul_le_mul_of_nonneg_left (rpow_half_le_two hx.1) hK])
  have key := vdC_cubic (a := 1 / 2) (b := 5 / 4) (ah := -1) (lam := μ) (L := 4 * K) (M := 2 * K) (by norm_num)
    (by norm_num) hμ0 (by positivity) hc hlip hb
  simp only [cubE_real_eq]
  refine key.trans ?_
  have e : μ * (2 * (1 / 2 : ℝ)) = μ := by ring
  rw [e]
  apply le_of_eq
  congr 1
  ring

lemma rpow_mul_sq_aux {t : ℝ} (ht : 0 < t) :
    t ^ (-(7 : ℝ) / 2) * t ^ 2 = t ^ (-(3 : ℝ) / 2) ∧ t ^ (-(7 : ℝ) / 2) * t ^ 4 = t ^ ((1 : ℝ) / 2) := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_add ht]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_add ht]; norm_num

/-- Piece `[5/4, T]`: one integration by parts, `Φ' ≥ 9 t²/25`. -/
lemma osc_p4 {μ T K : ℝ} (hμ : 2 ≤ μ) (hT : 5 / 4 ≤ T) (hK : 0 ≤ K) {g g1 : ℝ → ℂ}
    (hgd : ∀ t ∈ Icc (5 / 4 : ℝ) T, HasDerivAt g (g1 t) t) (hg1c : ContinuousOn g1 (Icc (5 / 4 : ℝ) T))
    (hgb : ∀ t ∈ Icc (5 / 4 : ℝ) T, ‖g t‖ ≤ K * t ^ (-(1 : ℝ) / 2))
    (hg1b : ∀ t ∈ Icc (5 / 4 : ℝ) T, ‖g1 t‖ ≤ K * t ^ (-(3 : ℝ) / 2)) :
    ‖∫ t in (5 / 4 : ℝ)..T, g t * cubE μ (-1) (t : ℂ)‖ ≤ 9 * K / Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith only [hμ]
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
  have hsq14 : (14 : ℝ) / 10 ≤ Real.sqrt μ := by
    rw [Real.le_sqrt (by norm_num) hμ0.le]; nlinarith only [hμ]
  have hab : (5 / 4 : ℝ) ≤ T := hT
  have hlb : ∀ t ∈ Icc (5 / 4 : ℝ) T, 9 / 25 * t ^ 2 ≤ |t ^ 2 + (-1 : ℝ)| := by
    intro t ht
    have : 0 < t ^ 2 + (-1 : ℝ) := by nlinarith only [ht.1]
    rw [abs_of_pos this]; nlinarith only [ht.1]
  have hφ : ∀ t ∈ Icc (5 / 4 : ℝ) T, t ^ 2 + (-1 : ℝ) ≠ 0 := by
    intro t ht; have := hlb t ht; have h2 : 0 < 9 / 25 * t ^ 2 := by nlinarith only [ht.1]
    intro h0; rw [h0, abs_zero] at this; linarith only [this, h2]
  have hzero : (0 : ℝ) ∉ [[(5 / 4 : ℝ), T]] := by
    rw [uIcc_of_le hab]; intro h; have := h.1; linarith only [this]
  set w : ℝ → ℝ := fun t => 19 * K * t ^ (-(7 : ℝ) / 2) with hw
  have hwi : IntervalIntegrable w volume (5 / 4) T :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _
  have hwb : ∀ t ∈ Icc (5 / 4 : ℝ) T, ‖(g1 t * ((t ^ 2 + (-1 : ℝ) : ℝ) : ℂ) - g t * (2 * (t : ℂ))) /
      ((t ^ 2 + (-1 : ℝ) : ℝ) : ℂ) ^ 2‖ ≤ w t := by
    intro t ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have hp := hlb t ht
    set p : ℝ := t ^ 2 + (-1 : ℝ) with hpdef
    have ht2 : 0 < t ^ 2 := by positivity
    have hp0 : 0 < |p| := lt_of_lt_of_le (by positivity) hp
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    have hn : ‖g1 t * (p : ℂ) - g t * (2 * (t : ℂ))‖ ≤ ‖g1 t‖ * |p| + ‖g t‖ * (2 * t) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        simp
    obtain ⟨hA, hB⟩ := rpow_mul_sq_aux ht0
    have e1 : t ^ (-(1 : ℝ) / 2) * t = t ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
    have h1 := hg1b t ht
    have h2 := hgb t ht
    have hX : 0 ≤ t ^ (-(7 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    have hq : 9 / 25 * t ^ 2 * |p| ≤ |p| ^ 2 := by nlinarith only [hp, hp0]
    have hq2 : 81 / 625 * t ^ 4 ≤ |p| ^ 2 := by nlinarith only [hp, ht2]
    calc ‖g1 t * (p : ℂ) - g t * (2 * (t : ℂ))‖ ≤ ‖g1 t‖ * |p| + ‖g t‖ * (2 * t) := hn
      _ ≤ K * t ^ (-(3 : ℝ) / 2) * |p| + K * t ^ (-(1 : ℝ) / 2) * (2 * t) := by gcongr
      _ = K * (t ^ (-(7 : ℝ) / 2) * t ^ 2) * |p| + 2 * K * (t ^ (-(7 : ℝ) / 2) * t ^ 4) := by
          rw [hA, hB, ← e1]; ring
      _ ≤ (19 * K * t ^ (-(7 : ℝ) / 2)) * |p| ^ 2 := by
          have hKX : 0 ≤ K * t ^ (-(7 : ℝ) / 2) := mul_nonneg hK hX
          have c1 : K * (t ^ (-(7 : ℝ) / 2) * t ^ 2) * |p| ≤ 25 / 9 * K * t ^ (-(7 : ℝ) / 2) * |p| ^ 2 := by
            nlinarith only [mul_le_mul_of_nonneg_left hq hKX]
          have c2 : 2 * K * (t ^ (-(7 : ℝ) / 2) * t ^ 4) ≤ 1250 / 81 * K * t ^ (-(7 : ℝ) / 2) * |p| ^ 2 := by
            nlinarith only [mul_le_mul_of_nonneg_left hq2 hKX]
          nlinarith only [c1, c2, hKX]
  have hmain := ibp_bound (a := 5 / 4) (b := T) (lam := μ) (ah := -1) hμ0 hab hgd hg1c hφ hwi hwb
  refine hmain.trans ?_
  have hI : ∫ t in (5 / 4 : ℝ)..T, w t ≤ 8 * K := by
    simp only [hw]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    have e : (-(7 : ℝ) / 2 + 1) = -(5 : ℝ) / 2 := by norm_num
    rw [e]
    have h1 : ((5 : ℝ) / 4) ^ (-(5 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h2 : 0 ≤ T ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg (by linarith only [hT]) _
    have h3 : (T ^ (-(5 : ℝ) / 2) - (5 / 4 : ℝ) ^ (-(5 : ℝ) / 2)) / (-(5 : ℝ) / 2) ≤ 2 / 5 := by
      rw [div_le_iff_of_neg (by norm_num)]; nlinarith only [h1, h2]
    nlinarith only [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 19 * K), hK]
  have hbT : ‖g T‖ / |T ^ 2 + (-1 : ℝ)| ≤ 16 / 9 * K := by
    have h0 : T ∈ Icc (5 / 4 : ℝ) T := ⟨hab, le_rfl⟩
    have := hgb _ h0
    have hT1 : T ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hT]) (by norm_num)
    have hp := hlb _ h0
    have hpp : 9 / 16 ≤ |T ^ 2 + (-1 : ℝ)| := by
      rw [abs_of_pos (by nlinarith only [hT])]; nlinarith only [hT]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hpp)]
    nlinarith only [this, mul_le_mul_of_nonneg_left hT1 hK, mul_le_mul_of_nonneg_left hpp (by positivity : (0 : ℝ) ≤ 16 / 9 * K)]
  have hba : ‖g (5 / 4)‖ / |(5 / 4 : ℝ) ^ 2 + (-1 : ℝ)| ≤ 16 / 9 * K := by
    have h0 : (5 / 4 : ℝ) ∈ Icc (5 / 4 : ℝ) T := ⟨le_rfl, hab⟩
    have := hgb _ h0
    have hT1 : (5 / 4 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hpp : 9 / 16 ≤ |(5 / 4 : ℝ) ^ 2 + (-1 : ℝ)| := by
      rw [abs_of_pos (by norm_num)]; norm_num
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hpp)]
    nlinarith only [this, mul_le_mul_of_nonneg_left hT1 hK, mul_le_mul_of_nonneg_left hpp (by positivity : (0 : ℝ) ≤ 16 / 9 * K)]
  have hsum : ‖g T‖ / |T ^ 2 + (-1 : ℝ)| + ‖g (5 / 4)‖ / |(5 / 4 : ℝ) ^ 2 + (-1 : ℝ)| + ∫ t in (5 / 4 : ℝ)..T, w t ≤ 12 * K := by
    nlinarith only [hbT, hba, hI, hK]
  calc μ⁻¹ * (‖g T‖ / |T ^ 2 + (-1 : ℝ)| + ‖g (5 / 4)‖ / |(5 / 4 : ℝ) ^ 2 + (-1 : ℝ)| + ∫ t in (5 / 4 : ℝ)..T, w t)
      ≤ μ⁻¹ * (12 * K) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hμ0.le)
    _ ≤ 9 * K / Real.sqrt μ := by
        rw [show μ⁻¹ = (Real.sqrt μ * Real.sqrt μ)⁻¹ by rw [Real.mul_self_sqrt hμ0.le], inv_mul_eq_div,
          div_le_div_iff₀ (mul_pos hsq hsq) hsq]
        nlinarith only [mul_nonneg (mul_nonneg hK hsq.le) (sub_nonneg.2 hsq14), mul_nonneg hK hsq.le]


/-- **The normalised half-line bound.**  Class: proved. -/
theorem osc_half {μ T K : ℝ} (hμ : 2 ≤ μ) (hT : 5 / 4 ≤ T) (hK : 0 ≤ K) {g g1 : ℝ → ℂ}
    (hgc : ContinuousOn g (Icc 0 T)) (hgd : ∀ t ∈ Ioc 0 T, HasDerivAt g (g1 t) t)
    (hg1c : ContinuousOn g1 (Ioc 0 T))
    (hgb : ∀ t ∈ Ioc 0 T, ‖g t‖ ≤ K * t ^ (-(1 : ℝ) / 2))
    (hg1b : ∀ t ∈ Ioc 0 T, ‖g1 t‖ ≤ K * t ^ (-(3 : ℝ) / 2)) :
    ‖∫ t in (0 : ℝ)..T, g t * cubE μ (-1) (t : ℂ)‖ ≤ 60 * K / Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith only [hμ]
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
  have ha0 : 0 < 1 / μ := by positivity
  have h12 : 1 / μ ≤ 1 / 2 := by rw [div_le_div_iff₀ hμ0 (by norm_num)]; linarith only [hμ]
  have h54 : (1 / 2 : ℝ) ≤ 5 / 4 := by norm_num
  have hEc : Continuous fun t : ℝ => cubE μ (-1) (t : ℂ) := (continuous_cubE μ (-1)).comp Complex.continuous_ofReal
  have hgEc : ContinuousOn (fun t : ℝ => g t * cubE μ (-1) (t : ℂ)) (Icc 0 T) := hgc.mul hEc.continuousOn
  have hii : ∀ x y : ℝ, x ∈ Icc 0 T → y ∈ Icc 0 T →
      IntervalIntegrable (fun t : ℝ => g t * cubE μ (-1) (t : ℂ)) volume x y := by
    intro x y hx hy
    exact (hgEc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith only [hT]⟩
  have m1 : 1 / μ ∈ Icc 0 T := ⟨ha0.le, by linarith only [h12, hT]⟩
  have m2 : (1 / 2 : ℝ) ∈ Icc 0 T := ⟨by norm_num, by linarith only [hT]⟩
  have m3 : (5 / 4 : ℝ) ∈ Icc 0 T := ⟨by norm_num, hT⟩
  have mT : T ∈ Icc 0 T := ⟨by linarith only [hT], le_rfl⟩
  have hsplit : ∫ t in (0 : ℝ)..T, g t * cubE μ (-1) (t : ℂ) =
      (∫ t in (0 : ℝ)..(1 / μ), g t * cubE μ (-1) (t : ℂ)) + (∫ t in (1 / μ)..(1 / 2), g t * cubE μ (-1) (t : ℂ)) +
      (∫ t in (1 / 2 : ℝ)..(5 / 4), g t * cubE μ (-1) (t : ℂ)) + ∫ t in (5 / 4 : ℝ)..T, g t * cubE μ (-1) (t : ℂ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _ m0 m1) (hii _ _ m1 m2),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _ m0 m2) (hii _ _ m2 m3),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _ m0 m3) (hii _ _ m3 mT)]
  have hI1 : ∀ t ∈ Ioc 0 (1 / μ), t ∈ Ioc 0 T := fun t ht => ⟨ht.1, ht.2.trans m1.2⟩
  have P1 := osc_p1 (lam := μ) (ah := -1) (b := 1 / μ) (K := K) ha0 (g := g)
    (fun t ht => hgb t ⟨ht.1, ht.2.trans m1.2⟩)
  have sq1 : Real.sqrt (1 / μ) = (Real.sqrt μ)⁻¹ := by rw [one_div, Real.sqrt_inv]
  rw [sq1] at P1
  have P2 := osc_p2 hμ hK (g := g) (g1 := g1) (fun t ht => hgd t ⟨ha0.trans_le ht.1, ht.2.trans (m2.2)⟩)
    (hg1c.mono fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans m2.2⟩)
    (fun t ht => hgb t ⟨ha0.trans_le ht.1, ht.2.trans m2.2⟩) (fun t ht => hg1b t ⟨ha0.trans_le ht.1, ht.2.trans m2.2⟩)
  have P3 := osc_p3 hμ hK (g := g) (g1 := g1) (fun t ht => hgd t ⟨by linarith only [ht.1], ht.2.trans m3.2⟩)
    (fun t ht => hgb t ⟨by linarith only [ht.1], ht.2.trans m3.2⟩) (fun t ht => hg1b t ⟨by linarith only [ht.1], ht.2.trans m3.2⟩)
  have P4 := osc_p4 hμ hT hK (g := g) (g1 := g1) (fun t ht => hgd t ⟨by linarith only [ht.1], ht.2⟩)
    (hg1c.mono fun t ht => ⟨by linarith only [ht.1], ht.2⟩)
    (fun t ht => hgb t ⟨by linarith only [ht.1], ht.2⟩) (fun t ht => hg1b t ⟨by linarith only [ht.1], ht.2⟩)
  rw [hsplit]
  calc _ ≤ ‖∫ t in (0 : ℝ)..(1 / μ), g t * cubE μ (-1) (t : ℂ)‖ + ‖∫ t in (1 / μ)..(1 / 2), g t * cubE μ (-1) (t : ℂ)‖ +
        ‖∫ t in (1 / 2 : ℝ)..(5 / 4), g t * cubE μ (-1) (t : ℂ)‖ + ‖∫ t in (5 / 4 : ℝ)..T, g t * cubE μ (-1) (t : ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 2 * K * (Real.sqrt μ)⁻¹ + 9 * K / Real.sqrt μ + 40 * K / Real.sqrt μ + 9 * K / Real.sqrt μ := by
        gcongr
    _ = 60 * K / Real.sqrt μ := by field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.osc_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms osc_half

end

end FormalResearch.ModularBootstrap.FiveTerm
