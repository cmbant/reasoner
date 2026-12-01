module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ShiftCalc

/-!
# FIVE-U package E6, S5: the shifted logarithm

If `P(a) = p_a - x` and `Q(a) = q_a - x` differ by at most `e·m(a)` and both are bounded below by
`κ m(a) min(|a - ã|, ρ₀)` (resp. `ã'`), where `ã, ã'` are their zeros, then
`∫_{a₀}^{a₁} |log|P| - log|Q|| da` is `O((e/κ)(log(L κ/e) + log(1/(κ m₀))))`, `L = a₁ - a₀`, `m ≥ m₀`
(`log_shift`).  Away from the zeros `|log|P| - log|Q|| ≤ 2e m/|P|` (`log_abs_sub_le`), a harmonic tail; on the
window of radius `3e/κ` around the zeros we bound the two logarithms separately.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma log_abs_sub_le {P Q d : ℝ} (hd : |P - Q| ≤ d) (hP : 2 * d ≤ |P|) (hd0 : 0 < d) :
    |Real.log (|P|) - Real.log (|Q|)| ≤ 2 * d / |P| := by
  have hP0 : 0 < |P| := by linarith
  have hQ : |P| / 2 ≤ |Q| := by
    have : |P| - |Q| ≤ |P - Q| := abs_sub_abs_le_abs_sub P Q
    linarith
  have hQ0 : 0 < |Q| := by linarith
  have hPQ : |P| - |Q| ≤ d := (abs_sub_abs_le_abs_sub P Q).trans hd
  have hQP : |Q| - |P| ≤ d := (abs_sub_abs_le_abs_sub Q P).trans (by rwa [abs_sub_comm] at hd)
  have h1 : Real.log (|P|) - Real.log (|Q|) ≤ 2 * d / |P| := by
    rw [← Real.log_div hP0.ne' hQ0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hP0 hQ0)).trans ?_
    rw [div_sub_one hQ0.ne', div_le_div_iff₀ hQ0 hP0]
    nlinarith only [hPQ, hQ, hP0, hd0]
  have h2 : Real.log (|Q|) - Real.log (|P|) ≤ 2 * d / |P| := by
    rw [← Real.log_div hQ0.ne' hP0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hQ0 hP0)).trans ?_
    rw [div_sub_one hP0.ne', div_le_div_iff₀ hP0 hP0]
    nlinarith only [hQP, hP0, hd0]
  rw [abs_le]; constructor <;> linarith

/-- Pointwise bound at a point with `|P| < 2 e m`: both logs are small-argument logs. -/
lemma log_abs_small {P m κ m0 ã a : ℝ} (hκ : 0 < κ) (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hP : κ * m * |a - ã| ≤ |P|) (hlt : |P| < 1) (hroot : a = ã → P = 0) :
    |Real.log (|P|)| ≤ |Real.log (κ * m0)| + |Real.log (|a - ã|)| := by
  by_cases h0 : P = 0
  · simp only [h0, abs_zero, Real.log_zero]
    positivity
  have hP0 : 0 < |P| := abs_pos.mpr h0
  have haã : a ≠ ã := fun h => h0 (hroot h)
  have hd : 0 < |a - ã| := abs_pos.mpr (sub_ne_zero.mpr haã)
  have hmp : 0 < m := lt_of_lt_of_le hm0 hm
  rw [abs_of_neg (Real.log_neg hP0 hlt)]
  have h1 : Real.log (κ * m * |a - ã|) ≤ Real.log (|P|) := Real.log_le_log (by positivity) hP
  rw [Real.log_mul (by positivity) hd.ne', Real.log_mul hκ.ne' hmp.ne'] at h1
  have h2 : Real.log m0 ≤ Real.log m := Real.log_le_log hm0 hm
  have h3 := neg_abs_le (Real.log (κ * m0))
  rw [Real.log_mul hκ.ne' hm0.ne'] at h3 ⊢
  have h4 := neg_abs_le (Real.log (|a - ã|))
  linarith [le_abs_self (Real.log κ + Real.log m0), neg_le_abs (Real.log (|a - ã|)), le_abs_self (Real.log (|a - ã|))]

lemma int_indicator_le {g : ℝ → ℝ} {W : Set ℝ} (hW : MeasurableSet W) (hg0 : ∀ a, 0 ≤ g a) (hgi : IntegrableOn g W)
    {a0 a1 : ℝ} (h : a0 ≤ a1) :
    IntervalIntegrable (W.indicator g) volume a0 a1 ∧ ∫ a in a0..a1, W.indicator g a ≤ ∫ a in W, g a := by
  refine ⟨(hgi.integrable_indicator hW).intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le h, setIntegral_indicator hW]
  exact setIntegral_mono_set hgi (ae_of_all _ (fun a => hg0 a)) (ae_of_all _ (fun a ha => ha.2))


lemma abs_log_ii (c u v : ℝ) : IntervalIntegrable (fun a : ℝ => |Real.log (|a - c|)|) volume u v := by
  have := (intervalIntegrable_log' (a := u - c) (b := v - c)).abs
  have h2 := this.comp_sub_right c
  simpa [Real.log_abs] using h2

lemma shift_pointwise {p q m : ℝ → ℝ} {x ã ã' ρ0 κ e m0 r1 r2 a : ℝ}
    (hκ : 0 < κ) (he : 0 < e) (he4 : e ≤ 1 / 4) (hm0 : 0 < m0) (hr1 : 2 * e = κ * r1) (hr2 : 3 * e = κ * r2)
    (hr2ρ : r2 ≤ ρ0) (hm : m0 ≤ m a ∧ m a ≤ 1)
    (hp : κ * m a * min |a - ã| ρ0 ≤ |p a - x|) (hq : κ * m a * min |a - ã'| ρ0 ≤ |q a - x|)
    (hroot : a = ã → p a = x) (hroot' : a = ã' → q a = x) (hpq : |p a - q a| ≤ e * m a) :
    |Real.log (|p a - x|) - Real.log (|q a - x|)| ≤
      2 * r1 * ((|a - ã| + r1)⁻¹ + (ρ0 + r1)⁻¹) +
      (Icc (ã - r1) (ã + r1)).indicator (fun a => |Real.log (κ * m0)| + |Real.log (|a - ã|)|) a +
      (Icc (ã' - r2) (ã' + r2)).indicator (fun a => |Real.log (κ * m0)| + |Real.log (|a - ã'|)|) a := by
  have hmp : 0 < m a := lt_of_lt_of_le hm0 hm.1
  have hr1p : 0 < r1 := by
    by_contra h; push Not at h; nlinarith only [h, hκ, he, hr1]
  have hr2p : 0 < r2 := by
    by_contra h; push Not at h; nlinarith only [h, hκ, he, hr2]
  have hr12 : r1 ≤ r2 := by nlinarith only [hκ, hr1, hr2, he, hr1p, hr2p]
  have hd0 : 0 < e * m a := by positivity
  have hi1 : 0 ≤ (|a - ã| + r1)⁻¹ := by positivity
  have hi2 : 0 ≤ (ρ0 + r1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hψ1 : 0 ≤ (Icc (ã - r1) (ã + r1)).indicator (fun a => |Real.log (κ * m0)| + |Real.log (|a - ã|)|) a :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hψ2 : 0 ≤ (Icc (ã' - r2) (ã' + r2)).indicator (fun a => |Real.log (κ * m0)| + |Real.log (|a - ã'|)|) a :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  by_cases hA : 2 * (e * m a) ≤ |p a - x|
  · -- far from the zero
    have hl := log_abs_sub_le (P := p a - x) (Q := q a - x) (d := e * m a)
      (by rw [show p a - x - (q a - x) = p a - q a by ring]; exact hpq) hA hd0
    have ht : 0 ≤ min |a - ã| ρ0 := le_min (abs_nonneg _) (by linarith)
    have hP0 : 0 < |p a - x| := by linarith
    have h1 : 2 * (e * m a) / |p a - x| ≤ 2 * r1 / (min |a - ã| ρ0 + r1) := by
      rw [div_le_div_iff₀ hP0 (by linarith)]
      have e1 : 2 * e * m a * min |a - ã| ρ0 ≤ r1 * |p a - x| := by
        have := mul_le_mul_of_nonneg_left hp hr1p.le
        calc 2 * e * m a * min |a - ã| ρ0 = r1 * (κ * m a * min |a - ã| ρ0) := by linear_combination (m a * min |a - ã| ρ0) * hr1
          _ ≤ _ := this
      have e2 : 2 * e * m a * r1 ≤ r1 * |p a - x| := by
        have := mul_le_mul_of_nonneg_left hA hr1p.le
        nlinarith only [this]
      nlinarith only [e1, e2]
    have h2 : 2 * r1 / (min |a - ã| ρ0 + r1) ≤ 2 * r1 * ((|a - ã| + r1)⁻¹ + (ρ0 + r1)⁻¹) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rcases min_choice |a - ã| ρ0 with h | h
      · rw [h]; linarith
      · rw [h]; have : 0 ≤ (|a - ã| + r1)⁻¹ := hi1; linarith
    linarith
  · -- window
    push Not at hA
    have hPs : |p a - x| < 2 * e * m a := by linarith
    have hQs : |q a - x| < 3 * e * m a := by
      have : |q a - x| ≤ |p a - x| + |p a - q a| := by
        have := abs_sub_le (q a) (p a) x
        rw [abs_sub_comm (q a) (p a)] at this; linarith
      linarith
    have ht1 : min |a - ã| ρ0 = |a - ã| := by
      rcases min_choice |a - ã| ρ0 with h | h
      · exact h
      · exfalso
        rw [h] at hp
        have : κ * m a * ρ0 < 2 * e * m a := lt_of_le_of_lt hp hPs
        have h3 := mul_le_mul_of_nonneg_left hr2ρ (by positivity : 0 ≤ κ * m a)
        have h4 : κ * m a * r2 = 3 * e * m a := by linear_combination (-(m a)) * hr2
        nlinarith only [this, h3, h4, he, hmp, mul_pos he hmp]
    have ht2 : min |a - ã'| ρ0 = |a - ã'| := by
      rcases min_choice |a - ã'| ρ0 with h | h
      · exact h
      · exfalso
        rw [h] at hq
        have : κ * m a * ρ0 < 3 * e * m a := lt_of_le_of_lt hq hQs
        have h3 := mul_le_mul_of_nonneg_left hr2ρ (by positivity : 0 ≤ κ * m a)
        have h4 : κ * m a * r2 = 3 * e * m a := by linear_combination (-(m a)) * hr2
        nlinarith only [this, h3, h4]
    rw [ht1] at hp
    rw [ht2] at hq
    have hw1 : a ∈ Icc (ã - r1) (ã + r1) := by
      have h2m : 2 * e * m a = κ * m a * r1 := by linear_combination (m a) * hr1
      have : κ * m a * |a - ã| < κ * m a * r1 := by linarith only [hp, hPs, h2m]
      have h3 : |a - ã| < r1 := lt_of_mul_lt_mul_left this (by positivity)
      rw [abs_lt] at h3; constructor <;> linarith [h3.1, h3.2]
    have hw2 : a ∈ Icc (ã' - r2) (ã' + r2) := by
      have h3m : 3 * e * m a = κ * m a * r2 := by linear_combination (m a) * hr2
      have : κ * m a * |a - ã'| < κ * m a * r2 := by linarith only [hq, hQs, h3m]
      have h3 : |a - ã'| < r2 := lt_of_mul_lt_mul_left this (by positivity)
      rw [abs_lt] at h3; constructor <;> linarith [h3.1, h3.2]
    have lp := log_abs_small (P := p a - x) (a := a) (ã := ã) hκ hm0 hm.1 hp (by nlinarith only [hPs, he4, hm.2, he, hmp]) (fun h => by rw [hroot h]; ring)
    have lq := log_abs_small (P := q a - x) (a := a) (ã := ã') hκ hm0 hm.1 hq
      (by nlinarith only [hQs, he4, hm.2, he, hmp])
      (fun h => by rw [hroot' h]; ring)
    rw [Set.indicator_of_mem hw1, Set.indicator_of_mem hw2]
    have h4 : |Real.log (|p a - x|) - Real.log (|q a - x|)| ≤ |Real.log (|p a - x|)| + |Real.log (|q a - x|)| :=
      abs_sub _ _
    have h5 : 0 ≤ 2 * r1 * ((|a - ã| + r1)⁻¹ + (ρ0 + r1)⁻¹) := by positivity
    linarith


/-- **The shifted logarithm.**  See the module docstring; `r₁ = 2e/κ`, `r₂ = 3e/κ`. -/
theorem log_shift {p q m : ℝ → ℝ} {x ã ã' a0 a1 ρ0 κ e m0 r1 r2 : ℝ}
    (hκ : 0 < κ) (he : 0 < e) (he4 : e ≤ 1 / 4) (hm0 : 0 < m0) (hr1 : 2 * e = κ * r1) (hr2 : 3 * e = κ * r2)
    (hr2ρ : r2 ≤ ρ0) (hr21 : r2 ≤ 1) (hab : a0 ≤ a1)
    (hm : ∀ a ∈ Icc a0 a1, m0 ≤ m a ∧ m a ≤ 1)
    (hp : ∀ a ∈ Icc a0 a1, κ * m a * min |a - ã| ρ0 ≤ |p a - x|)
    (hq : ∀ a ∈ Icc a0 a1, κ * m a * min |a - ã'| ρ0 ≤ |q a - x|)
    (hroot : ã ∈ Icc a0 a1 → p ã = x) (hroot' : ã' ∈ Icc a0 a1 → q ã' = x)
    (hpq : ∀ a ∈ Icc a0 a1, |p a - q a| ≤ e * m a)
    (hint : IntervalIntegrable (fun a => |Real.log (|p a - x|) - Real.log (|q a - x|)|) volume a0 a1) :
    ∫ a in a0..a1, |Real.log (|p a - x|) - Real.log (|q a - x|)| ≤
      4 * r1 * Real.log (1 + (a1 - a0) / r1) + 2 * r1 * (a1 - a0) / ρ0 +
      2 * r1 * (|Real.log (κ * m0)| + 1 + |Real.log r1|) + 2 * r2 * (|Real.log (κ * m0)| + 1 + |Real.log r2|) := by
  have hr1p : 0 < r1 := by
    by_contra h; push Not at h; nlinarith only [h, hκ, he, hr1]
  have hr2p : 0 < r2 := by
    by_contra h; push Not at h; nlinarith only [h, hκ, he, hr2]
  have hr12 : r1 ≤ r2 := by nlinarith only [hκ, hr1, hr2, he, hr1p, hr2p]
  have hρ0 : 0 < ρ0 := lt_of_lt_of_le hr2p hr2ρ
  set Λ := |Real.log (κ * m0)| with hΛ
  have hΛ0 : 0 ≤ Λ := abs_nonneg _
  -- integrable pieces
  have hgi : ∀ (c r : ℝ), 0 ≤ r → IntegrableOn (fun a : ℝ => Λ + |Real.log (|a - c|)|) (Icc (c - r) (c + r)) volume := by
    intro c r hr
    have h3 : IntervalIntegrable (fun a : ℝ => Λ + |Real.log (|a - c|)|) volume (c - r) (c + r) :=
      intervalIntegrable_const.add (abs_log_ii c _ _)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h3; exact h3
  have hψ1 := int_indicator_le (g := fun a : ℝ => Λ + |Real.log (|a - ã|)|) (W := Icc (ã - r1) (ã + r1))
    measurableSet_Icc (fun a => by positivity) (hgi ã r1 hr1p.le) hab
  have hψ2 := int_indicator_le (g := fun a : ℝ => Λ + |Real.log (|a - ã'|)|) (W := Icc (ã' - r2) (ã' + r2))
    measurableSet_Icc (fun a => by positivity) (hgi ã' r2 hr2p.le) hab
  have hφ1 : IntervalIntegrable (fun a : ℝ => 2 * r1 * ((|a - ã| + r1)⁻¹ + (ρ0 + r1)⁻¹)) volume a0 a1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    have : Continuous (fun a : ℝ => (|a - ã| + r1)⁻¹) :=
      Continuous.inv₀ ((continuous_id.sub continuous_const).abs.add continuous_const) (fun a => by positivity)
    exact continuous_const.mul (this.add continuous_const)
  have hmono := intervalIntegral.integral_mono_on hab hint ((hφ1.add hψ1.1).add hψ2.1) (fun a ha =>
    shift_pointwise hκ he he4 hm0 hr1 hr2 hr2ρ (hm a ha) (hp a ha) (hq a ha) (fun h => by subst h; exact hroot ha) (fun h => by subst h; exact hroot' ha) (hpq a ha))
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add (hφ1.add hψ1.1) hψ2.1, intervalIntegral.integral_add hφ1 hψ1.1]
  have e1 : ∫ a in a0..a1, 2 * r1 * ((|a - ã| + r1)⁻¹ + (ρ0 + r1)⁻¹) ≤
      4 * r1 * Real.log (1 + (a1 - a0) / r1) + 2 * r1 * (a1 - a0) / ρ0 := by
    have hc : ∀ u v : ℝ, IntervalIntegrable (fun a : ℝ => (|a - ã| + r1)⁻¹) volume u v := by
      intro u v
      refine Continuous.intervalIntegrable ?_ _ _
      exact Continuous.inv₀ ((continuous_id.sub continuous_const).abs.add continuous_const) (fun a => by positivity)
    have h1 : ∫ a in a0..a1, 2 * r1 * ((|a - ã| + r1)⁻¹ + (ρ0 + r1)⁻¹) =
        2 * r1 * (∫ a in a0..a1, (|a - ã| + r1)⁻¹) + 2 * r1 * ((ρ0 + r1)⁻¹ * (a1 - a0)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hc a0 a1) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [h1]
    have h2 := int_abs_inv_le (ã := ã) hr1p hab
    have h3 : (ρ0 + r1)⁻¹ * (a1 - a0) ≤ (a1 - a0) / ρ0 := by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (by linarith) hρ0 (by linarith)
    have h4 : 0 < 2 * r1 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h2 h4.le, mul_le_mul_of_nonneg_left h3 h4.le, mul_div_assoc (2 * r1) (a1 - a0) ρ0]
  have e2 : ∫ a in (ã - r1)..(ã + r1), Λ + |Real.log (|a - ã|)| = 2 * r1 * (Λ + 1 + |Real.log r1|) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const ?_]
    · rw [int_abs_log_le hr1p (by linarith)]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      have : Real.log r1 ≤ 0 := Real.log_nonpos hr1p.le (by linarith)
      rw [abs_of_nonpos this]
      ring
    · exact abs_log_ii ã _ _
  have e3 : ∫ a in (ã' - r2)..(ã' + r2), Λ + |Real.log (|a - ã'|)| = 2 * r2 * (Λ + 1 + |Real.log r2|) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const ?_]
    · rw [int_abs_log_le hr2p hr21]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      have : Real.log r2 ≤ 0 := Real.log_nonpos hr2p.le hr21
      rw [abs_of_nonpos this]
      ring
    · exact abs_log_ii ã' _ _
  have f1 : ∫ a in Icc (ã - r1) (ã + r1), Λ + |Real.log (|a - ã|)| = 2 * r1 * (Λ + 1 + |Real.log r1|) := by
    rw [← e2, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have f2 : ∫ a in Icc (ã' - r2) (ã' + r2), Λ + |Real.log (|a - ã'|)| = 2 * r2 * (Λ + 1 + |Real.log r2|) := by
    rw [← e3, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have g1 := hψ1.2
  have g2 := hψ2.2
  rw [f1] at g1
  rw [f2] at g2
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.log_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_shift

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
