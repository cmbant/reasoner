module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr
public import FormalResearch.Special.AiryTransformKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # A5 step (3.2b): the odd Airy term `E_odd`, by one integration by parts in `x`

`pw A(x) Ai(-v) Ai'(-v) 1_{v >= 1}` with `v = κ σ̂(x)`: since `d/dx Ai(-v)^2 = -2 v' Ai(-v) Ai'(-v)`, with `u = -pw A / (2 v')` the integrand is `u (Ai(-v)^2)'`
on `[x_1, hi]` (`v(x_1) = 1`), and `|int u G'| <= |u G|_{x_1}^{hi}| + int |u'| |G|` with `|Ai| <= 3`.  Abstract form `eodd_ibp`: only bounds `U_0` on `|u|` and `U_1` on `|u'|`
enter (`|int| <= 18 U_0 + 9 (hi - lo) U_1`); the crude `|Ai Ai'| <= C` would give only `O(c^{-1})`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEodd

theorem eodd_ibp {lo hi : ℝ} (hlh : lo ≤ hi) {v v' : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x) (hv'c : ContinuousOn v' (Icc lo hi))
    (hvm : ∀ x ∈ Icc lo hi, m ≤ v' x) (hva : v lo ≤ 1) (hvb : 1 ≤ v hi)
    (f pw Aa u u' : ℝ → ℝ)
    (hf : ∀ x ∈ Icc lo hi, f x =
      pw x * (Aa x * (airyAi (-(v x)) * airyAi' (-(v x))) * (if 1 ≤ v x then 1 else 0)))
    (hu : ∀ x ∈ Icc lo hi, HasDerivAt u (u' x) x)
    (hu'i : IntervalIntegrable u' volume lo hi)
    (hrel : ∀ x ∈ Icc lo hi, pw x * Aa x = u x * (-2 * v' x))
    {U0 U1 : ℝ} (hU0 : ∀ x ∈ Icc lo hi, |u x| ≤ U0) (hU1 : ∀ x ∈ Icc lo hi, |u' x| ≤ U1) :
    |∫ x in lo..hi, f x| ≤ 18 * U0 + 9 * (hi - lo) * U1 := by
  have hU00 : 0 ≤ U0 := (abs_nonneg _).trans (hU0 lo ⟨le_rfl, hlh⟩)
  have hU10 : 0 ≤ U1 := (abs_nonneg _).trans (hU1 lo ⟨le_rfl, hlh⟩)
  have hrhs : 0 ≤ 18 * U0 + 9 * (hi - lo) * U1 := by
    have : 0 ≤ hi - lo := by linarith only [hlh]
    positivity
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hsm := chart_mono (lo := lo) (hi := hi) hm hvd hvm
  obtain ⟨x1, hx1, hvx1⟩ := intermediate_value_Icc hlh hvcont (show (1 : ℝ) ∈ Icc (v lo) (v hi) from ⟨hva, hvb⟩)
  by_cases hint : IntervalIntegrable f volume lo hi
  swap
  · rw [intervalIntegral.integral_undef hint, abs_zero]; exact hrhs
  have hint1 := hint.mono_set (by rw [uIcc_of_le hx1.1, uIcc_of_le hlh]; exact Icc_subset_Icc le_rfl hx1.2)
  have hint2 := hint.mono_set (by rw [uIcc_of_le hx1.2, uIcc_of_le hlh]; exact Icc_subset_Icc hx1.1 le_rfl)
  rw [← integral_add_adjacent_intervals hint1 hint2]
  -- the part left of x1 vanishes
  have h0 : ∫ x in lo..x1, f x = 0 := by
    have : ∫ x in lo..x1, f x = ∫ x in lo..x1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x ∂volume, x ≠ x1 := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with x hx hxI
      rw [uIoc_of_le hx1.1] at hxI
      have hxlt : x < x1 := lt_of_le_of_ne hxI.2 hx
      have hxm : x ∈ Icc lo hi := ⟨hxI.1.le, hxI.2.trans hx1.2⟩
      have hv1 : v x < 1 := by
        have := hsm ⟨hxI.1.le, hxI.2.trans hx1.2⟩ hx1 hxlt
        rwa [hvx1] at this
      rw [hf x hxm, ite_eq_right (not_le.mpr hv1)]; ring
    rw [this]; simp
  rw [h0, zero_add]
  -- integration by parts on `[x1, hi]`
  set G : ℝ → ℝ := fun x => airyAi (-(v x)) ^ 2 with hG
  set G' : ℝ → ℝ := fun x => -2 * (airyAi (-(v x)) * airyAi' (-(v x))) * v' x with hG'
  have hGd : ∀ x ∈ Icc x1 hi, HasDerivAt G (G' x) x := by
    intro x hx
    have hxm : x ∈ Icc lo hi := ⟨hx1.1.trans hx.1, hx.2⟩
    have h2 : HasDerivAt (fun y => -(v y)) (-(v' x)) x := (hvd x hxm).neg
    have h1 : HasDerivAt (fun y => airyAi (-(v y))) (airyAi' (-(v x)) * (-(v' x))) x :=
      HasDerivAt.comp (h₂ := airyAi) x (hasDerivAt_airyAi ((fun y => -(v y)) x)) h2
    have := h1.pow 2
    refine this.congr_deriv ?_
    simp only [hG']; push_cast; ring
  have hG'c : ContinuousOn G' (Icc x1 hi) := by
    have hc1 : ContinuousOn (fun x => airyAi (-(v x))) (Icc x1 hi) :=
      continuous_airyAi.comp_continuousOn (hvcont.mono (Icc_subset_Icc hx1.1 le_rfl)).neg
    have hc2 : ContinuousOn (fun x => airyAi' (-(v x))) (Icc x1 hi) :=
      continuous_airyAi'.comp_continuousOn (hvcont.mono (Icc_subset_Icc hx1.1 le_rfl)).neg
    exact ((continuousOn_const.mul (hc1.mul hc2)).mul (hv'c.mono (Icc_subset_Icc hx1.1 le_rfl)))
  have hfG : ∀ x ∈ Icc x1 hi, f x = u x * G' x := by
    intro x hx
    have hxm : x ∈ Icc lo hi := ⟨hx1.1.trans hx.1, hx.2⟩
    have hv1 : 1 ≤ v x := by
      have := hsm.monotoneOn hx1 hxm hx.1
      rwa [hvx1] at this
    rw [hf x hxm, ite_eq_left hv1]
    have := hrel x hxm
    simp only [hG']
    linear_combination (airyAi (-(v x)) * airyAi' (-(v x))) * this
  have hGbd : ∀ x ∈ Icc x1 hi, |G x| ≤ 9 := by
    intro x _
    have h := abs_airyAi_le_three (-(v x))
    simp only [hG, abs_pow]
    nlinarith only [h, abs_nonneg (airyAi (-(v x)))]
  have hint_u : IntervalIntegrable u' volume x1 hi := hu'i.mono_set (by
    rw [uIcc_of_le hx1.2, uIcc_of_le hlh]; exact Icc_subset_Icc hx1.1 le_rfl)
  have hint_G : IntervalIntegrable G' volume x1 hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx1.2]; exact hG'c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := x1) (b := hi) (u := u) (v := G) (u' := u') (v' := G')
    (fun x hx => by rw [uIcc_of_le hx1.2] at hx; exact hu x ⟨hx1.1.trans hx.1, hx.2⟩)
    (fun x hx => by rw [uIcc_of_le hx1.2] at hx; exact hGd x hx) hint_u hint_G
  have hcongr : ∫ x in x1..hi, f x = ∫ x in x1..hi, u x * G' x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hx1.2] at hx
    exact hfG x hx
  rw [hcongr, hibp]
  have hb1 : |u hi * G hi| ≤ U0 * 9 :=
    (abs_mul _ _).trans_le (mul_le_mul (hU0 hi ⟨hlh, le_rfl⟩) (hGbd hi ⟨hx1.2, le_rfl⟩) (abs_nonneg _) hU00)
  have hb2 : |u x1 * G x1| ≤ U0 * 9 :=
    (abs_mul _ _).trans_le (mul_le_mul (hU0 x1 hx1) (hGbd x1 ⟨le_rfl, hx1.2⟩) (abs_nonneg _) hU00)
  have hb3 : ‖∫ x in x1..hi, u' x * G x‖ ≤ (U1 * 9) * |hi - x1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hx1.2] at hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hU1 x ⟨hx1.1.trans hx.1.le, hx.2⟩) (hGbd x ⟨hx.1.le, hx.2⟩) (abs_nonneg _) hU10
  rw [Real.norm_eq_abs] at hb3
  have hd : |hi - x1| = hi - x1 := abs_of_nonneg (by linarith only [hx1.2])
  rw [hd] at hb3
  have hd2 : hi - x1 ≤ hi - lo := by linarith only [hx1.1]
  have := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ U1 * 9)
  have h4 := abs_sub (u hi * G hi - u x1 * G x1) (∫ x in x1..hi, u' x * G x)
  have h5 := abs_sub (u hi * G hi) (u x1 * G x1)
  nlinarith only [h4, h5, hb1, hb2, hb3, this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEodd.eodd_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eodd_ibp

/-- Interval integrability of a bounded function that is a.e.-strongly measurable on the interval. -/
theorem intInt_of_bdd {a b B : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hg : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hB : ∀ x ∈ Icc a b, |g x| ≤ B) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Integrable.mono' (integrable_const B) hg ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hB x hx

open UpperDesign OuterStrip in
/-- **`E_odd` integrates to `O(c^{-4/3} log c)`** for any chart function `σ : ℝ → ℝ` with
first- and second-derivative jets (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem eodd_integral_gen (σ : ℝ → ℝ) {c lo hi W : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi) (hW : hi - lo ≤ W)
    (pw Aa f : ℝ → ℝ) {Apw Pd Ka K1 Kv : ℝ} (hApw : 0 ≤ Apw) (hPd : 0 ≤ Pd) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1) (hKv : 0 ≤ Kv)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv σ x)
    (hσc : ContinuousOn (deriv σ) (Icc lo hi))
    (hv2 : ∀ x ∈ Icc lo hi, HasDerivAt (fun y => kappaComb * deriv σ y)
      (deriv (fun y => kappaComb * deriv σ y) x) x ∧
      |deriv (fun y => kappaComb * deriv σ y) x| ≤ Kv * c ^ (2 / 3 : ℝ))
    (hpwd : ∀ x ∈ Icc lo hi, HasDerivAt pw (deriv pw x) x) (hAad : ∀ x ∈ Icc lo hi, HasDerivAt Aa (deriv Aa x) x)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧ |deriv pw x| ≤ Pd * c ^ (-(1 / 3) : ℝ))
    (hAa : ∀ x ∈ Icc lo hi, |Aa x| ≤ Ka * c ^ (-(2 / 3) : ℝ) ∧ |deriv Aa x| ≤ K1 * c ^ (-(2 / 3) : ℝ))
    (hva : kappaComb * σ lo ≤ 1) (hvb : 1 ≤ kappaComb * σ hi)
    (hf : ∀ x ∈ Icc lo hi, f x = pw x * (Aa x * (airyAi (-(kappaComb * σ x)) *
      airyAi' (-(kappaComb * σ x))) * (if 1 ≤ kappaComb * σ x then 1 else 0))) :
    |∫ x in lo..hi, f x| ≤
      (18 * (2 * Apw * Ka * kTip ^ (-(2 / 3) : ℝ) / kappaComb) +
        9 * W * ((Pd * Ka + Apw * K1) * (2 * kTip ^ (-(2 / 3) : ℝ) / kappaComb) +
          Apw * Ka * Kv * (8 * (kTip ^ (-(2 / 3) : ℝ)) ^ 2 / kappaComb ^ 2))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hℓ := UpperA5GxErr.log_ge_one hc
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc0
  have hk := kTip_pos
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL1 : L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hL4 : c ^ (-(4 / 3) : ℝ) = L ^ 4 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL2' : c ^ (2 / 3 : ℝ) = (L ^ 2)⁻¹ := by
    rw [← hL2, ← Real.rpow_neg hc0.le]; norm_num
  set ℓ : ℝ := Real.log c with hℓdef
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0def
  have hk0 : 0 < k0 := Real.rpow_pos_of_pos hk _
  have hlam : lam c = k0 * L ^ 2 := by rw [UpperE1.lam_eq hc0, hL2]
  set m : ℝ := kappaComb / (4 * lam c) with hmdef
  have hm : 0 < m := by positivity
  have hmL : 1 / m = 4 * k0 * L ^ 2 / kappaComb := by rw [hmdef, hlam]; field_simp
  set v : ℝ → ℝ := fun x => kappaComb * σ x with hvdef
  set v' : ℝ → ℝ := fun x => kappaComb * deriv σ x with hv'def
  have hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x := fun x hx => (hσ x hx).const_mul kappaComb
  have hv'c : ContinuousOn v' (Icc lo hi) := continuousOn_const.mul hσc
  have hvm : ∀ x ∈ Icc lo hi, m ≤ v' x := by
    intro x hx
    have e : m = kappaComb * (1 / (4 * lam c)) := by rw [hmdef]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hσm x hx) hκ.le
  have hv'pos : ∀ x ∈ Icc lo hi, 0 < v' x := fun x hx => lt_of_lt_of_le hm (hvm x hx)
  set u : ℝ → ℝ := fun x => -(pw x * Aa x) / (2 * v' x) with hudef
  set u' : ℝ → ℝ := fun x => ((-(deriv pw x * Aa x + pw x * deriv Aa x)) * (2 * v' x) -
    (-(pw x * Aa x)) * (2 * deriv v' x)) / (2 * v' x) ^ 2 with hu'def
  have hu : ∀ x ∈ Icc lo hi, HasDerivAt u (u' x) x := by
    intro x hx
    have h1 := ((hpwd x hx).mul (hAad x hx)).neg
    have h2 := (hv2 x hx).1.const_mul 2
    have := h1.div h2 (by have := hv'pos x hx; positivity)
    exact this
  have hrel : ∀ x ∈ Icc lo hi, pw x * Aa x = u x * (-2 * v' x) := by
    intro x hx
    have := (hv'pos x hx).ne'
    simp only [hudef]; field_simp
  have hpwb : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * L := fun x hx => (hpw x hx).1
  have hAab : ∀ x ∈ Icc lo hi, |Aa x| ≤ Ka * L ^ 2 := fun x hx => by have := (hAa x hx).1; rwa [hL2] at this
  have hdpw : ∀ x ∈ Icc lo hi, |deriv pw x| ≤ Pd * L := fun x hx => (hpw x hx).2
  have hdAa : ∀ x ∈ Icc lo hi, |deriv Aa x| ≤ K1 * L ^ 2 := fun x hx => by have := (hAa x hx).2; rwa [hL2] at this
  have hdv : ∀ x ∈ Icc lo hi, |deriv v' x| ≤ Kv * (L ^ 2)⁻¹ := fun x hx => by
    have := (hv2 x hx).2; rwa [hL2'] at this
  have hU0c : 0 ≤ 2 * Apw * Ka * k0 / kappaComb := by positivity
  have hU0 : ∀ x ∈ Icc lo hi, |u x| ≤ (2 * Apw * Ka * k0 / kappaComb) * L ^ 5 := by
    intro x hx
    have hv := hv'pos x hx
    simp only [hudef]
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * v' x)]
    have h1 : |pw x| * |Aa x| ≤ (Apw * L) * (Ka * L ^ 2) :=
      mul_le_mul (hpwb x hx) (hAab x hx) (abs_nonneg _) (by positivity)
    have h2 : 1 / v' x ≤ 1 / m := one_div_le_one_div_of_le hm (hvm x hx)
    rw [div_le_iff₀ (by positivity)]
    have h3 : (Apw * L) * (Ka * L ^ 2) ≤ (2 * Apw * Ka * k0 / kappaComb * L ^ 5) * (2 * v' x) := by
      have h4 : (2 * Apw * Ka * k0 / kappaComb * L ^ 5) * (2 * v' x) =
          (Apw * L) * (Ka * L ^ 2) * (4 * k0 * L ^ 2 / kappaComb * v' x) := by ring
      rw [h4]
      have h5 : 1 ≤ 4 * k0 * L ^ 2 / kappaComb * v' x := by
        rw [← hmL]
        have : 1 / m * v' x ≥ 1 / m * m := mul_le_mul_of_nonneg_left (hvm x hx) (by positivity)
        have h6 : 1 / m * m = 1 := by field_simp
        linarith only [this, h6]
      have h7 : 0 ≤ (Apw * L) * (Ka * L ^ 2) := by positivity
      nlinarith only [h5, h7]
    linarith only [h1, h3]
  set U1c : ℝ := (Pd * Ka + Apw * K1) * (2 * k0 / kappaComb) + Apw * Ka * Kv * (8 * k0 ^ 2 / kappaComb ^ 2) with hU1cdef
  have hU1c : 0 ≤ U1c := by positivity
  have hU1 : ∀ x ∈ Icc lo hi, |u' x| ≤ U1c * L ^ 5 := by
    intro x hx
    have hv := hv'pos x hx
    have hmx := hvm x hx
    set Δ : ℝ := v' x with hΔ
    simp only [hu'def]
    rw [abs_div, abs_of_pos (by positivity : 0 < (2 * Δ) ^ 2), div_le_iff₀ (by positivity)]
    have hA1 : |deriv pw x| * |Aa x| + |pw x| * |deriv Aa x| ≤ (Pd * Ka + Apw * K1) * L ^ 3 := by
      have := add_le_add (mul_le_mul (hdpw x hx) (hAab x hx) (abs_nonneg _) (by positivity))
        (mul_le_mul (hpwb x hx) (hdAa x hx) (abs_nonneg _) (by positivity))
      nlinarith only [this]
    have hA2 : |pw x| * |Aa x| ≤ (Apw * Ka) * L ^ 3 := by
      have := mul_le_mul (hpwb x hx) (hAab x hx) (abs_nonneg _) (by positivity)
      nlinarith only [this]
    have hN : |(-(deriv pw x * Aa x + pw x * deriv Aa x)) * (2 * Δ) - (-(pw x * Aa x)) * (2 * deriv v' x)| ≤
        (Pd * Ka + Apw * K1) * L ^ 3 * (2 * Δ) + (Apw * Ka) * L ^ 3 * (2 * (Kv * (L ^ 2)⁻¹)) := by
      have e : (-(deriv pw x * Aa x + pw x * deriv Aa x)) * (2 * Δ) - (-(pw x * Aa x)) * (2 * deriv v' x) =
          -((deriv pw x * Aa x + pw x * deriv Aa x) * (2 * Δ)) + (pw x * Aa x) * (2 * deriv v' x) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Δ)]
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
        simp only [abs_mul]; exact hA1
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |pw x| * |Aa x| ≤ (Apw * Ka) * L ^ 3 := hA2
        have h2 := hdv x hx
        exact mul_le_mul h1 (by linarith only [h2]) (by positivity) (by positivity)
    refine hN.trans ?_
    have hinv : 1 / m * m = 1 := by field_simp
    have h1m : 1 ≤ 4 * k0 * L ^ 2 / kappaComb * Δ := by
      rw [← hmL]
      have : 1 / m * Δ ≥ 1 / m * m := mul_le_mul_of_nonneg_left hmx (by positivity)
      linarith only [this, hinv]
    set q : ℝ := 4 * k0 * L ^ 2 / kappaComb with hq
    have hq0 : 0 < q := by positivity
    have hLL : L ^ 3 * (L ^ 2)⁻¹ = L := by field_simp
    have e2 : (Apw * Ka) * L ^ 3 * (2 * (Kv * (L ^ 2)⁻¹)) = 2 * (Apw * Ka * Kv) * L := by
      have : (Apw * Ka) * L ^ 3 * (2 * (Kv * (L ^ 2)⁻¹)) = 2 * (Apw * Ka * Kv) * (L ^ 3 * (L ^ 2)⁻¹) := by ring
      rw [this, hLL]
    rw [e2]
    have hΔ2 : 1 ≤ q * Δ := h1m
    have hk : 8 * k0 ^ 2 / kappaComb ^ 2 * L ^ 4 = q ^ 2 / 2 := by rw [hq]; field_simp; ring
    have hk' : 2 * k0 / kappaComb * L ^ 2 = q / 2 := by rw [hq]; field_simp; ring
    have e3 : U1c * L ^ 5 = (Pd * Ka + Apw * K1) * L ^ 3 * (q / 2) + (Apw * Ka * Kv) * L * (q ^ 2 / 2) := by
      rw [hU1cdef, ← hk, ← hk']; ring
    rw [e3]
    have hα : 0 ≤ (Pd * Ka + Apw * K1) * L ^ 3 := by positivity
    have hβ : 0 ≤ (Apw * Ka * Kv) * L := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hΔ2 (by positivity : 0 ≤ (Pd * Ka + Apw * K1) * L ^ 3 * (2 * Δ) * q),
      mul_le_mul_of_nonneg_left (mul_le_mul hΔ2 hΔ2 zero_le_one (by positivity)) hβ,
      mul_nonneg hα (by positivity : 0 ≤ 2 * Δ * (q * Δ - 1)), hα, hβ, hΔ2, hq0, hv]
  have hcont : ∀ g g' : ℝ → ℝ, (∀ x ∈ Icc lo hi, HasDerivAt g (g' x) x) → ContinuousOn g (Icc lo hi) :=
    fun g g' h x hx => (h x hx).continuousAt.continuousWithinAt
  have mpw : AEMeasurable pw (volume.restrict (Icc lo hi)) :=
    ((hcont pw _ hpwd).aestronglyMeasurable measurableSet_Icc).aemeasurable
  have mAa : AEMeasurable Aa (volume.restrict (Icc lo hi)) :=
    ((hcont Aa _ hAad).aestronglyMeasurable measurableSet_Icc).aemeasurable
  have mv' : AEMeasurable v' (volume.restrict (Icc lo hi)) :=
    (hv'c.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have mdpw : AEMeasurable (deriv pw) (volume.restrict (Icc lo hi)) := (measurable_deriv pw).aemeasurable
  have mdAa : AEMeasurable (deriv Aa) (volume.restrict (Icc lo hi)) := (measurable_deriv Aa).aemeasurable
  have mdv' : AEMeasurable (deriv v') (volume.restrict (Icc lo hi)) := (measurable_deriv v').aemeasurable
  have hu'm : AEStronglyMeasurable u' (volume.restrict (Icc lo hi)) := by
    simp only [hu'def]
    exact ((((mdpw.mul mAa).add (mpw.mul mdAa)).neg.mul (mv'.const_mul 2)).sub
      ((mpw.mul mAa).neg.mul (mdv'.const_mul 2))).div ((mv'.const_mul 2).pow_const 2) |>.aestronglyMeasurable
  have hu'i : IntervalIntegrable u' volume lo hi := intInt_of_bdd hlh hu'm (fun x hx => hU1 x hx)
  have hvva : v lo ≤ 1 := hva
  have hvvb : 1 ≤ v hi := hvb
  have hmain := eodd_ibp hlh hm hvd hv'c hvm hvva hvvb f pw Aa u u' hf hu hu'i hrel hU0 hU1
  rw [hL4]
  refine hmain.trans ?_
  have hL5 : L ^ 5 ≤ L ^ 4 * ℓ := by
    have : L ^ 5 = L ^ 4 * L := by ring
    rw [this]
    have h4 : 0 ≤ L ^ 4 := by positivity
    nlinarith only [h4, hL1, hℓ, hL]
  have hW0 : 0 ≤ W := le_trans (by linarith only [hlh]) hW
  have hc2 : 0 ≤ 2 * Apw * Ka * k0 / kappaComb := hU0c
  have e1 : 18 * ((2 * Apw * Ka * k0 / kappaComb) * L ^ 5) + 9 * (hi - lo) * (U1c * L ^ 5) ≤
      (18 * (2 * Apw * Ka * k0 / kappaComb) + 9 * W * U1c) * L ^ 5 := by
    have : 9 * (hi - lo) * (U1c * L ^ 5) ≤ 9 * W * (U1c * L ^ 5) :=
      mul_le_mul_of_nonneg_right (by linarith only [hW]) (by positivity)
    nlinarith only [this]
  have hKc : 0 ≤ 18 * (2 * Apw * Ka * k0 / kappaComb) + 9 * W * U1c := by positivity
  have e2 : (18 * (2 * Apw * Ka * k0 / kappaComb) + 9 * W * U1c) * L ^ 5 ≤
      (18 * (2 * Apw * Ka * k0 / kappaComb) + 9 * W * U1c) * (L ^ 4 * ℓ) :=
    mul_le_mul_of_nonneg_left hL5 hKc
  exact e1.trans e2

open UpperDesign OuterStrip in
/-- **General-weight `E_odd` integrates to `O(c^{-4/3} log c)`** over `D : OuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem eodd_integralOf (D : OuterTipDatum) (P : CutoffParams) {c lo hi W : ℝ}
    (hc : 3 ≤ c) (hlh : lo ≤ hi) (hW : hi - lo ≤ W)
    (pw Aa f : ℝ → ℝ) {Apw Pd Ka K1 Kv : ℝ} (hApw : 0 ≤ Apw) (hPd : 0 ≤ Pd) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1) (hKv : 0 ≤ Kv)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D P c) (deriv (UpperE1.sigmaHatOf D P c) x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (UpperE1.sigmaHatOf D P c) x)
    (hσc : ContinuousOn (deriv (UpperE1.sigmaHatOf D P c)) (Icc lo hi))
    (hv2 : ∀ x ∈ Icc lo hi, HasDerivAt (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y)
      (deriv (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y) x) x ∧
      |deriv (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y) x| ≤ Kv * c ^ (2 / 3 : ℝ))
    (hpwd : ∀ x ∈ Icc lo hi, HasDerivAt pw (deriv pw x) x) (hAad : ∀ x ∈ Icc lo hi, HasDerivAt Aa (deriv Aa x) x)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧ |deriv pw x| ≤ Pd * c ^ (-(1 / 3) : ℝ))
    (hAa : ∀ x ∈ Icc lo hi, |Aa x| ≤ Ka * c ^ (-(2 / 3) : ℝ) ∧ |deriv Aa x| ≤ K1 * c ^ (-(2 / 3) : ℝ))
    (hva : kappaComb * UpperE1.sigmaHatOf D P c lo ≤ 1) (hvb : 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c hi)
    (hf : ∀ x ∈ Icc lo hi, f x = pw x * (Aa x * (airyAi (-(kappaComb * UpperE1.sigmaHatOf D P c x)) *
      airyAi' (-(kappaComb * UpperE1.sigmaHatOf D P c x))) * (if 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c x then 1 else 0))) :
    |∫ x in lo..hi, f x| ≤
      (18 * (2 * Apw * Ka * kTip ^ (-(2 / 3) : ℝ) / kappaComb) +
        9 * W * ((Pd * Ka + Apw * K1) * (2 * kTip ^ (-(2 / 3) : ℝ) / kappaComb) +
          Apw * Ka * Kv * (8 * (kTip ^ (-(2 / 3) : ℝ)) ^ 2 / kappaComb ^ 2))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  eodd_integral_gen (UpperE1.sigmaHatOf D P c) hc hlh hW pw Aa f hApw hPd hKa hK1 hKv hσ hσm hσc hv2 hpwd hAad hpw hAa hva hvb hf

open UpperDesign in
/-- **`E_odd` integrates to `O(c^{-4/3} log c)`** from first-derivative jets of the amplitude `pw A` and of `v' = κ σ̂'`:
`|pw| <= A_pw L`, `|pw'| <= P_d L`, `|A| <= K_a L²`, `|A'| <= K_1 L²`, `|v''| <= K_v L^{-2}` (`L = c^{-1/3}`), `v' >= κ/(4λ)`. -/
theorem eodd_integral (P : CutoffParams) {c lo hi W : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi) (hW : hi - lo ≤ W)
    (pw Aa f : ℝ → ℝ) {Apw Pd Ka K1 Kv : ℝ} (hApw : 0 ≤ Apw) (hPd : 0 ≤ Pd) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1) (hKv : 0 ≤ Kv)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (sigmaHat P c) x)
    (hσc : ContinuousOn (deriv (sigmaHat P c)) (Icc lo hi))
    (hv2 : ∀ x ∈ Icc lo hi, HasDerivAt (fun y => kappaComb * deriv (sigmaHat P c) y)
      (deriv (fun y => kappaComb * deriv (sigmaHat P c) y) x) x ∧
      |deriv (fun y => kappaComb * deriv (sigmaHat P c) y) x| ≤ Kv * c ^ (2 / 3 : ℝ))
    (hpwd : ∀ x ∈ Icc lo hi, HasDerivAt pw (deriv pw x) x) (hAad : ∀ x ∈ Icc lo hi, HasDerivAt Aa (deriv Aa x) x)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧ |deriv pw x| ≤ Pd * c ^ (-(1 / 3) : ℝ))
    (hAa : ∀ x ∈ Icc lo hi, |Aa x| ≤ Ka * c ^ (-(2 / 3) : ℝ) ∧ |deriv Aa x| ≤ K1 * c ^ (-(2 / 3) : ℝ))
    (hva : kappaComb * sigmaHat P c lo ≤ 1) (hvb : 1 ≤ kappaComb * sigmaHat P c hi)
    (hf : ∀ x ∈ Icc lo hi, f x = pw x * (Aa x * (airyAi (-(kappaComb * sigmaHat P c x)) *
      airyAi' (-(kappaComb * sigmaHat P c x))) * (if 1 ≤ kappaComb * sigmaHat P c x then 1 else 0))) :
    |∫ x in lo..hi, f x| ≤
      (18 * (2 * Apw * Ka * kTip ^ (-(2 / 3) : ℝ) / kappaComb) +
        9 * W * ((Pd * Ka + Apw * K1) * (2 * kTip ^ (-(2 / 3) : ℝ) / kappaComb) +
          Apw * Ka * Kv * (8 * (kTip ^ (-(2 / 3) : ℝ)) ^ 2 / kappaComb ^ 2))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  eodd_integral_gen (sigmaHat P c) hc hlh hW pw Aa f hApw hPd hKa hK1 hKv hσ hσm hσc hv2 hpwd hAad hpw hAa hva hvb hf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEodd.eodd_integralOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eodd_integralOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEodd.eodd_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eodd_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEodd
