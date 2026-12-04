module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7IntClause
public import FormalResearch.Special.AiryPwsClass

/-!
# FIVE-U package E7, part 60: the integral over the lobe `x ≤ ξ_*` (E7.9e, lobe part)

On the lobe the integral weight decays like `(1+|σ|)^{-5/2}` (`airyEnv`), so the integral clause needs no `σ_m`-dependent
bound: if `W D ≤ Cg (a - σ)^{-3/2}` with `a - σ ≥ 1` on `[lo, X₀]` then `∫_{lo}^{X₀} W D σ' ≤ 2 Cg`
(`lobe_integral_clause`, FTC for `x ↦ 2 (a - σ(x))^{-1/2}`); `wtip_env_lobe`: `‖W(-κσ)‖ (1+|σ|) ≤ Cg' (1+|σ|)^{-3/2}` for `σ ≤ 0` from `airyEnv`'s decay.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

theorem lobe_integral_clause {lo X0 : ℝ} (hlo : lo ≤ X0) {σ σ' G : ℝ → ℝ} {a Cg : ℝ} (hCg : 0 ≤ Cg)
    (hσ : ∀ x ∈ Icc lo X0, HasDerivAt σ (σ' x) x) (hσ'c : ContinuousOn σ' (Icc lo X0))
    (ha : ∀ x ∈ Icc lo X0, 1 ≤ a - σ x)
    (hG : ∀ x ∈ Icc lo X0, G x ≤ Cg * (a - σ x) ^ (-(3 / 2) : ℝ) * σ' x)
    (hGi : IntervalIntegrable G volume lo X0) :
    ∫ x in lo..X0, G x ≤ 2 * Cg := by
  have hσc : ContinuousOn σ (Icc lo X0) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ Icc lo X0, 0 < a - σ x := fun x hx => lt_of_lt_of_le one_pos (ha x hx)
  set F' : ℝ → ℝ := fun x => (a - σ x) ^ (-(3 / 2) : ℝ) * σ' x with hF'
  have hF'c : ContinuousOn F' (Icc lo X0) :=
    (((continuousOn_const.sub hσc).rpow_const fun x hx => Or.inl (hpos x hx).ne')).mul hσ'c
  have hder : ∀ x ∈ uIcc lo X0, HasDerivAt (fun y => 2 * (a - σ y) ^ (-(1 / 2) : ℝ)) (F' x) x := by
    intro x hx
    rw [uIcc_of_le hlo] at hx
    have h1 : HasDerivAt (fun y => a - σ y) (-(σ' x)) x := (hσ x hx).const_sub a
    have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hpos x hx).ne')
    have h3 := h2.const_mul 2
    convert h3 using 1
    simp only [hF']
    have : (-(1 / 2 : ℝ)) - 1 = -(3 / 2) := by norm_num
    rw [this]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hF'c.intervalIntegrable_of_Icc hlo)
  have hmono : ∫ x in lo..X0, G x ≤ ∫ x in lo..X0, Cg * F' x := by
    refine intervalIntegral.integral_mono_on hlo hGi ((hF'c.intervalIntegrable_of_Icc hlo).const_mul Cg) fun x hx => ?_
    have := hG x hx
    simp only [hF']
    linarith [this, mul_assoc Cg ((a - σ x) ^ (-(3 / 2) : ℝ)) (σ' x)]
  rw [intervalIntegral.integral_const_mul, hFTC] at hmono
  refine hmono.trans ?_
  have hb0 : 0 ≤ (a - σ lo) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (hpos lo ⟨le_rfl, hlo⟩).le _
  have hb1 : (a - σ X0) ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (ha X0 ⟨hlo, le_rfl⟩) (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left (show 2 * (a - σ X0) ^ (-(1 / 2) : ℝ) - 2 * (a - σ lo) ^ (-(1 / 2) : ℝ) ≤ 2 by linarith) hCg]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.lobe_integral_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lobe_integral_clause

lemma exp_decay_aux {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-(m * t ^ (3 / 2 : ℝ))) ≤ 2 + 1 / m := by
  set z : ℝ := m * t ^ (3 / 2 : ℝ) with hz
  have hz0 : 0 ≤ z := by have := Real.rpow_nonneg ht (3 / 2 : ℝ); positivity
  have h1 : Real.exp (-z) ≤ 1 / (1 + z) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp z])
  have h2 : t ≤ 1 + t ^ (3 / 2 : ℝ) := by
    by_cases h : t ≤ 1
    · linarith [Real.rpow_nonneg ht (3 / 2 : ℝ)]
    · push Not at h
      have : t ^ (1 : ℝ) ≤ t ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
      rw [Real.rpow_one] at this; linarith
  have h3 : 1 + t ≤ (2 + 1 / m) * (1 + z) := by
    have e : t ^ (3 / 2 : ℝ) = z / m := by rw [hz]; field_simp
    have : 1 / m * z = z / m := by ring
    nlinarith only [h2, e, this, hz0, one_div_pos.2 hm]
  calc (1 + t) * Real.exp (-z) ≤ (1 + t) * (1 / (1 + z)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (1 + t) / (1 + z) := by ring
    _ ≤ 2 + 1 / m := by rw [div_le_iff₀ (by linarith)]; linarith

/-- `E8` (i) on the lobe `σ ≤ 0` (`u = -κσ ≥ 0`): the weight decays, `‖W(-κσ)‖ (1+|σ|) ≤ Cg' (1+|σ|)^{-3/2}`. -/
theorem wtip_env_lobe {P : UpperParams} {c d C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) (s : ℝ) (hs : s ≤ 0) :
    ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ * (1 + |s|) ≤
      (C * (min 1 kappaComb) ^ (-(3 / 2) : ℝ) * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ)))) *
        (1 + |s|) ^ (-(3 / 2) : ℝ) := by
  have hκ := kappaComb_pos
  set k0 := min 1 kappaComb with hk0
  have hk0p : 0 < k0 := lt_min one_pos hκ
  have hk01 : k0 ≤ 1 := min_le_left _ _
  have hk0k : k0 ≤ kappaComb := min_le_right _ _
  set t : ℝ := -s with ht
  have ht0 : 0 ≤ t := by linarith
  have habs : |s| = t := by rw [abs_of_nonpos hs]
  have hu : (-(kappaComb * s) : ℝ) = kappaComb * t := by rw [ht]; ring
  have h1 := h (((-(kappaComb * s) : ℝ)) : ℂ)
  rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), airyEnv_ofReal_nonneg (by positivity)] at h1
  rw [hu, habs]
  have hlow : k0 * (1 + t) ≤ 1 + kappaComb * t := by nlinarith
  have hrp : (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) ≤ (k0 * (1 + t)) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
  rw [Real.mul_rpow hk0p.le (by positivity)] at hrp
  have hm : 0 < (4 / 3) * kappaComb ^ (3 / 2 : ℝ) := by positivity
  have hex : Real.exp (-(4 / 3) * (kappaComb * t) ^ (3 / 2 : ℝ)) = Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) := by
    rw [Real.mul_rpow hκ.le ht0]; congr 1; ring
  rw [hex] at h1
  have hdec := exp_decay_aux hm ht0
  have hp0 : 0 ≤ (1 + t) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hq : 0 ≤ (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hE0 : 0 ≤ Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) := (Real.exp_pos _).le
  calc ‖Wtip P c d (((kappaComb * t : ℝ)) : ℂ)‖ * (1 + t) ≤
        C * (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) * Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) * (1 + t) := by
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) * ((1 + t) * Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ)))) := by ring
    _ ≤ C * (k0 ^ (-(3 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ))) := by
        have h5 : 0 ≤ (1 + t) * Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) := by positivity
        have h6 : C * (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) ≤ C * (k0 ^ (-(3 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrp hC
        exact mul_le_mul h6 hdec h5 (by positivity)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_env_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_env_lobe

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `E8` (i) on the lobe `σ ≤ 0` (`u = -κσ ≥ 0`): the weight decays, `‖W(-κσ)‖ (1+|σ|) ≤ Cg' (1+|σ|)^{-3/2}`. -/
theorem wtip_env_lobeOf (D : UpperDatum) {P : UpperParams} {c d C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℂ, ‖UpperE8.WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) (s : ℝ) (hs : s ≤ 0) :
    ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ * (1 + |s|) ≤
      (C * (min 1 kappaComb) ^ (-(3 / 2) : ℝ) * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ)))) *
        (1 + |s|) ^ (-(3 / 2) : ℝ) := by
  have hκ := kappaComb_pos
  set k0 := min 1 kappaComb with hk0
  have hk0p : 0 < k0 := lt_min one_pos hκ
  have hk01 : k0 ≤ 1 := min_le_left _ _
  have hk0k : k0 ≤ kappaComb := min_le_right _ _
  set t : ℝ := -s with ht
  have ht0 : 0 ≤ t := by linarith
  have habs : |s| = t := by rw [abs_of_nonpos hs]
  have hu : (-(kappaComb * s) : ℝ) = kappaComb * t := by rw [ht]; ring
  have h1 := h (((-(kappaComb * s) : ℝ)) : ℂ)
  rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), airyEnv_ofReal_nonneg (by positivity)] at h1
  rw [hu, habs]
  have hlow : k0 * (1 + t) ≤ 1 + kappaComb * t := by nlinarith
  have hrp : (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) ≤ (k0 * (1 + t)) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
  rw [Real.mul_rpow hk0p.le (by positivity)] at hrp
  have hm : 0 < (4 / 3) * kappaComb ^ (3 / 2 : ℝ) := by positivity
  have hex : Real.exp (-(4 / 3) * (kappaComb * t) ^ (3 / 2 : ℝ)) = Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) := by
    rw [Real.mul_rpow hκ.le ht0]; congr 1; ring
  rw [hex] at h1
  have hdec := exp_decay_aux hm ht0
  have hp0 : 0 ≤ (1 + t) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hq : 0 ≤ (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hE0 : 0 ≤ Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) := (Real.exp_pos _).le
  calc ‖UpperE8.WtipOf D P c d (((kappaComb * t : ℝ)) : ℂ)‖ * (1 + t) ≤
        C * (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) * Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) * (1 + t) := by
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) * ((1 + t) * Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ)))) := by ring
    _ ≤ C * (k0 ^ (-(3 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) * (2 + 1 / ((4 / 3) * kappaComb ^ (3 / 2 : ℝ))) := by
        have h5 : 0 ≤ (1 + t) * Real.exp (-(((4 / 3) * kappaComb ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ))) := by positivity
        have h6 : C * (1 + kappaComb * t) ^ (-(3 / 2) : ℝ) ≤ C * (k0 ^ (-(3 / 2) : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrp hC
        exact mul_le_mul h6 hdec h5 (by positivity)
    _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_env_lobeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_env_lobeOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
