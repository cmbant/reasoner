module

public import FormalResearch.Special.AiryGclClosed
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Airy continuum potential as a logarithmic integral

The cubic counting coordinate reduces the Airy potential to a polynomial times a logarithm.
The fundamental theorem can then be applied on each side of the logarithmic singularity.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.Special

private noncomputable def countW (w : ℝ) : ℝ := 2 / (3 * π) * w ^ 3

private lemma countW_airyW {a : ℝ} (ha : 0 ≤ a) : countW (airyW a) = a := by
  rw [countW, airyW_cube ha]
  field_simp [Real.pi_ne_zero]

private lemma airyCell_countW {w : ℝ} (hw : 0 ≤ w) : airyCell (countW w) = w ^ 2 := by
  unfold countW airyCell airyKap
  have hπ : 0 < 3 * π / 2 := by positivity
  have heq : (2 / (3 * π) : ℝ) = (3 * π / 2)⁻¹ := by ring
  rw [Real.mul_rpow (by positivity) (pow_nonneg hw _), heq, ← mul_assoc,
    ← Real.mul_rpow hπ.le (inv_nonneg.mpr hπ.le), mul_inv_cancel₀ hπ.ne', Real.one_rpow, one_mul,
    ← Real.rpow_natCast_mul hw]
  norm_num [Real.rpow_natCast]

private lemma continuous_countW : Continuous countW :=
  continuous_const.mul (continuous_id.pow 3)

private lemma hasDerivAt_countW (w : ℝ) : HasDerivAt countW (2 / π * w ^ 2) w := by
  refine ((hasDerivAt_pow 3 w).const_mul (2 / (3 * π))).congr_deriv ?_
  norm_num
  ring

private lemma intervalIntegrable_weighted_log (a b t : ℝ) :
    IntervalIntegrable (fun w : ℝ => 4 / π * w ^ 2 * Real.log (t + w ^ 2)) volume a b := by
  have hA : AnalyticOnNhd ℝ (fun w : ℝ => t + w ^ 2) (uIcc a b) :=
    analyticOnNhd_const.add (analyticOnNhd_id.pow 2)
  exact hA.meromorphicOn.intervalIntegrable_log.continuousOn_mul
    (continuous_const.mul (continuous_id.pow 2)).continuousOn

private lemma airy_log_substitution {a t : ℝ} (ha : 0 ≤ a) :
    (∫ ν in 0..a, 2 * Real.log (t + airyCell ν)) =
      ∫ w in 0..airyW a, 4 / π * w ^ 2 * Real.log (t + w ^ 2) := by
  have hw : 0 ≤ airyW a := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha _)
  have hd := integral_comp_mul_deriv_of_deriv_nonneg (g := fun ν => 2 * Real.log (t + airyCell ν))
    (a := 0) (b := airyW a) continuous_countW.continuousOn
    (fun w _ => hasDerivAt_countW w)
    (fun w _ => by positivity : ∀ w ∈ Ioo (min 0 (airyW a)) (max 0 (airyW a)),
      0 ≤ 2 / π * w ^ 2)
  rw [countW_airyW ha] at hd
  have hc : countW 0 = 0 := by simp [countW]
  rw [hc] at hd
  rw [← hd]
  apply integral_congr
  intro w hw'
  rw [uIcc_of_le hw] at hw'
  simp only [Function.comp_apply, airyCell_countW hw'.1]
  ring

/-- `ctu:tip-kernel` (1), Airy continuum. The logarithmic density is integrable up to
any nonnegative finite count, also when its argument vanishes at or before that count. -/
theorem intervalIntegrable_airy_log {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    IntervalIntegrable (fun ν => 2 * Real.log (t + airyCell ν)) volume 0 a := by
  have hw : 0 ≤ airyW a := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha _)
  have hd := integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun ν => 2 * Real.log (t + airyCell ν)) (a := 0) (b := airyW a)
    continuous_countW.continuousOn (fun w _ => hasDerivAt_countW w)
    (fun w _ => by positivity : ∀ w ∈ Ioo (min 0 (airyW a)) (max 0 (airyW a)),
      0 ≤ 2 / π * w ^ 2)
  rw [countW_airyW ha] at hd
  have hc : countW 0 = 0 := by simp [countW]
  rw [hc] at hd
  rw [← hd]
  refine (intervalIntegrable_weighted_log 0 (airyW a) t).congr ?_
  intro w hw'
  have hw'' : 0 ≤ w := by
    have hm := uIoc_subset_uIcc hw'
    rw [uIcc_of_le hw] at hm
    exact hm.1
  simp only [Function.comp_apply, airyCell_countW hw'']
  ring

private noncomputable def posPrimitive (t w : ℝ) : ℝ :=
  4 / (3 * π) * (w ^ 3 * Real.log (t + w ^ 2) - 2 / 3 * w ^ 3 +
     2 * t * (w - √t * Real.arctan (w / √t)))

private lemma posPrimitive_deriv {t : ℝ} (ht : 0 < t) (w : ℝ) :
    HasDerivAt (posPrimitive t) (4 / π * w ^ 2 * Real.log (t + w ^ 2)) w := by
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have ht' : (√t) ^ 2 = t := Real.sq_sqrt ht.le
  have hp : 0 < t + w ^ 2 := by positivity
  have hW := hasDerivAt_id w
  have h2 := hasDerivAt_pow 2 w
  have h3 := hasDerivAt_pow 3 w
  have hL := (h2.const_add t).log hp.ne'
  have hA := (hW.div_const (√t)).arctan
  refine (((h3.mul hL).sub (h3.const_mul (2 / 3))).add
    ((hW.sub (hA.const_mul (√t))).const_mul (2 * t))).const_mul (4 / (3 * π)) |>.congr_deriv ?_
  have hDen : 1 + (w / √t) ^ 2 = (t + w ^ 2) / t := by
    rw [div_pow, ht']
    field_simp
  simp only [id, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
  rw [hDen]
  field_simp [hs.ne', ht.ne', hp.ne', Real.pi_ne_zero]
  ring

private lemma posPrimitive_airyW {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    posPrimitive t (airyW a) = airyGcl a t := by
  rw [posPrimitive, airyGcl, airyPcl, ite_eq_left ht, airyW_sq ha, airyW_cube ha]
  field_simp [Real.pi_ne_zero]
  ring

private noncomputable def zeroPrimitive (w : ℝ) : ℝ :=
  4 / (3 * π) * (2 * (w ^ 2 * (w * Real.log w)) - 2 / 3 * w ^ 3)

private lemma zeroPrimitive_continuous : Continuous zeroPrimitive :=
  continuous_const.mul
    ((continuous_const.mul ((continuous_id.pow 2).mul Real.continuous_mul_log)).sub
      (continuous_const.mul (continuous_id.pow 3)))

private lemma zeroPrimitive_deriv {w : ℝ} (hw : 0 < w) :
    HasDerivAt zeroPrimitive (4 / π * w ^ 2 * Real.log (0 + w ^ 2)) w := by
  have hW := hasDerivAt_id w
  have h2 := hasDerivAt_pow 2 w
  have h3 := hasDerivAt_pow 3 w
  have hL := Real.hasDerivAt_log hw.ne'
  refine ((((h2.mul (hW.mul hL)).const_mul 2).sub (h3.const_mul (2 / 3))).const_mul
    (4 / (3 * π))).congr_deriv ?_
  simp only [id, Pi.mul_apply, zero_add, Real.log_pow, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
  field_simp [hw.ne', Real.pi_ne_zero]
  ring

private lemma zeroPrimitive_airyW {a : ℝ} (ha : 0 ≤ a) :
    zeroPrimitive (airyW a) = airyGcl a 0 := by
  have hpow : ∀ w : ℝ, 2 * (w ^ 2 * (w * Real.log w)) = w ^ 3 * Real.log (w ^ 2) := by
    intro w
    rw [Real.log_pow]
    push_cast
    ring
  simp only [zeroPrimitive, airyGcl, mul_zero, zero_add]
  rw [hpow, airyW_sq ha, airyW_cube ha]
  field_simp [Real.pi_ne_zero]
  ring

private noncomputable def negPrimitive (v w : ℝ) : ℝ :=
  4 / (3 * π) * ((w ^ 3 - v ^ 3) * Real.log (w - v) +
     (w ^ 3 + v ^ 3) * Real.log (w + v) - 2 / 3 * w ^ 3 - 2 * v ^ 2 * w)

private lemma negPrimitive_continuousOn (v : ℝ) : ContinuousOn (negPrimitive v) (Ici 0) := by
  have h1 : Continuous fun w : ℝ => (w ^ 2 + w * v + v ^ 2) * ((w - v) * Real.log (w - v)) :=
    (by fun_prop : Continuous fun w : ℝ => w ^ 2 + w * v + v ^ 2).mul
      (Real.continuous_mul_log.comp (continuous_id.sub continuous_const))
  have h2 : Continuous fun w : ℝ => (w ^ 2 - w * v + v ^ 2) * ((w + v) * Real.log (w + v)) :=
    (by fun_prop : Continuous fun w : ℝ => w ^ 2 - w * v + v ^ 2).mul
      (Real.continuous_mul_log.comp (continuous_id.add continuous_const))
  apply Continuous.continuousOn
  have h3 : Continuous fun w : ℝ => 2 / 3 * w ^ 3 := by fun_prop
  have h4 : Continuous fun w : ℝ => 2 * v ^ 2 * w := by fun_prop
  refine (((h1.add h2).sub h3).sub h4).const_mul (4 / (3 * π)) |>.congr ?_
  intro w
  simp only [negPrimitive, Pi.add_apply, Pi.sub_apply]
  ring

private lemma negPrimitive_deriv {v w : ℝ} (hv : 0 < v) (hw : 0 ≤ w) (h : w ≠ v) :
    HasDerivAt (negPrimitive v) (4 / π * w ^ 2 * Real.log (-v ^ 2 + w ^ 2)) w := by
  have hm : w - v ≠ 0 := sub_ne_zero.mpr h
  have hp : w + v ≠ 0 := (by positivity : 0 < w + v).ne'
  have hW := hasDerivAt_id w
  have h3 := hasDerivAt_pow 3 w
  have hL := (hW.sub_const v).log hm
  have hR := (hW.add_const v).log hp
  refine (((((h3.sub_const (v ^ 3)).mul hL).add ((h3.add_const (v ^ 3)).mul hR)).sub
    (h3.const_mul (2 / 3))).sub (hW.const_mul (2 * v ^ 2))).const_mul (4 / (3 * π))
      |>.congr_deriv ?_
  rw [show -v ^ 2 + w ^ 2 = (w - v) * (w + v) by ring, Real.log_mul hm hp]
  simp only [id, Nat.cast_ofNat, Nat.reduceSubDiff]
  field_simp [hm, hp, Real.pi_ne_zero]
  ring

private lemma negPrimitive_zero (v : ℝ) : negPrimitive v 0 = 0 := by
  simp only [negPrimitive, zero_sub, zero_add,
    Real.log_neg_eq_log, mul_zero, sub_zero]
  ring

private lemma negPrimitive_airyW {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (h : airyW a ≠ v) :
    negPrimitive v (airyW a) = airyGcl a (-v ^ 2) := by
  have hw : 0 ≤ airyW a := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha _)
  have ht : -(v ^ 2) < 0 := neg_neg_of_pos (pow_pos hv 2)
  have ht' : ¬ 0 < -(v ^ 2) := not_lt.mpr ht.le
  have hs : √(- -(v ^ 2)) = v := by rw [neg_neg, Real.sqrt_sq_eq_abs, abs_of_pos hv]
  have hp : airyW a + v ≠ 0 := (by positivity : 0 < airyW a + v).ne'
  have hm : airyW a - v ≠ 0 := sub_ne_zero.mpr h
  rw [negPrimitive, airyGcl, airyPcl, ite_eq_right ht', ite_eq_left ht, hs,
    ← airyW_sq ha, show -(v ^ 2) + airyW a ^ 2 = (airyW a - v) * (airyW a + v) by ring,
    Real.log_mul hm hp, Real.log_abs, Real.log_div hm hp]
  have ha' : a = 2 / (3 * π) * airyW a ^ 3 := (countW_airyW ha).symm
  generalize airyW a = w at ha' ⊢
  rw [ha']
  field_simp [Real.pi_ne_zero]
  ring

private lemma integral_neg_log {v b : ℝ} (hv : 0 < v) (hb : 0 ≤ b) :
    (∫ w in 0..b, 4 / π * w ^ 2 * Real.log (-v ^ 2 + w ^ 2)) = negPrimitive v b := by
  have hcont := negPrimitive_continuousOn v
  have hFTC : ∀ {a b' : ℝ}, 0 ≤ a → a ≤ b' → v ∉ Ioo a b' →
      (∫ w in a..b', 4 / π * w ^ 2 * Real.log (-v ^ 2 + w ^ 2)) =
        negPrimitive v b' - negPrimitive v a := by
    intro a b' ha hab hv'
    refine integral_eq_sub_of_hasDerivAt_of_le hab (hcont.mono fun w hw => ha.trans hw.1)
      (fun w hw => negPrimitive_deriv hv (ha.trans hw.1.le) (fun h => hv' (h ▸ hw)))
      (intervalIntegrable_weighted_log a b' _)
  by_cases h : b ≤ v
  · rw [hFTC le_rfl hb (fun hv' => (not_lt_of_ge h) hv'.2), negPrimitive_zero, sub_zero]
  · have hvb : v ≤ b := le_of_not_ge h
    rw [← integral_add_adjacent_intervals (intervalIntegrable_weighted_log 0 v _)
         (intervalIntegrable_weighted_log v b _),
       hFTC le_rfl hv.le (fun hx => lt_irrefl v hx.2),
       hFTC hv.le hvb (fun hx => lt_irrefl v hx.1), negPrimitive_zero]
    ring

/-- `ctu:tip-kernel` (1), Airy continuum. At a nonnegative finite count whose endpoint
is away from the logarithmic singularity, the closed Airy potential is the ordinary
logarithmic integral. Singularities in the interior are integrable. -/
theorem airyGcl_eq_integral {a t : ℝ} (ha : 0 ≤ a) (hts : t + airyCell a ≠ 0) :
    airyGcl a t = ∫ ν in 0..a, 2 * Real.log (t + airyCell ν) := by
  rw [airy_log_substitution ha]
  have hw : 0 ≤ airyW a := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha _)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · let v := √(-t)
    have hv : 0 < v := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have ht' : t = -v ^ 2 := by rw [show v ^ 2 = -t from Real.sq_sqrt (neg_nonneg.mpr ht.le), neg_neg]
    rw [ht', integral_neg_log hv hw]
    refine (negPrimitive_airyW ha hv ?_).symm
    intro heq
    apply hts
    rw [ht', ← airyW_sq ha, heq, neg_add_cancel]
  · rw [← zeroPrimitive_airyW ha,
      integral_eq_sub_of_hasDerivAt_of_le hw zeroPrimitive_continuous.continuousOn
        (fun w hw => zeroPrimitive_deriv hw.1) (intervalIntegrable_weighted_log 0 _ 0)]
    simp [zeroPrimitive]
  · rw [← posPrimitive_airyW ha ht,
      integral_eq_sub_of_hasDerivAt (fun w _ => posPrimitive_deriv ht w)
        (intervalIntegrable_weighted_log 0 _ t)]
    simp [posPrimitive]

/-- info: 'FormalResearch.Special.intervalIntegrable_airy_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervalIntegrable_airy_log

/-- info: 'FormalResearch.Special.airyGcl_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyGcl_eq_integral

end FormalResearch.Special
