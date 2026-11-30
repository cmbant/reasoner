module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Lin

/-!
# FIVE-U package E6, step F4: the integral of the shifted-log difference over the central cells

`intP_bound`: for `|b|, |ς| ≤ 3/4`, `|∫_{-3/2}^{3/2} (log((u+b)²) - log((u+ς)²)) du| ≤ 3 |b - ς|`.
This is the contribution of the singularity shift (the zero `a_*` of `s - x` against the zero `n - ς` of the linear
model) to the central cells.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open scoped Real

lemma intervalIntegrable_log_add (c a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => Real.log (u + c)) MeasureTheory.volume a b := by
  have := (intervalIntegral.intervalIntegrable_log' (a := a + c) (b := b + c)).comp_add_right c
  simpa using this

lemma integral_logsq_shift (b : ℝ) :
    ∫ u in (-(3 / 2 : ℝ))..(3 / 2), Real.log ((u + b) ^ 2) = 2 * ((3 / 2 + b) * Real.log (3 / 2 + b) +
      (3 / 2 - b) * Real.log (3 / 2 - b) - 3) := by
  have : ∀ u : ℝ, Real.log ((u + b) ^ 2) = 2 * Real.log (u + b) := fun u => by
    rw [Real.log_pow]; push_cast; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, integral_log_shift]
  ring

/-- `Φ(c) = (3/2 + c) log(3/2 + c) + (3/2 - c) log(3/2 - c)`. -/
noncomputable def PhiC (c : ℝ) : ℝ := (3 / 2 + c) * Real.log (3 / 2 + c) + (3 / 2 - c) * Real.log (3 / 2 - c)

lemma PhiC_lip {b ς : ℝ} (hb : |b| ≤ 3 / 4) (hς : |ς| ≤ 3 / 4) : |PhiC b - PhiC ς| ≤ 2 * |b - ς| := by
  have hd : ∀ c ∈ Icc (-(3 / 4 : ℝ)) (3 / 4), HasDerivAt PhiC (Real.log (3 / 2 + c) - Real.log (3 / 2 - c)) c := by
    intro c hc
    have p1 : (3 / 2 + c) ≠ 0 := by linarith [hc.1]
    have p2 : (3 / 2 - c) ≠ 0 := by linarith [hc.2]
    have hf1 : HasDerivAt (fun c : ℝ => 3 / 2 + c) 1 c := by simpa using (hasDerivAt_id c).const_add (3 / 2 : ℝ)
    have hf2 : HasDerivAt (fun c : ℝ => 3 / 2 - c) (-1) c := by simpa using (hasDerivAt_id c).const_sub (3 / 2 : ℝ)
    have h1 : HasDerivAt (fun c : ℝ => (3 / 2 + c) * Real.log (3 / 2 + c))
        (1 * Real.log (3 / 2 + c) + (3 / 2 + c) * (1 / (3 / 2 + c))) c := hf1.mul (hf1.log p1)
    have h2 : HasDerivAt (fun c : ℝ => (3 / 2 - c) * Real.log (3 / 2 - c))
        ((-1) * Real.log (3 / 2 - c) + (3 / 2 - c) * ((-1) / (3 / 2 - c))) c := hf2.mul (hf2.log p2)
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    have e1 : (3 / 2 + c) * (1 / (3 / 2 + c)) = 1 := mul_one_div_cancel p1
    have e2 : (3 / 2 - c) * ((-1) / (3 / 2 - c)) = -1 := by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self p2]; ring
    linarith [e1, e2]
  have hbd : ∀ c ∈ Icc (-(3 / 4 : ℝ)) (3 / 4), ‖Real.log (3 / 2 + c) - Real.log (3 / 2 - c)‖ ≤ 2 := by
    intro c hc
    have p1 : 0 < 3 / 2 + c := by linarith [hc.1]
    have p2 : 0 < 3 / 2 - c := by linarith [hc.2]
    rw [Real.norm_eq_abs, ← Real.log_div p1.ne' p2.ne']
    have hr : 0 < (3 / 2 + c) / (3 / 2 - c) := div_pos p1 p2
    have hr1 : (3 / 2 + c) / (3 / 2 - c) ≤ 3 := by
      rw [div_le_iff₀ p2]; linarith [hc.1, hc.2]
    have hr2 : 1 / 3 ≤ (3 / 2 + c) / (3 / 2 - c) := by
      rw [le_div_iff₀ p2]; linarith [hc.1, hc.2]
    have l1 := Real.log_le_sub_one_of_pos hr
    have l2 := Real.one_sub_inv_le_log_of_pos hr
    have : ((3 / 2 + c) / (3 / 2 - c))⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ hr (by norm_num)]; linarith
    rw [abs_le]; constructor <;> linarith
  have hb' : b ∈ Icc (-(3 / 4 : ℝ)) (3 / 4) := abs_le.mp hb
  have hς' : ς ∈ Icc (-(3 / 4 : ℝ)) (3 / 4) := abs_le.mp hς
  have := (convex_Icc (-(3 / 4 : ℝ)) (3 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := PhiC)
    (f' := fun c => Real.log (3 / 2 + c) - Real.log (3 / 2 - c)) (C := 2)
    (fun c hc => (hd c hc).hasDerivWithinAt) hbd hς' hb'
  simpa [Real.norm_eq_abs, abs_sub_comm] using this

lemma intervalIntegrable_Pu (b ς : ℝ) :
    IntervalIntegrable (fun u : ℝ => Real.log ((u + b) ^ 2) - Real.log ((u + ς) ^ 2)) volume (-(3 / 2)) (3 / 2) := by
  have h1 : IntervalIntegrable (fun u : ℝ => Real.log ((u + b) ^ 2)) volume (-(3 / 2)) (3 / 2) := by
    have : ∀ u : ℝ, Real.log ((u + b) ^ 2) = 2 * Real.log (u + b) := fun u => by
      rw [Real.log_pow]; push_cast; ring
    simp_rw [this]
    exact (intervalIntegrable_log_add b _ _).const_mul 2
  have h2 : IntervalIntegrable (fun u : ℝ => Real.log ((u + ς) ^ 2)) volume (-(3 / 2)) (3 / 2) := by
    have : ∀ u : ℝ, Real.log ((u + ς) ^ 2) = 2 * Real.log (u + ς) := fun u => by
      rw [Real.log_pow]; push_cast; ring
    simp_rw [this]
    exact (intervalIntegrable_log_add ς _ _).const_mul 2
  exact h1.sub h2

theorem intP_bound {b ς : ℝ} (hb : |b| ≤ 3 / 4) (hς : |ς| ≤ 3 / 4) :
    |∫ u in (-(3 / 2 : ℝ))..(3 / 2), (Real.log ((u + b) ^ 2) - Real.log ((u + ς) ^ 2))| ≤ 4 * |b - ς| := by
  have i1 : IntervalIntegrable (fun u : ℝ => Real.log ((u + b) ^ 2)) volume (-(3 / 2)) (3 / 2) := by
    have : ∀ u : ℝ, Real.log ((u + b) ^ 2) = 2 * Real.log (u + b) := fun u => by
      rw [Real.log_pow]; push_cast; ring
    simp_rw [this]
    exact (intervalIntegrable_log_add b _ _).const_mul 2
  have i2 : IntervalIntegrable (fun u : ℝ => Real.log ((u + ς) ^ 2)) volume (-(3 / 2)) (3 / 2) := by
    have : ∀ u : ℝ, Real.log ((u + ς) ^ 2) = 2 * Real.log (u + ς) := fun u => by
      rw [Real.log_pow]; push_cast; ring
    simp_rw [this]
    exact (intervalIntegrable_log_add ς _ _).const_mul 2
  rw [intervalIntegral.integral_sub i1 i2, integral_logsq_shift, integral_logsq_shift]
  have := PhiC_lip hb hς
  unfold PhiC at this
  have e : 2 * ((3 / 2 + b) * Real.log (3 / 2 + b) + (3 / 2 - b) * Real.log (3 / 2 - b) - 3) -
      2 * ((3 / 2 + ς) * Real.log (3 / 2 + ς) + (3 / 2 - ς) * Real.log (3 / 2 - ς) - 3) =
      2 * ((3 / 2 + b) * Real.log (3 / 2 + b) + (3 / 2 - b) * Real.log (3 / 2 - b) -
        ((3 / 2 + ς) * Real.log (3 / 2 + ς) + (3 / 2 - ς) * Real.log (3 / 2 - ς))) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.intP_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intP_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
