module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho

/-! # A5 step R4 (odd-Laurent expansion): `w^{-3/2} H(w)` has no constant term

For `H ∈ C²` with `|H''| ≤ M` on `[0,t]`:
`w^{-3/2} H(w) = H(0) w^{-3/2} + H'(0) w^{-1/2} + O(M w^{1/2})`, and the derivative satisfies
`(w^{-3/2} H)' = -(3/2) H(0) w^{-5/2} - (1/2) H'(0) w^{-3/2} + O(M w^{-1/2})`.
Class: proved. -/

@[expose] public section

open Set Filter Topology

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurent

open UpperA5FPRho

private theorem rp_aux {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2) : ℝ) * t = t ^ (-(1 / 2) : ℝ) ∧ t ^ (-(5 / 2) : ℝ) * t = t ^ (-(3 / 2) : ℝ) ∧
    t ^ (-(1 / 2) : ℝ) * t = t ^ (1 / 2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← Real.rpow_add_one ht.ne']; norm_num

/-- The two-term expansion of `w^{-3/2} H(w)`. -/
theorem laurent_remainder {H : ℝ → ℝ} (hH : ContDiff ℝ 2 H) {M t : ℝ} (ht : 0 < t)
    (hM : ∀ z ∈ uIcc 0 t, |deriv (deriv H) z| ≤ M) :
    |t ^ (-(3 / 2) : ℝ) * H t - H 0 * t ^ (-(3 / 2) : ℝ) - deriv H 0 * t ^ (-(1 / 2) : ℝ)| ≤
      M * t ^ (1 / 2 : ℝ) := by
  obtain ⟨-, h2⟩ := taylor_two hH hM
  obtain ⟨e1, e2, e3⟩ := rp_aux ht
  have hp : 0 < t ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos ht _
  have : t ^ (-(3 / 2) : ℝ) * H t - H 0 * t ^ (-(3 / 2) : ℝ) - deriv H 0 * t ^ (-(1 / 2) : ℝ) =
      t ^ (-(3 / 2) : ℝ) * (H t - H 0 - deriv H 0 * t) := by
    rw [← e1]; ring
  rw [this, abs_mul, abs_of_pos hp]
  have h3 : t ^ (-(3 / 2) : ℝ) * (M * t ^ 2) = M * t ^ (1 / 2 : ℝ) := by
    rw [← e3, ← e1]; ring
  rw [← h3]
  exact mul_le_mul_of_nonneg_left h2 hp.le

/-- The derivative of `w^{-3/2} H(w)` and its two-term expansion. -/
theorem laurent_deriv_remainder {H : ℝ → ℝ} (hH : ContDiff ℝ 2 H) {M t : ℝ} (ht : 0 < t)
    (hM : ∀ z ∈ uIcc 0 t, |deriv (deriv H) z| ≤ M) :
    HasDerivAt (fun w : ℝ => w ^ (-(3 / 2) : ℝ) * H w)
      (-(3 / 2) * t ^ (-(5 / 2) : ℝ) * H t + t ^ (-(3 / 2) : ℝ) * deriv H t) t ∧
    |(-(3 / 2) * t ^ (-(5 / 2) : ℝ) * H t + t ^ (-(3 / 2) : ℝ) * deriv H t) -
        (-(3 / 2) * H 0 * t ^ (-(5 / 2) : ℝ) - 1 / 2 * deriv H 0 * t ^ (-(3 / 2) : ℝ))| ≤
      5 / 2 * M * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨h1, h2⟩ := taylor_two hH hM
  obtain ⟨e1, e2, e3⟩ := rp_aux ht
  have hp : 0 < t ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos ht _
  have hp5 : 0 < t ^ (-(5 / 2) : ℝ) := Real.rpow_pos_of_pos ht _
  refine ⟨?_, ?_⟩
  · have hd := (Real.hasDerivAt_rpow_const (p := (-(3 / 2) : ℝ)) (Or.inl ht.ne')).mul
      ((hH.differentiable (by norm_num)) t).hasDerivAt
    convert hd using 1
    norm_num
  · have eq : (-(3 / 2) * t ^ (-(5 / 2) : ℝ) * H t + t ^ (-(3 / 2) : ℝ) * deriv H t) -
        (-(3 / 2) * H 0 * t ^ (-(5 / 2) : ℝ) - 1 / 2 * deriv H 0 * t ^ (-(3 / 2) : ℝ)) =
        t ^ (-(3 / 2) : ℝ) * (deriv H t - deriv H 0) -
          3 / 2 * t ^ (-(5 / 2) : ℝ) * (H t - H 0 - deriv H 0 * t) := by
      rw [← e2]; ring
    rw [eq]
    have ha : |t ^ (-(3 / 2) : ℝ) * (deriv H t - deriv H 0)| ≤ M * t ^ (-(1 / 2) : ℝ) := by
      rw [abs_mul, abs_of_pos hp]
      have : M * t ^ (-(1 / 2) : ℝ) = t ^ (-(3 / 2) : ℝ) * (M * |t|) := by
        rw [abs_of_pos ht, ← e1]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 hp.le
    have hb : |3 / 2 * t ^ (-(5 / 2) : ℝ) * (H t - H 0 - deriv H 0 * t)| ≤
        3 / 2 * M * t ^ (-(1 / 2) : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have : 3 / 2 * M * t ^ (-(1 / 2) : ℝ) = 3 / 2 * t ^ (-(5 / 2) : ℝ) * (M * t ^ 2) := by
        rw [← e1, ← e2]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ |t ^ (-(3 / 2) : ℝ) * (deriv H t - deriv H 0)| +
          |3 / 2 * t ^ (-(5 / 2) : ℝ) * (H t - H 0 - deriv H 0 * t)| := abs_sub _ _
      _ ≤ _ := by linarith only [ha, hb]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurent.laurent_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms laurent_remainder

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurent.laurent_deriv_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms laurent_deriv_remainder

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurent
