module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBk
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint

/-!
# FIVE-U assembly A4, Mid cells: size of the Airy zeros and of a cell

`2.5 k^{2/3} ≤ |a_k| ≤ Kz k^{2/3}` (`k ≥ 2`), and on the cell of `a_n` (`n ≥ 2`): `n^{2/3} ≤ v ≤ Kv n^{2/3}`.
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidZ

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 UpperA4MidGeom

theorem zero_two_sided : ∃ Kz : ℝ, 1 ≤ Kz ∧ ∀ k : ℕ, 2 ≤ k →
    5 / 2 * (k : ℝ) ^ (2 / 3 : ℝ) ≤ |airyZero k| ∧ |airyZero k| ≤ Kz * (k : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨cs, Cs, hcs, hCs, h⟩ := airySite_two_sided
  have hκ := kappaComb_pos
  refine ⟨max 1 (kappaComb * Cs), le_max_left _ _, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hp : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hk0 : (0 : ℝ) < k := by linarith
  refine ⟨?_, ?_⟩
  · have h1 := airyCft_abs_sq_ge hk
    have hsq : ((k : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (k : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
    have h2 : (5 / 2 * (k : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤ |airyZero k| ^ 2 := by
      rw [sq_abs, mul_pow, hsq]; nlinarith only [h1]
    by_contra hlt
    push Not at hlt
    nlinarith only [h2, abs_nonneg (airyZero k), hp, hlt]
  · rw [abs_airyZero_eq k (by omega)]
    calc kappaComb * airySite k ≤ kappaComb * (Cs * (k : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h k hk).2 hκ.le
      _ = (kappaComb * Cs) * (k : ℝ) ^ (2 / 3 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le

theorem cell_two_sided : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ n : ℕ, 2 ≤ n → ∀ v : ℝ, AiryCell n v →
    (n : ℝ) ^ (2 / 3 : ℝ) ≤ v ∧ v ≤ Kv * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨Kz, hKz, h⟩ := zero_two_sided
  refine ⟨2 * Kz, by linarith, fun n hn v hv => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hl, hu⟩ := h n hn
  obtain ⟨hl1, hu1⟩ := h (n + 1) (by omega)
  have hmono : |airyZero n| ≤ |airyZero (n + 1)| := (abs_airy_lt (by omega) (by omega)).le
  have hm1 : 0 ≤ |airyZero (n - 1)| := abs_nonneg _
  have hq : ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
    calc ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (n : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 2 ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
          have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this hp.le
  refine ⟨by linarith [hv.1], ?_⟩
  have := hv.2
  have hKq : Kz * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ Kz * (2 * (n : ℝ) ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  nlinarith only [this, hu1, hmono, hKq]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidZ.cell_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_two_sided

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidZ.zero_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_two_sided

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidZ
