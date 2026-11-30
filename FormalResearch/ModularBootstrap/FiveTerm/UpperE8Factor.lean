module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Eps

/-!
# FIVE-U package E8, part 5: the factors of `R_1` and their sum

For `k ≥ 2`, with `|a_k - u_k| ≤ K_d λ k^{-2/3}`, `ε_k² ≤ K_e λ`, `λ ≤ 1`:
`|((a_1 - u_k)² + ε_k²)/(a_1 - a_k)² - 1| ≤ (3 K_d + 2 (K_d² + K_e)) λ k^{-4/3}` (`factor_close`), using the separation
`|a_k - a_1| ≥ 0.9 k^{2/3}` (`airyZero_abs_sub_ge`); and every finite partial sum of `k^{-4/3}` over `k ≥ 2` is `≤ Z`
(`sum_rpow_le`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special

lemma rpow_third_cube {k : ℝ} (hk : 0 < k) : (k ^ (-(1 / 3) : ℝ)) ^ 3 = k⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le, show (-(1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) = -1 by norm_num,
    Real.rpow_neg_one]

lemma rpow_third_sq {k : ℝ} (hk : 0 < k) : (k ^ (-(1 / 3) : ℝ)) ^ 2 = k ^ (-(2 / 3) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num

lemma rpow_third_fourth {k : ℝ} (hk : 0 < k) : (k ^ (-(1 / 3) : ℝ)) ^ 4 = k ^ (-(4 / 3) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num

/-- The separation `|a_1 - a_k| · k^{-2/3} ≥ 9/10` for `k ≥ 2`. -/
lemma sep_first {k : ℕ} (hk : 2 ≤ k) : 9 / 10 ≤ |airyZero 1 - airyZero k| * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h := airyZero_abs_sub_ge (k := 1) (n := k) le_rfl (by omega) (by omega)
  have hm : ((max k 1 : ℕ) : ℝ) = k := by
    rw [max_eq_left (by omega)]
  rw [hm, abs_sub_comm (airyZero k) (airyZero 1)] at h
  have hab : |(k : ℝ) - ((1 : ℕ) : ℝ)| = (k : ℝ) - 1 := by
    rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
  rw [hab] at h
  set t := (k : ℝ) ^ (-(1 / 3) : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hk0 _
  have ht3 : t ^ 3 = (k : ℝ)⁻¹ := rpow_third_cube hk0
  rw [← rpow_third_sq hk0, ← ht]
  have hg : 1.8 * ((k : ℝ) - 1) * t ≤ |airyZero 1 - airyZero k| := h
  have h1 : (9 / 10 : ℝ) ≤ 1.8 * ((k : ℝ) - 1) * t * t ^ 2 := by
    have e : 1.8 * ((k : ℝ) - 1) * t * t ^ 2 = 1.8 - 1.8 * (k : ℝ)⁻¹ := by
      have : 1.8 * ((k : ℝ) - 1) * t * t ^ 2 = 1.8 * ((k : ℝ) - 1) * t ^ 3 := by ring
      rw [this, ht3]
      field_simp
    have hinv : (k : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hk2
    rw [e]
    linarith only [hinv]
  exact h1.trans (mul_le_mul_of_nonneg_right hg (by positivity))

/-- **A factor of `R_1`**. -/
lemma factor_close {k : ℕ} (hk : 2 ≤ k) {lm Kd Ke u e : ℝ} (hlm0 : 0 ≤ lm) (hlm1 : lm ≤ 1)
    (hKd : 0 ≤ Kd) (hKe : 0 ≤ Ke)
    (hδ : |airyZero k - u| ≤ Kd * lm * (k : ℝ) ^ (-(2 / 3) : ℝ)) (hε : e ^ 2 ≤ Ke * lm) :
    |((airyZero 1 - u) ^ 2 + e ^ 2) / (airyZero 1 - airyZero k) ^ 2 - 1| ≤
      (3 * Kd + 2 * (Kd ^ 2 + Ke)) * lm * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hne : airyZero 1 ≠ airyZero k := airyZero_ne_of_ne le_rfl (by omega) (by omega)
  have hmain := realFactor_sub_one_le (u := airyZero 1) (a := airyZero k) (s := u) (e := e) hne
  set v := (k : ℝ) ^ (-(2 / 3) : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hk0 _
  have hv1 : v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have hv2 : (k : ℝ) ^ (-(4 / 3) : ℝ) = v ^ 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  rw [hv2]
  set g := |airyZero 1 - airyZero k| with hg
  have hgv : 9 / 10 ≤ g * v := sep_first hk
  have hg0 : 0 < g := by
    by_contra h
    have : g = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
    rw [this] at hgv; norm_num at hgv
  set δ := |airyZero k - u| with hδdef
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hδ' : δ ≤ Kd * lm * v := hδ
  have hu : |airyZero k - u| = δ := rfl
  have hmain' : |((airyZero 1 - u) ^ 2 + e ^ 2) / (airyZero 1 - airyZero k) ^ 2 - 1| ≤
      2 * δ / g + (δ ^ 2 + |e| ^ 2) / g ^ 2 := hmain
  refine hmain'.trans ?_
  have t1 : 2 * δ / g ≤ 3 * Kd * lm * v ^ 2 := by
    rw [div_le_iff₀ hg0]
    have h1 : 3 * Kd * lm * v * (g * v) ≥ 3 * Kd * lm * v * (9 / 10) :=
      mul_le_mul_of_nonneg_left hgv (by positivity)
    have h2 : 2 * δ ≤ 2 * (Kd * lm * v) := by linarith only [hδ']
    have h3 : 0 ≤ Kd * lm * v := by positivity
    nlinarith only [h1, h2, h3]
  have t2 : (δ ^ 2 + |e| ^ 2) / g ^ 2 ≤ 2 * (Kd ^ 2 + Ke) * lm * v ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (g * v) ^ 2 ≥ (9 / 10) ^ 2 := pow_le_pow_left₀ (by norm_num) hgv 2
    have hδ2 : δ ^ 2 ≤ (Kd * lm * v) ^ 2 := pow_le_pow_left₀ hδ0 hδ' 2
    have he2 : |e| ^ 2 ≤ Ke * lm := by rw [sq_abs]; exact hε
    have hlv : (Kd * lm * v) ^ 2 ≤ Kd ^ 2 * lm := by
      have : (Kd * lm * v) ^ 2 = Kd ^ 2 * (lm * (lm * v ^ 2)) := by ring
      rw [this]
      have : lm * v ^ 2 ≤ 1 := by nlinarith only [hlm0, hlm1, hv0, hv1]
      have h4 : lm * (lm * v ^ 2) ≤ lm := by nlinarith only [hlm0, this]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have hK : 0 ≤ (Kd ^ 2 + Ke) * lm := by positivity
    have : 2 * (Kd ^ 2 + Ke) * lm * v ^ 2 * g ^ 2 = 2 * ((Kd ^ 2 + Ke) * lm) * (g * v) ^ 2 := by ring
    rw [this]
    nlinarith only [h1, hδ2, he2, hlv, hK]
  have hsum : 3 * Kd * lm * v ^ 2 + 2 * (Kd ^ 2 + Ke) * lm * v ^ 2 =
      (3 * Kd + 2 * (Kd ^ 2 + Ke)) * lm * v ^ 2 := by ring
  linarith only [t1, t2, hsum]

/-- A finite partial sum of `k^{-4/3}` over `k ≥ 2` is at most `Z := ∑' k^{-4/3}` (summable). -/
lemma sum_rpow_le : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ s : Finset ℕ, ∑ m ∈ s, ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ Z := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(4 / 3) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs2 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) :=
    (summable_nat_add_iff 2).mpr hs
  refine ⟨∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ), tsum_nonneg fun m => by positivity, fun s => ?_⟩
  have := hs2.sum_le_tsum s (fun m _ => by positivity)
  simpa [add_comm, add_assoc, Nat.add_comm, show 1 + 1 + 0 = 2 from rfl] using this

/-- `exp x - 1 ≤ 2 x` for `0 ≤ x ≤ 1/2`. -/
lemma exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x - 1 ≤ 2 * x := by
  have hn := Real.add_one_le_exp (-x)
  have hp : 0 < Real.exp (-x) := Real.exp_pos _
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left (by linarith only [hn]) (Real.exp_pos x).le
      _ = 1 := hmul
  nlinarith only [this, h0, h1, Real.exp_pos x]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
