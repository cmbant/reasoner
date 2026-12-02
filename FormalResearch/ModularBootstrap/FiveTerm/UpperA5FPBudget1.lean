module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfin

/-! # A5 assembly: size of the `gfin` shift budget

With `t = c^{1/3}`, `s = 1/(β t²)`, `e0 = K_e/t`, `d1 = B₁/t³` and `W ∈ [w t², 7 t²]`, `W ≥ 3`, the budget of `gfin_shift_loc`
(`P0 = F0 s/m`, `P1 = F1 (s/m)² + F0 s² M₂/m³`) is `≤ K_b / t⁴`.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget1

open UpperA5FPGfin

theorem rpow_three_half {W : ℝ} (hW : 0 < W) : W ^ (-(3 / 2) : ℝ) = (W * √W)⁻¹ := by
  rw [Real.rpow_neg hW.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hW, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

theorem gfin_budget {β m F0 F1 M2 Ke B1 wlo : ℝ} (hβ : 0 < β) (hm : 0 < m) (hF0 : 0 ≤ F0) (hF1 : 0 ≤ F1) (hM2 : 0 ≤ M2)
    (hKe : 0 ≤ Ke) (hB1 : 0 ≤ B1) (hw : 0 < wlo) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ {t W s e0 d1 : ℝ}, 1 ≤ t → s = 1 / (β * t ^ 2) → e0 = Ke / t → d1 = B1 / t ^ 3 →
      3 ≤ W → wlo * t ^ 2 ≤ W → W ≤ 7 * t ^ 2 →
      kGfin * (3 * (2 * (F0 * (s / m)) * d1 + (F1 * (s / m) ^ 2 + F0 * (s ^ 2 * M2 / m ^ 3)) * e0) * √(W - 1) +
          2 * (F0 * (s / m)) * e0 / √(W - 1)) +
        4 * (F0 * (s / m)) * kGfin * e0 * W ^ (-(3 / 2) : ℝ) ≤ Kb / t ^ 4 := by
  set p0 : ℝ := F0 / (β * m) with hp0
  set p1 : ℝ := F1 / (β * m) ^ 2 + F0 * M2 / (β ^ 2 * m ^ 3) with hp1
  have hp00 : 0 ≤ p0 := by positivity
  have hp10 : 0 ≤ p1 := by positivity
  set wq : ℝ := √wlo with hwq
  have hwq0 : 0 < wq := Real.sqrt_pos.mpr hw
  have hkG := kGfin_nonneg
  refine ⟨kGfin * (18 * p0 * B1 + 9 * p1 * Ke + 4 * p0 * Ke / wq) + 4 * p0 * kGfin * Ke / (wlo * wq), by positivity, ?_⟩
  intro t W s e0 d1 ht hs he0 hd1 hW3 hWlo hWhi
  have ht0 : 0 < t := by linarith only [ht]
  have hW0 : 0 < W := by linarith only [hW3]
  set q : ℝ := √W with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hW0
  have hq2 : q * q = W := Real.mul_self_sqrt hW0.le
  have hqhi : q ≤ 3 * t := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith only [hq2, hWhi, ht0]
  have hqlo : wq * t ≤ q := by
    refine le_of_sq_le_sq ?_ hq0.le
    have : wq * wq = wlo := Real.mul_self_sqrt hw.le
    nlinarith only [hq2, hWlo, this, ht0]
  set r : ℝ := √(W - 1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith only [hW3])
  have hrq : r ≤ q := Real.sqrt_le_sqrt (by linarith only)
  have hrlo : q / 2 ≤ r := by
    refine le_of_sq_le_sq ?_ hr0.le
    have : r * r = W - 1 := Real.mul_self_sqrt (by linarith only [hW3])
    nlinarith only [this, hq2, hW3]
  have hP0 : F0 * (s / m) = p0 / t ^ 2 := by rw [hs, hp0]; field_simp
  have hP1 : F1 * (s / m) ^ 2 + F0 * (s ^ 2 * M2 / m ^ 3) = p1 / t ^ 4 := by rw [hs, hp1]; field_simp
  rw [hP0, hP1, he0, hd1, rpow_three_half hW0, ← hq]
  have ht4 : 0 < t ^ 4 := by positivity
  -- term bounds
  have hr3 : r ≤ 3 * t := hrq.trans hqhi
  have T1 : 3 * (2 * (p0 / t ^ 2) * (B1 / t ^ 3)) * r ≤ 18 * p0 * B1 / t ^ 4 := by
    have : 3 * (2 * (p0 / t ^ 2) * (B1 / t ^ 3)) * r = 6 * p0 * B1 * r / t ^ 5 := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) ht4]
    have h2 : 0 ≤ 6 * p0 * B1 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hr3 h2, ht0, pow_pos ht0 4]
  have T2 : 3 * (p1 / t ^ 4 * (Ke / t)) * r ≤ 9 * p1 * Ke / t ^ 4 := by
    have : 3 * (p1 / t ^ 4 * (Ke / t)) * r = 3 * p1 * Ke * r / t ^ 5 := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) ht4]
    have h2 : 0 ≤ 3 * p1 * Ke := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hr3 h2, ht0, pow_pos ht0 4]
  have hrl : wq * t / 2 ≤ r := by linarith only [hrlo, hqlo]
  have T3 : 2 * (p0 / t ^ 2) * (Ke / t) / r ≤ 4 * p0 * Ke / wq / t ^ 4 := by
    have : 2 * (p0 / t ^ 2) * (Ke / t) / r = 2 * p0 * Ke / (t ^ 3 * r) := by field_simp
    rw [this]
    calc 2 * p0 * Ke / (t ^ 3 * r) ≤ 2 * p0 * Ke / (t ^ 3 * (wq * t / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hrl (by positivity))
      _ = _ := by field_simp; ring
  have T4 : 4 * (p0 / t ^ 2) * kGfin * (Ke / t) * (W * q)⁻¹ ≤ 4 * p0 * kGfin * Ke / (wlo * wq) / t ^ 4 := by
    have hWq : wlo * t ^ 2 * (wq * t) ≤ W * q := mul_le_mul hWlo hqlo (by positivity) hW0.le
    have : 4 * (p0 / t ^ 2) * kGfin * (Ke / t) * (W * q)⁻¹ = 4 * p0 * kGfin * Ke / (t ^ 3 * (W * q)) := by
      field_simp
    rw [this]
    calc 4 * p0 * kGfin * Ke / (t ^ 3 * (W * q)) ≤ 4 * p0 * kGfin * Ke / (t ^ 3 * (wlo * t ^ 2 * (wq * t))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hWq (by positivity))
      _ = 4 * p0 * kGfin * Ke / (wlo * wq) / t ^ 6 := by field_simp
      _ ≤ _ := by
          refine div_le_div_of_nonneg_left (by positivity) ht4 ?_
          nlinarith only [pow_le_pow_right₀ ht (show 4 ≤ 6 by norm_num)]
  have hexp : kGfin * (3 * (2 * (p0 / t ^ 2) * (B1 / t ^ 3) + p1 / t ^ 4 * (Ke / t)) * r + 2 * (p0 / t ^ 2) * (Ke / t) / r) +
      4 * (p0 / t ^ 2) * kGfin * (Ke / t) * (W * q)⁻¹ =
      kGfin * (3 * (2 * (p0 / t ^ 2) * (B1 / t ^ 3)) * r + 3 * (p1 / t ^ 4 * (Ke / t)) * r + 2 * (p0 / t ^ 2) * (Ke / t) / r) +
      4 * (p0 / t ^ 2) * kGfin * (Ke / t) * (W * q)⁻¹ := by ring
  rw [hexp]
  have hsum : 3 * (2 * (p0 / t ^ 2) * (B1 / t ^ 3)) * r + 3 * (p1 / t ^ 4 * (Ke / t)) * r + 2 * (p0 / t ^ 2) * (Ke / t) / r ≤
      (18 * p0 * B1 + 9 * p1 * Ke + 4 * p0 * Ke / wq) / t ^ 4 := by
    have : (18 * p0 * B1 + 9 * p1 * Ke + 4 * p0 * Ke / wq) / t ^ 4 =
        18 * p0 * B1 / t ^ 4 + 9 * p1 * Ke / t ^ 4 + 4 * p0 * Ke / wq / t ^ 4 := by ring
    rw [this]; linarith only [T1, T2, T3]
  have h1 := mul_le_mul_of_nonneg_left hsum hkG
  have e2 : (kGfin * (18 * p0 * B1 + 9 * p1 * Ke + 4 * p0 * Ke / wq) + 4 * p0 * kGfin * Ke / (wlo * wq)) / t ^ 4 =
      kGfin * ((18 * p0 * B1 + 9 * p1 * Ke + 4 * p0 * Ke / wq) / t ^ 4) + 4 * p0 * kGfin * Ke / (wlo * wq) / t ^ 4 := by ring
  rw [e2]
  linarith only [h1, T4]
/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget1.gfin_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gfin_budget

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget1
