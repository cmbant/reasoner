module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget2

/-! # A5 assembly: size of the `I1` budget

The bracket in `i1_shifted` is `≤ K_b ℓ/t⁴` when, with `t = c^{1/3}`, `ℓ = log c ∈ [1,t]`: `R = R_c t²`, `V ∈ [v t², 8 t²]`, `log V ≤ ℓ`, `|realTrace A 0| ≤ T₀`, `|A'(0)| ≤ A_b/t²`,
`(κσ lo)² ≥ L_lo t⁴`, `W ∈ [w t², 7 t²]`, `6 D_d/W² ≤ D_b/t⁴`, `e0 = K_e/t`, `δ₁ = B₁/t³`, `δ₂ = B₂'/t⁵`.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget3

open UpperA5FPBudget1 UpperA5FPBudget2

theorem rpow_three_half_pos {W : ℝ} (hW : 0 < W) : W ^ (3 / 2 : ℝ) = W * √W := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hW, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem rpow_neg_two {V : ℝ} (hV : 0 < V) : V ^ (-2 : ℝ) = (V ^ 2)⁻¹ := by
  rw [Real.rpow_neg hV.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem tailk {c0 t ℓ : ℝ} {k : ℕ} (h0 : 0 ≤ c0) (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) (hk : 4 ≤ k) :
    c0 / t ^ k ≤ c0 * ℓ / t ^ 4 := by
  have ht0 : 0 < t := by linarith only [ht]
  calc c0 / t ^ k ≤ c0 / t ^ 4 := div_le_div_of_nonneg_left h0 (by positivity) (pow_le_pow_right₀ ht hk)
    _ ≤ c0 * ℓ / t ^ 4 := div_le_div_of_nonneg_right (by nlinarith only [h0, hℓ]) (by positivity)

theorem i1_budget {M Rc T0 Ab vlo Llo wlo Db Ke B1 B2 : ℝ} (hM : 0 ≤ M) (hRc : 0 < Rc) (hT0 : 0 ≤ T0) (hAb : 0 ≤ Ab)
    (hvlo : 0 < vlo) (hLlo : 0 < Llo) (hw : 0 < wlo) (hDb : 0 ≤ Db) (hKe : 0 ≤ Ke) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ {t ℓ R V W rt A1 Lsq Dd6 e0 δ1 δ2 : ℝ}, 1 ≤ t → 1 ≤ ℓ → R = Rc * t ^ 2 →
      vlo * t ^ 2 ≤ V → V ≤ 8 * t ^ 2 → Real.log V ≤ ℓ → 1 ≤ V → |rt| ≤ T0 → |A1| ≤ Ab / t ^ 2 → Llo * t ^ 4 ≤ Lsq →
      wlo * t ^ 2 ≤ W → W ≤ 7 * t ^ 2 → 0 < W → Dd6 ≤ Db / t ^ 4 → 0 ≤ Dd6 → e0 = Ke / t → δ1 = B1 / t ^ 3 → δ2 = B2 / t ^ 5 →
      25 * M / R ^ 2 * (1 + Real.log V) + |rt| * V ^ (-2 : ℝ) + |A1| / V + (|rt| + |A1|) / Lsq +
        (|rt| * e0 * W ^ (-(3 / 2) : ℝ) + (|A1| + Dd6) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) +
          Dd6 * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ))) ≤ Kb * ℓ / t ^ 4 := by
  set wq : ℝ := √wlo with hwq
  have hwq0 : 0 < wq := Real.sqrt_pos.mpr hw
  set S : ℝ := Ke / wq + 3 * B1 + 21 * B2 with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨50 * M / Rc ^ 2 + T0 / vlo ^ 2 + Ab / vlo + (T0 + Ab) / Llo + T0 * Ke / (wlo * wq) + (Ab + Db) * S +
    Db * (1 + 3 * Ke + 21 * B1), by positivity, ?_⟩
  intro t ℓ R V W rt A1 Lsq Dd6 e0 δ1 δ2 ht hℓ hR hVlo hVhi hlogV hV1 hrt hA1 hLsq hWlo hWhi hW0 hDd hDd0 he0 hδ1 hδ2
  have ht0 : 0 < t := by linarith only [ht]
  have ht2 : 0 < t ^ 2 := by positivity
  have ht4 : 0 < t ^ 4 := by positivity
  have hV0 : 0 < V := by linarith only [hV1]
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
  rw [rpow_three_half hW0, rpow_half hW0, rpow_neg_two hV0, rpow_three_half_pos hW0, show (1 / 2 : ℝ) = (1 / 2 : ℝ) from rfl,
    ← Real.sqrt_eq_rpow, ← hq]
  have hlog0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  have he00 : 0 ≤ e0 := by rw [he0]; positivity
  have hδ10 : 0 ≤ δ1 := by rw [hδ1]; positivity
  have hδ20 : 0 ≤ δ2 := by rw [hδ2]; positivity
  have hA10 := abs_nonneg A1
  have hrt0 := abs_nonneg rt
  have hAt : |A1| ≤ Ab / t ^ 2 := hA1
  have ht2le : 1 / t ^ 2 ≤ 1 := by rw [div_le_one ht2]; nlinarith only [ht]
  -- U1
  have U1 : 25 * M / R ^ 2 * (1 + Real.log V) ≤ 50 * M / Rc ^ 2 * ℓ / t ^ 4 := by
    have hR2 : R ^ 2 = Rc ^ 2 * t ^ 4 := by rw [hR]; ring
    rw [hR2]
    have : 25 * M / (Rc ^ 2 * t ^ 4) * (1 + Real.log V) ≤ 25 * M / (Rc ^ 2 * t ^ 4) * (2 * ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogV, hℓ]) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have U2 : |rt| * (V ^ 2)⁻¹ ≤ T0 / vlo ^ 2 * ℓ / t ^ 4 := by
    have hV2 : vlo ^ 2 * t ^ 4 ≤ V ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hVlo 2
      calc vlo ^ 2 * t ^ 4 = (vlo * t ^ 2) ^ 2 := by ring
        _ ≤ V ^ 2 := this
    have h1 : (V ^ 2)⁻¹ ≤ (vlo ^ 2 * t ^ 4)⁻¹ := inv_anti₀ (by positivity) hV2
    calc |rt| * (V ^ 2)⁻¹ ≤ T0 * (vlo ^ 2 * t ^ 4)⁻¹ := mul_le_mul hrt h1 (by positivity) hT0
      _ = T0 / vlo ^ 2 / t ^ 4 := by field_simp
      _ ≤ _ := tailk (k := 4) (by positivity) ht hℓ le_rfl
  have U3 : |A1| / V ≤ Ab / vlo * ℓ / t ^ 4 := by
    calc |A1| / V ≤ (Ab / t ^ 2) / (vlo * t ^ 2) := div_le_div₀ (by positivity) hAt (by positivity) hVlo
      _ = Ab / vlo / t ^ 4 := by field_simp
      _ ≤ _ := tailk (k := 4) (by positivity) ht hℓ le_rfl
  have U4 : (|rt| + |A1|) / Lsq ≤ (T0 + Ab) / Llo * ℓ / t ^ 4 := by
    have h1 : |rt| + |A1| ≤ T0 + Ab := by
      have : Ab / t ^ 2 ≤ Ab := by
        calc Ab / t ^ 2 = Ab * (1 / t ^ 2) := by ring
          _ ≤ Ab * 1 := mul_le_mul_of_nonneg_left ht2le hAb
          _ = Ab := mul_one _
      linarith only [hrt, hAt, this]
    calc (|rt| + |A1|) / Lsq ≤ (T0 + Ab) / (Llo * t ^ 4) :=
          div_le_div₀ (by positivity) h1 (by positivity) hLsq
      _ = (T0 + Ab) / Llo / t ^ 4 := by field_simp
      _ ≤ _ := tailk (k := 4) (by positivity) ht hℓ le_rfl
  have U5 : |rt| * e0 * (W * q)⁻¹ ≤ T0 * Ke / (wlo * wq) * ℓ / t ^ 4 := by
    have hWq : wlo * t ^ 2 * (wq * t) ≤ W * q := mul_le_mul hWlo hqlo (by positivity) hW0.le
    have h1 : (W * q)⁻¹ ≤ (wlo * t ^ 2 * (wq * t))⁻¹ := inv_anti₀ (by positivity) hWq
    have h2 : |rt| * e0 ≤ T0 * (Ke / t) := by rw [he0]; exact mul_le_mul_of_nonneg_right hrt (by positivity)
    calc |rt| * e0 * (W * q)⁻¹ ≤ T0 * (Ke / t) * (wlo * t ^ 2 * (wq * t))⁻¹ :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = T0 * Ke / (wlo * wq) / t ^ 4 := by field_simp
      _ ≤ _ := tailk (k := 4) (by positivity) ht hℓ le_rfl
  have hfac1 : |A1| + Dd6 ≤ (Ab + Db) / t ^ 2 := by
    have : Db / t ^ 4 ≤ Db / t ^ 2 := div_le_div_of_nonneg_left hDb ht2 (pow_le_pow_right₀ ht (by norm_num))
    have e : (Ab + Db) / t ^ 2 = Ab / t ^ 2 + Db / t ^ 2 := by ring
    rw [e]; linarith only [hAt, hDd, this]
  have hfac2 : e0 * q⁻¹ + δ1 * q + δ2 * (W * q) ≤ S / t ^ 2 := by
    have a1 : e0 * q⁻¹ ≤ Ke / wq / t ^ 2 := by
      have : q⁻¹ ≤ (wq * t)⁻¹ := inv_anti₀ (by positivity) hqlo
      calc e0 * q⁻¹ ≤ Ke / t * (wq * t)⁻¹ := by rw [he0]; exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = Ke / wq / t ^ 2 := by field_simp
    have a2 : δ1 * q ≤ 3 * B1 / t ^ 2 := by
      calc δ1 * q ≤ B1 / t ^ 3 * (3 * t) := by rw [hδ1]; exact mul_le_mul_of_nonneg_left hqhi (by positivity)
        _ = 3 * B1 / t ^ 2 := by field_simp
    have a3 : δ2 * (W * q) ≤ 21 * B2 / t ^ 2 := by
      have : W * q ≤ 7 * t ^ 2 * (3 * t) := mul_le_mul hWhi hqhi hq0.le (by positivity)
      calc δ2 * (W * q) ≤ B2 / t ^ 5 * (7 * t ^ 2 * (3 * t)) := by rw [hδ2]; exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 21 * B2 / t ^ 2 := by field_simp; ring
    have e : S / t ^ 2 = Ke / wq / t ^ 2 + 3 * B1 / t ^ 2 + 21 * B2 / t ^ 2 := by rw [hS]; ring
    rw [e]; linarith only [a1, a2, a3]
  have U6 : (|A1| + Dd6) * (e0 * q⁻¹ + δ1 * q + δ2 * (W * q)) ≤ (Ab + Db) * S * ℓ / t ^ 4 := by
    calc (|A1| + Dd6) * (e0 * q⁻¹ + δ1 * q + δ2 * (W * q)) ≤ (Ab + Db) / t ^ 2 * (S / t ^ 2) :=
          mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      _ = (Ab + Db) * S / t ^ 4 := by field_simp
      _ ≤ _ := tailk (k := 4) (by positivity) ht hℓ le_rfl
  have U7 : Dd6 * (1 + e0 * q + δ1 * (W * q)) ≤ Db * (1 + 3 * Ke + 21 * B1) * ℓ / t ^ 4 := by
    have b1 : e0 * q ≤ 3 * Ke := by
      calc e0 * q ≤ Ke / t * (3 * t) := by rw [he0]; exact mul_le_mul_of_nonneg_left hqhi (by positivity)
        _ = 3 * Ke := by field_simp
    have b2 : δ1 * (W * q) ≤ 21 * B1 := by
      have : W * q ≤ 7 * t ^ 2 * (3 * t) := mul_le_mul hWhi hqhi hq0.le (by positivity)
      calc δ1 * (W * q) ≤ B1 / t ^ 3 * (7 * t ^ 2 * (3 * t)) := by rw [hδ1]; exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 21 * B1 := by field_simp; ring
    calc Dd6 * (1 + e0 * q + δ1 * (W * q)) ≤ Db / t ^ 4 * (1 + 3 * Ke + 21 * B1) :=
          mul_le_mul hDd (by linarith only [b1, b2]) (by positivity) (by positivity)
      _ = Db * (1 + 3 * Ke + 21 * B1) / t ^ 4 := by field_simp
      _ ≤ _ := tailk (k := 4) (by positivity) ht hℓ le_rfl
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add U1 U2) U3) U4) (add_le_add (add_le_add U5 U6) U7)
  refine hsum.trans (le_of_eq ?_)
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget3.i1_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i1_budget

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget3
