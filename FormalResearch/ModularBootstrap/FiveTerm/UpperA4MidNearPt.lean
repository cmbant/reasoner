module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSmall

/-!
# FIVE-U assembly A4, near Mid cells: scalar order facts

On the near cells `n ≥ μ³ c` every term of `ε_B` and of the relative error `cellRelErrNear` is `≲ c^{-1} log c`, respectively small.
Class: proved (pure real arithmetic).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearPt

open UpperA4MidOrd UpperA4MidBud UpperA4MidSmall

private lemma thirds {c nr μ : ℝ} (hc : 1 ≤ c) (hnr : 1 ≤ nr) (hμ : 0 < μ) (hμn : μ * c ^ (1 / 3 : ℝ) ≤ nr ^ (1 / 3 : ℝ)) :
    ∃ A s : ℝ, 0 < A ∧ 0 < s ∧ s ≤ 1 ∧ A ≤ μ⁻¹ * s ∧ nr ^ (-(1 / 3) : ℝ) = A ∧ nr ^ (-(2 / 3) : ℝ) = A ^ 2 ∧
      nr ^ (-2 : ℝ) = A ^ 6 ∧ c ^ (-(1 / 3) : ℝ) = s ∧ c ^ (-(2 / 3) : ℝ) = s ^ 2 ∧ c ^ (-1 : ℝ) = s ^ 3 := by
  have hc0 : 0 < c := by linarith
  have hnr0 : 0 < nr := by linarith
  set a : ℝ := nr ^ (1 / 3 : ℝ) with ha
  set b : ℝ := c ^ (1 / 3 : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hnr0 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hc0 _
  have hb1 : 1 ≤ b := Real.one_le_rpow hc (by norm_num)
  have ea1 : nr ^ (-(1 / 3) : ℝ) = a⁻¹ := by rw [ha, Real.rpow_neg hnr0.le]
  have ea2 : nr ^ (-(2 / 3) : ℝ) = a⁻¹ ^ 2 := by
    have := rp_inv hnr0 2; norm_num at this; rw [inv_pow]; exact this
  have ea6 : nr ^ (-2 : ℝ) = a⁻¹ ^ 6 := by
    rw [← ea1, ← Real.rpow_natCast, ← Real.rpow_mul hnr0.le]; norm_num
  have eb1 : c ^ (-(1 / 3) : ℝ) = b⁻¹ := by rw [hb, Real.rpow_neg hc0.le]
  have eb2 : c ^ (-(2 / 3) : ℝ) = b⁻¹ ^ 2 := by
    have := rp_inv hc0 2; norm_num at this; rw [inv_pow]; exact this
  have eb3 : c ^ (-1 : ℝ) = b⁻¹ ^ 3 := by
    have := rp_inv hc0 3; norm_num at this; rw [inv_pow]; exact this
  refine ⟨a⁻¹, b⁻¹, by positivity, by positivity, inv_le_one_of_one_le₀ hb1, ?_, ea1, ea2, ea6, eb1, eb2, eb3⟩
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) hμn

/-- `ε_B ≤ M₀ c^{-1} log c` on the near cells. -/
lemma epsB_near {c nr l Kl μ : ℝ} (hc : 1 ≤ c) (hnr : 1 ≤ nr) (hμ : 0 < μ) (hμn : μ * c ^ (1 / 3 : ℝ) ≤ nr ^ (1 / 3 : ℝ))
    (hL1 : 1 ≤ Real.log c) (hl : l = Kl * c ^ (-(2 / 3) : ℝ)) (hKl : 0 ≤ Kl) :
    epsB c nr l ≤ (μ⁻¹ ^ 6 + μ⁻¹ ^ 2 + Kl * μ⁻¹ + 1) * (c ^ (-1 : ℝ) * Real.log c) := by
  obtain ⟨A, s, hA, hs, hs1, hAs, e1, e2, e6, f1, f2, f3⟩ := thirds hc hnr hμ hμn
  unfold epsB
  rw [e1, e2, e6, f1, f3, hl, f2]
  have hμi : 0 < μ⁻¹ := by positivity
  have h3 : 0 < s ^ 3 := by positivity
  have hs6 : s ^ 6 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have hA6 : A ^ 6 ≤ μ⁻¹ ^ 6 * s ^ 3 := by
    calc A ^ 6 ≤ (μ⁻¹ * s) ^ 6 := pow_le_pow_left₀ hA.le hAs 6
      _ = μ⁻¹ ^ 6 * s ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs6 (by positivity)
  have hA2 : s * A ^ 2 ≤ μ⁻¹ ^ 2 * s ^ 3 := by
    calc s * A ^ 2 ≤ s * (μ⁻¹ * s) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAs 2) hs.le
      _ = _ := by ring
  have hA1 : Kl * s ^ 2 * A ≤ Kl * μ⁻¹ * s ^ 3 := by
    calc Kl * s ^ 2 * A ≤ Kl * s ^ 2 * (μ⁻¹ * s) := mul_le_mul_of_nonneg_left hAs (by positivity)
      _ = _ := by ring
  nlinarith only [hA6, hA2, hA1, mul_le_mul_of_nonneg_left hL1 h3.le, h3, mul_nonneg hKl hμi.le, pow_nonneg hμi.le 6,
    pow_nonneg hμi.le 2, mul_le_mul_of_nonneg_left hL1 (mul_nonneg (pow_nonneg hμi.le 6) h3.le),
    mul_le_mul_of_nonneg_left hL1 (mul_nonneg (pow_nonneg hμi.le 2) h3.le),
    mul_le_mul_of_nonneg_left hL1 (mul_nonneg (mul_nonneg hKl hμi.le) h3.le)]

/-- The near relative error is `≤ 1/2` for large `c`. -/
lemma errN_small (CN Kl μ : ℝ) (hCN : 0 ≤ CN) (hKl : 0 ≤ Kl) (hμ : 0 < μ) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ nr : ℝ, 1 ≤ nr → μ * c ^ (1 / 3 : ℝ) ≤ nr ^ (1 / 3 : ℝ) → ∀ δ l : ℝ, 0 ≤ δ → δ ≤ 1 →
      l = Kl * c ^ (-(2 / 3) : ℝ) →
      CN * (nr ^ (-2 : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c + δ * nr ^ (-(2 / 3) : ℝ)) ≤ 1 / 2 := by
  set M : ℝ := μ⁻¹ ^ 6 + Kl * μ⁻¹ + 3 + μ⁻¹ ^ 2 with hM
  have hμi : 0 < μ⁻¹ := by positivity
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨c0, hc0, ht⟩ := t_small (ε := 1 / (2 * (CN * M + 1))) (by positivity)
  refine ⟨c0, hc0, fun c hc nr hnr hμn δ l hδ0 hδ1 hl => ?_⟩
  have hc1 : 1 ≤ c := le_trans hc0 hc
  obtain ⟨A, s, hA, hs, hs1, hAs, e1, e2, e6, f1, f2, f3⟩ := thirds hc1 hnr hμ hμn
  have hcl := clog_le hc1
  have hts := ht c hc
  rw [Real.rpow_neg_one, f1] at hcl
  rw [e1, e2, e6, hl, f2]
  have hs6 : s ^ 6 ≤ s := pow_le_of_le_one hs.le hs1 (by norm_num)
  have hs2 : s ^ 2 ≤ s := pow_le_of_le_one hs.le hs1 (by norm_num)
  have hs3 : s ^ 3 ≤ s := pow_le_of_le_one hs.le hs1 (by norm_num)
  have hA6 : A ^ 6 ≤ μ⁻¹ ^ 6 * s := by
    calc A ^ 6 ≤ (μ⁻¹ * s) ^ 6 := pow_le_pow_left₀ hA.le hAs 6
      _ = μ⁻¹ ^ 6 * s ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs6 (by positivity)
  have hA2 : A ^ 2 ≤ μ⁻¹ ^ 2 * s := by
    calc A ^ 2 ≤ (μ⁻¹ * s) ^ 2 := pow_le_pow_left₀ hA.le hAs 2
      _ = μ⁻¹ ^ 2 * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hA1 : Kl * s ^ 2 * A ≤ Kl * μ⁻¹ * s := by
    calc Kl * s ^ 2 * A ≤ Kl * s ^ 2 * (μ⁻¹ * s) := mul_le_mul_of_nonneg_left hAs (by positivity)
      _ = Kl * μ⁻¹ * s ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs3 (by positivity)
  have hδA : δ * A ^ 2 ≤ μ⁻¹ ^ 2 * s := by
    have := mul_le_mul hδ1 hA2 (by positivity) (by norm_num)
    linarith only [this]
  have hsum : A ^ 6 + Kl * s ^ 2 * A + c⁻¹ * Real.log c + δ * A ^ 2 ≤ M * s := by
    rw [hM]; nlinarith only [hA6, hA1, hcl, hδA]
  have h1 : CN * (A ^ 6 + Kl * s ^ 2 * A + c⁻¹ * Real.log c + δ * A ^ 2) ≤ CN * (M * s) :=
    mul_le_mul_of_nonneg_left hsum hCN
  have h2 : s ≤ 1 / (2 * (CN * M + 1)) := by rw [← f1]; exact hts
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith only [h1, h2, mul_nonneg hCN hM0, hs]

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearPt
