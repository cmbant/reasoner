module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5VPrime
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Site

/-!
# FIVE-U assembly A4, Mid cells: `Ai(-v)² ≥ g n^{2/3} (v - |a_n|)²/√v` on the cell

The *quadratic* lower bound at the node that absorbs every error linear in the node distance `δv = |v - |a_n||` in the Mid
comparison (`UpperA4AiryCell.airy_cell_lower` has only `Ai² ≥ c δv²`, too weak by `n^{2/3}`).  From `airy_cell_amp` with
`σ = κ s_{Ai'}(n)` (`|σ Ai'(a_n)² - 1| ≤ 2 C_a n^{-2}`), the cell geometry `δv ≤ 5σ/8`, `σ ≤ 60000 κ n^{-1/3}` and
`|sin x| ≥ |x|/5` for `|x| ≤ 2`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiLow

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm UpperDesign UpperA4MidGeom

theorem airy_sq_lower_node : ∃ g : ℝ, 0 < g ∧ ∃ n1 : ℝ, ∀ n : ℕ, n1 ≤ (n : ℝ) → ∀ v : ℝ, AiryCell n v →
    g * (n : ℝ) ^ (2 / 3 : ℝ) * (v - |airyZero n|) ^ 2 / √v ≤ airyAi (-v) ^ 2 := by
  obtain ⟨Ca, hCa, na, hinv⟩ := UpperE8.inv_airyAi'_sq_close
  obtain ⟨C, n1a, hC, hamp⟩ := UpperA4MidAiry.airy_cell_amp
  have hκ := kappaComb_pos
  have hpi := Real.pi_pos
  set K1 : ℝ := 5 / 8 * (60000 * kappaComb) with hK1
  have hK10 : 0 < K1 := by rw [hK1]; positivity
  have hK0 := K0g_pos
  refine ⟨π / (50 * (60000 * kappaComb) ^ 2), by positivity,
    max (max (max n1a (na : ℝ)) (max (4 * K0g) (8 * Ca + 8))) (2 * C * (1 + K1 + 2 * Ca) + 1), fun n hn v hv => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hn1a, hna⟩, hK4, h8⟩, hCn⟩ := hn
  have hn4 : (4 : ℝ) ≤ n := by
    have : 0 ≤ 4 * K0g := by positivity
    have : 0 ≤ Ca := hCa
    linarith only [hK4, h8, hCa, ‹0 ≤ 4 * K0g›]
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith only [hn4] : (2 : ℝ) ≤ n)
  have hnaN : na ≤ n := by exact_mod_cast hna
  set σ : ℝ := kappaComb * airySite1 n with hσd
  have hσ : 0 < σ := sigma_pos n (by omega)
  have hn13 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hσup : σ ≤ 60000 * kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    have h := UpperE8.airySite1_upper (t := (n : ℝ)) (by linarith only [hn4])
    rw [hσd]; nlinarith only [mul_le_mul_of_nonneg_left h hκ.le]
  -- θ
  have hn2r : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_neg hn0.le, Real.rpow_two]; simp
  set e2 : ℝ := (n : ℝ) ^ (-2 : ℝ) with he2
  have he20 : 0 < e2 := Real.rpow_pos_of_pos hn0 _
  have he2n : e2 ≤ 1 / (n : ℝ) := by
    rw [hn2r]
    apply one_div_le_one_div_of_le hn0; nlinarith only [hn4]
  have hCae : Ca * e2 ≤ 1 / 2 := by
    have : Ca * e2 ≤ Ca * (1 / n) := mul_le_mul_of_nonneg_left he2n hCa
    have h2 : Ca * (1 / (n : ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hn0]; nlinarith only [h8]
    linarith only [this, h2]
  have hz : |1 / airyAi' (airyZero n) ^ 2 - σ| ≤ Ca * e2 * σ := hinv n hnaN
  have hA2 : 0 < airyAi' (airyZero n) ^ 2 := by
    have : airyAi' (airyZero n) ≠ 0 := by
      intro h0
      rw [h0] at hz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_sub, abs_neg,
        abs_of_pos hσ] at hz
      nlinarith only [hz, hCae, hσ]
    positivity
  set A2 : ℝ := airyAi' (airyZero n) ^ 2 with hA2d
  have h1 : σ * (1 - Ca * e2) ≤ 1 / A2 := by
    have := (abs_le.mp hz).1; nlinarith only [this]
  have hσA2 : σ * A2 ≤ 2 := by
    have h1' : σ * (1 - Ca * e2) * A2 ≤ 1 / A2 * A2 := mul_le_mul_of_nonneg_right h1 hA2.le
    rw [one_div, inv_mul_cancel₀ hA2.ne'] at h1'
    have : σ * A2 / 2 ≤ σ * (1 - Ca * e2) * A2 := by nlinarith only [mul_pos hσ hA2, hCae]
    linarith only [this, h1']
  have hθ : |σ * A2 - 1| ≤ 2 * Ca * e2 := by
    have e : σ * A2 - 1 = A2 * (σ - 1 / A2) := by field_simp
    rw [e, abs_mul, abs_of_pos hA2, abs_sub_comm]
    have h3 : |1 / A2 - σ| ≤ Ca * e2 * σ := hz
    calc A2 * |1 / A2 - σ| ≤ A2 * (Ca * e2 * σ) := mul_le_mul_of_nonneg_left h3 hA2.le
      _ = (σ * A2) * (Ca * e2) := by ring
      _ ≤ 2 * (Ca * e2) := mul_le_mul_of_nonneg_right hσA2 (by positivity)
      _ = 2 * Ca * e2 := by ring
  have hθ4 : 2 * Ca * e2 ≤ 1 / 4 := by
    have : 2 * Ca * e2 ≤ 2 * Ca * (1 / n) := mul_le_mul_of_nonneg_left he2n (by positivity)
    have h2 : 2 * Ca * (1 / (n : ℝ)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ hn0]; nlinarith only [h8]
    linarith only [this, h2]
  have hA := hamp n hn1a v σ (2 * Ca * e2) hv hσ hθ hθ4
  -- geometry
  have hδ : abs (v - |airyZero n|) ≤ 5 / 8 * σ := cell_near hn2 (by linarith only [hK4]) hv
  set δ : ℝ := abs (v - |airyZero n|) with hδd
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hv0 : 0 < v := by
    obtain ⟨h1, -⟩ := hv
    have : 0 < |airyZero (n - 1)| := abs_pos.mpr (airyZero_neg _).ne
    have : 0 < |airyZero n| := abs_pos.mpr (airyZero_neg _).ne
    linarith only [h1, ‹0 < |airyZero (n - 1)|›, this]
  have hsv : 0 < √v := Real.sqrt_pos.2 hv0
  -- the prefactor ≥ 1/2
  have hδn : δ * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ K1 * (1 / n) := by
    have h1 : δ ≤ K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      refine hδ.trans ?_
      rw [hK1]; nlinarith only [mul_le_mul_of_nonneg_left hσup (by norm_num : (0 : ℝ) ≤ 5 / 8)]
    have h2 : (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) = 1 / n := by
      rw [← Real.rpow_add hn0, show (-(1 / 3) + -(2 / 3) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; simp
    have hp := Real.rpow_nonneg hn0.le (-(2 / 3) : ℝ)
    calc δ * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ K1 * (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hp
      _ = K1 * (1 / n) := by rw [mul_assoc, h2]
  have hfac : 1 / 2 ≤ 1 - C * (e2 + δ * (n : ℝ) ^ (-(2 / 3) : ℝ) + 2 * Ca * e2) := by
    have h1 : C * (e2 + δ * (n : ℝ) ^ (-(2 / 3) : ℝ) + 2 * Ca * e2) ≤ C * (1 / n + K1 * (1 / n) + 2 * Ca * (1 / n)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [he2n, hδn, mul_le_mul_of_nonneg_left he2n hCa]) hC
    have h2 : C * (1 / (n : ℝ) + K1 * (1 / n) + 2 * Ca * (1 / n)) ≤ 1 / 2 := by
      have : C * (1 / (n : ℝ) + K1 * (1 / n) + 2 * Ca * (1 / n)) = C * (1 + K1 + 2 * Ca) / n := by ring
      rw [this, div_le_iff₀ hn0]; nlinarith only [hCn]
    linarith only [h1, h2]
  -- the sine
  have hx2 : |π * (|airyZero n| - v) / σ| ≤ 2 := by
    have : π * (|airyZero n| - v) / σ = π * (-(v - |airyZero n|)) / σ := by ring
    rw [this, abs_div, abs_of_pos hσ, abs_mul, abs_neg, abs_of_pos hpi, div_le_iff₀ hσ]
    have h3 := Real.pi_lt_d2
    have hδ' : abs (v - |airyZero n|) ≤ 5 / 8 * σ := hδ
    nlinarith only [hδ', h3, hσ, mul_le_mul_of_nonneg_right h3.le (abs_nonneg (v - |airyZero n|))]
  have hs := UpperA4AiryPt.sin_lb hx2
  have hsq : (π * δ / σ / 5) ^ 2 ≤ Real.sin (π * (|airyZero n| - v) / σ) ^ 2 := by
    have e : |π * (|airyZero n| - v) / σ| = π * δ / σ := by
      have : π * (|airyZero n| - v) / σ = -(π * (v - |airyZero n|) / σ) := by ring
      rw [this, abs_neg, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hσ]
    rw [e] at hs
    have h0 : 0 ≤ π * δ / σ / 5 := by positivity
    calc (π * δ / σ / 5) ^ 2 ≤ |Real.sin (π * (|airyZero n| - v) / σ)| ^ 2 := pow_le_pow_left₀ h0 hs 2
      _ = _ := sq_abs _
  have hX : 0 ≤ Real.sin (π * (|airyZero n| - v) / σ) ^ 2 / (π * √v) := by positivity
  have hmain : 1 / 2 * ((π * δ / σ / 5) ^ 2 / (π * √v)) ≤ airyAi (-v) ^ 2 := by
    refine le_trans ?_ hA
    refine le_trans ?_ (mul_le_mul hfac (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
      (by linarith only [hfac]))
    exact le_rfl
  -- σ² ≤ (60000 κ)² n^{-2/3}
  have hσ2 : σ ^ 2 ≤ (60000 * kappaComb) ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    have h := pow_le_pow_left₀ hσ.le hσup 2
    have e : (60000 * kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 =
        (60000 * kappaComb) ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3) : ℝ)) 2, ← Real.rpow_mul hn0.le]; norm_num
    rw [e] at h; exact h
  have hnp : (n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hn0]; norm_num
  have hnp0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hnm0 : 0 < (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hfin : π / (50 * (60000 * kappaComb) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ) * δ ^ 2 / √v ≤
      1 / 2 * ((π * δ / σ / 5) ^ 2 / (π * √v)) := by
    have e : 1 / 2 * ((π * δ / σ / 5) ^ 2 / (π * √v)) = π * δ ^ 2 / (50 * σ ^ 2 * √v) := by
      field_simp
      ring
    rw [e]
    have e2' : π / (50 * (60000 * kappaComb) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ) * δ ^ 2 / √v =
        π * δ ^ 2 / (50 * ((60000 * kappaComb) ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * √v) := by
      have hq : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hn0.le _
      rw [hq]
      field_simp
    rw [e2']
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 (by norm_num)) hsv.le
  have hd2 : δ ^ 2 = (v - |airyZero n|) ^ 2 := sq_abs _
  rw [hd2] at hfin
  exact hfin.trans hmain

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiLow.airy_sq_lower_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_sq_lower_node

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiLow
