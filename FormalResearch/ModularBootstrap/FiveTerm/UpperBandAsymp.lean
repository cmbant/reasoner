module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandConst

/-!
# Power-of-`c` bookkeeping of the `E4` band clause (`cts:regI-vdC`)

With `z = c^{-1/6} ∈ (0, 1]` (`c ≥ 1`): `c⁻¹ = z⁶`, `c^{-1/3} = z²`, `λ(c) = k_tip^{-2/3} z⁴` and `log c ≤ 6/z`
(`z_facts`).  `band_E_bound` bounds the error terms of the band clause,
`σ²/(2 K τ) + 1/(2c) + (C_q δ + 1/c + M)²/2 ≤ E₁/c`, from `δ = K_δ c⁻¹ log c`, `σ ≤ δ/m_σ`, `M ≤ C_M λ`, `τ ≥ a'' λ`.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

/-- `z = c^{-1/6}`: `0 < z ≤ 1`, `z⁶ = c⁻¹`, `c^{-1/3} = z²`, `λ(c) = k_tip^{-2/3} z⁴`, `log c ≤ 6/z`.  Class: proved. -/
lemma z_facts {c : ℝ} (hc : 1 ≤ c) :
    0 < c ^ (-(1 / 6) : ℝ) ∧ c ^ (-(1 / 6) : ℝ) ≤ 1 ∧ (c ^ (-(1 / 6) : ℝ)) ^ 6 = c⁻¹ ∧
      c ^ (-(1 / 3) : ℝ) = (c ^ (-(1 / 6) : ℝ)) ^ 2 ∧
      lam c = kTip ^ (-(2 / 3) : ℝ) * (c ^ (-(1 / 6) : ℝ)) ^ 4 ∧ Real.log c ≤ 6 / c ^ (-(1 / 6) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hk : 0 < kTip := by unfold kTip; have := Real.pi_pos; positivity
  set z : ℝ := c ^ (-(1 / 6) : ℝ) with hz
  have hz0 : 0 < z := by positivity
  have hpow : ∀ n : ℕ, z ^ n = c ^ (-(1 / 6) * (n : ℝ)) := fun n => by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
  refine ⟨hz0, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  · rw [hpow 6, show (-(1 / 6 : ℝ) * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  · rw [hpow 2]; congr 1; norm_num
  · rw [hpow 4]
    show (kTip * c) ^ (-(2 / 3) : ℝ) = _
    rw [Real.mul_rpow hk.le hc0.le]
    congr 2; norm_num
  · have h1 : z = (c ^ (1 / 6 : ℝ))⁻¹ := by rw [hz, Real.rpow_neg hc0.le]
    have h2 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 6)
    rw [h1, div_inv_eq_mul]
    calc Real.log c ≤ c ^ (1 / 6 : ℝ) / (1 / 6) := h2
      _ = 6 * c ^ (1 / 6 : ℝ) := by field_simp

/-- The error terms of the band clause are `O(1/c)`.  With `z = c^{-1/6}` (`z ≤ 1`), `c⁻¹ = z⁶`, `δ ≤ 6 K_δ z⁵` (from
`δ = K_δ c⁻¹ log c`), `σ ≤ δ/m_σ`, `M ≤ C_M k' z⁴`, `K_0 := -a ≥ K k' a'' z⁴` (`λ = k' z⁴`, `τ ≥ a'' λ`):
`σ²/(2 K_0) + z⁶/2 + (C_q δ + z⁶ + M)²/2 ≤ E₁ z⁶`.  Class: proved. -/
lemma band_E_bound {z δ σ M K0 Kδ Cq mσ CM kp Kc a2 : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 6 * Kδ * z ^ 5) (hσ0 : 0 ≤ σ) (hσ : σ ≤ δ / mσ) (hmσ : 0 < mσ) (hM : M ≤ CM * kp * z ^ 4)
    (hM0 : 0 ≤ M) (hK0 : Kc * kp * a2 * z ^ 4 ≤ K0) (hKc : 0 < Kc) (hkp : 0 < kp) (ha2 : 0 < a2)
    (hKδ : 0 < Kδ) (hCq : 0 < Cq) (hCM : 0 < CM) :
    σ ^ 2 / (2 * K0) + z ^ 6 / 2 + (Cq * δ + z ^ 6 + M) ^ 2 / 2 ≤
      (18 * Kδ ^ 2 / (mσ ^ 2 * Kc * kp * a2) + 1 / 2 + (6 * Cq * Kδ + 1 + CM * kp) ^ 2 / 2) * z ^ 6 := by
  have hz4 : 0 < z ^ 4 := by positivity
  have hK0pos : 0 < Kc * kp * a2 * z ^ 4 := by positivity
  have hK0' : 0 < K0 := lt_of_lt_of_le hK0pos hK0
  -- `σ² ≤ 36 K_δ² z^{10}/m_σ²`
  have hσ2 : σ ^ 2 ≤ 36 * Kδ ^ 2 * z ^ 10 / mσ ^ 2 := by
    have h1 : σ ≤ 6 * Kδ * z ^ 5 / mσ := hσ.trans (div_le_div_of_nonneg_right hδ hmσ.le)
    have h2 : σ ^ 2 ≤ (6 * Kδ * z ^ 5 / mσ) ^ 2 := pow_le_pow_left₀ hσ0 h1 2
    refine h2.trans (le_of_eq ?_)
    field_simp; ring
  have hμ : σ ^ 2 / (2 * K0) ≤ 18 * Kδ ^ 2 / (mσ ^ 2 * Kc * kp * a2) * z ^ 6 := by
    have h1 : σ ^ 2 / (2 * K0) ≤ (36 * Kδ ^ 2 * z ^ 10 / mσ ^ 2) / (2 * (Kc * kp * a2 * z ^ 4)) := by
      refine div_le_div₀ (by positivity) hσ2 (by positivity) ?_
      linarith only [hK0]
    refine h1.trans (le_of_eq ?_)
    field_simp; ring
  have hQ : Cq * δ + z ^ 6 + M ≤ (6 * Cq * Kδ + 1 + CM * kp) * z ^ 4 := by
    have h5 : z ^ 5 ≤ z ^ 4 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
    have h6 : z ^ 6 ≤ z ^ 4 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
    have h1 : Cq * δ ≤ 6 * Cq * Kδ * z ^ 4 := by
      calc Cq * δ ≤ Cq * (6 * Kδ * z ^ 5) := mul_le_mul_of_nonneg_left hδ hCq.le
        _ = 6 * Cq * Kδ * z ^ 5 := by ring
        _ ≤ 6 * Cq * Kδ * z ^ 4 := mul_le_mul_of_nonneg_left h5 (by positivity)
    nlinarith only [h1, h6, hM]
  have hQ0 : 0 ≤ Cq * δ + z ^ 6 + M := by positivity
  have hQ2 : (Cq * δ + z ^ 6 + M) ^ 2 ≤ ((6 * Cq * Kδ + 1 + CM * kp) * z ^ 4) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have h8 : ((6 * Cq * Kδ + 1 + CM * kp) * z ^ 4) ^ 2 ≤ (6 * Cq * Kδ + 1 + CM * kp) ^ 2 * z ^ 6 := by
    have : z ^ 8 ≤ z ^ 6 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
    have e : ((6 * Cq * Kδ + 1 + CM * kp) * z ^ 4) ^ 2 = (6 * Cq * Kδ + 1 + CM * kp) ^ 2 * z ^ 8 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  nlinarith only [hμ, hQ2, h8]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.z_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms z_facts

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.band_E_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_E_bound

end FormalResearch.ModularBootstrap.FiveTerm
