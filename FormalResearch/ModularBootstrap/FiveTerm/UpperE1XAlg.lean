module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E1, real inequalities for the size of the quantile jet (Lemma C11 (1))

Pure real algebra: from `a ≤ 16 M r`, `M ≤ 16 c ρ`, `ρ ≲ √r`, `r ≲ ε` and `(k c)² ε³ = a²` one gets
`r ≳ ε`, `M^{-1} ≍ ε/a`, and the weighted bounds for `X'' = -M_2 M^{-3}` and `X'''` in terms of `X' = M^{-1}`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `r ≥ q ε` for the radius of the quantile. -/
lemma alg_r_lower {k c a ε r M ρ Kρ : ℝ} (hk : 0 < k) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (hεc : (k * c) ^ 2 * ε ^ 3 = a ^ 2) (hr : 0 < r) (hKρ : 0 < Kρ) (_hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Kρ * √r)
    (_hM : 0 < M) (hMhi : M ≤ 16 * (c * ρ)) (h4 : a ≤ 16 * (M * r)) :
    min 1 ((k / (256 * Kρ)) ^ 2) * ε ≤ r := by
  have hs0 : 0 ≤ √r := Real.sqrt_nonneg r
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  have h1 : a ≤ 256 * Kρ * c * (r * √r) := by
    have e1 : M * r ≤ 16 * (c * ρ) * r := mul_le_mul_of_nonneg_right hMhi hr.le
    have e2 : c * ρ ≤ c * (Kρ * √r) := mul_le_mul_of_nonneg_left hρ hc.le
    have e3 : 16 * (c * ρ) * r ≤ 16 * (c * (Kρ * √r)) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    nlinarith only [h4, e1, e3]
  have h2 : a ^ 2 ≤ (256 * Kρ * c) ^ 2 * r ^ 3 := by
    have := pow_le_pow_left₀ ha.le h1 2
    calc a ^ 2 ≤ (256 * Kρ * c * (r * √r)) ^ 2 := this
      _ = (256 * Kρ * c) ^ 2 * (r ^ 2 * (√r * √r)) := by ring
      _ = (256 * Kρ * c) ^ 2 * r ^ 3 := by rw [hss]; ring
  set q0 : ℝ := (k / (256 * Kρ)) ^ 2 with hq0
  have hq00 : 0 < q0 := by positivity
  have h3 : q0 * ε ^ 3 ≤ r ^ 3 := by
    have h4' : (k * c) ^ 2 * ε ^ 3 ≤ (256 * Kρ * c) ^ 2 * r ^ 3 := by rw [hεc]; exact h2
    have e : (256 * Kρ * c) ^ 2 * (q0 * ε ^ 3) = (k * c) ^ 2 * ε ^ 3 := by
      rw [hq0]; field_simp
    have hpos : 0 < (256 * Kρ * c) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [e, h4']
  set q : ℝ := min 1 q0 with hq
  have hq0' : 0 < q := lt_min one_pos hq00
  have hq1 : q ≤ 1 := min_le_left _ _
  have hq2 : q ≤ q0 := min_le_right _ _
  have h5 : (q * ε) ^ 3 ≤ r ^ 3 := by
    have : (q * ε) ^ 3 = q ^ 3 * ε ^ 3 := by ring
    rw [this]
    have hq3 : q ^ 3 ≤ q := by nlinarith only [hq0', hq1, mul_pos hq0' hq0']
    have hε3 : 0 ≤ ε ^ 3 := by positivity
    calc q ^ 3 * ε ^ 3 ≤ q * ε ^ 3 := mul_le_mul_of_nonneg_right hq3 hε3
      _ ≤ q0 * ε ^ 3 := mul_le_mul_of_nonneg_right hq2 hε3
      _ ≤ r ^ 3 := h3
  exact (pow_le_pow_iff_left₀ (by positivity) hr.le (by norm_num)).mp h5

/-- `X' = M^{-1} ≍ ε/a`. -/
lemma alg_x1 {k c a ε r M ρ Kρ : ℝ} (hk : 0 < k) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (hεc : (k * c) ^ 2 * ε ^ 3 = a ^ 2) (hr : 0 < r) (hr2 : r ≤ 5 / 2 * ε) (hKρ : 0 < Kρ) (_hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ Kρ * √r) (hM : 0 < M) (hMhi : M ≤ 16 * (c * ρ)) (h4 : a ≤ 16 * (M * r)) :
    M⁻¹ * a ≤ 40 * ε ∧ ε ≤ (27 * Kρ / k + 1) * (a * M⁻¹) := by
  have hs0 : 0 ≤ √r := Real.sqrt_nonneg r
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  constructor
  · rw [inv_mul_eq_div, div_le_iff₀ hM]
    nlinarith only [h4, hr2, hM, hε]
  · -- `(M ε)² ≤ 640 Kρ² a²/k²`
    have h1 : M ^ 2 ≤ 256 * Kρ ^ 2 * c ^ 2 * r := by
      have e1 : c * ρ ≤ c * (Kρ * √r) := mul_le_mul_of_nonneg_left hρ hc.le
      have e2 : M ≤ 16 * (c * (Kρ * √r)) := by linarith
      have := pow_le_pow_left₀ hM.le e2 2
      calc M ^ 2 ≤ (16 * (c * (Kρ * √r))) ^ 2 := this
        _ = 256 * Kρ ^ 2 * c ^ 2 * (√r * √r) := by ring
        _ = _ := by rw [hss]
    have h2 : (M * ε) ^ 2 ≤ 640 * Kρ ^ 2 * ((k * c) ^ 2 * ε ^ 3) / k ^ 2 := by
      have e : (M * ε) ^ 2 = M ^ 2 * ε ^ 2 := by ring
      rw [e, le_div_iff₀ (by positivity)]
      have h3 : M ^ 2 * ε ^ 2 * k ^ 2 ≤ 256 * Kρ ^ 2 * c ^ 2 * r * ε ^ 2 * k ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ε ^ 2 * k ^ 2)
        nlinarith only [this]
      have h4' : 256 * Kρ ^ 2 * c ^ 2 * r * ε ^ 2 * k ^ 2 ≤ 256 * Kρ ^ 2 * c ^ 2 * (5 / 2 * ε) * ε ^ 2 * k ^ 2 := by
        have : 0 ≤ 256 * Kρ ^ 2 * c ^ 2 * ε ^ 2 * k ^ 2 := by positivity
        nlinarith only [this, hr2]
      nlinarith only [h3, h4']
    rw [hεc] at h2
    have h3 : (M * ε) ^ 2 ≤ (26 * Kρ / k * a) ^ 2 := by
      have e : 640 * Kρ ^ 2 * a ^ 2 / k ^ 2 = (Real.sqrt 640 * Kρ / k * a) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hs : Real.sqrt 640 ≤ 26 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have e2 : (Real.sqrt 640 * Kρ / k * a) ^ 2 ≤ (26 * Kρ / k * a) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have : Real.sqrt 640 * Kρ / k ≤ 26 * Kρ / k := by
          apply div_le_div_of_nonneg_right _ hk.le
          exact mul_le_mul_of_nonneg_right hs hKρ.le
        exact mul_le_mul_of_nonneg_right this ha.le
      calc (M * ε) ^ 2 ≤ 640 * Kρ ^ 2 * a ^ 2 / k ^ 2 := h2
        _ = _ := e
        _ ≤ _ := e2
    have h4 : M * ε ≤ 26 * Kρ / k * a :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have h5 : ε ≤ 26 * Kρ / k * a * M⁻¹ := by
      calc ε = (M * ε) * M⁻¹ := by field_simp
        _ ≤ (26 * Kρ / k * a) * M⁻¹ := mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr hM.le)
    have h6 : 0 ≤ Kρ / k * (a * M⁻¹) := by positivity
    have h7 : 0 ≤ a * M⁻¹ := by positivity
    have e : 27 * Kρ / k = 27 * (Kρ / k) := by ring
    have e2 : 26 * Kρ / k * a * M⁻¹ = 26 * (Kρ / k * (a * M⁻¹)) := by ring
    rw [e]
    rw [e2] at h5
    linarith only [h5, h6, h7]


/-- `|X''| a ≤ 16 X'` for `X'' = -M_2 M^{-3}`. -/
lemma alg_x2 {a M M2 : ℝ} (_ha : 0 < a) (hM : 0 < M) (h6 : |M2| * a ≤ 16 * M ^ 2) :
    |-(M2 * (M⁻¹) ^ 3)| * a ≤ 16 * M⁻¹ := by
  rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (M⁻¹) ^ 3)]
  have : |M2| * (M⁻¹) ^ 3 * a = (|M2| * a) * (M⁻¹) ^ 3 := by ring
  rw [this]
  calc (|M2| * a) * (M⁻¹) ^ 3 ≤ (16 * M ^ 2) * (M⁻¹) ^ 3 :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = 16 * M⁻¹ := by field_simp


/-- `|M_3| a² ≤ K M³` from `a ≤ 16 M r`, `c ρ ≤ 16 M`, `3 k √r ≤ ρ`, `1 ≤ c r` and the bound `|M_3| r² √r ≤ c C_ρ ρ √r/2 + D`. -/
lemma alg_m3 {k c a r M M3 ρ Cρ D : ℝ} (hk : 0 < k) (hc : 0 < c) (ha : 0 < a) (hr : 0 < r) (hM : 0 < M)
    (hCρ : 0 ≤ Cρ) (hD : 0 ≤ D) (hMlo : c * ρ ≤ 16 * M) (hρ : 3 * k * √r ≤ ρ) (h4 : a ≤ 16 * (M * r))
    (hcr : 1 ≤ c * r) (hM3 : |M3| * (r ^ 2 * √r) ≤ c * Cρ * ρ * √r / 2 + D) :
    |M3| * a ^ 2 ≤ (2048 * Cρ + 4096 * D / (3 * k)) * M ^ 3 := by
  have hs : 0 < √r := Real.sqrt_pos.mpr hr
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hA3 : |M3| * r ^ 2 ≤ c * Cρ * ρ / 2 + D / √r := by
    have h1 : |M3| * r ^ 2 = (|M3| * (r ^ 2 * √r)) / √r := by field_simp
    rw [h1, div_le_iff₀ hs]
    have e : (c * Cρ * ρ / 2 + D / √r) * √r = c * Cρ * ρ * √r / 2 + D := by field_simp
    rw [e]; exact hM3
  have hcρ : c * Cρ * ρ ≤ 16 * Cρ * M := by
    have := mul_le_mul_of_nonneg_left hMlo hCρ
    nlinarith only [this]
  have hMs : 3 * k / 16 ≤ M * √r := by
    have h1 : c * (3 * k * √r) ≤ c * ρ := mul_le_mul_of_nonneg_left hρ hc.le
    have h2 : 3 * k * c * √r ≤ 16 * M := by nlinarith only [h1, hMlo]
    have h3 : 3 * k * c * (√r * √r) ≤ 16 * M * √r := by
      have := mul_le_mul_of_nonneg_right h2 hs.le
      nlinarith only [this]
    rw [hss] at h3
    nlinarith only [h3, hcr, hk]
  have hDs : D / √r ≤ 16 * D / (3 * k) * M := by
    rw [div_le_iff₀ hs]
    have : D * (3 * k) ≤ 16 * D * (M * √r) := by nlinarith only [hMs, hD]
    have e : 16 * D / (3 * k) * M * √r = 16 * D * (M * √r) / (3 * k) := by ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [this]
  have hA4 : |M3| * r ^ 2 ≤ (8 * Cρ + 16 * D / (3 * k)) * M := by
    have : (8 * Cρ + 16 * D / (3 * k)) * M = 8 * Cρ * M + 16 * D / (3 * k) * M := by ring
    rw [this]
    linarith only [hA3, hcρ, hDs]
  have ha2 : a ^ 2 ≤ 256 * M ^ 2 * r ^ 2 := by
    have := pow_le_pow_left₀ ha.le h4 2
    nlinarith only [this]
  calc |M3| * a ^ 2 ≤ |M3| * (256 * M ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left ha2 (abs_nonneg _)
    _ = 256 * M ^ 2 * (|M3| * r ^ 2) := by ring
    _ ≤ 256 * M ^ 2 * ((8 * Cρ + 16 * D / (3 * k)) * M) :=
        mul_le_mul_of_nonneg_left hA4 (by positivity)
    _ = (2048 * Cρ + 4096 * D / (3 * k)) * M ^ 3 := by ring

/-- `|X'''| a² ≤ K X'` for `X''' = -(M_3 M^{-4} + 3 M_2 M^{-2} X'')`, `X'' = -M_2 M^{-3}`. -/
lemma alg_x3 {a M M2 M3 K : ℝ} (ha : 0 < a) (hM : 0 < M) (h6 : |M2| * a ≤ 16 * M ^ 2)
    (h3 : |M3| * a ^ 2 ≤ K * M ^ 3) (_hK : 0 ≤ K) :
    |-(M3 * (M⁻¹) ^ 4 + 3 * M2 * (M⁻¹) ^ 2 * (-(M2 * (M⁻¹) ^ 3)))| * a ^ 2 ≤ (K + 768) * M⁻¹ := by
  have hY : 0 < M⁻¹ := inv_pos.mpr hM
  rw [abs_neg]
  have e : M3 * (M⁻¹) ^ 4 + 3 * M2 * (M⁻¹) ^ 2 * (-(M2 * (M⁻¹) ^ 3)) =
      M3 * (M⁻¹) ^ 4 - 3 * M2 ^ 2 * (M⁻¹) ^ 5 := by ring
  rw [e]
  have h1 : |M3 * (M⁻¹) ^ 4 - 3 * M2 ^ 2 * (M⁻¹) ^ 5| ≤ |M3| * (M⁻¹) ^ 4 + 3 * M2 ^ 2 * (M⁻¹) ^ 5 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < (M⁻¹) ^ 4), abs_of_nonneg (by positivity : 0 ≤ 3 * M2 ^ 2 * (M⁻¹) ^ 5)]
  have h2 : |M3| * (M⁻¹) ^ 4 * a ^ 2 ≤ K * M⁻¹ := by
    have e1 : |M3| * (M⁻¹) ^ 4 * a ^ 2 = (|M3| * a ^ 2) * (M⁻¹) ^ 4 := by ring
    rw [e1]
    calc (|M3| * a ^ 2) * (M⁻¹) ^ 4 ≤ (K * M ^ 3) * (M⁻¹) ^ 4 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = K * M⁻¹ := by field_simp
  have h4 : 3 * M2 ^ 2 * (M⁻¹) ^ 5 * a ^ 2 ≤ 768 * M⁻¹ := by
    have e1 : 3 * M2 ^ 2 * (M⁻¹) ^ 5 * a ^ 2 = 3 * (|M2| * a) ^ 2 * (M⁻¹) ^ 5 := by
      rw [mul_pow, sq_abs]; ring
    rw [e1]
    have h5 : (|M2| * a) ^ 2 ≤ (16 * M ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    calc 3 * (|M2| * a) ^ 2 * (M⁻¹) ^ 5 ≤ 3 * (16 * M ^ 2) ^ 2 * (M⁻¹) ^ 5 := by gcongr
      _ = 768 * M⁻¹ := by field_simp; ring
  calc |M3 * (M⁻¹) ^ 4 - 3 * M2 ^ 2 * (M⁻¹) ^ 5| * a ^ 2
      ≤ (|M3| * (M⁻¹) ^ 4 + 3 * M2 ^ 2 * (M⁻¹) ^ 5) * a ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = |M3| * (M⁻¹) ^ 4 * a ^ 2 + 3 * M2 ^ 2 * (M⁻¹) ^ 5 * a ^ 2 := by ring
    _ ≤ K * M⁻¹ + 768 * M⁻¹ := add_le_add h2 h4
    _ = (K + 768) * M⁻¹ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
