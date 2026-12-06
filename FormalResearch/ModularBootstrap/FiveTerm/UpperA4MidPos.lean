module

public import Mathlib

/-!
# FIVE-U assembly A4, Mid cells: the positive side as `amp · Bk`

Pure arithmetic assembling the three positive-side inputs of the Mid comparison at a point `x` of the cell of `a_n`:
* `U ≥ (1 - e) P_s Re W` (`e7_window_lower_sharpOf`, `0 ≤ e`),
* `Re W ≥ (Ai² T + ½ A_base · cm)(1 - err)` (`E8cellMid`/`E8cellMidNearOf`, `0 ≤ err`, with `cm = Υ_n Bk`, `Bk ≥ 0` the height bracket),
* `P_s A_base Υ_x ≥ 2 amp (1 - ε_ρ)` (`bridge_mid_lowerOf`), `ϑ = Υ_n/Υ_x`;
conclusion `U ≥ (1 - e - err) (amp (1 - ε_ρ) ϑ Bk + P_s Ai² T)` when `e + err ≤ 1`.  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPos

theorem pos_side {U Ps ReW e err AiT Abase Ups Upx Bk amp ρ : ℝ} (hPs : 0 ≤ Ps) (he : 0 ≤ e) (herr : 0 ≤ err)
    (hee : e + err ≤ 1) (hAiT : 0 ≤ AiT) (hAbase : 0 ≤ Abase) (hUps : 0 ≤ Ups) (hUpx : 0 < Upx) (hBk : 0 ≤ Bk)
    (hU : (1 - e) * Ps * ReW ≤ U) (hW : (AiT + 1 / 2 * Abase * (Ups * Bk)) * (1 - err) ≤ ReW)
    (hPA : 2 * amp * (1 - ρ) ≤ Ps * Abase * Upx) :
    (1 - e - err) * (amp * (1 - ρ) * (Ups / Upx) * Bk + Ps * AiT) ≤ U := by
  have h1e : 0 ≤ 1 - e := by linarith
  have h1err : 0 ≤ 1 - err := by linarith
  have h3 : 0 ≤ 1 - e - err := by linarith
  set Q : ℝ := 1 / 2 * Ps * Abase * (Ups * Bk) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ1 : amp * (1 - ρ) * (Ups / Upx) * Bk ≤ Q := by
    have hr : 0 ≤ Ups / Upx * Bk := by positivity
    have := mul_le_mul_of_nonneg_right hPA hr
    have e : 1 / 2 * Ps * Abase * (Ups * Bk) = 1 / 2 * (Ps * Abase * Upx) * (Ups / Upx * Bk) := by
      field_simp
    rw [hQ, e]
    nlinarith only [this]
  have hW' : Ps * (AiT + 1 / 2 * Abase * (Ups * Bk)) * (1 - err) ≤ Ps * ReW := by
    have := mul_le_mul_of_nonneg_left hW hPs
    nlinarith only [this]
  have hsum : 0 ≤ Ps * AiT + Q := by positivity
  have h4 : (1 - e) * (Ps * AiT + Q) * (1 - err) ≤ (1 - e) * Ps * ReW := by
    have e1 : Ps * (AiT + 1 / 2 * Abase * (Ups * Bk)) = Ps * AiT + Q := by rw [hQ]; ring
    rw [e1] at hW'
    have := mul_le_mul_of_nonneg_left hW' h1e
    nlinarith only [this]
  have h5 : (1 - e - err) * (Ps * AiT + Q) ≤ (1 - e) * (Ps * AiT + Q) * (1 - err) := by
    nlinarith only [mul_nonneg (mul_nonneg he herr) hsum]
  have h6 : (1 - e - err) * (amp * (1 - ρ) * (Ups / Upx) * Bk + Ps * AiT) ≤ (1 - e - err) * (Ps * AiT + Q) := by
    apply mul_le_mul_of_nonneg_left _ h3
    linarith only [hQ1]
  linarith only [h4, h5, h6, hU]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPos.pos_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pos_side

/-- **The Mid comparison, final arithmetic** (all hypotheses are relative to the unit `amp · rn`, `rn = R_n (1 - e^{-A_n})`).
`Bk = rn (1 + C_I εb) - qn + C_I Z` is the height bracket (`Z` the absolute buffer terms, `εb` the relative one);
the positive side gives `U ≥ (1 - E₁) amp Bk` (`pos_side`, `Ai²T P_s ≥ 0` dropped), the negative side
`H ≥ gA Ai² - amp P₁ + amp qx - Erem` (`neg_mid_pt` + the two cancellations of `UpperA4MidCancel`).
Mismatches are *constant plus linear in the node distance δ*: `E₁ ≤ e0 + e1 δ`, `P₁ ≤ rn (1 + m0 + m1 δ)`,
`|qn - qx| ≤ rn (s0 + s1 δ)`, `|qn| ≤ kq rn`; the `Ai²` gain is `Gt δ² ≤ gA Ai²` (`airy_sq_lower_node`).
`(H1)` the constant mismatches are `≤ C_I εb/8`; `(H2)` the AM-GM remainder of the linear ones is `≤ C_I εb/8` (per unit);
`(H3)` the absolute errors `Erem ≤ amp C_I Z/4 + amp rn C_I εb/8`. -/
theorem mid_final {amp rn Z CI εb δ Ai2 gA Gt Bk qn qx P1 E1 Erem e0 e1 m0 m1 s0 s1 kq : ℝ}
    (hamp : 0 ≤ amp) (hrn : 0 ≤ rn) (hZ : 0 ≤ Z) (hCI : 0 ≤ CI) (hεb : 0 ≤ εb) (_hδ : 0 ≤ δ) (hGt : 0 < Gt)
    (_he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hs1 : 0 ≤ s1) (hm1 : 0 ≤ m1) (hkq : 0 ≤ kq)
    (hBk : Bk = rn * (1 + CI * εb) - qn + CI * Z) (_hBk0 : 0 ≤ Bk)
    (hE0 : 0 ≤ E1) (hE1 : E1 ≤ 1 / 2) (hE : E1 ≤ e0 + e1 * δ)
    (hP1 : P1 ≤ rn * (1 + m0 + m1 * δ)) (hq : |qn - qx| ≤ rn * (s0 + s1 * δ)) (hqn : |qn| ≤ kq * rn)
    (hAi : Gt * δ ^ 2 ≤ gA * Ai2)
    (H1 : s0 + m0 + e0 * (1 + kq) ≤ CI * εb / 8)
    (H2 : amp * rn * (s1 + m1 + e1 * (1 + kq)) ^ 2 ≤ Gt * (CI * εb) / 2)
    (H3 : Erem ≤ amp * (CI * Z / 4) + amp * rn * (CI * εb / 8)) :
    0 ≤ (1 - E1) * amp * Bk - amp * P1 + amp * qx + gA * Ai2 - Erem := by
  set a0 : ℝ := s0 + m0 + e0 * (1 + kq) with ha0
  set a1 : ℝ := s1 + m1 + e1 * (1 + kq) with ha1
  have ha1' : 0 ≤ a1 := by rw [ha1]; positivity
  have hq1 := abs_le.mp hq
  have hq2 := abs_le.mp hqn
  -- E1 * Bk
  have hBkup : Bk ≤ rn * (1 + CI * εb + kq) + CI * Z := by
    rw [hBk]; nlinarith only [hq2.1, hq2.2]
  have hE1Bk : E1 * Bk ≤ (e0 + e1 * δ) * (rn * (1 + kq)) + 1 / 2 * (rn * (CI * εb)) + 1 / 2 * (CI * Z) := by
    have h1 : E1 * Bk ≤ E1 * (rn * (1 + kq)) + E1 * (rn * (CI * εb)) + E1 * (CI * Z) := by
      have := mul_le_mul_of_nonneg_left hBkup hE0
      nlinarith only [this]
    have h2 : E1 * (rn * (1 + kq)) ≤ (e0 + e1 * δ) * (rn * (1 + kq)) :=
      mul_le_mul_of_nonneg_right hE (by positivity)
    have h3 : E1 * (rn * (CI * εb)) ≤ 1 / 2 * (rn * (CI * εb)) :=
      mul_le_mul_of_nonneg_right hE1 (by positivity)
    have h4 : E1 * (CI * Z) ≤ 1 / 2 * (CI * Z) := mul_le_mul_of_nonneg_right hE1 (by positivity)
    linarith only [h1, h2, h3, h4]
  -- per-unit bound
  have hunit : amp * (rn * (CI * εb) / 2 + CI * Z / 2 - rn * a0 - rn * a1 * δ) ≤
      amp * ((1 - E1) * Bk - P1 + qx) := by
    apply mul_le_mul_of_nonneg_left _ hamp
    have e1' : (e0 + e1 * δ) * (rn * (1 + kq)) = rn * (e0 * (1 + kq)) + rn * (e1 * (1 + kq)) * δ := by ring
    have hPP : P1 ≤ rn + rn * m0 + rn * m1 * δ := by nlinarith only [hP1]
    have : (1 - E1) * Bk - P1 + qx = Bk - P1 + qx - E1 * Bk := by ring
    rw [this]
    have hB2 : Bk - P1 + qx = rn * (CI * εb) + CI * Z + (qx - qn) + rn - P1 := by rw [hBk]; ring
    have hqq : -(rn * (s0 + s1 * δ)) ≤ qx - qn := by linarith only [hq1.2]
    rw [ha0, ha1]
    nlinarith only [hB2, hqq, hPP, hE1Bk, e1']
  -- AM-GM
  have hamgm : amp * rn * a1 * δ ≤ Gt * δ ^ 2 + (amp * rn * a1) ^ 2 / (4 * Gt) := by
    have h0 : 0 ≤ (2 * Gt * δ - amp * rn * a1) ^ 2 := sq_nonneg _
    have : Gt * δ ^ 2 + (amp * rn * a1) ^ 2 / (4 * Gt) - amp * rn * a1 * δ =
        (2 * Gt * δ - amp * rn * a1) ^ 2 / (4 * Gt) := by field_simp; ring
    have h1 : 0 ≤ (2 * Gt * δ - amp * rn * a1) ^ 2 / (4 * Gt) := by positivity
    linarith only [this, h1]
  have hrem : (amp * rn * a1) ^ 2 / (4 * Gt) ≤ amp * rn * (CI * εb / 8) := by
    rw [div_le_iff₀ (by positivity)]
    have : (amp * rn * a1) ^ 2 = (amp * rn) * (amp * rn * a1 ^ 2) := by ring
    rw [this]
    have h2 : amp * rn * a1 ^ 2 ≤ Gt * (CI * εb) / 2 := H2
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hamp hrn)
    nlinarith only [this]
  have hH1 : amp * (rn * a0) ≤ amp * rn * (CI * εb / 8) := by
    have := mul_le_mul_of_nonneg_left H1 (mul_nonneg hamp hrn)
    nlinarith only [this]
  have hcore : 0 ≤ amp * (rn * (CI * εb) / 2 + CI * Z / 2 - rn * a0 - rn * a1 * δ) + Gt * δ ^ 2 -
      (amp * (CI * Z / 4) + amp * rn * (CI * εb / 8)) := by
    have e : amp * (rn * (CI * εb) / 2 + CI * Z / 2 - rn * a0 - rn * a1 * δ) =
        amp * rn * (CI * εb) / 2 + amp * (CI * Z) / 2 - amp * (rn * a0) - amp * rn * a1 * δ := by ring
    rw [e]
    have hZ0 : 0 ≤ amp * (CI * Z) := by positivity
    have hR0 : 0 ≤ amp * rn * (CI * εb) := by positivity
    nlinarith only [hamgm, hrem, hH1, hZ0, hR0]
  nlinarith only [hunit, hcore, hAi, H3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPos.mid_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_final

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPos
