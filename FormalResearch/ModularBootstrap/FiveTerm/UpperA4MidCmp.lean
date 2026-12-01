module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPos

/-!
# FIVE-U assembly A4, Mid cells: the pointwise comparison as one scalar statement

`mid_wire` joins the positive side (`UpperA4MidPos.pos_side`: `U ≥ (1 - e - err)(amp (1 - ρ) ϑ Bk + P_s Ai² T)`) with the
negative side (`UpperA4MidNeg.neg_mid_pt` after the band-clause and `C_sub` cancellations: `H ≥ gA Ai² - amp P₁ + amp q_x - Erem`)
through `UpperA4MidPos.mid_final`; `E₁ = e + err + ρ + |ϑ - 1|`.  Everything that is left to discharge from the `E`-clauses is
a scalar hypothesis of order type: the constants `e0, e1, m0, m1, s0, s1, kq` and the three conditions `H1, H2, H3` of `mid_final`.
Class: proved (pure arithmetic).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCmp

open FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPos

/-- `(1 - a)(1 - ρ) ϑ ≥ 1 - (a + ρ + |ϑ - 1|)` for `a, ρ ∈ [0, 1]`. -/
lemma factor_theta {a ρ ϑ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    1 - (a + ρ + |ϑ - 1|) ≤ (1 - a) * (1 - ρ) * ϑ := by
  have h1 : 1 - |ϑ - 1| ≤ ϑ := by
    have := neg_abs_le (ϑ - 1); linarith only [this]
  have h2 : 0 ≤ (1 - a) * (1 - ρ) := mul_nonneg (by linarith) (by linarith)
  have h3 : 1 - a - ρ ≤ (1 - a) * (1 - ρ) := by nlinarith only [mul_nonneg ha hρ]
  have h4 : 0 ≤ |ϑ - 1| := abs_nonneg _
  have h5 : (1 - a) * (1 - ρ) ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hρ1 ha, ha, hρ]
  have h6 : (1 - a) * (1 - ρ) * |ϑ - 1| ≤ |ϑ - 1| := by nlinarith only [mul_le_mul_of_nonneg_right h5 h4]
  nlinarith only [mul_le_mul_of_nonneg_left h1 h2, h3, h6]

/-- **The pointwise Mid comparison, scalar form**: `0 ≤ U + H`. -/
theorem mid_wire {U H Ps ReW e err ρ AiT Abase Ups Upx amp rn Z CI εb δ Ai2 gA Gt Bk qn qx P1 Erem
    e0 e1 m0 m1 s0 s1 kq : ℝ}
    (hPs : 0 ≤ Ps) (he : 0 ≤ e) (herr : 0 ≤ err) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hee : e + err ≤ 1)
    (hAiT : 0 ≤ AiT) (hAbase : 0 ≤ Abase) (hUps : 0 ≤ Ups) (hUpx : 0 < Upx)
    (hU : (1 - e) * Ps * ReW ≤ U) (hW : (AiT + 1 / 2 * Abase * (Ups * Bk)) * (1 - err) ≤ ReW)
    (hPA : 2 * amp * (1 - ρ) ≤ Ps * Abase * Upx)
    (hamp : 0 ≤ amp) (hrn : 0 ≤ rn) (hZ : 0 ≤ Z) (hCI : 0 ≤ CI) (hεb : 0 ≤ εb) (hδ : 0 ≤ δ) (hGt : 0 < Gt)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hs1 : 0 ≤ s1) (hm1 : 0 ≤ m1) (hkq : 0 ≤ kq)
    (hBk : Bk = rn * (1 + CI * εb) - qn + CI * Z) (hBk0 : 0 ≤ Bk)
    (hE1 : e + err + ρ + |Ups / Upx - 1| ≤ 1 / 2) (hE : e + err + ρ + |Ups / Upx - 1| ≤ e0 + e1 * δ)
    (hP1 : P1 ≤ rn * (1 + m0 + m1 * δ)) (hq : |qn - qx| ≤ rn * (s0 + s1 * δ)) (hqn : |qn| ≤ kq * rn)
    (hAi : Gt * δ ^ 2 ≤ gA * Ai2)
    (H1 : s0 + m0 + e0 * (1 + kq) ≤ CI * εb / 8)
    (H2 : amp * rn * (s1 + m1 + e1 * (1 + kq)) ^ 2 ≤ Gt * (CI * εb) / 2)
    (H3 : Erem ≤ amp * (CI * Z / 4) + amp * rn * (CI * εb / 8))
    (hH : gA * Ai2 - amp * P1 + amp * qx - Erem ≤ H) :
    0 ≤ U + H := by
  have hee1 : e + err ≤ 1 := hee
  have hpos := pos_side hPs he herr hee hAiT hAbase hUps hUpx hBk0 hU hW hPA
  set E1 : ℝ := e + err + ρ + |Ups / Upx - 1| with hE1d
  have hE10 : 0 ≤ E1 := by rw [hE1d]; positivity
  have hmid := mid_final hamp hrn hZ hCI hεb hδ hGt he0 he1 hs1 hm1 hkq hBk hBk0 hE10 hE1 hE hP1 hq hqn hAi H1 H2 H3
  have hft := factor_theta (a := e + err) (ϑ := Ups / Upx) (add_nonneg he herr) hee1 hρ hρ1
  have hk : 0 ≤ amp * Bk := mul_nonneg hamp hBk0
  have h1 : (1 - E1) * (amp * Bk) ≤ (1 - e - err) * (amp * (1 - ρ) * (Ups / Upx) * Bk) := by
    have := mul_le_mul_of_nonneg_right hft hk
    have e1 : (1 - (e + err)) * (1 - ρ) * (Ups / Upx) * (amp * Bk) =
        (1 - e - err) * (amp * (1 - ρ) * (Ups / Upx) * Bk) := by ring
    rw [hE1d]
    nlinarith only [this, e1]
  have h2 : 0 ≤ (1 - e - err) * (Ps * AiT) := mul_nonneg (by linarith) (mul_nonneg hPs hAiT)
  have h3 : (1 - E1) * amp * Bk = (1 - E1) * (amp * Bk) := by ring
  nlinarith only [hpos, h1, h2, h3, hmid, hH]

/-- `0 ≤ u E + (-h E)`, `E > 0` gives `h ≤ u` (`U = u e^{cL}`, `H = -ĥ e^{cL}`). -/
lemma le_of_UH {u h E : ℝ} (hE : 0 < E) (hUH : 0 ≤ u * E + -h * E) : h ≤ u := by
  have : 0 ≤ (u - h) * E := by linarith only [hUH]
  have := nonneg_of_mul_nonneg_left this hE
  linarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCmp.mid_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_wire

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCmp
