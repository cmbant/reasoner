module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCmp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBud

/-!
# FIVE-U assembly A4, far Mid cells: `mid_wire` with the order conditions `H1`, `H2` discharged

`far_scalar`: for `C_I ≥ C_I^*` (constants of the `P_0`-level data) and `c ≥ c_0` (depending on the `P`-level constants and `C_I`),
`mid_wire` holds with `H1` and `H2` replaced by the order hypotheses `s0 ≤ K_{s0} ε_b`, `m0 ≤ K_{m0} ε_b`, `e0 = K_{0e} ε_b + K_p(…) + 1_{n ≤ M} K_n(…)`,
`s1, m1, e1 ≤ K n^{-2/3}`, `kq ≤ 1/2`, `amp r_n ≤ K_φ Φ`, `G_t = G_0 Φ n^{2/3}`; `H3` stays a hypothesis (it is `erem_far`).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarS

open UpperA4MidCmp UpperA4MidOrd UpperA4MidBud

theorem far_scalar (K0e Kp Kn M CI Ks0 Km0 Kφ Ka G0 : ℝ) (hCIp : 0 < CI) (_hK0e : 0 ≤ K0e) (_hKs0 : 0 ≤ Ks0)
    (_hKm0 : 0 ≤ Km0) (hCI1 : 16 * (Ks0 + Km0 + 3 / 2 * K0e) ≤ CI) (hCI2 : 2 * Kφ * Ka ^ 2 / G0 ≤ CI)
    (hKφ : 0 ≤ Kφ) (hKa : 0 ≤ Ka) (hG0 : 0 < G0) (hKp : 0 ≤ Kp) (_hKn : 0 ≤ Kn) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ nr : ℝ, 1 ≤ nr →
    ∀ {U H Ps ReW e err ρ AiT Abase Ups Upx amp rn Z εb δ Ai2 gA Gt Bk qn qx P1 Erem e0 e1 m0 m1 s0 s1 kq Φ : ℝ},
    0 ≤ Ps → 0 ≤ e → 0 ≤ err → 0 ≤ ρ → ρ ≤ 1 → e + err ≤ 1 → 0 ≤ AiT → 0 ≤ Abase → 0 ≤ Ups → 0 < Upx →
    (1 - e) * Ps * ReW ≤ U → (AiT + 1 / 2 * Abase * (Ups * Bk)) * (1 - err) ≤ ReW →
    2 * amp * (1 - ρ) ≤ Ps * Abase * Upx → 0 ≤ amp → 0 ≤ rn → 0 ≤ Z → 0 ≤ δ → 0 < Gt →
    0 ≤ e0 → 0 ≤ e1 → 0 ≤ s1 → 0 ≤ m1 → 0 ≤ kq →
    Bk = rn * (1 + CI * εb) - qn + CI * Z → 0 ≤ Bk →
    e + err + ρ + |Ups / Upx - 1| ≤ 1 / 2 → e + err + ρ + |Ups / Upx - 1| ≤ e0 + e1 * δ →
    P1 ≤ rn * (1 + m0 + m1 * δ) → |qn - qx| ≤ rn * (s0 + s1 * δ) → |qn| ≤ kq * rn →
    Gt * δ ^ 2 ≤ gA * Ai2 →
    c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c ≤ εb → nr ^ (-2 : ℝ) ≤ εb →
    s0 ≤ Ks0 * εb → m0 ≤ Km0 * εb → kq ≤ 1 / 2 →
    e0 = K0e * εb + Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
      (if nr ≤ M then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) →
    s1 + m1 + e1 * (1 + kq) ≤ Ka * nr ^ (-(2 / 3) : ℝ) →
    0 < Φ → amp * rn ≤ Kφ * Φ → Gt = G0 * Φ * nr ^ (2 / 3 : ℝ) → 0 ≤ s1 + m1 + e1 * (1 + kq) →
    Erem ≤ amp * (CI * Z / 4) →
    gA * Ai2 - amp * P1 + amp * qx - Erem ≤ H →
    0 ≤ U + H := by
  obtain ⟨c0, hc0, hb⟩ := budget_H1 (Ks0 + Km0 + 3 / 2 * K0e) (3 / 2 * Kp) (3 / 2 * Kn) M CI hCI1 hCIp
  refine ⟨c0, hc0, fun c hc nr hnr U H Ps ReW e err ρ AiT Abase Ups Upx amp rn Z εb δ Ai2 gA Gt Bk qn qx P1 Erem
    e0 e1 m0 m1 s0 s1 kq Φ hPs he herr hρ hρ1 hee hAiT hAbase hUps hUpx hU hW hPA hamp hrn hZ hδ hGt he0 he1 hs1 hm1 hkq
    hBk hBk0 hE1 hE hP1 hq hqn hAi hεb hεb2 hs0 hm0 hkq2 he0d ha1 hΦ hamprn hGtd hapos hErem hH => ?_⟩
  have hc0' : 0 < c := by linarith
  have hCI0 : 0 ≤ CI := hCIp.le
  have hεb0 : 0 ≤ εb := by
    have : 0 ≤ c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hc0'.le _) (Real.rpow_nonneg (by linarith) _)
    have h2 : 0 ≤ c ^ (-1 : ℝ) * Real.log c :=
      mul_nonneg (Real.rpow_nonneg hc0'.le _) (Real.log_nonneg (by linarith))
    linarith
  have hH1 : s0 + m0 + e0 * (1 + kq) ≤ CI * εb / 8 := by
    refine hb c hc nr _ εb hnr hεb ?_
    have h1 : e0 * (1 + kq) ≤ e0 * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) he0
    have hpar : 0 ≤ Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) := by
      have : 0 ≤ c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hc0'.le _) (Real.rpow_nonneg (by linarith) _)
      have : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0'.le _
      positivity
    rw [he0d] at h1 ⊢
    split_ifs at h1 ⊢ with hM
    · nlinarith only [h1, hs0, hm0]
    · nlinarith only [h1, hs0, hm0]
  have hH2 : amp * rn * (s1 + m1 + e1 * (1 + kq)) ^ 2 ≤ Gt * (CI * εb) / 2 :=
    budget_H2 hΦ hamprn (mul_nonneg hamp hrn) hapos ha1 hGtd hG0 (by linarith) hεb2 hCI2 hKφ hKa
  have hH3 : Erem ≤ amp * (CI * Z / 4) + amp * rn * (CI * εb / 8) := by
    have : 0 ≤ amp * rn * (CI * εb / 8) := by positivity
    linarith only [hErem, this]
  exact mid_wire hPs he herr hρ hρ1 hee hAiT hAbase hUps hUpx hU hW hPA hamp hrn hZ hCI0 hεb0 hδ hGt he0 he1 hs1 hm1 hkq
    hBk hBk0 hE1 hE hP1 hq hqn hAi hH1 hH2 hH3 hH

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarS.far_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_scalar

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarS
