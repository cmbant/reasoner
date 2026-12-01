module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSmall
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarQ
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarS
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1

/-!
# FIVE-U assembly A4, far Mid cells: the pointwise comparison on evaluated scalars

`far_point` joins `e_sum`, `amp_ratio_pt`, `A_bounds`, `P1_pt`, `q_pt`, `E_small` and `far_scalar`: from the *evaluated* clauses of `E4`, `E7`,
`E8cellMid`, `ETauReg` and the `P_0`-level geometry (as real hypotheses) it concludes `0 ≤ U + H`.  Quantifiers: `n_min` and `C_I^*`
depend on the `P_0`-level constants only; `c_0` on the `P`-level ones.  Class: proved (pure real arithmetic).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarPt

open UpperA4MidOrd UpperA4MidSmall UpperA4MidFarE UpperA4MidFarQ UpperA4MidFarS UpperA4MidCmp UpperA4MidIn UpperA4MidArith UpperA4MidQ

set_option maxHeartbeats 4000000 in
theorem far_point (Kv K1 K2 Kθ Lc Cs C4 CF c0p Cτ kt Kt Kl κh Kη Ke1 G0 : ℝ)
    (hKv : 1 ≤ Kv) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hKθ : 0 ≤ Kθ) (hLc : 0 ≤ Lc) (hCs : 0 ≤ Cs) (hC4 : 1 ≤ C4)
    (hCF : 1 ≤ CF) (hc0p : 0 < c0p) (hCτ : 0 ≤ Cτ) (hkt : 0 < kt) (hKt : 0 ≤ Kt) (hKl : 0 ≤ Kl) (hκh : 0 ≤ κh)
    (hKη : 0 ≤ Kη) (hKe1 : 0 ≤ Ke1) (hG0 : 0 < G0) :
    ∃ nmin CIfar : ℝ, 1 ≤ nmin ∧ ∀ (n0f C7 C' nu D2 CI : ℝ), 0 ≤ n0f → 0 ≤ C7 → 0 ≤ C' → 0 < nu → 0 ≤ D2 → CIfar ≤ CI →
      ∃ c0 : ℝ, 3 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ nr : ℝ, nmin ≤ nr →
      ∀ {U H Ps ReW e err ρ AiT Abase Ups Upx amp ann Rx Rn τx τn Cx Cn Csx Csn rn qx qn Nx Nn v an δ dxn u l
        Z Ai2 gA Gt Bk P1 Erem Φ Nf : ℝ},
      -- orders
      nr ≤ c → n0f + 1 ≤ nr → nu * c ≤ 8 * (|nr - Nf| + 1) →
      nr ^ (2 / 3 : ℝ) ≤ v → v ≤ Kv * nr ^ (2 / 3 : ℝ) → 5 / 2 * nr ^ (2 / 3 : ℝ) ≤ an → |v - an| = δ → δ ≤ 1 →
      0 ≤ dxn → dxn ≤ K1 * (δ * nr ^ (-(2 / 3) : ℝ)) → 0 ≤ u → u ≤ 1 / 3 → u ≤ K2 * (δ * nr ^ (-(2 / 3) : ℝ)) →
      l = Kl * c ^ (-(2 / 3) : ℝ) →
      -- positive side
      0 ≤ Ps → 0 ≤ e → 0 ≤ err → 0 ≤ ρ → 0 ≤ AiT → 0 ≤ Abase → 0 ≤ Ups → 0 < Upx →
      (0 ≤ ReW → (1 - e) * Ps * ReW ≤ U) →
      (0 ≤ Ups * Bk → (AiT + 1 / 2 * Abase * (Ups * Bk)) * (1 - err) ≤ ReW) →
      2 * amp * (1 - ρ) ≤ Ps * Abase * Upx →
      e ≤ C7 * (c ^ (-1 : ℝ) + κh * l * nr ^ (-(1 / 3) : ℝ)) →
      err ≤ CF * (nr ^ (-2 : ℝ) + l * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c +
        l * nr ^ (2 / 3 : ℝ) / (nr - n0f) + δ * nr ^ (-(2 / 3) : ℝ)) +
        C' * (c ^ (-1 : ℝ) * Real.log c / (|nr - Nf| + 1)) →
      ρ ≤ 3 / 2 * (Kη * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ))) + Ke1 * (δ * nr ^ (-(2 / 3) : ℝ)) +
        D2 * c ^ (-1 : ℝ) →
      |Ups / Upx - 1| ≤ Kθ * dxn →
      -- regularity
      0 < τx → 0 < amp → 0 < ann → 0 < Rx → 0 < Rn → Rx ≤ Rn * Real.exp u → Rn ≤ Rx * Real.exp u →
      kt * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τn → τn ≤ Kt * (c ^ (-(2 / 3) : ℝ) * Real.log c) →
      |τx - τn| ≤ Cτ * (c ^ (-(2 / 3) : ℝ) * Real.log c) * dxn →
      c0p ≤ Cx → c0p ≤ Cn → |Cn - Cx| ≤ C4 * dxn → |Csx - Csn| ≤ Lc * dxn → |Csn| ≤ Cs →
      |Cx * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) - amp * Rx| ≤
        C4 * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * v⁻¹) * (amp * Rx) →
      |Cn * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * an ^ (-(1 / 2) : ℝ)) - ann * Rn| ≤
        C4 * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * an⁻¹) * (ann * Rn) →
      qx * amp = Nx → qn * ann = Nn →
      Nx = Csx * c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τx * v))) →
      Nn = Csn * c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * an) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τn * an))) →
      rn = Rn * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τn * an))) → 0 ≤ rn →
      -- the buffer and the negative side
      0 ≤ Z → Bk = rn * (1 + CI * epsB c nr l) - qn + CI * Z →
      Φ = Cx * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ)) →
      Gt = G0 * Φ * nr ^ (2 / 3 : ℝ) → 0 < Gt → Gt * δ ^ 2 ≤ gA * Ai2 →
      Erem ≤ amp * (CI * Z / 4) → gA * Ai2 - amp * P1 + amp * qx - Erem ≤ H →
      P1 = (1 + C4 * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * v⁻¹)) * (Rx * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τx * v)))) →
      0 ≤ U + H := by
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  -- constants
  set Kq : ℝ := 1 / (2 * (Cs + 1)) with hKq
  have hKq0 : 0 < Kq := by positivity
  set Kr : ℝ := 4 * (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2) with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  set K3 : ℝ := 2 / (c0p * Real.sqrt π * kt) * 2 ^ (2 / 3 : ℝ) * (Cτ * K1 * Kv + Kt) with hK3
  set KA : ℝ := (Cτ * K1 * Kv + Kt) / (5 / 2 * kt) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  set Kw : ℝ := 3 / 2 * (8 * Kq * Lc * K1 + 8 / 5 * Cs * Kq + 3 * Cs * K3) + Cs * Kq * Kr with hKw
  have hKw0 : 0 ≤ Kw := by positivity
  set Ke : ℝ := CF + Ke1 + Kθ * K1 with hKe
  have hKe0 : 0 ≤ Ke := by positivity
  set K0e : ℝ := 3 * CF + 3 / 2 * Kη with hK0e
  have hK0e0 : 0 ≤ K0e := by positivity
  set Ks0 : ℝ := 8 * Cs * Kq * C4 with hKs0
  set Km0 : ℝ := 4 * C4 with hKm0
  set Ka : ℝ := Kw + 12 * K2 + 4 * KA + 3 / 2 * Ke with hKa
  have hKa0 : 0 ≤ Ka := by positivity
  obtain ⟨nE, hnE1, hE⟩ := E_small K0e Ke Kl hK0e0 hKe0 hKl
  set Sn : ℝ := 2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2 + Kr + KA + 1 with hSn
  have hSn0 : 0 < Sn := by positivity
  obtain ⟨cnS, hcnS, hnS⟩ := UpperE1.exists_rpow_neg_le (p := 2 / 3) (ε := 1 / (32 * Sn)) (by norm_num) (by positivity)
  refine ⟨max nE cnS, max (16 * (Ks0 + Km0 + 3 / 2 * K0e)) (2 * 3 * Ka ^ 2 / G0) + 1, le_trans hnE1 (le_max_left _ _), ?_⟩
  intro n0f C7 C' nu D2 CI hn0f hC7 hC' hnu hD2 hCI
  set Kp : ℝ := C7 * (1 + κh * Kl) + 8 * C' / nu + D2 with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  set Kn : ℝ := CF * Kl with hKn
  have hKn0 : 0 ≤ Kn := by positivity
  obtain ⟨c0E, hc0E, hEc⟩ := hE Kp Kn (2 * n0f) hKp0 hKn0 (by positivity)
  have hm1 := le_max_left (16 * (Ks0 + Km0 + 3 / 2 * K0e)) (2 * 3 * Ka ^ 2 / G0)
  have hm2 := le_max_right (16 * (Ks0 + Km0 + 3 / 2 * K0e)) (2 * 3 * Ka ^ 2 / G0)
  have hm0 : 0 ≤ max (16 * (Ks0 + Km0 + 3 / 2 * K0e)) (2 * 3 * Ka ^ 2 / G0) := le_trans (by positivity) hm1
  have hCI1 : 1 ≤ CI := by linarith only [hm0, hCI]
  have hCIa : 16 * (Ks0 + Km0 + 3 / 2 * K0e) ≤ CI := by linarith only [hm1, hCI]
  have hCIb : 2 * 3 * Ka ^ 2 / G0 ≤ CI := by linarith only [hm2, hCI]
  obtain ⟨c0F, hc0F, hF⟩ := far_scalar K0e Kp Kn (2 * n0f) CI Ks0 Km0 3 Ka G0 (by linarith) hK0e0 (by positivity)
    (by positivity) hCIa hCIb (by norm_num) hKa0 hG0 hKp0 hKn0
  set τ0 : ℝ := 1 / (64 * (C4 + 1) * (Cτ * K1 * Kv + Kt + 1)) with hτ0
  have hτ00 : 0 < τ0 := by positivity
  obtain ⟨c1, hc1, ht⟩ := t_small hτ00
  set Lc0 : ℝ := 2 / (c0p * Real.sqrt π * kt * Kq) with hLc0
  refine ⟨max (max (max c0E c0F) (max c1 (Real.exp Lc0))) 3, le_max_right _ _, ?_⟩
  intro c hc nr hnr
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcE, hcF⟩, hc1', hcL⟩, hc3⟩ := hc
  intro U H Ps ReW e err ρ AiT Abase Ups Upx amp ann Rx Rn τx τn Cx Cn Csx Csn rn qx qn Nx Nn v an δ dxn u l Z Ai2 gA Gt
    Bk P1 Erem Φ Nf hnc hn0 hfar hvlo hvhi han hδd hδ1 hd0 hdx hu0 hu1 huw hl hPs he herr hρ hAiT hAbase hUps hUpx hU hW hPA
    heb hrb hrc hθ hτx hax hann hRx hRn hR1 hR2 hτn hτn1 hτ hCx hCn hCC hCsl hCsn hbx hbn hqx hqn hNx hNn hrn hrn0 hZ hBk hΦd
    hGtd hGt hAi hErem hH hP1d
  have hc0 : 0 < c := by linarith
  have hnrE : nE ≤ nr := (le_max_left _ _).trans hnr
  have hnr1 : 1 ≤ nr := hnE1.trans hnrE
  have hnr0 : 0 < nr := by linarith
  have hm : nr ^ (-(2 / 3) : ℝ) ≤ 1 / (32 * Sn) := hnS nr ((le_max_right _ _).trans hnr)
  have hm0 : 0 ≤ nr ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hnr0.le _
  have hδ0 : 0 ≤ δ := by rw [← hδd]; exact abs_nonneg _
  have hw0 : 0 ≤ δ * nr ^ (-(2 / 3) : ℝ) := mul_nonneg hδ0 hm0
  have hwm : δ * nr ^ (-(2 / 3) : ℝ) ≤ nr ^ (-(2 / 3) : ℝ) := by nlinarith only [hδ1, hm0]
  have hdxw : dxn ≤ K1 * (δ * nr ^ (-(2 / 3) : ℝ)) := hdx
  -- the E-budget
  have hθ' : |Ups / Upx - 1| ≤ (Kθ * K1) * (δ * nr ^ (-(2 / 3) : ℝ)) := by
    refine hθ.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hdxw hKθ]
  have hEs := e_sum (Kθ := Kθ * K1) hc3 hnr1 hδ0 hl hKl hκh hC7 (by linarith) hC' hKη hKe1 hD2 (by positivity) hnu heb hrb hrc
    hθ' hfar hn0 hn0f
  subst hl
  have hEc' := hEc c hcE nr hnrE δ hδ0 hδ1
  have hE1 : e + err + ρ + |Ups / Upx - 1| ≤ 1 / 2 := by
    refine hEs.trans (le_trans ?_ hEc')
    exact le_of_eq (by simp only [hK0e, hKe, hKp, hKn])
  have hρ1 : ρ ≤ 1 := by
    have := abs_nonneg (Ups / Upx - 1); linarith only [hE1, he, herr, this]
  have hee : e + err ≤ 1 := by
    have := abs_nonneg (Ups / Upx - 1); linarith only [hE1, hρ, this]
  have hEb : e + err + ρ + |Ups / Upx - 1| ≤ (K0e * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) +
      Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
      (if nr ≤ 2 * n0f then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0)) + (Ke * nr ^ (-(2 / 3) : ℝ)) * δ := by
    refine hEs.trans (le_of_eq ?_)
    simp only [hK0e, hKe, hKp, hKn]; ring
  -- smallness bookkeeping
  have hL1 : 1 ≤ Real.log c := UpperA4Cell1.log_ge_one hc3
  have hc1p : 1 ≤ c := by linarith
  set t := c ^ (-(1 / 3) : ℝ) with htd
  have ht0 : 0 ≤ t := Real.rpow_nonneg hc0.le _
  have ht1 : t ≤ τ0 := ht c hc1'
  have hτ0' : τ0 ≤ 1 / (64 * (C4 + 1)) := by
    rw [hτ0]; apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hCτ, hK1, hKv, hKt, mul_nonneg (mul_nonneg hCτ hK1) (by linarith : (0:ℝ) ≤ Kv), hC4]
  have hτ0'' : τ0 ≤ 1 / (6 * (Cτ * K1 * Kv + Kt + 1)) := by
    rw [hτ0]; apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hC4, mul_nonneg (mul_nonneg hCτ hK1) (by linarith : (0:ℝ) ≤ Kv), hKt, hCτ, hK1]
  have hc4t : 64 * C4 * t ≤ 1 := by
    have : t ≤ 1 / (64 * (C4 + 1)) := ht1.trans hτ0'
    rw [le_div_iff₀ (by positivity)] at this; nlinarith only [this, hC4]
  have hm' : (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2 + Kr + KA) * nr ^ (-(2 / 3) : ℝ) ≤ 1 / 32 := by
    have h1 : (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2 + Kr + KA) * nr ^ (-(2 / 3) : ℝ) ≤ Sn * nr ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (by rw [hSn]; linarith) hm0
    have h2 : Sn * nr ^ (-(2 / 3) : ℝ) ≤ Sn * (1 / (32 * Sn)) := mul_le_mul_of_nonneg_left hm hSn0.le
    have h3 : Sn * (1 / (32 * Sn)) = 1 / 32 := by field_simp
    linarith only [h1, h2, h3]
  -- epsilon_x, epsilon_n
  have hv1 : 1 ≤ v := le_trans (Real.one_le_rpow hnr1 (by norm_num)) hvlo
  have hv0 : 0 < v := by linarith
  have han1 : 1 ≤ an := by
    have := Real.one_le_rpow hnr1 (by norm_num : (0:ℝ) ≤ 2 / 3); linarith only [han, this]
  have han0 : 0 < an := by linarith
  have hcinv : c⁻¹ ≤ t := by
    rw [← Real.rpow_neg_one]; exact cp_le hc1p (by norm_num)
  have hvinv : v⁻¹ ≤ nr ^ (-(2 / 3) : ℝ) := by
    rw [Real.rpow_neg hnr0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hnr0 _) hvlo
  have haninv : an⁻¹ ≤ nr ^ (-(2 / 3) : ℝ) := by
    rw [Real.rpow_neg hnr0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hnr0 _) (by linarith only [han, Real.rpow_nonneg hnr0.le (2 / 3 : ℝ)])
  have hvinv1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
  have haninv1 : an⁻¹ ≤ 1 := inv_le_one_of_one_le₀ han1
  have hεx0 : 0 ≤ C4 * (c⁻¹ + t * v⁻¹) := by positivity
  have hεn0 : 0 ≤ C4 * (c⁻¹ + t * an⁻¹) := by positivity
  have hεxt : C4 * (c⁻¹ + t * v⁻¹) ≤ 2 * C4 * t := by
    have : t * v⁻¹ ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left hvinv1 ht0]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hcinv this) (by linarith : (0:ℝ) ≤ C4)]
  have hεnt : C4 * (c⁻¹ + t * an⁻¹) ≤ 2 * C4 * t := by
    have : t * an⁻¹ ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left haninv1 ht0]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hcinv this) (by linarith : (0:ℝ) ≤ C4)]
  have hεb : t * nr ^ (-(2 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c ≤ epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
    unfold epsB
    have h1 : 0 ≤ nr ^ (-2 : ℝ) := Real.rpow_nonneg hnr0.le _
    have h2 : 0 ≤ Kl * c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) :=
      mul_nonneg (mul_nonneg hKl (Real.rpow_nonneg hc0.le _)) (Real.rpow_nonneg hnr0.le _)
    linarith only [h1, h2]
  have hεb2 : nr ^ (-2 : ℝ) ≤ epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
    unfold epsB
    have h2 : 0 ≤ Kl * c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) :=
      mul_nonneg (mul_nonneg hKl (Real.rpow_nonneg hc0.le _)) (Real.rpow_nonneg hnr0.le _)
    have h3 : 0 ≤ c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) := mul_nonneg ht0 hm0
    have h4 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) (by linarith)
    linarith only [h2, h3, h4]
  have hεb0 : 0 ≤ epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := le_trans (Real.rpow_nonneg hnr0.le _) hεb2
  -- the two epsilons against epsB
  have hc1log : c⁻¹ ≤ c ^ (-1 : ℝ) * Real.log c := by
    rw [Real.rpow_neg_one]; nlinarith only [hL1, inv_nonneg.2 hc0.le]
  have hεxB : C4 * (c⁻¹ + t * v⁻¹) ≤ C4 * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
    have : c⁻¹ + t * v⁻¹ ≤ epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hvinv ht0
      linarith only [hεb, hc1log, this]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hεnB : C4 * (c⁻¹ + t * an⁻¹) ≤ C4 * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
    have : c⁻¹ + t * an⁻¹ ≤ epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left haninv ht0
      linarith only [hεb, hc1log, this]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  -- exponent mismatch
  obtain ⟨hA1, hA2, hA3, hA4⟩ := A_bounds (L := Real.log c) (c0 := c0p) hc0 hnr1 hnc hL1 hδ0 hK1 hCτ hkt hKt (by linarith)
    hc0p hvhi hv0.le han hτn hτn1 hδd hdx hτ hd0
  have hLge : Lc0 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; exact hcL
  have hkq0 : 2 / (c0p * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn) ≤ Kq := by
    refine hA4.trans ?_
    have h := hLge
    rw [hLc0, div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h]
  have hkq00 : 0 ≤ 2 / (c0p * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn) := by
    have : 0 < τn := lt_of_lt_of_le (by positivity) hτn
    positivity
  have hEabs : 2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * Real.log c * δ * (Cτ * K1 * Kv + Kt) ≤ 1 := by
    have h1 : c ^ (-(2 / 3) : ℝ) * Real.log c ≤ 3 * t := by
      have := UpperA4.log_le_three_rpow hc1p
      have h2 : c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = t := by rw [← Real.rpow_add hc0, htd]; norm_num
      nlinarith only [mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)), h2]
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hX : 0 ≤ Cτ * K1 * Kv + Kt := by positivity
    have h3 : 2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * Real.log c * δ * (Cτ * K1 * Kv + Kt) ≤
        2 * (3 * t) * 1 * (Cτ * K1 * Kv + Kt) := by
      have e1 : 2 ^ (2 / 3 : ℝ) * (c ^ (-(2 / 3) : ℝ) * Real.log c) * δ ≤ 2 * (3 * t) * 1 :=
        mul_le_mul (mul_le_mul h2 h1 (by positivity) (by norm_num)) hδ1 hδ0 (by positivity)
      have := mul_le_mul_of_nonneg_right e1 hX
      nlinarith only [this]
    have h4 : t ≤ 1 / (6 * (Cτ * K1 * Kv + Kt + 1)) := ht1.trans hτ0''
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith only [h3, h4, ht0, hX]
  -- amplitude ratio
  set w : ℝ := δ * nr ^ (-(2 / 3) : ℝ) with hwd
  set εx : ℝ := C4 * (c⁻¹ + t * v⁻¹) with hεxd
  set εn : ℝ := C4 * (c⁻¹ + t * an⁻¹) with hεnd
  have hRr : |Rx / Rn - 1| ≤ 3 * (K2 * w) := by
    have := R_ratio hRn hRx hu0 hu1 hR1 hR2
    nlinarith only [this, huw]
  have hvd : |v - an| ≤ 2 / 5 * w * an := by
    rw [hδd, hwd]
    have h1 : nr ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hnr0]; norm_num
    have h2 : 1 ≤ 2 / 5 * nr ^ (-(2 / 3) : ℝ) * an := by
      have := mul_le_mul_of_nonneg_left han hm0
      nlinarith only [this, h1]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hδ0]
  have hbase : 0 ≤ 2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2 := by positivity
  have hwc : (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2) * w ≤ 1 / 32 := by
    have h1 : (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2) * w ≤ (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2) * nr ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_left hwm (by positivity)
    have h2 : (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2) * nr ^ (-(2 / 3) : ℝ) ≤
        (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2 + Kr + KA) * nr ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [hKr0, hKA0]) hm0
    linarith only [h1, h2, hm']
  have hKrw : Kr * w ≤ 1 / 32 := by
    have h1 : Kr * w ≤ Kr * nr ^ (-(2 / 3) : ℝ) := mul_le_mul_of_nonneg_left hwm hKr0
    have h2 : Kr * nr ^ (-(2 / 3) : ℝ) ≤ (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2 + Kr + KA) * nr ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [hKA0, hbase]) hm0
    linarith only [h1, h2, hm']
  have hKAw : KA * w ≤ 1 / 32 := by
    have h1 : KA * w ≤ KA * nr ^ (-(2 / 3) : ℝ) := mul_le_mul_of_nonneg_left hwm hKA0
    have h2 : KA * nr ^ (-(2 / 3) : ℝ) ≤ (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2 + Kr + KA) * nr ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [hKr0, hbase]) hm0
    linarith only [h1, h2, hm']
  have hεx_s : εx ≤ 2 * C4 * t := hεxt
  have hεn_s : εn ≤ 2 * C4 * t := hεnt
  have hC4t : 4 * C4 * t ≤ 1 / 16 := by nlinarith only [hc4t]
  have hw0' : 0 ≤ w := hw0
  have hs : 2 * (C4 * (K1 * w) / c0p) + 2 / 5 * w + 3 * (K2 * w) + εx + εn ≤ 1 / 8 := by
    have e1 : 2 * (C4 * (K1 * w) / c0p) + 2 / 5 * w + 3 * (K2 * w) = (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2) * w := by ring
    linarith only [e1, hwc, hεx_s, hεn_s, hC4t]
  have hεx_nn : 0 ≤ εx := hεx0
  have hεn_nn : 0 ≤ εn := hεn0
  have hCC' : |Cn - Cx| ≤ C4 * (K1 * w) := hCC.trans (mul_le_mul_of_nonneg_left hdxw (by linarith))
  have hη : 2 / 5 * w ≤ 1 / 2 := by
    have h0 : 0 ≤ 2 * (C4 * K1 / c0p) := by positivity
    have : 2 / 5 * w ≤ (2 * (C4 * K1 / c0p) + 2 / 5 + 3 * K2) * w :=
      mul_le_mul_of_nonneg_right (by linarith [hK2]) hw0
    linarith only [this, hwc]
  have hamp_r := amp_ratio_pt (c := c) hc0 hc0p hCx hCn hCC' hw0 (by linarith) hK1 hK2 han0 hv0 hvd hη hax hann hRx hRn
    hεx_nn hεn_nn hbx hbn hRr hs
  have hr_eq : 4 * (εx + εn) + 4 * (2 * (C4 * (K1 * w) / c0p) + 2 / 5 * w + 3 * (K2 * w)) = 4 * (εx + εn) + Kr * w := by
    rw [hKr]; ring
  rw [hr_eq] at hamp_r
  have hr1 : 4 * (εx + εn) + Kr * w ≤ 1 / 2 := by linarith only [hεx_s, hεn_s, hC4t, hKrw]
  -- P1
  have hAx0 : 0 ≤ 2 ^ (2 / 3 : ℝ) * τx * v := by positivity
  have hAn0 : 0 < 2 ^ (2 / 3 : ℝ) * τn * an := by
    have : 0 < τn := lt_of_lt_of_le (by positivity) hτn
    positivity
  have hexpx : Real.exp (-(2 ^ (2 / 3 : ℝ) * τx * v)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexpn : Real.exp (-(2 ^ (2 / 3 : ℝ) * τn * an)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hP1' := P1_pt (Rx := Rx) (Rn := Rn) (εx := εx) (uR := u) (ηA := KA * w) (K2 := K2) (KA := KA) (w := w)
    hRn.le hAn0 hεx_nn (by linarith only [hεx_s, hC4t]) hw0 hK2 hKA0 hu0 hu1 huw le_rfl (by linarith only [hKAw]) hR1
    (by simpa [hwd] using hA2) (by linarith only [hexpx])
  have hP1b : P1 ≤ rn * (1 + 4 * εx + (12 * K2 + 4 * KA) * nr ^ (-(2 / 3) : ℝ) * δ) := by
    rw [hP1d, hrn]
    refine (le_of_eq (by rfl)).trans (hP1'.trans (le_of_eq ?_))
    rw [hwd]; ring
  -- q
  have hΦn : Cn * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * an ^ (-(1 / 2) : ℝ)) ≤ 2 * (ann * Rn) := by
    have h1 := (abs_le.1 hbn).2
    have hεn1 : εn ≤ 1 := by linarith only [hεn_s, hC4t]
    nlinarith only [h1, mul_le_mul_of_nonneg_right hεn1 (mul_pos hann hRn).le]
  have hτn0 : 0 < τn := lt_of_lt_of_le (by positivity) hτn
  have hkq0b := kq0_bound hc0 hτn0 han0 hRn hann hc0p hCn hΦn
  have hkq0c : t * ((2 ^ (2 / 3 : ℝ) * an) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τn * an))) ≤
      (2 / (c0p * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn)) * (ann * rn) := by
    rw [hrn]; exact hkq0b
  obtain ⟨hq1, hq2⟩ := q_pt (cm := t) (k := 2 ^ (2 / 3 : ℝ)) (ηA := 2 ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) * Real.log c * δ *
      (Cτ * K1 * Kv + Kt)) (r := 4 * (εx + εn) + Kr * w) (kq0 := 2 / (c0p * Real.sqrt π) * (c ^ (-(2 / 3) : ℝ) / τn))
    (Kq := Kq) (K3 := K3) (Kr := Kr) (εx := εx) (εn := εn) (w := w) (Lc := Lc) (K1 := K1) (Cs := Cs)
    hax hann hqx hqn hNx hNn ht0 (by positivity) han0 hv0 (hCsl.trans (mul_le_mul_of_nonneg_left hdxw hLc)) hCsn hvd
    (by linarith only [hη]) hA1 hEabs (by positivity) hLc hK1 hw0 hCs hamp_r hr1 hεx_nn hεn_nn hKr0 hkq0c hkq00
    hrn0 hkq0 hKq0.le (by simpa [hwd] using hA3)
  have hq : |qn - qx| ≤ rn * (4 * Cs * Kq * (εx + εn) + Kw * nr ^ (-(2 / 3) : ℝ) * δ) := by
    rw [abs_sub_comm]
    refine hq1.trans (le_of_eq ?_)
    rw [hKw, hwd]; ring
  have hkq : Cs * Kq ≤ 1 / 2 := by
    rw [hKq, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith only [hCs]
  have hqn' : |qn| ≤ Cs * Kq * rn := hq2
  have hBk0 : 0 ≤ Bk := by
    have h1 : 0 ≤ CI * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := mul_nonneg (by linarith) hεb0
    have h2 : -qn ≥ -(Cs * Kq * rn) := by linarith only [le_abs_self qn, hqn']
    have h3 : Cs * Kq * rn ≤ 1 / 2 * rn := mul_le_mul_of_nonneg_right hkq hrn0
    have h4 : 0 ≤ CI * Z := mul_nonneg (by linarith) hZ
    rw [hBk]
    nlinarith only [mul_nonneg hrn0 h1, h2, h3, h4, hrn0]
  have hW' := hW (mul_nonneg hUps hBk0)
  have hReW : 0 ≤ ReW := le_trans (mul_nonneg (add_nonneg hAiT (mul_nonneg (mul_nonneg (by norm_num) hAbase)
      (mul_nonneg hUps hBk0))) (by linarith only [hee, he])) hW'
  have hΦ0 : 0 < Φ := by
    rw [hΦd]
    have : 0 < Cx := lt_of_lt_of_le hc0p hCx
    have : 0 < Real.sqrt π := hπ
    positivity
  have hexpu : Real.exp u ≤ 3 / 2 := by
    have h := Real.add_one_le_exp (-u)
    have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp u := Real.exp_pos u
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 / 3 ≤ Real.exp (-u) by linarith only [h, hu1]) h3.le, h2]
  have hampRx : amp * Rx ≤ 2 * Φ := by
    have h1 := (abs_le.1 hbx).1
    rw [← hΦd] at h1
    have hεx1 : εx ≤ 1 / 2 := by linarith only [hεx_s, hC4t]
    have hpr : 0 ≤ amp * Rx := (mul_pos hax hRx).le
    nlinarith only [h1, mul_le_mul_of_nonneg_right hεx1 hpr, hpr]
  have hamprn : amp * rn ≤ 3 * Φ := by
    have h1 : rn ≤ Rn := by
      rw [hrn]; nlinarith only [hRn, Real.exp_pos (-(2 ^ (2 / 3 : ℝ) * τn * an))]
    have h2 : Rn ≤ 3 / 2 * Rx := by
      calc Rn ≤ Rx * Real.exp u := hR2
        _ ≤ Rx * (3 / 2) := mul_le_mul_of_nonneg_left hexpu hRx.le
        _ = 3 / 2 * Rx := by ring
    nlinarith only [mul_le_mul_of_nonneg_left (h1.trans h2) hax.le, hampRx]
  have hepsb : c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c ≤
      epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := hεb
  have hpar0 : 0 ≤ Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) := by
    have h1 : 0 ≤ c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hnr0.le _)
    have h2 : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
    positivity
  have hind0 : 0 ≤ (if nr ≤ 2 * n0f then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) := by
    split_ifs
    · have : 0 ≤ c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hnr0.le _)
      positivity
    · exact le_rfl
  have he0nn : 0 ≤ K0e * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) +
      Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
      (if nr ≤ 2 * n0f then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0) := by
    have := mul_nonneg hK0e0 hεb0
    linarith only [this, hpar0, hind0]
  have hs0 : 4 * Cs * Kq * (εx + εn) ≤ Ks0 * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
    have h1 : εx + εn ≤ 2 * C4 * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by linarith only [hεxB, hεnB]
    have h2 : 0 ≤ 4 * Cs * Kq := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    rw [hKs0]; nlinarith only [this]
  have hm0e : 4 * εx ≤ Km0 * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) := by
    rw [hKm0]; nlinarith only [hεxB]
  have ha1 : Kw * nr ^ (-(2 / 3) : ℝ) + (12 * K2 + 4 * KA) * nr ^ (-(2 / 3) : ℝ) +
      Ke * nr ^ (-(2 / 3) : ℝ) * (1 + Cs * Kq) ≤ Ka * nr ^ (-(2 / 3) : ℝ) := by
    have h1 : Ke * (1 + Cs * Kq) ≤ Ke * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith only [hkq]) hKe0
    rw [hKa]; nlinarith only [mul_le_mul_of_nonneg_right h1 hm0]
  exact hF c hcF nr hnr1 (U := U) (H := H) (Ps := Ps) (ReW := ReW) (e := e) (err := err) (ρ := ρ) (AiT := AiT)
    (Abase := Abase) (Ups := Ups) (Upx := Upx) (amp := amp) (rn := rn) (Z := Z)
    (εb := epsB c nr (Kl * c ^ (-(2 / 3) : ℝ))) (δ := δ) (Ai2 := Ai2) (gA := gA) (Gt := Gt) (Bk := Bk) (qn := qn)
    (qx := qx) (P1 := P1) (Erem := Erem)
    (e0 := K0e * epsB c nr (Kl * c ^ (-(2 / 3) : ℝ)) +
      Kp * (c ^ (-(2 / 3) : ℝ) * nr ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ)) +
      (if nr ≤ 2 * n0f then Kn * (c ^ (-(2 / 3) : ℝ) * nr ^ (2 / 3 : ℝ)) else 0))
    (e1 := Ke * nr ^ (-(2 / 3) : ℝ)) (m0 := 4 * εx) (m1 := (12 * K2 + 4 * KA) * nr ^ (-(2 / 3) : ℝ))
    (s0 := 4 * Cs * Kq * (εx + εn)) (s1 := Kw * nr ^ (-(2 / 3) : ℝ)) (kq := Cs * Kq) (Φ := Φ)
    hPs he herr hρ hρ1 hee hAiT hAbase hUps hUpx (hU hReW) hW' hPA hax.le hrn0 hZ hδ0 hGt he0nn
    (by positivity) (by positivity) (by positivity) (by positivity) hBk hBk0 hE1 (by simpa [hKe] using hEb)
    (by simpa [hεxd] using hP1b) (by simpa [hKw] using hq) (by simpa using hqn') (by simpa using hAi) hepsb hεb2 hs0 hm0e hkq
    rfl (by simpa using ha1) hΦ0 hamprn hGtd (by positivity) hErem hH

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarPt.far_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_point

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarPt
