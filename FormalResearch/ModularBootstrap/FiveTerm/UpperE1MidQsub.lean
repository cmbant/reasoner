module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidWin

/-!
# FIVE-U package E1, the secant correction `q_sub` in the middle band (Lemma C11 (1), `cts:design`)

For `2 ≤ k ≤ N_split`, `ν_0 ≤ k_tip/10` with `4 (ν_0/k_tip)^{2/3} < r_W`, `x = χ̃_k`, `g = c^{-1/3} k^{1/3}`, `L = K_δ log c`,
`A = 2^{2/3} τ_reg(a(x)) |a_k|`: for large `c`
`|q_sub(x)| ≤ Q g² e^{-A} R_δ(x)` (the TeX bound `|q_sub| ≤ C_qs (x - ξ_*) R_δ e^{-A}`), `(κ_0/C_σ) c_s L g² ≤ A ≤ 2 C_σ κ C_s' L g²`,
`0 < τ_reg ≤ C_σ L c^{-2/3}`, with absolute `Q, B_3, B_4`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma abs_airyZero_eq (k : ℕ) (hk : 1 ≤ k) : |airyZero k| = kappaComb * airySite k := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  rw [airySite_nodes hk]; field_simp

lemma rpow_third_sq {x : ℝ} (hx : 0 ≤ x) : x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma rpow_neg_third_sq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(2 / 3) : ℝ) = (x ^ (-(1 / 3) : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `q_sub · combAmp` over `D : UpperDatum` (cleared of its denominator). -/
lemma qSubOf_mul_combAmp' (D : UpperDatum) (P : CutoffParams) (c x : ℝ)
    (h : combAmpOf D.toOuterStripDatum (delta P c) x ≠ 0) :
    qSubOf D P c x * combAmpOf D.toOuterStripDatum (delta P c) x =
      D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * (kappaComb * sigmaHatOf D.toOuterTipDatum P c x)) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) *
            (kappaComb * sigmaHatOf D.toOuterTipDatum P c x)))) := by
  unfold qSubOf
  rw [div_mul_cancel₀ _ h]
  rw [mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb, mul_assoc (2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x)) kappaComb]
  ring_nf

/-- `q_sub · combAmp` (the definition of `qSub`, cleared of its denominator). -/
lemma qSub_mul_combAmp' (P : CutoffParams) (c x : ℝ) (h : combAmp (delta P c) x ≠ 0) :
    qSub P c x * combAmp (delta P c) x =
      CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * (kappaComb * sigmaHat P c x)) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * sigmaHat P c x)))) := by
  unfold qSub
  have e : combAmp (delta P c) x =
      2 * ‖fDelta Gout (delta P c) (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ) := rfl
  rw [e] at h ⊢
  rw [div_mul_cancel₀ _ h]
  rw [mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb, mul_assoc (2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x)) kappaComb]
  ring_nf

/-- Middle-band `q_sub` and `τ_reg` bounds over `D : UpperDatum` (`cts:design`). -/
theorem mid_factsOf (D : UpperDatum) : ∃ Q B3 B4 rW : ℝ, 0 < Q ∧ 0 < B3 ∧ 0 < B4 ∧ 0 < rW ∧ rW ≤ 1 ∧
    ∃ Cσ : ℝ, 0 < Cσ ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 → 4 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) < rW →
      ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c →
        (xiStar < chiTildeOf D.toOuterTipDatum P c k ∧ chiTildeOf D.toOuterTipDatum P c k - xiStar < rW) ∧
        (0 < tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c k)) ∧
          tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c k)) ≤ Cσ * (P.Kδ * Real.log c) * c ^ (-(2 / 3) : ℝ)) ∧
        |qSubOf D P c (chiTildeOf D.toOuterTipDatum P c k)| ≤ Q * (c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c k)) * |airyZero k|)) *
            Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c k) ∧
        B3 * (P.Kδ * Real.log c) * (c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤
            2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c k)) * |airyZero k| ∧
        2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D.toOuterTipDatum P c k)) * |airyZero k| ≤
            B4 * (P.Kδ * Real.log c) * (c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  obtain ⟨rW, δ₀, Cσ, Cs, hrW, hrW1, hδ₀, hCσ, hCs, hwin⟩ := window_constOf D
  obtain ⟨a0, ha0, hcomb⟩ := comb_lowerOf D
  obtain ⟨cs, Cs', hcs, hCs', hsite⟩ := airySite_two_sided
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hkt := kTip_pos
  have hpi := Real.pi_pos
  have hC1 : 0 < C1c := Real.cosh_pos _
  have hc1K := c1K0_pos
  have hS1 : 0 < S1c + 1 := by
    have : 0 < S1c := Real.sinh_pos_iff.mpr (by have := xiStar_pos; positivity)
    linarith
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  set Cy : ℝ := C1c * π * (S1c + 1) / 8 with hCy
  have hCy0 : 0 < Cy := by positivity
  have hkp : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hkt _
  set B1 : ℝ := √(2 * kappaComb * Cs') with hB1d
  set B2 : ℝ := √(2 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ)) with hB2d
  have hB1 : 0 < B1 := Real.sqrt_pos.mpr (by positivity)
  have hB2 : 0 < B2 := Real.sqrt_pos.mpr (by positivity)
  set c5 : ℝ := π / (C1c + √2) * (3 / 4) / (2 * (1 + c1K0)) with hc5
  have hc50 : 0 < c5 := by positivity
  refine ⟨Cs * B1 * B2 / a0, kappaComb * cs / Cσ, 2 * Cσ * kappaComb * Cs', rW, by positivity, by positivity,
    by positivity, hrW, hrW1, Cσ, hCσ, fun P hν hsm => ?_⟩
  obtain ⟨c1m, hc1m, hm⟩ := mid_pointOf D.toOuterTipDatum P hν
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large (4 * P.Kδ ^ 2 / c5)
  have hK := P.Kδ_pos
  refine ⟨max (max (max c1m cL) ((16 * P.Kδ) ^ 2 + 1)) (max ((2 * P.Kδ / δ₀) ^ 2 + 1) ((8 * P.Kδ) ^ 2 + 1)),
    le_trans hc1m ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc k hk2 hkN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm, hcL⟩, hc16⟩, hcd, hc8⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hxi, htau, hx2, hx3, hlams, -⟩ := hm c hcm k hk2 hkN
  set x := chiTildeOf D.toOuterTipDatum P c k with hxdef
  have hxrW : x - xiStar < rW := by linarith only [hx2, hlams, hsm]
  obtain ⟨hσ, hCsx, hy12⟩ := hwin x hxi (by linarith only [hxrW])
  have hr1 : x - xiStar ≤ 1 := by linarith only [hxrW, hrW1]
  obtain ⟨hy0, hy1⟩ := yOfX_mem hxi
  set y := yOfX x with hydef
  -- the cutoff
  have hδ0 := delta_pos P hc1'
  have hδle := delta_le P hc1'.le
  set δ := delta P c with hδdef
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc0
  have hδ4 : δ ≤ 1 / 4 := delta_le_quarter P hc8
  have hδ₀c : δ < δ₀ := by
    have h1 : 2 * P.Kδ / δ₀ < √c := Real.lt_sqrt_of_sq_lt (by linarith only [hcd])
    rw [div_lt_iff₀ hδ₀] at h1
    have h2 : 2 * P.Kδ / √c < δ₀ := by rw [div_lt_iff₀ hsc]; linarith only [h1]
    linarith only [hδle, h2]
  -- Airy site
  set s := airySite k with hsdef
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hs34 : 3 / 4 ≤ s := airySite_ge hk1
  obtain ⟨hsl, hsu⟩ := hsite k hk2
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  set zk : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) with hzk
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc0 _
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos hk0 _
  have hzk2 : (k : ℝ) ^ (2 / 3 : ℝ) = zk ^ 2 := rpow_third_sq hk0.le
  have hzc2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_neg_third_sq hc0.le
  rw [hzk2] at hsl hsu
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * zc ^ 2 := by rw [lam_eq hc0, hzc2]
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  -- y against the site
  have hy_up : y ^ 2 ≤ (B2 * (zc * zk)) ^ 2 := by
    have h1 := yOfX_sq_le' hxi hr1
    rw [← hCy] at h1
    have h2 : Cy * (x - xiStar) ≤ Cy * (2 * (lam c * s)) := mul_le_mul_of_nonneg_left hx2 hCy0.le
    have h3 : lam c * s ≤ lam c * (Cs' * zk ^ 2) := mul_le_mul_of_nonneg_left hsu hlam0.le
    have h4 : (B2 * (zc * zk)) ^ 2 = 2 * Cy * Cs' * kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 := by
      rw [mul_pow, hB2d, Real.sq_sqrt (by positivity)]
    rw [h4, hlam] at *
    nlinarith only [h1, h2, h3, hCy0]
  have hy_B : y ≤ B2 * (zc * zk) := by
    exact (pow_le_pow_iff_left₀ hy0.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hy_up
  -- δ ≤ y
  have hδy : δ ≤ y := by
    have h1 := yOfX_sq_ge hxi hr1
    have h2 : c5 * lam c ≤ y ^ 2 := by
      have h3 : lam c * s / (2 * (1 + c1K0)) ≤ x - xiStar := hx3
      have h4 : lam c * (3 / 4) ≤ lam c * s := mul_le_mul_of_nonneg_left hs34 hlam0.le
      have h5 : π / (C1c + √2) * (lam c * (3 / 4) / (2 * (1 + c1K0))) ≤ π / (C1c + √2) * (x - xiStar) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ h3
        exact div_le_div_of_nonneg_right h4 (by positivity)
      have h6 : π / (C1c + √2) * (x - xiStar) = π * (x - xiStar) / (C1c + √2) := by ring
      have h7 : c5 * lam c = π / (C1c + √2) * (lam c * (3 / 4) / (2 * (1 + c1K0))) := by rw [hc5]; ring
      linarith only [h1, h5, h6, h7]
    have hcl : 4 * P.Kδ ^ 2 / c5 ≤ c * lam c := hL c hcL
    rw [div_le_iff₀ hc50] at hcl
    have h8 : (2 * P.Kδ / √c) ^ 2 ≤ y ^ 2 := by
      rw [div_pow, Real.sq_sqrt hc0.le, div_le_iff₀ hc0]
      nlinarith only [hcl, h2, hc0, mul_pos hc0 hlam0]
    exact hδle.trans ((pow_le_pow_iff_left₀ (by positivity) hy0.le (by norm_num : (2 : ℕ) ≠ 0)).mp h8)
  -- R and the comb amplitude
  obtain ⟨hR0, -, -⟩ := Rdel_facts hxi hδ0 hδ4
  set R := Rdel δ x with hRdef
  have hcb : a0 / y ≤ combAmpOf D.toOuterStripDatum δ x * R := hcomb δ x hδ0 hxi hδy hy12
  have hD0 : 0 < combAmpOf D.toOuterStripDatum δ x := by
    have h1 : 0 < a0 / y := by positivity
    have := lt_of_lt_of_le h1 hcb
    exact (pos_of_mul_pos_left this hR0.le)
  -- τ̂, σ̂ at the site
  have hsig : sigmaHatOf D.toOuterTipDatum P c x = s := by
    unfold sigmaHatOf; rw [htau]; field_simp
  have hksig : kappaComb * sigmaHatOf D.toOuterTipDatum P c x = |airyZero k| := by
    rw [hsig, abs_airyZero_eq k (by omega)]
  -- the exponent `A`
  set A : ℝ := 2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * |airyZero k| with hA
  obtain ⟨hσl, hσu⟩ := hσ δ hδ0 hδ₀c
  have hcδ : c ^ (1 / 3 : ℝ) * δ = P.Kδ * Real.log c * c ^ (-(2 / 3) : ℝ) := by
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [hδdef]; unfold delta
    calc c ^ (1 / 3 : ℝ) * (P.Kδ * c ^ (-1 : ℝ) * Real.log c)
        = P.Kδ * Real.log c * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) := by ring
      _ = _ := by rw [this]
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hLog : 0 < Real.log c := Real.log_pos hc1'
  have hτl : P.Kδ * Real.log c * c ^ (-(2 / 3) : ℝ) / Cσ ≤ tauReg P c (aOfX x) := by
    unfold tauReg
    rw [← hδdef]
    have := mul_le_mul_of_nonneg_left hσl hc13.le
    rw [← hcδ]
    calc c ^ (1 / 3 : ℝ) * δ / Cσ = c ^ (1 / 3 : ℝ) * (δ / Cσ) := by ring
      _ ≤ _ := this
  have hτu : tauReg P c (aOfX x) ≤ Cσ * (P.Kδ * Real.log c) * c ^ (-(2 / 3) : ℝ) := by
    unfold tauReg
    rw [← hδdef]
    have := mul_le_mul_of_nonneg_left hσu hc13.le
    refine this.trans (le_of_eq ?_)
    calc c ^ (1 / 3 : ℝ) * (Cσ * δ) = Cσ * (c ^ (1 / 3 : ℝ) * δ) := by ring
      _ = _ := by rw [hcδ]; ring
  have hτ0 : 0 < tauReg P c (aOfX x) := by
    refine lt_of_lt_of_le (by positivity) hτl
  have h2p : 1 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h2q : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have haz : |airyZero k| = kappaComb * s := abs_airyZero_eq k (by omega)
  have hg2 : (zc * zk) ^ 2 = zc ^ 2 * zk ^ 2 := by ring
  have hA_lo : kappaComb * cs / Cσ * (P.Kδ * Real.log c) * (zc * zk) ^ 2 ≤ A := by
    have e1 : kappaComb * cs / Cσ * (P.Kδ * Real.log c) * (zc * zk) ^ 2 =
        (P.Kδ * Real.log c * zc ^ 2 / Cσ) * (kappaComb * (cs * zk ^ 2)) := by rw [hg2]; ring
    rw [e1, hA, haz]
    have h1 : P.Kδ * Real.log c * zc ^ 2 / Cσ ≤ tauReg P c (aOfX x) := by rw [← hzc2]; exact hτl
    have h2 : kappaComb * (cs * zk ^ 2) ≤ kappaComb * s := mul_le_mul_of_nonneg_left hsl hκ.le
    have h3 : (P.Kδ * Real.log c * zc ^ 2 / Cσ) * (kappaComb * (cs * zk ^ 2)) ≤
        tauReg P c (aOfX x) * (kappaComb * s) :=
      mul_le_mul h1 h2 (by positivity) hτ0.le
    have h4 : tauReg P c (aOfX x) * (kappaComb * s) ≤ 2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * s) := by
      have : 0 ≤ tauReg P c (aOfX x) * (kappaComb * s) := by positivity
      nlinarith only [h2p, this]
    linarith only [h3, h4]
  have hA_hi : A ≤ 2 * Cσ * kappaComb * Cs' * (P.Kδ * Real.log c) * (zc * zk) ^ 2 := by
    rw [hA, haz]
    have h1 : tauReg P c (aOfX x) ≤ Cσ * (P.Kδ * Real.log c) * zc ^ 2 := by rw [← hzc2]; exact hτu
    have h2 : kappaComb * s ≤ kappaComb * (Cs' * zk ^ 2) := mul_le_mul_of_nonneg_left hsu hκ.le
    have h3 : tauReg P c (aOfX x) * (kappaComb * s) ≤ (Cσ * (P.Kδ * Real.log c) * zc ^ 2) * (kappaComb * (Cs' * zk ^ 2)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * s) ≤ 2 * (tauReg P c (aOfX x) * (kappaComb * s)) := by
      have : 0 ≤ tauReg P c (aOfX x) * (kappaComb * s) := by positivity
      nlinarith only [h2q, this]
    have e : 2 * ((Cσ * (P.Kδ * Real.log c) * zc ^ 2) * (kappaComb * (Cs' * zk ^ 2))) =
        2 * Cσ * kappaComb * Cs' * (P.Kδ * Real.log c) * (zc * zk) ^ 2 := by rw [hg2]; ring
    linarith only [h3, h4, e]
  -- the bound on q_sub
  have hq : |qSubOf D P c x| ≤ Cs * B1 * B2 / a0 * (zc * zk) ^ 2 * Real.exp (-A) * R := by
    have hid := qSubOf_mul_combAmp' D P c x hD0.ne'
    rw [hksig, ← hA] at hid
    -- |E_q| ≤ Cs B1 g e^{-A}
    have hsq : (2 ^ (2 / 3 : ℝ) * |airyZero k|) ^ (1 / 2 : ℝ) ≤ B1 * zk := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : 2 ^ (2 / 3 : ℝ) * |airyZero k| ≤ (B1 * zk) ^ 2 := by
        rw [mul_pow, hB1d, Real.sq_sqrt (by positivity), haz]
        have := mul_le_mul h2q (mul_le_mul_of_nonneg_left hsu hκ.le) (by positivity) (by norm_num)
        nlinarith only [this]
      exact (Real.sqrt_le_left (by positivity)).mpr h1
    have hE : |D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * |airyZero k|) ^ (1 / 2 : ℝ) * Real.exp (-A))| ≤ Cs * B1 * (zc * zk) * Real.exp (-A) := by
      have hex : 0 < Real.exp (-A) := Real.exp_pos _
      have hp : 0 ≤ (2 ^ (2 / 3 : ℝ) * |airyZero k|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      rw [abs_mul, abs_mul, abs_of_pos hzc0, abs_of_nonneg (mul_nonneg hp hex.le)]
      have h1 : |D.CsubUp x| * zc * ((2 ^ (2 / 3 : ℝ) * |airyZero k|) ^ (1 / 2 : ℝ) * Real.exp (-A)) ≤
          Cs * zc * ((B1 * zk) * Real.exp (-A)) := by
        have h2 : (2 ^ (2 / 3 : ℝ) * |airyZero k|) ^ (1 / 2 : ℝ) * Real.exp (-A) ≤ (B1 * zk) * Real.exp (-A) :=
          mul_le_mul_of_nonneg_right hsq hex.le
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCsx hzc0.le) h2 (by positivity) (by positivity)
      calc _ ≤ _ := h1
        _ = _ := by ring
    -- combine
    have hDR : a0 / y ≤ combAmpOf D.toOuterStripDatum δ x * R := hcb
    have hqD : |qSubOf D P c x| * combAmpOf D.toOuterStripDatum δ x = |D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * |airyZero k|) ^ (1 / 2 : ℝ) * Real.exp (-A))| := by
      rw [← hid, abs_mul, abs_of_pos hD0]
    have hex : 0 < Real.exp (-A) := Real.exp_pos _
    -- |q| D ≤ Cs B1 g e^{-A};  want |q| ≤ Q g² e^{-A} R, with  D R ≥ a0/y ≥ a0/(B2 g)
    have hg0 : 0 < zc * zk := by positivity
    have hDR2 : a0 / (B2 * (zc * zk)) ≤ combAmpOf D.toOuterStripDatum δ x * R := by
      refine le_trans ?_ hDR
      exact div_le_div_of_nonneg_left ha0.le hy0 hy_B
    -- |q| * (D R) ≤ |E| R ≤ Cs B1 g e^{-A} R
    have h1 : |qSubOf D P c x| * (combAmpOf D.toOuterStripDatum δ x * R) ≤ Cs * B1 * (zc * zk) * Real.exp (-A) * R := by
      have := mul_le_mul_of_nonneg_right (hqD ▸ hE) hR0.le
      calc |qSubOf D P c x| * (combAmpOf D.toOuterStripDatum δ x * R) =
            |qSubOf D P c x| * combAmpOf D.toOuterStripDatum δ x * R := by ring
        _ ≤ _ := this
    have h2 : |qSubOf D P c x| * (a0 / (B2 * (zc * zk))) ≤ |qSubOf D P c x| * (combAmpOf D.toOuterStripDatum δ x * R) :=
      mul_le_mul_of_nonneg_left hDR2 (abs_nonneg _)
    have h3 : |qSubOf D P c x| * (a0 / (B2 * (zc * zk))) ≤ Cs * B1 * (zc * zk) * Real.exp (-A) * R := h2.trans h1
    have hden : 0 < a0 / (B2 * (zc * zk)) := by positivity
    have h4 : |qSubOf D P c x| ≤ Cs * B1 * (zc * zk) * Real.exp (-A) * R / (a0 / (B2 * (zc * zk))) := by
      rw [le_div_iff₀ hden]; exact h3
    refine h4.trans (le_of_eq ?_)
    field_simp
  exact ⟨⟨hxi, hxrW⟩, ⟨hτ0, hτu⟩, hq, hA_lo, hA_hi⟩

/-- Middle-band `q_sub` and `τ_reg` bounds, Virasoro instance of `mid_factsOf`. -/
theorem mid_facts : ∃ Q B3 B4 rW : ℝ, 0 < Q ∧ 0 < B3 ∧ 0 < B4 ∧ 0 < rW ∧ rW ≤ 1 ∧
    ∃ Cσ : ℝ, 0 < Cσ ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 → 4 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) < rW →
      ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c →
        (xiStar < chiTilde P c k ∧ chiTilde P c k - xiStar < rW) ∧
        (0 < tauReg P c (aOfX (chiTilde P c k)) ∧
          tauReg P c (aOfX (chiTilde P c k)) ≤ Cσ * (P.Kδ * Real.log c) * c ^ (-(2 / 3) : ℝ)) ∧
        |qSub P c (chiTilde P c k)| ≤ Q * (c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c k)) * |airyZero k|)) *
            Rdel (delta P c) (chiTilde P c k) ∧
        B3 * (P.Kδ * Real.log c) * (c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤
            2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c k)) * |airyZero k| ∧
        2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c k)) * |airyZero k| ≤
            B4 * (P.Kδ * Real.log c) * (c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  obtain ⟨Q, B3, B4, rW, hQ, hB3, hB4, hrW, hrW1, Cσ, hCσ, h⟩ := mid_factsOf virasoroUpperDatum
  refine ⟨Q, B3, B4, rW, hQ, hB3, hB4, hrW, hrW1, Cσ, hCσ, fun P hν hsm => ?_⟩
  obtain ⟨c1, hc1, hf⟩ := h P hν hsm
  refine ⟨c1, hc1, fun c hc k hk2 hkN => ?_⟩
  have hc0 : 0 < c := by linarith
  have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  obtain ⟨⟨hxi, hxrW⟩, hτ, hq, hAlo, hAhi⟩ := hf c hc k hk2 hkN
  have ev := chiTildeOf_virasoro P c (k : ℝ) (chiSh_spec_half P hc0 hk1).1.le
  rw [virasoroUpperDatum_toOuterTipDatum, ev] at hxi hxrW hτ hq hAlo hAhi
  rw [qSubOf_virasoro P c hxi.le] at hq
  exact ⟨⟨hxi, hxrW⟩, hτ, hq, hAlo, hAhi⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.mid_factsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_factsOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
