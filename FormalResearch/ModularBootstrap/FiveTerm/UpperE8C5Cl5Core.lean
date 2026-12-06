module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Cl5Aux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Shell

/-!
# FIVE-U package E8, part 99: the per-cell case analysis of clause (iii)

`cl5_core`: from the P₀-constants `C0, C1, C_s, C_T, C_a, K, K_n, g, C_h, a_0, V_l` of the E8 construction, there are `n_1` and `C`
(depending on them only) such that for every `P`, `C_θ ≥ 0` there is `C'` with: whenever the data at `(P, c)` (the global scale and
weights, the `site_data3` and `E1` bounds, the smallness of `ε = c⁻¹ log c` and `λ`) hold, `E8Cl5 rs C C' P c d` holds.
The cells `n_0 < n ≤ N`, `n ≥ n_1`, are `cell_low`; `N < n < 2N` is `cell_high`; the remaining ones (`n < n_1`, `n = 2N`) are
`pi0_crude`; the gate `Λ ≤ 1` of the cell lemmas is removed by `abs_sub_le_gate`.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special

lemma slot_low {G A B0 B Cθ C C' Kn a b e J H q m : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (_hB0 : 0 ≤ B0) (hB : 0 ≤ B)
    (hCθ : 0 ≤ Cθ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hJ : 0 ≤ J) (hH : 0 ≤ H) (hq : q ≤ Kn * e)
    (_hq0 : 0 ≤ q) (hm : 0 < m) (hC1 : G * A ≤ C) (hC2 : G * B0 ≤ C) (hC' : G * B * Cθ * (1 + Kn) ≤ C') :
    G * (A * (a + b + e) + B * Cθ * (e + q) / m + B0 * J) ≤ C * (a + b + e + J + H) + C' * (e / m) := by
  have h1 : G * (B * Cθ * (e + q) / m) ≤ C' * (e / m) := by
    have hGB : 0 ≤ G * B * Cθ := by positivity
    calc G * (B * Cθ * (e + q) / m) = G * B * Cθ * (e + q) / m := by ring
      _ ≤ G * B * Cθ * ((1 + Kn) * e) / m := by
          gcongr
          linarith only [hq]
      _ = (G * B * Cθ * (1 + Kn)) * (e / m) := by ring
      _ ≤ C' * (e / m) := mul_le_mul_of_nonneg_right hC' (by positivity)
  have h2 : G * A * (a + b + e) ≤ C * (a + b + e) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have h3 : G * B0 * J ≤ C * J := mul_le_mul_of_nonneg_right hC2 hJ
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have h4 : 0 ≤ C * H := mul_nonneg hC0 hH
  nlinarith only [h1, h2, h3, h4]

lemma slot_high {G A A2 B Cθ C C' a b e J s m : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (_hA2 : 0 ≤ A2) (_hB : 0 ≤ B)
    (_hCθ : 0 ≤ Cθ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hJ : 0 ≤ J) (hs : 0 < s) (hm : 0 < m)
    (hC1 : G * A ≤ C) (hC2 : G * A2 ≤ C) (hC' : G * B * Cθ ≤ C') :
    G * (A * (a + b + e) + A2 / s + B * Cθ * e / m) ≤ C * (a + b + e + J + 1 / s) + C' * (e / m) := by
  have h1 : G * (B * Cθ * e / m) ≤ C' * (e / m) := by
    calc G * (B * Cθ * e / m) = (G * B * Cθ) * (e / m) := by ring
      _ ≤ C' * (e / m) := mul_le_mul_of_nonneg_right hC' (by positivity)
  have h2 : G * A * (a + b + e) ≤ C * (a + b + e) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have h3 : G * (A2 / s) ≤ C * (1 / s) := by
    calc G * (A2 / s) = G * A2 * (1 / s) := by ring
      _ ≤ C * (1 / s) := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have h4 : 0 ≤ C * J := mul_nonneg hC0 hJ
  nlinarith only [h1, h2, h3, h4]

set_option maxHeartbeats 1000000 in
theorem cl5_coreOf (D : OuterStrip.UpperDatum) {C0 C1 Cs CT Ca K Kn g Ch a0 Vl : ℝ} {na : ℕ}
    (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1) (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca)
    (hK : 0 ≤ K) (hKn : 0 ≤ Kn) (hCh : 0 ≤ Ch) (hg : 0 < g) (hVl : 0 < Vl)
    (hinv : ∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m))
    (hVl' : ∀ n : ℕ, 1 ≤ n → Vl * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2) :
    ∃ n1 C : ℝ, 1 ≤ C ∧ ∀ (P : UpperParams) (Cθ : ℝ), 0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip →
      3 * a0 ≤ (P.n0 : ℝ) → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (rs c d : ℝ) (N : ℕ), 1 ≤ c →
        N = Nsplit P.toCutoffParams c →
        (∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → t k = -uSiteOf D.toOuterTipDatum P.toCutoffParams c k) ∧
          (∀ k : ℕ, 2 ≤ k → k ≤ 2 * N →
            epsUOf D P c k = t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
              (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) ∧
          (∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
            (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ N → w (k : ℝ) = epsUOf D P c k ^ 2) ∧
            (∀ k : ℕ, N < k → 2 * k ≤ 3 * N →
              |w (k : ℝ) - epsUOf D P c k ^ 2| ≤
                Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (N : ℝ) ^ 2) * t1 (k : ℝ) ^ 2)) ∧
          (∃ v v1 v2 : ℝ → ℝ, WeightHyp v v1 v2 C0 ∧
            (∀ k : ℕ, N < 2 * k → k ≤ 2 * N →
              |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2) ∧
            (∀ k : ℕ, N < k → k ≤ 2 * N →
              |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Ch * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → epsUOf D P c k ^ 2 ≤ Cs * OuterStrip.etaOf D P c k ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        5 * (Cs * lam c) * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        lam c ^ 2 ≤ K * (c⁻¹ * Real.log c) → K * (c⁻¹ * Real.log c) ≤ 1 / 4 →
        Ch * (c⁻¹ * Real.log c) ≤ 1 / 2 → 1 / (N : ℝ) ≤ Kn * (c⁻¹ * Real.log c) →
        n1 ≤ (N : ℝ) →
        (∀ k : ℕ, P.n0 < k → k ≤ 2 * N → 0 < OuterStrip.coshm1Of D P c k ∧ OuterStrip.etaOf D P c k < 1 / 4 ∧
          OuterStrip.etaOf D P c k ^ 2 ≤ C1 * lam c * (k : ℝ) ^ (2 / 3 : ℝ) ∧
          0 < xj1Of D.toOuterStripDatum P.toCutoffParams c k ∧
          |deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) k /
            xj1Of D.toOuterStripDatum P.toCutoffParams c k - 1| ≤ CT * (k : ℝ) ^ (-2 : ℝ)) →
        (∀ k : ℕ, N < k → k ≤ 2 * N → g ≤ OuterStrip.etaOf D P c k ^ 2) →
        E8Cl5Of D rs C C' P c d := by
  obtain ⟨n1L, AL, BL, B0L, hAL, hBL, hB0L, hlow⟩ :=
    cell_lowOf D (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT) (Ca := Ca) (K := K) (a0 := a0) (na := na)
      hC0 ha0 hC1 hCs hCT hCa hK
  obtain ⟨n1H, AH, A2H, BH, hAH, hA2H, hBH, hhigh⟩ :=
    cell_highOf D (C0 := C0) (Ch := Ch) (Cs := Cs) (CT := CT) (Ca := Ca) (K := K) (Kn := Kn) (g := g) (na := na)
      hC0 hCh hCs hCT hCa hK hKn hg
  set Dδ : ℝ := Cs ^ 2 / g with hDδ
  have hDδ0 : 0 ≤ Dδ := by rw [hDδ]; positivity
  set Cr : ℝ := 3 * Real.exp (9 * Cs) * (Cs + Dδ) / Vl ^ 2 with hCr
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  set G : ℝ := Cr + 2 with hG
  have hG0 : 0 ≤ G := by rw [hG]; linarith only [hCr0]
  set C : ℝ := 1 + Cr + G * (AL + B0L + AH + A2H) + (Cr + 1) * n1L ^ 2 with hCdef
  have hsum0 : 0 ≤ G * (AL + B0L + AH + A2H) := by positivity
  have hn1sq : 0 ≤ (Cr + 1) * n1L ^ 2 := by positivity
  have hCgeL : G * AL ≤ C := by
    have : G * AL ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hB0L, hAH, hA2H]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeB0 : G * B0L ≤ C := by
    have : G * B0L ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hAL, hAH, hA2H]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeH : G * AH ≤ C := by
    have : G * AH ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hAL, hB0L, hA2H]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeA2 : G * A2H ≤ C := by
    have : G * A2H ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hAL, hB0L, hAH]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeCr : Cr + 1 ≤ C := by rw [hCdef]; linarith only [hsum0, hn1sq]
  have hC1ge : 1 ≤ C := by rw [hCdef]; linarith only [hsum0, hn1sq, hCr0]
  refine ⟨n1H, C, hC1ge, fun P Cθ hCθ hν h3a => ?_⟩
  set C' : ℝ := G * (BL + BH) * Cθ * (1 + Kn) with hC'def
  have hC'0 : 0 ≤ C' := by rw [hC'def]; positivity
  have hC'L : G * BL * Cθ * (1 + Kn) ≤ C' := by
    rw [hC'def]
    have : 0 ≤ G * Cθ * (1 + Kn) := by positivity
    nlinarith only [mul_nonneg this hBH]
  have hC'H : G * BH * Cθ ≤ C' := by
    rw [hC'def]
    have h1 : 0 ≤ G * BH * Cθ * Kn := by positivity
    have h2 : 0 ≤ G * BL * Cθ * (1 + Kn) := by positivity
    nlinarith only [h1, h2]
  refine ⟨C', hC'0, fun rs c d N hc hN hdat hdisp hAe hAq hS5 hlam2 hS1 hChe hKn' hn1N hper hgN => ?_⟩
  subst hN
  obtain ⟨t, t1, t2, t3, hS, hnode, hxd, ⟨w, w1, w2, hW, hwex, hwbr⟩, ⟨v, v1, v2, hV, hvt, hvh⟩⟩ := hdat
  have hc0 : 0 < c := by linarith only [hc]
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hlam := lam_pos' hc0
  have hrpow : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hS1' : K * (c⁻¹ * Real.log c) ≤ 1 := by linarith only [hS1]
  have hn0two := P.two_le_n0
  dsimp only [E8Cl5Of]
  intro n hn hn2
  have hn3 : 3 ≤ n := by omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hn
  have hNge : 2 ≤ Nsplit P.toCutoffParams c := by omega
  have hNr : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hNge
  obtain ⟨hcosh, hη4, hη2, hxj, hq⟩ := hper n hn hn2
  have hvn : (0 : ℝ) < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have habs : |airyZero n| - |airyZero 1| = airyZero 1 - airyZero n := by
    rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1)]; ring
  have hlam1 : lam c ^ 2 ≤ 1 := by linarith only [hlam2, hS1]
  have hq23 : (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hq23' : 0 ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hn0r.le _
  have hδn : (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 ≤
      Dδ * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    by_cases hnN : n ≤ Nsplit P.toCutoffParams c
    · have : uSiteOf D.toOuterTipDatum P.toCutoffParams c n = airyZero n := by simp only [uSiteOf, hnN, ↓reduceIte]
      rw [this, sub_self, zero_pow two_ne_zero]; positivity
    · have hnN' : Nsplit P.toCutoffParams c < n := by omega
      have hd := hdisp n (by omega)
      have h1 := hgN n hnN' hn2
      have hsq : (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 ≤
          (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := by
        rw [← sq_abs (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      have h2 : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 ≤ Cs ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
        have e : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 =
            Cs ^ 2 * lam c ^ 2 * ((n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by ring
        rw [e]
        have h3 : (n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := by
          nlinarith only [hq23, hq23']
        have h4 : lam c ^ 2 * ((n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := by
          have h5 : 0 ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) := mul_nonneg hq23' hq23'
          nlinarith only [h3, hlam1, h5]
        nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg Cs)]
      have h6 : Cs ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ Dδ * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
        have : Cs ^ 2 ≤ Dδ * OuterStrip.etaOf D P c n ^ 2 := by
          rw [hDδ, div_mul_eq_mul_div, le_div_iff₀ hg]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg Cs)
        exact mul_le_mul_of_nonneg_right this hq23'
      linarith only [hsq, h2, h6]
  obtain ⟨hPi0, hcr⟩ := pi0_crudeOf D hCs hCs hDδ0 hVl hK P c n hν hc hdisp hAe hS5 hS1 (by omega) hn2
    (hAq n (by omega) hn2) hδn (hVl' n (by omega)) hcosh (by omega)
  set M : ℝ := (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
    OuterStrip.coshm1Of D P c n with hM
  have hM0 : 0 ≤ M := by
    rw [hM, habs]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by have := Real.pi_pos; positivity)) hcosh.le
  have hNp : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNr]
  have hmn : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  have ha : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0r.le _
  have hb : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg hlam.le (Real.rpow_nonneg hn0r.le _)
  have hJ : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) :=
    div_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hn0r.le _)) hmn.le
  have hite2 : 0 ≤ (if Nsplit P.toCutoffParams c < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) := by
    split_ifs
    · exact mul_nonneg (by linarith only [hC1ge]) (Real.rpow_nonneg hn0r.le _)
    · exact le_rfl
  have hCnn : 0 ≤ C := by linarith only [hC1ge]
  have hGCr : |Cr| + 2 = G := by rw [abs_of_nonneg hCr0, hG]
  have hfin : ∀ (Z : ℝ), |Pi0Of D P c n - M| ≤ Z * M →
      Z ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
        lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
        (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0)) +
        C' * (c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1)) →
      |Pi0Of D P c n - M| ≤ (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
        lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
        (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0)) +
        C' * (c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1))) * M +
        (if Nsplit P.toCutoffParams c < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) := by
    intro Z h1 h2
    have := mul_le_mul_of_nonneg_right h2 hM0
    linarith only [h1, this, hite2]
  by_cases hnN : n ≤ Nsplit P.toCutoffParams c
  · have hnNr : (n : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
    have hif : ¬ Nsplit P.toCutoffParams c < n := by omega
    have habsn : |(n : ℝ) - Nsplit P.toCutoffParams c| + 1 = (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by
      rw [abs_of_nonpos (by linarith only [hnNr])]; ring
    have hmm : 0 < (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnNr]
    have he' : 0 ≤ c⁻¹ * Real.log c := hε0
    by_cases hn1 : n1L ≤ (n : ℝ)
    · have hcl := hlow P c Cθ t t1 t2 t3 w w1 w2 n hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1'
        hinv hn1 hnN hn hcosh hη4 hη2 hxj hq
      have hq1 : 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ Kn * (c⁻¹ * Real.log c) := by
        refine le_trans ?_ hKn'
        rw [one_div_le_one_div (by positivity) hNp]
        nlinarith only [hNr]
      have hX0 : 0 ≤ AL * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          BL * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0L * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
        have : 0 ≤ BL * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) :=
          div_nonneg (mul_nonneg (mul_nonneg hBL hCθ) (by positivity)) hmm.le
        have : 0 ≤ AL * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) := by positivity
        have : 0 ≤ B0L * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := mul_nonneg hB0L hJ
        linarith only [‹0 ≤ BL * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1)›, ‹0 ≤ AL * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c)›, this]
      have hg1 := abs_sub_le_gate (Cr := Cr) hPi0 hM0 hX0 hcr hcl
      rw [hGCr] at hg1
      refine hfin _ hg1 ?_
      rw [ite_eq_right hif, habsn]
      have := slot_low (G := G) (A := AL) (B0 := B0L) (B := BL) (Cθ := Cθ) (C := C) (C' := C') (Kn := Kn)
        (a := (n : ℝ) ^ (-2 : ℝ)) (b := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) (e := c⁻¹ * Real.log c)
        (J := lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) (H := 0)
        (q := 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) (m := (Nsplit P.toCutoffParams c : ℝ) - n + 1)
        hG0 hAL hB0L hBL hCθ ha hb hε0 hJ le_rfl hq1 (by positivity) hmm hCgeL hCgeB0 hC'L
      simpa only [add_zero] using this
    · have hn1' : (n : ℝ) < n1L := lt_of_not_ge hn1
      have hZ : Cr + 1 ≤ C * (n : ℝ) ^ (-2 : ℝ) := by
        rw [rpow_neg_two_eq hn0r, mul_one_div, le_div_iff₀ (by positivity)]
        have h1 : (n : ℝ) ^ 2 ≤ n1L ^ 2 := by nlinarith only [hn1', hn0r]
        have h2 : (Cr + 1) * (n : ℝ) ^ 2 ≤ (Cr + 1) * n1L ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hCr0])
        have h3 : (Cr + 1) * n1L ^ 2 ≤ C := by rw [hCdef]; linarith only [hsum0, hCr0]
        linarith only [h2, h3]
      have hg1 := abs_sub_le_of_crude hPi0 hM0 hcr
      refine hfin _ hg1 ?_
      rw [ite_eq_right hif, habsn]
      have h5 : 0 ≤ C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)) :=
        mul_nonneg hC'0 (div_nonneg hε0 hmm.le)
      have h6 : C * (n : ℝ) ^ (-2 : ℝ) ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          c⁻¹ * Real.log c + lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + 0) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb, hε0, hJ]) hCnn
      linarith only [hZ, h5, h6]
  · have hnN' : Nsplit P.toCutoffParams c < n := by omega
    have hnNr : (Nsplit P.toCutoffParams c : ℝ) < n := by exact_mod_cast hnN'
    have hif : Nsplit P.toCutoffParams c < n := hnN'
    have habsn : |(n : ℝ) - Nsplit P.toCutoffParams c| + 1 = (n : ℝ) - Nsplit P.toCutoffParams c + 1 := by
      rw [abs_of_nonneg (by linarith only [hnNr])]
    have hmm : 0 < (n : ℝ) - Nsplit P.toCutoffParams c + 1 := by linarith only [hnNr]
    by_cases hn' : n + 1 ≤ 2 * Nsplit P.toCutoffParams c
    · have hn'r : (n : ℝ) + 1 ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hn'
      have hs : 0 < 2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hn'r]
      have hvh' : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Ch * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2 := fun k h1 h2 => by
        have := hvh k h1 h2
        rwa [hrpow] at this
      have hvt' : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Cθ * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2 := fun k h1 h2 => by
        have := hvt k h1 h2
        rwa [hrpow] at this
      have hn1H : n1H ≤ (n : ℝ) := hn1N.trans hnNr.le
      have hKn'' : 1 / (n : ℝ) ≤ Kn * (c⁻¹ * Real.log c) :=
        (one_div_le_one_div_of_le hNp hnNr.le).trans hKn'
      have hcl := hhigh P c Cθ t t1 t2 t3 v v1 v2 n hCθ hν hc hS hnode hV hvh' hvt' hxd hdisp hAe hS5 hlam2 hS1'
        hChe hinv hn1H hnN' hn' hKn'' hcosh hη4 (hgN n hnN' hn2) hxj hq
      have hX0 : 0 ≤ AH * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          A2H / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          BH * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
        have h1 : 0 ≤ AH * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) := by positivity
        have h2 : 0 ≤ A2H / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := div_nonneg hA2H hs.le
        have h3 : 0 ≤ BH * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) :=
          div_nonneg (mul_nonneg (mul_nonneg hBH hCθ) hε0) hmm.le
        linarith only [h1, h2, h3]
      have hg1 := abs_sub_le_gate (Cr := Cr) hPi0 hM0 hX0 hcr hcl
      rw [hGCr] at hg1
      refine hfin _ hg1 ?_
      rw [ite_eq_left hif, habsn]
      have := slot_high (G := G) (A := AH) (A2 := A2H) (B := BH) (Cθ := Cθ) (C := C) (C' := C')
        (a := (n : ℝ) ^ (-2 : ℝ)) (b := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) (e := c⁻¹ * Real.log c)
        (J := lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) (s := 2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1)
        (m := (n : ℝ) - Nsplit P.toCutoffParams c + 1) hG0 hAH hA2H hBH hCθ ha hb hε0 hJ hs hmm hCgeH hCgeA2 hC'H
      exact this
    · have hn2N : n = 2 * Nsplit P.toCutoffParams c := by omega
      have hs1 : (2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1 = 1 := by
        rw [hn2N]; push_cast; ring
      have hg1 := abs_sub_le_of_crude hPi0 hM0 hcr
      refine hfin _ hg1 ?_
      rw [ite_eq_left hif, habsn, hs1]
      have h5 : 0 ≤ C' * (c⁻¹ * Real.log c / ((n : ℝ) - Nsplit P.toCutoffParams c + 1)) :=
        mul_nonneg hC'0 (div_nonneg hε0 hmm.le)
      have h6 : C * 1 ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          c⁻¹ * Real.log c + lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + 1 / 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha, hb, hε0, hJ]) hCnn
      linarith only [hCgeCr, h5, h6]

set_option maxHeartbeats 1000000 in
theorem cl5_core {C0 C1 Cs CT Ca K Kn g Ch a0 Vl : ℝ} {na : ℕ}
    (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1) (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca)
    (hK : 0 ≤ K) (hKn : 0 ≤ Kn) (hCh : 0 ≤ Ch) (hg : 0 < g) (hVl : 0 < Vl)
    (hinv : ∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m))
    (hVl' : ∀ n : ℕ, 1 ≤ n → Vl * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2) :
    ∃ n1 C : ℝ, 1 ≤ C ∧ ∀ (P : UpperParams) (Cθ : ℝ), 0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip →
      3 * a0 ≤ (P.n0 : ℝ) → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (rs c d : ℝ) (N : ℕ), 1 ≤ c →
        N = Nsplit P.toCutoffParams c →
        (∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → t k = -uSite P.toCutoffParams c k) ∧
          (∀ k : ℕ, 2 ≤ k → k ≤ 2 * N →
            epsU P c k = t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) *
              (eta P c k * xj1 P.toCutoffParams c (k : ℝ))) ∧
          (∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
            (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ N → w (k : ℝ) = epsU P c k ^ 2) ∧
            (∀ k : ℕ, N < k → 2 * k ≤ 3 * N →
              |w (k : ℝ) - epsU P c k ^ 2| ≤
                Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (N : ℝ) ^ 2) * t1 (k : ℝ) ^ 2)) ∧
          (∃ v v1 v2 : ℝ → ℝ, WeightHyp v v1 v2 C0 ∧
            (∀ k : ℕ, N < 2 * k → k ≤ 2 * N →
              |v (k : ℝ) - epsU P c k ^ 2| ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2) ∧
            (∀ k : ℕ, N < k → k ≤ 2 * N →
              |v (k : ℝ) - epsU P c k ^ 2| ≤ Ch * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → epsU P c k ^ 2 ≤ Cs * eta P c k ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        5 * (Cs * lam c) * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        lam c ^ 2 ≤ K * (c⁻¹ * Real.log c) → K * (c⁻¹ * Real.log c) ≤ 1 / 4 →
        Ch * (c⁻¹ * Real.log c) ≤ 1 / 2 → 1 / (N : ℝ) ≤ Kn * (c⁻¹ * Real.log c) →
        n1 ≤ (N : ℝ) →
        (∀ k : ℕ, P.n0 < k → k ≤ 2 * N → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧
          eta P c k ^ 2 ≤ C1 * lam c * (k : ℝ) ^ (2 / 3 : ℝ) ∧ 0 < xj1 P.toCutoffParams c k ∧
          |deriv (chiTilde P.toCutoffParams c) k / xj1 P.toCutoffParams c k - 1| ≤ CT * (k : ℝ) ^ (-2 : ℝ)) →
        (∀ k : ℕ, N < k → k ≤ 2 * N → g ≤ eta P c k ^ 2) →
        E8Cl5 rs C C' P c d := by
  obtain ⟨n1L, AL, BL, B0L, hAL, hBL, hB0L, hlow⟩ :=
    cell_low (C0 := C0) (C1 := C1) (Cs := Cs) (CT := CT) (Ca := Ca) (K := K) (a0 := a0) (na := na)
      hC0 ha0 hC1 hCs hCT hCa hK
  obtain ⟨n1H, AH, A2H, BH, hAH, hA2H, hBH, hhigh⟩ :=
    cell_high (C0 := C0) (Ch := Ch) (Cs := Cs) (CT := CT) (Ca := Ca) (K := K) (Kn := Kn) (g := g) (na := na)
      hC0 hCh hCs hCT hCa hK hKn hg
  set Dδ : ℝ := Cs ^ 2 / g with hDδ
  have hDδ0 : 0 ≤ Dδ := by rw [hDδ]; positivity
  set Cr : ℝ := 3 * Real.exp (9 * Cs) * (Cs + Dδ) / Vl ^ 2 with hCr
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  set G : ℝ := Cr + 2 with hG
  have hG0 : 0 ≤ G := by rw [hG]; linarith only [hCr0]
  set C : ℝ := 1 + Cr + G * (AL + B0L + AH + A2H) + (Cr + 1) * n1L ^ 2 with hCdef
  have hsum0 : 0 ≤ G * (AL + B0L + AH + A2H) := by positivity
  have hn1sq : 0 ≤ (Cr + 1) * n1L ^ 2 := by positivity
  have hCgeL : G * AL ≤ C := by
    have : G * AL ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hB0L, hAH, hA2H]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeB0 : G * B0L ≤ C := by
    have : G * B0L ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hAL, hAH, hA2H]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeH : G * AH ≤ C := by
    have : G * AH ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hAL, hB0L, hA2H]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeA2 : G * A2H ≤ C := by
    have : G * A2H ≤ G * (AL + B0L + AH + A2H) := mul_le_mul_of_nonneg_left (by linarith only [hAL, hB0L, hAH]) hG0
    rw [hCdef]; linarith only [this, hCr0, hn1sq]
  have hCgeCr : Cr + 1 ≤ C := by rw [hCdef]; linarith only [hsum0, hn1sq]
  have hC1ge : 1 ≤ C := by rw [hCdef]; linarith only [hsum0, hn1sq, hCr0]
  refine ⟨n1H, C, hC1ge, fun P Cθ hCθ hν h3a => ?_⟩
  set C' : ℝ := G * (BL + BH) * Cθ * (1 + Kn) with hC'def
  have hC'0 : 0 ≤ C' := by rw [hC'def]; positivity
  have hC'L : G * BL * Cθ * (1 + Kn) ≤ C' := by
    rw [hC'def]
    have : 0 ≤ G * Cθ * (1 + Kn) := by positivity
    nlinarith only [mul_nonneg this hBH]
  have hC'H : G * BH * Cθ ≤ C' := by
    rw [hC'def]
    have h1 : 0 ≤ G * BH * Cθ * Kn := by positivity
    have h2 : 0 ≤ G * BL * Cθ * (1 + Kn) := by positivity
    nlinarith only [h1, h2]
  refine ⟨C', hC'0, fun rs c d N hc hN hdat hdisp hAe hAq hS5 hlam2 hS1 hChe hKn' hn1N hper hgN => ?_⟩
  subst hN
  obtain ⟨t, t1, t2, t3, hS, hnode, hxd, ⟨w, w1, w2, hW, hwex, hwbr⟩, ⟨v, v1, v2, hV, hvt, hvh⟩⟩ := hdat
  have hc0 : 0 < c := by linarith only [hc]
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hlam := lam_pos' hc0
  have hrpow : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hS1' : K * (c⁻¹ * Real.log c) ≤ 1 := by linarith only [hS1]
  have hn0two := P.two_le_n0
  dsimp only [E8Cl5]
  intro n hn hn2
  have hn3 : 3 ≤ n := by omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hn
  have hNge : 2 ≤ Nsplit P.toCutoffParams c := by omega
  have hNr : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hNge
  obtain ⟨hcosh, hη4, hη2, hxj, hq⟩ := hper n hn hn2
  -- the main term and the crude bound
  have hvn : (0 : ℝ) < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have habs : |airyZero n| - |airyZero 1| = airyZero 1 - airyZero n := by
    rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1)]; ring
  have hlam1 : lam c ^ 2 ≤ 1 := by linarith only [hlam2, hS1]
  have hq23 : (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hq23' : 0 ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hn0r.le _
  have hδn : (airyZero n - uSite P.toCutoffParams c n) ^ 2 ≤ Dδ * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    by_cases hnN : n ≤ Nsplit P.toCutoffParams c
    · have : uSite P.toCutoffParams c n = airyZero n := by simp only [uSite, hnN, ↓reduceIte]
      rw [this, sub_self, zero_pow two_ne_zero]; positivity
    · have hnN' : Nsplit P.toCutoffParams c < n := by omega
      have hd := hdisp n (by omega)
      have h1 := hgN n hnN' hn2
      have hsq : (airyZero n - uSite P.toCutoffParams c n) ^ 2 ≤
          (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := by
        rw [← sq_abs (airyZero n - uSite P.toCutoffParams c n)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      have h2 : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 ≤ Cs ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
        have e : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 =
            Cs ^ 2 * lam c ^ 2 * ((n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by ring
        rw [e]
        have h3 : (n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := by
          nlinarith only [hq23, hq23']
        have h4 : lam c ^ 2 * ((n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := by
          have h5 : 0 ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) := mul_nonneg hq23' hq23'
          nlinarith only [h3, hlam1, h5]
        nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg Cs)]
      have h6 : Cs ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ Dδ * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
        have : Cs ^ 2 ≤ Dδ * eta P c n ^ 2 := by
          rw [hDδ, div_mul_eq_mul_div, le_div_iff₀ hg]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg Cs)
        exact mul_le_mul_of_nonneg_right this hq23'
      linarith only [hsq, h2, h6]
  obtain ⟨hPi0, hcr⟩ := pi0_crude hCs hCs hDδ0 hVl hK P c n hν hc hdisp hAe hS5 hS1 (by omega) hn2
    (hAq n (by omega) hn2) hδn (hVl' n (by omega)) hcosh (by omega)
  set M : ℝ := (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
    coshm1 P c n with hM
  have hM0 : 0 ≤ M := by
    rw [hM, habs]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by have := Real.pi_pos; positivity)) hcosh.le
  have hNp : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNr]
  have hmn : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  have ha : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0r.le _
  have hb : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg hlam.le (Real.rpow_nonneg hn0r.le _)
  have hJ : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) :=
    div_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hn0r.le _)) hmn.le
  have hite2 : 0 ≤ (if Nsplit P.toCutoffParams c < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) := by
    split_ifs
    · exact mul_nonneg (by linarith only [hC1ge]) (Real.rpow_nonneg hn0r.le _)
    · exact le_rfl
  have hCnn : 0 ≤ C := by linarith only [hC1ge]
  have hGCr : |Cr| + 2 = G := by rw [abs_of_nonneg hCr0, hG]
  -- the finishing step
  have hfin : ∀ (Z : ℝ), |Pi0 P c n - M| ≤ Z * M →
      Z ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
        lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
        (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0)) +
        C' * (c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1)) →
      |Pi0 P c n - M| ≤ (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
        lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
        (if Nsplit P.toCutoffParams c < n then 1 / ((2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1) else 0)) +
        C' * (c⁻¹ * Real.log c / (|(n : ℝ) - Nsplit P.toCutoffParams c| + 1))) * M +
        (if Nsplit P.toCutoffParams c < n then C * (n : ℝ) ^ (-(10 / 3) : ℝ) else 0) := by
    intro Z h1 h2
    have := mul_le_mul_of_nonneg_right h2 hM0
    linarith only [h1, this, hite2]
  by_cases hnN : n ≤ Nsplit P.toCutoffParams c
  · have hnNr : (n : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
    have hif : ¬ Nsplit P.toCutoffParams c < n := by omega
    have habsn : |(n : ℝ) - Nsplit P.toCutoffParams c| + 1 = (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by
      rw [abs_of_nonpos (by linarith only [hnNr])]; ring
    have hmm : 0 < (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnNr]
    have he' : 0 ≤ c⁻¹ * Real.log c := hε0
    by_cases hn1 : n1L ≤ (n : ℝ)
    · -- cell_low
      have hcl := hlow P c Cθ t t1 t2 t3 w w1 w2 n hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1'
        hinv hn1 hnN hn hcosh hη4 hη2 hxj hq
      have hq1 : 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ Kn * (c⁻¹ * Real.log c) := by
        refine le_trans ?_ hKn'
        rw [one_div_le_one_div (by positivity) hNp]
        nlinarith only [hNr]
      have hX0 : 0 ≤ AL * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          BL * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0L * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
        have : 0 ≤ BL * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) :=
          div_nonneg (mul_nonneg (mul_nonneg hBL hCθ) (by positivity)) hmm.le
        have : 0 ≤ AL * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) := by positivity
        have : 0 ≤ B0L * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := mul_nonneg hB0L hJ
        linarith only [‹0 ≤ BL * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1)›, ‹0 ≤ AL * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c)›, this]
      have hg1 := abs_sub_le_gate (Cr := Cr) hPi0 hM0 hX0 hcr hcl
      rw [hGCr] at hg1
      refine hfin _ hg1 ?_
      rw [ite_eq_right hif, habsn]
      have := slot_low (G := G) (A := AL) (B0 := B0L) (B := BL) (Cθ := Cθ) (C := C) (C' := C') (Kn := Kn)
        (a := (n : ℝ) ^ (-2 : ℝ)) (b := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) (e := c⁻¹ * Real.log c)
        (J := lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) (H := 0)
        (q := 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) (m := (Nsplit P.toCutoffParams c : ℝ) - n + 1)
        hG0 hAL hB0L hBL hCθ ha hb hε0 hJ le_rfl hq1 (by positivity) hmm hCgeL hCgeB0 hC'L
      simpa only [add_zero] using this
    · -- crude, `n < n_1`
      have hn1' : (n : ℝ) < n1L := lt_of_not_ge hn1
      have hZ : Cr + 1 ≤ C * (n : ℝ) ^ (-2 : ℝ) := by
        rw [rpow_neg_two_eq hn0r, mul_one_div, le_div_iff₀ (by positivity)]
        have h1 : (n : ℝ) ^ 2 ≤ n1L ^ 2 := by nlinarith only [hn1', hn0r]
        have h2 : (Cr + 1) * (n : ℝ) ^ 2 ≤ (Cr + 1) * n1L ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hCr0])
        have h3 : (Cr + 1) * n1L ^ 2 ≤ C := by rw [hCdef]; linarith only [hsum0, hCr0]
        linarith only [h2, h3]
      have hg1 := abs_sub_le_of_crude hPi0 hM0 hcr
      refine hfin _ hg1 ?_
      rw [ite_eq_right hif, habsn]
      have h5 : 0 ≤ C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)) :=
        mul_nonneg hC'0 (div_nonneg hε0 hmm.le)
      have h6 : C * (n : ℝ) ^ (-2 : ℝ) ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          c⁻¹ * Real.log c + lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + 0) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb, hε0, hJ]) hCnn
      linarith only [hZ, h5, h6]
  · have hnN' : Nsplit P.toCutoffParams c < n := by omega
    have hnNr : (Nsplit P.toCutoffParams c : ℝ) < n := by exact_mod_cast hnN'
    have hif : Nsplit P.toCutoffParams c < n := hnN'
    have habsn : |(n : ℝ) - Nsplit P.toCutoffParams c| + 1 = (n : ℝ) - Nsplit P.toCutoffParams c + 1 := by
      rw [abs_of_nonneg (by linarith only [hnNr])]
    have hmm : 0 < (n : ℝ) - Nsplit P.toCutoffParams c + 1 := by linarith only [hnNr]
    by_cases hn' : n + 1 ≤ 2 * Nsplit P.toCutoffParams c
    · -- cell_high
      have hn'r : (n : ℝ) + 1 ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hn'
      have hs : 0 < 2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hn'r]
      have hvh' : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsU P c k ^ 2| ≤ Ch * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2 := fun k h1 h2 => by
        have := hvh k h1 h2
        rwa [hrpow] at this
      have hvt' : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsU P c k ^ 2| ≤ Cθ * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2 := fun k h1 h2 => by
        have := hvt k h1 h2
        rwa [hrpow] at this
      have hn1H : n1H ≤ (n : ℝ) := hn1N.trans hnNr.le
      have hKn'' : 1 / (n : ℝ) ≤ Kn * (c⁻¹ * Real.log c) :=
        (one_div_le_one_div_of_le hNp hnNr.le).trans hKn'
      have hcl := hhigh P c Cθ t t1 t2 t3 v v1 v2 n hCθ hν hc hS hnode hV hvh' hvt' hxd hdisp hAe hS5 hlam2 hS1'
        hChe hinv hn1H hnN' hn' hKn'' hcosh hη4 (hgN n hnN' hn2) hxj hq
      have hX0 : 0 ≤ AH * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          A2H / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          BH * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
        have h1 : 0 ≤ AH * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) := by positivity
        have h2 : 0 ≤ A2H / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := div_nonneg hA2H hs.le
        have h3 : 0 ≤ BH * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) :=
          div_nonneg (mul_nonneg (mul_nonneg hBH hCθ) hε0) hmm.le
        linarith only [h1, h2, h3]
      have hg1 := abs_sub_le_gate (Cr := Cr) hPi0 hM0 hX0 hcr hcl
      rw [hGCr] at hg1
      refine hfin _ hg1 ?_
      rw [ite_eq_left hif, habsn]
      have := slot_high (G := G) (A := AH) (A2 := A2H) (B := BH) (Cθ := Cθ) (C := C) (C' := C')
        (a := (n : ℝ) ^ (-2 : ℝ)) (b := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) (e := c⁻¹ * Real.log c)
        (J := lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) (s := 2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1)
        (m := (n : ℝ) - Nsplit P.toCutoffParams c + 1) hG0 hAH hA2H hBH hCθ ha hb hε0 hJ hs hmm hCgeH hCgeA2 hC'H
      exact this
    · -- crude, `n = 2N`
      have hn2N : n = 2 * Nsplit P.toCutoffParams c := by omega
      have hs1 : (2 * (Nsplit P.toCutoffParams c : ℝ) - n : ℝ) + 1 = 1 := by
        rw [hn2N]; push_cast; ring
      have hg1 := abs_sub_le_of_crude hPi0 hM0 hcr
      refine hfin _ hg1 ?_
      rw [ite_eq_left hif, habsn, hs1]
      have h5 : 0 ≤ C' * (c⁻¹ * Real.log c / ((n : ℝ) - Nsplit P.toCutoffParams c + 1)) :=
        mul_nonneg hC'0 (div_nonneg hε0 hmm.le)
      have h6 : C * 1 ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          c⁻¹ * Real.log c + lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + 1 / 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha, hb, hε0, hJ]) hCnn
      linarith only [hCgeCr, h5, h6]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cl5_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cl5_core

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
