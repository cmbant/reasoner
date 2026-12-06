module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellLow

/-!
# FIVE-U package E8, part 97: the crude bound `0 ≤ Π_n(0) ≤ C_r T_n` (step C5.3 (3), cells outside the asymptotic range)

`pi0_crude`: for `2 ≤ n ≤ 2N`, `ε_n² ≤ C_q η_n² n^{-2/3}` (`site_data3`, third clause), `(a_n - u_n)² ≤ D_δ η_n² n^{-2/3}`,
`1/Ai'(a_n)² ≥ V_l n^{-1/3}` and the defect/width bounds of `site_data3`: `0 ≤ Π_n(0) ≤ C_r T_n`, `C_r = 3 e^{9 C_s}(C_q + D_δ)/V_l²`,
`T_n = (1/Ai'(a_n)²)²/(2π²(|a_n| - |a_1|)) (cosh(2πη_n) - 1)`.  Then `|Π_n(0) - T_n| ≤ (C_r + 1) T_n`.
The comb product is bounded by `exp(∑ ε_k²/(a_n - a_k)²) ≤ e^{9 C_s}` (`far_airy_sum_le`, `M = 0`).  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Comb

theorem pi0_crudeOf (D : OuterStrip.UpperDatum) {Cs Cq Dδ Vl K : ℝ} (hCs : 0 ≤ Cs) (hCq : 0 ≤ Cq)
    (hDδ : 0 ≤ Dδ) (hVl : 0 < Vl) (_hK : 0 ≤ K) :
    ∀ (P : UpperParams) (c : ℝ) (n : ℕ), P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c →
      (∀ k : ℕ, 2 ≤ k →
        |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c) →
      5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
        K * (c⁻¹ * Real.log c) →
      K * (c⁻¹ * Real.log c) ≤ 1 / 4 →
      2 ≤ n → n ≤ 2 * Nsplit P.toCutoffParams c →
      epsUOf D P c n ^ 2 ≤ Cq * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) →
      (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 ≤
        Dδ * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) →
      Vl * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2 →
      0 < OuterStrip.coshm1Of D P c n → 1 ≤ Nsplit P.toCutoffParams c →
      0 ≤ Pi0Of D P c n ∧
        Pi0Of D P c n ≤ 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            OuterStrip.coshm1Of D P c n) := by
  intro P c n hν hc hdisp hAe hS5 hS1 hn2 hnN hq hδ hv hcosh hN1
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith only [hc]
  have hlam := lam_pos' hc0
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD : 0 ≤ Cs * lam c := by positivity
  obtain ⟨R, hPi, hR⟩ := pi0_factorOf D P c hn2 hnN hD hN1 hdisp (by linarith only [hS5, hS1])
  obtain ⟨Pr, hPr⟩ : ∃ x : ℝ, x = ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := ⟨_, rfl⟩
  have hPr0 : 0 < Pr := by rw [hPr]; exact Finset.prod_pos fun k _ => by positivity
  have hRle : |R| ≤ 1 / 2 := hR.trans (by linarith only [hS5, hS1])
  have hR1 : 0 < 1 + R := by have := (abs_le.mp hRle).1; linarith only [this]
  have hR3 : 1 + R ≤ 3 / 2 := by have := (abs_le.mp hRle).2; linarith only [this]
  have hG : 0 < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have habs : |airyZero n| - |airyZero 1| = airyZero 1 - airyZero n := by
    rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1)]; ring
  have hηp : 0 < OuterStrip.etaOf D P c n := etaOf_pos_of hcosh
  have hAk : ∀ k : ℕ, epsUOf D P c k ^ 2 ≤ Cs * lam c := fun k => by
    by_cases hk : 2 ≤ k
    · exact hAe k hk
    · have : epsUOf D P c k = 0 := by
        have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
        simp only [epsUOf, h, ite_false]
      rw [this, zero_pow two_ne_zero]; positivity
  have hfar := far_airy_sum_le n 0 (2 * Nsplit P.toCutoffParams c) hn2 (f := fun k => epsUOf D P c k ^ 2)
    (A := Cs * lam c) (fun k => sq_nonneg _) hAk
  have hfil : ((Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n).filter (fun k => ¬ (n ≤ k + 0 ∧ k ≤ n + 0)) =
      (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n := by
    refine filter_true_of_mem fun k hk => ?_
    have := (mem_erase.mp hk).1
    omega
  rw [hfil] at hfar
  have hln : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    have h1 := lam_Npow_le P.toCutoffParams hν hc0 (n := Nsplit P.toCutoffParams c) le_rfl
    have hN0 : (0 : ℝ) ≤ Nsplit P.toCutoffParams c := Nat.cast_nonneg _
    have hnr : (n : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (Nsplit P.toCutoffParams c : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hn0r.le hnr (by norm_num)
    have h3 : (2 * (Nsplit P.toCutoffParams c : ℝ)) ^ (2 / 3 : ℝ) =
        (2 : ℝ) ^ (2 / 3 : ℝ) * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hN0
    have h4 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h5 : 0 ≤ lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) := by positivity
    calc lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ lam c * ((2 : ℝ) ^ (2 / 3 : ℝ) * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3.le) hlam.le
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ 2 * 1 := mul_le_mul h4 h1 h5 (by norm_num)
      _ = 2 := by ring
  have hln1 : lam c ≤ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    nlinarith only [hln, h1, hlam]
  have hsum : ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ 9 * Cs := by
    refine hfar.trans ?_
    have e1 : Cs * lam c / 3.24 * (6 * (n : ℝ) ^ (2 / 3 : ℝ) / (((0 : ℕ) : ℝ) + 1) +
        8 * (((0 : ℕ) : ℝ) + 1) ^ (-(1 / 3) : ℝ)) = Cs * (6 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) + 8 * lam c) / 3.24 := by
      simp only [Nat.cast_zero, zero_add, div_one, Real.one_rpow, mul_one]; ring
    rw [e1, div_le_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hln hCs, mul_le_mul_of_nonneg_left hln1 hCs, hCs]
  have hPrle : Pr ≤ Real.exp (9 * Cs) := by
    rw [hPr]
    calc ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2)
        ≤ ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          Real.exp (epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) :=
          Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => by
            linarith only [Real.add_one_le_exp (epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2)])
      _ = Real.exp (∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (9 * Cs) := Real.exp_le_exp.mpr hsum
  have hch : OuterStrip.coshm1Of D P c n =
      2 * π ^ 2 * (OuterStrip.etaOf D P c n ^ 2 * (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2) := by
    have h1 : Real.cosh (2 * π * OuterStrip.etaOf D P c n) = 1 + OuterStrip.coshm1Of D P c n := cosh_two_pi_eta hcosh
    have h2 := cosh_sub_one_eq hηp
    have h3 : (Real.cosh (2 * π * OuterStrip.etaOf D P c n) - 1) = OuterStrip.coshm1Of D P c n := by linarith only [h1]
    rw [h3] at h2
    field_simp at h2 ⊢
    linarith only [h2]
  have hS1' : 1 ≤ Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact Real.self_le_sinh_iff.mpr (by positivity)
  obtain ⟨v, hvd⟩ : ∃ x : ℝ, x = 1 / airyAi' (airyZero n) ^ 2 := ⟨_, rfl⟩
  rw [← hvd] at hv ⊢
  have hvp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hT : v ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * OuterStrip.coshm1Of D P c n =
      v ^ 2 * OuterStrip.etaOf D P c n ^ 2 * (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2 /
        (airyZero 1 - airyZero n) := by
    rw [hch, habs]; field_simp
  rw [hT]
  have hPiG : Pi0Of D P c n = (((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2) *
      (Pr * (1 + R))) / (airyZero 1 - airyZero n) := by rw [hPi, hPr]
  refine ⟨by rw [hPiG]; positivity, ?_⟩
  rw [hPiG]
  have hq' : (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2 ≤
      (Cq + Dδ) * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by nlinarith only [hq, hδ]
  have hs2 : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le]; norm_num
  have hv2 : Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ v ^ 2 := by
    rw [hs2, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hv 2
  have hSq : 1 ≤ (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2 := by nlinarith only [hS1']
  set Ssq := (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2
  have hCr : 0 ≤ 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 := by positivity
  have hnum : ((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2) * (Pr * (1 + R)) ≤
      3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (v ^ 2 * OuterStrip.etaOf D P c n ^ 2 * Ssq) := by
    have e1 : 0 ≤ (Cq + Dδ) * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
    have h1 : ((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2) * (Pr * (1 + R)) ≤
        ((Cq + Dδ) * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * (Real.exp (9 * Cs) * (3 / 2)) :=
      mul_le_mul hq' (by nlinarith only [hPrle, hR3, hPr0, hR1, Real.exp_pos (9 * Cs)]) (by positivity) e1
    have h2 : 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * OuterStrip.etaOf D P c n ^ 2) ≤
        3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (v ^ 2 * OuterStrip.etaOf D P c n ^ 2 * Ssq) := by
      refine mul_le_mul_of_nonneg_left ?_ hCr
      have : Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * OuterStrip.etaOf D P c n ^ 2 ≤ v ^ 2 * OuterStrip.etaOf D P c n ^ 2 :=
        mul_le_mul_of_nonneg_right hv2 (sq_nonneg _)
      nlinarith only [this, hSq, mul_nonneg (sq_nonneg v) (sq_nonneg (OuterStrip.etaOf D P c n))]
    have h3 : 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * OuterStrip.etaOf D P c n ^ 2) =
        3 * Real.exp (9 * Cs) * (Cq + Dδ) * (n : ℝ) ^ (-(2 / 3) : ℝ) * OuterStrip.etaOf D P c n ^ 2 := by
      field_simp
    have h4 : ((Cq + Dδ) * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * (Real.exp (9 * Cs) * (3 / 2)) ≤
        3 * Real.exp (9 * Cs) * (Cq + Dδ) * (n : ℝ) ^ (-(2 / 3) : ℝ) * OuterStrip.etaOf D P c n ^ 2 := by
      have hq0 : 0 ≤ (Cq + Dδ) * OuterStrip.etaOf D P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * Real.exp (9 * Cs) := by positivity
      nlinarith only [hq0]
    linarith only [h1, h2, h3, h4]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hnum hG.le

theorem pi0_crude {Cs Cq Dδ Vl K : ℝ} (hCs : 0 ≤ Cs) (hCq : 0 ≤ Cq) (hDδ : 0 ≤ Dδ) (hVl : 0 < Vl) (_hK : 0 ≤ K) :
    ∀ (P : UpperParams) (c : ℝ) (n : ℕ), P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c →
      (∀ k : ℕ, 2 ≤ k →
        |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
      5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
        K * (c⁻¹ * Real.log c) →
      K * (c⁻¹ * Real.log c) ≤ 1 / 4 →
      2 ≤ n → n ≤ 2 * Nsplit P.toCutoffParams c →
      epsU P c n ^ 2 ≤ Cq * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) →
      (airyZero n - uSite P.toCutoffParams c n) ^ 2 ≤ Dδ * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) →
      Vl * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2 →
      0 < coshm1 P c n → 1 ≤ Nsplit P.toCutoffParams c →
      0 ≤ Pi0 P c n ∧
        Pi0 P c n ≤ 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n) := by
  intro P c n hν hc hdisp hAe hS5 hS1 hn2 hnN hq hδ hv hcosh hN1
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith only [hc]
  have hlam := lam_pos' hc0
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD : 0 ≤ Cs * lam c := by positivity
  obtain ⟨R, hPi, hR⟩ := pi0_factor P c hn2 hnN hD hN1 hdisp (by linarith only [hS5, hS1])
  obtain ⟨Pr, hPr⟩ : ∃ x : ℝ, x = ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := ⟨_, rfl⟩
  have hPr0 : 0 < Pr := by rw [hPr]; exact Finset.prod_pos fun k _ => by positivity
  have hRle : |R| ≤ 1 / 2 := hR.trans (by linarith only [hS5, hS1])
  have hR1 : 0 < 1 + R := by have := (abs_le.mp hRle).1; linarith only [this]
  have hR3 : 1 + R ≤ 3 / 2 := by have := (abs_le.mp hRle).2; linarith only [this]
  have hG : 0 < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have habs : |airyZero n| - |airyZero 1| = airyZero 1 - airyZero n := by
    rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1)]; ring
  have hηp : 0 < eta P c n := eta_pos_of hcosh
  -- the product
  have hAk : ∀ k : ℕ, epsU P c k ^ 2 ≤ Cs * lam c := fun k => by
    by_cases hk : 2 ≤ k
    · exact hAe k hk
    · have : epsU P c k = 0 := by
        have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
        simp only [epsU, h, ite_false]
      rw [this, zero_pow two_ne_zero]; positivity
  have hfar := far_airy_sum_le n 0 (2 * Nsplit P.toCutoffParams c) hn2 (f := fun k => epsU P c k ^ 2)
    (A := Cs * lam c) (fun k => sq_nonneg _) hAk
  have hfil : ((Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n).filter (fun k => ¬ (n ≤ k + 0 ∧ k ≤ n + 0)) =
      (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n := by
    refine filter_true_of_mem fun k hk => ?_
    have := (mem_erase.mp hk).1
    omega
  rw [hfil] at hfar
  -- `λ n^{2/3} ≤ 2`
  have hln : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    have h1 := lam_Npow_le P.toCutoffParams hν hc0 (n := Nsplit P.toCutoffParams c) le_rfl
    have hN0 : (0 : ℝ) ≤ Nsplit P.toCutoffParams c := Nat.cast_nonneg _
    have hnr : (n : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (Nsplit P.toCutoffParams c : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hn0r.le hnr (by norm_num)
    have h3 : (2 * (Nsplit P.toCutoffParams c : ℝ)) ^ (2 / 3 : ℝ) =
        (2 : ℝ) ^ (2 / 3 : ℝ) * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hN0
    have h4 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h5 : 0 ≤ lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) := by positivity
    calc lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ lam c * ((2 : ℝ) ^ (2 / 3 : ℝ) * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3.le) hlam.le
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ 2 * 1 := mul_le_mul h4 h1 h5 (by norm_num)
      _ = 2 := by ring
  have hln1 : lam c ≤ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    nlinarith only [hln, h1, hlam]
  have hsum : ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ 9 * Cs := by
    refine hfar.trans ?_
    have e1 : Cs * lam c / 3.24 * (6 * (n : ℝ) ^ (2 / 3 : ℝ) / (((0 : ℕ) : ℝ) + 1) +
        8 * (((0 : ℕ) : ℝ) + 1) ^ (-(1 / 3) : ℝ)) = Cs * (6 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) + 8 * lam c) / 3.24 := by
      simp only [Nat.cast_zero, zero_add, div_one, Real.one_rpow, mul_one]; ring
    rw [e1, div_le_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hln hCs, mul_le_mul_of_nonneg_left hln1 hCs, hCs]
  have hPrle : Pr ≤ Real.exp (9 * Cs) := by
    rw [hPr]
    calc ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2)
        ≤ ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          Real.exp (epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) :=
          Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => by linarith only [Real.add_one_le_exp (epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2)])
      _ = Real.exp (∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (9 * Cs) := Real.exp_le_exp.mpr hsum
  -- the main term
  have hch : coshm1 P c n = 2 * π ^ 2 * (eta P c n ^ 2 * (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2) := by
    have h1 : Real.cosh (2 * π * eta P c n) = 1 + coshm1 P c n := cosh_two_pi_eta hcosh
    have h2 := cosh_sub_one_eq hηp
    have h3 : (Real.cosh (2 * π * eta P c n) - 1) = coshm1 P c n := by linarith only [h1]
    rw [h3] at h2
    field_simp at h2 ⊢
    linarith only [h2]
  have hS1' : 1 ≤ Real.sinh (π * eta P c n) / (π * eta P c n) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact Real.self_le_sinh_iff.mpr (by positivity)
  obtain ⟨v, hvd⟩ : ∃ x : ℝ, x = 1 / airyAi' (airyZero n) ^ 2 := ⟨_, rfl⟩
  rw [← hvd] at hv ⊢
  have hvp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hT : v ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n =
      v ^ 2 * eta P c n ^ 2 * (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2 / (airyZero 1 - airyZero n) := by
    rw [hch, habs]; field_simp
  rw [hT]
  have hPiG : Pi0 P c n = (((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) *
      (Pr * (1 + R))) / (airyZero 1 - airyZero n) := by rw [hPi, hPr]
  refine ⟨by rw [hPiG]; positivity, ?_⟩
  rw [hPiG]
  have hq' : (airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2 ≤
      (Cq + Dδ) * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by nlinarith only [hq, hδ]
  have hs2 : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le]; norm_num
  have hv2 : Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ v ^ 2 := by
    rw [hs2, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hv 2
  have hSq : 1 ≤ (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2 := by nlinarith only [hS1']
  set Ssq := (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2
  have hCr : 0 ≤ 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 := by positivity
  have hnum : ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) * (Pr * (1 + R)) ≤
      3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (v ^ 2 * eta P c n ^ 2 * Ssq) := by
    have e1 : 0 ≤ (Cq + Dδ) * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
    have h1 : ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) * (Pr * (1 + R)) ≤
        ((Cq + Dδ) * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * (Real.exp (9 * Cs) * (3 / 2)) :=
      mul_le_mul hq' (by nlinarith only [hPrle, hR3, hPr0, hR1, Real.exp_pos (9 * Cs)]) (by positivity) e1
    have h2 : 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * eta P c n ^ 2) ≤
        3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (v ^ 2 * eta P c n ^ 2 * Ssq) := by
      refine mul_le_mul_of_nonneg_left ?_ hCr
      have : Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * eta P c n ^ 2 ≤ v ^ 2 * eta P c n ^ 2 := 
        mul_le_mul_of_nonneg_right hv2 (sq_nonneg _)
      nlinarith only [this, hSq, mul_nonneg (sq_nonneg v) (sq_nonneg (eta P c n))]
    have h3 : 3 * Real.exp (9 * Cs) * (Cq + Dδ) / Vl ^ 2 * (Vl ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * eta P c n ^ 2) =
        3 * Real.exp (9 * Cs) * (Cq + Dδ) * (n : ℝ) ^ (-(2 / 3) : ℝ) * eta P c n ^ 2 := by
      field_simp
    have h4 : ((Cq + Dδ) * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * (Real.exp (9 * Cs) * (3 / 2)) ≤
        3 * Real.exp (9 * Cs) * (Cq + Dδ) * (n : ℝ) ^ (-(2 / 3) : ℝ) * eta P c n ^ 2 := by
      have hq0 : 0 ≤ (Cq + Dδ) * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) * Real.exp (9 * Cs) := by positivity
      nlinarith only [hq0]
    linarith only [h1, h2, h3, h4]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hnum hG.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_crude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_crude

/-- From `0 ≤ Π ≤ C_r T`, `T ≥ 0`: `|Π - T| ≤ (C_r + 1) T`. -/
lemma abs_sub_le_of_crude {Pi T Cr : ℝ} (h0 : 0 ≤ Pi) (hT : 0 ≤ T) (h : Pi ≤ Cr * T) : |Pi - T| ≤ (Cr + 1) * T := by
  rw [abs_le]; constructor <;> nlinarith only [h0, hT, h]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
