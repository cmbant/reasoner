module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellHighComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellLow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5LogS

/-!
# FIVE-U package E8, part 96: the cell estimate for `N < n ≤ 2N - 1` (step C5.3 (3), plumbing)

`cell_high`: as `cell_low` for a cell `N < n`, `n + 1 ≤ 2N`, with the weight `v` (`|v_k - ε_k²| ≤ C_h ε t'_k²` for `k > N`, `≤ C_θ ε t'_k²` for
`N < 2k`), the lower height bound `g ≤ η_n²`, and the additive `δ_n²` of `Q_n = δ_n² + ε_n²`.  The centre mismatch `v_n ≠ ε_n²` costs
`2π |√(v_n/σ²) - √(ε_n²/σ²)| ≤ 2π C_h ε / g` (`logS_lip`).  Result:
`|Π_n(0) - T_n| ≤ 2 (A (n^{-2} + λ n^{-1/3} + ε) + A_2/(2N - n + 1) + B C_θ ε/(n - N + 1)) T_n`, provided the bracket is `≤ 1`.
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Comb

lemma sqrt_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
  have hsb := Real.sqrt_pos.mpr hb
  have hsa := Real.sqrt_nonneg a
  rw [le_div_iff₀ hsb]
  have h1 : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    have := Real.sq_sqrt ha; have := Real.sq_sqrt hb.le; nlinarith only [this, ‹Real.sqrt a ^ 2 = a›]
  have h2 : |Real.sqrt a - Real.sqrt b| * Real.sqrt b ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
    mul_le_mul_of_nonneg_left (by linarith only [hsa]) (abs_nonneg _)
  calc _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := h2
    _ = |a - b| := by rw [← abs_of_pos (by linarith only [hsa, hsb] : 0 < Real.sqrt a + Real.sqrt b), ← abs_mul, h1]

set_option maxHeartbeats 1000000 in
theorem cell_highOf (D : OuterStrip.UpperDatum) {C0 Ch Cs CT Ca K Kn g : ℝ} {na : ℕ}
    (hC0 : 400000 ≤ C0) (hCh : 0 ≤ Ch)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) (hKn : 0 ≤ Kn) (hg : 0 < g) :
    ∃ n1 A A2 B : ℝ, 0 ≤ A ∧ 0 ≤ A2 ∧ 0 ≤ B ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 v v1 v2 : ℝ → ℝ) (n : ℕ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSiteOf D.toOuterTipDatum P.toCutoffParams c k) →
        WeightHyp v v1 v2 C0 →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Ch * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Cθ * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          epsUOf D P c k = t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
            (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        lam c ^ 2 ≤ K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 → Ch * (c⁻¹ * Real.log c) ≤ 1 / 2 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → Nsplit P.toCutoffParams c < n → n + 1 ≤ 2 * Nsplit P.toCutoffParams c →
        1 / (n : ℝ) ≤ Kn * (c⁻¹ * Real.log c) →
        0 < OuterStrip.coshm1Of D P c n → OuterStrip.etaOf D P c n < 1 / 4 → g ≤ OuterStrip.etaOf D P c n ^ 2 →
        0 < xj1Of D.toOuterStripDatum P.toCutoffParams c n →
        |deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / xj1Of D.toOuterStripDatum P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          A2 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) ≤ 1 →
        |Pi0Of D P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            OuterStrip.coshm1Of D P c n| ≤
          2 * (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            A2 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1)) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            OuterStrip.coshm1Of D P c n) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hpi := Real.pi_pos
  have hC00 : 0 ≤ C0 := by linarith only [hC0]
  obtain ⟨Cc, n1c, hCc, hcomb⟩ := comb_cell_high (C0 := C0) (c0 := 1) hC0 le_rfl
  obtain ⟨Kδ, hKδ⟩ : ∃ x : ℝ, x = 64 * Cs ^ 2 / kappaComb ^ 2 * (25 / (9 * g)) := ⟨_, rfl⟩
  have hKδ0 : 0 ≤ Kδ := by rw [hKδ]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (4 + 16 * π) * (2 * C0 * Real.exp C0 + CT) + 4 * Ca := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (4 + 16 * π) * (24 * Cs / kappaComb) + 11 * Cs := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 4 * K + Cc * Kn + 8 * Cc * Real.exp (2 * C0) * Ch + 12 * Kn +
    2 * π * Ch / g + 2 * Kδ * K := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  refine ⟨max (max n1c (8 / 3 * C0 * Real.exp C0 + 4)) (na : ℝ), max α (max β γ), 4 + 10 * Cs,
    16 * Cc * Real.exp (2 * C0), le_trans hα0 (le_max_left _ _), by positivity, by positivity, ?_⟩
  intro P c Cθ t t1 t2 t3 v v1 v2 n hCθ hν hc hS hnode hV hvh hvt hxd hdisp hAe hS5 hlam2 hS1 hChe hinv hn
    hNn hnN hKn' hcosh hη4 hηg hxj hq hΛ
  have hc0 : 0 < c := by linarith only [hc]
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1c, hn8⟩, hnna⟩ := hn
  have hn4 : (4 : ℝ) ≤ n := by
    have : 0 ≤ 8 / 3 * C0 * Real.exp C0 := by positivity
    linarith only [hn8, this]
  have hn0r : (0 : ℝ) < n := by linarith only [hn4]
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hnaN : na ≤ n := by exact_mod_cast hnna
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hNnr : (Nsplit P.toCutoffParams c : ℝ) + 1 ≤ n := by exact_mod_cast hNn
  have hnNr : (n : ℝ) + 1 ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
  have hj0 : (0 : ℝ) < 2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnNr]
  have hnN0 : (0 : ℝ) < (n : ℝ) - Nsplit P.toCutoffParams c := by linarith only [hNnr]
  have hnN1 : (0 : ℝ) < (n : ℝ) - Nsplit P.toCutoffParams c + 1 := by linarith only [hnN0]
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = kappaComb * airySite1 n := ⟨_, rfl⟩
  have hs1 := airySite1_lower (t := (n : ℝ)) (by linarith only [hn4])
  have hs3 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hσ : 0 < σ := by
    rw [hσdef]; exact mul_pos hκ (lt_of_lt_of_le (by positivity) hs1)
  have hp : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := rpow_neg_two_eq hn0r
  have hp0 : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hln : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    have h1 := lam_Npow_le P.toCutoffParams hν hc0 (n := Nsplit P.toCutoffParams c) le_rfl
    have hN0 : (0 : ℝ) ≤ Nsplit P.toCutoffParams c := Nat.cast_nonneg _
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (Nsplit P.toCutoffParams c : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hn0r.le (by linarith only [hnNr]) (by norm_num)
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
  obtain ⟨Ax, hAx⟩ : ∃ x : ℝ, x = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ay, hAy⟩ : ∃ x : ℝ, x = CT * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Az, hAz⟩ : ∃ x : ℝ, x = Ca * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ar, hAr⟩ : ∃ x : ℝ, x = 2 * (K * (c⁻¹ * Real.log c)) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x : ℝ, x = 1 := ⟨_, rfl⟩
  obtain ⟨Jh, hJh⟩ : ∃ x : ℝ, x = 4 * Real.exp (2 * C0) * Ch * (c⁻¹ * Real.log c) := ⟨_, rfl⟩
  obtain ⟨Jt, hJt⟩ : ∃ x : ℝ, x = 4 * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) := ⟨_, rfl⟩
  obtain ⟨dW, hdW⟩ : ∃ x : ℝ, x = Ch * (c⁻¹ * Real.log c) / g := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ x : ℝ, x = Cc * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) +
      12 * Wb / n + 4 * Wb / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
      11 * (Cs * lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      5 * (Cs * lam c) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
      2 * π * dW := ⟨_, rfl⟩
  have hAx0 : 0 ≤ Ax := by rw [hAx]; positivity
  have hAy0 : 0 ≤ Ay := by rw [hAy]; positivity
  have hAz0 : 0 ≤ Az := by rw [hAz]; positivity
  have hAr0 : 0 ≤ Ar := by rw [hAr]; positivity
  have hWb1 : Wb = 1 := hWb
  have hJh0 : 0 ≤ Jh := by rw [hJh]; positivity
  have hJt0 : 0 ≤ Jt := by rw [hJt]; positivity
  have hdW0 : 0 ≤ dW := by rw [hdW]; positivity
  have hEc0 : 0 ≤ Ec := by rw [hEc, hWb1]; positivity
  have hKn1 : 1 / (n : ℝ) ≤ Kn * (c⁻¹ * Real.log c) := hKn'
  have hJt' : 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c) ≤
      4 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
    rw [div_le_div_iff₀ hnN0 hnN1]
    nlinarith only [hJt0, hNnr]
  have h1n : Wb / n = 1 / (n : ℝ) := by rw [hWb1]
  have hsum : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤
      α * (n : ℝ) ^ (-2 : ℝ) + β * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) + (γ - 2 * Kδ * K) * (c⁻¹ * Real.log c) +
        (4 + 10 * Cs) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        16 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
    have e1 : Cc * (Wb / n) ≤ Cc * (Kn * (c⁻¹ * Real.log c)) := by
      rw [h1n]; exact mul_le_mul_of_nonneg_left hKn1 hCc
    have e2 : 12 * Wb / n ≤ 12 * (Kn * (c⁻¹ * Real.log c)) := by
      have : 12 * Wb / n = 12 * (Wb / n) := by ring
      rw [this, h1n]; linarith only [hKn1]
    have e3 : 4 * Wb / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) = 4 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := by
      rw [hWb1]; ring
    have e4 : 5 * (Cs * lam c) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) ≤
        10 * Cs / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := by
      refine div_le_div_of_nonneg_right ?_ hj0.le
      nlinarith only [hln, hCs]
    have e5 : Cc * (2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) ≤
        16 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
      have := mul_le_mul_of_nonneg_left hJt' hCc
      refine this.trans (le_of_eq ?_)
      rw [hJt]; ring
    have e6 : Cc * (2 * Jh) = 8 * Cc * Real.exp (2 * C0) * Ch * (c⁻¹ * Real.log c) := by rw [hJh]; ring
    have e7 : 2 * π * dW = 2 * π * Ch / g * (c⁻¹ * Real.log c) := by rw [hdW]; ring
    have e8 : (4 + 10 * Cs) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) =
        4 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) + 10 * Cs / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := by ring
    have e9 : Cc * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) =
        Cc * (Wb / n) + Cc * (2 * Jh) + Cc * (2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) := by ring
    rw [hEc, e9, hAx, hAy, hAz, hAr, hα, hβ]
    have e10 : γ - 2 * Kδ * K = 4 * K + Cc * Kn + 8 * Cc * Real.exp (2 * C0) * Ch + 12 * Kn + 2 * π * Ch / g := by
      rw [hγ]; ring
    rw [e10]
    linarith only [e1, e2, e3, e4, e5, e6, e7, e8]
  have hle : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar + 3 / 2 * Kδ * K * (c⁻¹ * Real.log c) ≤
      max α (max β γ) * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        (4 + 10 * Cs) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        16 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
    have h1 : α ≤ max α (max β γ) := le_max_left _ _
    have h2 : β ≤ max α (max β γ) := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : γ ≤ max α (max β γ) := (le_max_right _ _).trans (le_max_right _ _)
    have q1 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    have hKK : 0 ≤ Kδ * K * (c⁻¹ * Real.log c) := by positivity
    nlinarith only [hsum, mul_le_mul_of_nonneg_right h1 hp0.le, mul_le_mul_of_nonneg_right h2 q1,
      mul_le_mul_of_nonneg_right h3 hε0, hKK]
  have hΛ1 : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤ 1 := by
    have hKK : 0 ≤ Kδ * K * (c⁻¹ * Real.log c) := by positivity
    linarith only [hle, hΛ, hKK]
  have h16 : 0 ≤ 16 * π * (Ax + Ay) := by positivity
  have hxy : 4 * (Ax + Ay) ≤ 1 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAx4 : Ax ≤ 1 / 4 := by linarith only [hxy, hAy0]
  have hAy4 : Ay ≤ 1 / 4 := by linarith only [hxy, hAx0]
  have hAz4 : Az ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAr2 : Ar ≤ 1 / 2 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hA8 : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hn8, hn4, show 0 ≤ 8 / 3 * C0 * Real.exp C0 by positivity]
  have hrel := t1_rel_airyOf D.toOuterTipDatum hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
    (n := n) (by omega) hnN hA8
  have hAxe : Ax = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 / (n : ℝ) ^ 2 := by rw [hAx, hp]; ring
  have ht : |t1 (n : ℝ) - σ| ≤ Ax * σ := by rw [hAxe, hσdef]; exact hrel
  have hT1 : ∀ k : ℕ, n ≤ 2 * k → k ≤ n + n / 3 →
      t1 (k : ℝ) ^ 2 ≤ 4 * Real.exp (2 * C0) * σ ^ 2 := fun k hk1 hk2 => by
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk2' : (k : ℝ) ≤ n + n / 3 := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : (k : ℝ) ≤ n + ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith only [this, h4]
    have hk1' : (n : ℝ) - n / 2 ≤ k := by
      have : (n : ℝ) ≤ 2 * k := by exact_mod_cast hk1
      linarith only [this]
    refine t1_sq_le hS (by linarith only [hn4]) ?_ hσ (by linarith only [hAx4]) ht
    rw [abs_le]; constructor <;> linarith only [hk1', hk2', hn0r]
  have hJ1 : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ 2 * Nsplit P.toCutoffParams c → k ≤ n + n / 3 →
      |epsUOf D P c k ^ 2 - v (k : ℝ)| ≤ Jh * (kappaComb * airySite1 n) ^ 2 := fun k hk1 hk2 hk3 => by
    rw [← hσdef, abs_sub_comm]
    have h1 := hvh k hk1 hk2
    have h2 := hT1 k (by omega) hk3
    calc |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ _ := h1
      _ ≤ Ch * (c⁻¹ * Real.log c) * (4 * Real.exp (2 * C0) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Jh * σ ^ 2 := by rw [hJh]; ring
  have hJ2 : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c → n - n / 3 ≤ k →
      |epsUOf D P c k ^ 2 - v (k : ℝ)| ≤ (Jh + Jt) * (kappaComb * airySite1 n) ^ 2 := fun k hk1 hk2 hk3 => by
    rw [← hσdef, abs_sub_comm]
    have h1 := hvt k hk1 (by omega)
    have h2 := hT1 k (by omega) (by omega)
    calc |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ _ := h1
      _ ≤ Cθ * (c⁻¹ * Real.log c) * (4 * Real.exp (2 * C0) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Jt * σ ^ 2 := by rw [hJt]; ring
      _ ≤ (Jh + Jt) * σ ^ 2 := by nlinarith only [hJh0, sq_nonneg σ]
  have hAk : ∀ k : ℕ, epsUOf D P c k ^ 2 ≤ Cs * lam c := fun k => by
    by_cases hk : 2 ≤ k
    · exact hAe k hk
    · have : epsUOf D P c k = 0 := by
        have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
        simp only [epsUOf, h, ite_false]
      rw [this, zero_pow two_ne_zero]; positivity
  have hq1 : |deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / xj1Of D.toOuterStripDatum P.toCutoffParams c n - 1| ≤ Ay * 1 := by
    rw [hAy, mul_one]; exact hq
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n /
      xj1Of D.toOuterStripDatum P.toCutoffParams c n := ⟨_, rfl⟩
  rw [← hqd] at hq1
  have hq34 : 3 / 4 ≤ q := by have := (abs_le.mp hq1).1; linarith only [this, hAy4]
  have hq54 : q ≤ 5 / 4 := by have := (abs_le.mp hq1).2; linarith only [this, hAy4]
  have hqp : 0 < q := by linarith only [hq34]
  have hηp : 0 < OuterStrip.etaOf D P c n := etaOf_pos_of hcosh
  have hη1 : OuterStrip.etaOf D P c n ≤ 1 := by linarith only [hη4]
  have hε : epsUOf D P c n = OuterStrip.etaOf D P c n * (t1 (n : ℝ) / q) := by
    rw [hxd n (by omega) (by omega)]
    have : deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n = q * xj1Of D.toOuterStripDatum P.toCutoffParams c n := by
      rw [hqd]; field_simp
    rw [this]; field_simp
  have hQ : epsUOf D P c n ^ 2 = OuterStrip.etaOf D P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) := by rw [hε]; ring
  have hz : |1 / airyAi' (airyZero n) ^ 2 - σ| ≤ Az * σ := by
    have := hinv n hnaN
    rw [hAz, hσdef]; exact this
  have hvp : 0 < 1 / airyAi' (airyZero n) ^ 2 := by
    have := (abs_le.mp hz).1
    nlinarith only [this, hAz4, hσ]
  have hrho := rho_alg (t := t1 (n : ℝ)) (v := 1 / airyAi' (airyZero n) ^ 2) (σ := σ) (q := q)
    (x := Ax) (y := Ay) (z := Az) hσ ht hq1 hz (by linarith only [hAx4]) (by linarith only [hAy4])
    (by linarith only [hAz4])
  have hu := hrho.2 hxy
  have hu3 : t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 ≤ 3 := by
    have := (abs_le.mp hu).2; linarith only [this, hxy]
  have ht34 : 3 / 4 * σ ≤ t1 (n : ℝ) := by
    have := (abs_le.mp ht).1; nlinarith only [this, hAx4, hσ]
  have ht54 : t1 (n : ℝ) ≤ 5 / 4 * σ := by
    have := (abs_le.mp ht).2; nlinarith only [this, hAx4, hσ]
  have hu9 : 9 / 25 ≤ t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 := by
    have h1 : 3 / 5 ≤ t1 (n : ℝ) / (σ * q) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [ht34, hq54, hσ, mul_le_mul_of_nonneg_left hq54 hσ.le]
    have h2 : t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 = (t1 (n : ℝ) / (σ * q)) ^ 2 := by field_simp
    rw [h2]; nlinarith only [h1]
  have hwn : epsUOf D P c n ^ 2 / σ ^ 2 = OuterStrip.etaOf D P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) := by
    rw [hQ]; ring
  have hWq9 : 9 / 25 * OuterStrip.etaOf D P c n ^ 2 ≤ epsUOf D P c n ^ 2 / σ ^ 2 := by
    rw [hwn]; nlinarith only [hu9, sq_nonneg (OuterStrip.etaOf D P c n)]
  have hWq3 : epsUOf D P c n ^ 2 / σ ^ 2 ≤ 3 * OuterStrip.etaOf D P c n ^ 2 := by
    rw [hwn]; nlinarith only [hu3, sq_nonneg (OuterStrip.etaOf D P c n)]
  have hη16 : OuterStrip.etaOf D P c n ^ 2 ≤ 1 / 16 := by nlinarith only [hη4, hηp]
  have hη4g : 4 * g ≤ OuterStrip.etaOf D P c n := by nlinarith only [hηg, hη4, hηp]
  have hvn := hvh n hNn (by omega)
  have ht1sq : t1 (n : ℝ) ^ 2 ≤ 25 / 16 * σ ^ 2 := by
    have h0 : 0 ≤ t1 (n : ℝ) := by linarith only [ht34, hσ]
    nlinarith only [ht54, h0, hσ]
  have hdWv : |v (n : ℝ) / σ ^ 2 - epsUOf D P c n ^ 2 / σ ^ 2| ≤ 25 / 16 * (Ch * (c⁻¹ * Real.log c)) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < σ ^ 2), div_le_iff₀ (by positivity)]
    rw [abs_sub_comm]
    calc |epsUOf D P c n ^ 2 - v (n : ℝ)| ≤ Ch * (c⁻¹ * Real.log c) * t1 (n : ℝ) ^ 2 := by
          rw [abs_sub_comm]; exact hvn
      _ ≤ Ch * (c⁻¹ * Real.log c) * (25 / 16 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left ht1sq (by positivity)
      _ = _ := by ring
  have hWv0 : 0 < v (n : ℝ) / σ ^ 2 := by
    have := hV.pos (n : ℝ) (by linarith only [hn4]); positivity
  have hWq0 : 0 < epsUOf D P c n ^ 2 / σ ^ 2 := by
    have := hWq9; nlinarith only [this, hηp, sq_nonneg (OuterStrip.etaOf D P c n), mul_pos hηp hηp]
  have hW3 : v (n : ℝ) / (kappaComb * airySite1 n) ^ 2 ≤ Wb := by
    rw [← hσdef, hWb1]
    have := (abs_le.mp hdWv).2
    nlinarith only [this, hWq3, hη16, hChe]
  have hsq := sqrt_sub_le hWv0.le hWq0
  have hsqW : 3 / 5 * OuterStrip.etaOf D P c n ≤ Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [hWq9, hηp]
  have hdWb : |Real.sqrt (v (n : ℝ) / σ ^ 2) - Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)| ≤ dW := by
    refine hsq.trans ?_
    rw [hdW, div_le_div_iff₀ (by linarith only [hsqW, hηp, hη4g, hg]) hg]
    have h1 := hdWv
    have hc2 : 0 ≤ Ch * (c⁻¹ * Real.log c) := by positivity
    have h2 : 2 * g ≤ Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2) := by linarith only [hsqW, hη4g, hg]
    calc |v (n : ℝ) / σ ^ 2 - epsUOf D P c n ^ 2 / σ ^ 2| * g ≤
          (25 / 16 * (Ch * (c⁻¹ * Real.log c))) * g :=
            mul_le_mul_of_nonneg_right h1 hg.le
      _ ≤ Ch * (c⁻¹ * Real.log c) * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2) := by
          nlinarith only [h2, hc2, hg]
  have hlogS := logS_lip (a := Real.sqrt (v (n : ℝ) / σ ^ 2)) (b := Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2))
    (Real.sqrt_pos.mpr hWv0) (Real.sqrt_pos.mpr hWq0)
  have hD : 0 ≤ Cs * lam c := by positivity
  have hSle := hS5.trans hS1
  obtain ⟨R, hPi, hR⟩ := pi0_factorOf D P c (n := n) (by omega) (by omega) hD hN1 hdisp hSle
  obtain ⟨Pr, hPr⟩ : ∃ x : ℝ, x = ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := ⟨_, rfl⟩
  have hPr0 : 0 < Pr := by
    rw [hPr]; exact Finset.prod_pos fun k _ => by positivity
  have hRle : |R| ≤ Ar := hR.trans (by rw [hAr]; linarith only [hS5])
  have hG : 0 < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have hlogPr : Real.log Pr = ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      Real.log (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
    rw [hPr]; exact Real.log_prod fun k _ => by positivity
  have hc' := hcomb v v1 v2 (epsUOf D P c) hV n (Nsplit P.toCutoffParams c) Wb Jh Jt (Cs * lam c) hn1c hNn hnN
    hJh0 hJt0 hW3 hWb.le hJ1 hJ2 hAk
  rw [← hσdef] at hc'
  have hProd : |Real.log Pr - 2 * Real.log (Real.sinh (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)) /
      (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)))| ≤ Ec := by
    rw [hlogPr]
    have h1 : |∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
        Real.log (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) -
        2 * Real.log (Real.sinh (π * Real.sqrt (v (n : ℝ) / σ ^ 2)) / (π * Real.sqrt (v (n : ℝ) / σ ^ 2)))| ≤
        Cc * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) +
      12 * Wb / n + 4 * Wb / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
      11 * (Cs * lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      5 * (Cs * lam c) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := hc'
    have h2 : |Real.log (Real.sinh (π * Real.sqrt (v (n : ℝ) / σ ^ 2)) / (π * Real.sqrt (v (n : ℝ) / σ ^ 2))) -
        Real.log (Real.sinh (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)) /
          (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)))| ≤ π * dW :=
      hlogS.trans (mul_le_mul_of_nonneg_left hdWb hpi.le)
    rw [hEc]
    set Lv := Real.log (Real.sinh (π * Real.sqrt (v (n : ℝ) / σ ^ 2)) / (π * Real.sqrt (v (n : ℝ) / σ ^ 2)))
    set Lq := Real.log (Real.sinh (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)) /
          (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)))
    set Ssum := ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
        Real.log (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨Pi', hPi'd⟩ : ∃ x : ℝ, x = epsUOf D P c n ^ 2 * (Pr * (1 + R)) / (airyZero 1 - airyZero n) := ⟨_, rfl⟩
  have hslot := cell_slot (Pi := Pi') (Q := epsUOf D P c n ^ 2) (Prod := Pr) (R := R)
    (G := airyZero 1 - airyZero n) (v := 1 / airyAi' (airyZero n) ^ 2) (η := OuterStrip.etaOf D P c n)
    (t := t1 (n : ℝ)) (q := q) (σ := σ) (x := Ax) (y := Ay) (z := Az)
    (W := epsUOf D P c n ^ 2 / σ ^ 2) (Ec := Ec) (r := Ar) (Ax := Ax) (Ay := Ay) (Az := Az) (Ar := Ar)
    (AE := Ec) hG hvp hηp hη1 hσ hPi'd hPr0 hQ ht hq1 hz rfl hProd hRle le_rfl le_rfl le_rfl le_rfl le_rfl hΛ1
  have hch : OuterStrip.coshm1Of D P c n =
      2 * π ^ 2 * (OuterStrip.etaOf D P c n ^ 2 * (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2) := by
    have h1 : Real.cosh (2 * π * OuterStrip.etaOf D P c n) = 1 + OuterStrip.coshm1Of D P c n := cosh_two_pi_eta hcosh
    have h2 := cosh_sub_one_eq hηp
    have h3 : (Real.cosh (2 * π * OuterStrip.etaOf D P c n) - 1) = OuterStrip.coshm1Of D P c n := by linarith only [h1]
    rw [h3] at h2
    field_simp at h2 ⊢
    linarith only [h2]
  have habs : |airyZero n| - |airyZero 1| = airyZero 1 - airyZero n := by
    rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1)]; ring
  obtain ⟨Tm, hTm⟩ : ∃ x : ℝ, x = (1 / airyAi' (airyZero n) ^ 2) ^ 2 * OuterStrip.etaOf D P c n ^ 2 *
      (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2 / (airyZero 1 - airyZero n) := ⟨_, rfl⟩
  have hT : (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * OuterStrip.coshm1Of D P c n = Tm := by
    rw [hch, habs, hTm]; field_simp
  have hT0 : 0 ≤ Tm := by rw [hTm]; positivity
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = Pr * (1 + R) / (airyZero 1 - airyZero n) := ⟨_, rfl⟩
  have hR1 : 0 < 1 + R := by have := (abs_le.mp hRle).1; linarith only [this, hAr2]
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hPiX : Pi' = epsUOf D P c n ^ 2 * X := by rw [hPi'd, hX]; ring
  have hPi0X : Pi0Of D P c n = (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 * X + Pi' := by
    rw [hPi, hPi'd, hX, hPr]; ring
  have hδ2 : (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 ≤ Kδ * lam c ^ 2 * epsUOf D P c n ^ 2 := by
    have hd := hdisp n (by omega)
    have h1 : (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 ≤ (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 :=
      sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
    have hs2 : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le]; norm_num
    have hs31 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn4]) (by norm_num)
    have hσl : kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 ≤ σ := by
      rw [hσdef]; have := mul_le_mul_of_nonneg_left hs1 hκ.le; linarith only [this]
    have hs3σ : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 ≤ 64 * σ ^ 2 / kappaComb ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 ≤ σ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hσl 2
      nlinarith only [h2]
    have hs3p : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 ≤
        ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by
      have : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hs31, hs3]
      nlinarith only [this, sq_nonneg ((n : ℝ) ^ (-(1 / 3) : ℝ))]
    have h3 : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 ≤
        (Cs * lam c) ^ 2 * (64 * σ ^ 2 / kappaComb ^ 2) := by
      have e : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 =
          (Cs * lam c) ^ 2 * (((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2) := by
        rw [hs2]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (hs3p.trans hs3σ) (by positivity)
    have hσ2 : σ ^ 2 ≤ 25 * epsUOf D P c n ^ 2 / (9 * g) := by
      have h1 : 9 / 25 * OuterStrip.etaOf D P c n ^ 2 * σ ^ 2 ≤ epsUOf D P c n ^ 2 :=
        (le_div_iff₀ (by positivity : 0 < σ ^ 2)).mp hWq9
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h1, hηg, sq_nonneg σ]
    calc (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 ≤ (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := h1
      _ ≤ (Cs * lam c) ^ 2 * (64 * σ ^ 2 / kappaComb ^ 2) := h3
      _ = 64 * Cs ^ 2 * lam c ^ 2 / kappaComb ^ 2 * σ ^ 2 := by ring
      _ ≤ 64 * Cs ^ 2 * lam c ^ 2 / kappaComb ^ 2 * (25 * epsUOf D P c n ^ 2 / (9 * g)) :=
          mul_le_mul_of_nonneg_left hσ2 (by positivity)
      _ = Kδ * lam c ^ 2 * epsUOf D P c n ^ 2 := by rw [hKδ]; ring
  have hslot' : |Pi' - Tm| ≤ 2 * (4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar) * Tm := by
    rw [hTm]; exact hslot
  have hΛ0 : 0 ≤ 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar := by positivity
  have hPi'3 : Pi' ≤ 3 * Tm := by
    have h1 := (abs_le.mp hslot').2
    nlinarith only [h1, hΛ1, hT0]
  have hdX : (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 * X ≤ Kδ * lam c ^ 2 * Pi' := by
    rw [hPiX]
    calc _ ≤ (Kδ * lam c ^ 2 * epsUOf D P c n ^ 2) * X := mul_le_mul_of_nonneg_right hδ2 hX0
      _ = _ := by ring
  have hPi'0 : 0 ≤ Pi' := by rw [hPiX]; positivity
  have hdX2 : Kδ * lam c ^ 2 * Pi' ≤ 3 * Kδ * (K * (c⁻¹ * Real.log c)) * Tm := by
    have h1 : Kδ * lam c ^ 2 * Pi' ≤ Kδ * (K * (c⁻¹ * Real.log c)) * Pi' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam2 hKδ0) hPi'0
    have h2 : Kδ * (K * (c⁻¹ * Real.log c)) * Pi' ≤ Kδ * (K * (c⁻¹ * Real.log c)) * (3 * Tm) :=
      mul_le_mul_of_nonneg_left hPi'3 (by positivity)
    linarith only [h1, h2]
  rw [hT, hPi0X]
  have hLT := mul_le_mul_of_nonneg_right hle hT0
  have hab := abs_le.mp hslot'
  have hX1 : 0 ≤ (airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 * X := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [hab.1, hab.2, hdX, hdX2, hLT, hX1]

set_option maxHeartbeats 1000000 in
theorem cell_high {C0 Ch Cs CT Ca K Kn g : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (hCh : 0 ≤ Ch)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) (hKn : 0 ≤ Kn) (hg : 0 < g) :
    ∃ n1 A A2 B : ℝ, 0 ≤ A ∧ 0 ≤ A2 ∧ 0 ≤ B ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 v v1 v2 : ℝ → ℝ) (n : ℕ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSite P.toCutoffParams c k) →
        WeightHyp v v1 v2 C0 →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsU P c k ^ 2| ≤ Ch * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ 2 * Nsplit P.toCutoffParams c →
          |v (k : ℝ) - epsU P c k ^ 2| ≤ Cθ * (c⁻¹ * Real.log c) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          epsU P c k = t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) *
            (eta P c k * xj1 P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        lam c ^ 2 ≤ K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 → Ch * (c⁻¹ * Real.log c) ≤ 1 / 2 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → Nsplit P.toCutoffParams c < n → n + 1 ≤ 2 * Nsplit P.toCutoffParams c →
        1 / (n : ℝ) ≤ Kn * (c⁻¹ * Real.log c) →
        0 < coshm1 P c n → eta P c n < 1 / 4 → g ≤ eta P c n ^ 2 →
        0 < xj1 P.toCutoffParams c n →
        |deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          A2 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) ≤ 1 →
        |Pi0 P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            coshm1 P c n| ≤
          2 * (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            A2 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1)) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            coshm1 P c n) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hpi := Real.pi_pos
  have hC00 : 0 ≤ C0 := by linarith only [hC0]
  obtain ⟨Cc, n1c, hCc, hcomb⟩ := comb_cell_high (C0 := C0) (c0 := 1) hC0 le_rfl
  -- the constants
  obtain ⟨Kδ, hKδ⟩ : ∃ x : ℝ, x = 64 * Cs ^ 2 / kappaComb ^ 2 * (25 / (9 * g)) := ⟨_, rfl⟩
  have hKδ0 : 0 ≤ Kδ := by rw [hKδ]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (4 + 16 * π) * (2 * C0 * Real.exp C0 + CT) + 4 * Ca := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (4 + 16 * π) * (24 * Cs / kappaComb) + 11 * Cs := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 4 * K + Cc * Kn + 8 * Cc * Real.exp (2 * C0) * Ch + 12 * Kn +
    2 * π * Ch / g + 2 * Kδ * K := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  refine ⟨max (max n1c (8 / 3 * C0 * Real.exp C0 + 4)) (na : ℝ), max α (max β γ), 4 + 10 * Cs,
    16 * Cc * Real.exp (2 * C0), le_trans hα0 (le_max_left _ _), by positivity, by positivity, ?_⟩
  intro P c Cθ t t1 t2 t3 v v1 v2 n hCθ hν hc hS hnode hV hvh hvt hxd hdisp hAe hS5 hlam2 hS1 hChe hinv hn
    hNn hnN hKn' hcosh hη4 hηg hxj hq hΛ
  have hc0 : 0 < c := by linarith only [hc]
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1c, hn8⟩, hnna⟩ := hn
  have hn4 : (4 : ℝ) ≤ n := by
    have : 0 ≤ 8 / 3 * C0 * Real.exp C0 := by positivity
    linarith only [hn8, this]
  have hn0r : (0 : ℝ) < n := by linarith only [hn4]
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hnaN : na ≤ n := by exact_mod_cast hnna
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hNnr : (Nsplit P.toCutoffParams c : ℝ) + 1 ≤ n := by exact_mod_cast hNn
  have hnNr : (n : ℝ) + 1 ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
  have hj0 : (0 : ℝ) < 2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnNr]
  have hnN0 : (0 : ℝ) < (n : ℝ) - Nsplit P.toCutoffParams c := by linarith only [hNnr]
  have hnN1 : (0 : ℝ) < (n : ℝ) - Nsplit P.toCutoffParams c + 1 := by linarith only [hnN0]
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = kappaComb * airySite1 n := ⟨_, rfl⟩
  have hs1 := airySite1_lower (t := (n : ℝ)) (by linarith only [hn4])
  have hs3 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hσ : 0 < σ := by
    rw [hσdef]; exact mul_pos hκ (lt_of_lt_of_le (by positivity) hs1)
  have hp : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := rpow_neg_two_eq hn0r
  have hp0 : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0r _
  -- `λ n^{2/3} ≤ 2`
  have hln : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    have h1 := lam_Npow_le P.toCutoffParams hν hc0 (n := Nsplit P.toCutoffParams c) le_rfl
    have hN0 : (0 : ℝ) ≤ Nsplit P.toCutoffParams c := Nat.cast_nonneg _
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (Nsplit P.toCutoffParams c : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hn0r.le (by linarith only [hnNr]) (by norm_num)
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
      _ ≤ 2 * 1 := by
          refine mul_le_mul h4 h1 h5 (by norm_num)
      _ = 2 := by ring
  -- the error pieces
  obtain ⟨Ax, hAx⟩ : ∃ x : ℝ, x = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ay, hAy⟩ : ∃ x : ℝ, x = CT * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Az, hAz⟩ : ∃ x : ℝ, x = Ca * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ar, hAr⟩ : ∃ x : ℝ, x = 2 * (K * (c⁻¹ * Real.log c)) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x : ℝ, x = 1 := ⟨_, rfl⟩
  obtain ⟨Jh, hJh⟩ : ∃ x : ℝ, x = 4 * Real.exp (2 * C0) * Ch * (c⁻¹ * Real.log c) := ⟨_, rfl⟩
  obtain ⟨Jt, hJt⟩ : ∃ x : ℝ, x = 4 * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) := ⟨_, rfl⟩
  obtain ⟨dW, hdW⟩ : ∃ x : ℝ, x = Ch * (c⁻¹ * Real.log c) / g := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ x : ℝ, x = Cc * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) +
      12 * Wb / n + 4 * Wb / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
      11 * (Cs * lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      5 * (Cs * lam c) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
      2 * π * dW := ⟨_, rfl⟩
  have hAx0 : 0 ≤ Ax := by rw [hAx]; positivity
  have hAy0 : 0 ≤ Ay := by rw [hAy]; positivity
  have hAz0 : 0 ≤ Az := by rw [hAz]; positivity
  have hAr0 : 0 ≤ Ar := by rw [hAr]; positivity
  have hWb1 : Wb = 1 := hWb
  have hJh0 : 0 ≤ Jh := by rw [hJh]; positivity
  have hJt0 : 0 ≤ Jt := by rw [hJt]; positivity
  have hdW0 : 0 ≤ dW := by rw [hdW]; positivity
  have hEc0 : 0 ≤ Ec := by rw [hEc, hWb1]; positivity
  -- the master bound
  have hKn1 : 1 / (n : ℝ) ≤ Kn * (c⁻¹ * Real.log c) := hKn'
  have hJt' : 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c) ≤
      4 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
    rw [div_le_div_iff₀ hnN0 hnN1]
    nlinarith only [hJt0, hNnr]
  have h1n : Wb / n = 1 / (n : ℝ) := by rw [hWb1]
  have hsum : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤
      α * (n : ℝ) ^ (-2 : ℝ) + β * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) + (γ - 2 * Kδ * K) * (c⁻¹ * Real.log c) +
        (4 + 10 * Cs) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        16 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
    have e1 : Cc * (Wb / n) ≤ Cc * (Kn * (c⁻¹ * Real.log c)) := by
      rw [h1n]; exact mul_le_mul_of_nonneg_left hKn1 hCc
    have e2 : 12 * Wb / n ≤ 12 * (Kn * (c⁻¹ * Real.log c)) := by
      have : 12 * Wb / n = 12 * (Wb / n) := by ring
      rw [this, h1n]; linarith only [hKn1]
    have e3 : 4 * Wb / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) = 4 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := by
      rw [hWb1]; ring
    have e4 : 5 * (Cs * lam c) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) ≤
        10 * Cs / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := by
      refine div_le_div_of_nonneg_right ?_ hj0.le
      nlinarith only [hln, hCs]
    have e5 : Cc * (2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) ≤
        16 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
      have := mul_le_mul_of_nonneg_left hJt' hCc
      refine this.trans (le_of_eq ?_)
      rw [hJt]; ring
    have e6 : Cc * (2 * Jh) = 8 * Cc * Real.exp (2 * C0) * Ch * (c⁻¹ * Real.log c) := by rw [hJh]; ring
    have e7 : 2 * π * dW = 2 * π * Ch / g * (c⁻¹ * Real.log c) := by rw [hdW]; ring
    have e8 : (4 + 10 * Cs) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) =
        4 / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) + 10 * Cs / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := by ring
    have e9 : Cc * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) =
        Cc * (Wb / n) + Cc * (2 * Jh) + Cc * (2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) := by ring
    rw [hEc, e9, hAx, hAy, hAz, hAr, hα, hβ]
    have e10 : γ - 2 * Kδ * K = 4 * K + Cc * Kn + 8 * Cc * Real.exp (2 * C0) * Ch + 12 * Kn + 2 * π * Ch / g := by
      rw [hγ]; ring
    rw [e10]
    linarith only [e1, e2, e3, e4, e5, e6, e7, e8]
  have hle : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar + 3 / 2 * Kδ * K * (c⁻¹ * Real.log c) ≤
      max α (max β γ) * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        (4 + 10 * Cs) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        16 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c) / ((n : ℝ) - Nsplit P.toCutoffParams c + 1) := by
    have h1 : α ≤ max α (max β γ) := le_max_left _ _
    have h2 : β ≤ max α (max β γ) := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : γ ≤ max α (max β γ) := (le_max_right _ _).trans (le_max_right _ _)
    have q1 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    have hKK : 0 ≤ Kδ * K * (c⁻¹ * Real.log c) := by positivity
    nlinarith only [hsum, mul_le_mul_of_nonneg_right h1 hp0.le, mul_le_mul_of_nonneg_right h2 q1,
      mul_le_mul_of_nonneg_right h3 hε0, hKK]
  have hΛ1 : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤ 1 := by
    have hKK : 0 ≤ Kδ * K * (c⁻¹ * Real.log c) := by positivity
    linarith only [hle, hΛ, hKK]
  have h16 : 0 ≤ 16 * π * (Ax + Ay) := by positivity
  have hxy : 4 * (Ax + Ay) ≤ 1 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAx4 : Ax ≤ 1 / 4 := by linarith only [hxy, hAy0]
  have hAy4 : Ay ≤ 1 / 4 := by linarith only [hxy, hAx0]
  have hAz4 : Az ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAr2 : Ar ≤ 1 / 2 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  -- the displacement of the taper curve
  have hA8 : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hn8, hn4, show 0 ≤ 8 / 3 * C0 * Real.exp C0 by positivity]
  have hrel := t1_rel_airy hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
    (n := n) (by omega) hnN hA8
  have hAxe : Ax = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 / (n : ℝ) ^ 2 := by rw [hAx, hp]; ring
  have ht : |t1 (n : ℝ) - σ| ≤ Ax * σ := by rw [hAxe, hσdef]; exact hrel
  -- the neighbours
  have hT1 : ∀ k : ℕ, n ≤ 2 * k → k ≤ n + n / 3 →
      t1 (k : ℝ) ^ 2 ≤ 4 * Real.exp (2 * C0) * σ ^ 2 := fun k hk1 hk2 => by
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk2' : (k : ℝ) ≤ n + n / 3 := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : (k : ℝ) ≤ n + ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith only [this, h4]
    have hk1' : (n : ℝ) - n / 2 ≤ k := by
      have : (n : ℝ) ≤ 2 * k := by exact_mod_cast hk1
      linarith only [this]
    refine t1_sq_le hS (by linarith only [hn4]) ?_ hσ (by linarith only [hAx4]) ht
    rw [abs_le]; constructor <;> linarith only [hk1', hk2', hn0r]
  have hJ1 : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ 2 * Nsplit P.toCutoffParams c → k ≤ n + n / 3 →
      |epsU P c k ^ 2 - v (k : ℝ)| ≤ Jh * (kappaComb * airySite1 n) ^ 2 := fun k hk1 hk2 hk3 => by
    rw [← hσdef, abs_sub_comm]
    have h1 := hvh k hk1 hk2
    have h2 := hT1 k (by omega) hk3
    calc |v (k : ℝ) - epsU P c k ^ 2| ≤ _ := h1
      _ ≤ Ch * (c⁻¹ * Real.log c) * (4 * Real.exp (2 * C0) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Jh * σ ^ 2 := by rw [hJh]; ring
  have hJ2 : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c → n - n / 3 ≤ k →
      |epsU P c k ^ 2 - v (k : ℝ)| ≤ (Jh + Jt) * (kappaComb * airySite1 n) ^ 2 := fun k hk1 hk2 hk3 => by
    rw [← hσdef, abs_sub_comm]
    have h1 := hvt k hk1 (by omega)
    have h2 := hT1 k (by omega) (by omega)
    calc |v (k : ℝ) - epsU P c k ^ 2| ≤ _ := h1
      _ ≤ Cθ * (c⁻¹ * Real.log c) * (4 * Real.exp (2 * C0) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Jt * σ ^ 2 := by rw [hJt]; ring
      _ ≤ (Jh + Jt) * σ ^ 2 := by nlinarith only [hJh0, sq_nonneg σ]
  have hAk : ∀ k : ℕ, epsU P c k ^ 2 ≤ Cs * lam c := fun k => by
    by_cases hk : 2 ≤ k
    · exact hAe k hk
    · have : epsU P c k = 0 := by
        have h : ¬(2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := fun h => hk h.1
        simp only [epsU, h, ite_false]
      rw [this, zero_pow two_ne_zero]; positivity
  -- the width of the cell
  have hq1 : |deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n - 1| ≤ Ay * 1 := by
    rw [hAy, mul_one]; exact hq
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n :=
    ⟨_, rfl⟩
  rw [← hqd] at hq1
  have hq34 : 3 / 4 ≤ q := by have := (abs_le.mp hq1).1; linarith only [this, hAy4]
  have hq54 : q ≤ 5 / 4 := by have := (abs_le.mp hq1).2; linarith only [this, hAy4]
  have hqp : 0 < q := by linarith only [hq34]
  have hηp : 0 < eta P c n := eta_pos_of hcosh
  have hη1 : eta P c n ≤ 1 := by linarith only [hη4]
  have hε : epsU P c n = eta P c n * (t1 (n : ℝ) / q) := by
    rw [hxd n (by omega) (by omega)]
    have : deriv (chiTilde P.toCutoffParams c) n = q * xj1 P.toCutoffParams c n := by
      rw [hqd]; field_simp
    rw [this]; field_simp
  have hQ : epsU P c n ^ 2 = eta P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) := by rw [hε]; ring
  have hz : |1 / airyAi' (airyZero n) ^ 2 - σ| ≤ Az * σ := by
    have := hinv n hnaN
    rw [hAz, hσdef]; exact this
  have hvp : 0 < 1 / airyAi' (airyZero n) ^ 2 := by
    have := (abs_le.mp hz).1
    nlinarith only [this, hAz4, hσ]
  -- the weight ratio at the centre
  have hrho := rho_alg (t := t1 (n : ℝ)) (v := 1 / airyAi' (airyZero n) ^ 2) (σ := σ) (q := q)
    (x := Ax) (y := Ay) (z := Az) hσ ht hq1 hz (by linarith only [hAx4]) (by linarith only [hAy4])
    (by linarith only [hAz4])
  have hu := hrho.2 hxy
  have hu3 : t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 ≤ 3 := by
    have := (abs_le.mp hu).2; linarith only [this, hxy]
  have ht34 : 3 / 4 * σ ≤ t1 (n : ℝ) := by
    have := (abs_le.mp ht).1; nlinarith only [this, hAx4, hσ]
  have ht54 : t1 (n : ℝ) ≤ 5 / 4 * σ := by
    have := (abs_le.mp ht).2; nlinarith only [this, hAx4, hσ]
  have hu9 : 9 / 25 ≤ t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 := by
    have h1 : 3 / 5 ≤ t1 (n : ℝ) / (σ * q) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [ht34, hq54, hσ, mul_le_mul_of_nonneg_left hq54 hσ.le]
    have h2 : t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 = (t1 (n : ℝ) / (σ * q)) ^ 2 := by field_simp
    rw [h2]; nlinarith only [h1]
  have hwn : epsU P c n ^ 2 / σ ^ 2 = eta P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) := by
    rw [hQ]; ring
  have hWq9 : 9 / 25 * eta P c n ^ 2 ≤ epsU P c n ^ 2 / σ ^ 2 := by
    rw [hwn]; nlinarith only [hu9, sq_nonneg (eta P c n)]
  have hWq3 : epsU P c n ^ 2 / σ ^ 2 ≤ 3 * eta P c n ^ 2 := by
    rw [hwn]; nlinarith only [hu3, sq_nonneg (eta P c n)]
  have hη16 : eta P c n ^ 2 ≤ 1 / 16 := by nlinarith only [hη4, hηp]
  have hη4g : 4 * g ≤ eta P c n := by nlinarith only [hηg, hη4, hηp]
  -- the weight at the centre
  have hvn := hvh n hNn (by omega)
  have ht1sq : t1 (n : ℝ) ^ 2 ≤ 25 / 16 * σ ^ 2 := by
    have h0 : 0 ≤ t1 (n : ℝ) := by linarith only [ht34, hσ]
    nlinarith only [ht54, h0, hσ]
  have hdWv : |v (n : ℝ) / σ ^ 2 - epsU P c n ^ 2 / σ ^ 2| ≤ 25 / 16 * (Ch * (c⁻¹ * Real.log c)) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < σ ^ 2), div_le_iff₀ (by positivity)]
    rw [abs_sub_comm]
    calc |epsU P c n ^ 2 - v (n : ℝ)| ≤ Ch * (c⁻¹ * Real.log c) * t1 (n : ℝ) ^ 2 := by
          rw [abs_sub_comm]; exact hvn
      _ ≤ Ch * (c⁻¹ * Real.log c) * (25 / 16 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left ht1sq (by positivity)
      _ = _ := by ring
  have hWv0 : 0 < v (n : ℝ) / σ ^ 2 := by
    have := hV.pos (n : ℝ) (by linarith only [hn4]); positivity
  have hWq0 : 0 < epsU P c n ^ 2 / σ ^ 2 := by
    have := hWq9; nlinarith only [this, hηp, sq_nonneg (eta P c n), mul_pos hηp hηp]
  have hW3 : v (n : ℝ) / (kappaComb * airySite1 n) ^ 2 ≤ Wb := by
    rw [← hσdef, hWb1]
    have := (abs_le.mp hdWv).2
    nlinarith only [this, hWq3, hη16, hChe]
  have hsq := sqrt_sub_le hWv0.le hWq0
  have hsqW : 3 / 5 * eta P c n ≤ Real.sqrt (epsU P c n ^ 2 / σ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [hWq9, hηp]
  have hdWb : |Real.sqrt (v (n : ℝ) / σ ^ 2) - Real.sqrt (epsU P c n ^ 2 / σ ^ 2)| ≤ dW := by
    refine hsq.trans ?_
    rw [hdW, div_le_div_iff₀ (by linarith only [hsqW, hηp, hη4g, hg]) hg]
    have h1 := hdWv
    have hc2 : 0 ≤ Ch * (c⁻¹ * Real.log c) := by positivity
    have h2 : 2 * g ≤ Real.sqrt (epsU P c n ^ 2 / σ ^ 2) := by linarith only [hsqW, hη4g, hg]
    calc |v (n : ℝ) / σ ^ 2 - epsU P c n ^ 2 / σ ^ 2| * g ≤
          (25 / 16 * (Ch * (c⁻¹ * Real.log c))) * g :=
            mul_le_mul_of_nonneg_right h1 hg.le
      _ ≤ Ch * (c⁻¹ * Real.log c) * Real.sqrt (epsU P c n ^ 2 / σ ^ 2) := by
          nlinarith only [h2, hc2, hg]
  have hlogS := logS_lip (a := Real.sqrt (v (n : ℝ) / σ ^ 2)) (b := Real.sqrt (epsU P c n ^ 2 / σ ^ 2))
    (Real.sqrt_pos.mpr hWv0) (Real.sqrt_pos.mpr hWq0)
  -- the factorisation of `Π_n(0)` and the comb
  have hD : 0 ≤ Cs * lam c := by positivity
  have hSle := hS5.trans hS1
  obtain ⟨R, hPi, hR⟩ := pi0_factor P c (n := n) (by omega) (by omega) hD hN1 hdisp hSle
  obtain ⟨Pr, hPr⟩ : ∃ x : ℝ, x = ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := ⟨_, rfl⟩
  have hPr0 : 0 < Pr := by
    rw [hPr]; exact Finset.prod_pos fun k _ => by positivity
  have hRle : |R| ≤ Ar := hR.trans (by rw [hAr]; linarith only [hS5])
  have hG : 0 < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have hlogPr : Real.log Pr = ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      Real.log (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
    rw [hPr]; exact Real.log_prod fun k _ => by positivity
  have hc' := hcomb v v1 v2 (epsU P c) hV n (Nsplit P.toCutoffParams c) Wb Jh Jt (Cs * lam c) hn1c hNn hnN
    hJh0 hJt0 hW3 hWb.le hJ1 hJ2 hAk
  rw [← hσdef] at hc'
  have hProd : |Real.log Pr - 2 * Real.log (Real.sinh (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)) /
      (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)))| ≤ Ec := by
    rw [hlogPr]
    have h1 : |∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
        Real.log (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) -
        2 * Real.log (Real.sinh (π * Real.sqrt (v (n : ℝ) / σ ^ 2)) / (π * Real.sqrt (v (n : ℝ) / σ ^ 2)))| ≤
        Cc * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - Nsplit P.toCutoffParams c)) +
      12 * Wb / n + 4 * Wb / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) +
      11 * (Cs * lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      5 * (Cs * lam c) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (Nsplit P.toCutoffParams c : ℝ) - n + 1) := hc'
    have h2 : |Real.log (Real.sinh (π * Real.sqrt (v (n : ℝ) / σ ^ 2)) / (π * Real.sqrt (v (n : ℝ) / σ ^ 2))) -
        Real.log (Real.sinh (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)) /
          (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)))| ≤ π * dW :=
      hlogS.trans (mul_le_mul_of_nonneg_left hdWb hpi.le)
    rw [hEc]
    set Lv := Real.log (Real.sinh (π * Real.sqrt (v (n : ℝ) / σ ^ 2)) / (π * Real.sqrt (v (n : ℝ) / σ ^ 2)))
    set Lq := Real.log (Real.sinh (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)) /
          (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)))
    set Ssum := ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
        Real.log (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2]
  -- the cell without `δ²`
  obtain ⟨Pi', hPi'd⟩ : ∃ x : ℝ, x = epsU P c n ^ 2 * (Pr * (1 + R)) / (airyZero 1 - airyZero n) := ⟨_, rfl⟩
  have hslot := cell_slot (Pi := Pi') (Q := epsU P c n ^ 2) (Prod := Pr) (R := R)
    (G := airyZero 1 - airyZero n) (v := 1 / airyAi' (airyZero n) ^ 2) (η := eta P c n)
    (t := t1 (n : ℝ)) (q := q) (σ := σ) (x := Ax) (y := Ay) (z := Az)
    (W := epsU P c n ^ 2 / σ ^ 2) (Ec := Ec) (r := Ar) (Ax := Ax) (Ay := Ay) (Az := Az) (Ar := Ar)
    (AE := Ec) hG hvp hηp hη1 hσ hPi'd hPr0 hQ ht hq1 hz rfl hProd hRle le_rfl le_rfl le_rfl le_rfl le_rfl hΛ1
  -- the main term
  have hch : coshm1 P c n = 2 * π ^ 2 * (eta P c n ^ 2 * (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2) := by
    have h1 : Real.cosh (2 * π * eta P c n) = 1 + coshm1 P c n := cosh_two_pi_eta hcosh
    have h2 := cosh_sub_one_eq hηp
    have h3 : (Real.cosh (2 * π * eta P c n) - 1) = coshm1 P c n := by linarith only [h1]
    rw [h3] at h2
    field_simp at h2 ⊢
    linarith only [h2]
  have habs : |airyZero n| - |airyZero 1| = airyZero 1 - airyZero n := by
    rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 1)]; ring
  obtain ⟨Tm, hTm⟩ : ∃ x : ℝ, x = (1 / airyAi' (airyZero n) ^ 2) ^ 2 * eta P c n ^ 2 *
      (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2 / (airyZero 1 - airyZero n) := ⟨_, rfl⟩
  have hT : (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n = Tm := by
    rw [hch, habs, hTm]; field_simp
  have hT0 : 0 ≤ Tm := by rw [hTm]; positivity
  -- the `δ²` piece
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = Pr * (1 + R) / (airyZero 1 - airyZero n) := ⟨_, rfl⟩
  have hR1 : 0 < 1 + R := by have := (abs_le.mp hRle).1; linarith only [this, hAr2]
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hPiX : Pi' = epsU P c n ^ 2 * X := by rw [hPi'd, hX]; ring
  have hPi0X : Pi0 P c n = (airyZero n - uSite P.toCutoffParams c n) ^ 2 * X + Pi' := by
    rw [hPi, hPi'd, hX, hPr]; ring
  have hδ2 : (airyZero n - uSite P.toCutoffParams c n) ^ 2 ≤ Kδ * lam c ^ 2 * epsU P c n ^ 2 := by
    have hd := hdisp n (by omega)
    have h1 : (airyZero n - uSite P.toCutoffParams c n) ^ 2 ≤ (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := by
      have := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
      exact this
    have hs2 : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le]; norm_num
    have hs31 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn4]) (by norm_num)
    have hσl : kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 ≤ σ := by
      rw [hσdef]; have := mul_le_mul_of_nonneg_left hs1 hκ.le; linarith only [this]
    have hs3σ : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 ≤ 64 * σ ^ 2 / kappaComb ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 ≤ σ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hσl 2
      nlinarith only [h2]
    have hs3p : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 ≤
        ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 := by
      have : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hs31, hs3]
      nlinarith only [this, sq_nonneg ((n : ℝ) ^ (-(1 / 3) : ℝ))]
    have h3 : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 ≤
        (Cs * lam c) ^ 2 * (64 * σ ^ 2 / kappaComb ^ 2) := by
      have e : (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 =
          (Cs * lam c) ^ 2 * (((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2) := by
        rw [hs2]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (hs3p.trans hs3σ) (by positivity)
    have hσ2 : σ ^ 2 ≤ 25 * epsU P c n ^ 2 / (9 * g) := by
      have h1 : 9 / 25 * eta P c n ^ 2 * σ ^ 2 ≤ epsU P c n ^ 2 := by
        have := (le_div_iff₀ (by positivity : 0 < σ ^ 2)).mp hWq9
        exact this
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h1, hηg, sq_nonneg σ]
    calc (airyZero n - uSite P.toCutoffParams c n) ^ 2 ≤ (Cs * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := h1
      _ ≤ (Cs * lam c) ^ 2 * (64 * σ ^ 2 / kappaComb ^ 2) := h3
      _ = 64 * Cs ^ 2 * lam c ^ 2 / kappaComb ^ 2 * σ ^ 2 := by ring
      _ ≤ 64 * Cs ^ 2 * lam c ^ 2 / kappaComb ^ 2 * (25 * epsU P c n ^ 2 / (9 * g)) :=
          mul_le_mul_of_nonneg_left hσ2 (by positivity)
      _ = Kδ * lam c ^ 2 * epsU P c n ^ 2 := by rw [hKδ]; ring
  have hslot' : |Pi' - Tm| ≤ 2 * (4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar) * Tm := by
    rw [hTm]; exact hslot
  have hΛ0 : 0 ≤ 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar := by positivity
  have hPi'3 : Pi' ≤ 3 * Tm := by
    have h1 := (abs_le.mp hslot').2
    nlinarith only [h1, hΛ1, hT0]
  have hdX : (airyZero n - uSite P.toCutoffParams c n) ^ 2 * X ≤ Kδ * lam c ^ 2 * Pi' := by
    rw [hPiX]
    calc _ ≤ (Kδ * lam c ^ 2 * epsU P c n ^ 2) * X := mul_le_mul_of_nonneg_right hδ2 hX0
      _ = _ := by ring
  have hPi'0 : 0 ≤ Pi' := by rw [hPiX]; positivity
  have hdX2 : Kδ * lam c ^ 2 * Pi' ≤ 3 * Kδ * (K * (c⁻¹ * Real.log c)) * Tm := by
    have h1 : Kδ * lam c ^ 2 * Pi' ≤ Kδ * (K * (c⁻¹ * Real.log c)) * Pi' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam2 hKδ0) hPi'0
    have h2 : Kδ * (K * (c⁻¹ * Real.log c)) * Pi' ≤ Kδ * (K * (c⁻¹ * Real.log c)) * (3 * Tm) :=
      mul_le_mul_of_nonneg_left hPi'3 (by positivity)
    linarith only [h1, h2]
  rw [hT, hPi0X]
  have hLT := mul_le_mul_of_nonneg_right hle hT0
  have hab := abs_le.mp hslot'
  have hX1 : 0 ≤ (airyZero n - uSite P.toCutoffParams c n) ^ 2 * X := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [hab.1, hab.2, hdX, hdX2, hLT, hX1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cell_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_high

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
