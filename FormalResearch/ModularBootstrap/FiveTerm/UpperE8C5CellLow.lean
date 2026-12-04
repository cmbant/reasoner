module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellCore
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellR
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5T1Rel

/-!
# FIVE-U package E8, part 94: the cell estimate for `n_0 < n ≤ N` (step C5.3 (3), plumbing)

`cell_low`: for a cell `n` with `3 n_0 < 2n`, `n ≤ N`, `n ≥ n_1`, the data of the E8 construction (the scale `t`, the exact weight `w`,
the displacement and width bounds of `site_data3`, the taper bound, the heights of `E1`, `1/Ai'(a_n)² ≈ κ s_Ai'(n)`) give
`|Π_n(0) - T_n| ≤ 2 (A (n^{-2} + λ n^{-1/3} + ε) + B C_θ (ε + N^{-2})/(N - n + 1)) T_n`,
`T_n = (1/Ai'(a_n)²)²/(2π²(|a_n| - |a_1|)) · (cosh(2πη_n) - 1)`, `ε = c⁻¹ log c`, provided the right side's bracket is `≤ 1`.
`A, B, n_1` depend on the listed constants only.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Comb

lemma rpow_neg_two_eq {n : ℝ} (hn : 0 < n) : n ^ (-2 : ℝ) = 1 / n ^ 2 := by
  rw [Real.rpow_neg hn.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

lemma rpow_two_thirds_div {n : ℝ} (hn : 0 < n) : n ^ (2 / 3 : ℝ) / n = n ^ (-(1 / 3) : ℝ) := by
  rw [div_eq_iff hn.ne', ← Real.rpow_add_one hn.ne']; congr 1; norm_num

lemma etaOf_pos_of {D : OuterStrip.UpperDatum} {P : UpperParams} {c : ℝ} {n : ℕ}
    (h : 0 < OuterStrip.coshm1Of D P c n) : 0 < OuterStrip.etaOf D P c n := by
  have h1 := cosh_two_pi_eta h
  have h2 := etaOfCoshm1_nonneg (OuterStrip.coshm1Of D P c n)
  refine lt_of_le_of_ne h2 fun h0 => ?_
  unfold OuterStrip.etaOf at h0
  rw [← h0] at h1
  simp only [mul_zero, Real.cosh_zero] at h1
  linarith only [h1, h]

lemma eta_pos_of {P : UpperParams} {c : ℝ} {n : ℕ} (h : 0 < coshm1 P c n) : 0 < eta P c n := by
  have h1 := cosh_two_pi_eta h
  have h2 := etaOfCoshm1_nonneg (coshm1 P c n)
  refine lt_of_le_of_ne h2 fun h0 => ?_
  unfold eta at h0
  rw [← h0] at h1
  simp only [mul_zero, Real.cosh_zero] at h1
  linarith only [h1, h]


theorem cell_lowOf (D : OuterStrip.UpperDatum) {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ}
    (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSiteOf D.toOuterTipDatum P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = epsUOf D P c k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - epsUOf D P c k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          epsUOf D P c k = t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
            (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsUOf D P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < OuterStrip.coshm1Of D P c n → OuterStrip.etaOf D P c n < 1 / 4 →
        OuterStrip.etaOf D P c n ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < xj1Of D.toOuterStripDatum P.toCutoffParams c n →
        |deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / xj1Of D.toOuterStripDatum P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 →
        |Pi0Of D P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            OuterStrip.coshm1Of D P c n| ≤
          2 * (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0))) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            OuterStrip.coshm1Of D P c n) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hpi := Real.pi_pos
  have hC00 : 0 ≤ C0 := by linarith only [hC0]
  obtain ⟨Cc, n1c, hCc, hcomb⟩ := comb_cell_low (C0 := C0) (c0 := max 1 (3 * C1)) hC0 (le_max_left _ _)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (4 + 16 * π) * (2 * C0 * Real.exp C0 + CT) + 4 * Ca := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (4 + 16 * π) * (24 * Cs / kappaComb) + Cc * (3 * C1) + 36 * C1 + 11 * Cs :=
    ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hγ0 : 0 ≤ 4 * K := by positivity
  have hB00 : 0 ≤ 128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2 := by positivity
  refine ⟨max (max n1c (8 / 3 * C0 * Real.exp C0 + 4)) (max (3 * a0) na), max α (max β (4 * K)),
    8 * Cc * Real.exp (2 * C0), 128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2,
    le_trans hα0 (le_max_left _ _), by positivity, hB00, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN hnn0
    hcosh hη4 hη2 hxj hq hΛ
  have hc0 : 0 < c := by linarith only [hc]
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1c, hn8⟩, hn3a, hnna⟩ := hn
  have hn4 : (4 : ℝ) ≤ n := by
    have : 0 ≤ 8 / 3 * C0 * Real.exp C0 := by positivity
    linarith only [hn8, this]
  have hn0r : (0 : ℝ) < n := by linarith only [hn4]
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hnaN : na ≤ n := by exact_mod_cast hnna
  have hnN' : (n : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hNp : (0 : ℝ) < Nsplit P.toCutoffParams c := by linarith only [hnN', hn0r]
  have hNn1 : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnN']
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = kappaComb * airySite1 n := ⟨_, rfl⟩
  have hs1 := airySite1_lower (t := (n : ℝ)) (by linarith only [hn4])
  have hs3 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hσ : 0 < σ := by
    rw [hσdef]; exact mul_pos hκ (lt_of_lt_of_le (by positivity) hs1)
  have hp : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := rpow_neg_two_eq hn0r
  have hp0 : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0r _
  obtain ⟨Ax, hAx⟩ : ∃ x : ℝ, x = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ay, hAy⟩ : ∃ x : ℝ, x = CT * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Az, hAz⟩ : ∃ x : ℝ, x = Ca * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ar, hAr⟩ : ∃ x : ℝ, x = 2 * (K * (c⁻¹ * Real.log c)) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x : ℝ, x = 3 * C1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Jb, hJb⟩ : ∃ x : ℝ, x = 4 * Real.exp (2 * C0) * Cθ *
      (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨J0, hJ0d⟩ : ∃ x : ℝ, x = (1 + Real.exp C0) * Cs * lam c / σ ^ 2 := ⟨_, rfl⟩
  have hJ00 : 0 ≤ J0 := by rw [hJ0d]; positivity
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hnn0
  have hnn0p : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  obtain ⟨Ec, hEc⟩ : ∃ x : ℝ, x = Cc * (Wb / n + 2 * Jb / ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        2 * J0 / ((n : ℝ) - P.n0)) +
      12 * Wb / n + 11 * (Cs * lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
  have hAx0 : 0 ≤ Ax := by rw [hAx]; positivity
  have hAy0 : 0 ≤ Ay := by rw [hAy]; positivity
  have hAz0 : 0 ≤ Az := by rw [hAz]; positivity
  have hAr0 : 0 ≤ Ar := by rw [hAr]; positivity
  have hWb0 : 0 ≤ Wb := by rw [hWb]; positivity
  have hJb0 : 0 ≤ Jb := by rw [hJb]; positivity
  have hEc0 : 0 ≤ Ec := by rw [hEc]; positivity
  have hWn : Wb / n = 3 * C1 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    have : Wb / n = 3 * C1 * lam c * ((n : ℝ) ^ (2 / 3 : ℝ) / n) := by rw [hWb]; ring
    rw [this, rpow_two_thirds_div hn0r]; ring
  have hs3sq : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le, ← Real.rpow_add hn0r]; norm_num
  have hinvσ : 1 / σ ^ 2 ≤ 64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2 := by
    have h1 : kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 ≤ σ := by
      rw [hσdef]; have := mul_le_mul_of_nonneg_left hs1 hκ.le; linarith only [this]
    have h2 : 0 < kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 := by positivity
    have h3 : (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ h2.le h1 2
    calc 1 / σ ^ 2 ≤ 1 / (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) h3
      _ = 64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2 := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(kappaComb ^ 2)) * hs3sq
  have hJ0le : 2 * J0 / ((n : ℝ) - P.n0) ≤
      (128 * (1 + Real.exp C0) * Cs / kappaComb ^ 2) * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    have h1 : J0 ≤ (1 + Real.exp C0) * Cs * lam c * (64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2) := by
      rw [hJ0d, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinvσ (by positivity)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hnn0p]
    calc 2 * J0 ≤ 2 * ((1 + Real.exp C0) * Cs * lam c * (64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2)) := by
          linarith only [h1]
      _ = _ := by ring
  have hB0t : Cc * (2 * J0 / ((n : ℝ) - P.n0)) ≤ (128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2) *
      (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    have := mul_le_mul_of_nonneg_left hJ0le hCc
    calc _ ≤ _ := this
      _ = _ := by ring
  have hid : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar =
      α * (n : ℝ) ^ (-2 : ℝ) + β * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) + 4 * K * (c⁻¹ * Real.log c) +
        8 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) + Cc * (2 * J0 / ((n : ℝ) - P.n0)) := by
    rw [hEc, hWn, hAx, hAy, hAz, hAr, hJb, hα, hβ]
    have e12 : 12 * Wb / n = 12 * (Wb / n) := by ring
    rw [e12, hWn]
    ring
  have hle : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤
      max α (max β (4 * K)) * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        8 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        (128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2) *
          (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    rw [hid]
    have h1 : α ≤ max α (max β (4 * K)) := le_max_left _ _
    have h2 : β ≤ max α (max β (4 * K)) := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : 4 * K ≤ max α (max β (4 * K)) := (le_max_right _ _).trans (le_max_right _ _)
    have q1 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right h1 hp0.le, mul_le_mul_of_nonneg_right h2 q1,
      mul_le_mul_of_nonneg_right h3 hε0, hB0t]
  have hΛ1 : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤ 1 := hle.trans hΛ
  have h16 : 0 ≤ 16 * π * (Ax + Ay) := by positivity
  have hxy : 4 * (Ax + Ay) ≤ 1 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAx4 : Ax ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAy4 : Ay ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAz4 : Az ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hA8 : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hn8, hn4, show 0 ≤ 8 / 3 * C0 * Real.exp C0 by positivity]
  have hrel := t1_rel_airyOf D.toOuterTipDatum hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
    (n := n) (by omega) (by omega) hA8
  have hAxe : Ax = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 / (n : ℝ) ^ 2 := by rw [hAx, hp]; ring
  have ht : |t1 (n : ℝ) - σ| ≤ Ax * σ := by rw [hAxe, hσdef]; exact hrel
  have hT1 : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ n + n / 3 →
      t1 (k : ℝ) ^ 2 ≤ 4 * Real.exp (2 * C0) * σ ^ 2 := fun k hk1 hk2 => by
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk2' : (k : ℝ) ≤ n + n / 3 := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : (k : ℝ) ≤ n + ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith only [this, h4]
    have hk1' : (n : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
    refine t1_sq_le hS (by linarith only [hn4]) ?_ hσ (by linarith only [hAx4]) ht
    rw [abs_le]; constructor <;> linarith only [hk1', hk2', hn0r]
  have hJ : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ n + n / 3 →
      |epsUOf D P c k ^ 2 - w (k : ℝ)| ≤ Jb * (kappaComb * airySite1 n) ^ 2 := fun k hk1 hk2 => by
    rw [← hσdef, abs_sub_comm]
    have h1 := hwbr k hk1 (by omega)
    have h2 := hT1 k hk1 hk2
    rw [Real.rpow_neg_one] at h1
    calc |w (k : ℝ) - epsUOf D P c k ^ 2| ≤ _ := h1
      _ ≤ Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * (4 * Real.exp (2 * C0) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Jb * σ ^ 2 := by rw [hJb]; ring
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
  have hwn : w (n : ℝ) = epsUOf D P c n ^ 2 :=
    hwex n hnn0 (by linarith only [hn3a, hn4]) hnN
  have hD : 0 ≤ Cs * lam c := by positivity
  have hSle := hS5.trans hS1
  obtain ⟨R, hPi, hR⟩ := pi0_factorOf D P c (n := n) (by omega) (by omega) hD hN1 hdisp hSle
  have hun : uSiteOf D.toOuterTipDatum P.toCutoffParams c n = airyZero n := by
    simp only [uSiteOf, hnN, ite_true]
  obtain ⟨Pr, hPr⟩ : ∃ x : ℝ, x = ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := ⟨_, rfl⟩
  have hPr0 : 0 < Pr := by
    rw [hPr]; exact Finset.prod_pos fun k _ => by positivity
  have hPi' : Pi0Of D P c n = epsUOf D P c n ^ 2 * (Pr * (1 + R)) / (airyZero 1 - airyZero n) := by
    rw [hPi, hPr, hun]; ring
  have hRle : |R| ≤ Ar := hR.trans (by rw [hAr]; linarith only [hS5])
  have hG : 0 < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have hlogPr : Real.log Pr = ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      Real.log (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
    rw [hPr]; exact Real.log_prod fun k _ => by positivity
  have hex : ∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      w (k : ℝ) = epsUOf D P c k ^ 2 :=
    fun k hk0 hk1 hk2 => by
      refine hwex k hk0 ?_ hk2
      have h3 : (P.n0 : ℝ) < k := by exact_mod_cast hk0
      linarith only [h3, h3a, ha0]
  have hex0 : ∀ k : ℕ, k ≤ P.n0 → n - n / 3 ≤ k →
      |epsUOf D P c k ^ 2 - w (k : ℝ)| ≤ J0 * (kappaComb * airySite1 n) ^ 2 := fun k hk0 hk1 => by
    rw [← hσdef, hJ0d, div_mul_cancel₀ _ (by positivity)]
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk1' : (n : ℝ) - n / 3 ≤ k := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : ((n - n / 3 : ℕ) : ℝ) = (n : ℝ) - ((n / 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have h5 : ((n - n / 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
      linarith only [this, h4, h5]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    have hr := ratio_bounds hW.c0 hW.d0 hW.pos hW.b1 (n := (n : ℝ)) (ξ := (k : ℝ))
      (by linarith only [hn4]) (by rw [abs_le]; constructor <;> linarith only [hk1', hkn, hn0r])
    have hwk0 := hW.pos (k : ℝ) (by linarith only [hk1', hn4])
    have e1 := hAk k
    have hwle : w (k : ℝ) ≤ Real.exp C0 * (Cs * lam c) :=
      hr.2.trans (mul_le_mul_of_nonneg_left (by rw [hwn]; exact hAk n) (Real.exp_pos _).le)
    rw [abs_le]; constructor <;> nlinarith only [e1, hwle, hwk0, sq_nonneg (epsUOf D P c k), Real.exp_pos C0, hCs, hlam]
  have hW3 : w (n : ℝ) / (kappaComb * airySite1 n) ^ 2 ≤ Wb := by
    rw [← hσdef, hwn, hQ, hWb]
    have e : OuterStrip.etaOf D P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) / σ ^ 2 =
        OuterStrip.etaOf D P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) := by ring
    rw [e]
    have h1 : OuterStrip.etaOf D P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) ≤ OuterStrip.etaOf D P c n ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hu3 (sq_nonneg _)
    nlinarith only [h1, hη2]
  have hWc : Wb ≤ max 1 (3 * C1) := by
    have h1 := lam_Npow_le P.toCutoffParams hν hc0 hnN'
    rw [hWb]
    have : 3 * C1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ 3 * C1 := by nlinarith only [h1, hC1]
    exact this.trans (le_max_right _ _)
  have hc' := hcomb w w1 w2 (epsUOf D P c) hW n (Nsplit P.toCutoffParams c) P.n0 Wb Jb J0 (Cs * lam c) hn1c hnN
    hnn0 hJb0 hJ00 hW3 hWc hex hex0 hJ hAk
  rw [hwn, ← hσdef] at hc'
  have hProd : |Real.log Pr - 2 * Real.log (Real.sinh (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)) /
      (π * Real.sqrt (epsUOf D P c n ^ 2 / σ ^ 2)))| ≤ Ec := by
    rw [hlogPr, hEc]; exact hc'
  have hslot := cell_slot (Pi := Pi0Of D P c n) (Q := epsUOf D P c n ^ 2) (Prod := Pr) (R := R)
    (G := airyZero 1 - airyZero n) (v := 1 / airyAi' (airyZero n) ^ 2) (η := OuterStrip.etaOf D P c n)
    (t := t1 (n : ℝ)) (q := q) (σ := σ) (x := Ax) (y := Ay) (z := Az)
    (W := epsUOf D P c n ^ 2 / σ ^ 2) (Ec := Ec) (r := Ar) (Ax := Ax) (Ay := Ay) (Az := Az) (Ar := Ar)
    (AE := Ec) hG hvp hηp hη1 hσ hPi' hPr0 hQ ht hq1 hz rfl hProd hRle le_rfl le_rfl le_rfl le_rfl le_rfl hΛ1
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
  have hT : (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * OuterStrip.coshm1Of D P c n =
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 * OuterStrip.etaOf D P c n ^ 2 *
        (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2 / (airyZero 1 - airyZero n) := by
    rw [hch, habs]; field_simp
  rw [hT]
  refine hslot.trans ?_
  have hT0 : 0 ≤ (1 / airyAi' (airyZero n) ^ 2) ^ 2 * OuterStrip.etaOf D P c n ^ 2 *
        (Real.sinh (π * OuterStrip.etaOf D P c n) / (π * OuterStrip.etaOf D P c n)) ^ 2 / (airyZero 1 - airyZero n) := by
    have : 0 < airyZero 1 - airyZero n := hG
    positivity
  exact mul_le_mul_of_nonneg_right (by linarith only [hle, hΛ]) hT0

theorem cell_low {C0 C1 Cs CT Ca K a0 : ℝ} {na : ℕ} (hC0 : 400000 ≤ C0) (ha0 : 0 ≤ a0) (hC1 : 0 ≤ C1)
    (hCs : 0 ≤ Cs) (hCT : 0 ≤ CT) (hCa : 0 ≤ Ca) (hK : 0 ≤ K) :
    ∃ n1 A B B0 : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ B0 ∧
      ∀ (P : UpperParams) (c Cθ : ℝ) (t t1 t2 t3 w w1 w2 : ℝ → ℝ) (n : ℕ),
        0 ≤ Cθ → P.toCutoffParams.ν0 ≤ kTip → 1 ≤ c → 3 * a0 ≤ (P.n0 : ℝ) →
        ScaleHyp t t1 t2 t3 C0 →
        (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → t k = -uSite P.toCutoffParams c k) →
        WeightHyp w w1 w2 C0 →
        (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P.toCutoffParams c →
          w (k : ℝ) = epsU P c k ^ 2) →
        (∀ k : ℕ, Nsplit P.toCutoffParams c < k → 2 * k ≤ 3 * Nsplit P.toCutoffParams c →
          |w (k : ℝ) - epsU P c k ^ 2| ≤
            Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
          epsU P c k = t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) *
            (eta P c k * xj1 P.toCutoffParams c (k : ℝ))) →
        (∀ k : ℕ, 2 ≤ k →
          |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
        (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
        5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
            (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * (Cs * lam c) ^ 2 ≤
          K * (c⁻¹ * Real.log c) →
        K * (c⁻¹ * Real.log c) ≤ 1 →
        (∀ m : ℕ, na ≤ m → |1 / airyAi' (airyZero m) ^ 2 - kappaComb * airySite1 m| ≤
          Ca * (m : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 m)) →
        n1 ≤ (n : ℝ) → n ≤ Nsplit P.toCutoffParams c → P.n0 < n →
        0 < coshm1 P c n → eta P c n < 1 / 4 →
        eta P c n ^ 2 ≤ C1 * lam c * (n : ℝ) ^ (2 / 3 : ℝ) →
        0 < xj1 P.toCutoffParams c n →
        |deriv (chiTilde P.toCutoffParams c) n / xj1 P.toCutoffParams c n - 1| ≤
          CT * (n : ℝ) ^ (-2 : ℝ) →
        A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
          B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
            ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
          B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 →
        |Pi0 P c n - (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            coshm1 P c n| ≤
          2 * (A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
            B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
              ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
            B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0))) *
          ((1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) *
            coshm1 P c n) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  have hpi := Real.pi_pos
  have hC00 : 0 ≤ C0 := by linarith only [hC0]
  obtain ⟨Cc, n1c, hCc, hcomb⟩ := comb_cell_low (C0 := C0) (c0 := max 1 (3 * C1)) hC0 (le_max_left _ _)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (4 + 16 * π) * (2 * C0 * Real.exp C0 + CT) + 4 * Ca := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (4 + 16 * π) * (24 * Cs / kappaComb) + Cc * (3 * C1) + 36 * C1 + 11 * Cs :=
    ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hγ0 : 0 ≤ 4 * K := by positivity
  have hB00 : 0 ≤ 128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2 := by positivity
  refine ⟨max (max n1c (8 / 3 * C0 * Real.exp C0 + 4)) (max (3 * a0) na), max α (max β (4 * K)),
    8 * Cc * Real.exp (2 * C0), 128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2,
    le_trans hα0 (le_max_left _ _), by positivity, hB00, ?_⟩
  intro P c Cθ t t1 t2 t3 w w1 w2 n hCθ hν hc h3a hS hnode hW hwex hwbr hxd hdisp hAe hS5 hS1 hinv hn hnN hnn0
    hcosh hη4 hη2 hxj hq hΛ
  have hc0 : 0 < c := by linarith only [hc]
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1c, hn8⟩, hn3a, hnna⟩ := hn
  have hn4 : (4 : ℝ) ≤ n := by
    have : 0 ≤ 8 / 3 * C0 * Real.exp C0 := by positivity
    linarith only [hn8, this]
  have hn0r : (0 : ℝ) < n := by linarith only [hn4]
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hnaN : na ≤ n := by exact_mod_cast hnna
  have hnN' : (n : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hlam := lam_pos' hc0
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (Real.log_nonneg hc)
  have hNp : (0 : ℝ) < Nsplit P.toCutoffParams c := by linarith only [hnN', hn0r]
  have hNn1 : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnN']
  -- abbreviations
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = kappaComb * airySite1 n := ⟨_, rfl⟩
  have hs1 := airySite1_lower (t := (n : ℝ)) (by linarith only [hn4])
  have hs3 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hσ : 0 < σ := by
    rw [hσdef]; exact mul_pos hκ (lt_of_lt_of_le (by positivity) hs1)
  have hp : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := rpow_neg_two_eq hn0r
  have hp0 : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0r _
  -- the error pieces
  obtain ⟨Ax, hAx⟩ : ∃ x : ℝ, x = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ay, hAy⟩ : ∃ x : ℝ, x = CT * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Az, hAz⟩ : ∃ x : ℝ, x = Ca * (n : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ar, hAr⟩ : ∃ x : ℝ, x = 2 * (K * (c⁻¹ * Real.log c)) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x : ℝ, x = 3 * C1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Jb, hJb⟩ : ∃ x : ℝ, x = 4 * Real.exp (2 * C0) * Cθ *
      (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨J0, hJ0d⟩ : ∃ x : ℝ, x = (1 + Real.exp C0) * Cs * lam c / σ ^ 2 := ⟨_, rfl⟩
  have hJ00 : 0 ≤ J0 := by rw [hJ0d]; positivity
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hnn0
  have hnn0p : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  obtain ⟨Ec, hEc⟩ : ∃ x : ℝ, x = Cc * (Wb / n + 2 * Jb / ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        2 * J0 / ((n : ℝ) - P.n0)) +
      12 * Wb / n + 11 * (Cs * lam c) * (n : ℝ) ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
  have hAx0 : 0 ≤ Ax := by rw [hAx]; positivity
  have hAy0 : 0 ≤ Ay := by rw [hAy]; positivity
  have hAz0 : 0 ≤ Az := by rw [hAz]; positivity
  have hAr0 : 0 ≤ Ar := by rw [hAr]; positivity
  have hWb0 : 0 ≤ Wb := by rw [hWb]; positivity
  have hJb0 : 0 ≤ Jb := by rw [hJb]; positivity
  have hEc0 : 0 ≤ Ec := by rw [hEc]; positivity
  have hWn : Wb / n = 3 * C1 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    have : Wb / n = 3 * C1 * lam c * ((n : ℝ) ^ (2 / 3 : ℝ) / n) := by rw [hWb]; ring
    rw [this, rpow_two_thirds_div hn0r]; ring
  -- `1/σ² ≤ 64 n^{2/3}/κ²`
  have hs3sq : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r.le, ← Real.rpow_add hn0r]; norm_num
  have hinvσ : 1 / σ ^ 2 ≤ 64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2 := by
    have h1 : kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 ≤ σ := by
      rw [hσdef]; have := mul_le_mul_of_nonneg_left hs1 hκ.le; linarith only [this]
    have h2 : 0 < kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8 := by positivity
    have h3 : (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ h2.le h1 2
    calc 1 / σ ^ 2 ≤ 1 / (kappaComb * (n : ℝ) ^ (-(1 / 3) : ℝ) / 8) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) h3
      _ = 64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2 := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(kappaComb ^ 2)) * hs3sq
  have hJ0le : 2 * J0 / ((n : ℝ) - P.n0) ≤
      (128 * (1 + Real.exp C0) * Cs / kappaComb ^ 2) * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    have h1 : J0 ≤ (1 + Real.exp C0) * Cs * lam c * (64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2) := by
      rw [hJ0d, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinvσ (by positivity)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hnn0p]
    calc 2 * J0 ≤ 2 * ((1 + Real.exp C0) * Cs * lam c * (64 * (n : ℝ) ^ (2 / 3 : ℝ) / kappaComb ^ 2)) := by
          linarith only [h1]
      _ = _ := by ring
  -- the master identity and bound
  have hB0t : Cc * (2 * J0 / ((n : ℝ) - P.n0)) ≤ (128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2) *
      (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    have := mul_le_mul_of_nonneg_left hJ0le hCc
    calc _ ≤ _ := this
      _ = _ := by ring
  have hid : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar =
      α * (n : ℝ) ^ (-2 : ℝ) + β * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) + 4 * K * (c⁻¹ * Real.log c) +
        8 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) + Cc * (2 * J0 / ((n : ℝ) - P.n0)) := by
    rw [hEc, hWn, hAx, hAy, hAz, hAr, hJb, hα, hβ]
    have e12 : 12 * Wb / n = 12 * (Wb / n) := by ring
    rw [e12, hWn]
    ring
  have hle : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤
      max α (max β (4 * K)) * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        8 * Cc * Real.exp (2 * C0) * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        (128 * Cc * (1 + Real.exp C0) * Cs / kappaComb ^ 2) *
          (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) := by
    rw [hid]
    have h1 : α ≤ max α (max β (4 * K)) := le_max_left _ _
    have h2 : β ≤ max α (max β (4 * K)) := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : 4 * K ≤ max α (max β (4 * K)) := (le_max_right _ _).trans (le_max_right _ _)
    have q1 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right h1 hp0.le, mul_le_mul_of_nonneg_right h2 q1,
      mul_le_mul_of_nonneg_right h3 hε0, hB0t]
  have hΛ1 : 4 * (Ax + Ay + Az) + 16 * π * (Ax + Ay) + Ec + 2 * Ar ≤ 1 := hle.trans hΛ
  have h16 : 0 ≤ 16 * π * (Ax + Ay) := by positivity
  have hxy : 4 * (Ax + Ay) ≤ 1 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAx4 : Ax ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAy4 : Ay ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  have hAz4 : Az ≤ 1 / 4 := by linarith only [hΛ1, hAx0, hAy0, hAz0, hEc0, hAr0, h16]
  -- the displacement of the taper curve
  have hA8 : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hn8, hn4, show 0 ≤ 8 / 3 * C0 * Real.exp C0 by positivity]
  have hrel := t1_rel_airy hC0 hS P.toCutoffParams c hnode (Cd := Cs) (Λ := lam c) hdisp
    (n := n) (by omega) (by omega) hA8
  have hAxe : Ax = 24 * Cs / kappaComb * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
      2 * C0 * Real.exp C0 / (n : ℝ) ^ 2 := by rw [hAx, hp]; ring
  have ht : |t1 (n : ℝ) - σ| ≤ Ax * σ := by rw [hAxe, hσdef]; exact hrel
  -- the neighbours
  have hT1 : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ n + n / 3 →
      t1 (k : ℝ) ^ 2 ≤ 4 * Real.exp (2 * C0) * σ ^ 2 := fun k hk1 hk2 => by
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk2' : (k : ℝ) ≤ n + n / 3 := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : (k : ℝ) ≤ n + ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith only [this, h4]
    have hk1' : (n : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
    refine t1_sq_le hS (by linarith only [hn4]) ?_ hσ (by linarith only [hAx4]) ht
    rw [abs_le]; constructor <;> linarith only [hk1', hk2', hn0r]
  have hJ : ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ n + n / 3 →
      |epsU P c k ^ 2 - w (k : ℝ)| ≤ Jb * (kappaComb * airySite1 n) ^ 2 := fun k hk1 hk2 => by
    rw [← hσdef, abs_sub_comm]
    have h1 := hwbr k hk1 (by omega)
    have h2 := hT1 k hk1 hk2
    rw [Real.rpow_neg_one] at h1
    calc |w (k : ℝ) - epsU P c k ^ 2| ≤ _ := h1
      _ ≤ Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) * (4 * Real.exp (2 * C0) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Jb * σ ^ 2 := by rw [hJb]; ring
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
  have hqp : 0 < q := by linarith only [hq34]
  have hηp : 0 < eta P c n := eta_pos_of hcosh
  have hη1 : eta P c n ≤ 1 := by linarith only [hη4]
  have hε : epsU P c n = eta P c n * (t1 (n : ℝ) / q) := by
    rw [hxd n (by omega) (by omega)]
    have : deriv (chiTilde P.toCutoffParams c) n = q * xj1 P.toCutoffParams c n := by
      rw [hqd]; field_simp
    rw [this]; field_simp
  have hQ : epsU P c n ^ 2 = eta P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) := by rw [hε]; ring
  -- 1/Ai'^2
  have hz : |1 / airyAi' (airyZero n) ^ 2 - σ| ≤ Az * σ := by
    have := hinv n hnaN
    rw [hAz, hσdef]; exact this
  have hvp : 0 < 1 / airyAi' (airyZero n) ^ 2 := by
    have := (abs_le.mp hz).1
    nlinarith only [this, hAz4, hσ]
  -- the weight ratio
  have hrho := rho_alg (t := t1 (n : ℝ)) (v := 1 / airyAi' (airyZero n) ^ 2) (σ := σ) (q := q)
    (x := Ax) (y := Ay) (z := Az) hσ ht hq1 hz (by linarith only [hAx4]) (by linarith only [hAy4])
    (by linarith only [hAz4])
  have hu := hrho.2 hxy
  have hu3 : t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2 ≤ 3 := by
    have := (abs_le.mp hu).2; linarith only [this, hxy]
  have hwn : w (n : ℝ) = epsU P c n ^ 2 :=
    hwex n hnn0 (by linarith only [hn3a, hn4]) hnN
  -- the factorisation of `Π_n(0)` and the comb
  have hD : 0 ≤ Cs * lam c := by positivity
  have hSle := hS5.trans hS1
  obtain ⟨R, hPi, hR⟩ := pi0_factor P c (n := n) (by omega) (by omega) hD hN1 hdisp hSle
  have hun : uSite P.toCutoffParams c n = airyZero n := by
    simp only [uSite, hnN, ite_true]
  obtain ⟨Pr, hPr⟩ : ∃ x : ℝ, x = ∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := ⟨_, rfl⟩
  have hPr0 : 0 < Pr := by
    rw [hPr]; exact Finset.prod_pos fun k _ => by positivity
  have hPi' : Pi0 P c n = epsU P c n ^ 2 * (Pr * (1 + R)) / (airyZero 1 - airyZero n) := by
    rw [hPi, hPr, hun]; ring
  have hRle : |R| ≤ Ar := hR.trans (by rw [hAr]; linarith only [hS5])
  have hG : 0 < airyZero 1 - airyZero n := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega : 1 < n)
    linarith only [this]
  have hlogPr : Real.log Pr = ∑ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
      Real.log (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
    rw [hPr]; exact Real.log_prod fun k _ => by positivity
  have hex : ∀ k : ℕ, P.n0 < k → n - n / 3 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      w (k : ℝ) = epsU P c k ^ 2 :=
    fun k hk0 hk1 hk2 => by
      refine hwex k hk0 ?_ hk2
      have h3 : (P.n0 : ℝ) < k := by exact_mod_cast hk0
      linarith only [h3, h3a, ha0]
  have hex0 : ∀ k : ℕ, k ≤ P.n0 → n - n / 3 ≤ k →
      |epsU P c k ^ 2 - w (k : ℝ)| ≤ J0 * (kappaComb * airySite1 n) ^ 2 := fun k hk0 hk1 => by
    rw [← hσdef, hJ0d, div_mul_cancel₀ _ (by positivity)]
    have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hk1' : (n : ℝ) - n / 3 ≤ k := by
      have : ((3 * (n / 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
      push_cast at this
      have h4 : ((n - n / 3 : ℕ) : ℝ) = (n : ℝ) - ((n / 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have h5 : ((n - n / 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
      linarith only [this, h4, h5]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    have hr := ratio_bounds hW.c0 hW.d0 hW.pos hW.b1 (n := (n : ℝ)) (ξ := (k : ℝ))
      (by linarith only [hn4]) (by rw [abs_le]; constructor <;> linarith only [hk1', hkn, hn0r])
    have hwk0 := hW.pos (k : ℝ) (by linarith only [hk1', hn4])
    have e1 := hAk k
    have hwle : w (k : ℝ) ≤ Real.exp C0 * (Cs * lam c) :=
      hr.2.trans (mul_le_mul_of_nonneg_left (by rw [hwn]; exact hAk n) (Real.exp_pos _).le)
    rw [abs_le]; constructor <;> nlinarith only [e1, hwle, hwk0, sq_nonneg (epsU P c k), Real.exp_pos C0, hCs, hlam]
  have hW3 : w (n : ℝ) / (kappaComb * airySite1 n) ^ 2 ≤ Wb := by
    rw [← hσdef, hwn, hQ, hWb]
    have e : eta P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2) / σ ^ 2 =
        eta P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) := by ring
    rw [e]
    have h1 : eta P c n ^ 2 * (t1 (n : ℝ) ^ 2 / q ^ 2 / σ ^ 2) ≤ eta P c n ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hu3 (sq_nonneg _)
    nlinarith only [h1, hη2]
  have hWc : Wb ≤ max 1 (3 * C1) := by
    have h1 := lam_Npow_le P.toCutoffParams hν hc0 hnN'
    rw [hWb]
    have : 3 * C1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ 3 * C1 := by nlinarith only [h1, hC1]
    exact this.trans (le_max_right _ _)
  have hc' := hcomb w w1 w2 (epsU P c) hW n (Nsplit P.toCutoffParams c) P.n0 Wb Jb J0 (Cs * lam c) hn1c hnN
    hnn0 hJb0 hJ00 hW3 hWc hex hex0 hJ hAk
  rw [hwn, ← hσdef] at hc'
  have hProd : |Real.log Pr - 2 * Real.log (Real.sinh (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)) /
      (π * Real.sqrt (epsU P c n ^ 2 / σ ^ 2)))| ≤ Ec := by
    rw [hlogPr, hEc]; exact hc'
  have hslot := cell_slot (Pi := Pi0 P c n) (Q := epsU P c n ^ 2) (Prod := Pr) (R := R)
    (G := airyZero 1 - airyZero n) (v := 1 / airyAi' (airyZero n) ^ 2) (η := eta P c n)
    (t := t1 (n : ℝ)) (q := q) (σ := σ) (x := Ax) (y := Ay) (z := Az)
    (W := epsU P c n ^ 2 / σ ^ 2) (Ec := Ec) (r := Ar) (Ax := Ax) (Ay := Ay) (Az := Az) (Ar := Ar)
    (AE := Ec) hG hvp hηp hη1 hσ hPi' hPr0 hQ ht hq1 hz rfl hProd hRle le_rfl le_rfl le_rfl le_rfl le_rfl hΛ1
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
  have hT : (1 / airyAi' (airyZero n) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero n| - |airyZero 1|)) * coshm1 P c n =
      (1 / airyAi' (airyZero n) ^ 2) ^ 2 * eta P c n ^ 2 *
        (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2 / (airyZero 1 - airyZero n) := by
    rw [hch, habs]; field_simp
  rw [hT]
  refine hslot.trans ?_
  have hT0 : 0 ≤ (1 / airyAi' (airyZero n) ^ 2) ^ 2 * eta P c n ^ 2 *
        (Real.sinh (π * eta P c n) / (π * eta P c n)) ^ 2 / (airyZero 1 - airyZero n) := by
    have : 0 < airyZero 1 - airyZero n := hG
    positivity
  exact mul_le_mul_of_nonneg_right (by linarith only [hle, hΛ]) hT0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cell_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_low

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
