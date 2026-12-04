module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellSumT
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiFar
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStarM
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStar2N

/-!
# FIVE-U package E7, part 58: the pointwise bound for `Ξ(x) - Ξ(ξ_*)` on the `x`-cell of site `n` (step (c-rest), cell form)

For `x` in the `x`-cell of site `n` (`2 ≤ n ≤ N`) and `T = min(4n+2, 2N)` (a cell-based `M_x`: no `σ̂`-bookkeeping needed
because `x ≤ χ̃_{n+1/2}`):
`|Σ_{k ≤ 2N} Ξ_k(x) - Σ_{k ≤ 2N} Ξ_k(ξ_*)| ≤ |Ξ_n(x)| + C (λ² n^{1/3} + λ³ n + λ n^{-1/3}(x - ξ_*) + λ n^{-1/3} c⁻¹ (1+log c)²)`
(`xiDet_diff_cell`), from `xiDet_cell_sumT` (sites `≤ T` at `x`), `xiDet_xiStar_sum_M`/`2N` (sites `≤ T` at `ξ_*`) and `xiDet_far_tail`
(sites `> T`).  `cinv_le_cell`: `c⁻¹ ≤ C λ² n^{1/3}` in the cells `n > (N-1)/4`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem cinv_le_cell (P : CutoffParams) : ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ,
    Nsplit P c + 1 < 4 * n + 2 → c⁻¹ ≤ C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hk := kTip_pos
  have hν := P.ν0_pos
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (kTip ^ 4 * (16 / P.ν0) * 2) ^ (1 / 3 : ℝ) + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, max 1 (8 / P.ν0), hC0, le_max_left _ _, fun c hc n hn => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hcN : 8 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hNge := nsplit_ge P (c := c) (by
    have : 2 / P.ν0 ≤ 8 / P.ν0 := by gcongr <;> norm_num
    linarith)
  have hn' : (Nsplit P c : ℝ) + 1 < 4 * n + 2 := by exact_mod_cast hn
  have h8 : 8 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν, mul_comm] at hcN
  have hnr : P.ν0 * c / 16 ≤ (n : ℝ) := by linarith [hNge.2]
  have hn0 : 0 < (n : ℝ) := by nlinarith
  have hl0 := lam_pos7 hc0
  have hcube := UpperE6.lam_cube hc0
  -- compare cubes
  have h3 : (c⁻¹) ^ 3 ≤ (C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 := by
    have e1 : (C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 = C ^ 3 * (lam c ^ 3) ^ 2 * (n : ℝ) := by
      have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      calc (C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 = C ^ 3 * (lam c ^ 3) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = _ := by rw [this]
    have e2 : (lam c ^ 3) = 1 / (kTip * c) ^ 2 := by field_simp; linarith [hcube]
    rw [e1, e2]
    have hC3 : kTip ^ 4 * (16 / P.ν0) * 2 ≤ C ^ 3 := by
      have hR : 0 ≤ kTip ^ 4 * (16 / P.ν0) * 2 := by positivity
      have h1 : (kTip ^ 4 * (16 / P.ν0) * 2) ≤ ((kTip ^ 4 * (16 / P.ν0) * 2) ^ (1 / 3 : ℝ)) ^ 3 := by
        have : ((kTip ^ 4 * (16 / P.ν0) * 2) ^ (1 / 3 : ℝ)) ^ 3 = kTip ^ 4 * (16 / P.ν0) * 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num
        rw [this]
      have h2 : ((kTip ^ 4 * (16 / P.ν0) * 2) ^ (1 / 3 : ℝ)) ≤ C := by rw [hC]; linarith
      exact h1.trans (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h2 3)
    have hnc : (n : ℝ) ≥ P.ν0 * c / 16 := hnr
    rw [inv_pow]
    calc (c ^ 3)⁻¹ ≤ (1 / (kTip * c) ^ 2) ^ 2 * ((kTip ^ 4 * (16 / P.ν0) * 2) * (P.ν0 * c / 16)) := by
          have : (1 / (kTip * c) ^ 2) ^ 2 * ((kTip ^ 4 * (16 / P.ν0) * 2) * (P.ν0 * c / 16)) = 2 * (c ^ 3)⁻¹ := by
            field_simp
          rw [this]
          have : 0 ≤ (c ^ 3)⁻¹ := by positivity
          linarith
      _ ≤ _ := by
          have h0 : 0 ≤ (1 / (kTip * c) ^ 2) ^ 2 := by positivity
          have := mul_le_mul hC3 hnc (by positivity) (by positivity)
          nlinarith only [mul_le_mul_of_nonneg_left this h0]
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h3

theorem xiDet_diff_cell : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        xiStar ≤ x → (2 < n → chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k xiStar| ≤
          |XiDet P c n x| + C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) + lam c ^ 3 * (n : ℝ) +
            lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) +
            lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
  obtain ⟨νs, hνs, hνs10, Km, hsum⟩ := xiDet_cell_sumT
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hk := kTip_pos
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  obtain ⟨Cs, c1s, hCs, hc1s, hs⟩ := hsum P hP hK hCI Ce
  obtain ⟨Cf, c1f, hCf, hc1f, hf⟩ := xiDet_far_tail P hν (Ce := Ce)
  obtain ⟨aM, bM, c1M, haM, hbM, hc1M, hM⟩ := xiDet_xiStar_sum_M P hν (Ce := Ce)
  obtain ⟨C2, c12, hC2, h2N⟩ := xiDet_xiStar_sum2N_of_data P hν (Ce := Ce)
  obtain ⟨Ci, c1i, hCi, hc1i, hci⟩ := cinv_le_cell P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  refine ⟨Cs * 3 + Cs * 6 + Cs + 5 * aM + 6 * bM + C2 * Ci + Cf, max (max (max c1s c1f) (max c1M c12)) (max c1i c1T),
    by positivity, le_trans hc1s (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hxs hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hcf⟩, hcM, hc2⟩, hci', hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hN1' : (1 : ℝ) ≤ N := by linarith
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxs1 : x ≤ xiStar + 1 := by linarith
  set T : ℕ := min (4 * n + 2) (2 * N) with hT
  have hT1 : 2 * n ≤ T := by omega
  have hT2 : T ≤ 2 * N := min_le_right _ _
  have hT3 : T ≤ 4 * n + 2 := min_le_left _ _
  have hA := hs c hcs hH n T x hn hnN hT1 hT2 hxs hxL hxR
  -- exponent arithmetic
  have hTn : (T : ℝ) ≤ 5 * n := by
    have : (T : ℝ) ≤ 4 * n + 2 := by exact_mod_cast hT3
    linarith
  have hTn0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hT13 : (T : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow hTn0 hTn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) hn0.le] at h1
    have h2 : (5 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      have : (5 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 ^ 3 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at this
    nlinarith only [h1, h2, hn13]
  set q1 := lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) with hq1
  set q2 := lam c ^ 3 * (n : ℝ) with hq2
  set q3 := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) with hq3
  set q4 := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) with hq4
  have hq10 : 0 ≤ q1 := by positivity
  have hq20 : 0 ≤ q2 := by positivity
  have hq30 : 0 ≤ q3 := by
    have := Real.rpow_nonneg hn0.le (-(1 / 3) : ℝ)
    have : 0 ≤ x - xiStar := by linarith
    positivity
  have hq40 : 0 ≤ q4 := by
    have := Real.rpow_nonneg hn0.le (-(1 / 3) : ℝ)
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  -- part A in terms of the q's
  have hA' : |∑ k ∈ Icc 2 T, XiDet P c k x - XiDet P c n x| ≤ Cs * (3 * q1 + 6 * q2 + q4) := by
    refine hA.trans (mul_le_mul_of_nonneg_left ?_ hCs)
    have e1 : lam c ^ 3 * ((n : ℝ) + T) ≤ 6 * q2 := by
      rw [hq2]; nlinarith only [hTn, mul_nonneg (pow_nonneg hl0.le 3) hn0.le, pow_nonneg hl0.le 3]
    have e2 : lam c ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * q1 := by
      rw [hq1]; nlinarith only [hT13, pow_nonneg hl0.le 2]
    linarith only [e1, e2]
  -- part B: sites ≤ T at ξ*
  have hB : ∑ k ∈ Icc 2 T, |XiDet P c k xiStar| ≤ (5 * aM + 6 * bM + C2 * Ci) * (q1 + q2) := by
    by_cases hTN : T ≤ N + 1
    · have hM' := hM c hcM hH.1 hH.2.1 hH.2.2 (T - 1) (by omega)
      have e : T - 1 + 1 = T := by omega
      rw [e] at hM'
      have hTm : ((T - 1 : ℕ) : ℝ) ≤ 5 * n := by
        have : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
        linarith
      have hTm' : (((T - 1 : ℕ) : ℝ) + 1) = T := by
        have : ((T - 1 : ℕ) : ℝ) + 1 = ((T - 1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, e]
      rw [hTm'] at hM'
      refine hM'.trans ?_
      have e1 : aM * lam c ^ 3 * ((T - 1 : ℕ) : ℝ) ≤ 5 * aM * q2 := by
        rw [hq2]; nlinarith only [hTm, mul_nonneg haM (pow_nonneg hl0.le 3), pow_nonneg hl0.le 3, haM]
      have e2 : bM * lam c ^ 2 * (3 * (T : ℝ) ^ (1 / 3 : ℝ)) ≤ 6 * bM * q1 := by
        rw [hq1]; nlinarith only [hT13, mul_nonneg hbM (pow_nonneg hl0.le 2), pow_nonneg hl0.le 2, hbM]
      have p1 : 0 ≤ C2 * Ci * (q1 + q2) := by positivity
      nlinarith only [e1, e2, p1, mul_nonneg haM hq10, mul_nonneg hbM hq20]
    · push Not at hTN
      have hsub : ∑ k ∈ Icc 2 T, |XiDet P c k xiStar| ≤ ∑ k ∈ Icc 2 (2 * N), |XiDet P c k xiStar| :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hT2) (fun _ _ _ => abs_nonneg _)
      have h2' := h2N c hc2 hH.1 hH.2.1 hH.2.2
      have hNT : N + 1 < 4 * n + 2 := by omega
      have hc' := hci c hci' n hNT
      have e : C2 / c = C2 * c⁻¹ := div_eq_mul_inv _ _
      have p1 : 0 ≤ C2 * (Ci * q1) := by positivity
      have : C2 * c⁻¹ ≤ C2 * (Ci * q1) := mul_le_mul_of_nonneg_left hc' hC2
      nlinarith only [hsub, h2', e, this, p1, mul_nonneg hC2 hq20, mul_nonneg (mul_nonneg hC2 hCi.le) hq20,
        mul_nonneg haM hq10, mul_nonneg hbM hq10, mul_nonneg haM hq20, mul_nonneg hbM hq20]
  -- part C: sites > T
  have hC : ∑ k ∈ Ioc T (2 * N), |XiDet P c k x - XiDet P c k xiStar| ≤ Cf * q3 := by
    by_cases hT2N : T = 2 * N
    · rw [hT2N, Ioc_self, sum_empty]; positivity
    · have hT4 : T = 4 * n + 2 := by omega
      have h := hf c hcf hH.1 hH.2.1 hH.2.2 ((n : ℝ) + 1 / 2) T x (by linarith)
        (by rw [hT4]; push_cast; linarith) hxs hxs1 hxR
      refine h.trans ?_
      have hpow : ((T : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hn0 (by
          have : (2 * n : ℝ) ≤ T := by exact_mod_cast hT1
          linarith) (by norm_num)
      have hx0 : 0 ≤ x - xiStar := by linarith
      rw [hq3]
      nlinarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg hx0 hl0.le), hCf]
  -- assemble
  have hsplit : ∑ k ∈ Icc 2 (2 * N), XiDet P c k x - ∑ k ∈ Icc 2 (2 * N), XiDet P c k xiStar =
      (∑ k ∈ Icc 2 T, XiDet P c k x - ∑ k ∈ Icc 2 T, XiDet P c k xiStar) +
        ∑ k ∈ Ioc T (2 * N), (XiDet P c k x - XiDet P c k xiStar) := by
    have e1 : Icc 2 (2 * N) = Ioc 1 (2 * N) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    have e2 : Icc 2 T = Ioc 1 T := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    rw [e1, e2, ← sum_Ioc_consecutive _ (by omega : 1 ≤ T) hT2, ← sum_Ioc_consecutive _ (by omega : 1 ≤ T) hT2,
      sum_sub_distrib]
    ring
  rw [hsplit]
  have h1 : |∑ k ∈ Icc 2 T, XiDet P c k xiStar| ≤ ∑ k ∈ Icc 2 T, |XiDet P c k xiStar| := abs_sum_le_sum_abs _ _
  have h2 : |∑ k ∈ Ioc T (2 * N), (XiDet P c k x - XiDet P c k xiStar)| ≤
      ∑ k ∈ Ioc T (2 * N), |XiDet P c k x - XiDet P c k xiStar| := abs_sum_le_sum_abs _ _
  have h3 : |∑ k ∈ Icc 2 T, XiDet P c k x - ∑ k ∈ Icc 2 T, XiDet P c k xiStar| ≤
      |∑ k ∈ Icc 2 T, XiDet P c k x - XiDet P c n x| + |XiDet P c n x| + |∑ k ∈ Icc 2 T, XiDet P c k xiStar| := by
    have e : ∑ k ∈ Icc 2 T, XiDet P c k x - ∑ k ∈ Icc 2 T, XiDet P c k xiStar =
        (∑ k ∈ Icc 2 T, XiDet P c k x - XiDet P c n x) + XiDet P c n x - ∑ k ∈ Icc 2 T, XiDet P c k xiStar := by ring
    rw [e]
    calc _ ≤ |(∑ k ∈ Icc 2 T, XiDet P c k x - XiDet P c n x) + XiDet P c n x| + |∑ k ∈ Icc 2 T, XiDet P c k xiStar| :=
          abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (∑ k ∈ Icc 2 T, XiDet P c k x - XiDet P c n x) (XiDet P c n x)]
  have hfin := abs_add_le (∑ k ∈ Icc 2 T, XiDet P c k x - ∑ k ∈ Icc 2 T, XiDet P c k xiStar)
    (∑ k ∈ Ioc T (2 * N), (XiDet P c k x - XiDet P c k xiStar))
  have hKB : 0 ≤ 5 * aM + 6 * bM + C2 * Ci := by positivity
  linarith only [hfin, h1, h2, h3, hA', hB, hC, mul_nonneg hCs hq10, mul_nonneg hCs hq20, mul_nonneg hCs hq30, mul_nonneg hCs hq40, mul_nonneg hKB hq30, mul_nonneg hKB hq40, mul_nonneg hCf.le hq10,
    mul_nonneg hCf.le hq20, mul_nonneg hCf.le hq40, mul_nonneg hCf.le hq30]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_cell

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cinv_le_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cinv_le_cell

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_diff_cellOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        xiStar ≤ x → (2 < n → chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k xiStar| ≤
          |XiDetOf D P c n x| + C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) + lam c ^ 3 * (n : ℝ) +
            lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) +
            lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
  obtain ⟨νs, hνs, hνs10, Km, hsum⟩ := xiDet_cell_sumTOf D
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hk := kTip_pos
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  obtain ⟨Cs, c1s, hCs, hc1s, hs⟩ := hsum P hP hK hCI Ce
  obtain ⟨Cf, c1f, hCf, hc1f, hf⟩ := xiDet_far_tailOf D P hν (Ce := Ce)
  obtain ⟨aM, bM, c1M, haM, hbM, hc1M, hM⟩ := xiDet_xiStar_sum_MOf D P hν (Ce := Ce)
  obtain ⟨C2, c12, hC2, h2N⟩ := xiDet_xiStar_sum2N_of_dataOf D P hν (Ce := Ce)
  obtain ⟨Ci, c1i, hCi, hc1i, hci⟩ := cinv_le_cell P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  refine ⟨Cs * 3 + Cs * 6 + Cs + 5 * aM + 6 * bM + C2 * Ci + Cf, max (max (max c1s c1f) (max c1M c12)) (max c1i c1T),
    by positivity, le_trans hc1s (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hxs hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hcf⟩, hcM, hc2⟩, hci', hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hN1' : (1 : ℝ) ≤ N := by linarith
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxs1 : x ≤ xiStar + 1 := by linarith
  set T : ℕ := min (4 * n + 2) (2 * N) with hT
  have hT1 : 2 * n ≤ T := by omega
  have hT2 : T ≤ 2 * N := min_le_right _ _
  have hT3 : T ≤ 4 * n + 2 := min_le_left _ _
  have hA := hs c hcs hH n T x hn hnN hT1 hT2 hxs hxL hxR
  -- exponent arithmetic
  have hTn : (T : ℝ) ≤ 5 * n := by
    have : (T : ℝ) ≤ 4 * n + 2 := by exact_mod_cast hT3
    linarith
  have hTn0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hT13 : (T : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow hTn0 hTn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) hn0.le] at h1
    have h2 : (5 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      have : (5 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 ^ 3 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at this
    nlinarith only [h1, h2, hn13]
  set q1 := lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) with hq1
  set q2 := lam c ^ 3 * (n : ℝ) with hq2
  set q3 := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) with hq3
  set q4 := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) with hq4
  have hq10 : 0 ≤ q1 := by positivity
  have hq20 : 0 ≤ q2 := by positivity
  have hq30 : 0 ≤ q3 := by
    have := Real.rpow_nonneg hn0.le (-(1 / 3) : ℝ)
    have : 0 ≤ x - xiStar := by linarith
    positivity
  have hq40 : 0 ≤ q4 := by
    have := Real.rpow_nonneg hn0.le (-(1 / 3) : ℝ)
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  -- part A in terms of the q's
  have hA' : |∑ k ∈ Icc 2 T, XiDetOf D P c k x - XiDetOf D P c n x| ≤ Cs * (3 * q1 + 6 * q2 + q4) := by
    refine hA.trans (mul_le_mul_of_nonneg_left ?_ hCs)
    have e1 : lam c ^ 3 * ((n : ℝ) + T) ≤ 6 * q2 := by
      rw [hq2]; nlinarith only [hTn, mul_nonneg (pow_nonneg hl0.le 3) hn0.le, pow_nonneg hl0.le 3]
    have e2 : lam c ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * q1 := by
      rw [hq1]; nlinarith only [hT13, pow_nonneg hl0.le 2]
    linarith only [e1, e2]
  -- part B: sites ≤ T at ξ*
  have hB : ∑ k ∈ Icc 2 T, |XiDetOf D P c k xiStar| ≤ (5 * aM + 6 * bM + C2 * Ci) * (q1 + q2) := by
    by_cases hTN : T ≤ N + 1
    · have hM' := hM c hcM hH.1 hH.2.1 hH.2.2 (T - 1) (by omega)
      have e : T - 1 + 1 = T := by omega
      rw [e] at hM'
      have hTm : ((T - 1 : ℕ) : ℝ) ≤ 5 * n := by
        have : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
        linarith
      have hTm' : (((T - 1 : ℕ) : ℝ) + 1) = T := by
        have : ((T - 1 : ℕ) : ℝ) + 1 = ((T - 1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, e]
      rw [hTm'] at hM'
      refine hM'.trans ?_
      have e1 : aM * lam c ^ 3 * ((T - 1 : ℕ) : ℝ) ≤ 5 * aM * q2 := by
        rw [hq2]; nlinarith only [hTm, mul_nonneg haM (pow_nonneg hl0.le 3), pow_nonneg hl0.le 3, haM]
      have e2 : bM * lam c ^ 2 * (3 * (T : ℝ) ^ (1 / 3 : ℝ)) ≤ 6 * bM * q1 := by
        rw [hq1]; nlinarith only [hT13, mul_nonneg hbM (pow_nonneg hl0.le 2), pow_nonneg hl0.le 2, hbM]
      have p1 : 0 ≤ C2 * Ci * (q1 + q2) := by positivity
      nlinarith only [e1, e2, p1, mul_nonneg haM hq10, mul_nonneg hbM hq20]
    · push Not at hTN
      have hsub : ∑ k ∈ Icc 2 T, |XiDetOf D P c k xiStar| ≤ ∑ k ∈ Icc 2 (2 * N), |XiDetOf D P c k xiStar| :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hT2) (fun _ _ _ => abs_nonneg _)
      have h2' := h2N c hc2 hH.1 hH.2.1 hH.2.2
      have hNT : N + 1 < 4 * n + 2 := by omega
      have hc' := hci c hci' n hNT
      have e : C2 / c = C2 * c⁻¹ := div_eq_mul_inv _ _
      have p1 : 0 ≤ C2 * (Ci * q1) := by positivity
      have : C2 * c⁻¹ ≤ C2 * (Ci * q1) := mul_le_mul_of_nonneg_left hc' hC2
      nlinarith only [hsub, h2', e, this, p1, mul_nonneg hC2 hq20, mul_nonneg (mul_nonneg hC2 hCi.le) hq20,
        mul_nonneg haM hq10, mul_nonneg hbM hq10, mul_nonneg haM hq20, mul_nonneg hbM hq20]
  -- part C: sites > T
  have hC : ∑ k ∈ Ioc T (2 * N), |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤ Cf * q3 := by
    by_cases hT2N : T = 2 * N
    · rw [hT2N, Ioc_self, sum_empty]; positivity
    · have hT4 : T = 4 * n + 2 := by omega
      have h := hf c hcf hH.1 hH.2.1 hH.2.2 ((n : ℝ) + 1 / 2) T x (by linarith)
        (by rw [hT4]; push_cast; linarith) hxs hxs1 hxR
      refine h.trans ?_
      have hpow : ((T : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hn0 (by
          have : (2 * n : ℝ) ≤ T := by exact_mod_cast hT1
          linarith) (by norm_num)
      have hx0 : 0 ≤ x - xiStar := by linarith
      rw [hq3]
      nlinarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg hx0 hl0.le), hCf]
  -- assemble
  have hsplit : ∑ k ∈ Icc 2 (2 * N), XiDetOf D P c k x - ∑ k ∈ Icc 2 (2 * N), XiDetOf D P c k xiStar =
      (∑ k ∈ Icc 2 T, XiDetOf D P c k x - ∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar) +
        ∑ k ∈ Ioc T (2 * N), (XiDetOf D P c k x - XiDetOf D P c k xiStar) := by
    have e1 : Icc 2 (2 * N) = Ioc 1 (2 * N) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    have e2 : Icc 2 T = Ioc 1 T := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    rw [e1, e2, ← sum_Ioc_consecutive _ (by omega : 1 ≤ T) hT2, ← sum_Ioc_consecutive _ (by omega : 1 ≤ T) hT2,
      sum_sub_distrib]
    ring
  rw [hsplit]
  have h1 : |∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar| ≤ ∑ k ∈ Icc 2 T, |XiDetOf D P c k xiStar| := abs_sum_le_sum_abs _ _
  have h2 : |∑ k ∈ Ioc T (2 * N), (XiDetOf D P c k x - XiDetOf D P c k xiStar)| ≤
      ∑ k ∈ Ioc T (2 * N), |XiDetOf D P c k x - XiDetOf D P c k xiStar| := abs_sum_le_sum_abs _ _
  have h3 : |∑ k ∈ Icc 2 T, XiDetOf D P c k x - ∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar| ≤
      |∑ k ∈ Icc 2 T, XiDetOf D P c k x - XiDetOf D P c n x| + |XiDetOf D P c n x| + |∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar| := by
    have e : ∑ k ∈ Icc 2 T, XiDetOf D P c k x - ∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar =
        (∑ k ∈ Icc 2 T, XiDetOf D P c k x - XiDetOf D P c n x) + XiDetOf D P c n x - ∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar := by ring
    rw [e]
    calc _ ≤ |(∑ k ∈ Icc 2 T, XiDetOf D P c k x - XiDetOf D P c n x) + XiDetOf D P c n x| + |∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar| :=
          abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (∑ k ∈ Icc 2 T, XiDetOf D P c k x - XiDetOf D P c n x) (XiDetOf D P c n x)]
  have hfin := abs_add_le (∑ k ∈ Icc 2 T, XiDetOf D P c k x - ∑ k ∈ Icc 2 T, XiDetOf D P c k xiStar)
    (∑ k ∈ Ioc T (2 * N), (XiDetOf D P c k x - XiDetOf D P c k xiStar))
  have hKB : 0 ≤ 5 * aM + 6 * bM + C2 * Ci := by positivity
  linarith only [hfin, h1, h2, h3, hA', hB, hC, mul_nonneg hCs hq10, mul_nonneg hCs hq20, mul_nonneg hCs hq30, mul_nonneg hCs hq40, mul_nonneg hKB hq30, mul_nonneg hKB hq40, mul_nonneg hCf.le hq10,
    mul_nonneg hCf.le hq20, mul_nonneg hCf.le hq40, mul_nonneg hCf.le hq30]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_cellOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_cellOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
