module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStarSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData

/-!
# FIVE-U package E7, part 30: the `ξ_*` pair sum over the doubled window `2 ≤ k ≤ 2 N_split`

`xiDet_xiStar_sum` (E7.7f) sums `|XiDet_k(ξ_*)|` over `2 ≤ k ≤ N_split + 1`.  Here the same bound is proved over
`2 ≤ k ≤ 2 N_split` (`xiDet_xiStar_sum2N`), by the same proof: `xiStar_sum_arith` is applied with `N = 2 N_split - 1`
and `ν = 2 ν_0`.  `xiDet_xiStar_sum2N_of_data` combines it with the per-site data `xiDet_site_data` (E7.7i).
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- **`∑_{k=2}^{2N_split} |XiDet_k(ξ_*)| ≤ C/c`** from the per-site data on `2 ≤ k ≤ 2 N_split`: the hypotheses are those
of `xiDet_xiStar_sum` with `N_split + 1` replaced by `2 N_split`.  `C` depends on `(P, E, B, K)` only. -/
theorem xiDet_xiStar_sum2N (P : UpperParams) {E B K : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c →
      lam c ≤ 1 →
      (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTilde P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ chiTilde P.toCutoffParams c (k : ℝ) - xiStar ∧
        0 < epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧ epsPrime P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2) →
      ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c →
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k xiStar| ≤ C / c := by
  have hxs := xiStar_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  have hν : 0 < 2 * P.ν0 := by have := P.ν0_pos; linarith
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := 2 * P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) hν (by positivity) (by positivity)
  refine ⟨Ca, max c1s 1, hCa, fun c hc hl1 hdata hN => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := by
    have := UpperE6.lam_cube hc0
    have hk := kTip_pos
    by_contra h
    push Not at h
    have : lam c ^ 3 ≤ 0 := by nlinarith only [h, sq_nonneg (lam c)]
    nlinarith only [this, UpperE6.lam_cube hc0, mul_pos hk hc0]
  rcases Nat.eq_zero_or_pos (Nsplit P.toCutoffParams c) with h0 | hpos
  · rw [h0, mul_zero, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    exact div_nonneg hCa hc0.le
  · -- `N := 2 N_split - 1`, so `N + 1 = 2 N_split` and `N ≤ 2 ν_0 c`
    have hNle : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) ≤ 2 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := by
      have h1 : (2 * Nsplit P.toCutoffParams c - 1 : ℕ) ≤ 2 * Nsplit P.toCutoffParams c := Nat.sub_le _ _
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2
      linarith
    have hNc : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) ≤ (2 * P.ν0) * c := by
      nlinarith only [hNle, hN]
    have hEq : 2 * Nsplit P.toCutoffParams c - 1 + 1 = 2 * Nsplit P.toCutoffParams c := by omega
    rw [← hEq]
    refine hsum hc1 hNc _ (fun k hk2 hk1 => ?_)
    have hk1' : k ≤ 2 * Nsplit P.toCutoffParams c := by omega
    obtain ⟨hy, hdlow, he0, he8, he2, het⟩ := hdata k hk2 hk1'
    set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
    have hkpos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hkpos (by norm_num)
    have hd0 : 0 < y - xiStar := lt_of_lt_of_le (by positivity) hdlow
    have hxne : xiStar ≠ y := by intro h; linarith
    have hab : |xiStar - y| = y - xiStar := by rw [abs_sub_comm]; exact abs_of_pos hd0
    have hT := hsite c hcs (x := xiStar) ⟨by linarith, by linarith⟩ ⟨hy.1, by linarith [hy.2]⟩ hxne he0 he8
    rw [hab] at hT
    have hsq : (xiStar - y) ^ 2 = (y - xiStar) ^ 2 := by ring
    rw [hsq] at hT
    have hexp : Real.exp (-π * (y - xiStar)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
    have hT' : |XiDet P c k xiStar| ≤ Cs * epsPrime P c k ^ 2 + Cs * ((y - xiStar) + epsPrime P c k ^ 2) *
        (epsTil P c k ^ 2 / (y - xiStar) ^ 2) := by
      refine hT.trans ?_
      have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrime P c k ^ 2)
      nlinarith only [this]
    have := site_arith (C := Cs) (E := E) (B := B) (K := K) (l := lam c) (u := (k : ℝ) ^ (2 / 3 : ℝ))
      (d := y - xiStar) (e := epsPrime P c k) (et := epsTil P c k) hCs.le hE hB hK hl0 hl1 hu hdlow he2 het hT'
    rw [Real.rpow_neg (by positivity)]
    exact this

/-- **The `ξ_*` pair sum on `2 ≤ k ≤ 2 N_split`, from the site data.**  With the three E1 height hypotheses of
`xiDet_site_data` (and `ν_0 ≤ k_tip/10`), `∑_{k=2}^{2N_split} |XiDet_k(ξ_*)| ≤ C/c` for all large `c`.  The hypothesis
`N_split ≤ ν_0 c` of `xiDet_xiStar_sum2N` is automatic (`N_split = ⌊ν_0 c⌋`) and is not assumed.  `C` depends on
`P` and `Ce` only (the constants of `xiDet_site_data`). -/
theorem xiDet_xiStar_sum2N_of_data (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k xiStar| ≤ C / c := by
  obtain ⟨E, B, Lc, c1d, hE, hB, hLc, hc1d, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨C, c1s, hC, hsum⟩ := xiDet_xiStar_sum2N P hE hB hLc
  refine ⟨C, max c1d c1s, hC, fun c hc h1 h2 h3 => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hl1, hdata⟩ := hsd c hcd h1 h2 h3
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1d.trans hcd)
  have hNc : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c := by
    unfold Nsplit
    exact Nat.floor_le (mul_nonneg P.ν0_pos.le hc0.le)
  exact hsum c hcs hl1 hdata hNc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sum2N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sum2N

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sum2N_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sum2N_of_data

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`∑_{k=2}^{2N_split} |XiDet_k(ξ_*)| ≤ C/c`** from the per-site data on `2 ≤ k ≤ 2 N_split`: the hypotheses are those
of `xiDet_xiStar_sum` with `N_split + 1` replaced by `2 N_split`.  `C` depends on `(P, E, B, K)` only. -/
theorem xiDet_xiStar_sum2NOf (D : UpperDatum) (P : UpperParams) {E B K : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c →
      lam c ≤ 1 →
      (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - xiStar ∧
        0 < epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2) →
      ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c →
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k xiStar| ≤ C / c := by
  have hxs := xiStar_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  have hν : 0 < 2 * P.ν0 := by have := P.ν0_pos; linarith
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := 2 * P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) hν (by positivity) (by positivity)
  refine ⟨Ca, max c1s 1, hCa, fun c hc hl1 hdata hN => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := by
    have := UpperE6.lam_cube hc0
    have hk := kTip_pos
    by_contra h
    push Not at h
    have : lam c ^ 3 ≤ 0 := by nlinarith only [h, sq_nonneg (lam c)]
    nlinarith only [this, UpperE6.lam_cube hc0, mul_pos hk hc0]
  rcases Nat.eq_zero_or_pos (Nsplit P.toCutoffParams c) with h0 | hpos
  · rw [h0, mul_zero, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    exact div_nonneg hCa hc0.le
  · -- `N := 2 N_split - 1`, so `N + 1 = 2 N_split` and `N ≤ 2 ν_0 c`
    have hNle : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) ≤ 2 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := by
      have h1 : (2 * Nsplit P.toCutoffParams c - 1 : ℕ) ≤ 2 * Nsplit P.toCutoffParams c := Nat.sub_le _ _
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2
      linarith
    have hNc : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) ≤ (2 * P.ν0) * c := by
      nlinarith only [hNle, hN]
    have hEq : 2 * Nsplit P.toCutoffParams c - 1 + 1 = 2 * Nsplit P.toCutoffParams c := by omega
    rw [← hEq]
    refine hsum hc1 hNc _ (fun k hk2 hk1 => ?_)
    have hk1' : k ≤ 2 * Nsplit P.toCutoffParams c := by omega
    obtain ⟨hy, hdlow, he0, he8, he2, het⟩ := hdata k hk2 hk1'
    set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
    have hkpos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hkpos (by norm_num)
    have hd0 : 0 < y - xiStar := lt_of_lt_of_le (by positivity) hdlow
    have hxne : xiStar ≠ y := by intro h; linarith
    have hab : |xiStar - y| = y - xiStar := by rw [abs_sub_comm]; exact abs_of_pos hd0
    have hT := hsite c hcs (x := xiStar) ⟨by linarith, by linarith⟩ ⟨hy.1, by linarith [hy.2]⟩ hxne he0 he8
    rw [hab] at hT
    have hsq : (xiStar - y) ^ 2 = (y - xiStar) ^ 2 := by ring
    rw [hsq] at hT
    have hexp : Real.exp (-π * (y - xiStar)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
    have hT' : |XiDetOf D P c k xiStar| ≤ Cs * epsPrimeOf D P c k ^ 2 + Cs * ((y - xiStar) + epsPrimeOf D P c k ^ 2) *
        (epsTilOf D P c k ^ 2 / (y - xiStar) ^ 2) := by
      refine hT.trans ?_
      have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrimeOf D P c k ^ 2)
      nlinarith only [this]
    have := site_arith (C := Cs) (E := E) (B := B) (K := K) (l := lam c) (u := (k : ℝ) ^ (2 / 3 : ℝ))
      (d := y - xiStar) (e := epsPrimeOf D P c k) (et := epsTilOf D P c k) hCs.le hE hB hK hl0 hl1 hu hdlow he2 het hT'
    rw [Real.rpow_neg (by positivity)]
    exact this


/-- **The `ξ_*` pair sum on `2 ≤ k ≤ 2 N_split`, from the site data.**  With the three E1 height hypotheses of
`xiDet_site_data` (and `ν_0 ≤ k_tip/10`), `∑_{k=2}^{2N_split} |XiDet_k(ξ_*)| ≤ C/c` for all large `c`.  The hypothesis
`N_split ≤ ν_0 c` of `xiDet_xiStar_sum2N` is automatic (`N_split = ⌊ν_0 c⌋`) and is not assumed.  `C` depends on
`P` and `Ce` only (the constants of `xiDet_site_data`). -/
theorem xiDet_xiStar_sum2N_of_dataOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k xiStar| ≤ C / c := by
  obtain ⟨E, B, Lc, c1d, hE, hB, hLc, hc1d, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨C, c1s, hC, hsum⟩ := xiDet_xiStar_sum2NOf D P hE hB hLc
  refine ⟨C, max c1d c1s, hC, fun c hc h1 h2 h3 => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hl1, hdata⟩ := hsd c hcd h1 h2 h3
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1d.trans hcd)
  have hNc : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c := by
    unfold Nsplit
    exact Nat.floor_le (mul_nonneg P.ν0_pos.le hc0.le)
  exact hsum c hcs hl1 hdata hNc


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sum2NOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sum2NOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sum2N_of_dataOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sum2N_of_dataOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
