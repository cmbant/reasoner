module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStarSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData

/-!
# FIVE-U package E7, part 50: the `ξ_*` pair sum over `k ≤ M` (step (b))

`xiDet_xiStar_site`: the per-site bound `|XiDet_k(ξ_*)| ≤ a λ³ + b λ² k^{-2/3}` (as inside `xiDet_xiStar_sum`).
`xiDet_xiStar_sum_M`: for the three `E1` height clauses and every `M ≤ N_split`,
`∑_{k=2}^{M+1} |XiDet_k(ξ_*)| ≤ a λ³ M + 3 b λ² (M+1)^{1/3}`.  With `M ≍ σ̂(x)^{3/2}` this is `O(λ² σ̂(x)^{1/2})`
(using `λ M^{2/3} ≤ C`).  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped

theorem xiDet_xiStar_site (P : UpperParams) {E B K : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c → 0 < c → lam c ≤ 1 →
      ∀ k : ℕ, 2 ≤ k →
        chiTilde P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) →
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ chiTilde P.toCutoffParams c (k : ℝ) - xiStar →
        0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 → epsPrime P c k ^ 2 ≤ E * lam c ^ 3 →
        epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2 →
        |XiDet P c k xiStar| ≤ (C * E + C * B ^ 2 * E ^ 2 * K ^ 2) * lam c ^ 3 +
          (C * B ^ 2 * E * K) * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  have hxs := xiStar_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  refine ⟨Cs, c1s, hCs.le, fun c hcs hc0 hl1 k hk2 hy hdlow he0 he8 he2 het => ?_⟩
  have hl0 : 0 < lam c := lam_pos7 hc0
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

theorem xiDet_xiStar_sum_M (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ a b c1 : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ M : ℕ, M ≤ Nsplit P.toCutoffParams c →
        ∑ k ∈ Icc 2 (M + 1), |XiDet P c k xiStar| ≤
          a * lam c ^ 3 * M + b * lam c ^ 2 * (3 * ((M : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨C, c1p, hC, hsite⟩ := xiDet_xiStar_site P hE hB hLc
  refine ⟨C * E + C * B ^ 2 * E ^ 2 * Lc ^ 2, C * B ^ 2 * E * Lc, max c1s c1p, by positivity, by positivity,
    le_trans hc1s (le_max_left _ _), fun c hc H1 H2 H3 M hM => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hcp : c1p ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1s hcs]
  obtain ⟨hl1, hs⟩ := hsd c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  set a := C * E + C * B ^ 2 * E ^ 2 * Lc ^ 2 with ha
  set b := C * B ^ 2 * E * Lc with hb
  have hper : ∀ k ∈ Icc 2 (M + 1), |XiDet P c k xiStar| ≤ a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
    intro k hk
    obtain ⟨hk2, hkM⟩ := Finset.mem_Icc.1 hk
    have hk2N : k ≤ 2 * Nsplit P.toCutoffParams c := by omega
    obtain ⟨hy, hgap, he0, he8, hEE, hBB⟩ := hs k hk2 hk2N
    exact hsite c hcp hc0 hl1 k hk2 hy hgap he0 he8 hEE hBB
  refine (Finset.sum_le_sum hper).trans ?_
  have hcard : ((M + 1 + 1 - 2 : ℕ) : ℝ) = M := by rw [show M + 1 + 1 - 2 = M by omega]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  have hs3 : ∑ k ∈ Icc 2 (M + 1), (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * ((M + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 (M + 1)) ?_ ?_)
      (UpperE1.sum_rpow_neg_two_thirds_le (M + 1))
    · intro k hk'; simp only [Finset.mem_Icc] at hk' ⊢; omega
    · intro k _ _; positivity
  have hb0 : 0 ≤ b * lam c ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hs3 hb0
  push_cast at this
  nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sum_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sum_M

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_xiStar_siteOf (D : UpperDatum) (P : UpperParams) {E B K : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c → 0 < c → lam c ≤ 1 →
      ∀ k : ℕ, 2 ≤ k →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) →
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - xiStar →
        0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 → epsPrimeOf D P c k ^ 2 ≤ E * lam c ^ 3 →
        epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2 →
        |XiDetOf D P c k xiStar| ≤ (C * E + C * B ^ 2 * E ^ 2 * K ^ 2) * lam c ^ 3 +
          (C * B ^ 2 * E * K) * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  have hxs := xiStar_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  refine ⟨Cs, c1s, hCs.le, fun c hcs hc0 hl1 k hk2 hy hdlow he0 he8 he2 het => ?_⟩
  have hl0 : 0 < lam c := lam_pos7 hc0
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


theorem xiDet_xiStar_sum_MOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ a b c1 : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ M : ℕ, M ≤ Nsplit P.toCutoffParams c →
        ∑ k ∈ Icc 2 (M + 1), |XiDetOf D P c k xiStar| ≤
          a * lam c ^ 3 * M + b * lam c ^ 2 * (3 * ((M : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨C, c1p, hC, hsite⟩ := xiDet_xiStar_siteOf D P hE hB hLc
  refine ⟨C * E + C * B ^ 2 * E ^ 2 * Lc ^ 2, C * B ^ 2 * E * Lc, max c1s c1p, by positivity, by positivity,
    le_trans hc1s (le_max_left _ _), fun c hc H1 H2 H3 M hM => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hcp : c1p ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1s hcs]
  obtain ⟨hl1, hs⟩ := hsd c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  set a := C * E + C * B ^ 2 * E ^ 2 * Lc ^ 2 with ha
  set b := C * B ^ 2 * E * Lc with hb
  have hper : ∀ k ∈ Icc 2 (M + 1), |XiDetOf D P c k xiStar| ≤ a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
    intro k hk
    obtain ⟨hk2, hkM⟩ := Finset.mem_Icc.1 hk
    have hk2N : k ≤ 2 * Nsplit P.toCutoffParams c := by omega
    obtain ⟨hy, hgap, he0, he8, hEE, hBB⟩ := hs k hk2 hk2N
    exact hsite c hcp hc0 hl1 k hk2 hy hgap he0 he8 hEE hBB
  refine (Finset.sum_le_sum hper).trans ?_
  have hcard : ((M + 1 + 1 - 2 : ℕ) : ℝ) = M := by rw [show M + 1 + 1 - 2 = M by omega]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  have hs3 : ∑ k ∈ Icc 2 (M + 1), (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * ((M + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 (M + 1)) ?_ ?_)
      (UpperE1.sum_rpow_neg_two_thirds_le (M + 1))
    · intro k hk'; simp only [Finset.mem_Icc] at hk' ⊢; omega
    · intro k _ _; positivity
  have hb0 : 0 ≤ b * lam c ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hs3 hb0
  push_cast at this
  nlinarith only [this]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_siteOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_siteOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sum_MOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sum_MOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
