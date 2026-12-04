module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellPairRef
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7UnpairedRef

/-!
# FIVE-U package E7, part 57: the cell sum up to a free limit `T` with the refined weights (step (c-rest))

* `xiDet_gap_abs_sq`: sharp version of `xiDet_gap_abs`: `|x - χ̃_k| ≥ δλ ⇒ |Ξ_k(x)| ≤ A λ²` (`site_arith`).
* `xiDet_cell_sumT`: for `x` in the `x`-cell `n`, `2 ≤ n ≤ N`, and `2n ≤ T ≤ 2N`:
  `|∑_{k=2}^{T} Ξ_k(x) - Ξ_n(x)| ≤ C (λ² n^{1/3} + λ³ (n + T) + λ² T^{1/3} + λ n^{-1/3} c⁻¹ (1+log c)²)`.
  Cells `n ≥ n_1` combine `xiDet_unpaired_ref` and `xiDet_cell_pair_ref`; the finitely many cells `n < n_1` use
  `xiDet_gap_abs_sq`.  The central site `Ξ_n` is left out (it is the near-site term of the integral clause).
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_gap_abs_sq (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce δ : ℝ} (hδ : 0 < δ) :
    ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (k : ℕ) (x : ℝ), 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ∈ Set.Icc xiStar (xiStar + 1) →
        δ * lam c ≤ |x - chiTilde P.toCutoffParams c (k : ℝ)| → |XiDet P c k x| ≤ A * lam c ^ 2 := by
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  set K : ℝ := δ⁻¹ with hK
  have hK0 : 0 < K := inv_pos.2 hδ
  refine ⟨(Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) + Cs * B ^ 2 * E * K, max c1s c1sd, by positivity,
    le_trans hc1s (le_max_left _ _), fun c hc hH k x hk2 hk2N hx hd => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hcsd : c1sd ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1s]
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hy'
  have hdpos : 0 < |x - y| := lt_of_lt_of_le (by positivity) hd
  have hxy : x ≠ y := fun h => by rw [h, sub_self, abs_zero] at hdpos; exact lt_irrefl _ hdpos
  have hT := hsite c hcs (k := k) (x := x) ⟨by linarith [hx.1, hρ], by linarith [hx.2]⟩
    ⟨hy.1, by linarith [hy.2]⟩ hxy he0 he8
  have hexp : Real.exp (-π * |x - y|) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hdpos]
  have hT' : |XiDet P c k x| ≤ Cs * epsPrime P c k ^ 2 + Cs * (|x - y| + epsPrime P c k ^ 2) *
      (epsTil P c k ^ 2 / |x - y| ^ 2) := by
    rw [sq_abs] at *
    refine hT.trans ?_
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrime P c k ^ 2)
    nlinarith only [this]
  have he1 : epsPrime P c k ^ 2 ≤ 1 := by nlinarith only [he0, he8]
  have hd' : lam c * 1 / K ≤ |x - y| := by
    have e : lam c * 1 / K = δ * lam c := by rw [hK]; field_simp
    rw [e]; exact hd
  have hb := site_arith (K := K) (u := 1) hCs.le hE hB hK0 hl0 hl1 le_rfl hd' he2 het hT'
  have hl2 : lam c ^ 3 ≤ lam c ^ 2 := by nlinarith only [hl0, hl1]
  have p1 : 0 ≤ Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2 := by positivity
  have e1 : (Cs * B ^ 2 * E * K) * lam c ^ 2 * (1 : ℝ)⁻¹ = (Cs * B ^ 2 * E * K) * lam c ^ 2 := by simp
  rw [e1] at hb
  nlinarith only [hb, mul_le_mul_of_nonneg_left hl2 p1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_gap_abs_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_gap_abs_sq

theorem sum_split_T (f : ℕ → ℝ) {n M T : ℕ} (hM : M ≤ n) (h2 : 2 ≤ n - M) (hT : n + M ≤ T) :
    ∑ k ∈ Icc 2 T, f k = ∑ k ∈ Ico 2 (n - M), f k +
      (f n + ∑ m ∈ Icc 1 M, (f (n + m) + f (n - m))) + ∑ k ∈ Ioc (n + M) T, f k := by
  rw [← sum_middle f n M hM]
  have e1 : Icc 2 T = Ico 2 (n - M) ∪ Icc (n - M) T := by
    ext k; simp only [mem_Icc, mem_union, mem_Ico]; omega
  have e2 : Icc (n - M) T = Icc (n - M) (n + M) ∪ Ioc (n + M) T := by
    ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  rw [e1, sum_union (by rw [disjoint_left]; intro k hk hk'; simp only [mem_Ico, mem_Icc] at hk hk'; omega), e2,
    sum_union (by rw [disjoint_left]; intro k hk hk'; simp only [mem_Ioc, mem_Icc] at hk hk'; omega)]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sum_split_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_split_T

theorem xiDet_cell_sumT : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (n T : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → 2 * n ≤ T → T ≤ 2 * Nsplit P.toCutoffParams c →
        xiStar ≤ x → (2 < n → chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 T, XiDet P c k x - XiDet P c n x| ≤
          C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) + lam c ^ 3 * ((n : ℝ) + T) + lam c ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
            lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
  obtain ⟨νs0, hνs0, Km, hpair⟩ := xiDet_cell_pair_ref
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), min_le_right _ _, Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  obtain ⟨Cp, n1p, c1p, hCp, hc1p, hpr⟩ := hpair P (hνs.trans (min_le_left _ _)) hK hCI Ce
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨ρu, a, b, c1u, hρu, hρuξ, ha, hb, hc1u, hun⟩ := xiDet_unpaired_ref P hν hE hB
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  set N1 : ℕ := max n1p 16 with hN1
  set X : ℝ := (2 * ((N1 : ℝ) + 1)) ^ (1 / 3 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hδ : 0 < 1 / (2 * Lg * X) := by positivity
  obtain ⟨A, c1a, hA, hc1a, hga⟩ := xiDet_gap_abs_sq P hν (Ce := Ce) hδ
  refine ⟨Cp + a + 3 * b + 2 * N1 * A, max (max (max c1p c1sd) (max c1u c1l)) (max c1a c1T), by positivity,
    le_trans hc1p (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n T x hn hnN h2nT hT2N hx0 hxL' hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcp, hcsd⟩, hcu, hcl⟩, hca, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1p hcp
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hN1' : (1 : ℝ) ≤ N := by linarith
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc xiStar (xiStar + 1) := ⟨hx0, by linarith⟩
  have hxu : x ∈ Set.Icc (xiStar - ρu) (xiStar + 1) := ⟨by linarith [hxw.1], hxw.2⟩
  have hdata' : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧ 0 < epsPrime P c k ∧
        epsPrime P c k ≤ 1 / 8 ∧ epsPrime P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2 := fun k hk2 hk2N => by
    obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
    exact ⟨hy, he0, he8, he2, het⟩
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hT0 : 0 ≤ (T : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnT : (0 : ℝ) ≤ (n : ℝ) + T := by positivity
  have hl3 : 0 ≤ lam c ^ 3 := by positivity
  have hl2 : 0 ≤ lam c ^ 2 := by positivity
  have hmis : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) := by
    have := Real.rpow_nonneg hn0.le (-(1 / 3) : ℝ)
    positivity
  set q1 := lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) with hq1
  set q2 := lam c ^ 3 * ((n : ℝ) + T) with hq2
  set q3 := lam c ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) with hq3
  set q4 := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) with hq4
  have hq10 : 0 ≤ q1 := by positivity
  have hq20 : 0 ≤ q2 := by positivity
  have hq30 : 0 ≤ q3 := by positivity
  by_cases hnh : N1 ≤ n
  · -- paired cells
    have hn1p : n1p ≤ n := le_trans (le_max_left _ _) hnh
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hnh
    have hxL := hxL' (by omega)
    have hU := hun c hcu hdata' n (n / 4) T hT2N hn hnN (by omega) x hxu (fun _ => hxL) hxR
    have hpp := hpr c hcp hE1 hCe hlow n x hn1p hnN hxL hxR
    have hsplit := sum_split_T (fun k => XiDet P c k x) (n := n) (M := n / 4) (T := T) (by omega) (by omega)
      (by omega)
    rw [hsplit]
    set S1 := ∑ k ∈ Ico 2 (n - n / 4), XiDet P c k x
    set S2 := ∑ m ∈ Icc 1 (n / 4), (XiDet P c (n + m) x + XiDet P c (n - m) x)
    set S3 := ∑ k ∈ Ioc (n + n / 4) T, XiDet P c k x
    have h1 : |S1| ≤ ∑ k ∈ Ico 2 (n - n / 4), |XiDet P c k x| := abs_sum_le_sum_abs _ _
    have h3 : |S3| ≤ ∑ k ∈ Ioc (n + n / 4) T, |XiDet P c k x| := abs_sum_le_sum_abs _ _
    have e : S1 + (XiDet P c n x + S2) + S3 - XiDet P c n x = S1 + S2 + S3 := by ring
    rw [e]
    calc |S1 + S2 + S3| ≤ |S1| + |S2| + |S3| := by linarith [abs_add_le (S1 + S2) S3, abs_add_le S1 S2]
      _ ≤ _ := by
        have hb' : 0 ≤ b := hb
        have hq1n : 0 ≤ (Cp + a + 3 * b + 2 * N1 * A) := by positivity
        nlinarith only [h1, h3, hU, hpp, hq10, hq20, hq30, hmis, mul_nonneg ha hq10, mul_nonneg ha hq30,
          mul_nonneg ha hmis, mul_nonneg hb' hq10, mul_nonneg hb' hq20, mul_nonneg hb' hq30, mul_nonneg hb' hmis,
          mul_nonneg hCp hq10, mul_nonneg hCp hq20, mul_nonneg hCp hq30, mul_nonneg hCp hmis,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hq10,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hq20,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hq30,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hmis]
  · -- finitely many cells
    push Not at hnh
    have hnN1 : n ≤ N1 := hnh.le
    have hU := hun c hcu hdata' n n T hT2N hn hnN (by omega) x hxu (fun h => absurd h (by omega)) hxR
    have hIco : Ico 2 (n - n) = ∅ := by
      rw [Nat.sub_self]; exact Ico_eq_empty (by omega)
    rw [hIco, sum_empty, zero_add] at hU
    have hsplit : ∑ k ∈ Icc 2 T, XiDet P c k x =
        ∑ k ∈ Icc 2 (2 * n), XiDet P c k x + ∑ k ∈ Ioc (2 * n) T, XiDet P c k x := by
      have e1 : Icc 2 T = Ioc 1 T := by ext k; simp only [mem_Icc, mem_Ioc]; omega
      have e2 : Icc 2 (2 * n) = Ioc 1 (2 * n) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
      rw [e1, e2, sum_Ioc_consecutive _ (by omega) (by omega)]
    have hgapk : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * n → k ≠ n →
        1 / (2 * Lg * X) * lam c ≤ |x - chiTilde P.toCutoffParams c (k : ℝ)| := by
      intro k hk2 hk2n hkn
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hk2nr : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk2n
      have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
      have hkN : (k : ℝ) ≤ 2 * N := by linarith
      rcases Nat.lt_or_gt_of_ne hkn with h | h
      · have hxL := hxL' (by omega)
        have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
        have hg := hgap c hcl (k : ℝ) ((n : ℝ) - 1 / 2) (by linarith) (by linarith) (by linarith)
        have hβ : 0 < ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have hβX : ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) ≤ X :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have hxk : chiTilde P.toCutoffParams c (k : ℝ) ≤ x := by
          by_contra hneg
          push Not at hneg
          have := mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1 / 2 - k)
          nlinarith only [hg, hneg, hxL, mul_pos hLg hβ, this]
        rw [abs_of_nonneg (by linarith)]
        exact gap_arith hl0 hLg hX0 hβ hβX (by linarith) hg (by linarith)
      · have hkn' : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
        have hg := hgap c hcl ((n : ℝ) + 1 / 2) (k : ℝ) (by linarith) (by linarith) hkN
        have hβ : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have hβX : (k : ℝ) ^ (1 / 3 : ℝ) ≤ X := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have hxk : x ≤ chiTilde P.toCutoffParams c (k : ℝ) := by
          by_contra hneg
          push Not at hneg
          have := mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (k : ℝ) - ((n : ℝ) + 1 / 2))
          nlinarith only [hg, hneg, hxR, mul_pos hLg hβ, this]
        rw [abs_of_nonpos (by linarith), neg_sub]
        exact gap_arith hl0 hLg hX0 hβ hβX (by linarith) hg (by linarith)
    have hmem : n ∈ Icc 2 (2 * n) := by simp only [mem_Icc]; omega
    have hfin : |∑ k ∈ Icc 2 (2 * n), XiDet P c k x - XiDet P c n x| ≤ (2 * n) * (A * lam c ^ 2) := by
      have e : ∑ k ∈ Icc 2 (2 * n), XiDet P c k x - XiDet P c n x =
          ∑ k ∈ (Icc 2 (2 * n)).erase n, XiDet P c k x := by
        rw [← add_sum_erase _ _ hmem]; ring
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have := sum_le_card_nsmul ((Icc 2 (2 * n)).erase n) (fun k => |XiDet P c k x|) (A * lam c ^ 2) (fun k hk => by
        obtain ⟨hkn, hk'⟩ := mem_erase.1 hk
        obtain ⟨hk2, hk2n⟩ := mem_Icc.1 hk'
        exact hga c hca ⟨hE1, hCe, hlow⟩ k x hk2 (by omega) hxw (hgapk k hk2 hk2n hkn))
      rw [nsmul_eq_mul] at this
      refine this.trans ?_
      have h2 : (((Icc 2 (2 * n)).erase n).card : ℝ) ≤ 2 * n := by
        have : ((Icc 2 (2 * n)).erase n).card ≤ 2 * n := by
          refine (card_le_card (erase_subset _ _)).trans ?_
          rw [Nat.card_Icc]; omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
    have hone : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h4 : (2 * (n : ℝ)) * (A * lam c ^ 2) ≤ 2 * N1 * A * q1 := by
      have : (2 * (n : ℝ)) * (A * lam c ^ 2) ≤ (2 * N1) * (A * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by nlinarith only [hone, hl2]) hA)
          (by positivity) (by positivity)
      nlinarith only [this]
    have e : ∑ k ∈ Icc 2 T, XiDet P c k x - XiDet P c n x =
        (∑ k ∈ Icc 2 (2 * n), XiDet P c k x - XiDet P c n x) + ∑ k ∈ Ioc (2 * n) T, XiDet P c k x := by
      rw [hsplit]; ring
    rw [e]
    have h3 : |∑ k ∈ Ioc (2 * n) T, XiDet P c k x| ≤ ∑ k ∈ Ioc (2 * n) T, |XiDet P c k x| :=
      abs_sum_le_sum_abs _ _
    have hU' : ∑ k ∈ Ioc (n + n) T, |XiDet P c k x| ≤ a * lam c ^ 3 * ((n : ℝ) + T) +
        b * lam c ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 3 * (T : ℝ) ^ (1 / 3 : ℝ)) := hU
    rw [← two_mul] at hU'
    calc _ ≤ |∑ k ∈ Icc 2 (2 * n), XiDet P c k x - XiDet P c n x| + |∑ k ∈ Ioc (2 * n) T, XiDet P c k x| :=
          abs_add_le _ _
      _ ≤ _ := by
        have hb' : 0 ≤ b := hb
        have e1 : a * lam c ^ 3 * ((n : ℝ) + T) = a * q2 := by rw [hq2]; ring
        have e2 : b * lam c ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 3 * (T : ℝ) ^ (1 / 3 : ℝ)) = b * q1 + 3 * (b * q3) := by
          rw [hq1, hq3]; ring
        rw [e1, e2] at hU'
        have hA2 : 0 ≤ 2 * (N1 : ℝ) * A := by positivity
        linarith only [hfin, h4, h3, hU', mul_nonneg hCp hq10, mul_nonneg hCp hq20, mul_nonneg hCp hq30,
          mul_nonneg hCp hmis, mul_nonneg ha hq10, mul_nonneg ha hq20, mul_nonneg ha hq30, mul_nonneg ha hmis,
          mul_nonneg hb' hq10, mul_nonneg hb' hq20, mul_nonneg hb' hq30, mul_nonneg hb' hmis,
          mul_nonneg hA2 hq20, mul_nonneg hA2 hq30, mul_nonneg hA2 hmis, mul_nonneg hA2 hq10]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_sumT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_sumT

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_gap_abs_sqOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce δ : ℝ} (hδ : 0 < δ) :
    ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (k : ℕ) (x : ℝ), 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ∈ Set.Icc xiStar (xiStar + 1) →
        δ * lam c ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| → |XiDetOf D P c k x| ≤ A * lam c ^ 2 := by
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  set K : ℝ := δ⁻¹ with hK
  have hK0 : 0 < K := inv_pos.2 hδ
  refine ⟨(Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) + Cs * B ^ 2 * E * K, max c1s c1sd, by positivity,
    le_trans hc1s (le_max_left _ _), fun c hc hH k x hk2 hk2N hx hd => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hcsd : c1sd ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1s]
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hy'
  have hdpos : 0 < |x - y| := lt_of_lt_of_le (by positivity) hd
  have hxy : x ≠ y := fun h => by rw [h, sub_self, abs_zero] at hdpos; exact lt_irrefl _ hdpos
  have hT := hsite c hcs (k := k) (x := x) ⟨by linarith [hx.1, hρ], by linarith [hx.2]⟩
    ⟨hy.1, by linarith [hy.2]⟩ hxy he0 he8
  have hexp : Real.exp (-π * |x - y|) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hdpos]
  have hT' : |XiDetOf D P c k x| ≤ Cs * epsPrimeOf D P c k ^ 2 + Cs * (|x - y| + epsPrimeOf D P c k ^ 2) *
      (epsTilOf D P c k ^ 2 / |x - y| ^ 2) := by
    rw [sq_abs] at *
    refine hT.trans ?_
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrimeOf D P c k ^ 2)
    nlinarith only [this]
  have he1 : epsPrimeOf D P c k ^ 2 ≤ 1 := by nlinarith only [he0, he8]
  have hd' : lam c * 1 / K ≤ |x - y| := by
    have e : lam c * 1 / K = δ * lam c := by rw [hK]; field_simp
    rw [e]; exact hd
  have hb := site_arith (K := K) (u := 1) hCs.le hE hB hK0 hl0 hl1 le_rfl hd' he2 het hT'
  have hl2 : lam c ^ 3 ≤ lam c ^ 2 := by nlinarith only [hl0, hl1]
  have p1 : 0 ≤ Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2 := by positivity
  have e1 : (Cs * B ^ 2 * E * K) * lam c ^ 2 * (1 : ℝ)⁻¹ = (Cs * B ^ 2 * E * K) * lam c ^ 2 := by simp
  rw [e1] at hb
  nlinarith only [hb, mul_le_mul_of_nonneg_left hl2 p1]


theorem xiDet_cell_sumTOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (n T : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → 2 * n ≤ T → T ≤ 2 * Nsplit P.toCutoffParams c →
        xiStar ≤ x → (2 < n → chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 T, XiDetOf D P c k x - XiDetOf D P c n x| ≤
          C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) + lam c ^ 3 * ((n : ℝ) + T) + lam c ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) +
            lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
  obtain ⟨νs0, hνs0, Km, hpair⟩ := xiDet_cell_pair_refOf D
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), min_le_right _ _, Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  obtain ⟨Cp, n1p, c1p, hCp, hc1p, hpr⟩ := hpair P (hνs.trans (min_le_left _ _)) hK hCI Ce
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨ρu, a, b, c1u, hρu, hρuξ, ha, hb, hc1u, hun⟩ := xiDet_unpaired_refOf D P hν hE hB
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  set N1 : ℕ := max n1p 16 with hN1
  set X : ℝ := (2 * ((N1 : ℝ) + 1)) ^ (1 / 3 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hδ : 0 < 1 / (2 * Lg * X) := by positivity
  obtain ⟨A, c1a, hA, hc1a, hga⟩ := xiDet_gap_abs_sqOf D P hν (Ce := Ce) hδ
  refine ⟨Cp + a + 3 * b + 2 * N1 * A, max (max (max c1p c1sd) (max c1u c1l)) (max c1a c1T), by positivity,
    le_trans hc1p (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n T x hn hnN h2nT hT2N hx0 hxL' hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcp, hcsd⟩, hcu, hcl⟩, hca, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1p hcp
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hN1' : (1 : ℝ) ≤ N := by linarith
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc xiStar (xiStar + 1) := ⟨hx0, by linarith⟩
  have hxu : x ∈ Set.Icc (xiStar - ρu) (xiStar + 1) := ⟨by linarith [hxw.1], hxw.2⟩
  have hdata' : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧ 0 < epsPrimeOf D P c k ∧
        epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2 := fun k hk2 hk2N => by
    obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
    exact ⟨hy, he0, he8, he2, het⟩
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hT0 : 0 ≤ (T : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnT : (0 : ℝ) ≤ (n : ℝ) + T := by positivity
  have hl3 : 0 ≤ lam c ^ 3 := by positivity
  have hl2 : 0 ≤ lam c ^ 2 := by positivity
  have hmis : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) := by
    have := Real.rpow_nonneg hn0.le (-(1 / 3) : ℝ)
    positivity
  set q1 := lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) with hq1
  set q2 := lam c ^ 3 * ((n : ℝ) + T) with hq2
  set q3 := lam c ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) with hq3
  set q4 := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) with hq4
  have hq10 : 0 ≤ q1 := by positivity
  have hq20 : 0 ≤ q2 := by positivity
  have hq30 : 0 ≤ q3 := by positivity
  by_cases hnh : N1 ≤ n
  · -- paired cells
    have hn1p : n1p ≤ n := le_trans (le_max_left _ _) hnh
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hnh
    have hxL := hxL' (by omega)
    have hU := hun c hcu hdata' n (n / 4) T hT2N hn hnN (by omega) x hxu (fun _ => hxL) hxR
    have hpp := hpr c hcp hE1 hCe hlow n x hn1p hnN hxL hxR
    have hsplit := sum_split_T (fun k => XiDetOf D P c k x) (n := n) (M := n / 4) (T := T) (by omega) (by omega)
      (by omega)
    rw [hsplit]
    set S1 := ∑ k ∈ Ico 2 (n - n / 4), XiDetOf D P c k x
    set S2 := ∑ m ∈ Icc 1 (n / 4), (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)
    set S3 := ∑ k ∈ Ioc (n + n / 4) T, XiDetOf D P c k x
    have h1 : |S1| ≤ ∑ k ∈ Ico 2 (n - n / 4), |XiDetOf D P c k x| := abs_sum_le_sum_abs _ _
    have h3 : |S3| ≤ ∑ k ∈ Ioc (n + n / 4) T, |XiDetOf D P c k x| := abs_sum_le_sum_abs _ _
    have e : S1 + (XiDetOf D P c n x + S2) + S3 - XiDetOf D P c n x = S1 + S2 + S3 := by ring
    rw [e]
    calc |S1 + S2 + S3| ≤ |S1| + |S2| + |S3| := by linarith [abs_add_le (S1 + S2) S3, abs_add_le S1 S2]
      _ ≤ _ := by
        have hb' : 0 ≤ b := hb
        have hq1n : 0 ≤ (Cp + a + 3 * b + 2 * N1 * A) := by positivity
        nlinarith only [h1, h3, hU, hpp, hq10, hq20, hq30, hmis, mul_nonneg ha hq10, mul_nonneg ha hq30,
          mul_nonneg ha hmis, mul_nonneg hb' hq10, mul_nonneg hb' hq20, mul_nonneg hb' hq30, mul_nonneg hb' hmis,
          mul_nonneg hCp hq10, mul_nonneg hCp hq20, mul_nonneg hCp hq30, mul_nonneg hCp hmis,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hq10,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hq20,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hq30,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N1) hA) hmis]
  · -- finitely many cells
    push Not at hnh
    have hnN1 : n ≤ N1 := hnh.le
    have hU := hun c hcu hdata' n n T hT2N hn hnN (by omega) x hxu (fun h => absurd h (by omega)) hxR
    have hIco : Ico 2 (n - n) = ∅ := by
      rw [Nat.sub_self]; exact Ico_eq_empty (by omega)
    rw [hIco, sum_empty, zero_add] at hU
    have hsplit : ∑ k ∈ Icc 2 T, XiDetOf D P c k x =
        ∑ k ∈ Icc 2 (2 * n), XiDetOf D P c k x + ∑ k ∈ Ioc (2 * n) T, XiDetOf D P c k x := by
      have e1 : Icc 2 T = Ioc 1 T := by ext k; simp only [mem_Icc, mem_Ioc]; omega
      have e2 : Icc 2 (2 * n) = Ioc 1 (2 * n) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
      rw [e1, e2, sum_Ioc_consecutive _ (by omega) (by omega)]
    have hgapk : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * n → k ≠ n →
        1 / (2 * Lg * X) * lam c ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := by
      intro k hk2 hk2n hkn
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hk2nr : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk2n
      have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
      have hkN : (k : ℝ) ≤ 2 * N := by linarith
      rcases Nat.lt_or_gt_of_ne hkn with h | h
      · have hxL := hxL' (by omega)
        have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
        have hg := hgap c hcl (k : ℝ) ((n : ℝ) - 1 / 2) (by linarith) (by linarith) (by linarith)
        have hβ : 0 < ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have hβX : ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) ≤ X :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have hxk : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ≤ x := by
          by_contra hneg
          push Not at hneg
          have := mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1 / 2 - k)
          nlinarith only [hg, hneg, hxL, mul_pos hLg hβ, this]
        rw [abs_of_nonneg (by linarith)]
        exact gap_arith hl0 hLg hX0 hβ hβX (by linarith) hg (by linarith)
      · have hkn' : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
        have hg := hgap c hcl ((n : ℝ) + 1 / 2) (k : ℝ) (by linarith) (by linarith) hkN
        have hβ : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have hβX : (k : ℝ) ^ (1 / 3 : ℝ) ≤ X := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have hxk : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
          by_contra hneg
          push Not at hneg
          have := mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (k : ℝ) - ((n : ℝ) + 1 / 2))
          nlinarith only [hg, hneg, hxR, mul_pos hLg hβ, this]
        rw [abs_of_nonpos (by linarith), neg_sub]
        exact gap_arith hl0 hLg hX0 hβ hβX (by linarith) hg (by linarith)
    have hmem : n ∈ Icc 2 (2 * n) := by simp only [mem_Icc]; omega
    have hfin : |∑ k ∈ Icc 2 (2 * n), XiDetOf D P c k x - XiDetOf D P c n x| ≤ (2 * n) * (A * lam c ^ 2) := by
      have e : ∑ k ∈ Icc 2 (2 * n), XiDetOf D P c k x - XiDetOf D P c n x =
          ∑ k ∈ (Icc 2 (2 * n)).erase n, XiDetOf D P c k x := by
        rw [← add_sum_erase _ _ hmem]; ring
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have := sum_le_card_nsmul ((Icc 2 (2 * n)).erase n) (fun k => |XiDetOf D P c k x|) (A * lam c ^ 2) (fun k hk => by
        obtain ⟨hkn, hk'⟩ := mem_erase.1 hk
        obtain ⟨hk2, hk2n⟩ := mem_Icc.1 hk'
        exact hga c hca ⟨hE1, hCe, hlow⟩ k x hk2 (by omega) hxw (hgapk k hk2 hk2n hkn))
      rw [nsmul_eq_mul] at this
      refine this.trans ?_
      have h2 : (((Icc 2 (2 * n)).erase n).card : ℝ) ≤ 2 * n := by
        have : ((Icc 2 (2 * n)).erase n).card ≤ 2 * n := by
          refine (card_le_card (erase_subset _ _)).trans ?_
          rw [Nat.card_Icc]; omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
    have hone : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h4 : (2 * (n : ℝ)) * (A * lam c ^ 2) ≤ 2 * N1 * A * q1 := by
      have : (2 * (n : ℝ)) * (A * lam c ^ 2) ≤ (2 * N1) * (A * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by nlinarith only [hone, hl2]) hA)
          (by positivity) (by positivity)
      nlinarith only [this]
    have e : ∑ k ∈ Icc 2 T, XiDetOf D P c k x - XiDetOf D P c n x =
        (∑ k ∈ Icc 2 (2 * n), XiDetOf D P c k x - XiDetOf D P c n x) + ∑ k ∈ Ioc (2 * n) T, XiDetOf D P c k x := by
      rw [hsplit]; ring
    rw [e]
    have h3 : |∑ k ∈ Ioc (2 * n) T, XiDetOf D P c k x| ≤ ∑ k ∈ Ioc (2 * n) T, |XiDetOf D P c k x| :=
      abs_sum_le_sum_abs _ _
    have hU' : ∑ k ∈ Ioc (n + n) T, |XiDetOf D P c k x| ≤ a * lam c ^ 3 * ((n : ℝ) + T) +
        b * lam c ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 3 * (T : ℝ) ^ (1 / 3 : ℝ)) := hU
    rw [← two_mul] at hU'
    calc _ ≤ |∑ k ∈ Icc 2 (2 * n), XiDetOf D P c k x - XiDetOf D P c n x| + |∑ k ∈ Ioc (2 * n) T, XiDetOf D P c k x| :=
          abs_add_le _ _
      _ ≤ _ := by
        have hb' : 0 ≤ b := hb
        have e1 : a * lam c ^ 3 * ((n : ℝ) + T) = a * q2 := by rw [hq2]; ring
        have e2 : b * lam c ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 3 * (T : ℝ) ^ (1 / 3 : ℝ)) = b * q1 + 3 * (b * q3) := by
          rw [hq1, hq3]; ring
        rw [e1, e2] at hU'
        have hA2 : 0 ≤ 2 * (N1 : ℝ) * A := by positivity
        linarith only [hfin, h4, h3, hU', mul_nonneg hCp hq10, mul_nonneg hCp hq20, mul_nonneg hCp hq30,
          mul_nonneg hCp hmis, mul_nonneg ha hq10, mul_nonneg ha hq20, mul_nonneg ha hq30, mul_nonneg ha hmis,
          mul_nonneg hb' hq10, mul_nonneg hb' hq20, mul_nonneg hb' hq30, mul_nonneg hb' hmis,
          mul_nonneg hA2 hq20, mul_nonneg hA2 hq30, mul_nonneg hA2 hmis, mul_nonneg hA2 hq10]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_gap_abs_sqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_gap_abs_sqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_sumTOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_sumTOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
