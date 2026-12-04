module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellPair

/-!
# FIVE-U package E7, part 38: the full site sum in one cell (E7.7o)

For `x` in the `x`-cell `[χ̃(n - 1/2), χ̃(n + 1/2)]`, `2 ≤ n ≤ N`, `x ≠ χ̃_n`:
`|Σ_{k=2}^{2N} Ξ_k(x)| ≤ C (λ n^{-1/3} + 1/c)` (`xiDet_cell_total`).  Cells `n ≥ n_1` combine the unpaired ranges
(`xiDet_unpaired`), the central site (`xiDet_central`) and the paired sites (`xiDet_cell_pair`); the finitely many cells
`n < n_1` use the absolute bounds (`xiDet_gap_abs`, constant depending on `n_1`).  The constant depends on the parameters `P`
(through `n_1`, hence `n_0`).  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The three E1 height clauses used by the site estimates. -/
def HeightHyps (P : UpperParams) (Ce c : ℝ) : Prop :=
  (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) ∧
  (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c → eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
  (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c)

lemma lam_cube_le {c : ℝ} (hc : 1 ≤ c) : lam c ^ 3 ≤ c⁻¹ / kTip ^ 2 := by
  have hk := kTip_pos
  have hc0 : 0 < c := by linarith
  have h := UpperE6.lam_cube hc0
  have e : lam c ^ 3 = 1 / ((kTip * c) ^ 2) := by
    field_simp; nlinarith only [h]
  have e2 : c⁻¹ / kTip ^ 2 = 1 / (kTip ^ 2 * c) := by field_simp
  rw [e, e2]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [hc, mul_pos hk hk]

theorem xiDet_central_cell (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c n →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |XiDet P c n x| ≤ C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨ρc, Cc, d1, c1c, hρc, hρcξ, hCc, hd1, hc1c, hcen⟩ := xiDet_central P
  obtain ⟨W, c1w, hW, hc1w, hwd⟩ := chiTilde_cell_width P.toCutoffParams hν
  obtain ⟨c1lm, hc1lm, hlam⟩ := lam_le_of_large (ε := d1 / (W + 1)) (by positivity)
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  have hk := kTip_pos
  refine ⟨Cc * (W + E / kTip ^ 2), max (max (max c1c c1w) (max c1lm c1sd)) c1T, by positivity,
    le_trans hc1c (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hxn hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcc, hcw⟩, hcl, hcsd⟩, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1c hcc
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata n hn (by omega)
  have hn0 : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hr : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hr1 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                                   linarith) (by norm_num)
  have hwn := hwd c hcw n hn hnN x hxL hxR
  have hlw : lam c ≤ d1 / (W + 1) := hlam c hcl
  have hwle : W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ d1 := by
    have h1 : W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ W * lam c := by
      have := mul_le_mul_of_nonneg_left hr1 hl0.le
      nlinarith only [this, hW]
    have h2 : W * lam c ≤ W * (d1 / (W + 1)) := mul_le_mul_of_nonneg_left hlw hW
    have h3 : W * (d1 / (W + 1)) ≤ d1 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith only [hd1, hW]
    linarith
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hnr : (n : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hnN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hKc : 0 < Kw / c := by positivity
  have hN1 : (1 : ℝ) ≤ Nsplit P.toCutoffParams c := by linarith
  obtain ⟨hL1, -, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hb := hcen c hcc (n := n) (x := x) ⟨by linarith [hρc, hy.1], by linarith⟩ ⟨hy.1, by linarith [hy.2]⟩ hxn he0 he8
    (W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ))) hwn hwle
  have hl3 := lam_cube_le hc1
  set q : ℝ := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hr0 : 0 ≤ c⁻¹ := by positivity
  have he3 : epsPrime P c n ^ 2 ≤ E * (c⁻¹ / kTip ^ 2) := he2.trans (mul_le_mul_of_nonneg_left hl3 hE)
  have e : E * (c⁻¹ / kTip ^ 2) = (E / kTip ^ 2) * c⁻¹ := by ring
  rw [e] at he3
  have hE' : 0 ≤ E / kTip ^ 2 := by positivity
  calc |XiDet P c n x| ≤ Cc * (W * q + epsPrime P c n ^ 2) := hb
    _ ≤ Cc * (W * q + (E / kTip ^ 2) * c⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hCc
    _ ≤ Cc * ((W + E / kTip ^ 2) * (q + c⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCc
        nlinarith only [mul_nonneg hW hr0, mul_nonneg hE' hq0]
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_central_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_central_cell

lemma gap_arith {l Lg X β b a d D : ℝ} (hl : 0 < l) (hLg : 0 < Lg) (hX : 0 < X) (hβ : 0 < β) (hβX : β ≤ X)
    (hba : 1 / 2 ≤ b - a) (h : l * (b - a) ≤ Lg * β * D) (hd : D ≤ d) : 1 / (2 * Lg * X) * l ≤ d := by
  have h1 : l / 2 ≤ Lg * β * D := by nlinarith only [h, hl, hba]
  have hD : 0 < D := by
    by_contra hneg
    push Not at hneg
    nlinarith only [h1, hl, mul_pos hLg hβ, mul_nonneg (mul_pos hLg hβ).le (neg_nonneg.2 hneg)]
  have h2 : Lg * β * D ≤ Lg * X * D := by
    have : Lg * β ≤ Lg * X := mul_le_mul_of_nonneg_left hβX hLg.le
    exact mul_le_mul_of_nonneg_right this hD.le
  have h3 : l / 2 ≤ Lg * X * D := h1.trans h2
  have e : 1 / (2 * Lg * X) * l = (l / 2) / (Lg * X) := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith only [h3, hd, mul_pos hLg hX]

theorem xiDet_cell_low (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} (N1 : ℕ) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ N1 → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c n →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x| ≤
          C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨ρu, Cu, c1u, hρu, hρuξ, hCu, hc1u, hun⟩ := xiDet_unpaired P hν hE hB
  obtain ⟨Cc, c1c, hCc, hc1c, hcc⟩ := xiDet_central_cell P hν (Ce := Ce)
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  set X : ℝ := (2 * ((N1 : ℝ) + 1)) ^ (1 / 3 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hδ : 0 < 1 / (2 * Lg * X) := by positivity
  obtain ⟨A, c1a, hA, hc1a, hga⟩ := xiDet_gap_abs P hν (Ce := Ce) hδ
  set T : ℝ := (N1 : ℝ) ^ (1 / 3 : ℝ) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  refine ⟨Cu + Cc + 2 * N1 * A * T, max (max (max c1sd c1u) (max c1c c1l)) (max c1a c1T), by positivity,
    le_trans hc1sd (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN1 hnN hxn hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcsd, hcu⟩, hcc', hcl⟩, hca, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1sd hcsd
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
  obtain ⟨hL1, -, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc xiStar (xiStar + 1) := ⟨by linarith, by linarith⟩
  -- unpaired part
  have hU := hun c hcu (fun k hk2 hk2N => by
      obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
      exact ⟨hy, he0, he8, he2, het⟩) n n hn (by omega) (by omega) x ⟨by linarith [hxw.1], hxw.2⟩ hxL hxR
  have hIco : Ico 2 (n - n) = ∅ := by
    rw [Nat.sub_self]; exact Ico_eq_empty (by omega)
  rw [hIco, sum_empty, zero_add, ← two_mul] at hU
  -- split the sum
  have hsplit : ∑ k ∈ Icc 2 (2 * N), |XiDet P c k x| =
      ∑ k ∈ Icc 2 (2 * n), |XiDet P c k x| + ∑ k ∈ Ioc (2 * n) (2 * N), |XiDet P c k x| := by
    have e1 : Icc 2 (2 * N) = Ioc 1 (2 * N) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    have e2 : Icc 2 (2 * n) = Ioc 1 (2 * n) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    rw [e1, e2, sum_Ioc_consecutive _ (by omega) (by omega)]
  -- the finite part
  have hgapk : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * n → k ≠ n →
      1 / (2 * Lg * X) * lam c ≤ |x - chiTilde P.toCutoffParams c (k : ℝ)| := by
    intro k hk2 hk2n hkn
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk2nr : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk2n
    have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
    have hkN : (k : ℝ) ≤ 2 * N := by linarith
    rcases Nat.lt_or_gt_of_ne hkn with h | h
    · -- k < n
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
    · -- n < k
      have hkn' : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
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
  have hcen := hcc c hcc' ⟨hE1, hCe, hlow⟩ n x hn hnN hxn hxL hxR
  have hmem : n ∈ Icc 2 (2 * n) := by simp only [mem_Icc]; omega
  have hfin : ∑ k ∈ Icc 2 (2 * n), |XiDet P c k x| ≤
      Cc * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) + (2 * n) * (A * lam c) := by
    rw [← add_sum_erase _ _ hmem]
    have h1 : ∑ k ∈ (Icc 2 (2 * n)).erase n, |XiDet P c k x| ≤
        ((Icc 2 (2 * n)).erase n).card * (A * lam c) := by
      have := sum_le_card_nsmul ((Icc 2 (2 * n)).erase n) (fun k => |XiDet P c k x|) (A * lam c) (fun k hk => by
        obtain ⟨hkn, hk'⟩ := mem_erase.1 hk
        obtain ⟨hk2, hk2n⟩ := mem_Icc.1 hk'
        exact hga c hca hE1 hCe hlow k x hk2 (by omega) hxw (hgapk k hk2 hk2n hkn))
      rwa [nsmul_eq_mul] at this
    have h2 : (((Icc 2 (2 * n)).erase n).card : ℝ) ≤ 2 * n := by
      have : ((Icc 2 (2 * n)).erase n).card ≤ 2 * n := by
        refine (card_le_card (erase_subset _ _)).trans ?_
        rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have h3 : ((Icc 2 (2 * n)).erase n).card * (A * lam c) ≤ (2 * n) * (A * lam c) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  -- λ ≤ T q
  have hlq : lam c ≤ T * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    have hnT : (n : ℝ) ^ (1 / 3 : ℝ) ≤ T :=
      Real.rpow_le_rpow hn0.le (by exact_mod_cast hnN1) (by norm_num)
    have hone : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have hr : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
    calc lam c = lam c * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by rw [hone, mul_one]
      _ ≤ lam c * (T * (n : ℝ) ^ (-(1 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnT hr.le) hl0.le
      _ = _ := by ring
  have hr : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  set q : ℝ := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hr0 : 0 ≤ c⁻¹ := by positivity
  have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
  have h4 : (2 * n) * (A * lam c) ≤ 2 * N1 * A * T * q := by
    have : (2 * (n : ℝ)) * (A * lam c) ≤ (2 * N1) * (A * (T * q)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlq hA) (by positivity) (by positivity)
    nlinarith only [this]
  calc |∑ k ∈ Icc 2 (2 * N), XiDet P c k x| ≤ ∑ k ∈ Icc 2 (2 * N), |XiDet P c k x| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [hsplit]
      have : 0 ≤ 2 * (N1 : ℝ) * A * T * c⁻¹ := by positivity
      nlinarith only [hfin, hU, h4, this, hcen]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_low

theorem xiDet_cell_high : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ (C : ℝ) (n1 : ℕ) (c1 : ℝ), 0 ≤ C ∧ 16 ≤ n1 ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (n : ℕ) (x : ℝ), n1 ≤ n → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c n →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x| ≤
          C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨νs0, hνs0, Km, hpair⟩ := xiDet_cell_pair
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), min_le_right _ _, Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  obtain ⟨Cp, n1p, c1p, hCp, hc1p, hpr⟩ := hpair P (hνs.trans (min_le_left _ _)) hK hCI Ce
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨ρu, Cu, c1u, hρu, hρuξ, hCu, hc1u, hun⟩ := xiDet_unpaired P hν hE hB
  obtain ⟨Cc, c1c, hCc, hc1c, hcc⟩ := xiDet_central_cell P hν (Ce := Ce)
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  refine ⟨Cu + Cp + Cc, max n1p 16, max (max (max c1p c1sd) (max c1u c1c)) c1T, by positivity, le_max_right _ _,
    le_trans hc1p (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hxn hxL hxR => ?_⟩
  simp only [max_le_iff] at hc hn
  obtain ⟨⟨⟨hcp, hcsd⟩, hcu, hcc'⟩, hcT⟩ := hc
  obtain ⟨hn1, hn16⟩ := hn
  have hc1 : 1 ≤ c := le_trans hc1p hcp
  have hc0 : 0 < c := by linarith
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by have : (2 : ℕ) ≤ n := by omega
                               exact_mod_cast this
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hN1' : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hL1, -, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc xiStar (xiStar + 1) := ⟨by linarith, by linarith⟩
  have hU := hun c hcu (fun k hk2 hk2N => by
      obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
      exact ⟨hy, he0, he8, he2, het⟩) n (n / 4) (by omega) hnN (by omega) x ⟨by linarith [hxw.1], hxw.2⟩ hxL hxR
  have hn2' : 2 ≤ n := by omega
  have hcen := hcc c hcc' ⟨hE1, hCe, hlow⟩ n x hn2' hnN hxn hxL hxR
  have hpp := hpr c hcp hE1 hCe hlow n x hn1 hnN hxL hxR
  have hsplit := sum_split_cell (fun k => XiDet P c k x) (n := n) (M := n / 4) (N := N) (by omega) (by omega)
    (by omega)
  rw [hsplit]
  set S1 := ∑ k ∈ Ico 2 (n - n / 4), XiDet P c k x
  set S2 := ∑ m ∈ Icc 1 (n / 4), (XiDet P c (n + m) x + XiDet P c (n - m) x)
  set S3 := ∑ k ∈ Ioc (n + n / 4) (2 * N), XiDet P c k x
  have h1 : |S1| ≤ ∑ k ∈ Ico 2 (n - n / 4), |XiDet P c k x| := abs_sum_le_sum_abs _ _
  have h3 : |S3| ≤ ∑ k ∈ Ioc (n + n / 4) (2 * N), |XiDet P c k x| := abs_sum_le_sum_abs _ _
  calc |S1 + (XiDet P c n x + S2) + S3| ≤ |S1 + (XiDet P c n x + S2)| + |S3| := abs_add_le _ _
    _ ≤ |S1| + |XiDet P c n x + S2| + |S3| := by linarith [abs_add_le S1 (XiDet P c n x + S2)]
    _ ≤ |S1| + (|XiDet P c n x| + |S2|) + |S3| := by linarith [abs_add_le (XiDet P c n x) S2]
    _ ≤ _ := by linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_high

theorem xiDet_cell_total : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c n →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x| ≤
          C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, hhigh⟩ := xiDet_cell_high
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  obtain ⟨Ch, n1, c1h, hCh, hn1, hc1h, hh⟩ := hhigh P hP hK hCI Ce
  have hk := kTip_pos
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  obtain ⟨Cl, c1l, hCl, hc1l, hl⟩ := xiDet_cell_low P hν (Ce := Ce) n1
  refine ⟨max Ch Cl, max c1h c1l, le_trans hCh (le_max_left _ _), le_trans hc1h (le_max_left _ _),
    fun c hc hH n x hn hnN hxn hxL hxR => ?_⟩
  have hq : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ := by
    have hc0 : 0 < c := by linarith [le_trans hc1h ((le_max_left _ _).trans hc)]
    have := lam_pos7 hc0
    have : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                                                    linarith) _
    positivity
  by_cases h : n1 ≤ n
  · exact (hh c ((le_max_left _ _).trans hc) hH n x h hnN hxn hxL hxR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)
  · push Not at h
    exact (hl c ((le_max_right _ _).trans hc) hH n x hn h.le hnN hxn hxL hxR).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_total

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The three E1 height clauses used by the site estimates. -/
def HeightHypsOf (D : UpperDatum) (P : UpperParams) (Ce c : ℝ) : Prop :=
  (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) ∧
  (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c → etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
  (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c)


theorem xiDet_central_cellOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c n →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |XiDetOf D P c n x| ≤ C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨ρc, Cc, d1, c1c, hρc, hρcξ, hCc, hd1, hc1c, hcen⟩ := xiDet_centralOf D P
  obtain ⟨W, c1w, hW, hc1w, hwd⟩ := chiTilde_cell_widthOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨c1lm, hc1lm, hlam⟩ := lam_le_of_large (ε := d1 / (W + 1)) (by positivity)
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  have hk := kTip_pos
  refine ⟨Cc * (W + E / kTip ^ 2), max (max (max c1c c1w) (max c1lm c1sd)) c1T, by positivity,
    le_trans hc1c (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hxn hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcc, hcw⟩, hcl, hcsd⟩, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1c hcc
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata n hn (by omega)
  have hn0 : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hr : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hr1 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                                   linarith) (by norm_num)
  have hwn := hwd c hcw n hn hnN x hxL hxR
  have hlw : lam c ≤ d1 / (W + 1) := hlam c hcl
  have hwle : W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ d1 := by
    have h1 : W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ W * lam c := by
      have := mul_le_mul_of_nonneg_left hr1 hl0.le
      nlinarith only [this, hW]
    have h2 : W * lam c ≤ W * (d1 / (W + 1)) := mul_le_mul_of_nonneg_left hlw hW
    have h3 : W * (d1 / (W + 1)) ≤ d1 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith only [hd1, hW]
    linarith
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hnr : (n : ℝ) ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hnN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hKc : 0 < Kw / c := by positivity
  have hN1 : (1 : ℝ) ≤ Nsplit P.toCutoffParams c := by linarith
  obtain ⟨hL1, -, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hb := hcen c hcc (n := n) (x := x) ⟨by linarith [hρc, hy.1], by linarith⟩ ⟨hy.1, by linarith [hy.2]⟩ hxn he0 he8
    (W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ))) hwn hwle
  have hl3 := lam_cube_le hc1
  set q : ℝ := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hr0 : 0 ≤ c⁻¹ := by positivity
  have he3 : epsPrimeOf D P c n ^ 2 ≤ E * (c⁻¹ / kTip ^ 2) := he2.trans (mul_le_mul_of_nonneg_left hl3 hE)
  have e : E * (c⁻¹ / kTip ^ 2) = (E / kTip ^ 2) * c⁻¹ := by ring
  rw [e] at he3
  have hE' : 0 ≤ E / kTip ^ 2 := by positivity
  calc |XiDetOf D P c n x| ≤ Cc * (W * q + epsPrimeOf D P c n ^ 2) := hb
    _ ≤ Cc * (W * q + (E / kTip ^ 2) * c⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hCc
    _ ≤ Cc * ((W + E / kTip ^ 2) * (q + c⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCc
        nlinarith only [mul_nonneg hW hr0, mul_nonneg hE' hq0]
    _ = _ := by ring


theorem xiDet_cell_lowOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} (N1 : ℕ) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ N1 → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c n →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x| ≤
          C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨ρu, Cu, c1u, hρu, hρuξ, hCu, hc1u, hun⟩ := xiDet_unpairedOf D P hν hE hB
  obtain ⟨Cc, c1c, hCc, hc1c, hcc⟩ := xiDet_central_cellOf D P hν (Ce := Ce)
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  set X : ℝ := (2 * ((N1 : ℝ) + 1)) ^ (1 / 3 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hδ : 0 < 1 / (2 * Lg * X) := by positivity
  obtain ⟨A, c1a, hA, hc1a, hga⟩ := xiDet_gap_absOf D P hν (Ce := Ce) hδ
  set T : ℝ := (N1 : ℝ) ^ (1 / 3 : ℝ) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  refine ⟨Cu + Cc + 2 * N1 * A * T, max (max (max c1sd c1u) (max c1c c1l)) (max c1a c1T), by positivity,
    le_trans hc1sd (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN1 hnN hxn hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcsd, hcu⟩, hcc', hcl⟩, hca, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1sd hcsd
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
  obtain ⟨hL1, -, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc xiStar (xiStar + 1) := ⟨by linarith, by linarith⟩
  -- unpaired part
  have hU := hun c hcu (fun k hk2 hk2N => by
      obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
      exact ⟨hy, he0, he8, he2, het⟩) n n hn (by omega) (by omega) x ⟨by linarith [hxw.1], hxw.2⟩ hxL hxR
  have hIco : Ico 2 (n - n) = ∅ := by
    rw [Nat.sub_self]; exact Ico_eq_empty (by omega)
  rw [hIco, sum_empty, zero_add, ← two_mul] at hU
  -- split the sum
  have hsplit : ∑ k ∈ Icc 2 (2 * N), |XiDetOf D P c k x| =
      ∑ k ∈ Icc 2 (2 * n), |XiDetOf D P c k x| + ∑ k ∈ Ioc (2 * n) (2 * N), |XiDetOf D P c k x| := by
    have e1 : Icc 2 (2 * N) = Ioc 1 (2 * N) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    have e2 : Icc 2 (2 * n) = Ioc 1 (2 * n) := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    rw [e1, e2, sum_Ioc_consecutive _ (by omega) (by omega)]
  -- the finite part
  have hgapk : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * n → k ≠ n →
      1 / (2 * Lg * X) * lam c ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := by
    intro k hk2 hk2n hkn
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk2nr : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk2n
    have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
    have hkN : (k : ℝ) ≤ 2 * N := by linarith
    rcases Nat.lt_or_gt_of_ne hkn with h | h
    · -- k < n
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
    · -- n < k
      have hkn' : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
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
  have hcen := hcc c hcc' ⟨hE1, hCe, hlow⟩ n x hn hnN hxn hxL hxR
  have hmem : n ∈ Icc 2 (2 * n) := by simp only [mem_Icc]; omega
  have hfin : ∑ k ∈ Icc 2 (2 * n), |XiDetOf D P c k x| ≤
      Cc * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) + (2 * n) * (A * lam c) := by
    rw [← add_sum_erase _ _ hmem]
    have h1 : ∑ k ∈ (Icc 2 (2 * n)).erase n, |XiDetOf D P c k x| ≤
        ((Icc 2 (2 * n)).erase n).card * (A * lam c) := by
      have := sum_le_card_nsmul ((Icc 2 (2 * n)).erase n) (fun k => |XiDetOf D P c k x|) (A * lam c) (fun k hk => by
        obtain ⟨hkn, hk'⟩ := mem_erase.1 hk
        obtain ⟨hk2, hk2n⟩ := mem_Icc.1 hk'
        exact hga c hca hE1 hCe hlow k x hk2 (by omega) hxw (hgapk k hk2 hk2n hkn))
      rwa [nsmul_eq_mul] at this
    have h2 : (((Icc 2 (2 * n)).erase n).card : ℝ) ≤ 2 * n := by
      have : ((Icc 2 (2 * n)).erase n).card ≤ 2 * n := by
        refine (card_le_card (erase_subset _ _)).trans ?_
        rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have h3 : ((Icc 2 (2 * n)).erase n).card * (A * lam c) ≤ (2 * n) * (A * lam c) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  -- λ ≤ T q
  have hlq : lam c ≤ T * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    have hnT : (n : ℝ) ^ (1 / 3 : ℝ) ≤ T :=
      Real.rpow_le_rpow hn0.le (by exact_mod_cast hnN1) (by norm_num)
    have hone : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have hr : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
    calc lam c = lam c * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by rw [hone, mul_one]
      _ ≤ lam c * (T * (n : ℝ) ^ (-(1 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnT hr.le) hl0.le
      _ = _ := by ring
  have hr : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  set q : ℝ := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hr0 : 0 ≤ c⁻¹ := by positivity
  have hn1r : (n : ℝ) ≤ N1 := by exact_mod_cast hnN1
  have h4 : (2 * n) * (A * lam c) ≤ 2 * N1 * A * T * q := by
    have : (2 * (n : ℝ)) * (A * lam c) ≤ (2 * N1) * (A * (T * q)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlq hA) (by positivity) (by positivity)
    nlinarith only [this]
  calc |∑ k ∈ Icc 2 (2 * N), XiDetOf D P c k x| ≤ ∑ k ∈ Icc 2 (2 * N), |XiDetOf D P c k x| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [hsplit]
      have : 0 ≤ 2 * (N1 : ℝ) * A * T * c⁻¹ := by positivity
      nlinarith only [hfin, hU, h4, this, hcen]


theorem xiDet_cell_highOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ (C : ℝ) (n1 : ℕ) (c1 : ℝ), 0 ≤ C ∧ 16 ≤ n1 ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (n : ℕ) (x : ℝ), n1 ≤ n → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c n →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x| ≤
          C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨νs0, hνs0, Km, hpair⟩ := xiDet_cell_pairOf D
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), min_le_right _ _, Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  obtain ⟨Cp, n1p, c1p, hCp, hc1p, hpr⟩ := hpair P (hνs.trans (min_le_left _ _)) hK hCI Ce
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨ρu, Cu, c1u, hρu, hρuξ, hCu, hc1u, hun⟩ := xiDet_unpairedOf D P hν hE hB
  obtain ⟨Cc, c1c, hCc, hc1c, hcc⟩ := xiDet_central_cellOf D P hν (Ce := Ce)
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  refine ⟨Cu + Cp + Cc, max n1p 16, max (max (max c1p c1sd) (max c1u c1c)) c1T, by positivity, le_max_right _ _,
    le_trans hc1p (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hxn hxL hxR => ?_⟩
  simp only [max_le_iff] at hc hn
  obtain ⟨⟨⟨hcp, hcsd⟩, hcu, hcc'⟩, hcT⟩ := hc
  obtain ⟨hn1, hn16⟩ := hn
  have hc1 : 1 ≤ c := le_trans hc1p hcp
  have hc0 : 0 < c := by linarith
  obtain ⟨hE1, hCe, hlow⟩ := hH
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by have : (2 : ℕ) ≤ n := by omega
                               exact_mod_cast this
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hN1' : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hL1, -, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc xiStar (xiStar + 1) := ⟨by linarith, by linarith⟩
  have hU := hun c hcu (fun k hk2 hk2N => by
      obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
      exact ⟨hy, he0, he8, he2, het⟩) n (n / 4) (by omega) hnN (by omega) x ⟨by linarith [hxw.1], hxw.2⟩ hxL hxR
  have hn2' : 2 ≤ n := by omega
  have hcen := hcc c hcc' ⟨hE1, hCe, hlow⟩ n x hn2' hnN hxn hxL hxR
  have hpp := hpr c hcp hE1 hCe hlow n x hn1 hnN hxL hxR
  have hsplit := sum_split_cell (fun k => XiDetOf D P c k x) (n := n) (M := n / 4) (N := N) (by omega) (by omega)
    (by omega)
  rw [hsplit]
  set S1 := ∑ k ∈ Ico 2 (n - n / 4), XiDetOf D P c k x
  set S2 := ∑ m ∈ Icc 1 (n / 4), (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)
  set S3 := ∑ k ∈ Ioc (n + n / 4) (2 * N), XiDetOf D P c k x
  have h1 : |S1| ≤ ∑ k ∈ Ico 2 (n - n / 4), |XiDetOf D P c k x| := abs_sum_le_sum_abs _ _
  have h3 : |S3| ≤ ∑ k ∈ Ioc (n + n / 4) (2 * N), |XiDetOf D P c k x| := abs_sum_le_sum_abs _ _
  calc |S1 + (XiDetOf D P c n x + S2) + S3| ≤ |S1 + (XiDetOf D P c n x + S2)| + |S3| := abs_add_le _ _
    _ ≤ |S1| + |XiDetOf D P c n x + S2| + |S3| := by linarith [abs_add_le S1 (XiDetOf D P c n x + S2)]
    _ ≤ |S1| + (|XiDetOf D P c n x| + |S2|) + |S3| := by linarith [abs_add_le (XiDetOf D P c n x) S2]
    _ ≤ _ := by linarith


theorem xiDet_cell_totalOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c n →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x| ≤
          C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, hhigh⟩ := xiDet_cell_highOf D
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  obtain ⟨Ch, n1, c1h, hCh, hn1, hc1h, hh⟩ := hhigh P hP hK hCI Ce
  have hk := kTip_pos
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  obtain ⟨Cl, c1l, hCl, hc1l, hl⟩ := xiDet_cell_lowOf D P hν (Ce := Ce) n1
  refine ⟨max Ch Cl, max c1h c1l, le_trans hCh (le_max_left _ _), le_trans hc1h (le_max_left _ _),
    fun c hc hH n x hn hnN hxn hxL hxR => ?_⟩
  have hq : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ := by
    have hc0 : 0 < c := by linarith [le_trans hc1h ((le_max_left _ _).trans hc)]
    have := lam_pos7 hc0
    have : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                                                    linarith) _
    positivity
  by_cases h : n1 ≤ n
  · exact (hh c ((le_max_left _ _).trans hc) hH n x h hnN hxn hxL hxR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)
  · push Not at h
    exact (hl c ((le_max_right _ _).trans hc) hH n x hn h.le hnN hxn hxL hxR).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_central_cellOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_central_cellOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_lowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_lowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_highOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_highOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_totalOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_totalOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
