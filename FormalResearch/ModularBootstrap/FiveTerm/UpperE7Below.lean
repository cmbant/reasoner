module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Spacing
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellRatio

/-!
# FIVE-U package E7, part 36: the lobe and the first cell (E7.7m)

`xiDet_sum_below`: for `x ≤ χ̃(3/2)` in the window (the lobe `x < ξ_*` and the cell `n = 1`), every site `k ≥ 2` has
`χ̃_k - x ≥ λ k^{2/3}/K` (`chiTilde_gap`), and `Σ_{k=2}^{2N} |Ξ_k(x)| ≤ C/c`: the per-site bound of `xiDet_xiStar_sum`
with `ξ_*` replaced by `x`, summed over all sites of the window splitting.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_sum_below (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) → x ≤ chiTilde P.toCutoffParams c (3 / 2 : ℝ) →
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k x| ≤ C / c := by
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  have hν0 := P.ν0_pos
  set K : ℝ := 4 * Lg with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := 2 * P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) (by positivity) (by positivity) (by positivity)
  refine ⟨ρ, Ca, max (max c1s c1l) (max c1sd (2 / P.ν0)), hρ, hρξ, hCa,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hE1 hCe hlow x hx hxle => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcl⟩, hcsd, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set Ns := Nsplit P.toCutoffParams c with hNs
  have hNge := nsplit_ge P.toCutoffParams hcν
  have hNs1 : 1 ≤ Ns := by exact_mod_cast hNge.1
  have hNle : (Ns : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hidx : 2 * Ns - 1 + 1 = 2 * Ns := by omega
  rw [← hidx]
  refine hsum hc1 (N := 2 * Ns - 1) ?_ _ (fun k hk2 hk1 => ?_)
  · have : ((2 * Ns - 1 : ℕ) : ℝ) ≤ 2 * Ns := by
      have : 2 * Ns - 1 ≤ 2 * Ns := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hk2N : k ≤ 2 * Ns := by omega
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  have hkpos : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hkN : (k : ℝ) ≤ 2 * Ns := by exact_mod_cast hk2N
  -- the gap
  have hg := hgap c hcl (3 / 2 : ℝ) (k : ℝ) (by norm_num) (by linarith) hkN
  have hq3 : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hcube : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) = k := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hdlow : lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ y - x := by
    rw [div_le_iff₀ hK0]
    have h1 : y - chiTilde P.toCutoffParams c (3 / 2 : ℝ) ≤ y - x := by linarith
    have h2 : lam c * ((k : ℝ) - 3 / 2) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine hg.trans ?_
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    -- λ k^{2/3} (4 Lg) ... : multiply by k^{2/3}
    have h3 : lam c * ((k : ℝ) / 4) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith) hl0.le) h2
    have h4 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * (K * (k : ℝ) ^ (1 / 3 : ℝ)) := by
      have e1 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) = lam c * k := by
        rw [mul_assoc, mul_comm ((k : ℝ) ^ (2 / 3 : ℝ)), hcube]
      rw [e1, hK]
      nlinarith only [h3]
    exact le_of_mul_le_mul_right (by linarith [h4, mul_comm (y - x) (K * (k : ℝ) ^ (1 / 3 : ℝ))] : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * K * (k : ℝ) ^ (1 / 3 : ℝ)) hq3
  have hd0 : 0 < y - x := lt_of_lt_of_le (by positivity) hdlow
  have hxne : x ≠ y := by intro h; linarith
  have hab : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos hd0
  have hT := hsite c hcs (k := k) (x := x) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxne he0 he8
  rw [hab] at hT
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [hsq] at hT
  have hexp : Real.exp (-π * (y - x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
  have hT' : |XiDet P c k x| ≤ Cs * epsPrime P c k ^ 2 + Cs * ((y - x) + epsPrime P c k ^ 2) *
      (epsTil P c k ^ 2 / (y - x) ^ 2) := by
    refine hT.trans ?_
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrime P c k ^ 2)
    nlinarith only [this]
  have := site_arith (C := Cs) (E := E) (B := B) (K := K) (l := lam c) (u := (k : ℝ) ^ (2 / 3 : ℝ))
    (d := y - x) (e := epsPrime P c k) (et := epsTil P c k) hCs.le hE hB hK0 hl0 hl1 hu hdlow he2 het hT'
  rw [Real.rpow_neg (by positivity)]
  exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_below

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_sum_belowOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (3 / 2 : ℝ) →
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x| ≤ C / c := by
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  have hν0 := P.ν0_pos
  set K : ℝ := 4 * Lg with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := 2 * P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) (by positivity) (by positivity) (by positivity)
  refine ⟨ρ, Ca, max (max c1s c1l) (max c1sd (2 / P.ν0)), hρ, hρξ, hCa,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hE1 hCe hlow x hx hxle => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcl⟩, hcsd, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hl1, hdata⟩ := hsd c hcsd hE1 hCe hlow
  set Ns := Nsplit P.toCutoffParams c with hNs
  have hNge := nsplit_ge P.toCutoffParams hcν
  have hNs1 : 1 ≤ Ns := by exact_mod_cast hNge.1
  have hNle : (Ns : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hidx : 2 * Ns - 1 + 1 = 2 * Ns := by omega
  rw [← hidx]
  refine hsum hc1 (N := 2 * Ns - 1) ?_ _ (fun k hk2 hk1 => ?_)
  · have : ((2 * Ns - 1 : ℕ) : ℝ) ≤ 2 * Ns := by
      have : 2 * Ns - 1 ≤ 2 * Ns := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hk2N : k ≤ 2 * Ns := by omega
  obtain ⟨hy, -, he0, he8, he2, het⟩ := hdata k hk2 hk2N
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  have hkpos : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hkN : (k : ℝ) ≤ 2 * Ns := by exact_mod_cast hk2N
  -- the gap
  have hg := hgap c hcl (3 / 2 : ℝ) (k : ℝ) (by norm_num) (by linarith) hkN
  have hq3 : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hcube : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) = k := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hdlow : lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ y - x := by
    rw [div_le_iff₀ hK0]
    have h1 : y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (3 / 2 : ℝ) ≤ y - x := by linarith
    have h2 : lam c * ((k : ℝ) - 3 / 2) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine hg.trans ?_
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    -- λ k^{2/3} (4 Lg) ... : multiply by k^{2/3}
    have h3 : lam c * ((k : ℝ) / 4) ≤ Lg * (k : ℝ) ^ (1 / 3 : ℝ) * (y - x) := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith) hl0.le) h2
    have h4 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * (K * (k : ℝ) ^ (1 / 3 : ℝ)) := by
      have e1 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) = lam c * k := by
        rw [mul_assoc, mul_comm ((k : ℝ) ^ (2 / 3 : ℝ)), hcube]
      rw [e1, hK]
      nlinarith only [h3]
    exact le_of_mul_le_mul_right (by linarith [h4, mul_comm (y - x) (K * (k : ℝ) ^ (1 / 3 : ℝ))] : lam c * (k : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ (y - x) * K * (k : ℝ) ^ (1 / 3 : ℝ)) hq3
  have hd0 : 0 < y - x := lt_of_lt_of_le (by positivity) hdlow
  have hxne : x ≠ y := by intro h; linarith
  have hab : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos hd0
  have hT := hsite c hcs (k := k) (x := x) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxne he0 he8
  rw [hab] at hT
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [hsq] at hT
  have hexp : Real.exp (-π * (y - x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
  have hT' : |XiDetOf D P c k x| ≤ Cs * epsPrimeOf D P c k ^ 2 + Cs * ((y - x) + epsPrimeOf D P c k ^ 2) *
      (epsTilOf D P c k ^ 2 / (y - x) ^ 2) := by
    refine hT.trans ?_
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrimeOf D P c k ^ 2)
    nlinarith only [this]
  have := site_arith (C := Cs) (E := E) (B := B) (K := K) (l := lam c) (u := (k : ℝ) ^ (2 / 3 : ℝ))
    (d := y - x) (e := epsPrimeOf D P c k) (et := epsTilOf D P c k) hCs.le hE hB hK0 hl0 hl1 hu hdlow he2 het hT'
  rw [Real.rpow_neg (by positivity)]
  exact this


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_belowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_belowOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
