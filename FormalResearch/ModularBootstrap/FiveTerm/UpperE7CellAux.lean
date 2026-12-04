module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unpaired
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Central
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData

/-!
# FIVE-U package E7, part 37: absolute per-site bounds away from a site, and the cell decomposition (E7.7n)

`xiDet_gap_abs`: if `|x - χ̃_k| ≥ δ λ` then `|Ξ_k(x)| ≤ A_δ λ` (sites `2 ≤ k ≤ 2N`; the generic estimate of
`xiDet_unpaired` with `u = δ`).  `sum_split_cell`: `Σ_{Icc 2 (2N)} = Σ_{Ico 2 (n-M)} + Σ_{m ≤ M}(f(n+m) + f(n-m)) + f(n) +
Σ_{Ioc (n+M) (2N)}`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_gap_abs (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce δ : ℝ} (hδ : 0 < δ) :
    ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ (k : ℕ) (x : ℝ), 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ∈ Set.Icc xiStar (xiStar + 1) →
        δ * lam c ≤ |x - chiTilde P.toCutoffParams c (k : ℝ)| → |XiDet P c k x| ≤ A * lam c := by
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  refine ⟨Cs * E + Cs * B ^ 2 * E / δ + Cs * B ^ 2 * E / δ ^ 2, max c1s c1sd, by positivity,
    le_trans hc1s (le_max_left _ _), fun c hc hE1 hCe hlow k x hk2 hk2N hx hd => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hcsd : c1sd ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1s]
  have hl0 := lam_pos7 hc0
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
  have hd' : lam c * δ / 1 ≤ |x - y| := by rw [div_one, mul_comm]; exact hd
  have hb := site_bound_u (K' := 1) (u := δ) hCs.le hE one_pos hl0 hδ hd' he2 het he1 hT'
  have hl3 : lam c ^ 3 ≤ lam c := by
    have : lam c ^ 2 ≤ 1 := by nlinarith only [hl0, hl1]
    nlinarith only [this, hl0]
  have hl2 : lam c ^ 2 ≤ lam c := by nlinarith only [hl0, hl1]
  have e1 : Cs * B ^ 2 * E * 1 * lam c ^ 2 * δ⁻¹ = (Cs * B ^ 2 * E / δ) * lam c ^ 2 := by field_simp
  have e2 : Cs * B ^ 2 * E * 1 ^ 2 * lam c * (δ⁻¹) ^ 2 = (Cs * B ^ 2 * E / δ ^ 2) * lam c := by field_simp
  rw [e1, e2] at hb
  have p1 : 0 ≤ Cs * E := by positivity
  have p2 : 0 ≤ Cs * B ^ 2 * E / δ := by positivity
  nlinarith only [hb, mul_le_mul_of_nonneg_left hl3 p1, mul_le_mul_of_nonneg_left hl2 p2]

theorem sum_middle (f : ℕ → ℝ) (n : ℕ) : ∀ M : ℕ, M ≤ n →
    ∑ k ∈ Icc (n - M) (n + M), f k = f n + ∑ m ∈ Icc 1 M, (f (n + m) + f (n - m)) := by
  intro M
  induction M with
  | zero => intro _; simp
  | succ M ih =>
    intro hM
    have h1 := ih (by omega)
    have e : Icc (n - (M + 1)) (n + (M + 1)) =
        insert (n - (M + 1)) (insert (n + (M + 1)) (Icc (n - M) (n + M))) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), h1, sum_Icc_succ_top (by omega)]
    ring

theorem sum_split_cell (f : ℕ → ℝ) {n M N : ℕ} (hM : M ≤ n) (h2 : 2 ≤ n - M) (hN : n + M ≤ 2 * N) :
    ∑ k ∈ Icc 2 (2 * N), f k = ∑ k ∈ Ico 2 (n - M), f k +
      (f n + ∑ m ∈ Icc 1 M, (f (n + m) + f (n - m))) + ∑ k ∈ Ioc (n + M) (2 * N), f k := by
  rw [← sum_middle f n M hM]
  have e1 : Icc 2 (2 * N) = Ico 2 (n - M) ∪ Icc (n - M) (2 * N) := by
    ext k; simp only [mem_Icc, mem_union, mem_Ico]; omega
  have e2 : Icc (n - M) (2 * N) = Icc (n - M) (n + M) ∪ Ioc (n + M) (2 * N) := by
    ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  rw [e1, sum_union (by rw [disjoint_left]; intro k hk hk'; simp only [mem_Ico, mem_Icc] at hk hk'; omega), e2,
    sum_union (by rw [disjoint_left]; intro k hk hk'; simp only [mem_Ioc, mem_Icc] at hk hk'; omega)]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_gap_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_gap_abs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sum_split_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_split_cell

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_gap_absOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce δ : ℝ} (hδ : 0 < δ) :
    ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ (k : ℕ) (x : ℝ), 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ∈ Set.Icc xiStar (xiStar + 1) →
        δ * lam c ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| → |XiDetOf D P c k x| ≤ A * lam c := by
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  refine ⟨Cs * E + Cs * B ^ 2 * E / δ + Cs * B ^ 2 * E / δ ^ 2, max c1s c1sd, by positivity,
    le_trans hc1s (le_max_left _ _), fun c hc hE1 hCe hlow k x hk2 hk2N hx hd => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hcsd : c1sd ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1s]
  have hl0 := lam_pos7 hc0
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
  have hd' : lam c * δ / 1 ≤ |x - y| := by rw [div_one, mul_comm]; exact hd
  have hb := site_bound_u (K' := 1) (u := δ) hCs.le hE one_pos hl0 hδ hd' he2 het he1 hT'
  have hl3 : lam c ^ 3 ≤ lam c := by
    have : lam c ^ 2 ≤ 1 := by nlinarith only [hl0, hl1]
    nlinarith only [this, hl0]
  have hl2 : lam c ^ 2 ≤ lam c := by nlinarith only [hl0, hl1]
  have e1 : Cs * B ^ 2 * E * 1 * lam c ^ 2 * δ⁻¹ = (Cs * B ^ 2 * E / δ) * lam c ^ 2 := by field_simp
  have e2 : Cs * B ^ 2 * E * 1 ^ 2 * lam c * (δ⁻¹) ^ 2 = (Cs * B ^ 2 * E / δ ^ 2) * lam c := by field_simp
  rw [e1, e2] at hb
  have p1 : 0 ≤ Cs * E := by positivity
  have p2 : 0 ≤ Cs * B ^ 2 * E / δ := by positivity
  nlinarith only [hb, mul_le_mul_of_nonneg_left hl3 p1, mul_le_mul_of_nonneg_left hl2 p2]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_gap_absOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_gap_absOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
