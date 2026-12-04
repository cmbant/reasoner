module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6SmallK
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipSites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiSite

/-!
# FIVE-U package E7, part 22: the arithmetic of the `ξ_*` pair sum (E7.7f)

At `x = ξ_*` the per-site bound of `xiDet_site_le` reads `|XiDet_k(ξ_*)| ≤ a λ³ + b λ² k^{-2/3}` (`ε'² ≤ Eλ³`, `χ̃_k - ξ_* ≥ λ k^{2/3}/K`).
`xiStar_sum_arith` sums such a bound over `2 ≤ k ≤ N + 1`, `N ≤ ν c`: the sum is `≤ C/c`.  The two exact identities used are
`(κ c)² λ³ = 1` and `λ² c^{1/3} = κ^{-4/3} c^{-1}`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- **Arithmetic of the `ξ_*` sum.**  If `t_k ≤ a λ³ + b λ² k^{-2/3}` for `2 ≤ k ≤ N + 1` and `N ≤ ν c`, then
`∑_{k=2}^{N+1} t_k ≤ C / c` with `C` depending only on `(a, b, ν)`. -/
theorem xiStar_sum_arith {ν a b : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ}, 1 ≤ c → ∀ {N : ℕ}, (N : ℝ) ≤ ν * c → ∀ t : ℕ → ℝ,
      (∀ k : ℕ, 2 ≤ k → k ≤ N + 1 → t k ≤ a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∑ k ∈ Icc 2 (N + 1), t k ≤ C / c := by
  have hk := kTip_pos
  refine ⟨a * ν / kTip ^ 2 + 3 * b * (ν + 1) ^ (1 / 3 : ℝ) * kTip ^ (-(4 / 3) : ℝ), by positivity,
    fun {c} hc N hN t ht => ?_⟩
  have hc0 : 0 < c := by linarith
  have hcube := UpperE6.lam_cube hc0
  have hsub : ∑ k ∈ Icc 2 (N + 1), t k ≤ ∑ k ∈ Icc 2 (N + 1),
      (a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ)) :=
    Finset.sum_le_sum fun k hk' => ht k (Finset.mem_Icc.1 hk').1 (Finset.mem_Icc.1 hk').2
  refine hsub.trans ?_
  have hcard : ((N + 1 + 1 - 2 : ℕ) : ℝ) = N := by
    rw [show N + 1 + 1 - 2 = N by omega]
  have hsplit : ∑ k ∈ Icc 2 (N + 1), (a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ)) =
      a * lam c ^ 3 * N + b * lam c ^ 2 * ∑ k ∈ Icc 2 (N + 1), (k : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hcard, Finset.mul_sum]
    ring
  rw [hsplit]
  have hs : ∑ k ∈ Icc 2 (N + 1), (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 (N + 1)) ?_ ?_)
      (UpperE1.sum_rpow_neg_two_thirds_le (N + 1))
    · intro k hk'; simp only [Finset.mem_Icc] at hk' ⊢; omega
    · intro k _ _; positivity
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ (ν + 1) * c := by push_cast; nlinarith only [hN, hc]
  have hr : ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (ν + 1) ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hc0.le]
    exact Real.rpow_le_rpow (by positivity) hN1 (by norm_num)
  have h1 : a * lam c ^ 3 * N ≤ a * ν / kTip ^ 2 / c := by
    have e : lam c ^ 3 = 1 / ((kTip * c) ^ 2) := by field_simp; linarith
    rw [e]
    have : (N : ℝ) / c ≤ ν := by rw [div_le_iff₀ hc0]; linarith
    calc a * (1 / (kTip * c) ^ 2) * N = a / kTip ^ 2 * ((N : ℝ) / c) / c := by field_simp
      _ ≤ a / kTip ^ 2 * ν / c := by gcongr
      _ = a * ν / kTip ^ 2 / c := by ring
  have h2 : b * lam c ^ 2 * ∑ k ∈ Icc 2 (N + 1), (k : ℝ) ^ (-(2 / 3) : ℝ) ≤
      3 * b * (ν + 1) ^ (1 / 3 : ℝ) * kTip ^ (-(4 / 3) : ℝ) / c := by
    have hq := UpperE6.lam_sq_mul_cbrt hc0
    calc b * lam c ^ 2 * ∑ k ∈ Icc 2 (N + 1), (k : ℝ) ^ (-(2 / 3) : ℝ)
        ≤ b * lam c ^ 2 * (3 * ((ν + 1) ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ))) := by
          gcongr
          exact hs.trans (by linarith)
      _ = 3 * b * (ν + 1) ^ (1 / 3 : ℝ) * (lam c ^ 2 * c ^ (1 / 3 : ℝ)) := by ring
      _ = 3 * b * (ν + 1) ^ (1 / 3 : ℝ) * kTip ^ (-(4 / 3) : ℝ) / c := by rw [hq]; ring
  calc a * lam c ^ 3 * N + b * lam c ^ 2 * ∑ k ∈ Icc 2 (N + 1), (k : ℝ) ^ (-(2 / 3) : ℝ)
      ≤ a * ν / kTip ^ 2 / c + 3 * b * (ν + 1) ^ (1 / 3 : ℝ) * kTip ^ (-(4 / 3) : ℝ) / c := add_le_add h1 h2
    _ = _ := by ring

/-- **One site at `ξ_*`, arithmetic**: from `T ≤ C ε² + C (d + ε²) ε̃²/d²` (the `e^{-πd} ≤ 1` form of `xiDet_site_le`),
`ε² ≤ E λ³`, `ε̃² ≤ B² ε²`, `d ≥ λ u/K` (`u = k^{2/3} ≥ 1`) and `λ ≤ 1`: `T ≤ a λ³ + b λ² u⁻¹`. -/
lemma site_arith {C E B K l u d e et T : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (_hB : 0 ≤ B) (hK : 0 < K) (hl : 0 < l)
    (hl1 : l ≤ 1) (hu : 1 ≤ u) (hd : l * u / K ≤ d) (he2 : e ^ 2 ≤ E * l ^ 3) (het : et ^ 2 ≤ B ^ 2 * e ^ 2)
    (hT : T ≤ C * e ^ 2 + C * (d + e ^ 2) * (et ^ 2 / d ^ 2)) :
    T ≤ (C * E + C * B ^ 2 * E ^ 2 * K ^ 2) * l ^ 3 + (C * B ^ 2 * E * K) * l ^ 2 * u⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hlu : 0 < l * u / K := by positivity
  have hd0 : 0 < d := lt_of_lt_of_le hlu hd
  have hKd : 1 ≤ K * d / (l * u) := by rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ hK] at hd; linarith
  have he0 : 0 ≤ e ^ 2 := sq_nonneg e
  have het0 : 0 ≤ et ^ 2 := sq_nonneg et
  have hq1 : et ^ 2 ≤ B ^ 2 * E * l ^ 3 := het.trans (by nlinarith only [he2, sq_nonneg B])
  -- ε̃²/d ≤ B²E K λ² u⁻¹
  have h1 : et ^ 2 / d ≤ B ^ 2 * E * K * l ^ 2 * u⁻¹ := by
    rw [div_le_iff₀ hd0]
    have : B ^ 2 * E * K * l ^ 2 * u⁻¹ * d ≥ B ^ 2 * E * K * l ^ 2 * u⁻¹ * (l * u / K) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    have e1 : B ^ 2 * E * K * l ^ 2 * u⁻¹ * (l * u / K) = B ^ 2 * E * l ^ 3 := by field_simp
    nlinarith only [this, e1, hq1]
  -- ε̃²/d² ≤ B²E K² λ  (u ≥ 1)
  have h2 : et ^ 2 / d ^ 2 ≤ B ^ 2 * E * K ^ 2 * l := by
    rw [div_le_iff₀ (by positivity)]
    have hd2 : (l * u / K) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hlu.le hd 2
    have e1 : B ^ 2 * E * K ^ 2 * l * (l * u / K) ^ 2 = B ^ 2 * E * l ^ 3 * u ^ 2 := by field_simp
    have : B ^ 2 * E * K ^ 2 * l * (l * u / K) ^ 2 ≤ B ^ 2 * E * K ^ 2 * l * d ^ 2 :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)
    have hu2 : 1 ≤ u ^ 2 := by nlinarith only [hu]
    have : B ^ 2 * E * l ^ 3 ≤ B ^ 2 * E * l ^ 3 * u ^ 2 := by
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg B) hE) (pow_nonneg hl.le 3), hu2]
    nlinarith only [this, e1, hq1, ‹B ^ 2 * E * K ^ 2 * l * (l * u / K) ^ 2 ≤ B ^ 2 * E * K ^ 2 * l * d ^ 2›]
  have h3 : C * (d + e ^ 2) * (et ^ 2 / d ^ 2) = C * (et ^ 2 / d) + C * e ^ 2 * (et ^ 2 / d ^ 2) := by
    field_simp
  have h4 : C * e ^ 2 * (et ^ 2 / d ^ 2) ≤ C * (E * l ^ 3) * (B ^ 2 * E * K ^ 2 * l) :=
    mul_le_mul (mul_le_mul_of_nonneg_left he2 hC) h2 (by positivity) (by positivity)
  have h5 : C * e ^ 2 ≤ C * E * l ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left he2 hC]
  have h6 : C * (et ^ 2 / d) ≤ C * (B ^ 2 * E * K * l ^ 2 * u⁻¹) := mul_le_mul_of_nonneg_left h1 hC
  have hl4 : C * (E * l ^ 3) * (B ^ 2 * E * K ^ 2 * l) ≤ C * B ^ 2 * E ^ 2 * K ^ 2 * l ^ 3 := by
    have : l ^ 4 ≤ l ^ 3 := pow_le_pow_of_le_one hl.le hl1 (by norm_num)
    have e : C * (E * l ^ 3) * (B ^ 2 * E * K ^ 2 * l) = C * B ^ 2 * E ^ 2 * K ^ 2 * l ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [h3] at hT
  nlinarith only [hT, h4, h5, h6, hl4]

/-- **`∑_{k=2}^{N+1} |XiDet_k(ξ_*)| ≤ C/c`** from the site data: for `2 ≤ k ≤ N + 1` (`N = N_split ≤ ν_0 c`),
`χ̃_k ∈ [ξ_*, ξ_* + 1]`, `χ̃_k - ξ_* ≥ λ k^{2/3}/K`, `0 < ε'_k ≤ 1/8`, `ε'_k² ≤ E λ³`, `ε̃_k² ≤ B² ε'_k²`; and `λ ≤ 1`.
(These are the `E1` clauses `chiSh_sizes`, `epsPrime ≤ Cλ`, `η² ≤ Cλ k^{2/3}`, `1/(M_c'(χ^sh - ξ_*)) ≤ C/k`, with `tilde_derivs`
for `ε̃ = τ̂' ε'`, `τ̂' ≤ B`; they are instantiated in the shell.)  `C` depends on `(P, E, B, K)` only. -/
theorem xiDet_xiStar_sum (P : UpperParams) {E B K : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c →
      lam c ≤ 1 →
      (∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c + 1 →
        chiTilde P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ chiTilde P.toCutoffParams c (k : ℝ) - xiStar ∧
        0 < epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧ epsPrime P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2) →
      ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c →
      ∑ k ∈ Icc 2 (Nsplit P.toCutoffParams c + 1), |XiDet P c k xiStar| ≤ C / c := by
  have hxs := xiStar_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  have hν : 0 < P.ν0 := P.ν0_pos
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) hν (by positivity) (by positivity)
  refine ⟨Ca, max c1s 1, hCa, fun c hc hl1 hdata hN => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hl0 : 0 < lam c := by
    have := UpperE6.lam_cube (by linarith : 0 < c)
    have hk := kTip_pos
    by_contra h
    push Not at h
    have : lam c ^ 3 ≤ 0 := by nlinarith only [h, sq_nonneg (lam c)]
    nlinarith only [this, UpperE6.lam_cube (by linarith : 0 < c), mul_pos hk (by linarith : (0:ℝ) < c)]
  refine hsum hc1 hN _ (fun k hk2 hk1 => ?_)
  obtain ⟨hy, hdlow, he0, he8, he2, het⟩ := hdata k hk2 hk1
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiStar_sum_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiStar_sum_arith

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`∑_{k=2}^{N+1} |XiDet_k(ξ_*)| ≤ C/c`** from the site data: for `2 ≤ k ≤ N + 1` (`N = N_split ≤ ν_0 c`),
`χ̃_k ∈ [ξ_*, ξ_* + 1]`, `χ̃_k - ξ_* ≥ λ k^{2/3}/K`, `0 < ε'_k ≤ 1/8`, `ε'_k² ≤ E λ³`, `ε̃_k² ≤ B² ε'_k²`; and `λ ≤ 1`.
(These are the `E1` clauses `chiSh_sizes`, `epsPrime ≤ Cλ`, `η² ≤ Cλ k^{2/3}`, `1/(M_c'(χ^sh - ξ_*)) ≤ C/k`, with `tilde_derivs`
for `ε̃ = τ̂' ε'`, `τ̂' ≤ B`; they are instantiated in the shell.)  `C` depends on `(P, E, B, K)` only. -/
theorem xiDet_xiStar_sumOf (D : UpperDatum) (P : UpperParams) {E B K : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c1 ≤ c →
      lam c ≤ 1 →
      (∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c + 1 →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / K ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - xiStar ∧
        0 < epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2) →
      ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c →
      ∑ k ∈ Icc 2 (Nsplit P.toCutoffParams c + 1), |XiDetOf D P c k xiStar| ≤ C / c := by
  have hxs := xiStar_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  have hν : 0 < P.ν0 := P.ν0_pos
  obtain ⟨Ca, hCa, hsum⟩ := xiStar_sum_arith (ν := P.ν0)
    (a := Cs * E + Cs * B ^ 2 * E ^ 2 * K ^ 2) (b := Cs * B ^ 2 * E * K) hν (by positivity) (by positivity)
  refine ⟨Ca, max c1s 1, hCa, fun c hc hl1 hdata hN => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hl0 : 0 < lam c := by
    have := UpperE6.lam_cube (by linarith : 0 < c)
    have hk := kTip_pos
    by_contra h
    push Not at h
    have : lam c ^ 3 ≤ 0 := by nlinarith only [h, sq_nonneg (lam c)]
    nlinarith only [this, UpperE6.lam_cube (by linarith : 0 < c), mul_pos hk (by linarith : (0:ℝ) < c)]
  refine hsum hc1 hN _ (fun k hk2 hk1 => ?_)
  obtain ⟨hy, hdlow, he0, he8, he2, het⟩ := hdata k hk2 hk1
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


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_xiStar_sumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_xiStar_sumOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
