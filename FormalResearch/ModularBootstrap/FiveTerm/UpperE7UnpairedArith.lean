module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStarSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Spacing

/-!
# FIVE-U package E7, part 30: the arithmetic of the unpaired ranges (E7.7j)

* `site_arith2`: from `T ≤ C e² + C (d + e²) ε̃²/d²`, `e² ≤ E λ³`, `ε̃² ≤ B² e²`, `e² ≤ 1`, `d ≥ g > 0`:
  `T ≤ C E λ³ + C B² E λ³ (1/g + 1/g²)`.
* `sumR_arith`: if `t_k ≤ a λ³ + b λ² k^{-2/3} + e λ k^{-4/3}` for `n + M < k ≤ 2N` (`N ≤ ν c`) then
  `∑_{n+M < k ≤ 2N} t_k ≤ C/c + 4 e λ n^{-1/3}`.
* `sumL_arith`: `t_k ≤ a λ³ + b λ² n^{-2/3} + e λ n^{-4/3}` for `2 ≤ k < n - M`, `n ≤ ν c` gives `∑ ≤ C/c + (2b/5 + e) λ n^{-1/3}`-type bound.
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped

lemma site_arith2 {C E B l g d e et T : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hl : 0 < l) (hg : 0 < g) (hd : g ≤ d)
    (he2 : e ^ 2 ≤ E * l ^ 3) (het : et ^ 2 ≤ B ^ 2 * e ^ 2) (he1 : e ^ 2 ≤ 1)
    (hT : T ≤ C * e ^ 2 + C * (d + e ^ 2) * (et ^ 2 / d ^ 2)) :
    T ≤ C * E * l ^ 3 + C * (B ^ 2 * E * l ^ 3) * (1 / g + 1 / g ^ 2) := by
  have hd0 : 0 < d := lt_of_lt_of_le hg hd
  have hq1 : et ^ 2 ≤ B ^ 2 * E * l ^ 3 := het.trans (by nlinarith only [he2, sq_nonneg B])
  have het0 : 0 ≤ et ^ 2 := sq_nonneg et
  have hQ0 : 0 ≤ B ^ 2 * E * l ^ 3 := by positivity
  have h1 : et ^ 2 / d ≤ et ^ 2 / g := div_le_div_of_nonneg_left het0 hg hd
  have h2 : et ^ 2 / d ^ 2 ≤ et ^ 2 / g ^ 2 := div_le_div_of_nonneg_left het0 (by positivity) (pow_le_pow_left₀ hg.le hd 2)
  have h3 : C * (d + e ^ 2) * (et ^ 2 / d ^ 2) = C * (et ^ 2 / d) + C * e ^ 2 * (et ^ 2 / d ^ 2) := by
    field_simp
  have h4 : C * e ^ 2 * (et ^ 2 / d ^ 2) ≤ C * (et ^ 2 / d ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [he1, hC]) (by positivity)
  have h5 : et ^ 2 / g ≤ B ^ 2 * E * l ^ 3 * (1 / g) := by
    rw [← mul_one_div]; exact mul_le_mul_of_nonneg_right hq1 (by positivity)
  have h6 : et ^ 2 / g ^ 2 ≤ B ^ 2 * E * l ^ 3 * (1 / g ^ 2) := by
    rw [← mul_one_div]; exact mul_le_mul_of_nonneg_right hq1 (by positivity)
  have h7 : C * e ^ 2 ≤ C * E * l ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left he2 hC]
  rw [h3] at hT
  nlinarith only [hT, h4, h5, h6, h7, h1, h2, hC]

theorem sumR_arith {ν a b e : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ}, 1 ≤ c → ∀ {N : ℕ}, 1 ≤ N → (N : ℝ) ≤ ν * c → ∀ (n M : ℕ), 1 ≤ n → ∀ t : ℕ → ℝ,
      (∀ k : ℕ, n + M < k → k ≤ 2 * N →
        t k ≤ a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) + e * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) →
      (∀ k : ℕ, 0 ≤ t k) →
      ∑ k ∈ Ioc (n + M) (2 * N), t k ≤ C / c + 4 * e * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨C, hC, hs⟩ := xiStar_sum_arith (ν := 2 * ν) (a := a) (b := b) (by positivity) ha hb
  refine ⟨C, hC, fun {c} hc N hN hNc n M hn t ht ht0 => ?_⟩
  have hc0 : 0 < c := by linarith
  have hl0 : 0 ≤ lam c := (lam_pos7 hc0).le
  set f : ℕ → ℝ := fun k => a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) with hf
  have hf0 : ∀ k : ℕ, 0 ≤ f k := fun k => by
    simp only [hf]; positivity
  have hsum := hs hc (N := 2 * N - 1) (by
    have : ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast Nat.sub_le _ _
    linarith) f (fun k _ _ => le_rfl)
  have hidx : 2 * N - 1 + 1 = 2 * N := by omega
  rw [hidx] at hsum
  have h1 : ∑ k ∈ Ioc (n + M) (2 * N), t k ≤
      ∑ k ∈ Ioc (n + M) (2 * N), (f k + e * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) :=
    Finset.sum_le_sum fun k hk => by
      have := ht k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2
      simp only [hf]; linarith
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ k ∈ Ioc (n + M) (2 * N), f k ≤ C / c := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hf0 k)) hsum
    intro k hk
    have := Finset.mem_Ioc.1 hk
    simp only [Finset.mem_Icc]; omega
  have h3 : ∑ k ∈ Ioc (n + M) (2 * N), (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 4 * (((n : ℝ)) ^ (-(1 / 3) : ℝ)) := by
    have e1 : Ioc (n + M) (2 * N) = Finset.Icc (n + M + 1) (2 * N) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [e1]
    refine (tail_rpow43 (n + M) (2 * N)).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) ≤ ((n + M : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]
    have h := Real.rpow_le_rpow_of_nonpos hn0 this (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    push_cast at h ⊢
    linarith only [h]
  have h4 : e * lam c * ∑ k ∈ Ioc (n + M) (2 * N), (k : ℝ) ^ (-(4 / 3) : ℝ) ≤
      e * lam c * (4 * ((n : ℝ) ^ (-(1 / 3) : ℝ))) := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith only [h2, h4]

lemma site_bound_u {Cs E B K' l u d e et T : ℝ} (hC : 0 ≤ Cs) (hE : 0 ≤ E) (hK : 0 < K') (hl : 0 < l) (hu : 0 < u)
    (hd : l * u / K' ≤ d) (he2 : e ^ 2 ≤ E * l ^ 3) (het : et ^ 2 ≤ B ^ 2 * e ^ 2) (he1 : e ^ 2 ≤ 1)
    (hT : T ≤ Cs * e ^ 2 + Cs * (d + e ^ 2) * (et ^ 2 / d ^ 2)) :
    T ≤ (Cs * E) * l ^ 3 + (Cs * B ^ 2 * E * K') * l ^ 2 * u⁻¹ + (Cs * B ^ 2 * E * K' ^ 2) * l * (u⁻¹) ^ 2 := by
  have hg : 0 < l * u / K' := by positivity
  have h := site_arith2 (B := B) hC hE hl hg hd he2 het he1 hT
  have e1 : (B ^ 2 * E * l ^ 3) * (1 / (l * u / K')) = B ^ 2 * E * K' * l ^ 2 * u⁻¹ := by field_simp
  have e2 : (B ^ 2 * E * l ^ 3) * (1 / (l * u / K') ^ 2) = B ^ 2 * E * K' ^ 2 * l * (u⁻¹) ^ 2 := by field_simp
  have e3 : Cs * (B ^ 2 * E * l ^ 3) * (1 / (l * u / K') + 1 / (l * u / K') ^ 2) =
      Cs * ((B ^ 2 * E * l ^ 3) * (1 / (l * u / K')) + (B ^ 2 * E * l ^ 3) * (1 / (l * u / K') ^ 2)) := by ring
  rw [e3, e1, e2] at h
  linarith only [h]

lemma rp_helper {x : ℝ} (hx : 0 < x) :
    x * (x ^ (2 / 3 : ℝ))⁻¹ = x ^ (1 / 3 : ℝ) ∧ x * ((x ^ (2 / 3 : ℝ))⁻¹) ^ 2 = x ^ (-(1 / 3) : ℝ) ∧
      x ^ (1 / 3 : ℝ) = x ^ (-(1 / 3) : ℝ) * x ^ (2 / 3 : ℝ) := by
  have h1 : (x ^ (2 / 3 : ℝ))⁻¹ = x ^ (-(2 / 3) : ℝ) := (Real.rpow_neg hx.le _).symm
  have h2 : (x ^ (-(2 / 3) : ℝ)) ^ 2 = x ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    have := Real.rpow_add hx 1 (-(2 / 3))
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  · rw [h1, h2]
    have := Real.rpow_add hx 1 (-(4 / 3))
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  · rw [← Real.rpow_add hx]; norm_num

theorem sumL_arith {ν a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) {c : ℝ} (hc : 1 ≤ c) {n M : ℕ}
    (hn : 1 ≤ n) (hnc : (n : ℝ) ≤ ν * c) (hq : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1) (t : ℕ → ℝ)
    (ht : ∀ k : ℕ, 2 ≤ k → k < n - M →
      t k ≤ a * lam c ^ 3 + b * lam c ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ + e * lam c * (((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) ^ 2) :
    ∑ k ∈ Ico 2 (n - M), t k ≤ a * ν / kTip ^ 2 / c + (b + e) * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hk := kTip_pos
  have hc0 : 0 < c := by linarith
  have hl0 := (lam_pos7 hc0).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : ((Ico 2 (n - M)).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : n - M - 2 ≤ n)
  obtain ⟨hnu, hnu2, hmu⟩ := rp_helper hn0
  set u : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hn0 _
  have hcube := UpperE6.lam_cube hc0
  have hsub : ∑ k ∈ Ico 2 (n - M), t k ≤ ∑ k ∈ Ico 2 (n - M),
      (a * lam c ^ 3 + b * lam c ^ 2 * u⁻¹ + e * lam c * (u⁻¹) ^ 2) :=
    Finset.sum_le_sum fun k hk' => ht k (Finset.mem_Ico.1 hk').1 (Finset.mem_Ico.1 hk').2
  refine hsub.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hB0 : 0 ≤ a * lam c ^ 3 + b * lam c ^ 2 * u⁻¹ + e * lam c * (u⁻¹) ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_right hcard hB0).trans ?_
  have h1 : (n : ℝ) * (a * lam c ^ 3) ≤ a * ν / kTip ^ 2 / c := by
    have e0 : lam c ^ 3 = 1 / ((kTip * c) ^ 2) := by field_simp; linarith
    rw [e0]
    have : (n : ℝ) / c ≤ ν := by rw [div_le_iff₀ hc0]; linarith
    calc (n : ℝ) * (a * (1 / (kTip * c) ^ 2)) = a / kTip ^ 2 * ((n : ℝ) / c) / c := by field_simp
      _ ≤ a / kTip ^ 2 * ν / c := by gcongr
      _ = a * ν / kTip ^ 2 / c := by ring
  have h2 : (n : ℝ) * (b * lam c ^ 2 * u⁻¹) ≤ b * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    have e1 : (n : ℝ) * (b * lam c ^ 2 * u⁻¹) = b * lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) * lam c := by
      rw [← hnu]; ring
    have e2 : (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 3) : ℝ) * u := hmu
    rw [e1, e2]
    have : lam c * u ≤ 1 := hq
    have hp : 0 ≤ b * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hp]
  have h3 : (n : ℝ) * (e * lam c * (u⁻¹) ^ 2) = e * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← hnu2]; ring
  calc (n : ℝ) * (a * lam c ^ 3 + b * lam c ^ 2 * u⁻¹ + e * lam c * (u⁻¹) ^ 2)
      = (n : ℝ) * (a * lam c ^ 3) + (n : ℝ) * (b * lam c ^ 2 * u⁻¹) + (n : ℝ) * (e * lam c * (u⁻¹) ^ 2) := by ring
    _ ≤ a * ν / kTip ^ 2 / c + b * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + e * lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) :=
        add_le_add (add_le_add h1 h2) h3.le
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sumR_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumR_arith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sumL_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumL_arith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.site_bound_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_bound_u

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
