module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unpaired
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStarSum

/-!
# FIVE-U package E7, part 52: the unpaired ranges with a sharp per-site bound and a free upper limit (step (c))

`xiDet_unpaired_ref`: as `xiDet_unpaired`, but with the sharp per-site bound `a λ³ + b λ² u⁻¹` (`site_arith`; no
`λ u⁻²` term) and the right range cut at an arbitrary `T ≤ 2N`:
`∑_{2 ≤ k < n-M} |Ξ_k(x)| + ∑_{n+M < k ≤ T} |Ξ_k(x)| ≤ a λ³ (n + T) + b λ² (n^{1/3} + 3 T^{1/3})`.
With `T = M_x ≍ 4 σ̂(x)^{3/2}` and `λ T^{2/3} ≲ 1` this is `O(λ² σ̂(x)^{1/2})`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped

theorem xiDet_unpaired_ref (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {E B : ℝ} (hE : 0 ≤ E) (_hB : 0 ≤ B) :
    ∃ ρ a b c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTilde P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧ 0 < epsPrime P c k ∧
        epsPrime P c k ≤ 1 / 8 ∧ epsPrime P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2) →
      ∀ n M T : ℕ, T ≤ 2 * Nsplit P.toCutoffParams c → 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → n ≤ 5 * M → ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) →
        (2 < n - M → chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      ∑ k ∈ Ico 2 (n - M), |XiDet P c k x| + ∑ k ∈ Ioc (n + M) T, |XiDet P c k x| ≤
        a * lam c ^ 3 * ((n : ℝ) + T) + b * lam c ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 3 * (T : ℝ) ^ (1 / 3 : ℝ)) := by
  have hxs := xiStar_pos
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  obtain ⟨Ls, c1g, hLs, hc1g, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  set K' : ℝ := 12 * Ls with hK'
  have hK'0 : 0 < K' := by positivity
  set a : ℝ := Cs * E + Cs * B ^ 2 * E ^ 2 * K' ^ 2 with ha
  set b : ℝ := Cs * B ^ 2 * E * K' with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨ρ, a, b, max (max c1s c1g) (2 / P.ν0), hρ, hρξ, ha0, hb0,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hdata n M T hT2N hn2 hnN hnM x hx hxl hxu => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcg : c1g ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hc1 : 1 ≤ c := by
    have := le_trans hc1s hcs; exact this
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hnM' : (n : ℝ) ≤ 5 * M := by exact_mod_cast hnM
  have h2N : (2 * N : ℝ) ≤ kTip / 4 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [hNle, this, hk, hc0]
  have hq : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have := epsA_le hc0 hn0 (by linarith [h2N, hnN', hNle, hk, hν] : (n : ℝ) ≤ kTip / 4 * c)
    exact this.trans (by norm_num)
  have hu_n : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hl1 : lam c ≤ 1 := by nlinarith only [hq, hu_n, hl0]
  -- the per-site generic estimate
  have hgen : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → ∀ u : ℝ, 1 ≤ u → lam c * u / K' ≤ |x - chiTilde P.toCutoffParams c k| →
      |XiDet P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * u⁻¹ := by
    intro k hk2 hk2N u hu1 hd
    have hu : 0 < u := by linarith
    obtain ⟨hy, he0, he8, he2, het⟩ := hdata k hk2 hk2N
    set y := chiTilde P.toCutoffParams c (k : ℝ) with hy'
    have hdpos : 0 < |x - y| := lt_of_lt_of_le (by positivity) hd
    have hxy : x ≠ y := fun h => by rw [h, sub_self, abs_zero] at hdpos; exact lt_irrefl _ hdpos
    have hT := hsite c hcs (k := k) (x := x) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy he0 he8
    have hexp : Real.exp (-π * |x - y|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hdpos]
    have hT' : |XiDet P c k x| ≤ Cs * epsPrime P c k ^ 2 + Cs * (|x - y| + epsPrime P c k ^ 2) *
        (epsTil P c k ^ 2 / |x - y| ^ 2) := by
      rw [sq_abs] at *
      refine hT.trans ?_
      have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrime P c k ^ 2)
      nlinarith only [this]
    exact site_arith (C := Cs) (E := E) (B := B) (K := K') (l := lam c) (u := u) (d := |x - y|)
      (e := epsPrime P c k) (et := epsTil P c k) hCs.le hE _hB hK'0 hl0 hl1 hu1 hd he2 het hT'
  have hpos : ∀ k : ℕ, 0 ≤ |XiDet P c k x| := fun k => abs_nonneg _
  -- left range
  have hLk : ∀ k : ℕ, 2 ≤ k → k < n - M →
      |XiDet P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    intro k hk2 hkn
    have hxl' := hxl (by omega)
    · refine hgen k hk2 (by omega) ((n : ℝ) ^ (2 / 3 : ℝ)) hu_n ?_
      have hM1 : 1 ≤ M := by omega
      have hkc : (k : ℝ) + M + 1 ≤ n := by exact_mod_cast (by omega : k + M + 1 ≤ n)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hkb : (k : ℝ) ≤ (n : ℝ) - 1 / 2 := by linarith [(Nat.one_le_cast (α := ℝ)).2 hM1]
      have hbN : (n : ℝ) - 1 / 2 ≤ 2 * N := by linarith
      have hg := hgap c hcg (k : ℝ) ((n : ℝ) - 1 / 2) hk1 hkb hbN
      have hq3 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
      have hq3' : ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hD : 0 ≤ chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) - chiTilde P.toCutoffParams c (k : ℝ) := by
        by_contra hneg
        push Not at hneg
        have hp : 0 < Ls * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) :=
          mul_pos hLs (Real.rpow_pos_of_pos (by linarith) _)
        nlinarith only [hg, hneg, hp, mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1 / 2 - k)]
      have hxy : chiTilde P.toCutoffParams c (k : ℝ) ≤ x := by linarith
      rw [abs_of_nonneg (by linarith)]
      refine gap_d hl0.le hLs hq3 hq3' (by linarith) ?_ (by nlinarith only [hg, hxy, hxl', mul_nonneg (mul_pos hLs (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1 / 2) (1 / 3 : ℝ))).le (by linarith : (0 : ℝ) ≤ x - chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2))] : lam c * ((n : ℝ) - 1 / 2 - k) ≤ Ls * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) * (x - chiTilde P.toCutoffParams c (k : ℝ)))
      · rw [cube_mul hn0]
        linarith [(Nat.one_le_cast (α := ℝ)).2 hM1]
  -- right range
  have hRk : ∀ k : ℕ, n + M < k → k ≤ T →
      |XiDet P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
    intro k hkn hkT
    have hk2N : k ≤ 2 * N := hkT.trans hT2N
    · have hk2 : 2 ≤ k := by omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      obtain ⟨hi1, hi2⟩ := rp_inv hk0
      rw [← hi1]
      have hk1' : (1 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
      refine hgen k hk2 hk2N ((k : ℝ) ^ (2 / 3 : ℝ)) hk1' ?_
      have hkc : (n : ℝ) + M + 1 ≤ k := by exact_mod_cast (by omega : n + M + 1 ≤ k)
      have hkN2 : (k : ℝ) ≤ 2 * N := by exact_mod_cast hk2N
      have ha1 : (1 : ℝ) ≤ (n : ℝ) + 1 / 2 := by linarith
      have hab : (n : ℝ) + 1 / 2 ≤ k := by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        linarith
      have hg := hgap c hcg ((n : ℝ) + 1 / 2) (k : ℝ) ha1 hab hkN2
      have hq3 : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
      have hyx : x ≤ chiTilde P.toCutoffParams c (k : ℝ) := by
        by_contra hneg
        push Not at hneg
        have hp : 0 < Ls * (k : ℝ) ^ (1 / 3 : ℝ) := mul_pos hLs hq3
        nlinarith only [hg, hneg, hxu, hp, mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (k : ℝ) - ((n : ℝ) + 1 / 2))]
      rw [abs_of_nonpos (by linarith), neg_sub]
      refine gap_d hl0.le hLs hq3 le_rfl (by linarith) ?_
        (by nlinarith only [hg, hxu, mul_nonneg (mul_pos hLs hq3).le (by linarith : (0 : ℝ) ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) - x)] : lam c * ((k : ℝ) - ((n : ℝ) + 1 / 2)) ≤
          Ls * (k : ℝ) ^ (1 / 3 : ℝ) * (chiTilde P.toCutoffParams c (k : ℝ) - x))
      rw [cube_mul hk0]
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
  have hcardL : ((Ico 2 (n - M)).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : n - M - 2 ≤ n)
  have hsumL : ∑ k ∈ Ico 2 (n - M), |XiDet P c k x| ≤
      a * lam c ^ 3 * n + b * lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    refine (Finset.sum_le_sum fun k hk => hLk k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have e1 : (n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ = (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
            rw [cube_mul hn0]
        _ = _ := by field_simp
    calc ((Ico 2 (n - M)).card : ℝ) * (a * lam c ^ 3 + b * lam c ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹)
        ≤ (n : ℝ) * (a * lam c ^ 3 + b * lam c ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_right hcardL (by positivity)
      _ = a * lam c ^ 3 * n + b * lam c ^ 2 * ((n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) := by ring
      _ = _ := by rw [e1]
  have hsumR : ∑ k ∈ Ioc (n + M) T, |XiDet P c k x| ≤
      a * lam c ^ 3 * T + b * lam c ^ 2 * (3 * (T : ℝ) ^ (1 / 3 : ℝ)) := by
    refine (Finset.sum_le_sum fun k hk => hRk k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : ((Ioc (n + M) T).card : ℝ) ≤ T := by
      rw [Nat.card_Ioc]; exact_mod_cast (by omega : T - (n + M) ≤ T)
    have hs3 : ∑ k ∈ Ioc (n + M) T, (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * (T : ℝ) ^ (1 / 3 : ℝ) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 T) ?_ ?_)
        (UpperE1.sum_rpow_neg_two_thirds_le T)
      · intro k hk'; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk' ⊢; omega
      · intro k _ _; positivity
    have h1 : ((Ioc (n + M) T).card : ℝ) * (a * lam c ^ 3) ≤ a * lam c ^ 3 * T := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hs3 (by positivity : 0 ≤ b * lam c ^ 2)
    linarith only [h1, h2]
  calc _ ≤ _ := add_le_add hsumL hsumR
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_unpaired_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_unpaired_ref

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_unpaired_refOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {E B : ℝ} (hE : 0 ≤ E) (_hB : 0 ≤ B) :
    ∃ ρ a b c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧ 0 < epsPrimeOf D P c k ∧
        epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2) →
      ∀ n M T : ℕ, T ≤ 2 * Nsplit P.toCutoffParams c → 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → n ≤ 5 * M → ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) →
        (2 < n - M → chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      ∑ k ∈ Ico 2 (n - M), |XiDetOf D P c k x| + ∑ k ∈ Ioc (n + M) T, |XiDetOf D P c k x| ≤
        a * lam c ^ 3 * ((n : ℝ) + T) + b * lam c ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 3 * (T : ℝ) ^ (1 / 3 : ℝ)) := by
  have hxs := xiStar_pos
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  obtain ⟨Ls, c1g, hLs, hc1g, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  set K' : ℝ := 12 * Ls with hK'
  have hK'0 : 0 < K' := by positivity
  set a : ℝ := Cs * E + Cs * B ^ 2 * E ^ 2 * K' ^ 2 with ha
  set b : ℝ := Cs * B ^ 2 * E * K' with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨ρ, a, b, max (max c1s c1g) (2 / P.ν0), hρ, hρξ, ha0, hb0,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hdata n M T hT2N hn2 hnN hnM x hx hxl hxu => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcg : c1g ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hc1 : 1 ≤ c := by
    have := le_trans hc1s hcs; exact this
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hnM' : (n : ℝ) ≤ 5 * M := by exact_mod_cast hnM
  have h2N : (2 * N : ℝ) ≤ kTip / 4 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [hNle, this, hk, hc0]
  have hq : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have := epsA_le hc0 hn0 (by linarith [h2N, hnN', hNle, hk, hν] : (n : ℝ) ≤ kTip / 4 * c)
    exact this.trans (by norm_num)
  have hu_n : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hl1 : lam c ≤ 1 := by nlinarith only [hq, hu_n, hl0]
  -- the per-site generic estimate
  have hgen : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → ∀ u : ℝ, 1 ≤ u → lam c * u / K' ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c k| →
      |XiDetOf D P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * u⁻¹ := by
    intro k hk2 hk2N u hu1 hd
    have hu : 0 < u := by linarith
    obtain ⟨hy, he0, he8, he2, het⟩ := hdata k hk2 hk2N
    set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hy'
    have hdpos : 0 < |x - y| := lt_of_lt_of_le (by positivity) hd
    have hxy : x ≠ y := fun h => by rw [h, sub_self, abs_zero] at hdpos; exact lt_irrefl _ hdpos
    have hT := hsite c hcs (k := k) (x := x) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy he0 he8
    have hexp : Real.exp (-π * |x - y|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hdpos]
    have hT' : |XiDetOf D P c k x| ≤ Cs * epsPrimeOf D P c k ^ 2 + Cs * (|x - y| + epsPrimeOf D P c k ^ 2) *
        (epsTilOf D P c k ^ 2 / |x - y| ^ 2) := by
      rw [sq_abs] at *
      refine hT.trans ?_
      have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ Cs * epsPrimeOf D P c k ^ 2)
      nlinarith only [this]
    exact site_arith (C := Cs) (E := E) (B := B) (K := K') (l := lam c) (u := u) (d := |x - y|)
      (e := epsPrimeOf D P c k) (et := epsTilOf D P c k) hCs.le hE _hB hK'0 hl0 hl1 hu1 hd he2 het hT'
  have hpos : ∀ k : ℕ, 0 ≤ |XiDetOf D P c k x| := fun k => abs_nonneg _
  -- left range
  have hLk : ∀ k : ℕ, 2 ≤ k → k < n - M →
      |XiDetOf D P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    intro k hk2 hkn
    have hxl' := hxl (by omega)
    · refine hgen k hk2 (by omega) ((n : ℝ) ^ (2 / 3 : ℝ)) hu_n ?_
      have hM1 : 1 ≤ M := by omega
      have hkc : (k : ℝ) + M + 1 ≤ n := by exact_mod_cast (by omega : k + M + 1 ≤ n)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hkb : (k : ℝ) ≤ (n : ℝ) - 1 / 2 := by linarith [(Nat.one_le_cast (α := ℝ)).2 hM1]
      have hbN : (n : ℝ) - 1 / 2 ≤ 2 * N := by linarith
      have hg := hgap c hcg (k : ℝ) ((n : ℝ) - 1 / 2) hk1 hkb hbN
      have hq3 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
      have hq3' : ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hD : 0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
        by_contra hneg
        push Not at hneg
        have hp : 0 < Ls * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) :=
          mul_pos hLs (Real.rpow_pos_of_pos (by linarith) _)
        nlinarith only [hg, hneg, hp, mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1 / 2 - k)]
      have hxy : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ≤ x := by linarith
      rw [abs_of_nonneg (by linarith)]
      refine gap_d hl0.le hLs hq3 hq3' (by linarith) ?_ (by nlinarith only [hg, hxy, hxl', mul_nonneg (mul_pos hLs (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1 / 2) (1 / 3 : ℝ))).le (by linarith : (0 : ℝ) ≤ x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2))] : lam c * ((n : ℝ) - 1 / 2 - k) ≤ Ls * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) * (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)))
      · rw [cube_mul hn0]
        linarith [(Nat.one_le_cast (α := ℝ)).2 hM1]
  -- right range
  have hRk : ∀ k : ℕ, n + M < k → k ≤ T →
      |XiDetOf D P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
    intro k hkn hkT
    have hk2N : k ≤ 2 * N := hkT.trans hT2N
    · have hk2 : 2 ≤ k := by omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      obtain ⟨hi1, hi2⟩ := rp_inv hk0
      rw [← hi1]
      have hk1' : (1 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
      refine hgen k hk2 hk2N ((k : ℝ) ^ (2 / 3 : ℝ)) hk1' ?_
      have hkc : (n : ℝ) + M + 1 ≤ k := by exact_mod_cast (by omega : n + M + 1 ≤ k)
      have hkN2 : (k : ℝ) ≤ 2 * N := by exact_mod_cast hk2N
      have ha1 : (1 : ℝ) ≤ (n : ℝ) + 1 / 2 := by linarith
      have hab : (n : ℝ) + 1 / 2 ≤ k := by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        linarith
      have hg := hgap c hcg ((n : ℝ) + 1 / 2) (k : ℝ) ha1 hab hkN2
      have hq3 : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
      have hyx : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
        by_contra hneg
        push Not at hneg
        have hp : 0 < Ls * (k : ℝ) ^ (1 / 3 : ℝ) := mul_pos hLs hq3
        nlinarith only [hg, hneg, hxu, hp, mul_nonneg hl0.le (by linarith : (0 : ℝ) ≤ (k : ℝ) - ((n : ℝ) + 1 / 2))]
      rw [abs_of_nonpos (by linarith), neg_sub]
      refine gap_d hl0.le hLs hq3 le_rfl (by linarith) ?_
        (by nlinarith only [hg, hxu, mul_nonneg (mul_pos hLs hq3).le (by linarith : (0 : ℝ) ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) - x)] : lam c * ((k : ℝ) - ((n : ℝ) + 1 / 2)) ≤
          Ls * (k : ℝ) ^ (1 / 3 : ℝ) * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - x))
      rw [cube_mul hk0]
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
  have hcardL : ((Ico 2 (n - M)).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : n - M - 2 ≤ n)
  have hsumL : ∑ k ∈ Ico 2 (n - M), |XiDetOf D P c k x| ≤
      a * lam c ^ 3 * n + b * lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    refine (Finset.sum_le_sum fun k hk => hLk k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have e1 : (n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ = (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
            rw [cube_mul hn0]
        _ = _ := by field_simp
    calc ((Ico 2 (n - M)).card : ℝ) * (a * lam c ^ 3 + b * lam c ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹)
        ≤ (n : ℝ) * (a * lam c ^ 3 + b * lam c ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_right hcardL (by positivity)
      _ = a * lam c ^ 3 * n + b * lam c ^ 2 * ((n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) := by ring
      _ = _ := by rw [e1]
  have hsumR : ∑ k ∈ Ioc (n + M) T, |XiDetOf D P c k x| ≤
      a * lam c ^ 3 * T + b * lam c ^ 2 * (3 * (T : ℝ) ^ (1 / 3 : ℝ)) := by
    refine (Finset.sum_le_sum fun k hk => hRk k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : ((Ioc (n + M) T).card : ℝ) ≤ T := by
      rw [Nat.card_Ioc]; exact_mod_cast (by omega : T - (n + M) ≤ T)
    have hs3 : ∑ k ∈ Ioc (n + M) T, (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * (T : ℝ) ^ (1 / 3 : ℝ) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 T) ?_ ?_)
        (UpperE1.sum_rpow_neg_two_thirds_le T)
      · intro k hk'; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk' ⊢; omega
      · intro k _ _; positivity
    have h1 : ((Ioc (n + M) T).card : ℝ) * (a * lam c ^ 3) ≤ a * lam c ^ 3 * T := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hs3 (by positivity : 0 ≤ b * lam c ^ 2)
    linarith only [h1, h2]
  calc _ ≤ _ := add_le_add hsumL hsumR
    _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_unpaired_refOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_unpaired_refOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
