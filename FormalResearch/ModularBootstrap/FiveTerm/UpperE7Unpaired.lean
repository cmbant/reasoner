module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7UnpairedArith

/-!
# FIVE-U package E7, part 31: the unpaired ranges of the pair sum (E7.7k)

`xiDet_unpaired`: for `x` in the cell `χ̃(n - 1/2) ≤ x ≤ χ̃(n + 1/2)` (`2 ≤ n ≤ N_split`), `M ≥ n/5`,
`∑_{2 ≤ k < n - M} |XiDet_k(x)| + ∑_{n + M < k ≤ 2N} |XiDet_k(x)| ≤ C (λ n^{-1/3} + c⁻¹)`.
Per site `xiDet_site_le` gives `|XiDet_k| ≤ C ε'² + C (|d| + ε'²) ε̃²/d²`; the spacing `chiTilde_gap` gives
`|d_k| ≥ λ u_k/(12 L)` with `u_k = n^{2/3}` on the left and `u_k = k^{2/3}` on the right (no logarithm, since
`|k - n| ≥ n/5` and `k - n ≥ k/6` there).  Input: the per-site data of `xiDet_site_data`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped

lemma gap_d {l Ls q q' u W d : ℝ} (hl : 0 ≤ l) (hLs : 0 < Ls) (hq : 0 < q) (hq' : q' ≤ q) (hd : 0 ≤ d)
    (hW : q * u / 12 ≤ W) (h : l * W ≤ Ls * q' * d) : l * u / (12 * Ls) ≤ d := by
  have h1 : l * (q * u / 12) ≤ l * W := mul_le_mul_of_nonneg_left hW hl
  have h2 : Ls * q' * d ≤ Ls * q * d := by
    have : Ls * q' ≤ Ls * q := mul_le_mul_of_nonneg_left hq' hLs.le
    exact mul_le_mul_of_nonneg_right this hd
  have h3 : q * (l * u / 12) ≤ q * (Ls * d) := by nlinarith only [h1, h2, h]
  have h4 := le_of_mul_le_mul_left h3 hq
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [h4]

lemma rp_inv {x : ℝ} (hx : 0 < x) :
    (x ^ (2 / 3 : ℝ))⁻¹ = x ^ (-(2 / 3) : ℝ) ∧ ((x ^ (2 / 3 : ℝ))⁻¹) ^ 2 = x ^ (-(4 / 3) : ℝ) := by
  have h1 : (x ^ (2 / 3 : ℝ))⁻¹ = x ^ (-(2 / 3) : ℝ) := (Real.rpow_neg hx.le _).symm
  refine ⟨h1, ?_⟩
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

lemma cube_mul {x : ℝ} (hx : 0 < x) : x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) = x := by
  rw [← Real.rpow_add hx]; norm_num

theorem xiDet_unpaired (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {E B : ℝ} (hE : 0 ≤ E) (_hB : 0 ≤ B) :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTilde P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧ 0 < epsPrime P c k ∧
        epsPrime P c k ≤ 1 / 8 ∧ epsPrime P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2) →
      ∀ n M : ℕ, 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → n ≤ 5 * M → ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      ∑ k ∈ Ico 2 (n - M), |XiDet P c k x| + ∑ k ∈ Ioc (n + M) (2 * Nsplit P.toCutoffParams c), |XiDet P c k x| ≤
        C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  have hxs := xiStar_pos
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_le P
  obtain ⟨Ls, c1g, hLs, hc1g, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  set K' : ℝ := 12 * Ls with hK'
  have hK'0 : 0 < K' := by positivity
  set a : ℝ := Cs * E with ha
  set b : ℝ := Cs * B ^ 2 * E * K' with hb
  set e : ℝ := Cs * B ^ 2 * E * K' ^ 2 with he
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have he0 : 0 ≤ e := by positivity
  obtain ⟨CR, hCR, hsR⟩ := sumR_arith (ν := P.ν0) (a := a) (b := b) (e := e) hν0 ha0 hb0 he0
  refine ⟨ρ, CR + a * P.ν0 / kTip ^ 2 + 4 * e + b + e, max (max c1s c1g) (2 / P.ν0), hρ, hρξ, by positivity,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hdata n M hn2 hnN hnM x hx hxl hxu => ?_⟩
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
  -- the per-site generic estimate
  have hgen : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → ∀ u : ℝ, 0 < u → lam c * u / K' ≤ |x - chiTilde P.toCutoffParams c k| →
      |XiDet P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * u⁻¹ + e * lam c * (u⁻¹) ^ 2 := by
    intro k hk2 hk2N u hu hd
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
    have he1 : epsPrime P c k ^ 2 ≤ 1 := by nlinarith only [he0, he8]
    exact site_bound_u hCs.le hE hK'0 hl0 hu hd he2 het he1 hT'
  have hpos : ∀ k : ℕ, 0 ≤ |XiDet P c k x| := fun k => abs_nonneg _
  have hq : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have := epsA_le hc0 hn0 (by linarith [h2N, hnN', hNle, hk, hν] : (n : ℝ) ≤ kTip / 4 * c)
    exact this.trans (by norm_num)
  -- left range
  have hL := sumL_arith (ν := P.ν0) (a := a) (b := b) (e := e) ha0 hb0 he0 hc1 (n := n) (M := M) (by omega)
    (hnN'.trans hNle) hq (fun k => |XiDet P c k x|) (fun k hk2 hkn => by
      refine hgen k hk2 (by omega) ((n : ℝ) ^ (2 / 3 : ℝ)) (Real.rpow_pos_of_pos hn0 _) ?_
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
      refine gap_d hl0.le hLs hq3 hq3' (by linarith) ?_ (by nlinarith only [hg, hxy, hxl, mul_nonneg (mul_pos hLs (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1 / 2) (1 / 3 : ℝ))).le (by linarith : (0 : ℝ) ≤ x - chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2))] : lam c * ((n : ℝ) - 1 / 2 - k) ≤ Ls * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) * (x - chiTilde P.toCutoffParams c (k : ℝ)))
      · rw [cube_mul hn0]
        linarith [(Nat.one_le_cast (α := ℝ)).2 hM1]
      )
  -- right range
  have hR := hsR hc1 (N := N) (by omega) hNle n M (by omega) (fun k => |XiDet P c k x|) (fun k hkn hk2N => by
      have hk2 : 2 ≤ k := by omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      obtain ⟨hi1, hi2⟩ := rp_inv hk0
      rw [← hi1, ← hi2]
      refine hgen k hk2 hk2N ((k : ℝ) ^ (2 / 3 : ℝ)) (Real.rpow_pos_of_pos hk0 _) ?_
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
      linarith) hpos
  have e1 : a * P.ν0 / kTip ^ 2 / c = (a * P.ν0 / kTip ^ 2) * c⁻¹ := by ring
  have hp3 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  have hc' : 0 ≤ c⁻¹ := by positivity
  rw [e1] at hL
  have e2 : CR / c = CR * c⁻¹ := by ring
  rw [e2] at hR
  have hq1 : 0 ≤ a * P.ν0 / kTip ^ 2 := by positivity
  nlinarith only [hL, hR, mul_nonneg (add_nonneg hCR hq1) hp3, mul_nonneg (by positivity : 0 ≤ 4 * e + b + e) hc']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_unpaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_unpaired

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_unpairedOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {E B : ℝ} (hE : 0 ≤ E) (_hB : 0 ≤ B) :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧ 0 < epsPrimeOf D P c k ∧
        epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2) →
      ∀ n M : ℕ, 2 ≤ n → n ≤ Nsplit P.toCutoffParams c → n ≤ 5 * M → ∀ x : ℝ, x ∈ Set.Icc (xiStar - ρ) (xiStar + 1) →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      ∑ k ∈ Ico 2 (n - M), |XiDetOf D P c k x| + ∑ k ∈ Ioc (n + M) (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x| ≤
        C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  have hxs := xiStar_pos
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  obtain ⟨ρ, Cs, c1s, hρ, hρξ, hCs, hc1s, hsite⟩ := xiDet_site_leOf D P
  obtain ⟨Ls, c1g, hLs, hc1g, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  set K' : ℝ := 12 * Ls with hK'
  have hK'0 : 0 < K' := by positivity
  set a : ℝ := Cs * E with ha
  set b : ℝ := Cs * B ^ 2 * E * K' with hb
  set e : ℝ := Cs * B ^ 2 * E * K' ^ 2 with he
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have he0 : 0 ≤ e := by positivity
  obtain ⟨CR, hCR, hsR⟩ := sumR_arith (ν := P.ν0) (a := a) (b := b) (e := e) hν0 ha0 hb0 he0
  refine ⟨ρ, CR + a * P.ν0 / kTip ^ 2 + 4 * e + b + e, max (max c1s c1g) (2 / P.ν0), hρ, hρξ, by positivity,
    le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hdata n M hn2 hnN hnM x hx hxl hxu => ?_⟩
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
  -- the per-site generic estimate
  have hgen : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → ∀ u : ℝ, 0 < u → lam c * u / K' ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c k| →
      |XiDetOf D P c k x| ≤ a * lam c ^ 3 + b * lam c ^ 2 * u⁻¹ + e * lam c * (u⁻¹) ^ 2 := by
    intro k hk2 hk2N u hu hd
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
    have he1 : epsPrimeOf D P c k ^ 2 ≤ 1 := by nlinarith only [he0, he8]
    exact site_bound_u hCs.le hE hK'0 hl0 hu hd he2 het he1 hT'
  have hpos : ∀ k : ℕ, 0 ≤ |XiDetOf D P c k x| := fun k => abs_nonneg _
  have hq : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have := epsA_le hc0 hn0 (by linarith [h2N, hnN', hNle, hk, hν] : (n : ℝ) ≤ kTip / 4 * c)
    exact this.trans (by norm_num)
  -- left range
  have hL := sumL_arith (ν := P.ν0) (a := a) (b := b) (e := e) ha0 hb0 he0 hc1 (n := n) (M := M) (by omega)
    (hnN'.trans hNle) hq (fun k => |XiDetOf D P c k x|) (fun k hk2 hkn => by
      refine hgen k hk2 (by omega) ((n : ℝ) ^ (2 / 3 : ℝ)) (Real.rpow_pos_of_pos hn0 _) ?_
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
      refine gap_d hl0.le hLs hq3 hq3' (by linarith) ?_ (by nlinarith only [hg, hxy, hxl, mul_nonneg (mul_pos hLs (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1 / 2) (1 / 3 : ℝ))).le (by linarith : (0 : ℝ) ≤ x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2))] : lam c * ((n : ℝ) - 1 / 2 - k) ≤ Ls * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) * (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)))
      · rw [cube_mul hn0]
        linarith [(Nat.one_le_cast (α := ℝ)).2 hM1]
      )
  -- right range
  have hR := hsR hc1 (N := N) (by omega) hNle n M (by omega) (fun k => |XiDetOf D P c k x|) (fun k hkn hk2N => by
      have hk2 : 2 ≤ k := by omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      obtain ⟨hi1, hi2⟩ := rp_inv hk0
      rw [← hi1, ← hi2]
      refine hgen k hk2 hk2N ((k : ℝ) ^ (2 / 3 : ℝ)) (Real.rpow_pos_of_pos hk0 _) ?_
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
      linarith) hpos
  have e1 : a * P.ν0 / kTip ^ 2 / c = (a * P.ν0 / kTip ^ 2) * c⁻¹ := by ring
  have hp3 : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  have hc' : 0 ≤ c⁻¹ := by positivity
  rw [e1] at hL
  have e2 : CR / c = CR * c⁻¹ := by ring
  rw [e2] at hR
  have hq1 : 0 ≤ a * P.ν0 / kTip ^ 2 := by positivity
  nlinarith only [hL, hR, mul_nonneg (add_nonneg hCR hq1) hp3, mul_nonneg (by positivity : 0 ≤ 4 * e + b + e) hc']


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_unpairedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_unpairedOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
