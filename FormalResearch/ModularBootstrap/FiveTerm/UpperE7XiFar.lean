module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiEnv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Spacing

/-!
# FIVE-U package E7, part 49: the far tail of `Ξ(x) - Ξ(ξ_*)` (step (a3), arithmetic)

`xiDet_far_tail`: for `c` large, the three `E1` height clauses, `1 ≤ a`, `4a ≤ M`, `ξ_* ≤ x ≤ ξ_* + 1`, `x ≤ χ̃(a)`:

`∑_{M < k ≤ 2N} |XiDet_k(x) - XiDet_k(ξ_*)| ≤ C (x - ξ_*) λ (M+1)^{-1/3}`.

Per site: mean value with the envelope `|∂_y XiDet_k| ≤ C ε'²/((y-χ̃_k)²+ε'²)` (`xiDet_deriv_envelope`), `ε'² ≤ E λ³`,
and the gap `χ̃_k - x ≥ χ̃_k - χ̃(a) ≥ (3/(4L)) λ k^{2/3}` (`chiTilde_gap`, `k - a ≥ 3k/4`); then
`∑_{k>M} k^{-4/3} ≤ 4 (M+1)^{-1/3}` (`tail_rpow43`).  With `x - ξ_* ≤ 4λ σ̂(x)` and `M ≥ 4 σ̂(x)^{3/2}` this is
`≲ λ² σ̂(x)^{1/2}`, the TeX bound for the far sites.  Class: proved.
-/

@[expose] public section

open Set Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

lemma rpow_cube_data {k : ℝ} (hk : 0 < k) : ∃ q : ℝ, 0 < q ∧ q ^ 3 = k ∧ k ^ (1 / 3 : ℝ) = q ∧ k ^ (2 / 3 : ℝ) = q ^ 2 ∧
    k ^ (-(4 / 3) : ℝ) = 1 / q ^ 4 := by
  refine ⟨k ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hk _, ?_, rfl, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le, Real.rpow_neg hk.le]; norm_num

lemma far_arith {Ce E L l q e2 : ℝ} (hCe : 0 ≤ Ce) (hE : 0 ≤ E) (hL : 0 < L) (hl : 0 < l) (hq : 0 < q)
    (he : e2 ≤ E * l ^ 3) :
    Ce * (e2 / (3 * l * q ^ 2 / (4 * L)) ^ 2) ≤ (16 * Ce * E * L ^ 2 / 9) * (l * (1 / q ^ 4)) := by
  have hm : 0 < (3 * l * q ^ 2 / (4 * L)) ^ 2 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hm]
  have e1 : (16 * Ce * E * L ^ 2 / 9) * (l * (1 / q ^ 4)) * (3 * l * q ^ 2 / (4 * L)) ^ 2 = Ce * (E * l ^ 3) := by
    field_simp; ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left he hCe

theorem xiDet_far_tail (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ (a : ℝ) (M : ℕ) (x : ℝ), 1 ≤ a → 4 * a ≤ (M : ℝ) → xiStar ≤ x → x ≤ xiStar + 1 →
        x ≤ chiTilde P.toCutoffParams c a →
        ∑ k ∈ Finset.Ioc M (2 * Nsplit P.toCutoffParams c), |XiDet P c k x - XiDet P c k xiStar| ≤
          C * ((x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by
  obtain ⟨ρ, Ce', c1e, hρ, hρξ, hCe', hc1e, henv⟩ := xiDet_deriv_envelope P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsite⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨L, c1g, hL, hc1g, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  have hxs := xiStar_pos
  set K1 : ℝ := 16 * Ce' * E * L ^ 2 / 9 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨4 * K1 + 1, max c1e (max c1s c1g), by positivity, le_trans hc1e (le_max_left _ _),
    fun c hc H1 H2 H3 a M x ha hMa hx0 hx1 hxa => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcg : c1g ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1e hce]
  obtain ⟨hlam1, hs⟩ := hsite c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hxxs : 0 ≤ x - xiStar := by linarith
  have hM1 : (4 : ℝ) ≤ M := by linarith
  -- per-site bound
  have hper : ∀ k ∈ Finset.Ioc M (2 * Nsplit P.toCutoffParams c),
      |XiDet P c k x - XiDet P c k xiStar| ≤ (x - xiStar) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := by
    intro k hk
    obtain ⟨hkM, hk2N⟩ := Finset.mem_Ioc.1 hk
    have hkM' : (M : ℝ) < k := by exact_mod_cast hkM
    have hk2 : 2 ≤ k := by
      have : (4 : ℝ) ≤ k := by linarith
      exact_mod_cast (by linarith : (2 : ℝ) ≤ k)
    have hkp : 0 < (k : ℝ) := by linarith
    obtain ⟨hχk, -, hε0, hε8, hεE, -⟩ := hs k hk2 hk2N
    obtain ⟨q, hq, hq3, hq1, hq2, hq4⟩ := rpow_cube_data hkp
    have haN : a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
      have : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
      linarith
    have hak : a ≤ (k : ℝ) := by linarith
    have hkN : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
    have hg := hgap c hcg a k ha hak hkN
    rw [hq1] at hg
    -- gap
    have hm : ∀ y ∈ Icc xiStar x, 3 * lam c * q ^ 2 / (4 * L) ≤ |y - chiTilde P.toCutoffParams c (k : ℝ)| := by
      intro y hy
      have h1 : 3 * lam c * q ^ 2 / (4 * L) ≤ chiTilde P.toCutoffParams c (k : ℝ) - chiTilde P.toCutoffParams c a := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : 3 * (k : ℝ) / 4 ≤ (k : ℝ) - a := by linarith
        have : lam c * (3 * (k : ℝ) / 4) ≤ L * q * (chiTilde P.toCutoffParams c (k : ℝ) - chiTilde P.toCutoffParams c a) :=
          (mul_le_mul_of_nonneg_left h3 hl0.le).trans hg
        rw [← hq3] at this
        have h4 : q * (3 * lam c * q ^ 2) ≤ q * ((chiTilde P.toCutoffParams c (k : ℝ) -
            chiTilde P.toCutoffParams c a) * (4 * L)) := by
          nlinarith
        exact le_of_mul_le_mul_left h4 hq
      have h2 : chiTilde P.toCutoffParams c (k : ℝ) - chiTilde P.toCutoffParams c a ≤ |y - chiTilde P.toCutoffParams c (k : ℝ)| := by
        rw [abs_sub_comm, le_abs]; left; linarith [hy.2]
      exact h1.trans h2
    have hmpos : 0 < 3 * lam c * q ^ 2 / (4 * L) := by positivity
    have hchi : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
      ⟨by linarith [hχk.1], by linarith [hχk.2]⟩
    have hpt : ∀ y ∈ Icc xiStar x, DifferentiableAt ℝ (XiDet P c k) y ∧
        |deriv (XiDet P c k) y| ≤ Ce' * (epsPrime P c k ^ 2 / (3 * lam c * q ^ 2 / (4 * L)) ^ 2) := by
      intro y hy
      have hyw : y ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hym := hm y hy
      have hyne : y ≠ chiTilde P.toCutoffParams c (k : ℝ) := by
        intro h; rw [h, sub_self, abs_zero] at hym; linarith
      obtain ⟨hd, hb⟩ := henv c hce k y hyw hchi hyne hε0 hε8
      refine ⟨hd, hb.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hCe'.le
      have hme : (3 * lam c * q ^ 2 / (4 * L)) ^ 2 ≤ (y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 := by
        rw [← sq_abs (y - _)]; gcongr
      calc epsPrime P c k ^ 2 / ((y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrime P c k ^ 2)
          ≤ epsPrime P c k ^ 2 / (y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le (by positivity) hme) (by linarith [sq_nonneg (epsPrime P c k)])
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hme
    have hmv := mvt_of_deriv_le hx0 (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2)
    refine hmv.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hxxs
    rw [hq4]
    have := far_arith hCe'.le hE hL hl0 hq hεE
    calc _ ≤ _ := this
      _ = _ := by rw [hK1]; ring
  have hIoc : Finset.Ioc M (2 * Nsplit P.toCutoffParams c) = Finset.Icc (M + 1) (2 * Nsplit P.toCutoffParams c) := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have htail := tail_rpow43 M (2 * Nsplit P.toCutoffParams c)
  calc _ ≤ ∑ k ∈ Finset.Ioc M (2 * Nsplit P.toCutoffParams c),
        (x - xiStar) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := Finset.sum_le_sum hper
    _ = (x - xiStar) * (K1 * lam c) * ∑ k ∈ Finset.Icc (M + 1) (2 * Nsplit P.toCutoffParams c),
        (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [hIoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (x - xiStar) * (K1 * lam c) * (4 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (4 * K1) * ((x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by ring
    _ ≤ (4 * K1 + 1) * ((x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by
        have : 0 ≤ (x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
          have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) (-(1 / 3) : ℝ)
          positivity
        nlinarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far_tail

theorem xiDet_far_tail_left (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k x - XiDet P c k xiStar| ≤
          C * ((xiStar - x) * lam c) := by
  obtain ⟨ρ, Ce', c1e, hρ, hρξ, hCe', hc1e, henv⟩ := xiDet_deriv_envelope P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsite⟩ := xiDet_site_data P hν (Ce := Ce)
  have hxs := xiStar_pos
  set K1 : ℝ := 16 * Ce' * E * (3 * Lc / 4) ^ 2 / 9 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨ρ, 4 * K1 + 1, max c1e c1s, hρ, hρξ, by positivity, le_trans hc1e (le_max_left _ _),
    fun c hc H1 H2 H3 x hx0 hx1 => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1e hce]
  obtain ⟨hlam1, hs⟩ := hsite c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hxxs : 0 ≤ xiStar - x := by linarith
  have hper : ∀ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
      |XiDet P c k x - XiDet P c k xiStar| ≤ (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := by
    intro k hk
    obtain ⟨hk2, hk2N⟩ := Finset.mem_Icc.1 hk
    have hkp : 0 < (k : ℝ) := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                                 linarith
    obtain ⟨hχk, hgapk, hε0, hε8, hεE, -⟩ := hs k hk2 hk2N
    obtain ⟨q, hq, hq3, hq1, hq2, hq4⟩ := rpow_cube_data hkp
    rw [hq2] at hgapk
    have hm : ∀ y ∈ Icc x xiStar, 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) ≤
        |y - chiTilde P.toCutoffParams c (k : ℝ)| := by
      intro y hy
      have e1 : 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) = lam c * q ^ 2 / Lc := by field_simp
      rw [e1]
      refine hgapk.trans ?_
      rw [abs_sub_comm, le_abs]; left; linarith [hy.2]
    have hmpos : 0 < 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) := by positivity
    have hchi : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
      ⟨by linarith [hχk.1], by linarith [hχk.2]⟩
    have hpt : ∀ y ∈ Icc x xiStar, DifferentiableAt ℝ (XiDet P c k) y ∧
        |deriv (XiDet P c k) y| ≤ Ce' * (epsPrime P c k ^ 2 / (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2) := by
      intro y hy
      have hyw : y ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hym := hm y hy
      have hyne : y ≠ chiTilde P.toCutoffParams c (k : ℝ) := by
        intro h; rw [h, sub_self, abs_zero] at hym; linarith
      obtain ⟨hd, hb⟩ := henv c hce k y hyw hchi hyne hε0 hε8
      refine ⟨hd, hb.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hCe'.le
      have hme : (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2 ≤ (y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 := by
        rw [← sq_abs (y - _)]; gcongr
      calc epsPrime P c k ^ 2 / ((y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrime P c k ^ 2)
          ≤ epsPrime P c k ^ 2 / (y - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le (by positivity) hme) (by linarith [sq_nonneg (epsPrime P c k)])
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hme
    have hmv := mvt_of_deriv_le hx1 (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2)
    have hmv' := (abs_sub_comm (XiDet P c k x) (XiDet P c k xiStar)).le.trans hmv
    refine hmv'.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hxxs
    rw [hq4]
    have := far_arith hCe'.le hE (by positivity : 0 < 3 * Lc / 4) hl0 hq hεE
    calc _ ≤ _ := this
      _ = _ := by rw [hK1]; ring
  have htail := tail_rpow43 1 (2 * Nsplit P.toCutoffParams c)
  have hIcc : Finset.Icc 2 (2 * Nsplit P.toCutoffParams c) = Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c) := rfl
  have h2 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  calc _ ≤ ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := Finset.sum_le_sum hper
    _ = (xiStar - x) * (K1 * lam c) * ∑ k ∈ Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c),
        (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [hIcc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (xiStar - x) * (K1 * lam c) * (4 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine htail.trans ?_
        norm_num
        exact h2
    _ = (4 * K1) * ((xiStar - x) * lam c) := by ring
    _ ≤ (4 * K1 + 1) * ((xiStar - x) * lam c) := by
        have : 0 ≤ (xiStar - x) * lam c := by positivity
        nlinarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far_tail_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far_tail_left

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_far_tailOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ (a : ℝ) (M : ℕ) (x : ℝ), 1 ≤ a → 4 * a ≤ (M : ℝ) → xiStar ≤ x → x ≤ xiStar + 1 →
        x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c a →
        ∑ k ∈ Finset.Ioc M (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤
          C * ((x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by
  obtain ⟨ρ, Ce', c1e, hρ, hρξ, hCe', hc1e, henv⟩ := xiDet_deriv_envelopeOf D P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsite⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨L, c1g, hL, hc1g, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  have hxs := xiStar_pos
  set K1 : ℝ := 16 * Ce' * E * L ^ 2 / 9 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨4 * K1 + 1, max c1e (max c1s c1g), by positivity, le_trans hc1e (le_max_left _ _),
    fun c hc H1 H2 H3 a M x ha hMa hx0 hx1 hxa => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcg : c1g ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1e hce]
  obtain ⟨hlam1, hs⟩ := hsite c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hxxs : 0 ≤ x - xiStar := by linarith
  have hM1 : (4 : ℝ) ≤ M := by linarith
  -- per-site bound
  have hper : ∀ k ∈ Finset.Ioc M (2 * Nsplit P.toCutoffParams c),
      |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤ (x - xiStar) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := by
    intro k hk
    obtain ⟨hkM, hk2N⟩ := Finset.mem_Ioc.1 hk
    have hkM' : (M : ℝ) < k := by exact_mod_cast hkM
    have hk2 : 2 ≤ k := by
      have : (4 : ℝ) ≤ k := by linarith
      exact_mod_cast (by linarith : (2 : ℝ) ≤ k)
    have hkp : 0 < (k : ℝ) := by linarith
    obtain ⟨hχk, -, hε0, hε8, hεE, -⟩ := hs k hk2 hk2N
    obtain ⟨q, hq, hq3, hq1, hq2, hq4⟩ := rpow_cube_data hkp
    have haN : a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
      have : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
      linarith
    have hak : a ≤ (k : ℝ) := by linarith
    have hkN : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
    have hg := hgap c hcg a k ha hak hkN
    rw [hq1] at hg
    -- gap
    have hm : ∀ y ∈ Icc xiStar x, 3 * lam c * q ^ 2 / (4 * L) ≤ |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := by
      intro y hy
      have h1 : 3 * lam c * q ^ 2 / (4 * L) ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - chiTildeOf D.toOuterTipDatum P.toCutoffParams c a := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : 3 * (k : ℝ) / 4 ≤ (k : ℝ) - a := by linarith
        have : lam c * (3 * (k : ℝ) / 4) ≤ L * q * (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) :=
          (mul_le_mul_of_nonneg_left h3 hl0.le).trans hg
        rw [← hq3] at this
        have h4 : q * (3 * lam c * q ^ 2) ≤ q * ((chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) -
            chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) * (4 * L)) := by
          nlinarith
        exact le_of_mul_le_mul_left h4 hq
      have h2 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ≤ |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := by
        rw [abs_sub_comm, le_abs]; left; linarith [hy.2]
      exact h1.trans h2
    have hmpos : 0 < 3 * lam c * q ^ 2 / (4 * L) := by positivity
    have hchi : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
      ⟨by linarith [hχk.1], by linarith [hχk.2]⟩
    have hpt : ∀ y ∈ Icc xiStar x, DifferentiableAt ℝ (XiDetOf D P c k) y ∧
        |deriv (XiDetOf D P c k) y| ≤ Ce' * (epsPrimeOf D P c k ^ 2 / (3 * lam c * q ^ 2 / (4 * L)) ^ 2) := by
      intro y hy
      have hyw : y ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hym := hm y hy
      have hyne : y ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
        intro h; rw [h, sub_self, abs_zero] at hym; linarith
      obtain ⟨hd, hb⟩ := henv c hce k y hyw hchi hyne hε0 hε8
      refine ⟨hd, hb.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hCe'.le
      have hme : (3 * lam c * q ^ 2 / (4 * L)) ^ 2 ≤ (y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 := by
        rw [← sq_abs (y - _)]; gcongr
      calc epsPrimeOf D P c k ^ 2 / ((y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrimeOf D P c k ^ 2)
          ≤ epsPrimeOf D P c k ^ 2 / (y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le (by positivity) hme) (by linarith [sq_nonneg (epsPrimeOf D P c k)])
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hme
    have hmv := mvt_of_deriv_le hx0 (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2)
    refine hmv.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hxxs
    rw [hq4]
    have := far_arith hCe'.le hE hL hl0 hq hεE
    calc _ ≤ _ := this
      _ = _ := by rw [hK1]; ring
  have hIoc : Finset.Ioc M (2 * Nsplit P.toCutoffParams c) = Finset.Icc (M + 1) (2 * Nsplit P.toCutoffParams c) := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have htail := tail_rpow43 M (2 * Nsplit P.toCutoffParams c)
  calc _ ≤ ∑ k ∈ Finset.Ioc M (2 * Nsplit P.toCutoffParams c),
        (x - xiStar) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := Finset.sum_le_sum hper
    _ = (x - xiStar) * (K1 * lam c) * ∑ k ∈ Finset.Icc (M + 1) (2 * Nsplit P.toCutoffParams c),
        (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [hIoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (x - xiStar) * (K1 * lam c) * (4 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (4 * K1) * ((x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by ring
    _ ≤ (4 * K1 + 1) * ((x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by
        have : 0 ≤ (x - xiStar) * lam c * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
          have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) (-(1 / 3) : ℝ)
          positivity
        nlinarith


theorem xiDet_far_tail_leftOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤
          C * ((xiStar - x) * lam c) := by
  obtain ⟨ρ, Ce', c1e, hρ, hρξ, hCe', hc1e, henv⟩ := xiDet_deriv_envelopeOf D P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsite⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  have hxs := xiStar_pos
  set K1 : ℝ := 16 * Ce' * E * (3 * Lc / 4) ^ 2 / 9 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨ρ, 4 * K1 + 1, max c1e c1s, hρ, hρξ, by positivity, le_trans hc1e (le_max_left _ _),
    fun c hc H1 H2 H3 x hx0 hx1 => ?_⟩
  have hce : c1e ≤ c := (le_max_left _ _).trans hc
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans hc1e hce]
  obtain ⟨hlam1, hs⟩ := hsite c hcs H1 H2 H3
  have hl0 : 0 < lam c := lam_pos7 hc0
  have hxxs : 0 ≤ xiStar - x := by linarith
  have hper : ∀ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
      |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤ (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := by
    intro k hk
    obtain ⟨hk2, hk2N⟩ := Finset.mem_Icc.1 hk
    have hkp : 0 < (k : ℝ) := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                                 linarith
    obtain ⟨hχk, hgapk, hε0, hε8, hεE, -⟩ := hs k hk2 hk2N
    obtain ⟨q, hq, hq3, hq1, hq2, hq4⟩ := rpow_cube_data hkp
    rw [hq2] at hgapk
    have hm : ∀ y ∈ Icc x xiStar, 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) ≤
        |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := by
      intro y hy
      have e1 : 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) = lam c * q ^ 2 / Lc := by field_simp
      rw [e1]
      refine hgapk.trans ?_
      rw [abs_sub_comm, le_abs]; left; linarith [hy.2]
    have hmpos : 0 < 3 * lam c * q ^ 2 / (4 * (3 * Lc / 4)) := by positivity
    have hchi : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) :=
      ⟨by linarith [hχk.1], by linarith [hχk.2]⟩
    have hpt : ∀ y ∈ Icc x xiStar, DifferentiableAt ℝ (XiDetOf D P c k) y ∧
        |deriv (XiDetOf D P c k) y| ≤ Ce' * (epsPrimeOf D P c k ^ 2 / (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2) := by
      intro y hy
      have hyw : y ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hym := hm y hy
      have hyne : y ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
        intro h; rw [h, sub_self, abs_zero] at hym; linarith
      obtain ⟨hd, hb⟩ := henv c hce k y hyw hchi hyne hε0 hε8
      refine ⟨hd, hb.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hCe'.le
      have hme : (3 * lam c * q ^ 2 / (4 * (3 * Lc / 4))) ^ 2 ≤ (y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 := by
        rw [← sq_abs (y - _)]; gcongr
      calc epsPrimeOf D P c k ^ 2 / ((y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 + epsPrimeOf D P c k ^ 2)
          ≤ epsPrimeOf D P c k ^ 2 / (y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le (by positivity) hme) (by linarith [sq_nonneg (epsPrimeOf D P c k)])
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hme
    have hmv := mvt_of_deriv_le hx1 (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2)
    have hmv' := (abs_sub_comm (XiDetOf D P c k x) (XiDetOf D P c k xiStar)).le.trans hmv
    refine hmv'.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hxxs
    rw [hq4]
    have := far_arith hCe'.le hE (by positivity : 0 < 3 * Lc / 4) hl0 hq hεE
    calc _ ≤ _ := this
      _ = _ := by rw [hK1]; ring
  have htail := tail_rpow43 1 (2 * Nsplit P.toCutoffParams c)
  have hIcc : Finset.Icc 2 (2 * Nsplit P.toCutoffParams c) = Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c) := rfl
  have h2 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  calc _ ≤ ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        (xiStar - x) * (K1 * lam c * (k : ℝ) ^ (-(4 / 3) : ℝ)) := Finset.sum_le_sum hper
    _ = (xiStar - x) * (K1 * lam c) * ∑ k ∈ Finset.Icc (1 + 1) (2 * Nsplit P.toCutoffParams c),
        (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [hIcc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (xiStar - x) * (K1 * lam c) * (4 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine htail.trans ?_
        norm_num
        exact h2
    _ = (4 * K1) * ((xiStar - x) * lam c) := by ring
    _ ≤ (4 * K1 + 1) * ((xiStar - x) * lam c) := by
        have : 0 ≤ (xiStar - x) * lam c := by positivity
        nlinarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far_tailOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far_tailOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far_tail_leftOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far_tail_leftOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
