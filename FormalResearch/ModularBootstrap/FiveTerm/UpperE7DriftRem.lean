module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PairGlue
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiSite
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6SmallK

/-!
# FIVE-U package E7, part 29: the remainder `driftRem` is `O(ε'² + ε̃²)` per site (E7.8b (c))

`driftRem_le`: for `x ∈ [ξ_* - ρ, ξ_* + 1]` and a site `χ̃_k ∈ [ξ_*, ξ_* + 1]`, `x ≠ χ̃_k`, `0 < ε'_k ≤ 1/8`:
`|driftRem_k(x)| ≤ A_1 ε'_k² + A_2 ε̃_k²`, `A_i` depending only on the cutoff parameters.  Near sites (`|x - χ̃_k| ≤ d_1`) from
`xiDet_drift_win` (`d² T ≤ 16 ε̃²`, `T ≤ 1`), far sites from `xiDet_site_le` and `|driftTerm| ≤ 64 M_2 ε̃²/|d|`.
Hence, with `ε'² ≤ E λ³`, `ε̃² ≤ B² ε'²`, the `T d²` remainder summed over `≤ 2N` sites is `≤ C/c`
(`driftRem_sum`): it is NOT the `λ² s^{1/2}` of the TeX, it is smaller.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

lemma nearT_le_one {a b : ℝ} (hb : b ≠ 0) : nearT a b ≤ 1 := by
  unfold nearT
  have : 0 < b ^ 2 + a ^ 2 := by positivity
  rw [div_le_one this]; nlinarith [sq_nonneg b]

lemma nearT_le_div {a b : ℝ} (hb : b ≠ 0) : nearT a b ≤ a ^ 2 / b ^ 2 := by
  unfold nearT
  have h1 : 0 < b ^ 2 := by positivity
  have h2 : 0 < b ^ 2 + a ^ 2 := by positivity
  rw [div_le_div_iff₀ h2 h1]; nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg a) (sq_nonneg b)]

set_option maxHeartbeats 800000 in
theorem driftRem_le (P : UpperParams) : ∃ ρ A1 A2 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 1) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) → x ≠ chiTilde P.toCutoffParams c (k : ℝ) →
      0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      |driftRem P c k x| ≤ A1 * epsPrime P c k ^ 2 + A2 * epsTil P c k ^ 2 := by
  obtain ⟨ρ1, C1, CR, d1, c1a, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hc1a, hnear⟩ := xiDet_drift_win P
  obtain ⟨ρ2, C2, c1b, hρ2, hρ2ξ, hC2, hc1b, hsite⟩ := xiDet_site_le P
  obtain ⟨ρ3, c1c, hρ3, hρ3ξ, hc1c, hsub⟩ := tauHat_sub_ge P.toCutoffParams
  obtain ⟨ρ4, M4, c1d, hρ4, hρ4ξ, hM4, hc1d, hlip⟩ := tauHat_lip P.toCutoffParams
  obtain ⟨ρ5, M5, c1e, hρ5, hρ5ξ, hM5, hc1e, hlip2⟩ := tauHat_lip2 P.toCutoffParams
  set ρ := min (min (min ρ1 ρ2) (min ρ3 ρ4)) ρ5 with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (lt_min hρ1 hρ2) (lt_min hρ3 hρ4)) hρ5
  have hρ1' : ρ ≤ ρ1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ3 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ4' : ρ ≤ ρ4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ5' : ρ ≤ ρ5 := min_le_right _ _
  have hd1p := hd1
  refine ⟨ρ, CR + C1 + C2, 16 * C1 + C2 / d1 + C2 / (64 * d1 ^ 2) + 16 * (4 * M5) / d1,
    max (max (max c1a c1b) (max c1c c1d)) c1e, hρ0, lt_of_le_of_lt hρ1' hρ1ξ, by positivity, by positivity,
    le_trans hc1a (le_trans (le_max_left c1a c1b) (le_trans (le_max_left _ (max c1c c1d)) (le_max_left _ c1e))),
    fun c hc k x hx hy hne hε0 hε8 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, hcc, hcd⟩, hce⟩ := hc
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  set e := epsPrime P c k with hedef
  set t := epsTil P c k with htdef
  set d := x - y with hddef
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hdpos : 0 < |d| := abs_pos.2 hd0
  have hxI : x ∈ Icc (xiStar - ρ) (xiStar + 1) := hx
  have hx2 : x ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy2 : y ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hD4 : |d| / 4 ≤ |dHat P c k x| := by
    have := hsub c hcc x hx2 y hy2
    unfold dHat; rw [← hydef]; exact this
  have hD0 : dHat P c k x ≠ 0 := by
    intro h; rw [h, abs_zero] at hD4; linarith
  have hT1 := nearT_le_one (a := t) hD0
  have hTd : nearT t (dHat P c k x) ≤ 16 * t ^ 2 / d ^ 2 := by
    refine (nearT_le_div hD0).trans ?_
    have hDsq : d ^ 2 ≤ 16 * dHat P c k x ^ 2 := by
      have : |d| ≤ 4 * |dHat P c k x| := by linarith
      have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [mul_pow, sq_abs, sq_abs] at h2; nlinarith [h2]
    have hd2 : 0 < d ^ 2 := by positivity
    have hD2 : 0 < dHat P c k x ^ 2 := by positivity
    rw [div_le_div_iff₀ hD2 hd2]
    nlinarith [mul_le_mul_of_nonneg_left hDsq (sq_nonneg t)]
  have hT0 : 0 ≤ nearT t (dHat P c k x) := by unfold nearT; positivity
  by_cases hnear' : |d| ≤ d1
  · have hb := hnear c hca (k := k) (x := x) (by exact ⟨by linarith [hx.1, hρ1'], hx.2⟩) hy hne hnear' hε0 hε8
    have hex : Real.exp (-π * |d|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) (abs_nonneg d)
    unfold driftRem driftTerm
    refine hb.trans ?_
    have h1 : CR * e ^ 2 * Real.exp (-π * |d|) ≤ CR * e ^ 2 := by
      calc _ ≤ CR * e ^ 2 * 1 := mul_le_mul_of_nonneg_left hex (by positivity)
        _ = _ := by ring
    have h2 : C1 * (d ^ 2 + e ^ 2) * nearT t (dHat P c k x) ≤ C1 * (d ^ 2 * (16 * t ^ 2 / d ^ 2)) + C1 * e ^ 2 := by
      have hd2 : 0 < d ^ 2 := by positivity
      calc C1 * (d ^ 2 + e ^ 2) * nearT t (dHat P c k x) = C1 * (d ^ 2 * nearT t (dHat P c k x)) +
            C1 * (e ^ 2 * nearT t (dHat P c k x)) := by ring
        _ ≤ _ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTd hd2.le) hC1.le
          · calc C1 * (e ^ 2 * nearT t (dHat P c k x)) ≤ C1 * (e ^ 2 * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT1 (sq_nonneg e)) hC1.le
              _ = _ := by ring
    have h3 : d ^ 2 * (16 * t ^ 2 / d ^ 2) = 16 * t ^ 2 := by field_simp
    rw [h3] at h2
    have hx1 : 0 ≤ C2 * e ^ 2 := by positivity
    have hx2 : 0 ≤ (C2 / d1 + C2 / (64 * d1 ^ 2) + 16 * (4 * M5) / d1) * t ^ 2 := by positivity
    linarith
  · have hfar := not_le.1 hnear'
    have hy3 : y ∈ Icc xiStar (xiStar + 2) := ⟨hy.1, by linarith [hy.2]⟩
    have hx3 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy5 : y ∈ Icc (xiStar - ρ5) (xiStar + 1) := ⟨by linarith [hy.1], hy.2⟩
    have hy4 : y ∈ Icc (xiStar - ρ4) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hXi := hsite c hcb (k := k) (x := x) hx3 (by exact hy3) hne hε0 hε8
    have hg2 := (hlip2 c hce y hy5).2.2.1
    have hg1 := (hlip c hcd y hy4).2.1
    have hdr : driftRem P c k x = XiDet P c k x -
        deriv (deriv (tauHat P.toCutoffParams c)) y / deriv (tauHat P.toCutoffParams c) y * d *
          nearT t (dHat P c k x) := by
      unfold driftRem driftTerm; rfl
    set g := deriv (deriv (tauHat P.toCutoffParams c)) y / deriv (tauHat P.toCutoffParams c) y with hgdef
    have hg : |g| ≤ 4 * M5 := by
      rw [hgdef, abs_div, abs_of_pos (by linarith : 0 < deriv (tauHat P.toCutoffParams c) y),
        div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hg1 hM5.le
      linarith
    have hd2 : d1 ^ 2 < d ^ 2 := by
      have := pow_lt_pow_left₀ hfar hd1.le (by norm_num : (2 : ℕ) ≠ 0)
      rwa [sq_abs] at this
    have hdt : |g * d * nearT t (dHat P c k x)| ≤ 64 * M5 / d1 * t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hT0]
      have h1 : |g| * |d| ≤ 4 * M5 * |d| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      have h2 : |d| * nearT t (dHat P c k x) ≤ |d| * (16 * t ^ 2 / d ^ 2) :=
        mul_le_mul_of_nonneg_left hTd (abs_nonneg _)
      have h3 : |d| * (16 * t ^ 2 / d ^ 2) = 16 * t ^ 2 / |d| := by
        rw [← sq_abs d]; field_simp
      have h4 : 16 * t ^ 2 / |d| ≤ 16 * t ^ 2 / d1 :=
        div_le_div_of_nonneg_left (by positivity) hd1 hfar.le
      calc |g| * |d| * nearT t (dHat P c k x) = |g| * (|d| * nearT t (dHat P c k x)) := by ring
        _ ≤ 4 * M5 * (16 * t ^ 2 / d1) := by
          apply mul_le_mul hg ((h2.trans (h3.le)).trans h4) (mul_nonneg (abs_nonneg _) hT0) (by positivity)
        _ = 64 * M5 / d1 * t ^ 2 := by ring
    have hX1 : C2 * e ^ 2 * Real.exp (-π * |d|) ≤ C2 * e ^ 2 := by
      have hex : Real.exp (-π * |d|) ≤ 1 := by
        rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) (abs_nonneg d)
      calc _ ≤ C2 * e ^ 2 * 1 := mul_le_mul_of_nonneg_left hex (by positivity)
        _ = _ := by ring
    have hX2 : C2 * (|d| + e ^ 2) * (t ^ 2 / d ^ 2) ≤ C2 / d1 * t ^ 2 + C2 / (64 * d1 ^ 2) * t ^ 2 := by
      have hdd : 0 < d ^ 2 := by positivity
      have hdd1 : 0 < d1 ^ 2 := by positivity
      have e1 : |d| * (t ^ 2 / d ^ 2) = t ^ 2 / |d| := by rw [← sq_abs d]; field_simp
      have e2 : t ^ 2 / |d| ≤ t ^ 2 / d1 := div_le_div_of_nonneg_left (sq_nonneg t) hd1 hfar.le
      have e3 : e ^ 2 * (t ^ 2 / d ^ 2) ≤ 1 / 64 * (t ^ 2 / d1 ^ 2) := by
        have he : e ^ 2 ≤ 1 / 64 := by nlinarith only [hε0, hε8]
        have : t ^ 2 / d ^ 2 ≤ t ^ 2 / d1 ^ 2 := div_le_div_of_nonneg_left (sq_nonneg t) hdd1 hd2.le
        exact mul_le_mul he this (by positivity) (by norm_num)
      calc C2 * (|d| + e ^ 2) * (t ^ 2 / d ^ 2) = C2 * (|d| * (t ^ 2 / d ^ 2)) + C2 * (e ^ 2 * (t ^ 2 / d ^ 2)) := by ring
        _ ≤ C2 * (t ^ 2 / d1) + C2 * (1 / 64 * (t ^ 2 / d1 ^ 2)) := by
          rw [e1]; exact add_le_add (mul_le_mul_of_nonneg_left e2 hC2.le) (mul_le_mul_of_nonneg_left e3 hC2.le)
        _ = _ := by field_simp
    rw [hdr]
    refine (abs_sub _ _).trans ?_
    have hx1 : 0 ≤ (CR + C1) * e ^ 2 := by positivity
    have hx2 : 0 ≤ 16 * C1 * t ^ 2 := by positivity
    have hx3' : 0 ≤ 16 * (4 * M5) / d1 * t ^ 2 := by positivity
    have : 64 * M5 / d1 = 16 * (4 * M5) / d1 := by ring
    rw [this] at hdt
    linarith

/-- **The `driftRem` sum on the paired range is `O(1/c)`.**  Per-site data as in `xiDet_xiStar_sum`:
`ε'² ≤ E λ³`, `ε̃² ≤ B² ε'²`. -/
theorem driftRem_sum (P : UpperParams) (E B ν : ℝ) (hE : 0 ≤ E) (hB : 0 ≤ B) (hν : 0 < ν) :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (n M : ℕ) (x : ℝ),
      x ∈ Icc (xiStar - ρ) (xiStar + 1) → (M : ℝ) ≤ ν * c →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
        chiTilde P.toCutoffParams c (j : ℝ) ∈ Icc xiStar (xiStar + 1) ∧ x ≠ chiTilde P.toCutoffParams c (j : ℝ) ∧
        0 < epsPrime P c j ∧ epsPrime P c j ≤ 1 / 8 ∧ epsPrime P c j ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c j ^ 2 ≤ B ^ 2 * epsPrime P c j ^ 2) →
      ∑ m ∈ Finset.Icc 1 M, (|driftRem P c (n + m) x| + |driftRem P c (n - m) x|) ≤ C / c := by
  obtain ⟨ρ, A1, A2, c1, hρ, hρξ, hA1, hA2, hc1, h⟩ := driftRem_le P
  have hk := kTip_pos
  refine ⟨ρ, 2 * ν * ((A1 + A2 * B ^ 2) * E) / kTip ^ 2, c1, hρ, hρξ, by positivity, hc1, fun c hc n M x hx hM hdat => ?_⟩
  have hc0 : 0 < c := by linarith
  have hcube := UpperE6.lam_cube hc0
  have hsite : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
      |driftRem P c j x| ≤ (A1 + A2 * B ^ 2) * E * lam c ^ 3 := by
    intro m hm j hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdat m hm j hj
    have := h c hc hx h1 h2 h3 h4
    refine this.trans ?_
    calc A1 * epsPrime P c j ^ 2 + A2 * epsTil P c j ^ 2 ≤ A1 * (E * lam c ^ 3) + A2 * (B ^ 2 * (E * lam c ^ 3)) := by
          apply add_le_add (mul_le_mul_of_nonneg_left h5 hA1)
          exact mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg B))) hA2
      _ = _ := by ring
  have hterm : ∀ m ∈ Finset.Icc 1 M, |driftRem P c (n + m) x| + |driftRem P c (n - m) x| ≤
      2 * ((A1 + A2 * B ^ 2) * E * lam c ^ 3) := fun m hm =>
    by have := hsite m hm (n + m) (Or.inl rfl); have := hsite m hm (n - m) (Or.inr rfl); linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hl3 : lam c ^ 3 = 1 / ((kTip * c) ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [hl3]
  have hK : 0 ≤ (A1 + A2 * B ^ 2) * E := by positivity
  have : (M : ℝ) * (2 * ((A1 + A2 * B ^ 2) * E * (1 / (kTip * c) ^ 2))) ≤
      ν * c * (2 * ((A1 + A2 * B ^ 2) * E * (1 / (kTip * c) ^ 2))) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.driftRem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driftRem_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.driftRem_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driftRem_sum

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem driftRem_leOf (D : UpperDatum) (P : UpperParams) : ∃ ρ A1 A2 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 1) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
      0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      |driftRemOf D P c k x| ≤ A1 * epsPrimeOf D P c k ^ 2 + A2 * epsTilOf D P c k ^ 2 := by
  obtain ⟨ρ1, C1, CR, d1, c1a, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hc1a, hnear⟩ := xiDet_drift_winOf D P
  obtain ⟨ρ2, C2, c1b, hρ2, hρ2ξ, hC2, hc1b, hsite⟩ := xiDet_site_leOf D P
  obtain ⟨ρ3, c1c, hρ3, hρ3ξ, hc1c, hsub⟩ := tauHat_sub_geOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρ4, M4, c1d, hρ4, hρ4ξ, hM4, hc1d, hlip⟩ := tauHat_lipOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρ5, M5, c1e, hρ5, hρ5ξ, hM5, hc1e, hlip2⟩ := tauHat_lip2Of D.toOuterTipDatum P.toCutoffParams
  set ρ := min (min (min ρ1 ρ2) (min ρ3 ρ4)) ρ5 with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (lt_min hρ1 hρ2) (lt_min hρ3 hρ4)) hρ5
  have hρ1' : ρ ≤ ρ1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ3 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ4' : ρ ≤ ρ4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ5' : ρ ≤ ρ5 := min_le_right _ _
  have hd1p := hd1
  refine ⟨ρ, CR + C1 + C2, 16 * C1 + C2 / d1 + C2 / (64 * d1 ^ 2) + 16 * (4 * M5) / d1,
    max (max (max c1a c1b) (max c1c c1d)) c1e, hρ0, lt_of_le_of_lt hρ1' hρ1ξ, by positivity, by positivity,
    le_trans hc1a (le_trans (le_max_left c1a c1b) (le_trans (le_max_left _ (max c1c c1d)) (le_max_left _ c1e))),
    fun c hc k x hx hy hne hε0 hε8 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcb⟩, hcc, hcd⟩, hce⟩ := hc
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  set e := epsPrimeOf D P c k with hedef
  set t := epsTilOf D P c k with htdef
  set d := x - y with hddef
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hdpos : 0 < |d| := abs_pos.2 hd0
  have hxI : x ∈ Icc (xiStar - ρ) (xiStar + 1) := hx
  have hx2 : x ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy2 : y ∈ Icc (xiStar - ρ3) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hD4 : |d| / 4 ≤ |dHatOf D P c k x| := by
    have := hsub c hcc x hx2 y hy2
    unfold dHatOf; rw [← hydef]; exact this
  have hD0 : dHatOf D P c k x ≠ 0 := by
    intro h; rw [h, abs_zero] at hD4; linarith
  have hT1 := nearT_le_one (a := t) hD0
  have hTd : nearT t (dHatOf D P c k x) ≤ 16 * t ^ 2 / d ^ 2 := by
    refine (nearT_le_div hD0).trans ?_
    have hDsq : d ^ 2 ≤ 16 * dHatOf D P c k x ^ 2 := by
      have : |d| ≤ 4 * |dHatOf D P c k x| := by linarith
      have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [mul_pow, sq_abs, sq_abs] at h2; nlinarith [h2]
    have hd2 : 0 < d ^ 2 := by positivity
    have hD2 : 0 < dHatOf D P c k x ^ 2 := by positivity
    rw [div_le_div_iff₀ hD2 hd2]
    nlinarith [mul_le_mul_of_nonneg_left hDsq (sq_nonneg t)]
  have hT0 : 0 ≤ nearT t (dHatOf D P c k x) := by unfold nearT; positivity
  by_cases hnear' : |d| ≤ d1
  · have hb := hnear c hca (k := k) (x := x) (by exact ⟨by linarith [hx.1, hρ1'], hx.2⟩) hy hne hnear' hε0 hε8
    have hex : Real.exp (-π * |d|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) (abs_nonneg d)
    unfold driftRemOf driftTermOf
    refine hb.trans ?_
    have h1 : CR * e ^ 2 * Real.exp (-π * |d|) ≤ CR * e ^ 2 := by
      calc _ ≤ CR * e ^ 2 * 1 := mul_le_mul_of_nonneg_left hex (by positivity)
        _ = _ := by ring
    have h2 : C1 * (d ^ 2 + e ^ 2) * nearT t (dHatOf D P c k x) ≤ C1 * (d ^ 2 * (16 * t ^ 2 / d ^ 2)) + C1 * e ^ 2 := by
      have hd2 : 0 < d ^ 2 := by positivity
      calc C1 * (d ^ 2 + e ^ 2) * nearT t (dHatOf D P c k x) = C1 * (d ^ 2 * nearT t (dHatOf D P c k x)) +
            C1 * (e ^ 2 * nearT t (dHatOf D P c k x)) := by ring
        _ ≤ _ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTd hd2.le) hC1.le
          · calc C1 * (e ^ 2 * nearT t (dHatOf D P c k x)) ≤ C1 * (e ^ 2 * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT1 (sq_nonneg e)) hC1.le
              _ = _ := by ring
    have h3 : d ^ 2 * (16 * t ^ 2 / d ^ 2) = 16 * t ^ 2 := by field_simp
    rw [h3] at h2
    have hx1 : 0 ≤ C2 * e ^ 2 := by positivity
    have hx2 : 0 ≤ (C2 / d1 + C2 / (64 * d1 ^ 2) + 16 * (4 * M5) / d1) * t ^ 2 := by positivity
    linarith
  · have hfar := not_le.1 hnear'
    have hy3 : y ∈ Icc xiStar (xiStar + 2) := ⟨hy.1, by linarith [hy.2]⟩
    have hx3 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy5 : y ∈ Icc (xiStar - ρ5) (xiStar + 1) := ⟨by linarith [hy.1], hy.2⟩
    have hy4 : y ∈ Icc (xiStar - ρ4) (xiStar + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hXi := hsite c hcb (k := k) (x := x) hx3 (by exact hy3) hne hε0 hε8
    have hg2 := (hlip2 c hce y hy5).2.2.1
    have hg1 := (hlip c hcd y hy4).2.1
    have hdr : driftRemOf D P c k x = XiDetOf D P c k x -
        deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) y / deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y * d *
          nearT t (dHatOf D P c k x) := by
      unfold driftRemOf driftTermOf; rfl
    set g := deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) y / deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y with hgdef
    have hg : |g| ≤ 4 * M5 := by
      rw [hgdef, abs_div, abs_of_pos (by linarith : 0 < deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y),
        div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hg1 hM5.le
      linarith
    have hd2 : d1 ^ 2 < d ^ 2 := by
      have := pow_lt_pow_left₀ hfar hd1.le (by norm_num : (2 : ℕ) ≠ 0)
      rwa [sq_abs] at this
    have hdt : |g * d * nearT t (dHatOf D P c k x)| ≤ 64 * M5 / d1 * t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hT0]
      have h1 : |g| * |d| ≤ 4 * M5 * |d| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      have h2 : |d| * nearT t (dHatOf D P c k x) ≤ |d| * (16 * t ^ 2 / d ^ 2) :=
        mul_le_mul_of_nonneg_left hTd (abs_nonneg _)
      have h3 : |d| * (16 * t ^ 2 / d ^ 2) = 16 * t ^ 2 / |d| := by
        rw [← sq_abs d]; field_simp
      have h4 : 16 * t ^ 2 / |d| ≤ 16 * t ^ 2 / d1 :=
        div_le_div_of_nonneg_left (by positivity) hd1 hfar.le
      calc |g| * |d| * nearT t (dHatOf D P c k x) = |g| * (|d| * nearT t (dHatOf D P c k x)) := by ring
        _ ≤ 4 * M5 * (16 * t ^ 2 / d1) := by
          apply mul_le_mul hg ((h2.trans (h3.le)).trans h4) (mul_nonneg (abs_nonneg _) hT0) (by positivity)
        _ = 64 * M5 / d1 * t ^ 2 := by ring
    have hX1 : C2 * e ^ 2 * Real.exp (-π * |d|) ≤ C2 * e ^ 2 := by
      have hex : Real.exp (-π * |d|) ≤ 1 := by
        rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) (abs_nonneg d)
      calc _ ≤ C2 * e ^ 2 * 1 := mul_le_mul_of_nonneg_left hex (by positivity)
        _ = _ := by ring
    have hX2 : C2 * (|d| + e ^ 2) * (t ^ 2 / d ^ 2) ≤ C2 / d1 * t ^ 2 + C2 / (64 * d1 ^ 2) * t ^ 2 := by
      have hdd : 0 < d ^ 2 := by positivity
      have hdd1 : 0 < d1 ^ 2 := by positivity
      have e1 : |d| * (t ^ 2 / d ^ 2) = t ^ 2 / |d| := by rw [← sq_abs d]; field_simp
      have e2 : t ^ 2 / |d| ≤ t ^ 2 / d1 := div_le_div_of_nonneg_left (sq_nonneg t) hd1 hfar.le
      have e3 : e ^ 2 * (t ^ 2 / d ^ 2) ≤ 1 / 64 * (t ^ 2 / d1 ^ 2) := by
        have he : e ^ 2 ≤ 1 / 64 := by nlinarith only [hε0, hε8]
        have : t ^ 2 / d ^ 2 ≤ t ^ 2 / d1 ^ 2 := div_le_div_of_nonneg_left (sq_nonneg t) hdd1 hd2.le
        exact mul_le_mul he this (by positivity) (by norm_num)
      calc C2 * (|d| + e ^ 2) * (t ^ 2 / d ^ 2) = C2 * (|d| * (t ^ 2 / d ^ 2)) + C2 * (e ^ 2 * (t ^ 2 / d ^ 2)) := by ring
        _ ≤ C2 * (t ^ 2 / d1) + C2 * (1 / 64 * (t ^ 2 / d1 ^ 2)) := by
          rw [e1]; exact add_le_add (mul_le_mul_of_nonneg_left e2 hC2.le) (mul_le_mul_of_nonneg_left e3 hC2.le)
        _ = _ := by field_simp
    rw [hdr]
    refine (abs_sub _ _).trans ?_
    have hx1 : 0 ≤ (CR + C1) * e ^ 2 := by positivity
    have hx2 : 0 ≤ 16 * C1 * t ^ 2 := by positivity
    have hx3' : 0 ≤ 16 * (4 * M5) / d1 * t ^ 2 := by positivity
    have : 64 * M5 / d1 = 16 * (4 * M5) / d1 := by ring
    rw [this] at hdt
    linarith


/-- **The `driftRem` sum on the paired range is `O(1/c)`.**  Per-site data as in `xiDet_xiStar_sum`:
`ε'² ≤ E λ³`, `ε̃² ≤ B² ε'²`. -/
theorem driftRem_sumOf (D : UpperDatum) (P : UpperParams) (E B ν : ℝ) (hE : 0 ≤ E) (hB : 0 ≤ B) (hν : 0 < ν) :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (n M : ℕ) (x : ℝ),
      x ∈ Icc (xiStar - ρ) (xiStar + 1) → (M : ℝ) ≤ ν * c →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ) ∈ Icc xiStar (xiStar + 1) ∧ x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ) ∧
        0 < epsPrimeOf D P c j ∧ epsPrimeOf D P c j ≤ 1 / 8 ∧ epsPrimeOf D P c j ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c j ^ 2 ≤ B ^ 2 * epsPrimeOf D P c j ^ 2) →
      ∑ m ∈ Finset.Icc 1 M, (|driftRemOf D P c (n + m) x| + |driftRemOf D P c (n - m) x|) ≤ C / c := by
  obtain ⟨ρ, A1, A2, c1, hρ, hρξ, hA1, hA2, hc1, h⟩ := driftRem_leOf D P
  have hk := kTip_pos
  refine ⟨ρ, 2 * ν * ((A1 + A2 * B ^ 2) * E) / kTip ^ 2, c1, hρ, hρξ, by positivity, hc1, fun c hc n M x hx hM hdat => ?_⟩
  have hc0 : 0 < c := by linarith
  have hcube := UpperE6.lam_cube hc0
  have hsite : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
      |driftRemOf D P c j x| ≤ (A1 + A2 * B ^ 2) * E * lam c ^ 3 := by
    intro m hm j hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdat m hm j hj
    have := h c hc hx h1 h2 h3 h4
    refine this.trans ?_
    calc A1 * epsPrimeOf D P c j ^ 2 + A2 * epsTilOf D P c j ^ 2 ≤ A1 * (E * lam c ^ 3) + A2 * (B ^ 2 * (E * lam c ^ 3)) := by
          apply add_le_add (mul_le_mul_of_nonneg_left h5 hA1)
          exact mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg B))) hA2
      _ = _ := by ring
  have hterm : ∀ m ∈ Finset.Icc 1 M, |driftRemOf D P c (n + m) x| + |driftRemOf D P c (n - m) x| ≤
      2 * ((A1 + A2 * B ^ 2) * E * lam c ^ 3) := fun m hm =>
    by have := hsite m hm (n + m) (Or.inl rfl); have := hsite m hm (n - m) (Or.inr rfl); linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hl3 : lam c ^ 3 = 1 / ((kTip * c) ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [hl3]
  have hK : 0 ≤ (A1 + A2 * B ^ 2) * E := by positivity
  have : (M : ℝ) * (2 * ((A1 + A2 * B ^ 2) * E * (1 / (kTip * c) ^ 2))) ≤
      ν * c * (2 * ((A1 + A2 * B ^ 2) * E * (1 / (kTip * c) ^ 2))) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.driftRem_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driftRem_leOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.driftRem_sumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driftRem_sumOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
