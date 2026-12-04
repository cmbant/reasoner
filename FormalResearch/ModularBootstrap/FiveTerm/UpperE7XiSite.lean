module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip

/-!
# FIVE-U package E7, part 21: the per-site bound for `XiDet` away from the site (E7.7e)

`xiDet_site_le`: for `x ∈ [ξ_* - ρ, ξ_* + 2]`, a site `y = χ̃_k ∈ [ξ_*, ξ_* + 2]`, `x ≠ y`, `0 < ε'_k ≤ 1/8`:
`|XiDet_k(x)| ≤ C ε'² e^{-π|d|} + C (|d| + ε'²) ε̃²/d²`, `d = x - y`.  It merges the near bound `xiDet_near_win` and the far bound
(`xiDet_far_ge`, for any threshold `d_0 > 0`) using `|D̂| ≥ |d|/4` (`τ̂' ≥ 1/4` on `[ξ_* - ρ, ξ_* + 2]`), so that
`T ≤ ε̃²/D̂² ≤ 16 ε̃²/d²` and, on the far range, `1 ≤ |d|/d_1`.  Away from the site (`|d| ≫ ε`) this is the form summed
over `k` in E7.7.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Far pair, any threshold**: `|XiDet| ≤ C ε² e^{-π|d|} + ε̃²/D̂²` for `|x - χ̃_k| ≥ d₀`; `C` depends on `d₀` only. -/
theorem xiDet_far_ge {d₀ : ℝ} (hd₀ : 0 < d₀) : ∃ C : ℝ, 0 < C ∧ ∀ (P : UpperParams) {c : ℝ} {k : ℕ} {x : ℝ}, 0 < x →
    0 ≤ chiTilde P.toCutoffParams c (k : ℝ) → d₀ ≤ |x - chiTilde P.toCutoffParams c (k : ℝ)| →
    0 ≤ epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
    |XiDet P c k x| ≤ C * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
      epsTil P c k ^ 2 / dHat P c k x ^ 2 := by
  obtain ⟨C, hC, h⟩ := deltaDetune_le_of_dist_ge hd₀
  refine ⟨C, hC, fun P c k x hx hy hd h0 h8 => ?_⟩
  have hxy : x ≠ chiTilde P.toCutoffParams c (k : ℝ) := by
    intro e; rw [e, sub_self, abs_zero] at hd; linarith
  have hδ := h hy hx.le hd h0 h8
  obtain ⟨hδ0, -⟩ := deltaDetune_bounds_universal hy hx.le hxy h0 h8
  have hv : 0 ≤ epsTil P c k ^ 2 / dHat P c k x ^ 2 := by positivity
  have hl0 : 0 ≤ Real.log (1 + epsTil P c k ^ 2 / dHat P c k x ^ 2) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (1 + epsTil P c k ^ 2 / dHat P c k x ^ 2) ≤ epsTil P c k ^ 2 / dHat P c k x ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + epsTil P c k ^ 2 / dHat P c k x ^ 2 by linarith)
    linarith
  have hE : 0 ≤ C * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) := by positivity
  unfold XiDet
  rw [abs_le]
  constructor <;> linarith

/-- `|τ̂(x) - τ̂(y)| ≥ |x - y|/4` on `[ξ_* - ρ, ξ_* + 2]` (from `τ̂' ≥ 1/4`). -/
theorem tauHat_sub_ge (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      |x - y| / 4 ≤ |tauHat P c x - tauHat P c y| := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lip P
  refine ⟨ρ, c1, hρ, hρξ, hc1, fun c hc => ?_⟩
  have hmono : ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHat P c y - tauHat P c x := by
    intro x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHat P c)
      (fun t ht => (h c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h c hc t (interior_subset ht)).2.1
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · have := hmono x hx y hy hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have := hmono y hy x hx hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem xiDet_site_le (P : UpperParams) : ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTilde P.toCutoffParams c (k : ℝ) →
      0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      |XiDet P c k x| ≤ C * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
        C * (|x - chiTilde P.toCutoffParams c (k : ℝ)| + epsPrime P c k ^ 2) *
          (epsTil P c k ^ 2 / (x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2) := by
  have hxs := xiStar_pos
  obtain ⟨ρ1, C1, CR, d1, c1a, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hc1a, hnear⟩ := xiDet_near_win P
  obtain ⟨C2, hC2, hfar⟩ := xiDet_far_ge hd1
  obtain ⟨ρ2, c1b, hρ2, hρ2ξ, hc1b, hlow⟩ := tauHat_sub_ge P.toCutoffParams
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  refine ⟨ρ, CR + C2 + 16 * C1 + 16 / d1, max c1a c1b, hρ0, lt_of_le_of_lt (min_le_left _ _) hρ1ξ,
    by positivity, le_max_of_le_left hc1a, fun c hc k x hx hy hxy he0 he8 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  set ε := epsPrime P c k with hε
  set et := epsTil P c k with het
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hx.1, min_le_left ρ1 ρ2], hx.2⟩
  have hx2 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1, min_le_right ρ1 ρ2], hx.2⟩
  have hy2 : y ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hy.1, hρ2ξ], hy.2⟩
  have hdne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hd0 : 0 < |x - y| := abs_pos.2 hdne
  have hDl : |x - y| / 4 ≤ |dHat P c k x| := hlow c hcb x hx2 y hy2
  have hD0 : 0 < |dHat P c k x| := lt_of_lt_of_le (by linarith) hDl
  have hD2 : (x - y) ^ 2 / 16 ≤ dHat P c k x ^ 2 := by
    have h1 : (|x - y| / 4) ^ 2 ≤ |dHat P c k x| ^ 2 := pow_le_pow_left₀ (by positivity) hDl 2
    rw [sq_abs] at h1
    rw [div_pow, sq_abs] at h1
    linarith
  have hA : et ^ 2 / dHat P c k x ^ 2 ≤ 16 * (et ^ 2 / (x - y) ^ 2) := by
    have hq : 0 < (x - y) ^ 2 := by positivity
    have hDp : 0 < dHat P c k x ^ 2 := by have := abs_pos.1 hD0; positivity
    rw [div_le_iff₀ hDp]
    have : 16 * (et ^ 2 / (x - y) ^ 2) * dHat P c k x ^ 2 ≥ 16 * (et ^ 2 / (x - y) ^ 2) * ((x - y) ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    have e : 16 * (et ^ 2 / (x - y) ^ 2) * ((x - y) ^ 2 / 16) = et ^ 2 := by field_simp
    linarith
  have hG0 : 0 ≤ et ^ 2 / (x - y) ^ 2 := by positivity
  have hE0 : 0 ≤ ε ^ 2 * Real.exp (-π * |x - y|) := by positivity
  have hcomb : 0 ≤ (|x - y| + ε ^ 2) * (et ^ 2 / (x - y) ^ 2) := by positivity
  have hDne : dHat P c k x ≠ 0 := abs_pos.1 hD0
  set X : ℝ := ε ^ 2 * Real.exp (-π * |x - y|) with hX
  set Y : ℝ := (|x - y| + ε ^ 2) * (et ^ 2 / (x - y) ^ 2) with hY
  have hRHS : ∀ Cf : ℝ, Cf * ε ^ 2 * Real.exp (-π * |x - y|) + Cf * (|x - y| + ε ^ 2) * (et ^ 2 / (x - y) ^ 2) =
      Cf * X + Cf * Y := fun Cf => by rw [hX, hY]; ring
  rw [hRHS]
  by_cases hnr : |x - y| ≤ d1
  · have h := hnear c hca hx1 hy hxy hnr he0 he8
    have hT : nearT et (dHat P c k x) ≤ 16 * (et ^ 2 / (x - y) ^ 2) :=
      (nearT_le_div hDne).trans hA
    have h1 : C1 * (|x - y| + ε ^ 2) * nearT et (dHat P c k x) ≤ 16 * C1 * Y := by
      have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ C1 * (|x - y| + ε ^ 2))
      rw [hY]; nlinarith only [this]
    have h2 : CR * ε ^ 2 * Real.exp (-π * |x - y|) = CR * X := by rw [hX]; ring
    have h3 : 0 ≤ X := hE0
    have h4 : 0 ≤ Y := hcomb
    have hq : (0:ℝ) ≤ 16 / d1 := by positivity
    nlinarith only [h, h1, h2, mul_nonneg (add_nonneg (add_nonneg hC2.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hC1.le)) hq) h3,
      mul_nonneg (add_nonneg (add_nonneg hCR.le hC2.le) hq) h4]
  · push Not at hnr
    have h := hfar P (by linarith [hx.1, hρ0, hρ2ξ, min_le_right ρ1 ρ2, min_le_left ρ1 ρ2, hρ1ξ]) (by linarith [hy.1, hxs])
      hnr.le he0.le he8
    have h1 : et ^ 2 / dHat P c k x ^ 2 ≤ (16 / d1) * Y := by
      have e1 : 1 ≤ |x - y| / d1 := by rw [le_div_iff₀ hd1]; linarith
      have e2 : et ^ 2 / (x - y) ^ 2 ≤ ((|x - y| + ε ^ 2) / d1) * (et ^ 2 / (x - y) ^ 2) := by
        have : 1 ≤ (|x - y| + ε ^ 2) / d1 := by
          refine e1.trans ?_
          exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg ε]) hd1.le
        nlinarith only [this, hG0]
      calc et ^ 2 / dHat P c k x ^ 2 ≤ 16 * (et ^ 2 / (x - y) ^ 2) := hA
        _ ≤ 16 * (((|x - y| + ε ^ 2) / d1) * (et ^ 2 / (x - y) ^ 2)) := by linarith
        _ = (16 / d1) * Y := by rw [hY]; field_simp
    have h2 : C2 * ε ^ 2 * Real.exp (-π * |x - y|) = C2 * X := by rw [hX]; ring
    have h3 : 0 ≤ X := hE0
    have h4 : 0 ≤ Y := hcomb
    have hq : (0:ℝ) ≤ 16 / d1 := by positivity
    nlinarith only [h, h1, h2, mul_nonneg (add_nonneg (add_nonneg hCR.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hC1.le)) hq) h3,
      mul_nonneg (add_nonneg (add_nonneg hCR.le hC2.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hC1.le)) h4]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_site_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_site_le

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `|τ̂(x) - τ̂(y)| ≥ |x - y|/4` on `[ξ_* - ρ, ξ_* + 2]` (from `τ̂' ≥ 1/4`). -/
theorem tauHat_sub_geOf (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      |x - y| / 4 ≤ |tauHatOf D P c x - tauHatOf D P c y| := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lipOf D P
  refine ⟨ρ, c1, hρ, hρξ, hc1, fun c hc => ?_⟩
  have hmono : ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHatOf D P c y - tauHatOf D P c x := by
    intro x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHatOf D P c)
      (fun t ht => (h c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h c hc t (interior_subset ht)).2.1
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · have := hmono x hx y hy hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have := hmono y hy x hx hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_sub_geOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_sub_geOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Far pair, any threshold**: `|XiDet| ≤ C ε² e^{-π|d|} + ε̃²/D̂²` for `|x - χ̃_k| ≥ d₀`; `C` depends on `d₀` only. -/
theorem xiDet_far_geOf (D : UpperDatum) {d₀ : ℝ} (hd₀ : 0 < d₀) : ∃ C : ℝ, 0 < C ∧ ∀ (P : UpperParams) {c : ℝ} {k : ℕ} {x : ℝ}, 0 < x →
    0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) → d₀ ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| →
    0 ≤ epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
    |XiDetOf D P c k x| ≤ C * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
      epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 := by
  obtain ⟨C, hC, h⟩ := deltaDetune_le_of_dist_ge hd₀
  refine ⟨C, hC, fun P c k x hx hy hd h0 h8 => ?_⟩
  have hxy : x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
    intro e; rw [e, sub_self, abs_zero] at hd; linarith
  have hδ := h hy hx.le hd h0 h8
  obtain ⟨hδ0, -⟩ := deltaDetune_bounds_universal hy hx.le hxy h0 h8
  have hv : 0 ≤ epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 := by positivity
  have hl0 : 0 ≤ Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2) ≤ epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 by linarith)
    linarith
  have hE : 0 ≤ C * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) := by positivity
  unfold XiDetOf
  rw [abs_le]
  constructor <;> linarith


theorem xiDet_site_leOf (D : UpperDatum) (P : UpperParams) : ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
      0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      |XiDetOf D P c k x| ≤ C * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
        C * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| + epsPrimeOf D P c k ^ 2) *
          (epsTilOf D P c k ^ 2 / (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2) := by
  have hxs := xiStar_pos
  obtain ⟨ρ1, C1, CR, d1, c1a, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hc1a, hnear⟩ := xiDet_near_winOf D P
  obtain ⟨C2, hC2, hfar⟩ := xiDet_far_geOf D hd1
  obtain ⟨ρ2, c1b, hρ2, hρ2ξ, hc1b, hlow⟩ := tauHat_sub_geOf D.toOuterTipDatum P.toCutoffParams
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  refine ⟨ρ, CR + C2 + 16 * C1 + 16 / d1, max c1a c1b, hρ0, lt_of_le_of_lt (min_le_left _ _) hρ1ξ,
    by positivity, le_max_of_le_left hc1a, fun c hc k x hx hy hxy he0 he8 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  set ε := epsPrimeOf D P c k with hε
  set et := epsTilOf D P c k with het
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hx.1, min_le_left ρ1 ρ2], hx.2⟩
  have hx2 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1, min_le_right ρ1 ρ2], hx.2⟩
  have hy2 : y ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hy.1, hρ2ξ], hy.2⟩
  have hdne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hd0 : 0 < |x - y| := abs_pos.2 hdne
  have hDl : |x - y| / 4 ≤ |dHatOf D P c k x| := hlow c hcb x hx2 y hy2
  have hD0 : 0 < |dHatOf D P c k x| := lt_of_lt_of_le (by linarith) hDl
  have hD2 : (x - y) ^ 2 / 16 ≤ dHatOf D P c k x ^ 2 := by
    have h1 : (|x - y| / 4) ^ 2 ≤ |dHatOf D P c k x| ^ 2 := pow_le_pow_left₀ (by positivity) hDl 2
    rw [sq_abs] at h1
    rw [div_pow, sq_abs] at h1
    linarith
  have hA : et ^ 2 / dHatOf D P c k x ^ 2 ≤ 16 * (et ^ 2 / (x - y) ^ 2) := by
    have hq : 0 < (x - y) ^ 2 := by positivity
    have hDp : 0 < dHatOf D P c k x ^ 2 := by have := abs_pos.1 hD0; positivity
    rw [div_le_iff₀ hDp]
    have : 16 * (et ^ 2 / (x - y) ^ 2) * dHatOf D P c k x ^ 2 ≥ 16 * (et ^ 2 / (x - y) ^ 2) * ((x - y) ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    have e : 16 * (et ^ 2 / (x - y) ^ 2) * ((x - y) ^ 2 / 16) = et ^ 2 := by field_simp
    linarith
  have hG0 : 0 ≤ et ^ 2 / (x - y) ^ 2 := by positivity
  have hE0 : 0 ≤ ε ^ 2 * Real.exp (-π * |x - y|) := by positivity
  have hcomb : 0 ≤ (|x - y| + ε ^ 2) * (et ^ 2 / (x - y) ^ 2) := by positivity
  have hDne : dHatOf D P c k x ≠ 0 := abs_pos.1 hD0
  set X : ℝ := ε ^ 2 * Real.exp (-π * |x - y|) with hX
  set Y : ℝ := (|x - y| + ε ^ 2) * (et ^ 2 / (x - y) ^ 2) with hY
  have hRHS : ∀ Cf : ℝ, Cf * ε ^ 2 * Real.exp (-π * |x - y|) + Cf * (|x - y| + ε ^ 2) * (et ^ 2 / (x - y) ^ 2) =
      Cf * X + Cf * Y := fun Cf => by rw [hX, hY]; ring
  rw [hRHS]
  by_cases hnr : |x - y| ≤ d1
  · have h := hnear c hca hx1 hy hxy hnr he0 he8
    have hT : nearT et (dHatOf D P c k x) ≤ 16 * (et ^ 2 / (x - y) ^ 2) :=
      (nearT_le_div hDne).trans hA
    have h1 : C1 * (|x - y| + ε ^ 2) * nearT et (dHatOf D P c k x) ≤ 16 * C1 * Y := by
      have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ C1 * (|x - y| + ε ^ 2))
      rw [hY]; nlinarith only [this]
    have h2 : CR * ε ^ 2 * Real.exp (-π * |x - y|) = CR * X := by rw [hX]; ring
    have h3 : 0 ≤ X := hE0
    have h4 : 0 ≤ Y := hcomb
    have hq : (0:ℝ) ≤ 16 / d1 := by positivity
    nlinarith only [h, h1, h2, mul_nonneg (add_nonneg (add_nonneg hC2.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hC1.le)) hq) h3,
      mul_nonneg (add_nonneg (add_nonneg hCR.le hC2.le) hq) h4]
  · push Not at hnr
    have h := hfar P (by linarith [hx.1, hρ0, hρ2ξ, min_le_right ρ1 ρ2, min_le_left ρ1 ρ2, hρ1ξ]) (by linarith [hy.1, hxs])
      hnr.le he0.le he8
    have h1 : et ^ 2 / dHatOf D P c k x ^ 2 ≤ (16 / d1) * Y := by
      have e1 : 1 ≤ |x - y| / d1 := by rw [le_div_iff₀ hd1]; linarith
      have e2 : et ^ 2 / (x - y) ^ 2 ≤ ((|x - y| + ε ^ 2) / d1) * (et ^ 2 / (x - y) ^ 2) := by
        have : 1 ≤ (|x - y| + ε ^ 2) / d1 := by
          refine e1.trans ?_
          exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg ε]) hd1.le
        nlinarith only [this, hG0]
      calc et ^ 2 / dHatOf D P c k x ^ 2 ≤ 16 * (et ^ 2 / (x - y) ^ 2) := hA
        _ ≤ 16 * (((|x - y| + ε ^ 2) / d1) * (et ^ 2 / (x - y) ^ 2)) := by linarith
        _ = (16 / d1) * Y := by rw [hY]; field_simp
    have h2 : C2 * ε ^ 2 * Real.exp (-π * |x - y|) = C2 * X := by rw [hX]; ring
    have h3 : 0 ≤ X := hE0
    have h4 : 0 ≤ Y := hcomb
    have hq : (0:ℝ) ≤ 16 / d1 := by positivity
    nlinarith only [h, h1, h2, mul_nonneg (add_nonneg (add_nonneg hCR.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hC1.le)) hq) h3,
      mul_nonneg (add_nonneg (add_nonneg hCR.le hC2.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hC1.le)) h4]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far_geOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far_geOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_site_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_site_leOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
