module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif2

/-!
# FIVE-U package E7, part 74: uniform-radius versions of the radius feeders of `e7_assembly` and `e7_hb3`

Each `_unif` lemma here takes its window radius from the absolute lemmas of `UpperE7Unif` (`tauHat_lip_unif`,
`sigmaHat_window_unif`, ...) and quantifies it before `P`; only the thresholds `c_1` depend on `P`.  The proofs are the
original ones with the absolute facts moved before `intro P`.

* `tauHat_sub_ge_unif` (radius of `tauHat_sub_ge`);
* `tauHat_deriv_upper_unif` (radius of `tauHat_deriv_upper`);
* `sigmaHat_le_iff_unif` (radius of `sigmaHat_le_iff`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- **Uniform near-tip window for `XiDet`.**  The radius `ρ` and the constants `C1`, `CR`, `d1` are absolute (they depend
only on the absolute Lipschitz data `M`); `c_1` depends on `P`. -/
theorem xiDet_near_win_unif : ∃ ρ C1 CR d1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C1 ∧ 0 < CR ∧ 0 < d1 ∧ d1 ≤ 1 / 10 ∧
    ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTilde P.toCutoffParams c (k : ℝ) →
      |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ d1 → 0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      |XiDet P c k x| ≤ CR * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
        C1 * (|x - chiTilde P.toCutoffParams c (k : ℝ)| + epsPrime P c k ^ 2) *
          nearT (epsTil P c k) (dHat P c k x) := by
  obtain ⟨ρ0, M, hρ0, hρξ, hM, hlipU⟩ := tauHat_lip_unif
  have hxs := xiStar_pos
  obtain ⟨CR, hCR, hnear⟩ := xiDet_near
  set ρ := min ρ0 (xiStar / 2) with hρ
  have hρp : 0 < ρ := lt_min hρ0 (by positivity)
  set d1 : ℝ := min (1 / 10) (1 / (40 * M)) with hd1
  have hd1p : 0 < d1 := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, 24 * M + 4, CR, d1, hρp, lt_of_le_of_lt (min_le_left _ _) hρξ, by positivity, hCR, hd1p,
    min_le_left _ _, fun P => ?_⟩
  obtain ⟨c1, hc1, hlip⟩ := hlipU P.toCutoffParams
  refine ⟨c1, hc1, fun c hc k x hx hy hxy hd he0 he8 => ?_⟩
  have hρ0' : ρ ≤ ρ0 := min_le_left _ _
  have hρ2 : ρ ≤ xiStar / 2 := min_le_right _ _
  have hx' : x ∈ Icc (xiStar - ρ0) (xiStar + 2) := ⟨by linarith [hx.1], hx.2⟩
  have hy' : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ0) (xiStar + 2) :=
    ⟨by linarith [hy.1], hy.2⟩
  have hdd : |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 := hd.trans (min_le_left _ _)
  have hMd : M * |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 / 10 := by
    have h1 : |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / (40 * M) := hd.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcT := hnear P (by linarith) (a := xiStar - ρ0) (b := xiStar + 2) (L := M) (cτ := 1 / 4) (by norm_num) hM.le
    (fun t ht => (hlip c hc t ht).1)
    (fun t ht s hs => (hlip c hc t ht).2.2 s hs) (fun t ht => (hlip c hc t ht).2.1) hx' hy'
    (by linarith [hx.1]) hy.1 hxy hdd hMd he0 he8
  refine hcT.trans ?_
  have hd0 := abs_nonneg (x - chiTilde P.toCutoffParams c (k : ℝ))
  have hT0 := nearT_nonneg (epsTil P c k) (dHat P c k x)
  have hcoef : 2 * (3 * (M * |x - chiTilde P.toCutoffParams c (k : ℝ)| / (1 / 4)) + 2 * epsPrime P c k ^ 2 +
      |x - chiTilde P.toCutoffParams c (k : ℝ)|) ≤
      (24 * M + 4) * (|x - chiTilde P.toCutoffParams c (k : ℝ)| + epsPrime P c k ^ 2) := by
    nlinarith only [hd0, sq_nonneg (epsPrime P c k), hM, mul_nonneg hM.le hd0]
  have := mul_le_mul_of_nonneg_right hcoef hT0
  linarith


/-- **Uniform site bound for `XiDet`.**  Radius and constant are absolute; `c_1` depends on `P`. -/
theorem xiDet_site_le_unif : ∃ ρ C : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTilde P.toCutoffParams c (k : ℝ) →
      0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
      |XiDet P c k x| ≤ C * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
        C * (|x - chiTilde P.toCutoffParams c (k : ℝ)| + epsPrime P c k ^ 2) *
          (epsTil P c k ^ 2 / (x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2) := by
  have hxs := xiStar_pos
  obtain ⟨ρ1, C1, CR, d1, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hnearU⟩ := xiDet_near_win_unif
  obtain ⟨C2, hC2, hfar⟩ := xiDet_far_ge hd1
  obtain ⟨ρ2, hρ2, hρ2ξ, hlowU⟩ := tauHat_sub_ge_unif
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  refine ⟨ρ, CR + C2 + 16 * C1 + 16 / d1, hρ0, lt_of_le_of_lt (min_le_left _ _) hρ1ξ,
    by positivity, fun P => ?_⟩
  obtain ⟨c1a, hc1a, hnear⟩ := hnearU P
  obtain ⟨c1b, hc1b, hlow⟩ := hlowU P.toCutoffParams
  refine ⟨max c1a c1b, le_max_of_le_left hc1a, fun c hc k x hx hy hxy he0 he8 => ?_⟩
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


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_near_win_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_near_win_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_site_le_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_site_le_unif

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform near-tip window for `XiDet`.**  The radius `ρ` and the constants `C1`, `CR`, `d1` are absolute (they depend
only on the absolute Lipschitz data `M`); `c_1` depends on `P`. -/
theorem xiDet_near_win_unifOf (D : UpperDatum) : ∃ ρ C1 CR d1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C1 ∧ 0 < CR ∧ 0 < d1 ∧ d1 ≤ 1 / 10 ∧
    ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
      |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ d1 → 0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      |XiDetOf D P c k x| ≤ CR * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
        C1 * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| + epsPrimeOf D P c k ^ 2) *
          nearT (epsTilOf D P c k) (dHatOf D P c k x) := by
  obtain ⟨ρ0, M, hρ0, hρξ, hM, hlipU⟩ := tauHat_lip_unifOf D.toOuterTipDatum
  have hxs := xiStar_pos
  obtain ⟨CR, hCR, hnear⟩ := xiDet_nearOf D
  set ρ := min ρ0 (xiStar / 2) with hρ
  have hρp : 0 < ρ := lt_min hρ0 (by positivity)
  set d1 : ℝ := min (1 / 10) (1 / (40 * M)) with hd1
  have hd1p : 0 < d1 := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, 24 * M + 4, CR, d1, hρp, lt_of_le_of_lt (min_le_left _ _) hρξ, by positivity, hCR, hd1p,
    min_le_left _ _, fun P => ?_⟩
  obtain ⟨c1, hc1, hlip⟩ := hlipU P.toCutoffParams
  refine ⟨c1, hc1, fun c hc k x hx hy hxy hd he0 he8 => ?_⟩
  have hρ0' : ρ ≤ ρ0 := min_le_left _ _
  have hρ2 : ρ ≤ xiStar / 2 := min_le_right _ _
  have hx' : x ∈ Icc (xiStar - ρ0) (xiStar + 2) := ⟨by linarith [hx.1], hx.2⟩
  have hy' : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ0) (xiStar + 2) :=
    ⟨by linarith [hy.1], hy.2⟩
  have hdd : |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 := hd.trans (min_le_left _ _)
  have hMd : M * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 / 10 := by
    have h1 : |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / (40 * M) := hd.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcT := hnear P (by linarith) (a := xiStar - ρ0) (b := xiStar + 2) (L := M) (cτ := 1 / 4) (by norm_num) hM.le
    (fun t ht => (hlip c hc t ht).1)
    (fun t ht s hs => (hlip c hc t ht).2.2 s hs) (fun t ht => (hlip c hc t ht).2.1) hx' hy'
    (by linarith [hx.1]) hy.1 hxy hdd hMd he0 he8
  refine hcT.trans ?_
  have hd0 := abs_nonneg (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))
  have hT0 := nearT_nonneg (epsTilOf D P c k) (dHatOf D P c k x)
  have hcoef : 2 * (3 * (M * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| / (1 / 4)) + 2 * epsPrimeOf D P c k ^ 2 +
      |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) ≤
      (24 * M + 4) * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| + epsPrimeOf D P c k ^ 2) := by
    nlinarith only [hd0, sq_nonneg (epsPrimeOf D P c k), hM, mul_nonneg hM.le hd0]
  have := mul_le_mul_of_nonneg_right hcoef hT0
  linarith



/-- **Uniform site bound for `XiDet`.**  Radius and constant are absolute; `c_1` depends on `P`. -/
theorem xiDet_site_le_unifOf (D : UpperDatum) : ∃ ρ C : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < C ∧ ∀ P : UpperParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {k : ℕ} {x : ℝ}, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
      0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
      |XiDetOf D P c k x| ≤ C * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
        C * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| + epsPrimeOf D P c k ^ 2) *
          (epsTilOf D P c k ^ 2 / (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2) := by
  have hxs := xiStar_pos
  obtain ⟨ρ1, C1, CR, d1, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hnearU⟩ := xiDet_near_win_unifOf D
  obtain ⟨C2, hC2, hfar⟩ := xiDet_far_geOf D hd1
  obtain ⟨ρ2, hρ2, hρ2ξ, hlowU⟩ := tauHat_sub_ge_unifOf D.toOuterTipDatum
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  refine ⟨ρ, CR + C2 + 16 * C1 + 16 / d1, hρ0, lt_of_le_of_lt (min_le_left _ _) hρ1ξ,
    by positivity, fun P => ?_⟩
  obtain ⟨c1a, hc1a, hnear⟩ := hnearU P
  obtain ⟨c1b, hc1b, hlow⟩ := hlowU P.toCutoffParams
  refine ⟨max c1a c1b, le_max_of_le_left hc1a, fun c hc k x hx hy hxy he0 he8 => ?_⟩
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



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_near_win_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_near_win_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_site_le_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_site_le_unifOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
