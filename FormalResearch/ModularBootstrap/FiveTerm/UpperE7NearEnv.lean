module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Central
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SiteData

/-!
# FIVE-U package E7, part 63: the sharp near-site envelope for `XiDet` (E7.9, near-site term)

`xiDet_nearsite_env`: for every site `2 ≤ k ≤ 2N` and every `x ∈ [ξ_* - ρ, ξ_* + 2]` off the site,
`|XiDet_k(x)| ≤ C (ε'² + ε'²/(|x - χ̃_k| + ε'))` (`nearN ε' (x - χ̃_k)`).  Away from the site (`|d| ≥ ε'`) it is
`xiDet_site_le` with `ε̃ ≤ B ε'`; on `|d| ≤ ε'` it is `xiDet_central` with `w = ε'` (`ε' ≤ d_1` since `ε'² ≤ E λ³`).
This is the form whose product with `‖W‖ ≲ n^{-1/3}(d² + ε'²)/λ²` is integrable without a logarithm.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The near-site envelope `ε² + ε²/(|d| + ε)`. -/
noncomputable def nearN (e d : ℝ) : ℝ := e ^ 2 + e ^ 2 / (|d| + e)

lemma nearN_nonneg {e : ℝ} (he : 0 ≤ e) (d : ℝ) : 0 ≤ nearN e d := by
  unfold nearN; positivity

theorem xiDet_nearsite_env (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ∀ x : ℝ, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
        x ≠ chiTilde P.toCutoffParams c (k : ℝ) →
        |XiDet P c k x| ≤ C * nearN (epsPrime P c k) (x - chiTilde P.toCutoffParams c (k : ℝ)) := by
  obtain ⟨ρ1, C1, c1a, hρ1, hρ1ξ, hC1, hc1a, hsite⟩ := xiDet_site_le P
  obtain ⟨ρ2, C2, d1, c1b, hρ2, hρ2ξ, hC2, hd1, hc1b, hcen⟩ := xiDet_central P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨c1l, hc1l, hlam⟩ := lam_le_of_large (ε := d1 ^ 2 / (E + 1)) (by positivity)
  refine ⟨min ρ1 ρ2, C1 * (1 + 2 * B ^ 2 + B ^ 2) + 2 * C2 + C2, max (max c1a c1b) (max c1s c1l), lt_min hρ1 hρ2,
    lt_of_le_of_lt (min_le_left _ _) hρ1ξ, by positivity,
    le_trans hc1a ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hH k hk hk2 x hx hxk => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hca, hcb⟩, hcs, hcl⟩ := hc
  have hc0 : 0 < c := by linarith [hc1a, hca]
  obtain ⟨hl1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  obtain ⟨hy, -, he0, he8, heE, heT⟩ := hdata k hk hk2
  have hy' : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) := ⟨hy.1, by linarith [hy.2]⟩
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hx.1, min_le_left ρ1 ρ2], hx.2⟩
  have hx2 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1, min_le_right ρ1 ρ2], hx.2⟩
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  set e := epsPrime P c k with he
  have hd0 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxk)
  have hsum0 : 0 < |x - y| + e := by linarith
  have hnN : nearN e (x - y) = e ^ 2 + e ^ 2 / (|x - y| + e) := rfl
  have hq0 : 0 ≤ e ^ 2 / (|x - y| + e) := by positivity
  have hCnn : 0 ≤ C1 * (1 + 2 * B ^ 2 + B ^ 2) + 2 * C2 + C2 := by positivity
  rw [hnN]
  by_cases hnr : e ≤ |x - y|
  · -- away from the site
    have h := hsite c hca hx1 hy' hxk he0 he8
    have hex : Real.exp (-π * |x - y|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have hA : C1 * e ^ 2 * Real.exp (-π * |x - y|) ≤ C1 * e ^ 2 := by
      have : 0 ≤ C1 * e ^ 2 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hex this]
    have het : epsTil P c k ^ 2 ≤ B ^ 2 * e ^ 2 := heT
    have hdd : 0 < (x - y) ^ 2 := by positivity
    have hsq : (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
    -- (|d| + e²) · ε̃²/d² ≤ B² (e²·(|d|+e²)/d²)
    have hB1 : C1 * (|x - y| + e ^ 2) * (epsTil P c k ^ 2 / (x - y) ^ 2) ≤
        C1 * B ^ 2 * ((|x - y| + e ^ 2) * (e ^ 2 / (x - y) ^ 2)) := by
      have h1 : epsTil P c k ^ 2 / (x - y) ^ 2 ≤ B ^ 2 * (e ^ 2 / (x - y) ^ 2) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right het hdd.le
      have h2 : 0 ≤ C1 * (|x - y| + e ^ 2) := by positivity
      calc C1 * (|x - y| + e ^ 2) * (epsTil P c k ^ 2 / (x - y) ^ 2)
          ≤ C1 * (|x - y| + e ^ 2) * (B ^ 2 * (e ^ 2 / (x - y) ^ 2)) := mul_le_mul_of_nonneg_left h1 h2
        _ = C1 * B ^ 2 * ((|x - y| + e ^ 2) * (e ^ 2 / (x - y) ^ 2)) := by ring
    -- (|d| + e²) e²/d² ≤ 2 e²/(|d|+e) + e²   (|d| ≥ e)
    have hC : (|x - y| + e ^ 2) * (e ^ 2 / (x - y) ^ 2) ≤ 2 * (e ^ 2 / (|x - y| + e)) + e ^ 2 := by
      rw [hsq]
      have h1 : e ^ 2 / |x - y| ^ 2 * |x - y| = e ^ 2 / |x - y| := by field_simp
      have h2 : e ^ 2 / |x - y| ≤ 2 * (e ^ 2 / (|x - y| + e)) := by
        have h3 : e ^ 2 / |x - y| ≤ e ^ 2 / ((|x - y| + e) / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg e) (by positivity) (by linarith)
        calc e ^ 2 / |x - y| ≤ e ^ 2 / ((|x - y| + e) / 2) := h3
          _ = 2 * (e ^ 2 / (|x - y| + e)) := by field_simp
      have h4 : e ^ 2 * (e ^ 2 / |x - y| ^ 2) ≤ e ^ 2 := by
        have : e ^ 2 / |x - y| ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ he0.le hnr 2
        nlinarith only [this, sq_nonneg e]
      calc (|x - y| + e ^ 2) * (e ^ 2 / |x - y| ^ 2) = e ^ 2 / |x - y| ^ 2 * |x - y| + e ^ 2 * (e ^ 2 / |x - y| ^ 2) := by ring
        _ ≤ 2 * (e ^ 2 / (|x - y| + e)) + e ^ 2 := by rw [h1]; linarith
    have hB2 : 0 ≤ C1 * B ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hC hB2
    have hsq0 : 0 ≤ e ^ 2 := sq_nonneg e
    have hCf : C1 * (1 + 2 * B ^ 2 + B ^ 2) ≥ C1 := by nlinarith [sq_nonneg B]
    nlinarith only [h, hA, hB1, this, hq0, hsq0, hC1, hB2, mul_nonneg hC2 hq0, mul_nonneg hC2 hsq0, hCf, mul_nonneg hC1.le hq0,
      mul_nonneg hC1.le hsq0, mul_nonneg hB2 hq0, mul_nonneg hB2 hsq0]
  · -- near the site: |d| ≤ e ≤ d1
    push Not at hnr
    have hed1 : e ≤ d1 := by
      have h1 : e ^ 2 ≤ E * lam c ^ 3 := heE
      have h2 : lam c ≤ d1 ^ 2 / (E + 1) := hlam c hcl
      have hl0 : 0 < lam c := lam_pos7 hc0
      have h3 : lam c ^ 3 ≤ lam c := by
        have hl1' : lam c ^ 2 ≤ 1 := by nlinarith only [hl1, hl0]
        calc lam c ^ 3 = lam c * lam c ^ 2 := by ring
          _ ≤ lam c * 1 := mul_le_mul_of_nonneg_left hl1' hl0.le
          _ = lam c := mul_one _
      have h4 : E * lam c ≤ d1 ^ 2 := by
        have h6 : lam c * (E + 1) ≤ d1 ^ 2 := by rwa [le_div_iff₀ (by positivity)] at h2
        nlinarith only [h6, hl0]
      have h5 : e ^ 2 ≤ d1 ^ 2 := by
        nlinarith only [h1, mul_le_mul_of_nonneg_left h3 hE, h4]
      exact (abs_le_of_sq_le_sq' h5 hd1.le).2
    have h := hcen c hcb hx2 hy' hxk he0 he8 e (hnr.le) hed1
    have h2 : e ≤ 2 * (e ^ 2 / (|x - y| + e)) := by
      rw [← mul_div_assoc, le_div_iff₀ hsum0]
      nlinarith only [hnr.le, he0]
    have hsq0 : 0 ≤ e ^ 2 := sq_nonneg e
    have hCf : 0 ≤ C2 := hC2
    have hC1B : 0 ≤ C1 * (1 + 2 * B ^ 2 + B ^ 2) := by positivity
    nlinarith only [h, h2, hq0, hsq0, hC2, hC1B, mul_nonneg hC2 hq0, mul_nonneg hC2 hsq0, mul_le_mul_of_nonneg_left h2 hC2,
      mul_nonneg hC1B hq0, mul_nonneg hC1B hsq0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_nearsite_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_nearsite_env

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_nearsite_envOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → ∀ x : ℝ, x ∈ Icc (xiStar - ρ) (xiStar + 2) →
        x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
        |XiDetOf D P c k x| ≤ C * nearN (epsPrimeOf D P c k) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) := by
  obtain ⟨ρ1, C1, c1a, hρ1, hρ1ξ, hC1, hc1a, hsite⟩ := xiDet_site_leOf D P
  obtain ⟨ρ2, C2, d1, c1b, hρ2, hρ2ξ, hC2, hd1, hc1b, hcen⟩ := xiDet_centralOf D P
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨c1l, hc1l, hlam⟩ := lam_le_of_large (ε := d1 ^ 2 / (E + 1)) (by positivity)
  refine ⟨min ρ1 ρ2, C1 * (1 + 2 * B ^ 2 + B ^ 2) + 2 * C2 + C2, max (max c1a c1b) (max c1s c1l), lt_min hρ1 hρ2,
    lt_of_le_of_lt (min_le_left _ _) hρ1ξ, by positivity,
    le_trans hc1a ((le_max_left _ _).trans (le_max_left _ _)), fun c hc hH k hk hk2 x hx hxk => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hca, hcb⟩, hcs, hcl⟩ := hc
  have hc0 : 0 < c := by linarith [hc1a, hca]
  obtain ⟨hl1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  obtain ⟨hy, -, he0, he8, heE, heT⟩ := hdata k hk hk2
  have hy' : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 2) := ⟨hy.1, by linarith [hy.2]⟩
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hx.1, min_le_left ρ1 ρ2], hx.2⟩
  have hx2 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1, min_le_right ρ1 ρ2], hx.2⟩
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  set e := epsPrimeOf D P c k with he
  have hd0 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxk)
  have hsum0 : 0 < |x - y| + e := by linarith
  have hnN : nearN e (x - y) = e ^ 2 + e ^ 2 / (|x - y| + e) := rfl
  have hq0 : 0 ≤ e ^ 2 / (|x - y| + e) := by positivity
  have hCnn : 0 ≤ C1 * (1 + 2 * B ^ 2 + B ^ 2) + 2 * C2 + C2 := by positivity
  rw [hnN]
  by_cases hnr : e ≤ |x - y|
  · -- away from the site
    have h := hsite c hca hx1 hy' hxk he0 he8
    have hex : Real.exp (-π * |x - y|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have hA : C1 * e ^ 2 * Real.exp (-π * |x - y|) ≤ C1 * e ^ 2 := by
      have : 0 ≤ C1 * e ^ 2 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hex this]
    have het : epsTilOf D P c k ^ 2 ≤ B ^ 2 * e ^ 2 := heT
    have hdd : 0 < (x - y) ^ 2 := by positivity
    have hsq : (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
    -- (|d| + e²) · ε̃²/d² ≤ B² (e²·(|d|+e²)/d²)
    have hB1 : C1 * (|x - y| + e ^ 2) * (epsTilOf D P c k ^ 2 / (x - y) ^ 2) ≤
        C1 * B ^ 2 * ((|x - y| + e ^ 2) * (e ^ 2 / (x - y) ^ 2)) := by
      have h1 : epsTilOf D P c k ^ 2 / (x - y) ^ 2 ≤ B ^ 2 * (e ^ 2 / (x - y) ^ 2) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right het hdd.le
      have h2 : 0 ≤ C1 * (|x - y| + e ^ 2) := by positivity
      calc C1 * (|x - y| + e ^ 2) * (epsTilOf D P c k ^ 2 / (x - y) ^ 2)
          ≤ C1 * (|x - y| + e ^ 2) * (B ^ 2 * (e ^ 2 / (x - y) ^ 2)) := mul_le_mul_of_nonneg_left h1 h2
        _ = C1 * B ^ 2 * ((|x - y| + e ^ 2) * (e ^ 2 / (x - y) ^ 2)) := by ring
    -- (|d| + e²) e²/d² ≤ 2 e²/(|d|+e) + e²   (|d| ≥ e)
    have hC : (|x - y| + e ^ 2) * (e ^ 2 / (x - y) ^ 2) ≤ 2 * (e ^ 2 / (|x - y| + e)) + e ^ 2 := by
      rw [hsq]
      have h1 : e ^ 2 / |x - y| ^ 2 * |x - y| = e ^ 2 / |x - y| := by field_simp
      have h2 : e ^ 2 / |x - y| ≤ 2 * (e ^ 2 / (|x - y| + e)) := by
        have h3 : e ^ 2 / |x - y| ≤ e ^ 2 / ((|x - y| + e) / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg e) (by positivity) (by linarith)
        calc e ^ 2 / |x - y| ≤ e ^ 2 / ((|x - y| + e) / 2) := h3
          _ = 2 * (e ^ 2 / (|x - y| + e)) := by field_simp
      have h4 : e ^ 2 * (e ^ 2 / |x - y| ^ 2) ≤ e ^ 2 := by
        have : e ^ 2 / |x - y| ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ he0.le hnr 2
        nlinarith only [this, sq_nonneg e]
      calc (|x - y| + e ^ 2) * (e ^ 2 / |x - y| ^ 2) = e ^ 2 / |x - y| ^ 2 * |x - y| + e ^ 2 * (e ^ 2 / |x - y| ^ 2) := by ring
        _ ≤ 2 * (e ^ 2 / (|x - y| + e)) + e ^ 2 := by rw [h1]; linarith
    have hB2 : 0 ≤ C1 * B ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hC hB2
    have hsq0 : 0 ≤ e ^ 2 := sq_nonneg e
    have hCf : C1 * (1 + 2 * B ^ 2 + B ^ 2) ≥ C1 := by nlinarith [sq_nonneg B]
    nlinarith only [h, hA, hB1, this, hq0, hsq0, hC1, hB2, mul_nonneg hC2 hq0, mul_nonneg hC2 hsq0, hCf, mul_nonneg hC1.le hq0,
      mul_nonneg hC1.le hsq0, mul_nonneg hB2 hq0, mul_nonneg hB2 hsq0]
  · -- near the site: |d| ≤ e ≤ d1
    push Not at hnr
    have hed1 : e ≤ d1 := by
      have h1 : e ^ 2 ≤ E * lam c ^ 3 := heE
      have h2 : lam c ≤ d1 ^ 2 / (E + 1) := hlam c hcl
      have hl0 : 0 < lam c := lam_pos7 hc0
      have h3 : lam c ^ 3 ≤ lam c := by
        have hl1' : lam c ^ 2 ≤ 1 := by nlinarith only [hl1, hl0]
        calc lam c ^ 3 = lam c * lam c ^ 2 := by ring
          _ ≤ lam c * 1 := mul_le_mul_of_nonneg_left hl1' hl0.le
          _ = lam c := mul_one _
      have h4 : E * lam c ≤ d1 ^ 2 := by
        have h6 : lam c * (E + 1) ≤ d1 ^ 2 := by rwa [le_div_iff₀ (by positivity)] at h2
        nlinarith only [h6, hl0]
      have h5 : e ^ 2 ≤ d1 ^ 2 := by
        nlinarith only [h1, mul_le_mul_of_nonneg_left h3 hE, h4]
      exact (abs_le_of_sq_le_sq' h5 hd1.le).2
    have h := hcen c hcb hx2 hy' hxk he0 he8 e (hnr.le) hed1
    have h2 : e ≤ 2 * (e ^ 2 / (|x - y| + e)) := by
      rw [← mul_div_assoc, le_div_iff₀ hsum0]
      nlinarith only [hnr.le, he0]
    have hsq0 : 0 ≤ e ^ 2 := sq_nonneg e
    have hCf : 0 ≤ C2 := hC2
    have hC1B : 0 ≤ C1 * (1 + 2 * B ^ 2 + B ^ 2) := by positivity
    nlinarith only [h, h2, hq0, hsq0, hC2, hC1B, mul_nonneg hC2 hq0, mul_nonneg hC2 hsq0, mul_le_mul_of_nonneg_left h2 hC2,
      mul_nonneg hC1B hq0, mul_nonneg hC1B hsq0]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_nearsite_envOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_nearsite_envOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
