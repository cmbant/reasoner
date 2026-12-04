module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauUpper
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiSite

/-!
# FIVE-U package E7, part 46: mean value for a far site (step (a3), per-site part)

`xiDet_mvt_far`: there are `ρ, B, c₁` such that for `c ≥ c₁`, a site `χ̃_k ∈ [ξ_* - ρ, ξ_* + 2]` with
`|ε'_k| ≤ 1/4`, `ε̃_k² ≤ Bt² ε'_k²`, and `x ∈ [ξ_*, ξ_* + 2]` with `|y - χ̃_k| ≥ m > 0` for every `y ∈ [ξ_*, x]`:
`|XiDet_k(x) - XiDet_k(ξ_*)| ≤ (x - ξ_*) ε'_k² (12000 (m⁻³ + e^{-π m}) + 128 Bt² B m⁻³)`.
The sum over `k > M_x` of this per-site bound is the remaining arithmetic of step (a3).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- Abstract mean value inequality for a function differentiable on `[a, x]` with `|f'| ≤ G`. -/
lemma mvt_of_deriv_le {f : ℝ → ℝ} {a x G : ℝ} (hax : a ≤ x) (hf : ∀ y ∈ Icc a x, DifferentiableAt ℝ f y)
    (hG : ∀ y ∈ Icc a x, |deriv f y| ≤ G) : |f x - f a| ≤ G * (x - a) := by
  have := (convex_Icc a x).norm_image_sub_le_of_norm_deriv_le (f := f) (C := G) hf
    (fun y hy => by simpa [Real.norm_eq_abs] using hG y hy) (left_mem_Icc.mpr hax) (right_mem_Icc.mpr hax)
  simpa [Real.norm_eq_abs, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hax)] using this

theorem xiDet_mvt_far (P : UpperParams) : ∃ ρ B c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < B ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (k : ℕ) (Bt m x : ℝ), 0 < m → xiStar ≤ x → x ≤ xiStar + 2 →
      chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) → |epsPrime P c k| ≤ 1 / 4 →
      epsTil P c k ^ 2 ≤ Bt ^ 2 * epsPrime P c k ^ 2 →
      (∀ y ∈ Icc xiStar x, m ≤ |y - chiTilde P.toCutoffParams c (k : ℝ)|) →
      |XiDet P c k x - XiDet P c k xiStar| ≤
        (x - xiStar) * (epsPrime P c k ^ 2 * (12000 * (1 / m ^ 3 + Real.exp (-(π * m))) +
          128 * Bt ^ 2 * B / m ^ 3)) := by
  obtain ⟨ρ1, c1a, hρ1, hρ1ξ, hc1a, hge⟩ := tauHat_sub_ge P.toCutoffParams
  obtain ⟨ρ2, B, c1b, hρ2, hρ2ξ, hB, hc1b, hup⟩ := tauHat_deriv_upper P.toCutoffParams
  have hxs := xiStar_pos
  refine ⟨min ρ1 ρ2, B, max c1a c1b, lt_min hρ1 hρ2, lt_of_le_of_lt (min_le_left _ _) hρ1ξ, hB,
    le_trans hc1a (le_max_left _ _), fun c hc k Bt m x hm hxa hxb hχ hε hεt hdist => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hρ : min ρ1 ρ2 ≤ ρ1 := min_le_left _ _
  have hρ' : min ρ1 ρ2 ≤ ρ2 := min_le_right _ _
  have hχ1 : chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ1) (xiStar + 2) :=
    ⟨by linarith [hχ.1], hχ.2⟩
  have hwin : ∀ y ∈ Icc xiStar x, y ∈ Icc (xiStar - ρ1) (xiStar + 2) ∧ y ∈ Icc (xiStar - ρ2) (xiStar + 2) :=
    fun y hy => ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hχ0 : 0 ≤ chiTilde P.toCutoffParams c (k : ℝ) := by
    have := hχ.1
    have h2 : min ρ1 ρ2 < xiStar := lt_of_le_of_lt hρ hρ1ξ
    linarith
  -- pointwise data on [ξ*, x]
  have hpt : ∀ y ∈ Icc xiStar x, DifferentiableAt ℝ (XiDet P c k) y ∧
      |deriv (XiDet P c k) y| ≤ epsPrime P c k ^ 2 * (12000 * (1 / m ^ 3 + Real.exp (-(π * m))) +
          128 * Bt ^ 2 * B / m ^ 3) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hwin y hy
    obtain ⟨hdiff, -, hT⟩ := hup c hcb y hy2
    have hym : m ≤ |y - chiTilde P.toCutoffParams c (k : ℝ)| := hdist y hy
    have hyne : y ≠ chiTilde P.toCutoffParams c (k : ℝ) := by
      intro h; rw [h, sub_self, abs_zero] at hym; linarith
    have hDge : |y - chiTilde P.toCutoffParams c (k : ℝ)| / 4 ≤ |dHat P c k y| := by
      unfold dHat; exact hge c hca y hy1 _ hχ1
    have hD0 : dHat P c k y ≠ 0 := by
      intro h; rw [h, abs_zero] at hDge
      have : 0 < |y - chiTilde P.toCutoffParams c (k : ℝ)| := lt_of_lt_of_le hm hym
      linarith
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hTd : HasDerivAt (tauHat P.toCutoffParams c) (deriv (tauHat P.toCutoffParams c) y) y := hdiff.hasDerivAt
    have hd := xiDet_hasDerivAt P c k hy0 hχ0 hyne hε hTd hD0
    have hb := xiDet_deriv_bound P c k hy0 hχ0 hyne hε hTd hD0
    refine ⟨hd.differentiableAt, hb.trans ?_⟩
    set d := |y - chiTilde P.toCutoffParams c (k : ℝ)| with hdd
    have hdpos : 0 < d := lt_of_lt_of_le hm hym
    have hm3 : 0 < m ^ 3 := by positivity
    have h1 : 1 / d ^ 3 ≤ 1 / m ^ 3 := one_div_le_one_div_of_le hm3 (by gcongr)
    have h2 : Real.exp (-(π * d)) ≤ Real.exp (-(π * m)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hE : 0 ≤ epsPrime P c k ^ 2 := sq_nonneg _
    have hfirst : 12000 * epsPrime P c k ^ 2 * (1 / d ^ 3 + Real.exp (-(π * d))) ≤
        epsPrime P c k ^ 2 * (12000 * (1 / m ^ 3 + Real.exp (-(π * m)))) := by
      have := add_le_add h1 h2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 12000 * epsPrime P c k ^ 2)]
    -- second term
    have hD3 : (d / 4) ^ 3 ≤ |dHat P c k y| ^ 3 := by gcongr
    have hmd : (m / 4) ^ 3 ≤ |dHat P c k y| ^ 3 := le_trans (by gcongr) hD3
    have hmd0 : 0 < (m / 4) ^ 3 := by positivity
    have hT0 : |deriv (tauHat P.toCutoffParams c) y| ≤ B := by
      rw [abs_of_nonneg (by linarith [(hup c hcb y hy2).2.1])]; exact hT
    have hsec : 2 * epsTil P c k ^ 2 * |deriv (tauHat P.toCutoffParams c) y| / |dHat P c k y| ^ 3 ≤
        epsPrime P c k ^ 2 * (128 * Bt ^ 2 * B / m ^ 3) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hmd0 hmd)]
      have e1 : 2 * epsTil P c k ^ 2 * |deriv (tauHat P.toCutoffParams c) y| ≤ 2 * (Bt ^ 2 * epsPrime P c k ^ 2) * B :=
        by gcongr
      have e2 : epsPrime P c k ^ 2 * (128 * Bt ^ 2 * B / m ^ 3) * (m / 4) ^ 3 =
          2 * (Bt ^ 2 * epsPrime P c k ^ 2) * B := by field_simp; ring
      calc _ ≤ 2 * (Bt ^ 2 * epsPrime P c k ^ 2) * B := e1
        _ = epsPrime P c k ^ 2 * (128 * Bt ^ 2 * B / m ^ 3) * (m / 4) ^ 3 := e2.symm
        _ ≤ _ := by gcongr
    calc _ ≤ _ := add_le_add hfirst hsec
      _ = _ := by ring
  exact mvt_of_deriv_le hxa (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2) |>.trans_eq (by ring)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_mvt_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_mvt_far

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_mvt_farOf (D : UpperDatum) (P : UpperParams) : ∃ ρ B c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < B ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (k : ℕ) (Bt m x : ℝ), 0 < m → xiStar ≤ x → x ≤ xiStar + 2 →
      chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ) (xiStar + 2) → |epsPrimeOf D P c k| ≤ 1 / 4 →
      epsTilOf D P c k ^ 2 ≤ Bt ^ 2 * epsPrimeOf D P c k ^ 2 →
      (∀ y ∈ Icc xiStar x, m ≤ |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) →
      |XiDetOf D P c k x - XiDetOf D P c k xiStar| ≤
        (x - xiStar) * (epsPrimeOf D P c k ^ 2 * (12000 * (1 / m ^ 3 + Real.exp (-(π * m))) +
          128 * Bt ^ 2 * B / m ^ 3)) := by
  obtain ⟨ρ1, c1a, hρ1, hρ1ξ, hc1a, hge⟩ := tauHat_sub_geOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρ2, B, c1b, hρ2, hρ2ξ, hB, hc1b, hup⟩ := tauHat_deriv_upperOf D.toOuterTipDatum P.toCutoffParams
  have hxs := xiStar_pos
  refine ⟨min ρ1 ρ2, B, max c1a c1b, lt_min hρ1 hρ2, lt_of_le_of_lt (min_le_left _ _) hρ1ξ, hB,
    le_trans hc1a (le_max_left _ _), fun c hc k Bt m x hm hxa hxb hχ hε hεt hdist => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hρ : min ρ1 ρ2 ≤ ρ1 := min_le_left _ _
  have hρ' : min ρ1 ρ2 ≤ ρ2 := min_le_right _ _
  have hχ1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc (xiStar - ρ1) (xiStar + 2) :=
    ⟨by linarith [hχ.1], hχ.2⟩
  have hwin : ∀ y ∈ Icc xiStar x, y ∈ Icc (xiStar - ρ1) (xiStar + 2) ∧ y ∈ Icc (xiStar - ρ2) (xiStar + 2) :=
    fun y hy => ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hχ0 : 0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
    have := hχ.1
    have h2 : min ρ1 ρ2 < xiStar := lt_of_le_of_lt hρ hρ1ξ
    linarith
  -- pointwise data on [ξ*, x]
  have hpt : ∀ y ∈ Icc xiStar x, DifferentiableAt ℝ (XiDetOf D P c k) y ∧
      |deriv (XiDetOf D P c k) y| ≤ epsPrimeOf D P c k ^ 2 * (12000 * (1 / m ^ 3 + Real.exp (-(π * m))) +
          128 * Bt ^ 2 * B / m ^ 3) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hwin y hy
    obtain ⟨hdiff, -, hT⟩ := hup c hcb y hy2
    have hym : m ≤ |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := hdist y hy
    have hyne : y ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
      intro h; rw [h, sub_self, abs_zero] at hym; linarith
    have hDge : |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| / 4 ≤ |dHatOf D P c k y| := by
      unfold dHatOf; exact hge c hca y hy1 _ hχ1
    have hD0 : dHatOf D P c k y ≠ 0 := by
      intro h; rw [h, abs_zero] at hDge
      have : 0 < |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| := lt_of_lt_of_le hm hym
      linarith
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hTd : HasDerivAt (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y) y := hdiff.hasDerivAt
    have hd := xiDet_hasDerivAtOf D P c k hy0 hχ0 hyne hε hTd hD0
    have hb := xiDet_deriv_boundOf D P c k hy0 hχ0 hyne hε hTd hD0
    refine ⟨hd.differentiableAt, hb.trans ?_⟩
    set d := |y - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| with hdd
    have hdpos : 0 < d := lt_of_lt_of_le hm hym
    have hm3 : 0 < m ^ 3 := by positivity
    have h1 : 1 / d ^ 3 ≤ 1 / m ^ 3 := one_div_le_one_div_of_le hm3 (by gcongr)
    have h2 : Real.exp (-(π * d)) ≤ Real.exp (-(π * m)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hE : 0 ≤ epsPrimeOf D P c k ^ 2 := sq_nonneg _
    have hfirst : 12000 * epsPrimeOf D P c k ^ 2 * (1 / d ^ 3 + Real.exp (-(π * d))) ≤
        epsPrimeOf D P c k ^ 2 * (12000 * (1 / m ^ 3 + Real.exp (-(π * m)))) := by
      have := add_le_add h1 h2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 12000 * epsPrimeOf D P c k ^ 2)]
    -- second term
    have hD3 : (d / 4) ^ 3 ≤ |dHatOf D P c k y| ^ 3 := by gcongr
    have hmd : (m / 4) ^ 3 ≤ |dHatOf D P c k y| ^ 3 := le_trans (by gcongr) hD3
    have hmd0 : 0 < (m / 4) ^ 3 := by positivity
    have hT0 : |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y| ≤ B := by
      rw [abs_of_nonneg (by linarith [(hup c hcb y hy2).2.1])]; exact hT
    have hsec : 2 * epsTilOf D P c k ^ 2 * |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y| / |dHatOf D P c k y| ^ 3 ≤
        epsPrimeOf D P c k ^ 2 * (128 * Bt ^ 2 * B / m ^ 3) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hmd0 hmd)]
      have e1 : 2 * epsTilOf D P c k ^ 2 * |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y| ≤ 2 * (Bt ^ 2 * epsPrimeOf D P c k ^ 2) * B :=
        by gcongr
      have e2 : epsPrimeOf D P c k ^ 2 * (128 * Bt ^ 2 * B / m ^ 3) * (m / 4) ^ 3 =
          2 * (Bt ^ 2 * epsPrimeOf D P c k ^ 2) * B := by field_simp; ring
      calc _ ≤ 2 * (Bt ^ 2 * epsPrimeOf D P c k ^ 2) * B := e1
        _ = epsPrimeOf D P c k ^ 2 * (128 * Bt ^ 2 * B / m ^ 3) * (m / 4) ^ 3 := e2.symm
        _ ≤ _ := by gcongr
    calc _ ≤ _ := add_le_add hfirst hsec
      _ = _ := by ring
  exact mvt_of_deriv_le hxa (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2) |>.trans_eq (by ring)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_mvt_farOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_mvt_farOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
