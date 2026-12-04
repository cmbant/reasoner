module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unpaired
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DriftRem
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiSite

/-!
# FIVE-U package E7, part 32: the cell width and the central site (E7.7l)

`chiTilde_cell_width`: for `x` in the cell `χ̃(n - 1/2) ≤ x ≤ χ̃(n + 1/2)` (`2 ≤ n ≤ N`),
`|x - χ̃_n| ≤ W λ n^{-1/3}` (`a χ̃'(a) ≤ U λ a^{2/3}`, mean value theorem on `[n - 1/2, n + 1/2]`).
`xiDet_central`: for `x ≠ χ̃_n` in that cell, `|XiDet_n(x)| ≤ C (λ n^{-1/3} + ε'_n²)` (`xiDet_near_win`, `T ≤ 1`).
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE6

theorem chiTilde_cell_width (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ W c1 : ℝ, 0 ≤ W ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P c → ∀ x : ℝ,
      chiTilde P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P c ((n : ℝ) + 1 / 2) →
      |x - chiTilde P c (n : ℝ)| ≤ W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sided P hν
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTilde_scaleHyp P hν
  refine ⟨U * 2, max c1d c1s, by positivity, hc1d.trans (le_max_left _ _), fun c hc n hn hnN x hxl hxu => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hsc := hs c ((le_max_right _ _).trans hc)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : (n : ℝ) ≤ Nsplit P c := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := lam_pos7 (by linarith [hc1d, le_max_left c1d c1s, hc] : (0 : ℝ) < c)
  -- derivative bound on [n - 1/2, n + 1/2]
  have hq : (n : ℝ) ^ (-(1 / 3) : ℝ) > 0 := Real.rpow_pos_of_pos hn0 _
  have hder : ∀ a ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      ‖deriv (chiTilde P c) a‖ ≤ U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := by linarith [ha.1]
    have ha0 : 0 < a := by linarith
    obtain ⟨-, h2⟩ := hd c hcd a ha1 (by linarith [ha.2])
    have h0 : 0 ≤ deriv (chiTilde P c) a := (hsc.pos a ha1).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have hr : a ^ (2 / 3 : ℝ) = a * a ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_one_add' ha0.le (by norm_num)]; norm_num
    have h3 : a * deriv (chiTilde P c) a ≤ U * (lam c * (a * a ^ (-(1 / 3) : ℝ))) := hr ▸ h2
    have h4 : deriv (chiTilde P c) a ≤ U * (lam c * a ^ (-(1 / 3) : ℝ)) := by
      have : a * deriv (chiTilde P c) a ≤ a * (U * (lam c * a ^ (-(1 / 3) : ℝ))) := by nlinarith only [h3]
      exact le_of_mul_le_mul_left this ha0
    have h5 : a ^ (-(1 / 3) : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      have hh : (n : ℝ) / 2 ≤ a := by linarith [ha.1]
      have h6 : a ^ (-(1 / 3) : ℝ) ≤ ((n : ℝ) / 2) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hh (by norm_num)
      refine h6.trans ?_
      rw [Real.div_rpow hn0.le (by norm_num)]
      have h7 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≥ 1 / 2 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [ge_iff_le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) this
      calc (n : ℝ) ^ (-(1 / 3) : ℝ) / (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) / (1 / 2) :=
            div_le_div_of_nonneg_left hq.le (by norm_num) h7
        _ = 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by ring
    calc deriv (chiTilde P c) a ≤ U * (lam c * a ^ (-(1 / 3) : ℝ)) := h4
      _ ≤ U * (lam c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hl.le) hU.le
      _ = _ := by ring
  have hsub : ∀ a ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), 1 ≤ a := fun a ha => by linarith [ha.1]
  have hk : ∀ y ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      ‖chiTilde P c y - chiTilde P c n‖ ≤ U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) * ‖y - n‖ := fun y hy =>
    (convex_Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := chiTilde P c) (f' := deriv (chiTilde P c)) (C := U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)))
      (fun a ha => (hsc.d0 a (hsub a ha)).hasDerivWithinAt) hder ⟨by linarith, by linarith⟩ hy
  have hK0 : 0 ≤ U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by positivity
  have hup := hk ((n : ℝ) + 1 / 2) ⟨by linarith, le_rfl⟩
  have hdn := hk ((n : ℝ) - 1 / 2) ⟨le_rfl, by linarith⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show (n : ℝ) + 1 / 2 - n = 1 / 2 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hup
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show (n : ℝ) - 1 / 2 - n = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hdn
  rw [abs_le] at hup hdn ⊢
  constructor <;> nlinarith only [hup, hdn, hxl, hxu, hK0]

theorem xiDet_central (P : UpperParams) : ∃ ρ C d1 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 0 < d1 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {n : ℕ} {x : ℝ},
    x ∈ Icc (xiStar - ρ) (xiStar + 2) → chiTilde P.toCutoffParams c (n : ℝ) ∈ Icc xiStar (xiStar + 2) →
    x ≠ chiTilde P.toCutoffParams c (n : ℝ) → 0 < epsPrime P c n → epsPrime P c n ≤ 1 / 8 →
    ∀ w : ℝ, |x - chiTilde P.toCutoffParams c (n : ℝ)| ≤ w → w ≤ d1 →
    |XiDet P c n x| ≤ C * (w + epsPrime P c n ^ 2) := by
  obtain ⟨ρ1, C1, CR, d1, c1a, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hc1a, hn⟩ := xiDet_near_win P
  obtain ⟨ρ2, c1b, hρ2, hρ2ξ, hc1b, hlow⟩ := tauHat_sub_ge P.toCutoffParams
  refine ⟨min ρ1 ρ2, CR + C1, d1, max c1a c1b, lt_min hρ1 hρ2, lt_of_le_of_lt (min_le_left _ _) hρ1ξ, by positivity, hd1,
    le_max_of_le_left hc1a, fun c hc n x hx hy hxy he0 he8 w hw hw1 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hx.1, min_le_left ρ1 ρ2], hx.2⟩
  have hx2 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1, min_le_right ρ1 ρ2], hx.2⟩
  have hy2 : chiTilde P.toCutoffParams c (n : ℝ) ∈ Icc (xiStar - ρ2) (xiStar + 2) :=
    ⟨by linarith [hy.1, hρ2ξ, xiStar_pos], hy.2⟩
  have hd0 : 0 < |x - chiTilde P.toCutoffParams c (n : ℝ)| := abs_pos.2 (sub_ne_zero.mpr hxy)
  have hDl := hlow c hcb x hx2 _ hy2
  have hD0 : dHat P c n x ≠ 0 := by
    have : 0 < |dHat P c n x| := lt_of_lt_of_le (by linarith) hDl
    exact abs_pos.1 this
  have h := hn c hca hx1 hy hxy (hw.trans hw1) he0 he8
  have hT := nearT_le_one (a := epsTil P c n) hD0
  have hE : Real.exp (-π * |x - chiTilde P.toCutoffParams c (n : ℝ)|) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
  have h1 : CR * epsPrime P c n ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (n : ℝ)|) ≤
      CR * epsPrime P c n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ CR * epsPrime P c n ^ 2)
    linarith only [this]
  have h2 : C1 * (|x - chiTilde P.toCutoffParams c (n : ℝ)| + epsPrime P c n ^ 2) *
      nearT (epsTil P c n) (dHat P c n x) ≤ C1 * (w + epsPrime P c n ^ 2) := by
    have h3 : 0 ≤ C1 * (|x - chiTilde P.toCutoffParams c (n : ℝ)| + epsPrime P c n ^ 2) := by positivity
    calc _ ≤ C1 * (|x - chiTilde P.toCutoffParams c (n : ℝ)| + epsPrime P c n ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hT h3
      _ ≤ _ := by nlinarith only [hw, hC1]
  nlinarith only [h, h1, h2, mul_nonneg hCR.le (sq_nonneg (epsPrime P c n)), mul_nonneg hC1.le (sq_nonneg (epsPrime P c n)),
    mul_nonneg hCR.le (le_trans hd0.le hw)]

/-- `σ̂` is strictly increasing on the window: `x ≤ y ↔ σ̂ x ≤ σ̂ y` (from `τ̂' ≥ 1/4`, `tauHat_lip`). -/
theorem sigmaHat_le_iff (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      (x ≤ y ↔ sigmaHat P c x ≤ sigmaHat P c y) := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lip P
  have hincr : ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHat P c y - tauHat P c x := by
    intro c hc x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHat P c)
      (fun t ht => (h c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h c hc t (interior_subset ht)).2.1
  refine ⟨ρ, max c1 1, hρ, hρξ, le_max_right _ _, fun c hc x hx y hy => ?_⟩
  have hc' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith [le_max_right c1 1]
  have hl := lam_pos7 hc0
  have hdiv : ∀ u v : ℝ, tauHat P c u ≤ tauHat P c v ↔ sigmaHat P c u ≤ sigmaHat P c v := fun u v => by
    unfold sigmaHat; exact (div_le_div_iff_of_pos_right hl).symm
  rw [← hdiv]
  constructor
  · intro hxy
    have := hincr c hc' x hx y hy hxy
    linarith
  · intro hle
    by_contra hlt
    push Not at hlt
    have := hincr c hc' y hy x hx hlt.le
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_cell_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_cell_width

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_central

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_le_iff

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem chiTilde_cell_widthOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ W c1 : ℝ, 0 ≤ W ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P c → ∀ x : ℝ,
      chiTildeOf D P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D P c ((n : ℝ) + 1 / 2) →
      |x - chiTildeOf D P c (n : ℝ)| ≤ W * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sidedOf D P hν
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P hν
  refine ⟨U * 2, max c1d c1s, by positivity, hc1d.trans (le_max_left _ _), fun c hc n hn hnN x hxl hxu => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hsc := hs c ((le_max_right _ _).trans hc)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN' : (n : ℝ) ≤ Nsplit P c := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := lam_pos7 (by linarith [hc1d, le_max_left c1d c1s, hc] : (0 : ℝ) < c)
  -- derivative bound on [n - 1/2, n + 1/2]
  have hq : (n : ℝ) ^ (-(1 / 3) : ℝ) > 0 := Real.rpow_pos_of_pos hn0 _
  have hder : ∀ a ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      ‖deriv (chiTildeOf D P c) a‖ ≤ U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := by linarith [ha.1]
    have ha0 : 0 < a := by linarith
    obtain ⟨-, h2⟩ := hd c hcd a ha1 (by linarith [ha.2])
    have h0 : 0 ≤ deriv (chiTildeOf D P c) a := (hsc.pos a ha1).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have hr : a ^ (2 / 3 : ℝ) = a * a ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_one_add' ha0.le (by norm_num)]; norm_num
    have h3 : a * deriv (chiTildeOf D P c) a ≤ U * (lam c * (a * a ^ (-(1 / 3) : ℝ))) := hr ▸ h2
    have h4 : deriv (chiTildeOf D P c) a ≤ U * (lam c * a ^ (-(1 / 3) : ℝ)) := by
      have : a * deriv (chiTildeOf D P c) a ≤ a * (U * (lam c * a ^ (-(1 / 3) : ℝ))) := by nlinarith only [h3]
      exact le_of_mul_le_mul_left this ha0
    have h5 : a ^ (-(1 / 3) : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      have hh : (n : ℝ) / 2 ≤ a := by linarith [ha.1]
      have h6 : a ^ (-(1 / 3) : ℝ) ≤ ((n : ℝ) / 2) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hh (by norm_num)
      refine h6.trans ?_
      rw [Real.div_rpow hn0.le (by norm_num)]
      have h7 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≥ 1 / 2 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [ge_iff_le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) this
      calc (n : ℝ) ^ (-(1 / 3) : ℝ) / (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) / (1 / 2) :=
            div_le_div_of_nonneg_left hq.le (by norm_num) h7
        _ = 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by ring
    calc deriv (chiTildeOf D P c) a ≤ U * (lam c * a ^ (-(1 / 3) : ℝ)) := h4
      _ ≤ U * (lam c * (2 * (n : ℝ) ^ (-(1 / 3) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hl.le) hU.le
      _ = _ := by ring
  have hsub : ∀ a ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), 1 ≤ a := fun a ha => by linarith [ha.1]
  have hk : ∀ y ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      ‖chiTildeOf D P c y - chiTildeOf D P c n‖ ≤ U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) * ‖y - n‖ := fun y hy =>
    (convex_Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := chiTildeOf D P c) (f' := deriv (chiTildeOf D P c)) (C := U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)))
      (fun a ha => (hsc.d0 a (hsub a ha)).hasDerivWithinAt) hder ⟨by linarith, by linarith⟩ hy
  have hK0 : 0 ≤ U * 2 * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by positivity
  have hup := hk ((n : ℝ) + 1 / 2) ⟨by linarith, le_rfl⟩
  have hdn := hk ((n : ℝ) - 1 / 2) ⟨le_rfl, by linarith⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show (n : ℝ) + 1 / 2 - n = 1 / 2 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hup
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show (n : ℝ) - 1 / 2 - n = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hdn
  rw [abs_le] at hup hdn ⊢
  constructor <;> nlinarith only [hup, hdn, hxl, hxu, hK0]


/-- `σ̂` is strictly increasing on the window: `x ≤ y ↔ σ̂ x ≤ σ̂ y` (from `τ̂' ≥ 1/4`, `tauHat_lip`). -/
theorem sigmaHat_le_iffOf (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      (x ≤ y ↔ sigmaHatOf D P c x ≤ sigmaHatOf D P c y) := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lipOf D P
  have hincr : ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHatOf D P c y - tauHatOf D P c x := by
    intro c hc x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHatOf D P c)
      (fun t ht => (h c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h c hc t (interior_subset ht)).2.1
  refine ⟨ρ, max c1 1, hρ, hρξ, le_max_right _ _, fun c hc x hx y hy => ?_⟩
  have hc' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith [le_max_right c1 1]
  have hl := lam_pos7 hc0
  have hdiv : ∀ u v : ℝ, tauHatOf D P c u ≤ tauHatOf D P c v ↔ sigmaHatOf D P c u ≤ sigmaHatOf D P c v := fun u v => by
    unfold sigmaHatOf; exact (div_le_div_iff_of_pos_right hl).symm
  rw [← hdiv]
  constructor
  · intro hxy
    have := hincr c hc' x hx y hy hxy
    linarith
  · intro hle
    by_contra hlt
    push Not at hlt
    have := hincr c hc' y hy x hx hlt.le
    linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_cell_widthOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_cell_widthOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_le_iffOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_le_iffOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_centralOf (D : UpperDatum) (P : UpperParams) : ∃ ρ C d1 c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 0 < d1 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ {n : ℕ} {x : ℝ},
    x ∈ Icc (xiStar - ρ) (xiStar + 2) → chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ) ∈ Icc xiStar (xiStar + 2) →
    x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ) → 0 < epsPrimeOf D P c n → epsPrimeOf D P c n ≤ 1 / 8 →
    ∀ w : ℝ, |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)| ≤ w → w ≤ d1 →
    |XiDetOf D P c n x| ≤ C * (w + epsPrimeOf D P c n ^ 2) := by
  obtain ⟨ρ1, C1, CR, d1, c1a, hρ1, hρ1ξ, hC1, hCR, hd1, hd1', hc1a, hn⟩ := xiDet_near_winOf D P
  obtain ⟨ρ2, c1b, hρ2, hρ2ξ, hc1b, hlow⟩ := tauHat_sub_geOf D.toOuterTipDatum P.toCutoffParams
  refine ⟨min ρ1 ρ2, CR + C1, d1, max c1a c1b, lt_min hρ1 hρ2, lt_of_le_of_lt (min_le_left _ _) hρ1ξ, by positivity, hd1,
    le_max_of_le_left hc1a, fun c hc n x hx hy hxy he0 he8 w hw hw1 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcb : c1b ≤ c := (le_max_right _ _).trans hc
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + 2) := ⟨by linarith [hx.1, min_le_left ρ1 ρ2], hx.2⟩
  have hx2 : x ∈ Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith [hx.1, min_le_right ρ1 ρ2], hx.2⟩
  have hy2 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ) ∈ Icc (xiStar - ρ2) (xiStar + 2) :=
    ⟨by linarith [hy.1, hρ2ξ, xiStar_pos], hy.2⟩
  have hd0 : 0 < |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)| := abs_pos.2 (sub_ne_zero.mpr hxy)
  have hDl := hlow c hcb x hx2 _ hy2
  have hD0 : dHatOf D P c n x ≠ 0 := by
    have : 0 < |dHatOf D P c n x| := lt_of_lt_of_le (by linarith) hDl
    exact abs_pos.1 this
  have h := hn c hca hx1 hy hxy (hw.trans hw1) he0 he8
  have hT := nearT_le_one (a := epsTilOf D P c n) hD0
  have hE : Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)|) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith only [Real.pi_pos, hd0]
  have h1 : CR * epsPrimeOf D P c n ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)|) ≤
      CR * epsPrimeOf D P c n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ CR * epsPrimeOf D P c n ^ 2)
    linarith only [this]
  have h2 : C1 * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)| + epsPrimeOf D P c n ^ 2) *
      nearT (epsTilOf D P c n) (dHatOf D P c n x) ≤ C1 * (w + epsPrimeOf D P c n ^ 2) := by
    have h3 : 0 ≤ C1 * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)| + epsPrimeOf D P c n ^ 2) := by positivity
    calc _ ≤ C1 * (|x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n : ℝ)| + epsPrimeOf D P c n ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hT h3
      _ ≤ _ := by nlinarith only [hw, hC1]
  nlinarith only [h, h1, h2, mul_nonneg hCR.le (sq_nonneg (epsPrimeOf D P c n)), mul_nonneg hC1.le (sq_nonneg (epsPrimeOf D P c n)),
    mul_nonneg hCR.le (le_trans hd0.le hw)]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_centralOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_centralOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
