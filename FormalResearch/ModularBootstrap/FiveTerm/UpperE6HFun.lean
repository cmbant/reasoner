module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Smooth
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Far

/-!
# FIVE-U package E6, S3 inside the hole: the smooth part `h_x(y) = f_x(y) - log |x - y|`

`hfun x y := realLogT x y - log |x - y|`.  For `y ≠ x` (`x, y ≥ 0`): `hfun x y = Hf |x-y| + 𝔥(x+y)` with
`Hf z = 𝔥 z - log z`, `HasDerivAt (hfun x) (Dh x y) y` and `HasDerivAt (Dh x) (D2h x y) y` where
`Dh x y = f_x'(y) - (y-x)⁻¹`, `D2h x y = f_x''(y) + (y-x)⁻²`, and (`dh_bounds`, from `combHt_deriv_bound`,
`combHt_second_bound`) `|Dh| ≤ π + 1/(x+y)`, `|D2h| ≤ C_H + C/(x+y)²`.
`hfun_lip`: for `x ≥ ξ_*`, `hfun x` is `(π + 1/ξ_*)`-Lipschitz on `{y ≥ 0, y ≠ x}` (across `y = x` too);
`hfun_ext` extends it to a Lipschitz function `G` on `ℝ`.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

noncomputable def hfun (x y : ℝ) : ℝ := realLogT x y - Real.log |x - y|

noncomputable def Dh (x y : ℝ) : ℝ := realLogTDeriv x y - (y - x)⁻¹

noncomputable def D2h (x y : ℝ) : ℝ := realLogTSecond x y + ((y - x) ^ 2)⁻¹

lemma hfun_hasDerivAt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≠ x) :
    HasDerivAt (hfun x) (Dh x y) y ∧ HasDerivAt (Dh x) (D2h x y) y := by
  obtain ⟨hd1, hd2⟩ := realLogT_hasDerivAt hx hy hxy
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy
  have hne' : x - y ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hl : HasDerivAt (fun t => Real.log (x - t)) ((y - x)⁻¹) y := by
    have h1 : HasDerivAt (fun t => x - t) (-1) y := (hasDerivAt_id y).const_sub x |>.congr_deriv (by simp)
    have := h1.log hne'
    refine this.congr_deriv ?_
    field_simp
    ring
  have hinv : HasDerivAt (fun t => (t - x)⁻¹) (-(1 : ℝ) / (y - x) ^ 2) y := by
    have h1 : HasDerivAt (fun t => t - x) 1 y := (hasDerivAt_id y).sub_const x
    exact h1.inv hne
  constructor
  · have : hfun x = fun t => realLogT x t - Real.log (x - t) := by
      ext t; unfold hfun; rw [Real.log_abs]
    rw [this]
    exact hd1.sub hl
  · refine (hd2.sub hinv).congr_deriv ?_
    unfold D2h
    ring

lemma dh_bounds : ∃ CH C : ℝ, 0 < CH ∧ 0 < C ∧ ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → y ≠ x →
    |Dh x y| ≤ π + 1 / (x + y) ∧ |D2h x y| ≤ CH + C / (x + y) ^ 2 := by
  obtain ⟨CH, hCH, hsec⟩ := combHt_second_bound
  obtain ⟨C, hC, h1, _⟩ := combH_bounds
  refine ⟨CH, C, hCH, hC, fun {x y} hx hy hxy => ?_⟩
  have hs : 0 < x + y := by
    rcases hx.eq_or_lt with h | h
    · rcases hy.eq_or_lt with h' | h'
      · exact absurd (by rw [← h, ← h']) hxy
      · linarith
    · linarith
  obtain ⟨q1, q2, _, _, q5⟩ := h1 _ hs
  constructor
  · unfold Dh realLogTDeriv
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hz : 0 < x - y := sub_pos.mpr hlt
      have b := combHt_deriv_bound hz
      simp only [hlt, ↓reduceIte]
      have e : -combHDeriv (x - y) + combHDeriv (x + y) - (y - x)⁻¹ =
          -(combHDeriv (x - y) - 1 / (x - y)) + combHDeriv (x + y) := by
        rw [show y - x = -(x - y) by ring, inv_neg, one_div]; ring
      rw [e]
      have := abs_le.mp b
      rw [abs_le]
      have q2' : combHDeriv (x + y) ≤ 1 / (x + y) := by rw [one_div]; exact q2
      constructor <;> linarith [this.1, this.2]
    · have hz : 0 < y - x := sub_pos.mpr hgt
      have b := combHt_deriv_bound hz
      simp only [not_lt.mpr hgt.le, ↓reduceIte]
      have e : combHDeriv (y - x) + combHDeriv (x + y) - (y - x)⁻¹ =
          (combHDeriv (y - x) - 1 / (y - x)) + combHDeriv (x + y) := by
        rw [one_div]; ring
      rw [e]
      have := abs_le.mp b
      rw [abs_le]
      have q2' : combHDeriv (x + y) ≤ 1 / (x + y) := by rw [one_div]; exact q2
      constructor <;> linarith [this.1, this.2]
  · have hz : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
    have b := hsec hz
    have e : D2h x y = (combHSecond |x - y| + 1 / |x - y| ^ 2) + combHSecond (x + y) := by
      unfold D2h realLogTSecond
      have : (y - x) ^ 2 = |x - y| ^ 2 := by rw [sq_abs]; ring
      rw [this, one_div]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [q5, b]

lemma hfun_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≠ x) :
    hfun x y = (combH |x - y| - Real.log |x - y|) + combH (x + y) := by
  unfold hfun
  rw [realLogT_eq_combH hx hy hxy]
  ring

lemma Hf_lip {z1 z2 : ℝ} (h1 : 0 < z1) (h2 : 0 < z2) :
    |(combH z1 - Real.log z1) - (combH z2 - Real.log z2)| ≤ π * |z1 - z2| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => combH z - Real.log z)
    (f' := fun z => combHDeriv z - z⁻¹) (s := Ioi (0 : ℝ)) (C := π)
    (fun z hz => ((hasDerivAt_combH hz).sub (Real.hasDerivAt_log hz.ne')).hasDerivWithinAt)
    (fun z hz => by
      have := combHt_deriv_bound hz
      rw [one_div] at this
      simpa using this)
    (convex_Ioi 0) (mem_Ioi.mpr h2) (mem_Ioi.mpr h1)
  simpa using this

lemma combH_lip {z1 z2 : ℝ} (h1 : xiStar ≤ z1) (h2 : xiStar ≤ z2) :
    |combH z1 - combH z2| ≤ xiStar⁻¹ * |z1 - z2| := by
  obtain ⟨C, hC, hb, _⟩ := combH_bounds
  have hxi := xiStar_pos
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := combH) (f' := combHDeriv)
    (s := Ici xiStar) (C := xiStar⁻¹)
    (fun z hz => (hasDerivAt_combH (lt_of_lt_of_le hxi hz)).hasDerivWithinAt)
    (fun z hz => by
      have hz' : xiStar ≤ z := hz
      have hzp : 0 < z := lt_of_lt_of_le hxi hz'
      obtain ⟨a1, a2, -⟩ := hb z hzp
      rw [Real.norm_eq_abs, abs_of_pos a1]
      exact a2.trans (inv_anti₀ hxi hz'))
    (convex_Ici _) (mem_Ici.mpr h2) (mem_Ici.mpr h1)
  simpa using this

/-- `hfun x` is `(π + 1/ξ_*)`-Lipschitz on `{y ≥ 0, y ≠ x}` for `x ≥ ξ_*`. -/
lemma hfun_lip {x y1 y2 : ℝ} (hx : xiStar ≤ x) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (n1 : y1 ≠ x) (n2 : y2 ≠ x) :
    |hfun x y1 - hfun x y2| ≤ (π + xiStar⁻¹) * |y1 - y2| := by
  have hxi := xiStar_pos
  have hx0 : 0 ≤ x := hxi.le.trans hx
  rw [hfun_eq hx0 h1 n1, hfun_eq hx0 h2 n2]
  have p1 : 0 < |x - y1| := abs_pos.mpr (sub_ne_zero.mpr n1.symm)
  have p2 : 0 < |x - y2| := abs_pos.mpr (sub_ne_zero.mpr n2.symm)
  have a := Hf_lip p1 p2
  have b := combH_lip (z1 := x + y1) (z2 := x + y2) (by linarith) (by linarith)
  have c : |(|x - y1| - |x - y2|)| ≤ |y1 - y2| := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm]
    simp
  have e : (combH |x - y1| - Real.log |x - y1| + combH (x + y1)) -
      (combH |x - y2| - Real.log |x - y2| + combH (x + y2)) =
      ((combH |x - y1| - Real.log |x - y1|) - (combH |x - y2| - Real.log |x - y2|)) +
        (combH (x + y1) - combH (x + y2)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d : x + y1 - (x + y2) = y1 - y2 := by ring
  rw [d] at b
  have := mul_le_mul_of_nonneg_left c Real.pi_pos.le
  nlinarith only [a, b, this]

/-- A Lipschitz extension `G` of `hfun x` from `{y ≥ 0, y ≠ x}` to `ℝ`. -/
lemma hfun_ext {x : ℝ} (hx : xiStar ≤ x) : ∃ G : ℝ → ℝ, (∀ y1 y2, |G y1 - G y2| ≤ (π + xiStar⁻¹) * |y1 - y2|) ∧
    ∀ y, 0 ≤ y → y ≠ x → G y = hfun x y := by
  have hxi := xiStar_pos
  have hL : 0 ≤ π + xiStar⁻¹ := by positivity
  set S : Set ℝ := {y | 0 ≤ y ∧ y ≠ x} with hS
  have hlip : LipschitzOnWith (Real.toNNReal (π + xiStar⁻¹)) (hfun x) S := by
    refine LipschitzOnWith.of_dist_le_mul fun y1 h1 y2 h2 => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact hfun_lip hx h1.1 h2.1 h1.2 h2.2
  obtain ⟨G, hG, hGeq⟩ := hlip.extend_real
  refine ⟨G, fun y1 y2 => ?_, fun y hy hyx => (hGeq ⟨hy, hyx⟩).symm⟩
  have := hG.dist_le_mul y1 y2
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL] at this
  exact this

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
