module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipChart

/-!
# FIVE-U package E6, step S2 (the `C²` remainder `g̃`)

Abstract real analysis for the Taylor/`g_x` remainder of the tip sum rule.  For `f` with jets `f1, f2` on `[ξ_*, W]`
(`|f2| ≤ F2`, `|f1(ξ_*)| ≤ F1`) and a coordinate `τ̂` with jets `T1, T2` on `(ξ_*, W]`
(`|T1 - 1| ≤ B (r + e)`, `|T2| ≤ B`, `|τ̂ - τ| ≤ B e`, `|τ - r| ≤ B r²`, `r = y - ξ_*`), the function
`g̃ = f - f(ξ_*) - f'(ξ_*) τ̂` has jets `G1 = f1 - f1(ξ_*) T1`, `G2 = f2 - f1(ξ_*) T2` with
`|G1| ≤ A (r + e)`, `|G2| ≤ A`, `|g̃| ≤ A (r² + e)`, `A = F2 + F1 B`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign

/-- **Taylor bounds from a second derivative bound**. -/
lemma taylor2 {f f1 f2 : ℝ → ℝ} {a W F2 : ℝ}
    (hf : ∀ y ∈ Icc a W, HasDerivAt f (f1 y) y ∧ HasDerivAt f1 (f2 y) y)
    (hf2 : ∀ y ∈ Icc a W, |f2 y| ≤ F2) :
    ∀ y ∈ Icc a W, |f1 y - f1 a| ≤ F2 * (y - a) ∧ |f y - f a - f1 a * (y - a)| ≤ F2 * (y - a) ^ 2 := by
  intro y hy
  have haW : a ∈ Icc a W := ⟨le_rfl, hy.1.trans hy.2⟩
  have hF2 : 0 ≤ F2 := (abs_nonneg _).trans (hf2 a haW)
  have hmv : ∀ z ∈ Icc a W, |f1 z - f1 a| ≤ F2 * (z - a) := by
    intro z hz
    have := (convex_Icc a z).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f1) (f' := f2) (C := F2)
      (fun w (hw : w ∈ Icc a z) => (hf w ⟨hw.1, hw.2.trans hz.2⟩).2.hasDerivWithinAt)
      (fun w (hw : w ∈ Icc a z) => by simpa using hf2 w ⟨hw.1, hw.2.trans hz.2⟩)
      (show a ∈ Icc a z from ⟨le_rfl, hz.1⟩) (show z ∈ Icc a z from ⟨hz.1, le_rfl⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hz.1)] at this
    exact this
  refine ⟨hmv y hy, ?_⟩
  set R : ℝ → ℝ := fun z => f z - f a - f1 a * (z - a) with hR
  have hRd : ∀ z ∈ Icc a y, HasDerivAt R (f1 z - f1 a) z := fun z hz =>
    (((hf z ⟨hz.1, hz.2.trans hy.2⟩).1.sub_const (f a)).sub
      (((hasDerivAt_id z).sub_const a).const_mul (f1 a))).congr_deriv (by simp)
  have := (convex_Icc a y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := R)
    (f' := fun z => f1 z - f1 a) (C := F2 * (y - a))
    (fun z (hz : z ∈ Icc a y) => (hRd z hz).hasDerivWithinAt)
    (fun z (hz : z ∈ Icc a y) => by
      have h1 := hmv z ⟨hz.1, hz.2.trans hy.2⟩
      have h2 : F2 * (z - a) ≤ F2 * (y - a) := mul_le_mul_of_nonneg_left (by linarith [hz.2]) hF2
      simpa using h1.trans h2)
    (show a ∈ Icc a y from ⟨le_rfl, hy.1⟩) (show y ∈ Icc a y from ⟨hy.1, le_rfl⟩)
  simp only [hR, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at this
  rw [abs_of_nonneg (sub_nonneg.2 hy.1)] at this
  calc _ ≤ F2 * (y - a) * (y - a) := this
    _ = F2 * (y - a) ^ 2 := by ring

/-- **The remainder `g̃ = f - f(ξ_*) - f'(ξ_*) τ̂`** and its bounds on `(ξ_*, W]`. -/
lemma gtilde_bounds {f f1 f2 τh T1 T2 τ : ℝ → ℝ} {W B F1 F2 e : ℝ}
    (hf : ∀ y ∈ Icc xiStar W, HasDerivAt f (f1 y) y ∧ HasDerivAt f1 (f2 y) y)
    (hf2 : ∀ y ∈ Icc xiStar W, |f2 y| ≤ F2) (hF1 : |f1 xiStar| ≤ F1)
    (hτh : ∀ y ∈ Ioc xiStar W, HasDerivAt τh (T1 y) y ∧ HasDerivAt T1 (T2 y) y ∧
      |T1 y - 1| ≤ B * ((y - xiStar) + e) ∧ |T2 y| ≤ B ∧ |τh y - τ y| ≤ B * e)
    (hτ : ∀ y ∈ Ioc xiStar W, |τ y - (y - xiStar)| ≤ B * (y - xiStar) ^ 2)
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    ∃ G G1 G2 : ℝ → ℝ, (∀ y, f y = f xiStar + f1 xiStar * τh y + G y) ∧
      ∀ y ∈ Ioc xiStar W, HasDerivAt G (G1 y) y ∧ HasDerivAt G1 (G2 y) y ∧
        |G1 y| ≤ (F2 + F1 * B) * ((y - xiStar) + e) ∧ |G2 y| ≤ F2 + F1 * B ∧
        |G y| ≤ (F2 + F1 * B) * ((y - xiStar) ^ 2 + e) := by
  have hF1' : 0 ≤ F1 := (abs_nonneg _).trans hF1
  refine ⟨fun y => f y - f xiStar - f1 xiStar * τh y, fun y => f1 y - f1 xiStar * T1 y,
    fun y => f2 y - f1 xiStar * T2 y, fun y => by ring, fun y hy => ?_⟩
  have hyI : y ∈ Icc xiStar W := ⟨hy.1.le, hy.2⟩
  obtain ⟨hd0, hd1, hb1, hb2, hb3⟩ := hτh y hy
  have hF2 : 0 ≤ F2 := (abs_nonneg _).trans (hf2 y hyI)
  obtain ⟨hT1, hT2⟩ := taylor2 hf hf2 y hyI
  have hr0 : 0 < y - xiStar := sub_pos.2 hy.1
  have hA0 : 0 ≤ F1 * B := mul_nonneg hF1' hB
  refine ⟨((hf y hyI).1.sub_const (f xiStar)).sub (hd0.const_mul (f1 xiStar)),
    (hf y hyI).2.sub (hd1.const_mul (f1 xiStar)), ?_, ?_, ?_⟩
  · have e1 : |f1 xiStar * (T1 y - 1)| ≤ F1 * (B * ((y - xiStar) + e)) := by
      rw [abs_mul]; exact mul_le_mul hF1 hb1 (abs_nonneg _) hF1'
    have e2 : f1 y - f1 xiStar * T1 y = (f1 y - f1 xiStar) - f1 xiStar * (T1 y - 1) := by ring
    beta_reduce
    rw [e2]
    refine (abs_sub _ _).trans ?_
    nlinarith only [hT1, e1, hr0, he, hF2, hA0, mul_nonneg hF2 he]
  · have e1 : |f1 xiStar * T2 y| ≤ F1 * B := by
      rw [abs_mul]; exact mul_le_mul hF1 hb2 (abs_nonneg _) hF1'
    beta_reduce
    refine (abs_sub _ _).trans ?_
    linarith only [hf2 y hyI, e1]
  · have e0 : f y - f xiStar - f1 xiStar * τh y =
        (f y - f xiStar - f1 xiStar * (y - xiStar)) + f1 xiStar * ((y - xiStar) - τ y) +
          f1 xiStar * (τ y - τh y) := by ring
    beta_reduce
    rw [e0]
    have e1 : |f1 xiStar * ((y - xiStar) - τ y)| ≤ F1 * (B * (y - xiStar) ^ 2) := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul hF1 (hτ y hy) (abs_nonneg _) hF1'
    have e2 : |f1 xiStar * (τ y - τh y)| ≤ F1 * (B * e) := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul hF1 hb3 (abs_nonneg _) hF1'
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    nlinarith only [hT2, e1, e2, hr0, he, hF2, hA0, sq_nonneg (y - xiStar)]

/-- **One comb site against its cell** (abstract form): `X` the quantile curve (jets `X1, X2`), `s` the site near
`X k`, `G` the remainder with `|G1| ≤ A (r + e)`, `|G2| ≤ A` on the window `(ξ_*, W_t]`.  If `X t - ξ_* ≤ W` and
`X t ≤ W_t` on the cell, `|X1| ≤ u`, `|X2| ≤ v` there, `s ≤ W_t` and `|s - X k| ≤ D`, then
`|G s - ∫_cell G ∘ X| ≤ A (W + D + e) D + (A u² + A (W + e) v)/12`. -/
lemma site_cell_abs {X X1 X2 G G1 G2 : ℝ → ℝ} {k s W D u v A e Wt : ℝ}
    (hX : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), HasDerivAt X (X1 t) t ∧ HasDerivAt X1 (X2 t) t)
    (hXw : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), xiStar < X t ∧ X t - xiStar ≤ W ∧ X t ≤ Wt)
    (hu : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |X1 t| ≤ u)
    (hv : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |X2 t| ≤ v)
    (hs : xiStar < s) (hsW : s ≤ Wt) (hsX : |s - X k| ≤ D) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hG : ∀ y ∈ Ioc xiStar Wt, HasDerivAt G (G1 y) y ∧ HasDerivAt G1 (G2 y) y ∧
      |G1 y| ≤ A * ((y - xiStar) + e) ∧ |G2 y| ≤ A) :
    |G s - ∫ t in (k - 1 / 2)..(k + 1 / 2), G (X t)| ≤
      A * (W + D + e) * D + (A * u ^ 2 + A * (W + e) * v) / 12 := by
  have hkc : k ∈ Icc (k - 1 / 2) (k + 1 / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨hk1, hk2, hk3⟩ := hXw k hkc
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hsX
  have hW0 : 0 ≤ W := by linarith
  have hsXu := (abs_le.1 hsX).2
  have hJsub : Ioc xiStar (max s (X k)) ⊆ Ioc xiStar Wt := fun y hy =>
    ⟨hy.1, hy.2.trans (max_le hsW hk3)⟩
  have hs' : s ∈ Ioc xiStar (max s (X k)) := ⟨hs, le_max_left _ _⟩
  have hXk : X k ∈ Ioc xiStar (max s (X k)) := ⟨hk1, le_max_right _ _⟩
  have h1 : |G s - G (X k)| ≤ A * (W + D + e) * |s - X k| := by
    refine site_G (J := Ioc xiStar (max s (X k))) (convex_Ioc _ _) (G1 := G1)
      (fun y hy => (hG y (hJsub hy)).1) (fun y hy => ?_) hs' hXk
    refine ((hG y (hJsub hy)).2.2.1).trans ?_
    have : y - xiStar ≤ W + D := by
      have := hy.2
      rcases max_cases s (X k) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at this <;> linarith
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  have h2 : |G s - G (X k)| ≤ A * (W + D + e) * D :=
    h1.trans (mul_le_mul_of_nonneg_left hsX (mul_nonneg hA (by linarith)))
  have hwin : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), X t ∈ Ioc xiStar Wt := fun t ht =>
    ⟨(hXw t ht).1, (hXw t ht).2.2⟩
  have h3 := cell_G (X := X) (X1 := X1) (X2 := X2) (G := G) (G1 := G1) (G2 := G2) (k := k)
    (B1 := A * (W + e)) (B2 := A) (u := u) (v := v) hX
    (fun t ht => ⟨(hG _ (hwin t ht)).1, (hG _ (hwin t ht)).2.1⟩)
    (fun t ht => ((hG _ (hwin t ht)).2.2.1).trans
      (mul_le_mul_of_nonneg_left (by linarith [(hXw t ht).2.1]) hA))
    (fun t ht => (hG _ (hwin t ht)).2.2.2) hu hv
  calc |G s - ∫ t in (k - 1 / 2)..(k + 1 / 2), G (X t)|
      ≤ |G s - G (X k)| + |G (X k) - ∫ t in (k - 1 / 2)..(k + 1 / 2), G (X t)| := by
        have := abs_add_le (G s - G (X k)) (G (X k) - ∫ t in (k - 1 / 2)..(k + 1 / 2), G (X t))
        simpa using this
    _ ≤ _ := add_le_add h2 h3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.taylor2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taylor2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.gtilde_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gtilde_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.site_cell_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_cell_abs

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
