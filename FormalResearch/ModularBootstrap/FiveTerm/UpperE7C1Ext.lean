module

public import Mathlib

/-!
# FIVE-U package E7, part 72: `C¹` extension from a closed interval

`exists_contDiff_one_of_hasDerivWithinAt_Icc`: if `f` has the one-sided derivative `D x` within `Icc lo hi` at every point of
`Icc lo hi` and `D` is continuous on `Icc lo hi`, then `g(x) = f(p x) + D(p x)(x - p x)` (`p` the projection to `Icc lo hi`) is `C¹` on
`ℝ`, equals `f` on `Icc lo hi` and has `deriv g = D` there.  This is the extension used to pass from the window-only function
`Esm2Of` (not `C¹` globally: junk logarithms outside) to the global `C¹` function required by `Esm6Of`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- The Taylor-type extension of `f` from `Icc lo hi`. -/
noncomputable def c1Ext (lo hi : ℝ) (f D : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (max lo (min x hi)) + D (max lo (min x hi)) * (x - max lo (min x hi))

theorem hasDerivAt_c1Ext {lo hi : ℝ} (hlh : lo ≤ hi) {f D : ℝ → ℝ}
    (hf : ∀ x ∈ Icc lo hi, HasDerivWithinAt f (D x) (Icc lo hi) x) (x : ℝ) :
    HasDerivAt (c1Ext lo hi f D) (D (max lo (min x hi))) x := by
  have hloI : lo ∈ Icc lo hi := ⟨le_rfl, hlh⟩
  have hhiI : hi ∈ Icc lo hi := ⟨hlh, le_rfl⟩
  -- the affine pieces
  have hlow : ∀ y, y ≤ lo → c1Ext lo hi f D y = f lo + D lo * (y - lo) := by
    intro y hy
    have : max lo (min y hi) = lo := max_eq_left (le_trans (min_le_left _ _) hy)
    simp [c1Ext, this]
  have hhigh : ∀ y, hi ≤ y → c1Ext lo hi f D y = f hi + D hi * (y - hi) := by
    intro y hy
    have : max lo (min y hi) = hi := by
      rw [min_eq_right hy]; exact max_eq_right hlh
    simp [c1Ext, this]
  have hmid : ∀ y ∈ Icc lo hi, c1Ext lo hi f D y = f y := by
    intro y hy
    have : max lo (min y hi) = y := by
      rw [min_eq_left hy.2]; exact max_eq_right hy.1
    simp [c1Ext, this]
  have haffL : ∀ y, HasDerivAt (fun z => f lo + D lo * (z - lo)) (D lo) y := fun y => by
    simpa using ((hasDerivAt_id y).sub_const lo).const_mul (D lo) |>.const_add (f lo)
  have haffH : ∀ y, HasDerivAt (fun z => f hi + D hi * (z - hi)) (D hi) y := fun y => by
    simpa using ((hasDerivAt_id y).sub_const hi).const_mul (D hi) |>.const_add (f hi)
  -- the left piece at `lo` and the right piece at `hi`, as one-sided statements
  have hLleft : HasDerivWithinAt (c1Ext lo hi f D) (D lo) (Iic lo) lo :=
    ((haffL lo).hasDerivWithinAt).congr (fun y hy => hlow y hy) (hlow lo le_rfl)
  have hHright : HasDerivWithinAt (c1Ext lo hi f D) (D hi) (Ici hi) hi :=
    ((haffH hi).hasDerivWithinAt).congr (fun y hy => hhigh y hy) (hhigh hi le_rfl)
  have hMid : ∀ y ∈ Icc lo hi, HasDerivWithinAt (c1Ext lo hi f D) (D y) (Icc lo hi) y := fun y hy =>
    (hf y hy).congr (fun z hz => hmid z hz) (hmid y hy)
  rcases lt_trichotomy x lo with h | h | h
  · have hx : max lo (min x hi) = lo := max_eq_left (le_trans (min_le_left _ _) h.le)
    rw [hx]
    refine (haffL x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy using hlow y hy.le
  · rw [h]
    have hx : max lo (min lo hi) = lo := max_eq_left (min_le_left _ _)
    rw [hx]
    rcases hlh.eq_or_lt with he | hlt
    · -- degenerate interval: the extension is affine everywhere
      refine (haffL lo).congr_of_eventuallyEq ?_
      refine Filter.Eventually.of_forall fun y => ?_
      rcases le_total y lo with hy | hy
      · exact hlow y hy
      · rw [hhigh y (he ▸ hy), ← he]
    · have hR : HasDerivWithinAt (c1Ext lo hi f D) (D lo) (Ici lo) lo := by
        refine (hMid lo hloI).mono_of_mem_nhdsWithin ?_ |>.congr_deriv rfl
        exact Icc_mem_nhdsGE hlt
      exact (hLleft.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rcases lt_or_ge x hi with h2 | h2
    · have hx : max lo (min x hi) = x := by
        rw [min_eq_left h2.le]; exact max_eq_right h.le
      rw [hx]
      have hn : Icc lo hi ∈ 𝓝 x := Icc_mem_nhds h h2
      exact ((hMid x ⟨h.le, h2.le⟩).hasDerivAt hn)
    · rcases h2.eq_or_lt with he | hgt
      · rw [← he]
        have hx : max lo (min hi hi) = hi := by simp [max_eq_right hlh]
        rw [hx]
        rcases hlh.eq_or_lt with he' | hlt
        · refine (haffH hi).congr_of_eventuallyEq ?_
          refine Filter.Eventually.of_forall fun y => ?_
          rcases le_total y hi with hy | hy
          · rw [hlow y (he' ▸ hy), he']
          · exact hhigh y hy
        · have hL : HasDerivWithinAt (c1Ext lo hi f D) (D hi) (Iic hi) hi := by
            refine (hMid hi hhiI).mono_of_mem_nhdsWithin ?_ |>.congr_deriv rfl
            exact Icc_mem_nhdsLE hlt
          exact (hL.union hHright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
      · have hx : max lo (min x hi) = hi := by
          rw [min_eq_right hgt.le]; exact max_eq_right hlh
        rw [hx]
        refine (haffH x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with y hy using hhigh y hy.le

/-- **`C¹` extension from `Icc lo hi`.**  Class: proved. -/
theorem exists_contDiff_one_of_hasDerivWithinAt_Icc {lo hi : ℝ} (hlh : lo ≤ hi) {f D : ℝ → ℝ}
    (hf : ∀ x ∈ Icc lo hi, HasDerivWithinAt f (D x) (Icc lo hi) x) (hD : ContinuousOn D (Icc lo hi)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ x ∈ Icc lo hi, g x = f x) ∧ ∀ x ∈ Icc lo hi, deriv g x = D x := by
  refine ⟨c1Ext lo hi f D, ?_, ?_, ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hasDerivAt_c1Ext hlh hf x).differentiableAt, ?_⟩
    have : deriv (c1Ext lo hi f D) = fun x => D (max lo (min x hi)) :=
      funext fun x => (hasDerivAt_c1Ext hlh hf x).deriv
    rw [this]
    have hp : Continuous fun x : ℝ => max lo (min x hi) := by fun_prop
    exact hD.comp_continuous hp fun x => ⟨le_max_left _ _, max_le hlh (min_le_right _ _)⟩
  · intro y hy
    have : max lo (min y hi) = y := by
      rw [min_eq_left hy.2]; exact max_eq_right hy.1
    simp [c1Ext, this]
  · intro y hy
    have : max lo (min y hi) = y := by
      rw [min_eq_left hy.2]; exact max_eq_right hy.1
    rw [(hasDerivAt_c1Ext hlh hf y).deriv, this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.exists_contDiff_one_of_hasDerivWithinAt_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_contDiff_one_of_hasDerivWithinAt_Icc

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
