module

public import Mathlib

/-!
# FIVE-U package E7, part 40: extension of a closed inequality across a finite exceptional set

`le_on_Icc_of_off_finite`: if `F, G` are continuous on `[a, b]` (`a < b`) and `F x ≤ G x` for all `x ∈ [a, b]` outside a finite
set `Z`, then `F x ≤ G x` on all of `[a, b]` (the complement of `Z` is dense, the inequality is a closed condition).
Used to pass the pointwise bounds of `Ξ` from the non-site points to every point of the window.  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

theorem le_on_Icc_of_off_finite {a b : ℝ} (hab : a < b) {F G : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (hG : ContinuousOn G (Icc a b)) {Z : Set ℝ} (hZ : Z.Finite) (h : ∀ x ∈ Icc a b, x ∉ Z → F x ≤ G x) :
    ∀ x ∈ Icc a b, F x ≤ G x := by
  have hclosed : IsClosed (Icc a b ∩ (fun y => G y - F y) ⁻¹' Ici 0) :=
    (hG.sub hF).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : Icc a b \ Z ⊆ Icc a b ∩ (fun y => G y - F y) ⁻¹' Ici 0 := fun y hy =>
    ⟨hy.1, by simp only [mem_preimage, mem_Ici]; linarith [h y hy.1 hy.2]⟩
  have hdense : Icc a b ⊆ closure (Icc a b \ Z) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt : max a (x - ε) < min b (x + ε) := by
      rw [max_lt_iff]; constructor <;> rw [lt_min_iff] <;> constructor <;> linarith [hx.1, hx.2]
    obtain ⟨y, hy, hyZ⟩ := (Ioo_infinite hlt).exists_notMem_finset hZ.toFinset
    simp only [Set.Finite.mem_toFinset] at hyZ
    simp only [mem_Ioo, max_lt_iff, lt_min_iff] at hy
    refine ⟨y, ⟨⟨by linarith [hy.1.1], by linarith [hy.2.1]⟩, hyZ⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1.2, hy.2.2]
  intro x hx
  have := closure_minimal hsub hclosed (hdense hx)
  have h2 := this.2
  simp only [mem_preimage, mem_Ici] at h2
  linarith

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
