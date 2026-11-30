module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Taper
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Dphi3

/-!
# FIVE-U package E1, weighted jets (tool for the derivatives of `τ̂`)

`WJet f f₁ f₂ f₃ α B`: `f, f₁, f₂` have derivatives `f₁, f₂, f₃` on `(ξ_*, ∞)` and `|f_j(x)| ≤ B r^{α-j}` for
`r = x - ξ_* ∈ (0, 1]`.  Closed under products (`WJet.mul`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- Weighted jet of order 3 near the tip: derivative chain on `(ξ_*, ∞)`, weighted bounds on `(ξ_*, ξ_* + 1]`. -/
def WJet (f f1 f2 f3 : ℝ → ℝ) (α B : ℝ) : Prop :=
  (∀ x : ℝ, xiStar < x → HasDerivAt f (f1 x) x ∧ HasDerivAt f1 (f2 x) x ∧ HasDerivAt f2 (f3 x) x) ∧
  ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
    |f x| ≤ B * (x - xiStar) ^ α ∧ |f1 x| ≤ B * (x - xiStar) ^ (α - 1) ∧
    |f2 x| ≤ B * (x - xiStar) ^ (α - 2) ∧ |f3 x| ≤ B * (x - xiStar) ^ (α - 3)

lemma WJet.mul {f f1 f2 f3 g g1 g2 g3 : ℝ → ℝ} {α β B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hf : WJet f f1 f2 f3 α B) (hg : WJet g g1 g2 g3 β B') :
    WJet (fun x => f x * g x) (fun x => f1 x * g x + f x * g1 x)
      (fun x => f2 x * g x + 2 * (f1 x * g1 x) + f x * g2 x)
      (fun x => f3 x * g x + 3 * (f2 x * g1 x) + 3 * (f1 x * g2 x) + f x * g3 x) (α + β) (8 * (B * B')) := by
  refine ⟨fun x hx => ?_, fun x hx hr => ?_⟩
  · obtain ⟨a0, a1, a2⟩ := hf.1 x hx
    obtain ⟨b0, b1, b2⟩ := hg.1 x hx
    refine ⟨(a0.mul b0).congr_deriv (by ring), ?_, ?_⟩
    · exact (((a1.mul b0).add (a0.mul b1))).congr_deriv (by ring)
    · have t1 := a2.mul b0
      have t2 := (a1.mul b1).const_mul 2
      have t3 := a0.mul b2
      exact ((t1.add t2).add t3).congr_deriv (by ring)
  · have hr0 : 0 < x - xiStar := sub_pos.mpr hx
    set r := x - xiStar with hrdef
    obtain ⟨a0, a1, a2, a3⟩ := hf.2 x hx hr
    obtain ⟨b0, b1, b2, b3⟩ := hg.2 x hx hr
    have hp : ∀ s t : ℝ, r ^ s * r ^ t = r ^ (s + t) := fun s t => (Real.rpow_add hr0 s t).symm
    have p0 := Real.rpow_nonneg hr0.le
    have mm : ∀ (u v : ℝ) (s t : ℝ), |u| ≤ B * r ^ s → |v| ≤ B' * r ^ t → |u * v| ≤ B * B' * r ^ (s + t) := by
      intro u v s t hu hv
      rw [abs_mul, ← hp]
      calc |u| * |v| ≤ (B * r ^ s) * (B' * r ^ t) := mul_le_mul hu hv (abs_nonneg _) (by positivity)
        _ = B * B' * (r ^ s * r ^ t) := by ring
    have c0 := mm _ _ _ _ a0 b0
    have c1a := mm _ _ _ _ a1 b0
    have c1b := mm _ _ _ _ a0 b1
    have c2a := mm _ _ _ _ a2 b0
    have c2b := mm _ _ _ _ a1 b1
    have c2c := mm _ _ _ _ a0 b2
    have c3a := mm _ _ _ _ a3 b0
    have c3b := mm _ _ _ _ a2 b1
    have c3c := mm _ _ _ _ a1 b2
    have c3d := mm _ _ _ _ a0 b3
    have q1 : α - 1 + β = α + β - 1 := by ring
    have q1' : α + (β - 1) = α + β - 1 := by ring
    have q2 : α - 2 + β = α + β - 2 := by ring
    have q2' : α - 1 + (β - 1) = α + β - 2 := by ring
    have q2'' : α + (β - 2) = α + β - 2 := by ring
    have q3 : α - 3 + β = α + β - 3 := by ring
    have q3' : α - 2 + (β - 1) = α + β - 3 := by ring
    have q3'' : α - 1 + (β - 2) = α + β - 3 := by ring
    have q3''' : α + (β - 3) = α + β - 3 := by ring
    rw [q1] at c1a; rw [q1'] at c1b; rw [q2] at c2a; rw [q2'] at c2b; rw [q2''] at c2c
    rw [q3] at c3a; rw [q3'] at c3b; rw [q3''] at c3c; rw [q3'''] at c3d
    have bb : 0 ≤ B * B' := mul_nonneg hB hB'
    have pp : ∀ s : ℝ, 0 ≤ r ^ s := fun s => p0 s
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := pp (α + β); nlinarith only [c0, this, bb]
    · calc |f1 x * g x + f x * g1 x| ≤ |f1 x * g x| + |f x * g1 x| := abs_add_le _ _
        _ ≤ _ := by have := mul_nonneg bb (pp (α + β - 1)); nlinarith only [c1a, c1b, this]
    · have e2 : |(2 : ℝ) * (f1 x * g1 x)| = 2 * |f1 x * g1 x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := mul_nonneg bb (pp (α + β - 2))
      calc |f2 x * g x + 2 * (f1 x * g1 x) + f x * g2 x|
          ≤ |f2 x * g x| + |2 * (f1 x * g1 x)| + |f x * g2 x| :=
            (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ _ := by rw [e2]; nlinarith only [c2a, c2b, c2c, this]
    · have e3a : |(3 : ℝ) * (f2 x * g1 x)| = 3 * |f2 x * g1 x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have e3b : |(3 : ℝ) * (f1 x * g2 x)| = 3 * |f1 x * g2 x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have := mul_nonneg bb (pp (α + β - 3))
      calc |f3 x * g x + 3 * (f2 x * g1 x) + 3 * (f1 x * g2 x) + f x * g3 x|
          ≤ |f3 x * g x| + |3 * (f2 x * g1 x)| + |3 * (f1 x * g2 x)| + |f x * g3 x| :=
            (abs_add_le _ _).trans (by gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _))
        _ ≤ _ := by rw [e3a, e3b]; nlinarith only [c3a, c3b, c3c, c3d, this]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
