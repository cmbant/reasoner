module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E8, part 84: the shifted cutoff of the smooth bridge

`bridge_cut`: for `L > 0` there is a `C²` cutoff `g` (with explicit first and second derivatives `g1`, `g2`),
`0 ≤ g ≤ 1`, `g = 0` for `a ≤ N`, `g = 1` for `a ≥ N + L`, `g1 = g2 = 0` off `[N, N+L]`, and `|g1| ≤ B/L`, `|g2| ≤ B/L²`
with an absolute constant `B` (`g(a) = 1 - θ(1 + (a - N)/L)`, `θ = thetaCut`).  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1

theorem bridge_cut : ∃ B : ℝ, 0 < B ∧ ∀ N L : ℝ, 0 < L → ∃ g g1 g2 : ℝ → ℝ,
    (∀ a, HasDerivAt g (g1 a) a) ∧ (∀ a, HasDerivAt g1 (g2 a) a) ∧ (∀ a, 0 ≤ g a ∧ g a ≤ 1) ∧
      (∀ a, a ≤ N → g a = 0) ∧ (∀ a, N + L ≤ a → g a = 1) ∧
      (∀ a, (a < N ∨ N + L < a) → g1 a = 0 ∧ g2 a = 0) ∧ ∀ a, |g1 a| ≤ B / L ∧ |g2 a| ≤ B / L ^ 2 := by
  obtain ⟨B, hB, hj, hz, hb⟩ := thetaCut_jet
  refine ⟨B, hB, fun N L hL => ?_⟩
  set u : ℝ → ℝ := fun a => 1 + (a - N) / L with hu
  have hud : ∀ a, HasDerivAt u (1 / L) a := fun a => by
    exact (((hasDerivAt_id a).sub_const N).div_const L).const_add 1
  have one_le : ∀ t : ℝ, t ≤ 1 → thetaCut t = 1 := fun t ht => by
    unfold thetaCut
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  have two_le : ∀ t : ℝ, 2 ≤ t → thetaCut t = 0 := fun t ht => by
    unfold thetaCut
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
  have hmem : ∀ t : ℝ, 0 ≤ thetaCut t ∧ thetaCut t ≤ 1 := by
    intro t
    unfold thetaCut
    have h0 := Real.smoothTransition.nonneg (t - 1)
    have h1 := Real.smoothTransition.le_one (t - 1)
    constructor <;> linarith
  have hu_le : ∀ a, a ≤ N → u a ≤ 1 := fun a ha => by
    have : (a - N) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
    simp only [hu]; linarith
  have hu_lt : ∀ a, a < N → u a < 1 := fun a ha => by
    have : (a - N) / L < 0 := div_neg_of_neg_of_pos (by linarith) hL
    simp only [hu]; linarith
  have hu_ge : ∀ a, N + L ≤ a → 2 ≤ u a := fun a ha => by
    have : 1 ≤ (a - N) / L := by rw [le_div_iff₀ hL]; linarith
    simp only [hu]; linarith
  have hu_gt : ∀ a, N + L < a → 2 < u a := fun a ha => by
    have : 1 < (a - N) / L := by rw [lt_div_iff₀ hL]; linarith
    simp only [hu]; linarith
  refine ⟨fun a => 1 - thetaCut (u a), fun a => -(deriv thetaCut (u a)) / L,
    fun a => -(deriv (deriv thetaCut) (u a)) / L ^ 2, fun a => ?_, fun a => ?_, fun a => ?_, fun a ha => ?_,
    fun a ha => ?_, fun a ha => ?_, fun a => ?_⟩
  · have := (hasDerivAt_const a (1 : ℝ)).sub ((hj (u a)).1.comp a (hud a))
    refine this.congr_deriv ?_
    ring
  · have h1 := (hj (u a)).2.1.comp a (hud a)
    have := h1.neg.div_const L
    refine this.congr_deriv ?_
    field_simp
  · have := hmem (u a)
    constructor <;> linarith [this.1, this.2]
  · show 1 - thetaCut (u a) = 0
    rw [one_le _ (hu_le a ha)]; ring
  · show 1 - thetaCut (u a) = 1
    rw [two_le _ (hu_ge a ha)]; ring
  · have hu' : u a < 1 ∨ 2 < u a := by
      rcases ha with h | h
      · exact Or.inl (hu_lt a h)
      · exact Or.inr (hu_gt a h)
    obtain ⟨z1, z2, -⟩ := hz (u a) hu'
    simp only [z1, z2, neg_zero, zero_div, and_self]
  · have h := hb (u a)
    have hL2 : 0 < L ^ 2 := by positivity
    constructor
    · show |-(deriv thetaCut (u a)) / L| ≤ B / L
      rw [neg_div, abs_neg, abs_div, abs_of_pos hL]
      exact div_le_div_of_nonneg_right h.1 hL.le
    · show |-(deriv (deriv thetaCut) (u a)) / L ^ 2| ≤ B / L ^ 2
      rw [neg_div, abs_neg, abs_div, abs_of_pos hL2]
      exact div_le_div_of_nonneg_right h.2.1 hL2.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.bridge_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridge_cut

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
