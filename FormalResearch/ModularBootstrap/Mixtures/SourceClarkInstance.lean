module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkNodes
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkArc
public import FormalResearch.ModularBootstrap.Mixtures.SourceYVUniform

/-!
# The Clark bootstrap instance for `CommonSource` (item (c) of `genlower_two_src`)

* `exists_clark_count`: for `z_1(α) < R` and no node at `-R`, the count `N` of nodes above `-R` exists.
* `pNodesHBSrc_clark_eq`: the arc node sum of `ShellHBData.clark` is the Clark node sum `pNodesClarkSrc` over `[1, N]`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeightBand
  FormalResearch.TwoEdgeBootstrap FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.Chart

/-- The count of Clark nodes above `-R`: for `z_1(α) < R` and no node equal to `-R`, some `N` satisfies
`n ≤ N ↔ -R < z_n` for all `n ≥ 1`. -/
lemma exists_clark_count {α : ℝ} (_hα : Real.sin α ≠ 0) {R : ℝ} (_hR1 : clarkNode α 1 < R)
    (hne : ∀ n : ℕ, 1 ≤ n → clarkNode α n ≠ -R) :
    ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n) := by
  classical
  obtain ⟨n0, hn0, hlt⟩ := exists_airyZero_lt (-R)
  have hex : ∃ m : ℕ, 1 ≤ m ∧ clarkNode α m < -R := by
    refine ⟨n0 + 1, by omega, ?_⟩
    have h := (airyClarkNode_succ_lt (n := n0) (by omega) (Real.cos α / Real.sin α)).1
    exact h.trans hlt
  refine ⟨Nat.find hex - 1, fun n hn => ?_⟩
  have hm1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  constructor
  · intro hle
    have hlt' : n < Nat.find hex := by omega
    have hnot := Nat.find_min hex hlt'
    push Not at hnot
    have h1 : -R ≤ clarkNode α n := hnot hn
    exact lt_of_le_of_ne h1 (fun h => hne n hn h.symm)
  · intro hgt
    by_contra hcon
    have hle : Nat.find hex ≤ n := by omega
    have h1 := clarkNode_anti (α := α) (n := Nat.find hex) (m := n) hm1 hle
    have h2 := (Nat.find_spec hex).2
    linarith

/-- The arc node sum of `ShellHBData.clark` equals the Clark node sum `pNodesClarkSrc` over `[1, N]`. -/
lemma pNodesHBSrc_clark_eq {_C : CommonSource} {α : ℝ} (hα : Real.sin α ≠ 0) (src : ShiftSource)
    (c' R ℓ : ℝ) (g : ℝ → ℝ) (k : ℕ) {N : ℕ} (hR1 : clarkNode α 1 < R)
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n))
    (hN_ne : ∀ n : ℕ, 1 ≤ n → clarkNode α n ≠ -R) :
    pNodesHBSrc src (ShellHBData.clark hα) c' R ℓ g k = pNodesClarkSrc src α c' R ℓ g k N := by
  unfold pNodesHBSrc pNodesClarkSrc
  rw [hbNodeSum_clark_eq hα _ R ℓ k hR1 hN hN_ne]
  rfl

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.exists_clark_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.exists_clark_count

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pNodesHBSrc_clark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.pNodesHBSrc_clark_eq

end FormalResearch.ModularBootstrap.Mixtures

