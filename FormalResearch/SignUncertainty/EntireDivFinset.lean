module

public import FormalResearch.Special.AiryThm47Aux
public import FormalResearch.Complex.EntireDivSq

/-!
# Division of an entire function by a finite product of real sites

Generic lemma used by the Hermite-Biehler node-square trials (`AiryNodeSquare`, `lem:airy-node-square`
in `CFT/sign_uncertainty/paper/ce_airy_lp_proofs.tex`). No Airy function enters the statement.

* `exists_entire_div_finset` (**proved**): if `φ` is entire and vanishes at every point of a finite
  real set `A`, then `φ = q · at47_pr A` for an entire `q`, where `at47_pr A z = ∏_{t ∈ A} (z - t)`.
  Proof: induction on `A`; at a new site `a`, `dslope φ a` is entire and divides `φ` by `(z - a)`,
  and it vanishes on the remaining sites.

Paper label: none (auxiliary, shared by `AiryNodeSquare`). Axioms: only `propext`, `Classical.choice`,
`Quot.sound`.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-- Iterative division of an entire function vanishing on a finite real set `A` by `at47_pr A`. -/
lemma exists_entire_div_finset (A : Finset ℝ) :
    ∀ {φ : ℂ → ℂ}, Differentiable ℂ φ → (∀ a ∈ A, φ (a : ℂ) = 0) →
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z : ℂ, q z * at47_pr A z = φ z := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro φ hφ _
    exact ⟨φ, hφ, fun z => by simp [at47_pr]⟩
  | insert a A ha ih =>
    intro φ hφ hz
    let q₁ : ℂ → ℂ := dslope φ (a : ℂ)
    have hq₁d : Differentiable ℂ q₁ := EntireDiv.differentiable_dslope_entire hφ (a : ℂ)
    have hq₁eq : ∀ z : ℂ, q₁ z * (z - (a : ℂ)) = φ z := by
      intro z
      have h := sub_smul_dslope φ (a : ℂ) z
      rw [hz a (Finset.mem_insert_self _ _), sub_zero, smul_eq_mul] at h
      dsimp [q₁]; linear_combination h
    have hq₁z : ∀ b ∈ A, q₁ (b : ℂ) = 0 := by
      intro b hb
      have h := hq₁eq (b : ℂ)
      rw [hz b (Finset.mem_insert_of_mem hb)] at h
      have hne : (b : ℂ) - (a : ℂ) ≠ 0 := by
        intro h0
        exact ha ((Complex.ofReal_injective (sub_eq_zero.mp h0)) ▸ hb)
      exact (mul_eq_zero.mp h).resolve_right hne
    obtain ⟨q, hqd, hqeq⟩ := ih hq₁d hq₁z
    refine ⟨q, hqd, fun z => ?_⟩
    unfold at47_pr at hqeq ⊢
    rw [Finset.prod_insert ha]
    calc q z * ((z - (a : ℂ)) * ∏ t ∈ A, (z - (t : ℂ)))
        = (q z * ∏ t ∈ A, (z - (t : ℂ))) * (z - (a : ℂ)) := by ring
      _ = q₁ z * (z - (a : ℂ)) := by rw [hqeq z]
      _ = φ z := hq₁eq z

/-- info: 'FormalResearch.SignUncertainty.exists_entire_div_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.exists_entire_div_finset

end FormalResearch.SignUncertainty
