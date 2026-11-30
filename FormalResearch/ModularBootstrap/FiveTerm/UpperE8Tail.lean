module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos

/-!
# FIVE-U package E8, part 2: the first node of the Airy window product (Lemma V at `a_1`)

For the window product `airyWindowProd 1 (a_1 - d) uSite epsU` the value at the first Airy zero is
`W(a_1) = -Ai'(a_1)² d R_1` with `R_1 = ∏_{k ≥ 2} ((a_1 - u_k)² + ε_k²)/(a_1 - a_k)²` (`airyWindowProd_at_airyZero_le`),
and for any bound `S` on the finite partial sums of `|factor_k - 1|`:  `|R_1 - 1| ≤ e^S - 1`.

* `abs_prod_one_add_sub_one_le`: `|∏_{i ∈ s} (1 + g_i) - 1| ≤ exp(∑_{i ∈ s} |g_i|) - 1`.
* `first_sample_close`: `|W(a_1)/Ai'(a_1)² + d| ≤ |d| (e^S - 1)` (real part).

Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special

/-- `|∏ (1 + g_i) - 1| ≤ exp(∑ |g_i|) - 1`. -/
lemma abs_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    |∏ i ∈ s, (1 + g i) - 1| ≤ Real.exp (∑ i ∈ s, |g i|) - 1 := by
  classical
  have key : ∀ s : Finset ι, |∏ i ∈ s, (1 + g i) - 1| ≤ ∏ i ∈ s, (1 + |g i|) - 1 ∧
      |∏ i ∈ s, (1 + g i)| ≤ ∏ i ∈ s, (1 + |g i|) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      obtain ⟨h1, h2⟩ := ih
      have hB : 0 ≤ ∏ i ∈ s, (1 + |g i|) := Finset.prod_nonneg fun i _ => by positivity
      have hga := abs_nonneg (g a)
      constructor
      · have e : (1 + g a) * ∏ i ∈ s, (1 + g i) - 1 =
            (∏ i ∈ s, (1 + g i) - 1) + g a * ∏ i ∈ s, (1 + g i) := by ring
        rw [e]
        calc _ ≤ |∏ i ∈ s, (1 + g i) - 1| + |g a * ∏ i ∈ s, (1 + g i)| := abs_add_le _ _
          _ ≤ (∏ i ∈ s, (1 + |g i|) - 1) + |g a| * ∏ i ∈ s, (1 + |g i|) := by
            rw [abs_mul]; exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hga)
          _ = (1 + |g a|) * ∏ i ∈ s, (1 + |g i|) - 1 := by ring
      · rw [abs_mul]
        have h3 : |1 + g a| ≤ 1 + |g a| := by simpa using abs_add_le (1 : ℝ) (g a)
        exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
  have h1 := (key s).1
  have h2 : ∏ i ∈ s, (1 + |g i|) ≤ Real.exp (∑ i ∈ s, |g i|) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
      linarith [Real.add_one_le_exp (|g i|)]
  linarith

/-- The first node of the window product with `f = 1`: with `S` a bound for the partial sums of `|p_k - 1|`
(`p_k` the factors of `R_1`), `|Re W(a_1)/Ai'(a_1)² + d| ≤ |d| (e^S - 1)`. -/
theorem first_sample_close {uSite epsU : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 uSite epsU) (d S : ℝ)
    (hS : ∀ s : Finset ℕ, ∑ m ∈ s,
      |((airyZero 1 - uSite (1 + 1 + m)) ^ 2 + epsU (1 + 1 + m) ^ 2) / (airyZero 1 - airyZero (1 + 1 + m)) ^ 2 - 1| ≤ S) :
    |(airyWindowProd 1 (airyZero 1 - d) uSite epsU (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
      |d| * (Real.exp S - 1) := by
  have hderiv : airyAi' (airyZero 1) ≠ 0 := fun h0 =>
    airyAi_ne_zero_of_deriv_zero h0 (airyAi_airyZero 1)
  have hne : ∀ k : ℕ, 1 < k → ((airyZero 1 : ℝ) : ℂ) ≠ (airyZero k : ℂ) := fun k hk h =>
    airyZero_ne_of_ne le_rfl (by omega) (by omega) (Complex.ofReal_injective h)
  have hP := hasProd_airyProdTail hH hne
  set p : ℕ → ℝ := fun m =>
    ((airyZero 1 - uSite (1 + 1 + m)) ^ 2 + epsU (1 + 1 + m) ^ 2) / (airyZero 1 - airyZero (1 + 1 + m)) ^ 2 with hp
  have hfun : (fun m : ℕ => airyProdFactor uSite epsU (1 + 1 + m) ((airyZero 1 : ℝ) : ℂ)) =
      fun m => ((p m : ℝ) : ℂ) := by
    funext m; rw [airyProdFactor_ofReal]
  rw [hfun] at hP
  have hp0 : ∀ m, 0 ≤ p m := fun m => by simp only [hp]; positivity
  obtain ⟨R, hR0, hR⟩ := hasProd_real_nonneg hp0 hP
  have hcl : IsClosed {z : ℂ | ‖z - 1‖ ≤ Real.exp S - 1} :=
    isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hmem : (airyProdTail 1 uSite epsU (airyZero 1 : ℂ)) ∈ {z : ℂ | ‖z - 1‖ ≤ Real.exp S - 1} := by
    refine hcl.mem_of_tendsto hP (Eventually.of_forall fun s => ?_)
    have e : ∏ b ∈ s, ((p b : ℝ) : ℂ) - 1 = ((∏ b ∈ s, (1 + (p b - 1)) - 1 : ℝ) : ℂ) := by
      push_cast; simp
    show ‖∏ b ∈ s, ((p b : ℝ) : ℂ) - 1‖ ≤ Real.exp S - 1
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_prod_one_add_sub_one_le s (fun m => p m - 1)).trans ?_
    have := hS s
    have hle : ∑ i ∈ s, |p i - 1| ≤ S := this
    linarith [Real.exp_le_exp.mpr hle]
  have hRb : |R - 1| ≤ Real.exp S - 1 := by
    have := hmem
    simp only [Set.mem_ofPred_eq] at this
    rw [hR] at this
    have e : ((R : ℝ) : ℂ) - 1 = ((R - 1 : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at this
  have hW : airyWindowProd 1 (airyZero 1 - d) uSite epsU (airyZero 1 : ℂ) =
      ((-(airyAi' (airyZero 1)) ^ 2 * d * R : ℝ) : ℂ) := by
    rw [airyWindowProd_at_airyZero_le 1 _ uSite epsU (n := 1) le_rfl le_rfl, deriv_airyAiC_ofReal, hR]
    simp only [Finset.Icc_self, Finset.erase_singleton, Finset.prod_empty]
    push_cast
    ring
  rw [hW, Complex.ofReal_re]
  have e2 : -(airyAi' (airyZero 1)) ^ 2 * d * R / airyAi' (airyZero 1) ^ 2 + d = d * (1 - R) := by
    field_simp; ring
  rw [e2, abs_mul]
  have : |1 - R| = |R - 1| := abs_sub_comm _ _
  rw [this]
  exact mul_le_mul_of_nonneg_left hRb (abs_nonneg _)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.first_sample_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_sample_close

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
