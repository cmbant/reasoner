module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkTwoLevel

/-!
# The Clark node sum as the node sum of `ShellHBData.clark` (item (b) of `genlower_two_src`)

For `D = ShellHBData.clark hα` (`N = cos α Ai - sin α Ai'`, `D = cos² - z sin²`, `N' = cos Ai' - z sin Ai`):

* `clark_weight_real`: at a real zero `x` of `N`, `D(x)/N'(x)² = 1/K(x)` with `K(x) = Ai'(x)² - x Ai(x)²`
  (the Clark kernel of `pNodesClark`); proof: `Ai' = cot α · Ai` and `x ≠ cot² α` (`airyClark_simple`).
* `hbNodeSum_clark_eq_sum`: if `z_1(α) < R`, `z_n(α) ≠ -R` for `n ≥ 1`, and `N` counts the nodes in `(-R, ∞)`, then
  `hbNodeSum D Ψ R ℓ k` is the `pNodesClark`-shaped sum `∑_{n ∈ [1, N]} Re(Ψ(z_n + ℓ)(1 + z_n/R)^{k+1}) / K(z_n)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Polynomial
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeightBand

/-- The real weight identity at a real zero of the Clark function `N = cos α Ai - sin α Ai'`:
`D(x)/N'(x)² = 1/K(x)`, `K(x) = Ai'(x)² - x Ai(x)²`. -/
lemma clark_weight_real {α : ℝ} (hα : Real.sin α ≠ 0) {x : ℝ}
    (hx : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) = 0) :
    (Real.cos α * Real.cos α - x * (Real.sin α * Real.sin α)) /
        (Real.cos α * airyAi' x + x * (-Real.sin α) * airyAi x) ^ 2 =
      (airyAi' x ^ 2 - x * airyAi x ^ 2)⁻¹ := by
  have hc := (clarkPQN_zero_iff hα x).mp hx
  have hAi : airyAi x ≠ 0 := airyAi_ne_zero_of_clark (c := Real.cos α / Real.sin α) hc
  have hsimp := (airyClark_simple (c := Real.cos α / Real.sin α) hc).2
  -- `x ≠ cot² α`, so `cos² - x sin² ≠ 0`
  have hx2 : x ≠ (Real.cos α / Real.sin α) ^ 2 := by
    intro h
    apply hsimp
    rw [hc, h]
    ring
  have hE : Real.cos α * Real.cos α - x * (Real.sin α * Real.sin α) ≠ 0 := by
    intro h
    apply hx2
    have hs2 : Real.sin α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    field_simp
    linear_combination -h
  have hs : Real.sin α ≠ 0 := hα
  have hden : Real.cos α * (Real.cos α / Real.sin α * airyAi x) + x * (-Real.sin α) * airyAi x =
      airyAi x * (Real.cos α * Real.cos α - x * (Real.sin α * Real.sin α)) / Real.sin α := by
    field_simp
    ring
  have hrhs : (Real.cos α / Real.sin α * airyAi x) ^ 2 - x * airyAi x ^ 2 =
      airyAi x ^ 2 * (Real.cos α * Real.cos α - x * (Real.sin α * Real.sin α)) / Real.sin α ^ 2 := by
    field_simp
  rw [hc, hden, hrhs]
  field_simp

/-- The complex weight of the Clark pair at a real zero, in `ℂ`. -/
lemma clark_weight_ofReal {α : ℝ} (hα : Real.sin α ≠ 0) {x : ℝ}
    (hx : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) = 0) :
    airyPQD (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) /
        airyPQN' (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) ^ 2 =
      (((airyAi' x ^ 2 - x * airyAi x ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hD : airyPQD (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) =
      ((Real.cos α * Real.cos α - x * (Real.sin α * Real.sin α) : ℝ) : ℂ) := by
    rw [airyPQD_ofReal]
    congr 1
    unfold airyPQDr
    simp only [Polynomial.eval_C, Polynomial.derivative_C, Polynomial.eval_zero]
    ring
  have hN : airyPQN' (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (x : ℂ) =
      ((Real.cos α * airyAi' x + x * (-Real.sin α) * airyAi x : ℝ) : ℂ) := by
    unfold airyPQN'
    simp only [Polynomial.derivative_C, airyPQc_zero, airyPQc_C, zero_mul, zero_add, add_zero]
    rw [airyAiC_ofReal, deriv_airyAiC_ofReal]
    push_cast
    ring
  rw [hD, hN, ← Complex.ofReal_pow, ← Complex.ofReal_div, clark_weight_real hα hx]

/-- The Clark nodes decrease in `n ≥ 1`. -/
lemma clarkNode_step {α : ℝ} {n : ℕ} (hn : 1 ≤ n) : clarkNode α (n + 1) < clarkNode α n :=
  (airyClarkNode_succ_lt hn (Real.cos α / Real.sin α)).1.trans
    (airyClarkNode_succ_lt hn (Real.cos α / Real.sin α)).2

lemma clarkNode_anti {α : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    clarkNode α m ≤ clarkNode α n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (clarkNode_step (hn.trans hm)).le.trans ih

lemma clarkNode_injOn {α : ℝ} : Set.InjOn (fun n : ℕ => clarkNode α n) (Set.Ici 1) := by
  intro n hn m hm hnm
  simp only [Set.mem_Ici] at hn hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := clarkNode_step (α := α) (n := n) hn
    have h2 := clarkNode_anti (α := α) (n := n + 1) (m := m) (by omega) (by omega)
    simp only at hnm
    linarith
  · have := clarkNode_step (α := α) (n := m) hm
    have h2 := clarkNode_anti (α := α) (n := m + 1) (m := n) (by omega) (by omega)
    simp only at hnm
    linarith

/-- The zeros of `N = ψ_α` in the closed disc `‖z‖ ≤ R` are the nodes `z_n`, `1 ≤ n ≤ N`, when no node equals `-R`
and `N` counts the nodes above `-R`. -/
lemma hbZerosInDisc_clark_eq {α : ℝ} (hα : Real.sin α ≠ 0) {R : ℝ} {N : ℕ}
    (hR1 : clarkNode α 1 < R)
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n))
    (hN_ne : ∀ n : ℕ, 1 ≤ n → clarkNode α n ≠ -R) :
    hbZerosInDisc (ShellHBData.clark hα) R =
      (Finset.Icc 1 N).image (fun n : ℕ => ((clarkNode α n : ℝ) : ℂ)) := by
  ext z
  rw [mem_hbZerosInDisc, Finset.mem_image]
  constructor
  · rintro ⟨h0, hzR⟩
    have hzr := airyPQ_zero_eq_ofReal (ShellHBData.clark hα).hHB h0
    have hx : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α)) (z.re : ℂ) = 0 := by
      rw [← hzr]; exact h0
    obtain ⟨n, hn, hxn⟩ := clarkPQN_zero_node hα hx
    have habs : |z.re| ≤ R := by
      have : ‖z‖ = |z.re| := by
        conv_lhs => rw [hzr]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [← this]
      exact hzR
    have hlo : -R ≤ z.re := (abs_le.mp habs).1
    have hgt : -R < clarkNode α n := by
      rw [← hxn]
      exact lt_of_le_of_ne hlo (fun h => hN_ne n hn (by rw [← hxn, ← h]))
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn, (hN n hn).mpr hgt⟩, ?_⟩
    rw [← hxn]
    exact hzr.symm
  · rintro ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hNn : -R < clarkNode α n := (hN n hn1).mp hn.2
    have hle : clarkNode α n ≤ R := (clarkNode_anti (α := α) le_rfl hn1).trans hR1.le
    refine ⟨?_, ?_⟩
    · exact (clarkPQN_zero_iff hα _).mpr (airyClarkNode_spec (n := n) hn1 _).2
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨hNn.le, hle⟩

/-- **Item (b): the node sum of `ShellHBData.clark` is the Clark node sum.** If `z_1(α) < R`, no node equals `-R`, and `N`
counts the nodes above `-R`, then `hbNodeSum (ShellHBData.clark hα) Ψ R ℓ k` is
`∑_{n ∈ [1, N]} Re(Ψ(z_n + ℓ)(1 + z_n/R)^{k+1}) / K(z_n)`, `K(x) = Ai'(x)² - x Ai(x)²` (the `pNodesClark` form). -/
theorem hbNodeSum_clark_eq {α : ℝ} (hα : Real.sin α ≠ 0) (Ψ : ℂ → ℂ) (R ℓ : ℝ) (k : ℕ) {N : ℕ}
    (hR1 : clarkNode α 1 < R)
    (hN : ∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -R < clarkNode α n))
    (hN_ne : ∀ n : ℕ, 1 ≤ n → clarkNode α n ≠ -R) :
    hbNodeSum (ShellHBData.clark hα) Ψ R ℓ k =
      ∑ n ∈ Finset.Icc 1 N,
        (Ψ ((clarkNode α n : ℂ) + (ℓ : ℂ)) * (1 + (clarkNode α n : ℂ) / (R : ℂ)) ^ (k + 1)).re /
          (airyAi' (clarkNode α n) ^ 2 - clarkNode α n * airyAi (clarkNode α n) ^ 2) := by
  unfold hbNodeSum
  rw [hbZerosInDisc_clark_eq hα hR1 hN hN_ne, Finset.sum_image]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have h0 : airyPQN (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α))
        ((clarkNode α n : ℝ) : ℂ) = 0 :=
      (clarkPQN_zero_iff hα _).mpr (airyClarkNode_spec (n := n) hn.1 _).2
    have hw := clark_weight_ofReal hα h0
    show ((Ψ _ * _) * (airyPQD (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α))
      ((clarkNode α n : ℝ) : ℂ) / airyPQN' (Polynomial.C (Real.cos α)) (Polynomial.C (-Real.sin α))
      ((clarkNode α n : ℝ) : ℂ) ^ 2)).re = _
    rw [hw, Complex.re_mul_ofReal]
    exact (div_eq_mul_inv _ _).symm
  · intro n hn m hm h
    have hn' : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
    have hm' : (1 : ℕ) ≤ m := (Finset.mem_Icc.mp hm).1
    have hreal : clarkNode α n = clarkNode α m := Complex.ofReal_injective h
    exact clarkNode_injOn (Set.mem_Ici.mpr hn') (Set.mem_Ici.mpr hm') hreal

end FormalResearch.ModularBootstrap.Mixtures
/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hbNodeSum_clark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.hbNodeSum_clark_eq

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.clark_weight_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.clark_weight_real

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.clark_weight_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.clark_weight_ofReal

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hbZerosInDisc_clark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.hbZerosInDisc_clark_eq

