module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5WOn
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMidpoint

/-! # A5 step (2): the midpoint sum of a bounded-jet weight times a `WOn` function

`mid_prod_core`: for `g` with `|g| ≤ Mg`, `|g'| ≤ Kg/t`, `|g''| ≤ Kg/t²` on `[1,N]` and `V` a `WOn` function
with `V ≤ Bv` there, `|∑_{n=2}^N g(n) V(n) - ∫_1^N g V| ≤ 3 max(Mg, Kg + 2 Kg K + Mg K) Bv`.  Class: proved. -/

@[expose] public section

open Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidCore

open UpperE8 UpperA5WindowMidpoint

theorem mid_prod_core {N : ℕ} (hN : 2 ≤ N) {A K Mg Kg Bv : ℝ} {V g g1 g2 : ℝ → ℝ}
    (hV : WOn A V K) (hNA : (N : ℝ) ≤ A) (hMg : 0 ≤ Mg) (hKg : 0 ≤ Kg)
    (hg : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt g (g1 t) t) (hg1 : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt g1 (g2 t) t)
    (hgb : ∀ t ∈ Icc 1 (N : ℝ), |g t| ≤ Mg) (hg1b : ∀ t ∈ Icc 1 (N : ℝ), |g1 t| ≤ Kg / t)
    (hg2b : ∀ t ∈ Icc 1 (N : ℝ), |g2 t| ≤ Kg / t ^ 2) (hVb : ∀ t ∈ Icc 1 (N : ℝ), V t ≤ Bv) :
    |(∑ n ∈ Finset.Icc 2 N, g n * V n) - ∫ t in (1 : ℝ)..(N : ℝ), g t * V t| ≤
      3 * (max Mg (Kg + 2 * Kg * K + Mg * K) * Bv) := by
  obtain ⟨w1, w2, h⟩ := hV
  have hK := h.c0
  have hmem : ∀ t ∈ Icc 1 (N : ℝ), 1 ≤ t ∧ t ≤ A := fun t ht => ⟨ht.1, ht.2.trans hNA⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hBv : 0 ≤ Bv :=
    (h.pos 1 le_rfl (hN1.trans hNA)).le.trans (hVb 1 ⟨le_rfl, hN1⟩)
  set M := max Mg (Kg + 2 * Kg * K + Mg * K) with hM
  have hM0 : 0 ≤ M := (le_max_of_le_left hMg)
  refine window_midpoint_sum (f := fun t => g t * V t) (f' := fun t => g1 t * V t + g t * w1 t)
    (f'' := fun t => g2 t * V t + g1 t * w1 t + (g1 t * w1 t + g t * w2 t)) hN (by positivity) ?_ ?_ ?_
  · intro t ht
    exact (hg t ht).mul (h.d0 t (hmem t ht).1 (hmem t ht).2)
  · intro t ht
    exact ((hg1 t ht).mul (h.d0 t (hmem t ht).1 (hmem t ht).2)).add
      ((hg t ht).mul (h.d1 t (hmem t ht).1 (hmem t ht).2))
  · intro t ht
    obtain ⟨h1, h2⟩ := hmem t ht
    have ht0 : 0 < t := by linarith
    have hVp := h.pos t h1 h2
    have hb1 := h.b1 t h1 h2
    have hb2 := h.b2 t h1 h2
    constructor
    · rw [abs_mul, abs_of_pos hVp]
      calc |g t| * V t ≤ Mg * Bv := mul_le_mul (hgb t ht) (hVb t ht) hVp.le hMg
        _ ≤ M * Bv := mul_le_mul_of_nonneg_right (le_max_left _ _) hBv
    · have e1 : |g2 t * V t| ≤ Kg * Bv / t ^ 2 := by
        rw [abs_mul, abs_of_pos hVp]
        calc |g2 t| * V t ≤ Kg / t ^ 2 * Bv := mul_le_mul (hg2b t ht) (hVb t ht) hVp.le (by positivity)
          _ = _ := by ring
      have e2 : |g1 t * w1 t| ≤ Kg * K * Bv / t ^ 2 := by
        rw [abs_mul]
        calc |g1 t| * |w1 t| ≤ Kg / t * (K * Bv / t) := by
              refine mul_le_mul (hg1b t ht) ?_ (abs_nonneg _) (by positivity)
              exact hb1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hVb t ht) hK) ht0.le)
          _ = _ := by ring
      have e3 : |g t * w2 t| ≤ Mg * K * Bv / t ^ 2 := by
        rw [abs_mul]
        calc |g t| * |w2 t| ≤ Mg * (K * Bv / t ^ 2) := by
              refine mul_le_mul (hgb t ht) ?_ (abs_nonneg _) hMg
              exact hb2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hVb t ht) hK) (by positivity))
          _ = _ := by ring
      calc |g2 t * V t + g1 t * w1 t + (g1 t * w1 t + g t * w2 t)|
          ≤ |g2 t * V t| + |g1 t * w1 t| + (|g1 t * w1 t| + |g t * w2 t|) :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        _ ≤ Kg * Bv / t ^ 2 + Kg * K * Bv / t ^ 2 + (Kg * K * Bv / t ^ 2 + Mg * K * Bv / t ^ 2) := by
            gcongr
        _ = (Kg + 2 * Kg * K + Mg * K) * Bv / t ^ 2 := by ring
        _ ≤ M * Bv / t ^ 2 := by
            gcongr
            exact le_max_right _ _

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidCore.mid_prod_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_prod_core

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidCore
