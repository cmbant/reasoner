module

public import FormalResearch.ModularBootstrap.Crossing.SumRule

/-!
# Joint continuity of the Bessel kernels `kernelK`, `kernelKReduced` in `(α, t)`

Split from `Duality/Primal/DominatedSource` so that `Mixtures/Source` (the measure-backed shift source) can use
it for parametric integrals `∫ K^{(w)}_{a - r}(t) dλ(r)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing

/-- Joint continuity of `(α, t) ↦ kernelKReduced w α t` on `ℝ × ℝ`. -/
lemma continuous_kernelKReduced_prod (w : ℕ) :
    Continuous (fun p : ℝ × ℝ => kernelKReduced w p.1 p.2) := by
  unfold kernelKReduced
  refine continuous_const.mul ?_
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  let R : ℝ := max |p₀.1| |p₀.2| + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max |p₀.1| |p₀.2| := le_trans (abs_nonneg _) (le_max_left _ _)
    linarith only [this]
  let M : ℕ → ℝ := fun k => (4 * π ^ 2 * R * R) ^ k / (k.factorial : ℝ)
  have hM : Summable M := Real.summable_pow_div_factorial _
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hcont_unif : ContinuousOn (fun p : ℝ × ℝ => ∑' k : ℕ, kernelKTerm w p.1 p.2 k) K := by
    refine continuousOn_tsum (fun k => (by unfold kernelKTerm; fun_prop :
        Continuous (fun p : ℝ × ℝ => kernelKTerm w p.1 p.2 k)).continuousOn) hM ?_
    intro k p hp
    unfold kernelKTerm
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hfac2_pos : (0 : ℝ) < ((k + w - 1).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos hfac_pos hfac2_pos)]
    have hfac : (1 : ℝ) ≤ ((k + w - 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hp1 : |p.1| ≤ R := abs_le.mpr hp.1
    have hp2 : |p.2| ≤ R := abs_le.mpr hp.2
    have h1 : |4 * π ^ 2 * p.1 * p.2| ≤ 4 * π ^ 2 * R * R := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ)),
        abs_of_pos (sq_pos_of_pos Real.pi_pos)]
      have hmul : |p.1| * |p.2| ≤ R * R :=
        mul_le_mul hp1 hp2 (abs_nonneg _) hR_pos.le
      nlinarith only [hmul, sq_nonneg π]
    calc |4 * π ^ 2 * p.1 * p.2| ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ))
        ≤ (4 * π ^ 2 * R * R) ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ)) := by
          gcongr
      _ ≤ (4 * π ^ 2 * R * R) ^ k / (k.factorial : ℝ) := by
          refine div_le_div_of_nonneg_left (pow_nonneg (by positivity) k) hfac_pos ?_
          nlinarith only [hfac, hfac_pos]
  have hmem1 : p₀.1 ∈ Ioo (-R) R :=
    ⟨by have := neg_abs_le p₀.1; have := le_max_left |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹- |p₀.1| ≤ p₀.1›],
     by have := le_abs_self p₀.1; have := le_max_left |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹p₀.1 ≤ |p₀.1|›]⟩
  have hmem2 : p₀.2 ∈ Ioo (-R) R :=
    ⟨by have := neg_abs_le p₀.2; have := le_max_right |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹- |p₀.2| ≤ p₀.2›],
     by have := le_abs_self p₀.2; have := le_max_right |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹p₀.2 ≤ |p₀.2|›]⟩
  have hnhds : K ∈ 𝓝 p₀ :=
    mem_of_superset (prod_mem_nhds (Ioo_mem_nhds hmem1.1 hmem1.2) (Ioo_mem_nhds hmem2.1 hmem2.2))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact hcont_unif.continuousAt hnhds

/-- Joint continuity of `(α, t) ↦ kernelK w α t` on `ℝ × ℝ`. -/
lemma continuous_kernelK_prod (w : ℕ) :
    Continuous (fun p : ℝ × ℝ => kernelK w p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => kernelK w p.1 p.2) =
      fun p => p.2 ^ (w - 1) * kernelKReduced w p.1 p.2 := by
    ext p; exact kernelK_eq_pow_mul_reduced w p.1 p.2
  rw [heq]
  exact (continuous_snd.pow _).mul (continuous_kernelKReduced_prod w)

/-- `r ↦ kernelK w (a - r) t` is continuous. -/
lemma continuous_kernelK_shift (w : ℕ) (a t : ℝ) : Continuous fun r : ℝ => kernelK w (a - r) t :=
  (continuous_kernelK_prod w).comp (by fun_prop : Continuous fun r : ℝ => (a - r, t))

/-- `r ↦ kernelKReduced w (a - r) t` is continuous. -/
lemma continuous_kernelKReduced_shift (w : ℕ) (a t : ℝ) :
    Continuous fun r : ℝ => kernelKReduced w (a - r) t :=
  (continuous_kernelKReduced_prod w).comp (by fun_prop : Continuous fun r : ℝ => (a - r, t))


end FormalResearch.ModularBootstrap.Duality
