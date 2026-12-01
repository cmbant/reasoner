module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FIVE-U assembly A4: Euler's product at a shifted argument

For real `ς ∉ ℤ` and `W ≥ 0`:
`(1 + W/ς²) ∏_{j=1}^{M} (1 + W/(ς+j)²)(1 + W/(ς-j)²) → (sin²(πς) + sinh²(π√W)) / sin²(πς)`  (`M → ∞`; `euler_shift_tendsto`).
This is the product over `m ∈ ℤ` of `1 + W/(m+ς)²` in the symmetric order (the pairing `m ↔ -m` of the pair sum of `cts:tip-shared`),
the analogue at a point `ς` of the cell of `euler_sinh_bounds` at the node (`UpperE8C5Euler`).
Route: with `z = ς + i w`, `w = √W`, the partial product times `(πς ∏_{j≤M}(1-ς²/j²))²` equals `|πz ∏_{j≤M}(1 - z²/j²)|²`
(`partial_mul_sq`), and both Euler products converge (`Real/Complex.tendsto_euler_sin_prod`), with `|sin πz|² = sin²πς + sinh²πw`.
Class: proved.
-/

@[expose] public section

open Filter Topology Finset Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler

/-- The symmetric partial product `(1 + W/ς²) ∏_{j=1}^M (1 + W/(ς+j)²)(1 + W/(ς-j)²)`. -/
noncomputable def pairProd (ς W : ℝ) (M : ℕ) : ℝ :=
  (1 + W / ς ^ 2) * ∏ j ∈ range M, ((1 + W / (ς + ((j : ℝ) + 1)) ^ 2) * (1 + W / (ς - ((j : ℝ) + 1)) ^ 2))

/-- Real Euler partial product. -/
noncomputable def sinProd (ς : ℝ) (M : ℕ) : ℝ := π * ς * ∏ j ∈ range M, (1 - ς ^ 2 / ((j : ℝ) + 1) ^ 2)

/-- Complex Euler partial product at `z = ς + w i`. -/
noncomputable def sinProdC (ς w : ℝ) (M : ℕ) : ℂ :=
  π * ((ς : ℂ) + w * I) * ∏ j ∈ range M, ((1 : ℂ) - ((ς : ℂ) + w * I) ^ 2 / ((j : ℂ) + 1) ^ 2)

lemma norm_sq_factor (ς w j : ℝ) (hj : 0 < j) :
    ‖(1 : ℂ) - ((ς : ℂ) + w * I) ^ 2 / (j : ℂ) ^ 2‖ ^ 2 =
      (((ς + j) ^ 2 + w ^ 2) * ((ς - j) ^ 2 + w ^ 2)) / j ^ 4 := by
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have e : (1 : ℂ) - ((ς : ℂ) + w * I) ^ 2 / (j : ℂ) ^ 2 =
      (((((j - ς : ℝ) : ℂ) + ((-w : ℝ) : ℂ) * I)) * (((j + ς : ℝ) : ℂ) + (w : ℂ) * I)) / (j : ℂ) ^ 2 := by
    push_cast
    field_simp
    ring_nf
  rw [e, norm_div, norm_mul, div_pow, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I,
    Complex.normSq_add_mul_I]
  have : ‖(j : ℂ) ^ 2‖ ^ 2 = j ^ 4 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj]; ring
  rw [this]
  congr 1
  ring

lemma sinProd_ne (ς : ℝ) (hς : ∀ m : ℤ, ς ≠ m) (M : ℕ) : sinProd ς M ≠ 0 := by
  unfold sinProd
  have h0 : ς ≠ 0 := by simpa using hς 0
  refine mul_ne_zero (mul_ne_zero Real.pi_ne_zero h0) (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ς ≠ ((j + 1 : ℤ) : ℝ) := hς _
  have h2 : ς ≠ ((-(j + 1) : ℤ) : ℝ) := hς _
  push_cast at h1 h2
  have : 1 - ς ^ 2 / ((j : ℝ) + 1) ^ 2 = ((j + 1) - ς) * ((j + 1) + ς) / ((j : ℝ) + 1) ^ 2 := by
    field_simp; ring
  rw [this]
  refine div_ne_zero (mul_ne_zero (sub_ne_zero.2 ?_) ?_) (pow_ne_zero _ hj)
  · exact fun h => h1 h.symm
  · intro h; exact h2 (by linarith)

lemma partial_mul_sq {ς w : ℝ} (hς : ∀ m : ℤ, ς ≠ m) (M : ℕ) :
    pairProd ς (w ^ 2) M * sinProd ς M ^ 2 = ‖sinProdC ς w M‖ ^ 2 := by
  have h0 : ς ≠ 0 := by simpa using hς 0
  induction M with
  | zero =>
    simp only [pairProd, sinProd, sinProdC, range_zero, prod_empty, mul_one]
    have hz : ‖(ς : ℂ) + w * I‖ ^ 2 = ς ^ 2 + w ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    have hp : ‖(π : ℂ)‖ ^ 2 = π ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_mul, mul_pow ‖(π : ℂ)‖, hz, hp]
    field_simp
  | succ M ih =>
    have hj : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h1 : ς ≠ ((M + 1 : ℤ) : ℝ) := hς _
    have h2 : ς ≠ ((-(M + 1) : ℤ) : ℝ) := hς _
    push_cast at h1 h2
    have hp : ς + ((M : ℝ) + 1) ≠ 0 := fun h => h2 (by linarith)
    have hm : ς - ((M : ℝ) + 1) ≠ 0 := fun h => h1 (by linarith)
    have hnf := norm_sq_factor ς w ((M : ℝ) + 1) hj
    have e1 : pairProd ς (w ^ 2) (M + 1) = pairProd ς (w ^ 2) M *
        ((1 + w ^ 2 / (ς + ((M : ℝ) + 1)) ^ 2) * (1 + w ^ 2 / (ς - ((M : ℝ) + 1)) ^ 2)) := by
      unfold pairProd; rw [prod_range_succ]; ring
    have e2 : sinProd ς (M + 1) = sinProd ς M * (1 - ς ^ 2 / ((M : ℝ) + 1) ^ 2) := by
      unfold sinProd; rw [prod_range_succ]; ring
    have e3 : sinProdC ς w (M + 1) = sinProdC ς w M *
        ((1 : ℂ) - ((ς : ℂ) + w * I) ^ 2 / (((M : ℝ) + 1 : ℝ) : ℂ) ^ 2) := by
      unfold sinProdC; rw [prod_range_succ]; push_cast; ring
    have key : ((1 + w ^ 2 / (ς + ((M : ℝ) + 1)) ^ 2) * (1 + w ^ 2 / (ς - ((M : ℝ) + 1)) ^ 2)) *
        (1 - ς ^ 2 / ((M : ℝ) + 1) ^ 2) ^ 2 =
        (((ς + ((M : ℝ) + 1)) ^ 2 + w ^ 2) * ((ς - ((M : ℝ) + 1)) ^ 2 + w ^ 2)) / ((M : ℝ) + 1) ^ 4 := by
      field_simp
      ring
    rw [e1, e2, e3, norm_mul, mul_pow ‖sinProdC ς w M‖, ← ih, hnf, ← key]
    ring

lemma sin_norm_sq (ς w : ℝ) :
    ‖Complex.sin (π * ((ς : ℂ) + w * I))‖ ^ 2 = Real.sin (π * ς) ^ 2 + Real.sinh (π * w) ^ 2 := by
  have e : Complex.sin (π * ((ς : ℂ) + w * I)) =
      ((Real.sin (π * ς) * Real.cosh (π * w) : ℝ) : ℂ) + ((Real.cos (π * ς) * Real.sinh (π * w) : ℝ) : ℂ) * I := by
    rw [show (π : ℂ) * ((ς : ℂ) + w * I) = ((π * ς : ℝ) : ℂ) + ((π * w : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sin_add_mul_I]
    push_cast
    ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h1 := Real.cosh_sq (π * w)
  have h2 := Real.sin_sq_add_cos_sq (π * ς)
  nlinarith only [h1, h2]

/-- **Euler's product at a shifted argument.**  For `ς ∉ ℤ`, `W ≥ 0`:
`pairProd ς W M → (sin²(πς) + sinh²(π√W))/sin²(πς)`. -/
theorem euler_shift_tendsto {ς W : ℝ} (hς : ∀ m : ℤ, ς ≠ m) (hW : 0 ≤ W) :
    Tendsto (fun M : ℕ => pairProd ς W M) atTop
      (𝓝 ((Real.sin (π * ς) ^ 2 + Real.sinh (π * Real.sqrt W) ^ 2) / Real.sin (π * ς) ^ 2)) := by
  set w := Real.sqrt W with hw
  have hWw : W = w ^ 2 := (Real.sq_sqrt hW).symm
  have hsin : Real.sin (π * ς) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    exact hς n (by
      have := Real.pi_pos
      field_simp at hn
      linarith [hn])
  have hT1 : Tendsto (fun M : ℕ => sinProd ς M) atTop (𝓝 (Real.sin (π * ς))) :=
    Real.tendsto_euler_sin_prod ς
  have hT2 : Tendsto (fun M : ℕ => sinProdC ς w M) atTop (𝓝 (Complex.sin (π * ((ς : ℂ) + w * I)))) :=
    Complex.tendsto_euler_sin_prod _
  have hN := (hT2.norm.pow 2)
  have hD := (hT1.pow 2)
  have hq := hN.div hD (pow_ne_zero 2 hsin)
  rw [sin_norm_sq] at hq
  refine hq.congr fun M => ?_
  simp only [Pi.div_apply]
  rw [hWw]
  have hne := sinProd_ne ς hς M
  rw [← partial_mul_sq hς M]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler.euler_shift_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_shift_tendsto

/-- The pair form is the product over the symmetric window `m ∈ [-M, M]` of `1 + W/(m+ς)²`. -/
theorem pairProd_eq_icc (ς W : ℝ) (M : ℕ) :
    pairProd ς W M = ∏ m ∈ Finset.Icc (-(M : ℤ)) M, (1 + W / ((m : ℝ) + ς) ^ 2) := by
  induction M with
  | zero => simp [pairProd, add_comm]
  | succ M ih =>
    have hs : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M : ℤ) + 1)) (insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ)) M)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h1 : (-((M : ℤ) + 1)) ∉ insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : ((M : ℤ) + 1) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]; omega
    rw [hs, Finset.prod_insert h1, Finset.prod_insert h2, ← ih]
    unfold pairProd
    rw [prod_range_succ]
    push_cast
    have e1 : -((M : ℝ) + 1) + ς = ς - ((M : ℝ) + 1) := by ring
    have e2 : ((M : ℝ) + 1) + ς = ς + ((M : ℝ) + 1) := by ring
    rw [e1, e2]
    ring

/-- The partial products are nondecreasing for `W ≥ 0`, hence bounded by the limit. -/
theorem pairProd_le_limit {ς W : ℝ} (hς : ∀ m : ℤ, ς ≠ m) (hW : 0 ≤ W) (M : ℕ) :
    pairProd ς W M ≤ (Real.sin (π * ς) ^ 2 + Real.sinh (π * Real.sqrt W) ^ 2) / Real.sin (π * ς) ^ 2 := by
  refine ge_of_tendsto (euler_shift_tendsto hς hW) (eventually_atTop.2 ⟨M, fun n hn => ?_⟩)
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine ih.trans ?_
    unfold pairProd
    rw [prod_range_succ, ← mul_assoc]
    have hP : 0 ≤ (1 + W / ς ^ 2) * ∏ j ∈ range n, ((1 + W / (ς + ((j : ℝ) + 1)) ^ 2) * (1 + W / (ς - ((j : ℝ) + 1)) ^ 2)) := by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)
    have hf : 1 ≤ (1 + W / (ς + ((n : ℝ) + 1)) ^ 2) * (1 + W / (ς - ((n : ℝ) + 1)) ^ 2) := by
      have a0 : 0 ≤ W / (ς + ((n : ℝ) + 1)) ^ 2 := by positivity
      have b0 : 0 ≤ W / (ς - ((n : ℝ) + 1)) ^ 2 := by positivity
      have a : 1 ≤ 1 + W / (ς + ((n : ℝ) + 1)) ^ 2 := by linarith only [a0]
      have b : 1 ≤ 1 + W / (ς - ((n : ℝ) + 1)) ^ 2 := by linarith only [b0]
      nlinarith only [a, b]
    nlinarith only [hP, hf]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler.pairProd_eq_icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairProd_eq_icc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler.pairProd_le_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairProd_le_limit

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler
