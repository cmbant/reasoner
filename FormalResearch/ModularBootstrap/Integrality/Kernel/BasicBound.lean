module

public import FormalResearch.ModularBootstrap.Integrality.Kernel.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Absolute convergence and basic bound `int:K-bound` (Lemma INT-5A)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, Lemma INT-5A (`int:poinc`),
equations `int:K-def` and `int:K-bound`, and the first paragraph of *Bounds* (lines 88–91).

Proved here:
1. Pointwise kernel difference estimate: for `|J| ≤ E`, `|J₀| ≤ E' ≤ B`, `c : ℕ+`,
   `|K_{c,E,J}(E') - 1| ≤ min 4 (8 π² B E / c²)` (`abs_poincKernel_sub_one_le`).
2. Elementary `c`-series bounds (no improper integrals):
   - `tsum_inv_sq_tail_le`: `∑_{k ≥ 0} 1 / (k + M + 2)² ≤ 1 / (M + 1)` by telescoping,
   - `tsum_inv_sq_le_two`: `∑_{c ≥ 1} 1 / c² ≤ 2`,
   - `tsum_min_four_div_sq_le`: `∑_{c ≥ 1} min 4 (X / c²) ≤ 4 √X` for `X ≥ 0`.
3. Absolute convergence of the `c`-sum in `int:K-def` (`summable_abs_poincTermSigned`,
   `summable_poincTermSigned`) and continuity of `E ↦ (K η)(E, J)` on `[|J|, ∞)`
   (`continuousOn_poincOpSigned`) for any zero-mass finite signed measure `η = ηp - ηm` supported
   on `[|J₀|, B]`.
4. Headline bound **`int:K-bound`** (`abs_poincOpSigned_le`):
   `|(K (ηp - ηm))(E, J)| ≤ 16 π √(2 B E) · (ηp.real univ + ηm.real univ)`,
   together with corollaries for weighted measures `h · μ` (`abs_poincOpFunc_le`) and two-piece
   measures `h · μ + g · ν` (`abs_poincOpAddFunc_le`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Kernel

/-! ## Pointwise cosine difference bound -/

/-- `|1 - cos x| ≤ min 2 (x² / 2)` for every real `x`. -/
lemma abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ min 2 (x ^ 2 / 2) := by
  have hnn : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
  rw [abs_of_nonneg hnn]
  refine le_min ?_ ?_
  · linarith [Real.neg_one_le_cos x]
  · have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul' (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith

/-- `|cos A · cos D - 1| ≤ min 4 ((A² + D²) / 2)` for every `A, D : ℝ`. -/
lemma abs_cos_mul_cos_sub_one_le (A D : ℝ) :
    |Real.cos A * Real.cos D - 1| ≤ min 4 ((A ^ 2 + D ^ 2) / 2) := by
  have h1 : |Real.cos A * Real.cos D - 1| ≤ |1 - Real.cos A| + |1 - Real.cos D| := by
    have hrew : Real.cos A * Real.cos D - 1 = -(1 - Real.cos A) - Real.cos A * (1 - Real.cos D) := by
      ring
    rw [hrew]
    calc |-(1 - Real.cos A) - Real.cos A * (1 - Real.cos D)|
        ≤ |-(1 - Real.cos A)| + |Real.cos A * (1 - Real.cos D)| := abs_sub _ _
      _ = |1 - Real.cos A| + |Real.cos A| * |1 - Real.cos D| := by rw [abs_neg, abs_mul]
      _ ≤ |1 - Real.cos A| + 1 * |1 - Real.cos D| := by
          gcongr; exact Real.abs_cos_le_one A
      _ = |1 - Real.cos A| + |1 - Real.cos D| := by rw [one_mul]
  have hA := abs_one_sub_cos_le A
  have hD := abs_one_sub_cos_le D
  refine le_min ?_ ?_
  · calc |Real.cos A * Real.cos D - 1|
        ≤ |1 - Real.cos A| + |1 - Real.cos D| := h1
      _ ≤ 2 + 2 := add_le_add (hA.trans (min_le_left _ _)) (hD.trans (min_le_left _ _))
      _ = 4 := by norm_num
  · calc |Real.cos A * Real.cos D - 1|
        ≤ |1 - Real.cos A| + |1 - Real.cos D| := h1
      _ ≤ A ^ 2 / 2 + D ^ 2 / 2 :=
          add_le_add (hA.trans (min_le_right _ _)) (hD.trans (min_le_right _ _))
      _ = (A ^ 2 + D ^ 2) / 2 := by ring

/-- Pointwise bound on `|K_{c,E,J}(E') - 1|` (Lemma INT-5A, *Bounds*):
for `|J| ≤ E`, `|J₀| ≤ E' ≤ B`, and `c : ℕ+`,
`|poincKernel c J0 E J E' - 1| ≤ min 4 (8 π² B E / c²)`. -/
lemma abs_poincKernel_sub_one_le (c : ℕ+) (J0 J : ℤ) {E E' B : ℝ}
    (hEJ : |(J : ℝ)| ≤ E) (hJ0 : |(J0 : ℝ)| ≤ E') (hE'B : E' ≤ B) :
    |poincKernel c J0 E J E' - 1| ≤ min 4 (8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2) := by
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hJ0
  have hEJ_abs := abs_le.mp hEJ
  have hJ0_abs := abs_le.mp hJ0
  have hL_nn : 0 ≤ (E + (J : ℝ)) * (E' + (J0 : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hR_nn : 0 ≤ (E - (J : ℝ)) * (E' - (J0 : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : (poincArgL c J0 E J E' ^ 2 + poincArgR c J0 E J E' ^ 2) / 2 ≤
      8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 := by
    unfold poincArgL poincArgR
    rw [mul_pow, Real.sq_sqrt hL_nn, mul_pow, Real.sq_sqrt hR_nn]
    have hJJ : (J : ℝ) * (J0 : ℝ) ≤ E * B := by
      calc (J : ℝ) * (J0 : ℝ)
          ≤ |(J : ℝ) * (J0 : ℝ)| := le_abs_self _
        _ = |(J : ℝ)| * |(J0 : ℝ)| := abs_mul _ _
        _ ≤ E * B := mul_le_mul hEJ (hJ0.trans hE'B) (abs_nonneg _) hE_nn
    have hEE : E * E' ≤ E * B := mul_le_mul_of_nonneg_left hE'B hE_nn
    have hc_pos : (0 : ℝ) < ((c : ℕ) : ℝ) := by exact_mod_cast c.pos
    have hpi_nn : (0 : ℝ) ≤ 4 * π ^ 2 / ((c : ℕ) : ℝ) ^ 2 := by positivity
    calc ((2 * π / ((c : ℕ) : ℝ)) ^ 2 * ((E + (J : ℝ)) * (E' + (J0 : ℝ))) +
          (2 * π / ((c : ℕ) : ℝ)) ^ 2 * ((E - (J : ℝ)) * (E' - (J0 : ℝ)))) / 2
        = (4 * π ^ 2 / ((c : ℕ) : ℝ) ^ 2) * (E * E' + (J : ℝ) * (J0 : ℝ)) := by ring
      _ ≤ (4 * π ^ 2 / ((c : ℕ) : ℝ) ^ 2) * (2 * (E * B)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpi_nn
      _ = 8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 := by ring
  exact (abs_cos_mul_cos_sub_one_le _ _).trans (min_le_min_left 4 hsq)

/-! ## Elementary `c`-series bounds -/

/-- Telescoping identity: `∑_{k ≥ 0} (1/(k + M + 1) - 1/(k + M + 2)) = 1/(M + 1)`. -/
lemma hasSum_telescoping_inv (M : ℕ) :
    HasSum (fun k : ℕ => 1 / (((k + M + 1 : ℕ) : ℝ)) - 1 / (((k + M + 2 : ℕ) : ℝ)))
      (1 / (((M + 1 : ℕ) : ℝ))) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / (((k + M + 1 : ℕ) : ℝ)) - 1 / (((k + M + 2 : ℕ) : ℝ)) := fun k => by
    have h1 : (0 : ℝ) < (k + M + 1 : ℕ) := by positivity
    have h2 : ((k + M + 1 : ℕ) : ℝ) ≤ ((k + M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + M + 1 ≤ k + M + 2)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 / (((k + M + 1 : ℕ) : ℝ)) - 1 / (((k + M + 2 : ℕ) : ℝ))) =
        1 / (((M + 1 : ℕ) : ℝ)) - 1 / (((N + M + 1 : ℕ) : ℝ)) := by
    intro N
    have h := Finset.sum_range_sub' (fun k : ℕ => 1 / (((k + M + 1 : ℕ) : ℝ))) N
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ => 1 / (((N + M + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + ((M + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div, Nat.cast_add, add_assoc] using h1
  simpa using tendsto_const_nhds.sub htend

/-- Tail inverse-square bound: `∑_{k ≥ 0} 1/(k + M + 2)² ≤ 1/(M + 1)`. -/
lemma tsum_inv_sq_tail_le (M : ℕ) :
    Summable (fun k : ℕ => 1 / (((k + M + 2 : ℕ) : ℝ)) ^ 2) ∧
      ∑' k : ℕ, 1 / (((k + M + 2 : ℕ) : ℝ)) ^ 2 ≤ 1 / (((M + 1 : ℕ) : ℝ)) := by
  have htel := hasSum_telescoping_inv M
  have hle : ∀ k : ℕ, 1 / (((k + M + 2 : ℕ) : ℝ)) ^ 2 ≤
      1 / (((k + M + 1 : ℕ) : ℝ)) - 1 / (((k + M + 2 : ℕ) : ℝ)) := by
    intro k
    have h1 : (0 : ℝ) < (k + M + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (k + M + 2 : ℕ) := by positivity
    have hdiff : 1 / (((k + M + 1 : ℕ) : ℝ)) - 1 / (((k + M + 2 : ℕ) : ℝ)) =
        1 / ((((k + M + 1 : ℕ) : ℝ)) * (((k + M + 2 : ℕ) : ℝ))) := by
      have hcast : (((k + M + 2 : ℕ) : ℝ)) - (((k + M + 1 : ℕ) : ℝ)) = 1 := by
        push_cast; ring
      field_simp
      linarith
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
    have h12 : (((k + M + 1 : ℕ) : ℝ)) ≤ (((k + M + 2 : ℕ) : ℝ)) := by
      exact_mod_cast (by omega : k + M + 1 ≤ k + M + 2)
    nlinarith
  have hs : Summable (fun k : ℕ => 1 / (((k + M + 2 : ℕ) : ℝ)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle htel.summable
  exact ⟨hs, (hs.tsum_le_tsum hle htel.summable).trans_eq htel.tsum_eq⟩

/-- Equivalence `ℕ ≃ ℕ+` given by `n ↦ n + 1`. -/
def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := n.succPNat
  invFun c := (c : ℕ) - 1
  left_inv n := by simp
  right_inv c := by
    apply PNat.eq
    simp only [Nat.succPNat_coe]
    exact Nat.sub_add_cancel c.pos

/-- Elementary Basel upper bound: `∑_{c ≥ 1} (c²)⁻¹ ≤ 2`. -/
theorem tsum_inv_sq_le_two :
    Summable (fun c : ℕ+ => (((c : ℕ) : ℝ) ^ 2)⁻¹) ∧
      ∑' c : ℕ+, (((c : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have htail := tsum_inv_sq_tail_le 0
  have hs_nat : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa [one_div, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail.1
  have hs : Summable (fun c : ℕ+ => (((c : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [← natEquivPNat.summable_iff]
    simpa [natEquivPNat, Function.comp_def] using hs_nat
  refine ⟨hs, ?_⟩
  rw [← natEquivPNat.tsum_eq]
  have heq : (fun n : ℕ => (((natEquivPNat n : ℕ) : ℝ) ^ 2)⁻¹) =
      fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    ext n; simp [natEquivPNat]
  rw [heq, ← hs_nat.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_pow, inv_one]
  have ht2 : ∑' k : ℕ, (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
    simpa [one_div, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail.2
  linarith

/-- Summability of `c ↦ min 4 (X / c²)` over `c : ℕ+`. -/
lemma summable_min_four_div_sq (X : ℝ) (hX : 0 ≤ X) :
    Summable (fun c : ℕ+ => min 4 (X / ((c : ℕ) : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun c => le_min (by norm_num) (by positivity))
    (fun c => by rw [div_eq_mul_inv]; exact min_le_right _ _)
    (tsum_inv_sq_le_two.1.mul_left X)

/-- **Elementary truncated `c`-sum bound** (Lemma INT-5A, *Bounds*, line 88):
for `X ≥ 0`, `∑_{c ≥ 1} min 4 (X / c²) ≤ 4 √X`.
Proved purely algebraically by splitting at `M = ⌊√X / 2⌋` and telescoping the tail. -/
theorem tsum_min_four_div_sq_le {X : ℝ} (hX : 0 ≤ X) :
    ∑' c : ℕ+, min 4 (X / ((c : ℕ) : ℝ) ^ 2) ≤ 4 * Real.sqrt X := by
  set s₀ : ℝ := Real.sqrt X / 2 with hs₀
  have hs₀_nn : 0 ≤ s₀ := by positivity
  set M : ℕ := Nat.floor s₀ with hM
  have hM_le : (M : ℝ) ≤ s₀ := Nat.floor_le hs₀_nn
  have hs₀_lt : s₀ < (M : ℝ) + 1 := Nat.lt_floor_add_one s₀
  have hX_eq : X = 4 * s₀ ^ 2 := by
    rw [hs₀, div_pow, Real.sq_sqrt hX]; ring
  have hs_pnat := summable_min_four_div_sq X hX
  rw [← natEquivPNat.tsum_eq]
  set f : ℕ → ℝ := fun n => min 4 (X / (((n + 1 : ℕ) : ℝ)) ^ 2) with hf
  have hfeq : (fun n : ℕ => min 4 (X / (((natEquivPNat n : ℕ) : ℝ)) ^ 2)) = f := by
    ext n; simp [natEquivPNat, hf]
  rw [hfeq]
  have hs_f : Summable f := by
    rw [← hfeq]
    exact natEquivPNat.summable_iff.mpr hs_pnat
  rw [← hs_f.sum_add_tsum_nat_add (M + 1), Finset.sum_range_succ]
  -- Piece 1: `0 ≤ n < M`, each term ≤ 4.
  have h1 : ∑ n ∈ Finset.range M, f n ≤ 4 * (M : ℝ) := by
    calc ∑ n ∈ Finset.range M, f n
        ≤ ∑ _n ∈ Finset.range M, (4 : ℝ) := Finset.sum_le_sum fun n _ => min_le_left _ _
      _ = 4 * (M : ℝ) := by simp [mul_comm]
  -- Piece 2: `n = M` (`c = M + 1`), bounded by `X / (M + 1)²`.
  have h2 : f M ≤ X / (((M + 1 : ℕ) : ℝ)) ^ 2 := min_le_right _ _
  -- Piece 3: `n = k + M + 1` (`c = k + M + 2`), bounded by `X / (M + 1)`.
  have htail := tsum_inv_sq_tail_le M
  have h3 : ∑' k : ℕ, f (k + (M + 1)) ≤ X / (((M + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ k : ℕ, f (k + (M + 1)) ≤ X * (1 / (((k + M + 2 : ℕ) : ℝ)) ^ 2) := fun k => by
      simp only [hf, mul_one_div]
      have hcast : k + (M + 1) + 1 = k + M + 2 := by omega
      rw [hcast]
      exact min_le_right _ _
    have hs_shift : Summable (fun k : ℕ => f (k + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr hs_f
    calc ∑' k : ℕ, f (k + (M + 1))
        ≤ ∑' k : ℕ, X * (1 / (((k + M + 2 : ℕ) : ℝ)) ^ 2) :=
          hs_shift.tsum_le_tsum hterm (htail.1.mul_left X)
      _ = X * ∑' k : ℕ, 1 / (((k + M + 2 : ℕ) : ℝ)) ^ 2 := tsum_mul_left
      _ ≤ X * (1 / (((M + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left htail.2 hX
      _ = X / (((M + 1 : ℕ) : ℝ)) := by rw [mul_one_div]
  -- Combine via the algebraic identity `4√X - (4M + X/(M+1)² + X/(M+1)) = 4t((2-t)u - t)/u² ≥ 0`.
  set u : ℝ := (M : ℝ) + 1 with hu
  set t : ℝ := u - s₀ with ht
  have hu_ge : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hu_pos : 0 < u := by linarith
  have ht_nn : 0 ≤ t := by linarith
  have ht_le : t ≤ 1 := by linarith
  have hcomb : 4 * (M : ℝ) + X / u ^ 2 + X / u ≤ 4 * Real.sqrt X := by
    have hsqrt : Real.sqrt X = 2 * s₀ := by rw [hs₀]; ring
    rw [hsqrt, hX_eq]
    have hkey : 4 * (2 * s₀) - (4 * (M : ℝ) + 4 * s₀ ^ 2 / u ^ 2 + 4 * s₀ ^ 2 / u) =
        4 * t * ((2 - t) * u - t) / u ^ 2 := by
      have hs0_eq : s₀ = u - t := by linarith
      have hM_eq : (M : ℝ) = u - 1 := by linarith
      rw [hs0_eq, hM_eq]
      field_simp
      ring
    have hnum_nn : 0 ≤ 4 * t * ((2 - t) * u - t) / u ^ 2 := by
      have h2t : 0 ≤ 2 - t := by linarith
      have hinner : 0 ≤ (2 - t) * u - t := by nlinarith
      positivity
    linarith
  have hcast_u : (((M + 1 : ℕ) : ℝ)) = u := by push_cast; rfl
  rw [hcast_u] at h2 h3
  linarith

/-! ## Absolute convergence and `int:K-bound` for `η = ηp - ηm` -/

/-- Zero-mass subtraction: when `ηp.real univ = ηm.real univ`, we may replace `K` by `K - 1`
inside the integral `∫ K dηp - ∫ K dηm`. -/
lemma integral_poincKernel_sub_eq_sub_one (c : ℕ) (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm] (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (E : ℝ) (J : ℤ) :
    (∫ E', poincKernel c J0 E J E' ∂ηp) - (∫ E', poincKernel c J0 E J E' ∂ηm) =
      (∫ E', (poincKernel c J0 E J E' - 1) ∂ηp) - (∫ E', (poincKernel c J0 E J E' - 1) ∂ηm) := by
  rw [integral_sub (poincKernel_integrable c J0 E J ηp) (integrable_const (1 : ℝ)),
    integral_sub (poincKernel_integrable c J0 E J ηm) (integrable_const (1 : ℝ)),
    integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hzero]
  ring

/-- Per-`c` bound for zero-mass `η = ηp - ηm` (Lemma INT-5A, *Bounds*, line 90):
`|poincTermSigned c J0 ηp ηm E J| ≤ 2 · min 4 (8π² B E / c²) · (ηp.real univ + ηm.real univ)`. -/
theorem abs_poincTermSigned_le (c : ℕ+) (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    {B : ℝ} (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    |poincTermSigned c J0 ηp ηm E J| ≤
      2 * min 4 (8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2) *
        (ηp.real Set.univ + ηm.real Set.univ) := by
  unfold poincTermSigned
  rw [integral_poincKernel_sub_eq_sub_one c J0 hzero E J, abs_mul]
  set M : ℝ := min 4 (8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2) with hM
  have hint_bound : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) →
      |∫ E', (poincKernel c J0 E J E' - 1) ∂η| ≤ M * η.real Set.univ := fun η _ hsupp => by
    have hint : Integrable (fun E' => poincKernel c J0 E J E' - 1) η :=
      (poincKernel_integrable c J0 E J η).sub (integrable_const 1)
    calc |∫ E', (poincKernel c J0 E J E' - 1) ∂η|
        ≤ ∫ E', |poincKernel c J0 E J E' - 1| ∂η := abs_integral_le_integral_abs
      _ ≤ ∫ _E', M ∂η := by
          refine integral_mono_ae hint.abs (integrable_const M) ?_
          filter_upwards [hsupp] with E' hE'
          exact abs_poincKernel_sub_one_le c J0 J hEJ hE'.1 hE'.2
      _ = η.real Set.univ * M := by rw [integral_const, smul_eq_mul]
      _ = M * η.real Set.univ := mul_comm _ _
  have hdiff : |(∫ E', (poincKernel c J0 E J E' - 1) ∂ηp) -
      (∫ E', (poincKernel c J0 E J E' - 1) ∂ηm)| ≤
      M * (ηp.real Set.univ + ηm.real Set.univ) := by
    calc |(∫ E', (poincKernel c J0 E J E' - 1) ∂ηp) -
          (∫ E', (poincKernel c J0 E J E' - 1) ∂ηm)|
        ≤ |∫ E', (poincKernel c J0 E J E' - 1) ∂ηp| +
            |∫ E', (poincKernel c J0 E J E' - 1) ∂ηm| := abs_sub _ _
      _ ≤ M * ηp.real Set.univ + M * ηm.real Set.univ :=
          add_le_add (hint_bound ηp hsp) (hint_bound ηm hsm)
      _ = M * (ηp.real Set.univ + ηm.real Set.univ) := by ring
  calc |2 * klooReal c J0 J / ((c : ℕ) : ℝ)| *
        |(∫ E', (poincKernel c J0 E J E' - 1) ∂ηp) -
          (∫ E', (poincKernel c J0 E J E' - 1) ∂ηm)|
      ≤ 2 * (M * (ηp.real Set.univ + ηm.real Set.univ)) :=
        mul_le_mul (abs_two_mul_klooReal_div_le c J0 J) hdiff (abs_nonneg _) (by norm_num)
    _ = 2 * M * (ηp.real Set.univ + ηm.real Set.univ) := by ring

/-- **Absolute convergence of the `c`-series** (Lemma INT-5A, `int:poinc`(2), `int:K-def`):
for a zero-mass finite signed measure `η = ηp - ηm` supported on `[|J₀|, B]` with `B ≥ 0` and
`|J| ≤ E`, the series defining `(K η)(E, J)` converges absolutely. -/
theorem summable_abs_poincTermSigned (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    {B : ℝ} (hB : 0 ≤ B)
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    Summable (fun c : ℕ+ => |poincTermSigned c J0 ηp ηm E J|) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hX : 0 ≤ 8 * π ^ 2 * B * E := by positivity
  have hmaj : Summable (fun c : ℕ+ =>
      2 * (ηp.real Set.univ + ηm.real Set.univ) *
        min 4 (8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2)) :=
    (summable_min_four_div_sq _ hX).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun c => ?_) hmaj
  have h := abs_poincTermSigned_le c J0 hzero hsp hsm hEJ
  linarith

/-- Summability of the `c`-series defining `(K (ηp - ηm))(E, J)`. -/
theorem summable_poincTermSigned (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    {B : ℝ} (hB : 0 ≤ B)
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    Summable (fun c : ℕ+ => poincTermSigned c J0 ηp ηm E J) :=
  Summable.of_abs (summable_abs_poincTermSigned J0 hzero hB hsp hsm hEJ)

/-- **Basic kernel bound `int:K-bound`** (Lemma INT-5A, `int:poinc`(3)):
for a zero-mass finite signed measure `η = ηp - ηm` supported on `[|J₀|, B]` (`B ≥ 0`), and every
`J : ℤ` and `E ≥ |J|`,
`|(K (ηp - ηm))(E, J)| ≤ 16 π √(2 B E) · (ηp.real univ + ηm.real univ)`. -/
theorem abs_poincOpSigned_le (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    {B : ℝ} (hB : 0 ≤ B)
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    |poincOpSigned J0 ηp ηm E J| ≤
      16 * π * Real.sqrt (2 * B * E) * (ηp.real Set.univ + ηm.real Set.univ) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hX : 0 ≤ 8 * π ^ 2 * B * E := by positivity
  have htv_nn : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  have habs := summable_abs_poincTermSigned J0 hzero hB hsp hsm hEJ
  have hmaj_sum := summable_min_four_div_sq (8 * π ^ 2 * B * E) hX
  have hsqrt : Real.sqrt (8 * π ^ 2 * B * E) = 2 * π * Real.sqrt (2 * B * E) := by
    have hrew : 8 * π ^ 2 * B * E = (2 * π) ^ 2 * (2 * B * E) := by ring
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc |poincOpSigned J0 ηp ηm E J|
      = ‖∑' c : ℕ+, poincTermSigned c J0 ηp ηm E J‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' c : ℕ+, ‖poincTermSigned c J0 ηp ηm E J‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using habs)
    _ = ∑' c : ℕ+, |poincTermSigned c J0 ηp ηm E J| := by simp only [Real.norm_eq_abs]
    _ ≤ ∑' c : ℕ+, (2 * (ηp.real Set.univ + ηm.real Set.univ) *
          min 4 (8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2)) := by
        refine habs.tsum_le_tsum (fun c => ?_) (hmaj_sum.mul_left _)
        have h := abs_poincTermSigned_le c J0 hzero hsp hsm hEJ
        linarith
    _ = 2 * (ηp.real Set.univ + ηm.real Set.univ) *
          ∑' c : ℕ+, min 4 (8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2) := tsum_mul_left
    _ ≤ 2 * (ηp.real Set.univ + ηm.real Set.univ) * (4 * Real.sqrt (8 * π ^ 2 * B * E)) :=
        mul_le_mul_of_nonneg_left (tsum_min_four_div_sq_le hX) (by positivity)
    _ = 16 * π * Real.sqrt (2 * B * E) * (ηp.real Set.univ + ηm.real Set.univ) := by
        rw [hsqrt]; ring

/-! ## Continuity on `[|J|, ∞)` (Lemma INT-5A, `int:poinc`(2)) -/

/-- Each `c`-summand `E ↦ poincTermSigned c J0 ηp ηm E J` is continuous on `ℝ`. -/
lemma continuous_poincTermSigned (c : ℕ+) (J0 : ℤ) (ηp ηm : Measure ℝ)
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm] (J : ℤ) :
    Continuous (fun E => poincTermSigned c J0 ηp ηm E J) := by
  have hint_cont : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      Continuous (fun E => ∫ E', poincKernel c J0 E J E' ∂η) := fun η _ => by
    refine continuous_of_dominated
      (bound := fun _ : ℝ => (1 : ℝ))
      (fun E => (poincKernel_measurable c J0 E J).aestronglyMeasurable)
      (fun E => Filter.Eventually.of_forall fun E' => by
        simpa [Real.norm_eq_abs] using poincKernel_abs_le_one c J0 E J E')
      (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun E' =>
        (poincKernel_continuous_joint c J0 J).comp (continuous_id.prodMk continuous_const))
  unfold poincTermSigned
  exact continuous_const.mul ((hint_cont ηp).sub (hint_cont ηm))

/-- **Continuity of the kernel density** (Lemma INT-5A, `int:poinc`(2)):
for a zero-mass finite signed measure `η = ηp - ηm` supported on `[|J₀|, B]` (`B ≥ 0`), the
function `E ↦ (K (ηp - ηm))(E, J)` is continuous on `[|J|, ∞)`. -/
theorem continuousOn_poincOpSigned (J0 : ℤ) {ηp ηm : Measure ℝ}
    [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    {B : ℝ} (hB : 0 ≤ B)
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) (J : ℤ) :
    ContinuousOn (fun E => poincOpSigned J0 ηp ηm E J) (Ici |(J : ℝ)|) := by
  intro E₀ hE₀
  -- Show continuity on `[|J|, E₀ + 1]` by the Weierstrass M-test, then restrict to `[|J|, ∞)`.
  set R : ℝ := E₀ + 1 with hR
  have hR_nn : 0 ≤ R := by linarith [(abs_nonneg (J : ℝ)).trans hE₀]
  have hC_nn : 0 ≤ 2 * (8 * π ^ 2 * B * R) * (ηp.real Set.univ + ηm.real Set.univ) := by
    have htv : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
      add_nonneg measureReal_nonneg measureReal_nonneg
    positivity
  have hcont_sub : Continuous (fun E : Icc |(J : ℝ)| R => poincOpSigned J0 ηp ηm E.1 J) := by
    refine continuous_tsum
      (f := fun (c : ℕ+) (E : Icc |(J : ℝ)| R) => poincTermSigned c J0 ηp ηm E.1 J)
      (u := fun c : ℕ+ =>
        2 * (8 * π ^ 2 * B * R) * (ηp.real Set.univ + ηm.real Set.univ) *
          (((c : ℕ) : ℝ) ^ 2)⁻¹)
      (fun c => (continuous_poincTermSigned c J0 ηp ηm J).comp continuous_subtype_val)
      (tsum_inv_sq_le_two.1.mul_left _)
      (fun c E => ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_poincTermSigned_le c J0 hzero hsp hsm E.2.1
    have hmin : min 4 (8 * π ^ 2 * B * E.1 / ((c : ℕ) : ℝ) ^ 2) ≤
        8 * π ^ 2 * B * R * (((c : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine (min_le_right _ _).trans ?_
      rw [div_eq_mul_inv]
      gcongr
      exact E.2.2
    have htv : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
      add_nonneg measureReal_nonneg measureReal_nonneg
    calc |poincTermSigned c J0 ηp ηm E.1 J|
        ≤ 2 * min 4 (8 * π ^ 2 * B * E.1 / ((c : ℕ) : ℝ) ^ 2) *
            (ηp.real Set.univ + ηm.real Set.univ) := h1
      _ ≤ 2 * (8 * π ^ 2 * B * R * (((c : ℕ) : ℝ) ^ 2)⁻¹) *
            (ηp.real Set.univ + ηm.real Set.univ) := by gcongr
      _ = 2 * (8 * π ^ 2 * B * R) * (ηp.real Set.univ + ηm.real Set.univ) *
            (((c : ℕ) : ℝ) ^ 2)⁻¹ := by ring
  have hcontOn_Icc : ContinuousOn (fun E => poincOpSigned J0 ηp ηm E J) (Icc |(J : ℝ)| R) :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hmem : E₀ ∈ Icc |(J : ℝ)| R := ⟨hE₀, by linarith⟩
  have hnhds : Icc |(J : ℝ)| R ∈ 𝓝[Ici |(J : ℝ)|] E₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio R, isOpen_Iio, by simp [hR], ?_⟩
    intro x hx
    exact ⟨hx.2, hx.1.le⟩
  exact (hcontOn_Icc E₀ hmem).mono_left (le_inf (nhdsWithin_le_nhds) (le_principal_iff.mpr hnhds))

/-! ## Corollaries for weighted measures `h · μ` and two-piece measures `h · μ + g · ν` -/

/-- Absolute convergence of the `c`-series for `h · μ` with `∫ h ∂μ = 0`. -/
theorem summable_abs_poincTermFunc (J0 : ℤ) {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hzero : ∫ E', h E' ∂μ = 0) {B : ℝ} (hB : 0 ≤ B)
    (hsupp : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    Summable (fun c : ℕ+ => |poincTermFunc c J0 μ h E J|) := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have hzm : (posPartMeasure μ h).real Set.univ = (negPartMeasure μ h).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
      (by simpa using hh)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1
    linarith
  have heq : (fun c : ℕ+ => |poincTermFunc c J0 μ h E J|) =
      fun c : ℕ+ => |poincTermSigned c J0 (posPartMeasure μ h) (negPartMeasure μ h) E J| := by
    ext c; rw [poincTermFunc_eq_poincTermSigned c J0 hh E J]
  rw [heq]
  exact summable_abs_poincTermSigned J0 hzm hB (ae_posPartMeasure hsupp) (ae_negPartMeasure hsupp)
    hEJ

/-- **`int:K-bound` for a weighted measure `h · μ`** (Lemma INT-5A, `int:poinc`(3)):
for `∫ h ∂μ = 0` and `|J₀| ≤ E' ≤ B` a.e. (`B ≥ 0`),
`|(K (h μ))(E, J)| ≤ 16 π √(2 B E) · ∫ |h| ∂μ`. -/
theorem abs_poincOpFunc_le (J0 : ℤ) {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hzero : ∫ E', h E' ∂μ = 0) {B : ℝ} (hB : 0 ≤ B)
    (hsupp : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    |poincOpFunc J0 μ h E J| ≤ 16 * π * Real.sqrt (2 * B * E) * ∫ E', |h E'| ∂μ := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have hzm : (posPartMeasure μ h).real Set.univ = (negPartMeasure μ h).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
      (by simpa using hh)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1
    linarith
  rw [poincOpFunc_eq_poincOpSigned J0 hh E J, ← tv_posPartMeasure_add_negPartMeasure hh]
  exact abs_poincOpSigned_le J0 hzm hB (ae_posPartMeasure hsupp) (ae_negPartMeasure hsupp) hEJ

private lemma ae_add_measure_of {μ ν : Measure ℝ} {p : ℝ → Prop}
    (hμ : ∀ᵐ x ∂μ, p x) (hν : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂(μ + ν), p x := by
  rw [ae_iff, FunLike.coe_add, Pi.add_apply, ae_iff.mp hμ, ae_iff.mp hν, add_zero]

/-- Absolute convergence of the `c`-series for a two-piece measure `h · μ + g · ν` with
`∫ h ∂μ + ∫ g ∂ν = 0`. -/
theorem summable_abs_poincTermAddFunc (J0 : ℤ) {μ ν : Measure ℝ} {h g : ℝ → ℝ}
    (hh : Integrable h μ) (hg : Integrable g ν)
    (hzero : (∫ E', h E' ∂μ) + (∫ s, g s ∂ν) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hsh : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsg : ∀ᵐ s ∂ν, |(J0 : ℝ)| ≤ s ∧ s ≤ B) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    Summable (fun c : ℕ+ => |poincTermAddFunc c J0 μ h ν g E J|) := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have := isFiniteMeasure_posPartMeasure hg
  have := isFiniteMeasure_negPartMeasure hg
  have hzm : (posPartMeasure μ h + posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h + negPartMeasure ν g).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
      (by simpa using hh)
    have h2 := integral_posPartMeasure_sub_negPartMeasure hg (f := fun _ => 1) measurable_const
      (by simpa using hg)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1 h2
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change (posPartMeasure μ h).real Set.univ + (posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h).real Set.univ + (negPartMeasure ν g).real Set.univ
    linarith
  have hsp : ∀ᵐ E' ∂(posPartMeasure μ h + posPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    ae_add_measure_of (ae_posPartMeasure hsh) (ae_posPartMeasure hsg)
  have hsm : ∀ᵐ E' ∂(negPartMeasure μ h + negPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    ae_add_measure_of (ae_negPartMeasure hsh) (ae_negPartMeasure hsg)
  have heq : (fun c : ℕ+ => |poincTermAddFunc c J0 μ h ν g E J|) =
      fun c : ℕ+ => |poincTermSigned c J0 (posPartMeasure μ h + posPartMeasure ν g)
        (negPartMeasure μ h + negPartMeasure ν g) E J| := by
    ext c; rw [poincTermAddFunc_eq_poincTermSigned c J0 hh hg E J]
  rw [heq]
  exact summable_abs_poincTermSigned J0 hzm hB hsp hsm hEJ

/-- **`int:K-bound` for a two-piece measure `h · μ + g · ν`** (Lemma INT-5A, `int:poinc`(3)):
for `∫ h ∂μ + ∫ g ∂ν = 0` and `|J₀| ≤ E' ≤ B` a.e. under both `μ` and `ν`,
`|(K (h μ + g ν))(E, J)| ≤ 16 π √(2 B E) · (∫ |h| ∂μ + ∫ |g| ∂ν)`. -/
theorem abs_poincOpAddFunc_le (J0 : ℤ) {μ ν : Measure ℝ} {h g : ℝ → ℝ}
    (hh : Integrable h μ) (hg : Integrable g ν)
    (hzero : (∫ E', h E' ∂μ) + (∫ s, g s ∂ν) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hsh : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsg : ∀ᵐ s ∂ν, |(J0 : ℝ)| ≤ s ∧ s ≤ B) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    |poincOpAddFunc J0 μ h ν g E J| ≤
      16 * π * Real.sqrt (2 * B * E) * ((∫ E', |h E'| ∂μ) + (∫ s, |g s| ∂ν)) := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have := isFiniteMeasure_posPartMeasure hg
  have := isFiniteMeasure_negPartMeasure hg
  have hzm : (posPartMeasure μ h + posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h + negPartMeasure ν g).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
      (by simpa using hh)
    have h2 := integral_posPartMeasure_sub_negPartMeasure hg (f := fun _ => 1) measurable_const
      (by simpa using hg)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1 h2
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change (posPartMeasure μ h).real Set.univ + (posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h).real Set.univ + (negPartMeasure ν g).real Set.univ
    linarith
  have hsp : ∀ᵐ E' ∂(posPartMeasure μ h + posPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    ae_add_measure_of (ae_posPartMeasure hsh) (ae_posPartMeasure hsg)
  have hsm : ∀ᵐ E' ∂(negPartMeasure μ h + negPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    ae_add_measure_of (ae_negPartMeasure hsh) (ae_negPartMeasure hsg)
  have htv : (posPartMeasure μ h + posPartMeasure ν g).real Set.univ +
      (negPartMeasure μ h + negPartMeasure ν g).real Set.univ =
      (∫ E', |h E'| ∂μ) + (∫ s, |g s| ∂ν) := by
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h1 := tv_posPartMeasure_add_negPartMeasure hh
    have h2 := tv_posPartMeasure_add_negPartMeasure hg
    simp only [Measure.real] at h1 h2
    linarith
  rw [poincOpAddFunc_eq_poincOpSigned J0 hh hg E J, ← htv]
  exact abs_poincOpSigned_le J0 hzm hB hsp hsm hEJ

/-- Continuity of `E ↦ (K (h μ))(E, J)` on `[|J|, ∞)` for zero-mass `h · μ`. -/
theorem continuousOn_poincOpFunc (J0 : ℤ) {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hzero : ∫ E', h E' ∂μ = 0) {B : ℝ} (hB : 0 ≤ B)
    (hsupp : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) (J : ℤ) :
    ContinuousOn (fun E => poincOpFunc J0 μ h E J) (Ici |(J : ℝ)|) := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have hzm : (posPartMeasure μ h).real Set.univ = (negPartMeasure μ h).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
      (by simpa using hh)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1
    linarith
  have heq : (fun E => poincOpFunc J0 μ h E J) =
      fun E => poincOpSigned J0 (posPartMeasure μ h) (negPartMeasure μ h) E J := by
    ext E; exact poincOpFunc_eq_poincOpSigned J0 hh E J
  rw [heq]
  exact continuousOn_poincOpSigned J0 hzm hB (ae_posPartMeasure hsupp) (ae_negPartMeasure hsupp) J

/-- Continuity of `E ↦ (K (h μ + g ν))(E, J)` on `[|J|, ∞)` for zero-mass `h · μ + g · ν`. -/
theorem continuousOn_poincOpAddFunc (J0 : ℤ) {μ ν : Measure ℝ} {h g : ℝ → ℝ}
    (hh : Integrable h μ) (hg : Integrable g ν)
    (hzero : (∫ E', h E' ∂μ) + (∫ s, g s ∂ν) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hsh : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsg : ∀ᵐ s ∂ν, |(J0 : ℝ)| ≤ s ∧ s ≤ B) (J : ℤ) :
    ContinuousOn (fun E => poincOpAddFunc J0 μ h ν g E J) (Ici |(J : ℝ)|) := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have := isFiniteMeasure_posPartMeasure hg
  have := isFiniteMeasure_negPartMeasure hg
  have hzm : (posPartMeasure μ h + posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h + negPartMeasure ν g).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
      (by simpa using hh)
    have h2 := integral_posPartMeasure_sub_negPartMeasure hg (f := fun _ => 1) measurable_const
      (by simpa using hg)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1 h2
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change (posPartMeasure μ h).real Set.univ + (posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h).real Set.univ + (negPartMeasure ν g).real Set.univ
    linarith
  have hsp : ∀ᵐ E' ∂(posPartMeasure μ h + posPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    ae_add_measure_of (ae_posPartMeasure hsh) (ae_posPartMeasure hsg)
  have hsm : ∀ᵐ E' ∂(negPartMeasure μ h + negPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    ae_add_measure_of (ae_negPartMeasure hsh) (ae_negPartMeasure hsg)
  have heq : (fun E => poincOpAddFunc J0 μ h ν g E J) =
      fun E => poincOpSigned J0 (posPartMeasure μ h + posPartMeasure ν g)
        (negPartMeasure μ h + negPartMeasure ν g) E J := by
    ext E; exact poincOpAddFunc_eq_poincOpSigned J0 hh hg E J
  rw [heq]
  exact continuousOn_poincOpSigned J0 hzm hB hsp hsm J

/-- Linearity (`add`) of `poincOpAddFunc` for summable `c`-series. -/
theorem poincOpAddFunc_add (J0 : ℤ) {μ ν : Measure ℝ} {h₁ h₂ g₁ g₂ : ℝ → ℝ}
    (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ)
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν)
    {E : ℝ} {J : ℤ}
    (hs₁ : Summable (fun c : ℕ+ => poincTermAddFunc c J0 μ h₁ ν g₁ E J))
    (hs₂ : Summable (fun c : ℕ+ => poincTermAddFunc c J0 μ h₂ ν g₂ E J)) :
    poincOpAddFunc J0 μ (h₁ + h₂) ν (g₁ + g₂) E J =
      poincOpAddFunc J0 μ h₁ ν g₁ E J + poincOpAddFunc J0 μ h₂ ν g₂ E J := by
  unfold poincOpAddFunc
  rw [← hs₁.tsum_add hs₂]
  congr 1; ext c
  unfold poincTermAddFunc
  have hh : (fun E' => poincKernel c J0 E J E' * (h₁ + h₂) E') =
      fun E' => poincKernel c J0 E J E' * h₁ E' + poincKernel c J0 E J E' * h₂ E' := by
    ext E'; simp [Pi.add_apply, mul_add]
  have hg : (fun s => poincKernel c J0 E J s * (g₁ + g₂) s) =
      fun s => poincKernel c J0 E J s * g₁ s + poincKernel c J0 E J s * g₂ s := by
    ext s; simp [Pi.add_apply, mul_add]
  rw [hh, hg,
    integral_add (poincKernel_mul_integrable c J0 E J hh₁) (poincKernel_mul_integrable c J0 E J hh₂),
    integral_add (poincKernel_mul_integrable c J0 E J hg₁) (poincKernel_mul_integrable c J0 E J hg₂)]
  ring

/-- Linearity (`neg`) of `poincOpAddFunc`. -/
theorem poincOpAddFunc_neg (J0 : ℤ) (μ ν : Measure ℝ) (h g : ℝ → ℝ) (E : ℝ) (J : ℤ) :
    poincOpAddFunc J0 μ (-h) ν (-g) E J = -poincOpAddFunc J0 μ h ν g E J := by
  unfold poincOpAddFunc
  rw [← tsum_neg]
  congr 1; ext c
  unfold poincTermAddFunc
  have hh : (fun E' => poincKernel c J0 E J E' * (-h) E') =
      fun E' => -(poincKernel c J0 E J E' * h E') := by
    ext E'; simp [Pi.neg_apply]
  have hg : (fun s => poincKernel c J0 E J s * (-g) s) =
      fun s => -(poincKernel c J0 E J s * g s) := by
    ext s; simp [Pi.neg_apply]
  rw [hh, hg, integral_neg, integral_neg]
  ring

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.tsum_min_four_div_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.tsum_min_four_div_sq_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.summable_abs_poincTermSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.summable_abs_poincTermSigned

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpSigned_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpSigned_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.continuousOn_poincOpSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.continuousOn_poincOpSigned

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpFunc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpFunc_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpAddFunc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.abs_poincOpAddFunc_le

end FormalResearch.ModularBootstrap.Integrality.Kernel
