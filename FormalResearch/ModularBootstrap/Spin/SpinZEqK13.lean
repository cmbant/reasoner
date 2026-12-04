module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures
public import FormalResearch.ModularBootstrap.Spin.SpinZWienerExp

/-!
# SPIN-Z: Wiener-algebra bounds `eq:K12` and `eq:K13` for the `P_4` symbol (`spinnotes:K1`(2),(4))

Paper II, `spinning_integer_exact_slope.tex`, Lemma K.1 (`spinnotes:K1`) items (2) and (4):
formulas `eq:K12`, `eq:K13`, and inversion of `M_4(q) = exp(a Δ P_4(q))`.

For `S : P4Data` (`SpinZEnclosures`), the symbol is

`S.P q = S.g1 * q + S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs)^2)`
`        + S.g2 * (q^2 - 2 * S.qs * q) + S.g3 * (q^3 - 3 * S.qs^2 * q)`.

Expanding `w q / (1 - w q) = ∑_{r ≥ 1} w^r q^r` on `{q | ‖S.w * q‖ < 1}` yields the explicit Taylor
coefficients `S.taylorCoeff r` (`S.taylorCoeff 0 = 0`).  Whenever `‖S.w‖ < 1`:
* `S.P` is holomorphic on `Metric.ball 0 (2 / (1 + ‖S.w‖))` (a disc of radius `> 1`), and at every
  `q` with `‖S.w * q‖ < 1`.
* `∑' r, ‖S.taylorCoeff r‖ < ∞`, with explicit majorant
  `‖S.g1‖ + ‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖) + ‖S.w‖ / ‖1 - S.w * S.qs‖^2) + (1 + 2 ‖S.qs‖) ‖S.g2‖ + (1 + 3 ‖S.qs‖^2) ‖S.g3‖`.
* Under `‖S.qs‖ ≤ 1` (which holds whenever `Re F_* ≥ 0` since `q_* = exp(-F_*)`, and also
  automatically implies `S.w * S.qs ≠ 1`), this majorant is `≤ S.W` (`eq:K12`,
  `P4Data.tsum_norm_taylorCoeff_le_W`).  Note that `‖S.qs‖ ≤ 1` is necessary for the `(1 + r) |g_r|`
  terms of `S.W` to bound `|r q_*^{r-1} g_r| + |g_r|`.
* Instantiating `SpinZWienerExp` gives `eq:K13` for both `M_4 = exp((a * Δ) * S.P)` and its
  inverse `M_4^{-1} = exp(-(a * Δ) * S.P)`, together with exact inversion on every bounded
  sequence (`P4Data.multiplier_inversion_P`).
-/

@[expose] public section

open Complex Finset Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The polynomial part of the Taylor coefficients of `S.P` (supported on `r ∈ {1, 2, 3}`). -/
noncomputable def P4Data.polyCoeff (S : P4Data) : ℕ → ℂ
  | 1 => S.g1 - S.A4 * (S.w / (1 - S.w * S.qs) ^ 2) - 2 * S.g2 * S.qs - 3 * S.g3 * S.qs ^ 2
  | 2 => S.g2
  | 3 => S.g3
  | _ => 0

/-- The `r`-th Taylor coefficient of `S.P` at `0` (`eq:K12`). -/
noncomputable def P4Data.taylorCoeff (S : P4Data) : ℕ → ℂ
  | 0 => 0
  | 1 => S.g1 + S.A4 * (S.w - S.w / (1 - S.w * S.qs) ^ 2) - 2 * S.g2 * S.qs - 3 * S.g3 * S.qs ^ 2
  | 2 => S.A4 * S.w ^ 2 + S.g2
  | 3 => S.A4 * S.w ^ 3 + S.g3
  | r + 4 => S.A4 * S.w ^ (r + 4)

/-- Decomposition of `S.taylorCoeff` into the geometric pole series and the cubic polynomial part. -/
lemma P4Data.taylorCoeff_eq_add (S : P4Data) (r : ℕ) :
    S.taylorCoeff r = (if r = 0 then 0 else S.A4 * S.w ^ r) + S.polyCoeff r := by
  match r with
  | 0 => simp [P4Data.taylorCoeff, P4Data.polyCoeff]
  | 1 => simp only [P4Data.taylorCoeff, P4Data.polyCoeff, Nat.one_ne_zero, ↓reduceIte, pow_one]; ring
  | 2 => simp [P4Data.taylorCoeff, P4Data.polyCoeff]
  | 3 => simp [P4Data.taylorCoeff, P4Data.polyCoeff]
  | r + 4 => simp [P4Data.taylorCoeff, P4Data.polyCoeff]

/-- When `‖S.w‖ < 1` and `‖S.qs‖ ≤ 1`, the pole denominator `1 - S.w * S.qs` is nonzero. -/
lemma P4Data.w_mul_qs_ne_one (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1) :
    S.w * S.qs ≠ 1 := by
  intro h
  have h1 : ‖S.w * S.qs‖ < 1 := by
    rw [norm_mul]
    calc ‖S.w‖ * ‖S.qs‖ ≤ ‖S.w‖ * 1 := mul_le_mul_of_nonneg_left hqs (norm_nonneg _)
      _ = ‖S.w‖ := mul_one _
      _ < 1 := hw
  rw [h, norm_one] at h1
  exact lt_irrefl 1 h1

/-- For `p4Data ζ b F`, `‖q_*‖ ≤ 1` whenever `0 ≤ F.re`. -/
lemma norm_p4Data_qs_le_one {ζ b F : ℂ} (hF : 0 ≤ F.re) : ‖(p4Data ζ b F).qs‖ ≤ 1 := by
  simp only [p4Data, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
  linarith

/-- Explicit holomorphy radius `ρ = 2 / (1 + ‖S.w‖) > 1` when `‖S.w‖ < 1`. -/
lemma one_lt_p4_radius {w : ℂ} (hw : ‖w‖ < 1) : (1 : ℝ) < 2 / (1 + ‖w‖) := by
  have hpos : (0 : ℝ) < 1 + ‖w‖ := by linarith [norm_nonneg w]
  rw [lt_div_iff₀ hpos]
  linarith

/-- On `Metric.ball 0 (2 / (1 + ‖S.w‖))`, `‖S.w * q‖ < 1` whenever `‖S.w‖ < 1`. -/
lemma norm_w_mul_lt_one_of_mem_ball {w q : ℂ} (hw : ‖w‖ < 1)
    (hq : q ∈ ball (0 : ℂ) (2 / (1 + ‖w‖))) : ‖w * q‖ < 1 := by
  rw [mem_ball_zero_iff] at hq
  rw [norm_mul]
  have hpos : (0 : ℝ) < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hle : ‖w‖ * (2 / (1 + ‖w‖)) < 1 := by
    rw [mul_div_assoc', div_lt_one hpos]
    linarith
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw0
  · rw [← hw0, zero_mul]; exact one_pos
  · exact (mul_lt_mul_of_pos_left hq hw0).trans hle

/-- `S.P` is complex-differentiable at every `q` with `‖S.w * q‖ < 1`. -/
lemma P4Data.differentiableAt_P (S : P4Data) {q : ℂ} (hq : ‖S.w * q‖ < 1) :
    DifferentiableAt ℂ S.P q := by
  have hden : 1 - S.w * q ≠ 0 := by
    intro h
    have h1 : S.w * q = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hq
    exact lt_irrefl 1 hq
  unfold P4Data.P
  have h1 : DifferentiableAt ℂ (fun z : ℂ => S.g1 * z) q := by fun_prop
  have hfrac : DifferentiableAt ℂ (fun z : ℂ => S.w * z / (1 - S.w * z)) q :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => S.w * z) q).div
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 - S.w * z) q) hden
  have hA : DifferentiableAt ℂ
      (fun z : ℂ => S.A4 * (S.w * z / (1 - S.w * z) - S.w * z / (1 - S.w * S.qs) ^ 2)) q :=
    (differentiableAt_const _).mul
      (hfrac.sub (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => S.w * z / (1 - S.w * S.qs) ^ 2) q))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => S.g2 * (z ^ 2 - 2 * S.qs * z)) q := by fun_prop
  have h3 : DifferentiableAt ℂ (fun z : ℂ => S.g3 * (z ^ 3 - 3 * S.qs ^ 2 * z)) q := by fun_prop
  exact ((h1.add hA).add h2).add h3

/-- `S.P` is holomorphic on the disc `Metric.ball 0 (2 / (1 + ‖S.w‖))` (of radius `> 1`)
whenever `‖S.w‖ < 1`. -/
theorem P4Data.differentiableOn_P (S : P4Data) (hw : ‖S.w‖ < 1) :
    DifferentiableOn ℂ S.P (ball 0 (2 / (1 + ‖S.w‖))) := fun _ hq =>
  (S.differentiableAt_P (norm_w_mul_lt_one_of_mem_ball hw hq)).differentiableWithinAt

/-- Power-series expansion of `S.P` on `{q | ‖S.w * q‖ < 1}` (`eq:K12`). -/
theorem P4Data.hasSum_P (S : P4Data) {q : ℂ} (hq : ‖S.w * q‖ < 1) :
    HasSum (fun r : ℕ => S.taylorCoeff r * q ^ r) (S.P q) := by
  have hgeom0 : HasSum (fun k : ℕ => (S.w * q) ^ k) (1 - S.w * q)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hq
  have hgeom1 : HasSum (fun k : ℕ => S.A4 * (S.w * q) * (S.w * q) ^ k)
      (S.A4 * (S.w * q) * (1 - S.w * q)⁻¹) :=
    hgeom0.mul_left (S.A4 * (S.w * q))
  have hgeom : HasSum (fun r : ℕ => (if r = 0 then (0 : ℂ) else S.A4 * S.w ^ r) * q ^ r)
      (S.A4 * (S.w * q / (1 - S.w * q))) := by
    have hinj : Function.Injective Nat.succ := Nat.succ_injective
    have hsupp : ∀ r : ℕ, r ∉ Set.range Nat.succ →
        (if r = 0 then (0 : ℂ) else S.A4 * S.w ^ r) * q ^ r = 0 := by
      intro r hr
      cases r with
      | zero => simp
      | succ k => exact absurd ⟨k, rfl⟩ hr
    refine (hinj.hasSum_iff hsupp).mp ?_
    convert hgeom1 using 1
    · ext k
      simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, pow_succ, mul_pow]
      ring
    · ring
  have hpoly : HasSum (fun r : ℕ => S.polyCoeff r * q ^ r)
      (S.polyCoeff 1 * q + S.polyCoeff 2 * q ^ 2 + S.polyCoeff 3 * q ^ 3) := by
    have hfin : HasSum (fun r : ℕ => S.polyCoeff r * q ^ r)
        (∑ r ∈ ({1, 2, 3} : Finset ℕ), S.polyCoeff r * q ^ r) := by
      refine hasSum_sum_of_ne_finset_zero fun r hr => ?_
      have h1 : r ≠ 1 := fun h => hr (by simp [h])
      have h2 : r ≠ 2 := fun h => hr (by simp [h])
      have h3 : r ≠ 3 := fun h => hr (by simp [h])
      match r with
      | 0 => simp [P4Data.polyCoeff]
      | 1 => exact absurd rfl h1
      | 2 => exact absurd rfl h2
      | 3 => exact absurd rfl h3
      | k + 4 => simp [P4Data.polyCoeff]
    convert hfin using 1
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  convert hgeom.add hpoly using 1
  · ext r
    rw [S.taylorCoeff_eq_add r, add_mul]
  · simp only [P4Data.P, P4Data.polyCoeff]
    ring

/-- The Taylor coefficients `iteratedDeriv r S.P 0 / r!` coincide with `S.taylorCoeff r`. -/
theorem P4Data.iteratedDeriv_P_div_factorial (S : P4Data) (hw : ‖S.w‖ < 1) (r : ℕ) :
    iteratedDeriv r S.P 0 / r.factorial = S.taylorCoeff r :=
  taylorCoeff0_eq_of_hasSum (zero_lt_one.trans (one_lt_p4_radius hw))
    (fun _ hq => S.hasSum_P (norm_w_mul_lt_one_of_mem_ball hw hq)) r

/-- General `ℓ¹` bound for the Taylor coefficients of `S.P` (valid for every `S.qs` when `‖S.w‖ < 1`). -/
theorem P4Data.summable_and_tsum_norm_taylorCoeff_le (S : P4Data) (hw : ‖S.w‖ < 1) :
    Summable (fun r => ‖S.taylorCoeff r‖) ∧
      ∑' r, ‖S.taylorCoeff r‖ ≤
        ‖S.g1‖ + ‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖) + ‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2) +
          (1 + 2 * ‖S.qs‖) * ‖S.g2‖ + (1 + 3 * ‖S.qs‖ ^ 2) * ‖S.g3‖ := by
  have hgeom0 : HasSum (fun k : ℕ => ‖S.w‖ ^ k) (1 - ‖S.w‖)⁻¹ :=
    hasSum_geometric_of_lt_one (norm_nonneg _) hw
  have hgeom1 : HasSum (fun k : ℕ => ‖S.A4‖ * ‖S.w‖ * ‖S.w‖ ^ k)
      (‖S.A4‖ * ‖S.w‖ * (1 - ‖S.w‖)⁻¹) :=
    hgeom0.mul_left (‖S.A4‖ * ‖S.w‖)
  have hgeom : HasSum (fun r : ℕ => if r = 0 then (0 : ℝ) else ‖S.A4‖ * ‖S.w‖ ^ r)
      (‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖))) := by
    have hinj : Function.Injective Nat.succ := Nat.succ_injective
    have hsupp : ∀ r : ℕ, r ∉ Set.range Nat.succ →
        (if r = 0 then (0 : ℝ) else ‖S.A4‖ * ‖S.w‖ ^ r) = 0 := by
      intro r hr
      cases r with
      | zero => simp
      | succ k => exact absurd ⟨k, rfl⟩ hr
    refine (hinj.hasSum_iff hsupp).mp ?_
    convert hgeom1 using 1
    · ext k
      simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
      ring
    · ring
  have hpoly : HasSum (fun r : ℕ => ‖S.polyCoeff r‖)
      (‖S.polyCoeff 1‖ + ‖S.g2‖ + ‖S.g3‖) := by
    have hfin : HasSum (fun r : ℕ => ‖S.polyCoeff r‖)
        (∑ r ∈ ({1, 2, 3} : Finset ℕ), ‖S.polyCoeff r‖) := by
      refine hasSum_sum_of_ne_finset_zero fun r hr => ?_
      have h1 : r ≠ 1 := fun h => hr (by simp [h])
      have h2 : r ≠ 2 := fun h => hr (by simp [h])
      have h3 : r ≠ 3 := fun h => hr (by simp [h])
      match r with
      | 0 => simp [P4Data.polyCoeff]
      | 1 => exact absurd rfl h1
      | 2 => exact absurd rfl h2
      | 3 => exact absurd rfl h3
      | k + 4 => simp [P4Data.polyCoeff]
    convert hfin using 1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, P4Data.polyCoeff]
    ring
  have hmaj : HasSum
      (fun r : ℕ => (if r = 0 then (0 : ℝ) else ‖S.A4‖ * ‖S.w‖ ^ r) + ‖S.polyCoeff r‖)
      (‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖)) + (‖S.polyCoeff 1‖ + ‖S.g2‖ + ‖S.g3‖)) :=
    hgeom.add hpoly
  have hpt : ∀ r : ℕ, ‖S.taylorCoeff r‖ ≤
      (if r = 0 then (0 : ℝ) else ‖S.A4‖ * ‖S.w‖ ^ r) + ‖S.polyCoeff r‖ := by
    intro r
    rw [S.taylorCoeff_eq_add r]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ le_rfl
    split_ifs <;> simp [norm_pow]
  have hsum : Summable fun r => ‖S.taylorCoeff r‖ :=
    hmaj.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  have hp1 : ‖S.polyCoeff 1‖ ≤
      ‖S.g1‖ + ‖S.A4‖ * (‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2) +
        2 * ‖S.g2‖ * ‖S.qs‖ + 3 * ‖S.g3‖ * ‖S.qs‖ ^ 2 := by
    simp only [P4Data.polyCoeff]
    have h1 := norm_sub_le (S.g1 - S.A4 * (S.w / (1 - S.w * S.qs) ^ 2) - 2 * S.g2 * S.qs)
      (3 * S.g3 * S.qs ^ 2)
    have h2 := norm_sub_le (S.g1 - S.A4 * (S.w / (1 - S.w * S.qs) ^ 2)) (2 * S.g2 * S.qs)
    have h3 := norm_sub_le S.g1 (S.A4 * (S.w / (1 - S.w * S.qs) ^ 2))
    have hnA : ‖S.A4 * (S.w / (1 - S.w * S.qs) ^ 2)‖ =
        ‖S.A4‖ * (‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2) := by
      rw [norm_mul, norm_div, norm_pow]
    have hn2 : ‖(2 : ℂ) * S.g2 * S.qs‖ = 2 * ‖S.g2‖ * ‖S.qs‖ := by
      rw [norm_mul, norm_mul]; simp
    have hn3 : ‖(3 : ℂ) * S.g3 * S.qs ^ 2‖ = 3 * ‖S.g3‖ * ‖S.qs‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]; simp
    linarith
  refine ⟨hsum, ?_⟩
  have hle : ∑' r, ‖S.taylorCoeff r‖ ≤
      ‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖)) + (‖S.polyCoeff 1‖ + ‖S.g2‖ + ‖S.g3‖) := by
    rw [← hmaj.tsum_eq]
    exact hsum.tsum_le_tsum hpt hmaj.summable
  linarith

/-- **`eq:K12`** (`spinnotes:K1`(2)): for `S : P4Data` with `‖S.w‖ < 1` and `‖S.qs‖ ≤ 1`, the
Taylor coefficients of `S.P` at `0` have `ℓ¹` norm at most `S.W`. -/
theorem P4Data.tsum_norm_taylorCoeff_le_W (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1) :
    ∑' r, ‖S.taylorCoeff r‖ ≤ S.W := by
  have h := (S.summable_and_tsum_norm_taylorCoeff_le hw).2
  have hqs2 : ‖S.qs‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg S.qs]
  unfold P4Data.W
  nlinarith [norm_nonneg S.g2, norm_nonneg S.g3]

/-- Summability of the multiplier coefficients of `exp(c * S.P)` for any real `c` when `‖S.w‖ < 1`. -/
theorem P4Data.summable_norm_multCoeff (S : P4Data) (hw : ‖S.w‖ < 1) (c : ℝ) :
    Summable fun n => ‖multCoeff c S.P n‖ :=
  (summable_and_tsum_norm_multCoeff_of_hasSum_wiener c
    (zero_lt_one.trans (one_lt_p4_radius hw)) (S.differentiableOn_P hw)
    (fun _ hq => S.hasSum_P (norm_w_mul_lt_one_of_mem_ball hw hq))
    rfl (S.summable_and_tsum_norm_taylorCoeff_le hw).1 le_rfl).1

/-- **`eq:K13`** (`spinnotes:K1`(2), single-scalar form): for `S : P4Data` with `‖S.w‖ < 1` and
`‖S.qs‖ ≤ 1`, and any real `c`, `∑' n, ‖multCoeff c S.P n‖ ≤ Real.exp (|c| * S.W)`. -/
theorem P4Data.tsum_norm_multCoeff_le_W (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1) (c : ℝ) :
    ∑' n, ‖multCoeff c S.P n‖ ≤ Real.exp (|c| * S.W) :=
  (summable_and_tsum_norm_multCoeff_of_hasSum_wiener c
    (zero_lt_one.trans (one_lt_p4_radius hw)) (S.differentiableOn_P hw)
    (fun _ hq => S.hasSum_P (norm_w_mul_lt_one_of_mem_ball hw hq))
    rfl (S.summable_and_tsum_norm_taylorCoeff_le hw).1
    (S.tsum_norm_taylorCoeff_le_W hw hqs)).2

/-- **`eq:K13`** (`spinnotes:K1`(2), forward `M_4 = exp(a Δ P_4)`): for `S : P4Data` with
`‖S.w‖ < 1` and `‖S.qs‖ ≤ 1`, and any real `a, Δ`,
`∑' n, ‖multCoeff (a * Δ) S.P n‖ ≤ Real.exp (|a * Δ| * S.W)`. -/
theorem P4Data.tsum_norm_multCoeff_mul_le_W (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1)
    (a Δ : ℝ) :
    ∑' n, ‖multCoeff (a * Δ) S.P n‖ ≤ Real.exp (|a * Δ| * S.W) :=
  S.tsum_norm_multCoeff_le_W hw hqs (a * Δ)

/-- **`eq:K13`** (`spinnotes:K1`(2)/(4), inverse `M_4^{-1} = exp(-a Δ P_4)`): for `S : P4Data`
with `‖S.w‖ < 1` and `‖S.qs‖ ≤ 1`, and any real `a, Δ`,
`∑' n, ‖multCoeff (-(a * Δ)) S.P n‖ ≤ Real.exp (|a * Δ| * S.W)`. -/
theorem P4Data.tsum_norm_multCoeff_neg_mul_le_W (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1)
    (a Δ : ℝ) :
    ∑' n, ‖multCoeff (-(a * Δ)) S.P n‖ ≤ Real.exp (|a * Δ| * S.W) := by
  simpa [abs_neg] using S.tsum_norm_multCoeff_le_W hw hqs (-(a * Δ))

/-- **`spinnotes:K1`(4) / `isl:eq-H28` for `P_4`**: for `S : P4Data` with `‖S.w‖ < 1`, any real `c`,
and every bounded sequence `H`, `∑' k, multCoeff (-c) S.P k * ∑' n, multCoeff c S.P n * H (k + n) = H 0`. -/
theorem P4Data.multiplier_inversion_P (S : P4Data) (hw : ‖S.w‖ < 1) (c : ℝ)
    {H : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖H n‖ ≤ B) :
    ∑' k, multCoeff (-c) S.P k * ∑' n, multCoeff c S.P n * H (k + n) = H 0 :=
  multiplier_inversion_exp_ball (zero_lt_one.trans (one_lt_p4_radius hw))
    (S.differentiableOn_P hw) hB
    (S.summable_norm_multCoeff hw (-c))
    (S.summable_norm_multCoeff hw c)

/-- Power-series representation of `exp(c * S.P q)` on `Metric.ball 0 (2 / (1 + ‖S.w‖))`
(in particular on the closed unit disc `‖q‖ ≤ 1`). -/
theorem P4Data.hasSum_multCoeff_P (S : P4Data) (hw : ‖S.w‖ < 1) (c : ℝ) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) (2 / (1 + ‖S.w‖))) :
    HasSum (fun n : ℕ => multCoeff c S.P n * q ^ n) (Complex.exp ((c : ℂ) * S.P q)) :=
  hasSum_multCoeff_ball (zero_lt_one.trans (one_lt_p4_radius hw)) (S.differentiableOn_P hw) hq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.tsum_norm_taylorCoeff_le_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.tsum_norm_taylorCoeff_le_W

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.tsum_norm_multCoeff_mul_le_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.tsum_norm_multCoeff_mul_le_W

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.tsum_norm_multCoeff_neg_mul_le_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.tsum_norm_multCoeff_neg_mul_le_W

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.multiplier_inversion_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.multiplier_inversion_P

end FormalResearch.ModularBootstrap.Spin.SpinZ
