module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Gauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# FIVE-U package E8, part 39: Euler's product at imaginary argument (step C5.3)

For `t > 0`: `∏_{j<n} (1 + t²/(j+1)²) → sinh(π t)/(π t)` (`euler_sinh_tendsto`, from `Complex.tendsto_euler_sin_prod` at `z = i t`), and for
`M ≥ 1` the truncated product satisfies
`P_M ≤ sinh(π t)/(π t) ≤ P_M exp(t²/M)` (`euler_sinh_bounds`), i.e. the tail `∑_{m>M} log(1 + t²/m²)` lies in `[0, t²/M]`.
This is the identity that turns the comb sum `∑_m log(1 + W/m²)` into `log(sinh²(π √W)/(π² W))` in `cts:Pin-asymp`.  Class: proved.
-/

@[expose] public section

open Filter Topology Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- Partial Euler products at imaginary argument. -/
noncomputable def eulerP (t : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (1 + t ^ 2 / ((j : ℝ) + 1) ^ 2)

theorem euler_sinh_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => eulerP t n) atTop (𝓝 (Real.sinh (π * t) / (π * t))) := by
  have h := Complex.tendsto_euler_sin_prod (Complex.I * t)
  have hs : Complex.sin (π * (Complex.I * t)) = Complex.I * (Real.sinh (π * t) : ℂ) := by
    rw [show (π : ℂ) * (Complex.I * t) = ((π * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.sin_mul_I,
      Complex.ofReal_sinh]
    ring
  have hf : ∀ n : ℕ, (π : ℂ) * (Complex.I * t) * ∏ j ∈ range n, ((1 : ℂ) - (Complex.I * t) ^ 2 / ((j : ℂ) + 1) ^ 2)
      = Complex.I * ((π * t * eulerP t n : ℝ) : ℂ) := fun n => by
    unfold eulerP
    push_cast
    have : ∀ j : ℕ, (1 : ℂ) - (Complex.I * t) ^ 2 / ((j : ℂ) + 1) ^ 2 = 1 + (t : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2 := fun j => by
      rw [mul_pow, Complex.I_sq]; ring
    simp only [this]
    ring
  simp only [hf, hs] at h
  have h2 := h.const_mul (-Complex.I)
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  have e1 : ∀ n : ℕ, ((fun z : ℂ => z.re) ∘ fun n : ℕ => -Complex.I * (Complex.I * ((π * t * eulerP t n : ℝ) : ℂ))) n
      = π * t * eulerP t n := fun n => by
    simp
  have e2 : (-Complex.I * (Complex.I * (Real.sinh (π * t) : ℂ))).re = Real.sinh (π * t) := by
    rw [show -Complex.I * (Complex.I * (Real.sinh (π * t) : ℂ)) = (Real.sinh (π * t) : ℂ) by
      ring_nf; rw [Complex.I_sq]; ring, Complex.ofReal_re]
  simp only [Function.comp_def, e2] at h3
  have h4 : Tendsto (fun n : ℕ => π * t * eulerP t n) atTop (𝓝 (Real.sinh (π * t))) := by
    refine h3.congr fun n => ?_
    simp
  have hpt : 0 < π * t := by positivity
  have h5 := h4.div_const (π * t)
  refine h5.congr fun n => ?_
  field_simp

lemma eulerP_succ (t : ℝ) (n : ℕ) : eulerP t (n + 1) = eulerP t n * (1 + t ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  unfold eulerP; rw [prod_range_succ]

lemma eulerP_ge_one (t : ℝ) (n : ℕ) : 1 ≤ eulerP t n := by
  induction n with
  | zero => simp [eulerP]
  | succ n ih =>
    rw [eulerP_succ]
    have : 0 ≤ t ^ 2 / ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith only [ih, this]

lemma eulerP_mono (t : ℝ) : Monotone (eulerP t) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [eulerP_succ]
  have h1 := eulerP_ge_one t n
  have : 0 ≤ t ^ 2 / ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith only [h1, this]

/-- **Truncated Euler product.**  For `M ≥ 1`: `P_M ≤ sinh(π t)/(π t) ≤ P_M exp(t²/M)`. -/
theorem euler_sinh_bounds (t : ℝ) (ht : 0 < t) {M : ℕ} (hM : 1 ≤ M) :
    eulerP t M ≤ Real.sinh (π * t) / (π * t) ∧
      Real.sinh (π * t) / (π * t) ≤ eulerP t M * Real.exp (t ^ 2 / M) := by
  have hT := euler_sinh_tendsto t ht
  refine ⟨ge_of_tendsto hT (eventually_atTop.2 ⟨M, fun n hn => eulerP_mono t hn⟩), ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ n : ℕ, M ≤ n → eulerP t n ≤ eulerP t M * Real.exp (t ^ 2 * (1 / M - 1 / n)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [eulerP_succ]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h1 : 1 + t ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ Real.exp (t ^ 2 / ((n : ℝ) + 1) ^ 2) := by
        have := Real.add_one_le_exp (t ^ 2 / ((n : ℝ) + 1) ^ 2)
        linarith
      have hp := eulerP_ge_one t n
      have h2 : t ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ t ^ 2 * (1 / n - 1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [show t ^ 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = t ^ 2 / ((n : ℝ) * ((n : ℝ) + 1)) by
          field_simp; ring]
        apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
        nlinarith only [hn0]
      have hB : 0 ≤ eulerP t M * Real.exp (t ^ 2 * (1 / M - 1 / n)) :=
        mul_nonneg (by linarith only [eulerP_ge_one t M]) (Real.exp_pos _).le
      calc eulerP t n * (1 + t ^ 2 / ((n : ℝ) + 1) ^ 2)
          ≤ (eulerP t M * Real.exp (t ^ 2 * (1 / M - 1 / n))) * Real.exp (t ^ 2 / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul ih h1 (by positivity) hB
        _ ≤ (eulerP t M * Real.exp (t ^ 2 * (1 / M - 1 / n))) * Real.exp (t ^ 2 * (1 / n - 1 / ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hB
        _ = eulerP t M * Real.exp (t ^ 2 * (1 / M - 1 / ((n + 1 : ℕ) : ℝ))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine le_of_tendsto hT (eventually_atTop.2 ⟨M, fun n hn => ?_⟩)
  refine (key n hn).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith only [eulerP_ge_one t M])
  have h6 : t ^ 2 * (1 / (M : ℝ) - 1 / n) = t ^ 2 / M - t ^ 2 * (1 / n) := by ring
  have : 0 ≤ t ^ 2 * (1 / (n : ℝ)) := by positivity
  linarith only [h6, this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.euler_sinh_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_sinh_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
