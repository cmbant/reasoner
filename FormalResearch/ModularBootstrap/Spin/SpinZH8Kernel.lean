module

public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichZeroMean
public import FormalResearch.ModularBootstrap.Spin.SpinAxisTrace

/-!
# SPIN-Z: the chiral kernels of the 8-point difference (`isl:eq-H5`, `spinnotes:L0b`(2))

Paper II, `spinning_integer_liouville.tex`, Lemma L.0b(2), and `spinning_integer_poincare.tex` `isl:F1`.
For `a >= 2`, `N, k in N` and `b in C` let `beta_k(b)` be a square root of `b^2 + k/(2a)` (so
`2 a beta_k^2 = 2 a b^2 + k`) and
`K_N(b,k;s) := cos(4 pi sqrt a beta_k(b) s) - cos(4 pi sqrt a beta_{k+N}(b) s)`.  In Lean the kernel is
`h8K`, written through `chiC 1 A t = cos(4 pi sqrt(A t))` (`A = 2 a b^2 + k`, `t = s^2/2`); the
cosine depends on `beta_k` only through `beta_k^2`, so no branch of the square root is needed.

Results (headline `h8K_norm_le_V1`):
* `cosSqrt_differentiable`, `chiC_differentiable_A`, `h8K_differentiable`: `cosSqrt` and `h8K` are entire in `b`;
  `h8K_continuous`: joint continuity in `(s, b)`;
* `exists_sq_root_im_le`: some square root `w` of `b^2 + Delta` (`Delta >= 0`) has `|Im w| <= |Im b|`
  (`|w|^2 = |b^2 + Delta|` and `Re(w^2) = Re(b^2 + Delta)`, with no branch analysis);
* `h8K_norm_le_strip`: `|K_N(b,k;s)| <= min(2, 4 pi^2 N s^2) e^{2 pi sqrt a |s|}` for `|Im b| <= 1/2`
  (`norm_chiC_sub_le`, the eq:F9 bound);
* `h8K_norm_le_V1`: `|K_N(b,k;s)| <= (4a + 8 pi^2) N V_1(s)` for `|Im b| <= 1/2`, `a >= 2`, `N >= 1`, using the
  lower bound `spinV1_ge_inv_two_a_exp_min_sq` of `V_1`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `cosSqrt` is entire: on each ball the series has the summable majorant `|R|^n/(2n)!`. -/
theorem cosSqrt_differentiable : Differentiable ℂ cosSqrt := by
  intro z0
  set R : ℝ := ‖z0‖ + 1 with hR
  have hdiff : DifferentiableOn ℂ cosSqrt (Metric.ball (0 : ℂ) R) := by
    unfold cosSqrt
    refine differentiableOn_tsum_of_summable_norm
      (F := fun (n : ℕ) (z : ℂ) => (-1 : ℂ) ^ n * z ^ n / ((2 * n).factorial : ℂ))
      (u := fun n : ℕ => |R| ^ n / ((2 * n).factorial : ℝ))
      (summable_pow_div_two_factorial R) (fun n => ?_) Metric.isOpen_ball (fun n z hz => ?_)
    · fun_prop
    · have hz' : ‖z‖ ≤ |R| := by
        have := mem_ball_zero_iff.mp hz
        exact this.le.trans (le_abs_self _)
      have hf : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have : ‖((2 * n).factorial : ℂ)‖ = ((2 * n).factorial : ℝ) := by simp
      rw [this]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity)
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff, hR]; linarith))

/-- The chiral kernel `chiC c A t` is entire in `A` (with `t` fixed). -/
theorem chiC_differentiable_A (c : ℝ) (t : ℂ) : Differentiable ℂ fun A : ℂ => chiC c A t := by
  have : (fun A : ℂ => chiC c A t) = fun A : ℂ => cosSqrt (((4 * π / c : ℝ) : ℂ) ^ 2 * A * t) :=
    funext fun A => chiC_eq_cosSqrt c A t
  rw [this]
  exact cosSqrt_differentiable.comp (by fun_prop)

/-- Some square root `w` of `b^2 + Delta` (`Delta >= 0`) satisfies `|Im w| <= |Im b|`. -/
lemma exists_sq_root_im_le (b : ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ w : ℂ, w ^ 2 = b ^ 2 + (Δ : ℂ) ∧ |w.im| ≤ |b.im| := by
  set z : ℂ := b ^ 2 + (Δ : ℂ) with hz
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = z := ⟨z ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow z 2⟩
  refine ⟨w, hw, ?_⟩
  have h1 : ‖w‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hw]
  have h2 : w.re ^ 2 - w.im ^ 2 = z.re := by
    have := congrArg Complex.re hw
    simpa [pow_two] using this
  have h3 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 : ‖z‖ ≤ ‖b‖ ^ 2 + Δ := by
    rw [hz]
    have := norm_add_le (b ^ 2) (Δ : ℂ)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hΔ] at this
    exact this
  have h5 : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h6 : z.re = b.re ^ 2 - b.im ^ 2 + Δ := by
    rw [hz, Complex.add_re, Complex.ofReal_re, pow_two, Complex.mul_re]; ring
  have hsq : w.im ^ 2 ≤ b.im ^ 2 := by
    linarith only [h1, h2, h3, h4, h5, h6]
  exact sq_le_sq.mp hsq

/-- The chiral kernel difference `K_N(b,k;s)`, written through `chiC 1` with `A = 2 a b^2 + k`, `t = s^2/2`. -/
noncomputable def h8K (a : ℝ) (N k : ℕ) (s : ℝ) (b : ℂ) : ℂ :=
  chiC 1 (2 * (a : ℂ) * b ^ 2 + (k : ℂ)) ((s ^ 2 / 2 : ℝ) : ℂ) -
    chiC 1 (2 * (a : ℂ) * b ^ 2 + (k : ℂ) + (N : ℂ)) ((s ^ 2 / 2 : ℝ) : ℂ)

/-- `K_N` depends on `b` only through `b^2` (so it is even, and no branch of `beta_k` is involved). -/
lemma h8K_neg (a : ℝ) (N k : ℕ) (s : ℝ) (b : ℂ) : h8K a N k s (-b) = h8K a N k s b := by
  simp [h8K]

/-- `h8K` is entire in `b`. -/
theorem h8K_differentiable (a : ℝ) (N k : ℕ) (s : ℝ) :
    Differentiable ℂ (fun b => h8K a N k s b) := by
  have hA : Differentiable ℂ fun b : ℂ => 2 * (a : ℂ) * b ^ 2 + (k : ℂ) := by fun_prop
  have hB : Differentiable ℂ fun b : ℂ => 2 * (a : ℂ) * b ^ 2 + (k : ℂ) + (N : ℂ) := by fun_prop
  have h1 : Differentiable ℂ fun b : ℂ =>
      chiC 1 (2 * (a : ℂ) * b ^ 2 + (k : ℂ)) ((s ^ 2 / 2 : ℝ) : ℂ) :=
    (chiC_differentiable_A 1 _).comp hA
  have h2 : Differentiable ℂ fun b : ℂ =>
      chiC 1 (2 * (a : ℂ) * b ^ 2 + (k : ℂ) + (N : ℂ)) ((s ^ 2 / 2 : ℝ) : ℂ) :=
    (chiC_differentiable_A 1 _).comp hB
  exact h1.sub h2

/-- Joint continuity of `(s, b) |-> K_N(b,k;s)`. -/
theorem h8K_continuous (a : ℝ) (N k : ℕ) : Continuous fun q : ℝ × ℂ => h8K a N k q.1 q.2 := by
  have e : ∀ (A : ℂ) (t : ℝ), chiC 1 A ((t : ℝ) : ℂ) =
      cosSqrt (((4 * π / 1 : ℝ) : ℂ) ^ 2 * A * (t : ℂ)) :=
    fun A t => chiC_eq_cosSqrt 1 A t
  have hc1 : Continuous fun q : ℝ × ℂ =>
      chiC 1 (2 * (a : ℂ) * q.2 ^ 2 + (k : ℂ)) ((q.1 ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [e]
    exact continuous_cosSqrt.comp (by fun_prop)
  have hc2 : Continuous fun q : ℝ × ℂ =>
      chiC 1 (2 * (a : ℂ) * q.2 ^ 2 + (k : ℂ) + (N : ℂ)) ((q.1 ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [e]
    exact continuous_cosSqrt.comp (by fun_prop)
  exact hc1.sub hc2

/-- Kernel bound through a root `w` of `beta^2`, with the exponential `e^{4 pi sqrt a |Im w| |s|}`. -/
lemma h8K_norm_le_root {a : ℝ} (ha : 0 < a) {N : ℕ} (s : ℝ) (w : ℂ) :
    ‖chiC 1 (2 * (a : ℂ) * w ^ 2) ((s ^ 2 / 2 : ℝ) : ℂ) -
        chiC 1 (2 * (a : ℂ) * w ^ 2 + (N : ℂ)) ((s ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      min 2 (4 * π ^ 2 * N * s ^ 2) * Real.exp (4 * π * Real.sqrt a * |w.im| * |s|) := by
  have key := norm_chiC_sub_le (a := a) (c := 1) (N := (N : ℝ)) (u := s ^ 2) ha one_pos
    (Nat.cast_nonneg N) (sq_nonneg s) w
  have e1 : ((s ^ 2 : ℝ) : ℂ) / 2 = ((s ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((N : ℝ) : ℂ) = (N : ℂ) := by norm_cast
  rw [e1, e2, Real.sqrt_sq_eq_abs] at key
  simp only [one_pow, div_one] at key
  exact key

/-- Kernel bound on the closed strip, in the form `min(2, 4 pi^2 N s^2) e^{2 pi sqrt a |s|}`. -/
lemma h8K_norm_le_strip {a : ℝ} (ha : 0 < a) (N k : ℕ) (s : ℝ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    ‖h8K a N k s b‖ ≤ min 2 (4 * π ^ 2 * N * s ^ 2) * Real.exp (2 * π * Real.sqrt a * |s|) := by
  obtain ⟨w, hw, hwim⟩ := exists_sq_root_im_le b (Δ := (k : ℝ) / (2 * a)) (by positivity)
  have hA : 2 * (a : ℂ) * w ^ 2 = 2 * (a : ℂ) * b ^ 2 + (k : ℂ) := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [hw]; push_cast; field_simp
  have e : h8K a N k s b = chiC 1 (2 * (a : ℂ) * w ^ 2) ((s ^ 2 / 2 : ℝ) : ℂ) -
      chiC 1 (2 * (a : ℂ) * w ^ 2 + (N : ℂ)) ((s ^ 2 / 2 : ℝ) : ℂ) := by
    unfold h8K; rw [hA]
  rw [e]
  refine (h8K_norm_le_root ha (N := N) s w).trans ?_
  have hE : 4 * π * Real.sqrt a * |w.im| * |s| ≤ 2 * π * Real.sqrt a * |s| := by
    have hw2 : |w.im| ≤ 1 / 2 := hwim.trans hb
    have h := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 4 * π * Real.sqrt a * |s| by positivity)
    linarith only [h]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (le_min (by norm_num) (by positivity))

/-- The elementary inequality `min(2, 4 pi^2 N s^2) <= (2 + 4 pi^2/a) N min(1, sqrt a |s|)^2` for `N >= 1`. -/
lemma min_kernel_le_V1 {a : ℝ} (ha : 2 ≤ a) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    min 2 (4 * π ^ 2 * N * s ^ 2) * Real.exp (2 * π * Real.sqrt a * |s|) ≤
      (4 * a + 8 * π ^ 2) * N * spinV1 a s := by
  have ha0 : 0 < a := by linarith
  have ha' : a ≠ 0 := ha0.ne'
  have hsa : 0 ≤ Real.sqrt a * |s| := by positivity
  have hV := spinV1_ge_inv_two_a_exp_min_sq ha s
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hsa2 : (Real.sqrt a * |s|) ^ 2 = a * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha0.le, sq_abs]
  have hq : 0 ≤ 4 * π ^ 2 / a := div_nonneg (by positivity) ha0.le
  have hcoef : 0 ≤ 2 + 4 * π ^ 2 / a := by linarith
  have hmin : min 2 (4 * π ^ 2 * N * s ^ 2) ≤
      (2 + 4 * π ^ 2 / a) * N * (min 1 (Real.sqrt a * |s|)) ^ 2 := by
    rcases le_total 1 (Real.sqrt a * |s|) with h | h
    · rw [min_eq_left h, one_pow, mul_one]
      calc min 2 (4 * π ^ 2 * N * s ^ 2) ≤ 2 := min_le_left _ _
        _ ≤ 2 + 4 * π ^ 2 / a := by linarith
        _ ≤ (2 + 4 * π ^ 2 / a) * N := le_mul_of_one_le_right hcoef hNr
    · rw [min_eq_right h]
      calc min 2 (4 * π ^ 2 * N * s ^ 2) ≤ 4 * π ^ 2 * N * s ^ 2 := min_le_right _ _
        _ = (4 * π ^ 2 / a) * N * (Real.sqrt a * |s|) ^ 2 := by rw [hsa2]; field_simp
        _ ≤ (2 + 4 * π ^ 2 / a) * N * (Real.sqrt a * |s|) ^ 2 := by
          gcongr
          linarith
  have hE : 0 ≤ Real.exp (2 * π * Real.sqrt a * |s|) := (Real.exp_pos _).le
  have hC0 : 0 ≤ (4 * a + 8 * π ^ 2) * N :=
    mul_nonneg (add_nonneg (by linarith) (by positivity)) hN0
  calc min 2 (4 * π ^ 2 * N * s ^ 2) * Real.exp (2 * π * Real.sqrt a * |s|)
      ≤ (2 + 4 * π ^ 2 / a) * N * (min 1 (Real.sqrt a * |s|)) ^ 2 *
          Real.exp (2 * π * Real.sqrt a * |s|) := mul_le_mul_of_nonneg_right hmin hE
    _ = (4 * a + 8 * π ^ 2) * N *
          ((2 * a)⁻¹ * Real.exp (2 * π * Real.sqrt a * |s|) * (min 1 (Real.sqrt a * |s|)) ^ 2) := by
        field_simp
        ring
    _ ≤ (4 * a + 8 * π ^ 2) * N * spinV1 a s := mul_le_mul_of_nonneg_left hV hC0

/-- **Headline (kernel domination).** For `a >= 2`, `N >= 1`, `k in N` and `|Im b| <= 1/2`:
`|K_N(b,k;s)| <= (4 a + 8 pi^2) N V_1(s)`, with `V_1` the Cardy weight `spinV1`. -/
theorem h8K_norm_le_V1 {a : ℝ} (ha : 2 ≤ a) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (s : ℝ) {b : ℂ}
    (hb : |b.im| ≤ 1 / 2) :
    ‖h8K a N k s b‖ ≤ (4 * a + 8 * π ^ 2) * N * spinV1 a s :=
  (h8K_norm_le_strip (by linarith) N k s hb).trans (min_kernel_le_V1 ha hN s)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h8K_norm_le_V1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.h8K_norm_le_V1

end FormalResearch.ModularBootstrap.Spin.SpinZ
