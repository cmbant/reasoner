module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDensityF11

/-!
# SPIN-Z Part A: the common-shift tail `isl:eq-F20` and the density `rho_{sigma,>=2}`

Paper II, `spinning_integer_poincare.tex`, `isl:I2`(2); `spinning_integer_liouville.tex`,
`spinnotes:L2`(1) (third bullet, `m = 0`).

For `0 <= m < a/2` the `c >= 2` part of the Poincare sum `P[f_vac^{(a)} - f_vac^{(2m)}]` has, for each
`c`, the density `rhoSig a m c` below: the `eq:L4` shape with `j = 0`, `N = 1` (the vacuum
characters `(1 - q)(1 - qbar)`, spin `eps_L - eps_R`), chiral parameters `A_i = -a/2 + eps_i` (this is
`b = i/2`, so `2 a b^2 = -a/2`) and the common shift `s = a/2 - m > 0` of the two vacuum levels.
`rhoSigC a s c` is the same with an arbitrary real shift `s >= 0`
(`rhoSigC_eq_rhoC`: for `s = M` natural it is `rhoC a 1 M c 0 (i/2)`).

Proved (`rhoSigTail_le`, **`isl:eq-F20`**): for `a > 0`, `0 <= m < a/2` (only `0 <= m`, `m <= a/2`
is used), `E > |J|`: the series over `c >= 2` converges absolutely and
`|rho^{(c >= 2)}(E, J)| <= sum_{c >= 2} |rho^{(c)}(E, J)|
  <= 32 pi^2 (pi^2/6 - 1) a E / sqrt(E^2 - J^2) * exp(pi sqrt(2a) (sqrt t_L + sqrt t_R))`,
`t_{L,R} = (E +- J)/2`.  The constant is exactly the paper's.  The case `m = 0` is the bound
`|rho_{sigma,>=2}| <= C a E e^Y/sqrt(E^2 - J^2)` of `spinnotes:L2`(1) with `C = 32 pi^2 (pi^2/6 - 1)`
(`rhoSigma_le`).
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.NumberTheory

/-- Generic four-term bound: signs times Kloosterman sums (`|S| <= c`) times terms bounded by `B`. -/
lemma norm_four_term_le {c B : ℝ} (f : ℕ → ℕ → ℂ) (k : ℕ → ℕ → ℂ)
    (hk : ∀ eL eR, ‖k eL eR‖ ≤ c) (hf : ∀ eL eR, ‖f eL eR‖ ≤ B) (hc : 0 ≤ c) :
    ‖∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2, (-1 : ℂ) ^ (eL + eR) * k eL eR * f eL eR‖
      ≤ 4 * (c * B) := by
  have hterm : ∀ eL eR, ‖(-1 : ℂ) ^ (eL + eR) * k eL eR * f eL eR‖ ≤ c * B := by
    intro eL eR
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (hk _ _) (hf _ _) (norm_nonneg _) hc
  refine (norm_sum_le _ _).trans ?_
  calc ∑ eL ∈ Finset.range 2, ‖∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) * k eL eR * f eL eR‖
      ≤ ∑ eL ∈ Finset.range 2, 2 * (c * B) := by
        refine Finset.sum_le_sum fun eL _ => ?_
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ eR ∈ Finset.range 2, (c * B) :=
              Finset.sum_le_sum fun eR _ => hterm eL eR
          _ = 2 * (c * B) := by simp
    _ = 4 * (c * B) := by simp; ring

/-- The density of the denominator-`c` part of the Poincare sum of the difference of two vacuum
characters whose levels differ by the real shift `s`: the `eq:L4` shape with `j = 0`, `N = 1`,
`b = i/2` (`A_i = -a/2 + eps_i`). -/
noncomputable def rhoSigC (a s : ℝ) (c : ℕ+) (E : ℝ) (J : ℤ) : ℂ :=
  ((2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ) *
    ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
      (-1 : ℂ) ^ (eL + eR) * kloo (c : ℕ) ((eL : ℤ) - eR) J *
        deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) s ((Complex.I : ℂ) / 2) (E + J) (E - J)

/-- `rho_{sigma}^{(c)}` for `P[f_vac^{(a)} - f_vac^{(2m)}]`: common shift `s = a/2 - m`. -/
noncomputable def rhoSig (a m : ℝ) (c : ℕ+) (E : ℝ) (J : ℤ) : ℂ := rhoSigC a (a / 2 - m) c E J

/-- The `c >= 2` density `rho^{(c >= 2)} = sum_{c >= 2} rho^{(c)}`, indexed by `n = c - 2`. -/
noncomputable def rhoSigTail (a m : ℝ) (E : ℝ) (J : ℤ) : ℂ :=
  ∑' n : ℕ, rhoSig a m (n + 1).succPNat E J

/-- For a natural shift `M`, `rhoSigC` is `rhoC` at `N = 1`, `j = 0`, `b = i/2`. -/
lemma rhoSigC_eq_rhoC (a : ℝ) (M : ℕ) (c : ℕ+) (E : ℝ) (J : ℤ) :
    rhoSigC a (M : ℝ) c E J = rhoC a 1 M c 0 ((Complex.I : ℂ) / 2) E J := by
  unfold rhoSigC rhoC deltaC
  simp

/-- Term bound: for `c >= 2`, `s >= 0`, `E >= |J|`,
`|rho^{(c)}| <= 64 pi^2 s E exp(Y) / sqrt(E^2-J^2) * c^{-2}`,
`Y = pi sqrt a (sqrt(E+J) + sqrt(E-J)) = pi sqrt(2a)(sqrt t_L + sqrt t_R)`. -/
lemma norm_rhoSigC_le {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (c : ℕ+) (hc2 : 2 ≤ (c : ℕ))
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    ‖rhoSigC a s c E J‖ ≤
      64 * π ^ 2 * s * E * Real.exp (π * Real.sqrt a * (Real.sqrt (E + J) + Real.sqrt (E - J))) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * (1 / ((c : ℕ) : ℝ) ^ 2) := by
  have h1 := abs_le.mp hEJ
  have hE : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  have hc2' : (2 : ℝ) ≤ (c : ℕ) := by exact_mod_cast hc2
  set Y := π * Real.sqrt a * (Real.sqrt (E + J) + Real.sqrt (E - J)) with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  -- the term bound from `norm_deltaA_le` at `b = i/2`
  have hterm : ∀ eL eR : ℕ,
      ‖deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) s ((Complex.I : ℂ) / 2) (E + J) (E - J)‖ ≤
        8 * π ^ 2 * s * E / ((c : ℕ) : ℝ) ^ 2 * Real.exp Y := by
    intro eL eR
    have h := norm_deltaA_le (c := ((c : ℕ) : ℝ)) (kL := (eL : ℝ)) (kR := (eR : ℝ)) (M := s)
      (uL := E + J) (uR := E - J) ha hc (by positivity) (by positivity) hs (by linarith)
      (by linarith) ((Complex.I : ℂ) / 2)
    have him : |(((Complex.I : ℂ) / 2)).im| = 1 / 2 := by simp
    rw [him] at h
    have e : 4 * π ^ 2 * s * ((E + J) + (E - J)) / ((c : ℕ) : ℝ) ^ 2
        = 8 * π ^ 2 * s * E / ((c : ℕ) : ℝ) ^ 2 := by ring
    rw [e] at h
    refine h.trans (mul_le_mul (min_le_right _ _) ?_ (Real.exp_pos _).le (by positivity))
    refine Real.exp_le_exp.mpr ?_
    have e2 : 4 * π * Real.sqrt a * (1 / 2) * (Real.sqrt (E + J) + Real.sqrt (E - J)) / ((c : ℕ) : ℝ)
        = (2 / ((c : ℕ) : ℝ)) * Y := by rw [hY]; field_simp; ring
    rw [e2]
    have : 2 / ((c : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hc]; exact hc2'
    nlinarith only [this, hY0]
  have hsum := norm_four_term_le (c := ((c : ℕ) : ℝ))
    (B := 8 * π ^ 2 * s * E / ((c : ℕ) : ℝ) ^ 2 * Real.exp Y)
    (fun eL eR => deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) s ((Complex.I : ℂ) / 2) (E + J) (E - J))
    (fun eL eR => kloo (c : ℕ) ((eL : ℤ) - eR) J)
    (fun _ _ => norm_kloo_le _ _ _) hterm hc.le
  unfold rhoSigC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc 2 / ((c : ℝ) * r) * ‖∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) * kloo (c : ℕ) ((eL : ℤ) - eR) J *
          deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) s ((Complex.I : ℂ) / 2) (E + J) (E - J)‖
      ≤ 2 / ((c : ℝ) * r) * (4 * (((c : ℕ) : ℝ) * (8 * π ^ 2 * s * E / ((c : ℕ) : ℝ) ^ 2
          * Real.exp Y))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 64 * π ^ 2 * s * E * Real.exp Y / r * (1 / ((c : ℕ) : ℝ) ^ 2) := by
        rcases hr0.eq_or_lt with h | h
        · rw [← h]; simp
        · field_simp
          ring

/-- **`isl:eq-F20`** (Paper II, `isl:I2`(2)): for `0 <= m <= a/2`, `a > 0`, `E >= |J|` the `c >= 2`
series converges absolutely and
`|rho^{(c >= 2)}| <= sum_{c >= 2} |rho^{(c)}| <= 32 pi^2 (pi^2/6 - 1) a E e^Y / sqrt(E^2 - J^2)`,
`Y = pi sqrt(2a) (sqrt t_L + sqrt t_R)`, `t_{L,R} = (E +- J)/2`. -/
theorem rhoSigTail_le {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hma : m ≤ a / 2) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) :
    Summable (fun n : ℕ => ‖rhoSig a m (n + 1).succPNat E J‖) ∧
      ‖rhoSigTail a m E J‖ ≤ ∑' n : ℕ, ‖rhoSig a m (n + 1).succPNat E J‖ ∧
      ∑' n : ℕ, ‖rhoSig a m (n + 1).succPNat E J‖ ≤
        32 * π ^ 2 * (π ^ 2 / 6 - 1) * a * E *
          Real.exp (π * Real.sqrt (2 * a) * (Real.sqrt ((E + J) / 2) + Real.sqrt ((E - J) / 2))) /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have h1 := abs_le.mp hEJ
  have hE : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hs : 0 ≤ a / 2 - m := by linarith
  set Y := π * Real.sqrt a * (Real.sqrt (E + J) + Real.sqrt (E - J)) with hY
  have hYeq : Y = π * Real.sqrt (2 * a) * (Real.sqrt ((E + J) / 2) + Real.sqrt ((E - J) / 2)) := by
    have e : ∀ x : ℝ, 0 ≤ x → Real.sqrt x = Real.sqrt 2 * Real.sqrt (x / 2) := by
      intro x hx
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    rw [hY, e (E + J) (by linarith), e (E - J) (by linarith), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  set K := 64 * π ^ 2 * (a / 2 - m) * E * Real.exp Y / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hK
  have hterm : ∀ n : ℕ, ‖rhoSig a m (n + 1).succPNat E J‖ ≤ K * (1 / ((n : ℝ) + 2) ^ 2) := by
    intro n
    have := norm_rhoSigC_le ha hs (n + 1).succPNat (by simp) hEJ
    have hc : (((n + 1).succPNat : ℕ) : ℝ) = (n : ℝ) + 2 := by simp; ring
    rw [hc] at this
    exact this
  have hsum : Summable (fun n : ℕ => K * (1 / ((n : ℝ) + 2) ^ 2)) :=
    hasSum_inv_sq_shift_two.summable.mul_left K
  have hsm : Summable (fun n : ℕ => ‖rhoSig a m (n + 1).succPNat E J‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  refine ⟨hsm, norm_tsum_le_tsum_norm hsm, ?_⟩
  have hbound : ∑' n : ℕ, ‖rhoSig a m (n + 1).succPNat E J‖ ≤ K * (π ^ 2 / 6 - 1) := by
    calc _ ≤ ∑' n : ℕ, K * (1 / ((n : ℝ) + 2) ^ 2) := hsm.tsum_le_tsum hterm hsum
      _ = _ := by rw [tsum_mul_left, hasSum_inv_sq_shift_two.tsum_eq]
  refine hbound.trans ?_
  rw [← hYeq, hK]
  have hr := Real.sqrt_nonneg (E ^ 2 - (J : ℝ) ^ 2)
  have hπ : 0 ≤ π ^ 2 / 6 - 1 := by nlinarith [Real.pi_gt_three]
  have hX : 0 ≤ π ^ 2 * (π ^ 2 / 6 - 1) * E * Real.exp Y / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    positivity
  have : 64 * π ^ 2 * (a / 2 - m) * E * Real.exp Y / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
        (π ^ 2 / 6 - 1) =
      (64 * (a / 2 - m)) * (π ^ 2 * (π ^ 2 / 6 - 1) * E * Real.exp Y /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by ring
  rw [this]
  have e2 : 32 * π ^ 2 * (π ^ 2 / 6 - 1) * a * E * Real.exp Y / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)
      = (32 * a) * (π ^ 2 * (π ^ 2 / 6 - 1) * E * Real.exp Y /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by ring
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ hX
  linarith

/-- `spinnotes:L2`(1), third bullet (`m = 0`): `|rho_{sigma,>=2}(E,J)| <= C a E e^Y/sqrt(E^2-J^2)`
with `C = 32 pi^2 (pi^2/6 - 1)`, `rho_{sigma,>=2}` the `c >= 2` density of `P[f_vac^{(a)} - f_vac^{(0)}]`. -/
theorem rhoSigma_le {a : ℝ} (ha : 0 < a) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    ‖rhoSigTail a 0 E J‖ ≤
      32 * π ^ 2 * (π ^ 2 / 6 - 1) * a * E *
        Real.exp (π * Real.sqrt (2 * a) * (Real.sqrt ((E + J) / 2) + Real.sqrt ((E - J) / 2))) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  obtain ⟨_, h2, h3⟩ := rhoSigTail_le ha le_rfl (by linarith) hEJ
  exact h2.trans h3

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSigTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSigTail_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSigma_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSigma_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
