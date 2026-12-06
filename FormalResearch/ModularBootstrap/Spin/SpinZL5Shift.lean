module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZVirasoroD

/-!
# SPIN-Z Part L (L5): the adjoint shift ratio `eq:L27`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.5
(`spinnotes:L5`), part (1), display `eq:L27`.

With `D_a(u) = cosh(2π√(au)) - cosh(2π√((a-2)u))` (`SpinZVirasoroD.Da`), the density of the
measure `dν̃_V = g(t_L) g(t_R) dE` is `g(u) = D_a(2u)/√u` for `u > 0` and `0` for `u ≤ 0`
(`nuTildeG`). Its closed form is `D_a(2u) = 2 sinh(A√u) sinh(B√u)` with
`A = π√2(√a+√(a-2))` and `B = π√2(√a-√(a-2))` (`Da_two_mul`).

Main result: `spinZ_eqL27`, the translation ratio `g(t_L - Δ_L) g(t_R - Δ_R) ≤ a^{-42} g(t_L) g(t_R)`
for `Δ_L = Nε_L + Mη`, `Δ_R = Nε_R + Mη`, `N = 6K`, `M = 3K`, `K = ⌈10 log a⌉`, with `a ≥ 160000`
and constant `C = 1`.

Class: **proved, unconditional** (no named input). Relative to the paper:
* The paper's hypothesis `(t_L', t_R') ∈ Ω_0^Z` is not used. The bound holds for all real
  `t_L', t_R'` with `t_L' + t_R' ≤ 10a + 2(N+M)`, which is stronger.
* The paper's `O(a^{-42})` is proved with the explicit constant `C = 1`.
* Only `Δ_L + Δ_R = 6K(ε_L+ε_R+η) ≥ 6K` is used from the translation structure.

Not in this module: part (2) of `spinnotes:L5` (`eq:L28`, which needs `eq:L14`, `eq:L16`, `eq:L17`
and the shift change of variables) and `spinnotes:L6` (`eq:L29`).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `A_a = π√2(√a + √(a-2))`, the exponent rate of `g` in `eq:L27`. -/
noncomputable def nuTildeA (a : ℝ) : ℝ :=
  π * Real.sqrt 2 * (Real.sqrt a + Real.sqrt (a - 2))

/-- `B_a = π√2(√a - √(a-2))`. -/
noncomputable def nuTildeB (a : ℝ) : ℝ :=
  π * Real.sqrt 2 * (Real.sqrt a - Real.sqrt (a - 2))

/-- The density `g(u) = D_a(2u)/√u` of `dν̃_V = g(t_L) g(t_R) dE` (`spinnotes:L5`), extended by
zero on `u ≤ 0`. -/
noncomputable def nuTildeG (a u : ℝ) : ℝ :=
  if 0 < u then Da a (2 * u) / Real.sqrt u else 0

/-- `K = ⌈10 log a⌉` of `spinnotes:L5` (natural logarithm). -/
noncomputable def nuTildeK (a : ℝ) : ℕ := ⌈10 * Real.log a⌉₊

/-- The translation `Δ = N ε + M η` with `N = 6K`, `M = 3K` (`spinnotes:L5`). -/
noncomputable def nuTildeShift (a : ℝ) (ε η : ℕ) : ℝ :=
  ((6 * nuTildeK a : ℕ) : ℝ) * ε + ((3 * nuTildeK a : ℕ) : ℝ) * η

lemma nuTildeShift_nonneg (a : ℝ) (ε η : ℕ) : 0 ≤ nuTildeShift a ε η := by
  unfold nuTildeShift; positivity

lemma nuTildeA_nonneg {a : ℝ} (_ha : 2 ≤ a) : 0 ≤ nuTildeA a := by
  unfold nuTildeA
  have h1 := Real.sqrt_nonneg a
  have h2 := Real.sqrt_nonneg (a - 2)
  positivity

lemma nuTildeB_nonneg (a : ℝ) : 0 ≤ nuTildeB a := by
  unfold nuTildeB
  have h : Real.sqrt (a - 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
  exact mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg 2)) (by linarith)

lemma nuTildeB_pos {a : ℝ} (ha : 2 ≤ a) : 0 < nuTildeB a := by
  unfold nuTildeB
  have h : Real.sqrt (a - 2) < Real.sqrt a := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))) (by linarith)

lemma cosh_add_sub_cosh_sub (x y : ℝ) :
    Real.cosh (x + y) - Real.cosh (x - y) = 2 * Real.sinh x * Real.sinh y := by
  rw [Real.cosh_add, Real.cosh_sub]; ring

/-- Closed form of `D_a(2u)`: `D_a(2u) = 2 sinh(A√u) sinh(B√u)`. -/
lemma Da_two_mul {a u : ℝ} (ha : 2 ≤ a) :
    Da a (2 * u) =
      2 * Real.sinh (nuTildeA a * Real.sqrt u) * Real.sinh (nuTildeB a * Real.sqrt u) := by
  have ha0 : 0 ≤ a := by linarith
  have h2 : 0 ≤ a - 2 := by linarith
  have e1 : Real.sqrt (a * (2 * u)) = Real.sqrt 2 * Real.sqrt a * Real.sqrt u := by
    rw [Real.sqrt_mul ha0, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
  have e2 : Real.sqrt ((a - 2) * (2 * u)) = Real.sqrt 2 * Real.sqrt (a - 2) * Real.sqrt u := by
    rw [Real.sqrt_mul h2, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
  unfold Da nuTildeA nuTildeB
  rw [e1, e2]
  have hx : 2 * π * (Real.sqrt 2 * Real.sqrt a * Real.sqrt u)
      = π * Real.sqrt 2 * (Real.sqrt a + Real.sqrt (a - 2)) * Real.sqrt u
        + π * Real.sqrt 2 * (Real.sqrt a - Real.sqrt (a - 2)) * Real.sqrt u := by ring
  have hy : 2 * π * (Real.sqrt 2 * Real.sqrt (a - 2) * Real.sqrt u)
      = π * Real.sqrt 2 * (Real.sqrt a + Real.sqrt (a - 2)) * Real.sqrt u
        - π * Real.sqrt 2 * (Real.sqrt a - Real.sqrt (a - 2)) * Real.sqrt u := by ring
  rw [hx, hy, cosh_add_sub_cosh_sub]

lemma hasDerivAt_t_cosh_sub_sinh (t : ℝ) :
    HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t) (t * Real.sinh t) t := by
  have h := ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
  convert h using 1
  ring

/-- `t ↦ t cosh t - sinh t` is nondecreasing on `[0, ∞)`. -/
lemma t_cosh_sub_sinh_monotoneOn :
    MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact (by fun_prop : Continuous fun t : ℝ => t * Real.cosh t - Real.sinh t).continuousOn
  · intro t _
    exact (hasDerivAt_t_cosh_sub_sinh t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : (0:ℝ) < t := ht
    rw [(hasDerivAt_t_cosh_sub_sinh t).deriv]
    exact mul_nonneg ht'.le (Real.sinh_nonneg_iff.2 ht'.le)

/-- `t ↦ sinh t / t` is nondecreasing on `(0, ∞)`. -/
lemma sinh_div_monotoneOn : MonotoneOn (fun t : ℝ => Real.sinh t / t) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact (Real.continuous_sinh.continuousOn).div continuousOn_id
      (fun t ht => (Set.mem_Ioi.1 ht).ne')
  · intro t ht
    rw [interior_Ioi] at ht
    have ht' : (0:ℝ) < t := ht
    exact ((Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id' t) ht'.ne').differentiableAt
      |>.differentiableWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have ht' : (0:ℝ) < t := ht
    rw [((Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id' t) ht'.ne').deriv]
    apply div_nonneg _ (sq_nonneg _)
    have h0 := t_cosh_sub_sinh_monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht'.le) ht'.le
    simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
    have e : Real.cosh t * t - Real.sinh t * 1 = t * Real.cosh t - Real.sinh t := by ring
    show 0 ≤ Real.cosh t * t - Real.sinh t * 1
    rw [e]
    exact h0

/-- Scaled form: `sinh(Bx)/x ≤ sinh(By)/y` for `0 < x ≤ y` and `B > 0`. -/
lemma sinh_scaled_div_le {B x y : ℝ} (hB : 0 < B) (hx : 0 < x) (hxy : x ≤ y) :
    Real.sinh (B * x) / x ≤ Real.sinh (B * y) / y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hm := sinh_div_monotoneOn (show B * x ∈ Set.Ioi (0:ℝ) from mul_pos hB hx)
    (show B * y ∈ Set.Ioi (0:ℝ) from mul_pos hB hy) (mul_le_mul_of_nonneg_left hxy hB.le)
  have hB0 := hB.ne'
  have hx0 := hx.ne'
  have hy0 := hy.ne'
  have hBx : B * x ≠ 0 := mul_ne_zero hB0 hx0
  have hBy : B * y ≠ 0 := mul_ne_zero hB0 hy0
  have e1 : Real.sinh (B * x) / x = B * (Real.sinh (B * x) / (B * x)) := by
    field_simp
  have e2 : Real.sinh (B * y) / y = B * (Real.sinh (B * y) / (B * y)) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hm hB.le

lemma nuTildeG_nonneg {a : ℝ} (ha : 2 ≤ a) (u : ℝ) : 0 ≤ nuTildeG a u := by
  unfold nuTildeG
  split_ifs with hu
  · rw [Da_two_mul ha]
    apply div_nonneg _ (Real.sqrt_nonneg u)
    have hA : 0 ≤ nuTildeA a * Real.sqrt u := mul_nonneg (nuTildeA_nonneg ha) (Real.sqrt_nonneg u)
    have hB : 0 ≤ nuTildeB a * Real.sqrt u := mul_nonneg (nuTildeB_nonneg a) (Real.sqrt_nonneg u)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.2 hA))
      (Real.sinh_nonneg_iff.2 hB)
  · exact le_rfl

/-- `sinh x ≤ e^{x-y} sinh y` for `x ≤ y`. -/
lemma sinh_le_exp_sub_mul_sinh {x y : ℝ} (hxy : x ≤ y) :
    Real.sinh x ≤ Real.exp (x - y) * Real.sinh y := by
  have h1 : Real.sinh y * Real.exp x - Real.sinh x * Real.exp y = Real.sinh (y - x) := by
    rw [Real.sinh_sub, ← Real.cosh_add_sinh x, ← Real.cosh_add_sinh y]; ring
  have h2 : 0 ≤ Real.sinh (y - x) := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hxy)
  have h3 : Real.sinh x * Real.exp y ≤ Real.exp x * Real.sinh y := by
    linarith [mul_comm (Real.sinh y) (Real.exp x)]
  rw [Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos y)]
  exact h3

/-- One-step shift bound for `g`, with the exact exponent `A(√u - √(u-r))`, on `u - r > 0`. -/
lemma nuTildeG_shift_le_mul {a u r : ℝ} (ha : 2 ≤ a) (hu : 0 < u) (hr : 0 ≤ r)
    (hur : 0 < u - r) :
    nuTildeG a (u - r) ≤
      Real.exp (-(nuTildeA a * (Real.sqrt u - Real.sqrt (u - r)))) * nuTildeG a u := by
  have hs' : 0 < Real.sqrt (u - r) := Real.sqrt_pos.2 hur
  have hss : Real.sqrt (u - r) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
  have hA : 0 ≤ nuTildeA a := nuTildeA_nonneg ha
  have hB : 0 < nuTildeB a := nuTildeB_pos ha
  unfold nuTildeG
  rw [ite_eq_left hur, ite_eq_left hu, Da_two_mul ha, Da_two_mul ha]
  have hS : Real.sinh (nuTildeA a * Real.sqrt (u - r))
      ≤ Real.exp (-(nuTildeA a * (Real.sqrt u - Real.sqrt (u - r))))
        * Real.sinh (nuTildeA a * Real.sqrt u) := by
    have h := sinh_le_exp_sub_mul_sinh (x := nuTildeA a * Real.sqrt (u - r))
      (y := nuTildeA a * Real.sqrt u) (mul_le_mul_of_nonneg_left hss hA)
    rw [show nuTildeA a * Real.sqrt (u - r) - nuTildeA a * Real.sqrt u
        = -(nuTildeA a * (Real.sqrt u - Real.sqrt (u - r))) by ring] at h
    exact h
  have hP : Real.sinh (nuTildeB a * Real.sqrt (u - r)) / Real.sqrt (u - r)
      ≤ Real.sinh (nuTildeB a * Real.sqrt u) / Real.sqrt u :=
    sinh_scaled_div_le hB hs' hss
  have hP0 : 0 ≤ Real.sinh (nuTildeB a * Real.sqrt (u - r)) / Real.sqrt (u - r) :=
    div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hB.le (Real.sqrt_nonneg _))) hs'.le
  have hE : 0 ≤ Real.exp (-(nuTildeA a * (Real.sqrt u - Real.sqrt (u - r))))
      * Real.sinh (nuTildeA a * Real.sqrt u) :=
    mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.2 (mul_nonneg hA (Real.sqrt_nonneg _)))
  have key := mul_le_mul hS hP hP0 hE
  calc 2 * Real.sinh (nuTildeA a * Real.sqrt (u - r)) * Real.sinh (nuTildeB a * Real.sqrt (u - r))
        / Real.sqrt (u - r)
      = 2 * (Real.sinh (nuTildeA a * Real.sqrt (u - r))
          * (Real.sinh (nuTildeB a * Real.sqrt (u - r)) / Real.sqrt (u - r))) := by ring
    _ ≤ 2 * ((Real.exp (-(nuTildeA a * (Real.sqrt u - Real.sqrt (u - r))))
          * Real.sinh (nuTildeA a * Real.sqrt u))
          * (Real.sinh (nuTildeB a * Real.sqrt u) / Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left key (by norm_num)
    _ = Real.exp (-(nuTildeA a * (Real.sqrt u - Real.sqrt (u - r))))
          * (2 * Real.sinh (nuTildeA a * Real.sqrt u) * Real.sinh (nuTildeB a * Real.sqrt u)
            / Real.sqrt u) := by ring

/-- The sharp exponent `A r/(2√u)` dominates the square-root gap: `r/(2s) ≤ s - s'` for `s² = u`,
`s'² = u - r`. -/
lemma sqrt_gap_ge {u r : ℝ} (hu : 0 < u) (hur : 0 < u - r) :
    r / (2 * Real.sqrt u) ≤ Real.sqrt u - Real.sqrt (u - r) := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hs2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hs'2 : Real.sqrt (u - r) ^ 2 = u - r := Real.sq_sqrt hur.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt (u - r))]

/-- One-step shift bound for `g` with the rate `A r/(2√u)`. -/
lemma nuTildeG_shift_le {a u r : ℝ} (ha : 2 ≤ a) (hu : 0 < u) (hr : 0 ≤ r) :
    nuTildeG a (u - r) ≤ Real.exp (-(nuTildeA a * r / (2 * Real.sqrt u))) * nuTildeG a u := by
  by_cases hur : 0 < u - r
  · refine le_trans (nuTildeG_shift_le_mul ha hu hr hur) ?_
    apply mul_le_mul_of_nonneg_right _ (nuTildeG_nonneg ha u)
    apply Real.exp_le_exp.2
    rw [mul_div_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (sqrt_gap_ge hu hur) (nuTildeA_nonneg ha))
  · have h0 : nuTildeG a (u - r) = 0 := by
      unfold nuTildeG; exact ite_eq_right hur
    rw [h0]
    exact mul_nonneg (Real.exp_pos _).le (nuTildeG_nonneg ha u)

/-- Product of two one-step shifts, with the rate `A(ΔL+ΔR)/(2√T)` for `t_L + t_R ≤ T`. -/
lemma nuTildeG_product_le {a tL tR ΔL ΔR T : ℝ} (ha : 2 ≤ a) (hL : 0 < tL) (hR : 0 < tR)
    (hΔL : 0 ≤ ΔL) (hΔR : 0 ≤ ΔR) (hT : tL + tR ≤ T) :
    nuTildeG a (tL - ΔL) * nuTildeG a (tR - ΔR) ≤
      Real.exp (-(nuTildeA a * (ΔL + ΔR) / (2 * Real.sqrt T))) * (nuTildeG a tL * nuTildeG a tR) := by
  have h1 := nuTildeG_shift_le ha hL hΔL
  have h2 := nuTildeG_shift_le ha hR hΔR
  have hGL := nuTildeG_nonneg ha tL
  have hGR := nuTildeG_nonneg ha tR
  have hG2 := nuTildeG_nonneg ha (tR - ΔR)
  have hm := mul_le_mul h1 h2 hG2 (mul_nonneg (Real.exp_pos _).le hGL)
  have hsL : Real.sqrt tL ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
  have hsR : Real.sqrt tR ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
  have hAn := nuTildeA_nonneg ha
  have hsLpos : 0 < Real.sqrt tL := Real.sqrt_pos.2 hL
  have hsRpos : 0 < Real.sqrt tR := Real.sqrt_pos.2 hR
  have bL : nuTildeA a * ΔL / (2 * Real.sqrt T) ≤ nuTildeA a * ΔL / (2 * Real.sqrt tL) :=
    div_le_div_of_nonneg_left (mul_nonneg hAn hΔL) (by positivity) (by linarith)
  have bR : nuTildeA a * ΔR / (2 * Real.sqrt T) ≤ nuTildeA a * ΔR / (2 * Real.sqrt tR) :=
    div_le_div_of_nonneg_left (mul_nonneg hAn hΔR) (by positivity) (by linarith)
  have hsum : nuTildeA a * (ΔL + ΔR) / (2 * Real.sqrt T)
      = nuTildeA a * ΔL / (2 * Real.sqrt T) + nuTildeA a * ΔR / (2 * Real.sqrt T) := by ring
  have hexp : -(nuTildeA a * ΔL / (2 * Real.sqrt tL)) + -(nuTildeA a * ΔR / (2 * Real.sqrt tR))
      ≤ -(nuTildeA a * (ΔL + ΔR) / (2 * Real.sqrt T)) := by
    rw [hsum]; linarith
  calc nuTildeG a (tL - ΔL) * nuTildeG a (tR - ΔR)
      ≤ (Real.exp (-(nuTildeA a * ΔL / (2 * Real.sqrt tL))) * nuTildeG a tL)
          * (Real.exp (-(nuTildeA a * ΔR / (2 * Real.sqrt tR))) * nuTildeG a tR) := hm
    _ = (Real.exp (-(nuTildeA a * ΔL / (2 * Real.sqrt tL)))
          * Real.exp (-(nuTildeA a * ΔR / (2 * Real.sqrt tR)))) * (nuTildeG a tL * nuTildeG a tR) := by
        ring
    _ = Real.exp (-(nuTildeA a * ΔL / (2 * Real.sqrt tL))
          + -(nuTildeA a * ΔR / (2 * Real.sqrt tR))) * (nuTildeG a tL * nuTildeG a tR) := by
        rw [Real.exp_add]
    _ ≤ Real.exp (-(nuTildeA a * (ΔL + ΔR) / (2 * Real.sqrt T)))
          * (nuTildeG a tL * nuTildeG a tR) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) (mul_nonneg hGL hGR)

lemma nuTildeK_bounds {a : ℝ} (ha : 1 ≤ a) :
    10 * Real.log a ≤ (nuTildeK a : ℝ) ∧ (nuTildeK a : ℝ) < 10 * Real.log a + 1 := by
  have h0 : 0 ≤ 10 * Real.log a := by
    have := Real.log_nonneg ha; linarith
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one h0⟩

lemma log_le_two_sqrt {a : ℝ} (ha : 0 < a) : Real.log a ≤ 2 * Real.sqrt a := by
  have h1 : Real.log (Real.sqrt a) = Real.log a / 2 := Real.log_sqrt ha.le
  have h2 : Real.log (Real.sqrt a) ≤ Real.sqrt a - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ha)
  linarith

/-- **`eq:L27`** (`spinnotes:L5`(1), adjoint shift ratio). For `a ≥ 160000`, all `ε_L, ε_R, η ∈ {0,1}`
not all zero, and real `t_L, t_R` with `t_L + t_R ≤ 10a + 2(N+M)` (`N = 6K`, `M = 3K`,
`K = ⌈10 log a⌉`):
`g(t_L - Δ_L) g(t_R - Δ_R) ≤ C a^{-42} g(t_L) g(t_R)` with `C = 1`, `Δ_L = Nε_L + Mη`,
`Δ_R = Nε_R + Mη`, `g = nuTildeG`. No integrality of `(t_L, t_R)` is used. -/
theorem spinZ_eqL27 :
    ∃ a₀ C : ℝ, 0 < C ∧ ∀ a : ℝ, a₀ ≤ a → ∀ εL εR η : ℕ, εL ≤ 1 → εR ≤ 1 → η ≤ 1 →
      (εL, εR, η) ≠ (0, 0, 0) → ∀ tL tR : ℝ,
      tL + tR ≤ 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ) →
      nuTildeG a (tL - nuTildeShift a εL η) * nuTildeG a (tR - nuTildeShift a εR η)
        ≤ C * (a ^ 42)⁻¹ * (nuTildeG a tL * nuTildeG a tR) := by
  refine ⟨160000, 1, one_pos, ?_⟩
  intro a ha εL εR η _hεL _hεR _hη hne tL tR hT
  have hapos : (0:ℝ) < a := by linarith
  have ha2 : (2:ℝ) ≤ a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  obtain ⟨hK1, hK2⟩ := nuTildeK_bounds ha1
  have hlog := log_le_two_sqrt hapos
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt hapos.le
  have hs0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hs400 : 400 ≤ Real.sqrt a := by nlinarith
  -- K ≤ a/3
  have hKa : (nuTildeK a : ℝ) ≤ a / 3 := by nlinarith
  -- the bound T = 10a + 18K ≤ 16a
  have hTle : 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ) ≤ 16 * a := by
    push_cast; linarith
  have hTpos : 0 < 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ) := by positivity
  rcases le_or_gt tL 0 with hL | hL
  · have h0 : nuTildeG a tL = 0 := by
      unfold nuTildeG; exact ite_eq_right (not_lt.2 hL)
    have h1 : nuTildeG a (tL - nuTildeShift a εL η) = 0 := by
      unfold nuTildeG
      exact ite_eq_right (not_lt.2 (by linarith [nuTildeShift_nonneg a εL η]))
    rw [h0, h1]; simp
  rcases le_or_gt tR 0 with hR | hR
  · have h0 : nuTildeG a tR = 0 := by
      unfold nuTildeG; exact ite_eq_right (not_lt.2 hR)
    have h1 : nuTildeG a (tR - nuTildeShift a εR η) = 0 := by
      unfold nuTildeG
      exact ite_eq_right (not_lt.2 (by linarith [nuTildeShift_nonneg a εR η]))
    rw [h0, h1]; simp
  -- main case: t_L, t_R > 0
  set T := 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ) with hTdef
  have hprod := nuTildeG_product_le (T := T) ha2 hL hR (nuTildeShift_nonneg a εL η)
    (nuTildeShift_nonneg a εR η) hT
  -- the translation sum: Δ_L + Δ_R = 6K σ with σ = ε_L + ε_R + η ≥ 1
  have hσnat : 1 ≤ εL + εR + η := by
    by_contra h
    push Not at h
    apply hne
    have e1 : εL = 0 := by omega
    have e2 : εR = 0 := by omega
    have e3 : η = 0 := by omega
    rw [e1, e2, e3]
  have hσ : (1:ℝ) ≤ (εL : ℝ) + εR + η := by exact_mod_cast hσnat
  have hsum_eq : nuTildeShift a εL η + nuTildeShift a εR η
      = 6 * (nuTildeK a : ℝ) * ((εL : ℝ) + εR + η) := by
    unfold nuTildeShift; push_cast; ring
  -- √T ≤ 4√a, since T ≤ 16a
  have hsqT_le : Real.sqrt T ≤ 4 * Real.sqrt a := by
    have h16 : (4 * Real.sqrt a) ^ 2 = 16 * a := by rw [mul_pow, hs2]; norm_num
    calc Real.sqrt T ≤ Real.sqrt ((4 * Real.sqrt a) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [h16]; linarith)
      _ = 4 * Real.sqrt a := Real.sqrt_sq (by positivity)
  -- A ≥ 6√a: π√2 ≥ 4 and √(a-2) ≥ √a/2
  have hsq2 : (4/3 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hπ2 : 4 ≤ π * Real.sqrt 2 := by
    have := mul_le_mul (Real.pi_gt_three.le) hsq2 (by norm_num) Real.pi_pos.le
    linarith
  have hsqa2 : Real.sqrt a / 2 ≤ Real.sqrt (a - 2) := by
    have hq2 : Real.sqrt (a - 2) ^ 2 = a - 2 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (a - 2)]
  have hA6 : 6 * Real.sqrt a ≤ nuTildeA a := by
    unfold nuTildeA
    have := mul_le_mul hπ2 (show 3 / 2 * Real.sqrt a ≤ Real.sqrt a + Real.sqrt (a - 2) by linarith)
      (by positivity) (by positivity)
    linarith
  have hA32 : 3 / 2 * Real.sqrt T ≤ nuTildeA a := by linarith
  -- the exponent: A (ΔL + ΔR)/(2√T) ≥ 42 log a
  have hfin : 42 * Real.log a ≤
      nuTildeA a * (nuTildeShift a εL η + nuTildeShift a εR η) / (2 * Real.sqrt T) := by
    rw [hsum_eq, le_div_iff₀ (by positivity)]
    have hKσ : 10 * Real.log a ≤ (nuTildeK a : ℝ) * ((εL : ℝ) + εR + η) := by
      have hK0 : (0:ℝ) ≤ (nuTildeK a : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hK0 (sub_nonneg.2 hσ)]
    have hA' : 3 / 2 * Real.sqrt T * (6 * (nuTildeK a : ℝ) * ((εL : ℝ) + εR + η))
        ≤ nuTildeA a * (6 * (nuTildeK a : ℝ) * ((εL : ℝ) + εR + η)) :=
      mul_le_mul_of_nonneg_right hA32 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hKσ (Real.sqrt_nonneg T),
      mul_nonneg (Real.sqrt_nonneg T) hlog0]
  -- a^{-42} = exp(-42 log a)
  have hpow : (a ^ 42)⁻¹ = Real.exp (-(42 * Real.log a)) := by
    rw [Real.exp_neg, show 42 * Real.log a = Real.log (a ^ 42) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hapos 42)]
  have hexpbound : Real.exp (-(nuTildeA a * (nuTildeShift a εL η + nuTildeShift a εR η)
      / (2 * Real.sqrt T))) ≤ (a ^ 42)⁻¹ := by
    rw [hpow]; exact Real.exp_le_exp.2 (neg_le_neg hfin)
  calc nuTildeG a (tL - nuTildeShift a εL η) * nuTildeG a (tR - nuTildeShift a εR η)
      ≤ Real.exp (-(nuTildeA a * (nuTildeShift a εL η + nuTildeShift a εR η)
          / (2 * Real.sqrt T))) * (nuTildeG a tL * nuTildeG a tR) := hprod
    _ ≤ (a ^ 42)⁻¹ * (nuTildeG a tL * nuTildeG a tR) :=
        mul_le_mul_of_nonneg_right hexpbound
          (mul_nonneg (nuTildeG_nonneg ha2 tL) (nuTildeG_nonneg ha2 tR))
    _ = 1 * (a ^ 42)⁻¹ * (nuTildeG a tL * nuTildeG a tR) := by ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_eqL27

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.sinh_le_exp_sub_mul_sinh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinh_le_exp_sub_mul_sinh

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeG_product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nuTildeG_product_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.Da_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Da_two_mul

end FormalResearch.ModularBootstrap.Spin.SpinZ
