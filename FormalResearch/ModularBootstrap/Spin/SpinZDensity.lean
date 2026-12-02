module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZChiralKernel
public import FormalResearch.NumberTheory.Kloosterman

/-!
# SPIN-Z Part A: the explicit densities `rho^{(8,N,M,c)}` of `eq:L4` and the bound `isl:eq-F-common`

Paper II, `spinning_integer_poincare.tex`, `isl:F1`(1)-(2).  No modular group and no Poincare series
appear: the densities are *defined* by `eq:L4`
(`rhoC`: Kloosterman sums `kloo` times the chiral cosine differences `deltaC`), and the bounds are
statements about these explicit functions.

* `betaK a k b = (b^2 + k/(2a))^{1/2}` (`beta_k(b)` with `2 a beta_k^2 = 2 a b^2 + k`), with
  `|Im beta_k(b)| <= |Im b|` for `k >= 0`.
* `chiS a c k N b u = C_c(2ab^2 + k, u/2) - C_c(2ab^2 + k + N, u/2)` (`= K_N^{(c)}(beta_k(b); u)`,
  `chiS_eq_K`), `norm_chiS_le` (`eq:F9` with `|Im b|`).
* `deltaC` (`Delta^{(c,N,M)}_{eps_L,eps_R}` with `A_L = 2ab^2 + j + N eps_L`, `A_R = 2ab^2 + N eps_R`,
  `t_{L,R} = (E +- J)/2`) and **`norm_deltaC_le`** (`isl:eq-F-common`):
  `|Delta| <= min(2, 8 pi^2 M E/c^2) exp(Z/c)`, `Z = 4 pi sqrt a |Im b| (sqrt(E+J) + sqrt(E-J))`.
* `rhoC` (`eq:L4`) and the crude bound `norm_rhoC_le`: `|rho^{(c)}| <= 8 min(2, 8 pi^2 M E/c^2) e^{Z/c} /
  sqrt(E^2 - J^2)` (four terms, `|S| <= c`), valid for every `c, N, M`.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.NumberTheory

/-- `beta_k(b) = (b^2 + k/(2a))^{1/2}`, so that `2 a beta_k(b)^2 = 2 a b^2 + k`. -/
noncomputable def betaK (a k : ℝ) (b : ℂ) : ℂ := (b ^ 2 + ((k / (2 * a) : ℝ) : ℂ)) ^ ((2 : ℂ)⁻¹)

lemma betaK_sq (a k : ℝ) (b : ℂ) : betaK a k b ^ 2 = b ^ 2 + ((k / (2 * a) : ℝ) : ℂ) :=
  Complex.cpow_ofNat_inv_pow _ 2

lemma two_mul_betaK_sq {a : ℝ} (ha : 0 < a) (k : ℝ) (b : ℂ) :
    2 * (a : ℂ) * betaK a k b ^ 2 = 2 * a * b ^ 2 + k := by
  rw [betaK_sq]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp

lemma abs_im_betaK_le {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (b : ℂ) :
    |(betaK a k b).im| ≤ |b.im| :=
  abs_im_le_of_sq_add (by positivity) (betaK_sq a k b)

/-- `C_c(2ab^2 + k, u/2) - C_c(2ab^2 + k + N, u/2)`, i.e. `K_N^{(c)}(beta_k(b); u)`. -/
noncomputable def chiS (a c : ℝ) (k N : ℝ) (b : ℂ) (u : ℝ) : ℂ :=
  chiC c (2 * a * b ^ 2 + k) ((u : ℂ) / 2) - chiC c (2 * a * b ^ 2 + k + N) ((u : ℂ) / 2)

lemma chiS_eq_K {a c : ℝ} (ha : 0 < a) (k N : ℝ) (b : ℂ) (u : ℝ) :
    chiS a c k N b u = chiC c (2 * a * betaK a k b ^ 2) ((u : ℂ) / 2)
      - chiC c (2 * a * betaK a k b ^ 2 + N) ((u : ℂ) / 2) := by
  rw [two_mul_betaK_sq ha, chiS, add_assoc]

/-- `|C_c(2ab^2 + k, u/2)| <= exp(4 pi sqrt a |Im b| sqrt u / c)` for `k >= 0`. -/
theorem norm_chiC_shift_le {a c k u : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 ≤ k) (hu : 0 ≤ u)
    (b : ℂ) :
    ‖chiC c (2 * a * b ^ 2 + k) ((u : ℂ) / 2)‖ ≤
      Real.exp (4 * π * Real.sqrt a * |b.im| * Real.sqrt u / c) := by
  set w := betaK a k b with hw
  have hau : Real.sqrt (a * u) ^ 2 = a * u := Real.sq_sqrt (by positivity)
  have hr : ((Real.sqrt (a * u) : ℝ) * w) ^ 2 = (2 * a * b ^ 2 + k) * ((u : ℂ) / 2) := by
    have hsq : ((Real.sqrt (a * u) : ℝ) : ℂ) ^ 2 = ((a * u : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hau]
    rw [mul_pow, hsq, ← two_mul_betaK_sq ha k b, ← hw]; push_cast; ring
  rw [chiC_eq_cos_of_sq (c := c) hr]
  refine (norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
  have him : (((4 * π / c : ℝ) : ℂ) * (((Real.sqrt (a * u) : ℝ) : ℂ) * w)).im
      = 4 * π / c * Real.sqrt (a * u) * w.im := by simp [mul_assoc]
  rw [him, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π / c * Real.sqrt (a * u)),
    Real.sqrt_mul ha.le]
  have h1 := abs_im_betaK_le ha hk b
  have h2 : 0 ≤ 4 * π / c * (Real.sqrt a * Real.sqrt u) := by positivity
  calc 4 * π / c * (Real.sqrt a * Real.sqrt u) * |w.im|
      ≤ 4 * π / c * (Real.sqrt a * Real.sqrt u) * |b.im| := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- **`eq:F9`** with `|Im b|`: `|K_N^{(c)}(beta_k(b); u)| <= min(2, 4 pi^2 N u/c^2) exp(4 pi sqrt a |Im b|
sqrt u / c)` for `k, N, u >= 0`. -/
theorem norm_chiS_le {a c k N u : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 ≤ k) (hN : 0 ≤ N)
    (hu : 0 ≤ u) (b : ℂ) :
    ‖chiS a c k N b u‖ ≤
      min 2 (4 * π ^ 2 * N * u / c ^ 2) * Real.exp (4 * π * Real.sqrt a * |b.im| * Real.sqrt u / c) := by
  rw [chiS_eq_K ha]
  refine (norm_chiC_sub_le ha hc hN hu _).trans ?_
  have h1 := abs_im_betaK_le ha hk b
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : 0 ≤ 4 * π * Real.sqrt a * Real.sqrt u / c := by positivity
  calc 4 * π * Real.sqrt a * |(betaK a k b).im| * Real.sqrt u / c
      = (4 * π * Real.sqrt a * Real.sqrt u / c) * |(betaK a k b).im| := by ring
    _ ≤ (4 * π * Real.sqrt a * Real.sqrt u / c) * |b.im| := mul_le_mul_of_nonneg_left h1 this
    _ = _ := by ring

/-- The product difference `C_c(A_L, t_L) C_c(A_R, t_R) - C_c(A_L + M, t_L) C_c(A_R + M, t_R)` with
`A_L = 2ab^2 + kL`, `A_R = 2ab^2 + kR`, `t_L = uL/2`, `t_R = uR/2`. -/
noncomputable def deltaA (a c kL kR M : ℝ) (b : ℂ) (uL uR : ℝ) : ℂ :=
  chiC c (2 * a * b ^ 2 + kL) ((uL : ℂ) / 2) * chiC c (2 * a * b ^ 2 + kR) ((uR : ℂ) / 2)
    - chiC c (2 * a * b ^ 2 + kL + M) ((uL : ℂ) / 2) * chiC c (2 * a * b ^ 2 + kR + M) ((uR : ℂ) / 2)

/-- The common-shift bound of `isl:eq-F-common` for the product difference. -/
theorem norm_deltaA_le {a c kL kR M uL uR : ℝ} (ha : 0 < a) (hc : 0 < c) (hkL : 0 ≤ kL)
    (hkR : 0 ≤ kR) (hM : 0 ≤ M) (huL : 0 ≤ uL) (huR : 0 ≤ uR) (b : ℂ) :
    ‖deltaA a c kL kR M b uL uR‖ ≤
      min 2 (4 * π ^ 2 * M * (uL + uR) / c ^ 2) *
        Real.exp (4 * π * Real.sqrt a * |b.im| * (Real.sqrt uL + Real.sqrt uR) / c) := by
  set ℓL := 4 * π * Real.sqrt a * |b.im| * Real.sqrt uL / c with hℓL
  set ℓR := 4 * π * Real.sqrt a * |b.im| * Real.sqrt uR / c with hℓR
  have hsum : 4 * π * Real.sqrt a * |b.im| * (Real.sqrt uL + Real.sqrt uR) / c = ℓL + ℓR := by
    rw [hℓL, hℓR]; ring
  rw [hsum]
  have cast1 : ∀ k : ℝ, (2 : ℂ) * a * b ^ 2 + k + M = 2 * a * b ^ 2 + ((k + M : ℝ) : ℂ) := by
    intro k; push_cast; ring
  have hCL := norm_chiC_shift_le (c := c) ha hc hkL huL b
  have hCR := norm_chiC_shift_le (c := c) ha hc hkR huR b
  have hCL' := norm_chiC_shift_le (c := c) ha hc (add_nonneg hkL hM) huL b
  have hCR' := norm_chiC_shift_le (c := c) ha hc (add_nonneg hkR hM) huR b
  have hSL := norm_chiS_le (c := c) ha hc hkL hM huL b
  have hSR := norm_chiS_le (c := c) ha hc hkR hM huR b
  rw [← hℓL] at hCL hSL hCL'
  rw [← hℓR] at hCR hSR hCR'
  set CL := chiC c (2 * a * b ^ 2 + kL) ((uL : ℂ) / 2)
  set CR := chiC c (2 * a * b ^ 2 + kR) ((uR : ℂ) / 2)
  set CL' := chiC c (2 * a * b ^ 2 + ((kL + M : ℝ) : ℂ)) ((uL : ℂ) / 2)
  set CR' := chiC c (2 * a * b ^ 2 + ((kR + M : ℝ) : ℂ)) ((uR : ℂ) / 2)
  have hD : deltaA a c kL kR M b uL uR = CL * CR - CL' * CR' := by
    unfold deltaA; rw [cast1 kL, cast1 kR]
  have hD2 : deltaA a c kL kR M b uL uR = chiS a c kL M b uL * CR + CL' * chiS a c kR M b uR := by
    rw [hD]; unfold chiS; rw [cast1 kL, cast1 kR]; ring
  have hexp : Real.exp (ℓL + ℓR) = Real.exp ℓL * Real.exp ℓR := Real.exp_add _ _
  have hpos := Real.exp_pos ℓL
  have hposR := Real.exp_pos ℓR
  rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le]
  refine le_min ?_ ?_
  · rw [hD, hexp]
    calc ‖CL * CR - CL' * CR'‖ ≤ ‖CL * CR‖ + ‖CL' * CR'‖ := norm_sub_le _ _
      _ = ‖CL‖ * ‖CR‖ + ‖CL'‖ * ‖CR'‖ := by rw [norm_mul, norm_mul]
      _ ≤ Real.exp ℓL * Real.exp ℓR + Real.exp ℓL * Real.exp ℓR := by
          gcongr
      _ = 2 * (Real.exp ℓL * Real.exp ℓR) := by ring
  · rw [hD2, hexp]
    have e1 : ‖chiS a c kL M b uL * CR‖ ≤ (4 * π ^ 2 * M * uL / c ^ 2) * Real.exp ℓL * Real.exp ℓR := by
      rw [norm_mul]
      calc ‖chiS a c kL M b uL‖ * ‖CR‖ ≤ ((4 * π ^ 2 * M * uL / c ^ 2) * Real.exp ℓL) * Real.exp ℓR := by
            gcongr
            exact hSL.trans (mul_le_mul_of_nonneg_right (min_le_right (2:ℝ) _) hpos.le)
        _ = _ := by ring
    have e2 : ‖CL' * chiS a c kR M b uR‖ ≤ (4 * π ^ 2 * M * uR / c ^ 2) * Real.exp ℓL * Real.exp ℓR := by
      rw [norm_mul]
      calc ‖CL'‖ * ‖chiS a c kR M b uR‖ ≤ Real.exp ℓL * ((4 * π ^ 2 * M * uR / c ^ 2) * Real.exp ℓR) := by
            gcongr
            exact hSR.trans (mul_le_mul_of_nonneg_right (min_le_right (2:ℝ) _) hposR.le)
        _ = _ := by ring
    calc _ ≤ ‖chiS a c kL M b uL * CR‖ + ‖CL' * chiS a c kR M b uR‖ := norm_add_le _ _
      _ ≤ _ := add_le_add e1 e2
      _ = _ := by ring

/-- `Delta^{(c,N,M)}_{eps_L,eps_R}` of `eq:L4`: `A_L = 2ab^2 + j + N eps_L`, `A_R = 2ab^2 + N eps_R`,
`t_L = (E + J)/2`, `t_R = (E - J)/2`. -/
noncomputable def deltaC (a : ℝ) (N M : ℕ) (c : ℕ+) (j : ℕ) (b : ℂ) (E : ℝ) (J : ℤ)
    (eL eR : ℕ) : ℂ :=
  deltaA a (c : ℕ) ((j : ℝ) + N * eL) ((N : ℝ) * eR) M b (E + J) (E - J)

/-- `Z = 4 pi sqrt a |Im b| (sqrt(E + J) + sqrt(E - J))`. -/
noncomputable def zExp (a : ℝ) (b : ℂ) (E : ℝ) (J : ℤ) : ℝ :=
  4 * π * Real.sqrt a * |b.im| * (Real.sqrt (E + J) + Real.sqrt (E - J))

lemma zExp_nonneg (a : ℝ) (b : ℂ) {E : ℝ} {J : ℤ} : 0 ≤ zExp a b E J := by
  unfold zExp; positivity

/-- **`isl:eq-F-common`**: `|Delta^{(c,N,M)}_{eps_L,eps_R}| <= min(2, 8 pi^2 M E/c^2) exp(Z/c)`
(for `E >= |J|`, every `N, M, j, c >= 1`, `a > 0`, `b in C`). -/
theorem norm_deltaC_le {a : ℝ} (ha : 0 < a) (N M : ℕ) (c : ℕ+) (j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) (eL eR : ℕ) :
    ‖deltaC a N M c j b E J eL eR‖ ≤
      min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (zExp a b E J / c) := by
  have h1 := abs_le.mp hEJ
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  have := norm_deltaA_le (c := ((c : ℕ) : ℝ)) (kL := (j : ℝ) + N * eL) (kR := (N : ℝ) * eR)
    (M := (M : ℝ)) (uL := E + J) (uR := E - J) ha hc (by positivity) (by positivity)
    (by positivity) (by linarith) (by linarith) b
  have e : 4 * π ^ 2 * (M : ℝ) * ((E + J) + (E - J)) / ((c : ℕ) : ℝ) ^ 2
      = 8 * π ^ 2 * M * E / ((c : ℕ) : ℝ) ^ 2 := by ring
  rw [e] at this
  exact this

/-- The density `rho^{(8,N,M,c)}_{b,j}(E, J)` of `eq:L4`. -/
noncomputable def rhoC (a : ℝ) (N M : ℕ) (c : ℕ+) (j : ℕ) (b : ℂ) (E : ℝ) (J : ℤ) : ℂ :=
  ((2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ) *
    ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
      (-1 : ℂ) ^ (eL + eR) * kloo (c : ℕ) ((j : ℤ) + N * ((eL : ℤ) - eR)) J *
        deltaC a N M c j b E J eL eR

/-- Crude bound for every `c`: four terms, `|S| <= c`:
`|rho^{(c)}| <= 8 min(2, 8 pi^2 M E/c^2) e^{Z/c} / sqrt(E^2 - J^2)`. -/
theorem norm_rhoC_le {a : ℝ} (ha : 0 < a) (N M : ℕ) (c : ℕ+) (j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) :
    ‖rhoC a N M c j b E J‖ ≤
      8 * (min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (zExp a b E J / c)) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  set B := min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (zExp a b E J / c) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ E := (abs_nonneg _).trans hEJ
    rw [hB]; positivity
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  unfold rhoC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hterm : ∀ eL ∈ Finset.range 2, ∀ eR ∈ Finset.range 2,
      ‖(-1 : ℂ) ^ (eL + eR) * kloo (c : ℕ) ((j : ℤ) + N * ((eL : ℤ) - eR)) J *
        deltaC a N M c j b E J eL eR‖ ≤ (c : ℝ) * B := by
    intro eL _ eR _
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (norm_kloo_le _ _ _) (norm_deltaC_le ha N M c j b hEJ eL eR) (norm_nonneg _)
      hc.le
  have hsum : ‖∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
      (-1 : ℂ) ^ (eL + eR) * kloo (c : ℕ) ((j : ℤ) + N * ((eL : ℤ) - eR)) J *
        deltaC a N M c j b E J eL eR‖ ≤ 4 * ((c : ℝ) * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ eL ∈ Finset.range 2, ‖∑ eR ∈ Finset.range 2,
          (-1 : ℂ) ^ (eL + eR) * kloo (c : ℕ) ((j : ℤ) + N * ((eL : ℤ) - eR)) J *
            deltaC a N M c j b E J eL eR‖
        ≤ ∑ eL ∈ Finset.range 2, 2 * ((c : ℝ) * B) := by
          refine Finset.sum_le_sum fun eL heL => ?_
          refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ eR ∈ Finset.range 2, ((c : ℝ) * B) :=
                Finset.sum_le_sum fun eR heR => hterm eL heL eR heR
            _ = 2 * ((c : ℝ) * B) := by simp
      _ = 4 * ((c : ℝ) * B) := by simp; ring
  have hcoef : |2 / ((c : ℝ) * r)| = 2 / ((c : ℝ) * r) :=
    abs_of_nonneg (by positivity)
  rw [hcoef]
  calc 2 / ((c : ℝ) * r) * ‖_‖ ≤ 2 / ((c : ℝ) * r) * (4 * ((c : ℝ) * B)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 8 * B / r := by
        rcases hr0.eq_or_lt with h | h
        · rw [← h]; simp
        · field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiS_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_chiS_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_deltaC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_deltaC_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_rhoC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_rhoC_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
