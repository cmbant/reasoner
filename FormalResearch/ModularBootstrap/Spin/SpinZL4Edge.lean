module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4Calc

/-!
# SPIN-Z Part L (L7): the edge calculus of Lemma L.4(b)(iii)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
Part I against `dν_V`, case (b)(iii) "Edge" (lines ~532-612).  For `0 < Δ' ≤ 0.072` put

* `y = u² + 1/4 + Δ'`, `R = |b_L|² = √(y² - Δ')`, `q = y + R`;
* `v_L = √(1/4 - Δ'/(2q))` (`= Im b_L`), `b_L = u/(2v_L) + i v_L`, the square root of
  `(u + i/2)² + Δ'` with positive imaginary part (`lEdgeB_sq`);
* `α₁ = 2v_L(1 - 2v_L)`, `α₂ = 2R`, `θ_* = arg b_L - π/2`, `D(u,θ) = α₁ + α₂ sin²(θ - θ_*)`.

Results, for every `u ∈ ℝ` (the paper states them for `u ≥ 0`; the global Gronwall lemma
`exp_lower_of_logderiv` needs all of `ℝ`, and every bound below is even enough to hold there):

* `lEdgeB_sq`, `lEdgeV_sq`, `lEdgeAlpha1_eq`: the paper's identities `b_L² = (u+i/2)²+Δ'`,
  `v_L² = 1/4 - Δ'/(2(y+R))`, `α₁ = 4v_LΔ'/((1+2v_L)(y+R))`; `lEdgeTheta_eq_neg_arctan`: `θ_* = -arctan(u/(2v_L²))`.
* `lEdgeV_mono`: `v_L` is nondecreasing on `u ≥ 0`; `lEdgeV_ge`: `0.42 < v_L`.
* `lEdge_log_alpha1_lt`: `|(log α₁)'| < 3`; `lEdge_log_alpha2_lt`: `|(log α₂)'| < 4`.
* `lEdgeTheta_deriv_eq`: `θ_*' = -(y - 2Δ')/(2R²)`; `lEdge_theta_deriv_bound`: `√(Δ'α₂/α₁)|θ_*'| < 4/3`.
* `lEdgeD_logderiv_le`: `|∂_u log D| ≤ C_{Δ'} = 4 + 4/(3√Δ')` for every `θ`.
* `lEdgeD_exp_lower`: `e^{-C|u-u'|} D(u') ≤ D(u)`; `lEdgeD_envelope_lipschitz`: for an envelope
  `E(u) = sup_i {R_i - ρ_i D(u,θ_i)}` with `R_i ≤ W`, `ρ_i ≥ 0`, `∃ i, ρ_i = 0 ∧ -W ≤ R_i`,
  `|E(u) - E(u')| ≤ 2W C_{Δ'}|u - u'|`, the form in which `edge_envelope_lipschitz` is stated.

Checks against the paper: every displayed identity and bound of the edge paragraph was re-derived
and checked numerically (the paper's `(log α₁)'`, `|(log α₂)'|` and `θ_*'` expressions agree with the
closed forms used here, and `√(Δ'α₂/α₁)|θ_*'| ≈ 1.239 < 4/3` at `Δ' = 0.072`).  The bound
`|∂_u log D| ≤ 4 + 4/(3√Δ')` is proved by the paper's route (`α₁`, `α₂` terms, then AM-GM for the
angular term).  Not formalised: the identification of `b_L` with the principal square root for `u ≥ 0`
(`b_L` is defined by its components, and `lEdgeB_sq` is the defining square-root identity).
-/

@[expose] public section

open Real MeasureTheory Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Definitions -/

/-- `y = u² + 1/4 + Δ`. -/
noncomputable def lEdgeY (Δ u : ℝ) : ℝ := u ^ 2 + 1 / 4 + Δ

/-- `R = |b_L|² = √(y² - Δ)`. -/
noncomputable def lEdgeR (Δ u : ℝ) : ℝ := √(lEdgeY Δ u ^ 2 - Δ)

/-- `q = y + R`. -/
noncomputable def lEdgeQ (Δ u : ℝ) : ℝ := lEdgeY Δ u + lEdgeR Δ u

/-- `v_L² = 1/4 - Δ/(2(y+R))`. -/
noncomputable def lEdgeV2 (Δ u : ℝ) : ℝ := 1 / 4 - Δ / (2 * lEdgeQ Δ u)

/-- `v_L = Im b_L = √(v_L²)`. -/
noncomputable def lEdgeV (Δ u : ℝ) : ℝ := √(lEdgeV2 Δ u)

/-- `b_L = x + i v_L` with `x = u/(2 v_L)`: the square root of `(u+i/2)² + Δ` with positive imaginary
part (see `lEdgeB_sq`). -/
noncomputable def lEdgeB (Δ u : ℝ) : ℂ := ⟨u / (2 * lEdgeV Δ u), lEdgeV Δ u⟩

/-- `α₁ = 2 v_L (1 - 2 v_L)`. -/
noncomputable def lEdgeAlpha1 (Δ u : ℝ) : ℝ := 2 * lEdgeV Δ u * (1 - 2 * lEdgeV Δ u)

/-- `α₂ = 2 |b_L|² = 2R`. -/
noncomputable def lEdgeAlpha2 (Δ u : ℝ) : ℝ := 2 * lEdgeR Δ u

/-- `θ_* = arg b_L - π/2`. -/
noncomputable def lEdgeTheta (Δ u : ℝ) : ℝ := Complex.arg (lEdgeB Δ u) - π / 2

/-- `D(u, θ) = α₁ + α₂ sin²(θ - θ_*)`. -/
noncomputable def lEdgeD (Δ u θ : ℝ) : ℝ :=
  lEdgeAlpha1 Δ u + lEdgeAlpha2 Δ u * Real.sin (θ - lEdgeTheta Δ u) ^ 2

/-- The Lipschitz constant `C_{Δ'} = 4 + 4/(3√Δ')`. -/
noncomputable def lEdgeC (Δ : ℝ) : ℝ := 4 + 4 / (3 * √Δ)

/-! ### Elementary bounds (`0 < Δ ≤ 0.072`) -/

lemma lEdgeY_ge {Δ : ℝ} (u : ℝ) : 1 / 4 + Δ ≤ lEdgeY Δ u := by
  unfold lEdgeY; nlinarith [sq_nonneg u]

lemma lEdgeY_sq_ge {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : (1 / 4 + Δ) ^ 2 ≤ lEdgeY Δ u ^ 2 :=
  pow_le_pow_left₀ (by positivity) (lEdgeY_ge u) 2

lemma lEdgeR_sq {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : lEdgeR Δ u ^ 2 = lEdgeY Δ u ^ 2 - Δ := by
  unfold lEdgeR
  apply Real.sq_sqrt
  nlinarith [lEdgeY_sq_ge hΔ u, sq_nonneg (1 / 4 - Δ)]

lemma lEdgeR_pos {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) : 0 < lEdgeR Δ u := by
  unfold lEdgeR
  apply Real.sqrt_pos.2
  have h14 : 0 < 1 / 4 - Δ := by linarith
  nlinarith [lEdgeY_sq_ge hΔ u, mul_pos h14 h14]

/-- `R ≥ u² + 1/4 - Δ`. -/
lemma lEdgeR_ge {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) :
    u ^ 2 + 1 / 4 - Δ ≤ lEdgeR Δ u := by
  unfold lEdgeR
  apply Real.le_sqrt_of_sq_le
  unfold lEdgeY
  nlinarith [sq_nonneg u, mul_nonneg hΔ.le (sq_nonneg u)]

lemma lEdgeQ_ge {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : 1 / 2 ≤ lEdgeQ Δ u := by
  have h := lEdgeR_ge hΔ u
  unfold lEdgeQ lEdgeY at *
  nlinarith [sq_nonneg u]

lemma lEdgeQ_pos {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : 0 < lEdgeQ Δ u := by
  have := lEdgeQ_ge hΔ u; linarith

lemma lEdgeV2_ge {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : 1 / 4 - Δ ≤ lEdgeV2 Δ u := by
  unfold lEdgeV2
  have hq := lEdgeQ_ge hΔ u
  have : Δ / (2 * lEdgeQ Δ u) ≤ Δ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma lEdgeV2_le {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : lEdgeV2 Δ u ≤ 1 / 4 := by
  unfold lEdgeV2
  have : 0 ≤ Δ / (2 * lEdgeQ Δ u) := by
    have := lEdgeQ_pos hΔ u
    positivity
  linarith

lemma lEdgeV2_pos {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) : 0 < lEdgeV2 Δ u := by
  have := lEdgeV2_ge hΔ u; linarith

lemma lEdgeV2_lt_quarter {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) :
    lEdgeV2 Δ u < 1 / 4 := by
  unfold lEdgeV2
  have hq := lEdgeQ_pos hΔ u
  have : 0 < Δ / (2 * lEdgeQ Δ u) := by positivity
  linarith

/-- `v_L² = 1/4 - Δ'/(2(y+R))` (the paper's identity). -/
lemma lEdgeV_sq {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    lEdgeV Δ u ^ 2 = 1 / 4 - Δ / (2 * (lEdgeY Δ u + lEdgeR Δ u)) := by
  unfold lEdgeV
  rw [Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le]
  rfl

/-- `v_L > 0.42`. -/
lemma lEdgeV_ge {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) : 0.42 < lEdgeV Δ u := by
  unfold lEdgeV
  rw [Real.lt_sqrt (by norm_num)]
  have := lEdgeV2_ge hΔ u
  norm_num at this ⊢
  linarith

lemma lEdgeV_pos {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) : 0 < lEdgeV Δ u :=
  lt_trans (by norm_num) (lEdgeV_ge hΔ hΔ1 u)

/-- `v_L ≤ 1/2` (so `1 - 2 v_L ≥ 0`). -/
lemma lEdgeV_le {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : lEdgeV Δ u ≤ 1 / 2 := by
  unfold lEdgeV
  rw [Real.sqrt_le_left (by norm_num)]
  have := lEdgeV2_le hΔ u
  linarith

/-- `4 v_L² q = q - 2Δ'`, i.e. `1 - 4v_L² = 2Δ'/q`. -/
lemma lEdgeV_four_mul {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) :
    4 * lEdgeV2 Δ u * lEdgeQ Δ u = lEdgeQ Δ u - 2 * Δ := by
  unfold lEdgeV2
  have hq : lEdgeQ Δ u ≠ 0 := (lEdgeQ_pos hΔ u).ne'
  field_simp
  ring

/-- `α₁ = 4 v_L Δ'/((1+2v_L)(y+R))`. -/
lemma lEdgeAlpha1_eq {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    lEdgeAlpha1 Δ u = 4 * lEdgeV Δ u * Δ / ((1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u) := by
  have hv := lEdgeV_pos hΔ hΔ1 u
  have hq := lEdgeQ_pos hΔ u
  have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
  have h4 := lEdgeV_four_mul hΔ u
  have h1 : (1 + 2 * lEdgeV Δ u) ≠ 0 := by linarith
  unfold lEdgeAlpha1
  rw [eq_div_iff (mul_ne_zero h1 hq.ne')]
  linear_combination (-2 * lEdgeV Δ u) * h4 + (-8 * lEdgeV Δ u * lEdgeQ Δ u) * hsq

/-- `v_L` is nondecreasing in `u ≥ 0` (`v_L² = 1/4 - Δ'/(2(y+R))` with `y`, `R` increasing in `|u|`). -/
lemma lEdgeV_mono {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lEdgeV Δ a ≤ lEdgeV Δ b := by
  have hy : lEdgeY Δ a ≤ lEdgeY Δ b := by
    unfold lEdgeY; nlinarith
  have hy0 : 0 ≤ lEdgeY Δ a := by linarith [lEdgeY_ge (Δ := Δ) a]
  have hR : lEdgeR Δ a ≤ lEdgeR Δ b := by
    unfold lEdgeR
    apply Real.sqrt_le_sqrt
    nlinarith [pow_le_pow_left₀ hy0 hy 2]
  have hq : lEdgeQ Δ a ≤ lEdgeQ Δ b := by unfold lEdgeQ; linarith
  have hqa := lEdgeQ_pos hΔ a
  have hV : lEdgeV2 Δ a ≤ lEdgeV2 Δ b := by
    unfold lEdgeV2
    have : Δ / (2 * lEdgeQ Δ b) ≤ Δ / (2 * lEdgeQ Δ a) :=
      div_le_div_of_nonneg_left hΔ.le (by linarith) (by linarith)
    linarith
  exact Real.sqrt_le_sqrt hV

lemma lEdgeTheta_eq_neg_arctan {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    lEdgeTheta Δ u = -Real.arctan (u / (2 * lEdgeV2 Δ u)) := by
  have hv := lEdgeV_pos hΔ hΔ1 u
  have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
  set v := lEdgeV Δ u with hvdef
  set x := u / (2 * v) with hxdef
  have him : 0 < (lEdgeB Δ u).im := hv
  have hre : (lEdgeB Δ u).re = x := rfl
  have hnorm : ‖lEdgeB Δ u‖ ^ 2 = x ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [lEdgeB]
    ring
  set r := ‖lEdgeB Δ u‖ with hrdef
  have hrpos : 0 < r := by
    have : 0 < x ^ 2 + v ^ 2 := by positivity
    nlinarith [norm_nonneg (lEdgeB Δ u)]
  unfold lEdgeTheta
  rw [Complex.arg_of_im_pos him, Real.arccos_eq_pi_div_two_sub_arcsin, hre, ← hrdef]
  have hw : u / (2 * lEdgeV2 Δ u) = x / v := by
    rw [hxdef, ← hsq]; field_simp
  rw [hw, Real.arctan_eq_arcsin]
  have h1 : 1 + (x / v) ^ 2 = (r / v) ^ 2 := by
    field_simp
    linarith [hnorm]
  rw [h1, Real.sqrt_sq (by positivity)]
  have h2 : x / v / (r / v) = x / r := by field_simp
  rw [h2]
  ring

/-! ### Derivatives -/

lemma lEdgeY_hasDerivAt (Δ u : ℝ) : HasDerivAt (fun x => lEdgeY Δ x) (2 * u) u := by
  unfold lEdgeY
  have h := ((hasDerivAt_pow 2 u).add_const (1 / 4)).add_const Δ
  convert h using 1
  norm_num

lemma lEdgeR_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    HasDerivAt (fun x => lEdgeR Δ x) (2 * u * lEdgeY Δ u / lEdgeR Δ u) u := by
  have h14 : 0 < 1 / 4 - Δ := by linarith
  have hne : lEdgeY Δ u ^ 2 - Δ ≠ 0 := by
    nlinarith [lEdgeY_sq_ge hΔ u, mul_pos h14 h14]
  have h := (((lEdgeY_hasDerivAt Δ u).pow 2).sub_const Δ).sqrt hne
  unfold lEdgeR
  convert h using 1
  norm_num
  ring

lemma lEdgeQ_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    HasDerivAt (fun x => lEdgeQ Δ x) (2 * u * lEdgeQ Δ u / lEdgeR Δ u) u := by
  have h := (lEdgeY_hasDerivAt Δ u).add (lEdgeR_hasDerivAt hΔ hΔ1 u)
  have hR := (lEdgeR_pos hΔ hΔ1 u).ne'
  unfold lEdgeQ
  convert h using 1
  unfold lEdgeY lEdgeR at *
  field_simp
  ring

lemma lEdgeV2_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    HasDerivAt (fun x => lEdgeV2 Δ x) (Δ * u / (lEdgeR Δ u * lEdgeQ Δ u)) u := by
  have hqpos := lEdgeQ_pos hΔ u
  have hq := lEdgeQ_hasDerivAt hΔ hΔ1 u
  have hne : 2 * lEdgeQ Δ u ≠ 0 := by positivity
  have hdiv := (hasDerivAt_const u Δ).div (hq.const_mul 2) hne
  have h := (hasDerivAt_const u (1 / 4 : ℝ)).sub hdiv
  unfold lEdgeV2
  convert h using 1
  have hR := (lEdgeR_pos hΔ hΔ1 u).ne'
  have hq0 := hqpos.ne'
  field_simp
  ring

lemma lEdgeV_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    HasDerivAt (fun x => lEdgeV Δ x)
      (Δ * u / (2 * lEdgeV Δ u * lEdgeR Δ u * lEdgeQ Δ u)) u := by
  have hV2 := lEdgeV2_hasDerivAt hΔ hΔ1 u
  have h := hV2.sqrt (lEdgeV2_pos hΔ hΔ1 u).ne'
  unfold lEdgeV
  convert h using 1
  have hv := (lEdgeV_pos hΔ hΔ1 u).ne'
  have hR := (lEdgeR_pos hΔ hΔ1 u).ne'
  have hq0 := (lEdgeQ_pos hΔ u).ne'
  unfold lEdgeV at hv
  field_simp

lemma lEdgeAlpha1_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    HasDerivAt (fun x => lEdgeAlpha1 Δ x)
      (2 * (Δ * u / (2 * lEdgeV Δ u * lEdgeR Δ u * lEdgeQ Δ u)) * (1 - 4 * lEdgeV Δ u)) u := by
  have hv := lEdgeV_hasDerivAt hΔ hΔ1 u
  have h := ((hv.const_mul 2).mul ((hasDerivAt_const u (1 : ℝ)).sub (hv.const_mul 2)))
  unfold lEdgeAlpha1
  convert h using 1
  simp only [Pi.sub_apply]
  ring

lemma lEdgeAlpha2_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    HasDerivAt (fun x => lEdgeAlpha2 Δ x) (2 * (2 * u * lEdgeY Δ u / lEdgeR Δ u)) u := by
  have h := (lEdgeR_hasDerivAt hΔ hΔ1 u).const_mul 2
  unfold lEdgeAlpha2
  exact h

/-- The algebraic core of `θ_*'`: with `q = y + R`, `4 V q = q - 2Δ`, `R² = y² - Δ`,
`(1 + T²)^{-1} T' = (y - 2Δ)/(2R²)` where `T = u/(2V)`, `T' = (2V - u·2V')/(2V)²`, `V' = Δu/(Rq)`. -/
lemma edge_theta_algebra {u Δ R V q : ℝ} (hR : 0 < R) (hV : 0 < V) (hq : q = u ^ 2 + 1 / 4 + Δ + R)
    (hq0 : q ≠ 0) (hRsq : R ^ 2 = (u ^ 2 + 1 / 4 + Δ) ^ 2 - Δ) (hVq : 4 * V * q = q - 2 * Δ) :
    -((u ^ 2 + 1 / 4 + Δ - 2 * Δ) / (2 * R ^ 2)) =
      -(1 / (1 + (u / (2 * V)) ^ 2) * ((1 * (2 * V) - u * (2 * (Δ * u / (R * q)))) / (2 * V) ^ 2)) := by
  have h4 : 4 * q * (4 * R * (V * R * q - Δ * u ^ 2)
      - (u ^ 2 + 1 / 4 + Δ - 2 * Δ) * q * (4 * V ^ 2 + u ^ 2)) = 0 := by
    subst hq
    linear_combination
      (4 * Δ ^ 2 * V - Δ ^ 2 + 4 * Δ * R ^ 2 + 4 * Δ * R * V + Δ * R + 2 * Δ * u ^ 2 + Δ / 2
        + 4 * R ^ 3 + 4 * R ^ 2 * u ^ 2 + R ^ 2 - 4 * R * V * u ^ 2 - R * V - R * u ^ 2 - R / 4
        - 4 * V * u ^ 4 - 2 * V * u ^ 2 - V / 4 - u ^ 4 - u ^ 2 / 2 - 1 / 16) * hVq
      + (-4 * Δ * u ^ 2 - Δ + 4 * R ^ 2 + 8 * R * u ^ 2 + 2 * R + 4 * u ^ 4 + 2 * u ^ 2 + 1 / 4) * hRsq
  have hH : 4 * R * (V * R * q - Δ * u ^ 2)
      - (u ^ 2 + 1 / 4 + Δ - 2 * Δ) * q * (4 * V ^ 2 + u ^ 2) = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exfalso; apply hq0; linarith
    · exact h
  have hVne : V ≠ 0 := hV.ne'
  have hRne : R ≠ 0 := hR.ne'
  have hden : 4 * V ^ 2 + u ^ 2 ≠ 0 := by positivity
  have hX : 1 / (1 + (u / (2 * V)) ^ 2) * ((1 * (2 * V) - u * (2 * (Δ * u / (R * q)))) / (2 * V) ^ 2)
      = 2 * (V * R * q - Δ * u ^ 2) / ((4 * V ^ 2 + u ^ 2) * R * q) := by
    have h1 : (1 + (u / (2 * V)) ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [hX, neg_inj, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-R) * hH

lemma lEdgeTheta_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    HasDerivAt (fun x => lEdgeTheta Δ x) (-(lEdgeY Δ u - 2 * Δ) / (2 * lEdgeR Δ u ^ 2)) u := by
  have hfun : (fun x => lEdgeTheta Δ x)
      = fun x => -Real.arctan (x / (2 * lEdgeV2 Δ x)) :=
    funext fun x => lEdgeTheta_eq_neg_arctan hΔ hΔ1 x
  rw [hfun]
  have hV2 := lEdgeV2_hasDerivAt hΔ hΔ1 u
  have hd := hV2.const_mul 2
  have hne : 2 * lEdgeV2 Δ u ≠ 0 := by have := lEdgeV2_pos hΔ hΔ1 u; positivity
  have hT := (hasDerivAt_id' u).div hd hne
  have h := hT.arctan.neg
  convert h using 1
  have hR : 0 < lEdgeR Δ u := lEdgeR_pos hΔ hΔ1 u
  have hq : lEdgeQ Δ u = u ^ 2 + 1 / 4 + Δ + lEdgeR Δ u := rfl
  have hq0 : lEdgeQ Δ u ≠ 0 := (lEdgeQ_pos hΔ u).ne'
  have hRsq : lEdgeR Δ u ^ 2 = (u ^ 2 + 1 / 4 + Δ) ^ 2 - Δ := lEdgeR_sq hΔ u
  have hVq := lEdgeV_four_mul hΔ u
  have := edge_theta_algebra hR (lEdgeV2_pos hΔ hΔ1 u) hq hq0 hRsq hVq
  unfold lEdgeY at this ⊢
  rw [neg_div]
  simp only [Pi.div_apply]
  exact this

/-- `(1 - 4v_L²) q = 2Δ'` (the defining relation of `v_L`). -/
lemma lEdge_hkey {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    (1 - 4 * lEdgeV Δ u ^ 2) * lEdgeQ Δ u = 2 * Δ := by
  have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
  rw [hsq]
  linear_combination (-1 : ℝ) * lEdgeV_four_mul hΔ u

lemma edge_alpha1_mul_aux {u Δ v R q : ℝ} (hv : v ≠ 0) (hR : R ≠ 0) (hq : q ≠ 0)
    (hkey : (1 - 4 * v ^ 2) * q = 2 * Δ) :
    2 * (Δ * u / (2 * v * R * q)) * (1 - 4 * v) * (2 * v * R) = u * (1 - 4 * v ^ 2) * (1 - 4 * v) := by
  have hΔq : Δ = (1 - 4 * v ^ 2) * q / 2 := by linarith
  rw [hΔq]
  field_simp

/-- `α₁' (2vR) = u(1-4v²)(1-4v)`: the derivative of `α₁` in closed form. -/
lemma lEdge_alpha1_mul {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    2 * (Δ * u / (2 * lEdgeV Δ u * lEdgeR Δ u * lEdgeQ Δ u)) * (1 - 4 * lEdgeV Δ u)
      * (2 * lEdgeV Δ u * lEdgeR Δ u)
      = u * (1 - 4 * lEdgeV Δ u ^ 2) * (1 - 4 * lEdgeV Δ u) :=
  edge_alpha1_mul_aux (lEdgeV_pos hΔ hΔ1 u).ne' (lEdgeR_pos hΔ hΔ1 u).ne' (lEdgeQ_pos hΔ u).ne'
    (lEdge_hkey hΔ hΔ1 u)

lemma lEdge_alpha1_pos {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) : 0 < lEdgeAlpha1 Δ u := by
  unfold lEdgeAlpha1
  have hv := lEdgeV_pos hΔ hΔ1 u
  have hv2 : lEdgeV Δ u < 1 / 2 := by
    have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
    have := lEdgeV2_lt_quarter hΔ u
    nlinarith
  apply mul_pos (by linarith)
  linarith

lemma lEdge_two_abs_lt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    2 * |u| < 3 * lEdgeR Δ u := by
  have h := lEdgeR_ge hΔ u
  have h14 : (0 : ℝ) < 1 / 4 - Δ := by linarith
  nlinarith [sq_nonneg (|u| - 1 / 3), sq_abs u]

lemma edge_alpha1_key_aux {u v R : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    (hR : 2 * |u| < 3 * R) :
    |u| * ((1 - 4 * v ^ 2) * (4 * v - 1)) < 12 * v ^ 2 * (1 - 2 * v) * R := by
  have hA : (1 + 2 * v) * (4 * v - 1) ≤ 8 * v ^ 2 := by nlinarith
  have hB : |u| * ((1 + 2 * v) * (4 * v - 1)) ≤ |u| * (8 * v ^ 2) :=
    mul_le_mul_of_nonneg_left hA (abs_nonneg u)
  have hC : |u| * (8 * v ^ 2) < 12 * v ^ 2 * R := by
    have := mul_lt_mul_of_pos_left hR (by positivity : (0 : ℝ) < 4 * v ^ 2)
    nlinarith
  have hD : |u| * ((1 + 2 * v) * (4 * v - 1)) < 12 * v ^ 2 * R := lt_of_le_of_lt hB hC
  have e1 : |u| * ((1 - 4 * v ^ 2) * (4 * v - 1)) = (1 - 2 * v) * (|u| * ((1 + 2 * v) * (4 * v - 1))) := by
    ring
  have e2 : 12 * v ^ 2 * (1 - 2 * v) * R = (1 - 2 * v) * (12 * v ^ 2 * R) := by ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left hD (by linarith)

/-- `|∂_u α₁| < 3 α₁`, the paper's `|(log α₁)'| < 3` (`(log α₁)' = α₁'/α₁`). -/
lemma lEdge_alpha1_abs_lt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    |2 * (Δ * u / (2 * lEdgeV Δ u * lEdgeR Δ u * lEdgeQ Δ u)) * (1 - 4 * lEdgeV Δ u)|
      < 3 * lEdgeAlpha1 Δ u := by
  have hv := lEdgeV_pos hΔ hΔ1 u
  have hv2 : lEdgeV Δ u < 1 / 2 := by
    have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
    have := lEdgeV2_lt_quarter hΔ u
    nlinarith
  have hv4 : 1 / 4 < lEdgeV Δ u := by
    have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
    have := lEdgeV2_ge hΔ u
    have hΔ0 : 0 < Δ := hΔ
    nlinarith
  have hR := lEdgeR_pos hΔ hΔ1 u
  have hpos : 0 < 2 * lEdgeV Δ u * lEdgeR Δ u := by positivity
  have hmul := lEdge_alpha1_mul hΔ hΔ1 u
  have key := edge_alpha1_key_aux hv hv2 (lEdge_two_abs_lt hΔ hΔ1 u)
  have hnn : 0 ≤ (1 - 4 * lEdgeV Δ u ^ 2) * (4 * lEdgeV Δ u - 1) := by
    apply mul_nonneg <;> nlinarith
  have hα : lEdgeAlpha1 Δ u = 2 * lEdgeV Δ u * (1 - 2 * lEdgeV Δ u) := rfl
  rw [hα, abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_right _ hpos.le
    rw [hmul]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self u) hnn,
      mul_le_mul_of_nonneg_right (neg_le_abs u) hnn]
  · apply lt_of_mul_lt_mul_right _ hpos.le
    rw [hmul]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self u) hnn,
      mul_le_mul_of_nonneg_right (neg_le_abs u) hnn]

/-- `|u| y < 2R²`, equivalently `|(log α₂)'| = 2|u|y/R² < 4`. -/
lemma lEdge_alpha2_key {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    |u| * lEdgeY Δ u < 2 * lEdgeR Δ u ^ 2 := by
  have hy := lEdgeY_ge (Δ := Δ) u
  have hyd : lEdgeY Δ u = u ^ 2 + 1 / 4 + Δ := rfl
  have hR2 := lEdgeR_sq hΔ u
  have h1 : 3 / 8 + 2 * Δ ≤ 2 * lEdgeY Δ u - |u| := by
    rw [hyd]; nlinarith [sq_nonneg (|u| - 1 / 4), sq_abs u]
  have h2 : (1 / 4 + Δ) * (3 / 8 + 2 * Δ) ≤ lEdgeY Δ u * (2 * lEdgeY Δ u - |u|) :=
    mul_le_mul hy h1 (by positivity) (by linarith)
  have h3 : 2 * Δ < (1 / 4 + Δ) * (3 / 8 + 2 * Δ) := by nlinarith
  nlinarith

/-- The `α₂` bound: `|α₂'| < 4 α₂`, i.e. `|(log α₂)'| = 2|u|y/R² < 4`. -/
lemma lEdge_alpha2_abs_lt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    |2 * (2 * u * lEdgeY Δ u / lEdgeR Δ u)| < 4 * lEdgeAlpha2 Δ u := by
  have hR := lEdgeR_pos hΔ hΔ1 u
  have key := lEdge_alpha2_key hΔ hΔ1 u
  have hy : 0 < lEdgeY Δ u := by linarith [lEdgeY_ge (Δ := Δ) u]
  have hα : lEdgeAlpha2 Δ u = 2 * lEdgeR Δ u := rfl
  rw [hα, show 2 * (2 * u * lEdgeY Δ u / lEdgeR Δ u) = (4 * (u * lEdgeY Δ u)) / lEdgeR Δ u by ring,
    abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hR,
    abs_mul, abs_of_pos hy, div_lt_iff₀ hR]
  nlinarith

lemma lEdge_theta_core {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    9 * (lEdgeY Δ u - 2 * Δ) ^ 2 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u
      < 128 * lEdgeV Δ u * lEdgeR Δ u ^ 3 := by
  have hR := lEdgeR_pos hΔ hΔ1 u
  have hRsq := lEdgeR_sq hΔ u
  have hyd : lEdgeY Δ u = u ^ 2 + 1 / 4 + Δ := rfl
  have hv4 : 0.42 < lEdgeV Δ u := lEdgeV_ge hΔ hΔ1 u
  have hsq : (lEdgeY Δ u - 2 * Δ) ^ 2 ≤ lEdgeR Δ u ^ 2 := by
    nlinarith [mul_nonneg hΔ.le (sq_nonneg u)]
  have hy := lEdgeY_ge (Δ := Δ) u
  have hcy : (1 / 4 - Δ) * lEdgeY Δ u ≤ (1 / 4 + Δ) * lEdgeR Δ u := by
    by_contra h
    rw [not_le] at h
    have h0 : 0 ≤ (1 / 4 + Δ) * lEdgeR Δ u := by positivity
    have hl := mul_self_lt_mul_self h0 h
    have hsq2 : ((1 / 4 - Δ) * lEdgeY Δ u) * ((1 / 4 - Δ) * lEdgeY Δ u)
        ≤ ((1 / 4 + Δ) * lEdgeR Δ u) * ((1 / 4 + Δ) * lEdgeR Δ u) := by
      have : ((1 / 4 + Δ) * lEdgeR Δ u) * ((1 / 4 + Δ) * lEdgeR Δ u)
          - ((1 / 4 - Δ) * lEdgeY Δ u) * ((1 / 4 - Δ) * lEdgeY Δ u)
          = Δ * (lEdgeY Δ u ^ 2 - (1 / 4 + Δ) ^ 2) := by
        linear_combination (1 / 4 + Δ) ^ 2 * hRsq
      have hnn : 0 ≤ Δ * (lEdgeY Δ u ^ 2 - (1 / 4 + Δ) ^ 2) := by
        apply mul_nonneg hΔ.le
        nlinarith
      linarith
    linarith
  have hqc : (1 / 4 - Δ) * lEdgeQ Δ u ≤ lEdgeR Δ u / 2 := by
    unfold lEdgeQ
    nlinarith
  have hc0 : (0 : ℝ) < 1 / 4 - Δ := by linarith
  have hA : 9 * (lEdgeY Δ u - 2 * Δ) ^ 2 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u
      ≤ 9 * lEdgeR Δ u ^ 2 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u := by
    have hq := lEdgeQ_pos hΔ u
    have : 0 ≤ 9 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u := by
      have := lEdgeV_pos hΔ hΔ1 u; positivity
    nlinarith
  have hB1 : 9 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u * (1 / 4 - Δ)
      ≤ 9 * (1 + 2 * lEdgeV Δ u) * (lEdgeR Δ u / 2) :=
    by nlinarith [mul_le_mul_of_nonneg_left hqc (by positivity : (0 : ℝ) ≤ 9 * (1 + 2 * lEdgeV Δ u))]
  have hB2 : 9 * (1 + 2 * lEdgeV Δ u) * (lEdgeR Δ u / 2)
      < 128 * lEdgeV Δ u * (1 / 4 - Δ) * lEdgeR Δ u := by
    have hc1 : (0.178 : ℝ) ≤ 1 / 4 - Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ 128 * lEdgeV Δ u),
      mul_pos hR (by linarith : (0 : ℝ) < lEdgeV Δ u)]
  have hC : 9 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u < 128 * lEdgeV Δ u * lEdgeR Δ u := by
    have h := lt_of_le_of_lt hB1 hB2
    have h' : (1 / 4 - Δ) * (9 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u)
        < (1 / 4 - Δ) * (128 * lEdgeV Δ u * lEdgeR Δ u) := by nlinarith
    exact lt_of_mul_lt_mul_left h' hc0.le
  have hR2 : 0 < lEdgeR Δ u ^ 2 := by positivity
  have hfin : 9 * lEdgeR Δ u ^ 2 * (1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u
      < 128 * lEdgeV Δ u * lEdgeR Δ u ^ 3 := by
    have := mul_lt_mul_of_pos_left hC hR2
    nlinarith
  linarith

/-- The angular bound: `9 Δ' α₂ (θ_*')² < 16 α₁` (the paper's `√(Δ'α₂/α₁)|θ_*'| < 4/3`). -/
lemma lEdge_theta_key {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    9 * Δ * lEdgeAlpha2 Δ u * (-(lEdgeY Δ u - 2 * Δ) / (2 * lEdgeR Δ u ^ 2)) ^ 2
      < 16 * lEdgeAlpha1 Δ u := by
  have hR := lEdgeR_pos hΔ hΔ1 u
  have hv := lEdgeV_pos hΔ hΔ1 u
  have hq := lEdgeQ_pos hΔ u
  have hα1 : lEdgeAlpha1 Δ u = 4 * lEdgeV Δ u * Δ / ((1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u) :=
    lEdgeAlpha1_eq hΔ hΔ1 u
  have hα2 : lEdgeAlpha2 Δ u = 2 * lEdgeR Δ u := rfl
  have core := lEdge_theta_core hΔ hΔ1 u
  rw [hα1, hα2, div_pow, neg_sq]
  rw [show 9 * Δ * (2 * lEdgeR Δ u) * ((lEdgeY Δ u - 2 * Δ) ^ 2 / (2 * lEdgeR Δ u ^ 2) ^ 2)
      = 9 * Δ * (lEdgeY Δ u - 2 * Δ) ^ 2 / (2 * lEdgeR Δ u ^ 3) by field_simp]
  rw [show 16 * (4 * lEdgeV Δ u * Δ / ((1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u))
      = 64 * lEdgeV Δ u * Δ / ((1 + 2 * lEdgeV Δ u) * lEdgeQ Δ u) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_lt_mul_of_pos_left core hΔ
  nlinarith

/-! ### The abstract comparison and the logarithmic derivative of `D` -/

/-- The derivative of `D = a + c sin²φ` is `a' + c' sin²φ - 2c sinφ cosφ θ'` (with `φ' = -θ'`);
if `|a'| ≤ 3a`, `|c'| ≤ 4c` and `9Δ c θ'² ≤ 16 a`, then `|D'| ≤ (4 + 4/(3√Δ)) D`. -/
lemma edge_deriv_comb_le {a c a' c' t S Co Δ : ℝ} (ha : 0 < a) (hc : 0 < c) (hΔ : 0 < Δ)
    (hCo : |Co| ≤ 1) (ha' : |a'| ≤ 3 * a) (hc' : |c'| ≤ 4 * c) (ht : 9 * Δ * c * t ^ 2 ≤ 16 * a) :
    |a' + c' * S ^ 2 + c * (2 * S * Co * (-t))| ≤ (4 + 4 / (3 * √Δ)) * (a + c * S ^ 2) := by
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hm0 : 0 < a + c * S ^ 2 := by positivity
  have hs : 0 < √Δ := Real.sqrt_pos.2 hΔ
  have hs2 : √Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hA : |a' + c' * S ^ 2| ≤ 4 * (a + c * S ^ 2) := by
    calc |a' + c' * S ^ 2| ≤ |a'| + |c' * S ^ 2| := abs_add_le _ _
      _ ≤ 3 * a + 4 * c * S ^ 2 := by
          rw [abs_mul, abs_of_nonneg hS2]
          nlinarith [mul_le_mul_of_nonneg_right hc' hS2]
      _ ≤ 4 * (a + c * S ^ 2) := by nlinarith
  set X := 2 * c * |S| * |t| with hX
  have hX0 : 0 ≤ X := by positivity
  have hBX : |c * (2 * S * Co * (-t))| ≤ X := by
    have e : |c * (2 * S * Co * (-t))| = c * 2 * |S| * |Co| * |t| := by
      simp only [abs_mul, abs_neg, abs_of_pos hc, abs_two]
      ring
    rw [e, hX]
    have h1 : |Co| * (2 * c * |S| * |t|) ≤ 1 * (2 * c * |S| * |t|) :=
      mul_le_mul_of_nonneg_right hCo (by positivity)
    nlinarith
  have hX2 : X ^ 2 = 4 * c ^ 2 * S ^ 2 * t ^ 2 := by
    rw [hX, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have hsq : (3 * √Δ * X) ^ 2 ≤ (4 * (a + c * S ^ 2)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * S ^ 2 * c)
    rw [mul_pow, mul_pow, hs2, hX2]
    nlinarith [sq_nonneg (a - c * S ^ 2)]
  have hB' : 3 * √Δ * X ≤ 4 * (a + c * S ^ 2) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hB : X ≤ 4 / (3 * √Δ) * (a + c * S ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc |a' + c' * S ^ 2 + c * (2 * S * Co * (-t))|
      ≤ |a' + c' * S ^ 2| + |c * (2 * S * Co * (-t))| := abs_add_le _ _
    _ ≤ 4 * (a + c * S ^ 2) + 4 / (3 * √Δ) * (a + c * S ^ 2) := add_le_add hA (hBX.trans hB)
    _ = (4 + 4 / (3 * √Δ)) * (a + c * S ^ 2) := by ring

lemma lEdgeC_nonneg {Δ : ℝ} (hΔ : 0 < Δ) : 0 ≤ lEdgeC Δ := by
  unfold lEdgeC; positivity

lemma lEdgeD_hasDerivAt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u θ : ℝ) :
    HasDerivAt (fun x => lEdgeD Δ x θ)
      (2 * (Δ * u / (2 * lEdgeV Δ u * lEdgeR Δ u * lEdgeQ Δ u)) * (1 - 4 * lEdgeV Δ u)
        + 2 * (2 * u * lEdgeY Δ u / lEdgeR Δ u) * Real.sin (θ - lEdgeTheta Δ u) ^ 2
        + lEdgeAlpha2 Δ u * (2 * Real.sin (θ - lEdgeTheta Δ u) * Real.cos (θ - lEdgeTheta Δ u)
            * (-(-(lEdgeY Δ u - 2 * Δ) / (2 * lEdgeR Δ u ^ 2)))))
      u := by
  have hs : HasDerivAt (fun x => Real.sin (θ - lEdgeTheta Δ x))
      (Real.cos (θ - lEdgeTheta Δ u) * (0 - (-(lEdgeY Δ u - 2 * Δ) / (2 * lEdgeR Δ u ^ 2)))) u :=
    ((hasDerivAt_const u θ).sub (lEdgeTheta_hasDerivAt hΔ hΔ1 u)).sin
  have hD := (lEdgeAlpha1_hasDerivAt hΔ hΔ1 u).add
    ((lEdgeAlpha2_hasDerivAt hΔ hΔ1 u).mul (hs.pow 2))
  unfold lEdgeD
  convert hD using 1
  simp only [Pi.pow_apply]
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

lemma lEdgeD_pos {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u θ : ℝ) : 0 < lEdgeD Δ u θ := by
  unfold lEdgeD
  have h1 := lEdge_alpha1_pos hΔ hΔ1 u
  have hR := lEdgeR_pos hΔ hΔ1 u
  have h2 : 0 ≤ lEdgeAlpha2 Δ u * Real.sin (θ - lEdgeTheta Δ u) ^ 2 := by
    unfold lEdgeAlpha2; positivity
  linarith

/-- **`|∂_u log D| ≤ C_{Δ'} = 4 + 4/(3√Δ')`** for `D = α₁ + α₂ sin²(θ - θ_*)` (paper `spinnotes:L4`(b)(iii)),
for every `u ∈ ℝ` and every `θ`. -/
lemma lEdgeD_logderiv_le {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u θ : ℝ) :
    |deriv (fun x => lEdgeD Δ x θ) u| ≤ lEdgeC Δ * lEdgeD Δ u θ := by
  rw [(lEdgeD_hasDerivAt hΔ hΔ1 u θ).deriv]
  unfold lEdgeD lEdgeC
  have ha := lEdge_alpha1_pos hΔ hΔ1 u
  have hR := lEdgeR_pos hΔ hΔ1 u
  have hc : 0 < lEdgeAlpha2 Δ u := by unfold lEdgeAlpha2; positivity
  exact edge_deriv_comb_le ha hc hΔ (Real.abs_cos_le_one _)
    (lEdge_alpha1_abs_lt hΔ hΔ1 u).le (lEdge_alpha2_abs_lt hΔ hΔ1 u).le
    (lEdge_theta_key hΔ hΔ1 u).le

/-- **Gronwall form** (`spinnotes:L4`(b)(iii)): `e^{-C|u-u'|} D(u') ≤ D(u)` with `C = C_{Δ'}`. -/
lemma lEdgeD_exp_lower {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (θ u u' : ℝ) :
    Real.exp (-(lEdgeC Δ * |u - u'|)) * lEdgeD Δ u' θ ≤ lEdgeD Δ u θ :=
  exp_lower_of_logderiv (D := fun x => lEdgeD Δ x θ) (C := lEdgeC Δ)
    (fun x => lEdgeD_pos hΔ hΔ1 x θ)
    (fun x => (lEdgeD_hasDerivAt hΔ hΔ1 x θ).differentiableAt)
    (fun x => lEdgeD_logderiv_le hΔ hΔ1 x θ) u u'

/-- **Lipschitz bound for the edge envelope** (`spinnotes:L4`(b)(iii)), in the form consumed by
`edge_envelope_lipschitz`: for the envelope `E(u) = sup_i {R_i - ρ_i D(u, θ_i)}` with `R_i ≤ W` and
`ρ_i ≥ 0`, and a zero-penalty score `R_i ≥ -W` (the choice `ρ_q = 0`),
`|E(u) - E(u')| ≤ 2 W C_{Δ'} |u - u'|`. -/
theorem lEdgeD_envelope_lipschitz {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {ι : Type*}
    {Rv ρ θ : ι → ℝ} {W u u' E E' : ℝ} (hW : 0 ≤ W) (hR : ∀ i, Rv i ≤ W) (hρ : ∀ i, 0 ≤ ρ i)
    (hE : IsLUB (range fun i => Rv i - ρ i * lEdgeD Δ u (θ i)) E)
    (hE' : IsLUB (range fun i => Rv i - ρ i * lEdgeD Δ u' (θ i)) E')
    (h0 : ∃ i, ρ i = 0 ∧ -W ≤ Rv i) :
    |E - E'| ≤ 2 * W * lEdgeC Δ * |u - u'| := by
  have hD : ∀ i, Real.exp (-(lEdgeC Δ * |u - u'|)) * lEdgeD Δ u' (θ i) ≤ lEdgeD Δ u (θ i) :=
    fun i => lEdgeD_exp_lower hΔ hΔ1 (θ i) u u'
  have hD' : ∀ i, Real.exp (-(lEdgeC Δ * |u - u'|)) * lEdgeD Δ u (θ i) ≤ lEdgeD Δ u' (θ i) := by
    intro i
    have := lEdgeD_exp_lower hΔ hΔ1 (θ i) u' u
    rw [abs_sub_comm]
    exact this
  exact (edge_envelope_lipschitz (D := fun i x => lEdgeD Δ x (θ i)) (C := lEdgeC Δ) hW
    (lEdgeC_nonneg hΔ) hR hρ hD hD' hE hE' h0).2

/-- `θ_*' = -(y - 2Δ')/(2R²)`, the closed form of the paper's `|θ_*'|` (`spinnotes:L4`(b)(iii)). -/
lemma lEdgeTheta_deriv_eq {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    deriv (lEdgeTheta Δ) u = -(lEdgeY Δ u - 2 * Δ) / (2 * lEdgeR Δ u ^ 2) :=
  (lEdgeTheta_hasDerivAt hΔ hΔ1 u).deriv

/-- The angular bound `√(Δ'α₂/α₁) |θ_*'| < 4/3` (paper: `√(Δ'α₂/α₁)|θ_*'| ≤ ½√((1+(2√(1/4-Δ'))⁻¹)/(1/2-2Δ')) < 4/3`). -/
lemma lEdge_theta_deriv_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    √(Δ * lEdgeAlpha2 Δ u / lEdgeAlpha1 Δ u) * |deriv (lEdgeTheta Δ) u| < 4 / 3 := by
  rw [lEdgeTheta_deriv_eq hΔ hΔ1 u]
  have hα1 := lEdge_alpha1_pos hΔ hΔ1 u
  have hα2 : 0 < lEdgeAlpha2 Δ u := by unfold lEdgeAlpha2; have := lEdgeR_pos hΔ hΔ1 u; positivity
  have hX0 : 0 ≤ Δ * lEdgeAlpha2 Δ u / lEdgeAlpha1 Δ u := by positivity
  have hkey := lEdge_theta_key hΔ hΔ1 u
  have hX : Δ * lEdgeAlpha2 Δ u / lEdgeAlpha1 Δ u * (-(lEdgeY Δ u - 2 * Δ) / (2 * lEdgeR Δ u ^ 2)) ^ 2
      < (4 / 3) ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hα1]
    nlinarith [hkey]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hX0]
  exact (Real.sqrt_lt' (by norm_num)).2 hX

/-- **`|(log α₁)'| < 3`** (paper `spinnotes:L4`(b)(iii)); here `(log α₁)' = α₁'/α₁`. -/
lemma lEdge_log_alpha1_lt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    |deriv (fun x => Real.log (lEdgeAlpha1 Δ x)) u| < 3 := by
  have hα := lEdge_alpha1_pos hΔ hΔ1 u
  rw [((lEdgeAlpha1_hasDerivAt hΔ hΔ1 u).log hα.ne').deriv, abs_div, abs_of_pos hα,
    div_lt_iff₀ hα]
  exact lEdge_alpha1_abs_lt hΔ hΔ1 u

/-- **`|(log α₂)'| < 4`** (paper `spinnotes:L4`(b)(iii)); `(log α₂)' = 2uy/R² = 2u/(y - Δ'/y)`. -/
lemma lEdge_log_alpha2_lt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    |deriv (fun x => Real.log (lEdgeAlpha2 Δ x)) u| < 4 := by
  have hR := lEdgeR_pos hΔ hΔ1 u
  have hα : 0 < lEdgeAlpha2 Δ u := by unfold lEdgeAlpha2; positivity
  rw [((lEdgeAlpha2_hasDerivAt hΔ hΔ1 u).log hα.ne').deriv, abs_div, abs_of_pos hα,
    div_lt_iff₀ hα]
  exact lEdge_alpha2_abs_lt hΔ hΔ1 u

/-- `b_L² = (u + i/2)² + Δ'` (the defining square root of the paper). -/
lemma lEdgeB_sq {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    lEdgeB Δ u ^ 2 = ((u : ℂ) + Complex.I / 2) ^ 2 + (Δ : ℂ) := by
  have hv := lEdgeV_pos hΔ hΔ1 u
  have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
  have hR := lEdgeR_pos hΔ hΔ1 u
  have hRsq := lEdgeR_sq hΔ u
  have hVq := lEdgeV_four_mul hΔ u
  have hq0 := (lEdgeQ_pos hΔ u).ne'
  have hyd : lEdgeY Δ u = u ^ 2 + 1 / 4 + Δ := rfl
  have hRsq' : lEdgeR Δ u ^ 2 = (u ^ 2 + 1 / 4 + Δ) ^ 2 - Δ := by rw [hRsq, hyd]
  set p : ℝ := u ^ 2 - 1 / 4 + Δ with hp
  have hV4 : 4 * lEdgeV2 Δ u = 2 * lEdgeR Δ u - 2 * p := by
    apply mul_right_cancel₀ hq0
    have hqd : lEdgeQ Δ u = u ^ 2 + 1 / 4 + Δ + lEdgeR Δ u := by rw [← hyd]; rfl
    rw [hqd] at hVq ⊢
    rw [hp]
    linear_combination hVq - 2 * hRsq'
  have hRp : lEdgeR Δ u ^ 2 - p ^ 2 = u ^ 2 := by
    rw [hRsq', hp]; ring
  have hu : u ^ 2 = 4 * lEdgeV2 Δ u * (p + lEdgeV2 Δ u) := by
    linear_combination (-1 : ℝ) * hRp - (p + (lEdgeR Δ u - p) + (4 * lEdgeV2 Δ u - 2 * (lEdgeR Δ u - p)) / 4) * hV4
  have h4V : (2 * lEdgeV Δ u) ^ 2 = 4 * lEdgeV2 Δ u := by rw [mul_pow, hsq]; norm_num
  have hx2 : (u / (2 * lEdgeV Δ u)) ^ 2 = p + lEdgeV2 Δ u := by
    have h4ne : 4 * lEdgeV2 Δ u ≠ 0 := by have := lEdgeV2_pos hΔ hΔ1 u; positivity
    rw [div_pow, h4V, div_eq_iff h4ne]
    linear_combination hu
  have hxv : u / (2 * lEdgeV Δ u) * lEdgeV Δ u = u / 2 := by
    field_simp
  have hRHS : ((u : ℂ) + Complex.I / 2) ^ 2 + (Δ : ℂ) = ⟨u ^ 2 - 1 / 4 + Δ, u⟩ := by
    apply Complex.ext <;> simp [pow_two] <;> ring
  rw [hRHS]
  apply Complex.ext
  · simp only [lEdgeB, pow_two, Complex.mul_re]
    linear_combination hx2 - hsq + hp
  · simp only [lEdgeB, pow_two, Complex.mul_im]
    linear_combination 2 * hxv

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeB_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeB_sq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeV_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeV_sq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeV_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeV_mono

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeAlpha1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeAlpha1_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeTheta_eq_neg_arctan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeTheta_eq_neg_arctan

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeV_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeV_ge

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeTheta_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeTheta_deriv_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdge_theta_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdge_theta_deriv_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdge_log_alpha1_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdge_log_alpha1_lt

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdge_log_alpha2_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdge_log_alpha2_lt

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeD_logderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeD_logderiv_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeD_exp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeD_exp_lower

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeD_envelope_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeD_envelope_lipschitz

end FormalResearch.ModularBootstrap.Spin.SpinZ
