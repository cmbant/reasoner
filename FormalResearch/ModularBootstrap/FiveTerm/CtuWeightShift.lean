module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualAsymp

/-!
# Per-shift expansion of the Cardy kernel with explicit `x`-decay (`ctu:weight`, per-shift step)

For one shift `r ∈ [0, S]`, weight `w` and `x ≥ x₀ > 0`, `c ≥ c₀(w, S, x₀)`:
`K^{(w)}_{c/12 - r}(c x²/3) / ((2x)^{w-1} as(c L(x))) = e^{-4π r x} (1 + β(r, x)/c) + E` with
`β(r, x) = (6w-3) r - 12π r² x - 3(4(w-1)²-1)/(16π x)` and
`|E| ≤ D e^{-4π r x} (r² + r/x + x⁻² + r³ x + r⁴ x²) / c²`, hence `|E| ≤ D' / (c² x²)`.
This is the uniform-in-`r` expansion in the proof of `ctu:weight`; the integrals against a signed measure
are in `CtuWeightMeasure`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set Metric
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Bessel FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.GeneralWeight FormalResearch.ModularBootstrap.FixedWeightTip

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuWeightShift

/-- The constant in `shift_assemble`: the sum of the coefficients of the five monomials
`q r²`, `q r / x`, `q / x²`, `q r³ x`, `q r⁴ x²`. -/
noncomputable def shiftConst (ℓ κ KA E₁ E₂ S x₀ Cb : ℝ) : ℝ :=
  (1 + ℓ * S) * E₁ + ((1 + ℓ * S) * E₂ + ℓ * |κ|) +
    (KA * Cb + (1 + ℓ * S) * (12 * π * (E₁ / x₀ + E₂ * S)) + 12 * π * |κ| + ℓ * (12 * π) * |κ| * S) +
    ((1 + ℓ * S) * (200 * π) * Cb + ℓ * (12 * π)) + (1 + ℓ * S) * (512 * π ^ 2) * Cb

lemma shiftConst_nonneg {ℓ κ KA E₁ E₂ S x₀ Cb : ℝ} (hℓ : 0 ≤ ℓ) (hS : 0 ≤ S) (hx₀ : 0 < x₀)
    (hKA : 0 ≤ KA) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hCb : 0 ≤ Cb) :
    0 ≤ shiftConst ℓ κ KA E₁ E₂ S x₀ Cb := by
  unfold shiftConst
  positivity

/-- Algebraic assembly: if `A, B, C` are the three factors with errors `eA, eB, eC`, then the product
`A B C` differs from `q (1 + (a₁ + b₁ + c₁)/c)` by `D q (r² + r/x + x⁻² + r³x + r⁴x²) / c²`. -/
lemma shift_assemble {ℓ κ KA E₁ E₂ S x₀ Cb q r x c eA eB eC A B C : ℝ}
    (hℓ : 0 ≤ ℓ) (hq0 : 0 ≤ q) (hr : 0 ≤ r) (hrS : r ≤ S) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hc : 1 ≤ c)
    (hKA : 0 ≤ KA) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hCb : 0 ≤ Cb)
    (hA : A = 1 + ℓ * r / c + eA) (hB : B = q * (1 + (-(12 * π * r ^ 2 * x)) / c) + eB)
    (hC : C = 1 + (-(κ / x)) / c + eC)
    (heA : |eA| ≤ KA * r ^ 2 / c ^ 2)
    (heB : |eB| ≤ q * (512 * π ^ 2 * r ^ 4 * x ^ 2 + 200 * π * r ^ 3 * x) / c ^ 2)
    (hB0 : 0 ≤ B) (hBq : B ≤ q)
    (heC : |eC| ≤ (E₁ / x ^ 2 + E₂ * r / x) / c ^ 2) (hCb' : |C| ≤ Cb) :
    |A * B * C - q * (1 + (ℓ * r + (-(12 * π * r ^ 2 * x)) + (-(κ / x))) / c)| ≤
      shiftConst ℓ κ KA E₁ E₂ S x₀ Cb *
        (q * (r ^ 2 + r / x + 1 / x ^ 2 + r ^ 3 * x + r ^ 4 * x ^ 2)) / c ^ 2 := by
  have hS : 0 ≤ S := hr.trans hrS
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hc0 : 0 < c := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hpi := Real.pi_pos
  set P2 : ℝ := q * r ^ 2 with hP2
  set P1 : ℝ := q * (r / x) with hP1
  set P0 : ℝ := q * (1 / x ^ 2) with hP0
  set P3 : ℝ := q * (r ^ 3 * x) with hP3
  set P4 : ℝ := q * (r ^ 4 * x ^ 2) with hP4
  have hP2n : 0 ≤ P2 := by positivity
  have hP1n : 0 ≤ P1 := by positivity
  have hP0n : 0 ≤ P0 := by positivity
  have hP3n : 0 ≤ P3 := by positivity
  have hP4n : 0 ≤ P4 := by positivity
  have hPol : q * (r ^ 2 + r / x + 1 / x ^ 2 + r ^ 3 * x + r ^ 4 * x ^ 2) = P2 + P1 + P0 + P3 + P4 := by
    simp only [hP2, hP1, hP0, hP3, hP4]; ring
  rw [hPol]
  have hid : A * B * C - q * (1 + (ℓ * r + (-(12 * π * r ^ 2 * x)) + (-(κ / x))) / c) =
      eA * B * C + (1 + ℓ * r / c) * eB * C +
        (1 + ℓ * r / c) * (q * (1 + (-(12 * π * r ^ 2 * x)) / c)) * eC +
        (q * ((ℓ * r) * (-(12 * π * r ^ 2 * x)) + (ℓ * r) * (-(κ / x)) +
            (-(12 * π * r ^ 2 * x)) * (-(κ / x))) / c ^ 2 +
          q * (ℓ * r) * (-(12 * π * r ^ 2 * x)) * (-(κ / x)) / c ^ 3) := by
    rw [hA, hB, hC]; ring
  rw [hid]
  have hBabs : |B| ≤ q := by rw [abs_of_nonneg hB0]; exact hBq
  have ha1 : |1 + ℓ * r / c| ≤ 1 + ℓ * S := by
    have h1 : ℓ * r / c ≤ ℓ * S := by
      calc ℓ * r / c ≤ ℓ * r := div_le_self (by positivity) hc
        _ ≤ ℓ * S := by gcongr
    have h2 : 0 ≤ ℓ * r / c := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith
  -- T1
  have hT1 : |eA * B * C| ≤ KA * Cb * P2 / c ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |eA| * |B| * |C| ≤ (KA * r ^ 2 / c ^ 2) * q * Cb := by gcongr
      _ = KA * Cb * P2 / c ^ 2 := by simp only [hP2]; ring
  -- T2
  have hT2 : |(1 + ℓ * r / c) * eB * C| ≤
      ((1 + ℓ * S) * (200 * π) * Cb) * P3 / c ^ 2 + ((1 + ℓ * S) * (512 * π ^ 2) * Cb) * P4 / c ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |1 + ℓ * r / c| * |eB| * |C|
        ≤ (1 + ℓ * S) * (q * (512 * π ^ 2 * r ^ 4 * x ^ 2 + 200 * π * r ^ 3 * x) / c ^ 2) * Cb := by gcongr
      _ = _ := by simp only [hP3, hP4]; ring
  -- T3
  have hq_b1 : |q * (1 + (-(12 * π * r ^ 2 * x)) / c)| ≤ q + q * (12 * π * r ^ 2 * x) / c := by
    have : q * (1 + (-(12 * π * r ^ 2 * x)) / c) = q + (-(q * (12 * π * r ^ 2 * x) / c)) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hq0, abs_neg, abs_of_nonneg (by positivity)]
  have hx_inv : 1 / x ≤ 1 / x₀ := one_div_le_one_div_of_le hx₀ hx
  have hmid : (q + q * (12 * π * r ^ 2 * x) / c) * ((E₁ / x ^ 2 + E₂ * r / x)) ≤
      E₁ * P0 + E₂ * P1 + 12 * π * (E₁ / x₀ + E₂ * S) * P2 := by
    have heq : (q + q * (12 * π * r ^ 2 * x) / c) * ((E₁ / x ^ 2 + E₂ * r / x)) =
        E₁ * P0 + E₂ * P1 + 12 * π / c * (E₁ * P2 * (1 / x) + E₂ * P2 * r) := by
      simp only [hP0, hP1, hP2]
      field_simp
    rw [heq]
    have hle : 12 * π / c * (E₁ * P2 * (1 / x) + E₂ * P2 * r) ≤
        12 * π * (E₁ / x₀ + E₂ * S) * P2 := by
      calc 12 * π / c * (E₁ * P2 * (1 / x) + E₂ * P2 * r)
          ≤ 12 * π * (E₁ * P2 * (1 / x) + E₂ * P2 * r) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_self (by positivity) hc
        _ ≤ 12 * π * (E₁ * P2 * (1 / x₀) + E₂ * P2 * S) := by gcongr
        _ = 12 * π * (E₁ / x₀ + E₂ * S) * P2 := by ring
    linarith
  have hT3 : |(1 + ℓ * r / c) * (q * (1 + (-(12 * π * r ^ 2 * x)) / c)) * eC| ≤
      ((1 + ℓ * S) * E₁) * P0 / c ^ 2 + ((1 + ℓ * S) * E₂) * P1 / c ^ 2 +
        ((1 + ℓ * S) * (12 * π * (E₁ / x₀ + E₂ * S))) * P2 / c ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |1 + ℓ * r / c| * |q * (1 + (-(12 * π * r ^ 2 * x)) / c)| * |eC|
        ≤ (1 + ℓ * S) * (q + q * (12 * π * r ^ 2 * x) / c) * ((E₁ / x ^ 2 + E₂ * r / x) / c ^ 2) := by
          gcongr
      _ = (1 + ℓ * S) * ((q + q * (12 * π * r ^ 2 * x) / c) * ((E₁ / x ^ 2 + E₂ * r / x))) / c ^ 2 := by
          ring
      _ ≤ (1 + ℓ * S) * (E₁ * P0 + E₂ * P1 + 12 * π * (E₁ / x₀ + E₂ * S) * P2) / c ^ 2 := by
          gcongr
      _ = _ := by ring
  -- T4
  have hq_r3 : q * r ^ 3 ≤ S * P2 := by
    simp only [hP2]
    calc q * r ^ 3 = q * r ^ 2 * r := by ring
      _ ≤ q * r ^ 2 * S := by gcongr
      _ = S * (q * r ^ 2) := by ring
  have hT4 : |q * ((ℓ * r) * (-(12 * π * r ^ 2 * x)) + (ℓ * r) * (-(κ / x)) +
            (-(12 * π * r ^ 2 * x)) * (-(κ / x))) / c ^ 2 +
          q * (ℓ * r) * (-(12 * π * r ^ 2 * x)) * (-(κ / x)) / c ^ 3| ≤
      (ℓ * |κ|) * P1 / c ^ 2 + (12 * π * |κ| + ℓ * (12 * π) * |κ| * S) * P2 / c ^ 2 +
        (ℓ * (12 * π)) * P3 / c ^ 2 := by
    have heq : q * ((ℓ * r) * (-(12 * π * r ^ 2 * x)) + (ℓ * r) * (-(κ / x)) +
            (-(12 * π * r ^ 2 * x)) * (-(κ / x))) / c ^ 2 +
          q * (ℓ * r) * (-(12 * π * r ^ 2 * x)) * (-(κ / x)) / c ^ 3 =
        ((-(ℓ * (12 * π) * P3)) + (-(ℓ * κ * P1)) + 12 * π * κ * P2) / c ^ 2 +
          (ℓ * (12 * π) * κ * (q * r ^ 3)) / c ^ 3 := by
      simp only [hP3, hP1, hP2]
      field_simp
    rw [heq]
    have hnum : |(-(ℓ * (12 * π) * P3)) + (-(ℓ * κ * P1)) + 12 * π * κ * P2| ≤
        ℓ * (12 * π) * P3 + ℓ * |κ| * P1 + 12 * π * |κ| * P2 := by
      rw [abs_le]
      have k1 := le_abs_self κ
      have k2 := neg_abs_le κ
      have m1 : 0 ≤ ℓ * P1 := mul_nonneg hℓ hP1n
      have m2 : 0 ≤ 12 * π * P2 := by positivity
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_left k1 m1, mul_le_mul_of_nonneg_left k2 m1,
        mul_le_mul_of_nonneg_left k1 m2, mul_le_mul_of_nonneg_left k2 m2, mul_nonneg hℓ hP3n,
        mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * π) (mul_nonneg hℓ hP3n)]
    have hden : |ℓ * (12 * π) * κ * (q * r ^ 3)| ≤ ℓ * (12 * π) * |κ| * (S * P2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q * r ^ 3)]
      calc |ℓ * (12 * π) * κ| * (q * r ^ 3) ≤ |ℓ * (12 * π) * κ| * (S * P2) := by gcongr
        _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ℓ * (12 * π))]
    have hc3 : 0 < c ^ 3 := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hc2, abs_of_pos hc3]
    have h1 : |(-(ℓ * (12 * π) * P3)) + (-(ℓ * κ * P1)) + 12 * π * κ * P2| / c ^ 2 ≤
        (ℓ * (12 * π) * P3 + ℓ * |κ| * P1 + 12 * π * |κ| * P2) / c ^ 2 :=
      div_le_div_of_nonneg_right (by simpa using hnum) hc2.le
    have h2 : |ℓ * (12 * π) * κ * (q * r ^ 3)| / c ^ 3 ≤ ℓ * (12 * π) * |κ| * (S * P2) / c ^ 2 := by
      calc |ℓ * (12 * π) * κ * (q * r ^ 3)| / c ^ 3 ≤ ℓ * (12 * π) * |κ| * (S * P2) / c ^ 3 :=
            div_le_div_of_nonneg_right hden hc3.le
        _ ≤ ℓ * (12 * π) * |κ| * (S * P2) / c ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hc2 (by nlinarith only [hc])
    calc _ ≤ (ℓ * (12 * π) * P3 + ℓ * |κ| * P1 + 12 * π * |κ| * P2) / c ^ 2 +
          ℓ * (12 * π) * |κ| * (S * P2) / c ^ 2 := add_le_add h1 h2
      _ = _ := by ring
  -- combine
  have hall := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hT4)
  refine hall.trans ?_
  unfold shiftConst
  rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hc2.le
  have hrest : 0 ≤ (1 + ℓ * S) * E₁ := by positivity
  have hKCb : 0 ≤ KA * Cb := by positivity
  have h2 : 0 ≤ (1 + ℓ * S) * (12 * π * (E₁ / x₀ + E₂ * S)) := by positivity
  have h3 : 0 ≤ (1 + ℓ * S) * (200 * π) * Cb := by positivity
  have h4 : 0 ≤ (1 + ℓ * S) * (512 * π ^ 2) * Cb := by positivity
  have h5 : 0 ≤ (1 + ℓ * S) * E₂ := by positivity
  have h6 : 0 ≤ ℓ * |κ| := by positivity
  have h7 : 0 ≤ 12 * π * |κ| + ℓ * (12 * π) * |κ| * S := by positivity
  have h8 : 0 ≤ ℓ * (12 * π) := by positivity
  nlinarith only [mul_nonneg hrest hP2n, mul_nonneg hrest hP1n, mul_nonneg hrest hP3n, mul_nonneg hrest hP4n,
    mul_nonneg hKCb hP0n, mul_nonneg hKCb hP1n, mul_nonneg hKCb hP3n, mul_nonneg hKCb hP4n,
    mul_nonneg h2 hP0n, mul_nonneg h2 hP1n, mul_nonneg h2 hP3n, mul_nonneg h2 hP4n,
    mul_nonneg h3 hP0n, mul_nonneg h3 hP1n, mul_nonneg h3 hP2n, mul_nonneg h3 hP4n,
    mul_nonneg h4 hP0n, mul_nonneg h4 hP1n, mul_nonneg h4 hP2n, mul_nonneg h4 hP3n,
    mul_nonneg h5 hP0n, mul_nonneg h5 hP2n, mul_nonneg h5 hP3n, mul_nonneg h5 hP4n,
    mul_nonneg h6 hP0n, mul_nonneg h6 hP2n, mul_nonneg h6 hP3n, mul_nonneg h6 hP4n,
    mul_nonneg h7 hP0n, mul_nonneg h7 hP1n, mul_nonneg h7 hP3n, mul_nonneg h7 hP4n,
    mul_nonneg h8 hP0n, mul_nonneg h8 hP1n, mul_nonneg h8 hP2n, mul_nonneg h8 hP4n]

/-! ### Helpers (private copies of the helpers of `generalWeight_cardyV_three_term`) -/

lemma rpow_neg_alpha_two_term {α : ℝ} (hα : 0 < α) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |(1 - u) ^ (-α) - (1 + α * u)| ≤ α * (α + 1) * 2 ^ (α + 2) * u ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 - t) ^ (-α) - (1 + α * t)
  let h : ℝ → ℝ := fun t => α * ((1 - t) ^ (-(α + 1)) - 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv_g : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt g (h t) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2, hu1]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hrp : HasDerivAt (fun s : ℝ => (1 - s) ^ (-α))
        ((-α) * (1 - t) ^ (-α - 1) * (-1)) t := (hsub.rpow_const (Or.inl h1t.ne')).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ => 1 + α * s) α t := by
      simpa using ((hasDerivAt_id t).const_mul α).const_add 1
    refine (hrp.sub hlin).congr_deriv ?_
    dsimp [h]
    have : -α - 1 = -(α + 1) := by ring
    rw [this]; ring
  have hderiv_h : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt h (α * (α + 1) * (1 - t) ^ (-(α + 2))) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2, hu1]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hrp : HasDerivAt (fun s : ℝ => (1 - s) ^ (-(α + 1)))
        ((-(α + 1)) * (1 - t) ^ (-(α + 1) - 1) * (-1)) t := (hsub.rpow_const (Or.inl h1t.ne')).congr_deriv (by ring)
    refine ((hrp.sub_const 1).const_mul α).congr_deriv ?_
    have : -(α + 1) - 1 = -(α + 2) := by ring
    rw [this]; ring
  have hM_h : ∀ t ∈ Icc (0 : ℝ) u, ‖α * (α + 1) * (1 - t) ^ (-(α + 2))‖ ≤ α * (α + 1) * 2 ^ (α + 2) := fun t ht => by
    have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2, hu1]
    have hpow : (1 - t) ^ (-(α + 2)) ≤ 2 ^ (α + 2) := by
      calc (1 - t) ^ (-(α + 2)) ≤ (1 / 2 : ℝ) ^ (-(α + 2)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1t (by linarith)
        _ = 2 ^ (α + 2) := by
            rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
  have hh_bd : ∀ t ∈ Icc (0 : ℝ) u, ‖h t‖ ≤ α * (α + 1) * 2 ^ (α + 2) * u := fun t ht => by
    have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s (hs : s ∈ Icc (0 : ℝ) t) => (hderiv_h s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt)
      (fun s (hs : s ∈ Icc (0 : ℝ) t) => hM_h s ⟨hs.1, hs.2.trans ht.2⟩)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
    exact (Real.norm_eq_abs _).le.trans (hmv.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  have hmv_g := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Icc (0 : ℝ) u) => (hderiv_g t ht).hasDerivWithinAt)
    hh_bd (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0)
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu0] at hmv_g
  simpa [g, sq, mul_assoc] using hmv_g

private lemma exp_neg_two_term {δ : ℝ} (hδ : 0 ≤ δ) :
    |Real.exp (-δ) - (1 - δ)| ≤ δ ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt f (1 - Real.exp (-t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    refine (h1.sub h2).congr_deriv ?_; ring
  have hge0 : 0 ≤ f δ := by dsimp [f]; linarith [Real.add_one_le_exp (-δ)]
  have hle_half : f δ ≤ δ ^ 2 / 2 := by
    let g : ℝ → ℝ := fun t => t ^ 2 / 2 - f t
    have hg0 : g 0 = 0 := by simp [g, f]
    have hdg : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt g (t - (1 - Real.exp (-t))) t := fun t ht => by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      exact h1.sub (hderiv t ht)
    have hmono : MonotoneOn g (Icc 0 δ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdg t (interior_subset ht)).deriv]
        linarith [Real.add_one_le_exp (-t)])
    have := hmono (left_mem_Icc.mpr hδ) (right_mem_Icc.mpr hδ) hδ
    rw [hg0] at this; dsimp [g] at this; linarith
  rw [abs_of_nonneg hge0]
  exact hle_half

lemma besselI_real_two_term (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : ℝ}, 18 ≤ y →
      |besselI p y / besselAs y - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y))| ≤ C / y ^ 2 := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := besselIC_two_term_sharp p
  refine ⟨Cp * √(2 * π) * 3, by positivity, fun {y} hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hAs_pos : 0 < besselAs y := besselAs_pos hy0
  have h2t := hCp (w := (y : ℂ)) (by simpa using (by linarith : (2 : ℝ) ≤ y))
    (by rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]; exact hy)
  have htwo_eq : besselTwoTermP p (y : ℂ) =
      ((besselAs y * (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y)) : ℝ) : ℂ) := by
    unfold besselTwoTermP besselOneTerm besselAs
    have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy0.le).symm
    have hsqrt_inv : Complex.exp (-(1 / 2 : ℂ) * (Real.log y : ℂ)) = (((√y)⁻¹ : ℝ) : ℂ) := by
      rw [show -(1 / 2 : ℂ) * (Real.log y : ℂ) = ((-(1 / 2) * Real.log y : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy0.le, Real.rpow_def_of_pos hy0]
      congr 1; ring
    have hsq_eq : ((√(2 * π * y) : ℝ) : ℂ) = ((√(2 * π) : ℝ) : ℂ) * ((√y : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.sqrt_mul (by positivity)]
    have hsqy : ((√y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy0).ne'
    have hsq2 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hlog, hsqrt_inv]
    push_cast
    rw [← Complex.ofReal_exp, hsq_eq]
    field_simp [hsqy, hsq2, Complex.ofReal_ne_zero.mpr hy0.ne']
  rw [besselIC_ofReal, htwo_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h2t
  have hdiv_eq : besselI p y / besselAs y - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y)) =
      (besselI p y - besselAs y * (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y))) / besselAs y := by
    field_simp [hAs_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hAs_pos]
  have hrexp : Real.exp y * y ^ (-(5 : ℝ) / 2) / besselAs y = √(2 * π) / y ^ 2 := by
    unfold besselAs
    have hsq : √(2 * π * y) = √(2 * π) * √y := Real.sqrt_mul (by positivity) y
    have hr5 : y ^ (-(5 : ℝ) / 2) * √y = (y ^ 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]
      norm_num [Real.rpow_neg hy0.le]
    rw [hsq, div_div_eq_mul_div]
    calc Real.exp y * y ^ (-(5 : ℝ) / 2) * (√(2 * π) * √y) / Real.exp y
        = (Real.exp y / Real.exp y) * (√(2 * π) * (y ^ (-(5 : ℝ) / 2) * √y)) := by ring
      _ = 1 * (√(2 * π) * (y ^ 2)⁻¹) := by rw [div_self (Real.exp_pos y).ne', hr5]
      _ = √(2 * π) / y ^ 2 := by rw [one_mul, div_eq_mul_inv]
  have hr2 : y ^ (-(1 : ℝ) / 2) / besselAs y ≤ 2 * √(2 * π) / y ^ 2 := by
    unfold besselAs
    have hsq : √(2 * π * y) = √(2 * π) * √y := Real.sqrt_mul (by positivity) y
    have hr1 : y ^ (-(1 : ℝ) / 2) * √y = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]; norm_num
    have hexp_ge : y ^ 2 / 2 ≤ Real.exp y := by
      have := Real.sum_le_exp_of_nonneg hy0.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      nlinarith
    rw [hsq, div_div_eq_mul_div]
    calc y ^ (-(1 : ℝ) / 2) * (√(2 * π) * √y) / Real.exp y
        = √(2 * π) * (y ^ (-(1 : ℝ) / 2) * √y) / Real.exp y := by ring
      _ = √(2 * π) / Real.exp y := by rw [hr1, mul_one]
      _ ≤ √(2 * π) / (y ^ 2 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
      _ = 2 * √(2 * π) / y ^ 2 := by ring
  calc |besselI p y - besselAs y * (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y))| / besselAs y
      ≤ Cp * (Real.exp y * y ^ (-(5 : ℝ) / 2) + y ^ (-(1 : ℝ) / 2)) / besselAs y :=
        div_le_div_of_nonneg_right h2t hAs_pos.le
    _ = Cp * (Real.exp y * y ^ (-(5 : ℝ) / 2) / besselAs y + y ^ (-(1 : ℝ) / 2) / besselAs y) := by ring
    _ ≤ Cp * (√(2 * π) / y ^ 2 + 2 * √(2 * π) / y ^ 2) := by
        rw [hrexp]; gcongr
    _ = Cp * √(2 * π) * 3 / y ^ 2 := by ring


lemma kernelKC_shift_eq_besselIC' (w : ℕ) (_hw : 1 ≤ w) {c' r : ℝ}
    (hc' : 0 < c') (hr : 12 * r / c' ≤ 1 / 2) (b : ℂ) :
    let rad : ℝ := Real.sqrt (1 - 12 * r / c')
    let z₀ : ℂ := (c' : ℂ) * tipL b
    kernelKC w ((c' / 12 - r : ℝ) : ℂ) ((c' : ℂ) * b ^ 2 / 3) =
      (2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * besselIC (w - 1) ((rad : ℂ) * z₀) := by
  intro rad z₀
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by linarith)
  have hrad_sq : rad ^ 2 = 1 - 12 * r / c' := Real.sq_sqrt (by linarith)
  unfold kernelKC besselIC
  have hz_sq : ((rad : ℂ) * z₀) ^ 2 / 4 =
      4 * (Real.pi : ℂ) ^ 2 * ((c' / 12 - r : ℝ) : ℂ) * ((c' : ℂ) * b ^ 2 / 3) := by
    have hrad_c : (rad : ℂ) ^ 2 = ((1 - 12 * r / c' : ℝ) : ℂ) := by exact_mod_cast hrad_sq
    rw [mul_pow, hrad_c]
    dsimp [z₀]; unfold tipL
    push_cast
    field_simp [hc'.ne']
    ring
  rw [hz_sq]
  have hrad_inv : ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (rad : ℂ) ^ (w - 1) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hrad_pos.ne')]
    rfl
  have hpref : (2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (((rad : ℂ) * z₀) / 2) ^ (w - 1) =
      (2 * (Real.pi : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) ^ (w - 1) := by
    have hzs : ((rad : ℂ) * z₀) / 2 = (rad : ℂ) * ((c' : ℂ) * (Real.pi : ℂ) * b / 3) := by
      dsimp [z₀]; unfold tipL; push_cast; ring
    rw [hzs]
    nth_rw 2 [mul_pow]
    calc (2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) *
          ((rad : ℂ) ^ (w - 1) * ((c' : ℂ) * (Real.pi : ℂ) * b / 3) ^ (w - 1))
        = (((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (rad : ℂ) ^ (w - 1)) *
            ((2 * b) ^ (w - 1) * ((c' : ℂ) * (Real.pi : ℂ) * b / 3) ^ (w - 1)) := by ring
      _ = 1 * (2 * b * ((c' : ℂ) * (Real.pi : ℂ) * b / 3)) ^ (w - 1) := by
          rw [hrad_inv, ← mul_pow]
      _ = (2 * (Real.pi : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) ^ (w - 1) := by ring
  calc (2 * (Real.pi : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) ^ (w - 1) *
        besselSC (w - 1) (4 * (Real.pi : ℂ) ^ 2 * ((c' / 12 - r : ℝ) : ℂ) * ((c' : ℂ) * b ^ 2 / 3))
      = ((2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (((rad : ℂ) * z₀) / 2) ^ (w - 1)) *
          besselSC (w - 1) (4 * (Real.pi : ℂ) ^ 2 * ((c' / 12 - r : ℝ) : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) := by
          rw [hpref]
    _ = _ := by ring


set_option maxHeartbeats 1200000 in
/-- **Per-shift expansion of the Cardy kernel (`ctu:weight`)**: uniformly for `0 ≤ r ≤ S`, `x ≥ x₀`, `c ≥ c₀`,
`K^{(w)}_{c/12 - r}(c x²/3) / ((2x)^{w-1} as(c L(x))) = e^{-4π r x} (1 + β(r,x)/c) + E` with
`|E| ≤ D e^{-4π r x} (r² + r/x + x⁻² + r³ x + r⁴ x²) / c²`. -/
theorem kernelK_shift_expansion (w : ℕ) (hw : 1 ≤ w) {S x₀ : ℝ} (hS : 0 ≤ S) (hx₀ : 0 < x₀) :
    ∃ c₀ D : ℝ, max 1 (24 * S) ≤ c₀ ∧ 0 ≤ D ∧
      ∀ {c x r : ℝ}, c₀ ≤ c → x₀ ≤ x → 0 ≤ r → r ≤ S →
        |kernelK w (c / 12 - r) (c * x ^ 2 / 3) / ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3))) -
            Real.exp (-4 * π * r * x) * (1 + ((6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * x -
              3 * (4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x)) / c)| ≤
          D * (Real.exp (-4 * π * r * x) * (r ^ 2 + r / x + 1 / x ^ 2 + r ^ 3 * x + r ^ 4 * x ^ 2)) / c ^ 2 := by
  set p : ℕ := w - 1
  obtain ⟨CI, hCI_pos, hI2⟩ := besselI_real_two_term p
  let α : ℝ := (2 * (p : ℝ) + 1) / 4
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let κ : ℝ := 3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π)
  let ℓ : ℝ := 6 * (p : ℝ) + 3
  let KA : ℝ := α * (α + 1) * 2 ^ (α + 2) * 144
  let E₁ : ℝ := 4 * CI / (2 * π / 3) ^ 2
  let E₂ : ℝ := 24 * |κ|
  let Cb : ℝ := 1 + |κ| / x₀ + E₁ / x₀ ^ 2 + E₂ * S / x₀
  let c₀ : ℝ := max (max 1 (24 * S)) (36 / (2 * π * x₀ / 3))
  have hℓ : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  have hKA : 0 ≤ KA := by dsimp [KA]; positivity
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp [E₂]; positivity
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  refine ⟨c₀, shiftConst ℓ κ KA E₁ E₂ S x₀ Cb, le_max_left _ _,
    shiftConst_nonneg hℓ hS hx₀ hKA hE₁ hE₂ hCb, fun {c x r} hc hx hr_nn hr_le => ?_⟩
  have hcm : max 1 (24 * S) ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * S ≤ c := (le_max_right _ _).trans hcm
  have hc36 : 36 / (2 * π * x₀ / 3) ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  let z₀ : ℝ := c * (2 * π * x / 3)
  have hz0_ge36 : 36 ≤ z₀ := by
    have h1 : 36 ≤ c * (2 * π * x₀ / 3) := (div_le_iff₀ (by positivity)).mp hc36
    have h2 : c * (2 * π * x₀ / 3) ≤ z₀ := by dsimp [z₀]; gcongr
    linarith
  have hz0_pos : 0 < z₀ := by linarith
  have hAs_pos : 0 < besselAs z₀ := besselAs_pos hz0_pos
  have h6w_eq : 6 * (w : ℝ) - 3 = ℓ := by
    have : (w : ℝ) = (p : ℝ) + 1 := by
      dsimp [p]; exact_mod_cast (Nat.sub_add_cancel hw).symm
    dsimp [ℓ]; linarith
  let u : ℝ := 12 * r / c
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ hc0]; linarith
  let rad : ℝ := Real.sqrt (1 - u)
  have hrad_ge : 1 / 2 ≤ rad := by
    dsimp [rad]; rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hrad_le1 : rad ≤ 1 := by
    dsimp [rad]; exact Real.sqrt_le_one.mpr (by linarith)
  have hrad_pos : 0 < rad := by linarith
  have hrad_sq : rad ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hK_c := kernelKC_shift_eq_besselIC' w hw hc0 hu1 (x : ℂ)
  dsimp only at hK_c
  rw [show ((c : ℂ) * (x : ℂ) ^ 2 / 3) = ((c * x ^ 2 / 3 : ℝ) : ℂ) by push_cast; ring,
    kernelKC_ofReal w hw] at hK_c
  have hzs_c : (rad : ℂ) * ((c : ℂ) * tipL (x : ℂ)) = ((rad * z₀ : ℝ) : ℂ) := by
    unfold tipL; dsimp [z₀]; push_cast; ring
  rw [hzs_c, besselIC_ofReal] at hK_c
  have hK_r : kernelK w (c / 12 - r) (c * x ^ 2 / 3) =
      (2 * x) ^ p * rad ^ (-(p : ℤ)) * besselI p (rad * z₀) := by
    have hc2 : ((kernelK w (c / 12 - r) (c * x ^ 2 / 3) : ℝ) : ℂ) =
        (((2 * x) ^ p * rad ^ (-(p : ℤ)) * besselI p (rad * z₀) : ℝ) : ℂ) := by
      simpa [p, u, rad] using hK_c
    exact Complex.ofReal_inj.mp hc2
  have hzs_ge18 : 18 ≤ rad * z₀ := by nlinarith
  have hzs_pos : 0 < rad * z₀ := by linarith
  have hAs_zs_pos : 0 < besselAs (rad * z₀) := besselAs_pos hzs_pos
  have has_ratio : besselAs (rad * z₀) / besselAs z₀ =
      rad ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 - rad) * z₀) := by
    unfold besselAs
    have hsq : Real.sqrt (2 * π * (rad * z₀)) = Real.sqrt (2 * π * z₀) * Real.sqrt rad := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hexp : Real.exp (rad * z₀) = Real.exp z₀ * Real.exp (-(1 - rad) * z₀) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq, hexp, Real.sqrt_eq_rpow rad, Real.rpow_neg hrad_pos.le]
    field_simp [(Real.rpow_pos_of_pos hrad_pos _).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * z₀)).ne', (Real.exp_pos z₀).ne']
  let A : ℝ := (1 - u) ^ (-α)
  let B : ℝ := Real.exp (-(1 - rad) * z₀)
  let C : ℝ := besselI p (rad * z₀) / besselAs (rad * z₀)
  have hA_eq : rad ^ (-(p : ℤ)) * rad ^ (-(1 / 2 : ℝ)) = A := by
    have hrp1 : rad ^ (-(p : ℤ)) * rad ^ (-(1 / 2 : ℝ)) = rad ^ (-((p : ℝ) + 1 / 2)) := by
      rw [← Real.rpow_intCast rad (-(p : ℤ)), ← Real.rpow_add hrad_pos]
      congr 1; push_cast; ring
    rw [hrp1]
    dsimp [A, rad, α]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  have hprod_eq : kernelK w (c / 12 - r) (c * x ^ 2 / 3) / ((2 * x) ^ p * besselAs z₀) =
      A * B * C := by
    rw [hK_r, ← hA_eq]
    dsimp [B, C]
    have h1 : (2 * x) ^ p * rad ^ (-(p : ℤ)) * besselI p (rad * z₀) / ((2 * x) ^ p * besselAs z₀) =
        rad ^ (-(p : ℤ)) * (besselAs (rad * z₀) / besselAs z₀) *
          (besselI p (rad * z₀) / besselAs (rad * z₀)) := by
      field_simp [(pow_pos (by positivity : 0 < 2 * x) p).ne', hAs_pos.ne', hAs_zs_pos.ne']
    rw [h1, has_ratio]; ring
  change |kernelK w (c / 12 - r) (c * x ^ 2 / 3) / ((2 * x) ^ p * besselAs z₀) -
      Real.exp (-4 * π * r * x) * (1 + ((6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * x -
        3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x)) / c)| ≤ _
  rw [hprod_eq]
  let a₁ : ℝ := ℓ * r
  let eA : ℝ := A - (1 + a₁ / c)
  have ha1_eq : α * u = a₁ / c := by dsimp [α, u, a₁, ℓ]; ring
  have heA : |eA| ≤ KA * r ^ 2 / c ^ 2 := by
    dsimp only [eA, A]
    rw [← ha1_eq]
    calc |(1 - u) ^ (-α) - (1 + α * u)|
        ≤ α * (α + 1) * 2 ^ (α + 2) * u ^ 2 := rpow_neg_alpha_two_term hα_pos hu0 hu1
      _ = KA * r ^ 2 / c ^ 2 := by dsimp [u, KA]; ring
  let q : ℝ := Real.exp (-4 * π * r * x)
  let b₁ : ℝ := -(12 * π * r ^ 2 * x)
  let eB : ℝ := B - q * (1 + b₁ / c)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hrx_nn : 0 ≤ r * x := mul_nonneg hr_nn hx0.le
  have h1rad : 1 - rad = u / (1 + rad) := by
    have hne : 1 + rad ≠ 0 := by linarith only [hrad_pos]
    have hmul : (1 - rad) * (1 + rad) = u := by
      have : (1 - rad) * (1 + rad) = 1 - rad ^ 2 := by ring
      linarith only [this, hrad_sq]
    exact eq_div_of_mul_eq hne hmul
  have hdiff_id : 1 - rad - u / 2 = u ^ 2 / (2 * (1 + rad) ^ 2) := by
    have hne : 1 + rad ≠ 0 := by linarith
    rw [h1rad]
    have : u / (1 + rad) - u / 2 = u * (1 - rad) / (2 * (1 + rad)) := by
      field_simp [hne]; ring
    rw [this, h1rad]; field_simp [hne]
  let δ : ℝ := (1 - rad - u / 2) * z₀
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; rw [hdiff_id]; positivity
  have hB_eq : B = q * Real.exp (-δ) := by
    dsimp [B, q, δ, u, z₀]
    rw [← Real.exp_add]; congr 1; field_simp [hc0.ne']; ring
  have hB0 : 0 ≤ B := by rw [hB_eq]; positivity
  have hBq : B ≤ q := by
    rw [hB_eq]
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc q * Real.exp (-δ) ≤ q * 1 := mul_le_mul_of_nonneg_left this hq0
      _ = q := mul_one q
  have heB : |eB| ≤ q * (512 * π ^ 2 * r ^ 4 * x ^ 2 + 200 * π * r ^ 3 * x) / c ^ 2 := by
    have hη3_id : 1 - rad - u / 2 - u ^ 2 / 8 = u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) := by
      have hne : 1 + rad ≠ 0 := by linarith
      rw [hdiff_id]
      have hnum : 4 - (1 + rad) ^ 2 = (1 - rad) * (3 + rad) := by ring
      calc u ^ 2 / (2 * (1 + rad) ^ 2) - u ^ 2 / 8
          = u ^ 2 * (4 - (1 + rad) ^ 2) / (8 * (1 + rad) ^ 2) := by field_simp [hne]; ring
        _ = u ^ 2 * ((1 - rad) * (3 + rad)) / (8 * (1 + rad) ^ 2) := by rw [hnum]
        _ = u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) := by rw [h1rad]; field_simp [hne]
    have hu2z : u ^ 2 / 8 * z₀ = 12 * π * r ^ 2 * x / c := by
      dsimp [u, z₀]; field_simp [hc0.ne']; ring
    have hη3_bd : 0 ≤ δ - 12 * π * r ^ 2 * x / c ∧
        δ - 12 * π * r ^ 2 * x / c ≤ 200 * π * r ^ 3 * x / c ^ 2 := by
      have heq : δ - 12 * π * r ^ 2 * x / c =
          (u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3)) * z₀ := by
        rw [← hu2z]; dsimp [δ]; rw [← hη3_id]; ring
      rw [heq]
      refine ⟨by positivity, ?_⟩
      have hfrac : (3 + rad) / (8 * (1 + rad) ^ 3) ≤ 4 / (8 * (3 / 2 : ℝ) ^ 3) := by
        have h1 : 3 + rad ≤ 4 := by linarith
        have h2 : (3 / 2 : ℝ) ^ 3 ≤ (1 + rad) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        exact div_le_div₀ (by norm_num) h1 (by positivity) (by linarith)
      calc u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) * z₀
          = u ^ 3 * z₀ * ((3 + rad) / (8 * (1 + rad) ^ 3)) := by ring
        _ ≤ u ^ 3 * z₀ * (4 / (8 * (3 / 2 : ℝ) ^ 3)) := by gcongr
        _ = (12 * r / c) ^ 3 * (c * (2 * π * x / 3)) * (4 / 27) := by dsimp [u, z₀]; ring
        _ = 512 / 3 * π * r ^ 3 * x / c ^ 2 := by field_simp [hc0.ne']; ring
        _ ≤ 200 * π * r ^ 3 * x / c ^ 2 := by
            have hnn : 0 ≤ π * r ^ 3 * x / c ^ 2 := by positivity
            have he1 : 512 / 3 * π * r ^ 3 * x / c ^ 2 =
                (512 / 3) * (π * r ^ 3 * x / c ^ 2) := by ring
            have he2 : 200 * π * r ^ 3 * x / c ^ 2 = 200 * (π * r ^ 3 * x / c ^ 2) := by ring
            linarith only [hnn, he1, he2]
    have hδ_le : δ ≤ 32 * π * r ^ 2 * x / c := by
      dsimp [δ]; rw [hdiff_id]
      have h1 : (3 / 2 : ℝ) ^ 2 ≤ (1 + rad) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hrad_ge]) 2
      calc u ^ 2 / (2 * (1 + rad) ^ 2) * z₀
          ≤ u ^ 2 / (2 * (3 / 2 : ℝ) ^ 2) * z₀ := by gcongr
        _ = (12 * r / c) ^ 2 / (9 / 2) * (c * (2 * π * x / 3)) := by dsimp [u, z₀]; ring
        _ = 64 / 3 * π * r ^ 2 * x / c := by field_simp [hc0.ne']; ring
        _ ≤ 32 * π * r ^ 2 * x / c := by
            have hnn : 0 ≤ π * r ^ 2 * x / c := by positivity
            have he1 : 64 / 3 * π * r ^ 2 * x / c = (64 / 3) * (π * r ^ 2 * x / c) := by ring
            have he2 : 32 * π * r ^ 2 * x / c = 32 * (π * r ^ 2 * x / c) := by ring
            linarith only [hnn, he1, he2]
    have hdiff_exp : |Real.exp (-δ) - (1 + b₁ / c)| ≤ δ ^ 2 / 2 + (δ - 12 * π * r ^ 2 * x / c) := by
      have h1 : Real.exp (-δ) - (1 + b₁ / c) =
          (Real.exp (-δ) - (1 - δ)) - (δ - 12 * π * r ^ 2 * x / c) := by dsimp [b₁]; ring
      rw [h1]
      exact (abs_sub _ _).trans (add_le_add (exp_neg_two_term hδ_nn) (by rw [abs_of_nonneg hη3_bd.1]))
    dsimp only [eB]
    rw [hB_eq, ← mul_sub, abs_mul, abs_of_nonneg hq0]
    calc q * |Real.exp (-δ) - (1 + b₁ / c)|
        ≤ q * (δ ^ 2 / 2 + (δ - 12 * π * r ^ 2 * x / c)) := mul_le_mul_of_nonneg_left hdiff_exp hq0
      _ ≤ q * ((32 * π * r ^ 2 * x / c) ^ 2 / 2 + 200 * π * r ^ 3 * x / c ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hη3_bd.2) hq0
          gcongr
      _ = q * (512 * π ^ 2 * r ^ 4 * x ^ 2 + 200 * π * r ^ 3 * x) / c ^ 2 := by
          field_simp; ring
  let c₁ : ℝ := -(κ / x)
  let eC : ℝ := C - (1 + c₁ / c)
  have hc1_eq : -(4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) = c₁ / c := by
    dsimp [z₀, c₁, κ]; field_simp [hc0.ne', hx0.ne', Real.pi_pos.ne']; ring
  have heC : |eC| ≤ (E₁ / x ^ 2 + E₂ * r / x) / c ^ 2 := by
    have h1 := hI2 hzs_ge18
    have hsplitC : eC = (C - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)))) +
        ((4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀))) := by
      dsimp only [eC]; rw [← hc1_eq]; ring
    rw [hsplitC]
    have hrad_inv : |1 - rad⁻¹| ≤ 2 * u := by
      have h1' : rad⁻¹ - 1 = (1 - rad) / rad := by field_simp [hrad_pos.ne']
      rw [abs_sub_comm, h1', abs_of_nonneg (div_nonneg (by linarith only [hrad_le1]) hrad_pos.le), h1rad, div_div]
      calc u / ((1 + rad) * rad) ≤ u / (1 * (1 / 2)) := by
            refine div_le_div_of_nonneg_left hu0 (by norm_num) ?_; nlinarith only [hrad_ge]
        _ = 2 * u := by ring
    have ht1 : |C - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)))| ≤ E₁ / x ^ 2 / c ^ 2 := by
      refine h1.trans ?_
      have hradz_sq : (1 / 4) * z₀ ^ 2 ≤ (rad * z₀) ^ 2 := by
        have h2 : (1 / 2) * z₀ ≤ rad * z₀ := mul_le_mul_of_nonneg_right hrad_ge hz0_pos.le
        have h3 := pow_le_pow_left₀ (by positivity) h2 2
        linarith [show ((1 / 2 : ℝ) * z₀) ^ 2 = (1 / 4) * z₀ ^ 2 by ring]
      calc CI / (rad * z₀) ^ 2
          ≤ CI / ((1 / 4) * z₀ ^ 2) :=
            div_le_div_of_nonneg_left hCI_pos.le (by positivity) hradz_sq
        _ = E₁ / x ^ 2 / c ^ 2 := by
            dsimp [E₁, z₀]
            field_simp [hc0.ne', hx0.ne']
    have ht2 : |(4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀))| ≤
        E₂ * r / x / c ^ 2 := by
      have hrew : (4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)) =
          (κ / (x * c)) * (1 - rad⁻¹) := by
        dsimp [z₀, κ]; field_simp [hc0.ne', hx0.ne', Real.pi_pos.ne', hrad_pos.ne']; ring
      rw [hrew, abs_mul, abs_div, abs_of_pos (by positivity : 0 < x * c)]
      calc |κ| / (x * c) * |1 - rad⁻¹| ≤ |κ| / (x * c) * (2 * u) := by gcongr
        _ = E₂ * r / x / c ^ 2 := by dsimp [u, E₂]; field_simp; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ E₁ / x ^ 2 / c ^ 2 + E₂ * r / x / c ^ 2 := add_le_add ht1 ht2
      _ = (E₁ / x ^ 2 + E₂ * r / x) / c ^ 2 := by ring
  have hCb' : |C| ≤ Cb := by
    have hCe : C = 1 + c₁ / c + eC := by dsimp only [eC]; ring
    rw [hCe]
    have hxi : 1 / x ≤ 1 / x₀ := one_div_le_one_div_of_le hx₀ hx
    have h1 : |1 + c₁ / c| ≤ 1 + |κ| / x₀ := by
      have : |c₁ / c| ≤ |κ| / x₀ := by
        rw [abs_div, abs_of_pos hc0]
        dsimp only [c₁]
        rw [abs_neg, abs_div, abs_of_pos hx0]
        calc |κ| / x / c ≤ |κ| / x := div_le_self (by positivity) hc1
          _ ≤ |κ| / x₀ := div_le_div_of_nonneg_left (abs_nonneg _) hx₀ hx
      calc |1 + c₁ / c| ≤ |(1 : ℝ)| + |c₁ / c| := abs_add_le _ _
        _ ≤ 1 + |κ| / x₀ := by rw [abs_one]; linarith
    have h2 : |eC| ≤ E₁ / x₀ ^ 2 + E₂ * S / x₀ := by
      refine heC.trans ?_
      have hc2 : 1 ≤ c ^ 2 := by nlinarith
      have hx2 : E₁ / x ^ 2 ≤ E₁ / x₀ ^ 2 :=
        div_le_div_of_nonneg_left hE₁ (by positivity) (pow_le_pow_left₀ hx₀.le hx 2)
      have hrx : E₂ * r / x ≤ E₂ * S / x₀ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr_le hE₂) hx₀ hx
      calc (E₁ / x ^ 2 + E₂ * r / x) / c ^ 2 ≤ E₁ / x ^ 2 + E₂ * r / x :=
            div_le_self (by positivity) hc2
        _ ≤ _ := add_le_add hx2 hrx
    calc |1 + c₁ / c + eC| ≤ |1 + c₁ / c| + |eC| := abs_add_le _ _
      _ ≤ Cb := by dsimp only [Cb]; linarith
  have hfinal := shift_assemble (ℓ := ℓ) (κ := κ) (KA := KA) (E₁ := E₁) (E₂ := E₂) (S := S) (x₀ := x₀)
    (Cb := Cb) (q := q) (r := r) (x := x) (c := c) (eA := eA) (eB := eB) (eC := eC) (A := A) (B := B)
    (C := C) hℓ hq0 hr_nn hr_le hx₀ hx hc1 hKA hE₁ hE₂ hCb
    (by dsimp only [eA, a₁]; ring) (by dsimp only [eB, b₁]; ring) (by dsimp only [eC, c₁]; ring)
    heA heB hB0 hBq heC hCb'
  have hrhs : q * (1 + (ℓ * r + (-(12 * π * r ^ 2 * x)) + (-(κ / x))) / c) =
      Real.exp (-4 * π * r * x) * (1 + ((6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * x -
        3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x)) / c) := by
    rw [h6w_eq]
    dsimp only [q, κ]
    rw [show 3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x) = 3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π) / x by
      rw [div_div]]
    ring
  rw [hrhs] at hfinal
  exact hfinal

/-- `e^{-4π t} t^n ≤ n!` for `t ≥ 0`. -/
lemma exp_neg_mul_pow_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-4 * π * t) * t ^ n ≤ (n.factorial : ℝ) := by
  have h1 : t ^ n ≤ (4 * π * t) ^ n := by
    refine pow_le_pow_left₀ ht ?_ n
    nlinarith [Real.pi_gt_three]
  have h2 : (4 * π * t) ^ n / (n.factorial : ℝ) ≤ Real.exp (4 * π * t) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by positivity
  rw [div_le_iff₀ hf] at h2
  have he : Real.exp (-4 * π * t) * Real.exp (4 * π * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-4 * π * t) * t ^ n ≤ Real.exp (-4 * π * t) * (4 * π * t) ^ n :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-4 * π * t) * (Real.exp (4 * π * t) * n.factorial) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = n.factorial := by rw [← mul_assoc, he, one_mul]

/-- The weighted polynomial of `kernelK_shift_expansion` is `O(x⁻²)`:
`e^{-4π r x} (r² + r/x + x⁻² + r³ x + r⁴ x²) ≤ 34 / x²`. -/
lemma exp_mul_poly_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    Real.exp (-4 * π * r * x) * (r ^ 2 + r / x + 1 / x ^ 2 + r ^ 3 * x + r ^ 4 * x ^ 2) ≤ 34 / x ^ 2 := by
  have ht : 0 ≤ r * x := mul_nonneg hr hx.le
  have hq : Real.exp (-4 * π * r * x) = Real.exp (-4 * π * (r * x)) := by congr 1; ring
  have e0 : Real.exp (-4 * π * (r * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have e1 := exp_neg_mul_pow_le ht 1
  have e2 := exp_neg_mul_pow_le ht 2
  have e3 := exp_neg_mul_pow_le ht 3
  have e4 := exp_neg_mul_pow_le ht 4
  rw [show (((1 : ℕ).factorial : ℕ) : ℝ) = 1 by norm_num, pow_one] at e1
  rw [show (((2 : ℕ).factorial : ℕ) : ℝ) = 2 by norm_num] at e2
  rw [show (((3 : ℕ).factorial : ℕ) : ℝ) = 6 by norm_num] at e3
  rw [show (((4 : ℕ).factorial : ℕ) : ℝ) = 24 by norm_num] at e4
  set q := Real.exp (-4 * π * (r * x))
  rw [hq]
  have hx2 : 0 < x ^ 2 := by positivity
  have key : q * (r ^ 2 + r / x + 1 / x ^ 2 + r ^ 3 * x + r ^ 4 * x ^ 2) =
      (q * (r * x) ^ 2 + q * (r * x) + q + q * (r * x) ^ 3 + q * (r * x) ^ 4) / x ^ 2 := by
    field_simp
  rw [key]
  exact div_le_div_of_nonneg_right (by linarith) hx2.le

/-- Per-shift expansion with decay: the error is `≤ D' / (c² x²)`, uniformly in `r ∈ [0, S]`. -/
theorem kernelK_shift_expansion_decay (w : ℕ) (hw : 1 ≤ w) {S x₀ : ℝ} (hS : 0 ≤ S) (hx₀ : 0 < x₀) :
    ∃ c₀ D : ℝ, max 1 (24 * S) ≤ c₀ ∧ 0 ≤ D ∧
      ∀ {c x r : ℝ}, c₀ ≤ c → x₀ ≤ x → 0 ≤ r → r ≤ S →
        |kernelK w (c / 12 - r) (c * x ^ 2 / 3) / ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3))) -
            Real.exp (-4 * π * r * x) * (1 + ((6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * x -
              3 * (4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x)) / c)| ≤
          D / (c ^ 2 * x ^ 2) := by
  obtain ⟨c₀, D, hc₀, hD, h⟩ := kernelK_shift_expansion w hw hS hx₀
  refine ⟨c₀, 34 * D, hc₀, by positivity, fun {c x r} hc hx hr hrS => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hc0 : 0 < c := by
    have : 1 ≤ c := (le_max_left _ _).trans (hc₀.trans hc)
    linarith
  refine (h hc hx hr hrS).trans ?_
  have := exp_mul_poly_le hr hx0
  calc D * (Real.exp (-4 * π * r * x) * (r ^ 2 + r / x + 1 / x ^ 2 + r ^ 3 * x + r ^ 4 * x ^ 2)) / c ^ 2
      ≤ D * (34 / x ^ 2) / c ^ 2 := by gcongr
    _ = 34 * D / (c ^ 2 * x ^ 2) := by field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuWeightShift.kernelK_shift_expansion_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelK_shift_expansion_decay

end FormalResearch.ModularBootstrap.FiveTerm.CtuWeightShift
