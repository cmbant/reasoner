module

public import FormalResearch.SignUncertainty.FctCeMainCE
public import FormalResearch.SignUncertainty.Headlines

/-!
# Headline `thm:intro-radii` and `thm:unconditioned-airy`: five-term and Airy-order radii (Paper I)

Source: `CFT/sign_uncertainty/paper/general_theorems.tex`, `thm:ct-upper` (aliases `thm:intro-radii`, `thm:ct-lower`,
`gt:7.9`, `cor:fourier-radii`, `gt:7.12`, `thm:ce-radius`), parts (i)–(iii), and `thm:unconditioned-airy`.

* Parts (i)–(ii), the two-sided five-term bounds for `T_c^{±1}`, `T_c^{CE}` at real `c` and for the integer-`d` radii
  (with the asymmetric log-free lower remainder `C c^{-1}` / `C d^{-1}` and `optimalSchwartzCERadius d = optimalL1CERadius d`
  for every `d ≥ 1`), are `ct_upper` (`FctCeMainCE.lean`), unconditional.
* Part (iii), the `O(1)` Airy-order law in every integer dimension `d ≥ 2`, the square-root expansion
  `r(d)/√d = 1/π + |a₁|(6π)^{-1/3} d^{-2/3} + O(d^{-1})` for all three radii (`radius_div_sqrt_airy_order`),
  and the volume of the Cohn-Elkies ball, combines `thm_intro_radii` (`Headlines.lean`) with the nonnegativity lemmas
  `aSignPos_nonneg`, `aSignNeg_nonneg`, `optimalCERadius_pos_and_bound_ge`.
* `thm_unconditioned_airy`: `thm:unconditioned-airy` (real-`c` Airy-order bounds for `T_c^±`, `T_c^{CE}`,
  `0 ≤ T_c^{CE} - T_c^- = O(1)`, integer-`d ≥ 2` Hankel identifications, `r(d)/√d` expansions, and
  `log V_CE(d)`). Note: the real-`c` bound for `T_c^{CE}` is deduced here from `ct_upper` (i), whereas the paper's proof
  obtains it from the one-level lift independently of the five-term expansion.

The density formulas and radius differences of the introduction (`gt:7.12a`, `eq:ce-density-exact`,
`eq:ce-density-ratios`, `eq:ce-radius-differences`) are in `CeDensity.lean`.

Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctSym FormalResearch.CohnElkies FormalResearch.Special
open scoped Real

/-! ### Square-root Airy-order expansion `r(d)/√d = 1/π + |a₁|(6π)^{-1/3} d^{-2/3} + O(d^{-1})` -/

/-- Constant identity connecting `|a₁|(6π)^{-1/3}` and `A = |a₁|/β₁`:
`(2 / π) * (6π)^{-1/3} = 2 * (1/2)^{1/3} / β₁`. -/
lemma two_div_pi_mul_six_pi_rpow :
    (2 / π) * (6 * π) ^ (-(1 / 3 : ℝ)) = 2 * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) / hankelBeta1 := by
  have hπ : 0 < π := Real.pi_pos
  have hβ : 0 < hankelBeta1 := hankelBeta1_pos
  have hlhs_nn : 0 ≤ (2 / π) * (6 * π) ^ (-(1 / 3 : ℝ)) := by positivity
  have hrhs_nn : 0 ≤ 2 * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) / hankelBeta1 := by positivity
  refine (pow_left_inj₀ hlhs_nn hrhs_nn (show (3 : ℕ) ≠ 0 by decide)).mp ?_
  rw [mul_pow, div_pow, div_pow, mul_pow, hankelBeta1_cube, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h1 : ((6 * π) ^ (-(1 / 3 : ℝ))) ^ 3 = (6 * π)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 6 * π),
      show (-(1 / 3 : ℝ)) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [h1, h2]
  field_simp
  ring

/-- Algebraic relation between `airyOrderModel d` and `1/π + |a₁|(6π)^{-1/3} d^{-2/3}` for `d > 0`. -/
lemma two_div_d_mul_airyOrderModel {d : ℕ} (hd : 2 ≤ d) :
    (2 / (d : ℝ)) * airyOrderModel d =
      1 / π ^ 2 + (2 / π) * (|airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ))) * (d : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold airyOrderModel airyOrderCoeff
  have hsplit : ((d : ℝ) / 2) ^ (1 / 3 : ℝ) = (d : ℝ) ^ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [div_eq_mul_one_div, Real.mul_rpow hd0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hexp : (d : ℝ)⁻¹ * (d : ℝ) ^ (1 / 3 : ℝ) = (d : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hd0]
    norm_num
  have hconst := two_div_pi_mul_six_pi_rpow
  rw [mul_add, hsplit]
  have h1 : (2 / (d : ℝ)) * ((d : ℝ) / (2 * π ^ 2)) = 1 / π ^ 2 := by
    field_simp
  have h2 : (2 / (d : ℝ)) * (|airyZero 1| / hankelBeta1 * ((d : ℝ) ^ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (1 / 3 : ℝ))) =
      |airyZero 1| * (2 * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) / hankelBeta1) * ((d : ℝ)⁻¹ * (d : ℝ) ^ (1 / 3 : ℝ)) := by
    ring
  rw [h1, h2, ← hconst, hexp]
  ring

/-- From `0 ≤ r d` and `|r(d)²/2 - airyOrderModel d| ≤ C` for all `d ≥ 2`, dividing the exact difference of squares
gives `|r(d)/√d - (1/π + |a₁|(6π)^{-1/3} d^{-2/3})| ≤ C' d^{-1}` for all `d ≥ 2`. -/
lemma radius_div_sqrt_airy_order {r : ℕ → ℝ} (hr_nn : ∀ d : ℕ, 2 ≤ d → 0 ≤ r d)
    (hr_sq : ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → |r d ^ 2 / 2 - airyOrderModel d| ≤ C) :
    ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |r d / Real.sqrt d - (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤
        C * (d : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀⟩ := hr_sq
  set B : ℝ := |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) with hB
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨π * (2 * |C₀| + B ^ 2), fun d hd => ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hπ : 0 < π := Real.pi_pos
  set x : ℝ := r d / Real.sqrt d with hx
  set y : ℝ := 1 / π + B * (d : ℝ) ^ (-(2 / 3 : ℝ)) with hy
  have hx_nn : 0 ≤ x := div_nonneg (hr_nn d hd) (Real.sqrt_nonneg _)
  have hy_ge : 1 / π ≤ y := by
    rw [hy]
    have : 0 ≤ B * (d : ℝ) ^ (-(2 / 3 : ℝ)) := mul_nonneg hB_nn (Real.rpow_nonneg hd0.le _)
    linarith
  have hsum_ge : 1 / π ≤ x + y := by linarith
  have hsum_pos : 0 < x + y := lt_of_lt_of_le (by positivity) hsum_ge
  have hx_sq : x ^ 2 = (2 / (d : ℝ)) * (r d ^ 2 / 2) := by
    rw [hx, div_pow, Real.sq_sqrt hd0.le]
    ring
  have hy_sq : y ^ 2 = 1 / π ^ 2 + (2 / π) * B * (d : ℝ) ^ (-(2 / 3 : ℝ)) + B ^ 2 * (d : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have hpow : ((d : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 = (d : ℝ) ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
    rw [hy]
    linear_combination B ^ 2 * hpow
  have hdiff_sq : x ^ 2 - y ^ 2 =
      (2 / (d : ℝ)) * (r d ^ 2 / 2 - airyOrderModel d) - B ^ 2 * (d : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [hx_sq, hy_sq, mul_sub, two_div_d_mul_airyOrderModel hd, ← hB]
    ring
  have h43_le : (d : ℝ) ^ (-(4 / 3 : ℝ)) ≤ (d : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hnum : |x ^ 2 - y ^ 2| ≤ (2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹ := by
    rw [hdiff_sq]
    have h1 := abs_sub ((2 / (d : ℝ)) * (r d ^ 2 / 2 - airyOrderModel d)) (B ^ 2 * (d : ℝ) ^ (-(4 / 3 : ℝ)))
    have h2 : |(2 / (d : ℝ)) * (r d ^ 2 / 2 - airyOrderModel d)| ≤ 2 * |C₀| * (d : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (d : ℝ))]
      have hC := (hC₀ d hd).trans (le_abs_self C₀)
      calc (2 / (d : ℝ)) * |r d ^ 2 / 2 - airyOrderModel d| ≤ (2 / (d : ℝ)) * |C₀| :=
            mul_le_mul_of_nonneg_left hC (by positivity)
        _ = 2 * |C₀| * (d : ℝ)⁻¹ := by ring
    have h3 : |B ^ 2 * (d : ℝ) ^ (-(4 / 3 : ℝ))| ≤ B ^ 2 * (d : ℝ)⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg hd0.le _))]
      exact mul_le_mul_of_nonneg_left h43_le (sq_nonneg B)
    linarith
  have hdiv : x - y = (x ^ 2 - y ^ 2) / (x + y) := by
    have : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    rw [this, mul_div_cancel_right₀ _ hsum_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
  have hinv_le : (2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹ ≤ π * (2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹ * (x + y) := by
    have hfac : 1 ≤ π * (x + y) := by
      have := mul_le_mul_of_nonneg_left hsum_ge hπ.le
      rwa [mul_one_div_cancel hπ.ne'] at this
    have hnn : 0 ≤ (2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹ := by positivity
    calc (2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹ = ((2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹) * 1 := (mul_one _).symm
      _ ≤ ((2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹) * (π * (x + y)) := mul_le_mul_of_nonneg_left hfac hnn
      _ = π * (2 * |C₀| + B ^ 2) * (d : ℝ)⁻¹ * (x + y) := by ring
  exact hnum.trans hinv_le

/-- `A_sign^+(d) / √d = 1/π + |a₁|(6π)^{-1/3} d^{-2/3} + O(d^{-1})` for every integer `d ≥ 2`. -/
theorem aSignPos_div_sqrt_airy_order :
    ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |aSignPos d / Real.sqrt d - (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤
        C * (d : ℝ)⁻¹ :=
  radius_div_sqrt_airy_order (fun d _ => aSignPos_nonneg d) thm_intro_radii_sign.1

/-- `A_sign^-(d) / √d = 1/π + |a₁|(6π)^{-1/3} d^{-2/3} + O(d^{-1})` for every integer `d ≥ 2`. -/
theorem aSignNeg_div_sqrt_airy_order :
    ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |aSignNeg d / Real.sqrt d - (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤
        C * (d : ℝ)⁻¹ :=
  radius_div_sqrt_airy_order (fun d _ => aSignNeg_nonneg d) thm_intro_radii_sign.2

/-- `r_CE(d) / √d = 1/π + |a₁|(6π)^{-1/3} d^{-2/3} + O(d^{-1})` for every integer `d ≥ 2`. -/
theorem optimalL1CERadius_div_sqrt_airy_order :
    ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |optimalL1CERadius d / Real.sqrt d -
          (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤
        C * (d : ℝ)⁻¹ :=
  radius_div_sqrt_airy_order
    (fun d hd => (optimalCERadius_pos_and_bound_ge (by omega : 1 ≤ d)).2.1.le)
    thm_intro_radii_ce.1

/-- For every integer `d ≥ 2`, `A_sign^-(d)²/2 = T_{d/2}^{-1}` (combining `hankel_euclid_dictionary`
with `hankelAttainment_proved` and `hankelExactOrigin_proved` at `sites = ∅`). -/
theorem aSignNeg_sq_div_two_eq_hankelT (d : ℕ) (hd : 2 ≤ d) :
    aSignNeg d ^ 2 / 2 = hankelT (-1) ((d : ℝ) / 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_half : (1 / 2 : ℝ) < (d : ℝ) / 2 := by linarith
  rw [(hankel_euclid_dictionary d hd).2]
  -- Nonemptiness of `T_{d/2}^CE` from `0 < r_CE(d)²/2 = T_{d/2}^CE`
  have hr_pos : 0 < optimalL1CERadius d := (optimalCERadius_pos_and_bound_ge (by omega : 1 ≤ d)).2.1
  have hce_pos : 0 < hankelTCE ((d : ℝ) / 2) := by
    rw [← ce_radius d hd]; positivity
  have hce_ne : {T : ℝ | ∃ h g, IsHankelCEFeasible ((d : ℝ) / 2) T h g}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : hankelTCE ((d : ℝ) / 2) = 0 := by unfold hankelTCE; rw [hemp, Real.sInf_empty]
    linarith
  obtain ⟨T₀, h₀, g₀, H₀⟩ := hce_ne
  have hfeas₀ : IsHankelFeasible ((d : ℝ) / 2) (-1) T₀ (fun s => (g₀ s + -h₀ s) / 2) :=
    ceFeasible_negProj_feasible hc_half H₀ (ce_nonzero_neg hc_half H₀)
  obtain ⟨Tm, fm, hmin⟩ := hankelAttainment_proved ((d : ℝ) / 2) hc_half (-1) (Or.inr rfl) ∅
    (by simp) ⟨T₀, _, hfeas₀, by simp⟩
  have hf0 : fm 0 = 0 :=
    hankelExactOrigin_proved ((d : ℝ) / 2) hc_half (-1) (Or.inr rfl) ∅ (by simp) Tm fm hmin
  have hleast : IsLeast {T : ℝ | ∃ f, IsHankelFeasible ((d : ℝ) / 2) (-1) T f} Tm :=
    ⟨⟨fm, hmin.feasible⟩, fun T ⟨f, hf⟩ => hmin.least T f hf (by simp)⟩
  have hleast0 : IsLeast {T : ℝ | ∃ f, IsHankelFeasible ((d : ℝ) / 2) (-1) T f ∧ f 0 = 0} Tm :=
    ⟨⟨fm, hmin.feasible, hf0⟩, fun T ⟨f, hf, _⟩ => hleast.2 ⟨f, hf⟩⟩
  unfold hankelT0 hankelT
  rw [hleast0.csInf_eq, hleast.csInf_eq]

/-! ### Headline `thm:intro-radii` (= `thm:ct-upper`, parts (i)–(iii)) -/

/-- **`thm:intro-radii`** (`thm:ct-upper`, parts (i)–(iii); `general_theorems.tex`), unconditional.

Preamble: `optimalSchwartzCERadius d = optimalL1CERadius d` for every integer `d ≥ 1`.
(i) For `ε = ±1` and real `c ≥ c₀`: `Δ₅^ε(c) - C c^{-1} ≤ T_c^ε ≤ Δ₅^ε(c) + C c^{-3/4}`; the same two-sided bound for the
Cohn-Elkies threshold `T_c^{CE}` (`ε = -1`), `0 ≤ T_c^{CE} - T_c^- ≤ C c^{-3/4}`, and
`|T_c^{+1} - T_c^{-1} - (-1/π + π A c^{-2/3})| ≤ C c^{-3/4}`.
(ii) For integer `d ≥ 2c₀` with `c = d/2`: the asymmetric bounds
`Δ₅^ε(c) - C d⁻¹ ≤ A_sign^ε(d)²/2 ≤ Δ₅^ε(c) + C d^{-3/4}` and
`Δ₅^-(c) - C d⁻¹ ≤ r_CE(d)²/2 ≤ Δ₅^-(c) + C d^{-3/4}`,
and `0 ≤ r_CE(d)² - A_sign^-(d)² ≤ C d^{-3/4}`, `0 ≤ r_CE(d) - A_sign^-(d) ≤ C d^{-5/4}`.
(iii) For every integer `d ≥ 2`: `A_sign^±(d)²/2` and `r_CE(d)²/2` equal `d/(2π²) + A (d/2)^{1/3} + O(1)`;
`A_sign^±(d)/√d` and `r_CE(d)/√d` equal `1/π + |a₁|(6π)^{-1/3} d^{-2/3} + O(d^{-1})`; and the Cohn-Elkies
ball volume has the Airy-order expansion of `thm_intro_radii_ce`.

Here `Δ₅^ε(c) = c/π² + A c^{1/3} + c₀^ε + c₁^{Langer} c^{-1/3} + d₂^{*,ε} c^{-2/3}` (`ctDelta5`), `A = |a₁|/β₁`. -/
theorem thm_intro_radii_five_term :
    (
    (∀ d : ℕ, 1 ≤ d → optimalSchwartzCERadius d = optimalL1CERadius d) ∧
    (∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 < C ∧
    (∀ c : ℝ, c₀ ≤ c →
      (∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        ctDelta5 ε c - C * c⁻¹ ≤ hankelT ε c ∧
          hankelT ε c ≤ ctDelta5 ε c + C * c ^ (-(3 / 4 : ℝ))) ∧
      (ctDelta5 (-1) c - C * c⁻¹ ≤ hankelTCE c ∧
        hankelTCE c ≤ ctDelta5 (-1) c + C * c ^ (-(3 / 4 : ℝ))) ∧
      (0 ≤ hankelTCE c - hankelT (-1) c ∧ hankelTCE c - hankelT (-1) c ≤ C * c ^ (-(3 / 4 : ℝ))) ∧
      |hankelT 1 c - hankelT (-1) c - (-(1 / π) + π * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)))|
        ≤ C * c ^ (-(3 / 4 : ℝ))) ∧
    (∀ d : ℕ, 2 * c₀ ≤ (d : ℝ) →
      (ctDelta5 1 ((d : ℝ) / 2) - C * (d : ℝ)⁻¹ ≤ aSignPos d ^ 2 / 2 ∧
        aSignPos d ^ 2 / 2 ≤ ctDelta5 1 ((d : ℝ) / 2) + C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (ctDelta5 (-1) ((d : ℝ) / 2) - C * (d : ℝ)⁻¹ ≤ aSignNeg d ^ 2 / 2 ∧
        aSignNeg d ^ 2 / 2 ≤ ctDelta5 (-1) ((d : ℝ) / 2) + C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (ctDelta5 (-1) ((d : ℝ) / 2) - C * (d : ℝ)⁻¹ ≤ optimalL1CERadius d ^ 2 / 2 ∧
        optimalL1CERadius d ^ 2 / 2 ≤ ctDelta5 (-1) ((d : ℝ) / 2) + C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (0 ≤ optimalL1CERadius d ^ 2 - aSignNeg d ^ 2 ∧
        optimalL1CERadius d ^ 2 - aSignNeg d ^ 2 ≤ C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (0 ≤ optimalL1CERadius d - aSignNeg d ∧
        optimalL1CERadius d - aSignNeg d ≤ C * (d : ℝ) ^ (-(5 / 4 : ℝ)))))) ∧
    (
    ((∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → |aSignPos d ^ 2 / 2 - airyOrderModel d| ≤ C) ∧
      (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → |aSignNeg d ^ 2 / 2 - airyOrderModel d| ≤ C)) ∧

      (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → |optimalL1CERadius d ^ 2 / 2 - airyOrderModel d| ≤ C) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ d : ℕ, 2 ≤ d →
        c₁ * ((π * (d : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.exp 1 / (2 * π)) ^ ((d : ℝ) / 2) *
            Real.exp (π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ))) ≤
          (volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2)) ∧
        (volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2)) ≤
          c₂ * ((π * (d : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.exp 1 / (2 * π)) ^ ((d : ℝ) / 2) *
            Real.exp (π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ)))) ∧
      (∃ C' : ℝ, ∀ d : ℕ, 2 ≤ d →
        |Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
          (((d : ℝ) / 2) * Real.log (Real.exp 1 / (2 * π)) +
            π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) - (1 / 2 : ℝ) * Real.log (d : ℝ))| ≤ C')) ∧
    (
    (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |aSignPos d / Real.sqrt d -
        (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤ C * (d : ℝ)⁻¹) ∧
    (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |aSignNeg d / Real.sqrt d -
        (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤ C * (d : ℝ)⁻¹) ∧
    (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |optimalL1CERadius d / Real.sqrt d -
        (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤ C * (d : ℝ)⁻¹)) :=
  ⟨ct_upper, thm_intro_radii, aSignPos_div_sqrt_airy_order, aSignNeg_div_sqrt_airy_order,
    optimalL1CERadius_div_sqrt_airy_order⟩

/-- info: 'FormalResearch.SignUncertainty.thm_intro_radii_five_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.thm_intro_radii_five_term

/-! ### `thm:unconditioned-airy`: Unconditioned Airy-order radii -/

/-- **`thm:unconditioned-airy`** (`general_theorems.tex`, Corollary: Unconditioned Airy-order radii), unconditional.

1. For real `c ≥ c₀`: `T_c^+`, `T_c^-`, `T_c^{CE} = c/π² + A c^{1/3} + O(1)` and `0 ≤ T_c^{CE} - T_c^- = O(1)`.
2. For every integer `d ≥ 2`: `A_sign^+(d)²/2 = T_{d/2}^+`, `A_sign^-(d)²/2 = T_{d/2}^-`,
   `r_CE^Schwartz(d) = r_CE^{L¹}(d)` and `r_CE^Schwartz(d)²/2 = T_{d/2}^{CE}`.
3. For every integer `d ≥ 2`: `r(d)/√d = 1/π + |a₁|(6π)^{-1/3} d^{-2/3} + O(d^{-1})` for all three radii.
4. For every integer `d ≥ 2` with `c = d/2`:
   `log V_CE(d) = c log(e/(2π)) + π² A c^{1/3} - (1/2) log c + O(1)`.

Note: this derivation deduces the real-`c` `T_c^{CE}` bound from `ct_upper` (i), whereas the paper's proof obtains it
independently of the five-term expansion via the one-level lift. -/
theorem thm_unconditioned_airy :
    (∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 ≤ C ∧ ∀ c : ℝ, c₀ ≤ c →
      |hankelT 1 c - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ))| ≤ C ∧
      |hankelT (-1) c - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ))| ≤ C ∧
      |hankelTCE c - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ))| ≤ C ∧
      (0 ≤ hankelTCE c - hankelT (-1) c ∧ hankelTCE c - hankelT (-1) c ≤ C)) ∧
    (∀ d : ℕ, 2 ≤ d →
      aSignPos d ^ 2 / 2 = hankelT 1 ((d : ℝ) / 2) ∧
      aSignNeg d ^ 2 / 2 = hankelT (-1) ((d : ℝ) / 2) ∧
      optimalSchwartzCERadius d = optimalL1CERadius d ∧
      optimalSchwartzCERadius d ^ 2 / 2 = hankelTCE ((d : ℝ) / 2)) ∧
    ((∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
        |aSignPos d / Real.sqrt d -
          (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤ C * (d : ℝ)⁻¹) ∧
     (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
        |aSignNeg d / Real.sqrt d -
          (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤ C * (d : ℝ)⁻¹) ∧
     (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
        |optimalSchwartzCERadius d / Real.sqrt d -
          (1 / π + |airyZero 1| * (6 * π) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (-(2 / 3 : ℝ)))| ≤ C * (d : ℝ)⁻¹)) ∧
    (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      |Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalSchwartzCERadius d / 2))) -
        (((d : ℝ) / 2) * Real.log (Real.exp 1 / (2 * π)) +
          π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) -
          (1 / 2 : ℝ) * Real.log ((d : ℝ) / 2))| ≤ C) := by
  refine ⟨?_, ?_, ⟨aSignPos_div_sqrt_airy_order, aSignNeg_div_sqrt_airy_order, ?_⟩, ?_⟩
  · -- Part 1: real-`c` Airy-order bounds from `ct_upper` (i)
    obtain ⟨-, c₀, C, hc₀, hC, hreal, -⟩ := ct_upper
    set B : ℝ := |ctKappa 1| + |ctKappa (-1)| + |ctC1Langer| + |ctD2star 1| + |ctD2star (-1)| + C with hB
    refine ⟨c₀, B, hc₀, by positivity, fun c hc => ?_⟩
    have hc1 : 1 ≤ c := hc₀.trans hc
    have hc0 : 0 < c := by linarith
    have hinv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have h34_le : c ^ (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have h13_le : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have h23_le : c ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have hdelta : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        |ctDelta5 ε c - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ))| ≤ B - C := by
      intro ε hε
      have hsub : ctDelta5 ε c - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ)) =
          ctKappa ε + ctC1Langer * c ^ (-(1 / 3 : ℝ)) + ctD2star ε * c ^ (-(2 / 3 : ℝ)) := by
        unfold ctDelta5; ring
      rw [hsub]
      have h1 : |ctC1Langer * c ^ (-(1 / 3 : ℝ))| ≤ |ctC1Langer| := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
        exact mul_le_of_le_one_right (abs_nonneg _) h13_le
      have h2 : |ctD2star ε * c ^ (-(2 / 3 : ℝ))| ≤ |ctD2star ε| := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
        exact mul_le_of_le_one_right (abs_nonneg _) h23_le
      have htri1 := abs_add_le (ctKappa ε + ctC1Langer * c ^ (-(1 / 3 : ℝ))) (ctD2star ε * c ^ (-(2 / 3 : ℝ)))
      have htri2 := abs_add_le (ctKappa ε) (ctC1Langer * c ^ (-(1 / 3 : ℝ)))
      rcases hε with rfl | rfl <;>
        linarith [abs_nonneg (ctKappa 1), abs_nonneg (ctKappa (-1)),
          abs_nonneg (ctD2star 1), abs_nonneg (ctD2star (-1))]
    have hcombine : ∀ {ε x : ℝ}, (ε = 1 ∨ ε = -1) →
        ctDelta5 ε c - C * c⁻¹ ≤ x → x ≤ ctDelta5 ε c + C * c ^ (-(3 / 4 : ℝ)) →
        |x - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ))| ≤ B := by
      intro ε x hε hlo hhi
      have hdx : |x - ctDelta5 ε c| ≤ C := by
        rw [abs_le]
        have h1 : C * c⁻¹ ≤ C := mul_le_of_le_one_right hC.le hinv_le
        have h2 : C * c ^ (-(3 / 4 : ℝ)) ≤ C := mul_le_of_le_one_right hC.le h34_le
        constructor <;> linarith
      have hd5 := hdelta ε hε
      have htri := abs_add_le (x - ctDelta5 ε c) (ctDelta5 ε c - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ)))
      have hsplit : x - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ)) =
          (x - ctDelta5 ε c) + (ctDelta5 ε c - (c / π ^ 2 + airyOrderCoeff * c ^ (1 / 3 : ℝ))) := by ring
      rw [hsplit]
      linarith
    obtain ⟨hT, hCE, hdiff, -⟩ := hreal c hc
    refine ⟨hcombine (Or.inl rfl) (hT 1 (Or.inl rfl)).1 (hT 1 (Or.inl rfl)).2,
      hcombine (Or.inr rfl) (hT (-1) (Or.inr rfl)).1 (hT (-1) (Or.inr rfl)).2,
      hcombine (Or.inr rfl) hCE.1 hCE.2, hdiff.1, ?_⟩
    have h1 : C * c ^ (-(3 / 4 : ℝ)) ≤ C := mul_le_of_le_one_right hC.le h34_le
    have hCB : C ≤ B := by
      rw [hB]
      linarith [abs_nonneg (ctKappa 1), abs_nonneg (ctKappa (-1)), abs_nonneg ctC1Langer,
        abs_nonneg (ctD2star 1), abs_nonneg (ctD2star (-1))]
    linarith [hdiff.2]
  · -- Part 2: integer `d ≥ 2` identifications
    intro d hd
    have hsch := ce_schwartz_radius_eq_L1_radius (by omega : 1 ≤ d)
    refine ⟨(hankel_euclid_dictionary d hd).1, aSignNeg_sq_div_two_eq_hankelT d hd, hsch, ?_⟩
    rw [hsch]
    exact ce_radius d hd
  · -- Part 3: Schwartz radius `r_CE(d)/√d`
    obtain ⟨C, hC⟩ := optimalL1CERadius_div_sqrt_airy_order
    refine ⟨C, fun d hd => ?_⟩
    rw [ce_schwartz_radius_eq_L1_radius (by omega : 1 ≤ d)]
    exact hC d hd
  · -- Part 4: `log V_CE(d)` with `c = d/2`
    obtain ⟨C', hC'⟩ := thm_intro_radii_ce.2.2
    refine ⟨C' + (1 / 2 : ℝ) * |Real.log 2|, fun d hd => ?_⟩
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [ce_schwartz_radius_eq_L1_radius (by omega : 1 ≤ d)]
    have hlog : Real.log ((d : ℝ) / 2) = Real.log (d : ℝ) - Real.log 2 :=
      Real.log_div hd0.ne' (by norm_num)
    rw [hlog]
    have hrewrite :
        Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
          (((d : ℝ) / 2) * Real.log (Real.exp 1 / (2 * π)) +
            π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) -
            (1 / 2 : ℝ) * (Real.log (d : ℝ) - Real.log 2)) =
        (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
          (((d : ℝ) / 2) * Real.log (Real.exp 1 / (2 * π)) +
            π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) -
            (1 / 2 : ℝ) * Real.log (d : ℝ))) - (1 / 2 : ℝ) * Real.log 2 := by ring
    rw [hrewrite]
    have htri := abs_sub
      (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
        (((d : ℝ) / 2) * Real.log (Real.exp 1 / (2 * π)) +
          π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) -
          (1 / 2 : ℝ) * Real.log (d : ℝ)))
      ((1 / 2 : ℝ) * Real.log 2)
    have h2 : |(1 / 2 : ℝ) * Real.log 2| = (1 / 2 : ℝ) * |Real.log 2| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hC' d hd, htri, h2]

/-- info: 'FormalResearch.SignUncertainty.thm_unconditioned_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.thm_unconditioned_airy

end FormalResearch.SignUncertainty
