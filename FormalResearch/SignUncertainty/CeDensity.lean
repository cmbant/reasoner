module

public import FormalResearch.SignUncertainty.FctCeMainCE
public import FormalResearch.CohnElkies.CohnElkiesRadius

/-!
# `gt:7.12a`: the Cohn-Elkies density expansion (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `gt:7.12a` (`cor:ce-density`), equations `eq:ce-density-exact`,
`eq:ce-density-ratios` and the first clause of `eq:ce-radius-differences`, with the inputs of `thm:ct-upper` (`ct_upper`,
`FctCeMainCE.lean`) and the volume identity `volume_half_ball_eq` (`FiniteGaussianBase.lean`).

Notation: `c = d/2`, `A = airyOrderCoeff`, `θ₁^ε = CtOuter.ctTheta1 ε`, `θ₃^ε = CtOuter.ctTheta3 ε`, `Δ₅^ε = ctDelta5 ε`.
For a real radius `r` the ball of radius `|r|/2` in `ℝ^d` has volume `(πT/2)^c / Γ(c+1)` with `T = r²/2`.

Proved here, unconditionally (from `ct_upper`):
* `ce_density_core`: the analytic core. With `c = s³` and `T` within `K c^{-3/4}` of `Δ₅^ε(c)`:
  `c log(π²T/c) = π²A s + θ₁^ε - (7π⁴A²/50) s^{-1} + 12A θ₃^ε s^{-2} + O(c^{-3/4})`, `s = c^{1/3}`, and `T > 0`.
* `ce_density_wrapper`: the same for `log vol`, adding Stirling for `log Γ(c+1)` (error `O(1/c)`), with the model
  `ceDensityLogModel ε c = c log(e/2π) - ½ log(2πc) + θ₁^ε + π²A c^{1/3} - (7π⁴A²/50) c^{-1/3} + 12A θ₃^ε c^{-2/3}`.
* `ce_density_exact` (`eq:ce-density-exact`, logarithmic form): `log V_CE(d) = ceDensityLogModel (-1) (d/2) + O(c^{-3/4})`.
  Since `θ₁^- = I₀ - 3 log 2` (`ctTheta1_neg_one`, `I₀ = ctI0`, `eq:ct-I0`), `e^{θ₁^-} = e^{I₀}/8`, so this is the paper's
  `V_CE(d) = e^{I₀}/(8√(2πc)) (e/2π)^c exp(π²A c^{1/3} - (7π⁴A²/50) c^{-1/3} + 12Aθ₃^- c^{-2/3} + O(c^{-3/4}))`.
* `ce_density_ratio_CE_minus` (first clause of `eq:ce-density-ratios`): `V_CE(d)/V_-(d) = 1 + O(c^{-3/4})`.
* `ce_density_ratio_plus_minus` (second clause): `V_+(d)/V_-(d) = e^{-π}(1 + 2π³A c^{-2/3} + O(c^{-3/4}))`, from
  `θ₁^+ - θ₁^- = -π` and `θ₃^+ - θ₃^- = π³/6` (`ctTheta1_sub`, `ctTheta3_sub`).

Radii: `V_±(d)` use `|A_sign^±(d)|/2`. The paper takes `A_sign^± ≥ 0`; the Lean infima `aSignPos`, `aSignNeg` are not shown
nonnegative, so the absolute value is used (it changes nothing when the radius is positive).

Not formalised here:
* the second clause of `eq:ce-radius-differences`, `A_+ - A_- = d^{-1/2}(-1 + (3/2)π²A c^{-2/3} + O(c^{-3/4}))` (it needs the
  square-root expansion of `A_±`; not done);
* `eq:ce-log-density`, the bound on the sphere-packing density `Δ_d ≤ V_CE(d)` (`gt:7.10`, planned, not in Lean);
* the first clause of `eq:ce-radius-differences`, `0 ≤ r_CE(d) - A_sign^-(d) = O(d^{-5/4})`, is `ct_upper` (ii).

The constants are not effective (as in `ct_upper`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Real FourierTransform

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctSym FormalResearch.CohnElkies FormalResearch.Special
open scoped Real

/-! ### Cube-root identities -/

lemma ce_rpow_cube_eq {s : ℝ} (hs : 0 < s) (q : ℝ) : (s ^ 3) ^ q = s ^ (3 * q) := by
  rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le]
  norm_num

lemma cube_rpow_third {s : ℝ} (hs : 0 < s) : (s ^ 3) ^ (1 / 3 : ℝ) = s := by
  rw [ce_rpow_cube_eq hs]; norm_num

lemma cube_rpow_neg_third {s : ℝ} (hs : 0 < s) : (s ^ 3) ^ (-(1 / 3) : ℝ) = s⁻¹ := by
  rw [ce_rpow_cube_eq hs, show (3 : ℝ) * (-(1 / 3)) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le,
    Real.rpow_natCast]
  simp

lemma cube_rpow_neg_two_third {s : ℝ} (hs : 0 < s) : (s ^ 3) ^ (-(2 / 3) : ℝ) = (s ^ 2)⁻¹ := by
  rw [ce_rpow_cube_eq hs, show (3 : ℝ) * (-(2 / 3)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le,
    Real.rpow_natCast]

/-- `ctDelta5` at `c = s³` in powers of `s`. -/
lemma ctDelta5_cube {ε s : ℝ} (hs : 0 < s) :
    ctDelta5 ε (s ^ 3) = s ^ 3 / π ^ 2 + airyOrderCoeff * s + CtOuter.ctTheta1 ε / π ^ 2
      + ctC1Langer * s⁻¹ + ctD2star ε * (s ^ 2)⁻¹ := by
  unfold ctDelta5 ctKappa
  rw [cube_rpow_third hs, cube_rpow_neg_third hs, cube_rpow_neg_two_third hs]

/-! ### The analytic core -/

/-- **Core expansion** (`eq:ce-density-exact`, the bracket). With `c = s³`, `s ≥ s₀`, and `T` within `K c^{-3/4}` of
`Δ₅^ε(c)`: `|c log(π²T/c) - P_ε(s)| ≤ C c^{-3/4}`, where `P_ε(s) = π²A s + θ₁^ε - (7π⁴A²/50) s^{-1} + 12A θ₃^ε s^{-2}`.
(Here `s = c^{1/3}`, `s^{-1} = c^{-1/3}`, `s^{-2} = c^{-2/3}`.) -/
theorem ce_density_core (ε K : ℝ) :
    ∃ C s₀ : ℝ, 1 ≤ s₀ ∧ 0 ≤ C ∧ ∀ s : ℝ, s₀ ≤ s → ∀ T : ℝ,
      |T - ctDelta5 ε (s ^ 3)| ≤ K * (s ^ 3) ^ (-(3 / 4 : ℝ)) →
      0 < T ∧
      |s ^ 3 * Real.log (π ^ 2 * T / s ^ 3) -
          (π ^ 2 * airyOrderCoeff * s + CtOuter.ctTheta1 ε
            - 7 * π ^ 4 * airyOrderCoeff ^ 2 / 50 * s⁻¹ + 12 * airyOrderCoeff * CtOuter.ctTheta3 ε * (s ^ 2)⁻¹)|
        ≤ C * (s ^ 3) ^ (-(3 / 4 : ℝ)) := by
  -- notation: `A`, `θ₁`, `κ = θ₁/π²`, `c₁ = ctC1Langer`, `δ = ctD2star ε`, `K`
  set A : ℝ := airyOrderCoeff with hA
  set θ1 : ℝ := CtOuter.ctTheta1 ε with hθ1
  set θ3 : ℝ := CtOuter.ctTheta3 ε with hθ3
  set κ : ℝ := θ1 / π ^ 2 with hκ
  set c₁ : ℝ := ctC1Langer with hc₁
  set δ : ℝ := ctD2star ε with hδ
  have hc₁' : c₁ = 9 * π ^ 2 / 25 * A ^ 2 := rfl
  have hδ' : δ = A * (θ1 + 12 / π ^ 2 * θ3) := rfl
  set M : ℝ := |c₁| + |δ| + |K| with hM
  set Ñ : ℝ := |A| + |κ| + M with hÑ
  set G : ℝ := π ^ 2 * Ñ with hG
  set B : ℝ := κ ^ 2 + M ^ 2 + 2 * |A| * M + 2 * |κ| * M with hB
  have hM0 : 0 ≤ M := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨π ^ 2 * |K| + π ^ 4 * B / 2 + 2 * G ^ 3, max 1 (2 * G), le_max_left _ _, by positivity, ?_⟩
  intro s hs T hT
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hs2G : 2 * G ≤ s := le_trans (le_max_right _ _) hs
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hs3 : 0 < s ^ 3 := by positivity
  set W : ℝ := (s ^ 3) ^ (-(3 / 4 : ℝ)) with hW
  have hWpos : 0 ≤ W := Real.rpow_nonneg hs3.le _
  have hW_le : W ≤ s⁻¹ := by
    have h1 : (s ^ 3) ^ (-(3 / 4 : ℝ)) ≤ (s ^ 3) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hs1) (by norm_num)
    rw [cube_rpow_neg_third hs0] at h1
    exact h1
  have hW_ge : (s ^ 3)⁻¹ ≤ W := by
    have h1 : (s ^ 3) ^ (-(1 : ℝ)) ≤ (s ^ 3) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hs1) (by norm_num)
    rwa [Real.rpow_neg_one] at h1
  -- the error `e = T - Δ₅^ε(s³)` and `η = c₁ s⁻¹ + δ (s²)⁻¹ + e`, so `T = s³/π² + A s + κ + η`
  have hdelta := ctDelta5_cube (ε := ε) hs0
  set e : ℝ := T - ctDelta5 ε (s ^ 3) with he
  set η : ℝ := c₁ * s⁻¹ + δ * (s ^ 2)⁻¹ + e with hη_def
  have hTe : T = s ^ 3 / π ^ 2 + A * s + κ + η := by
    rw [hη_def, he, hdelta]
    ring
  have hsinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hss : s ≤ s ^ 2 := by nlinarith only [hs1]
  have hs2inv : (s ^ 2)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hss
  have he_bd : |e| ≤ |K| * W := by
    have h4 : K * W ≤ |K| * W := mul_le_mul_of_nonneg_right (le_abs_self K) hWpos
    linarith
  have hη_bd : |η| ≤ M * s⁻¹ := by
    have h1 : |c₁ * s⁻¹| ≤ |c₁| * s⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs0)]
    have h2 : |δ * (s ^ 2)⁻¹| ≤ |δ| * s⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs2)]
      exact mul_le_mul_of_nonneg_left hs2inv (abs_nonneg _)
    have h3 : |e| ≤ |K| * s⁻¹ := he_bd.trans (mul_le_mul_of_nonneg_left hW_le (abs_nonneg _))
    have h6 := abs_add_three (c₁ * s⁻¹) (δ * (s ^ 2)⁻¹) e
    have h7 : M * s⁻¹ = |c₁| * s⁻¹ + |δ| * s⁻¹ + |K| * s⁻¹ := by rw [hM]; ring
    rw [hη_def, h7]
    linarith
  have hη_le : |η| ≤ M := hη_bd.trans (mul_le_of_le_one_right hM0 hsinv)
  have hsη : s * |η| ≤ M := by
    have : s * (M * s⁻¹) = M := by field_simp
    calc s * |η| ≤ s * (M * s⁻¹) := mul_le_mul_of_nonneg_left hη_bd hs0.le
      _ = M := this
  -- `Z = A s + κ + η`, `|Z| ≤ Ñ s`, and `y = π² T/s³ - 1` with `|y| s² ≤ G`
  set Z : ℝ := A * s + κ + η with hZ
  have hZ_bd : |Z| ≤ Ñ * s := by
    have h1 := abs_add_three (A * s) κ η
    have h2 : |A * s| = |A| * s := by rw [abs_mul, abs_of_pos hs0]
    have h3 : |η| ≤ M * s := hη_bd.trans (mul_le_mul_of_nonneg_left (by linarith [hsinv, hs1]) hM0)
    have h4 : |κ| ≤ |κ| * s := le_mul_of_one_le_right (abs_nonneg _) hs1
    have h5 : Ñ * s = |A| * s + |κ| * s + M * s := by rw [hÑ]; ring
    rw [hZ]
    linarith
  set y : ℝ := π ^ 2 * T / s ^ 3 - 1 with hy
  have hyZ : y * s ^ 3 = π ^ 2 * Z := by
    rw [hy, sub_mul, div_mul_cancel₀ _ hs3.ne', one_mul, hTe, hZ]
    field_simp
    ring
  have hy_abs : |y| * s ^ 2 ≤ G := by
    have h1 : |y| * s ^ 3 = π ^ 2 * |Z| := by
      rw [← abs_of_pos hs3, ← abs_mul, hyZ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π ^ 2)]
    have h2 : |y| * s ^ 3 ≤ G * s := by
      rw [h1, hG, mul_assoc]
      exact mul_le_mul_of_nonneg_left hZ_bd (by positivity)
    have h3 : (|y| * s ^ 2) * s = |y| * s ^ 3 := by ring
    exact le_of_mul_le_mul_right (by rw [h3]; exact h2) hs0
  have hy_half : |y| ≤ 1 / 2 := by
    have hGs : G ≤ s ^ 2 / 2 := by linarith [hs2G, hss]
    have h1 : |y| * s ^ 2 ≤ 1 / 2 * s ^ 2 := by linarith [hy_abs, hGs]
    exact le_of_mul_le_mul_right h1 hs2
  -- logarithm expansion `log(1 + y) = y - y²/2 + R`, `|R| ≤ 2|y|³`
  set R : ℝ := Real.log (1 + y) - (y - y ^ 2 / 2) with hR
  have hR_bd : |R| ≤ 2 * |y| ^ 3 := by
    have hyabs : |-y| < 1 := by rw [abs_neg]; linarith [hy_half]
    have h := Real.abs_log_sub_add_sum_range_le (x := -y) hyabs 2
    have e1 : (∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -y) = R := by
      rw [sub_neg_eq_add, hR]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      ring
    rw [e1, abs_neg] at h
    have h2 : |y| ^ (2 + 1) / (1 - |y|) ≤ 2 * |y| ^ 3 := by
      rw [div_le_iff₀ (by linarith [hy_half, abs_nonneg y])]
      have h5 : 0 ≤ |y| ^ 3 := pow_nonneg (abs_nonneg y) 3
      have h6 : 0 ≤ |y| ^ 3 * (1 - 2 * |y|) := mul_nonneg h5 (by linarith [hy_half])
      have h7 : |y| ^ (2 + 1) = |y| ^ 3 := by norm_num
      rw [h7]
      nlinarith only [h6]
    linarith
  -- the identity `s³ log(π²T/s³) - P = π² e - π⁴ Q/(2 s³) + s³ R`
  set Q : ℝ := κ ^ 2 + η ^ 2 + 2 * A * s * η + 2 * κ * η with hQ
  have hlogarg : π ^ 2 * T / s ^ 3 = 1 + y := by rw [hy]; ring
  have hy1 : s ^ 3 * y = π ^ 2 * Z := by rw [mul_comm]; exact hyZ
  have hy2 : s ^ 3 * y ^ 2 = (π ^ 2 * Z) ^ 2 / s ^ 3 := by
    rw [← hy1]; field_simp
  have hZsq : (π ^ 2 * Z) ^ 2 / (2 * s ^ 3) =
      π ^ 4 / 2 * A ^ 2 * s⁻¹ + π ^ 4 * A * κ * (s ^ 2)⁻¹ + π ^ 4 * Q / (2 * s ^ 3) := by
    rw [hZ, hQ]
    field_simp
    ring
  have hkey : s ^ 3 * Real.log (π ^ 2 * T / s ^ 3) -
      (π ^ 2 * A * s + θ1 - 7 * π ^ 4 * A ^ 2 / 50 * s⁻¹ + 12 * A * θ3 * (s ^ 2)⁻¹)
        = π ^ 2 * e + (-(π ^ 4 * Q / (2 * s ^ 3))) + s ^ 3 * R := by
    rw [hlogarg]
    have hsplit : s ^ 3 * Real.log (1 + y) = s ^ 3 * (y - y ^ 2 / 2) + s ^ 3 * R := by
      rw [hR]; ring
    rw [hsplit]
    have hsplit2 : s ^ 3 * (y - y ^ 2 / 2) = π ^ 2 * Z - (π ^ 2 * Z) ^ 2 / (2 * s ^ 3) := by
      rw [← hy1]
      field_simp
    rw [hsplit2, hZsq, hZ, hη_def, hc₁', hδ', hκ]
    field_simp
    ring
  have hTpos : 0 < T := by
    have h1 : 0 < π ^ 2 * T / s ^ 3 := by
      rw [hlogarg]; linarith [(abs_le.mp hy_half).1]
    have h2 : 0 < π ^ 2 * T := by
      have := mul_pos h1 hs3
      rwa [div_mul_cancel₀ _ hs3.ne'] at this
    exact pos_of_mul_pos_right h2 (by positivity)
  refine ⟨hTpos, ?_⟩
  -- bounds on the three error terms
  have hQ_bd : |Q| ≤ B := by
    have hηsq : η ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs η]
      exact pow_le_pow_left₀ (abs_nonneg η) hη_le 2
    have ha : |κ ^ 2| = κ ^ 2 := abs_of_nonneg (sq_nonneg _)
    have hb : |η ^ 2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hηsq
    have hc : |2 * A * s * η| ≤ 2 * |A| * M := by
      have h1 : |2 * A * s * η| = 2 * |A| * (s * |η|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs0]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsη (by positivity)
    have hd : |2 * κ * η| ≤ 2 * |κ| * M := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hη_le (by positivity)
    have h2 := abs_add_le (κ ^ 2 + η ^ 2 + 2 * A * s * η) (2 * κ * η)
    have h3 := abs_add_le (κ ^ 2 + η ^ 2) (2 * A * s * η)
    have h4 := abs_add_le (κ ^ 2) (η ^ 2)
    rw [hQ, hB]
    linarith [ha, hb, hc, hd, h2, h3, h4]
  have hpe : |π ^ 2 * e| ≤ π ^ 2 * (|K| * W) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π ^ 2)]
    exact mul_le_mul_of_nonneg_left he_bd (by positivity)
  have hqq : |π ^ 4 * Q / (2 * s ^ 3)| ≤ π ^ 4 * B / 2 * W := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π ^ 4),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 3)]
    calc π ^ 4 * |Q| / (2 * s ^ 3) ≤ π ^ 4 * B / (2 * s ^ 3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_bd (by positivity)) (by positivity)
      _ = π ^ 4 * B / 2 * (s ^ 3)⁻¹ := by field_simp
      _ ≤ π ^ 4 * B / 2 * W := mul_le_mul_of_nonneg_left hW_ge (by positivity)
  have hR3 : |s ^ 3 * R| ≤ 2 * G ^ 3 * W := by
    rw [abs_mul, abs_of_pos hs3]
    calc s ^ 3 * |R| ≤ s ^ 3 * (2 * |y| ^ 3) := mul_le_mul_of_nonneg_left hR_bd hs3.le
      _ = 2 * (|y| * s ^ 2) ^ 3 / s ^ 3 := by field_simp
      _ ≤ 2 * G ^ 3 / s ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy_abs 3)
            (by norm_num)) hs3.le
      _ = 2 * G ^ 3 * (s ^ 3)⁻¹ := by ring
      _ ≤ 2 * G ^ 3 * W := mul_le_mul_of_nonneg_left hW_ge (by positivity)
  rw [hkey]
  have hsum := abs_add_three (π ^ 2 * e) (-(π ^ 4 * Q / (2 * s ^ 3))) (s ^ 3 * R)
  rw [abs_neg] at hsum
  have hC : (π ^ 2 * |K| + π ^ 4 * B / 2 + 2 * G ^ 3) * W = π ^ 2 * (|K| * W) + π ^ 4 * B / 2 * W + 2 * G ^ 3 * W := by
    ring
  rw [hC]
  linarith [hsum, hpe, hqq, hR3]
/-! ### Volumes, Stirling and the logarithmic model -/

lemma cube_root_cube {c : ℝ} (hc : 0 ≤ c) : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

lemma ce_rpow_two_thirds_eq {c : ℝ} (hc : 0 ≤ c) : c ^ (2 / 3 : ℝ) = (c ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

lemma rpow_neg_two_third_eq {c : ℝ} (hc : 0 < c) : c ^ (-(2 / 3) : ℝ) = ((c ^ (1 / 3 : ℝ)) ^ 2)⁻¹ := by
  rw [Real.rpow_neg hc.le, ce_rpow_two_thirds_eq hc.le]

/-- The logarithm of the model of `vol(B_{r/2})` in dimension `d = 2c` at order `c^{-2/3}`:
`c log(e/2π) - ½ log(2πc) + θ₁^ε + π²A c^{1/3} - (7π⁴A²/50) c^{-1/3} + 12A θ₃^ε c^{-2/3}`. In the paper this is
`log( e^{θ₁^ε}/√(2πc) · (e/2π)^c · exp(π²A c^{1/3} - (7π⁴A²/50) c^{-1/3} + 12Aθ₃^ε c^{-2/3}) )`, and
`e^{θ₁^-} = e^{I₀}/8` (`ctTheta1_neg_one`). -/
noncomputable def ceDensityLogModel (ε c : ℝ) : ℝ :=
  c * Real.log (Real.exp 1 / (2 * π)) - 1 / 2 * Real.log (2 * π * c) + CtOuter.ctTheta1 ε
    + π ^ 2 * airyOrderCoeff * c ^ (1 / 3 : ℝ) - 7 * π ^ 4 * airyOrderCoeff ^ 2 / 50 * c ^ (-(1 / 3) : ℝ)
    + 12 * airyOrderCoeff * CtOuter.ctTheta3 ε * c ^ (-(2 / 3) : ℝ)

/-- `θ₁^- = I₀ - 3 log 2`, so `e^{θ₁^-} = e^{I₀}/8` (`ce_radius.tex`). -/
lemma ctTheta1_neg_one : CtOuter.ctTheta1 (-1) = CtOuter.ctI0 - 3 * Real.log 2 := by
  unfold CtOuter.ctTheta1
  norm_num
  ring

/-- `θ₁^+ - θ₁^- = -π` and `θ₃^+ - θ₃^- = π³/6` (`ct:theta1`, `ct:theta3`). -/
lemma ctTheta1_sub : CtOuter.ctTheta1 1 - CtOuter.ctTheta1 (-1) = -π := by
  unfold CtOuter.ctTheta1
  norm_num

lemma ctTheta3_sub : CtOuter.ctTheta3 1 - CtOuter.ctTheta3 (-1) = π ^ 3 / 6 := by
  unfold CtOuter.ctTheta3
  norm_num

/-- The ball of radius `|r|/2` in `ℝ^d`, with `r²/2 = T`: `vol = (πT/2)^{d/2}/Γ(d/2+1)`. -/
lemma vol_ball_abs_eq {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    (volume : Measure (Euc d)).real (Metric.ball 0 (|r| / 2)) =
      (π * (r ^ 2 / 2) / 2) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rw [volume_half_ball_eq hd (abs_nonneg r), sq_abs]
  congr 2
  ring

/-- A power `c^{-y}` with `y > 0` is eventually below any `δ > 0`. -/
lemma ce_exists_rpow_neg_le {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) :
    ∃ c₃ : ℝ, ∀ c : ℝ, c₃ ≤ c → c ^ (-y) ≤ δ := by
  have ht := (tendsto_rpow_neg_atTop hy).eventually (gt_mem_nhds hδ)
  obtain ⟨c₃, hc₃⟩ := Filter.eventually_atTop.mp ht
  exact ⟨c₃, fun c hc => (hc₃ c hc).le⟩

/-- **Volume expansion for one radius** (`eq:ce-density-exact` for any `ε`): if `r²/2` is within `K c^{-3/4}` of
`Δ₅^ε(c)` with `c = d/2 ≥ c₁`, then `log vol(B_{|r|/2})` is within `C c^{-3/4}` of `ceDensityLogModel ε c`. -/
theorem ce_density_wrapper (ε K : ℝ) :
    ∃ C c₁ : ℝ, 1 ≤ c₁ ∧ 0 ≤ C ∧ ∀ d : ℕ, c₁ ≤ (d : ℝ) / 2 → ∀ r : ℝ,
      |r ^ 2 / 2 - ctDelta5 ε ((d : ℝ) / 2)| ≤ K * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) →
      0 < (volume : Measure (Euc d)).real (Metric.ball 0 (|r| / 2)) ∧
      |Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|r| / 2))) -
        ceDensityLogModel ε ((d : ℝ) / 2)| ≤ C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C₀, s₀, hs₀1, hC₀, hcore⟩ := ce_density_core ε K
  refine ⟨C₀ + 1, s₀ ^ 3, one_le_pow₀ hs₀1, by positivity, ?_⟩
  intro d hcd r hT
  set c : ℝ := (d : ℝ) / 2 with hc_def
  have hc1 : 1 ≤ c := le_trans (one_le_pow₀ hs₀1) hcd
  have hc0 : 0 < c := by linarith
  have hd2 : (2 : ℝ) ≤ d := by rw [hc_def] at hc1; linarith
  have hd_nat : 2 ≤ d := by exact_mod_cast hd2
  have hdc : (d : ℝ) = 2 * c := by rw [hc_def]; ring
  set s : ℝ := c ^ (1 / 3 : ℝ) with hs_def
  have hs0 : 0 < s := Real.rpow_pos_of_pos hc0 _
  have hs3 : s ^ 3 = c := cube_root_cube hc0.le
  have hs_ge : s₀ ≤ s := by
    have h1 : (s₀ ^ 3) ^ (1 / 3 : ℝ) ≤ c ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcd (by norm_num)
    rwa [cube_rpow_third (by linarith : 0 < s₀)] at h1
  obtain ⟨hTpos, hbound⟩ := hcore s hs_ge (r ^ 2 / 2) (by rw [hs3]; exact hT)
  rw [hs3] at hbound
  -- the Stirling expansion of `log Γ(c+1)`
  have hst := log_gamma_half_add_one_asymptotic hd_nat
  rw [hdc] at hst
  have hΓ_arg : (2 * c) / 2 + 1 = c + 1 := by ring
  rw [hΓ_arg] at hst
  set ρ : ℝ := Real.log (Real.Gamma (c + 1)) -
    (1 / 2 * Real.log (π * (2 * c)) + 2 * c / 2 * Real.log (2 * c / (2 * Real.exp 1))) with hρ
  have hρ_bd : |ρ| ≤ c⁻¹ := by
    have h2 : (2 : ℝ) / (2 * c) = c⁻¹ := by field_simp
    rw [h2] at hst
    exact hst
  have hΓdef : Real.log (Real.Gamma (c + 1)) =
      ρ + (1 / 2 * Real.log (2 * π * c) + c * (Real.log c - 1)) := by
    have hA1 : Real.log (π * (2 * c)) = Real.log (2 * π * c) := by ring_nf
    have hA2 : Real.log (2 * c / (2 * Real.exp 1)) = Real.log c - 1 := by
      rw [show 2 * c / (2 * Real.exp 1) = c / Real.exp 1 by field_simp,
        Real.log_div hc0.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hρ, hA1, hA2]
    ring
  -- the volume
  have hvol := vol_ball_abs_eq (d := d) (by omega) r
  rw [hvol]
  have hTc : 0 < π * (r ^ 2 / 2) / 2 := by positivity
  have hG : 0 < Real.Gamma (c + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hV : 0 < (π * (r ^ 2 / 2) / 2) ^ c / Real.Gamma (c + 1) := by positivity
  refine ⟨hV, ?_⟩
  have hpos : 0 < (π * (r ^ 2 / 2) / 2) ^ c := Real.rpow_pos_of_pos hTc c
  have hlogV : Real.log ((π * (r ^ 2 / 2) / 2) ^ c / Real.Gamma (c + 1)) =
      c * (Real.log (c / (2 * π)) + Real.log (π ^ 2 * (r ^ 2 / 2) / c)) - Real.log (Real.Gamma (c + 1)) := by
    rw [Real.log_div hpos.ne' hG.ne', Real.log_rpow hTc]
    have hsplit : π * (r ^ 2 / 2) / 2 = c / (2 * π) * (π ^ 2 * (r ^ 2 / 2) / c) := by
      field_simp
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
  have hmodel : ceDensityLogModel ε c = c * Real.log (Real.exp 1 / (2 * π)) - 1 / 2 * Real.log (2 * π * c)
      + CtOuter.ctTheta1 ε + π ^ 2 * airyOrderCoeff * s - 7 * π ^ 4 * airyOrderCoeff ^ 2 / 50 * s⁻¹
      + 12 * airyOrderCoeff * CtOuter.ctTheta3 ε * (s ^ 2)⁻¹ := by
    unfold ceDensityLogModel
    rw [hs_def, Real.rpow_neg hc0.le, rpow_neg_two_third_eq hc0]
  have hlogc : Real.log (c / (2 * π)) = Real.log c - Real.log (2 * π) :=
    Real.log_div hc0.ne' (by positivity)
  have hloge : Real.log (Real.exp 1 / (2 * π)) = 1 - Real.log (2 * π) := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hfinal : Real.log ((π * (r ^ 2 / 2) / 2) ^ c / Real.Gamma (c + 1)) - ceDensityLogModel ε c =
      (c * Real.log (π ^ 2 * (r ^ 2 / 2) / c) - (π ^ 2 * airyOrderCoeff * s + CtOuter.ctTheta1 ε
        - 7 * π ^ 4 * airyOrderCoeff ^ 2 / 50 * s⁻¹ + 12 * airyOrderCoeff * CtOuter.ctTheta3 ε * (s ^ 2)⁻¹))
        - ρ := by
    rw [hlogV, hΓdef, hmodel, hlogc, hloge]
    ring
  rw [hfinal]
  have hinv : c⁻¹ ≤ c ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have htri := abs_sub (c * Real.log (π ^ 2 * (r ^ 2 / 2) / c) - (π ^ 2 * airyOrderCoeff * s + CtOuter.ctTheta1 ε
        - 7 * π ^ 4 * airyOrderCoeff ^ 2 / 50 * s⁻¹ + 12 * airyOrderCoeff * CtOuter.ctTheta3 ε * (s ^ 2)⁻¹)) ρ
  have hC : (C₀ + 1) * c ^ (-(3 / 4 : ℝ)) = C₀ * c ^ (-(3 / 4 : ℝ)) + c ^ (-(3 / 4 : ℝ)) := by ring
  rw [hC]
  linarith [hbound, hρ_bd, hinv, htri]

/-! ### The radii and the volume ratios (from `ct_upper`) -/

/-- `d^{-3/4} ≤ (d/2)^{-3/4}`: the error term of `ct_upper` (in `d`) is dominated by the one in `c = d/2`. -/
lemma rpow_neg34_le_half {d : ℝ} (hd : 0 < d) : d ^ (-(3 / 4 : ℝ)) ≤ (d / 2) ^ (-(3 / 4 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

/-- `(c^{-2/3})² = c^{-4/3}`. -/
lemma rpow_neg_two_third_sq {c : ℝ} (hc : 0 < c) : (c ^ (-(2 / 3) : ℝ)) ^ 2 = c ^ (-(4 / 3) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  norm_num

/-- **Density expansion** (`gt:7.12a`, `eq:ce-density-exact`, logarithmic form, for the Cohn-Elkies ball). For `d` large,
`log vol(B_{r_CE(d)/2}) = ceDensityLogModel (-1) (d/2) + O((d/2)^{-3/4})`, i.e.
`log V_CE(d) = θ₁^- + c log(e/2π) - ½ log(2πc) + π²A c^{1/3} - (7π⁴A²/50) c^{-1/3} + 12A θ₃^- c^{-2/3} + O(c^{-3/4})`
with `c = d/2`, `θ₁^- = I₀ - 3 log 2` (`ctTheta1_neg_one`). Unconditional, from `ct_upper` (ii). -/
theorem ce_density_exact :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧ ∀ d : ℕ, d₀ ≤ d →
      |Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
        ceDensityLogModel (-1) ((d : ℝ) / 2)| ≤ C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨c₀, C, hc₀, hC, -, hdim⟩ := ct_upper
  obtain ⟨C₂, c₁, hc₁, hC₂, hW⟩ := ce_density_wrapper (-1) C
  refine ⟨C₂, ⌈2 * max c₀ c₁⌉₊, hC₂, fun d hd => ?_⟩
  have hd' : 2 * max c₀ c₁ ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hcd : c₁ ≤ (d : ℝ) / 2 := by linarith [le_max_right c₀ c₁]
  have h2c₀ : 2 * c₀ ≤ (d : ℝ) := by linarith [le_max_left c₀ c₁]
  have hdpos : (0 : ℝ) < d := by linarith
  have hdn : 1 ≤ d := by
    have : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hr : 0 < optimalL1CERadius d := (optimalCERadius_pos_and_bound_ge hdn).2.1
  have hbd : |optimalL1CERadius d ^ 2 / 2 - ctDelta5 (-1) ((d : ℝ) / 2)| ≤
      C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
    ((hdim d h2c₀).2.2.1).trans (mul_le_mul_of_nonneg_left (rpow_neg34_le_half hdpos) hC.le)
  obtain ⟨hpos, hlog⟩ := hW d hcd (optimalL1CERadius d) hbd
  rw [abs_of_pos hr] at hlog
  exact hlog

/-- **First ratio of `gt:7.12a`** (`eq:ce-density-ratios`): `V_CE(d)/V_-(d) = 1 + O((d/2)^{-3/4})`, with `V_-(d)` the
volume of the ball of radius `|A_sign^-(d)|/2` (the paper's `A_sign^-(d) ≥ 0`; `|·|` is used since the Lean infimum is
not shown nonnegative). Unconditional, from `ct_upper` (ii). -/
theorem ce_density_ratio_CE_minus :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧ ∀ d : ℕ, d₀ ≤ d →
      |(volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2)) /
        (volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2)) - 1| ≤
        C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨c₀, C, hc₀, hC, -, hdim⟩ := ct_upper
  obtain ⟨C₂, c₁, hc₁, hC₂, hW⟩ := ce_density_wrapper (-1) C
  obtain ⟨c₃, hc₃⟩ := ce_exists_rpow_neg_le (y := 3 / 4) (δ := 1 / (4 * C₂ + 1)) (by norm_num) (by positivity)
  refine ⟨4 * C₂, ⌈2 * max (max c₀ c₁) c₃⌉₊, by positivity, fun d hd => ?_⟩
  have hd' : 2 * max (max c₀ c₁) c₃ ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hcd : c₁ ≤ (d : ℝ) / 2 := by linarith [le_max_right c₀ c₁, le_max_left (max c₀ c₁) c₃]
  have hc3 : c₃ ≤ (d : ℝ) / 2 := by linarith [le_max_right (max c₀ c₁) c₃]
  have h2c₀ : 2 * c₀ ≤ (d : ℝ) := by linarith [le_max_left c₀ c₁, le_max_left (max c₀ c₁) c₃]
  have hdpos : (0 : ℝ) < d := by linarith
  have hdn : 1 ≤ d := by
    have : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hr : 0 < optimalL1CERadius d := (optimalCERadius_pos_and_bound_ge hdn).2.1
  have hbdCE : |optimalL1CERadius d ^ 2 / 2 - ctDelta5 (-1) ((d : ℝ) / 2)| ≤
      C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
    ((hdim d h2c₀).2.2.1).trans (mul_le_mul_of_nonneg_left (rpow_neg34_le_half hdpos) hC.le)
  have hbdN : |aSignNeg d ^ 2 / 2 - ctDelta5 (-1) ((d : ℝ) / 2)| ≤
      C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
    ((hdim d h2c₀).2.1).trans (mul_le_mul_of_nonneg_left (rpow_neg34_le_half hdpos) hC.le)
  obtain ⟨hposCE, hlogCE⟩ := hW d hcd (optimalL1CERadius d) hbdCE
  rw [abs_of_pos hr] at hlogCE hposCE
  obtain ⟨hposN, hlogN⟩ := hW d hcd (aSignNeg d) hbdN
  set c : ℝ := (d : ℝ) / 2 with hc_def
  have hc1 : 1 ≤ c := le_trans hc₁ hcd
  have hW0 : 0 ≤ c ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hWsmall : c ^ (-(3 / 4 : ℝ)) ≤ 1 / (4 * C₂ + 1) := hc₃ c hc3
  have hu_small : 2 * C₂ * c ^ (-(3 / 4 : ℝ)) ≤ 1 := by
    have h1 : 2 * C₂ * c ^ (-(3 / 4 : ℝ)) ≤ 2 * C₂ * (1 / (4 * C₂ + 1)) :=
      mul_le_mul_of_nonneg_left hWsmall (by positivity)
    have h2 : 2 * C₂ * (1 / (4 * C₂ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  set u : ℝ := Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
    Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2))) with hu
  have hu_bd : |u| ≤ 2 * C₂ * c ^ (-(3 / 4 : ℝ)) := by
    have h1 := abs_sub (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
      ceDensityLogModel (-1) c) (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2))) -
      ceDensityLogModel (-1) c)
    have h2 : u = (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
      ceDensityLogModel (-1) c) - (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2))) -
      ceDensityLogModel (-1) c) := by
      rw [hu]; ring
    rw [h2]
    linarith [hlogCE, hlogN, h1]
  have hratio : (volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2)) /
      (volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2)) = Real.exp u := by
    rw [hu, Real.exp_sub, Real.exp_log hposCE, Real.exp_log hposN]
  rw [hratio]
  have hu1 : |u| ≤ 1 := by linarith [hu_bd, hu_small]
  have hexp := Real.abs_exp_sub_one_le hu1
  have hfin : 2 * |u| ≤ 4 * C₂ * c ^ (-(3 / 4 : ℝ)) := by linarith [hu_bd]
  linarith [hexp, hfin]

/-- **Second ratio of `gt:7.12a`** (`eq:ce-density-ratios`): `V_+(d)/V_-(d) = e^{-π}(1 + 2π³A c^{-2/3} + O(c^{-3/4}))`, with
`c = d/2`, `V_±` the volumes of the balls of radii `|A_sign^±(d)|/2`. Unconditional, from `ct_upper` (i)-(ii) at `ε = ±1`
(the difference of the constants `θ₁^+ - θ₁^- = -π`, `θ₃^+ - θ₃^- = π³/6`, `ctTheta1_sub`, `ctTheta3_sub`). -/
theorem ce_density_ratio_plus_minus :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧ ∀ d : ℕ, d₀ ≤ d →
      |(volume : Measure (Euc d)).real (Metric.ball 0 (|aSignPos d| / 2)) /
        (volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2)) -
        Real.exp (-π) * (1 + 2 * π ^ 3 * airyOrderCoeff * ((d : ℝ) / 2) ^ (-(2 / 3 : ℝ)))| ≤
        C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨c₀, C, hc₀, hC, -, hdim⟩ := ct_upper
  obtain ⟨Cp, cp, hcp, hCp, hWp⟩ := ce_density_wrapper 1 C
  obtain ⟨Cm, cm, hcm, hCm, hWm⟩ := ce_density_wrapper (-1) C
  set M : ℝ := 2 * (Cp + Cm) + 2 * π ^ 3 * |airyOrderCoeff| + 1 with hM
  have hM1 : 0 < M := by positivity
  obtain ⟨c₃, hc₃⟩ := ce_exists_rpow_neg_le (y := 2 / 3) (δ := 1 / M) (by norm_num) (by positivity)
  refine ⟨(Cp + Cm) + M ^ 2, ⌈2 * max (max (max c₀ cp) cm) c₃⌉₊, by positivity, fun d hd => ?_⟩
  have hd' : 2 * max (max (max c₀ cp) cm) c₃ ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have h1 : c₀ ≤ max (max c₀ cp) cm := le_trans (le_max_left c₀ cp) (le_max_left _ cm)
  have h2 : cp ≤ max (max c₀ cp) cm := le_trans (le_max_right c₀ cp) (le_max_left _ cm)
  have h3 : cm ≤ max (max c₀ cp) cm := le_max_right _ cm
  have h4 : max (max c₀ cp) cm ≤ max (max (max c₀ cp) cm) c₃ := le_max_left _ _
  have h5 : c₃ ≤ max (max (max c₀ cp) cm) c₃ := le_max_right _ _
  have hd2 : max (max (max c₀ cp) cm) c₃ ≤ (d : ℝ) / 2 := by linarith
  have hcp' : cp ≤ (d : ℝ) / 2 := by linarith
  have hcm' : cm ≤ (d : ℝ) / 2 := by linarith
  have hc3 : c₃ ≤ (d : ℝ) / 2 := by linarith
  have hc0' : c₀ ≤ (d : ℝ) / 2 := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hbdP : |aSignPos d ^ 2 / 2 - ctDelta5 1 ((d : ℝ) / 2)| ≤ C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
    ((hdim d (by linarith)).1).trans (mul_le_mul_of_nonneg_left (rpow_neg34_le_half hdpos) hC.le)
  have hbdN : |aSignNeg d ^ 2 / 2 - ctDelta5 (-1) ((d : ℝ) / 2)| ≤ C * ((d : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
    ((hdim d (by linarith)).2.1).trans (mul_le_mul_of_nonneg_left (rpow_neg34_le_half hdpos) hC.le)
  obtain ⟨hposP, hlogP⟩ := hWp d hcp' (aSignPos d) hbdP
  obtain ⟨hposN, hlogN⟩ := hWm d hcm' (aSignNeg d) hbdN
  set c : ℝ := (d : ℝ) / 2 with hc_def
  have hc1 : 1 ≤ c := le_trans hc₀ hc0'
  have hc0 : 0 < c := by linarith
  have hWX : c ^ (-(3 / 4 : ℝ)) ≤ c ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hX2_nn : 0 ≤ c ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hW_nn : 0 ≤ c ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hsmall : c ^ (-(2 / 3 : ℝ)) ≤ 1 / M := hc₃ c hc3
  -- the difference of the two models
  have hdiff : ceDensityLogModel 1 c - ceDensityLogModel (-1) c =
      -π + 2 * π ^ 3 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)) := by
    unfold ceDensityLogModel
    linear_combination ctTheta1_sub + 12 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)) * ctTheta3_sub
  set E : ℝ := (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignPos d| / 2))) -
      ceDensityLogModel 1 c) - (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2))) -
      ceDensityLogModel (-1) c) with hE
  have hE_bd : |E| ≤ (Cp + Cm) * c ^ (-(3 / 4 : ℝ)) := by
    have h6 := abs_sub (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignPos d| / 2))) -
      ceDensityLogModel 1 c) (Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2))) -
      ceDensityLogModel (-1) c)
    have h7 : Cp * c ^ (-(3 / 4 : ℝ)) + Cm * c ^ (-(3 / 4 : ℝ)) = (Cp + Cm) * c ^ (-(3 / 4 : ℝ)) := by ring
    rw [hE]
    linarith [hlogP, hlogN, h6, h7]
  -- the exponent `log V_+ - log V_- = -π + w`
  set w : ℝ := E + 2 * π ^ 3 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)) with hw
  have hu : Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignPos d| / 2))) -
      Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2))) = -π + w := by
    have h8 : Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignPos d| / 2))) -
        Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2))) =
        E + (ceDensityLogModel 1 c - ceDensityLogModel (-1) c) := by
      rw [hE]; ring
    rw [h8, hdiff, hw]
    ring
  have hX2_abs : |2 * π ^ 3 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ))| =
      2 * π ^ 3 * |airyOrderCoeff| * c ^ (-(2 / 3 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π ^ 3), abs_of_nonneg hX2_nn]
  have hwM : |w| ≤ M * c ^ (-(2 / 3 : ℝ)) := by
    have h1 : |w| ≤ |E| + |2 * π ^ 3 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ))| := by
      rw [hw]; exact abs_add_le _ _
    have hmul : (Cp + Cm) * c ^ (-(3 / 4 : ℝ)) ≤ (Cp + Cm) * c ^ (-(2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hWX (by positivity)
    have hMX : M * c ^ (-(2 / 3 : ℝ)) = 2 * (Cp + Cm) * c ^ (-(2 / 3 : ℝ)) +
        2 * π ^ 3 * |airyOrderCoeff| * c ^ (-(2 / 3 : ℝ)) + c ^ (-(2 / 3 : ℝ)) := by
      rw [hM]; ring
    have hCX : 0 ≤ (Cp + Cm) * c ^ (-(2 / 3 : ℝ)) := mul_nonneg (add_nonneg hCp hCm) hX2_nn
    linarith [hE_bd, hmul, h1, hX2_abs, hMX, hCX, hX2_nn]
  have hw1 : |w| ≤ 1 := by
    have h9 : M * c ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      calc M * c ^ (-(2 / 3 : ℝ)) ≤ M * (1 / M) := mul_le_mul_of_nonneg_left hsmall hM1.le
        _ = 1 := by field_simp
    linarith [hwM, h9]
  -- the ratio as `e^{-π} · exp(w)`
  have he0 : 0 < Real.exp (-π) := Real.exp_pos _
  have he1 : Real.exp (-π) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
  have hratio : (volume : Measure (Euc d)).real (Metric.ball 0 (|aSignPos d| / 2)) /
      (volume : Measure (Euc d)).real (Metric.ball 0 (|aSignNeg d| / 2)) = Real.exp (-π) * Real.exp w := by
    rw [← Real.exp_add, ← hu, Real.exp_sub, Real.exp_log hposP, Real.exp_log hposN]
  have hex := Real.abs_exp_sub_one_sub_id_le hw1
  have hw2 : w ^ 2 ≤ M ^ 2 * c ^ (-(3 / 4 : ℝ)) := by
    have h8 : |w| ^ 2 ≤ (M * c ^ (-(2 / 3 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg w) hwM 2
    rw [sq_abs] at h8
    have h10 : (M * c ^ (-(2 / 3 : ℝ))) ^ 2 = M ^ 2 * c ^ (-(4 / 3 : ℝ)) := by
      rw [mul_pow, rpow_neg_two_third_sq hc0]
    have h11 : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc w ^ 2 ≤ (M * c ^ (-(2 / 3 : ℝ))) ^ 2 := h8
      _ = M ^ 2 * c ^ (-(4 / 3 : ℝ)) := h10
      _ ≤ M ^ 2 * c ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h11 (by positivity)
  have hkey : Real.exp (-π) * Real.exp w - Real.exp (-π) * (1 + 2 * π ^ 3 * airyOrderCoeff * c ^ (-(2 / 3 : ℝ))) =
      Real.exp (-π) * (Real.exp w - 1 - w) + Real.exp (-π) * E := by
    rw [hw]
    ring
  rw [hratio, hkey]
  have hb1 : |Real.exp (-π) * (Real.exp w - 1 - w)| ≤ w ^ 2 := by
    rw [abs_mul, abs_of_pos he0]
    calc Real.exp (-π) * |Real.exp w - 1 - w| ≤ 1 * w ^ 2 :=
          mul_le_mul he1 hex (abs_nonneg _) zero_le_one
      _ = w ^ 2 := one_mul _
  have hb2 : |Real.exp (-π) * E| ≤ |E| := by
    rw [abs_mul, abs_of_pos he0]
    exact mul_le_of_le_one_left (abs_nonneg _) he1
  have htri2 := abs_add_le (Real.exp (-π) * (Real.exp w - 1 - w)) (Real.exp (-π) * E)
  have hC2 : ((Cp + Cm) + M ^ 2) * c ^ (-(3 / 4 : ℝ)) = (Cp + Cm) * c ^ (-(3 / 4 : ℝ)) + M ^ 2 * c ^ (-(3 / 4 : ℝ)) := by
    ring
  rw [hC2]
  linarith [htri2, hb1, hb2, hw2, hE_bd]

/-- info: 'FormalResearch.SignUncertainty.ce_density_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_density_exact

/-- info: 'FormalResearch.SignUncertainty.ce_density_ratio_CE_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_density_ratio_CE_minus

/-- info: 'FormalResearch.SignUncertainty.ce_density_ratio_plus_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_density_ratio_plus_minus

/-- info: 'FormalResearch.SignUncertainty.ce_density_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_density_core

/-- info: 'FormalResearch.SignUncertainty.ce_density_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_density_wrapper


end FormalResearch.SignUncertainty
