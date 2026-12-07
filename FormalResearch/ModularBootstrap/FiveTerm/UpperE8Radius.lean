module

public import FormalResearch.Special.AiryGoodCircles
public import FormalResearch.Special.AiryRatioBounds
public import FormalResearch.Special.AiryCftZeros
public import FormalResearch.Special.AiryZeroSpacing

/-!
# FIVE-U package E8, part 16: the good Airy radius `R_N` between `|a_N|` and `|a_{N+1}|`

`E8 (iv)` (`cts:Wtip-local`) needs a circle `|u| = R_N` with `|a_N| < R_N < |a_{N+1}|` at distance `≳ N^{-1/3}` from both, on which
`|Ai|²` is bounded below by `(1/(25π)) (1+R)^{-1/2} e(u)` and the Hermite-Biehler ratios satisfy `‖R_±‖ e ≤ 30 √π` on the respective half circles
(Paper I, `Special/AiryGoodCircles`, `AiryRatioBounds`; there the radius is only localised to `[k, k+1]`, here to the zero cell `N`).

* `good_circle_of_phase`: the lower bound for `|Ai|²` on every circle of radius `r ≥ 10` with `(2/3) r^{3/2} ∈ π/4 + πℕ`
  (the proof of `good_circle_exists`, with the radius as a hypothesis);
* `radius_cell`: for `N ≥ 10`, `R := ((3/2)(π/4 + Nπ))^{2/3}` satisfies `|a_N| + N^{-1/3}/3 ≤ R ≤ |a_{N+1}| - N^{-1/3}/3`
  (the weak phase bound `airyZero_phase_weak` and the elementary `cube_to_sq`);
* `good_circle_N`: the circle data (`CftCircleData` with the zeros `a_1, …, a_N`) and the ratio bounds on `|u| = R`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

/-- The lower bound for `|Ai|²` on a circle of radius `r ≥ 10` with `(2/3) r^{3/2} = π/4 + mπ`
(the body of `good_circle_exists`). -/
lemma good_circle_of_phase {r : ℝ} {m : ℕ} (hr10 : 10 ≤ r) (hm : 2 / 3 * r ^ (3 / 2 : ℝ) = π / 4 + m * π) :
    ∀ u : ℂ, ‖u‖ = r → 1 / (25 * π) * (1 + r) ^ (-(1 / 2) : ℝ) * airyEnv u ≤ ‖airyAiC u‖ ^ 2 := by
  have hrpos : 0 < r := by linarith
  intro u hu
  have hs3 := airyGC_three_le_sqrt hr10
  have hpi := Real.pi_pos
  have hr32 : r ^ (3 / 2 : ℝ) = r * √r := airyRpow_three_halves_eq hrpos
  have henv := airyEnv_pos u
  have hsqrt_pos : 0 < √r := by linarith
  have hw := airyOnePlus_rpow_le hrpos
  -- common target: ≤ e(u)/(c π √r)
  by_cases hcase : -(‖u‖ / 2) ≤ u.re
  · -- sector |arg u| ≤ 2π/3
    have hz : 0 < ‖u‖ := by rw [hu]; exact hrpos
    have hη : 5 / 48 / ((1 / 2 : ℝ) ^ 3 * √(1 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [hu, hr32]
      have h7 : (7 / 10 : ℝ) ≤ √(1 / 2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      have hden : (7 / 80 : ℝ) * (r * √r) ≤ (1 / 2 : ℝ) ^ 3 * √(1 / 2 : ℝ) * (r * √r) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by norm_num : (0:ℝ) ≤ (1 / 2) ^ 3))
          (by positivity : (0:ℝ) ≤ r * √r)
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul hr10 hs3 (by norm_num) (by linarith)]
    have := airyAiC_sq_ge_sector (z := u) (s := 1 / 2) (by norm_num) hz (by nlinarith) hη
    rw [hu] at this
    refine le_trans ?_ this
    have h1 : 1 / (25 * π) * (1 + r) ^ (-(1 / 2) : ℝ) ≤ 1 / (16 * π * √r) := by
      calc 1 / (25 * π) * (1 + r) ^ (-(1 / 2) : ℝ) ≤ 1 / (25 * π) * (1 / √r) := by gcongr
        _ ≤ 1 / (16 * π * √r) := by
          rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
          nlinarith
    calc 1 / (25 * π) * (1 + r) ^ (-(1 / 2) : ℝ) * airyEnv u ≤ 1 / (16 * π * √r) * airyEnv u := by gcongr
      _ = airyEnv u / (16 * π * √r) := by ring
  · -- sector near the negative axis
    have hlt : u.re < -(‖u‖ / 2) := not_le.mp hcase
    set q : ℂ := (-u) ^ (1 / 2 : ℂ) with hqdef
    have hq : NegSector q := NegSector_of_re_lt hlt
    have hq2 : q ^ 2 = -u := cpow_half_sq _
    have hqn : ‖q‖ ^ 2 = r := by rw [hqdef, norm_cpow_half_sq, norm_neg, hu]
    have hq3 : ‖q‖ ^ 3 = r ^ (3 / 2 : ℝ) := by
      rw [hqdef, airyNorm_cpow_half_pow_three, norm_neg, hu]
    have hqs : ‖q‖ = √r := by
      rw [← hqn, Real.sqrt_sq (norm_nonneg _)]
    have := airyAiC_neg_sq_ge hq m (by rw [hq3]; exact hm) (by rw [hqs]; exact hs3)
    have e : -(q ^ 2) = u := by rw [hq2, neg_neg]
    rw [e, hqs] at this
    refine le_trans ?_ this
    calc 1 / (25 * π) * (1 + r) ^ (-(1 / 2) : ℝ) * airyEnv u ≤ 1 / (25 * π) * (1 / √r) * airyEnv u := by
          gcongr
      _ = airyEnv u / (25 * π * √r) := by field_simp

/-- Cubes to squares: `0 ≤ x`, `y ≤ (9/4) s`, `y³ - x³ ≥ 9/4` give `y² - x² ≥ 1/(3 s)`. -/
lemma cube_to_sq {x y s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hy : y ≤ 9 / 4 * s) (h : 9 / 4 ≤ y ^ 3 - x ^ 3) :
    1 / (3 * s) ≤ y ^ 2 - x ^ 2 := by
  have hxy : x < y := by
    by_contra hc
    have hc := not_lt.mp hc
    rcases lt_or_ge y 0 with hy' | hy'
    · have : y ^ 3 < 0 := Odd.pow_neg (by decide) hy'
      linarith [pow_nonneg hx 3]
    · have : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy' hc 3
      linarith
  have hy0 : 0 < y := by linarith
  set d := y - x with hd
  have hd0 : 0 < d := by linarith
  have h1 : y ^ 3 - x ^ 3 = d * (y ^ 2 + x * y + x ^ 2) := by rw [hd]; ring
  have h2 : y ^ 2 + x * y + x ^ 2 ≤ 3 * y ^ 2 := by nlinarith only [hx, hxy]
  have h3 : 3 / 4 ≤ d * y ^ 2 := by nlinarith only [h, h1, h2, hd0]
  have h4 : d * y ≤ y ^ 2 - x ^ 2 := by
    have : y ^ 2 - x ^ 2 = d * (y + x) := by rw [hd]; ring
    rw [this]; nlinarith only [hd0, hx]
  refine le_trans ?_ h4
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [h3, hy, hd0, hy0, hs, mul_pos hd0 hy0]

/-- **The good radius in the cell `N`.** -/
lemma radius_cell {N : ℕ} (hN : 10 ≤ N) : ∃ R : ℝ, 10 ≤ R ∧ 2 / 3 * R ^ (3 / 2 : ℝ) = π / 4 + N * π ∧
    |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
    (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ R - |airyZero N| ∧ (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ |airyZero (N + 1)| - R := by
  have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  set t : ℝ := π / 4 + N * π with ht
  have ht0 : 0 ≤ 3 / 2 * t := by positivity
  set R : ℝ := (3 / 2 * t) ^ (2 / 3 : ℝ) with hR
  have hR32 : R ^ (3 / 2 : ℝ) = 3 / 2 * t := by rw [hR, ← Real.rpow_mul ht0]; norm_num
  have hR0 : 0 ≤ R := Real.rpow_nonneg ht0 _
  have hRp : 0 < R := by
    rcases hR0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by norm_num)] at hR32; nlinarith
    · exact h
  set ρ : ℝ := √R with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hRp
  have hρ2 : ρ ^ 2 = R := Real.sq_sqrt hR0
  have hρ3 : ρ ^ 3 = 3 / 2 * t := by
    rw [← hR32]
    calc ρ ^ 3 = ρ ^ 2 * ρ := by ring
      _ = R * ρ := by rw [hρ2]
      _ = R ^ (3 / 2 : ℝ) := (airyRpow_three_halves_eq hRp).symm
  have hR10 : 10 ≤ R := by
    by_contra hc
    have hc := not_le.mp hc
    have h1 : ρ < 16 / 5 := by nlinarith only [hρ2, hc, hρ0]
    have : ρ ^ 3 < (16 / 5) ^ 3 := pow_lt_pow_left₀ h1 hρ0.le (by norm_num)
    nlinarith only [this, hρ3, hN', hpi1, ht, mul_nonneg (sub_nonneg.2 hN') (sub_nonneg.2 hpi1.le)]
  -- the two neighbouring zeros
  set ρN : ℝ := airyZeroRoot N with hρN
  set ρM : ℝ := airyZeroRoot (N + 1) with hρM
  have hρN0 : 0 < ρN := airyZeroRoot_pos N
  have hρM0 : 0 < ρM := airyZeroRoot_pos (N + 1)
  have hpN := abs_le.mp (airyZero_phase_weak (n := N) (by omega))
  have hpM := abs_le.mp (airyZero_phase_weak (n := N + 1) (by omega))
  push_cast at hpM
  have hzN : |airyZero N| = ρN ^ 2 := by
    rw [airyZero_eq_neg_root_sq N, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hzM : |airyZero (N + 1)| = ρM ^ 2 := by
    rw [airyZero_eq_neg_root_sq (N + 1), abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hN1 : 9 / 4 ≤ ρ ^ 3 - ρN ^ 3 := by nlinarith only [hρ3, ht, hpN.2, hpi1]
  have hM1 : 9 / 4 ≤ ρM ^ 3 - ρ ^ 3 := by nlinarith only [hρ3, ht, hpM.1, hpi1]
  set s : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hN0 _
  have hs3 : s ^ 3 = N := by rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hinv : (N : ℝ) ^ (-(1 / 3) : ℝ) = 1 / s := by
    have e : (N : ℝ) ^ (-(1 / 3) : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hN0.le _
    rw [e]
    exact (one_div s).symm
  have hρle : ρ ≤ 9 / 4 * s := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    rw [mul_pow, hs3, hρ3]; nlinarith only [hN', hpi2, ht]
  have hρMle : ρM ≤ 9 / 4 * s := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    rw [mul_pow, hs3]; nlinarith only [hN', hpi2, hpM.2]
  have hρρN : ρN < ρ := by
    by_contra hc
    have : ρ ^ 3 ≤ ρN ^ 3 := pow_le_pow_left₀ hρ0.le (not_lt.mp hc) 3
    linarith
  have hρρM : ρ < ρM := by
    by_contra hc
    have : ρM ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ hρM0.le (not_lt.mp hc) 3
    linarith
  refine ⟨R, hR10, by rw [hR32]; ring, ?_, ?_, ?_, ?_⟩
  · rw [hzN, ← hρ2]; exact pow_lt_pow_left₀ hρρN hρN0.le (by norm_num)
  · rw [hzM, ← hρ2]; exact pow_lt_pow_left₀ hρρM hρ0.le (by norm_num)
  · rw [hzN, ← hρ2, hinv]
    have := cube_to_sq hρN0.le hs0 hρle hN1
    linarith [show 1 / s / 3 = 1 / (3 * s) by field_simp]
  · rw [hzM, ← hρ2, hinv]
    have := cube_to_sq hρ0.le hs0 hρMle hM1
    linarith [show 1 / s / 3 = 1 / (3 * s) by field_simp]

/-- **The good circle in the cell `N`**: zero data and the Hermite-Biehler ratio bounds on `|u| = R`. -/
theorem good_circle_N {N : ℕ} (hN : 10 ≤ N) : ∃ R : ℝ, |airyZero N| < R ∧ R < |airyZero (N + 1)| ∧
    (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ R - |airyZero N| ∧ (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ |airyZero (N + 1)| - R ∧
    10 ≤ R ∧ CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R ∧
    ∀ u : ℂ, ‖u‖ = R →
      1 / (25 * π) * (1 + R) ^ (-(1 / 2) : ℝ) * airyEnv u ≤ ‖airyAiC u‖ ^ 2 ∧
      (0 ≤ u.im → ‖(airyBiC u - I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π) ∧
      (u.im ≤ 0 → ‖(airyBiC u + I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π) := by
  obtain ⟨R, hR10, hph, h1, h2, h3, h4⟩ := radius_cell hN
  have hRp : 0 < R := by linarith
  have hgood := good_circle_of_phase hR10 hph
  have hne : ∀ u : ℂ, ‖u‖ = R → airyAiC u ≠ 0 := by
    intro u hu h0
    have := hgood u hu
    rw [h0, norm_zero] at this
    have : 0 < 1 / (25 * π) * (1 + R) ^ (-(1 / 2) : ℝ) * airyEnv u := by
      have := airyEnv_pos u
      have : 0 < (1 + R) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    linarith
  obtain ⟨N', hN', hD⟩ := airy_circleData hRp hne
  have hN1 : N ≤ N' := (hN' N (by omega)).mpr (by rw [← abs_of_neg (airyZero_neg N)] ; exact h1)
  have hN2 : N' ≤ N := by
    by_contra hc
    have := (hN' (N + 1) (by omega)).mpr |>.mt
    have h5 : N + 1 ≤ N' := by omega
    have := (hN' (N + 1) (by omega)).mp h5
    rw [← abs_of_neg (airyZero_neg (N + 1))] at this
    linarith
  have hNN : N' = N := le_antisymm hN2 hN1
  subst hNN
  refine ⟨R, h1, h2, h3, h4, hR10, hD, fun u hu => ⟨hgood u hu, fun hi => ?_, fun hi => ?_⟩⟩
  · exact airy_Rplus_bound hi (hu ▸ hgood u hu)
  · exact airy_Rminus_bound hi (hu ▸ hgood u hu)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.good_circle_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms good_circle_N

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
