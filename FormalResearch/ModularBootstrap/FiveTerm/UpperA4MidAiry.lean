module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4
public import FormalResearch.Special.AiryZeroSpacing

/-!
# FIVE-U assembly A4: the Airy amplitude on a cell of the zero `a_n`

`airy_cell_amp`: for `n ≥ n_1`, `v` in the Voronoi cell of `a_n` and `σ > 0` with `|σ Ai'(a_n)² - 1| ≤ θ ≤ 1/4`:
`(1 - C (n^{-2} + |v - |a_n|| n^{-2/3} + θ)) sin²(π(|a_n| - v)/σ)/(π √v) ≤ Ai(-v)²`.
This is `Ai(-v)² ≥ M²(-v) sin²(πς)` (with `M² = 1/(π√v)`) at the comb offset `ς = (|a_n| - v)/σ`, in the phase-free form
needed to turn `Ai² · (sin² πς + sinh² π√W)/sin² πς` into `Ai² + (π√v)⁻¹ sinh² π√W` (`airy_pt_lower`, a variation-of-constants
comparison with the sine at the zero, plus the energy asymptotic at the zero).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiry

open FormalResearch.Special UpperA4AiryPt UpperDesign

/-- Energy asymptotic at a zero: `|π Ai'(-r²)² - r| ≤ C_e r^{-5}`. -/
lemma energy_zero : ∃ Ce : ℝ, 0 < Ce ∧ ∀ r : ℝ, 2 ≤ r → airyAi (-r ^ 2) = 0 →
    |π * airyAi' (-r ^ 2) ^ 2 - r| ≤ Ce / r ^ 5 := by
  obtain ⟨Ce, hCe, hen⟩ := airy_energy_asymptotic
  refine ⟨Ce, hCe, fun r hr hz => ?_⟩
  have hr0 : 0 < r := by linarith
  have h := hen (r ^ 2) (by nlinarith)
  rw [hz, Real.sqrt_sq hr0.le, rpow_five_half r hr0] at h
  have e : π * (airyAi' (-r ^ 2) ^ 2 + r ^ 2 * 0 ^ 2) = π * airyAi' (-r ^ 2) ^ 2 := by simp
  rw [e] at h
  calc _ ≤ _ := h
    _ = Ce / r ^ 5 := by simp; ring


/-- On the cell of `a_n` (`n ≥ 10`): `|v - |a_n|| √|a_n| ≤ 181/100`. -/
lemma cell_hr {n : ℕ} (hn : 10 ≤ n) {v : ℝ} (hv : AiryCell n v) :
    abs (v - |airyZero n|) * √|airyZero n| ≤ 181 / 100 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hneg : ∀ k : ℕ, |airyZero k| = -airyZero k := fun k => abs_of_neg (airyZero_neg k)
  obtain ⟨hv1, hv2⟩ := hv
  simp only [hneg] at hv1 hv2 ⊢
  obtain ⟨-, g1⟩ := airyZero_gap_bounds (n := n) (by omega)
  obtain ⟨-, g2⟩ := airyZero_gap_bounds (n := n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at g2
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at g2
  -- cube roots
  set x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hx
  set y : ℝ := ((n : ℝ) - 1) ^ (1 / 3 : ℝ) with hy
  have hx0 : 0 < x := Real.rpow_pos_of_pos hn0 _
  have hy0 : 0 < y := Real.rpow_pos_of_pos hn1 _
  have hx3 : x ^ 3 = n := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hy3 : y ^ 3 = (n : ℝ) - 1 := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn1.le]; norm_num
  have hxy : x ≤ 1.04 * y := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    rw [mul_pow, hx3, hy3]
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hnx : (n : ℝ) ^ (-(1 / 3) : ℝ) = x⁻¹ := by rw [hx, Real.rpow_neg hn0.le]
  have hny : ((n : ℝ) - 1) ^ (-(1 / 3) : ℝ) = y⁻¹ := by rw [hy, Real.rpow_neg hn1.le]
  have hx2 : x ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  obtain ⟨-, a2⟩ := airyZero_abs_bounds (n := n) (by omega)
  rw [← hx2] at a2
  have hr : √(-airyZero n) ≤ 1.69 * x := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · nlinarith
  have hyx : y ≤ x := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hx0.le ?_
    rw [hx3, hy3]; linarith
  have hh : |v - -airyZero n| ≤ 1.025 * y⁻¹ := by
    rw [abs_le]
    have i1 : x⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 hyx
    rw [hnx] at g1; rw [hny] at g2
    constructor <;> nlinarith
  calc |v - -airyZero n| * √(-airyZero n) ≤ 1.025 * y⁻¹ * (1.69 * x) :=
        mul_le_mul hh hr (Real.sqrt_nonneg _) (by positivity)
    _ = 1.025 * 1.69 * (x / y) := by field_simp
    _ ≤ 1.025 * 1.69 * 1.04 := by
        have : x / y ≤ 1.04 := by rw [div_le_iff₀ hy0]; exact hxy
        nlinarith
    _ ≤ 181 / 100 := by norm_num


set_option maxHeartbeats 1000000 in
theorem airy_cell_amp : ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n1 ≤ (n : ℝ) → ∀ v σ θ : ℝ, AiryCell n v → 0 < σ →
    |σ * airyAi' (airyZero n) ^ 2 - 1| ≤ θ → θ ≤ 1 / 4 →
    (1 - C * ((n : ℝ) ^ (-2 : ℝ) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) + θ)) *
      (Real.sin (π * (|airyZero n| - v) / σ) ^ 2 / (π * √v)) ≤ airyAi (-v) ^ 2 := by
  obtain ⟨C1, hC1, hP⟩ := airy_pt_lower
  obtain ⟨Ce, hCe, hE⟩ := energy_zero
  have hpi := Real.pi_pos
  refine ⟨C1 + 14, max 10 (2 * Ce + 2), by positivity, fun n hn v σ θ hv hσ hθ hθ4 => ?_⟩
  have hn10 : (10 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hnCe : 2 * Ce + 2 ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hn10' : 10 ≤ n := by exact_mod_cast hn10
  have hn0 : (0 : ℝ) < n := by linarith
  have hneg : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg n)
  set t0 : ℝ := |airyZero n| with ht0
  have ht0pos : 0 < t0 := by rw [hneg]; exact neg_pos.2 (airyZero_neg n)
  obtain ⟨hlow, hup⟩ := airyZero_abs_cube_bounds (n := n) (by omega)
  obtain ⟨hlow2, -⟩ := airyZero_abs_bounds (n := n) (by omega)
  set r : ℝ := √t0 with hr
  have hr2 : r ^ 2 = t0 := Real.sq_sqrt ht0pos.le
  have hr0 : 0 < r := Real.sqrt_pos.2 ht0pos
  have hez : -r ^ 2 = airyZero n := by rw [hr2, hneg]; ring
  have hz : airyAi (-r ^ 2) = 0 := by rw [hez]; exact airyAi_airyZero n
  have hM : airyAi' (-r ^ 2) = airyAi' (airyZero n) := by rw [hez]
  set h : ℝ := v - t0 with hh
  have hhr' := cell_hr hn10' hv
  have hhr : |h| * r ≤ 2 := by rw [← hr]  at hhr'; linarith
  have hpn : (n : ℝ) ^ (2 / 3 : ℝ) ≤ t0 / 2.5 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hrge : 2 ≤ r := by
    have : (4 : ℝ) ≤ t0 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) ht0pos.le ?_
      rw [hneg]; rw [hneg] at ht0pos; nlinarith
    rw [hr]; apply Real.le_sqrt_of_sq_le; linarith
  have hA := hP r h hrge hz hhr
  rw [hM, hr2, show t0 + h = v by rw [hh]; ring] at hA
  -- the energy at the zero
  have hen := hE r hrge hz
  rw [hM] at hen
  set A : ℝ := airyAi' (airyZero n) ^ 2 with hAdef
  have hr6 : 16 * (n : ℝ) ^ 2 ≤ r ^ 6 := by
    have : r ^ 6 = t0 ^ 3 := by rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr2]
    rw [this, hneg]; exact hlow
  have hCe6 : Ce / r ^ 5 ≤ r / 20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : Ce * 20 ≤ r ^ 6 := by nlinarith
    nlinarith [pow_pos hr0 5]
  have hAr : π * A ≤ r + r / 20 := by linarith [(abs_le.1 hen).2]
  -- E1
  set E1 : ℝ := C1 * (1 / r ^ 6 + |h| / t0) with hE1
  have hnn2 : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hnn3 : 0 < (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have e2 : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_neg hn0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have e23 : (n : ℝ) ^ (-(2 / 3) : ℝ) = 1 / (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.rpow_neg hn0.le, one_div]
  have h1 : 1 / r ^ 6 ≤ (n : ℝ) ^ (-2 : ℝ) := by
    rw [e2]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have h2 : |h| / t0 ≤ |h| * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [e23, ← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg h)
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hE1le : E1 ≤ C1 * ((n : ℝ) ^ (-2 : ℝ) + |h| * (n : ℝ) ^ (-(2 / 3) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC1
  -- sine comparison
  set x : ℝ := π * h * A with hx
  set y : ℝ := π * h / σ with hy
  have hA0' : 0 ≤ A := sq_nonneg _
  have hxe : |x| = π * |h| * A := by
    rw [hx, abs_mul, abs_mul, abs_of_pos hpi, abs_of_nonneg hA0']
  have hxabs : |x| ≤ 2 := by
    rw [hxe]
    have : π * A ≤ r * (21 / 20) := by linarith
    calc π * |h| * A = |h| * (π * A) := by ring
      _ ≤ |h| * (r * (21 / 20)) := mul_le_mul_of_nonneg_left this (abs_nonneg h)
      _ = (|h| * r) * (21 / 20) := by ring
      _ ≤ 181 / 100 * (21 / 20) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          linarith
      _ ≤ 2 := by norm_num
  have hsx := sin_lb hxabs
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hθ
  have hσA : 3 / 4 ≤ σ * A := by linarith [(abs_le.1 hθ).1]
  have hA0 : 0 < A := by
    by_contra hcon
    have : A ≤ 0 := not_lt.1 hcon
    nlinarith [sq_nonneg (airyAi' (airyZero n))]
  have hdiff : |y - x| ≤ 20 / 3 * θ * |Real.sin x| := by
    have e : y - x = -(π * h) * (σ * A - 1) / σ := by
      rw [hy, hx]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos hpi, abs_of_pos hσ]
    have h3 : π * |h| * |σ * A - 1| / σ ≤ (4 / 3) * θ * (π * |h| * A) := by
      rw [div_le_iff₀ hσ]
      have h4 : π * |h| * |σ * A - 1| ≤ π * |h| * θ := mul_le_mul_of_nonneg_left hθ (by positivity)
      have h5 : 0 ≤ π * |h| * θ := by positivity
      nlinarith [mul_nonneg (mul_nonneg hpi.le (abs_nonneg h)) hθ0, mul_pos hpi hA0]
    calc _ = π * |h| * |σ * A - 1| / σ := by ring
      _ ≤ (4 / 3) * θ * |x| := by rw [hxe]; exact h3
      _ ≤ (4 / 3) * θ * (5 * |Real.sin x|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = _ := by ring
  have hcmp := sin_cmp (x := x) (y := y) (β := 20 / 3 * θ) (by positivity) hdiff
  set P : ℝ := π * √v with hPdef
  have hv0 : 0 < v := by
    have : |h| < t0 := by
      have : |h| * r ≤ 2 := hhr
      nlinarith [sq_nonneg (r - 2)]
    have := neg_abs_le h
    linarith [hh]
  have hP0 : 0 < P := mul_pos hpi (Real.sqrt_pos.2 hv0)
  have hq0 : 0 ≤ Real.sin y ^ 2 / P := div_nonneg (sq_nonneg _) hP0.le
  have hyy : Real.sin (π * (t0 - v) / σ) ^ 2 = Real.sin y ^ 2 := by
    rw [show π * (t0 - v) / σ = -y by rw [hy, hh]; ring, Real.sin_neg, neg_sq]
  rw [hyy]
  have hexpand : ∀ E θ' : ℝ, (C1 + 14) * ((n : ℝ) ^ (-2 : ℝ) + |h| * (n : ℝ) ^ (-(2 / 3) : ℝ) + θ') =
      C1 * ((n : ℝ) ^ (-2 : ℝ) + |h| * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
        14 * ((n : ℝ) ^ (-2 : ℝ) + |h| * (n : ℝ) ^ (-(2 / 3) : ℝ)) + (C1 + 14) * θ' := fun _ _ => by ring
  have hb0 : 0 ≤ |h| * (n : ℝ) ^ (-(2 / 3) : ℝ) := mul_nonneg (abs_nonneg h) hnn3.le
  have hCθ : 0 ≤ (C1 + 14) * θ := by positivity
  have hCtot : E1 + 2 * (20 / 3 * θ) ≤
      (C1 + 14) * ((n : ℝ) ^ (-2 : ℝ) + |h| * (n : ℝ) ^ (-(2 / 3) : ℝ) + θ) := by
    rw [hexpand 0 θ]
    have : (40 / 3) * θ ≤ (C1 + 14) * θ := by nlinarith
    linarith
  by_cases hE : 1 ≤ E1
  · have : (1 - (C1 + 14) * ((n : ℝ) ^ (-2 : ℝ) + |h| * (n : ℝ) ^ (-(2 / 3) : ℝ) + θ)) *
        (Real.sin y ^ 2 / P) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hq0
    linarith [sq_nonneg (airyAi (-v))]
  push Not at hE
  have hE0 : 0 ≤ 1 - E1 := by linarith
  have hq : (1 - 2 * (20 / 3 * θ)) * Real.sin y ^ 2 / P ≤ Real.sin x ^ 2 / P :=
    div_le_div_of_nonneg_right hcmp hP0.le
  have step1 : (1 - E1) * ((1 - 2 * (20 / 3 * θ)) * Real.sin y ^ 2 / P) ≤ airyAi (-v) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hq hE0) hA
  have step2 : (1 - (C1 + 14) * ((n : ℝ) ^ (-2 : ℝ) + |h| * (n : ℝ) ^ (-(2 / 3) : ℝ) + θ)) *
      (Real.sin y ^ 2 / P) ≤ (1 - E1) * ((1 - 2 * (20 / 3 * θ)) * Real.sin y ^ 2 / P) := by
    have hexp : (1 - E1) * ((1 - 2 * (20 / 3 * θ)) * Real.sin y ^ 2 / P) =
        (1 - E1) * (1 - 2 * (20 / 3 * θ)) * (Real.sin y ^ 2 / P) := by ring
    rw [hexp]
    apply mul_le_mul_of_nonneg_right _ hq0
    have hE1' : 0 ≤ E1 := by rw [hE1]; positivity
    have hexp2 : (1 - E1) * (1 - 2 * (20 / 3 * θ)) = 1 - E1 - 2 * (20 / 3 * θ) + 2 * (20 / 3) * (E1 * θ) := by ring
    have := mul_nonneg hE1' hθ0
    linarith
  exact step2.trans step1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiry.airy_cell_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_cell_amp

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiry
