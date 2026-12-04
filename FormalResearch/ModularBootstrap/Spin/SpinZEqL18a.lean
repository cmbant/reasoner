module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitL1
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitPJ

/-!
# SPIN-Z Part L (L1b, part ii): half-strip corner estimate (`eq:L18a`)

Paper III, `spinning_integer_liouville.tex`, Section `spinnotes:L3` ("Half-strip corner estimate",
equation `eq:L18a`, lines 224–228), via `spinZ_eqF29a_zero` (`SpinZSlitPJ`, `isl:eq-F29a` at
`b_t = 0`) and `spinZ_eqL19` (`SpinZSlitL1`, `eq:L19`).

For any `Δmax ≥ 0`, there exist `r, c, C > 0` and `p : ℕ` (`p = 5`) such that for all `a ≥ 100`,
all `N, M, j : ℕ` with `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `N + M ≤ a`, and `Δ = j / (2 a) ≤ Δmax`,
every `Φ ∈ SpinTestClass a`, and every `b' ∈ [0, r / 4]`:
`‖h8F a Φ N M j b'‖ * exp(12 a spinL (j / (2 a)) b') ≤ C * a ^ p * exp(-c * a) * M[Φ]`.

We also expose `spinZ_eqL18a_nm` with the explicit polynomial prefactor `N² * M * a²` (which
immediately implies `a ^ 5` under `N + M ≤ a`), valid for all `|b'| ≤ r / 4`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Geometry of `zetaZero` and folded kernels near the origin -/

/-- Elementary bound `|sinh x| ≤ 2 |x|` for `|x| ≤ 1`. -/
lemma corner_abs_sinh_le_two_mul {x : ℝ} (hx : |x| ≤ 1) : |Real.sinh x| ≤ 2 * |x| := by
  have habs : |Real.sinh x| = Real.sinh |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
    · rw [abs_of_nonpos h, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
  rw [habs]
  set t : ℝ := |x|
  have ht0 : 0 ≤ t := abs_nonneg x
  have ht1 : t ≤ 1 := hx
  have h1 : Real.exp t ≤ 1 + 2 * t := by
    have hbd := Real.exp_bound (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; exact ht1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at hbd
    have hupper := (abs_sub_le_iff.mp hbd).1
    rw [abs_of_nonneg ht0] at hupper
    have hfac : ((Nat.succ 2 : ℕ) : ℝ) / ((Nat.factorial 2 : ℝ) * (2 : ℕ)) = 3 / 4 := by
      norm_num [Nat.factorial]
    rw [hfac] at hupper
    nlinarith
  have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.sinh_eq]
  linarith

/-- Elementary bound `cosh x ≤ 2` for `|x| ≤ 1`. -/
lemma cosh_le_two_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x ≤ 2 := by
  rw [← Real.cosh_abs]
  set t : ℝ := |x|
  have ht0 : 0 ≤ t := abs_nonneg x
  have h1 : Real.exp t ≤ 3 := by
    have hle : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr hx
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.cosh_eq]
  linarith

/-- Elementary bound `1 / 2 ≤ cos θ` for `|θ| ≤ π / 3`. -/
lemma half_le_cos_of_abs_le_pi_div_three {θ : ℝ} (hθ : |θ| ≤ π / 3) :
    (1 : ℝ) / 2 ≤ Real.cos θ := by
  rw [← Real.cos_abs]
  have hmono := Real.strictAntiOn_cos.antitoneOn
  have hmem1 : |θ| ∈ Set.Icc 0 π := ⟨abs_nonneg θ, hθ.trans (by linarith [Real.pi_pos])⟩
  have hmem2 : π / 3 ∈ Set.Icc 0 π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hle := hmono hmem1 hmem2 hθ
  rwa [Real.cos_pi_div_three] at hle

/-- Elementary bound `2 * y ≤ sin (π * y)` for `0 ≤ y ≤ 1 / 2`. -/
lemma two_mul_le_sin_pi_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    2 * y ≤ Real.sin (π * y) := by
  have h := Real.mul_le_sin (x := π * y) (by positivity) (by nlinarith [Real.pi_pos])
  have heq : 2 / π * (π * y) = 2 * y := by field_simp [Real.pi_pos.ne']
  rwa [heq] at h

/-- On `‖b‖ ≤ r ≤ 1 / 128`, `‖zetaZero b‖ ≤ 20 * r`. -/
lemma norm_zetaZero_le_twenty_mul {r : ℝ} (hr : r ≤ 1 / 128) {b : ℂ} (hb : ‖b‖ ≤ r) :
    ‖zetaZero b‖ ≤ 20 * r := by
  have hr0 : 0 ≤ r := (norm_nonneg b).trans hb
  have hre : |b.re| ≤ r := (Complex.abs_re_le_norm b).trans hb
  have him : |b.im| ≤ r := (Complex.abs_im_le_norm b).trans hb
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi_re : |π * b.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, abs_nonneg b.re]
  have hpi_im : |π * b.im| ≤ π / 3 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, abs_nonneg b.im]
  obtain ⟨hsr, hsi, hcr, hci⟩ := sinh_re_im b
  have hcosh_ge : (1 : ℝ) / 2 ≤ ‖Complex.cosh (π * b)‖ := by
    have hsq : ((1 : ℝ) / 2) ^ 2 ≤ ‖Complex.cosh (π * b)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hcr, hci]
      have hch : 1 ≤ Real.cosh (π * b.re) := Real.one_le_cosh _
      have hcos : 1 / 2 ≤ Real.cos (π * b.im) := half_le_cos_of_abs_le_pi_div_three hpi_im
      have hprod : 1 / 2 ≤ Real.cosh (π * b.re) * Real.cos (π * b.im) := by nlinarith
      nlinarith [sq_nonneg (Real.sinh (π * b.re) * Real.sin (π * b.im))]
    nlinarith [norm_nonneg (Complex.cosh (π * b))]
  have hsinh_le : ‖Complex.sinh (π * b)‖ ≤ 10 * r := by
    have hsq : ‖Complex.sinh (π * b)‖ ^ 2 ≤ (10 * r) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsr, hsi]
      have hs1 : |Real.sinh (π * b.re)| ≤ 2 * (π * |b.re|) := by
        have := corner_abs_sinh_le_two_mul hpi_re
        rwa [abs_mul, abs_of_pos Real.pi_pos] at this
      have hc1 : |Real.cos (π * b.im)| ≤ 1 := Real.abs_cos_le_one _
      have hch1 : Real.cosh (π * b.re) ≤ 2 := cosh_le_two_of_abs_le_one hpi_re
      have hsin1 : |Real.sin (π * b.im)| ≤ π * |b.im| := by
        have := Real.abs_sin_le_abs (x := π * b.im)
        rwa [abs_mul, abs_of_pos Real.pi_pos] at this
      have ht1 : (Real.sinh (π * b.re) * Real.cos (π * b.im)) ^ 2 ≤ (2 * π * r) ^ 2 := by
        have h1 : |Real.sinh (π * b.re) * Real.cos (π * b.im)| ≤ 2 * π * r := by
          rw [abs_mul]
          calc |Real.sinh (π * b.re)| * |Real.cos (π * b.im)|
              ≤ (2 * (π * |b.re|)) * 1 := mul_le_mul hs1 hc1 (abs_nonneg _) (by positivity)
            _ ≤ 2 * π * r := by nlinarith [Real.pi_pos]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have ht2 : (Real.cosh (π * b.re) * Real.sin (π * b.im)) ^ 2 ≤ (2 * π * r) ^ 2 := by
        have h1 : |Real.cosh (π * b.re) * Real.sin (π * b.im)| ≤ 2 * π * r := by
          rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
          calc Real.cosh (π * b.re) * |Real.sin (π * b.im)|
              ≤ 2 * (π * |b.im|) := mul_le_mul hch1 hsin1 (abs_nonneg _) (by norm_num)
            _ ≤ 2 * π * r := by nlinarith [Real.pi_pos]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hpi2 : 8 * π ^ 2 ≤ 100 := by nlinarith [Real.pi_pos]
      have : (2 * π * r) ^ 2 + (2 * π * r) ^ 2 = (8 * π ^ 2) * r ^ 2 := by ring
      nlinarith [sq_nonneg r]
    nlinarith [norm_nonneg (Complex.sinh (π * b))]
  unfold zetaZero
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div]
  calc ‖Complex.sinh (π * b)‖ / ‖Complex.cosh (π * b)‖
      ≤ (10 * r) / (1 / 2) := div_le_div₀ (by positivity) hsinh_le (by norm_num) hcosh_ge
    _ = 20 * r := by ring

/-- On `‖b‖ ≤ 1 / 128` with `0 < b.im`, `b.im / 8 ≤ (zetaZero b).re`. -/
lemma zetaZero_re_ge_eighth_im {b : ℂ} (hb : ‖b‖ ≤ 1 / 128) (him_pos : 0 < b.im) :
    b.im / 8 ≤ (zetaZero b).re := by
  have hre : |b.re| ≤ 1 / 128 := (Complex.abs_re_le_norm b).trans hb
  have him : |b.im| ≤ 1 / 128 := (Complex.abs_im_le_norm b).trans hb
  have him_le : b.im ≤ 1 / 128 := by rwa [abs_of_pos him_pos] at him
  have habs_half : |b.im| < 1 / 2 := by linarith
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi_re : |π * b.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, abs_nonneg b.re]
  have hpi_im : |π * b.im| ≤ π / 3 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, abs_nonneg b.im]
  obtain ⟨hsr, hsi, hcr, hci⟩ := sinh_re_im b
  have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero habs_half
  have hns_pos : 0 < Complex.normSq (Complex.cosh (π * b)) := Complex.normSq_pos.mpr hc_ne
  have hns_le : Complex.normSq (Complex.cosh (π * b)) ≤ 8 := by
    rw [Complex.normSq_apply, hcr, hci]
    have hch : Real.cosh (π * b.re) ≤ 2 := cosh_le_two_of_abs_le_one hpi_re
    have hsh : |Real.sinh (π * b.re)| ≤ 2 := by
      have := corner_abs_sinh_le_two_mul hpi_re
      linarith
    have hc1 : |Real.cos (π * b.im)| ≤ 1 := Real.abs_cos_le_one _
    have hs1 : |Real.sin (π * b.im)| ≤ 1 := Real.abs_sin_le_one _
    have ht1 : (Real.cosh (π * b.re) * Real.cos (π * b.im)) ^ 2 ≤ 4 := by
      have h1 : |Real.cosh (π * b.re) * Real.cos (π * b.im)| ≤ 2 := by
        rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
        calc Real.cosh (π * b.re) * |Real.cos (π * b.im)|
            ≤ 2 * 1 := mul_le_mul hch hc1 (abs_nonneg _) (by norm_num)
          _ = 2 := mul_one 2
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cosh (π * b.re) * Real.cos (π * b.im))]
    have ht2 : (Real.sinh (π * b.re) * Real.sin (π * b.im)) ^ 2 ≤ 4 := by
      have h1 : |Real.sinh (π * b.re) * Real.sin (π * b.im)| ≤ 2 := by
        rw [abs_mul]
        calc |Real.sinh (π * b.re)| * |Real.sin (π * b.im)|
            ≤ 2 * 1 := mul_le_mul hsh hs1 (abs_nonneg _) (by norm_num)
          _ = 2 := mul_one 2
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.sinh (π * b.re) * Real.sin (π * b.im))]
    nlinarith
  have hre_eq : (zetaZero b).re =
      Real.sin (π * b.im) * Real.cos (π * b.im) / Complex.normSq (Complex.cosh (π * b)) := by
    unfold zetaZero
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, neg_neg]
    rw [Complex.div_im, hsr, hsi, hcr, hci]
    have hch : Real.cosh (π * b.re) ^ 2 - Real.sinh (π * b.re) ^ 2 = 1 := by
      rw [Real.cosh_sq]; ring
    have hnum :
        Real.cosh (π * b.re) * Real.sin (π * b.im) * (Real.cosh (π * b.re) * Real.cos (π * b.im)) -
        Real.sinh (π * b.re) * Real.cos (π * b.im) * (Real.sinh (π * b.re) * Real.sin (π * b.im)) =
        (Real.cosh (π * b.re) ^ 2 - Real.sinh (π * b.re) ^ 2) *
          (Real.sin (π * b.im) * Real.cos (π * b.im)) := by ring
    rw [← sub_div, hnum, hch, one_mul]
  have hsin_ge : 2 * b.im ≤ Real.sin (π * b.im) :=
    two_mul_le_sin_pi_mul him_pos.le (by linarith)
  have hcos_ge : 1 / 2 ≤ Real.cos (π * b.im) := half_le_cos_of_abs_le_pi_div_three hpi_im
  rw [hre_eq]
  have hprod : b.im ≤ Real.sin (π * b.im) * Real.cos (π * b.im) := by nlinarith
  calc b.im / 8
      ≤ (Real.sin (π * b.im) * Real.cos (π * b.im)) / 8 := by linarith
    _ ≤ (Real.sin (π * b.im) * Real.cos (π * b.im)) / Complex.normSq (Complex.cosh (π * b)) :=
        div_le_div_of_nonneg_left (by linarith) hns_pos hns_le

/-- When `0 < ζ.re` and `‖ζ‖ ≤ 1 / 2`, the edge harmonic mass obeys
`1 - slitHarmonicMass ζ ≤ (8 / π) * ζ.re`. -/
lemma one_sub_slitHarmonicMass_le {ζ : ℂ} (hζ : 0 < ζ.re) (hnorm : ‖ζ‖ ≤ 1 / 2) :
    1 - slitHarmonicMass ζ ≤ 8 / π * ζ.re := by
  obtain ⟨_, hInt_edge, hsum⟩ := slitHarmonicMass_add_edge hζ
  have h1 : 1 - slitHarmonicMass ζ = ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s := by linarith
  rw [h1]
  have him : |ζ.im| ≤ 1 / 2 := (Complex.abs_im_le_norm ζ).trans hnorm
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s ≤ 8 / π * ζ.re := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hsne : s ≠ 0 := hs0.ne'
    have hterm : ∀ σ : ℝ, |σ| = 1 →
        s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (σ * s⁻¹) ≤ 4 / π * ζ.re := by
      intro σ hσ
      have hden_eq : s ^ 2 * ((σ * s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2) =
          (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by
        field_simp [hsne]; ring
      have heq : s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (σ * s⁻¹) =
          ζ.re / (π * ((σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2)) := by
        unfold poissonKernel
        rw [← hden_eq]
        have hden_pos : (σ * s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2 ≠ 0 := by positivity
        field_simp [hsne, Real.pi_pos.ne', hden_pos]
      rw [heq]
      have hlow : (1 : ℝ) / 4 ≤ (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by
        have h1 : |ζ.im * s| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hs0]
          nlinarith [abs_nonneg ζ.im]
        have h2 : 1 / 2 ≤ |σ + ζ.im * s| := by
          have := abs_sub_abs_le_abs_add σ (ζ.im * s)
          rw [hσ] at this
          linarith
        have h3 : (1 / 2 : ℝ) ^ 2 ≤ |σ + ζ.im * s| ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        rw [sq_abs] at h3
        nlinarith [sq_nonneg (ζ.re * s)]
      calc ζ.re / (π * ((σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2))
          ≤ ζ.re / (π * (1 / 4)) := by
            refine div_le_div_of_nonneg_left hζ.le (by positivity) ?_
            exact mul_le_mul_of_nonneg_left hlow Real.pi_pos.le
        _ = 4 / π * ζ.re := by field_simp [Real.pi_pos.ne']
    unfold foldedEdgeKernel
    have hsplit :
        s⁻¹ ^ 2 * (poissonKernel (-ζ.im) ζ.re s⁻¹ + poissonKernel (-ζ.im) ζ.re (-s⁻¹)) =
        s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re ((1 : ℝ) * s⁻¹) +
        s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re ((-1 : ℝ) * s⁻¹) := by
      simp [mul_add]
    rw [hsplit]
    have hpos1 := hterm 1 (by norm_num)
    have hneg1 := hterm (-1) (by norm_num)
    have hsum4 : 4 / π * ζ.re + 4 / π * ζ.re = 8 / π * ζ.re := by ring
    linarith
  calc ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s
      ≤ ∫ _ in Ioo (0 : ℝ) 1, (8 / π * ζ.re) :=
        setIntegral_mono_on hInt_edge (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo hpt
    _ = 8 / π * ζ.re := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
        simp

/-- Lower bound on `foldedSlitKernel ζ v` for `‖ζ‖ ≤ 20 * r` and `v ≥ 40 * r`:
`ζ.re / (3 * π * v ^ 2) ≤ foldedSlitKernel ζ v`. -/
lemma foldedSlitKernel_ge_div_three_pi_sq {ζ : ℂ} {r v : ℝ} (hζ : 0 < ζ.re)
    (hnorm : ‖ζ‖ ≤ 20 * r) (hv : 40 * r ≤ v) (hv_pos : 0 < v) :
    ζ.re / (3 * π * v ^ 2) ≤ foldedSlitKernel ζ v := by
  have hre : ζ.re ≤ v / 2 := by
    have := (Complex.re_le_norm ζ).trans hnorm; linarith
  have him : |ζ.im| ≤ v / 2 := by
    have := (Complex.abs_im_le_norm ζ).trans hnorm; linarith
  have hden : (v - -ζ.im) ^ 2 + ζ.re ^ 2 ≤ 3 * v ^ 2 := by
    have h1 : |v + ζ.im| ≤ 3 / 2 * v := by
      calc |v + ζ.im| ≤ |v| + |ζ.im| := abs_add_le v ζ.im
        _ = v + |ζ.im| := by rw [abs_of_pos hv_pos]
        _ ≤ 3 / 2 * v := by linarith
    have h2 : (v + ζ.im) ^ 2 ≤ (3 / 2 * v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : ζ.re ^ 2 ≤ (v / 2) ^ 2 := pow_le_pow_left₀ hζ.le hre 2
    have hsub : v - -ζ.im = v + ζ.im := by ring
    rw [hsub]
    nlinarith
  have hpk : ζ.re / (3 * π * v ^ 2) ≤ poissonKernel (-ζ.im) ζ.re v := by
    unfold poissonKernel
    have hpos : 0 < π * ((v - -ζ.im) ^ 2 + ζ.re ^ 2) := by positivity
    calc ζ.re / (3 * π * v ^ 2)
        = ζ.re / (π * (3 * v ^ 2)) := by ring
      _ ≤ ζ.re / (π * ((v - -ζ.im) ^ 2 + ζ.re ^ 2)) :=
          div_le_div_of_nonneg_left hζ.le hpos (mul_le_mul_of_nonneg_left hden Real.pi_pos.le)
  unfold foldedSlitKernel
  linarith [poissonKernel_nonneg (x := -ζ.im) hζ.le (-v)]

/-! ### Section 2: Half-strip potential bound with explicit corner radius `r(Δmax)` -/

/-- Explicit corner radius `r(Δmax) = exp(-5 * (32 * √Δmax + 2000)) / 128`. -/
noncomputable def cornerRadius (Δmax : ℝ) : ℝ :=
  Real.exp (-5 * (32 * Real.sqrt Δmax + 2000)) / 128

lemma cornerRadius_pos (Δmax : ℝ) : 0 < cornerRadius Δmax := by
  unfold cornerRadius; positivity

lemma cornerRadius_le (Δmax : ℝ) : cornerRadius Δmax ≤ 1 / 128 := by
  unfold cornerRadius
  have hsq : 0 ≤ Real.sqrt Δmax := Real.sqrt_nonneg Δmax
  have hexp : Real.exp (-5 * (32 * Real.sqrt Δmax + 2000)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- Helper: `12 * spinL Δ x = 4 * π * (√(x² + Δ) + |x|)`. -/
lemma twelve_spinL_eq (Δ x : ℝ) :
    12 * spinL Δ x = 4 * π * (Real.sqrt (x ^ 2 + Δ) + |x|) := by
  unfold spinL; ring

/-- Potential bound on the upper semicircle `‖b‖ ≤ cornerRadius Δmax`, `0 < b.im`:
for `0 ≤ Δ ≤ Δmax` and `|b'| ≤ r / 4`,
`slitHarmonicExt 0 Δ 0 0 (zetaZero b) + 12 * spinL Δ b' ≤ -250 * b.im + 7 * r`. -/
lemma corner_potential_bound {Δmax Δ b' : ℝ} (hΔ0 : 0 ≤ Δ) (hΔmax : Δ ≤ Δmax)
    (hb' : |b'| ≤ cornerRadius Δmax / 4) {b : ℂ}
    (hb_norm : ‖b‖ ≤ cornerRadius Δmax) (hb_im : 0 < b.im) :
    slitHarmonicExt 0 Δ 0 0 (zetaZero b) + 12 * spinL Δ b' ≤
      -250 * b.im + 7 * cornerRadius Δmax := by
  set r : ℝ := cornerRadius Δmax with hr_def
  have hr_pos : 0 < r := cornerRadius_pos Δmax
  have hr_le : r ≤ 1 / 128 := cornerRadius_le Δmax
  have hb_strip : b ∈ spinZUpperHalfStrip := by
    refine ⟨hb_im, ?_⟩
    have := (Complex.abs_im_le_norm b).trans hb_norm
    rw [abs_of_pos hb_im] at this
    linarith
  set ζ : ℂ := zetaZero b with hζ_def
  have hζ_re : 0 < ζ.re := zetaZero_re_pos hb_strip
  have hζ_norm : ‖ζ‖ ≤ 20 * r := norm_zetaZero_le_twenty_mul hr_le hb_norm
  have hζ_half : ‖ζ‖ ≤ 1 / 2 := by linarith
  have hζ_re_ge : b.im / 8 ≤ ζ.re := zetaZero_re_ge_eighth_im (hb_norm.trans hr_le) hb_im
  -- Integrability of `12 * spinL Δ (slitX 0 v) * foldedSlitKernel ζ v` and `slitX 0 v * foldedSlitKernel ζ v`
  obtain ⟨hInt_ker, _, _⟩ := slitHarmonicMass_add_edge hζ_re
  have hInt_spinL : IntegrableOn (fun v : ℝ =>
      (12 * spinL Δ (slitX 0 v)) * foldedSlitKernel ζ v) (Ioo 0 1) := by
    have hmeas : Measurable (fun x : ℝ => 12 * spinL Δ x) := by
      unfold spinL; fun_prop
    have hbd : ∀ x : ℝ, (0 : ℝ) < x → |12 * spinL Δ x| ≤ (8 * π * (1 + Real.sqrt Δ)) * (1 + |x|) := by
      intro x _
      rw [twelve_spinL_eq]
      have hnn : 0 ≤ 4 * π * (Real.sqrt (x ^ 2 + Δ) + |x|) := by positivity
      rw [abs_of_nonneg hnn]
      have hsq : Real.sqrt (x ^ 2 + Δ) ≤ Real.sqrt Δ + |x| := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt hΔ0, sq_abs]
        nlinarith [Real.sqrt_nonneg Δ, abs_nonneg x]
      have h1 : Real.sqrt (x ^ 2 + Δ) + |x| ≤ 2 * (1 + Real.sqrt Δ) * (1 + |x|) := by
        nlinarith [Real.sqrt_nonneg Δ, abs_nonneg x]
      nlinarith [Real.pi_pos]
    have hsub := integrableOn_of_linear_growth_slit (bt := 0) (KS := 8 * π * (1 + Real.sqrt Δ))
      le_rfl (by positivity) hζ_re hmeas hbd
    have hA0 : aOfBt 0 = 0 := by simp [aOfBt]
    rwa [hA0] at hsub
  have hInt_slitX : IntegrableOn (fun v : ℝ => slitX 0 v * foldedSlitKernel ζ v) (Ioo 0 1) := by
    have hsub := integrableOn_of_linear_growth_slit (bt := 0) (KS := 1) le_rfl zero_le_one
      hζ_re measurable_id (fun x _ => by simp only [id_eq]; linarith [abs_nonneg x])
    have hA0 : aOfBt 0 = 0 := by simp [aOfBt]
    rwa [hA0] at hsub
  -- Step 1: Split `-12 spinL Δ (slitX 0 v) ≤ -4 π √Δ - 4 π slitX 0 v`
  have hExt_eq : slitHarmonicExt 0 Δ 0 0 ζ =
      ∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX 0 v)) * foldedSlitKernel ζ v := by
    unfold slitHarmonicExt
    simp
  have hExt_le : slitHarmonicExt 0 Δ 0 0 ζ ≤
      -4 * π * Real.sqrt Δ * slitHarmonicMass ζ -
      4 * π * ∫ v in Ioo (0 : ℝ) 1, slitX 0 v * foldedSlitKernel ζ v := by
    rw [hExt_eq]
    have hpt : ∀ v ∈ Ioo (0 : ℝ) 1,
        (-12 * spinL Δ (slitX 0 v)) * foldedSlitKernel ζ v ≤
        (-4 * π * Real.sqrt Δ) * foldedSlitKernel ζ v +
        (-4 * π) * (slitX 0 v * foldedSlitKernel ζ v) := by
      intro v _
      have hx_nn : 0 ≤ slitX 0 v := slitX_nonneg_of_nonneg
      have hk_nn : 0 ≤ foldedSlitKernel ζ v := foldedSlitKernel_nonneg hζ_re.le v
      have hsq_ge : Real.sqrt Δ ≤ Real.sqrt (slitX 0 v ^ 2 + Δ) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (slitX 0 v)])
      have h12 : 4 * π * Real.sqrt Δ + 4 * π * slitX 0 v ≤ 12 * spinL Δ (slitX 0 v) := by
        rw [twelve_spinL_eq, abs_of_nonneg hx_nn]
        nlinarith [Real.pi_pos]
      have hneg : -12 * spinL Δ (slitX 0 v) ≤ -4 * π * Real.sqrt Δ + (-4 * π) * slitX 0 v := by
        linarith
      calc (-12 * spinL Δ (slitX 0 v)) * foldedSlitKernel ζ v
          ≤ (-4 * π * Real.sqrt Δ + (-4 * π) * slitX 0 v) * foldedSlitKernel ζ v :=
            mul_le_mul_of_nonneg_right hneg hk_nn
        _ = (-4 * π * Real.sqrt Δ) * foldedSlitKernel ζ v +
            (-4 * π) * (slitX 0 v * foldedSlitKernel ζ v) := by ring
    have hInt_lhs : IntegrableOn (fun v : ℝ => (-12 * spinL Δ (slitX 0 v)) * foldedSlitKernel ζ v)
        (Ioo 0 1) := by
      simpa [neg_mul] using hInt_spinL.neg
    have hInt_rhs : IntegrableOn (fun v : ℝ => (-4 * π * Real.sqrt Δ) * foldedSlitKernel ζ v +
        (-4 * π) * (slitX 0 v * foldedSlitKernel ζ v)) (Ioo 0 1) :=
      (hInt_ker.const_mul _).add (hInt_slitX.const_mul _)
    calc ∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX 0 v)) * foldedSlitKernel ζ v
        ≤ ∫ v in Ioo (0 : ℝ) 1, ((-4 * π * Real.sqrt Δ) * foldedSlitKernel ζ v +
            (-4 * π) * (slitX 0 v * foldedSlitKernel ζ v)) :=
          setIntegral_mono_on hInt_lhs hInt_rhs measurableSet_Ioo hpt
      _ = (∫ v in Ioo (0 : ℝ) 1, (-4 * π * Real.sqrt Δ) * foldedSlitKernel ζ v) +
          (∫ v in Ioo (0 : ℝ) 1, (-4 * π) * (slitX 0 v * foldedSlitKernel ζ v)) :=
          integral_add (hInt_ker.const_mul _) (hInt_slitX.const_mul _)
      _ = -4 * π * Real.sqrt Δ * slitHarmonicMass ζ -
          4 * π * ∫ v in Ioo (0 : ℝ) 1, slitX 0 v * foldedSlitKernel ζ v := by
          rw [integral_const_mul, integral_const_mul]
          unfold slitHarmonicMass; ring
  -- Step 2: Lower bound `∫_{0}^{1} slitX 0 v * foldedSlitKernel ζ v` via `[40 r, 1/2]`
  have h40r_lt : 40 * r < 1 / 2 := by linarith
  have hsub_Ioo : Ioo (40 * r) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := by
    intro v hv; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hlow_int : (ζ.re / (6 * π ^ 2)) * Real.log (1 / (80 * r)) ≤
      ∫ v in Ioo (0 : ℝ) 1, slitX 0 v * foldedSlitKernel ζ v := by
    have hInt_inv : IntegrableOn (fun v : ℝ => (ζ.re / (6 * π ^ 2)) * v⁻¹) (Ioo (40 * r) (1 / 2)) := by
      have hcont : ContinuousOn (fun v : ℝ => (ζ.re / (6 * π ^ 2)) * v⁻¹) (Icc (40 * r) (1 / 2)) := by
        intro v hv
        have hvne : v ≠ 0 := by linarith [hv.1]
        exact (continuousAt_const.mul (continuousAt_inv₀ hvne)).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpt_low : ∀ v ∈ Ioo (40 * r) (1 / 2),
        (ζ.re / (6 * π ^ 2)) * v⁻¹ ≤ slitX 0 v * foldedSlitKernel ζ v := by
      intro v hv
      have hv0 : 0 < v := by linarith [hv.1]
      have hv1 : v < 1 := by linarith [hv.2]
      have hx_ge : v / (2 * π) ≤ slitX 0 v := slitX_ge_div_two_pi le_rfl hv0.le hv1
      have hk_ge : ζ.re / (3 * π * v ^ 2) ≤ foldedSlitKernel ζ v :=
        foldedSlitKernel_ge_div_three_pi_sq hζ_re hζ_norm hv.1.le hv0
      calc (ζ.re / (6 * π ^ 2)) * v⁻¹
          = (v / (2 * π)) * (ζ.re / (3 * π * v ^ 2)) := by
            field_simp [hv0.ne', Real.pi_pos.ne']; ring
        _ ≤ slitX 0 v * foldedSlitKernel ζ v :=
            mul_le_mul hx_ge hk_ge (by positivity) (slitX_nonneg_of_nonneg)
    have heval : ∫ v in Ioo (40 * r) (1 / 2), (ζ.re / (6 * π ^ 2)) * v⁻¹ =
        (ζ.re / (6 * π ^ 2)) * Real.log (1 / (80 * r)) := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le h40r_lt.le,
        integral_inv_of_pos (by positivity) (by positivity)]
      congr 1
      have hrat : (1 / 2 : ℝ) / (40 * r) = 1 / (80 * r) := by field_simp [hr_pos.ne']; ring
      rw [hrat]
    calc (ζ.re / (6 * π ^ 2)) * Real.log (1 / (80 * r))
        = ∫ v in Ioo (40 * r) (1 / 2), (ζ.re / (6 * π ^ 2)) * v⁻¹ := heval.symm
      _ ≤ ∫ v in Ioo (40 * r) (1 / 2), slitX 0 v * foldedSlitKernel ζ v :=
          setIntegral_mono_on hInt_inv (hInt_slitX.mono_set hsub_Ioo) measurableSet_Ioo hpt_low
      _ ≤ ∫ v in Ioo (0 : ℝ) 1, slitX 0 v * foldedSlitKernel ζ v :=
          setIntegral_mono_set hInt_slitX
            (Eventually.of_forall fun v =>
              mul_nonneg slitX_nonneg_of_nonneg (foldedSlitKernel_nonneg hζ_re.le v))
            (Eventually.of_forall hsub_Ioo)
  -- Step 3: Add `12 * spinL Δ b' ≤ 4 π √Δ + 8 π |b'|` and cancel `4 π √Δ`
  have h12_b' : 12 * spinL Δ b' ≤ 4 * π * Real.sqrt Δ + 8 * π * |b'| := by
    rw [twelve_spinL_eq]
    have hsq : Real.sqrt (b' ^ 2 + Δ) ≤ Real.sqrt Δ + |b'| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : (Real.sqrt Δ + |b'|) ^ 2 = Δ + 2 * Real.sqrt Δ * |b'| + b' ^ 2 := by
        rw [add_sq, Real.sq_sqrt hΔ0, sq_abs]
      nlinarith [Real.sqrt_nonneg Δ, abs_nonneg b']
    nlinarith [Real.pi_pos]
  have hmass_ge : 1 - 8 / π * ζ.re ≤ slitHarmonicMass ζ := by
    linarith [one_sub_slitHarmonicMass_le hζ_re hζ_half]
  -- Step 4: Coefficient bound `32 √Δ - (2 / (3 π)) log(1 / (80 r)) ≤ -2000`
  have hlog_ge : 5 * (32 * Real.sqrt Δmax + 2000) ≤ Real.log (1 / (80 * r)) := by
    have harg : Real.exp (5 * (32 * Real.sqrt Δmax + 2000)) ≤ 1 / (80 * r) := by
      rw [hr_def]; unfold cornerRadius
      have h1 : 1 / (80 * (Real.exp (-5 * (32 * Real.sqrt Δmax + 2000)) / 128)) =
          (128 / 80 : ℝ) * Real.exp (5 * (32 * Real.sqrt Δmax + 2000)) := by
        rw [show -5 * (32 * Real.sqrt Δmax + 2000) = -(5 * (32 * Real.sqrt Δmax + 2000)) by ring,
          Real.exp_neg]
        field_simp [(Real.exp_pos _).ne']
      rw [h1]
      have hexp_pos : 0 < Real.exp (5 * (32 * Real.sqrt Δmax + 2000)) := Real.exp_pos _
      linarith
    calc 5 * (32 * Real.sqrt Δmax + 2000)
        = Real.log (Real.exp (5 * (32 * Real.sqrt Δmax + 2000))) := (Real.log_exp _).symm
      _ ≤ Real.log (1 / (80 * r)) := Real.log_le_log (Real.exp_pos _) harg
  have hcoeff : 32 * Real.sqrt Δ - 2 / (3 * π) * Real.log (1 / (80 * r)) ≤ -2000 := by
    have hsq_mono : Real.sqrt Δ ≤ Real.sqrt Δmax := Real.sqrt_le_sqrt hΔmax
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hinv_gt : (1 : ℝ) / 5 ≤ 2 / (3 * π) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hmul : 32 * Real.sqrt Δmax + 2000 ≤ 2 / (3 * π) * Real.log (1 / (80 * r)) := by
      calc 32 * Real.sqrt Δmax + 2000
          = (1 / 5) * (5 * (32 * Real.sqrt Δmax + 2000)) := by ring
        _ ≤ (2 / (3 * π)) * Real.log (1 / (80 * r)) :=
            mul_le_mul hinv_gt hlog_ge (by positivity) (by positivity)
    linarith
  -- Step 5: Assemble
  have hterm1 : -4 * π * Real.sqrt Δ * slitHarmonicMass ζ + 4 * π * Real.sqrt Δ ≤
      32 * Real.sqrt Δ * ζ.re := by
    have h1 : 4 * π * Real.sqrt Δ * (1 - slitHarmonicMass ζ) ≤
        4 * π * Real.sqrt Δ * (8 / π * ζ.re) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 4 * π * Real.sqrt Δ * (8 / π * ζ.re) = 32 * Real.sqrt Δ * ζ.re := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hterm2 : -4 * π * ∫ v in Ioo (0 : ℝ) 1, slitX 0 v * foldedSlitKernel ζ v ≤
      -(2 / (3 * π) * Real.log (1 / (80 * r))) * ζ.re := by
    have h1 := mul_le_mul_of_nonneg_left hlow_int (by positivity : (0 : ℝ) ≤ 4 * π)
    have h2 : 4 * π * (ζ.re / (6 * π ^ 2) * Real.log (1 / (80 * r))) =
        2 / (3 * π) * Real.log (1 / (80 * r)) * ζ.re := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hcomb : (32 * Real.sqrt Δ - 2 / (3 * π) * Real.log (1 / (80 * r))) * ζ.re ≤ -250 * b.im := by
    calc (32 * Real.sqrt Δ - 2 / (3 * π) * Real.log (1 / (80 * r))) * ζ.re
        ≤ (-2000) * ζ.re := mul_le_mul_of_nonneg_right hcoeff hζ_re.le
      _ ≤ (-2000) * (b.im / 8) := by linarith
      _ = -250 * b.im := by ring
  have hb'_term : 8 * π * |b'| ≤ 7 * r := by
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  linarith

/-! ### Section 3: Disc Möbius pullback, logarithmic sine integral, and Jensen averaging -/

/-- Real Möbius automorphism of the unit disc sending `0 ↦ u` (`|u| ≤ 1/4`):
`φ_u(w) = (w + u) / (1 + u w)`. -/
noncomputable def mobiusDisk (u : ℝ) (w : ℂ) : ℂ :=
  (w + (u : ℂ)) / (1 + (u : ℂ) * w)

lemma mobiusDisk_zero (u : ℝ) : mobiusDisk u 0 = (u : ℂ) := by
  simp [mobiusDisk]

lemma mobiusDisk_conj (u : ℝ) (w : ℂ) :
    mobiusDisk u (starRingEnd ℂ w) = starRingEnd ℂ (mobiusDisk u w) := by
  unfold mobiusDisk
  simp [map_div₀, map_add, map_mul, Complex.conj_ofReal]

lemma mobiusDisk_den_ne_zero {u : ℝ} (hu : |u| ≤ 1 / 4) {w : ℂ} (hw : ‖w‖ < 2) :
    1 + (u : ℂ) * w ≠ 0 := by
  intro h
  have h1 : ‖(u : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg u, norm_nonneg w]
  have h2 : (u : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right h
  rw [h2, norm_neg, norm_one] at h1
  linarith

lemma norm_mobiusDisk_circle {u : ℝ} (hu : |u| ≤ 1 / 4) (α : ℝ) :
    ‖mobiusDisk u (circleMap 0 1 α)‖ = 1 := by
  set w : ℂ := circleMap 0 1 α
  have hw_norm : ‖w‖ = 1 := by simp [w, circleMap]
  have hden : 1 + (u : ℂ) * w ≠ 0 := mobiusDisk_den_ne_zero hu (by linarith)
  unfold mobiusDisk
  rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.mpr hden).ne']
  have hsq : ‖w + (u : ℂ)‖ ^ 2 = ‖1 + (u : ℂ) * w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    have hunit : w.re * w.re + w.im * w.im = 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [hw_norm, one_pow, Complex.normSq_apply] at this
      exact this
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, add_zero, zero_mul,
      sub_zero, zero_add]
    linear_combination (1 - u ^ 2) * hunit
  nlinarith [norm_nonneg (w + (u : ℂ)), norm_nonneg (1 + (u : ℂ) * w)]

lemma mobiusDisk_circle_im_ge {u : ℝ} (hu : |u| ≤ 1 / 4) {α : ℝ} (hα0 : 0 < α) (hαπ : α < π) :
    (3 : ℝ) / 5 * Real.sin α ≤ (mobiusDisk u (circleMap 0 1 α)).im := by
  set w : ℂ := circleMap 0 1 α
  have hw_re : w.re = Real.cos α := by simp [w, circleMap]
  have hw_im : w.im = Real.sin α := by simp [w, circleMap]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hcos_abs : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
  have hden_ns : Complex.normSq (1 + (u : ℂ) * w) = 1 + 2 * u * Real.cos α + u ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add, hw_re,
      hw_im]
    have hpy := Real.cos_sq_add_sin_sq α
    nlinarith
  have him_eq : (mobiusDisk u w).im = (1 - u ^ 2) * Real.sin α / (1 + 2 * u * Real.cos α + u ^ 2) := by
    unfold mobiusDisk
    rw [Complex.div_im, hden_ns]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_mul, sub_zero, zero_add,
      hw_re, hw_im]
    ring
  rw [him_eq]
  have hu2 : u ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hnum_ge : 15 / 16 ≤ 1 - u ^ 2 := by linarith
  have hden_pos : 0 < 1 + 2 * u * Real.cos α + u ^ 2 := by
    have h1 : |u * Real.cos α| ≤ 1 / 4 := by
      rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg (Real.cos α)]
    linarith [(abs_le.mp h1).1, sq_nonneg u]
  have hden_le : 1 + 2 * u * Real.cos α + u ^ 2 ≤ 25 / 16 := by
    have h1 : |u * Real.cos α| ≤ 1 / 4 := by
      rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg (Real.cos α)]
    linarith [(abs_le.mp h1).2, hu2]
  have hfrac : (3 : ℝ) / 5 ≤ (1 - u ^ 2) / (1 + 2 * u * Real.cos α + u ^ 2) := by
    rw [le_div_iff₀ hden_pos]; linarith
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hfrac hsin_pos.le

/-- Pullback of a strip-holomorphic function along `w ↦ r * mobiusDisk u w` is analytic on `ball 0 2`
when `0 < r ≤ 1 / 128` and `|u| ≤ 1 / 4`. -/
lemma analyticOnNhd_mobius_pullback {H : ℂ → ℂ} {r u : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 128) (hu : |u| ≤ 1 / 4)
    (hH : DifferentiableOn ℂ H (spinStrip (1 / 2))) :
    AnalyticOnNhd ℂ (fun w : ℂ => H ((r : ℂ) * mobiusDisk u w)) (ball 0 2) := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => H ((r : ℂ) * mobiusDisk u w)) (ball 0 2) := by
    intro w hw
    have hw_norm : ‖w‖ < 2 := mem_ball_zero_iff.mp hw
    have hden_ne : 1 + (u : ℂ) * w ≠ 0 := mobiusDisk_den_ne_zero hu hw_norm
    have hden_ge : (1 : ℝ) / 2 ≤ ‖1 + (u : ℂ) * w‖ := by
      have h1 : ‖(u : ℂ) * w‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg u, norm_nonneg w]
      have h2 := norm_sub_norm_le (1 : ℂ) (-((u : ℂ) * w))
      rw [sub_neg_eq_add, norm_one, norm_neg] at h2
      linarith
    have hnum_le : ‖w + (u : ℂ)‖ ≤ 9 / 4 := by
      calc ‖w + (u : ℂ)‖ ≤ ‖w‖ + ‖(u : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + |u| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 9 / 4 := by linarith
    have hmem : (r : ℂ) * mobiusDisk u w ∈ spinStrip (1 / 2) := by
      change |((r : ℂ) * mobiusDisk u w).im| < 1 / 2
      have hn : ‖(r : ℂ) * mobiusDisk u w‖ ≤ (9 / 2) * r := by
        unfold mobiusDisk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_div]
        calc r * (‖w + (u : ℂ)‖ / ‖1 + (u : ℂ) * w‖)
            ≤ r * ((9 / 4) / (1 / 2)) := by gcongr
          _ = (9 / 2) * r := by ring
      have := (Complex.abs_im_le_norm _).trans hn
      linarith
    have hH_at : DifferentiableAt ℂ H ((r : ℂ) * mobiusDisk u w) :=
      hH.differentiableAt (isOpen_spinStrip.mem_nhds hmem)
    have hφ_at : DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) * mobiusDisk u z) w := by
      unfold mobiusDisk
      exact (differentiableAt_const _).mul
        ((differentiableAt_id.add (differentiableAt_const _)).div
          ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
          hden_ne)
    exact (hH_at.comp w hφ_at).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_ball

/-- Integrability and explicit upper bound `∫ α in Ioo 0 π, (-log (sin α)) ≤ π`. -/
lemma integrableOn_neg_log_sin :
    IntegrableOn (fun α : ℝ => -Real.log (Real.sin α)) (Ioo 0 π) ∧
    ∫ α in Ioo (0 : ℝ) π, (-Real.log (Real.sin α)) ≤ π := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  have hInt_half :
      IntegrableOn (fun α : ℝ => -Real.log (Real.sin α)) (Ioo 0 (π / 2)) ∧
      ∫ α in Ioo (0 : ℝ) (π / 2), (-Real.log (Real.sin α)) ≤ π / 2 := by
    obtain ⟨hlog_int, hlog_eq⟩ := integral_neg_log_Ioo hpi2
    have hconst_int : IntegrableOn (fun _ : ℝ => Real.log (π / 2)) (Ioo 0 (π / 2)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hInt_log : IntegrableOn (fun α : ℝ => Real.log (π / 2) + -Real.log α) (Ioo 0 (π / 2)) :=
      hconst_int.add hlog_int
    have hcont : ContinuousOn (fun α : ℝ => -Real.log (Real.sin α)) (Ioo 0 (π / 2)) := by
      intro α hα
      have hs : Real.sin α ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])).ne'
      exact ((Real.continuous_sin.continuousAt.log hs).neg).continuousWithinAt
    have hbound : ∀ α ∈ Ioo (0 : ℝ) (π / 2),
        0 ≤ -Real.log (Real.sin α) ∧ -Real.log (Real.sin α) ≤ Real.log (π / 2) + -Real.log α := by
      intro α hα
      have hs_pos : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
      have hs_le1 : Real.sin α ≤ 1 := Real.sin_le_one α
      have hlow : 2 / π * α ≤ Real.sin α := Real.mul_le_sin hα.1.le hα.2.le
      refine ⟨neg_nonneg.mpr (Real.log_nonpos hs_pos.le hs_le1), ?_⟩
      have h2pi_pos : 0 < 2 / π := div_pos two_pos Real.pi_pos
      have hlog : Real.log (2 / π * α) ≤ Real.log (Real.sin α) :=
        Real.log_le_log (mul_pos h2pi_pos hα.1) hlow
      have hsplit : Real.log (2 / π * α) = -Real.log (π / 2) + Real.log α := by
        rw [Real.log_mul h2pi_pos.ne' hα.1.ne', show (2 : ℝ) / π = (π / 2)⁻¹ by field_simp,
          Real.log_inv]
      linarith
    have hInt : IntegrableOn (fun α : ℝ => -Real.log (Real.sin α)) (Ioo 0 (π / 2)) := by
      refine hInt_log.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
      rw [Real.norm_of_nonneg (hbound α hα).1]
      exact (hbound α hα).2
    refine ⟨hInt, ?_⟩
    have hle : ∫ α in Ioo (0 : ℝ) (π / 2), (-Real.log (Real.sin α)) ≤
        ∫ α in Ioo (0 : ℝ) (π / 2), (Real.log (π / 2) + -Real.log α) :=
      setIntegral_mono_on hInt hInt_log measurableSet_Ioo (fun α hα => (hbound α hα).2)
    have heval : ∫ α in Ioo (0 : ℝ) (π / 2), (Real.log (π / 2) + -Real.log α) = π / 2 := by
      rw [integral_add hconst_int hlog_int, setIntegral_const,
        Real.volume_real_Ioo_of_le hpi2.le, sub_zero, smul_eq_mul, hlog_eq]
      ring
    linarith
  -- Reflect `(0, π / 2)` to `(π / 2, π)` via `α ↦ π - α`
  have hInt_right :
      IntegrableOn (fun α : ℝ => -Real.log (Real.sin α)) (Ioo (π / 2) π) ∧
      ∫ α in Ioo (π / 2) π, (-Real.log (Real.sin α)) =
        ∫ α in Ioo (0 : ℝ) (π / 2), (-Real.log (Real.sin α)) := by
    have himg : (fun t : ℝ => π - t) ⁻¹' Ioo (π / 2) π = Ioo 0 (π / 2) := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have hcomp : IntegrableOn (fun t : ℝ => -Real.log (Real.sin (π - t))) (Ioo 0 (π / 2)) := by
      simpa [Real.sin_pi_sub] using hInt_half.1
    have hmp := Measure.measurePreserving_sub_left volume π
    have hInt_r : IntegrableOn (fun α : ℝ => -Real.log (Real.sin α)) (Ioo (π / 2) π) := by
      rw [← hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft π).measurableEmbedding, himg]
      exact hcomp
    have heq_r : ∫ α in Ioo (π / 2) π, (-Real.log (Real.sin α)) =
        ∫ t in Ioo (0 : ℝ) (π / 2), (-Real.log (Real.sin (π - t))) := by
      rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft π).measurableEmbedding, himg]
    refine ⟨hInt_r, ?_⟩
    rw [heq_r]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [Real.sin_pi_sub]
  -- Glue `(0, π/2)` and `(π/2, π)`
  have hset_ae : (Ioo (0 : ℝ) (π / 2) ∪ Ioo (π / 2) π : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) π := by
    have hdiff : Ioo (0 : ℝ) π \ (Ioo (0 : ℝ) (π / 2) ∪ Ioo (π / 2) π) = {π / 2} := by
      ext x; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro ⟨⟨h1, h2⟩, h3⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h3 (Or.inl ⟨h1, hlt⟩)
        · exact h3 (Or.inr ⟨hgt, h2⟩)
      · rintro rfl; exact ⟨⟨hpi2, by linarith [Real.pi_pos]⟩, by simp⟩
    have hsub : Ioo (0 : ℝ) (π / 2) ∪ Ioo (π / 2) π ⊆ Ioo (0 : ℝ) π := by
      intro x hx; rcases hx with hx | hx <;>
        exact ⟨by linarith [hx.1, hpi2], by linarith [hx.2, hpi2]⟩
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, by rw [hdiff]; simp⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) (π / 2)) (Ioo (π / 2) π) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hInt_all : IntegrableOn (fun α : ℝ => -Real.log (Real.sin α)) (Ioo 0 π) :=
    (hInt_half.1.union hInt_right.1).congr_set_ae hset_ae.symm
  refine ⟨hInt_all, ?_⟩
  rw [← setIntegral_congr_set hset_ae,
    setIntegral_union hdisj measurableSet_Ioo hInt_half.1 hInt_right.1, hInt_right.2]
  linarith [hInt_half.2]

/-- A nonzero analytic function on `ball 0 2` vanishes on at most finitely many points of
`Ioo 0 π` along `circleMap 0 1`, hence is a.e. nonzero on `Ioo 0 π`. -/
lemma ae_ne_zero_circleMap_of_analyticOnNhd {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 2)) (hg0 : g 0 ≠ 0) :
    ∀ᵐ α : ℝ ∂(volume.restrict (Ioo 0 π)), g (circleMap 0 1 α) ≠ 0 := by
  have hZ_fin : ({z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧ g z = 0}).Finite := by
    have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    have hsub : sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) 2 := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff]; linarith
    have hcont : ContinuousOn g (sphere (0 : ℂ) 1) := (hg.continuousOn).mono hsub
    have hclosed : IsClosed {z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧ g z = 0} := by
      have := hcont.preimage_isClosed_of_isClosed hcomp.isClosed (isClosed_singleton (x := (0 : ℂ)))
      simpa [Set.inter_def, Set.mem_preimage, Set.mem_singleton_iff] using this
    have hZ_comp : IsCompact {z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧ g z = 0} :=
      hcomp.of_isClosed_subset hclosed (fun _ hz => hz.1)
    have hne_ev : ∀ z ∈ ball (0 : ℂ) 2, ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 := by
      rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected
        (convex_ball (0 : ℂ) 2).isPreconnected with hzero | hne
      · exfalso; exact hg0 (hzero (mem_ball_self (by norm_num : (0 : ℝ) < 2)))
      · intro z hz
        have h1 : ∀ᶠ w in 𝓝[≠] z, w ∉ ball (0 : ℂ) 2 \ {x | g x ≠ 0} :=
          disjoint_principal_right.mp (mem_codiscreteWithin.mp hne z hz)
        have h2 : ∀ᶠ w in 𝓝[≠] z, w ∈ ball (0 : ℂ) 2 :=
          nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
        filter_upwards [h1, h2] with w hw1 hw2
        by_contra h0; exact hw1 ⟨hw2, fun h => h h0⟩
    have hisol : ∀ z ∈ {z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧ g z = 0},
        ∃ U ∈ 𝓝 z, U ∩ {w : ℂ | w ∈ sphere (0 : ℂ) 1 ∧ g w = 0} = {z} := by
      intro z hz
      have hev := hne_ev z (hsub hz.1)
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
      obtain ⟨U, hU, hUopen, hzU⟩ := hev
      refine ⟨U, hUopen.mem_nhds hzU, ?_⟩
      ext w; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hwU, -, hgw⟩
        by_contra hne
        exact hU w hwU hne hgw
      · rintro rfl; exact ⟨hzU, hz⟩
    have hdisc : IsDiscrete {z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧ g z = 0} := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro z hz
      obtain ⟨U, hU, hUeq⟩ := hisol z hz
      obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU
      refine ⟨V, hVopen, ?_⟩
      ext w; simp only [mem_inter_iff, mem_singleton_iff]
      constructor
      · intro ⟨hwV, hwZ⟩
        have : w ∈ U ∩ {w : ℂ | w ∈ sphere (0 : ℂ) 1 ∧ g w = 0} := ⟨hVU hwV, hwZ⟩
        rwa [hUeq, mem_singleton_iff] at this
      · rintro rfl; exact ⟨hzV, hz⟩
    exact hZ_comp.finite hdisc
  have hinj : InjOn (circleMap (0 : ℂ) 1) (Ioo 0 π) := by
    intro α₁ hα₁ α₂ hα₂ heq
    have hcos : Real.cos α₁ = Real.cos α₂ := by
      have := congrArg Complex.re heq
      simpa [circleMap] using this
    exact Real.injOn_cos ⟨hα₁.1.le, hα₁.2.le⟩ ⟨hα₂.1.le, hα₂.2.le⟩ hcos
  have hpre_fin : ({α : ℝ | α ∈ Ioo 0 π ∧ g (circleMap 0 1 α) = 0}).Finite := by
    refine Set.Finite.of_finite_image (f := circleMap (0 : ℂ) 1) ?_ (hinj.mono fun α hα => hα.1)
    refine hZ_fin.subset ?_
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.mpr (by simp [circleMap]), hα.2⟩
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  have hsub_eq : {α : ℝ | ¬(α ∈ Ioo 0 π → g (circleMap 0 1 α) ≠ 0)} =
      {α : ℝ | α ∈ Ioo 0 π ∧ g (circleMap 0 1 α) = 0} := by
    ext α; simp [and_assoc]
  rw [hsub_eq]
  exact hpre_fin.measure_zero volume

/-- Folded disc Möbius Jensen inequality: if `g` is analytic on `ball 0 2`, `g 0 ≠ 0`, and
`‖g (circleMap 0 1 (-α))‖ = ‖g (circleMap 0 1 α)‖`, then
`log ‖g 0‖ ≤ π⁻¹ * ∫ α in Ioo 0 π, log ‖g (circleMap 0 1 α)‖`. -/
lemma log_norm_le_half_circleAverage {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 2)) (hg0 : g 0 ≠ 0)
    (heven : ∀ α : ℝ, ‖g (circleMap 0 1 (-α))‖ = ‖g (circleMap 0 1 α)‖) :
    IntegrableOn (fun α : ℝ => Real.log ‖g (circleMap 0 1 α)‖) (Ioo 0 π) ∧
    Real.log ‖g 0‖ ≤ π⁻¹ * ∫ α in Ioo (0 : ℝ) π, Real.log ‖g (circleMap 0 1 α)‖ := by
  have hsub : closedBall (0 : ℂ) |(1 : ℝ)| ⊆ ball (0 : ℂ) 2 := by
    rw [abs_one]; exact closedBall_subset_ball (by norm_num)
  have hg_cl : AnalyticOnNhd ℂ g (closedBall 0 |(1 : ℝ)|) := hg.mono hsub
  have hjensen : Real.log ‖g 0‖ ≤ Real.circleAverage (fun z => Real.log ‖g z‖) 0 1 := by
    have hform := hg_cl.circleAverage_log_norm hg0
    have hsum_nn : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u : ℝ) *
        Real.log ((1 : ℝ) * ‖(0 : ℂ) - u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|)).support
      · have hDnn : 0 ≤ MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u :=
          MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_cl u
        have hu_mem : u ∈ closedBall (0 : ℂ) |(1 : ℝ)| :=
          (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|)).supportWithinDomain hu
        have hu_ne : u ≠ 0 := by
          intro h0; subst h0
          have hdiv0 := MeromorphicOn.divisor_apply hg_cl.meromorphicOn
            (by simp : (0 : ℂ) ∈ closedBall 0 |(1 : ℝ)|)
          have hord : analyticOrderAt g 0 = 0 :=
            (hg_cl 0 (by simp)).analyticOrderAt_eq_zero.2 hg0
          rw [Function.mem_support, hdiv0, (hg_cl 0 (by simp)).meromorphicOrderAt_eq, hord] at hu
          exact hu (by simp)
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hle : ‖u‖ ≤ 1 := by simpa using hu_mem
        have harg : 1 ≤ (1 : ℝ) * ‖(0 : ℂ) - u‖⁻¹ := by
          rw [zero_sub, norm_neg, one_mul, one_le_inv₀ hnorm_pos]; exact hle
        exact mul_nonneg (Int.cast_nonneg_iff.mpr hDnn) (Real.log_nonneg harg)
      · have h0 : MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u = 0 := by
          by_contra hne; exact hu hne
        simp [h0]
    linarith
  have hci : CircleIntegrable (fun z => Real.log ‖g z‖) 0 1 :=
    (hg_cl.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hInt_2pi : IntegrableOn (fun α : ℝ => Real.log ‖g (circleMap 0 1 α)‖) (Ioo 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0 : ℝ) ≤ 2 * π)).mp hci
  have hInt_pos : IntegrableOn (fun α : ℝ => Real.log ‖g (circleMap 0 1 α)‖) (Ioo 0 π) :=
    hInt_2pi.mono_set (fun α hα => ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩)
  have hInt_hi : IntegrableOn (fun α : ℝ => Real.log ‖g (circleMap 0 1 α)‖) (Ioo π (2 * π)) :=
    hInt_2pi.mono_set (fun α hα => ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)
  have hca_eq : Real.circleAverage (fun z => Real.log ‖g z‖) 0 1 =
      (2 * π)⁻¹ * ∫ α in Ioo (0 : ℝ) (2 * π), Real.log ‖g (circleMap 0 1 α)‖ := by
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
    congr 1
    exact (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
  have hhi_eq : ∫ α in Ioo π (2 * π), Real.log ‖g (circleMap 0 1 α)‖ =
      ∫ α in Ioo (0 : ℝ) π, Real.log ‖g (circleMap 0 1 α)‖ := by
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * π)
    have himg : (fun t : ℝ => 2 * π - t) ⁻¹' Ioo π (2 * π) = Ioo 0 π := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft (2 * π)).measurableEmbedding, himg]
    refine setIntegral_congr_fun measurableSet_Ioo fun α _ => ?_
    have hcm : circleMap (0 : ℂ) 1 (2 * π - α) = circleMap 0 1 (-α) := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
      congr 1; ring
    rw [hcm, heven α]
  have hset_ae : (Ioo (0 : ℝ) π ∪ Ioo π (2 * π) : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) (2 * π) := by
    have hdiff : Ioo (0 : ℝ) (2 * π) \ (Ioo (0 : ℝ) π ∪ Ioo π (2 * π)) = {π} := by
      ext x; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro ⟨⟨h1, h2⟩, h3⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h3 (Or.inl ⟨h1, hlt⟩)
        · exact h3 (Or.inr ⟨hgt, h2⟩)
      · rintro rfl; exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, by simp⟩
    have hsub : Ioo (0 : ℝ) π ∪ Ioo π (2 * π) ⊆ Ioo (0 : ℝ) (2 * π) := by
      intro x hx; rcases hx with hx | hx <;>
        exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, by rw [hdiff]; simp⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) π) (Ioo π (2 * π)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hfold : ∫ α in Ioo (0 : ℝ) (2 * π), Real.log ‖g (circleMap 0 1 α)‖ =
      2 * ∫ α in Ioo (0 : ℝ) π, Real.log ‖g (circleMap 0 1 α)‖ := by
    rw [← setIntegral_congr_set hset_ae,
      setIntegral_union hdisj measurableSet_Ioo hInt_pos hInt_hi, hhi_eq]
    ring
  refine ⟨hInt_pos, ?_⟩
  rw [hca_eq, hfold] at hjensen
  have heq : (2 * π)⁻¹ * (2 * ∫ α in Ioo (0 : ℝ) π, Real.log ‖g (circleMap 0 1 α)‖) =
      π⁻¹ * ∫ α in Ioo (0 : ℝ) π, Real.log ‖g (circleMap 0 1 α)‖ := by
    field_simp [Real.pi_pos.ne']
  linarith

/-! ### Section 4: Main theorem `eq:L18a` (`spinnotes:L3`, half-strip corner estimate) -/

/-- **`eq:L18a` (`spinnotes:L3`, explicit `(N, M)` prefactor, `|b'| ≤ r / 4`)**:
for any `Δmax ≥ 0`, there exist `r, c, C > 0` such that for all `a ≥ 100`, all `N, M, j : ℕ`
with `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `N + M ≤ a`, and `j / (2 a) ≤ Δmax`, every `Φ ∈ SpinTestClass a`,
and every real `b'` with `|b'| ≤ r / 4`:
`‖h8F a Φ N M j b'‖ * exp(12 a spinL (j / (2 a)) b') ≤ C * N² * M * a² * exp(-c * a) * M[Φ]`. -/
theorem spinZ_eqL18a_nm (Δmax : ℝ) (_hΔmax : 0 ≤ Δmax) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧
      ∀ {a : ℝ}, 100 ≤ a →
      ∀ {N M j : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ M → (N + M : ℝ) ≤ a →
      (j : ℝ) / (2 * a) ≤ Δmax →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {b' : ℝ}, |b'| ≤ r / 4 →
      ‖h8F a Φ N M j (b' : ℂ)‖ * Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) b') ≤
        C * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * Real.exp (-c * a) *
          ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := by
  obtain ⟨C19, hC19_pos, hL19⟩ := spinZ_eqL19
  obtain ⟨CF, PF, hCF_pos, hPF_nn, hF29a⟩ :=
    spinZ_eqF29a_zero (B0 := 0) (Z := 1) (p := 0) (q := 0) le_rfl one_pos le_rfl le_rfl
  set r : ℝ := cornerRadius Δmax with hr_def
  have hr_pos : 0 < r := cornerRadius_pos Δmax
  have hr_le : r ≤ 1 / 128 := cornerRadius_le Δmax
  set c : ℝ := 70 * r with hc_def
  have hc_pos : 0 < c := by positivity
  set CB : ℝ := max ((1 + Real.sqrt Δmax) * C19) (204800 * π ^ 2) with hCB_def
  have hCB_pos : 0 < CB := lt_max_of_lt_left (by positivity)
  set Clog : ℝ := PF * (Real.log (15 / r) + 1) with hClog_def
  set C : ℝ := CF * CB * Real.exp Clog with hC_def
  have hC_pos : 0 < C := by positivity
  refine ⟨r, c, C, hr_pos, hc_pos, hC_pos, ?_⟩
  intro a ha N M j hN6 hN1 hM1 hNM hΔ Φ hΦ b' hb'
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  set μM : ℝ := ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) with hμM_def
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔ_def
  have hΔ_nn : 0 ≤ Δ := by positivity
  set H : ℂ → ℂ := h8F a Φ N M j with hH_def
  by_cases hHb' : H (b' : ℂ) = 0
  · rw [hHb', norm_zero, zero_mul]; positivity
  -- Strip bound gives `μM > 0`
  set Be : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM with hBe_def
  have hstrip_bd : ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖H b‖ ≤ Be := fun b hb =>
    norm_h8F_le_muPlus ha hN6 hN1 hM1 j hb hΦ
  have hμM_pos : 0 < μM := by
    rcases hμM_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hb0 := hstrip_bd (b' : ℂ) (by simp)
      rw [hBe_def, ← h0, mul_zero] at hb0
      exact hHb' (norm_eq_zero.mp (le_antisymm hb0 (norm_nonneg _)))
    · exact hpos
  have hBe_pos : 0 < Be := by dsimp [Be]; positivity
  -- Slit `L¹` bound from `eq:L19`
  obtain ⟨hInt_L19, hBnd_L19⟩ := hL19 ha hNM (j' := j) hΦ
  set Bs : ℝ := (1 + Real.sqrt Δmax) * C19 * a * μM with hBs_def
  have hBs_pos : 0 < Bs := by dsimp [Bs]; positivity
  have hw_le : ∀ x : ℝ, 0 < x → slitWeight 0 x ≤ (1 + Real.sqrt Δmax) * slitW Δ x := by
    intro x hx
    unfold slitWeight slitW
    rw [add_zero, Real.rpow_one, abs_of_pos hx]
    have hden1 : 0 < 1 + x := by linarith
    have hden2 : 0 < 1 + x + Real.sqrt Δ := by positivity
    have hmin_nn : 0 ≤ min 1 (x ^ 2) := le_min zero_le_one (sq_nonneg x)
    have hsq_le : Real.sqrt Δ ≤ Real.sqrt Δmax := Real.sqrt_le_sqrt hΔ
    have hmul : 1 + x + Real.sqrt Δ ≤ (1 + Real.sqrt Δmax) * (1 + x) := by
      nlinarith [Real.sqrt_nonneg Δmax]
    rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
    calc min 1 (x ^ 2) * (1 + x + Real.sqrt Δ)
        ≤ min 1 (x ^ 2) * ((1 + Real.sqrt Δmax) * (1 + x)) :=
          mul_le_mul_of_nonneg_left hmul hmin_nn
      _ = (1 + Real.sqrt Δmax) * min 1 (x ^ 2) * (1 + x) := by ring
  have hslit_int_and_le :
      IntegrableOn (fun x : ℝ => ‖H (x : ℂ)‖ * slitWeight 0 x *
        Real.exp (a * (12 * spinL Δ x - 0))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), ‖H (x : ℂ)‖ * slitWeight 0 x *
        Real.exp (a * (12 * spinL Δ x - 0)) ≤ Bs := by
    let fS : ℝ → ℝ := fun x => ‖H (x : ℂ)‖ * slitWeight 0 x * Real.exp (a * (12 * spinL Δ x - 0))
    let fL : ℝ → ℝ := fun x => ‖H (x : ℂ)‖ * slitW Δ x * Real.exp (12 * a * spinL Δ x)
    have hfS_nn : ∀ x : ℝ, 0 < x → 0 ≤ fS x := fun x hx => by
      dsimp [fS]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (slitWeight_pos hx).le) (Real.exp_pos _).le
    have hfS_le : ∀ x ∈ Ioi (0 : ℝ), fS x ≤ (1 + Real.sqrt Δmax) * fL x := by
      intro x hx
      dsimp [fS, fL]
      rw [sub_zero, show a * (12 * spinL Δ x) = 12 * a * spinL Δ x by ring]
      have h1 : ‖H (x : ℂ)‖ * slitWeight 0 x * Real.exp (12 * a * spinL Δ x) ≤
          ‖H (x : ℂ)‖ * ((1 + Real.sqrt Δmax) * slitW Δ x) * Real.exp (12 * a * spinL Δ x) := by
        have := hw_le x hx
        gcongr
      exact h1.trans_eq (by ring)
    have hfS_cont : ContinuousOn fS (Ioi 0) := by
      have hH_cont : ContinuousOn (fun x : ℝ => H (x : ℂ)) (Ioi 0) :=
        (h8F_continuousOn_strip ha2 hΦ hN1 M j).comp
          Complex.continuous_ofReal.continuousOn (fun x _ => by simp)
      have hw_cont : ContinuousOn (slitWeight 0) (Ioi 0) := by
        have heq : slitWeight 0 = fun x : ℝ => min 1 (x ^ 2) / (1 + x) := by
          ext x; unfold slitWeight; rw [add_zero, Real.rpow_one]
        rw [heq]
        exact (continuous_const.min (continuous_pow 2)).continuousOn.div
          (continuousOn_const.add continuousOn_id) (fun x hx => by linarith [mem_Ioi.mp hx])
      have he_cont : ContinuousOn (fun x : ℝ => Real.exp (a * (12 * spinL Δ x - 0))) (Ioi 0) := by
        unfold spinL; fun_prop
      exact (hH_cont.norm.mul hw_cont).mul he_cont
    have hfS_int : IntegrableOn fS (Ioi 0) := by
      refine (hInt_L19.const_mul (1 + Real.sqrt Δmax)).integrableOn.mono'
        (hfS_cont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (hfS_nn x hx)]
      exact hfS_le x hx
    refine ⟨hfS_int, ?_⟩
    have hfL_nn : ∀ x : ℝ, 0 ≤ fL x := fun x =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (slitW_nonneg Δ x)) (Real.exp_pos _).le
    calc ∫ x in Ioi (0 : ℝ), fS x
        ≤ ∫ x in Ioi (0 : ℝ), (1 + Real.sqrt Δmax) * fL x :=
          setIntegral_mono_on hfS_int (hInt_L19.const_mul _).integrableOn measurableSet_Ioi hfS_le
      _ ≤ ∫ x : ℝ, (1 + Real.sqrt Δmax) * fL x :=
          setIntegral_le_integral (hInt_L19.const_mul _)
            (Eventually.of_forall fun x => mul_nonneg (by positivity) (hfL_nn x))
      _ = (1 + Real.sqrt Δmax) * ∫ x : ℝ, fL x := integral_const_mul _ _
      _ ≤ (1 + Real.sqrt Δmax) * (C19 * a * μM) :=
          mul_le_mul_of_nonneg_left hBnd_L19 (by positivity)
      _ = Bs := by dsimp [Bs]; ring
  -- Apply `spinZ_eqF29a_zero` on `b ∈ spinZUpperHalfStrip` with `‖b‖ ≤ r`
  have hH_strip := spinZ_H8_strip ha2 hΦ hN1 M j
  have hH_cont := h8F_continuousOn_strip ha2 hΦ hN1 M j
  have hH_symm := h8F_conj a Φ N M j
  have hsub_strip : slitStrip 0 ⊆ spinStrip (1 / 2) := fun b hb => hb.1
  have hH_diff_slit : DifferentiableOn ℂ H (slitStrip 0) := hH_strip.1.mono hsub_strip
  have hH_even_slit : ∀ b ∈ slitStrip 0, H (-b) = H b := fun b _ => hH_strip.2.2 b
  have hH_symm_slit : ∀ b ∈ slitStrip 0, H (starRingEnd ℂ b) = starRingEnd ℂ (H b) :=
    fun b _ => hH_symm b
  have hH_growth : ∀ b ∈ slitStrip 0, ‖H b‖ ≤ Real.exp (Be * (1 + |b.re|)) := by
    intro b hb
    have h1 := hstrip_bd b hb.1.le
    have h2 : Be ≤ Be * (1 + |b.re|) := by nlinarith [abs_nonneg b.re]
    exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp (Be * (1 + |b.re|))]))
  have hH_slit_lim : ∀ x : ℝ, 0 < x →
      Tendsto H (𝓝[quarterStrip] (x : ℂ)) (𝓝 (H (x : ℂ))) := fun x _ =>
    (hH_cont (x : ℂ) (by simp)).mono_left (nhdsWithin_mono _ fun z hz => by
      have : |z.im| ≤ 1 / 2 := by rw [abs_of_pos hz.2.1]; exact hz.2.2.le
      exact this)
  have hH_edge_lim : ∀ u : ℝ, 0 < u →
      Tendsto H (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (H ((u : ℂ) + Complex.I / 2))) :=
    fun u _ =>
      (hH_cont ((u : ℂ) + Complex.I / 2) (by simp)).mono_left
        (nhdsWithin_mono _ fun z hz => by
          have : |z.im| ≤ 1 / 2 := by rw [abs_of_pos hz.2.1]; exact hz.2.2.le
          exact this)
  have hH_edge_bd : ∀ u : ℝ, 0 < u →
      ‖H ((u : ℂ) + Complex.I / 2)‖ ≤ Be * (1 + u) ^ (0 : ℝ) * Real.exp (a * (0 : ℝ)) := by
    intro u _
    simp only [Real.rpow_zero, mul_one, mul_zero, Real.exp_zero]
    exact hstrip_bd ((u : ℂ) + Complex.I / 2) (by simp)
  -- `Bs^m * Be^(1 - m) ≤ CB * N² * M * a² * μM`
  set Bmax : ℝ := CB * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM with hBmax_def
  have hBmax_pos : 0 < Bmax := by dsimp [Bmax]; positivity
  have hBs_le_Bmax : Bs ≤ Bmax := by
    have h1 : (1 + Real.sqrt Δmax) * C19 ≤ CB := le_max_left _ _
    have h2 : a ≤ (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 := by
      have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have ha1 : (1 : ℝ) ≤ a := by linarith
      calc a = 1 * 1 * (a * 1) := by ring
        _ ≤ (N : ℝ) ^ 2 * (M : ℝ) * (a * a) := by gcongr
        _ = (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 := by ring
    dsimp [Bs, Bmax]
    calc (1 + Real.sqrt Δmax) * C19 * a * μM
        ≤ CB * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2) * μM := by gcongr
      _ = CB * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * μM := by ring
  have hBe_le_Bmax : Be ≤ Bmax := by
    have h1 : 204800 * π ^ 2 ≤ CB := le_max_right _ _
    dsimp [Be, Bmax]; gcongr
  -- Pull back `H` by the real Möbius map `mobiusDisk u` (`u = b' / r ∈ [-1/4, 1/4]`)
  set u : ℝ := b' / r with hu_def
  have hu_abs : |u| ≤ 1 / 4 := by
    rw [hu_def, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith
  let g : ℂ → ℂ := fun w => H ((r : ℂ) * mobiusDisk u w)
  have hg0 : g 0 = H (b' : ℂ) := by
    dsimp [g]; rw [mobiusDisk_zero, hu_def]
    congr 1; push_cast; field_simp [hr_pos.ne']
  have hg0_ne : g 0 ≠ 0 := by rwa [hg0]
  have hg_an : AnalyticOnNhd ℂ g (ball 0 2) :=
    analyticOnNhd_mobius_pullback hr_pos hr_le hu_abs hH_strip.1
  have hg_even : ∀ α : ℝ, ‖g (circleMap 0 1 (-α))‖ = ‖g (circleMap 0 1 α)‖ := by
    intro α
    have hc : circleMap (0 : ℂ) 1 (-α) = starRingEnd ℂ (circleMap 0 1 α) := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul]
      rw [← Complex.exp_conj]
      simp
    have harg : (r : ℂ) * mobiusDisk u (circleMap 0 1 (-α)) =
        starRingEnd ℂ ((r : ℂ) * mobiusDisk u (circleMap 0 1 α)) := by
      rw [hc, mobiusDisk_conj, map_mul, Complex.conj_ofReal]
    dsimp [g]
    rw [harg, hH_def, hH_symm, Complex.norm_conj]
  -- Apply folded disc Jensen
  obtain ⟨hInt_logg, hjensen⟩ := log_norm_le_half_circleAverage hg_an hg0_ne hg_even
  have hae_ne : ∀ᵐ α : ℝ ∂(volume.restrict (Ioo 0 π)), g (circleMap 0 1 α) ≠ 0 :=
    ae_ne_zero_circleMap_of_analyticOnNhd hg_an hg0_ne
  -- Pointwise upper bound on `log ‖g (circleMap 0 1 α)‖ + 12 a spinL Δ b'` for `α ∈ Ioo 0 π`
  let Bfn : ℝ → ℝ := fun α =>
    Real.log (CF * Bmax) + PF * Real.log (15 / r) + PF * (-Real.log (Real.sin α)) +
      a * (-150 * r * Real.sin α + 7 * r)
  have hF_circle : ∀ b : ℂ, b ∈ spinZUpperHalfStrip → ‖zetaZero b‖ ≤ 1 →
      ‖H b‖ ≤ CF * (1 + (zetaZero b).re⁻¹) ^ PF *
        Bs ^ (slitHarmonicMass (zetaZero b)) * Be ^ (1 - slitHarmonicMass (zetaZero b)) *
        Real.exp (a * slitHarmonicExt 0 Δ 0 0 (zetaZero b)) := fun b hb hZ =>
    hF29a (a := a) (Δ := Δ) (Bs := Bs) (Be := Be) (K := Be) (KS := 0) (KE := 0)
      hΔ_nn hBs_pos.le hBe_pos.le hBe_pos.le le_rfl le_rfl
      (S := fun _ => 0) (E := fun _ => 0) measurable_const measurable_const
      (fun _ _ => by simp) (fun _ _ => by simp)
      hH_diff_slit hH_even_slit hH_symm_slit hH_growth hH_slit_lim hH_edge_lim
      hslit_int_and_le.1 hslit_int_and_le.2 hH_edge_bd hb hZ
  have hpt_ae : ∀ᵐ α : ℝ ∂(volume.restrict (Ioo 0 π)),
      Real.log ‖g (circleMap 0 1 α)‖ + 12 * a * spinL Δ b' ≤ Bfn α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with α hα hne
    set b : ℂ := (r : ℂ) * mobiusDisk u (circleMap 0 1 α) with hb_def
    have hb_norm : ‖b‖ = r := by
      rw [hb_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        norm_mobiusDisk_circle hu_abs α, mul_one]
    have hb_im_ge : (3 : ℝ) / 5 * r * Real.sin α ≤ b.im := by
      rw [hb_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have h1 := mobiusDisk_circle_im_ge hu_abs hα.1 hα.2
      exact (mul_le_mul_of_nonneg_left h1 hr_pos.le).trans_eq' (by ring)
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    have hb_im_pos : 0 < b.im := lt_of_lt_of_le (by positivity) hb_im_ge
    have hb_im_le : b.im ≤ r := by
      have h1 := (Complex.abs_im_le_norm b).trans hb_norm.le
      rwa [abs_of_pos hb_im_pos] at h1
    have hb_strip : b ∈ spinZUpperHalfStrip := ⟨hb_im_pos, lt_of_le_of_lt (hb_im_le.trans hr_le) (by norm_num)⟩
    have hζ_norm_le : ‖zetaZero b‖ ≤ 1 :=
      (norm_zetaZero_le_twenty_mul hr_le hb_norm.le).trans (by linarith only [hr_le])
    have hF := hF_circle b hb_strip hζ_norm_le
    set ζ : ℂ := zetaZero b
    set m : ℝ := slitHarmonicMass ζ
    have hζ_re : 0 < ζ.re := zetaZero_re_pos hb_strip
    have hm_pos : 0 < m := slitHarmonicMass_pos hζ_re
    have hm_lt1 : m < 1 := slitHarmonicMass_lt_one hζ_re
    have hBprod : Bs ^ m * Be ^ (1 - m) ≤ Bmax := by
      calc Bs ^ m * Be ^ (1 - m)
          ≤ Bmax ^ m * Bmax ^ (1 - m) := by gcongr
        _ = Bmax ^ (m + (1 - m)) := (Real.rpow_add hBmax_pos m (1 - m)).symm
        _ = Bmax := by rw [add_sub_cancel, Real.rpow_one]
    have hX_ge : (3 : ℝ) / 40 * r * Real.sin α ≤ ζ.re := by
      have h1 := zetaZero_re_ge_eighth_im (hb_norm.le.trans hr_le) hb_im_pos
      linarith only [h1, hb_im_ge]
    have hX_inv : 1 + ζ.re⁻¹ ≤ (15 / r) * (Real.sin α)⁻¹ := by
      have h1 : ζ.re⁻¹ ≤ (40 / (3 * r)) * (Real.sin α)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hζ_re]
        have hpos : 0 < 40 / (3 * r) * (Real.sin α)⁻¹ := by positivity
        have heq : (40 / (3 * r)) * (Real.sin α)⁻¹ * ((3 / 40) * r * Real.sin α) = 1 := by
          field_simp [hr_pos.ne', hsin_pos.ne']
        exact heq.ge.trans (mul_le_mul_of_nonneg_left hX_ge hpos.le)
      have h2 : (1 : ℝ) ≤ (1 / r) * (Real.sin α)⁻¹ := by
        have hsin1 : Real.sin α ≤ 1 := Real.sin_le_one α
        have hprod : r * Real.sin α ≤ 1 :=
          (mul_le_mul_of_nonneg_left hsin1 hr_pos.le).trans (by linarith only [hr_le])
        rw [one_div, ← mul_inv, one_le_inv₀ (mul_pos hr_pos hsin_pos)]
        exact hprod
      have h3 : 40 / (3 * r) + 1 / r ≤ 15 / r := by
        rw [show 40 / (3 * r) + 1 / r = (43 / 3) / r by field_simp [hr_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hr_pos.le
      calc 1 + ζ.re⁻¹
          ≤ (1 / r) * (Real.sin α)⁻¹ + (40 / (3 * r)) * (Real.sin α)⁻¹ := add_le_add h2 h1
        _ = (40 / (3 * r) + 1 / r) * (Real.sin α)⁻¹ := by ring
        _ ≤ (15 / r) * (Real.sin α)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hpot : slitHarmonicExt 0 Δ 0 0 ζ + 12 * spinL Δ b' ≤ -150 * r * Real.sin α + 7 * r := by
      have h1 := corner_potential_bound hΔ_nn hΔ hb' hb_norm.le hb_im_pos
      linarith only [h1, hb_im_ge]
    have hnorm_pos : 0 < ‖g (circleMap 0 1 α)‖ := norm_pos_iff.mpr hne
    have hHb_le : ‖g (circleMap 0 1 α)‖ ≤
        (CF * Bmax) * ((15 / r) * (Real.sin α)⁻¹) ^ PF *
          Real.exp (a * slitHarmonicExt 0 Δ 0 0 ζ) := by
      change ‖H b‖ ≤ _
      calc ‖H b‖
          ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bs ^ m * Be ^ (1 - m) *
              Real.exp (a * slitHarmonicExt 0 Δ 0 0 ζ) := hF
        _ = CF * (Bs ^ m * Be ^ (1 - m)) * (1 + ζ.re⁻¹) ^ PF *
              Real.exp (a * slitHarmonicExt 0 Δ 0 0 ζ) := by ring
        _ ≤ CF * Bmax * ((15 / r) * (Real.sin α)⁻¹) ^ PF *
              Real.exp (a * slitHarmonicExt 0 Δ 0 0 ζ) := by
            gcongr
    have hlog_le : Real.log ‖g (circleMap 0 1 α)‖ ≤
        Real.log (CF * Bmax) + PF * Real.log (15 / r) + PF * (-Real.log (Real.sin α)) +
          a * slitHarmonicExt 0 Δ 0 0 ζ := by
      have h1 := Real.log_le_log hnorm_pos hHb_le
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity),
        Real.log_mul (by positivity) (inv_pos.mpr hsin_pos).ne',
        Real.log_inv, Real.log_exp] at h1
      linarith only [h1]
    have ha_pot : a * slitHarmonicExt 0 Δ 0 0 ζ + 12 * a * spinL Δ b' ≤
        a * (-150 * r * Real.sin α + 7 * r) := by
      have heq : a * slitHarmonicExt 0 Δ 0 0 ζ + 12 * a * spinL Δ b' =
          a * (slitHarmonicExt 0 Δ 0 0 ζ + 12 * spinL Δ b') := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpot ha0.le
    dsimp [Bfn]
    linarith only [hlog_le, ha_pot]
  -- Integrate over `Ioo 0 π`
  obtain ⟨hInt_lsin, hBnd_lsin⟩ := integrableOn_neg_log_sin
  have hInt_sin : IntegrableOn (fun α : ℝ => Real.sin α) (Ioo 0 π) :=
    Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hCint : ∀ k : ℝ, IntegrableOn (fun _ : ℝ => k) (Ioo 0 π) := fun _ =>
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hInt_Bfn : IntegrableOn Bfn (Ioo 0 π) := by
    dsimp [Bfn]
    exact (((hCint _).add (hCint _)).add (hInt_lsin.const_mul PF)).add
      (((hInt_sin.const_mul (-150 * r)).add (hCint _)).const_mul a)
  have hInt_lhs : IntegrableOn (fun α : ℝ => Real.log ‖g (circleMap 0 1 α)‖ + 12 * a * spinL Δ b')
      (Ioo 0 π) := hInt_logg.add (hCint _)
  have hint_mono := integral_mono_ae hInt_lhs hInt_Bfn hpt_ae
  have hLHS_eq : ∫ α in Ioo (0 : ℝ) π, (Real.log ‖g (circleMap 0 1 α)‖ + 12 * a * spinL Δ b') =
      (∫ α in Ioo (0 : ℝ) π, Real.log ‖g (circleMap 0 1 α)‖) + π * (12 * a * spinL Δ b') := by
    rw [integral_add hInt_logg (hCint _), setIntegral_const,
      Real.volume_real_Ioo_of_le Real.pi_pos.le, sub_zero, smul_eq_mul]
  have hsin_eval : ∫ α in Ioo (0 : ℝ) π, Real.sin α = 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
  have hRHS_le : ∫ α in Ioo (0 : ℝ) π, Bfn α ≤
      π * (Real.log (CF * Bmax) + Clog - c * a) := by
    have hsplit : ∫ α in Ioo (0 : ℝ) π, Bfn α =
        π * (Real.log (CF * Bmax) + PF * Real.log (15 / r)) +
        PF * (∫ α in Ioo (0 : ℝ) π, (-Real.log (Real.sin α))) +
        a * ((-150 * r) * (∫ α in Ioo (0 : ℝ) π, Real.sin α) + π * (7 * r)) := by
      have hI1 : IntegrableOn (fun α : ℝ =>
          Real.log (CF * Bmax) + PF * Real.log (15 / r) + PF * (-Real.log (Real.sin α))) (Ioo 0 π) :=
        ((hCint _).add (hCint _)).add (hInt_lsin.const_mul PF)
      have hI2 : IntegrableOn (fun α : ℝ => a * (-150 * r * Real.sin α + 7 * r)) (Ioo 0 π) :=
        ((hInt_sin.const_mul (-150 * r)).add (hCint _)).const_mul a
      have hB1 : ∫ α in Ioo (0 : ℝ) π, Bfn α =
          (∫ α in Ioo (0 : ℝ) π, (Real.log (CF * Bmax) + PF * Real.log (15 / r) +
            PF * (-Real.log (Real.sin α)))) +
          (∫ α in Ioo (0 : ℝ) π, a * (-150 * r * Real.sin α + 7 * r)) :=
        integral_add hI1 hI2
      have hB2 : ∫ α in Ioo (0 : ℝ) π, (Real.log (CF * Bmax) + PF * Real.log (15 / r) +
            PF * (-Real.log (Real.sin α))) =
          π * (Real.log (CF * Bmax) + PF * Real.log (15 / r)) +
          PF * (∫ α in Ioo (0 : ℝ) π, (-Real.log (Real.sin α))) := by
        rw [integral_add (hCint (Real.log (CF * Bmax) + PF * Real.log (15 / r)))
            (hInt_lsin.const_mul PF),
          setIntegral_const, Real.volume_real_Ioo_of_le Real.pi_pos.le, sub_zero, smul_eq_mul,
          integral_const_mul]
      have hB3 : ∫ α in Ioo (0 : ℝ) π, a * (-150 * r * Real.sin α + 7 * r) =
          a * ((-150 * r) * (∫ α in Ioo (0 : ℝ) π, Real.sin α) + π * (7 * r)) := by
        rw [integral_const_mul, integral_add (hInt_sin.const_mul (-150 * r)) (hCint (7 * r)),
          integral_const_mul, setIntegral_const, Real.volume_real_Ioo_of_le Real.pi_pos.le,
          sub_zero, smul_eq_mul]
      rw [hB1, hB2, hB3]
    rw [hsplit, hsin_eval]
    have h1 : PF * (∫ α in Ioo (0 : ℝ) π, (-Real.log (Real.sin α))) ≤ PF * π :=
      mul_le_mul_of_nonneg_left hBnd_lsin hPF_nn
    have h2 : (-150 * r) * 2 + π * (7 * r) ≤ π * (-c) := by
      have hpi_lt : π < 3.15 := Real.pi_lt_d2
      dsimp [c]
      nlinarith only [hpi_lt, hr_pos]
    have h3 : a * ((-150 * r) * 2 + π * (7 * r)) ≤ a * (π * (-c)) :=
      mul_le_mul_of_nonneg_left h2 ha0.le
    dsimp [Clog]
    linarith only [h1, h3]
  have hlog_final : Real.log ‖H (b' : ℂ)‖ + 12 * a * spinL Δ b' ≤
      Real.log (CF * Bmax) + Clog - c * a := by
    have hdiv := mul_le_mul_of_nonneg_left (hLHS_eq.symm.trans_le (hint_mono.trans hRHS_le))
      (inv_nonneg.mpr Real.pi_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul,
      ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul] at hdiv
    rw [← hg0]
    linarith only [hjensen, hdiv]
  have hexp := Real.exp_le_exp.mpr hlog_final
  rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr hHb'), sub_eq_add_neg,
    Real.exp_add, Real.exp_add, Real.exp_log (by positivity)] at hexp
  refine hexp.trans_eq ?_
  rw [show -(c * a) = -c * a by ring]
  dsimp [C, Bmax]
  ring

/-- **`eq:L18a` (`spinnotes:L3`, half-strip corner estimate)**:
for any `Δmax ≥ 0`, there exist fixed `r, c, C > 0` and `p : ℕ` (`p = 5`) such that for all
`a ≥ 100`, all `N, M, j : ℕ` with `6 ∣ N`, `1 ≤ N`, `1 ≤ M`, `N + M ≤ a`, and `j / (2 a) ≤ Δmax`,
every `Φ ∈ SpinTestClass a`, and every `b' ∈ [0, r / 4]`:
`‖h8F a Φ N M j b'‖ * exp(12 a spinL (j / (2 a)) b') ≤ C * a ^ p * exp(-c * a) * M[Φ]`. -/
theorem spinZ_eqL18a (Δmax : ℝ) (hΔmax : 0 ≤ Δmax) :
    ∃ r c C : ℝ, ∃ p : ℕ, 0 < r ∧ 0 < c ∧ 0 < C ∧
      ∀ {a : ℝ}, 100 ≤ a →
      ∀ {N M j : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ M → (N + M : ℝ) ≤ a →
      (j : ℝ) / (2 * a) ≤ Δmax →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {b' : ℝ}, 0 ≤ b' → b' ≤ r / 4 →
      ‖h8F a Φ N M j (b' : ℂ)‖ * Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) b') ≤
        C * a ^ p * Real.exp (-c * a) * ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) := by
  obtain ⟨r, c, C, hr, hc, hC, hnm⟩ := spinZ_eqL18a_nm Δmax hΔmax
  refine ⟨r, c, C, 5, hr, hc, hC, ?_⟩
  intro a ha N M j hN6 hN1 hM1 hNM hΔ Φ hΦ b' hb0 hbr
  have habs : |b'| ≤ r / 4 := by rwa [abs_of_nonneg hb0]
  have h1 := hnm ha hN6 hN1 hM1 hNM hΔ hΦ habs
  have hN_le : (N : ℝ) ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hM_le : (M : ℝ) ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hNM_cub : (N : ℝ) ^ 2 * (M : ℝ) ≤ a ^ 3 := by
    calc (N : ℝ) ^ 2 * (M : ℝ) ≤ a ^ 2 * a := by gcongr
      _ = a ^ 3 := by ring
  have hμ_nn : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  refine h1.trans ?_
  have hpow : C * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 ≤ C * a ^ (5 : ℕ) := by
    calc C * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2
        = C * ((N : ℝ) ^ 2 * (M : ℝ)) * a ^ 2 := by ring
      _ ≤ C * a ^ 3 * a ^ 2 := by gcongr
      _ = C * a ^ (5 : ℕ) := by ring
  gcongr

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18a_nm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18a_nm

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18a

end FormalResearch.ModularBootstrap.Spin.SpinZ
