module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the integral in the tip coefficient `C_1(b_t, Delta)` (`isl:eq-F21`) is finite

`szC1` of `SpinZEnclosures` is defined with a Bochner integral over `s in (0, infinity)`, which is `0` for a
non-integrable integrand.  This module proves the integrand is integrable (so the fields of
`SpinZEnclosures` that mention `szC1` are about the true integral):

* `szX bt s = x(s; b_t) = arsinh(sinh(pi b_t) cosh s)/pi`, `szPhi bt Delta s = 1 - x/sqrt(x^2 + Delta)`;
* `szX_ge`: `x(s; b_t) >= (s + log sinh(pi b_t))/pi` (`arsinh z >= log(2z)`, `2 cosh s >= e^s`);
* `szPhi_le`: `0 <= szPhi <= Delta/(2 x^2)` and `szPhi <= 1`;
* `szPhi_integrableOn`: `szPhi` is integrable on `(0, infinity)` (tail `O(s^{-2})`, `isl:F3`(1)).
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `x(s; b_t) = arsinh(sinh(pi b_t) cosh s)/pi`. -/
noncomputable def szX (bt s : ℝ) : ℝ := Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π

/-- The integrand `1 - x/sqrt(x^2 + Delta)` of `isl:eq-F21`. -/
noncomputable def szPhi (bt Δ s : ℝ) : ℝ := 1 - szX bt s / √(szX bt s ^ 2 + Δ)

lemma szC1_eq (bt Δ : ℝ) :
    szC1 bt Δ = 4 / (3 * π) * Real.log (Real.sinh (π * bt)) +
      2 / (3 * π) * ∫ s in Ioi (0 : ℝ), szPhi bt Δ s := rfl

lemma szX_pos {bt : ℝ} (hbt : 0 < bt) (s : ℝ) : 0 < szX bt s := by
  unfold szX
  have hs : 0 < Real.sinh (π * bt) * Real.cosh s :=
    mul_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos s)
  exact div_pos (by rw [← Real.arsinh_zero]; exact Real.arsinh_strictMono hs) Real.pi_pos

/-- `x(s; b_t) >= (s + log sinh(pi b_t))/pi`. -/
lemma szX_ge {bt : ℝ} (hbt : 0 < bt) (s : ℝ) :
    (s + Real.log (Real.sinh (π * bt))) / π ≤ szX bt s := by
  unfold szX
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have hσ : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.2 (by positivity)
  have hz : 0 < Real.sinh (π * bt) * Real.cosh s := mul_pos hσ (Real.cosh_pos s)
  have h1 : 2 * (Real.sinh (π * bt) * Real.cosh s) ≤
      Real.sinh (π * bt) * Real.cosh s + √(1 + (Real.sinh (π * bt) * Real.cosh s) ^ 2) := by
    have : Real.sinh (π * bt) * Real.cosh s ≤ √(1 + (Real.sinh (π * bt) * Real.cosh s) ^ 2) := by
      apply Real.le_sqrt_of_sq_le; linarith
    linarith
  have h2 : Real.exp s ≤ 2 * Real.cosh s := by
    rw [Real.cosh_eq]; have := Real.exp_pos (-s); linarith
  calc s + Real.log (Real.sinh (π * bt)) = Real.log (Real.sinh (π * bt) * Real.exp s) := by
        rw [Real.log_mul hσ.ne' (Real.exp_pos s).ne', Real.log_exp]; ring
    _ ≤ Real.log (2 * (Real.sinh (π * bt) * Real.cosh s)) := by
        apply Real.log_le_log (by positivity); nlinarith
    _ ≤ Real.log (Real.sinh (π * bt) * Real.cosh s + √(1 + (Real.sinh (π * bt) * Real.cosh s) ^ 2)) :=
        Real.log_le_log (by positivity) h1
    _ = Real.arsinh (Real.sinh (π * bt) * Real.cosh s) := rfl

lemma szPhi_nonneg {bt : ℝ} (hbt : 0 < bt) {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : ℝ) : 0 ≤ szPhi bt Δ s := by
  unfold szPhi
  have hx := szX_pos hbt s
  have : szX bt s / √(szX bt s ^ 2 + Δ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.le_sqrt_of_sq_le (by linarith)
  linarith

lemma szPhi_le_one {bt : ℝ} (hbt : 0 < bt) {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : ℝ) : szPhi bt Δ s ≤ 1 := by
  unfold szPhi
  have hx := szX_pos hbt s
  have : 0 ≤ szX bt s / √(szX bt s ^ 2 + Δ) := by positivity
  linarith

/-- `1 - x/sqrt(x^2 + Delta) <= Delta/(2 x^2)` for `x > 0`, `Delta >= 0`. -/
lemma one_sub_div_sqrt_le {x Δ : ℝ} (hx : 0 < x) (hΔ : 0 ≤ Δ) :
    1 - x / √(x ^ 2 + Δ) ≤ Δ / (2 * x ^ 2) := by
  set u := √(x ^ 2 + Δ) with hu
  have hu2 : u ^ 2 = x ^ 2 + Δ := Real.sq_sqrt (by positivity)
  have hxu : x ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hupos : 0 < u := lt_of_lt_of_le hx hxu
  rw [show (1 : ℝ) - x / u = (u - x) / u by field_simp, div_le_div_iff₀ hupos (by positivity)]
  have : Δ = u ^ 2 - x ^ 2 := by linarith
  rw [this]
  nlinarith [mul_nonneg (sub_nonneg.2 hxu) hx.le, mul_nonneg (sub_nonneg.2 hxu) (sub_nonneg.2 hxu)]

lemma szPhi_le {bt : ℝ} (hbt : 0 < bt) {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : ℝ) :
    szPhi bt Δ s ≤ Δ / (2 * szX bt s ^ 2) :=
  one_sub_div_sqrt_le (szX_pos hbt s) hΔ

lemma szPhi_measurable (bt Δ : ℝ) : Measurable (szPhi bt Δ) := by
  have hxm : Measurable (szX bt) := by
    unfold szX
    exact (Real.continuous_arsinh.measurable.comp (by fun_prop)).div_const π
  unfold szPhi
  fun_prop

/-- The integrand of `isl:eq-F21` is integrable on `(0, infinity)`. -/
theorem szPhi_integrableOn {bt : ℝ} (hbt : 0 < bt) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IntegrableOn (szPhi bt Δ) (Ioi 0) := by
  have hπ := Real.pi_pos
  set ℓ := Real.log (Real.sinh (π * bt)) with hℓ
  set S := 1 + max 0 (-2 * ℓ) with hS
  have hS0 : 0 < S := by have := le_max_left 0 (-2 * ℓ); linarith
  have hsplit : Ioi (0 : ℝ) = Ioc 0 S ∪ Ioi S := (Ioc_union_Ioi_eq_Ioi hS0.le).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp) (szPhi_measurable bt Δ).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (szPhi_nonneg hbt hΔ s)]
    exact szPhi_le_one hbt hΔ s
  · have hg : IntegrableOn (fun s : ℝ => 2 * π ^ 2 * Δ * s ^ (-2 : ℝ)) (Ioi S) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hS0).const_mul _
    refine hg.mono' (szPhi_measurable bt Δ).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hsS : S < s := hs
    have hs0 : 0 < s := hS0.trans hsS
    rw [Real.norm_of_nonneg (szPhi_nonneg hbt hΔ s)]
    have hxs : s / (2 * π) ≤ szX bt s := by
      refine le_trans ?_ (szX_ge hbt s)
      calc s / (2 * π) = (s / 2) / π := by field_simp
        _ ≤ (s + ℓ) / π :=
          div_le_div_of_nonneg_right (by linarith [le_max_right 0 (-2 * ℓ)]) hπ.le
    have hxp : 0 < s / (2 * π) := by positivity
    calc szPhi bt Δ s ≤ Δ / (2 * szX bt s ^ 2) := szPhi_le hbt hΔ s
      _ ≤ Δ / (2 * (s / (2 * π)) ^ 2) := by
          apply div_le_div_of_nonneg_left hΔ (by positivity)
          nlinarith
      _ = 2 * π ^ 2 * Δ * s ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hs0.le, Real.rpow_two]
          field_simp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szPhi_integrableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szPhi_integrableOn

end FormalResearch.ModularBootstrap.Spin.SpinZ
