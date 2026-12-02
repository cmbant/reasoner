module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZH13Line
public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierFamily

/-!
# SPIN-Z: the strip-edge estimate `isl:eq-H13` (cases A and B)

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(2), eq. `isl:eq-H13`.  Assembly of the Bromwich
representations (`bromwich_series` = `isl:eq-H8`, `bromwich_subtracted` = `isl:eq-H9`) with the pointwise bounds
of `SpinZH13Line` and the real-variable cores `coreA`, `coreB` of `SpinZH13Core`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Rescaling: if `c0 |f(y)| <= rho G(rho y)` with `G` integrable, then `c0 |int f| <= int G`. -/
lemma norm_integral_le_scaled {f : ℝ → ℂ} {c0 ρ : ℝ} (hc0 : 0 ≤ c0) (hρ : 0 < ρ) {G : ℝ → ℝ}
    (hG : Integrable G) (hbd : ∀ y, c0 * ‖f y‖ ≤ ρ * G (ρ * y)) :
    c0 * ‖∫ y, f y‖ ≤ ∫ Y, G Y := by
  have hg : Integrable fun y => ρ * G (ρ * y) := (hG.comp_mul_left' hρ.ne').const_mul ρ
  have h1 : ‖∫ y, ((c0 : ℂ) * f y)‖ ≤ ∫ y, ρ * G (ρ * y) :=
    norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
      exact hbd y)
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0] at h1
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hρ),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h1
  exact h1


lemma rpow_div_neg_half {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    (s / ρ) ^ (-(1 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) * Real.sqrt ρ := by
  rw [Real.div_rpow hs.le hρ.le, Real.rpow_neg hρ.le, div_inv_eq_mul, Real.sqrt_eq_rpow]

/-- `(rho sqrt a) |z|^{-1/2} min(2, 2 pi/|z|) = rho h13A` on the line. -/
lemma scale_A {a ρ v : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hv : 0 < v) (Y : ℝ) :
    (ρ * Real.sqrt a) * (‖linePt ρ v Y‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π / ‖linePt ρ v Y‖)) =
      ρ * h13A a ρ v Y := by
  have hs := sqrt_vY_pos hv Y
  rw [linePt_norm hρ, rpow_div_neg_half hs hρ, div_div_eq_mul_div, h13A,
    Real.sqrt_mul ha.le]
  ring

/-- `(rho sqrt a) |z|^{-1/2} min(2, 2 pi t |z|) min(2, 2 pi/|z|) = rho h13B`, `t = 2 a rho^2`. -/
lemma scale_B {a ρ v t : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hv : 0 < v) (ht : t = 2 * a * ρ ^ 2) (Y : ℝ) :
    (ρ * Real.sqrt a) * (‖linePt ρ v Y‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π * t * ‖linePt ρ v Y‖) *
      min 2 (2 * π / ‖linePt ρ v Y‖)) = ρ * h13B a ρ v Y := by
  have hs := sqrt_vY_pos hv Y
  have e : 2 * π * t * (Real.sqrt (v ^ 2 + Y ^ 2) / ρ) = 4 * π * a * ρ * Real.sqrt (v ^ 2 + Y ^ 2) := by
    rw [ht]; field_simp; ring
  rw [linePt_norm hρ, rpow_div_neg_half hs hρ, div_div_eq_mul_div, e, h13B,
    Real.sqrt_mul ha.le]
  ring


lemma continuous_prLine (K : ℕ) (g : ℕ → ℂ) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) :
    Continuous (prLine K g ρ v) := by
  have hz : Continuous fun Y : ℝ => linePt ρ v Y := by
    unfold linePt
    exact (by fun_prop : Continuous fun Y : ℝ => (v : ℂ) + (Y : ℂ) * I).div_const _
  have hne : ∀ Y : ℝ, linePt ρ v Y ≠ 0 := fun Y h => by
    have := linePt_re (ρ := ρ) (v := v) Y
    rw [h] at this
    simp at this
    exact (div_pos hv hρ).ne' this.symm
  have hq : Continuous fun Y : ℝ => cexp (-(2 * π : ℂ) / linePt ρ v Y) :=
    Complex.continuous_exp.comp (continuous_const.div hz hne)
  have hP : Continuous (symbolP K g) := (differentiable_symbolP K g).continuous
  exact Complex.continuous_re.comp (hP.comp hq)

lemma norm_q_linePt {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (Y : ℝ) :
    ‖cexp (-(2 * π : ℂ) / linePt ρ v Y)‖ = Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) := by
  rw [Complex.norm_exp, re_two_pi_div_linePt hρ hv]

lemma prLine_bounds (K : ℕ) (g : ℕ → ℂ) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (Y : ℝ) :
    prLine K g ρ v Y ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ ∧
      |prLine K g ρ v Y| ≤ (∑ r ∈ Finset.Icc 1 K, ‖g r‖) *
        Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) := by
  have hq1 : ‖cexp (-(2 * π : ℂ) / linePt ρ v Y)‖ ≤ 1 := by
    rw [norm_q_linePt hρ hv, Real.exp_le_one_iff]
    have : 0 ≤ 2 * π * ρ * v / (v ^ 2 + Y ^ 2) := by positivity
    linarith
  have hP := norm_symbolP_le K g hq1
  rw [norm_q_linePt hρ hv] at hP
  have hW : 0 ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : |prLine K g ρ v Y| ≤ (∑ r ∈ Finset.Icc 1 K, ‖g r‖) *
      Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) :=
    (Complex.abs_re_le_norm _).trans hP
  refine ⟨?_, h2⟩
  have h3 : Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * π * ρ * v / (v ^ 2 + Y ^ 2) := by positivity
    linarith
  calc prLine K g ρ v Y ≤ |prLine K g ρ v Y| := le_abs_self _
    _ ≤ _ := h2
    _ ≤ (∑ r ∈ Finset.Icc 1 K, ‖g r‖) * 1 := by gcongr
    _ = _ := mul_one _


/-- `|pi sqrt(2t) (2 pi)^{-1} I_0| = rho sqrt(a) |I_0|` for `t = 2 a rho^2`. -/
lemma norm_mul_form {a ρ t : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (ht2 : t = 2 * a * ρ ^ 2) (I0 : ℂ) :
    ‖((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * I0)‖ = ρ * Real.sqrt a * ‖I0‖ := by
  have hc0 : π * Real.sqrt (2 * t) / (2 * π) = ρ * Real.sqrt a := by
    rw [ht2, show 2 * (2 * a * ρ ^ 2) = (2 * ρ) ^ 2 * a by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_inv, bromG_norm_two_pi, ← hc0]
  ring

/-- The hypotheses of `isl:eq-H13` give the `coreA` inputs for `Pr = prLine` and `E = a E_raw`. -/
lemma coreA_inputs (K : ℕ) (g : ℕ → ℂ) {a t u Δ p v : ℝ} (ha : 0 < a) (ht : 0 < t) (hv : 0 < v)
    (hΔ0 : 0 ≤ Δ) (hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ)) :
    (∀ Y, phiA a (spinZRho a t) v p (prLine K g (spinZRho a t) v) Y ≤ a * eRaw K g u Δ p v) ∧
      -(a * ∑ r ∈ Finset.Icc 1 K, ‖g r‖) ≤ a * eRaw K g u Δ p v := by
  refine ⟨fun Y => ?_, ?_⟩
  · obtain ⟨x, hx, hxe⟩ := phiA_eq_mem K g ha ht hv hb Y
    rw [hxe]
    exact mul_le_mul_of_nonneg_left (le_eRaw K g hΔ0 hv hx) ha.le
  · have := mul_le_mul_of_nonneg_left (neg_le_eRaw K g (u := u) (p := p) hΔ0 hv) ha.le
    linarith

/-- **`isl:eq-H13`, Case A** (any `t > 0`; no restriction `t >= 1` is needed):
`|K_1^{(M,k)}(b_L; 2t)| <= (896 W + 1536) sqrt(a) (1 + u)^2 log(2 + a) exp(2 pi sqrt(2 a t) + a E_raw)`. -/
theorem K1M_le_A (K : ℕ) (g : ℕ → ℂ) {a t u Δ p v k : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (hu : 0 ≤ u)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 2 / 25) (hp : 0 ≤ p) (hv : 0 < v)
    (hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ)) (hk : 0 ≤ k) :
    ‖K1M a (multCoeff a (symbolP K g)) k ((p : ℂ) + v * I) t‖ ≤
      (896 * (∑ r ∈ Finset.Icc 1 K, ‖g r‖) + 1536) * Real.sqrt a * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hv2, hv1, hpu⟩ := bL_bounds hΔ0 hΔ1 hv hb
  set ρ := spinZRho a t with hρdef
  have hρ : 0 < ρ := spinZRho_pos ha0 ht
  have ht2 : t = 2 * a * ρ ^ 2 := spinZRho_sq ha0 ht
  have hW : 0 ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨hE1, hE2⟩ := coreA_inputs K g ha0 ht hv hΔ0 hb
  obtain ⟨hFi, hFb⟩ := coreA hW (prLine K g ρ v) ha hρ hu hv1 hv2 hp
    (by rw [abs_of_nonneg hu] at hpu; exact hpu) (continuous_prLine K g hρ hv)
    (fun Y => (prLine_bounds K g hρ hv Y).1) (fun Y => (prLine_bounds K g hρ hv Y).2) hE1 hE2
  have hm := summable_norm_multCoeff ha0.le K g
  have hbrom := bromwich_series (c := v / ρ) (t := t) (div_pos hv hρ) ht
    (multCoeff a (symbolP K g)) hm (2 * a * ((p : ℂ) + v * I) ^ 2 + k)
  have hβ : 2 * π * Real.sqrt (2 * a * t) = 4 * π * a * ρ := by
    rw [ht2, show 2 * a * (2 * a * ρ ^ 2) = (2 * a * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hK : K1M a (multCoeff a (symbolP K g)) k ((p : ℂ) + v * I) t =
      ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I) -
            2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k) / (((v / ρ : ℝ) : ℂ) + y * I)) *
          (∑' n : ℕ, multCoeff a (symbolP K g) n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)))) := hbrom.symm
  have hnorm := norm_mul_form ha0 hρ ht2
    (∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I) -
            2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k) / (((v / ρ : ℝ) : ℂ) + y * I)) *
          (∑' n : ℕ, multCoeff a (symbolP K g) n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I))))
  rw [← hK] at hnorm
  rw [hnorm, hβ]
  set G : ℝ → ℝ := fun Y => Real.exp (4 * π * a * ρ) *
    (h13A a ρ v Y * Real.exp (phiA a ρ v p (prLine K g ρ v) Y)) with hG
  have hGi : Integrable G := hFi.const_mul _
  have hmain := norm_integral_le_scaled (f := fun y : ℝ => (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I) -
            2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k) / (((v / ρ : ℝ) : ℂ) + y * I)) *
          (∑' n : ℕ, multCoeff a (symbolP K g) n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I))))
    (c0 := ρ * Real.sqrt a) (by positivity) hρ hGi (fun y => ?_)
  · calc ρ * Real.sqrt a * ‖∫ y : ℝ, _‖ ≤ ∫ Y, G Y := hmain
      _ = Real.exp (4 * π * a * ρ) * ∫ Y, h13A a ρ v Y * Real.exp (phiA a ρ v p (prLine K g ρ v) Y) :=
          integral_const_mul _ _
      _ ≤ Real.exp (4 * π * a * ρ) * ((896 * (∑ r ∈ Finset.Icc 1 K, ‖g r‖) + 1536) * Real.sqrt a *
          (1 + u) ^ 2 * Real.log (2 + a) * Real.exp (a * eRaw K g u Δ p v)) :=
          mul_le_mul_of_nonneg_left hFb (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring
  · -- the pointwise bound at `y`
    have hlp := linePt_eq hρ (v := v) y
    have hz : 0 < (((v / ρ : ℝ) : ℂ) + y * I).re := by simpa using div_pos hv hρ
    have hpt := norm_integrand_A_le a K g hz t k (2 * a * ((p : ℂ) + v * I) ^ 2) hk
    rw [hlp] at hpt ⊢
    have hre := re_exponent_eq (a := a) (t := t) p hρ hv ht2 (ρ * y)
    have hs := scale_A ha0 hρ hv (ρ * y)
    have hexp : Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
          2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
        a * (symbolP K g (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re) =
        Real.exp (4 * π * a * ρ) * Real.exp (phiA a ρ v p (prLine K g ρ v) (ρ * y)) := by
      rw [← Real.exp_add, hre]
      congr 1
      unfold phiA prLine
      ring
    calc ρ * Real.sqrt a * _ ≤ ρ * Real.sqrt a * (‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖) *
            Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
              2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
            a * (symbolP K g (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re)) :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = (ρ * Real.sqrt a) * (‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖)) * (Real.exp (4 * π * a * ρ) *
              Real.exp (phiA a ρ v p (prLine K g ρ v) (ρ * y))) := by
          rw [← hexp]; ring
      _ = _ := by rw [hs]; simp only [hG]; ring


/-- **`isl:eq-H13`, Case B** (from `isl:eq-H9`, any `t > 0`):
`|K_1^{(M,k)}(b_L; 2t)| <= 127 t exp(2 pi sqrt(2 a t) + a E_raw)`. -/
theorem K1M_le_B (K : ℕ) (g : ℕ → ℂ) {a t u Δ p v k : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hΔ0 : 0 ≤ Δ) (hv : 0 < v)
    (hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ)) (hk : 0 ≤ k) :
    ‖K1M a (multCoeff a (symbolP K g)) k ((p : ℂ) + v * I) t‖ ≤
      127 * t * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v) := by
  set ρ := spinZRho a t with hρdef
  have hρ : 0 < ρ := spinZRho_pos ha ht
  have ht2 : t = 2 * a * ρ ^ 2 := spinZRho_sq ha ht
  obtain ⟨hE1, -⟩ := coreA_inputs K g ha ht hv hΔ0 hb
  obtain ⟨hFi, hFb⟩ := coreB ha hρ hv (φ := phiA a ρ v p (prLine K g ρ v))
    (continuous_phiA hv (continuous_prLine K g hρ hv)) hE1
  have hm := summable_norm_multCoeff ha.le K g
  have hbrom := bromwich_subtracted (c := v / ρ) (t := t) (div_pos hv hρ) ht
    (multCoeff a (symbolP K g)) hm (2 * a * ((p : ℂ) + v * I) ^ 2 + k)
  have hβ : 2 * π * Real.sqrt (2 * a * t) = 4 * π * a * ρ := by
    rw [ht2, show 2 * a * (2 * a * ρ ^ 2) = (2 * a * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hK : K1M a (multCoeff a (symbolP K g)) k ((p : ℂ) + v * I) t =
      ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          ((cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I)) - 1) *
            cexp (-(2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k)) / (((v / ρ : ℝ) : ℂ) + y * I))) *
          (∑' n : ℕ, multCoeff a (symbolP K g) n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)))) := hbrom.symm
  have hnorm := norm_mul_form ha hρ ht2
    (∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          ((cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I)) - 1) *
            cexp (-(2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k)) / (((v / ρ : ℝ) : ℂ) + y * I))) *
          (∑' n : ℕ, multCoeff a (symbolP K g) n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I))))
  rw [← hK] at hnorm
  rw [hnorm, hβ]
  set G : ℝ → ℝ := fun Y => Real.exp (4 * π * a * ρ) *
    (h13B a ρ v Y * Real.exp (phiA a ρ v p (prLine K g ρ v) Y)) with hG
  have hGi : Integrable G := hFi.const_mul _
  have hmain := norm_integral_le_scaled (f := fun y : ℝ => (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          ((cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I)) - 1) *
            cexp (-(2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k)) / (((v / ρ : ℝ) : ℂ) + y * I))) *
          (∑' n : ℕ, multCoeff a (symbolP K g) n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I))))
    (c0 := ρ * Real.sqrt a) (by positivity) hρ hGi (fun y => ?_)
  · calc ρ * Real.sqrt a * ‖∫ y : ℝ, _‖ ≤ ∫ Y, G Y := hmain
      _ = Real.exp (4 * π * a * ρ) * ∫ Y, h13B a ρ v Y * Real.exp (phiA a ρ v p (prLine K g ρ v) Y) :=
          integral_const_mul _ _
      _ ≤ Real.exp (4 * π * a * ρ) * (254 * a * ρ ^ 2 * Real.exp (a * eRaw K g u Δ p v)) :=
          mul_le_mul_of_nonneg_left hFb (Real.exp_pos _).le
      _ = 127 * t * Real.exp (4 * π * a * ρ + a * eRaw K g u Δ p v) := by
          rw [Real.exp_add, ht2]; ring
  · have hlp := linePt_eq hρ (v := v) y
    have hz : 0 < (((v / ρ : ℝ) : ℂ) + y * I).re := by simpa using div_pos hv hρ
    have hpt := norm_integrand_B_le a K g hz ht k (2 * a * ((p : ℂ) + v * I) ^ 2) hk
    rw [hlp] at hpt ⊢
    have hre := re_exponent_eq (a := a) (t := t) p hρ hv ht2 (ρ * y)
    have hs := scale_B ha hρ hv ht2 (ρ * y)
    have hexp : Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
          2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
        a * (symbolP K g (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re) =
        Real.exp (4 * π * a * ρ) * Real.exp (phiA a ρ v p (prLine K g ρ v) (ρ * y)) := by
      rw [← Real.exp_add, hre]
      congr 1
      unfold phiA prLine
      ring
    calc ρ * Real.sqrt a * _ ≤ ρ * Real.sqrt a * (‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π * t * ‖linePt ρ v (ρ * y)‖) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖) *
            Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
              2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
            a * (symbolP K g (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re)) :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = (ρ * Real.sqrt a) * (‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π * t * ‖linePt ρ v (ρ * y)‖) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖)) * (Real.exp (4 * π * a * ρ) *
              Real.exp (phiA a ρ v p (prLine K g ρ v) (ρ * y))) := by
          rw [← hexp]; ring
      _ = _ := by rw [hs]; simp only [hG]; ring


/-- `(1 + u)^2 <= 4 (1 + u^3)` for `u >= 0`. -/
lemma one_add_sq_le {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 2 ≤ 4 * (1 + u ^ 3) := by
  nlinarith [sq_nonneg (u - 1), sq_nonneg u, mul_nonneg hu (sq_nonneg (u - 1))]

/-- **`isl:eq-H13`** (strip-edge bound, cases A and B), as stated in `spinning_integer_multipliers.tex`
`isl:H1`(2).  Let `P(q) = sum_{r=1}^K g_r q^r` (`symbolP K g`; the symbol at the strip-edge point
`zeta = -i/s`), `W = sum_r |g_r| <= W_max`, `M(q) = exp(a P(q)) = sum_n m_n q^n`
(`m_n = multCoeff a (symbolP K g) n`).  There is a constant `C > 0` depending only on `W_max` such that for all
`a >= 1`, `u >= 0`, `Delta in [0, 0.08]`, `b_L = p + i v` with `p >= 0`, `v > 0`,
`b_L^2 = (u + i/2)^2 + Delta`, all `k >= 0` and all `t_L = t > 0`,
`|K_1^{(M,k)}(b_L; 2t)| <= C sqrt(a) (1 + u^3) log(2 + a) min(1, 2t) exp(2 pi sqrt(2 a t) + a E_raw(u, Delta))`.
`K1M a m k w t` is `K_1^{(M,k)}(w; 2t)` of `isl:eq-H8`; `eRaw` is `E_raw` of `isl:eq-H12`.
The hypotheses `v_L in [0.41, 0.5]`, `p_L <= u + 0.5` of the paper's proof are derived (`bL_bounds`); the
paper's restriction `t_L >= 1` in Case A is not needed (Case A holds for every `t > 0`). -/
theorem eqH13 {Wmax : ℝ} (hW : 0 ≤ Wmax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (g : ℕ → ℂ), ∑ r ∈ Finset.Icc 1 K, ‖g r‖ ≤ Wmax →
      ∀ {a u Δ p v t k : ℝ}, 1 ≤ a → 0 ≤ u → 0 ≤ Δ → Δ ≤ 2 / 25 → 0 ≤ p → 0 < v →
        ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ) → 0 ≤ k → 0 < t →
        ‖K1M a (multCoeff a (symbolP K g)) k ((p : ℂ) + v * I) t‖ ≤
          C * Real.sqrt a * (1 + u ^ 3) * Real.log (2 + a) * min 1 (2 * t) *
            Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v) := by
  refine ⟨4 * (896 * Wmax + 1536), by positivity, fun K g hg {a u Δ p v t k} ha hu hΔ0 hΔ1 hp hv hb hk ht => ?_⟩
  have ha0 : 0 < a := by linarith
  have hL := one_le_log_two_add ha
  have hsa : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha
  have hu3 : 1 ≤ 1 + u ^ 3 := by nlinarith [pow_nonneg hu 3]
  have hexp := Real.exp_pos (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v)
  have hX : 1 ≤ Real.sqrt a * (1 + u ^ 3) * Real.log (2 + a) := by
    have := mul_le_mul hsa hu3 zero_le_one (by linarith)
    nlinarith
  have hW0 : 0 ≤ ∑ r ∈ Finset.Icc 1 K, ‖g r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases le_or_gt 1 (2 * t) with h2t | h2t
  · rw [min_eq_left h2t, mul_one]
    refine (K1M_le_A K g ha ht hu hΔ0 hΔ1 hp hv hb hk).trans ?_
    have h1 := one_add_sq_le hu
    have h3 : 0 ≤ Real.sqrt a * Real.log (2 + a) * Real.exp (2 * π * Real.sqrt (2 * a * t) +
        a * eRaw K g u Δ p v) := by positivity
    calc (896 * (∑ r ∈ Finset.Icc 1 K, ‖g r‖) + 1536) * Real.sqrt a * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v)
        = (896 * (∑ r ∈ Finset.Icc 1 K, ‖g r‖) + 1536) * (1 + u) ^ 2 *
          (Real.sqrt a * Real.log (2 + a) * Real.exp (2 * π * Real.sqrt (2 * a * t) +
            a * eRaw K g u Δ p v)) := by ring
      _ ≤ (4 * (896 * Wmax + 1536)) * (1 + u ^ 3) *
          (Real.sqrt a * Real.log (2 + a) * Real.exp (2 * π * Real.sqrt (2 * a * t) +
            a * eRaw K g u Δ p v)) := by
          refine mul_le_mul_of_nonneg_right ?_ h3
          have hc : 896 * (∑ r ∈ Finset.Icc 1 K, ‖g r‖) + 1536 ≤ 896 * Wmax + 1536 := by linarith
          calc (896 * (∑ r ∈ Finset.Icc 1 K, ‖g r‖) + 1536) * (1 + u) ^ 2
              ≤ (896 * Wmax + 1536) * (4 * (1 + u ^ 3)) :=
                mul_le_mul hc h1 (sq_nonneg _) (by positivity)
            _ = _ := by ring
      _ = _ := by ring
  · rw [min_eq_right h2t.le]
    refine (K1M_le_B K g ha0 ht hΔ0 hv hb hk).trans ?_
    have h3 : 0 ≤ Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v) := hexp.le
    have h4 : 64 ≤ 4 * (896 * Wmax + 1536) := by nlinarith
    calc 127 * t * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v)
        = (127 / 2) * (2 * t) * Real.exp (2 * π * Real.sqrt (2 * a * t) +
            a * eRaw K g u Δ p v) := by ring
      _ ≤ (4 * (896 * Wmax + 1536)) * (Real.sqrt a * (1 + u ^ 3) * Real.log (2 + a)) * (2 * t) *
            Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K g u Δ p v) := by
          have h5 : (127 / 2 : ℝ) ≤ (4 * (896 * Wmax + 1536)) *
              (Real.sqrt a * (1 + u ^ 3) * Real.log (2 + a)) := by nlinarith
          gcongr
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13


/-- **`isl:eq-H13` for the multiplier family `isl:eq-H3`**: for `M(q; zeta) = exp(a P(q; zeta))` with
`g_r = polyG d coef sigma zeta` at any `zeta` with `Re zeta >= 0` (in the paper `zeta = -i/s`, the strip-edge
point of `u = u(s)`), the constant of `eqH13` depends only on `K, d, coef, sigma`
(`W_max = sum_r |sigma| sum_i |coef_{r,i}|`). -/
theorem eqH13_family (K d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ζ : ℂ}, 0 ≤ ζ.re →
      ∀ {a u Δ p v t k : ℝ}, 1 ≤ a → 0 ≤ u → 0 ≤ Δ → Δ ≤ 2 / 25 → 0 ≤ p → 0 < v →
        ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ) → 0 ≤ k → 0 < t →
        ‖K1M a (multCoeff a (multSymbol K d coef σ ζ)) k ((p : ℂ) + v * I) t‖ ≤
          C * Real.sqrt a * (1 + u ^ 3) * Real.log (2 + a) * min 1 (2 * t) *
            Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRaw K (polyG d coef σ ζ) u Δ p v) := by
  obtain ⟨C, hC, h⟩ := eqH13 (Wmax := ∑ r ∈ Finset.Icc 1 K, |σ| * ∑ i ∈ Finset.range (d + 1), |coef r i|)
    (Finset.sum_nonneg fun r _ => by positivity)
  refine ⟨C, hC, fun {ζ} hζ {a u Δ p v t k} ha hu hΔ0 hΔ1 hp hv hb hk ht => ?_⟩
  exact h K (polyG d coef σ ζ)
    (Finset.sum_le_sum fun r _ => norm_polyG_le d coef σ r hζ) ha hu hΔ0 hΔ1 hp hv hb hk ht

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_family

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.K1M_le_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.K1M_le_A

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.K1M_le_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.K1M_le_B

end FormalResearch.ModularBootstrap.Spin.SpinZ
