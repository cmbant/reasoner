module

public import FormalResearch.ModularBootstrap.Spin.SpinD3V

/-!
# Exact Mehler Action on Symmetrised Thermal Differences (`spinnotes:L0a`(2), Step II.4)

Proves the exact Gaussian action of `spinMehlerOp r` on symmetrised 2D thermal differences:
`spinMehlerOp r (spinThermalXSym βL βR) = (mehlerKappa r βL * mehlerKappa r βR) • spinThermalXSym (mehlerBeta r βL) (mehlerBeta r βR)`.

## Main results

- `spinThermalXSym`: swap-symmetrised 2D thermal difference in `(r_L, r_R)` coordinates.
- `integral_spinMehlerKernel1D_gaussian`: exact 1D Gaussian Mehler integral.
- `spinMehlerOp_thermalXSym`: exact 2D Mehler action on `spinThermalXSym`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap

/-- Swap-symmetrised 2D thermal difference in `(r_L, r_R)` coordinates:
`X^{sym}_{β_L, β_R}(r_L, r_R) = ½ (X_{β_L, β_R}(r_L²/2, r_R²/2) + X_{β_R, β_L}(r_L²/2, r_R²/2))`. -/
noncomputable def spinThermalXSym (βL βR : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (spinThermalX βL βR (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) +
    spinThermalX βR βL (p.1 ^ 2 / 2) (p.2 ^ 2 / 2))

/-- Transformed inverse-temperature parameter under `A_r`:
`β' = (1 - r + β (1 + r)) / (1 + r + β (1 - r))`. -/
noncomputable def mehlerBeta (r β : ℝ) : ℝ :=
  (1 - r + β * (1 + r)) / (1 + r + β * (1 - r))

/-- Amplitude factor under `A_r`: `κ_r(β) = √(2 / (1 + r + β (1 - r)))`. -/
noncomputable def mehlerKappa (r β : ℝ) : ℝ :=
  Real.sqrt (2 / (1 + r + β * (1 - r)))

lemma mehlerBeta_pos {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hβ : 0 < β) :
    0 < mehlerBeta r β := by
  unfold mehlerBeta
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 < 1 + r := by linarith
  positivity

lemma mehlerBeta_inv {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hβ : 0 < β) :
    mehlerBeta r β⁻¹ = (mehlerBeta r β)⁻¹ := by
  unfold mehlerBeta
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 < 1 + r := by linarith
  have hd1 : 1 + r + β * (1 - r) ≠ 0 := by positivity
  have hd2 : 1 - r + β * (1 + r) ≠ 0 := by positivity
  field_simp [hβ.ne', hd1, hd2]
  ring

lemma mehlerKappa_inv_mul {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hβ : 0 < β) :
    β ^ (-(1 / 2 : ℝ)) * mehlerKappa r β⁻¹ =
      (mehlerBeta r β) ^ (-(1 / 2 : ℝ)) * mehlerKappa r β := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 < 1 + r := by linarith
  have hden : 0 < 1 + r + β * (1 - r) := by positivity
  have hnum : 0 < 1 - r + β * (1 + r) := by positivity
  have hβ' : 0 < mehlerBeta r β := mehlerBeta_pos hr0 hr1 hβ
  have hrpow_eq : ∀ {t : ℝ}, 0 < t → t ^ (-(1 / 2 : ℝ)) = Real.sqrt t⁻¹ := fun {t} ht => by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [hrpow_eq hβ, hrpow_eq hβ']
  unfold mehlerKappa mehlerBeta
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hβ.ne', hden.ne', hnum.ne']
  ring

/-- Exact 1D Gaussian Mehler integral:
`∫ u, K_r(x, u) exp(-π β u²) du = κ_r(β) exp(-π β' x²)`. -/
lemma integral_spinMehlerKernel1D_gaussian {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hβ : 0 < β)
    (x : ℝ) :
    Integrable (fun u : ℝ => spinMehlerKernel1D r x u * Real.exp (-π * β * u ^ 2)) ∧
      (∫ u : ℝ, spinMehlerKernel1D r x u * Real.exp (-π * β * u ^ 2)) =
        mehlerKappa r β * Real.exp (-π * mehlerBeta r β * x ^ 2) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rp : 0 < 1 + r := by linarith
  have hden : 0 < 1 + r + β * (1 - r) := by positivity
  set A : ℝ := π * (1 + r + β * (1 - r)) / (1 - r)
  set μ : ℝ := 2 * Real.sqrt r / (1 + r + β * (1 - r)) * x
  have hA_pos : 0 < A := by positivity
  have hpt : (fun u : ℝ => spinMehlerKernel1D r x u * Real.exp (-π * β * u ^ 2)) =
      fun u : ℝ => (Real.sqrt (2 / (1 - r)) * Real.exp (-π * mehlerBeta r β * x ^ 2)) *
        Real.exp (-A * (u - μ) ^ 2) := by
    ext u
    unfold spinMehlerKernel1D mehlerBeta
    rw [mul_assoc (Real.sqrt _), mul_assoc (Real.sqrt _), ← Real.exp_add, ← Real.exp_add]
    congr 2
    have hsq_r : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
    dsimp only [A, μ]
    field_simp [h1r.ne', h1rp.ne', hden.ne']
    ring_nf; rw [hsq_r]; ring
  have hint_g : Integrable (fun u : ℝ => Real.exp (-A * (u - μ) ^ 2)) :=
    (integrable_exp_neg_mul_sq hA_pos).comp_sub_right μ
  rw [hpt]
  refine ⟨hint_g.const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-A * u ^ 2)) μ,
      integral_gaussian A]
  have hcoef : Real.sqrt (2 / (1 - r)) * Real.sqrt (π / A) = mehlerKappa r β := by
    unfold mehlerKappa
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [A]
    field_simp [Real.pi_pos.ne', h1r.ne', hden.ne']
  calc Real.sqrt (2 / (1 - r)) * Real.exp (-π * mehlerBeta r β * x ^ 2) * Real.sqrt (π / A)
      = (Real.sqrt (2 / (1 - r)) * Real.sqrt (π / A)) * Real.exp (-π * mehlerBeta r β * x ^ 2) := by ring
    _ = mehlerKappa r β * Real.exp (-π * mehlerBeta r β * x ^ 2) := by rw [hcoef]

/-- Exact 2D Mehler action on a 2D Gaussian `exp(-π (βL u² + βR v²))`. -/
lemma spinMehlerOp_gaussian2D {r βL βR : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβL : 0 < βL) (hβR : 0 < βR) (p : ℝ × ℝ) :
    Integrable (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
      Real.exp (-2 * π * (βL * (q.1 ^ 2 / 2) + βR * (q.2 ^ 2 / 2)))) ∧
    spinMehlerOp r (fun q : ℝ × ℝ => Real.exp (-2 * π * (βL * (q.1 ^ 2 / 2) + βR * (q.2 ^ 2 / 2)))) p =
      mehlerKappa r βL * mehlerKappa r βR *
        Real.exp (-2 * π * (mehlerBeta r βL * (p.1 ^ 2 / 2) + mehlerBeta r βR * (p.2 ^ 2 / 2))) := by
  have h1 := integral_spinMehlerKernel1D_gaussian hr0 hr1 hβL p.1
  have h2 := integral_spinMehlerKernel1D_gaussian hr0 hr1 hβR p.2
  have hfac : (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
      Real.exp (-2 * π * (βL * (q.1 ^ 2 / 2) + βR * (q.2 ^ 2 / 2)))) =
      fun q : ℝ × ℝ =>
        (spinMehlerKernel1D r p.1 q.1 * Real.exp (-π * βL * q.1 ^ 2)) *
        (spinMehlerKernel1D r p.2 q.2 * Real.exp (-π * βR * q.2 ^ 2)) := by
    ext q
    have hexp : Real.exp (-2 * π * (βL * (q.1 ^ 2 / 2) + βR * (q.2 ^ 2 / 2))) =
        Real.exp (-π * βL * q.1 ^ 2) * Real.exp (-π * βR * q.2 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  refine ⟨by rw [hfac, Measure.volume_eq_prod]; exact h1.1.mul_prod h2.1, ?_⟩
  unfold spinMehlerOp
  rw [hfac, Measure.volume_eq_prod,
      integral_prod_mul (fun u => spinMehlerKernel1D r p.1 u * Real.exp (-π * βL * u ^ 2))
        (fun v => spinMehlerKernel1D r p.2 v * Real.exp (-π * βR * v ^ 2)), h1.2, h2.2]
  have hexp : Real.exp (-π * mehlerBeta r βL * p.1 ^ 2) *
      Real.exp (-π * mehlerBeta r βR * p.2 ^ 2) =
      Real.exp (-2 * π * (mehlerBeta r βL * (p.1 ^ 2 / 2) + mehlerBeta r βR * (p.2 ^ 2 / 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (mehlerKappa r βL * Real.exp (-π * mehlerBeta r βL * p.1 ^ 2)) *
        (mehlerKappa r βR * Real.exp (-π * mehlerBeta r βR * p.2 ^ 2))
      = mehlerKappa r βL * mehlerKappa r βR *
          (Real.exp (-π * mehlerBeta r βL * p.1 ^ 2) * Real.exp (-π * mehlerBeta r βR * p.2 ^ 2)) := by ring
    _ = _ := by rw [hexp]

/-- Exact 2D Mehler action on unsymmetrised thermal difference `X_{β_L, β_R}(r_L²/2, r_R²/2)`. -/
lemma spinMehlerOp_thermalX {r βL βR : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβL : 0 < βL) (hβR : 0 < βR) (p : ℝ × ℝ) :
    spinMehlerOp r (fun q : ℝ × ℝ => spinThermalX βL βR (q.1 ^ 2 / 2) (q.2 ^ 2 / 2)) p =
      mehlerKappa r βL * mehlerKappa r βR *
        spinThermalX (mehlerBeta r βL) (mehlerBeta r βR) (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) := by
  have hA := spinMehlerOp_gaussian2D hr0 hr1 hβL hβR p
  have hB := spinMehlerOp_gaussian2D hr0 hr1 (inv_pos.mpr hβL) (inv_pos.mpr hβR) p
  have hsplit : (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
      spinThermalX βL βR (q.1 ^ 2 / 2) (q.2 ^ 2 / 2)) =
      fun q : ℝ × ℝ =>
        (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
          Real.exp (-2 * π * (βL * (q.1 ^ 2 / 2) + βR * (q.2 ^ 2 / 2)))) -
        (βL * βR) ^ (-(1 / 2 : ℝ)) *
          (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
            Real.exp (-2 * π * (βL⁻¹ * (q.1 ^ 2 / 2) + βR⁻¹ * (q.2 ^ 2 / 2)))) := by
    ext q; unfold spinThermalX; simp only [div_eq_mul_inv]; ring_nf
  unfold spinMehlerOp
  rw [hsplit, integral_sub hA.1 (hB.1.const_mul _), integral_const_mul]
  change spinMehlerOp r _ p - (βL * βR) ^ (-(1 / 2 : ℝ)) * spinMehlerOp r _ p = _
  rw [hA.2, hB.2]
  have hinvL := mehlerBeta_inv hr0 hr1 hβL
  have hinvR := mehlerBeta_inv hr0 hr1 hβR
  have hκL := mehlerKappa_inv_mul hr0 hr1 hβL
  have hκR := mehlerKappa_inv_mul hr0 hr1 hβR
  have hprod_rpow : (βL * βR) ^ (-(1 / 2 : ℝ)) * (mehlerKappa r βL⁻¹ * mehlerKappa r βR⁻¹) =
      (mehlerBeta r βL * mehlerBeta r βR) ^ (-(1 / 2 : ℝ)) * (mehlerKappa r βL * mehlerKappa r βR) := by
    rw [Real.mul_rpow hβL.le hβR.le,
        Real.mul_rpow (mehlerBeta_pos hr0 hr1 hβL).le (mehlerBeta_pos hr0 hr1 hβR).le]
    calc βL ^ (-(1 / 2 : ℝ)) * βR ^ (-(1 / 2 : ℝ)) * (mehlerKappa r βL⁻¹ * mehlerKappa r βR⁻¹)
        = (βL ^ (-(1 / 2 : ℝ)) * mehlerKappa r βL⁻¹) * (βR ^ (-(1 / 2 : ℝ)) * mehlerKappa r βR⁻¹) := by ring
      _ = ((mehlerBeta r βL) ^ (-(1 / 2 : ℝ)) * mehlerKappa r βL) *
            ((mehlerBeta r βR) ^ (-(1 / 2 : ℝ)) * mehlerKappa r βR) := by rw [hκL, hκR]
      _ = (mehlerBeta r βL) ^ (-(1 / 2 : ℝ)) * (mehlerBeta r βR) ^ (-(1 / 2 : ℝ)) *
            (mehlerKappa r βL * mehlerKappa r βR) := by ring
  unfold spinThermalX
  rw [hinvL, hinvR]
  have hdiv : ∀ x y : ℝ, (mehlerBeta r βL)⁻¹ * x + (mehlerBeta r βR)⁻¹ * y =
      x / mehlerBeta r βL + y / mehlerBeta r βR := fun x y => by simp only [div_eq_mul_inv]; ring
  rw [hdiv]
  linear_combination -Real.exp (-2 * π * (p.1 ^ 2 / 2 / mehlerBeta r βL + p.2 ^ 2 / 2 / mehlerBeta r βR)) * hprod_rpow

/-- **Exact Mehler action on symmetrised thermal differences (`spinnotes:L0a`(2), Step II.4):**
`A_r (X^{sym}_{β_L, β_R}) = κ_r(β_L) κ_r(β_R) X^{sym}_{β'_L, β'_R}`. -/
theorem spinMehlerOp_thermalXSym {r βL βR : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβL : 0 < βL) (hβR : 0 < βR) (p : ℝ × ℝ) :
    spinMehlerOp r (spinThermalXSym βL βR) p =
      mehlerKappa r βL * mehlerKappa r βR *
        spinThermalXSym (mehlerBeta r βL) (mehlerBeta r βR) p := by
  have hA1 := (spinMehlerOp_gaussian2D hr0 hr1 hβL hβR p).1
  have hA2 := (spinMehlerOp_gaussian2D hr0 hr1 (inv_pos.mpr hβL) (inv_pos.mpr hβR) p).1
  have hB1 := (spinMehlerOp_gaussian2D hr0 hr1 hβR hβL p).1
  have hB2 := (spinMehlerOp_gaussian2D hr0 hr1 (inv_pos.mpr hβR) (inv_pos.mpr hβL) p).1
  have hint_LR : Integrable (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
      spinThermalX βL βR (q.1 ^ 2 / 2) (q.2 ^ 2 / 2)) := by
    refine (hA1.sub (hA2.const_mul ((βL * βR) ^ (-(1 / 2 : ℝ))))).congr (Eventually.of_forall fun q => ?_)
    dsimp [Pi.sub_apply]; unfold spinThermalX; simp only [div_eq_mul_inv]; ring_nf
  have hint_RL : Integrable (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
      spinThermalX βR βL (q.1 ^ 2 / 2) (q.2 ^ 2 / 2)) := by
    refine (hB1.sub (hB2.const_mul ((βR * βL) ^ (-(1 / 2 : ℝ))))).congr (Eventually.of_forall fun q => ?_)
    dsimp [Pi.sub_apply]; unfold spinThermalX; simp only [div_eq_mul_inv]; ring_nf
  have hsplit : (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
      spinThermalXSym βL βR q) =
      fun q : ℝ × ℝ => (1 / 2 : ℝ) *
        ((spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
            spinThermalX βL βR (q.1 ^ 2 / 2) (q.2 ^ 2 / 2)) +
         (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
            spinThermalX βR βL (q.1 ^ 2 / 2) (q.2 ^ 2 / 2))) := by
    ext q; unfold spinThermalXSym; ring
  unfold spinMehlerOp
  rw [hsplit, integral_const_mul, integral_add hint_LR hint_RL]
  change (1 / 2 : ℝ) * (spinMehlerOp r _ p + spinMehlerOp r _ p) = _
  rw [spinMehlerOp_thermalX hr0 hr1 hβL hβR p, spinMehlerOp_thermalX hr0 hr1 hβR hβL p]
  unfold spinThermalXSym
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinMehlerOp_thermalXSym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinMehlerOp_thermalXSym

end FormalResearch.ModularBootstrap.Spin
