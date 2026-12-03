module

public import FormalResearch.ModularBootstrap.Poincare.Unfolding
public import FormalResearch.ModularBootstrap.Spin.Defs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Joint-Laplace crossing by two-variable analytic continuation (package P5)

Paper II, `spinning_integer_poincare.tex`, `isl:F1`(3) proof (around line 98), and
`integrality_lattice.tex`, Lemma INT-5A (`int:poinc`(2)).
Design: `FormalResearch/ModularBootstrap/POINCARE_LAYER_DESIGN.md` (§1 part 3, §2 row P5, §3a).

For arbitrary complex parameters `A, B : ℂ` with integer spin `A - B = m : ℤ` and real common
shift `s ≥ 0`, we prove the joint-Laplace `S`-crossing identity (`elementary_poincare_crossing`):
for all complex `β_L, β_R : ℂ` with `0 < β_L.re` and `0 < β_R.re` (and in particular all real
`β_L, β_R > 0`, `elementary_poincare_crossing_real`, `elementary_poincare_crossing_ofReal`),
```
∑' J : ℤ, ∫ E in Ioi |J|, X_{β_L, β_R}((E + J)/2, (E - J)/2) * rhoAB A B s m E J
  = -(X_{β_L, β_R}(A, B) - X_{β_L, β_R}(A + s, B + s))
```
with absolute convergence of the `E`-integral (`integrableOn_spinThermalXC_rhoAB`) and `J`-sum
(`summable_integral_norm_spinThermalXC_rhoAB`), where `X_{β_L, β_R}` (`spinThermalXC`) extends
`Spin.spinThermalX` to `{Re β_L > 0} × {Re β_R > 0}` using the product of principal branches
`β_L⁻¹/² β_R⁻¹/²` (`spinThermalXC_ofReal`).

## Proof outline
1. **Absolute convergence on `{Re β_L > 0} × {Re β_R > 0}`.** For `E > |J|`, `t_L = (E + J)/2 > 0`,
   `t_R = (E - J)/2 > 0`, so `‖exp(-2π(β_L t_L + β_R t_R))‖ ≤ exp(-2π δ E)` whenever
   `δ ≤ Re β_L, Re β_R`. P4's `integrableOn_and_integral_exp_mul_norm_rhoAB_le` and
   `summable_integral_exp_mul_norm_rhoAB` give absolute convergence and uniform local `L¹` majorants.
2. **Physical-slice `S`-invariance.** On `β_L = y - ix`, `β_R = y + ix` (`τ = x + iy ∈ ℍ`),
   `poincareSum_psiAB_smul` at `ModularGroup.S`, `elementary_poincare_expansion_beta`, and
   `cpow_neg_half_mul_conj` show that the crossing defect
   `H(β_L, β_R) = Z(β_L, β_R) - β_L⁻¹/² β_R⁻¹/² Z(β_L⁻¹, β_R⁻¹)` vanishes identically.
3. **Holomorphy via local majorants.** For any holomorphic `(f_L, f_R)` mapping an open set
   `U ⊆ ℂ` into `{Re > 0} × {Re > 0}`, differentiating under the `E`-integral via
   `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (absorbing the extra factor `E` into half of
   the exponential decay) and summing over `J` via `Complex.differentiableOn_tsum_of_summable_norm`
   gives holomorphy of `Z(f_L, f_R)` on `U` (`differentiableOn_poincareDirectZ_comp`). Composing
   with `β ↦ β⁻¹` yields holomorphy of the crossing defect `H(f_L, f_R)` on `U`.
4. **Two 1D analytic continuations.** Writing `K(z, w) = H(z - i w, z + i w)` on `|Im w| < Re z`:
   - First, at fixed real `y > 0`, `w ↦ K(y, w)` is holomorphic on `{|Im w| < y}` and vanishes on
     `ℝ`, hence vanishes on `{|Im w| < y}` by `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`
     (already giving all real `β_L, β_R > 0` at `y = (β_L + β_R)/2`, `w = i (β_L - β_R)/2`).
   - Second, at fixed `w : ℂ`, `z ↦ K(z, w)` is holomorphic on `{|Im w| < Re z}` and vanishes on
     `{y : ℝ | |Im w| < y}`, hence vanishes on all of `{|Im w| < Re z}`, giving all complex
     `β_L, β_R` with `0 < Re β_L, Re β_R`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology ModularGroup
open scoped Real BigOperators MatrixGroups UpperHalfPlane

namespace FormalResearch.ModularBootstrap.Poincare

open FormalResearch.ModularBootstrap.Spin

/-! ## Section 1: Complex thermal crossing kernel `spinThermalXC` and real specialization -/

/-- Complex-temperature extension of the two-variable thermal crossing kernel `Spin.spinThermalX`
(`isl:F1`(3), `int:poinc`(2), `POINCARE_LAYER_DESIGN.md` §1):
`X_{β_L, β_R}(z_L, z_R) = exp(-2π(β_L z_L + β_R z_R)) - β_L⁻¹/² β_R⁻¹/² exp(-2π(z_L/β_L + z_R/β_R))`.
The branch `β_L ^ (-(1/2 : ℂ)) * β_R ^ (-(1/2 : ℂ))` is holomorphic on `{Re β_L > 0} × {Re β_R > 0}`
and agrees with `(β_L * β_R)⁻¹/²` on `ℝ_{>0}²` (`spinThermalXC_ofReal`). -/
noncomputable def spinThermalXC (βL βR zL zR : ℂ) : ℂ :=
  cexp (-(2 * π) * (βL * zL + βR * zR)) -
    βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ)) *
      cexp (-(2 * π) * (zL / βL + zR / βR))

/-- Agreement of `spinThermalXC` with `Spin.spinThermalX` on real positive temperatures
`β_L, β_R > 0` and real chiral weights `t_L, t_R : ℝ`. -/
theorem spinThermalXC_ofReal {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) (tL tR : ℝ) :
    spinThermalXC (βL : ℂ) (βR : ℂ) (tL : ℂ) (tR : ℂ) =
      ((Spin.spinThermalX βL βR tL tR : ℝ) : ℂ) := by
  unfold spinThermalXC Spin.spinThermalX
  have hcL : (βL : ℂ) ^ (-(1 / 2 : ℂ)) = ((βL ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hL.le]
  have hcR : (βR : ℂ) ^ (-(1 / 2 : ℂ)) = ((βR ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hR.le]
  have hmul : (βL : ℂ) ^ (-(1 / 2 : ℂ)) * (βR : ℂ) ^ (-(1 / 2 : ℂ)) =
      (((βL * βR) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hcL, hcR, ← Complex.ofReal_mul, ← Real.mul_rpow hL.le hR.le]
  rw [hmul]
  have h1 : (-(2 * (π : ℂ)) * ((βL : ℂ) * (tL : ℂ) + (βR : ℂ) * (tR : ℂ))) =
      (((-2 * π * (βL * tL + βR * tR) : ℝ)) : ℂ) := by push_cast; ring
  have h2 : (-(2 * (π : ℂ)) * ((tL : ℂ) / (βL : ℂ) + (tR : ℂ) / (βR : ℂ))) =
      (((-2 * π * (tL / βL + tR / βR) : ℝ)) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  push_cast
  ring

/-! ## Section 2: Joint-Laplace spectral transform and absolute convergence on `Re β_i > 0` -/

/-- Chiral joint-Laplace weight `exp(-2π(β_L t_L + β_R t_R))` with `t_L = (E + J)/2`,
`t_R = (E - J)/2`. -/
noncomputable def jointLaplaceWeight (βL βR : ℂ) (E : ℝ) (J : ℤ) : ℂ :=
  cexp (-(2 * π) * (βL * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) + βR * (((E - (J : ℝ)) / 2 : ℝ) : ℂ)))

/-- Single-spin spectral joint-Laplace integral
`I_J(β_L, β_R) = ∫_{|J|}^∞ exp(-2π(β_L t_L + β_R t_R)) rhoAB A B s m E J dE`. -/
noncomputable def poincareSpectralRow (A B : ℂ) (s : ℝ) (m : ℤ) (J : ℤ) (βL βR : ℂ) : ℂ :=
  ∫ E in Ioi |(J : ℝ)|, jointLaplaceWeight βL βR E J * rhoAB A B s m E J

/-- Total spectral joint-Laplace transform
`Z_spec(β_L, β_R) = ∑_{J ∈ ℤ} ∫_{|J|}^∞ exp(-2π(β_L t_L + β_R t_R)) rhoAB A B s m E J dE`. -/
noncomputable def poincareSpectralZ (A B : ℂ) (s : ℝ) (m : ℤ) (βL βR : ℂ) : ℂ :=
  ∑' J : ℤ, poincareSpectralRow A B s m J βL βR

/-- Total direct joint-Laplace partition function
`Z(β_L, β_R) = (exp(-2π(β_L A + β_R B)) - exp(-2π(β_L(A+s) + β_R(B+s)))) + Z_spec(β_L, β_R)`. -/
noncomputable def poincareDirectZ (A B : ℂ) (s : ℝ) (m : ℤ) (βL βR : ℂ) : ℂ :=
  (cexp (-(2 * π) * (βL * A + βR * B)) - cexp (-(2 * π) * (βL * (A + s) + βR * (B + s)))) +
    poincareSpectralZ A B s m βL βR

/-- Crossing defect `H(β_L, β_R) = Z(β_L, β_R) - β_L⁻¹/² β_R⁻¹/² Z(β_L⁻¹, β_R⁻¹)`. -/
noncomputable def poincareCrossingDefect (A B : ℂ) (s : ℝ) (m : ℤ) (βL βR : ℂ) : ℂ :=
  poincareDirectZ A B s m βL βR -
    βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ)) * poincareDirectZ A B s m βL⁻¹ βR⁻¹

/-- Elementary real-part positivity of the complex inverse: `0 < z.re → 0 < z⁻¹.re`. -/
lemma inv_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  rw [Complex.inv_re]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

/-- Norm bound on `jointLaplaceWeight` whenever `δ ≤ Re β_L, Re β_R` and `|J| ≤ E`:
`‖jointLaplaceWeight β_L β_R E J‖ ≤ exp(-2π δ E)`. -/
lemma norm_jointLaplaceWeight_le {βL βR : ℂ} {δ E : ℝ} {J : ℤ}
    (hL : δ ≤ βL.re) (hR : δ ≤ βR.re) (hE : |(J : ℝ)| ≤ E) :
    ‖jointLaplaceWeight βL βR E J‖ ≤ Real.exp (-(2 * π * δ) * E) := by
  unfold jointLaplaceWeight
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-(2 * π) * (βL * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) +
      βR * (((E - (J : ℝ)) / 2 : ℝ) : ℂ))).re =
      -(2 * π) * (βL.re * ((E + (J : ℝ)) / 2) + βR.re * ((E - (J : ℝ)) / 2)) := by
    simp [mul_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]
  have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [neg_le_abs (J : ℝ)]
  have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [le_abs_self (J : ℝ)]
  have hcomb : δ * E ≤ βL.re * ((E + (J : ℝ)) / 2) + βR.re * ((E - (J : ℝ)) / 2) := by
    have h1 : δ * ((E + (J : ℝ)) / 2) ≤ βL.re * ((E + (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right hL htL
    have h2 : δ * ((E - (J : ℝ)) / 2) ≤ βR.re * ((E - (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right hR htR
    linarith
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  nlinarith

/-- Measurability of `E ↦ jointLaplaceWeight βL βR E J * rhoAB A B s m E J` on `(|J|, ∞)`. -/
lemma aestronglyMeasurable_jointLaplace_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m J : ℤ)
    (βL βR : ℂ) :
    AEStronglyMeasurable (fun E : ℝ => jointLaplaceWeight βL βR E J * rhoAB A B s m E J)
      (volume.restrict (Ioi |(J : ℝ)|)) := by
  have hcont : Continuous fun E : ℝ => jointLaplaceWeight βL βR E J := by
    unfold jointLaplaceWeight
    fun_prop
  exact hcont.aestronglyMeasurable.mul (aestronglyMeasurable_rhoAB A B hs m J)

/-- **Absolute convergence of the `E`-integral** in the direct joint-Laplace transform on
`{Re β_L > 0} × {Re β_R > 0}` (`isl:F1`(3), `int:poinc`(2)). -/
theorem integrableOn_jointLaplace_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m J : ℤ)
    {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    IntegrableOn (fun E : ℝ => jointLaplaceWeight βL βR E J * rhoAB A B s m E J) (Ioi |(J : ℝ)|) := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  set δ : ℝ := min βL.re βR.re
  have hδ : 0 < δ := lt_min hL hR
  have hbase := (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs
    (by positivity : 0 < 2 * π * δ) m J).1
  refine hbase.mono' (aestronglyMeasurable_jointLaplace_rhoAB A B hs m J βL βR) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_jointLaplaceWeight_le (min_le_left _ _) (min_le_right _ _) (mem_Ioi.mp hE).le)
    (norm_nonneg _)

/-- Uniform row majorant on `{δ ≤ Re β_L} × {δ ≤ Re β_R}` (`POINCARE_LAYER_DESIGN.md` §3a):
`‖poincareSpectralRow A B s m J β_L β_R‖ ≤ ∫ E in Ioi |J|, exp(-2π δ E) ‖rhoAB A B s m E J‖`. -/
lemma norm_poincareSpectralRow_le_integral (A B : ℂ) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (m J : ℤ) {βL βR : ℂ} (hL : δ ≤ βL.re) (hR : δ ≤ βR.re) :
    ‖poincareSpectralRow A B s m J βL βR‖ ≤
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * δ) * E) * ‖rhoAB A B s m E J‖ := by
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  have hint_w : IntegrableOn (fun E : ℝ => jointLaplaceWeight βL βR E J * rhoAB A B s m E J)
      (Ioi |(J : ℝ)|) :=
    integrableOn_jointLaplace_rhoAB A B hs m J (hδ.trans_le hL) (hδ.trans_le hR)
  have hint_dom := (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs
    (by positivity : 0 < 2 * π * δ) m J).1
  unfold poincareSpectralRow
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on hint_w.norm hint_dom measurableSet_Ioi fun E hE => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_jointLaplaceWeight_le hL hR (mem_Ioi.mp hE).le) (norm_nonneg _)

/-- **Absolute convergence of the `J`-sum** in `poincareSpectralZ` on `{Re β_L > 0} × {Re β_R > 0}`. -/
theorem summable_norm_poincareSpectralRow (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    Summable fun J : ℤ => ‖poincareSpectralRow A B s m J βL βR‖ := by
  set δ : ℝ := min βL.re βR.re
  have hδ : 0 < δ := lt_min hL hR
  have hbase := summable_integral_exp_mul_norm_rhoAB A B hs (by positivity : 0 < 2 * π * δ) m
  exact hbase.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun J => norm_poincareSpectralRow_le_integral A B hs hδ m J (min_le_left _ _) (min_le_right _ _))

/-- Pointwise decomposition of `spinThermalXC βL βR tL tR * rhoAB` into direct and inverted
`jointLaplaceWeight` terms. -/
private lemma spinThermalXC_mul_eq (βL βR : ℂ) (E : ℝ) (J : ℤ) (v : ℂ) :
    spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) * v =
      jointLaplaceWeight βL βR E J * v -
        (βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ))) * (jointLaplaceWeight βL⁻¹ βR⁻¹ E J * v) := by
  unfold spinThermalXC jointLaplaceWeight
  have hdiv :
      (((E + (J : ℝ)) / 2 : ℝ) : ℂ) / βL + (((E - (J : ℝ)) / 2 : ℝ) : ℂ) / βR =
        βL⁻¹ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) + βR⁻¹ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ) := by
    simp only [div_eq_mul_inv, mul_comm]
  rw [hdiv]
  ring

/-- **Absolute convergence of the `E`-integral** for the full crossing kernel `spinThermalXC`
on `{Re β_L > 0} × {Re β_R > 0}` (`isl:F1`(3), `int:poinc`(2)). -/
theorem integrableOn_spinThermalXC_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m J : ℤ)
    {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    IntegrableOn
      (fun E : ℝ =>
        spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB A B s m E J)
      (Ioi |(J : ℝ)|) := by
  have h1 := integrableOn_jointLaplace_rhoAB A B hs m J hL hR
  have h2 := (integrableOn_jointLaplace_rhoAB A B hs m J
    (inv_re_pos_of_re_pos hL) (inv_re_pos_of_re_pos hR)).const_mul
    (βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ)))
  exact (h1.sub h2).congr (Filter.Eventually.of_forall fun E => (spinThermalXC_mul_eq βL βR E J _).symm)

/-- Quantitative row bound on `∫_{|J|}^∞ ‖X_{β_L, β_R} · ρ‖ dE` in terms of P4's exponential
majorants at rates `2π min(Re β_L, Re β_R)` and `2π min(Re β_L⁻¹, Re β_R⁻¹)` (enables uniform-in-`s`
Fubini bounds in P6a/P6b/P6c). -/
theorem integral_norm_spinThermalXC_rhoAB_le (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m J : ℤ)
    {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    ∫ E in Ioi |(J : ℝ)|,
        ‖spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB A B s m E J‖ ≤
      (∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * min βL.re βR.re) * E) * ‖rhoAB A B s m E J‖) +
        ‖βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ))‖ *
          (∫ E in Ioi |(J : ℝ)|,
            Real.exp (-(2 * π * min βL⁻¹.re βR⁻¹.re) * E) * ‖rhoAB A B s m E J‖) := by
  set δ1 : ℝ := min βL.re βR.re
  set δ2 : ℝ := min βL⁻¹.re βR⁻¹.re
  set c : ℝ := ‖βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ))‖
  have hδ1 : 0 < δ1 := lt_min hL hR
  have hδ2 : 0 < δ2 := lt_min (inv_re_pos_of_re_pos hL) (inv_re_pos_of_re_pos hR)
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  have hint1 := (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs
    (by positivity : 0 < 2 * π * δ1) m J).1
  have hint2 := (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs
    (by positivity : 0 < 2 * π * δ2) m J).1
  have hint_lhs := (integrableOn_spinThermalXC_rhoAB A B hs m J hL hR).norm
  have hdom : ∀ E ∈ Ioi |(J : ℝ)|,
      ‖spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB A B s m E J‖ ≤
        Real.exp (-(2 * π * δ1) * E) * ‖rhoAB A B s m E J‖ +
          c * (Real.exp (-(2 * π * δ2) * E) * ‖rhoAB A B s m E J‖) := by
    intro E hE
    rw [spinThermalXC_mul_eq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_jointLaplaceWeight_le (min_le_left _ _) (min_le_right _ _) (mem_Ioi.mp hE).le)
        (norm_nonneg _)
    · rw [norm_mul, norm_mul (jointLaplaceWeight βL⁻¹ βR⁻¹ E J)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (norm_jointLaplaceWeight_le (min_le_left βL⁻¹.re βR⁻¹.re) (min_le_right βL⁻¹.re βR⁻¹.re)
            (mem_Ioi.mp hE).le)
          (norm_nonneg (rhoAB A B s m E J)))
        (norm_nonneg (βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ))))
  calc ∫ E in Ioi |(J : ℝ)|,
        ‖spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB A B s m E J‖
      ≤ ∫ E in Ioi |(J : ℝ)|,
          (Real.exp (-(2 * π * δ1) * E) * ‖rhoAB A B s m E J‖ +
            c * (Real.exp (-(2 * π * δ2) * E) * ‖rhoAB A B s m E J‖)) :=
        setIntegral_mono_on hint_lhs (hint1.add (hint2.const_mul c)) measurableSet_Ioi hdom
    _ = (∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * δ1) * E) * ‖rhoAB A B s m E J‖) +
          c * (∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * δ2) * E) * ‖rhoAB A B s m E J‖) := by
        rw [integral_add hint1 (hint2.const_mul c), integral_const_mul]

/-- **Full absolute convergence** (`∑_J ∫_{|J|}^∞ ‖X_{β_L, β_R} · ρ‖ dE < ∞`) of the joint-Laplace
crossing sum on `{Re β_L > 0} × {Re β_R > 0}` (`isl:F1`(3), `int:poinc`(2)). -/
theorem summable_integral_norm_spinThermalXC_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB A B s m E J‖ := by
  have hδ1 : 0 < min βL.re βR.re := lt_min hL hR
  have hδ2 : 0 < min βL⁻¹.re βR⁻¹.re := lt_min (inv_re_pos_of_re_pos hL) (inv_re_pos_of_re_pos hR)
  have hs1 := summable_integral_exp_mul_norm_rhoAB A B hs
    (by positivity : 0 < 2 * π * min βL.re βR.re) m
  have hs2 := (summable_integral_exp_mul_norm_rhoAB A B hs
    (by positivity : 0 < 2 * π * min βL⁻¹.re βR⁻¹.re) m).mul_left
    ‖βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ))‖
  exact (hs1.add hs2).of_nonneg_of_le
    (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)
    (fun J => integral_norm_spinThermalXC_rhoAB_le A B hs m J hL hR)

/-- Absolute summability over `J : ℤ` of the crossing row integrals on `{Re β_L > 0} × {Re β_R > 0}`. -/
theorem summable_norm_integral_spinThermalXC_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    Summable fun J : ℤ =>
      ‖∫ E in Ioi |(J : ℝ)|,
        spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB A B s m E J‖ :=
  (summable_integral_norm_spinThermalXC_rhoAB A B hs m hL hR).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)

/-- Algebraic identification of `poincareCrossingDefect A B s m β_L β_R` with the sum of the seed
crossing difference and the spectral `spinThermalXC` series on `{Re β_L > 0} × {Re β_R > 0}`. -/
theorem poincareCrossingDefect_eq_add_tsum_spinThermalXC (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    poincareCrossingDefect A B s m βL βR =
      (spinThermalXC βL βR A B - spinThermalXC βL βR (A + s) (B + s)) +
        ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
            rhoAB A B s m E J := by
  have hsum1 : Summable fun J : ℤ => poincareSpectralRow A B s m J βL βR :=
    (summable_norm_poincareSpectralRow A B hs m hL hR).of_norm
  have hsum2 : Summable fun J : ℤ => poincareSpectralRow A B s m J βL⁻¹ βR⁻¹ :=
    (summable_norm_poincareSpectralRow A B hs m
      (inv_re_pos_of_re_pos hL) (inv_re_pos_of_re_pos hR)).of_norm
  set c : ℂ := βL ^ (-(1 / 2 : ℂ)) * βR ^ (-(1 / 2 : ℂ))
  have hspec :
      poincareSpectralZ A B s m βL βR - c * poincareSpectralZ A B s m βL⁻¹ βR⁻¹ =
        ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
            rhoAB A B s m E J := by
    unfold poincareSpectralZ
    rw [← tsum_mul_left, ← hsum1.tsum_sub (hsum2.mul_left c)]
    refine tsum_congr fun J => ?_
    unfold poincareSpectralRow
    have hint1 := integrableOn_jointLaplace_rhoAB A B hs m J hL hR
    have hint2 := (integrableOn_jointLaplace_rhoAB A B hs m J
      (inv_re_pos_of_re_pos hL) (inv_re_pos_of_re_pos hR)).const_mul c
    rw [← integral_const_mul, ← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    exact (spinThermalXC_mul_eq βL βR E J _).symm
  have hseed :
      (cexp (-(2 * π) * (βL * A + βR * B)) - cexp (-(2 * π) * (βL * (A + s) + βR * (B + s)))) -
          c * (cexp (-(2 * π) * (βL⁻¹ * A + βR⁻¹ * B)) -
            cexp (-(2 * π) * (βL⁻¹ * (A + s) + βR⁻¹ * (B + s)))) =
        spinThermalXC βL βR A B - spinThermalXC βL βR (A + s) (B + s) := by
    unfold spinThermalXC
    have hAB : A / βL + B / βR = βL⁻¹ * A + βR⁻¹ * B := by simp only [div_eq_mul_inv, mul_comm]
    have hABs : (A + s) / βL + (B + s) / βR = βL⁻¹ * (A + s) + βR⁻¹ * (B + s) := by
      simp only [div_eq_mul_inv, mul_comm]
    rw [hAB, hABs]
    simp only [c]
    ring
  unfold poincareCrossingDefect poincareDirectZ
  calc ((cexp (-(2 * π) * (βL * A + βR * B)) - cexp (-(2 * π) * (βL * (A + s) + βR * (B + s)))) +
          poincareSpectralZ A B s m βL βR) -
        c * ((cexp (-(2 * π) * (βL⁻¹ * A + βR⁻¹ * B)) -
            cexp (-(2 * π) * (βL⁻¹ * (A + s) + βR⁻¹ * (B + s)))) +
          poincareSpectralZ A B s m βL⁻¹ βR⁻¹)
      = ((cexp (-(2 * π) * (βL * A + βR * B)) - cexp (-(2 * π) * (βL * (A + s) + βR * (B + s)))) -
          c * (cexp (-(2 * π) * (βL⁻¹ * A + βR⁻¹ * B)) -
            cexp (-(2 * π) * (βL⁻¹ * (A + s) + βR⁻¹ * (B + s))))) +
        (poincareSpectralZ A B s m βL βR - c * poincareSpectralZ A B s m βL⁻¹ βR⁻¹) := by ring
    _ = _ := by rw [hseed, hspec]

/-! ## Section 3: Physical-slice `S`-invariance -/

/-- Coordinates of `ModularGroup.S • τ = -1 / τ` on `ℍ`. -/
private lemma re_S_smul (τ : ℍ) : (ModularGroup.S • τ).re = -τ.re / (τ.re ^ 2 + τ.im ^ 2) := by
  rw [UpperHalfPlane.modular_S_smul]
  change ((-(τ : ℂ))⁻¹).re = _
  rw [Complex.inv_re, Complex.neg_re, Complex.normSq_neg, Complex.normSq_apply]
  simp [sq]

private lemma im_S_smul (τ : ℍ) : (ModularGroup.S • τ).im = τ.im / (τ.re ^ 2 + τ.im ^ 2) := by
  rw [UpperHalfPlane.modular_S_smul]
  change ((-(τ : ℂ))⁻¹).im = _
  rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg, Complex.normSq_apply]
  simp [sq]

/-- Action of `ModularGroup.S` on the physical-slice chiral temperatures
`β_L(τ) = y - i x`, `β_R(τ) = y + i x`: `β_L(S • τ) = β_L(τ)⁻¹`, `β_R(S • τ) = β_R(τ)⁻¹`. -/
private lemma betaL_S_smul (τ : ℍ) :
    (((ModularGroup.S • τ).im : ℂ) - ((ModularGroup.S • τ).re : ℂ) * I) =
      (((τ.im : ℂ) - (τ.re : ℂ) * I))⁻¹ := by
  rw [im_S_smul, re_S_smul]
  have hy : 0 < τ.im := τ.im_pos
  have hden_pos : (0 : ℝ) < τ.re ^ 2 + τ.im ^ 2 := by positivity
  have hden : ((τ.re ^ 2 + τ.im ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hp : (τ.im : ℂ) - (τ.re : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hprod : ((τ.im : ℂ) - (τ.re : ℂ) * I) * ((τ.im : ℂ) + (τ.re : ℂ) * I) =
      ((τ.re ^ 2 + τ.im ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc ((τ.im : ℂ) - (τ.re : ℂ) * I) * ((τ.im : ℂ) + (τ.re : ℂ) * I)
        = (τ.im : ℂ) ^ 2 - (τ.re : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  refine eq_inv_of_mul_eq_one_left ?_
  push_cast
  have hnum : ((τ.im : ℂ) / ((τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2) -
      -(τ.re : ℂ) / ((τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2) * I) *
        ((τ.im : ℂ) - (τ.re : ℂ) * I) =
      (((τ.im : ℂ) - (τ.re : ℂ) * I) * ((τ.im : ℂ) + (τ.re : ℂ) * I)) /
        ((τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2) := by ring
  rw [hnum]
  have hprod' : ((τ.im : ℂ) - (τ.re : ℂ) * I) * ((τ.im : ℂ) + (τ.re : ℂ) * I) =
      (τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2 := by simpa using hprod
  rw [hprod', div_self (by simpa using hden)]

private lemma betaR_S_smul (τ : ℍ) :
    (((ModularGroup.S • τ).im : ℂ) + ((ModularGroup.S • τ).re : ℂ) * I) =
      (((τ.im : ℂ) + (τ.re : ℂ) * I))⁻¹ := by
  rw [im_S_smul, re_S_smul]
  have hy : 0 < τ.im := τ.im_pos
  have hden_pos : (0 : ℝ) < τ.re ^ 2 + τ.im ^ 2 := by positivity
  have hden : ((τ.re ^ 2 + τ.im ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hprod : ((τ.im : ℂ) + (τ.re : ℂ) * I) * ((τ.im : ℂ) - (τ.re : ℂ) * I) =
      (τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2 := by
    calc ((τ.im : ℂ) + (τ.re : ℂ) * I) * ((τ.im : ℂ) - (τ.re : ℂ) * I)
        = (τ.im : ℂ) ^ 2 - (τ.re : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  refine eq_inv_of_mul_eq_one_left ?_
  push_cast
  have hnum : ((τ.im : ℂ) / ((τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2) +
      -(τ.re : ℂ) / ((τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2) * I) *
        ((τ.im : ℂ) + (τ.re : ℂ) * I) =
      (((τ.im : ℂ) + (τ.re : ℂ) * I) * ((τ.im : ℂ) - (τ.re : ℂ) * I)) /
        ((τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2) := by ring
  rw [hnum, hprod, div_self (by simpa using hden)]

/-- Identification of `poincareDirectZ` on the physical slice `β_L = y - ix`, `β_R = y + ix`
with `poincareSum (psiAB A B s m) τ / √(Im τ)` (repackaging P4's `elementary_poincare_expansion_beta`). -/
lemma poincareDirectZ_physical_slice {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) (τ : ℍ) :
    poincareDirectZ A B s m ((τ.im : ℂ) - (τ.re : ℂ) * I) ((τ.im : ℂ) + (τ.re : ℂ) * I) =
      poincareSum (psiAB A B s m) τ / ((Real.sqrt τ.im : ℝ) : ℂ) :=
  (elementary_poincare_expansion_beta hm hs τ).symm

/-- **Physical-slice vanishing of the crossing defect** (`isl:F1`(3) proof):
for all `y > 0` and `x : ℝ`, `poincareCrossingDefect A B s m (y - i x) (y + i x) = 0`. -/
theorem poincareCrossingDefect_physical_slice {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    poincareCrossingDefect A B s m ((y : ℂ) - (x : ℂ) * I) ((y : ℂ) + (x : ℂ) * I) = 0 := by
  let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  have hre : τ.re = x := by simp [τ]
  have him : τ.im = y := by simp [τ]
  have hZ := poincareDirectZ_physical_slice hm hs τ
  have hZS := poincareDirectZ_physical_slice hm hs (ModularGroup.S • τ)
  rw [betaL_S_smul, betaR_S_smul] at hZS
  have hSinv : poincareSum (psiAB A B s m) (ModularGroup.S • τ) = poincareSum (psiAB A B s m) τ :=
    poincareSum_psiAB_smul A B s m ModularGroup.S τ
  have hratio : ((Real.sqrt (ModularGroup.S • τ).im : ℝ) : ℂ) / ((Real.sqrt τ.im : ℝ) : ℂ) =
      ((τ.im : ℂ) - (τ.re : ℂ) * I) ^ (-(1 / 2 : ℂ)) *
        ((τ.im : ℂ) + (τ.re : ℂ) * I) ^ (-(1 / 2 : ℂ)) := by
    rw [cpow_neg_half_mul_conj τ.im_pos τ.re, im_S_smul]
    have hsq_pos : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
    have hreal : Real.sqrt (τ.im / (τ.re ^ 2 + τ.im ^ 2)) / Real.sqrt τ.im =
        (Real.sqrt (τ.im ^ 2 + τ.re ^ 2))⁻¹ := by
      rw [Real.sqrt_div τ.im_pos.le, add_comm (τ.re ^ 2) (τ.im ^ 2)]
      field_simp [hsq_pos.ne']
    rw [← Complex.ofReal_div, hreal, Complex.ofReal_inv]
  have hsqS : ((Real.sqrt (ModularGroup.S • τ).im : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (ModularGroup.S • τ).im_pos).ne'
  unfold poincareCrossingDefect
  rw [← hre, ← him, hZ, hZS, hSinv, ← hratio]
  have hcancel :
      (((Real.sqrt (ModularGroup.S • τ).im : ℝ) : ℂ) / ((Real.sqrt τ.im : ℝ) : ℂ)) *
        (poincareSum (psiAB A B s m) τ / ((Real.sqrt (ModularGroup.S • τ).im : ℝ) : ℂ)) =
      poincareSum (psiAB A B s m) τ / ((Real.sqrt τ.im : ℝ) : ℂ) := by
    field_simp [hsqS]
  rw [hcancel, sub_self]

/-! ## Section 4: Holomorphy via local majorants -/

/-- Absorbing a linear factor `E` into half of an exponential decay:
`E * exp(-2π δ E) ≤ (π δ)⁻¹ * exp(-π δ E)` for `δ > 0`, `E : ℝ`. -/
private lemma mul_exp_neg_two_pi_le {δ : ℝ} (hδ : 0 < δ) (E : ℝ) :
    E * Real.exp (-(2 * π * δ) * E) ≤ (π * δ)⁻¹ * Real.exp (-(π * δ) * E) := by
  have hpd : 0 < π * δ := by positivity
  have h1 : π * δ * E ≤ Real.exp (π * δ * E) := by
    linarith [Real.add_one_le_exp (π * δ * E)]
  have h2 : E ≤ (π * δ)⁻¹ * Real.exp (π * δ * E) := by
    rw [← mul_le_mul_iff_right₀ hpd]
    calc π * δ * E ≤ Real.exp (π * δ * E) := h1
      _ = (π * δ) * ((π * δ)⁻¹ * Real.exp (π * δ * E)) := by field_simp
  calc E * Real.exp (-(2 * π * δ) * E)
      ≤ ((π * δ)⁻¹ * Real.exp (π * δ * E)) * Real.exp (-(2 * π * δ) * E) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (π * δ)⁻¹ * (Real.exp (π * δ * E) * Real.exp (-(2 * π * δ) * E)) := by ring
    _ = (π * δ)⁻¹ * Real.exp (-(π * δ) * E) := by
        rw [← Real.exp_add]
        congr 2; ring

/-- Differentiability of a single spin row `ζ ↦ poincareSpectralRow A B s m J (fL ζ) (fR ζ)` on a
ball where `Re fL, Re fR ≥ δ > 0` and `‖fL'‖, ‖fR'‖ ≤ M`
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
private lemma differentiableOn_poincareSpectralRow_ball {A B : ℂ} {s δ M r : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (hM : 0 ≤ M) (m J : ℤ)
    {fL fR fL' fR' : ℂ → ℂ} {ζ₀ : ℂ}
    (hdL : ∀ ζ ∈ Metric.ball ζ₀ r, HasDerivAt fL (fL' ζ) ζ)
    (hdR : ∀ ζ ∈ Metric.ball ζ₀ r, HasDerivAt fR (fR' ζ) ζ)
    (hreL : ∀ ζ ∈ Metric.ball ζ₀ r, δ ≤ (fL ζ).re)
    (hreR : ∀ ζ ∈ Metric.ball ζ₀ r, δ ≤ (fR ζ).re)
    (hbL : ∀ ζ ∈ Metric.ball ζ₀ r, ‖fL' ζ‖ ≤ M)
    (hbR : ∀ ζ ∈ Metric.ball ζ₀ r, ‖fR' ζ‖ ≤ M) :
    DifferentiableOn ℂ (fun ζ => poincareSpectralRow A B s m J (fL ζ) (fR ζ)) (Metric.ball ζ₀ r) := by
  intro ζ₁ hζ₁
  obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = A := ⟨A ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow A 2⟩
  obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = B := ⟨B ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow B 2⟩
  set F : ℂ → ℝ → ℂ := fun ζ E => jointLaplaceWeight (fL ζ) (fR ζ) E J * rhoAB A B s m E J
  set F' : ℂ → ℝ → ℂ := fun ζ E =>
    (-(2 * π) * (fL' ζ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) +
      fR' ζ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ))) * F ζ E
  set bound : ℝ → ℝ := fun E => (2 * M / δ) * (Real.exp (-(π * δ) * E) * ‖rhoAB A B s m E J‖)
  have hmem : Metric.ball ζ₀ r ∈ 𝓝 ζ₁ := Metric.isOpen_ball.mem_nhds hζ₁
  have hF_meas : ∀ᶠ ζ in 𝓝 ζ₁, AEStronglyMeasurable (F ζ) (volume.restrict (Ioi |(J : ℝ)|)) :=
    Filter.Eventually.of_forall fun ζ =>
      aestronglyMeasurable_jointLaplace_rhoAB A B hs m J (fL ζ) (fR ζ)
  have hF_int : Integrable (F ζ₁) (volume.restrict (Ioi |(J : ℝ)|)) :=
    integrableOn_jointLaplace_rhoAB A B hs m J
      (hδ.trans_le (hreL ζ₁ hζ₁)) (hδ.trans_le (hreR ζ₁ hζ₁))
  have hF'_meas : AEStronglyMeasurable (F' ζ₁) (volume.restrict (Ioi |(J : ℝ)|)) := by
    have hcont : Continuous fun E : ℝ =>
        -(2 * π) * (fL' ζ₁ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) +
          fR' ζ₁ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ)) := by fun_prop
    exact hcont.aestronglyMeasurable.mul
      (aestronglyMeasurable_jointLaplace_rhoAB A B hs m J (fL ζ₁) (fR ζ₁))
  have hbound_int : Integrable bound (volume.restrict (Ioi |(J : ℝ)|)) :=
    ((integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs
      (by positivity : 0 < π * δ) m J).1).const_mul (2 * M / δ)
  have h_bound : ∀ᵐ E ∂(volume.restrict (Ioi |(J : ℝ)|)),
      ∀ ζ ∈ Metric.ball ζ₀ r, ‖F' ζ E‖ ≤ bound E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE ζ hζ
    have hEv : |(J : ℝ)| < E := mem_Ioi.mp hE
    have hE0 : 0 ≤ E := (abs_nonneg _).trans hEv.le
    have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [neg_le_abs (J : ℝ)]
    have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [le_abs_self (J : ℝ)]
    have hlin :
        ‖fL' ζ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) + fR' ζ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ)‖ ≤
          M * E := by
      calc ‖fL' ζ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) + fR' ζ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ)‖
          ≤ ‖fL' ζ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ)‖ +
              ‖fR' ζ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖fL' ζ‖ * ((E + (J : ℝ)) / 2) + ‖fR' ζ‖ * ((E - (J : ℝ)) / 2) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg htL, Real.norm_of_nonneg htR]
        _ ≤ M * ((E + (J : ℝ)) / 2) + M * ((E - (J : ℝ)) / 2) :=
            add_le_add (mul_le_mul_of_nonneg_right (hbL ζ hζ) htL)
              (mul_le_mul_of_nonneg_right (hbR ζ hζ) htR)
        _ = M * E := by ring
    have h2pi : ‖(-(2 * (π : ℂ)))‖ = 2 * π := by
      rw [norm_neg, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hW : ‖jointLaplaceWeight (fL ζ) (fR ζ) E J‖ ≤ Real.exp (-(2 * π * δ) * E) :=
      norm_jointLaplaceWeight_le (hreL ζ hζ) (hreR ζ hζ) hEv.le
    have habs := mul_exp_neg_two_pi_le hδ E
    dsimp only [F', F, bound]
    rw [norm_mul, norm_mul, norm_mul, h2pi]
    calc 2 * π *
          ‖fL' ζ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) + fR' ζ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ)‖ *
          (‖jointLaplaceWeight (fL ζ) (fR ζ) E J‖ * ‖rhoAB A B s m E J‖)
        ≤ 2 * π * (M * E) * (Real.exp (-(2 * π * δ) * E) * ‖rhoAB A B s m E J‖) := by
          gcongr
      _ = (2 * π * M) * (E * Real.exp (-(2 * π * δ) * E)) * ‖rhoAB A B s m E J‖ := by ring
      _ ≤ (2 * π * M) * ((π * δ)⁻¹ * Real.exp (-(π * δ) * E)) * ‖rhoAB A B s m E J‖ := by
          gcongr
      _ = (2 * M / δ) * (Real.exp (-(π * δ) * E) * ‖rhoAB A B s m E J‖) := by
          have hpi : π ≠ 0 := Real.pi_ne_zero
          have hδ0 : δ ≠ 0 := hδ.ne'
          field_simp
  have h_diff : ∀ᵐ E ∂(volume.restrict (Ioi |(J : ℝ)|)),
      ∀ ζ ∈ Metric.ball ζ₀ r, HasDerivAt (F · E) (F' ζ E) ζ := by
    refine Filter.Eventually.of_forall fun E ζ hζ => ?_
    have harg : HasDerivAt
        (fun w => -(2 * π) * (fL w * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) +
          fR w * (((E - (J : ℝ)) / 2 : ℝ) : ℂ)))
        (-(2 * π) * (fL' ζ * (((E + (J : ℝ)) / 2 : ℝ) : ℂ) +
          fR' ζ * (((E - (J : ℝ)) / 2 : ℝ) : ℂ))) ζ :=
      (((hdL ζ hζ).mul_const _).add ((hdR ζ hζ).mul_const _)).const_mul _
    have hexp := (harg.cexp).mul_const (rhoAB A B s m E J)
    refine hexp.congr_deriv ?_
    dsimp only [F', F, jointLaplaceWeight]
    ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hmem hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  exact hres.2.differentiableAt.differentiableWithinAt

/-- **Local-majorant holomorphy of `poincareSpectralZ`** (`isl:F1`(3), `POINCARE_LAYER_DESIGN.md`
§3a): for any open set `U ⊆ ℂ` and holomorphic `f_L, f_R : ℂ → ℂ` with `Re f_L > 0, Re f_R > 0`
on `U`, the composite `ζ ↦ poincareSpectralZ A B s m (f_L ζ) (f_R ζ)` is holomorphic on `U`. -/
theorem differentiableOn_poincareSpectralZ_comp (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {U : Set ℂ} (hU : IsOpen U) {fL fR : ℂ → ℂ}
    (hfL : DifferentiableOn ℂ fL U) (hfR : DifferentiableOn ℂ fR U)
    (hL : ∀ ζ ∈ U, 0 < (fL ζ).re) (hR : ∀ ζ ∈ U, 0 < (fR ζ).re) :
    DifferentiableOn ℂ (fun ζ => poincareSpectralZ A B s m (fL ζ) (fR ζ)) U := by
  intro ζ₀ hζ₀
  set δ : ℝ := min ((fL ζ₀).re / 2) ((fR ζ₀).re / 2)
  have hδ : 0 < δ := lt_min (half_pos (hL ζ₀ hζ₀)) (half_pos (hR ζ₀ hζ₀))
  set M : ℝ := max (‖deriv fL ζ₀‖ + 1) (‖deriv fR ζ₀‖ + 1)
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hcontL : ContinuousAt (fun ζ => (fL ζ).re) ζ₀ :=
    Complex.continuous_re.continuousAt.comp (hfL.continuousOn.continuousAt (hU.mem_nhds hζ₀))
  have hcontR : ContinuousAt (fun ζ => (fR ζ).re) ζ₀ :=
    Complex.continuous_re.continuousAt.comp (hfR.continuousOn.continuousAt (hU.mem_nhds hζ₀))
  have hcontdL : ContinuousAt (fun ζ => ‖deriv fL ζ‖) ζ₀ :=
    continuous_norm.continuousAt.comp ((hfL.deriv hU).continuousOn.continuousAt (hU.mem_nhds hζ₀))
  have hcontdR : ContinuousAt (fun ζ => ‖deriv fR ζ‖) ζ₀ :=
    continuous_norm.continuousAt.comp ((hfR.deriv hU).continuousOn.continuousAt (hU.mem_nhds hζ₀))
  have hnhds :
      U ∩ {ζ | δ < (fL ζ).re} ∩ {ζ | δ < (fR ζ).re} ∩
        {ζ | ‖deriv fL ζ‖ < M} ∩ {ζ | ‖deriv fR ζ‖ < M} ∈ 𝓝 ζ₀ := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (hU.mem_nhds hζ₀) ?_) ?_) ?_) ?_
    · exact hcontL.eventually (Ioi_mem_nhds (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hL ζ₀ hζ₀))))
    · exact hcontR.eventually (Ioi_mem_nhds (lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hR ζ₀ hζ₀))))
    · exact hcontdL.eventually (Iio_mem_nhds (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)))
    · exact hcontdR.eventually (Iio_mem_nhds (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hdL : ∀ ζ ∈ Metric.ball ζ₀ r, HasDerivAt fL (deriv fL ζ) ζ := fun ζ hζ =>
    (hfL.differentiableAt (hU.mem_nhds (hball hζ).1.1.1.1)).hasDerivAt
  have hdR : ∀ ζ ∈ Metric.ball ζ₀ r, HasDerivAt fR (deriv fR ζ) ζ := fun ζ hζ =>
    (hfR.differentiableAt (hU.mem_nhds (hball hζ).1.1.1.1)).hasDerivAt
  have hreL : ∀ ζ ∈ Metric.ball ζ₀ r, δ ≤ (fL ζ).re := fun ζ hζ => (hball hζ).1.1.1.2.le
  have hreR : ∀ ζ ∈ Metric.ball ζ₀ r, δ ≤ (fR ζ).re := fun ζ hζ => (hball hζ).1.1.2.le
  have hbL : ∀ ζ ∈ Metric.ball ζ₀ r, ‖deriv fL ζ‖ ≤ M := fun ζ hζ => (hball hζ).1.2.le
  have hbR : ∀ ζ ∈ Metric.ball ζ₀ r, ‖deriv fR ζ‖ ≤ M := fun ζ hζ => (hball hζ).2.le
  have hrow_diff : ∀ J : ℤ,
      DifferentiableOn ℂ (fun ζ => poincareSpectralRow A B s m J (fL ζ) (fR ζ))
        (Metric.ball ζ₀ r) :=
    fun J => differentiableOn_poincareSpectralRow_ball hs hδ hM m J hdL hdR hreL hreR hbL hbR
  have hball_diff : DifferentiableOn ℂ (fun ζ => poincareSpectralZ A B s m (fL ζ) (fR ζ))
      (Metric.ball ζ₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_integral_exp_mul_norm_rhoAB A B hs (by positivity : 0 < 2 * π * δ) m)
      hrow_diff Metric.isOpen_ball
      (fun J ζ hζ => norm_poincareSpectralRow_le_integral A B hs hδ m J (hreL ζ hζ) (hreR ζ hζ))
  exact (hball_diff.differentiableAt (Metric.ball_mem_nhds ζ₀ hr)).differentiableWithinAt

/-- Holomorphy of the total direct partition function `ζ ↦ poincareDirectZ A B s m (f_L ζ) (f_R ζ)`
on any open set `U ⊆ ℂ` where `f_L, f_R` are holomorphic with positive real parts. -/
theorem differentiableOn_poincareDirectZ_comp (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {U : Set ℂ} (hU : IsOpen U) {fL fR : ℂ → ℂ}
    (hfL : DifferentiableOn ℂ fL U) (hfR : DifferentiableOn ℂ fR U)
    (hL : ∀ ζ ∈ U, 0 < (fL ζ).re) (hR : ∀ ζ ∈ U, 0 < (fR ζ).re) :
    DifferentiableOn ℂ (fun ζ => poincareDirectZ A B s m (fL ζ) (fR ζ)) U := by
  unfold poincareDirectZ
  have hseed1 : DifferentiableOn ℂ (fun ζ => cexp (-(2 * π) * (fL ζ * A + fR ζ * B))) U :=
    ((((hfL.mul_const A).add (hfR.mul_const B)).const_mul (-(2 * π)))).cexp
  have hseed2 :
      DifferentiableOn ℂ (fun ζ => cexp (-(2 * π) * (fL ζ * (A + s) + fR ζ * (B + s)))) U :=
    ((((hfL.mul_const (A + s)).add (hfR.mul_const (B + s))).const_mul (-(2 * π)))).cexp
  exact (hseed1.sub hseed2).add (differentiableOn_poincareSpectralZ_comp A B hs m hU hfL hfR hL hR)

/-- Holomorphy of the crossing defect `ζ ↦ poincareCrossingDefect A B s m (f_L ζ) (f_R ζ)` on any
open set `U ⊆ ℂ` where `f_L, f_R` are holomorphic with positive real parts (composing the direct
holomorphy with `β ↦ β⁻¹` and the principal branch `β ↦ β⁻¹/²` on `Re β > 0`). -/
theorem differentiableOn_poincareCrossingDefect_comp (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {U : Set ℂ} (hU : IsOpen U) {fL fR : ℂ → ℂ}
    (hfL : DifferentiableOn ℂ fL U) (hfR : DifferentiableOn ℂ fR U)
    (hL : ∀ ζ ∈ U, 0 < (fL ζ).re) (hR : ∀ ζ ∈ U, 0 < (fR ζ).re) :
    DifferentiableOn ℂ (fun ζ => poincareCrossingDefect A B s m (fL ζ) (fR ζ)) U := by
  have hneL : ∀ ζ ∈ U, fL ζ ≠ 0 := fun ζ hζ h0 => by have := hL ζ hζ; rw [h0] at this; simp at this
  have hneR : ∀ ζ ∈ U, fR ζ ≠ 0 := fun ζ hζ h0 => by have := hR ζ hζ; rw [h0] at this; simp at this
  have hfL_inv : DifferentiableOn ℂ (fun ζ => (fL ζ)⁻¹) U := hfL.inv hneL
  have hfR_inv : DifferentiableOn ℂ (fun ζ => (fR ζ)⁻¹) U := hfR.inv hneR
  have hL_inv : ∀ ζ ∈ U, 0 < ((fL ζ)⁻¹).re := fun ζ hζ => inv_re_pos_of_re_pos (hL ζ hζ)
  have hR_inv : ∀ ζ ∈ U, 0 < ((fR ζ)⁻¹).re := fun ζ hζ => inv_re_pos_of_re_pos (hR ζ hζ)
  have hdir := differentiableOn_poincareDirectZ_comp A B hs m hU hfL hfR hL hR
  have hcross := differentiableOn_poincareDirectZ_comp A B hs m hU hfL_inv hfR_inv hL_inv hR_inv
  have hcpowL : DifferentiableOn ℂ (fun ζ => (fL ζ) ^ (-(1 / 2 : ℂ))) U := fun ζ hζ =>
    (hfL ζ hζ).cpow (differentiableWithinAt_const _) (Complex.mem_slitPlane_iff.mpr (Or.inl (hL ζ hζ)))
  have hcpowR : DifferentiableOn ℂ (fun ζ => (fR ζ) ^ (-(1 / 2 : ℂ))) U := fun ζ hζ =>
    (hfR ζ hζ).cpow (differentiableWithinAt_const _) (Complex.mem_slitPlane_iff.mpr (Or.inl (hR ζ hζ)))
  unfold poincareCrossingDefect
  exact hdir.sub ((hcpowL.mul hcpowR).mul hcross)

/-! ## Section 5: Two 1D analytic continuations and headline crossing theorems -/

/-- First 1D analytic continuation (in `w` at fixed real `y > 0`):
on the horizontal strip `{w : ℂ | |w.im| < y}`, `K(y, w) = H(y - i w, y + i w) = 0`.
Evaluating at `w = i (β_L - β_R) / 2` already covers all real temperatures `β_L, β_R > 0`. -/
theorem poincareCrossingDefect_strip_real_z {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : |w.im| < y) :
    poincareCrossingDefect A B s m ((y : ℂ) - I * w) ((y : ℂ) + I * w) = 0 := by
  set S : Set ℂ := {ζ : ℂ | |ζ.im| < y}
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    have hu' : |u.im| < y := hu
    have hv' : |v.im| < y := hv
    change |(a • u + b • v).im| < y
    have him : (a • u + b • v).im = a * u.im + b * v.im := by
      simp [Complex.real_smul]
    rw [him]
    calc |a * u.im + b * v.im|
        ≤ |a * u.im| + |b * v.im| := abs_add_le _ _
      _ = a * |u.im| + b * |v.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * y + b * y := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hv'
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · have ha1 : a = 1 := by linarith
              subst ha1; simpa using hu'
            · exact add_lt_add (mul_lt_mul_of_pos_left hu' ha') (mul_lt_mul_of_pos_left hv' hb')
      _ = y := by rw [← add_mul, hab, one_mul]
  have hL : ∀ ζ ∈ S, 0 < ((y : ℂ) - I * ζ).re := fun ζ hζ => by
    have hζ' : |ζ.im| < y := hζ
    have hre : ((y : ℂ) - I * ζ).re = y + ζ.im := by simp
    rw [hre]
    linarith [(abs_lt.mp hζ').1]
  have hR : ∀ ζ ∈ S, 0 < ((y : ℂ) + I * ζ).re := fun ζ hζ => by
    have hζ' : |ζ.im| < y := hζ
    have hre : ((y : ℂ) + I * ζ).re = y - ζ.im := by simp [sub_eq_add_neg]
    rw [hre]
    linarith [(abs_lt.mp hζ').2]
  have hfL : DifferentiableOn ℂ (fun ζ : ℂ => (y : ℂ) - I * ζ) S :=
    (differentiable_const _ |>.sub (differentiable_const _ |>.mul differentiable_id)).differentiableOn
  have hfR : DifferentiableOn ℂ (fun ζ : ℂ => (y : ℂ) + I * ζ) S :=
    (differentiable_const _ |>.add (differentiable_const _ |>.mul differentiable_id)).differentiableOn
  have hdiff : DifferentiableOn ℂ
      (fun ζ : ℂ => poincareCrossingDefect A B s m ((y : ℂ) - I * ζ) ((y : ℂ) + I * ζ)) S :=
    differentiableOn_poincareCrossingDefect_comp A B hs m hS_open hfL hfR hL hR
  have h0S : (0 : ℂ) ∈ S := by simp [S, hy]
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ),
      poincareCrossingDefect A B s m ((y : ℂ) - I * ζ) ((y : ℂ) + I * ζ) = 0 := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((r / 2 : ℝ) : ℂ), hrU ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · have hmul : I * ((r / 2 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) * I := mul_comm _ _
      rw [hmul]
      exact poincareCrossingDefect_physical_slice hm hs hy (r / 2)
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith
  exact (hdiff.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hS_conv.isPreconnected h0S hfreq hw

/-- Second 1D analytic continuation (in `z` at fixed `w : ℂ`):
on the shifted right half-plane `{z : ℂ | |w.im| < z.re}`, `K(z, w) = H(z - i w, z + i w) = 0`. -/
theorem poincareCrossingDefect_halfSpace_z {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) {z w : ℂ} (hzw : |w.im| < z.re) :
    poincareCrossingDefect A B s m (z - I * w) (z + I * w) = 0 := by
  set H : Set ℂ := {ζ : ℂ | |w.im| < ζ.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conv : Convex ℝ H := convex_halfSpace_re_gt |w.im|
  have hL : ∀ ζ ∈ H, 0 < (ζ - I * w).re := fun ζ hζ => by
    have hre : (ζ - I * w).re = ζ.re + w.im := by simp
    rw [hre]
    linarith [neg_le_abs w.im, (show |w.im| < ζ.re from hζ)]
  have hR : ∀ ζ ∈ H, 0 < (ζ + I * w).re := fun ζ hζ => by
    have hre : (ζ + I * w).re = ζ.re - w.im := by simp [sub_eq_add_neg]
    rw [hre]
    linarith [le_abs_self w.im, (show |w.im| < ζ.re from hζ)]
  have hfL : DifferentiableOn ℂ (fun ζ : ℂ => ζ - I * w) H :=
    (differentiable_id.sub (differentiable_const _)).differentiableOn
  have hfR : DifferentiableOn ℂ (fun ζ : ℂ => ζ + I * w) H :=
    (differentiable_id.add (differentiable_const _)).differentiableOn
  have hdiff : DifferentiableOn ℂ
      (fun ζ : ℂ => poincareCrossingDefect A B s m (ζ - I * w) (ζ + I * w)) H :=
    differentiableOn_poincareCrossingDefect_comp A B hs m hH_open hfL hfR hL hR
  set y₀ : ℝ := |w.im| + 1
  have hz₀H : (y₀ : ℂ) ∈ H := by simp [H, y₀]
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (y₀ : ℂ),
      poincareCrossingDefect A B s m (ζ - I * w) (ζ + I * w) = 0 := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((y₀ + r / 2 : ℝ) : ℂ), hrU ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq,
        show ((y₀ + r / 2 : ℝ) : ℂ) - (y₀ : ℂ) = ((r / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · have hy_pos : 0 < y₀ + r / 2 := by positivity
      have hw_lt : |w.im| < y₀ + r / 2 := by linarith
      exact poincareCrossingDefect_strip_real_z hm hs hy_pos hw_lt
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      linarith
  exact (hdiff.analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hH_conv.isPreconnected hz₀H hfreq hzw

/-- **Vanishing of the crossing defect on the full right-half-plane product**
`{Re β_L > 0} × {Re β_R > 0}` (`isl:F1`(3), `int:poinc`(2)). -/
theorem poincareCrossingDefect_eq_zero {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    poincareCrossingDefect A B s m βL βR = 0 := by
  set z : ℂ := (βL + βR) / 2
  set w : ℂ := I * (βL - βR) / 2
  have hsub : z - I * w = βL := by
    dsimp only [z, w]
    linear_combination -((βL - βR) / 2) * Complex.I_sq
  have hadd : z + I * w = βR := by
    dsimp only [z, w]
    linear_combination ((βL - βR) / 2) * Complex.I_sq
  have hzw : |w.im| < z.re := by
    have hzre : z.re = (βL.re + βR.re) / 2 := by simp [z]
    have hwim : w.im = (βL.re - βR.re) / 2 := by simp [w]
    rw [hzre, hwim, abs_lt]
    constructor <;> linarith
  have h := poincareCrossingDefect_halfSpace_z hm hs hzw
  rwa [hsub, hadd] at h

/-- **`isl:F1`(3), `int:poinc`(2) (Joint-Laplace `S`-crossing on `{Re β_L > 0} × {Re β_R > 0}`,
P5 headline)**: for arbitrary complex `A, B` with integer spin `A - B = m : ℤ`, real common shift
`s ≥ 0`, and all complex `β_L, β_R : ℂ` with `0 < β_L.re` and `0 < β_R.re`,
`∑' J : ℤ, ∫ E in Ioi |J|, spinThermalXC β_L β_R ((E + J)/2) ((E - J)/2) * rhoAB A B s m E J = -(spinThermalXC β_L β_R A B - spinThermalXC β_L β_R (A + s) (B + s))`,
with absolute convergence (`integrableOn_spinThermalXC_rhoAB`,
`summable_integral_norm_spinThermalXC_rhoAB`). -/
theorem elementary_poincare_crossing {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) {βL βR : ℂ} (hL : 0 < βL.re) (hR : 0 < βR.re) :
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB A B s m E J =
      -(spinThermalXC βL βR A B - spinThermalXC βL βR (A + s) (B + s)) := by
  have h0 := poincareCrossingDefect_eq_zero hm hs hL hR
  rw [poincareCrossingDefect_eq_add_tsum_spinThermalXC A B hs m hL hR] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- **Real-temperature specialization of `elementary_poincare_crossing`** (`isl:F1`(3),
`int:poinc`(2)): for arbitrary complex `A, B` with `A - B = m : ℤ`, `s ≥ 0`, and all real
`β_L, β_R > 0`, expressed directly with `Spin.spinThermalX` on the spectral side. -/
theorem elementary_poincare_crossing_real {A B : ℂ} {m : ℤ} (hm : A - B = (m : ℂ))
    {s : ℝ} (hs : 0 ≤ s) {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoAB A B s m E J =
      -(spinThermalXC (βL : ℂ) (βR : ℂ) A B -
        spinThermalXC (βL : ℂ) (βR : ℂ) (A + s) (B + s)) := by
  have h := elementary_poincare_crossing hm hs
    (βL := (βL : ℂ)) (βR := (βR : ℂ)) (by simpa using hL) (by simpa using hR)
  refine Eq.trans ?_ h
  refine tsum_congr fun J => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  rw [spinThermalXC_ofReal hL hR]

/-- Real-temperature integrability of `E ↦ spinThermalX β_L β_R ((E+J)/2) ((E-J)/2) * rhoAB` on
`(|J|, ∞)`. -/
theorem integrableOn_spinThermalX_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m J : ℤ)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    IntegrableOn
      (fun E : ℝ =>
        ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoAB A B s m E J)
      (Ioi |(J : ℝ)|) := by
  have h := integrableOn_spinThermalXC_rhoAB A B hs m J
    (βL := (βL : ℂ)) (βR := (βR : ℂ)) (by simpa using hL) (by simpa using hR)
  refine h.congr_fun (fun E _ => ?_) measurableSet_Ioi
  dsimp only
  rw [spinThermalXC_ofReal hL hR]

/-- Real-temperature full absolute convergence (`∑_J ∫_{|J|}^∞ ‖spinThermalX · ρ‖ dE < ∞`). -/
theorem summable_integral_norm_spinThermalX_rhoAB (A B : ℂ) {s : ℝ} (hs : 0 ≤ s) (m : ℤ)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoAB A B s m E J‖ := by
  have h := summable_integral_norm_spinThermalXC_rhoAB A B hs m
    (βL := (βL : ℂ)) (βR := (βR : ℂ)) (by simpa using hL) (by simpa using hR)
  refine h.congr fun J => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  rw [spinThermalXC_ofReal hL hR]

/-- **Real-temperature, real-parameter specialization of `elementary_poincare_crossing`**
(`int:poinc`(2), consumable directly by P6a / INT-5A and P6c): for real `A, B` with `A - B = m : ℤ`,
`s ≥ 0`, and all real `β_L, β_R > 0`, expressed with `Spin.spinThermalX` on both sides. -/
theorem elementary_poincare_crossing_ofReal {A B : ℝ} {m : ℤ} (hm : A - B = (m : ℝ))
    {s : ℝ} (hs : 0 ≤ s) {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoAB (A : ℂ) (B : ℂ) s m E J =
      -(((Spin.spinThermalX βL βR A B - Spin.spinThermalX βL βR (A + s) (B + s) : ℝ) : ℂ)) := by
  have hmC : (A : ℂ) - (B : ℂ) = (m : ℂ) := by exact_mod_cast hm
  rw [elementary_poincare_crossing_real hmC hs hL hR, spinThermalXC_ofReal hL hR A B,
    ← Complex.ofReal_add, ← Complex.ofReal_add, spinThermalXC_ofReal hL hR (A + s) (B + s),
    Complex.ofReal_sub]

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Poincare.spinThermalXC_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.spinThermalXC_ofReal

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integrableOn_jointLaplace_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integrableOn_jointLaplace_rhoAB

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_norm_poincareSpectralRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.summable_norm_poincareSpectralRow

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integrableOn_spinThermalXC_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integrableOn_spinThermalXC_rhoAB

/-- info: 'FormalResearch.ModularBootstrap.Poincare.integral_norm_spinThermalXC_rhoAB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.integral_norm_spinThermalXC_rhoAB_le

/-- info: 'FormalResearch.ModularBootstrap.Poincare.summable_integral_norm_spinThermalXC_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.summable_integral_norm_spinThermalXC_rhoAB

/-- info: 'FormalResearch.ModularBootstrap.Poincare.poincareCrossingDefect_physical_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.poincareCrossingDefect_physical_slice

/-- info: 'FormalResearch.ModularBootstrap.Poincare.differentiableOn_poincareDirectZ_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.differentiableOn_poincareDirectZ_comp

/-- info: 'FormalResearch.ModularBootstrap.Poincare.differentiableOn_poincareCrossingDefect_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.differentiableOn_poincareCrossingDefect_comp

/-- info: 'FormalResearch.ModularBootstrap.Poincare.poincareCrossingDefect_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.poincareCrossingDefect_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Poincare.elementary_poincare_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.elementary_poincare_crossing

/-- info: 'FormalResearch.ModularBootstrap.Poincare.elementary_poincare_crossing_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.elementary_poincare_crossing_real

/-- info: 'FormalResearch.ModularBootstrap.Poincare.elementary_poincare_crossing_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Poincare.elementary_poincare_crossing_ofReal

end FormalResearch.ModularBootstrap.Poincare
