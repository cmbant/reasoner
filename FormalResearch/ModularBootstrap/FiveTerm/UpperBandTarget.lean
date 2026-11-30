module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDetuning
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Bdry
public import FormalResearch.ModularBootstrap.FiveTerm.OuterBridge

/-!
# The target of the `E4` band clause in closed form (C11 (2), `cts:regI-vdC`; `E4`, clause `chi1 ≤ x`)

`combAmp δ x · Rdel δ x = 2 ‖F_δ(iy)‖ T_{ξ_*}(x)^{-3/2} R_δ(x)` is an explicit function of `y = y(x)` and the modulus of the
arc multiplier `m_δ(e^{-iψ})`:
`combAmp δ x · Rdel δ x = 8 (1 - y²) / (y (1 + y²)² W_slit(y)) · ‖m_δ(e^{-iψ})‖`  (`combAmp_mul_Rdel`),
using `T_{ξ_*}(x) = y(x)²` (`TXi_eq`), `|G_outer(iy)| = W_slit(y)` (`gout_polar`) and `R_δ = q ‖m_δ(e^{-iψ})‖/‖m_δ(iy)‖`.
At `δ = 0` (`‖m_0(e^{-iψ})‖ = 1`) this is the value `2√(2π/(3x)) B_{0,ev}(-a;a)/√(-a)` of the left side of the band clause
(checked numerically at the tip limit `a → 0⁻`, where it gives `L = B_{0,ev}(0;0) = 8·6^{1/6}π^{-5/6}√ξ_*`); the `δ`-dependence of the
band clause is therefore exactly the factor `‖m_δ(e^{-iψ})‖`, which cancels the regulariser modulus of `B_δ`.
-/

@[expose] public section

open Complex Set
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `T_{ξ_*}(x) = y(x)²` for `x > ξ_*`.  Class: proved. -/
lemma TXi_eq {x : ℝ} (hx : xiStar < x) : TXi x = yOfX x ^ 2 := by
  have hξ := xiStar_pos
  have hy := yOfX_mem hx
  have hcx : √2 < Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar]
    have hx0 : 0 < x := by linarith
    exact Real.cosh_lt_cosh.mpr (by
      rw [abs_of_pos (mul_pos Real.pi_pos hξ), abs_of_pos (mul_pos Real.pi_pos hx0)]
      exact mul_lt_mul_of_pos_left hx Real.pi_pos)
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < Real.cosh (π * x) + √2 := by linarith
  have hyy : yOfX x ^ 2 = (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := by
    unfold yOfX
    rw [Real.sq_sqrt (div_nonneg (by linarith) hden.le)]
  rw [hyy]
  unfold TXi blaschkeT
  set A : ℝ := π * (x - xiStar) / 2 with hA
  set B : ℝ := π * (x + xiStar) / 2 with hB
  have e1 : (π : ℂ) * ((x : ℂ) - (xiStar : ℂ)) / 2 = ((A : ℝ) : ℂ) := by rw [hA]; push_cast; ring
  have e2 : (π : ℂ) * ((x : ℂ) + (xiStar : ℂ)) / 2 = ((B : ℝ) : ℂ) := by rw [hB]; push_cast; ring
  rw [e1, e2, ← Complex.ofReal_tanh, ← Complex.ofReal_tanh, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hAB : A + B = π * x := by rw [hA, hB]; ring
  have hBA : A - B = -(π * xiStar) := by rw [hA, hB]; ring
  have hc1 : Real.cosh (π * x) = Real.cosh A * Real.cosh B + Real.sinh A * Real.sinh B := by
    rw [← hAB, Real.cosh_add]
  have hc2 : √2 = Real.cosh A * Real.cosh B - Real.sinh A * Real.sinh B := by
    rw [← cosh_pi_xiStar, ← Real.cosh_neg, ← hBA, Real.cosh_sub]
  have hcA := Real.cosh_pos A
  have hcB := Real.cosh_pos B
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) hden.ne']
  have h1 : Real.cosh (π * x) + √2 = 2 * (Real.cosh A * Real.cosh B) := by linarith only [hc1, hc2]
  have h2 : Real.cosh (π * x) - √2 = 2 * (Real.sinh A * Real.sinh B) := by linarith only [hc1, hc2]
  rw [h1, h2]; ring

/-- **The target of the band clause in closed form.**  For `0 < δ < 1` and `x > ξ_*`, with `y = y(x)`:
`combAmp δ x · Rdel δ x = 8 (1 - y²) / (y (1 + y²)² W_slit(y)) · ‖m_δ(e^{-iψ(x)})‖`.  Class: proved. -/
theorem combAmp_mul_Rdel {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    combAmp δ x * Rdel δ x = 8 * (1 - yOfX x ^ 2) / (yOfX x * (1 + yOfX x ^ 2) ^ 2 * Wslit (yOfX x)) *
      ‖mEps δ (starRingEnd ℂ (wPt (yOfX x)))‖ := by
  have hy := yOfX_mem hx
  obtain ⟨hy0, hy1⟩ := hy
  set y : ℝ := yOfX x with hydef
  have hW : 0 < Wslit y := Wslit_pos' ⟨hy0, hy1⟩
  have hT : (TXi x) ^ (-(3 / 2) : ℝ) = 1 / y ^ 3 := by
    rw [TXi_eq hx, ← hydef, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    norm_num
  have hGn : ‖Gout (Complex.I * (y : ℂ))‖ = Wslit y := by
    rw [gout_polar ⟨hy0, hy1⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, Complex.norm_exp]
    simp
  have hfs : ‖fStar Gout (Complex.I * (y : ℂ))‖ = (1 - y ^ 2) / Wslit y := by
    unfold fStar
    rw [norm_div, hGn]
    congr 1
    rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; rw [mul_pow, Complex.I_sq]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith only [hy0, hy1])]
  have hu : 0 < ‖mEps δ (Complex.I * (y : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy0 hy1 hδ0 hδ1
    linarith
  unfold combAmp Rdel detuneR
  rw [hT, ← hydef]
  have hfd : ‖fDelta Gout δ (Complex.I * (y : ℂ))‖ = ‖mEps δ (Complex.I * (y : ℂ))‖ * ((1 - y ^ 2) / Wslit y) := by
    unfold fDelta; rw [norm_mul, hfs]
  rw [hfd]
  unfold qSlit
  have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.TXi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TXi_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.combAmp_mul_Rdel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combAmp_mul_Rdel

end FormalResearch.ModularBootstrap.FiveTerm
