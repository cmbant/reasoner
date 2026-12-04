module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Euler
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# FIVE-U package E8, part 40: the elementary factor `1/(2‖F_δ(iy)‖ T_{ξ_*}^{-3/2})` of `q_sub` (step C5.2d)

`phiF δ x = 1/(2 ‖F_δ(i y(x))‖ T_{ξ_*}(x)^{-3/2})` is the only factor of the middle-band height whose `x`-regularity is not in the tree.
Here its closed form in `x` and `v = v_x(x) = y(x)²`:
`phiF δ x = y³ W_slit(y)/(2 ‖m_δ(iy)‖ (1 - y²))` (`phiF_eq`), `x_of_y(y(x)) = x` (`xOf_yOfX`), and, with `y² = v`,
`phiF δ x = y³ √(x/ξ_*) ((1 - e^{-4πx})/(1 - e^{-4πξ_*}))² / (2 u_δ(v) (1 - v)² √(1 + 6v + v²))`, `u_δ(v)⁴ = (1 + v)/(1 + (1-δ)² v)`
(`phiF_closed`).  Class: proved.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip

/-- `1/(2‖F_δ^{(D)}(iy(x))‖ T_{ξ_*}(x)^{-3/2})`, the denominator factor of `q_sub` over `D : UpperDatum`. -/
noncomputable def phiFOf (D : OuterStrip.UpperDatum) (δ x : ℝ) : ℝ :=
  1 / (2 * ‖fDelta D.Gout δ (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ))

/-- `1/(2‖F_δ(iy(x))‖ T_{ξ_*}(x)^{-3/2})`, the denominator factor of `q_sub`. -/
noncomputable def phiF (δ x : ℝ) : ℝ :=
  1 / (2 * ‖fDelta Gout δ (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ))

lemma uSlit_yOfX {x : ℝ} (hx : xiStar < x) : uSlit (yOfX x) = Real.sinh (π * x) ^ 2 := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : √2 < Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar, Real.cosh_lt_cosh]
    have hpi := Real.pi_pos
    rw [abs_of_pos (mul_pos hpi xiStar_pos), abs_of_pos (mul_pos hpi (xiStar_pos.trans hx))]
    exact mul_lt_mul_of_pos_left hx hpi
  have hy2 : yOfX x ^ 2 = (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := FiveTerm.UpperE1.yOfX_sq_eq hx.le
  have hsh : Real.sinh (π * x) ^ 2 = Real.cosh (π * x) ^ 2 - 1 := by linarith [Real.cosh_sq (π * x)]
  unfold uSlit
  have h4 : yOfX x ^ 4 = (yOfX x ^ 2) ^ 2 := by ring
  rw [h4, hy2, hsh]
  have hp : 0 < Real.cosh (π * x) + √2 := by linarith
  have hq : 1 - (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = 2 * √2 / (Real.cosh (π * x) + √2) := by
    field_simp; ring
  rw [hq]
  field_simp
  nlinarith only [h2]

/-- **`x(y(x)) = x`.** -/
lemma xOf_yOfX {x : ℝ} (hx : xiStar < x) : xOf (yOfX x) = x := by
  unfold xOf
  rw [uSlit_yOfX hx, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by have := Real.pi_pos; have := xiStar_pos; nlinarith)),
    Real.arsinh_sinh]
  field_simp

/-- **Closed form of `phiFOf D`.** -/
lemma phiFOf_eq (D : OuterStrip.UpperDatum) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    phiFOf D δ x = yOfX x ^ 3 * D.Wslit (yOfX x) /
      (2 * ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ * (1 - yOfX x ^ 2)) := by
  obtain ⟨hy0, hy1⟩ := FiveTerm.UpperE1.yOfX_mem hx
  set y : ℝ := yOfX x with hydef
  have hW : 0 < D.Wslit y := D.hWslit_pos y ⟨hy0, hy1⟩
  have hT : (TXi x) ^ (-(3 / 2) : ℝ) = 1 / y ^ 3 := by
    rw [TXi_eq hx, ← hydef, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    norm_num
  have hGn : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
    rw [D.gout_polar y ⟨hy0, hy1⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, Complex.norm_exp]
    simp
  have hfs : ‖fStar D.Gout (Complex.I * (y : ℂ))‖ = (1 - y ^ 2) / D.Wslit y := by
    unfold fStar
    rw [norm_div, hGn]
    congr 1
    rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; rw [mul_pow, Complex.I_sq]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith only [hy0, hy1])]
  have hu : 0 < ‖mEps δ (Complex.I * (y : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy0 hy1 hδ0 hδ1
    linarith
  have hfd : ‖fDelta D.Gout δ (Complex.I * (y : ℂ))‖ = ‖mEps δ (Complex.I * (y : ℂ))‖ * ((1 - y ^ 2) / D.Wslit y) := by
    unfold fDelta; rw [norm_mul, hfs]
  unfold phiFOf
  rw [hT, ← hydef, hfd]
  have h1 : (0 : ℝ) < 1 - y ^ 2 := by nlinarith only [hy0, hy1]
  field_simp

/-- **`phiFOf D` in `x` and `v = y²`.**  With `u = ‖m_δ(iy)‖`. -/
lemma phiFOf_closed (D : OuterStrip.UpperDatum) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    phiFOf D δ x = yOfX x ^ 3 * ((x / xiStar) ^ ((D.prob.w : ℝ) - 1 / 2) *
        (D.prob.nullPoly (Real.exp (-(4 * π * x))) / D.prob.nullPoly (Real.exp (-(4 * π * xiStar))))) /
      (2 * ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ * (1 - yOfX x ^ 2) ^ 2 *
        √(1 + 6 * yOfX x ^ 2 + yOfX x ^ 4)) := by
  obtain ⟨hy0, hy1⟩ := FiveTerm.UpperE1.yOfX_mem hx
  rw [phiFOf_eq D hδ0 hδ1 hx, D.hWslit_eq (yOfX x) ⟨hy0, hy1⟩, xOf_yOfX hx]
  have h1 : (0 : ℝ) < 1 - yOfX x ^ 2 := by nlinarith only [hy0, hy1]
  have h2 : 0 < √(1 + 6 * yOfX x ^ 2 + yOfX x ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have hu : 0 < ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy0 hy1 hδ0 hδ1
    linarith
  field_simp

/-- **Closed form of `phiF`.** -/
lemma phiF_eq {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    phiF δ x = yOfX x ^ 3 * Wslit (yOfX x) /
      (2 * ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ * (1 - yOfX x ^ 2)) :=
  phiFOf_eq virasoroUpperDatum hδ0 hδ1 hx

/-- **`phiF` in `x` and `v = y²`.**  With `u = ‖m_δ(iy)‖`. -/
lemma phiF_closed {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : xiStar < x) :
    phiF δ x = yOfX x ^ 3 * (√(x / xiStar) *
        ((1 - Real.exp (-(4 * π * x))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2) /
      (2 * ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ * (1 - yOfX x ^ 2) ^ 2 *
        √(1 + 6 * yOfX x ^ 2 + yOfX x ^ 4)) := by
  obtain ⟨hy0, hy1⟩ := FiveTerm.UpperE1.yOfX_mem hx
  rw [phiF_eq hδ0 hδ1 hx]
  unfold Wslit
  rw [xOf_yOfX hx]
  have h1 : (0 : ℝ) < 1 - yOfX x ^ 2 := by nlinarith only [hy0, hy1]
  have h2 : 0 < √(1 + 6 * yOfX x ^ 2 + yOfX x ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have hu : 0 < ‖mEps δ (Complex.I * ((yOfX x : ℝ) : ℂ))‖ := by
    have := one_le_norm_mEps_slit hy0 hy1 hδ0 hδ1
    linarith
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.phiF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiF_closed

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
