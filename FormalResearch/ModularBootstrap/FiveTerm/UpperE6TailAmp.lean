module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoAll
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi

/-!
# FIVE-U package E6, step 6: decay of the comb amplitude (`combAmpOf_decay`)

`combAmpOf_decay`: for any `D : UpperDatum`, `0 < δ < 1`, and `r > 0`, there is `A ≥ 0` with
`combAmpOf D.toOuterStripDatum δ x ≤ A e^{-2πx}` for `x ≥ ξ_* + r`
(`combAmpOf D δ x = 2 ‖m_δ(iy)‖ (1 - y²) / (y³ D.Wslit y)`, `D.hWslit_lower` gives
`c_W ≤ (1 - y²) D.Wslit y`, `‖m_δ‖ ≤ √(2/δ)`, `1 - y² ≤ 4√2 e^{-πx}`, `y ≥ y_0 > 0`).
Virasoro `combAmp_decay` is re-derived as the instance at `virasoroUpperDatum`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign OuterStrip

lemma combAmp_eq_inv_phiF (δ x : ℝ) : combAmp δ x = (UpperE8.phiF δ x)⁻¹ := by
  unfold UpperE8.phiF combAmp; rw [one_div, inv_inv]

/-- Exponential decay `combAmpOf D.toOuterStripDatum δ x ≤ A e^{-2πx}` on `x ≥ ξ_* + r`, for any
`D : UpperDatum` (`cts:regII-2side`, `ctu:upper-transfer`). -/
theorem combAmpOf_decay (D : UpperDatum) {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, xiStar + r ≤ x →
      combAmpOf D.toOuterStripDatum δ x ≤ A * Real.exp (-(2 * π * x)) := by
  obtain ⟨cW, hcW, hWlo⟩ := D.hWslit_lower
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs22 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi := Real.pi_pos
  have hξ := xiStar_pos
  set C0 : ℝ := Real.cosh (π * (xiStar + r)) with hC0
  have hC0g : √2 < C0 := by
    rw [hC0, ← cosh_pi_xiStar, Real.cosh_lt_cosh, abs_of_pos (mul_pos hpi hξ), abs_of_pos (mul_pos hpi (by linarith))]
    nlinarith only [hpi, hr]
  set y0sq : ℝ := (C0 - √2) / (C0 + √2) with hy0sq
  have hy0p : 0 < y0sq := div_pos (by linarith) (by linarith)
  set y0 : ℝ := √y0sq with hy0
  have hy0pos : 0 < y0 := Real.sqrt_pos.mpr hy0p
  have hy0sq' : y0 ^ 2 = y0sq := Real.sq_sqrt hy0p.le
  refine ⟨64 * √(2 / δ) / (cW * y0 ^ 3), by positivity, fun x hx => ?_⟩
  have hxi : xiStar < x := by linarith
  obtain ⟨hy0x, hy1x⟩ := UpperE1.yOfX_mem hxi
  set y : ℝ := yOfX x with hydef
  set C : ℝ := Real.cosh (π * x) with hCdef
  have hCge : C0 ≤ C := by
    rw [hC0, hCdef, Real.cosh_le_cosh, abs_of_pos (mul_pos hpi (by linarith)), abs_of_pos (mul_pos hpi (by linarith))]
    nlinarith only [hpi, hx]
  have hy2 : y ^ 2 = (C - √2) / (C + √2) := UpperE1.yOfX_sq_eq hxi.le
  have hyy : y0 ≤ y := by
    refine le_of_sq_le_sq ?_ hy0x.le
    rw [hy0sq', hy0sq, hy2, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hCge, hs2]
  have hCpos : 0 < C := by linarith
  have hexp : Real.exp (π * x) ≤ 2 * C := by
    rw [hCdef, Real.cosh_eq]; linarith [Real.exp_pos (-(π * x))]
  have h1y : 1 - y ^ 2 = 2 * √2 / (C + √2) := by
    rw [hy2]; field_simp; ring
  have h1y0 : 0 < 1 - y ^ 2 := by nlinarith only [hy0x, hy1x]
  have h1yb : 1 - y ^ 2 ≤ 4 * √2 * Real.exp (-(π * x)) := by
    rw [h1y, div_le_iff₀ (by linarith)]
    have hep : Real.exp (-(π * x)) * Real.exp (π * x) = 1 := by rw [← Real.exp_add]; simp
    have hep0 : 0 < Real.exp (-(π * x)) := Real.exp_pos _
    have h3 : 2 * √2 ≤ 4 * √2 * Real.exp (-(π * x)) * C := by
      have := mul_le_mul_of_nonneg_left hexp hep0.le
      nlinarith only [this, hep, hs2, hep0]
    have h4 : 0 < 4 * √2 * Real.exp (-(π * x)) * √2 := by positivity
    have h5 : 4 * √2 * Real.exp (-(π * x)) * (C + √2) = 4 * √2 * Real.exp (-(π * x)) * C + 4 * √2 * Real.exp (-(π * x)) * √2 := by ring
    linarith only [h3, h4, h5]
  have h1ysq : (1 - y ^ 2) ^ 2 ≤ 32 * Real.exp (-(2 * π * x)) := by
    have e : Real.exp (-(2 * π * x)) = Real.exp (-(π * x)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have := pow_le_pow_left₀ h1y0.le h1yb 2
    calc (1 - y ^ 2) ^ 2 ≤ (4 * √2 * Real.exp (-(π * x))) ^ 2 := this
      _ = 32 * Real.exp (-(2 * π * x)) := by rw [e, mul_pow, mul_pow, hs22]; ring
  have hmem : Complex.I * (y : ℂ) ∈ closure halfDisc := mem_closure_halfDisc (by simp [abs_of_pos hy0x, hy1x.le]) (by simp)
  have hm2 : ‖mEps δ (Complex.I * (y : ℂ))‖ ^ 2 ≤ 2 / δ :=
    norm_mEps_sq_le hmem (by intro h; have := congrArg Complex.re h; simp at this) hδ0 hδ1
  have hm : ‖mEps δ (Complex.I * (y : ℂ))‖ ≤ √(2 / δ) := Real.le_sqrt_of_sq_le hm2
  have hWpos : 0 < D.Wslit y := D.hWslit_pos y ⟨hy0x, hy1x⟩
  have hWlb : cW ≤ (1 - y ^ 2) * D.Wslit y := hWlo y ⟨hy0x, hy1x⟩
  have hGn : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
    rw [D.gout_polar y ⟨hy0x, hy1x⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos,
      Complex.norm_exp]
    simp
  have hfs : ‖fStar D.Gout (Complex.I * (y : ℂ))‖ = (1 - y ^ 2) / D.Wslit y := by
    unfold fStar
    rw [norm_div, hGn]
    congr 1
    rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; rw [mul_pow, Complex.I_sq]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1y0]
  have hfd : ‖fDelta D.Gout δ (Complex.I * (y : ℂ))‖ = ‖mEps δ (Complex.I * (y : ℂ))‖ * ((1 - y ^ 2) / D.Wslit y) := by
    unfold fDelta; rw [norm_mul, hfs]
  have hT : (TXi x) ^ (-(3 / 2) : ℝ) = 1 / y ^ 3 := by
    rw [TXi_eq hxi, ← hydef, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0x.le]
    norm_num
  have hcomb : combAmpOf D.toOuterStripDatum δ x =
      2 * ‖mEps δ (Complex.I * (y : ℂ))‖ * (1 - y ^ 2) / (D.Wslit y * y ^ 3) := by
    unfold combAmpOf
    rw [hT, ← hydef, hfd]
    ring
  have hWinv : (1 - y ^ 2) / D.Wslit y ≤ (1 - y ^ 2) ^ 2 / cW := by
    rw [div_le_div_iff₀ hWpos hcW]
    have := mul_le_mul_of_nonneg_left hWlb h1y0.le
    nlinarith only [this]
  have hy3 : y0 ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hy0pos.le hyy 3
  rw [hcomb]
  calc 2 * ‖mEps δ (Complex.I * (y : ℂ))‖ * (1 - y ^ 2) / (D.Wslit y * y ^ 3)
      = 2 * ‖mEps δ (Complex.I * (y : ℂ))‖ * ((1 - y ^ 2) / D.Wslit y) / y ^ 3 := by ring
    _ ≤ 2 * √(2 / δ) * ((1 - y ^ 2) ^ 2 / cW) / y0 ^ 3 := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hy3
        exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hWinv (by positivity) (by positivity)
    _ ≤ 2 * √(2 / δ) * (32 * Real.exp (-(2 * π * x)) / cW) / y0 ^ 3 := by
        gcongr
    _ = 64 * √(2 / δ) / (cW * y0 ^ 3) * Real.exp (-(2 * π * x)) := by ring

/-- Virasoro specialisation of `combAmpOf_decay`. -/
theorem combAmp_decay {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, xiStar + r ≤ x → combAmp δ x ≤ A * Real.exp (-(2 * π * x)) :=
  combAmpOf_decay virasoroUpperDatum hr hδ0 hδ1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.combAmpOf_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combAmpOf_decay

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.combAmp_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combAmp_decay

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
