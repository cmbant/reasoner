module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoAll
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi

/-!
# FIVE-U package E6, step 6: decay of the comb amplitude

`combAmp_decay`: for `0 < δ < 1` and `r > 0` there is `A` with `combAmp δ x ≤ A e^{-2πx}` for `x ≥ ξ_* + r`
(`combAmp = 1/phiF`, `phiF_closed`, `‖m_δ‖² ≤ 2/δ`, `1 - y² ≤ 4√2 e^{-πx}`, `y ≥ y_0 > 0`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign OuterStrip

lemma combAmp_eq_inv_phiF (δ x : ℝ) : combAmp δ x = (UpperE8.phiF δ x)⁻¹ := by
  unfold UpperE8.phiF combAmp; rw [one_div, inv_inv]

theorem combAmp_decay {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, xiStar + r ≤ x → combAmp δ x ≤ A * Real.exp (-(2 * π * x)) := by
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
  refine ⟨192 * √(2 / δ) / y0 ^ 3, by positivity, fun x hx => ?_⟩
  have hxi : xiStar < x := by linarith
  obtain ⟨hy0x, hy1x⟩ := UpperE1.yOfX_mem hxi
  set y : ℝ := yOfX x with hydef
  set C : ℝ := Real.cosh (π * x) with hCdef
  have hCge : C0 ≤ C := by
    rw [hC0, hCdef, Real.cosh_le_cosh, abs_of_pos (mul_pos hpi (by linarith)), abs_of_pos (mul_pos hpi (by linarith))]
    nlinarith only [hpi, hx]
  have hy2 : y ^ 2 = (C - √2) / (C + √2) := UpperE1.yOfX_sq_eq hxi.le
  -- `y ≥ y0`
  have hyy : y0 ≤ y := by
    refine le_of_sq_le_sq ?_ hy0x.le
    rw [hy0sq', hy0sq, hy2, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hCge, hs2]
  -- `1 - y² ≤ 4 √2 e^{-πx}`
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
  -- the pieces of `phiF`
  have hmem : Complex.I * (y : ℂ) ∈ closure halfDisc := mem_closure_halfDisc (by simp [abs_of_pos hy0x, hy1x.le]) (by simp)
  have hm2 : ‖mEps δ (Complex.I * (y : ℂ))‖ ^ 2 ≤ 2 / δ :=
    norm_mEps_sq_le hmem (by intro h; have := congrArg Complex.re h; simp at this) hδ0 hδ1
  have hm : ‖mEps δ (Complex.I * (y : ℂ))‖ ≤ √(2 / δ) := Real.le_sqrt_of_sq_le hm2
  have hm1 := one_le_norm_mEps_slit hy0x hy1x hδ0 hδ1
  have hR : √(1 + 6 * y ^ 2 + y ^ 4) ≤ 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h2 : y ^ 2 ≤ 1 := by nlinarith only [hy0x, hy1x]
    have h4 : y ^ 4 ≤ 1 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ ≤ 1 := by nlinarith only [h2, sq_nonneg y]
    exact Real.sqrt_le_sqrt (by linarith only [h2, h4])
  have hR0 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have hS : 1 ≤ √(x / xiStar) * ((1 - Real.exp (-(4 * π * x))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 := by
    have h1 : 1 ≤ √(x / xiStar) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt ((one_le_div hξ).mpr (by linarith))
    have hd : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
      have : Real.exp (-(4 * π * xiStar)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith only [hpi, hξ])
      rw [Real.exp_zero] at this
      linarith
    have h2 : 1 ≤ (1 - Real.exp (-(4 * π * x))) / (1 - Real.exp (-(4 * π * xiStar))) := by
      rw [one_le_div hd]
      have : Real.exp (-(4 * π * x)) ≤ Real.exp (-(4 * π * xiStar)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hpi, hxi])
      linarith
    have h3 := one_le_pow₀ (n := 2) h2
    nlinarith only [h1, h3]
  have hphi := UpperE8.phiF_closed hδ0 hδ1 hxi
  rw [← hydef] at hphi
  have hDpos : 0 < 2 * ‖mEps δ (Complex.I * ((y : ℝ) : ℂ))‖ * (1 - y ^ 2) ^ 2 * √(1 + 6 * y ^ 2 + y ^ 4) := by
    have : 0 < ‖mEps δ (Complex.I * (y : ℂ))‖ := by linarith
    positivity
  have hy3 : y0 ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hy0pos.le hyy 3
  have hDle : 2 * ‖mEps δ (Complex.I * ((y : ℝ) : ℂ))‖ * (1 - y ^ 2) ^ 2 * √(1 + 6 * y ^ 2 + y ^ 4) ≤
      192 * √(2 / δ) * Real.exp (-(2 * π * x)) := by
    have hmn : 0 ≤ ‖mEps δ (Complex.I * ((y : ℝ) : ℂ))‖ := norm_nonneg _
    have e1 : 2 * ‖mEps δ (Complex.I * ((y : ℝ) : ℂ))‖ * (1 - y ^ 2) ^ 2 ≤ 2 * √(2 / δ) * (32 * Real.exp (-(2 * π * x))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) h1ysq (sq_nonneg _) (by positivity)
    calc _ ≤ 2 * √(2 / δ) * (32 * Real.exp (-(2 * π * x))) * 3 :=
          mul_le_mul e1 hR hR0.le (by positivity)
      _ = _ := by ring
  have hphiLow : y0 ^ 3 / (192 * √(2 / δ) * Real.exp (-(2 * π * x))) ≤ UpperE8.phiF δ x := by
    rw [hphi]
    exact div_le_div₀ (by positivity) (by nlinarith only [hy3, hS, pow_pos hy0pos 3]) hDpos hDle
  rw [combAmp_eq_inv_phiF]
  have hpos : 0 < y0 ^ 3 / (192 * √(2 / δ) * Real.exp (-(2 * π * x))) := by positivity
  calc (UpperE8.phiF δ x)⁻¹ ≤ (y0 ^ 3 / (192 * √(2 / δ) * Real.exp (-(2 * π * x))))⁻¹ := inv_anti₀ hpos hphiLow
    _ = _ := by field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.combAmp_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combAmp_decay

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
