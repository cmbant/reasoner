module

public import FormalResearch.ModularBootstrap.Spin.SpinZSzC1Integrable

/-!
# SPIN-Z: monotonicity bound `isl:eq-F22` for the tip coefficient `C_1(b_t, Delta)`

Paper II `spinning_integer_poincare.tex`, `isl:F3`(1), `eq:F22`: for `0 < b_2 <= b_t <= b_1` and
`0 <= Delta <= d_2`,
`C_1(b_t, Delta) <= C_1(b_2, d_2) + (4/(3 pi)) (log sinh(pi b_1) - log sinh(pi b_2))`.
The proof is the paper's: `x(s; b_t)` increases in `b_t`, and `1 - x/sqrt(x^2 + Delta)` decreases in `x`
and increases in `Delta`, so the integral in `eq:F21` is at most its value at `(b_2, d_2)`; the logarithm
is monotone.  Integrability on `(0, infinity)` is `szPhi_integrableOn`.
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

lemma szX_mono {b c : ℝ} (hbc : b ≤ c) (s : ℝ) : szX b s ≤ szX c s := by
  unfold szX
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.2
  apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos s).le
  exact Real.sinh_le_sinh.2 (by have := Real.pi_pos; nlinarith)

/-- `x/sqrt(x^2 + Delta)` is increasing in `x > 0` and decreasing in `Delta >= 0`. -/
lemma div_sqrt_mono {x y Δ d : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hΔ : 0 ≤ Δ) (hΔd : Δ ≤ d) :
    y / √(y ^ 2 + d) ≤ x / √(x ^ 2 + Δ) := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have h1 : 0 < √(x ^ 2 + Δ) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(y ^ 2 + d) := Real.sqrt_pos.2 (by nlinarith)
  have hsq1 : √(x ^ 2 + Δ) ^ 2 = x ^ 2 + Δ := Real.sq_sqrt (by positivity)
  have hsq2 : √(y ^ 2 + d) ^ 2 = y ^ 2 + d := Real.sq_sqrt (by nlinarith)
  rw [div_le_div_iff₀ h2 h1]
  -- (y * sqrt(x^2+Δ))^2 ≤ (x * sqrt(y^2+d))^2
  have hx2 : y ^ 2 ≤ x ^ 2 := by nlinarith
  have key : (y * √(x ^ 2 + Δ)) ^ 2 ≤ (x * √(y ^ 2 + d)) ^ 2 := by
    rw [mul_pow, mul_pow, hsq1, hsq2]
    nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hΔd), mul_nonneg (sub_nonneg.2 hx2) hΔ,
      mul_nonneg (sq_nonneg y) (sub_nonneg.2 hΔd)]
  exact (abs_le_of_sq_le_sq' key (by positivity)).2

lemma szPhi_mono {bt b2 Δ d2 : ℝ} (hb2 : 0 < b2) (h2t : b2 ≤ bt) (hΔ : 0 ≤ Δ) (hΔd : Δ ≤ d2) (s : ℝ) :
    szPhi bt Δ s ≤ szPhi b2 d2 s := by
  unfold szPhi
  have := div_sqrt_mono (szX_pos hb2 s) (szX_mono h2t s) hΔ hΔd
  linarith

/-- `isl:eq-F22`. -/
theorem szC1_mono {bt b1 b2 Δ d2 : ℝ} (hb2 : 0 < b2) (h2t : b2 ≤ bt) (ht1 : bt ≤ b1)
    (hΔ : 0 ≤ Δ) (hΔd : Δ ≤ d2) :
    szC1 bt Δ ≤ szC1 b2 d2 +
      4 / (3 * π) * (Real.log (Real.sinh (π * b1)) - Real.log (Real.sinh (π * b2))) := by
  have hπ := Real.pi_pos
  have hbt : 0 < bt := hb2.trans_le h2t
  have hlog : Real.log (Real.sinh (π * bt)) ≤ Real.log (Real.sinh (π * b1)) :=
    Real.log_le_log (Real.sinh_pos_iff.2 (by positivity))
      (Real.sinh_le_sinh.2 (by nlinarith))
  have hint : ∫ s in Ioi (0 : ℝ), szPhi bt Δ s ≤ ∫ s in Ioi (0 : ℝ), szPhi b2 d2 s :=
    setIntegral_mono_on (szPhi_integrableOn hbt hΔ) (szPhi_integrableOn hb2 (hΔ.trans hΔd))
      measurableSet_Ioi fun s _ => szPhi_mono hb2 h2t hΔ hΔd s
  rw [szC1_eq, szC1_eq]
  have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 4 / (3 * π))
  have h2 := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 2 / (3 * π))
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szC1_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szC1_mono

end FormalResearch.ModularBootstrap.Spin.SpinZ
