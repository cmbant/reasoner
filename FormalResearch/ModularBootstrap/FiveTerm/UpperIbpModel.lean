module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpFullLine
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpCutoff
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuSecant

/-!
# The secant model of the `s`-chart amplitude (S5 of the C11 tail estimate)

C11 (2), `cts:regI-vdC`, secant interpolation.  **Proved.**  For a function `B` holomorphic on `ball 0 r` (in the application
`B = ampB(·, a)`), with even/odd parts `E = evenPart B`, `Õ = oddPartI B` (`B(s) = E(s²) + i s Õ(s²)`) and complex nodes
`â`, `σ` (`q₁ = -â`, `q₂ = -σ²`), the coefficients
`C₀ = E(-â)`, `C₁ = [-â, -σ²]E` (the secant coefficient), `B₁ = Õ(-â)`, and the remainders
`R_ev = [[E; -â]; -σ²]`, `Q_odd = [Õ; -â]` (Cauchy divided differences on the circles `‖q‖ = r²/4`, `9r²/16`) give

`B(s) = C₀ + (s² + â) C₁ + (s² + â)(s² + σ²) R_ev(s²) + i s B₁ + i s (s² + â) Q_odd(s²)`,  `s² ∈ ball 0 (r²/4)`.

Multiplying by `(s + iσ)^{-1/2} e^{iψ s}` (downward-cut root `sqrtInvDown`) this is `ampG = model + rem` with the explicit model
`(C₀ + (s² + â) C₁ + i s B₁)(s + iσ)^{-1/2} e^{iψ s}`.  The model has polynomial growth on the line `Im s = d`; with the
cutoff extension of `UpperIbpCutoff` it gives a global amplitude `G` for `upperIbp_c11_tail_fullLine`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval
open FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

noncomputable section

/-! ### Secant coefficients and remainders -/

/-- The Cauchy radii of the secant interpolation: `R = r²/4`, `S = 9 r²/16` (`R < S < r²`). -/
def secR (r : ℝ) : ℝ := r ^ 2 / 4
def secS (r : ℝ) : ℝ := 9 * r ^ 2 / 16

/-- Leading coefficient `C₀ = E(-â)`. -/
def secC0 (B : ℂ → ℂ) (ah : ℂ) : ℂ := evenPart B (-ah)
/-- Secant coefficient `C₁ = [-â, -σ²]E`. -/
def secC1 (B : ℂ → ℂ) (r : ℝ) (ah σ : ℂ) : ℂ := divQ (evenPart B) (secS r) (-ah) (-σ ^ 2)
/-- Odd leading coefficient `B₁ = Õ(-â)`. -/
def secB1 (B : ℂ → ℂ) (ah : ℂ) : ℂ := oddPartI B (-ah)
/-- Even remainder `R_ev = [[E; -â]; -σ²]`. -/
def secRev (B : ℂ → ℂ) (r : ℝ) (ah σ : ℂ) : ℂ → ℂ :=
  divQ (divQ (evenPart B) (secS r) (-ah)) (secR r) (-σ ^ 2)
/-- Odd remainder `Q_odd = [Õ; -â]`. -/
def secQodd (B : ℂ → ℂ) (r : ℝ) (ah : ℂ) : ℂ → ℂ := divQ (oddPartI B) (secS r) (-ah)

lemma secR_lt_secS {r : ℝ} (hr : 0 < r) : secR r < secS r := by
  unfold secR secS; nlinarith only [sq_pos_of_pos hr]

lemma secS_lt_sq {r : ℝ} (hr : 0 < r) : secS r < r ^ 2 := by
  unfold secS; nlinarith only [sq_pos_of_pos hr]

lemma secR_pos {r : ℝ} (hr : 0 < r) : 0 < secR r := by unfold secR; positivity

/-- **Secant decomposition of an even/odd-split holomorphic function.**  Class: proved. -/
theorem secant_decomp {B : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hB : DifferentiableOn ℂ B (ball (0 : ℂ) r))
    {ah σ : ℂ} (h₁ : -ah ∈ ball (0 : ℂ) (secR r)) (h₂ : -σ ^ 2 ∈ ball (0 : ℂ) (secR r)) {s : ℂ}
    (hs : s ^ 2 ∈ ball (0 : ℂ) (secR r)) :
    B s = secC0 B ah + (s ^ 2 + ah) * secC1 B r ah σ +
      (s ^ 2 + ah) * (s ^ 2 + σ ^ 2) * secRev B r ah σ (s ^ 2) +
      Complex.I * s * secB1 B ah + Complex.I * s * (s ^ 2 + ah) * secQodd B r ah (s ^ 2) := by
  have hE := differentiableOn_evenPart hr hB
  have hO := differentiableOn_oddPartI hr hB
  obtain ⟨-, -, h⟩ := upperCfu_secant (E := evenPart B) (O := oddPartI B) (secR_pos hr) (secR_lt_secS hr)
    (secS_lt_sq hr) hE hO h₁ h₂
  have := h s hs
  rw [split_eq_I B s]
  simp only [secC0, secC1, secB1, secRev, secQodd]
  exact this

/-- **Bounds for the secant remainders.**  Class: proved.  `‖B‖ ≤ M` on `ball 0 r`, nodes and argument in
`‖·‖ ≤ r²/8` give `‖R_ev‖ ≤ 93 M/r⁴` and `‖Q_odd‖ ≤ 4 M/r³`. -/
theorem sec_remainder_bounds {B : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hB : DifferentiableOn ℂ B (ball (0 : ℂ) r))
    (hM : ∀ w ∈ ball (0 : ℂ) r, ‖B w‖ ≤ M) {ah σ : ℂ} (h₁ : ‖-ah‖ ≤ r ^ 2 / 8) (h₂ : ‖-σ ^ 2‖ ≤ r ^ 2 / 8)
    {q : ℂ} (hq : ‖q‖ ≤ r ^ 2 / 8) :
    ‖secRev B r ah σ q‖ ≤ 93 * M / r ^ 4 ∧ ‖secQodd B r ah q‖ ≤ 4 * M / r ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hr))
  have hρ : (0 : ℝ) < 3 * r / 4 := by positivity
  have hρr : 3 * r / 4 < r := by linarith only [hr]
  have hSρ : secS r = (3 * r / 4) ^ 2 := by unfold secS; ring
  have hR := secR_pos hr
  obtain ⟨b1, b2⟩ := upperCfu_secant_remainder_bound (E := evenPart B) (O := oddPartI B) (r := r ^ 2 / 8)
    (R := secR r) (S := secS r) (M := M) (N := M / (3 * r / 4)) hR (by unfold secR; nlinarith only [sq_pos_of_pos hr])
    (secR_lt_secS hr) (fun z hz => norm_evenPart_le hr hM (by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact secS_lt_sq hr))
    (fun z hz => norm_oddPartI_le hρ hρr hB hM (by
      rw [← hSρ]; exact (mem_sphere_zero_iff_norm.mp hz).le)) h₁ h₂ hq
  have e1 : secR r * (secS r * M / (secS r - secR r) ^ 2) / (secR r - r ^ 2 / 8) ^ 2 = 2304 / 25 * M / r ^ 4 := by
    unfold secR secS; field_simp; ring
  have e2 : secS r * (M / (3 * r / 4)) / (secS r - r ^ 2 / 8) ^ 2 = 192 / 49 * M / r ^ 3 := by
    unfold secS; field_simp; ring
  refine ⟨?_, ?_⟩
  · unfold secRev
    refine b1.trans ?_
    rw [e1]
    have : 0 ≤ M / r ^ 4 := by positivity
    have e : 93 * M / r ^ 4 = 93 * (M / r ^ 4) := by ring
    have e' : 2304 / 25 * M / r ^ 4 = 2304 / 25 * (M / r ^ 4) := by ring
    rw [e, e']; nlinarith only [this]
  · unfold secQodd
    refine b2.trans ?_
    rw [e2]
    have : 0 ≤ M / r ^ 3 := by positivity
    have e : 4 * M / r ^ 3 = 4 * (M / r ^ 3) := by ring
    have e' : 192 / 49 * M / r ^ 3 = 192 / 49 * (M / r ^ 3) := by ring
    rw [e, e']; nlinarith only [this]

/-! ### The model and the remainder amplitudes -/

/-- The model amplitude `(C₀ + (s² + â) C₁ + i s B₁) (s + iσ)^{-1/2} e^{iψ s}` (downward-cut root). -/
def modelAmp (σ ψ : ℝ) (ah C0 C1 B1 : ℂ) (s : ℂ) : ℂ :=
  (C0 + (s ^ 2 + ah) * C1 + Complex.I * s * B1) * sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s)

/-- The remainder amplitude `((s²+â)(s²+σ²) R_ev(s²) + i s (s²+â) Q_odd(s²)) (s + iσ)^{-1/2} e^{iψ s}`. -/
def remAmp (σ ψ : ℝ) (ah : ℂ) (Rev Qodd : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((s ^ 2 + ah) * (s ^ 2 + (σ : ℂ) ^ 2) * Rev (s ^ 2) + Complex.I * s * (s ^ 2 + ah) * Qodd (s ^ 2)) *
    sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s)

/-- **`ampG = model + rem`** (exact, on `‖s‖ < r`, `s² ∈ ball 0 (r²/4)`).  Class: proved. -/
theorem ampG_eq_model_add_rem {B : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hB : DifferentiableOn ℂ B (ball (0 : ℂ) r))
    {ah σc : ℂ} (h₁ : -ah ∈ ball (0 : ℂ) (secR r)) (h₂ : -σc ^ 2 ∈ ball (0 : ℂ) (secR r)) {σ ψ : ℝ}
    (hσc : σc = (σ : ℂ)) {s : ℂ} (hs : s ^ 2 ∈ ball (0 : ℂ) (secR r)) :
    B s * sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s) =
      modelAmp σ ψ ah (secC0 B ah) (secC1 B r ah σc) (secB1 B ah) s +
        remAmp σ ψ ah (secRev B r ah σc) (secQodd B r ah) s := by
  rw [secant_decomp hr hB h₁ h₂ hs, modelAmp, remAmp, hσc]
  ring

/-! ### The model on the line `Im s = d` -/

lemma slit_line {σ d : ℝ} (hσ : 0 ≤ σ) (hd : 0 < d) (x : ℝ) :
    (σ : ℂ) - Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  left
  have : ((σ : ℂ) - Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I)).re = σ + d := by simp
  rw [this]; linarith only [hσ, hd]

lemma norm_sqrtInvDown_line_le {σ d : ℝ} (hσ : 0 ≤ σ) (hd : 0 < d) (x : ℝ) :
    ‖sqrtInvDown σ ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ d ^ (-(1 : ℝ) / 2) := by
  rw [norm_sqrtInvDown]
  have hge : d ≤ ‖(σ : ℂ) - Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I)‖ := by
    have := Complex.abs_re_le_norm ((σ : ℂ) - Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I))
    have e : ((σ : ℂ) - Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I)).re = σ + d := by simp
    rw [e, abs_of_pos (by linarith only [hσ, hd])] at this
    linarith only [this, hσ]
  exact Real.rpow_le_rpow_of_nonpos hd hge (by norm_num)

lemma norm_exp_phase_line (ψ d x : ℝ) :
    ‖Complex.exp (Complex.I * (ψ : ℂ) * ((x : ℂ) + (d : ℂ) * Complex.I))‖ = Real.exp (-(ψ * d)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- Polynomial growth of the model on the line `Im s = d`. -/
theorem norm_modelAmp_line_le {σ ψ d : ℝ} (hσ : 0 ≤ σ) (hd : 0 < d) (ah C0 C1 B1 : ℂ) (x : ℝ) :
    ‖modelAmp σ ψ ah C0 C1 B1 ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      ((‖C0‖ + ‖C1‖ * (d ^ 2 + ‖ah‖ + 1) + ‖B1‖ * (d + 1)) * d ^ (-(1 : ℝ) / 2) * Real.exp (-(ψ * d))) *
        (1 + x ^ 2) := by
  unfold modelAmp
  rw [norm_mul, norm_mul, norm_exp_phase_line]
  have h1 := norm_sqrtInvDown_line_le hσ hd x
  have hs : ‖(x : ℂ) + (d : ℂ) * Complex.I‖ ≤ |x| + d := by
    calc ‖(x : ℂ) + (d : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(d : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + d := by simp [abs_of_pos hd]
  have hs2 : ‖((x : ℂ) + (d : ℂ) * Complex.I) ^ 2‖ = x ^ 2 + d ^ 2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hxx : |x| ≤ 1 + x ^ 2 := by nlinarith only [sq_abs x, sq_nonneg (|x| - 1)]
  have hx2 : x ^ 2 ≤ 1 + x ^ 2 := by linarith only
  have hpoly : ‖C0 + (((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 + ah) * C1 +
      Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I) * B1‖ ≤
      (‖C0‖ + ‖C1‖ * (d ^ 2 + ‖ah‖ + 1) + ‖B1‖ * (d + 1)) * (1 + x ^ 2) := by
    set s : ℂ := (x : ℂ) + (d : ℂ) * Complex.I with hsdef
    have e1 : ‖C0 + (s ^ 2 + ah) * C1 + Complex.I * s * B1‖ ≤ ‖C0‖ + (‖s ^ 2‖ + ‖ah‖) * ‖C1‖ + ‖s‖ * ‖B1‖ := by
      calc ‖C0 + (s ^ 2 + ah) * C1 + Complex.I * s * B1‖
          ≤ ‖C0 + (s ^ 2 + ah) * C1‖ + ‖Complex.I * s * B1‖ := norm_add_le _ _
        _ ≤ (‖C0‖ + ‖(s ^ 2 + ah) * C1‖) + ‖Complex.I * s * B1‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (‖C0‖ + (‖s ^ 2‖ + ‖ah‖) * ‖C1‖) + ‖s‖ * ‖B1‖ := by
          gcongr
          · rw [norm_mul]; gcongr; exact norm_add_le _ _
          · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have e2 : ‖s ^ 2‖ + ‖ah‖ ≤ (d ^ 2 + ‖ah‖ + 1) * (1 + x ^ 2) := by
      have hA : 0 ≤ ‖ah‖ := norm_nonneg _
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      rw [hs2]
      nlinarith only [hA, hd2, sq_nonneg x, mul_nonneg hd2 (sq_nonneg x), mul_nonneg hA (sq_nonneg x)]
    have e3 : ‖s‖ ≤ (d + 1) * (1 + x ^ 2) := by
      nlinarith only [hs, hxx, hd, abs_nonneg x]
    have hC1 := norm_nonneg C1
    have hB1 := norm_nonneg B1
    have hC0 := norm_nonneg C0
    have hx1 : 1 ≤ 1 + x ^ 2 := by nlinarith only [sq_nonneg x]
    calc ‖C0 + (s ^ 2 + ah) * C1 + Complex.I * s * B1‖
        ≤ ‖C0‖ + (‖s ^ 2‖ + ‖ah‖) * ‖C1‖ + ‖s‖ * ‖B1‖ := e1
      _ ≤ ‖C0‖ * (1 + x ^ 2) + (d ^ 2 + ‖ah‖ + 1) * (1 + x ^ 2) * ‖C1‖ + (d + 1) * (1 + x ^ 2) * ‖B1‖ := by
          gcongr
          nlinarith only [mul_le_mul_of_nonneg_left hx1 hC0]
      _ = _ := by ring
  have hdd : 0 ≤ d ^ (-(1 : ℝ) / 2) := by positivity
  have hex : 0 ≤ Real.exp (-(ψ * d)) := (Real.exp_pos _).le
  calc ‖C0 + (((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 + ah) * C1 + Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I) * B1‖ *
        ‖sqrtInvDown σ ((x : ℂ) + (d : ℂ) * Complex.I)‖ * Real.exp (-(ψ * d))
      ≤ ((‖C0‖ + ‖C1‖ * (d ^ 2 + ‖ah‖ + 1) + ‖B1‖ * (d + 1)) * (1 + x ^ 2)) * d ^ (-(1 : ℝ) / 2) *
          Real.exp (-(ψ * d)) := by gcongr
    _ = _ := by ring

lemma continuous_modelAmp_line {σ ψ d : ℝ} (hσ : 0 ≤ σ) (hd : 0 < d) (ah C0 C1 B1 : ℂ) :
    Continuous fun x : ℝ => modelAmp σ ψ ah C0 C1 B1 ((x : ℂ) + (d : ℂ) * Complex.I) := by
  unfold modelAmp
  have hs : Continuous fun x : ℝ => sqrtInvDown σ ((x : ℂ) + (d : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h1 := differentiableAt_sqrtInvDown (σ := σ) (s := (x : ℂ) + (d : ℂ) * Complex.I) (slit_line hσ hd x)
    have h2 : Continuous fun y : ℝ => (y : ℂ) + (d : ℂ) * Complex.I := by fun_prop
    exact ContinuousAt.comp (g := sqrtInvDown σ) (f := fun y : ℝ => (y : ℂ) + (d : ℂ) * Complex.I) (x := x)
      h1.continuousAt h2.continuousAt
  have : Continuous fun x : ℝ => (C0 + (((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 + ah) * C1 +
      Complex.I * ((x : ℂ) + (d : ℂ) * Complex.I) * B1) := by fun_prop
  exact (this.mul hs).mul (by fun_prop)

end

end FormalResearch.ModularBootstrap.FiveTerm
