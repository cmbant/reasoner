module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandIdentity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBevenClause
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit

/-!
# The band clause for `B_e`: modulus form at the saddle (`E4`, `chi1 ≤ x`; `cts:regI-vdC`)

The proof of `upperCfu_Be_B0ev_clause` compares `Re B_e(-a)` with `B0raw(s_*; a)` *linearly* in the regulariser error `‖W - 1‖ ≤ C δ`.
The band clause of `E4` has error `O(c⁻¹)` without the `δ ~ c⁻¹ log c` loss, so here the regulariser is kept exactly: with
`N = B0raw(s_*; a) > 0` and `m = ‖m_δ(e^{-iψ})‖` (the arc multiplier of `combAmp_mul_Rdel`),
`|Re B_e(-a) - N m| ≤ N m (σ²/(2 s_*²) + 1/(2k) + Q²/2)`, `Q = 2(C₂ δ + 1/(2k)) + Θ`,
(`upperCfu_band_Be`), where `σ = σ_δ(a) ≤ δ/m_σ`, so all three terms are `O(c⁻¹)` in the band; `N` is explicit by `band_identity`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `η_δ ≤ δ` for `0 < δ < 1/4` (Jordan's inequality on `sin(π η_δ) = √2 (2δ - δ²)/(2 - 2δ + δ²)`).  Class: proved. -/
lemma etaDelta_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) : etaDelta δ ≤ δ := by
  obtain ⟨hη0, hη1⟩ := etaDelta_mem hδ0 hδ1
  have hsin := sin_pi_etaDelta hδ0 hδ1
  have hpi := Real.pi_pos
  have hJ : 2 / π * (π * etaDelta δ) ≤ Real.sin (π * etaDelta δ) :=
    Real.mul_le_sin (by positivity) (by nlinarith only [hη1, hpi])
  rw [hsin] at hJ
  have h2 : 2 / π * (π * etaDelta δ) = 2 * etaDelta δ := by field_simp
  rw [h2] at hJ
  have hs2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 3 / 2 ≤ 2 - 2 * δ + δ ^ 2 := by nlinarith only [hδ1, hδ0]
  have hnum : 0 ≤ 2 * δ - δ ^ 2 := by nlinarith only [hδ1, hδ0]
  have ht : √2 * (2 * δ - δ ^ 2) / (2 - 2 * δ + δ ^ 2) ≤ 2 * δ := by
    rw [div_le_iff₀ (by linarith only [hden])]
    have h1 : √2 * (2 * δ - δ ^ 2) ≤ 3 / 2 * (2 * δ - δ ^ 2) := mul_le_mul_of_nonneg_right hs2.le hnum
    nlinarith only [h1, hδ0, hδ1, mul_pos hδ0 hδ0]
  linarith only [hJ, ht]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etaDelta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etaDelta_le

/-- Real-variable algebra of the band comparison: from `N m u e (1-q) ≤ R ≤ N m u e` with `1 ≤ u ≤ 1+μ`, `1-κ ≤ e ≤ 1`,
`|R - N m| ≤ N m (μ + κ + q)`. -/
lemma band_algebra {Nm u e κ q μ R : ℝ} (hN : 0 ≤ Nm) (hu1 : 1 ≤ u) (hu2 : u ≤ 1 + μ) (hμ : 0 ≤ μ)
    (he1 : 1 - κ ≤ e) (he2 : e ≤ 1) (hκ : κ ≤ 1 / 2) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hκ0 : 0 ≤ κ)
    (hlo : Nm * (u * e) * (1 - q) ≤ R) (hhi : R ≤ Nm * (u * e)) : |R - Nm| ≤ Nm * (μ + κ + q) := by
  have he0 : 0 ≤ e := by linarith
  have hue : u * e ≤ 1 + μ := by nlinarith only [hu1, hu2, he0, he2]
  have hue2 : 1 - κ ≤ u * e := by nlinarith only [hu1, he1, he0]
  rw [abs_le]
  constructor
  · have h1 : Nm * (1 - κ - q) ≤ Nm * (u * e) * (1 - q) := by
      have : (1 - κ - q) ≤ (u * e) * (1 - q) := by nlinarith only [hue2, hq, hq1, hκ0]
      calc Nm * (1 - κ - q) ≤ Nm * ((u * e) * (1 - q)) := mul_le_mul_of_nonneg_left this hN
        _ = _ := by ring
    nlinarith only [h1, hlo, mul_nonneg hN hμ]
  · have h1 : Nm * (u * e) ≤ Nm * (1 + μ) := mul_le_mul_of_nonneg_left hue hN
    nlinarith only [h1, hhi, mul_nonneg hN hκ0, mul_nonneg hN hq]

/-- `‖s + iσ‖^{1/2}/√s = √(‖s + iσ‖/s) ∈ [1, 1 + σ²/(2 s²)]` for `s > 0`, `σ ≥ 0`. -/
lemma norm_add_I_ratio {s σ : ℝ} (hs : 0 < s) :
    1 ≤ ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s ∧
      ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s ≤ 1 + σ ^ 2 / (2 * s ^ 2) := by
  have hN : ‖(s : ℂ) + σ * Complex.I‖ = √(s ^ 2 + σ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    congr 1; ring
  have hs0 : 0 < √s := Real.sqrt_pos.mpr hs
  have hN1 : s ≤ √(s ^ 2 + σ ^ 2) := by
    rw [Real.le_sqrt hs.le (by positivity)]
    nlinarith only [sq_nonneg σ]
  have hN2 : √(s ^ 2 + σ ^ 2) ≤ s + σ ^ 2 / (2 * s) := by
    rw [Real.sqrt_le_left (by positivity)]
    field_simp
    nlinarith only [sq_nonneg (σ ^ 2), hs]
  have hu : ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s = √(√(s ^ 2 + σ ^ 2) / s) := by
    rw [hN, ← Real.sqrt_eq_rpow, ← Real.sqrt_div (by positivity)]
  rw [hu]
  have ht1 : 1 ≤ √(s ^ 2 + σ ^ 2) / s := by rw [le_div_iff₀ hs]; linarith
  have ht2 : √(s ^ 2 + σ ^ 2) / s ≤ 1 + σ ^ 2 / (2 * s ^ 2) := by
    rw [div_le_iff₀ hs]
    have : (1 + σ ^ 2 / (2 * s ^ 2)) * s = s + σ ^ 2 / (2 * s) := by field_simp
    rw [this]; exact hN2
  refine ⟨?_, ?_⟩
  · rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ht1
  · have : √(√(s ^ 2 + σ ^ 2) / s) ≤ √(s ^ 2 + σ ^ 2) / s := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith only [ht1]⟩
    exact this.trans ht2

/-- **The band clause for `B_e` at the saddle, modulus form** (`E4`, `chi1 ≤ x`; ingredient B4).  For `a < 0` small, `k ≥ 4`, and the
amplitude split of `upperCfu_amplitude_split` with phase `ψ`, comb remainder `F` (purely imaginary at the saddle edge point) and total saddle
phase `≤ Θ ≤ 1/4`: with `s_* = √(-a)`, `σ = σ_δ(a)` (`σ ≤ δ/m_σ`), `x' = x'(a)`, `y = y(x')`, `N = B0raw(s_*; a) > 0`
(`2 √(2π/(3x')) N/s_* = 8(1-y²)/(y(1+y²)²W_slit(y))`, `band_identity`) and `m = ‖m_δ(e^{-iψ})‖`,
`|Re B_e(-a) - N m| ≤ N m (σ²/(2 s_*²) + 1/(2k) + Q²/2)`, `Q = 2 (C₂ δ + 1/(2k)) + Θ`.
Unlike `upperCfu_Be_B0ev_clause`, the regulariser modulus is not estimated but returned as the factor `m`.
Class: proved (no input beyond the stated hypotheses). -/
theorem upperCfu_band_Be :
    ∃ r m δ₀ a₀ C C₂ mσ b₀ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < a₀ ∧ 0 < C ∧ 0 < C₂ ∧ 0 < mσ ∧ 0 < b₀ ∧
      ∀ (a δ k ψ M Ψ Θ : ℝ) (F : ℂ → ℂ), a < 0 → |a| < a₀ → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 4 ≤ k →
        |ψ| ≤ Ψ → Θ ≤ 1 / 4 → DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).re = 0 →
        |√(-a) * ((virPsi 0 (a : ℂ)).re - ψ) - (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).im| ≤ Θ →
        let σ := sigmaDelta δ a
        0 < σ ∧ σ ≤ δ / mσ ∧ ∃ B Be Bo : ℂ → ℂ, DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          DifferentiableOn ℂ Be (ball (0 : ℂ) (r ^ 2)) ∧ DifferentiableOn ℂ Bo (ball (0 : ℂ) (r ^ 2)) ∧
          (∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2)) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖Be q‖ ≤ C * Real.exp (M + Ψ * r)) ∧
          (∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s))) ∧
          0 < (virXPrime (a : ℂ)).re ∧ b₀ ≤ (B0raw (√(-a) : ℂ) (a : ℂ)).re ∧
          1 / 2 ≤ ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖ * (1 + σ ^ 2 / (2 * (-a))) ∧
          2 * √(2 * π / (3 * (virXPrime (a : ℂ)).re)) * (B0raw (√(-a) : ℂ) (a : ℂ)).re / √(-a) =
            8 * (1 - yOfX (virXPrime (a : ℂ)).re ^ 2) / (yOfX (virXPrime (a : ℂ)).re *
              (1 + yOfX (virXPrime (a : ℂ)).re ^ 2) ^ 2 * Wslit (yOfX (virXPrime (a : ℂ)).re)) ∧
          |(Be (-(a : ℂ))).re - (B0raw (√(-a) : ℂ) (a : ℂ)).re *
              ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖| ≤
            (B0raw (√(-a) : ℂ) (a : ℂ)).re * ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖ *
              (σ ^ 2 / (2 * (-a)) + 1 / (2 * k) + (2 * (C₂ * δ + 1 / (2 * k)) + Θ) ^ 2 / 2) := by
  obtain ⟨r1, m1, δ1, C1, hr1, hm1, hδ1, hC1, hsplit⟩ := upperCfu_amplitude_split
  obtain ⟨r2, m2, δ2, C2, hr2, hm2, hδ2, hC2, hquot⟩ := upperCfu_regularizer_quotient
  obtain ⟨r3, m3, δ3, C3, hr3, hm3, hδ3, hC3, hfac⟩ := upperCfu_amplitude_factor
  obtain ⟨r5, m5, M5, hr5, hm5, hM5, hroot⟩ := sigmaDelta_virV_preimage
  obtain ⟨b₀, εb, hb₀, hεb, hblow⟩ := B0ev_saddle_norm_lower
  obtain ⟨ε, hε, hsad⟩ := Metric.eventually_nhds_iff.mp (saddle_data.and saddle_Vs_sq)
  set rm : ℝ := min r1 (min r2 (min r3 r5)) with hrm
  have hrm0 : 0 < rm := lt_min hr1 (lt_min hr2 (lt_min hr3 hr5))
  have hrm1 : rm ≤ r1 := min_le_left _ _
  have hrm2 : rm ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrm3 : rm ≤ r3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrm5 : rm ≤ r5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r1, min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1))),
    min (min δ1 δ2) (min δ3 (min (1 / 20) (1 / (8 * C2)))),
    min (min ε (rm ^ 2)) (min rm εb), C1, C2, m5, b₀, hr1,
    lt_min hm1 (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    lt_min (lt_min hδ1 hδ2) (lt_min hδ3 (lt_min (by norm_num) (by positivity))),
    lt_min (lt_min hε (by positivity)) (lt_min hrm0 hεb), hC1, hC2, hm5, hb₀, ?_⟩
  intro a δ k ψ M Ψ Θ F ha ha0 hδ hδ₀ hη hk4 hψ hΘ1 hFd hFb hFh hFre hΘ σ
  have hk : 0 < k := by linarith
  have hmr1 : (min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1)))) * r1 ≤ m1 * r1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hr1.le
  have hmr2 : (min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1)))) * r1 ≤ m2 * r2 := by
    have : (min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1)))) ≤ m2 * r2 / r1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc _ ≤ (m2 * r2 / r1) * r1 := mul_le_mul_of_nonneg_right this hr1.le
      _ = m2 * r2 := by field_simp
  have hmr3 : (min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1)))) * r1 ≤ m3 * r3 := by
    have : (min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1)))) ≤ m3 * r3 / r1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc _ ≤ (m3 * r3 / r1) * r1 := mul_le_mul_of_nonneg_right this hr1.le
      _ = m3 * r3 := by field_simp
  have hmr5 : (min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1)))) * r1 ≤ m5 * r5 := by
    have : (min m1 (min (m2 * r2 / r1) (min (m3 * r3 / r1) (m5 * r5 / r1)))) ≤ m5 * r5 / r1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc _ ≤ (m5 * r5 / r1) * r1 := mul_le_mul_of_nonneg_right this hr1.le
      _ = m5 * r5 := by field_simp
  have hδ_1 : δ < δ1 := hδ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_2 : δ < δ2 := hδ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_3 : δ < δ3 := hδ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_20 : δ < 1 / 20 := hδ₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_C2 : δ < 1 / (8 * C2) := hδ₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hC2δ : C2 * δ ≤ 1 / 8 := by
    have := mul_lt_mul_of_pos_left hδ_C2 hC2
    rw [show C2 * (1 / (8 * C2)) = 1 / 8 by field_simp] at this
    exact this.le
  have hε_a : |a| < ε := ha0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrm_sq : |a| < rm ^ 2 := ha0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrm_a : |a| < rm := ha0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεb_a : |a| < εb := ha0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha1 : |a| < r1 := hrm_a.trans_le hrm1
  have ha2 : |a| < r2 := hrm_a.trans_le hrm2
  have ha3 : |a| < r3 := hrm_a.trans_le hrm3
  have ha5 : |a| < r5 := hrm_a.trans_le hrm5
  have hη1 : etaDelta δ < m1 * r1 := hη.trans_le hmr1
  have hη2 : etaDelta δ < m2 * r2 := hη.trans_le hmr2
  have hη3 : etaDelta δ < m3 * r3 := hη.trans_le hmr3
  have hη5 : etaDelta δ < m5 * r5 := hη.trans_le hmr5
  have hδ4 : δ < 1 / 4 := by linarith
  have hηpos : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
  obtain ⟨hσ, -, -, -, hσle⟩ := hroot a δ ha5 hηpos hη5
  have hσδ : σ ≤ δ / m5 := by
    refine hσle.trans ?_
    exact div_le_div_of_nonneg_right (etaDelta_le hδ hδ4) hm5.le
  -- the three inputs
  obtain ⟨hσ', B, Be, Bo, hBd, hBed, hBod, hBherm, hBsplit, hBeh, hBoh, hBeb, hBob, hrel⟩ :=
    hsplit a δ k ψ M Ψ F ha1 hδ hδ_1 hη1 hk hψ hFd hFb hFh
  obtain ⟨-, B', -, -, -, hVprop⟩ := hfac a δ k ψ M Ψ F ha3 hδ hδ_3 hη3 hk hψ hFd hFb
  obtain ⟨W, -, hWprop⟩ := hquot a δ ha2 hδ hδ_2 hη2
  -- the saddle point
  have hsad' := hsad (y := a) (by rw [Real.dist_eq, sub_zero]; exact hε_a)
  obtain ⟨v, hv, hV, hθ, hexp, hψ0⟩ := hsad'.1 ha
  obtain ⟨v', hv', hV', hFv, hVsim, hVspos, hVsq⟩ := hsad'.2 ha
  have hvv : v = v' := by
    have := hV.symm.trans hV'
    exact_mod_cast this
  subst hvv
  have hs : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : √(-a) < rm := by
    rw [Real.sqrt_lt' hrm0]
    have : -a = |a| := by rw [abs_of_neg ha]
    rw [this]; exact hrm_sq
  have hsb1 : ((√(-a) : ℝ) : ℂ) ∈ ball (0 : ℂ) r1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hs_lt.trans_le hrm1
  have hsb2 : ((√(-a) : ℝ) : ℂ) ∈ ball (0 : ℂ) r2 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hs_lt.trans_le hrm2
  have hsb3 : ((√(-a) : ℝ) : ℂ) ∈ ball (0 : ℂ) r3 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hs_lt.trans_le hrm3
  obtain ⟨hWC, hW1, hWid⟩ := hWprop _ hsb2
  obtain ⟨-, -, hVs⟩ := hVprop (√(-a)) hsb3
  -- B3
  obtain ⟨hB0im, hB0pos, hB3⟩ := band_identity hs hv hV hθ hexp hVs hVspos hVsq
  have hedgeFv : edgeF v = (virXPrime (a : ℂ)).re := hFv
  rw [hedgeFv] at hB3
  have hxpos : 0 < (virXPrime (a : ℂ)).re := by
    rw [← hedgeFv]
    have := lowerY_edgeF_mem hv
    have hx_gt : xiStar < edgeF v := by
      rw [← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv.le hv
    linarith [xiStar_pos]
  rw [hV] at hFre hΘ
  have hmod := upperCfu_edge_re_modulus (δ := δ) (k := k) (ψ := ψ) (σ := sigmaDelta δ a) (s := √(-a))
    (v := v) (a := a) (Θ := Θ) (F := F) (B := B ((√(-a) : ℝ) : ℂ)) (W := W ((√(-a) : ℝ) : ℂ))
    hδ (by linarith) hs hv hk hσ.le hV hθ (hrel (√(-a)) hsb1) hWid hW1 hFre hψ0 hB0im hB0pos hΘ
    (by
      obtain ⟨hε1, -⟩ := norm_hankelEps_edge_le hk v
      have : 1 / (2 * k) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk4]
      linarith only [this, hW1])
  have hcmp := upperCfu_edge_re_comparison (δ := δ) (k := k) (ψ := ψ) (σ := sigmaDelta δ a) (s := √(-a))
    (v := v) (a := a) (Θ := Θ) (F := F) (B := B ((√(-a) : ℝ) : ℂ)) (W := W ((√(-a) : ℝ) : ℂ))
    hδ (by linarith) hs hv hk hσ.le hV hθ (hrel (√(-a)) hsb1) hWid hW1 hFre hψ0 hB0im hΘ
  have hB0ev : B0ev (-(a : ℂ)) (a : ℂ) = B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ) := B0ev_eq_B0raw_saddle ha hV hexp
  have hbN : b₀ ≤ (B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ)).re := by
    have h1 := hblow a ha hεb_a
    rw [hB0ev] at h1
    have hc : B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ) = (((B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using hB0im)
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB0pos] at h1
    exact h1
  obtain ⟨hnorm, hlo, hhi⟩ := hmod
  -- `Re B(s_*) = Re B_e(-a)`
  have hq : (((√(-a) : ℝ) : ℂ)) ^ 2 = -(a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hqb : -(a : ℂ) ∈ ball (0 : ℂ) (r1 ^ 2) := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact hrm_sq.trans_le (pow_le_pow_left₀ hrm0.le hrm1 2)
  have hBe_im : (Be (-(a : ℂ))).im = 0 := by
    have h := hBeh _ hqb
    have hc : starRingEnd ℂ (-(a : ℂ)) = -(a : ℂ) := by simp
    rw [hc] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hBo_im : (Bo (-(a : ℂ))).im = 0 := by
    have h := hBoh _ hqb
    have hc : starRingEnd ℂ (-(a : ℂ)) = -(a : ℂ) := by simp
    rw [hc] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hBre : (B ((√(-a) : ℝ) : ℂ)).re = (Be (-(a : ℂ))).re := by
    rw [hBsplit, hq]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, hBo_im]
    ring
  -- the factors
  set N : ℝ := (B0raw (√(-a) : ℂ) (a : ℂ)).re with hN
  set mm : ℝ := ‖mEps δ (starRingEnd ℂ (wPt (lowerY (Upper.Saddle.edgeF v))))‖ with hmm
  have hyx : lowerY (Upper.Saddle.edgeF v) = yOfX (virXPrime (a : ℂ)).re := by rw [hedgeFv]; rfl
  obtain ⟨hu1, hu2⟩ := norm_add_I_ratio (s := √(-a)) (σ := sigmaDelta δ a) hs
  obtain ⟨hε1, hε2⟩ := norm_hankelEps_edge_le hk v
  have he2 : ‖1 + hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2))‖ ≤ 1 := hε2
  have he1 : 1 - 1 / (2 * k) ≤ ‖1 + hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2)))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hs2 : (√(-a)) ^ 2 = -a := Real.sq_sqrt (by linarith)
  have hmm0 : 0 ≤ mm := norm_nonneg _
  have hW1' : ‖W ((√(-a) : ℝ) : ℂ) - 1‖ ≤ C2 * δ := hWC
  have hk2 : 1 / (2 * k) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk4]
  have hQ0 : 0 ≤ 2 * (‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k)) + Θ := by
    have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans hΘ
    positivity
  have hQ1 : 2 * (‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k)) + Θ ≤ 2 * (C2 * δ + 1 / (2 * k)) + Θ := by linarith
  have hQb : 2 * (C2 * δ + 1 / (2 * k)) + Θ ≤ 1 := by linarith
  set Qs : ℝ := 2 * (‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k)) + Θ with hQs
  set Qb : ℝ := 2 * (C2 * δ + 1 / (2 * k)) + Θ with hQb'
  have hQsq : Qs ^ 2 ≤ Qb ^ 2 := pow_le_pow_left₀ hQ0 hQ1 2
  have hBn : ‖B ((√(-a) : ℝ) : ℂ)‖ = N * (((‖((√(-a) : ℝ) : ℂ) + (sigmaDelta δ a : ℝ) * Complex.I‖ ^ (1 / 2 : ℝ) / √(√(-a))) *
      mm) * ‖1 + hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2))‖) := by
    rw [hnorm]
  set u : ℝ := ‖((√(-a) : ℝ) : ℂ) + (sigmaDelta δ a : ℝ) * Complex.I‖ ^ (1 / 2 : ℝ) / √(√(-a)) with hu
  set e : ℝ := ‖1 + hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2))‖ with he
  have hBnn : 0 ≤ ‖B ((√(-a) : ℝ) : ℂ)‖ := norm_nonneg _
  have hlo' : N * mm * (u * e) * (1 - Qb ^ 2 / 2) ≤ (Be (-(a : ℂ))).re := by
    rw [← hBre]
    have h1 : ‖B ((√(-a) : ℝ) : ℂ)‖ * (1 - Qb ^ 2 / 2) ≤ ‖B ((√(-a) : ℝ) : ℂ)‖ * (1 - Qs ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hQsq]) hBnn
    have h2 : N * mm * (u * e) = ‖B ((√(-a) : ℝ) : ℂ)‖ := by rw [hBn]; ring
    rw [h2]
    exact h1.trans hlo
  have hhi' : (Be (-(a : ℂ))).re ≤ N * mm * (u * e) := by
    rw [← hBre]
    have h2 : N * mm * (u * e) = ‖B ((√(-a) : ℝ) : ℂ)‖ := by rw [hBn]; ring
    rw [h2]; exact hhi
  have hu2' : u ≤ 1 + sigmaDelta δ a ^ 2 / (2 * (-a)) := by rw [← hs2]; exact hu2
  have hfin := band_algebra (Nm := N * mm) (u := u) (e := e) (κ := 1 / (2 * k)) (q := Qb ^ 2 / 2)
    (μ := sigmaDelta δ a ^ 2 / (2 * (-a))) (R := (Be (-(a : ℂ))).re) (mul_nonneg hB0pos.le hmm0) hu1 hu2'
    (by have : 0 < -a := by linarith
        positivity) he1 he2 (by linarith) (by positivity) (by nlinarith only [hQb, hQ0, hQ1]) (by positivity) hlo' hhi'
  have hmm_half : 1 / 2 ≤ mm * (1 + sigmaDelta δ a ^ 2 / (2 * (-a))) := by
    have hB0n : ‖B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ)‖ = N := by
      have hc : B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ) = (N : ℂ) := Complex.ext rfl (by simpa using hB0im)
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB0pos]
    rw [hB0n, hBre] at hcmp
    have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans hΘ
    have hε1 : (‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k)) * (1 + Θ) + Θ ^ 2 / 2 ≤ 1 / 2 := by
      have h1 : ‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k) ≤ 1 / 4 := by linarith only [hW1', hC2δ, hk2]
      have h2 : (‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k)) * (1 + Θ) ≤ 1 / 4 * (5 / 4) :=
        mul_le_mul h1 (by linarith only [hΘ1]) (by linarith only [hΘ0]) (by norm_num)
      nlinarith only [h2, hΘ0, hΘ1]
    have hNre : N / 2 ≤ (Be (-(a : ℂ))).re := by
      have := (abs_le.mp hcmp).1
      have hmul : N * ((‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k)) * (1 + Θ) + Θ ^ 2 / 2) ≤ N * (1 / 2) :=
        mul_le_mul_of_nonneg_left hε1 hB0pos.le
      linarith only [this, hmul]
    have h3 : N / 2 ≤ N * mm * (1 + sigmaDelta δ a ^ 2 / (2 * (-a))) := by
      refine hNre.trans (hhi'.trans ?_)
      have hμ : 0 ≤ sigmaDelta δ a ^ 2 / (2 * (-a)) := by
        have : 0 < -a := by linarith
        positivity
      have : u * e ≤ 1 + sigmaDelta δ a ^ 2 / (2 * (-a)) := by nlinarith only [hu1, hu2', he2, he1, hk2, hμ]
      exact mul_le_mul_of_nonneg_left this (mul_nonneg hB0pos.le hmm0)
    have h4 : N * (1 / 2) ≤ N * (mm * (1 + sigmaDelta δ a ^ 2 / (2 * (-a)))) := by linarith only [h3]
    exact le_of_mul_le_mul_left h4 hB0pos
  refine ⟨hσ, hσδ, B, Be, Bo, hBd, hBed, hBod, hBsplit, hBeb, hrel, hxpos, hbN, ?_, hB3, ?_⟩
  · rw [hyx] at hmm; rw [hmm] at hmm_half; exact hmm_half
  · rw [hyx] at hmm
    rw [hmm] at hfin
    calc _ ≤ _ := hfin
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_band_Be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_band_Be

end FormalResearch.ModularBootstrap.FiveTerm
