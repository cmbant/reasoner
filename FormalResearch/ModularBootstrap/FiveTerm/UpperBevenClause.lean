module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHermitian

/-!
# The `B0ev` clause of C11 (2) at the band saddle (`cts:regI-vdC`)

`|C_pre - 2√(2/(3x)) Re B_{0,ev}(-a; a)| ≤ C(δ + c⁻¹)(…)` reduces to point values at the real saddle
`s_* = √(-a)`: `B_even(-a; a) = Re B(s_*)` (Hermitian symmetry, `upperCfu_amplitude_split`) and the exact edge
identity `ampFix_edge_identity` turns the comparison with `B0ev(-a; a) = B0raw(s_*; a)` (`B0ev_eq_B0raw_saddle`) into
the four visible factors of `amplitude_eq_B0raw_mul`: the regulariser quotient (`regQuot_close`, `≤ C δ`), the Hankel
factor (`≤ 1/(2k)`), the comb remainder (purely imaginary on the edge) and the phase shift (quadratic).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **The `B0ev` clause at the saddle** (C11 (2), `cts:regI-vdC`).  For `a < 0` small the amplitude split of
`upperCfu_amplitude_split` satisfies
`|Re B_e(-a) - Re B_{0,ev}(-a; a)| ≤ |B_{0,ev}(-a; a)| ((C₁ δ + 1/(2k))(1 + Θ) + Θ²/2)`, and `B_{0,ev}(-a; a)` is real,
provided the comb remainder `F` is purely imaginary at the saddle edge point `b_* = V(s_*; a) + i/2`
(`Re Φ̃ = 0` on `E_+`) and the total phase `s_*(ψ_0(a) - ψ) - Im F(b_*)` is at most `Θ` in modulus
(`ψ = ψ^up_δ(a)`: `|ψ - ψ_0| ≤ C δ`; `|Im F(b_*)| ≤ C λ`).  Class: proved (no unproved input beyond the stated
hypotheses; the Hermitian symmetry `F(-b̄) = conj F(b)` is the hypothesis of `upperCfu_amplitude_split`). -/
theorem upperCfu_Be_B0ev_clause :
    ∃ r m δ₀ a₀ C C₁ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < a₀ ∧ 0 < C ∧ 0 < C₁ ∧
      ∀ (a δ k ψ M Ψ Θ : ℝ) (F : ℂ → ℂ), a < 0 → |a| < a₀ → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k →
        |ψ| ≤ Ψ → DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).re = 0 →
        |√(-a) * ((virPsi 0 (a : ℂ)).re - ψ) - (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).im| ≤ Θ →
        let σ := sigmaDelta δ a
        0 < σ ∧ ∃ B Be Bo : ℂ → ℂ, DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          DifferentiableOn ℂ Be (ball (0 : ℂ) (r ^ 2)) ∧ DifferentiableOn ℂ Bo (ball (0 : ℂ) (r ^ 2)) ∧
          (∀ s ∈ ball (0 : ℂ) r, B (-starRingEnd ℂ s) = starRingEnd ℂ (B s)) ∧
          (∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2)) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), Be (starRingEnd ℂ q) = starRingEnd ℂ (Be q)) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), Bo (starRingEnd ℂ q) = starRingEnd ℂ (Bo q)) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖Be q‖ ≤ C * Real.exp (M + Ψ * r)) ∧
          (∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ q : ℂ, ‖q‖ ≤ ρ ^ 2 → ‖Bo q‖ ≤ C * Real.exp (M + Ψ * r) / ρ) ∧
          (∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s))) ∧
          (B0ev (-(a : ℂ)) (a : ℂ)).im = 0 ∧
          |(Be (-(a : ℂ))).re - (B0ev (-(a : ℂ)) (a : ℂ)).re| ≤
            ‖B0ev (-(a : ℂ)) (a : ℂ)‖ * ((C₁ * δ + 1 / (2 * k)) * (1 + Θ) + Θ ^ 2 / 2) := by
  obtain ⟨r1, m1, δ1, C1, hr1, hm1, hδ1, hC1, hsplit⟩ := upperCfu_amplitude_split
  obtain ⟨r2, m2, δ2, C2, hr2, hm2, hδ2, hC2, hquot⟩ := upperCfu_regularizer_quotient
  obtain ⟨r3, m3, δ3, C3, hr3, hm3, hδ3, hC3, hfac⟩ := upperCfu_amplitude_factor
  obtain ⟨ε, hε, hsad⟩ := Metric.eventually_nhds_iff.mp saddle_data
  set rm : ℝ := min r1 (min r2 r3) with hrm
  have hrm0 : 0 < rm := lt_min hr1 (lt_min hr2 hr3)
  have hrm1 : rm ≤ r1 := min_le_left _ _
  have hrm2 : rm ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrm3 : rm ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r1, min m1 (min (m2 * r2 / r1) (m3 * r3 / r1)), min (min δ1 δ2) (min δ3 (1 / 20)),
    min (min ε (rm ^ 2)) rm, C1, C2, hr1, lt_min hm1 (lt_min (by positivity) (by positivity)),
    lt_min (lt_min hδ1 hδ2) (lt_min hδ3 (by norm_num)), lt_min (lt_min hε (by positivity)) hrm0, hC1, hC2, ?_⟩
  intro a δ k ψ M Ψ Θ F ha ha0 hδ hδ₀ hη hk hψ hFd hFb hFh hFre hΘ σ
  have hmr1 : (min m1 (min (m2 * r2 / r1) (m3 * r3 / r1))) * r1 ≤ m1 * r1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hr1.le
  have hmr2 : (min m1 (min (m2 * r2 / r1) (m3 * r3 / r1))) * r1 ≤ m2 * r2 := by
    have : (min m1 (min (m2 * r2 / r1) (m3 * r3 / r1))) ≤ m2 * r2 / r1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc (min m1 (min (m2 * r2 / r1) (m3 * r3 / r1))) * r1 ≤ (m2 * r2 / r1) * r1 :=
          mul_le_mul_of_nonneg_right this hr1.le
      _ = m2 * r2 := by field_simp
  have hmr3 : (min m1 (min (m2 * r2 / r1) (m3 * r3 / r1))) * r1 ≤ m3 * r3 := by
    have : (min m1 (min (m2 * r2 / r1) (m3 * r3 / r1))) ≤ m3 * r3 / r1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (min m1 (min (m2 * r2 / r1) (m3 * r3 / r1))) * r1 ≤ (m3 * r3 / r1) * r1 :=
          mul_le_mul_of_nonneg_right this hr1.le
      _ = m3 * r3 := by field_simp
  have hδ_1 : δ < δ1 := hδ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_2 : δ < δ2 := hδ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_3 : δ < δ3 := hδ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_20 : δ < 1 / 20 := hδ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε_a : |a| < ε := ha0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrm_sq : |a| < rm ^ 2 := ha0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrm_a : |a| < rm := ha0.trans_le (min_le_right _ _)
  have ha1 : |a| < r1 := hrm_a.trans_le hrm1
  have ha2 : |a| < r2 := hrm_a.trans_le hrm2
  have ha3 : |a| < r3 := hrm_a.trans_le hrm3
  have hη1 : etaDelta δ < m1 * r1 := hη.trans_le hmr1
  have hη2 : etaDelta δ < m2 * r2 := hη.trans_le hmr2
  have hη3 : etaDelta δ < m3 * r3 := hη.trans_le hmr3
  -- the three inputs
  obtain ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBherm, hBsplit, hBeh, hBoh, hBeb, hBob, hrel⟩ :=
    hsplit a δ k ψ M Ψ F ha1 hδ hδ_1 hη1 hk hψ hFd hFb hFh
  obtain ⟨-, B', -, -, -, hVprop⟩ := hfac a δ k ψ M Ψ F ha3 hδ (hδ_3) hη3 hk hψ hFd hFb
  obtain ⟨W, -, hWprop⟩ := hquot a δ ha2 hδ hδ_2 hη2
  -- the saddle point
  have hsad' := hsad (y := a) (by rw [Real.dist_eq, sub_zero]; exact hε_a) ha
  obtain ⟨v, hv, hV, hθ, hexp, hψ0⟩ := hsad'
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
  have hB0 : (B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ)).im = 0 :=
    B0raw_real_of_phase_one hs hv hV hθ hexp hVs
  have hB0ev : B0ev (-(a : ℂ)) (a : ℂ) = B0raw ((√(-a) : ℝ) : ℂ) (a : ℂ) :=
    B0ev_eq_B0raw_saddle ha hV hexp
  rw [hV] at hFre hΘ
  have hcmp := upperCfu_edge_re_comparison (δ := δ) (k := k) (ψ := ψ) (σ := sigmaDelta δ a) (s := √(-a))
    (v := v) (a := a) (Θ := Θ) (F := F) (B := B ((√(-a) : ℝ) : ℂ)) (W := W ((√(-a) : ℝ) : ℂ))
    hδ (by linarith) hs hv hk hσ.le hV hθ (hrel (√(-a)) hsb1) hWid hW1 hFre hψ0 hB0 hΘ
  -- `Re B(s_*) = Re B_e(-a)` by Hermitian symmetry of `B_e`, `B_o`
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
  refine ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBherm, hBsplit, hBeh, hBoh, hBeb, hBob, hrel, ?_, ?_⟩
  · rw [hB0ev]; exact hB0
  · rw [hB0ev, ← hBre]
    refine hcmp.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans hΘ
    have h1 : ‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k) ≤ C2 * δ + 1 / (2 * k) := by linarith
    have h2 : (‖W ((√(-a) : ℝ) : ℂ) - 1‖ + 1 / (2 * k)) * (1 + Θ) ≤ (C2 * δ + 1 / (2 * k)) * (1 + Θ) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_Be_B0ev_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_Be_B0ev_clause

end FormalResearch.ModularBootstrap.FiveTerm
