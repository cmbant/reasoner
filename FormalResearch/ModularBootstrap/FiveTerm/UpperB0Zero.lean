module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreClause

/-!
# The `B0ev` clause at the tip `a = 0` (C11 (2), `cts:regI-vdC`; `E4`, clause at `x = ξ_*`)

At `a = 0` the band saddle `s_* = √(-a)` degenerates to `0` and `B0ev(0; 0)` is the removable limit `B_0(0; 0) = L > 0`
(`B0_zero_zero_pos`).  The complex edge comparison `‖B - B0raw‖ ≤ ‖B0raw‖ (‖W - 1‖ + 1/(2k) + |ϑ|)`,
`ϑ = s(ψ_0 - ψ) - Im F(b)`, is the linear version of `upperCfu_edge_re_comparison`; letting `s → 0⁺` the phase `ϑ → 0`
(because `F(i/2) = 0`), so that the tip value obeys `‖B_e(0) - B_{0,ev}(0; 0)‖ ≤ B_{0,ev}(0;0) (C δ + 1/(2k))` with *no*
phase loss, for every bounded `ψ`; the shift `â = ψ/c` then costs `(4K/r²)|ψ|/c` (Cauchy bound).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **Complex edge comparison** (the linear version of `upperCfu_edge_re_comparison`):
`‖B - B0raw(s; a)‖ ≤ ‖B0raw(s; a)‖ (‖W - 1‖ + 1/(2k) + |ϑ|)`, `ϑ = s (ψ_0(a) - ψ) - Im F(b)`, at a real-edge point
(`s > 0`, `V(s; a) = v > 0`) with `Re F(b) = 0`.  Class: proved. -/
theorem upperCfu_edge_complex_comparison {δ k ψ σ s v a : ℝ} {F : ℂ → ℂ} {B W : ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hs : 0 < s) (hv : 0 < v) (hk : 0 < k) (hσ : 0 ≤ σ)
    (hV : virV (s : ℂ) (a : ℂ) = (v : ℂ))
    (hθ : virThetaOutC (v : ℂ) = (thetaOut (lowerY (Upper.Saddle.edgeF v)) : ℂ))
    (hrel : B * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
      starRingEnd ℂ (upperAmp δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
        deriv (fun t => virV t (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * ψ * s)))
    (hW : ((2 / (2 - δ) : ℝ) : ℂ) * yVirC (virV (s : ℂ) (a : ℂ)) * ((s : ℂ) + σ * Complex.I) =
      (s : ℂ) * (yVirC (virV (s : ℂ) (a : ℂ)) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I) * W)
    (hW1 : ‖W - 1‖ < 1 / 2)
    (hFre : (F ((v : ℂ) + Complex.I / 2)).re = 0) (hψ0 : (virPsi 0 (a : ℂ)).im = 0) :
    ‖B - B0raw (s : ℂ) (a : ℂ)‖ ≤ ‖B0raw (s : ℂ) (a : ℂ)‖ *
      (‖W - 1‖ + 1 / (2 * k) +
        |s * ((virPsi 0 (a : ℂ)).re - ψ) - (F ((v : ℂ) + Complex.I / 2)).im|) := by
  have hmain := amplitude_eq_B0raw_mul (F := F) (B := B) hδ0 hδ1 hs hv hV hθ hrel
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
  have hy := lowerY_edgeF_mem hv
  set y : ℝ := lowerY (Upper.Saddle.edgeF v) with hydef
  have hζ : zetaD b = starRingEnd ℂ (wPt y) := by
    have := zetaD_edge_eq_conj_wPt hy
    rw [(edge_chart_real hv).1] at this
    exact this
  have hy_c : yVirC (v : ℂ) = (y : ℂ) := yVirC_ofReal_nonneg hv.le
  have hW' : ((2 / (2 - δ) : ℝ) : ℂ) * (y : ℂ) * ((s : ℂ) + σ * Complex.I) =
      (s : ℂ) * ((y : ℂ) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I) * W := by
    rw [hV, hy_c] at hW; exact hW
  have hρ := regQuot_close hs hσ hy hδ0 (by linarith) hζ hW' hW1
  obtain ⟨hε, hε1⟩ := norm_hankelEps_edge_le hk v
  have hψ0c : virPsi 0 (a : ℂ) = (((virPsi 0 (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hψ0)
  set ϑ : ℝ := s * ((virPsi 0 (a : ℂ)).re - ψ) - (F b).im with hϑ
  have hFc : F b = ((F b).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hFre]
  have hphase : starRingEnd ℂ (Complex.exp (F b)) * Complex.exp (Complex.I * s * (virPsi 0 (a : ℂ) - ψ)) =
      Complex.exp (Complex.I * (ϑ : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [hψ0c, hϑ]
    conv_lhs => rw [hFc]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  set u : ℂ := regQuot δ σ s b * starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) with hu
  have hBeq : B = B0raw (s : ℂ) (a : ℂ) * (u * Complex.exp (Complex.I * (ϑ : ℂ))) := by
    rw [hmain, ← hphase, map_mul]
    rw [hu]; ring
  have hu1 : ‖u - 1‖ ≤ ‖W - 1‖ + 1 / (2 * k) := by
    have e : u - 1 = (regQuot δ σ s b - 1) * starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) +
        (starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) - 1) := by rw [hu]; ring
    have hc : starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) - 1 = starRingEnd ℂ (hankelEps ((k : ℂ) * b)) := by
      simp only [map_add, map_one]; ring
    rw [e, hc]
    calc ‖(regQuot δ σ s b - 1) * starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) +
          starRingEnd ℂ (hankelEps ((k : ℂ) * b))‖
        ≤ ‖regQuot δ σ s b - 1‖ * ‖starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b))‖ +
          ‖starRingEnd ℂ (hankelEps ((k : ℂ) * b))‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ‖W - 1‖ * 1 + 1 / (2 * k) := by
          rw [Complex.norm_conj, Complex.norm_conj]
          gcongr
      _ = ‖W - 1‖ + 1 / (2 * k) := by ring
  have hdiff : B - B0raw (s : ℂ) (a : ℂ) =
      B0raw (s : ℂ) (a : ℂ) * ((u - 1) * Complex.exp (Complex.I * (ϑ : ℂ)) +
        (Complex.exp (Complex.I * (ϑ : ℂ)) - 1)) := by
    rw [hBeq]; ring
  rw [hdiff, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖(u - 1) * Complex.exp (Complex.I * (ϑ : ℂ)) + (Complex.exp (Complex.I * (ϑ : ℂ)) - 1)‖
      ≤ ‖u - 1‖ * ‖Complex.exp (Complex.I * (ϑ : ℂ))‖ + ‖Complex.exp (Complex.I * (ϑ : ℂ)) - 1‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ (‖W - 1‖ + 1 / (2 * k)) * 1 + |ϑ| := by
        rw [Complex.norm_exp_I_mul_ofReal]
        have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ϑ)
        rw [Real.norm_eq_abs] at h1
        rw [mul_one]
        linarith
    _ = ‖W - 1‖ + 1 / (2 * k) + |ϑ| := by ring

/-- **The `B0ev` clause of `C_pre` at the tip `a = 0`** (C11 (2), `cts:regI-vdC`; `E4` at `x = ξ_*`).  For `a = 0`,
every bounded real phase `ψ` (`|ψ| ≤ Ψ`) and comb remainder `F` with `F(i/2) = 0`, purely imaginary on `E_+`, Hermitian
and `‖F‖ ≤ M` near `i/2`, the amplitude split of `upperCfu_amplitude_split` satisfies
`‖B_e(0) - B_{0,ev}(0; 0)‖ ≤ B_{0,ev}(0;0) (C₂ δ + 1/(2k))` and, at `â = ψ/c`,
`‖B_e(-â) - B_{0,ev}(0; 0)‖ ≤ B_{0,ev}(0;0)(C₂ δ + 1/(2k)) + (4 C₁ e^{M+Ψ r}/r²)(Ψ/c)`.
There is no `Θ` term: `F(i/2) = 0` makes the edge phase vanish at `s = 0`.  Class: proved. -/
theorem upperCfu_Cpre_clause_zero :
    ∃ r m δ₀ C₂ C₁ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < C₂ ∧ 0 < C₁ ∧
      ∀ (a δ k ψ M Ψ c : ℝ) (F : ℂ → ℂ), a = 0 → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k → 0 < c →
        |ψ| ≤ Ψ → 4 * Ψ ≤ c * r ^ 2 →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        F (Complex.I / 2) = 0 → (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        0 < sigmaDelta δ a ∧ ∃ B Be Bo : ℂ → ℂ, DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          DifferentiableOn ℂ Be (ball (0 : ℂ) (r ^ 2)) ∧ DifferentiableOn ℂ Bo (ball (0 : ℂ) (r ^ 2)) ∧
          (∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2)) ∧
          (∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + sigmaDelta δ a * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s))) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖Be q‖ ≤ C₁ * Real.exp (M + Ψ * r)) ∧
          ‖Be (-(a : ℂ)) - B0ev (-(a : ℂ)) (a : ℂ)‖ ≤ ‖B0ev (-(a : ℂ)) (a : ℂ)‖ * (C₂ * δ + 1 / (2 * k)) ∧
          ‖Be (-(((a + ψ / c : ℝ)) : ℂ)) - B0ev (-(a : ℂ)) (a : ℂ)‖ ≤
            ‖B0ev (-(a : ℂ)) (a : ℂ)‖ * (C₂ * δ + 1 / (2 * k)) +
              4 * (C₁ * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) := by
  obtain ⟨r1, m1, δ1, C1, hr1, hm1, hδ1, hC1, hsplit⟩ := upperCfu_amplitude_split
  obtain ⟨r2, m2, δ2, C2, hr2, hm2, hδ2, hC2, hquot⟩ := upperCfu_regularizer_quotient
  obtain ⟨r3, m3, δ3, C3, hr3, hm3, hδ3, hC3, hfac⟩ := upperCfu_amplitude_factor
  obtain ⟨L, hL, hB00, hB0ev0, ht⟩ := B0_zero_zero_pos
  set rm : ℝ := min r1 (min r2 r3) with hrm
  have hrm0 : 0 < rm := lt_min hr1 (lt_min hr2 hr3)
  have hrm1 : rm ≤ r1 := min_le_left _ _
  have hrm2 : rm ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrm3 : rm ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r1, min m1 (min (m2 * r2 / r1) (m3 * r3 / r1)), min (min δ1 δ2) (min δ3 (1 / 20)), C2, C1,
    hr1, lt_min hm1 (lt_min (by positivity) (by positivity)),
    lt_min (lt_min hδ1 hδ2) (lt_min hδ3 (by norm_num)), hC2, hC1, ?_⟩
  intro a δ k ψ M Ψ c F ha hδ hδ₀ hη hk hc hψ hΨc hFd hFb hFh hF0 hFre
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
  have hδ10 : δ < 1 / 10 := by linarith
  have hη1 : etaDelta δ < m1 * r1 := hη.trans_le hmr1
  have hη2 : etaDelta δ < m2 * r2 := hη.trans_le hmr2
  have hη3 : etaDelta δ < m3 * r3 := hη.trans_le hmr3
  have ha1 : |a| < r1 := by rw [ha, abs_zero]; exact hr1
  have ha2 : |a| < r2 := by rw [ha, abs_zero]; exact hr2
  have ha3 : |a| < r3 := by rw [ha, abs_zero]; exact hr3
  obtain ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBherm, hBsplit, hBeh, hBoh, hBeb, hBob, hrel⟩ :=
    hsplit a δ k ψ M Ψ F ha1 hδ hδ_1 hη1 hk hψ hFd hFb hFh
  obtain ⟨-, B', -, -, -, hVprop⟩ := hfac a δ k ψ M Ψ F ha3 hδ hδ_3 hη3 hk hψ hFd hFb
  obtain ⟨W, -, hWprop⟩ := hquot a δ ha2 hδ hδ_2 hη2
  subst ha
  refine ⟨hσ, B, Be, Bo, hBd, hBed, hBod, hBsplit, hrel, hBeb, ?_⟩
  -- `B(0) = B_e(0)`
  have hB0 : B 0 = Be 0 := by simpa using hBsplit 0
  -- limits along the positive ray
  have hray := tendsto_real_ray
  have hV0 : Tendsto (fun s : ℝ => virV (s : ℂ) 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := tendsto_virV_nhds.comp hray
    simpa only [Function.comp_def] using this
  have hv0 : Tendsto (fun s : ℝ => (virV (s : ℂ) 0).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp hV0
    simpa only [Function.comp_def, Complex.zero_re] using this
  have hU0 : Tendsto (fun s : ℝ => virU ((s : ℂ) ^ 2) 0) (𝓝[>] (0 : ℝ)) (𝓝 ((virU0 : ℝ) : ℂ)) := by
    have := tendsto_virU_nhds.comp hray
    simpa only [Function.comp_def] using this
  have hUre : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < (virU ((s : ℂ) ^ 2) 0).re := by
    have := (Complex.continuous_re.tendsto _).comp hU0
    simp only [Function.comp_def, Complex.ofReal_re] at this
    exact this.eventually_const_lt virU0_pos
  have hθev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (virV (s : ℂ) 0).re →
      virThetaOutC (((virV (s : ℂ) 0).re : ℝ) : ℂ) =
        (thetaOut (lowerY (Upper.Saddle.edgeF (virV (s : ℂ) 0).re)) : ℂ) :=
    hv0.eventually virThetaOutC_ofReal_nonneg
  have hsrm : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < rm :=
    (eventually_lt_nhds hrm0).filter_mono nhdsWithin_le_nhds
  have hψ0 : (virPsi 0 (((0 : ℝ)) : ℂ)).im = 0 := by
    have h := virPsi_conj_zero.self_of_nhds
    rw [map_zero] at h
    rw [Complex.ofReal_zero]
    exact Complex.conj_eq_iff_im.mp h.symm
  have hmain : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      ‖B (s : ℂ) - B0raw (s : ℂ) (((0 : ℝ)) : ℂ)‖ ≤ ‖B0raw (s : ℂ) (((0 : ℝ)) : ℂ)‖ *
        (C2 * δ + 1 / (2 * k) +
          |s * ((virPsi 0 (((0 : ℝ)) : ℂ)).re - ψ) - (F (((virV (s : ℂ) 0).re : ℂ) + Complex.I / 2)).im|) := by
    filter_upwards [self_mem_nhdsWithin, hsrm, hUre, hθev] with s hs0 hsr hU hθ
    have hs : 0 < s := hs0
    have hsb1 : (s : ℂ) ∈ ball (0 : ℂ) r1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hsr.trans_le hrm1
    have hsb2 : (s : ℂ) ∈ ball (0 : ℂ) r2 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hsr.trans_le hrm2
    have hsb3 : (s : ℂ) ∈ ball (0 : ℂ) r3 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hsr.trans_le hrm3
    obtain ⟨-, hVim, -⟩ := hVprop s hsb3
    set v : ℝ := (virV (s : ℂ) 0).re with hvdef
    have hVc : virV (s : ℂ) (((0 : ℝ)) : ℂ) = (v : ℂ) := by
      rw [Complex.ofReal_zero]
      exact Complex.ext rfl (by simpa using hVim)
    have hvpos : 0 < v := by
      have h1 : virV (s : ℂ) 0 = (s : ℂ) * virU ((s : ℂ) ^ 2) 0 := virV_eq_mul_virU _ _
      rw [hvdef, h1, Complex.re_ofReal_mul]
      exact mul_pos hs hU
    obtain ⟨hWC, hW1, hWid⟩ := hWprop (s : ℂ) hsb2
    have hcmp := upperCfu_edge_complex_comparison (δ := δ) (k := k) (ψ := ψ) (σ := sigmaDelta δ 0) (s := s)
      (v := v) (a := 0) (F := F) (B := B s) (W := W s) hδ hδ10 hs hvpos hk hσ.le hVc (hθ hvpos.le)
      (hrel s hsb1) hWid hW1 (hFre v) hψ0
    refine hcmp.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith
  simp only [Complex.ofReal_zero] at hmain
  -- passage `s → 0⁺`
  have hB0raw : Tendsto (fun s : ℝ => B0raw (s : ℂ) 0) (𝓝[>] (0 : ℝ)) (𝓝 (L : ℂ)) := by
    have := ht.comp hray
    simpa only [Function.comp_def] using this
  have hBc : Tendsto (fun s : ℝ => B (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (B 0)) := by
    have hcont : ContinuousAt B 0 :=
      hBd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr1))
    have h0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp h0
  have hFc : ContinuousAt F (Complex.I / 2) :=
    hFd.continuousOn.continuousAt (ball_mem_nhds _ (by norm_num))
  have hϑ : Tendsto (fun s : ℝ =>
      |s * ((virPsi 0 (((0 : ℝ)) : ℂ)).re - ψ) - (F (((virV (s : ℂ) 0).re : ℂ) + Complex.I / 2)).im|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s * ((virPsi 0 (((0 : ℝ)) : ℂ)).re - ψ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (tendsto_id.mul_const ((virPsi 0 (((0 : ℝ)) : ℂ)).re - ψ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := (0 : ℝ)))
      simpa using this
    have h2 : Tendsto (fun s : ℝ => ((virV (s : ℂ) 0).re : ℂ) + Complex.I / 2) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.I / 2)) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp hv0).add_const (Complex.I / 2)
      simpa [Function.comp_def] using this
    have h3 := (Complex.continuous_im.tendsto _).comp (hFc.tendsto.comp h2)
    rw [hF0] at h3
    have h4 := (h1.sub h3).abs
    simpa [Function.comp_def] using h4
  have hlim := le_of_tendsto_of_tendsto (hBc.sub hB0raw).norm
    (hB0raw.norm.mul ((tendsto_const_nhds (x := C2 * δ + 1 / (2 * k))).add hϑ)) hmain
  simp only [add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL] at hlim
  have hB00' : B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ) = (L : ℂ) := by
    rw [Complex.ofReal_zero, neg_zero]; exact hB0ev0
  have hnorm0 : ‖Be (-(((0 : ℝ)) : ℂ)) - B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖ ≤
      ‖B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖ * (C2 * δ + 1 / (2 * k)) := by
    rw [hB00', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, Complex.ofReal_zero, neg_zero, ← hB0]
    exact hlim
  refine ⟨hnorm0, ?_⟩
  -- the shift `â = ψ / c`
  have hâ : ‖-(((0 + ψ / c : ℝ)) : ℂ)‖ ≤ r1 ^ 2 / 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, zero_add, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    nlinarith [hψ, hΨc]
  have h0' : ‖-(((0 : ℝ)) : ℂ)‖ ≤ r1 ^ 2 / 2 := by simp; positivity
  have hlip := norm_sub_le_of_ball (by positivity : (0 : ℝ) < r1 ^ 2) hBed hBeb hâ h0'
  have hdiff : ‖(-(((0 + ψ / c : ℝ)) : ℂ)) - (-(((0 : ℝ)) : ℂ))‖ ≤ Ψ / c := by
    have : (-(((0 + ψ / c : ℝ)) : ℂ)) - (-(((0 : ℝ)) : ℂ)) = -((ψ / c : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right hψ hc.le
  have hshift : ‖Be (-(((0 + ψ / c : ℝ)) : ℂ)) - Be (-(((0 : ℝ)) : ℂ))‖ ≤
      4 * (C1 * Real.exp (M + Ψ * r1)) / r1 ^ 2 * (Ψ / c) :=
    hlip.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
  calc ‖Be (-(((0 + ψ / c : ℝ)) : ℂ)) - B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖
      ≤ ‖Be (-(((0 + ψ / c : ℝ)) : ℂ)) - Be (-(((0 : ℝ)) : ℂ))‖ +
        ‖Be (-(((0 : ℝ)) : ℂ)) - B0ev (-(((0 : ℝ)) : ℂ)) (((0 : ℝ)) : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_edge_complex_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_edge_complex_comparison

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_Cpre_clause_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_Cpre_clause_zero

end FormalResearch.ModularBootstrap.FiveTerm
