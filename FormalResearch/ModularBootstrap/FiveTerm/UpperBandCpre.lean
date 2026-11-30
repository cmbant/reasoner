module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandBe
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreClause

/-!
# The band clause of `C_pre` at `â = a + ψ^up_δ(a)/c`, modulus form (`E4`, `chi1 ≤ x`; `cts:regI-vdC`)

`upperCfu_band_Cpre_neg` is the band analogue of `upperCfu_Cpre_clause_neg`: with the saddle-linear phase `ψ = ψ^up_δ(a)`
(`psiUp`, `|ψ - ψ_0| ≤ C δ`), `Θ = C_ψ δ + M` and the shift `â - a = ψ/c` (Cauchy bound on `B_e`), for `a < 0` small and `k ≥ 4`,
`|Re B_e(-â) - N m| ≤ N m (σ²/(2(-a)) + 1/(2k) + (C_q δ + 1/k + M)²/2) + K₁ e^M/c`,
`N = B0raw(s_*; a) > 0` (`band_identity`), `m = ‖m_δ(e^{-iψ(x)})‖` (`combAmp_mul_Rdel`), `σ = σ_δ(a) ≤ δ/m_σ`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **The band clause of `C_pre` at `â`, `a < 0` side** (`E4`, `chi1 ≤ x`; modulus form).  See the module docstring.  Class: proved;
no input beyond the stated hypotheses (`F` is the comb remainder of `upperCfu_comb_data`). -/
theorem upperCfu_band_Cpre_neg :
    ∃ r m δ₀ a₀ Ψ Cq mσ K₀ K₁ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < a₀ ∧ 0 ≤ Ψ ∧ 0 < Cq ∧ 0 < mσ ∧ 0 < K₀ ∧ 0 ≤ K₁ ∧
      ∀ (a δ k c M : ℝ) (F : ℂ → ℂ), a < 0 → |a| < a₀ → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 4 ≤ k →
        0 < c → 4 * Ψ ≤ c * r ^ 2 → M ≤ 1 / 8 →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        0 < sigmaDelta δ a ∧ sigmaDelta δ a ≤ δ / mσ ∧ ∃ B Be Bo : ℂ → ℂ, DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          DifferentiableOn ℂ Be (ball (0 : ℂ) (r ^ 2)) ∧ DifferentiableOn ℂ Bo (ball (0 : ℂ) (r ^ 2)) ∧
          (∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2)) ∧
          (∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + sigmaDelta δ a * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * psiUp δ a * s))) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖Be q‖ ≤ K₀ * Real.exp M) ∧
          0 < (virXPrime (a : ℂ)).re ∧ 0 < (B0raw (√(-a) : ℂ) (a : ℂ)).re ∧
          2 * √(2 * π / (3 * (virXPrime (a : ℂ)).re)) * (B0raw (√(-a) : ℂ) (a : ℂ)).re / √(-a) =
            8 * (1 - yOfX (virXPrime (a : ℂ)).re ^ 2) / (yOfX (virXPrime (a : ℂ)).re *
              (1 + yOfX (virXPrime (a : ℂ)).re ^ 2) ^ 2 * Wslit (yOfX (virXPrime (a : ℂ)).re)) ∧
          |(Be (-(((a + psiUp δ a / c : ℝ)) : ℂ))).re - (B0raw (√(-a) : ℂ) (a : ℂ)).re *
              ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖| ≤
            (B0raw (√(-a) : ℂ) (a : ℂ)).re * ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖ *
              (sigmaDelta δ a ^ 2 / (2 * (-a)) + 1 / (2 * k) + (Cq * δ + 1 / k + M) ^ 2 / 2) +
              K₁ * Real.exp M / c := by
  obtain ⟨r, m, δ₀, a₀, C, C₂, mσ, hr, hm, hδ₀, ha₀, hC, hC₂, hmσ, hcl⟩ := upperCfu_band_Be
  obtain ⟨r3, m3, δ3, C3, hr3, hm3, hδ3, hC3, hfac⟩ := upperCfu_amplitude_factor
  obtain ⟨a₁, Cψ, ha₁, hCψ, hps⟩ := psiUp_spec
  obtain ⟨a₂, Ψ, ha₂, hΨ, hpb⟩ := psiUp_bounded
  obtain ⟨ε, hε, hsad⟩ := Metric.eventually_nhds_iff.mp saddle_data
  have hr2 : 0 < r ^ 2 / 4 := by positivity
  refine ⟨r, min m (m3 * r3 / r), min (min δ₀ δ3) (min (1 / 2) (1 / (8 * Cψ))),
    min (min a₀ a₁) (min (min a₂ ε) (min (min r3 (r3 ^ 2)) (min (r ^ 2 / 4) 1))), Ψ, 2 * C₂ + Cψ, mσ,
    C * Real.exp (Ψ * r), 4 * (C * Real.exp (Ψ * r)) * Ψ / r ^ 2, hr,
    lt_min hm (by positivity), lt_min (lt_min hδ₀ hδ3) (lt_min (by norm_num) (by positivity)),
    lt_min (lt_min ha₀ ha₁) (lt_min (lt_min ha₂ hε) (lt_min (lt_min hr3 (by positivity))
      (lt_min hr2 one_pos))), hΨ, by positivity, hmσ, by positivity, by positivity, ?_⟩
  intro a δ k c M F ha ha0' hδ hδ₀' hη hk4 hc hΨc hM hFd hFb hFh hFre
  have hk : 0 < k := by linarith
  have hmr0 : (min m (m3 * r3 / r)) * r ≤ m * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
  have hmr3 : (min m (m3 * r3 / r)) * r ≤ m3 * r3 := by
    have : (min m (m3 * r3 / r)) ≤ m3 * r3 / r := min_le_right _ _
    calc (min m (m3 * r3 / r)) * r ≤ (m3 * r3 / r) * r := mul_le_mul_of_nonneg_right this hr.le
      _ = m3 * r3 := by field_simp
  have hη0 : etaDelta δ < m * r := hη.trans_le hmr0
  have hη3 : etaDelta δ < m3 * r3 := hη.trans_le hmr3
  have hδ_0 : δ < δ₀ := hδ₀'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_3 : δ < δ3 := hδ₀'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_half : δ < 1 / 2 := hδ₀'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_Cψ : δ < 1 / (8 * Cψ) := hδ₀'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : Cψ * δ ≤ 1 / 8 := by
    have := mul_lt_mul_of_pos_left hδ_Cψ hCψ
    rw [show Cψ * (1 / (8 * Cψ)) = 1 / 8 by field_simp] at this
    exact this.le
  have hδ1 : δ < 1 := by linarith
  have ha_0 : |a| < a₀ := ha0'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha_1 : |a| < a₁ := ha0'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha_2 : |a| < a₂ := ha0'.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ha_ε : |a| < ε := ha0'.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ha_r3 : |a| < r3 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have ha_r3s : |a| < r3 ^ 2 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have ha_r2 : |a| < r ^ 2 / 4 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have ha_one : |a| < 1 := ha0'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hnega : -a₁ < a := by rw [abs_lt] at ha_1; exact ha_1.1
  have hnega2 : -a₂ < a := by rw [abs_lt] at ha_2; exact ha_2.1
  have hs0 : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : √(-a) < 1 := by
    rw [Real.sqrt_lt' one_pos]; rw [abs_of_neg ha] at ha_one; linarith
  have hsr3 : √(-a) < r3 := by
    rw [Real.sqrt_lt' hr3]; rw [abs_of_neg ha] at ha_r3s; linarith
  -- the phase
  obtain ⟨hψexp, hψ0, hψ1⟩ := hps δ a hδ hδ1 hnega ha
  have hψb : |psiUp δ a| ≤ Ψ := hpb δ a hδ hδ1 hnega2 ha
  -- saddle data
  obtain ⟨v, hv, hV, hθ, hexp, hψim⟩ := hsad (y := a) (by rw [Real.dist_eq, sub_zero]; exact ha_ε) ha
  have hsb3 : ((√(-a) : ℝ) : ℂ) ∈ ball (0 : ℂ) r3 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hsr3
  obtain ⟨-, -, -, -, -, hVprop⟩ := hfac a δ k (psiUp δ a) M Ψ F ha_r3 hδ hδ_3 hη3 hk hψb hFd hFb
  obtain ⟨hVlt, -, -⟩ := hVprop (√(-a)) hsb3
  rw [hV, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv] at hVlt
  have hbmem : (v : ℂ) + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
    exact hVlt
  have hFim : |(F ((v : ℂ) + Complex.I / 2)).im| ≤ M :=
    (Complex.abs_im_le_norm _).trans (hFb _ hbmem)
  have hΘ : |√(-a) * ((virPsi 0 (a : ℂ)).re - psiUp δ a) - (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).im| ≤
      Cψ * δ + M := by
    rw [hV]
    have h1 : |√(-a) * ((virPsi 0 (a : ℂ)).re - psiUp δ a)| ≤ Cψ * δ := by
      rw [abs_mul, abs_of_pos hs0]
      have : |(virPsi 0 (a : ℂ)).re - psiUp δ a| ≤ Cψ * δ := by
        rw [abs_sub_comm, abs_of_nonneg hψ0]; exact hψ1
      calc √(-a) * |(virPsi 0 (a : ℂ)).re - psiUp δ a| ≤ 1 * (Cψ * δ) :=
            mul_le_mul hs1.le this (abs_nonneg _) zero_le_one
        _ = Cψ * δ := one_mul _
    exact (abs_sub _ _).trans (add_le_add h1 hFim)
  have hFre' : (F (virV (√(-a) : ℂ) (a : ℂ) + Complex.I / 2)).re = 0 := by
    rw [hV]; exact hFre v
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hFb (Complex.I / 2) (mem_ball_self (by norm_num)))
  obtain ⟨hσ, hσδ, B, Be, Bo, hBd, hBed, hBod, hBsplit, hBeb, hrel, hxpos, hB0pos, hB3, hineq⟩ :=
    hcl a δ k (psiUp δ a) M Ψ (Cψ * δ + M) F ha ha_0 hδ hδ_0 hη0 hk4 hψb (by linarith only [hCδ, hM]) hFd hFb hFh hFre' hΘ
  refine ⟨hσ, hσδ, B, Be, Bo, hBd, hBed, hBod, hBsplit, hrel, ?_, hxpos, hB0pos, hB3, ?_⟩
  · intro q hq
    refine (hBeb q hq).trans ?_
    have : C * Real.exp (M + Ψ * r) = C * Real.exp (Ψ * r) * Real.exp M := by
      rw [Real.exp_add]; ring
    exact this.le
  · have hc0 : 0 < c := hc
    have hâ : ‖-(((a + psiUp δ a / c : ℝ)) : ℂ)‖ ≤ r ^ 2 / 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |psiUp δ a / c| ≤ r ^ 2 / 4 := by
        rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]; linarith only [hψb, hΨc]
      calc |a + psiUp δ a / c| ≤ |a| + |psiUp δ a / c| := abs_add_le _ _
        _ ≤ r ^ 2 / 2 := by linarith only [ha_r2, h1]
    have ha' : ‖-(a : ℂ)‖ ≤ r ^ 2 / 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; linarith only [ha_r2, sq_nonneg r]
    have hlip := norm_sub_le_of_ball (by positivity : (0 : ℝ) < r ^ 2) hBed hBeb hâ ha'
    have hdiff : ‖(-(((a + psiUp δ a / c : ℝ)) : ℂ)) - (-(a : ℂ))‖ ≤ Ψ / c := by
      have : (-(((a + psiUp δ a / c : ℝ)) : ℂ)) - (-(a : ℂ)) = -((psiUp δ a / c : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc0]
      exact div_le_div_of_nonneg_right hψb hc0.le
    have hre : |(Be (-(((a + psiUp δ a / c : ℝ)) : ℂ))).re - (Be (-(a : ℂ))).re| ≤
        4 * (C * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) := by
      calc _ ≤ ‖Be (-(((a + psiUp δ a / c : ℝ)) : ℂ)) - Be (-(a : ℂ))‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm
              (Be (-(((a + psiUp δ a / c : ℝ)) : ℂ)) - Be (-(a : ℂ)))
        _ ≤ 4 * (C * Real.exp (M + Ψ * r)) / r ^ 2 *
              ‖(-(((a + psiUp δ a / c : ℝ)) : ℂ)) - (-(a : ℂ))‖ := hlip
        _ ≤ 4 * (C * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hshift : 4 * (C * Real.exp (M + Ψ * r)) / r ^ 2 * (Ψ / c) =
        4 * (C * Real.exp (Ψ * r)) * Ψ / r ^ 2 * Real.exp M / c := by
      rw [Real.exp_add]; field_simp
    have hQ : 2 * (C₂ * δ + 1 / (2 * k)) + (Cψ * δ + M) = (2 * C₂ + Cψ) * δ + 1 / k + M := by
      field_simp
      ring
    rw [hQ] at hineq
    calc _ ≤ |(Be (-(((a + psiUp δ a / c : ℝ)) : ℂ))).re - (Be (-(a : ℂ))).re| +
          |(Be (-(a : ℂ))).re - (B0raw (√(-a) : ℂ) (a : ℂ)).re *
            ‖mEps δ (starRingEnd ℂ (wPt (yOfX (virXPrime (a : ℂ)).re)))‖| := abs_sub_le _ _ _
      _ ≤ _ := by rw [hshift] at hre; linarith only [hre, hineq]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_band_Cpre_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_band_Cpre_neg

end FormalResearch.ModularBootstrap.FiveTerm
