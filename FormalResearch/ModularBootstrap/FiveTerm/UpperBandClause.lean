module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandGamma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandAsymp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreGlobal

/-!
# The band clause of `E4` (`chi1 ≤ x`; `cts:regI-vdC`, Lemma C11 (2), lines 924-941)

`upperCpre_band`: for the explicit `C_pre = cpreExp` (`cpreScale x · Re Γ(a(x))`, `k = c`), uniformly for `ξ_* < x < ξ_* + r_x`
with `κ_comb σ̂(x) ≥ |a_1|/2`,
`|C_pre c^{1/3} (2^{-1/3} √π (κ σ̂)^{-1/2}) - combAmp_δ(x) R_δ(x)| ≤ C (c⁻¹ + c^{-1/3} (κ σ̂)⁻¹) combAmp_δ(x) R_δ(x)`.

Chain: `upperCfu_band_gamma_of` (`Re Γ ≈ N ‖m_δ‖` with relative error `O(1/c)`), the band identity
`2√(2π/(3x)) N/s_* = A_0(y)` (`band_identity`), `combAmp_mul_Rdel` (`combAmp·R = A_0 ‖m_δ‖`), the scale identity
`c^{1/3} 2^{-1/3} v^{-1/2} s_* = √(τ/τ̂)` (`scale_identity`) and the tip link `a(x) = -2^{2/3} β_tip τ(x)` (`upperTip_chart`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `A z^n → 0` as `c → ∞` for `z = c^{-1/6}`, hence eventually `< ε`. -/
lemma eventually_poly_lt {A ε : ℝ} {n : ℕ} (hn : n ≠ 0) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, A * (c ^ (-(1 / 6) : ℝ)) ^ n < ε := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).pow n).const_mul A
  rw [zero_pow hn, mul_zero] at h
  exact h.eventually (gt_mem_nhds hε)

/-- **The band clause of `E4`** (`chi1 ≤ x`).  There is `r_0 > 0` such that for every phase disc `r ≤ r_0` (`ampB_smooth_le`) and window
`α > 0` there are constants `Ψ₀, ρ, r_x > 0`; for the cutoff constant `K_δ`, the bounds `C_M` (`M ≤ C_M λ`, `E2`) and `C_Ψ`
(`|Ψ_δ(τ)| ≤ C_Ψ`, `E0 (iii)`), and a phase bound `Ψ ≥ Ψ₀`, there are `C, c₀` such that for every cutoff `P_0` with `K_δ(P_0) = K_δ`,
`c ≥ c₀`, comb remainder `F` (hypotheses of `upperCfu_comb_data`) and holomorphic phase `ψt` on `ball 0 r` with `‖ψt‖ ≤ Ψ`, equal to
`ψ^up_δ` on `-α < a < 0` (the `E0 (ii)` input of `upperCpre_global_free`), and every `x ∈ (ξ_*, ξ_* + r_x)` with
`κ_comb σ̂(x) ≥ |a_1|/2` (a consequence of `chi1 ≤ x` once `τ̂` is monotone, `E1`):
`|C_pre c^{1/3} (2^{-1/3} √π (κ σ̂)^{-1/2}) - combAmp·R_δ| ≤ C (c⁻¹ + c^{-1/3} (κ σ̂)⁻¹) combAmp·R_δ`, with `C_pre = cpreExp`
(`k = c`, which `upperCpre_global_free` realises near `x`).  Class: proved under the explicit hypotheses on `F, ψt`. -/
theorem upperCpre_band :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α : ℝ, 0 < α → ∃ Ψ₀ ρ rx : ℝ, 0 ≤ Ψ₀ ∧ 0 < ρ ∧ 0 < rx ∧
      ∀ Kδ CM CΨ Ψ : ℝ, 0 < Kδ → 0 < CM → 0 < CΨ → Ψ₀ ≤ Ψ → ∃ C c₀ : ℝ, 0 < C ∧ 1 < c₀ ∧
        ∀ (P0 : CutoffParams) (c x M : ℝ) (F ψt : ℂ → ℂ), P0.Kδ = Kδ → c₀ ≤ c → M ≤ CM * lam c →
          DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
          (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
          (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp (delta P0 c) a : ℝ) : ℂ)) →
          xiStar < x → x < xiStar + rx →
          |psiDelta (delta P0 c) (langerTau x)| ≤ CΨ →
          lam c * (|airyZero 1| / 2) / kappaComb ≤ tauHat P0 c x →
          |cpreExp (delta P0 c) c c F ψt x * c ^ (1 / 3 : ℝ) *
              (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)) -
            combAmp (delta P0 c) x * Rdel (delta P0 c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P0 c x)⁻¹) *
              (combAmp (delta P0 c) x * Rdel (delta P0 c) x) := by
  obtain ⟨r₀, δs, Cs, hr₀, hδs, hCs, hsm⟩ := ampB_smooth_le
  refine ⟨r₀, hr₀, fun r hr hrle α hα => ?_⟩
  have hsm' : AmpBSmoothAt r δs Cs := hsm r hr hrle
  obtain ⟨δ₁, a₁, Ψ₀, Cq, mσ, b₀, C₁, ρ, rc, hδ₁, ha₁, hΨ₀, hCq, hmσ, hb₀, hC₁, hρ, hrc, -, hgam⟩ :=
    upperCfu_band_gamma_of hr hδs hsm'
  obtain ⟨rt, κt, a1t, hrt, hκt, ha1t, htip⟩ := upperTip_chart
  have hκ := kappaComb_pos
  have hk : 0 < kTip := by unfold kTip; have := Real.pi_pos; positivity
  have hβ := betaTip_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  refine ⟨Ψ₀, ρ, min rt (κt * min a₁ α), hΨ₀, hρ, lt_min hrt (mul_pos hκt (lt_min ha₁ hα)), ?_⟩
  intro Kδ CM CΨ Ψ hKδ hCM hCΨ hΨ₀Ψ
  -- constants
  set kp : ℝ := kTip ^ (-(2 / 3) : ℝ) with hkp
  have hkp0 : 0 < kp := by positivity
  set Kc : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hKc
  have hKc0 : 0 < Kc := by positivity
  set a2 : ℝ := |airyZero 1| / (4 * kappaComb) with ha2
  have ha20 : 0 < a2 := by positivity
  set E₁ : ℝ := 18 * Kδ ^ 2 / (mσ ^ 2 * Kc * kp * a2) + 1 / 2 + (6 * Cq * Kδ + 1 + CM * kp) ^ 2 / 2 with hE₁
  have hE₁0 : 0 < E₁ := by positivity
  set K₂ : ℝ := 4 * (C₁ * Real.exp (Ψ * rc)) * Ψ / rc ^ 2 * Real.exp (1 / 8) with hK₂
  have hΨ0 : 0 ≤ Ψ := hΨ₀.trans hΨ₀Ψ
  have hK₂0 : 0 ≤ K₂ := by positivity
  set n₀ : ℝ := b₀ / 4 with hn₀
  have hn₀0 : 0 < n₀ := by positivity
  set κη : ℝ := CΨ * kappaComb * kTip ^ (2 / 3 : ℝ) with hκη
  have hκη0 : 0 < κη := by positivity
  have hev : ∀ᶠ c : ℝ in atTop, 1 < c ∧ 4 ≤ c ∧ 4 * Ψ ≤ c * ρ ^ 2 ∧
      6 * Kδ * (c ^ (-(1 / 6) : ℝ)) ^ 5 < min δ₁ 1 ∧ CM * kp * (c ^ (-(1 / 6) : ℝ)) ^ 4 < 1 / 8 ∧
      CΨ * (c ^ (-(1 / 6) : ℝ)) ^ 2 < a2 * kp ∧ E₁ * (c ^ (-(1 / 6) : ℝ)) ^ 6 < 1 := by
    refine (eventually_gt_atTop 1).and ((eventually_ge_atTop 4).and (((eventually_ge_atTop (4 * Ψ / ρ ^ 2)).mono
      fun c hc => by rwa [div_le_iff₀ (by positivity)] at hc).and ((eventually_poly_lt (by norm_num) (lt_min hδ₁ one_pos)).and
      ((eventually_poly_lt (by norm_num) (by norm_num : (0 : ℝ) < 1 / 8)).and ((eventually_poly_lt (by norm_num) (by positivity)).and
      (eventually_poly_lt (by norm_num) one_pos))))))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hev
  refine ⟨2 * E₁ + 2 * K₂ / n₀ + κη, max c₀ 2, by positivity, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro P0 c x M F ψt hKδP hc hM hFd hFb hFh hFre hψd hψb hψneg hx1 hx2 hψΨ hτhat
  have hcc₀ : c₀ ≤ c := (le_max_left _ _).trans hc
  obtain ⟨hc1, hc4, hΨρ, e1, e2, e3, e4⟩ := hc₀ c hcc₀
  have hc0 : 0 < c := by linarith
  obtain ⟨hz0, hz1, hz6, hz2, hlam, hlog⟩ := z_facts hc1.le
  set z : ℝ := c ^ (-(1 / 6) : ℝ) with hzdef
  have hlogpos : 0 < Real.log c := Real.log_pos hc1
  have hδeq : delta P0 c = Kδ * z ^ 6 * Real.log c := by
    unfold delta; rw [hKδP, Real.rpow_neg_one, ← hz6]
  have hδ0 : 0 < delta P0 c := by rw [hδeq]; positivity
  have hδ5 : delta P0 c ≤ 6 * Kδ * z ^ 5 := by
    rw [hδeq]
    calc Kδ * z ^ 6 * Real.log c ≤ Kδ * z ^ 6 * (6 / z) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 6 * Kδ * z ^ 5 := by field_simp
  have hδ_1 : delta P0 c < δ₁ := lt_of_le_of_lt hδ5 (lt_of_lt_of_le e1 (min_le_left _ _))
  have hδ_one : delta P0 c < 1 := lt_of_le_of_lt hδ5 (lt_of_lt_of_le e1 (min_le_right _ _))
  -- the tip chart
  have hxabs : |x - xiStar| < rt := by
    rw [abs_of_pos (by linarith)]
    have := min_le_left rt (κt * min a₁ α)
    linarith
  obtain ⟨-, hκa, hxp, hneg, -, -, hlink⟩ := htip x hxabs
  have ha : aOfX x < 0 := hneg hx1
  have hax : |aOfX x| < min a₁ α := by
    have h1 : κt * |aOfX x| < κt * min a₁ α := by
      calc κt * |aOfX x| ≤ |x - xiStar| := hκa
        _ = x - xiStar := abs_of_pos (by linarith)
        _ < min rt (κt * min a₁ α) := by linarith
        _ ≤ κt * min a₁ α := min_le_right _ _
    exact lt_of_mul_lt_mul_left h1 hκt.le
  have hlink' : aOfX x = -Kc * langerTau x := hlink hx1.le
  have hτ : 0 < langerTau x := by
    by_contra hcon
    push Not at hcon
    nlinarith only [hlink', ha, hcon, hKc0]
  have hnega : -aOfX x = Kc * langerTau x := by rw [hlink']; ring
  have hτh_eq : tauHat P0 c x = langerTau x + c⁻¹ * psiDelta (delta P0 c) (langerTau x) := rfl
  have hdiff : |tauHat P0 c x - langerTau x| ≤ CΨ * z ^ 6 := by
    rw [hτh_eq, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hc0), ← hz6]
    exact mul_le_mul_of_nonneg_left hψΨ (by positivity) |>.trans (le_of_eq (by ring))
  have hL : lam c * (|airyZero 1| / 2) / kappaComb = 2 * (a2 * (kp * z ^ 4)) := by
    rw [hlam, ha2]; field_simp; ring
  have hCz : CΨ * z ^ 6 ≤ a2 * (kp * z ^ 4) := by
    have := mul_lt_mul_of_pos_right e3 (pow_pos hz0 4)
    nlinarith only [this]
  have hτh2 : 2 * (a2 * (kp * z ^ 4)) ≤ tauHat P0 c x := by rw [← hL]; exact hτhat
  have hLpos : 0 < a2 * (kp * z ^ 4) := by positivity
  have hτhpos : 0 < tauHat P0 c x := by linarith only [hτh2, hLpos]
  have hτlow : a2 * (kp * z ^ 4) ≤ langerTau x := by
    have h1 : tauHat P0 c x - langerTau x ≤ CΨ * z ^ 6 := (le_abs_self _).trans hdiff
    linarith only [hτh2, h1, hCz]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hFb (Complex.I / 2) (mem_ball_self (by norm_num)))
  have hMz : M ≤ CM * kp * z ^ 4 := by
    have : M ≤ CM * lam c := hM
    rw [hlam] at this; linarith only [this]
  have hM8 : M ≤ 1 / 8 := by linarith only [hMz, e2]
  obtain ⟨hσpos, hσδ, -, hbN, hhalf, hB3, hmain⟩ := hgam (delta P0 c) c c M Ψ α F ψt hδ0 hδ_1 hc4 hc0 hΨ₀Ψ hΨρ hM8
    hFd hFb hFh hFre hψd hψb hψneg (aOfX x) ha hax
  have hx're : (virXPrime ((aOfX x : ℝ) : ℂ)).re = x := by rw [hxp, Complex.ofReal_re]
  rw [hx're] at hhalf hB3 hmain
  have hx0 : 0 < x := lt_trans xiStar_pos hx1
  -- the error terms
  have hK0 : Kc * kp * a2 * z ^ 4 ≤ -aOfX x := by
    rw [hnega]
    have := mul_le_mul_of_nonneg_left hτlow hKc0.le
    nlinarith only [this]
  have hEb := band_E_bound (z := z) (δ := delta P0 c) (σ := sigmaDelta (delta P0 c) (aOfX x)) (M := M)
    (K0 := -aOfX x) (Kδ := Kδ) (Cq := Cq) (mσ := mσ) (CM := CM) (kp := kp) (Kc := Kc) (a2 := a2) hz0 hz1 hδ0.le hδ5
    hσpos.le hσδ hmσ hMz hM0 hK0 hKc0 hkp0 ha20 hKδ hCq hCM
  have hzc : z ^ 6 = 1 / c := by rw [hz6]; ring
  have hEb' : sigmaDelta (delta P0 c) (aOfX x) ^ 2 / (2 * (-aOfX x)) + 1 / (2 * c) +
      (Cq * delta P0 c + 1 / c + M) ^ 2 / 2 ≤ E₁ * z ^ 6 := by
    have h1 : z ^ 6 / 2 = 1 / (2 * c) := by rw [hzc]; field_simp
    rw [← h1, ← hzc]; exact hEb
  have hμ1 : sigmaDelta (delta P0 c) (aOfX x) ^ 2 / (2 * (-aOfX x)) ≤ 1 := by
    have h1 : 0 ≤ 1 / (2 * c) := by positivity
    have h2 : 0 ≤ (Cq * delta P0 c + 1 / c + M) ^ 2 / 2 := by positivity
    linarith only [hEb', h1, h2, e4]
  -- the factors `N`, `m`, `A_0`
  set N : ℝ := (B0raw (√(-aOfX x) : ℂ) ((aOfX x : ℝ) : ℂ)).re with hNdef
  set mm : ℝ := ‖mEps (delta P0 c) (starRingEnd ℂ (wPt (yOfX x)))‖ with hmmdef
  set A0 : ℝ := 8 * (1 - yOfX x ^ 2) / (yOfX x * (1 + yOfX x ^ 2) ^ 2 * Wslit (yOfX x)) with hA0def
  have hmm0 : 0 ≤ mm := norm_nonneg _
  have hN0 : 0 < N := lt_of_lt_of_le hb₀ hbN
  have hmm4 : 1 / 4 ≤ mm := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hμ1] : 1 + sigmaDelta (delta P0 c) (aOfX x) ^ 2 / (2 * (-aOfX x)) ≤ 2) hmm0
    linarith only [hhalf, h1]
  have hn : n₀ ≤ N * mm := by
    have := mul_le_mul hbN hmm4 (by norm_num) hN0.le
    rw [hn₀]; linarith only [this]
  have hs0 : 0 < √(-aOfX x) := Real.sqrt_pos.mpr (by linarith)
  have hcomb : combAmp (delta P0 c) x * Rdel (delta P0 c) x = A0 * mm := combAmp_mul_Rdel hδ0 hδ_one hx1
  have hzK : 4 * (C₁ * Real.exp (Ψ * rc)) * Ψ / rc ^ 2 * Real.exp M / c ≤ K₂ * z ^ 6 := by
    have e : 4 * (C₁ * Real.exp (Ψ * rc)) * Ψ / rc ^ 2 * Real.exp M / c =
        (4 * (C₁ * Real.exp (Ψ * rc)) * Ψ / rc ^ 2 * Real.exp M) * z ^ 6 := by rw [hzc]; ring
    rw [e, hK₂]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hM8) (by positivity))
      (by positivity)
  have hG : |(gammaFun (delta P0 c) c c F ψt ((aOfX x : ℝ) : ℂ)).re - N * mm| ≤ N * mm * (E₁ * z ^ 6) + K₂ * z ^ 6 := by
    refine hmain.trans ?_
    have h1 : N * mm * (sigmaDelta (delta P0 c) (aOfX x) ^ 2 / (2 * (-aOfX x)) + 1 / (2 * c) +
        (Cq * delta P0 c + 1 / c + M) ^ 2 / 2) ≤ N * mm * (E₁ * z ^ 6) :=
      mul_le_mul_of_nonneg_left hEb' (mul_nonneg hN0.le hmm0)
    linarith only [h1, hzK]
  -- the scale
  have hhat_eq : sigmaHat P0 c x = tauHat P0 c x / lam c := rfl
  have hscale := scale_identity hc0 hτ hτhpos
  have hlampos : 0 < lam c := by rw [hlam]; positivity
  have hw : c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)) *
      √(-aOfX x) = √(langerTau x / tauHat P0 c x) := by
    rw [hnega, hhat_eq]; exact hscale
  have hρ1 : |√(langerTau x / tauHat P0 c x) - 1| ≤ CΨ * z ^ 6 / tauHat P0 c x :=
    (sqrt_ratio_sub_one hτ.le hτhpos).trans (div_le_div_of_nonneg_right hdiff hτhpos.le)
  have hη1 : CΨ * z ^ 6 / tauHat P0 c x ≤ 1 := by
    rw [div_le_one hτhpos]; linarith only [hCz, hτh2, hLpos]
  have hcore := band_core (x := x) (s := √(-aOfX x)) (N := N) (m := mm)
    (G := (gammaFun (delta P0 c) c c F ψt ((aOfX x : ℝ) : ℂ)).re) (A0 := A0)
    (ρ := √(langerTau x / tauHat P0 c x))
    (w := c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)))
    (E := E₁ * z ^ 6) (Kc := K₂ * z ^ 6) (n₀ := n₀) (η := CΨ * z ^ 6 / tauHat P0 c x)
    (Cp := cpreExp (delta P0 c) c c F ψt x)
    (ep := c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)))
    hx0 hs0 hN0 hmm0 rfl hB3 hw (by ring) hρ1 hη1 hG (by positivity) hn hn₀0
  -- the final comparison
  have hvpos : 0 < kappaComb * sigmaHat P0 c x := by rw [hhat_eq]; positivity
  have hkp' : kTip ^ (2 / 3 : ℝ) * kp = 1 := by
    rw [hkp, ← Real.rpow_add hk]; norm_num
  have hηeq : CΨ * z ^ 6 / tauHat P0 c x = κη * z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹ := by
    have h1 : tauHat P0 c x = (kappaComb * sigmaHat P0 c x) * (kp * z ^ 4) / kappaComb := by
      rw [hhat_eq, ← hlam]; field_simp
    rw [h1, hκη]
    have hkTip : kTip ^ (2 / 3 : ℝ) = kp⁻¹ := eq_inv_of_mul_eq_one_left hkp'
    rw [hkTip]
    have hvne : kappaComb * sigmaHat P0 c x ≠ 0 := hvpos.ne'
    field_simp
  have hC0 : 0 ≤ A0 * mm := by
    have : 0 ≤ A0 := by rw [← hB3]; positivity
    positivity
  have hzcc : c⁻¹ = z ^ 6 := hz6.symm
  have hzc2 : c ^ (-(1 / 3) : ℝ) = z ^ 2 := hz2
  rw [mul_assoc (cpreExp (delta P0 c) c c F ψt x), hcomb]
  refine hcore.trans ?_
  rw [hηeq, hzcc, hzc2]
  have hv0 : 0 ≤ (kappaComb * sigmaHat P0 c x)⁻¹ := inv_nonneg.mpr hvpos.le
  have hz60 : 0 ≤ z ^ 6 := by positivity
  have hz20 : 0 ≤ z ^ 2 := by positivity
  have hK₂n : 0 ≤ K₂ / n₀ := div_nonneg hK₂0 hn₀0.le
  have hb1 : 2 * (E₁ * z ^ 6 + K₂ * z ^ 6 / n₀) + κη * z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹ ≤
      (2 * E₁ + 2 * K₂ / n₀ + κη) * (z ^ 6 + z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹) := by
    have h1 : 0 ≤ z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹ := mul_nonneg hz20 hv0
    have hd : (2 * E₁ + 2 * K₂ / n₀ + κη) * (z ^ 6 + z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹) -
        (2 * (E₁ * z ^ 6 + K₂ * z ^ 6 / n₀) + κη * z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹) =
        (2 * E₁ + 2 * K₂ / n₀) * (z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹) + κη * z ^ 6 := by ring
    have hd0 : 0 ≤ (2 * E₁ + 2 * K₂ / n₀) * (z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹) + κη * z ^ 6 :=
      add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg hκη0.le hz60)
    linarith only [hd, hd0]
  calc A0 * mm * (2 * (E₁ * z ^ 6 + K₂ * z ^ 6 / n₀) + κη * z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹)
      ≤ A0 * mm * ((2 * E₁ + 2 * K₂ / n₀ + κη) * (z ^ 6 + z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹)) :=
        mul_le_mul_of_nonneg_left hb1 hC0
    _ = (2 * E₁ + 2 * K₂ / n₀ + κη) * (z ^ 6 + z ^ 2 * (kappaComb * sigmaHat P0 c x)⁻¹) * (A0 * mm) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCpre_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCpre_band

/-- **`tauHat` at the first site bounds `tauHat` beyond it.**  If `ξ_* < y ≤ x`, `|Ψ_δ| ≤ C_Ψ` on `τ > 0`, then
`τ̂(x) ≥ τ̂(y) - 2 C_Ψ/c` (`τ = langerTau` is increasing and `τ̂ = τ + c⁻¹ Ψ_δ(τ)`; no monotonicity of `Ψ_δ` is needed).
Class: proved. -/
lemma tauHat_ge_of_le {P0 : CutoffParams} {c y x CΨ : ℝ} (hc : 0 < c) (hy : xiStar < y) (hyx : y ≤ x)
    (hΨ : ∀ τ : ℝ, 0 < τ → |psiDelta (delta P0 c) τ| ≤ CΨ) :
    tauHat P0 c y - 2 * CΨ / c ≤ tauHat P0 c x := by
  have hy0 : 0 < y := lt_trans xiStar_pos hy
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  have hτy : 0 < langerTau y := langerTau_pos_of_gt hy
  have hτx : 0 < langerTau x := langerTau_pos_of_gt (lt_of_lt_of_le hy hyx)
  have hmono : langerTau y ≤ langerTau x := langerTau_strictMonoOn.monotoneOn (Set.mem_Ioi.2 hy0) (Set.mem_Ioi.2 hx0) hyx
  have h1 := (abs_le.mp (hΨ _ hτy)).2
  have h2 := (abs_le.mp (hΨ _ hτx)).1
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have h1' : c⁻¹ * psiDelta (delta P0 c) (langerTau y) ≤ c⁻¹ * CΨ := mul_le_mul_of_nonneg_left h1 hci.le
  have h2' : c⁻¹ * (-CΨ) ≤ c⁻¹ * psiDelta (delta P0 c) (langerTau x) := mul_le_mul_of_nonneg_left h2 hci.le
  have e : 2 * CΨ / c = c⁻¹ * CΨ + c⁻¹ * CΨ := by ring
  show langerTau y + c⁻¹ * psiDelta (delta P0 c) (langerTau y) - 2 * CΨ / c ≤
    langerTau x + c⁻¹ * psiDelta (delta P0 c) (langerTau x)
  rw [e]
  linarith only [hmono, h1', h2']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.tauHat_ge_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_ge_of_le

/-- **The band clause of `E4` in its exact form** (`chi1 P0 c d ≤ x`; `cts:regI-vdC`).  Same constants as `upperCpre_band`, with the
extra constant `D` (`|d| ≤ D c^{-4/3} log c`) entering only `c₀` (`C` is independent of `D`).  The `E1` facts used are `ξ_* < χ'_1(d)` and
`τ̂(χ'_1(d)) = λ(|a_1| + d)/κ_comb`; the `E0 (iii)` fact is `|Ψ_δ(τ)| ≤ C_Ψ` for `τ > 0` (all `δ`).  The remaining hypotheses are those of
`upperCpre_band` (comb remainder `F`, phase `ψt`: the unproved `E0 (ii)` input).  Class: proved under these hypotheses. -/
theorem upperCpre_band_chi1 :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α : ℝ, 0 < α → ∃ Ψ₀ ρ rx : ℝ, 0 ≤ Ψ₀ ∧ 0 < ρ ∧ 0 < rx ∧
      ∀ Kδ CM CΨ Ψ : ℝ, 0 < Kδ → 0 < CM → 0 < CΨ → Ψ₀ ≤ Ψ → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ c₀ : ℝ, 1 < c₀ ∧
        ∀ (P0 : CutoffParams) (c d x M : ℝ) (F ψt : ℂ → ℂ), P0.Kδ = Kδ → c₀ ≤ c →
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → M ≤ CM * lam c →
          DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
          (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
          (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp (delta P0 c) a : ℝ) : ℂ)) →
          xiStar < chi1 P0 c d → tauHat P0 c (chi1 P0 c d) = lam c * (|airyZero 1| + d) / kappaComb →
          (∀ τ : ℝ, 0 < τ → |psiDelta (delta P0 c) τ| ≤ CΨ) →
          chi1 P0 c d ≤ x → x < xiStar + rx →
          |cpreExp (delta P0 c) c c F ψt x * c ^ (1 / 3 : ℝ) *
              (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)) -
            combAmp (delta P0 c) x * Rdel (delta P0 c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P0 c x)⁻¹) *
              (combAmp (delta P0 c) x * Rdel (delta P0 c) x) := by
  obtain ⟨r₀, hr₀, hband⟩ := upperCpre_band
  refine ⟨r₀, hr₀, fun r hr hrle α hα => ?_⟩
  obtain ⟨Ψ₀, ρ, rx, hΨ₀, hρ, hrx, hband⟩ := hband r hr hrle α hα
  refine ⟨Ψ₀, ρ, rx, hΨ₀, hρ, hrx, ?_⟩
  intro Kδ CM CΨ Ψ hKδ hCM hCΨ hΨ₀Ψ
  obtain ⟨C, c₀, hC, hc₀1, hmain⟩ := hband Kδ CM CΨ Ψ hKδ hCM hCΨ hΨ₀Ψ
  refine ⟨C, hC, fun D hD => ?_⟩
  have hκ := kappaComb_pos
  have hk : 0 < kTip := by unfold kTip; have := Real.pi_pos; positivity
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hev : ∀ᶠ c : ℝ in atTop, 6 * D * (c ^ (-(1 / 6) : ℝ)) ^ 7 < |airyZero 1| / 4 ∧
      2 * CΨ * (c ^ (-(1 / 6) : ℝ)) ^ 2 < |airyZero 1| / (4 * kappaComb) * kTip ^ (-(2 / 3) : ℝ) := by
    exact (eventually_poly_lt (by norm_num) (by positivity)).and (eventually_poly_lt (by norm_num) (by positivity))
  obtain ⟨c₁, hc₁⟩ := eventually_atTop.mp hev
  refine ⟨max c₀ c₁, lt_of_lt_of_le hc₀1 (le_max_left _ _), ?_⟩
  intro P0 c d x M F ψt hKδP hc hd hM hFd hFb hFh hFre hψd hψb hψneg hξ hchi hΨ hxc hxr
  have hc₀c : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc1c : c₁ ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 < c := lt_of_lt_of_le hc₀1 hc₀c
  have hc0 : 0 < c := by linarith
  obtain ⟨e1, e2⟩ := hc₁ c hc1c
  obtain ⟨hz0, hz1, hz6, hz2, hlam, hlog⟩ := z_facts hc1.le
  set z : ℝ := c ^ (-(1 / 6) : ℝ) with hzdef
  have hz8 : c ^ (-(4 / 3) : ℝ) = z ^ 8 := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hdb : |d| ≤ |airyZero 1| / 4 := by
    refine hd.trans ?_
    rw [hz8]
    have h1 : D * z ^ 8 * Real.log c ≤ D * z ^ 8 * (6 / z) := mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : D * z ^ 8 * (6 / z) = 6 * D * z ^ 7 := by field_simp
    linarith only [h1, h2, e1]
  have hdneg : -(|airyZero 1| / 4) ≤ d := (abs_le.mp hdb).1
  have hge := tauHat_ge_of_le (P0 := P0) (c := c) (y := chi1 P0 c d) (x := x) (CΨ := CΨ) hc0 hξ hxc hΨ
  rw [hchi] at hge
  have hlampos : 0 < lam c := by rw [hlam]; positivity
  have h3 : 2 * CΨ / c ≤ lam c * (|airyZero 1| / 4) / kappaComb := by
    have e : 2 * CΨ / c = 2 * CΨ * z ^ 6 := by rw [div_eq_mul_inv, ← hz6]
    rw [e, hlam]
    have := mul_lt_mul_of_pos_right e2 (pow_pos hz0 4)
    have e' : kTip ^ (-(2 / 3) : ℝ) * z ^ 4 * (|airyZero 1| / 4) / kappaComb =
        |airyZero 1| / (4 * kappaComb) * kTip ^ (-(2 / 3) : ℝ) * z ^ 4 := by field_simp
    rw [e']
    nlinarith only [this]
  have h4 : 0 ≤ lam c * (|airyZero 1| / 4 + d) / kappaComb :=
    div_nonneg (mul_nonneg hlampos.le (by linarith only [hdneg])) hκ.le
  have h5 : lam c * (|airyZero 1| + d) / kappaComb - lam c * (|airyZero 1| / 4) / kappaComb -
      lam c * (|airyZero 1| / 2) / kappaComb = lam c * (|airyZero 1| / 4 + d) / kappaComb := by ring
  have hτhat : lam c * (|airyZero 1| / 2) / kappaComb ≤ tauHat P0 c x := by
    linarith only [hge, h3, h4, h5]
  exact hmain P0 c x M F ψt hKδP hc₀c hM hFd hFb hFh hFre hψd hψb hψneg (hξ.trans_le hxc) hxr
    (hΨ _ (langerTau_pos_of_gt (hξ.trans_le hxc))) hτhat

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCpre_band_chi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCpre_band_chi1

end FormalResearch.ModularBootstrap.FiveTerm
