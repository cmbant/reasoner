module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-!
# Lemma BC, `B_1` and the secant coefficient with the phase closeness `ε_ψ = C δ` of `E0ii'` (`E4`; `cts:regI-vdC`)

`ampB_close_ampB0`, `upperB1_small` and `csub_secant_close` take the phase closeness `‖ψ - ψ_0‖ ≤ ε_ψ` on the complex disc as a
hypothesis.  `E0ii'` (via `psiTilde_close_of_E0`) supplies `ε_ψ = C_ψ δ` for the rescaled phase `ψ̃ = psiTilde K Ψ_c` of `E0 (ii)`.  Here
the three results are restated with `ε_ψ := C_ψ δ` (the smallness `C_ψ δ ≤ 1` being the only condition), and combined with `E0`, `E0ii'`
so that the closeness hypothesis is *discharged*: for every `δ` the `Ψ_c` of `E0` produces a phase `ψ̃`, bounded and holomorphic, for which
the three bounds hold with `ε_ψ = C_ψ δ`.  Class: proved (from `E0`, `E0ii'`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

/-- **Lemma BC with `ε_ψ = C_ψ δ`.**  Class: proved. -/
theorem ampB_close_ampB0_phase : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧ r ≤ 1 ∧ ∀ r' : ℝ, 0 < r' → r' ≤ r →
    ∀ (δ k M Cψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ Cψ → Cψ * δ ≤ 1 →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      (∀ a ∈ ball (0 : ℂ) r', ‖ψ a - virPsi 0 a‖ ≤ Cψ * δ) →
      ∀ s a : ℂ, ‖s‖ < r' → ‖a‖ < r' →
        ‖ampB δ k F ψ s a - ampB0 s a‖ ≤ C * ((1 + Cψ) * (δ + 1 / k + M)) := by
  obtain ⟨r, δ₀, C, hr, hδ₀, hC, hr1, hBC⟩ := ampB_close_ampB0
  refine ⟨r, δ₀, C, hr, hδ₀, hC, hr1, fun r' hr' hr'r δ k M Cψ F ψ hδ hδδ hk hM0 hM1 hCψ hCδ hFb hψε s a hs ha => ?_⟩
  have h := hBC r' hr' hr'r δ k M (Cψ * δ) F ψ hδ hδδ hk hM0 hM1 (mul_nonneg hCψ hδ.le) hCδ hFb hψε s a hs ha
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hu : 0 ≤ 1 / k := by positivity
  nlinarith only [mul_nonneg hCψ hu, mul_nonneg hCψ hM0, hδ.le]

/-- **`B_1` with `ε_ψ = C_ψ δ`: `|B_1| + |B_1'| ≤ K (1 + C_ψ)(δ + 1/k + M + Ψ/c)`.**  Class: proved. -/
theorem upperB1_small_phase : ∃ r₀ δ₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (δ k M Cψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ Cψ → Cψ * δ ≤ 1 → 0 < c →
      Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - virPsi 0 a‖ ≤ Cψ * δ) →
      ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
        ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ k c F ψ) ∧
          ∀ a ∈ Icc (-A) A, |B1 a| + |deriv B1 a| ≤
            (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c)) := by
  obtain ⟨r₀, δ₀, C, hr₀, hδ₀, hC, hB⟩ := upperB1_small
  refine ⟨r₀, δ₀, C, hr₀, hδ₀, hC, fun r hr hrr δ k M Cψ Ψ c F ψ hδ hδδ hk hM0 hM1 hCψ hCδ hc hΨc hFd hFb hψd hψb hψε
    A hA hAr => ?_⟩
  obtain ⟨B1, hB1, hB1f, hB1b⟩ := hB r hr hrr δ k M (Cψ * δ) Ψ c F ψ hδ hδδ hk hM0 hM1 (mul_nonneg hCψ hδ.le) hCδ hc
    hΨc hFd hFb hψd hψb hψε A hA hAr
  refine ⟨B1, hB1, hB1f, fun a ha => (hB1b a ha).trans ?_⟩
  have hra : 0 < gammaRad r / 2 := by have := gammaRad_pos hr; positivity
  have hK : 0 ≤ (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hu : 0 ≤ 1 / k := by positivity
  have hΨ0 : 0 ≤ Ψ / c := by
    have : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
    positivity
  nlinarith only [mul_nonneg hCψ hu, mul_nonneg hCψ hM0, mul_nonneg hCψ hΨ0, hδ.le]

/-- **The coarse secant bound with `ε_ψ = C_ψ δ`.**  Class: proved. -/
theorem csub_secant_close_phase : ∃ r₀ δ₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (δ k M Cψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ Cψ → Cψ * δ ≤ 1 → 0 < c →
      Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - virPsi 0 a‖ ≤ Cψ * δ) →
      ∀ a τ : ℂ, ‖a‖ < gammaRad r → ‖τ‖ < gammaRad r →
        ‖divQ (evenPart (fun s => ampB δ k F ψ s a)) ((r / 2) ^ 2) (-(a + ψ a / (c : ℂ))) (-τ) -
            divQ (evenPart (fun s => ampB0 s a)) ((r / 2) ^ 2) (-a) 0‖ ≤
          (C / r ^ 4) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c + ‖τ‖)) := by
  obtain ⟨r₀, δ₀, C, hr₀, hδ₀, hC, hB⟩ := csub_secant_close
  refine ⟨r₀, δ₀, C, hr₀, hδ₀, hC, fun r hr hrr δ k M Cψ Ψ c F ψ hδ hδδ hk hM0 hM1 hCψ hCδ hc hΨc hFd hFb hψd hψb hψε
    a τ ha hτ => ?_⟩
  refine (hB r hr hrr δ k M (Cψ * δ) Ψ c F ψ hδ hδδ hk hM0 hM1 (mul_nonneg hCψ hδ.le) hCδ hc hΨc hFd hFb hψd hψb hψε
    a τ ha hτ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hu : 0 ≤ 1 / k := by positivity
  have hΨ0 : 0 ≤ Ψ / c := by
    have : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
    positivity
  nlinarith only [mul_nonneg hCψ hu, mul_nonneg hCψ hM0, mul_nonneg hCψ hΨ0, mul_nonneg hCψ (norm_nonneg τ), hδ.le]

/-- **The phase hypotheses discharged by `E0`, `E0ii'`.**  For every `δ ∈ (0, δ₀)` the `Ψ_c` of `E0 (ii)` gives the phase
`ψ̃ = psiTilde K Ψ_c`, holomorphic and bounded by `K C_Ψ` on `ball 0 (K τ_0)`, with `‖ψ̃ - ψ_0‖ ≤ C_ψ δ` there, and then for
`r ≤ min r₀ (K τ_0)` the `B_1` bound and the secant bound hold for it with every comb remainder `F`.  (The radius, the constants and `Ψ_c`
are those of `psiTilde_close_of_E0`, independent of `δ`, `k`, `c`, `F`.)  Class: proved from `E0`, `E0ii'`. -/
theorem upperBC_of_E0 (h0 : E0) (h0' : E0ii') :
    ∃ τ0 CΨ Cψ r₀ δ₀ C : ℝ, 0 < τ0 ∧ 0 < CΨ ∧ 0 ≤ Cψ ∧ 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧ (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ CΨ) ∧
        (∀ a ∈ ball (0 : ℂ) (psiKtip * τ0), ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ Cψ * δ) ∧
        ∀ r : ℝ, 0 < r → r ≤ r₀ → r ≤ psiKtip * τ0 →
          ∀ (k M Ψ c : ℝ) (F : ℂ → ℂ), 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 < c → Ψ ≤ c * gammaRad r →
            (∀ a ∈ ball (0 : ℂ) r, ‖psiTilde psiKtip Ψc a‖ ≤ Ψ) →
            DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
            (∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
              ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧
                (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ k c F (psiTilde psiKtip Ψc)) ∧
                ∀ a ∈ Icc (-A) A, |B1 a| + |deriv B1 a| ≤
                  (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c))) ∧
            ∀ a τ : ℂ, ‖a‖ < gammaRad r → ‖τ‖ < gammaRad r →
              ‖divQ (evenPart (fun s => ampB δ k F (psiTilde psiKtip Ψc) s a)) ((r / 2) ^ 2)
                    (-(a + psiTilde psiKtip Ψc a / (c : ℂ))) (-τ) -
                  divQ (evenPart (fun s => ampB0 s a)) ((r / 2) ^ 2) (-a) 0‖ ≤
                (C / r ^ 4) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c + ‖τ‖)) := by
  obtain ⟨τ0, C₁, hτ0, hC₁, hΨ⟩ := psiTilde_close_of_E0 h0 h0'
  obtain ⟨r₁, δ₁, C₂, hr₁, hδ₁, hC₂, hB1⟩ := upperB1_small_phase
  obtain ⟨r₂, δ₂, C₃, hr₂, hδ₂, hC₃, hsec⟩ := csub_secant_close_phase
  set Cψ : ℝ := C₁ with hCψ
  have hK : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
  refine ⟨τ0, C₁, Cψ, min r₁ r₂, min (min δ₁ δ₂) (min (1 / 4) (1 / (C₁ + 1))), max C₂ C₃, hτ0, hC₁,
    hC₁.le, lt_min hr₁ hr₂, lt_min (lt_min hδ₁ hδ₂) (lt_min (by norm_num) (by positivity)),
    lt_max_of_lt_left hC₂, fun δ hδ hδδ => ?_⟩
  have hδ1 : δ < δ₁ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ < δ₂ := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδC : δ < 1 / (C₁ + 1) := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : Cψ * δ ≤ 1 := by
    have h1 : δ * (C₁ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδC
    nlinarith only [h1, hδ, hC₁]
  obtain ⟨Ψc, hd, hreal, hb, -, hcl⟩ := hΨ δ hδ hδ4
  have hτ0' : τ0 = τ0 := rfl
  refine ⟨Ψc, hd, hreal, hb, hcl, fun r hr hr₀ hrK k M Ψ c F hk hM0 hM1 hc hΨc hψb hFd hFb => ⟨?_, ?_⟩⟩
  · intro A hA hAr
    have hψd : DifferentiableOn ℂ (psiTilde psiKtip Ψc) (ball (0 : ℂ) r) :=
      (psiTilde_holo hK hd hb).1.mono (ball_subset_ball hrK)
    have hψε : ∀ a ∈ ball (0 : ℂ) r, ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ Cψ * δ :=
      fun a ha => hcl a (ball_subset_ball hrK ha)
    obtain ⟨B1, h1, h2, h3⟩ := hB1 r hr (hr₀.trans (min_le_left _ _)) δ k M Cψ Ψ c F (psiTilde psiKtip Ψc) hδ hδ1 hk hM0 hM1
      hC₁.le hCδ hc hΨc hFd hFb hψd hψb hψε A hA hAr
    refine ⟨B1, h1, h2, fun a ha => (h3 a ha).trans ?_⟩
    have hra : 0 < gammaRad r / 2 := by have := gammaRad_pos hr; positivity
    have hr3 : 0 ≤ (1 / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c)) := by
      have : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
      have : 0 ≤ Ψ / c := by positivity
      have : 0 ≤ 1 / k := by positivity
      positivity
    have e : (C₂ / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c)) =
        C₂ * ((1 / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c))) := by ring
    have e' : (max C₂ C₃ / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c)) =
        max C₂ C₃ * ((1 / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c))) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr3
  · intro a τ ha hτ
    have hψd : DifferentiableOn ℂ (psiTilde psiKtip Ψc) (ball (0 : ℂ) r) :=
      (psiTilde_holo hK hd hb).1.mono (ball_subset_ball hrK)
    have hψε : ∀ a ∈ ball (0 : ℂ) r, ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ Cψ * δ :=
      fun a ha => hcl a (ball_subset_ball hrK ha)
    refine (hsec r hr (hr₀.trans (min_le_right _ _)) δ k M Cψ Ψ c F (psiTilde psiKtip Ψc) hδ hδ2 hk hM0 hM1 hC₁.le hCδ hc
      hΨc hFd hFb hψd hψb hψε a τ ha hτ).trans ?_
    have hr4 : 0 ≤ (1 / r ^ 4) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c + ‖τ‖)) := by
      have : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
      have : 0 ≤ Ψ / c := by positivity
      have : 0 ≤ 1 / k := by positivity
      positivity
    have e : (C₃ / r ^ 4) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c + ‖τ‖)) =
        C₃ * ((1 / r ^ 4) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c + ‖τ‖))) := by ring
    have e' : (max C₂ C₃ / r ^ 4) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c + ‖τ‖)) =
        max C₂ C₃ * ((1 / r ^ 4) * ((1 + Cψ) * (δ + 1 / k + M + Ψ / c + ‖τ‖))) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB_close_ampB0_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB_close_ampB0_phase

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperB1_small_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperB1_small_phase

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.csub_secant_close_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csub_secant_close_phase

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperBC_of_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperBC_of_E0

end FormalResearch.ModularBootstrap.FiveTerm
