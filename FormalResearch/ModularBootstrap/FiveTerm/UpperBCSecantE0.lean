module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCPhase

/-!
# `C^up_sub` is the secant coefficient of `B_even` to `O(δ + c^{-1})` (`E4`; TeX 966-975, `cts:regI-vdC`)

`csubUp_secant_of_E0` combines the Hermitian refinement `csub_secant_close_herm` with the phase closeness of `E0ii'`
(`ε_ψ = C_ψ δ`): for the rescaled phase `ψ̃ = psiTilde K Ψ_c` of `E0 (ii)`, the comb remainder `F` of `upperCfu_comb_data`
(`‖F‖ ≤ M`, `M² ≤ C_m/c`: `M ≍ λ`, `λ² ≲ c^{-1}`, `lam_sq_le`) and `k = c`, `‖τ‖ ≤ C_τ δ` (`τ = σ_δ² ≍ δ²`), the divided difference of
`B_even = Ev(ampB)` at `-â, -τ` differs from `[-a, 0] B_{0,ev}` (`divQ_ampB0_eq`: the divided difference defining `C^up_sub`) by at most
`C (δ + 1/c)`.  This is the precision required by `E4`'s third `Ẽ`-term (`O(λ) = O(c^{-2/3})` was not enough, by a factor `c^{1/3}`).
Class: proved from `E0`, `E0ii'`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

/-- **The secant coefficient of `B_even` to `O(δ + c^{-1})`.**  Class: proved from `E0`, `E0ii'`. -/
theorem csubUp_secant_of_E0 (h0 : E0) (h0' : E0ii') :
    ∃ τ0 CΨ Cψ r₀ δ₀ : ℝ, 0 < τ0 ∧ 0 < CΨ ∧ 0 ≤ Cψ ∧ 0 < r₀ ∧ 0 < δ₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → r ≤ psiKtip * τ0 →
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
          (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) ∧ (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ CΨ) ∧
          (∀ a ∈ ball (0 : ℂ) (psiKtip * τ0), ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ Cψ * δ) ∧
          ∀ (c M Cm Cτ : ℝ) (F : ℂ → ℂ), 1 ≤ c → 0 ≤ M → M ≤ 1 → 0 ≤ Cm → 0 ≤ Cτ → M ^ 2 ≤ Cm / c →
            psiKtip * CΨ ≤ c * gammaRad r →
            DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
            (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
            (∀ v : ℝ, |v| < 1 / 32 → (F ((v : ℂ) + Complex.I / 2)).re = 0) →
            ∀ a τ : ℂ, ‖a‖ < gammaRad r → ‖τ‖ < gammaRad r → ‖τ‖ ≤ Cτ * δ →
              ‖divQ (evenPart (fun s => ampB δ c F (psiTilde psiKtip Ψc) s a)) ((r / 2) ^ 2)
                    (-(a + psiTilde psiKtip Ψc a / (c : ℂ))) (-τ) -
                  divQ (evenPart (fun s => ampB0 s a)) ((r / 2) ^ 2) (-a) 0‖ ≤
                C * (1 + Cψ + Cm + Cτ + psiKtip * CΨ) * (δ + 1 / c) := by
  obtain ⟨τ0, C₁, hτ0, hC₁, hΨ⟩ := psiTilde_close_of_E0 h0 h0'
  obtain ⟨r₁, δ₁, hr₁, hδ₁, hherm⟩ := csub_secant_close_herm
  have hK : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
  refine ⟨τ0, C₁, C₁, r₁, min δ₁ (min (1 / 4) (1 / (C₁ + 1))), hτ0, hC₁, hC₁.le, hr₁,
    lt_min hδ₁ (lt_min (by norm_num) (by positivity)), fun r hr hrr hrK => ?_⟩
  obtain ⟨C, hC, hmain⟩ := hherm r hr hrr
  refine ⟨C, hC, fun δ hδ hδδ => ?_⟩
  have hδ1 : δ < δ₁ := hδδ.trans_le (min_le_left _ _)
  have hδ4 : δ < 1 / 4 := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδC : δ < 1 / (C₁ + 1) := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : C₁ * δ ≤ 1 := by
    have h1 : δ * (C₁ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδC
    nlinarith only [h1, hδ, hC₁]
  obtain ⟨Ψc, hd, hreal, hb, -, hcl⟩ := hΨ δ hδ hδ4
  refine ⟨Ψc, hd, hreal, hb, hcl, fun c M Cm Cτ F hc1 hM0 hM1 hCm hCτ hMc hΨc hFd hFb hFh hFre a τ ha hτ hτδ => ?_⟩
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  have hψd : DifferentiableOn ℂ (psiTilde psiKtip Ψc) (ball (0 : ℂ) r) :=
    (psiTilde_holo hK hd hb).1.mono (ball_subset_ball hrK)
  have hψb : ∀ a ∈ ball (0 : ℂ) r, ‖psiTilde psiKtip Ψc a‖ ≤ psiKtip * C₁ := fun a ha =>
    (psiTilde_holo hK hd hb).2 a (ball_subset_ball hrK ha)
  have hψε : ∀ a ∈ ball (0 : ℂ) r, ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ C₁ * δ :=
    fun a ha => hcl a (ball_subset_ball hrK ha)
  have h := hmain δ c M (C₁ * δ) (psiKtip * C₁) c F (psiTilde psiKtip Ψc) hδ hδ1 hc1 hM0 hM1
    (mul_nonneg hC₁.le hδ.le) hCδ hcpos hΨc hFd hFb hFh hFre hψd hψb hψε a τ ha hτ
  refine h.trans ?_
  have hΨ0 : 0 ≤ psiKtip * C₁ := by positivity
  have hcinv : 0 ≤ 1 / c := by positivity
  have hM2 : M ^ 2 ≤ Cm * (1 / c) := by rw [← div_eq_mul_one_div]; exact hMc
  have hΨc' : psiKtip * C₁ / c = psiKtip * C₁ * (1 / c) := by ring
  have hτ' : ‖τ‖ ≤ Cτ * δ := hτδ
  have hsum : δ + 1 / c + C₁ * δ + M ^ 2 + psiKtip * C₁ / c + ‖τ‖ ≤
      (1 + C₁ + Cm + Cτ + psiKtip * C₁) * (δ + 1 / c) := by
    rw [hΨc']
    nlinarith only [hM2, hτ', mul_nonneg hCm hcinv, mul_nonneg hCτ hδ.le, mul_nonneg hC₁.le hcinv,
      mul_nonneg hΨ0 hcinv, mul_nonneg hC₁.le hδ.le, mul_nonneg hCm hδ.le, mul_nonneg hCτ hcinv,
      mul_nonneg hΨ0 hδ.le, hδ.le, hcinv]
  calc C * (δ + 1 / c + C₁ * δ + M ^ 2 + psiKtip * C₁ / c + ‖τ‖) ≤
      C * ((1 + C₁ + Cm + Cτ + psiKtip * C₁) * (δ + 1 / c)) := mul_le_mul_of_nonneg_left hsum hC.le
    _ = C * (1 + C₁ + Cm + Cτ + psiKtip * C₁) * (δ + 1 / c) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.csubUp_secant_of_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csubUp_secant_of_E0

end FormalResearch.ModularBootstrap.FiveTerm
