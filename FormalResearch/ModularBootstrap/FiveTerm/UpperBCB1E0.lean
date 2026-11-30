module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCPhase

/-!
# `|B_1| + |∂_a B_1| ≤ C c^{-2/3}` (`E4`; TeX line 971, `cts:regI-vdC`)

`upperB1_precision_of_E0` is the `B_1` clause of `E4` in its stated form.  From `upperB1_small_phase` (`B_1 = O(δ + 1/k + M + ε_ψ + Ψ/c)`,
which uses only Lemma BC and `Õ_0(-a; a) = 0`; no Hermitian structure is needed because `M = O(λ) = O(c^{-2/3})` is already of the target
order) with `ε_ψ = C_ψ δ` (`E0ii'`), `k = c`, `M ≤ C_m c^{-2/3}` (`M ≍ λ`) and `δ ≤ C_d c^{-2/3}` (`δ = K_δ c^{-1} log c`):
`|B_1| + |B_1'| ≤ C c^{-2/3}`.  Without the hypothesis on `δ` the same proof gives the strongest form `C (c^{-2/3} + δ)`
(`upperB1_small_phase`; design 4.7 amendment).  Class: proved from `E0`, `E0ii'`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

lemma inv_le_rpow_neg_two_thirds {c : ℝ} (hc : 1 ≤ c) : 1 / c ≤ c ^ (-(2 / 3) : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_le hc (show (-1 : ℝ) ≤ -(2 / 3) by norm_num)
  rw [Real.rpow_neg_one] at h
  rwa [one_div]

/-- **`B_1` of `E4`: `|B_1| + |B_1'| ≤ C c^{-2/3}`.**  Class: proved from `E0`, `E0ii'`. -/
theorem upperB1_precision_of_E0 (h0 : E0) (h0' : E0ii') :
    ∃ τ0 CΨ Cψ r₀ δ₀ : ℝ, 0 < τ0 ∧ 0 < CΨ ∧ 0 ≤ Cψ ∧ 0 < r₀ ∧ 0 < δ₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → r ≤ psiKtip * τ0 →
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
          (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDelta δ τ : ℂ)) ∧ (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ CΨ) ∧
          (∀ a ∈ ball (0 : ℂ) (psiKtip * τ0), ‖psiTilde psiKtip Ψc a - virPsi 0 a‖ ≤ Cψ * δ) ∧
          ∀ (c M Cd Cm : ℝ) (F : ℂ → ℂ), 1 ≤ c → 0 ≤ M → M ≤ 1 → 0 ≤ Cd → 0 ≤ Cm →
            δ ≤ Cd * c ^ (-(2 / 3) : ℝ) → M ≤ Cm * c ^ (-(2 / 3) : ℝ) → psiKtip * CΨ ≤ c * gammaRad r →
            DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
            ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
              ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧
                (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ c c F (psiTilde psiKtip Ψc)) ∧
                ∀ a ∈ Icc (-A) A, |B1 a| + |deriv B1 a| ≤
                  C * ((1 + Cψ) * (1 + Cd + Cm + psiKtip * CΨ)) * c ^ (-(2 / 3) : ℝ) := by
  obtain ⟨τ0, CΨ, Cψ, r₀, δ₀, C, hτ0, hCΨ, hCψ, hr₀, hδ₀, hC, hmain⟩ := upperBC_of_E0 h0 h0'
  have hK : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
  refine ⟨τ0, CΨ, Cψ, r₀, δ₀, hτ0, hCΨ, hCψ, hr₀, hδ₀, fun r hr hrr hrK => ?_⟩
  have hra : 0 < gammaRad r / 2 := by have := gammaRad_pos hr; positivity
  refine ⟨(C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) + 1, by positivity, fun δ hδ hδδ => ?_⟩
  obtain ⟨Ψc, hd, hreal, hb, hcl, hr'⟩ := hmain δ hδ hδδ
  refine ⟨Ψc, hd, hreal, hb, hcl, fun c M Cd Cm F hc1 hM0 hM1 hCd hCm hδc hMc hΨc hFd hFb A hA hAr => ?_⟩
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  have hψb : ∀ a ∈ ball (0 : ℂ) r, ‖psiTilde psiKtip Ψc a‖ ≤ psiKtip * CΨ := fun a ha =>
    (psiTilde_holo hK hd hb).2 a (ball_subset_ball hrK ha)
  obtain ⟨B1, h1, h2, h3⟩ := (hr' r hr hrr hrK c M (psiKtip * CΨ) c F hc1 hM0 hM1 hcpos hΨc hψb hFd hFb).1 A hA hAr
  refine ⟨B1, h1, h2, fun a ha => (h3 a ha).trans ?_⟩
  have hp : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hcpos.le _
  have hinv := inv_le_rpow_neg_two_thirds hc1
  have hΨ0 : 0 ≤ psiKtip * CΨ := by positivity
  have hΨc' : psiKtip * CΨ / c ≤ psiKtip * CΨ * c ^ (-(2 / 3) : ℝ) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hΨ0
  have hinner : (1 + Cψ) * (δ + 1 / c + M + psiKtip * CΨ / c) ≤
      ((1 + Cψ) * (1 + Cd + Cm + psiKtip * CΨ)) * c ^ (-(2 / 3) : ℝ) := by
    have hs : δ + 1 / c + M + psiKtip * CΨ / c ≤ (Cd + 1 + Cm + psiKtip * CΨ) * c ^ (-(2 / 3) : ℝ) := by
      nlinarith only [hδc, hinv, hMc, hΨc']
    calc (1 + Cψ) * (δ + 1 / c + M + psiKtip * CΨ / c) ≤ (1 + Cψ) * ((Cd + 1 + Cm + psiKtip * CΨ) * c ^ (-(2 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (by linarith)
      _ = ((1 + Cψ) * (1 + Cd + Cm + psiKtip * CΨ)) * c ^ (-(2 / 3) : ℝ) := by ring
  have hKr : 0 ≤ (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) := by positivity
  have hSp : 0 ≤ ((1 + Cψ) * (1 + Cd + Cm + psiKtip * CΨ)) * c ^ (-(2 / 3) : ℝ) := by positivity
  calc (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * ((1 + Cψ) * (δ + 1 / c + M + psiKtip * CΨ / c)) ≤
      (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * (((1 + Cψ) * (1 + Cd + Cm + psiKtip * CΨ)) * c ^ (-(2 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left hinner hKr
    _ ≤ (((C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) + 1) * ((1 + Cψ) * (1 + Cd + Cm + psiKtip * CΨ))) * c ^ (-(2 / 3) : ℝ) := by
        nlinarith only [hSp]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperB1_precision_of_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperB1_precision_of_E0

end FormalResearch.ModularBootstrap.FiveTerm
