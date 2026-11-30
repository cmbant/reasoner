module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiUpTau

/-!
# The holomorphic phase `ψ̃` of the explicit amplitude from `E0 (ii)` (`cts:regI-vdC`; `E4`)

`E0 (ii)` gives, for each `δ ∈ (0, 1/4)`, a holomorphic `Ψ_c` on `ball 0 τ_0`, `‖Ψ_c‖ ≤ C`, with `Ψ_c τ = psiDelta δ τ` on the reals.
By `psiUp_eq_psiDelta` the saddle-linear phase is `ψ^up_δ(a) = -K Ψ_δ(-a/K)` for `-a₁ < a < 0`, `K = 2^{2/3} β_tip`.  Hence
`ψ̃(a) := -K Ψ_c(-a/K)` is holomorphic on `ball 0 (K τ_0)`, bounded by `K C`, real at `0`, and equals `ψ^up_δ` on `-α < a < 0` with
`α = min a₁ (K τ_0)`: exactly the hypotheses on the phase of `upperCpre_global_free` and `upperCpre_band_chi1`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- The rescaled phase `ψ̃(a) = -K Ψ_c(-a/K)`. -/
noncomputable def psiTilde (K : ℝ) (Ψc : ℂ → ℂ) (a : ℂ) : ℂ := -(K : ℂ) * Ψc (-a / (K : ℂ))

/-- `ψ̃` is holomorphic on `ball 0 (K τ_0)` and bounded there by `K C`, for `Ψ_c` holomorphic on `ball 0 τ_0` with `‖Ψ_c‖ ≤ C`.
Class: proved. -/
lemma psiTilde_holo {K τ0 C : ℝ} (hK : 0 < K) {Ψc : ℂ → ℂ} (hd : DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0))
    (hb : ∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) :
    DifferentiableOn ℂ (psiTilde K Ψc) (ball (0 : ℂ) (K * τ0)) ∧
      ∀ a ∈ ball (0 : ℂ) (K * τ0), ‖psiTilde K Ψc a‖ ≤ K * C := by
  have hmem : ∀ a ∈ ball (0 : ℂ) (K * τ0), -a / (K : ℂ) ∈ ball (0 : ℂ) τ0 := by
    intro a ha
    rw [mem_ball_zero_iff] at ha ⊢
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hK.le, div_lt_iff₀ hK]
    linarith
  refine ⟨?_, ?_⟩
  · intro a ha
    have h1 : DifferentiableAt ℂ Ψc (-a / (K : ℂ)) := hd.differentiableAt (isOpen_ball.mem_nhds (hmem a ha))
    have h2 : DifferentiableAt ℂ (fun a : ℂ => -a / (K : ℂ)) a := (differentiableAt_id.neg).div_const _
    exact (((differentiableAt_const (-(K : ℂ))).mul (h1.comp a h2))).differentiableWithinAt
  · intro a ha
    unfold psiTilde
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hK.le]
    exact mul_le_mul_of_nonneg_left (hb _ (hmem a ha)) hK.le

/-- **The phase from `E0`.**  From `E0` there are `K, Ψ', α, r_E > 0` such that for every `δ ∈ (0, 1/4)` there is `ψ̃` holomorphic on
`ball 0 r_E`, bounded by `Ψ'` there, equal to `ψ^up_δ` on `-α < a < 0`, and real at `0` (`ψ̃(0) = -K Ψ_δ(0)`).  The constants are
independent of `δ`.  Class: proved from `E0`. -/
theorem psiTilde_of_E0 (h0 : E0) : ∃ K Ψ' α rE : ℝ, 0 < K ∧ 0 ≤ Ψ' ∧ 0 < α ∧ 0 < rE ∧ α ≤ rE ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ ψt : ℂ → ℂ, DifferentiableOn ℂ ψt (ball (0 : ℂ) rE) ∧
      (∀ a ∈ ball (0 : ℂ) rE, ‖ψt a‖ ≤ Ψ') ∧
      (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUp δ a : ℝ) : ℂ)) ∧ ∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ) := by
  obtain ⟨-, τ0, C, hτ0, hC, hΨ⟩ := h0
  obtain ⟨a₁, ha₁, hup⟩ := psiUp_eq_psiDelta
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hKdef
  have hK : 0 < K := by have := betaTip_pos; positivity
  refine ⟨K, K * C, min a₁ (K * τ0), K * τ0, hK, by positivity, lt_min ha₁ (by positivity), by positivity,
    min_le_right _ _, fun δ hδ hδ4 => ?_⟩
  obtain ⟨⟨Ψc, hd, hreal, hb, -⟩, -⟩ := hΨ δ hδ hδ4
  obtain ⟨hψd, hψb⟩ := psiTilde_holo hK hd hb
  refine ⟨psiTilde K Ψc, hψd, hψb, ?_, ?_⟩
  · intro a ha haα
    have haK : |a| < K * τ0 := haα.trans_le (min_le_right _ _)
    have ha1 : -a₁ < a := by
      have := haα.trans_le (min_le_left _ _)
      rw [abs_lt] at this; exact this.1
    have hτ : |-a / K| < τ0 := by
      rw [abs_div, abs_neg, abs_of_pos hK, div_lt_iff₀ hK]; linarith
    unfold psiTilde
    have h1 : -(a : ℂ) / (K : ℂ) = ((-a / K : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hreal _ hτ, hup δ a ha1 ha]
    push_cast
    ring
  · refine ⟨-K * psiDelta δ 0, ?_⟩
    unfold psiTilde
    have h1 : -(0 : ℂ) / (K : ℂ) = ((0 : ℝ) : ℂ) := by simp
    rw [h1, hreal 0 (by rw [abs_zero]; exact hτ0)]
    push_cast
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.psiTilde_of_E0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiTilde_of_E0

end FormalResearch.ModularBootstrap.FiveTerm
