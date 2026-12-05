module

public import FormalResearch.ModularBootstrap.Spin.SpinZSmallSpin
public import FormalResearch.ModularBootstrap.Spin.SpinZNearTipSlit

/-!
# SPIN-Z: assembly of the small-spin inputs of the L6 tip averaging (`spinnotes:L3a`)

One set of witnesses for the `P_4` case `0 < Δ ≤ 1/20000`, `0 ≤ δ ≤ Δ`, `κ = κ_* - δ`, `d = δ + Δ²`:
the `k1_edge` majorant `Em` and the `k1_slit` majorant clamped by the near-tip cap
(`SpinZNearTipSlit.slit_clamp`), for which both `12 C₁^eff ≤ -7 d` (`σ ≥ 7d`) and
`B_S ≤ c₁ Δ²` hold, together with `K ≤ c₂ Δ` (`SpinZTipJet.p4_tip_inversion_cost`) and the resulting
`D₂ ≤ C (c₁ + c₂) √d` (`smallSpin_D2_le`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- **Small-spin inputs of the L6 tip averaging, `P_4` case.** There are `v₁ ∈ (0,1/2]`, `C_cap ≥ 0`,
`c₂ ≥ 0`, `δ_ζ > 0` such that
(i) (`K = O(Δ)`) `|Δ (P_4(q;ζ) - h_4(ζ))| ≤ (c₂ Δ) |ζ|²` for `Re ζ ≥ 0`, `|ζ| ≤ δ_ζ`, `|q| ≤ 3/2`, `Δ ≥ 0`;
(ii) for `0 ≤ δ ≤ Δ`, `0 < Δ ≤ 1/20000`, `κ = κ_* - δ` there are `Em`, `Tm` with the majorant
properties, `12 C₁^eff ≤ -7 (δ + Δ²)`, the pointwise near-tip bound `Tm v / v² ≤ C_cap Δ²` on
`0 < v ≤ v₁` and `∫ Tm/v² ≤ (π/2)(10.94) Δ²`, so that
`B_S := C_cap Δ² + ∫ Tm/v² ≤ (C_cap + 5.47 π) Δ²`;
(iii) the consumer's `D₂ ≤ B √d` : any `D₂ ≤ C (B_S + c₂ Δ)` gives `D₂ ≤ C (c₁ + c₂) √(δ + Δ²)`,
`c₁ = C_cap + 5.47 π`. -/
theorem smallSpin_L6iii_inputs (E : SpinZEnclosures) :
    ∃ v₁ Ccap c₂ δζ : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧ 0 ≤ c₂ ∧ 0 < δζ ∧
      (∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ δζ → ∀ q : ℂ, ‖q‖ ≤ 3 / 2 → ∀ Δ : ℝ, 0 ≤ Δ →
        ‖(Δ : ℂ) * ((p4DataHat ζ).P q - (p4DataHat ζ).h)‖ ≤ (c₂ * Δ) * ‖ζ‖ ^ 2) ∧
      ∀ δ Δ : ℝ, 0 ≤ δ → δ ≤ Δ → 0 < Δ → Δ ≤ 1 / 20000 →
        ∃ Em Tm : ℝ → ℝ,
          IsEdgeMaj (p4Fam Δ) (kappaStar - δ) Δ Em ∧
          IsSlitMajTrial (p4Fam Δ) (kappaStar - δ) Δ Tm ∧
          IntervalIntegrable (fun s => max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s))
            volume 0 1 ∧
          IntervalIntegrable (fun v => Tm v / v ^ 2) volume 0 1 ∧
          2 / π * ∫ s in (0 : ℝ)..1,
              max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) ≤ 373 / 100 * Δ ^ 2 ∧
          szF12 (kappaStar - δ) Δ +
              2 / π * (∫ s in (0 : ℝ)..1,
                (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) -
                  Δ * rStar (edgeU0 s))) +
              2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ -7 * (δ + Δ ^ 2) ∧
          (∀ v : ℝ, 0 < v → v ≤ v₁ → Tm v / v ^ 2 ≤ Ccap * Δ ^ 2) ∧
          Ccap * Δ ^ 2 + (∫ v in (0 : ℝ)..1, Tm v / v ^ 2) ≤ (Ccap + 547 / 100 * π) * Δ ^ 2 ∧
          ∀ C D2 : ℝ, 0 ≤ C →
            D2 ≤ C * (Ccap * Δ ^ 2 + (∫ v in (0 : ℝ)..1, Tm v / v ^ 2) + c₂ * Δ) →
            D2 ≤ C * ((Ccap + 547 / 100 * π) + c₂) * √(δ + Δ ^ 2) := by
  obtain ⟨v₁, Ccap, hv₁, hv₁h, hCcap, hcl⟩ := slit_clamp
  obtain ⟨δζ, c₂, hδζ, hc₂, hK⟩ := p4_tip_inversion_cost
  refine ⟨v₁, Ccap, c₂, δζ, hv₁, hv₁h, hCcap, hc₂, hδζ, ?_, ?_⟩
  · intro ζ hre hζ q hq Δ hΔ
    have := hK ζ hre hζ q hq Δ hΔ
    linarith [this]
  intro δ Δ hδ0 hδΔ hΔ0 hΔ1
  obtain ⟨Em, Tm, hEm, hTm, hEi, hTi, hEb, hTb, hsig⟩ :=
    smallSpin_sigma_ge_seven E hδ0 hδΔ hΔ0 hΔ1
  have hκ : kappaStar - δ ≤ kappaStar := by linarith
  obtain ⟨Tm', hmaj, hint, hle, hcap, hI⟩ :=
    hcl (kappaStar - δ) Δ Tm hκ hΔ0 (by linarith) hTm hTi
  have hπ : 0 < π := Real.pi_pos
  have hI2 : 2 / π * ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ 2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 :=
    mul_le_mul_of_nonneg_left hI (by positivity)
  have hbud : 2 / π * ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ 1094 / 100 * Δ ^ 2 := hI2.trans hTb
  have hbud' : ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ 547 / 100 * π * Δ ^ 2 := by
    have h2 : 2 / π * (∫ v in (0 : ℝ)..1, Tm' v / v ^ 2) * (π / 2) ≤ 1094 / 100 * Δ ^ 2 * (π / 2) :=
      mul_le_mul_of_nonneg_right hbud (by positivity)
    have e : 2 / π * (∫ v in (0 : ℝ)..1, Tm' v / v ^ 2) * (π / 2) = ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 := by
      field_simp
    rw [e] at h2; linarith
  have hBS : Ccap * Δ ^ 2 + (∫ v in (0 : ℝ)..1, Tm' v / v ^ 2) ≤ (Ccap + 547 / 100 * π) * Δ ^ 2 := by
    nlinarith
  refine ⟨Em, Tm', hEm, hmaj, hEi, hint, hEb, by linarith [hsig, hI2], ?_, hBS, ?_⟩
  · intro v hv hvle
    rw [div_le_iff₀ (by positivity)]
    have := hcap v hv hvle
    linarith
  · intro C D2 hC hD2
    have hc1 : 0 ≤ Ccap + 547 / 100 * π := by positivity
    exact smallSpin_D2_le (BS := Ccap * Δ ^ 2 + (∫ v in (0 : ℝ)..1, Tm' v / v ^ 2)) (K := c₂ * Δ)
      hδ0 hΔ0.le (by linarith) hC hc1 hc₂ hD2 hBS le_rfl

/-- **Plain slice, `δ ≥ Δ`, from the certified input**: `12 C₁^orig = f_κ(Δ) ≤ -2 d`, `d = δ + Δ²`,
so `σ ≥ 2d` with `M ≡ 1`, `E = S = 0`, `K = 0` (no clamped witnesses, `B_S = 0`, `D₂ = 0`). -/
theorem smallSpin_plain_inputs (E : SpinZEnclosures) {δ Δ : ℝ} (hδ1 : δ ≤ 1 / 10000)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) (hΔδ : Δ ≤ δ) :
    szF12 (kappaStar - δ) Δ ≤ -2 * (δ + Δ ^ 2) :=
  szF12_le_neg_two_d E.k4a_quad hδ1 hΔ0 hΔ1 hΔδ

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.smallSpin_L6iii_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallSpin_L6iii_inputs

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.smallSpin_plain_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallSpin_plain_inputs

end FormalResearch.ModularBootstrap.Spin.SpinZ
