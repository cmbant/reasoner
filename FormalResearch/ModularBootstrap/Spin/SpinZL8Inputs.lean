module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Average
public import FormalResearch.ModularBootstrap.Spin.SpinZNuTildeShift

/-!
# SPIN-Z Part L (L11): the Lemma L.6 input of the Theorem L.8 assembly

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.6 (`spinnotes:L6`,
`eq:L29`). The Theorem L.8 assembly (`SpinZL8Sign`) takes it as a hypothesis, stated here as the exact
paper claim, normalised to `M[Φ] = 1` as in `spinZ_L5_eqL28`; it is proved from `SpinZEnclosures` as
`spinZL6Localisation_holds` (`SpinZL8Final`).

* `SpinZL6Localisation` (`spinnotes:L6`): the absolute mass of `H_n` against `dν̃_V` on `{t < T}`
  outside the box `|t_L - t_R| ≤ J_max`, `t ≥ κ_* a - K_1 a^{1/3} (log a)^{2/3}` is `O(a^{-20})`, for
  every feasible normalised `Φ` with `Φ_vac ≥ -a^{-42}` and `|T - κ_* a| ≤ U_0 a^{1/3}` (the paper's
  "`u_{1,n}` ranges over a fixed bounded interval", `T = κ_* a - s_a u_1`). `eq:L29` is this together
  with `eq:L28`(4) of `spinZ_L5_eqL28` and swap symmetry (derived in `SpinZL8Assembly`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Finset
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **Lemma L.6 (`spinnotes:L6`), box localisation of the `a^{-20}` absolute mass** (proved from
`SpinZEnclosures` as `spinZL6Localisation_holds`).
For every `U₀ > 0` there are constants `K₁, C₁, C > 0` and `a₀` such that for all `a ≥ a₀`, every
`T` with `|T - κ_* a| ≤ U₀ a^{1/3}` and every `Φ ∈ SpinTestClass a` with `Φ ≥ 0` on
`Ω_0^ℤ(T)`, `Φ_vac ≥ -a^{-42}` and `M[Φ] = 1`, the absolute mass of
`H_n = nuTildeHn a (spinEvalT Φ) (6K) (3K)` against `dν̃_V` on `{t < T}` outside the box
`|t_L - t_R| ≤ J_max(C₁, a)`, `t ≥ κ_* a - K₁ a^{1/3} (log a)^{2/3}` is at most `C a^{-20}`. -/
def SpinZL6Localisation : Prop :=
  ∀ {U₀ : ℝ}, 0 < U₀ →
    ∃ K₁ C₁ C a₀ : ℝ, 0 < K₁ ∧ 0 < C₁ ∧ 0 < C ∧ 100 ≤ a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {T : ℝ}, |T - kappaStar * a| ≤ U₀ * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax C₁ a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹)

end FormalResearch.ModularBootstrap.Spin.SpinZ
