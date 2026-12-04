module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL17

/-!
# SPIN-Z Part L (L2, part v): full-class signed-reference pairing and `eq:L13` (`spinnotes:L0b`(3))

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L0b`(3) (second bullet) and
Lemma `spinnotes:L2`(3) (`eq:L13`) on the full continuous-spin test class `SpinTestClass a`
(`\overline{\mathcal A}_{\rm spin}`).

Using `spinZ_eqL17` (`SpinZEqL17`, `eq:L17`), we discharge the conditional hypothesis of
`SpinZRefCrossing.spinZ_muRef_pairing_of_sigmaErr_bound` for all `a ≥ 100`, obtaining:
* **`spinZ_muRef_pairing_full`** (`spinnotes:L0b`(3), `spinnotes:L2`(3)): for every `a ≥ 100`
  and `Φ ∈ SpinTestClass a`, `spinEvalT Φ` is integrable against `muRefPos a` and `muRefNeg a`
  and satisfies `muRefIntegral a (spinEvalT Φ) = -spinPhiVac a Φ`.
* **`spinZ_eqL13_full`** (`spinnotes:L0b`(3), `spinnotes:L2`(3), `eq:L13`): for every `a ≥ 100`,
  `T : ℝ`, and `Φ ∈ SpinTestClass a` nonnegative on `narOmega ∩ {t_L + t_R ≥ T}`,
  `M[Φ] + Φ_vac - ∫ |Φ| d|σ_err| ≤ 2 ∫_{t_L + t_R < T} Φ_- dμ_+`.
-/

@[expose] public section

open Real MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- **Full-class signed-reference pairing (`spinnotes:L0b`(3), `spinnotes:L2`(3)):**
for all `a ≥ 100` and every `Φ ∈ SpinTestClass a`, `spinEvalT Φ` is integrable against
`muRefPos a` and `muRefNeg a`, and satisfies `∫ Φ dμ_ref = -Φ_vac`. -/
theorem spinZ_muRef_pairing_full {a : ℝ} (ha : 100 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) :
    Integrable (spinEvalT Φ) (muRefPos a) ∧
    Integrable (spinEvalT Φ) (muRefNeg a) ∧
    muRefIntegral a (spinEvalT Φ) = -spinPhiVac a Φ := by
  obtain ⟨C4, hC4_pos, hL17⟩ := spinZ_eqL17
  have ha2 : 2 ≤ a := by linarith
  have hCσ : 0 ≤ C4 * a ^ 3 * Real.exp (-17 * √a) := by positivity
  exact spinZ_muRef_pairing_of_sigmaErr_bound ha2 hCσ (fun hΨ => hL17 ha hΨ) hΦ

/-- **Full-class signed half-mass inequality (`spinnotes:L0b`(3), `spinnotes:L2`(3), `eq:L13`):**
for all `a ≥ 100`, `T : ℝ`, and every `Φ ∈ SpinTestClass a` satisfying `0 ≤ spinEvalT Φ p` on
`narOmega ∩ {t_L + t_R ≥ T}`,
`M[Φ] + Φ_vac - ∫ |Φ| d|σ_err| ≤ 2 ∫_{t_L + t_R < T} Φ_- dμ_+`. -/
theorem spinZ_eqL13_full {a T : ℝ} (ha : 100 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ)
    (hnonneg : ∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) :
    (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) + spinPhiVac a Φ -
        (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a)) ≤
      2 * ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-spinEvalT Φ p) 0 ∂(muPlus a) := by
  obtain ⟨hp, hn, hpair⟩ := spinZ_muRef_pairing_full ha hΦ
  exact spinZ_eqL13_of_pairing hp hn hpair hnonneg

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_full

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL13_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL13_full

end FormalResearch.ModularBootstrap.Spin.SpinZ
