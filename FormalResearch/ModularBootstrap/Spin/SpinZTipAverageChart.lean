module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipAverage
public import FormalResearch.ModularBootstrap.Spin.SpinZChartSqrt

/-!
# SPIN-Z Part L (L6): `tip_average` for the concrete chart `zeta_{b_t}`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a
(`spinnotes:L3a`), last paragraph of the proof (`eq:L-tip-average`, `eq:L-scaled-tip`, `eq:L29c`).
The chart hypotheses `hre`, `hnorm` of `tip_average` / `tip_average_scaled` are discharged by the
square-root chart lemma `zetaB_chart` (`Spin/SpinZChartSqrt`); the circle bound `hcirc` and the
holomorphy of `Φ` stay hypotheses.
-/

@[expose] public section

open Real Complex Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **`eq:L-tip-average` for the concrete chart.**  `tip_average` with `ζ = zeta_{b_t}`,
`c₀ = √v₀/2`, `c₁ = √M` (`v₀ ≤ 2π tanh(π b_t)`, `24π(1 + sinh²(π b_t)) ≤ M`),
valid for `0 < r ≤ v₀/(64 M)`. -/
theorem tip_average_zetaB {bt M v0 r a σ L0 P D3 D2 : ℝ} {Φ : ℂ → ℂ}
    (hbt : 0 < bt) (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) (hr : 0 < r) (hr0 : r ≤ v0 / (64 * M))
    (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hP : 0 ≤ P) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2)
    (hΦ : DifferentiableOn ℂ Φ (ball (bt : ℂ) (5 * r)))
    (hcirc : ∀ b : ℂ, ‖b - bt‖ = r → b ≠ bt + r →
      Real.log ‖Φ b‖ ≤ L0 + P * Real.log (1 + ((zetaB (aOfBt bt) b).re)⁻¹) +
        a * (-σ * (zetaB (aOfBt bt) b).re + D3 * ‖zetaB (aOfBt bt) b‖ ^ 3 +
          D2 * ‖zetaB (aOfBt bt) b‖ ^ 2))
    {b' : ℝ} (hb' : |b' - bt| ≤ r / 4) :
    ‖Φ b'‖ ≤ Real.exp (L0 + P * (Real.log (1 + (3 * (√v0 / 2) * √r / 5)⁻¹) + 1) +
      a * (-(2 / π) * σ * (3 * (√v0 / 2) * √r / 5) + D3 * (√M * √r) ^ 3 + D2 * (√M * √r) ^ 2)) := by
  obtain ⟨hre, hnorm⟩ := zetaB_chart hbt hv0 hv hM hr hr0
  exact tip_average (ζ := zetaB (aOfBt bt)) (c0 := √v0 / 2) (c1 := √M) hr ha hσ hP hD3 hD2
    (by have := Real.sqrt_pos.2 hv0; positivity) (Real.sqrt_nonneg _) hΦ hcirc hre hnorm hb'

/-- **`eq:L-scaled-tip` / `eq:L29c` for the concrete chart** (`r = ε² d`, `c₀ = √v₀/2`, `c₁ = √M`). -/
theorem tip_average_scaled_zetaB {bt M v0 a σ L0 P D3 D2 B d ε cs : ℝ} {Φ : ℂ → ℂ}
    (hbt : 0 < bt) (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) (hεd : ε ^ 2 * d ≤ v0 / (64 * M))
    (hd : 0 < d) (hd1 : d ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) (hcs : 0 ≤ cs)
    (hσ : cs * d ≤ σ) (hP : 0 ≤ P) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2)
    (hD3B : D3 ≤ B) (hD2B : D2 ≤ B * √d)
    (hsmall : B * M * (√M + 1) * ε ≤ 6 * (√v0 / 2) / (5 * π) * cs / 2)
    (hΦ : DifferentiableOn ℂ Φ (ball (bt : ℂ) (5 * (ε ^ 2 * d))))
    (hcirc : ∀ b : ℂ, ‖b - bt‖ = ε ^ 2 * d → b ≠ bt + (ε ^ 2 * d : ℝ) →
      Real.log ‖Φ b‖ ≤ L0 + P * Real.log (1 + ((zetaB (aOfBt bt) b).re)⁻¹) +
        a * (-σ * (zetaB (aOfBt bt) b).re + D3 * ‖zetaB (aOfBt bt) b‖ ^ 3 +
          D2 * ‖zetaB (aOfBt bt) b‖ ^ 2))
    {b' : ℝ} (hb' : |b' - bt| ≤ ε ^ 2 * d / 4) :
    ‖Φ b'‖ ≤ Real.exp (L0 + P * (Real.log (1 + 5 / (3 * (√v0 / 2) * ε)) - Real.log d / 2 + 1) -
      a * (6 * (√v0 / 2) / (5 * π) * cs * ε / 2) * (d * √d)) := by
  have hr : 0 < ε ^ 2 * d := by positivity
  obtain ⟨hre, hnorm⟩ := zetaB_chart hbt hv0 hv hM hr hεd
  have hMpos : 0 < M := by nlinarith [Real.pi_pos, (by unfold aOfBt; positivity : 0 ≤ aOfBt bt)]
  refine tip_average_scaled (ζ := zetaB (aOfBt bt)) (c0 := √v0 / 2) (c1 := √M) hd hd1 hε hε1 ha hcs hσ
    hP hD3 hD2 hD3B hD2B (by have := Real.sqrt_pos.2 hv0; positivity) (Real.sqrt_nonneg _) ?_ hΦ hcirc hre hnorm hb'
  rw [Real.sq_sqrt hMpos.le]; exact hsmall

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_zetaB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average_zetaB

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_scaled_zetaB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average_scaled_zetaB

end FormalResearch.ModularBootstrap.Spin.SpinZ
