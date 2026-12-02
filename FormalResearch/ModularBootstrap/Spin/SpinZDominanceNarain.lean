module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDominance
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainDensity

/-!
# SPIN-Z Part A: dominance `eq:L11`, `eq:L12` for the density of the Narain measure `B`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2).  `SpinZDominance` proves `eq:L11`/`eq:L12`
for any `rho_B` dominating the Narain fibre densities (`NarainDominates`); `SpinZNarainDensity` shows that the
density of the Narain measure `B` (`narainB`) is such a function.  Together: for `a >= 100` there is a
density `rho_B` of `B` (its energy marginals `narainBJ a J` dominate `rho_B dE`) for which `eq:L11` (both
lines, all `E > |J|`) and `eq:L12` (on `{Y <= gamma a}`) hold.
-/

@[expose] public section

open scoped Real
open MeasureTheory

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **`eq:L11` and `eq:L12` for the Narain density** (`spinnotes:L2`(2)), `a >= 100`. -/
theorem spinZ_L11_L12_narain {a : ℝ} (ha : 100 ≤ a) :
    ∃ ρB : ℝ → ℤ → ℝ, (∀ J : ℤ, volume.withDensity (fun E => ENNReal.ofReal (ρB E J)) ≤ narainBJ a J) ∧
      (∀ {E : ℝ} {J : ℤ} {N M : ℕ} {j : ℕ} {b : ℂ}, 6 ∣ N → 1 ≤ N → 1 ≤ M → |b.im| ≤ 1 / 2 →
        |(J : ℝ)| < E →
        ‖rhoC a N M 1 j b E J‖ ≤ 102400 * π ^ 2 / 3 * (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J) ∧
          rhoGe2 a N M j b E J ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 *
            Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J)) ∧
      (∀ {E : ℝ} {J : ℤ}, |(J : ℝ)| < E → yExp a E J ≤ gammaK * a →
        ‖rhoSigTail a 0 E J‖ ≤ 102400 * π ^ 2 / 3 * a ^ 4 * Real.exp (-(gammaK * a)) * ρB E J) := by
  obtain ⟨ρB, -, hd, hdens⟩ := exists_narainDominates a
  exact ⟨ρB, hdens, (spinZ_L11_L12 ha hd).1, (spinZ_L11_L12 ha hd).2⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L11_L12_narain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L11_L12_narain

end FormalResearch.ModularBootstrap.Spin.SpinZ
