module

public import FormalResearch.ModularBootstrap.Spin.SpinZAssembly

/-!
# SPIN-Z: Corollary ISL-F (`isl:finite`), part (a), conditional on `SpinZLowerBound`

Paper II `spinning_integer_overview.tex`, Corollary ISL-F(a): on the unitarity cone
`Omega_u = Omega_{-1/2}^Z` (`spinIntSet a (1/2)`, `h, hbar >= 0`), every positive crossing measure has gap
`Delta_gap <= Delta_best^{spinless}(c)`; some attaining measure is swap-invariant; the largest gap is
`Delta_best^B(Omega_u) = n/Lambda_V + A_opt n^{1/3} + o(n^{1/3})`.  This is `isl_main_of_lower` at
`eta = 1/2` (the class `B` needs no continuation, so `eta = 1/2` is allowed) read through
`IsGreatest`.  "Full `SL(2,Z)` crossing" is, as in `SpinZAssembly`, the Lean `SpinCrossingMeasureOn`
(thermal crossing of an integer-spin, swap-invariant measure).
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Spin

/-- **`isl:finite`(a), conditional on `SpinZLowerBound`.**  There is `C_+` such that for all `eps > 0`
and all large `c` (`n = c - 1`, `a = n/12`, `Omega_u = spinIntSet a (1/2)`):
(i) every `tau > 0` carrying a crossing measure on `Omega_u(tau)` has `a + tau <= Delta_best^{spinless}(c)`;
(ii) the largest such `tau` is `T^B_{Omega_u}`, attained by a swap-invariant crossing measure;
(iii) `Delta_best^B(Omega_u) = a + T^B_{Omega_u}` lies between `n/Lambda_V + (A_opt - eps) n^{1/3}` and
`n/Lambda_V + A_opt n^{1/3} + C_+`. -/
theorem isl_finite_a_of_lower (hL : SpinZLowerBound) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      (∀ τ : ℝ, 0 < τ →
        Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2)) τ)) →
        (c - 1) / 12 + τ ≤ virasoroProblem.Delta_best (c - 1)) ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2)) τ))}
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅) ∧
      (∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2))
            (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅)),
        IsSwapInvariantMeasure meas.ν) ∧
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp := by
  obtain ⟨Cp, hCp⟩ := isl_main_of_lower hL (η := 1 / 2) (by norm_num)
  refine ⟨Cp, fun ε hε => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hCp ε hε
  refine ⟨c₀, fun c hc => ?_⟩
  obtain ⟨hlow, hint, hup, hS4, hG, hmeas⟩ := hc₀ c hc
  simp only [Set.empty_union] at hG
  obtain ⟨m, hm⟩ := hmeas
  have hmeas' : ∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
      (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2))
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅)),
      IsSwapInvariantMeasure meas.ν :=
    ⟨⟨m.ν, by simpa using m.supp, m.finite_laplace, m.crossing⟩, hm⟩
  refine ⟨fun τ hτ hne => ?_, hG, hmeas', hlow.trans hint, hup.trans hS4⟩
  have hτle : τ ≤ spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅ :=
    hG.2 ⟨hτ, hne⟩
  have : (c - 1) / 12 + τ ≤ spinDeltaBestReal ((c - 1) / 12)
      (spinIntSet ((c - 1) / 12) (1 / 2)) := by
    unfold spinDeltaBestReal; linarith
  exact this.trans hup

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_a_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_a_of_lower

end FormalResearch.ModularBootstrap.Spin.SpinZ
