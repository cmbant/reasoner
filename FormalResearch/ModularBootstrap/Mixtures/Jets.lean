module

public import FormalResearch.ModularBootstrap.Mixtures.WeightAxioms
public import FormalResearch.ModularBootstrap.Mixtures.JetsBase

/-!
# `pmix:jets`: the parts of Proposition PM.13 that are mixture-specific (`positive_mixtures.tex`)

Proposition PM.13 identifies the exact boundary minimum `j(w, A) = inf 𝒥_{w,A} = α_tip g₁(w, A)` for the amplitude
`A` of a common source (via `ctu:jets`, `ctu:common-functional`: the outer function `G_outer^{(w,A)} = G_outer^{(w,1)} G_{A,4}`,
`G_{A,4} = exp L_f(P(z))`), and compares it with the components of a positive mixture by Jensen's inequality (`pmix:jensen`).

**What is formalised here** (all unconditional unless stated):

* `pmix_jets_hyp` (the first paragraph of the proof): the amplitude `A` of a common source satisfies the hypotheses of
  `ctu:jets` (`JetAmplitude`): real analytic (in fact entire) on a neighbourhood of `[ξ_*, ∞)`, `0 < d_λ Q_0(e^{-4πξ_*}) ≤ A ≤ ‖λ‖_TV`
  there, and `|A'| ≤ 4π S ‖λ‖_TV` (`S` the maximal shift, `≤ a₀`); no finiteness and no separation of the shifts is used.
* `xChart`, `xChart_hasDerivAt`, `shift_integral`: the chart `x(t) = π⁻¹ arsinh √q`, `q = √(1+t²)` of `ctu:jets` and the
  shift integral `∫₀^∞ x'(t)/t dt = ξ_*/√2` (`x'(t)/t = 1/(2π q^{3/2} √(1+q))`, antiderivative
  `(π√2)⁻¹ arsinh(t/(1+q))`).  This is the value of the contribution of a shift `r_i`: `-4π r_i ξ_*/√2`.
* `pmix_jensen`: the Jensen comparison.  For a mixture with `A = ∑ d_i A_i`, `A_i(x) = e^{-4π r_i x} Q_i(e^{-4πx})`,
  `p_i = d_i A_i(ξ_*)/A(ξ_*)`, `F_A(t) = log(A(x(t))/A(ξ_*))`, `F_i(t) = log(A_i(x(t))/A_i(ξ_*))`:
  `∑ p_i ∫₀^∞ F_i/t² dt ≤ ∫₀^∞ F_A/t² dt`, with equality iff the normalised component amplitudes coincide on `[ξ_*, ∞)`.
  (`∫ F/t² dt` is the integrated-by-parts form of `I₁(A) = ∫ ℓ`; here the integrability of the six integrands is a hypothesis; `pmix_jensen_full` discharges it.)

**General amplitude.** The identification of `∫ F/t²` with `j(w, A)` and `ctu:jets`/`ctu:common-functional` at a general
amplitude are proved in `Mixtures/{JetsAmp,JetsOuter,JetsAmpIntegrals,JetsG1,JetsG3}`; `pmix:jets` and `pmix:jensen` for
`j(w, A)` itself are `PmixJets.pmix_jets_common` and `PmixJets.pmix_jensen_full`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms

/-! ### The hypotheses of `ctu:jets` for the amplitude of a common source -/

/-- **`pmix:jets`, hypotheses of `ctu:jets` and `ctu:common-functional`.**  The amplitude `A(x) = ∫ e^{-4πrx} dλ(r)`
of a common source is entire, `d_λ Q_0(e^{-4πξ_*}) ≤ A ≤ ‖λ‖_TV` on `x ≥ ξ_*`, and `|A'| ≤ 4π a₀ ‖λ‖_TV` on `x ≥ 0`
(`a₀` the charge threshold, which bounds every shift). -/
theorem pmix_jets_hyp (C : CommonSource) :
    JetAmplitude C.src.ampl ∧
      (∀ x : ℝ, xiStar ≤ x → C.F.d * C.F.prob.nullPoly (Real.exp (-4 * π * xiStar)) ≤ C.src.ampl x ∧
        C.src.ampl x ≤ C.src.tv) ∧
      (∀ x : ℝ, 0 ≤ x → |deriv C.src.ampl x| ≤ 4 * π * C.a₀ * C.src.tv) := by
  have hξ := xiStar_pos
  have hA0 := C.at_ (le_refl C.a₀)
  obtain ⟨-, hb, -, -, -⟩ := pmix_weight_b C hξ
  have hnp := (nullPoly_exp_bounds C.F.prob hξ).1
  have hlo : 0 < C.F.d * C.F.prob.nullPoly (Real.exp (-4 * π * xiStar)) := mul_pos C.F.hd hnp
  have hdv : ∀ x : ℝ, 0 ≤ x → |deriv C.src.ampl x| ≤ 4 * π * C.a₀ * C.src.tv := fun x hx =>
    (C.src.abs_deriv_ampl_le hx).trans (by
      have := C.src.tv_nonneg
      have h1 : C.src.S ≤ C.a₀ := hA0.shift
      have := Real.pi_pos
      gcongr)
  refine ⟨⟨fun x _ => C.src.analyticAt_ampl x, ⟨_, hlo, fun x hx => (hb hx).1⟩,
    ⟨C.src.tv, fun x hx => (hb hx).2⟩,
    ⟨4 * π * C.a₀ * C.src.tv, fun x hx => hdv x (hξ.le.trans hx)⟩⟩, fun x hx => hb hx, hdv⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_jets_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_jets_hyp

end FormalResearch.ModularBootstrap.Mixtures
