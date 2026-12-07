module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedAmplitude
public import FormalResearch.ModularBootstrap.Mixtures.PmixJets
public import FormalResearch.ModularBootstrap.Mixtures.CtuJetsStatement
public import FormalResearch.ModularBootstrap.Mixtures.CtuCommonRegularisation
public import FormalResearch.ModularBootstrap.Mixtures.JetsConcavity

/-!
# `pmix:jets` (Proposition PM.13) for general dominated sources `(H_{w, λ})`
(`positive_mixtures.tex`, Proposition PM.13 `pmix:jets`; `constant_term_universality.tex`,
`ctu:jets`, `ctu:common-functional`)

Derives `JetAmplitude D.ampl` and the full common-source conclusions of Proposition PM.13
(`pmix:jets`) for an **arbitrary** general dominated source `D : DominatedSource` (a finite real
signed Borel measure `λ` on `[0, D.S]` satisfying the fixed-charge Cardy floor at `D.a`), from
`(H_{w, λ})` alone — with **no** extra amplitude-floor hypothesis and **no** large-charge or
Bessel-asymptotic hypothesis:

* **`pmix_jets_hyp_dom`**: `JetAmplitude D.ampl`, explicit sandwich
  `D.d * Q₀(e^{-4π ξ_*}) ≤ A_D(x) ≤ ‖λ‖_TV` on `x ≥ ξ_*`, and derivative bound
  `|A_D'(x)| ≤ 4π S ‖λ‖_TV` on `x ≥ 0`.
* **`pmix_jets_dom`**: exact match to `Mixtures.pmix_jets_common` in the general dominated class —
  `IsLeast` of `combJ (WslitWA D.w D.ampl) (KedgeW D.w)` over `HAdm` at
  `jMinWA D.w D.hw D.jetAmplitude_ampl`, explicit formulas for `g₁(w, A_D)` and `g₃(w, A_D)`, and
  quadratic regularisation `comb_regularisation_WA` for `ε ∈ (0, 1)`.
* **`ctu_jets_and_regularisation_dom`**: packages `ctu:jets` (a) (`ctu_jets_a`) and the full
  detuning/smoothness regularisation clause `ctu:common-functional` (3)
  (`ctu_common_regularisation`) for `D.ampl`.
* **`pmix_jets_strict_concave_dom`**: strict Jensen comparison for convex combinations of two
  normalised dominated-source amplitudes `A_D / A_D(ξ_*)`.
* **`pmix_jets_ofFloorAt`**: re-derives the atomic case at a single fixed charge `Fl.At a` (and
  hence for any `CommonSource` at `a = C.a₀`) as a corollary via `DominatedSource.ofFloorAt`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.Mixtures

variable (D : DominatedSource)

/-! ### 1. `JetAmplitude` for a general dominated source from fixed-charge `(H_{w, λ})` -/

/-- **`pmix:jets` hypotheses for a general dominated source** (`positive_mixtures.tex`,
Proposition PM.13 `pmix:jets`): from fixed-charge `(H_{w, λ})` alone, `D.ampl` satisfies
`JetAmplitude`, `D.d * Q₀(e^{-4π ξ_*}) ≤ A_D(x) ≤ ‖λ‖_TV` on `[ξ_*, ∞)`, and
`|A_D'(x)| ≤ 4π S ‖λ‖_TV` on `[0, ∞)`. -/
theorem pmix_jets_hyp_dom :
    JetAmplitude D.ampl ∧
      (∀ x : ℝ, xiStar ≤ x →
        D.d * D.Q₀.nullPoly (Real.exp (-4 * π * xiStar)) ≤ D.ampl x ∧ D.ampl x ≤ D.tv) ∧
      (∀ x : ℝ, 0 ≤ x → |deriv D.ampl x| ≤ 4 * π * D.S * D.tv) := by
  have hξ : 0 < xiStar := xiStar_pos
  obtain ⟨hnp_pos, hnp_mono⟩ := nullPoly_exp_bounds D.Q₀ hξ
  have hlo : 0 < D.d * D.Q₀.nullPoly (Real.exp (-4 * π * xiStar)) := mul_pos D.hd hnp_pos
  have hbd : ∀ x : ℝ, xiStar ≤ x →
      D.d * D.Q₀.nullPoly (Real.exp (-4 * π * xiStar)) ≤ D.ampl x ∧ D.ampl x ≤ D.tv :=
    fun x hx =>
      ⟨(mul_le_mul_of_nonneg_left (hnp_mono hx).1 D.hd.le).trans
          (D.ampl_ge_nullPoly (lt_of_lt_of_le hξ hx)),
        D.ampl_le_tv (hξ.le.trans hx)⟩
  have hdv : ∀ x : ℝ, 0 ≤ x → |deriv D.ampl x| ≤ 4 * π * D.S * D.tv :=
    fun x hx => D.abs_deriv_ampl_le hx
  refine ⟨⟨D.analyticOnNhd_ampl (Ici xiStar),
    ⟨_, hlo, fun x hx => (hbd x hx).1⟩,
    ⟨D.tv, fun x hx => (hbd x hx).2⟩,
    ⟨4 * π * D.S * D.tv, fun x hx => hdv x (hξ.le.trans hx)⟩⟩, hbd, hdv⟩

/-- `JetAmplitude` instance for `D.ampl`. -/
lemma jetAmplitude_ampl : JetAmplitude D.ampl :=
  D.pmix_jets_hyp_dom.1

/-- Outer-function datum `G_outer^{(w, A_D)}` for a general dominated source `D`. -/
lemma outerDatum_ampl :
    OuterDatum (WslitWA D.w D.ampl) (KedgeW D.w)
      (g1OutWA D.w D.hw D.jetAmplitude_ampl) (GoutWA D.w D.ampl) :=
  goutWA_outerDatum_g1OutWA D.w D.hw D.jetAmplitude_ampl

/-! ### 2. `pmix:jets` (Proposition PM.13) in the general dominated class -/

/-- **`pmix:jets` (Proposition PM.13) for a general dominated source** (`positive_mixtures.tex`,
Proposition PM.13 `pmix:jets`; `constant_term_universality.tex`, `ctu:jets`,
`ctu:common-functional`): taken from fixed-charge `(H_{w, λ})` alone with no extra amplitude-floor
hypothesis, the exact boundary minimum of `𝒥_{w, A_D}` over `HAdm` equals
`j(w, A_D) = α_tip g₁(w, A_D)`, with explicit formulas for `g₁(w, A_D)` and `g₃(w, A_D)` and the
quadratic regularisation estimate on `(0, 1)`. -/
theorem pmix_jets_dom :
    let hA := D.jetAmplitude_ampl
    IsLeast
        {x : ℝ | ∃ (F : ℂ → ℂ) (c1 : ℝ),
          HAdm F c1 ∧ combJ (WslitWA D.w D.ampl) (KedgeW D.w) F = x}
        (jMinWA D.w D.hw hA) ∧
      g1OutWA D.w D.hw hA = 2 * (D.w : ℝ) - 3 - 2 / π + 8 * I1Amp D.ampl / π ∧
      g3OutWA D.w D.hw hA =
        (7 / 3) * (2 * (D.w : ℝ) - 3) - 10 / (9 * π) -
          24 * I1Amp D.ampl / π - 128 * I3Amp D.ampl / (3 * π) ∧
      (∀ (ε : ℝ), 0 < ε → ε < 1 →
        HAdm (fun z => mEps ε z * fStar (GoutWA D.w D.ampl) z)
          (-g1OutWA D.w D.hw hA - ε / 2) ∧
        jMinWA D.w D.hw hA ≤
          combJ (WslitWA D.w D.ampl) (KedgeW D.w)
            (fun z => mEps ε z * fStar (GoutWA D.w D.ampl) z) ∧
        combJ (WslitWA D.w D.ampl) (KedgeW D.w)
            (fun z => mEps ε z * fStar (GoutWA D.w D.ampl) z) ≤
          jMinWA D.w D.hw hA + 25 * alphaC * ε ^ 2) := by
  intro hA
  exact ⟨comb_minimum_WA D.w D.hw hA, g1OutWA_eq D.hw hA, g3OutWA_eq D.hw hA,
    fun ε hε0 hε1 => comb_regularisation_WA D.w D.hw hA hε0 hε1⟩

/-- Full `ctu:jets` (a) outer-factor expansion and `ctu:common-functional` (3) regulariser
smoothness and detuning bounds for `D.ampl`. -/
theorem ctu_jets_and_regularisation_dom :
    (∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
      ‖GA4 D.ampl (Complex.I * (y : ℂ))‖ = D.ampl (xOf y) / D.ampl xiStar ∧
        ‖GA4 D.ampl ((1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ)))‖ =
          D.ampl (xOf y) / D.ampl xiStar) ∧
    ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      (∃ (Fe : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Fe (ball (1 : ℂ) ρ) ∧
        (∀ z ∈ ball (1 : ℂ) ρ, Fe z ≠ 0) ∧
        ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ →
          mEps ε z * fStar (GoutWA D.w D.ampl) z = Fe z) ∧
      ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
        ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA D.w D.ampl) (Complex.I * (y : ℂ)) +
            KedgeW D.w y *
              (mEps ε (starRingEnd ℂ (wPt y)) *
                fStar (GoutWA D.w D.ampl) (starRingEnd ℂ (wPt y)))‖ =
          detEps ε y *
            ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA D.w D.ampl) (Complex.I * (y : ℂ))‖ ∧
        1 < detEps ε y ∧ detEps ε y ≤ 1 + √2 ∧ 1 + √2 < Real.cosh (π / 2) := by
  have hja := CtuJetsStatement.ctu_jets_a D.jetAmplitude_ampl
  refine ⟨hja.2.2.2.2.2.2.2.2.2.1, fun {ε} hε0 hε1 => ?_⟩
  obtain ⟨-, hsmooth, hdet⟩ := ctu_common_regularisation D.w D.hw D.jetAmplitude_ampl hε0 hε1
  refine ⟨hsmooth, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hdet y hy
  exact ⟨h1, h2, h3, h4⟩

/-! ### 3. Normalised amplitude and strict concavity for dominated sources -/

/-- Normalised amplitude `A_D(x) / A_D(ξ_*)` on the slice `A(ξ_*) = 1` (`pmix:jets`). -/
noncomputable def normAmpl (x : ℝ) : ℝ :=
  D.ampl x / D.ampl xiStar

lemma normAmpl_xiStar : D.normAmpl xiStar = 1 :=
  div_self (D.pmix_floor_necessity_dom.2 xiStar xiStar_pos).ne'

lemma jetAmplitude_normAmpl : JetAmplitude D.normAmpl := by
  have hAξ : 0 < D.ampl xiStar := D.pmix_floor_necessity_dom.2 xiStar xiStar_pos
  have hA := D.jetAmplitude_ampl
  obtain ⟨lo, hlo, hlA⟩ := hA.lower
  obtain ⟨hi, huA⟩ := hA.upper
  obtain ⟨M, hM⟩ := hA.deriv_bdd
  refine ⟨hA.analytic.div analyticOnNhd_const fun _ _ => hAξ.ne',
    ⟨lo / D.ampl xiStar, div_pos hlo hAξ, fun x hx =>
      div_le_div_of_nonneg_right (hlA x hx) hAξ.le⟩,
    ⟨hi / D.ampl xiStar, fun x hx =>
      div_le_div_of_nonneg_right (huA x hx) hAξ.le⟩,
    ⟨M / D.ampl xiStar, fun x hx => ?_⟩⟩
  unfold normAmpl
  rw [deriv_div_const, abs_div, abs_of_pos hAξ]
  exact div_le_div_of_nonneg_right (hM x hx) hAξ.le

/-- **Strict concavity of `s ↦ j(w, (1 - s) Ā₀ + s Ā₁)`** (`pmix:jets`) for the normalised
amplitudes `Ā_i(x) = A_{D_i}(x) / A_{D_i}(ξ_*)` of any two general dominated sources `D₀, D₁`
whose normalised amplitudes differ somewhere on `[ξ_*, ∞)`. -/
theorem pmix_jets_strict_concave_dom (w : ℕ) (D₀ D₁ : DominatedSource)
    (hne : ∃ x : ℝ, xiStar ≤ x ∧ D₀.normAmpl x ≠ D₁.normAmpl x) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (jSeg w D₀.normAmpl D₁.normAmpl) :=
  jMinWA_strictConcaveOn w D₀.jetAmplitude_normAmpl D₁.jetAmplitude_normAmpl
    D₀.normAmpl_xiStar D₁.normAmpl_xiStar hne

/-! ### 4. Atomic corollary via `DominatedSource.ofFloorAt` -/

section AtomicBridge

variable {src : ShiftSource} {Fl : FloorData src} {a : ℝ}

/-- Re-derives `JetAmplitude src.ampl` from a single fixed-charge floor `Fl.At a` (hence for any
`C : CommonSource` at `a = C.a₀`) through `DominatedSource.ofFloorAt`. -/
lemma jetAmplitude_ofFloorAt (h : Fl.At a) : JetAmplitude src.ampl := by
  have heq : (ofFloorAt Fl h).ampl = src.ampl := funext fun x => ofFloorAt_ampl (h := h) x
  simpa only [heq] using (ofFloorAt Fl h).jetAmplitude_ampl

/-- Re-derives `pmix:jets` for an atomic source satisfying `Fl.At a` at a single fixed charge `a`
directly from `pmix_jets_dom`. -/
theorem pmix_jets_ofFloorAt (h : Fl.At a) :
    let hA := jetAmplitude_ofFloorAt h
    IsLeast
        {x : ℝ | ∃ (F : ℂ → ℂ) (c1 : ℝ),
          HAdm F c1 ∧ combJ (WslitWA src.w src.ampl) (KedgeW src.w) F = x}
        (jMinWA src.w src.hw hA) ∧
      g1OutWA src.w src.hw hA = 2 * (src.w : ℝ) - 3 - 2 / π + 8 * I1Amp src.ampl / π ∧
      g3OutWA src.w src.hw hA =
        (7 / 3) * (2 * (src.w : ℝ) - 3) - 10 / (9 * π) -
          24 * I1Amp src.ampl / π - 128 * I3Amp src.ampl / (3 * π) ∧
      (∀ (ε : ℝ), 0 < ε → ε < 1 →
        HAdm (fun z => mEps ε z * fStar (GoutWA src.w src.ampl) z)
          (-g1OutWA src.w src.hw hA - ε / 2) ∧
        jMinWA src.w src.hw hA ≤
          combJ (WslitWA src.w src.ampl) (KedgeW src.w)
            (fun z => mEps ε z * fStar (GoutWA src.w src.ampl) z) ∧
        combJ (WslitWA src.w src.ampl) (KedgeW src.w)
            (fun z => mEps ε z * fStar (GoutWA src.w src.ampl) z) ≤
          jMinWA src.w src.hw hA + 25 * alphaC * ε ^ 2) := by
  intro hA
  exact ⟨comb_minimum_WA src.w src.hw hA, g1OutWA_eq src.hw hA, g3OutWA_eq src.hw hA,
    fun ε hε0 hε1 => comb_regularisation_WA src.w src.hw hA hε0 hε1⟩

end AtomicBridge

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_hyp_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_hyp_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ctu_jets_and_regularisation_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ctu_jets_and_regularisation_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_strict_concave_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_strict_concave_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_ofFloorAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_jets_ofFloorAt
