module

public import FormalResearch.ModularBootstrap.Spin.SpinZWiderEval
public import FormalResearch.ModularBootstrap.Spin.SpinZAssembly

/-!
# SPIN-Z: `isl:main` for `C = Abar`, `0 <= eta < 1/2` (the middle term), conditional on `SpinZLowerBound`

Paper II `spinning_integer_overview.tex`, Theorem ISL: for `C = Abar` and `0 <= eta < 1/2`,
`Delta_best^{Abar}(Omega_0^Z) <= Delta_best^{Abar}(Omega_{-eta}^Z) <= Delta_best^B(Omega_{-eta}^Z)`.

* `spinWiderIntThr C a eta`: the primal infimum over tests of `C` that are nonnegative, in their bistrip
  continuation `spinEvalWider`, on the lattice cone `Omega_{-eta}^Z(T) = widerCone a eta T` with
  `t_L - t_R in Z` (the lattice analogue of `spinWiderThr`).
* `spinWiderIntThr_sandwich`: `T^{Abar}(Omega_0^Z) <= T^{Abar}(Omega_{-eta}^Z) <= T^B_{Omega_{-eta}^Z}`.
  The first step uses `spinEvalWider = spinEvalT` on the quadrant, the second `B subseteq Abar` with
  its continuation (`spinEvalWider_lift_certified`) and non-emptiness of the certified set.
* `isl_main_Abar_of_lower`: the full chain of `isl:main` for `C = Abar`.
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Spin

/-- Primal infimum on the integer-spin wider cone `Omega_{-eta}^Z(T)`, with the continuation
`spinEvalWider` (`Delta_best^C(Omega_{-eta}^Z) - a`; the lattice analogue of `spinWiderThr`). -/
noncomputable def spinWiderIntThr (C : (ℝ × ℝ → ℝ) → Prop) (a η : ℝ) : ℝ :=
  sInf {T : ℝ | 0 < T ∧ ∃ Φ, C Φ ∧ 0 < spinPhiVac a Φ ∧
    ∀ p ∈ widerCone a η T, (∃ j : ℤ, p.1 - p.2 = j) → 0 ≤ spinEvalWider a Φ p}

/-- `T^{Abar}(Omega_0^Z) <= T^{Abar}(Omega_{-eta}^Z) <= T^B_{Omega_{-eta}^Z}` for `0 <= eta < 1/2`. -/
theorem spinWiderIntThr_sandwich {a η : ℝ} (ha : 2 ≤ a) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) :
    spinThrInf (SpinTestClass a) integerSpinCone a ≤ spinWiderIntThr (SpinTestClass a) a η ∧
      spinWiderIntThr (SpinTestClass a) a η ≤ spinCertifiedThr a (spinIntSet a η) ∅ := by
  have ha0 : 0 ≤ a := by linarith
  have hB : 0 ≤ η * a := mul_nonneg hη0 ha0
  have hSc_ne := certifiedThr_set_nonempty ha hB (isClosed_spinIntSet a η)
    (isSwapInvariantSet_spinIntSet a η) (spinIntSet_subset a η)
  set Sw : Set ℝ := {T : ℝ | 0 < T ∧ ∃ Φ, SpinTestClass a Φ ∧ 0 < spinPhiVac a Φ ∧
    ∀ p ∈ widerCone a η T, (∃ j : ℤ, p.1 - p.2 = j) → 0 ≤ spinEvalWider a Φ p} with hSw
  have hSc_sub : {T' : ℝ | 0 < T' ∧ ∃ Φ, SpinCertifiedT a Φ ∧ 0 < spinVacT a Φ ∧
      ∀ p ∈ (∅ : Set (ℝ × ℝ)) ∪ spinConeSlice (spinIntSet a η) T', 0 ≤ Φ p} ⊆ Sw := by
    rintro T ⟨hT, Ψ, hΨ, hvac, hnn⟩
    refine ⟨hT, spinLiftTToR Ψ, (spinLiftTToR_mem_SpinTestClassJ ha hΨ).base, hvac,
      fun p hp hj => ?_⟩
    rw [spinEvalWider_lift_certified ha hη0 hη1 hΨ ⟨hp.1, hp.2.1⟩]
    exact hnn p (Or.inr ⟨⟨hp.1, hp.2.1, hj⟩, hp.2.2⟩)
  have hSw_ne : Sw.Nonempty := hSc_ne.mono hSc_sub
  constructor
  · have hSw_sub : Sw ⊆ {T : ℝ | 0 < T ∧ ∃ Φ,
        SpinIsFeasible (SpinTestClass a) integerSpinCone a T Φ} := by
      rintro T ⟨hT, Φ, hC, hv, hnn⟩
      refine ⟨hT, Φ, hC, hv, fun p hp => ?_⟩
      rw [← spinEvalWider_eq_spinEvalT ha hC hp.1.1 hp.1.2.1]
      exact hnn p ⟨by linarith [hp.1.1], by linarith [hp.1.2.1], hp.1.2.2⟩ hp.2
    unfold spinThrInf spinWiderIntThr
    exact csInf_le_csInf ⟨0, fun T hT => hT.1.le⟩ hSw_ne hSw_sub
  · unfold spinWiderIntThr spinCertifiedThr
    exact csInf_le_csInf ⟨0, fun T hT => hT.1.le⟩ hSc_ne hSc_sub

/-- **`isl:main` for `C = Abar`, `0 <= eta < 1/2`, conditional on `SpinZLowerBound`.**  Same constants as
`isl_main_of_lower`; the chain is
`n/Lambda_V + (A_opt - eps) n^{1/3} <= Delta^{Abar}(Omega_0^Z) <= Delta^{Abar}(Omega_{-eta}^Z)
<= Delta^B(Omega_{-eta}^Z) <= Delta_best^{spinless}(c) <= n/Lambda_V + A_opt n^{1/3} + C_+`,
where `Delta^{Abar}(Omega_{-eta}^Z) = a + spinWiderIntThr (SpinTestClass a) a eta`. -/
theorem isl_main_Abar_of_lower (hL : SpinZLowerBound) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ spinDeltaInt c ∧
      spinDeltaInt c ≤
        (c - 1) / 12 + spinWiderIntThr (SpinTestClass ((c - 1) / 12)) ((c - 1) / 12) η ∧
      (c - 1) / 12 + spinWiderIntThr (SpinTestClass ((c - 1) / 12)) ((c - 1) / 12) η ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ≤
        virasoroProblem.Delta_best (c - 1) ∧
      virasoroProblem.Delta_best (c - 1) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp := by
  obtain ⟨Cp, hCp⟩ := isl_main_of_lower hL hη0
  refine ⟨Cp, fun ε hε => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hCp ε hε
  refine ⟨max c₀ 25, fun c hc => ?_⟩
  have hcc₀ : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc25 : 25 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hlow, -, hup, hS4, -, -⟩ := hc₀ c hcc₀
  have ha2 : 2 ≤ (c - 1) / 12 := by linarith
  obtain ⟨h1, h2⟩ := spinWiderIntThr_sandwich ha2 hη0 hη1
  have hD : spinDeltaInt c = (c - 1) / 12 +
      spinThrInf (SpinTestClass ((c - 1) / 12)) integerSpinCone ((c - 1) / 12) := rfl
  refine ⟨hlow, ?_, ?_, hup, hS4⟩
  · rw [hD]; linarith
  · unfold spinDeltaBestReal; linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinWiderIntThr_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinWiderIntThr_sandwich

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_main_Abar_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isl_main_Abar_of_lower

end FormalResearch.ModularBootstrap.Spin.SpinZ
