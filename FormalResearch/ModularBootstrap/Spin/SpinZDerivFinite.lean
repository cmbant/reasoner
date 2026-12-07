module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinDerivVac
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Corollaries

/-!
# SPIN-Z: Corollary ISL-F (`isl:finite`) in the paper's derivative-functional form

Paper II: `CFT/modular_bootstrap/paper/spinning_integer_overview.tex`, Corollary ISL-F
(`isl:finite`, lines 115–142).

Defines the optimal order-`P` derivative-functional bound `spinDeltaDerivOpt c P = a + T^{deriv,P}`
(`a = (c - 1)/12`) directly from the partial derivatives
`∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R}|_{β_L = β_R = 1}` (`k + l ≤ P`) and their derivative vacuum
values `∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R, vac}|_{β_L = β_R = 1}` (`Spin/SpinDerivVac.lean`), and
proves `isl_finite_derivative` by transferring `isl_finite_paper` and `isl_main_paper` through the
exact Cayley/Laguerre span and threshold identification `spinDerivThr_eq_spinLagThrN`.

The only computer-assisted inputs are the explicit certificate hypothesis structures
`SpinZAuxEnclosure` and `SpinZEnclosures`, identical to `isl_finite_paper`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Spin

/-- Optimal order-`P` derivative-functional bound `Δ_P^{opt}(c) = a + T^{deriv,P}_{Ω_0^Z}`
in `[0, ∞]`, where `a = (c - 1) / 12` and `Ω_0^Z = spinIntSet a 0` is the integer-spin
Liouville cone. -/
noncomputable def spinDeltaDerivOpt (c : ℝ) (P : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((c - 1) / 12) +
    spinDerivThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ P

private lemma isSwapInvariantSet_empty : IsSwapInvariantSet (∅ : Set (ℝ × ℝ)) :=
  fun _ hp => absurd hp (Set.notMem_empty _)

/-- Exact equality of the order-`P` derivative threshold and Laguerre threshold on `Ω_0^Z`. -/
theorem spinDerivThr_int_eq_spinLagThrN {a : ℝ} (ha : 2 ≤ a) (P : ℕ) :
    spinDerivThr a (spinIntSet a 0) ∅ P = spinLagThrN a (spinIntSet a 0) ∅ P :=
  spinDerivThr_eq_spinLagThrN ha (isSwapInvariantSet_spinIntSet a 0) isSwapInvariantSet_empty P

/-- Unconditional lower bound `T^B_{Ω_0^Z} ≤ T^{deriv,P}_{Ω_0^Z}` for every order `P`. -/
theorem spinDerivThr_int_ge_certified {a : ℝ} (ha : 2 ≤ a) (P : ℕ) :
    ENNReal.ofReal (spinCertifiedThr a (spinIntSet a 0) ∅) ≤
      spinDerivThr a (spinIntSet a 0) ∅ P := by
  rw [spinDerivThr_int_eq_spinLagThrN ha P]
  exact spinLagThrN_ge_certified a (spinIntSet a 0) ∅ P

/-- Unconditional antitonicity of `T^{deriv,P}_{Ω_0^Z}` in the derivative order `P`. -/
theorem spinDerivThr_int_antitone {a : ℝ} (ha : 2 ≤ a) :
    Antitone (spinDerivThr a (spinIntSet a 0) ∅) := by
  intro P Q hPQ
  rw [spinDerivThr_int_eq_spinLagThrN ha P, spinDerivThr_int_eq_spinLagThrN ha Q]
  exact spinLagThrN_antitone a (spinIntSet a 0) ∅ hPQ

/-- Any order-`P` derivative functional feasible on `Ω_0^Z(T)` (for any real `T`, positive or not)
yields a gap bound `a + T ≥ Δ^B_best(Ω_0^Z)`, provided `a ≥ 2` and `0 < T^B_{Ω_0^Z}`. -/
theorem spinDerivFeasible_int_ge_certified {a T : ℝ} (ha : 2 ≤ a)
    (hBpos : 0 < spinCertifiedThr a (spinIntSet a 0) ∅) {P : ℕ} {coeff : ℕ × ℕ → ℝ}
    (hfeas : spinDerivFeasible a P (spinConeSlice (spinIntSet a 0) T) coeff) :
    spinDeltaBestReal a (spinIntSet a 0) ≤ a + T := by
  have hpos_bound : ∀ T' : ℝ, 0 < T' →
      spinDerivFeasible a P (spinConeSlice (spinIntSet a 0) T') coeff →
      spinCertifiedThr a (spinIntSet a 0) ∅ ≤ T' := by
    intro T' hT' hf'
    have hle : spinDerivThr a (spinIntSet a 0) ∅ P ≤ ENNReal.ofReal T' := by
      unfold spinDerivThr
      refine iInf₂_le T' ⟨hT', coeff, ?_⟩
      simpa only [Set.empty_union] using hf'
    have hge := (spinDerivThr_int_ge_certified ha P).trans hle
    exact (ENNReal.ofReal_le_ofReal_iff hT'.le).mp hge
  by_cases hT : 0 < T
  · have hle := hpos_bound T hT hfeas
    unfold spinDeltaBestReal
    linarith only [hle]
  · exfalso
    set T' : ℝ := spinCertifiedThr a (spinIntSet a 0) ∅ / 2
    have hT'0 : 0 < T' := by dsimp only [T']; linarith only [hBpos]
    have hTT' : T ≤ T' := by linarith only [hT, hT'0]
    have hfeas' : spinDerivFeasible a P (spinConeSlice (spinIntSet a 0) T') coeff := by
      refine ⟨fun p hp => hfeas.1 p ⟨hp.1, le_trans hTT' hp.2⟩, hfeas.2⟩
    have hle := hpos_bound T' hT'0 hfeas'
    dsimp only [T'] at hle
    linarith only [hle, hBpos]

/-- Unconditional infinite-order derivative limit on `Ω_0^Z` given `a ≥ 2` and `0 < T^B_{Ω_0^Z}`:
`lim_{P → ∞} (a + T^{deriv,P}) = inf_{P ∈ ℕ} (a + T^{deriv,P}) = inf_{P ≥ 1} (a + T^{deriv,P}) =
Δ^B_best(Ω_0^Z)`. -/
theorem spinDerivLimit_tendsto {a : ℝ} (ha : 2 ≤ a)
    (hT : 0 < spinCertifiedThr a (spinIntSet a 0) ∅) :
    Tendsto (fun P : ℕ => ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) atTop
      (𝓝 (ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)))) ∧
    (⨅ P : ℕ, ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) =
      ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)) ∧
    (⨅ (P : ℕ) (_ : 1 ≤ P), ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) =
      ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)) := by
  have heq_fun : (fun P : ℕ => ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) =
      fun P : ℕ => ENNReal.ofReal a + spinLagThrN a (spinIntSet a 0) ∅ P := by
    ext P; rw [spinDerivThr_int_eq_spinLagThrN ha P]
  have htend : Tendsto (fun P : ℕ => ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) atTop
      (𝓝 (ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)))) := by
    rw [heq_fun]
    exact spinIntLimit_tendsto ha hT
  have hanti : Antitone (fun P : ℕ => ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) :=
    fun _ _ h => add_le_add le_rfl (spinDerivThr_int_antitone ha h)
  have hiInf : (⨅ P : ℕ, ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) =
      ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)) :=
    tendsto_nhds_unique (tendsto_atTop_iInf hanti) htend
  have hiInf1 : (⨅ (P : ℕ) (_ : 1 ≤ P), ENNReal.ofReal a + spinDerivThr a (spinIntSet a 0) ∅ P) =
      ENNReal.ofReal (spinDeltaBestReal a (spinIntSet a 0)) := by
    rw [← hiInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun P => ?_
      exact (iInf₂_le (P + 1) (Nat.succ_le_succ (Nat.zero_le P))).trans (hanti (Nat.le_succ P))
    · refine le_iInf₂ fun P _ => iInf_le _ P
  exact ⟨htend, hiInf, hiInf1⟩

/-- **`isl:finite` (Corollary ISL-F), `CFT/modular_bootstrap/paper/spinning_integer_overview.tex`
(lines 115–142), in the paper's derivative-functional form**, from the SPIN-Z enclosure hypotheses
(`n = c - 1`, `a = n / 12`, `Ω_u = spinIntSet a (1/2)`, `Ω_0^Z = spinIntSet a 0`).

There is `C_+` such that for every `ε > 0` there is `c₀ ≥ 25` such that for all `c ≥ c₀`:

* **(a) Unitarity cone `Ω_u = Ω_{-1/2}^Z`:** every positive crossing measure on `Ω_u(τ)` (`τ > 0`)
  has `a + τ ≤ Δ_best^{spinless}(c)`; the certified threshold `T^B_{Ω_u}` is the greatest such `τ`
  and is attained by a swap-invariant (full `SL(2, Z)`) crossing measure; and
  `n/Λ_V + (A_opt - ε) n^{1/3} ≤ Δ^B_best(Ω_u) ≤ n/Λ_V + A_opt n^{1/3} + C_+`.
* **(b) Finite-order derivative programmes on `Ω_0^Z`:** for every order `P : ℕ`, every real `T`
  and every finite linear combination `coeff` of the partial derivatives
  `∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R}|_{β_L = β_R = 1}` (`k + l ≤ P`) that is nonnegative at least
  on `Ω_0^Z(T)` and has strictly positive derivative vacuum value `spinDerivVacComb a P coeff > 0`,
  one has `Δ^B_best(Ω_0^Z) ≤ a + T` and `n/Λ_V + (A_opt - ε) n^{1/3} ≤ a + T`; in particular
  `ENNReal.ofReal (n/Λ_V + (A_opt - ε) n^{1/3}) ≤ Δ_P^{opt}(c)` with `c₀` independent of `P`.
* **(c) Infinite-order limit of optimal derivative programmes:**
  `lim_{P → ∞} Δ_P^{opt}(c) = inf_{P ∈ ℕ} Δ_P^{opt}(c) = inf_{P ≥ 1} Δ_P^{opt}(c) = Δ^B_best(Ω_0^Z)`,
  which is the largest primary gap of a positive full-modular crossing measure on `Ω_0^Z` (attained
  by a swap-invariant measure) and satisfies
  `n/Λ_V + (A_opt - ε) n^{1/3} ≤ Δ^B_best(Ω_0^Z) ≤ n/Λ_V + A_opt n^{1/3} + C_+`. -/
theorem isl_finite_derivative (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 25 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      -- (a) Unitarity cone `Ω_u = Ω_{-1/2}^Z`
      ((∀ τ : ℝ, 0 < τ →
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
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp) ∧
      -- (b) Arbitrary finite-order derivative programmes and optimal order-`P` bound on `Ω_0^Z`
      ((∀ (P : ℕ) (T : ℝ) (coeff : ℕ × ℕ → ℝ),
        spinDerivFeasible ((c - 1) / 12) P (spinConeSlice (spinIntSet ((c - 1) / 12) 0) T) coeff →
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ≤ (c - 1) / 12 + T ∧
        (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ (c - 1) / 12 + T) ∧
      (∀ P : ℕ, ENNReal.ofReal ((c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3)) ≤
        spinDeltaDerivOpt c P)) ∧
      -- (c) Infinite-order limit, infimum, attainment, and two-term asymptotics on `Ω_0^Z`
      (Tendsto (fun P : ℕ => spinDeltaDerivOpt c P) atTop
        (𝓝 (ENNReal.ofReal (spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0)))) ∧
      (⨅ P : ℕ, spinDeltaDerivOpt c P) =
        ENNReal.ofReal (spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0)) ∧
      (⨅ (P : ℕ) (_ : 1 ≤ P), spinDeltaDerivOpt c P) =
        ENNReal.ofReal (spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0)) ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) 0) τ))}
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅) ∧
      (∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) 0)
            (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅)),
        IsSwapInvariantMeasure meas.ν) ∧
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp) := by
  obtain ⟨Cpa, ha⟩ := isl_finite_a_of_enclosures E E'
  obtain ⟨Cpc, hc⟩ := isl_finite_c_of_enclosures E E'
  have hb := isl_finite_b_of_enclosures E E'
  obtain ⟨Cpm, hm⟩ := isl_main_of_enclosures E E' (η := 0) le_rfl
  refine ⟨max Cpa Cpc, fun ε hε => ?_⟩
  obtain ⟨c₁, h1⟩ := ha ε hε
  obtain ⟨c₂, h2⟩ := hc ε hε
  obtain ⟨c₃, h3⟩ := hb ε hε
  obtain ⟨c₄, h4⟩ := hm ε hε
  refine ⟨max (max c₁ c₂) (max (max c₃ c₄) 25),
    le_trans (le_max_right _ _) (le_max_right _ _), fun c hcc => ?_⟩
  have hc1 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have hc2 : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hcc
  have hc4 : c₄ ≤ c := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hcc
  have hc25 : 25 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcc
  have ha2 : 2 ≤ (c - 1) / 12 := by linarith only [hc25]
  obtain ⟨ha1, ha2', ha3, ha4, ha5⟩ := h1 c hc1
  obtain ⟨_, hc_low, hc_up⟩ := h2 c hc2
  have hb_lag := h3 c hc3
  obtain ⟨-, -, -, -, hG0, hmeas0⟩ := h4 c hc4
  simp only [Set.empty_union] at hG0
  have hBpos : 0 < spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ := hG0.1.1
  obtain ⟨m0, hm0⟩ := hmeas0
  have hmeas0' : ∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
      (spinConeSlice (spinIntSet ((c - 1) / 12) 0)
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅)),
      IsSwapInvariantMeasure meas.ν :=
    ⟨⟨m0.ν, by simpa only [Set.empty_union] using m0.supp, m0.finite_laplace, m0.crossing⟩, hm0⟩
  obtain ⟨hdtend, hdiInf, hdiInf1⟩ := spinDerivLimit_tendsto ha2 hBpos
  have hCpa : Cpa ≤ max Cpa Cpc := le_max_left Cpa Cpc
  have hCpc : Cpc ≤ max Cpa Cpc := le_max_right Cpa Cpc
  refine ⟨⟨ha1, ha2', ha3, ha4, by linarith only [ha5, hCpa]⟩, ⟨?_, ?_⟩,
    hdtend, hdiInf, hdiInf1, hG0, hmeas0', hc_low, by linarith only [hc_up, hCpc]⟩
  · intro P T coeff hfeas
    have hge := spinDerivFeasible_int_ge_certified ha2 hBpos hfeas
    exact ⟨hge, hc_low.trans hge⟩
  · intro P
    unfold spinDeltaDerivOpt
    rw [spinDerivThr_int_eq_spinLagThrN ha2 P]
    exact hb_lag P

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinDerivThr_int_eq_spinLagThrN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinDerivThr_int_eq_spinLagThrN

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinDerivFeasible_int_ge_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinDerivFeasible_int_ge_certified

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinDerivLimit_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinDerivLimit_tendsto

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_finite_derivative

end FormalResearch.ModularBootstrap.Spin.SpinZ
