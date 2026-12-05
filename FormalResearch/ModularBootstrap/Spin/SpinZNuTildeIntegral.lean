module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNuTildeShift

/-!
# SPIN-Z Part L (L8, `spinnotes:L5`(2)): the `ν̃_V`-integral form of the shift step

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.5 (`spinnotes:L5`),
part (2), `eq:L28`: the left side `∫_{t ≤ 10a} |H_n - F| dν̃_V` is an integral against `ν̃_V`.

Main results:
* `measurable_nuTildeHn`: `H_n = nuTildeHn a F N M` is measurable for measurable `F`
  (`round`, `natAbs` and `sqrt` are measurable; `h8ShiftOp` is a finite sum of translates of `F`).
* `lintegral_nuTildeV_sub`: the slice decomposition of `spinZ_eqL28_shift` equals the
  `ν̃_V`-integral `∫⁻ p in {p₁ + p₂ ≤ 10a}, ofReal |H_n - F| ∂ν̃_V`.
* `spinZ_eqL28_shift_integral`: `spinZ_eqL28_shift` with its left side written as that
  `ν̃_V`-integral (same constants `a₀`, `C`).

Class: **proved, unconditional** (same hypotheses as `spinZ_eqL28_shift`: measurable,
swap-symmetric `F`, `a ≥ a₀`).
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `p ↦ |round(p₁ - p₂)|` is measurable (`round x = ⌊x + 1/2⌋` and `ℤ` is discrete). -/
lemma measurable_natAbs_round_sub :
    Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) := by
  have h1 : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
    simp only [round_eq]
    exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
  exact (Measurable.of_discrete (f := fun n : ℤ => ((n.natAbs : ℕ) : ℝ))).comp h1

/-- The base point `p ↦ 2a (√(min(p₁,p₂)/(2a)))²` of `nuTildeHn` is measurable. -/
lemma measurable_nuTildeHn_base (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => 2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2) := by
  fun_prop

/-- `(x, y) ↦ h8ShiftOp N M F x y` is measurable for measurable `F`. -/
lemma measurable_h8ShiftOp_uncurry (N M : ℕ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun q : ℝ × ℝ => h8ShiftOp N M F q.1 q.2) := by
  unfold h8ShiftOp
  fun_prop

/-- `H_n = nuTildeHn a F N M` is measurable on `ℝ × ℝ` for measurable `F`. -/
lemma measurable_nuTildeHn (a : ℝ) (N M : ℕ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (nuTildeHn a F N M) := by
  unfold nuTildeHn
  have hX : Measurable (fun p : ℝ × ℝ =>
      2 * a * (Real.sqrt (min p.1 p.2 / (2 * a))) ^ 2 + ((round (p.1 - p.2)).natAbs : ℝ)) :=
    (measurable_nuTildeHn_base a).add measurable_natAbs_round_sub
  exact (measurable_h8ShiftOp_uncurry N M hF).comp (hX.prodMk (measurable_nuTildeHn_base a))

/-- The slice decomposition of `spinZ_eqL28_shift` as a `ν̃_V`-integral: the left side
`∑_J ∫_{E ∈ (|J|, 10a]} |H_n - F| g(t_L) g(t_R) dE` equals `∫_{t ≤ 10a} |H_n - F| dν̃_V`, for
measurable `F` (`H_n` measurable by `measurable_nuTildeHn`). -/
theorem lintegral_nuTildeV_sub (a : ℝ) (N M : ℕ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic (10 * a),
        ENNReal.ofReal |nuTildeHn a F N M (sliceMap J E) - F (sliceMap J E)| *
          ENNReal.ofReal (nuTildeDens a (sliceMap J E))
      = ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
          ENNReal.ofReal |nuTildeHn a F N M p - F p| ∂(nuTildeV a) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a} :=
    measurableSet_le (by fun_prop) measurable_const
  have hgm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |nuTildeHn a F N M p - F p|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_nuTildeHn a N M hF).sub hF))
  rw [← lintegral_indicator hS, lintegral_nuTildeV a (hgm.indicator hS)]
  refine tsum_congr fun J => ?_
  have hpt : ∀ E : ℝ,
      {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a}.indicator
          (fun p => ENNReal.ofReal |nuTildeHn a F N M p - F p|) (sliceMap J E) *
        ENNReal.ofReal (nuTildeDens a (sliceMap J E))
      = (Iic (10 * a)).indicator (fun E : ℝ =>
          ENNReal.ofReal |nuTildeHn a F N M (sliceMap J E) - F (sliceMap J E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap J E))) E := by
    intro E
    have hsum : (sliceMap J E).1 + (sliceMap J E).2 = E := by unfold sliceMap; ring
    by_cases hE : E ≤ 10 * a
    · have hmem : sliceMap J E ∈ {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a} := by
        show (sliceMap J E).1 + (sliceMap J E).2 ≤ 10 * a
        rw [hsum]; exact hE
      have hE' : E ∈ Iic (10 * a) := hE
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hE']
    · have hmem : sliceMap J E ∉ {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a} := by
        show ¬ ((sliceMap J E).1 + (sliceMap J E).2 ≤ 10 * a)
        rw [hsum]; exact hE
      have hE' : E ∉ Iic (10 * a) := hE
      simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hE', zero_mul]
  symm
  calc ∫⁻ E in Ioi |(J : ℝ)|,
        {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a}.indicator
            (fun p => ENNReal.ofReal |nuTildeHn a F N M p - F p|) (sliceMap J E) *
          ENNReal.ofReal (nuTildeDens a (sliceMap J E))
      = ∫⁻ E in Ioi |(J : ℝ)|, (Iic (10 * a)).indicator (fun E : ℝ =>
          ENNReal.ofReal |nuTildeHn a F N M (sliceMap J E) - F (sliceMap J E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap J E))) E :=
        setLIntegral_congr_fun measurableSet_Ioi (fun E _ => hpt E)
    _ = ∫⁻ E in Iic (10 * a) ∩ Ioi |(J : ℝ)|, ENNReal.ofReal |nuTildeHn a F N M (sliceMap J E) - F (sliceMap J E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap J E)) :=
        setLIntegral_indicator measurableSet_Iic _
    _ = ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic (10 * a), ENNReal.ofReal |nuTildeHn a F N M (sliceMap J E) - F (sliceMap J E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap J E)) := by
        rw [Set.inter_comm]

/-- **`eq:L28` shift step, `ν̃_V`-integral form (`spinnotes:L5`(2)).** `spinZ_eqL28_shift` with its
left side written as `∫_{t ≤ 10a} |H_n - F| dν̃_V` (`lintegral_nuTildeV_sub`), with the same
constants `a₀`, `C` (`C = 7 C₀`, `C₀ = 1` from `spinZ_eqL27`). The hypotheses are those of
`spinZ_eqL28_shift`: `F` measurable and swap-symmetric, `a ≥ a₀`, `N = 6K`, `M = 3K`. -/
theorem spinZ_eqL28_shift_integral :
    ∃ a₀ C : ℝ, 0 < C ∧ ∀ a : ℝ, a₀ ≤ a → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      (∀ x y : ℝ, F (y, x) = F (x, y)) →
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
          ENNReal.ofReal |nuTildeHn a F (6 * nuTildeK a) (3 * nuTildeK a) p - F p| ∂(nuTildeV a)
        ≤ ENNReal.ofReal (C * (a ^ 42)⁻¹) *
          ∫⁻ q in {q : ℝ × ℝ | q.1 + q.2 ≤ 10 * a + 2 * ((6 * nuTildeK a + 3 * nuTildeK a : ℕ) : ℝ)},
            ENNReal.ofReal |F q| ∂(nuTildeV a) := by
  obtain ⟨a₀, C, hC, h⟩ := spinZ_eqL28_shift
  refine ⟨a₀, C, hC, fun a ha F hF hswap => ?_⟩
  rw [← lintegral_nuTildeV_sub a (6 * nuTildeK a) (3 * nuTildeK a) hF]
  exact h a ha F hF hswap

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.measurable_nuTildeHn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurable_nuTildeHn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuTildeV_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_nuTildeV_sub

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL28_shift_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_eqL28_shift_integral

end FormalResearch.ModularBootstrap.Spin.SpinZ
