module

public import FormalResearch.ModularBootstrap.Integrality.HBSiteRepair
public import FormalResearch.ModularBootstrap.Integrality.ReserveVarSource
public import FormalResearch.ModularBootstrap.Integrality.IntClosed

/-!
# Integer masses at the prescribed sites with a real ray (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), proof.  Given a real crossing measure `ν⁰` on
`S ∪ [T, ∞)` with ray reserve `δ ρ` and masses `m_x ≥ 1` at the prescribed sites `x ∈ S`, the sites
are rounded down to `n_x = ⌊m_x⌋ ≥ 1` and the fractional defect is absorbed by the ray
(`HBSiteRepair`, `ChebUKernel`) without using more than half of the reserve:

`hb_round_measure`: a crossing measure `σ + lam` with `σ = ∑ n_x δ_x` an integer counting measure on
`S` (positive weights, `n_x = ⌊m_x⌋`) and `lam` carried by `[T, ∞)` with reserve `(δ/2) ρ`.

The quantitative hypotheses `hK`, `hpos`, `htail` are the paper's estimates: the sup bound of the
cell kernel against `δ ρ / 2` on the cell, and the Hankel--Sonine bound against `δ ρ / 2` beyond the
cell (`integrality.tex`, "Repair without introducing forbidden support").  They are verified in
`HBRoundNumerics` for the Hermite--Biehler data.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.WeightAxioms

/-- A finite sum of atoms with positive integer weights is an integer counting measure. -/
lemma isIntegerCounting_finset_sum (S : Finset ℝ) (d : ℝ → ℕ) (hd : ∀ x ∈ S, 1 ≤ d x) :
    IsIntegerCounting (∑ x ∈ S, (d x : ℝ≥0∞) • Measure.dirac x) := by
  refine ⟨(S : Set ℝ), d, fun K _ => S.finite_toSet.subset inter_subset_left, hd, ?_⟩
  rw [Measure.sum_fintype]
  exact (Finset.sum_coe_sort S (fun x => (d x : ℝ≥0∞) • Measure.dirac x)).symm

/-- `Ξ_β = thermalDiff` is integrable against a measure carried by `[0, ∞)` with finite Laplace
transforms at `β` and `1/β`. -/
lemma integrable_thermalDiff_of_laplace {w : ℕ} {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ}
    (hν0 : ν (Iio 0) = 0)
    (h1 : IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) ν)
    (h2 : IntegrableOn (fun t => Real.exp (-2 * π * β⁻¹ * t)) (Ici 0) ν) :
    Integrable (thermalDiff w β) ν := by
  have hae : ∀ᵐ t ∂ν, t ∈ Ici (0 : ℝ) := by
    have := measure_eq_zero_iff_ae_notMem.1 hν0
    filter_upwards [this] with t ht
    exact not_lt.1 (by simpa using ht)
  have hν : ν.restrict (Ici 0) = ν := Measure.restrict_eq_self_of_ae_mem hae
  rw [IntegrableOn, hν] at h1 h2
  have hcont : Continuous (thermalDiff w β) := by unfold thermalDiff; fun_prop
  refine (h1.add (h2.const_mul (β ^ (-(w : ℝ))))).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have h2eq : Real.exp (-2 * π * t / β) = Real.exp (-2 * π * β⁻¹ * t) := by congr 1; ring
  unfold thermalDiff
  rw [h2eq, Real.norm_eq_abs]
  calc |Real.exp (-2 * π * β * t) - β ^ (-(w : ℝ)) * Real.exp (-2 * π * β⁻¹ * t)|
      ≤ |Real.exp (-2 * π * β * t)| + |β ^ (-(w : ℝ)) * Real.exp (-2 * π * β⁻¹ * t)| := abs_sub _ _
    _ = _ := by
        simp only [Pi.add_apply]
        rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (Real.rpow_nonneg hβ.le _),
          abs_of_pos (Real.exp_pos _)]


/-- **Subtraction of a smaller locally finite measure on the line**: if `ν ≤ μ` and `μ` is finite on
the unit cells `[n, n+1)`, there is a measure `κ` with `κ + ν = μ`.  (`Measure.sub` needs the
subtrahend finite; here both are only locally finite, so the cells are subtracted separately.) -/
lemma exists_measure_add_eq {μ ν : Measure ℝ} (h : ν ≤ μ)
    (hfin : ∀ n : ℤ, μ (Ico (n : ℝ) (n + 1)) ≠ ∞) : ∃ κ : Measure ℝ, κ + ν = μ := by
  have hmeas : ∀ n : ℤ, MeasurableSet (Ico (n : ℝ) (n + 1)) := fun n => measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ => Ico (n : ℝ) (n + 1)) := by
    intro m n hmn
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxm hxn
    have h1 : (m : ℝ) ≤ x := hxm.1
    have h2 : x < (m : ℝ) + 1 := hxm.2
    have h3 : (n : ℝ) ≤ x := hxn.1
    have h4 : x < (n : ℝ) + 1 := hxn.2
    have : m < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
    have : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
    omega
  have hU : (⋃ n : ℤ, Ico (n : ℝ) (n + 1)) = univ := iUnion_Ico_intCast ℝ
  have hμsum : μ = Measure.sum fun n : ℤ => μ.restrict (Ico (n : ℝ) (n + 1)) := by
    rw [← Measure.restrict_iUnion hdisj hmeas, hU, Measure.restrict_univ]
  have hνsum : ν = Measure.sum fun n : ℤ => ν.restrict (Ico (n : ℝ) (n + 1)) := by
    rw [← Measure.restrict_iUnion hdisj hmeas, hU, Measure.restrict_univ]
  have key : (Measure.sum fun n : ℤ => μ.restrict (Ico (n : ℝ) (n + 1)) - ν.restrict (Ico (n : ℝ) (n + 1))) +
      (Measure.sum fun n : ℤ => ν.restrict (Ico (n : ℝ) (n + 1))) =
      Measure.sum fun n : ℤ => μ.restrict (Ico (n : ℝ) (n + 1)) := by
    rw [Measure.sum_add_sum]
    congr 1
    funext n
    have : IsFiniteMeasure (ν.restrict (Ico (n : ℝ) (n + 1))) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (h _) (lt_top_iff_ne_top.2 (hfin n))
    exact Measure.sub_add_cancel_of_le (Measure.restrict_mono_measure h _)
  refine ⟨Measure.sum fun n : ℤ => μ.restrict (Ico (n : ℝ) (n + 1)) - ν.restrict (Ico (n : ℝ) (n + 1)), ?_⟩
  calc _ = (Measure.sum fun n : ℤ => μ.restrict (Ico (n : ℝ) (n + 1)) -
        ν.restrict (Ico (n : ℝ) (n + 1))) + (Measure.sum fun n : ℤ => ν.restrict (Ico (n : ℝ) (n + 1))) := by
        rw [← hνsum]
    _ = _ := key
    _ = μ := hμsum.symm

end FormalResearch.ModularBootstrap.Integrality
