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

/-- A locally finite measure carried by the finite set `S` together with `Ici T` (`S` below `T`) splits
into the atoms on `S` and its restriction to `[T, ∞)`. -/
lemma measure_eq_atoms_add_restrict {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν] {S : Finset ℝ} {T : ℝ}
    (hS : ∀ x ∈ S, x < T) (hsupp : ν ((S : Set ℝ) ∪ Ici T)ᶜ = 0) :
    ν = (∑ x ∈ S, ENNReal.ofReal (ν.real {x}) • Measure.dirac x) + ν.restrict (Ici T) := by
  have hdisj : Disjoint (S : Set ℝ) (Ici T) := by
    rw [Set.disjoint_left]
    intro x hx hxT
    exact absurd (hS x hx) (not_lt.2 hxT)
  have hae : ν.restrict ((S : Set ℝ) ∪ Ici T) = ν := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    have := measure_eq_zero_iff_ae_notMem.1 hsupp
    filter_upwards [this] with t ht
    by_contra h
    exact ht h
  have hSat : ν.restrict (S : Set ℝ) = ∑ x ∈ S, ENNReal.ofReal (ν.real {x}) • Measure.dirac x := by
    have h1 : (S : Set ℝ) = ⋃ x ∈ S, {x} := (Set.biUnion_of_singleton _).symm
    have h2 : ν.restrict (⋃ x ∈ S, ({x} : Set ℝ)) = Measure.sum fun x : S => ν.restrict {(x : ℝ)} :=
      Measure.restrict_biUnion_finset (fun i _ j _ hij => by simpa [Function.onFun] using hij)
        (fun i => measurableSet_singleton i)
    rw [h1, h2, Measure.sum_fintype]
    rw [← Finset.sum_coe_sort S (fun x => ENNReal.ofReal (ν.real {x}) • Measure.dirac x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.restrict_singleton]
    congr 2
    rw [Measure.real, ENNReal.ofReal_toReal]
    exact isCompact_singleton.measure_lt_top.ne
  rw [← hSat, ← Measure.restrict_union hdisj measurableSet_Ici, hae]

/-- Integral against atoms on a finite set plus a further measure. -/
lemma integral_atoms_add {S : Finset ℝ} {d : ℝ → ℝ} (hd : ∀ x ∈ S, 0 ≤ d x) {μ : Measure ℝ}
    {φ : ℝ → ℝ}
    (hφ : Integrable φ ((∑ x ∈ S, ENNReal.ofReal (d x) • Measure.dirac x) + μ)) :
    ∫ t, φ t ∂((∑ x ∈ S, ENNReal.ofReal (d x) • Measure.dirac x) + μ) =
      (∑ x ∈ S, d x * φ x) + ∫ t, φ t ∂μ := by
  rw [integral_add_measure (hφ.mono_measure (Measure.le_add_right le_rfl)) (hφ.mono_measure (Measure.le_add_left le_rfl))]
  congr 1
  have hint : ∀ x ∈ S, Integrable φ (ENNReal.ofReal (d x) • Measure.dirac x) := fun x hx =>
    (hφ.mono_measure (Measure.le_add_right le_rfl)).mono_measure
      (Finset.single_le_sum (f := fun x => ENNReal.ofReal (d x) • Measure.dirac x)
        (fun _ _ => bot_le) hx)
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hd x hx), smul_eq_mul]

/-- `Ξ_β r` is integrable on `(B, ∞)` once `e^{-2πβt} |r|` is integrable for `β` and `1/β`. -/
lemma integrableOn_thermalDiff_mul {w : ℕ} {β : ℝ} (hβ : 0 < β) {s : Set ℝ} {r : ℝ → ℝ}
    (hr : AEStronglyMeasurable r (volume.restrict s))
    (h1 : IntegrableOn (fun t => Real.exp (-2 * π * β * t) * |r t|) s)
    (h2 : IntegrableOn (fun t => Real.exp (-2 * π * β⁻¹ * t) * |r t|) s) :
    IntegrableOn (fun t => thermalDiff w β t * r t) s := by
  have hcont : Continuous (thermalDiff w β) := by unfold thermalDiff; fun_prop
  refine (h1.add (h2.const_mul (β ^ (-(w : ℝ))))).mono' (hcont.aestronglyMeasurable.mul hr) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have h2eq : Real.exp (-2 * π * t / β) = Real.exp (-2 * π * β⁻¹ * t) := by congr 1; ring
  unfold thermalDiff
  rw [h2eq, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have hb : 0 ≤ β ^ (-(w : ℝ)) := Real.rpow_nonneg hβ.le _
  calc |Real.exp (-2 * π * β * t) - β ^ (-(w : ℝ)) * Real.exp (-2 * π * β⁻¹ * t)| * |r t|
      ≤ (Real.exp (-2 * π * β * t) + β ^ (-(w : ℝ)) * Real.exp (-2 * π * β⁻¹ * t)) * |r t| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have e1 := Real.exp_pos (-2 * π * β * t)
        have e2 : 0 ≤ β ^ (-(w : ℝ)) * Real.exp (-2 * π * β⁻¹ * t) := by positivity
        rw [abs_le]; constructor <;> linarith
    _ = _ := by ring

/-- A measure carried by `[0, ∞)` equals its restriction to `[0, ∞)`. -/
lemma restrict_Ici_zero_eq_self {ν : Measure ℝ} (hν0 : ν (Iio 0) = 0) : ν.restrict (Ici 0) = ν := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have := measure_eq_zero_iff_ae_notMem.1 hν0
  filter_upwards [this] with t ht
  exact not_lt.1 (by simpa using ht)

/-- Integral against a density on the ray: `∫ φ d((vol|[T,∞)).withDensity (ofReal ∘ u)) = ∫_{[T,∞)} u φ`
for `u ≥ 0` there. -/
lemma integral_withDensity_restrict_Ici {T : ℝ} {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ t, T ≤ t → 0 ≤ u t) (φ : ℝ → ℝ) :
    ∫ t, φ t ∂((volume.restrict (Ici T)).withDensity fun t => ENNReal.ofReal (u t)) =
      ∫ t in Ici T, u t * φ t := by
  have hm : Measurable fun t => ENNReal.ofReal (u t) := ENNReal.measurable_ofReal.comp hu
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
  simp [ENNReal.toReal_ofReal (hu0 t ht)]

lemma tail_mono {mass N P X : ℝ} (hX : 0 ≤ X) (hP : 0 ≤ P) (h : mass ≤ N) :
    2 * π * mass * P * X ≤ 2 * π * N * P * X := by
  have := Real.pi_pos
  gcongr

/-- **The real ray density absorbing the fractional site masses** (`int:hb-integer`): for
`0 ≤ f_x ≤ 1` on the sites there is a measurable `g` with `|g| ≤ (δ/2) ρ` on `[T, ∞)` and
`∑ f_x Ξ_β(x) = ∫_T^∞ Ξ_β g` for all `β > 0`, under the quantitative hypotheses `hK`, `hpos`,
`htail` (`G` is bounded by `|S| K` on the cell, the Hankel--Sonine tail by `(δ/2) ρ`). -/
lemma hb_round_density {w : ℕ} (hw : 1 ≤ w) {B0 T Bw δ Kk : ℝ} {ρ : ℝ → ℝ}
    (hB0 : 0 < B0) (hB0T : B0 ≤ T) (hTB : T < Bw)
    (S : Finset ℝ) (hS : ∀ x ∈ S, B0 ≤ x ∧ x < T) (f : ℝ → ℝ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1) (M : ℕ)
    (hK : ∀ x ∈ S, ∀ t ∈ Icc T Bw, |cellKernel M T Bw x t| ≤ Kk)
    (hpos : ∀ t ∈ Icc T Bw, (S.card : ℝ) * Kk ≤ δ / 2 * ρ t)
    (htail : ∀ t, Bw < t →
      let N := (S.card : ℝ) + (Bw - T) * ((S.card : ℝ) * Kk)
      let h := (Bw - B0) / 2
      let m : ℕ := M + 1
      2 * π * N * (t / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) *
          (min 1 ((2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0)) ^ m) +
            sonineRepairConst * Real.exp (sonineRepairConst * (Bw + w)) *
              (2 * π * Real.exp 1 * h * Real.sqrt Bw / ((m : ℝ) * Real.sqrt B0)) ^ m) ≤
        δ / 2 * ρ t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, T ≤ t → |g t| ≤ δ / 2 * ρ t) ∧
      ∀ {β : ℝ}, 0 < β →
        IntegrableOn (fun t => thermalDiff w β t * g t) (Ici T) ∧
        ∑ x ∈ S, f x * thermalDiff w β x = ∫ t in Ici T, thermalDiff w β t * g t := by
  obtain ⟨r, hr_cont, hr_cross, hr_bd⟩ := site_defect_repair hw hB0 hB0T hTB S hS f hf0 M
  set G := siteDefectDensity M T Bw S f with hG
  have hGc : Continuous G := continuous_siteDefectDensity M T Bw S f
  have hGbd : ∀ t ∈ Icc T Bw, |G t| ≤ (S.card : ℝ) * Kk := by
    intro t ht
    unfold siteDefectDensity at hG
    rw [hG]
    calc |∑ x ∈ S, f x * cellKernel M T Bw x t| ≤ ∑ x ∈ S, |f x * cellKernel M T Bw x t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ S, Kk := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [abs_mul, abs_of_nonneg (hf0 x hx)]
          calc f x * |cellKernel M T Bw x t| ≤ 1 * Kk :=
                mul_le_mul (hf1 x hx) (hK x hx t ht) (abs_nonneg _) zero_le_one
            _ = Kk := one_mul _
      _ = _ := by simp [mul_comm]
  have hmass : (∑ x ∈ S, f x) + ∫ s in Icc T Bw, |G s| ≤
      (S.card : ℝ) + (Bw - T) * ((S.card : ℝ) * Kk) := by
    have h1 : ∑ x ∈ S, f x ≤ S.card := by
      calc ∑ x ∈ S, f x ≤ ∑ x ∈ S, (1 : ℝ) := Finset.sum_le_sum hf1
        _ = S.card := by simp
    have h2 : ∫ s in Icc T Bw, |G s| ≤ (Bw - T) * ((S.card : ℝ) * Kk) := by
      calc ∫ s in Icc T Bw, |G s| ≤ ∫ s in Icc T Bw, (S.card : ℝ) * Kk := by
            refine setIntegral_mono_on (hGc.abs.integrableOn_Icc) (integrableOn_const (by simp))
              measurableSet_Icc fun t ht => hGbd t ht
        _ = (Bw - T) * ((S.card : ℝ) * Kk) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            simp
    linarith
  -- the tail function
  let r' : ℝ → ℝ := (Ioi Bw).piecewise r 0
  have hr'meas : Measurable r' :=
    hr_cont.measurable_piecewise (continuousOn_const) measurableSet_Ioi
  let g : ℝ → ℝ := fun t => (Icc T Bw).indicator G t + r' t
  have hgmeas : Measurable g :=
    ((hGc.measurable).indicator measurableSet_Icc).add hr'meas
  have hg_Icc : ∀ t ∈ Icc T Bw, g t = G t := by
    intro t ht
    have : t ∉ Ioi Bw := not_lt.2 ht.2
    show (Icc T Bw).indicator G t + (Ioi Bw).piecewise r 0 t = G t
    rw [Set.indicator_of_mem ht, Set.piecewise_eq_of_notMem _ _ _ this]; simp
  have hg_Ioi : ∀ t ∈ Ioi Bw, g t = r t := by
    intro t ht
    have : t ∉ Icc T Bw := fun h => absurd h.2 (not_le.2 ht)
    show (Icc T Bw).indicator G t + (Ioi Bw).piecewise r 0 t = r t
    rw [Set.indicator_of_notMem this, Set.piecewise_eq_of_mem _ _ _ ht]; simp
  have hC0 := sonineRepairConst_nonneg
  refine ⟨g, hgmeas, ?_, fun {β} hβ => ?_⟩
  · intro t ht
    rcases le_or_gt t Bw with h | h
    · rw [hg_Icc t ⟨ht, h⟩]
      exact (hGbd t ⟨ht, h⟩).trans (hpos t ⟨ht, h⟩)
    · rw [hg_Ioi t h]
      have hb := hr_bd h
      have hN := htail t h
      simp only at hb hN
      have hh0 : 0 ≤ (Bw - B0) / 2 := by linarith
      generalize (Bw - B0) / 2 = hh at hb hN hh0
      have ht0 : 0 ≤ t := by linarith
      refine hb.trans ((tail_mono ?_ ?_ hmass).trans hN)
      · refine add_nonneg (le_min zero_le_one (pow_nonneg ?_ _)) (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (pow_nonneg ?_ _))
        · positivity
        · positivity
      · positivity
  · obtain ⟨h1, hid⟩ := hr_cross hβ
    have h2 := (hr_cross (inv_pos.2 hβ)).1
    have hcont : Continuous (thermalDiff w β) := by unfold thermalDiff; fun_prop
    have hIcc : IntegrableOn (fun t => thermalDiff w β t * g t) (Icc T Bw) := by
      refine ((hcont.mul hGc).integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
      simp only [hg_Icc t ht, Pi.mul_apply]
    have hIoi' : IntegrableOn (fun t => thermalDiff w β t * r t) (Ioi Bw) :=
      integrableOn_thermalDiff_mul hβ (hr_cont.aestronglyMeasurable measurableSet_Ioi) h1 h2
    have hIoi : IntegrableOn (fun t => thermalDiff w β t * g t) (Ioi Bw) :=
      hIoi'.congr_fun (fun t ht => by simp only [hg_Ioi t ht]) measurableSet_Ioi
    have hU : Ici T = Icc T Bw ∪ Ioi Bw := (Set.Icc_union_Ioi_eq_Ici hTB.le).symm
    have hdisj : Disjoint (Icc T Bw) (Ioi Bw) := by
      rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_le.2 hx')
    refine ⟨by rw [hU]; exact hIcc.union hIoi, ?_⟩
    rw [hU, setIntegral_union hdisj measurableSet_Ioi hIcc hIoi]
    have e1 : ∫ t in Icc T Bw, thermalDiff w β t * g t = ∫ t in Icc T Bw, thermalDiff w β t * G t :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [hg_Icc t ht]
    have e2 : ∫ t in Ioi Bw, thermalDiff w β t * g t = ∫ t in Ioi Bw, thermalDiff w β t * r t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [hg_Ioi t ht]
    rw [e1, e2]
    linarith

/-- Comparison of two ray measures with densities `ρ` and `u` on `[T, ∞)`. -/
lemma withDensity_ray_le {ρ u : ℝ → ℝ} {T c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, T ≤ t → c * ρ t ≤ u t) :
    ENNReal.ofReal c • (volume.withDensity fun t => ENNReal.ofReal (ρ t)).restrict (Ici T) ≤
      (volume.restrict (Ici T)).withDensity fun t => ENNReal.ofReal (u t) := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA, withDensity_apply _ (hA.inter measurableSet_Ici),
    withDensity_apply _ hA, Measure.restrict_restrict hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hA.inter measurableSet_Ici) fun t ht => ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h t ht.2)

lemma withDensity_ray_ge {ρ u : ℝ → ℝ} {T c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, T ≤ t → u t ≤ c * ρ t) :
    (volume.restrict (Ici T)).withDensity (fun t => ENNReal.ofReal (u t)) ≤
      ENNReal.ofReal c • (volume.withDensity fun t => ENNReal.ofReal (ρ t)).restrict (Ici T) := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA, withDensity_apply _ (hA.inter measurableSet_Ici),
    withDensity_apply _ hA, Measure.restrict_restrict hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hA.inter measurableSet_Ici) fun t ht => ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h t ht.2)

/-- **Rounding the prescribed sites down** (`int:hb-integer`, "wide initial cell" and "repair without
introducing forbidden support").  Let `ν⁰` be a crossing measure on `S ∪ [T, ∞)` with ray reserve `δ ρ`
(`S` below `T`, `x ≥ B₀`) and masses `m_x ≥ 1` at the sites.  Under the quantitative hypotheses `hK`
(kernel bound), `hpos` (the defect density is at most `(δ/2) ρ` on the wide cell `[T, B_w]`) and
`htail` (the Hankel--Sonine exterior density is at most `(δ/2) ρ` on `(B_w, ∞)`), there is a crossing
measure `σ + λ` where `σ = ∑ ⌊m_x⌋ δ_x` is an integer counting measure on `S` with positive weights and
`λ` is carried by `[T, ∞)` with ray reserve `(δ/2) ρ`. -/
theorem hb_round_measure (C : CommonSource) {a : ℝ} (hAt : C.F.At a)
    {B0 T Bw δ Kk : ℝ} (hB0 : 0 < B0) (hB0T : B0 ≤ T) (hTB : T < Bw) (hδ : 0 < δ)
    (S : Finset ℝ) (hS : ∀ x ∈ S, B0 ≤ x ∧ x < T)
    (meas : SourceCrossingMeasure C.src a)
    (hsupp : meas.ν ((S : Set ℝ) ∪ Ici T)ᶜ = 0)
    (hres : ENNReal.ofReal δ • sourceRayMeasure C.src a T ≤ meas.ν)
    (hm1 : ∀ x ∈ S, 1 ≤ meas.ν.real {x}) (M : ℕ)
    (hK : ∀ x ∈ S, ∀ t ∈ Icc T Bw, |cellKernel M T Bw x t| ≤ Kk)
    (hpos : ∀ t ∈ Icc T Bw, (S.card : ℝ) * Kk ≤ δ / 2 * C.src.cardyDensity a t)
    (htail : ∀ t, Bw < t →
      let N := (S.card : ℝ) + (Bw - T) * ((S.card : ℝ) * Kk)
      let h := (Bw - B0) / 2
      let m : ℕ := M + 1
      2 * π * N * (t / B0) ^ (((C.src.w - 1 : ℕ) : ℝ) / 2) *
          (min 1 ((2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0)) ^ m) +
            sonineRepairConst * Real.exp (sonineRepairConst * (Bw + C.src.w)) *
              (2 * π * Real.exp 1 * h * Real.sqrt Bw / ((m : ℝ) * Real.sqrt B0)) ^ m) ≤
        δ / 2 * C.src.cardyDensity a t) :
    ∃ (σ lam : Measure ℝ) (meas₁ : SourceCrossingMeasure C.src a),
      meas₁.ν = σ + lam ∧ IsIntegerCounting σ ∧ σ (S : Set ℝ)ᶜ = 0 ∧
      (∀ x ∈ S, 1 ≤ σ {x}) ∧ lam (Ici T)ᶜ = 0 ∧
      ENNReal.ofReal (δ / 2) • sourceRayMeasure C.src a T ≤ lam := by
  have hw := C.src.hw
  have := isFiniteMeasureOnCompacts_src C.src meas
  have hT0 : 0 < T := hB0.trans_le hB0T
  set ρ : ℝ → ℝ := C.src.cardyDensity a with hρdef
  have hρnn : ∀ t, T ≤ t → 0 ≤ ρ t := by
    intro t ht
    simp only [hρdef, ShiftSource.cardyDensity]
    have := hAt.pos_V (lt_of_lt_of_le hT0 ht)
    positivity
  have hρc : Continuous ρ := by
    simp only [hρdef]
    unfold ShiftSource.cardyDensity
    exact continuous_const.mul (C.src.continuous_cardyV _)
  -- the masses and their floors
  set ν0 := meas.ν with hν0
  let m : ℝ → ℝ := fun x => ν0.real {x}
  let n : ℝ → ℕ := fun x => ⌊m x⌋₊
  let f : ℝ → ℝ := fun x => m x - (n x : ℝ)
  have hf0 : ∀ x ∈ S, 0 ≤ f x := fun x hx =>
    sub_nonneg.2 (Nat.floor_le (by linarith [hm1 x hx]))
  have hf1 : ∀ x ∈ S, f x ≤ 1 := fun x hx => by
    have := Nat.lt_floor_add_one (m x)
    simp only [f, n]; linarith
  obtain ⟨g, hg_meas, hg_bd, hg_id⟩ :=
    hb_round_density (ρ := ρ) hw hB0 hB0T hTB S hS f hf0 hf1 M hK hpos htail
  -- decomposition of the real measure
  have hdec := measure_eq_atoms_add_restrict (fun x hx => (hS x hx).2) hsupp
  have hray_eq : sourceRayMeasure C.src a T =
      (volume.restrict (Ici T)).withDensity fun t => ENNReal.ofReal (ρ t) := by
    unfold sourceRayMeasure; exact restrict_withDensity measurableSet_Ici _
  have hRle : ENNReal.ofReal δ • sourceRayMeasure C.src a T ≤ ν0.restrict (Ici T) := by
    refine Measure.le_iff.2 fun A hA => ?_
    have h1 : sourceRayMeasure C.src a T A = sourceRayMeasure C.src a T (A ∩ Ici T) := by
      unfold sourceRayMeasure
      rw [Measure.restrict_apply hA, Measure.restrict_apply (hA.inter measurableSet_Ici),
        Set.inter_assoc, Set.inter_self]
    rw [smul_apply, smul_eq_mul, h1, ← smul_eq_mul, ← smul_apply, Measure.restrict_apply hA]
    exact Measure.le_iff'.1 hres _
  have hfin : ∀ k : ℤ, ν0.restrict (Ici T) (Ico (k : ℝ) (k + 1)) ≠ ∞ := fun k =>
    ne_top_of_le_ne_top (isCompact_Icc (a := (k : ℝ)) (b := k + 1)).measure_lt_top.ne
      ((Measure.le_iff'.1 (Measure.restrict_le_self (μ := ν0) (s := Ici T)) _).trans
        (measure_mono Ico_subset_Icc_self))
  obtain ⟨κ, hκ⟩ := exists_measure_add_eq hRle hfin
  -- the new ray density
  set u : ℝ → ℝ := fun t => δ * ρ t + g t with hu
  have hu_meas : Measurable u := (hρc.measurable.const_mul δ).add hg_meas
  have hu_lo : ∀ t, T ≤ t → δ / 2 * ρ t ≤ u t := by
    intro t ht
    have := (abs_le.1 (hg_bd t ht)).1
    simp only [hu]; linarith
  have hu_hi : ∀ t, T ≤ t → u t ≤ 2 * δ * ρ t := by
    intro t ht
    have := (abs_le.1 (hg_bd t ht)).2
    have := hρnn t ht
    simp only [hu]; nlinarith
  have hu0 : ∀ t, T ≤ t → 0 ≤ u t := fun t ht =>
    (mul_nonneg (by linarith) (hρnn t ht)).trans (hu_lo t ht)
  set lamD : Measure ℝ := (volume.restrict (Ici T)).withDensity fun t => ENNReal.ofReal (u t) with hlamD
  have hlamD_lo : ENNReal.ofReal (δ / 2) • sourceRayMeasure C.src a T ≤ lamD := by
    unfold sourceRayMeasure
    exact withDensity_ray_le (by linarith) hu_lo
  have hlamD_hi : lamD ≤ ENNReal.ofReal (2 * δ) • sourceRayMeasure C.src a T := by
    unfold sourceRayMeasure
    exact withDensity_ray_ge (by linarith) hu_hi
  -- the integer part
  let σ : Measure ℝ := ∑ x ∈ S, (n x : ℝ≥0∞) • Measure.dirac x
  have hσeq : σ = ∑ x ∈ S, ENNReal.ofReal (n x : ℝ) • Measure.dirac x := by
    simp [σ, ENNReal.ofReal_natCast]
  have hn1 : ∀ x ∈ S, 1 ≤ n x := fun x hx => Nat.le_floor (by exact_mod_cast hm1 x hx)
  have hσcnt : IsIntegerCounting σ := isIntegerCounting_finset_sum S n hn1
  have hσS : σ (S : Set ℝ)ᶜ = 0 := by
    rw [sum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [smul_apply, Measure.dirac_apply' _ (Finset.measurableSet S).compl]
    simp [hx]
  have hσx : ∀ x ∈ S, 1 ≤ σ {x} := by
    intro x hx
    rw [sum_apply, Finset.sum_eq_single x]
    · rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x)]
      simp only [Set.indicator_of_mem (mem_singleton x), Pi.one_apply, smul_eq_mul, mul_one]
      exact_mod_cast hn1 x hx
    · intro y _ hyx
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x)]
      simp [hyx]
    · intro hx'; exact absurd hx hx'
  set lam : Measure ℝ := κ + lamD with hlam
  have hmeasA : ∀ x ∈ S, ENNReal.ofReal (n x : ℝ) • Measure.dirac x ≤ ENNReal.ofReal (m x) • Measure.dirac x := by
    intro x hx
    refine Measure.le_iff.2 fun s hs => ?_
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Nat.floor_le (by linarith [hm1 x hx]))) le_rfl
  set Rδ : Measure ℝ := ENNReal.ofReal δ • sourceRayMeasure C.src a T with hRδ
  set A : Measure ℝ := ∑ x ∈ S, ENNReal.ofReal (m x) • Measure.dirac x with hA
  have hσA : σ ≤ A := by
    rw [hσeq]
    exact Finset.sum_le_sum hmeasA
  have hlamD_hi' : lamD ≤ (2 : ℝ≥0∞) • Rδ := by
    refine hlamD_hi.trans (le_of_eq ?_)
    rw [hRδ, smul_smul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hν1_le : σ + lam ≤ (2 : ℝ≥0∞) • ν0 := by
    refine Measure.le_iff'.2 fun s => ?_
    have h1 : σ s ≤ A s := Measure.le_iff'.1 hσA s
    have h2 : lamD s ≤ 2 * Rδ s := by simpa [smul_apply] using Measure.le_iff'.1 hlamD_hi' s
    have h3 : κ s + Rδ s = ν0.restrict (Ici T) s := by
      have := congrArg (fun μ : Measure ℝ => μ s) hκ
      simpa only [add_apply] using this
    have h4 : ν0 s = A s + ν0.restrict (Ici T) s := by
      have := congrArg (fun μ : Measure ℝ => μ s) hdec
      simpa only [add_apply] using this
    simp only [add_apply, hlam, smul_apply, smul_eq_mul]
    rw [h4, ← h3]
    calc σ s + (κ s + lamD s) ≤ A s + (κ s + 2 * Rδ s) := by gcongr
      _ ≤ (A s + A s) + ((κ s + κ s) + 2 * Rδ s) :=
          add_le_add le_self_add (add_le_add le_self_add le_rfl)
      _ = 2 * (A s + (κ s + Rδ s)) := by ring
  have hΞ0 : ∀ {β : ℝ}, 0 < β → Integrable (thermalDiff C.src.w β) ν0 := fun {β} hβ =>
    integrable_thermalDiff_of_laplace hβ meas.supp_nonneg (meas.finite_laplace hβ)
      (meas.finite_laplace (inv_pos.2 hβ))
  have hΞ1 : ∀ {β : ℝ}, 0 < β → Integrable (thermalDiff C.src.w β) (σ + lam) := fun {β} hβ =>
    ((hΞ0 hβ).smul_measure (by simp : (2 : ℝ≥0∞) ≠ ∞)).mono_measure hν1_le
  have hcross : ∀ {β : ℝ}, 0 < β →
      ∫ t, thermalDiff C.src.w β t ∂(σ + lam) = ∫ t, thermalDiff C.src.w β t ∂ν0 := by
    intro β hβ
    set Ξ := thermalDiff C.src.w β with hΞ
    have hΞlam : Integrable Ξ lam := (hΞ1 hβ).mono_measure (Measure.le_add_left le_rfl)
    have hΞκ : Integrable Ξ κ := hΞlam.mono_measure (Measure.le_add_right le_rfl)
    have hΞlamD : Integrable Ξ lamD := hΞlam.mono_measure (Measure.le_add_left le_rfl)
    have hΞR : Integrable Ξ Rδ := (hΞ0 hβ).mono_measure hres
    -- the new integral
    have hI1a : ∫ t, Ξ t ∂(σ + lam) = (∑ x ∈ S, (n x : ℝ) * Ξ x) + ∫ t, Ξ t ∂lam := by
      rw [hσeq]
      exact integral_atoms_add (fun x _ => Nat.cast_nonneg _) (by rw [← hσeq]; exact hΞ1 hβ)
    have hI1b : ∫ t, Ξ t ∂lam = (∫ t, Ξ t ∂κ) + ∫ t in Ici T, u t * Ξ t := by
      rw [hlam, integral_add_measure hΞκ hΞlamD, hlamD,
        integral_withDensity_restrict_Ici hu_meas hu0 Ξ]
    -- the old integral
    have hI0a : ∫ t, Ξ t ∂ν0 = (∑ x ∈ S, m x * Ξ x) + ∫ t, Ξ t ∂(ν0.restrict (Ici T)) := by
      have h := congrArg (fun μ : Measure ℝ => ∫ t, Ξ t ∂μ) hdec
      rw [h]
      exact integral_atoms_add (d := m) (fun x hx => by linarith [hm1 x hx]) (by rw [← hdec]; exact hΞ0 hβ)
    have hI0b : ∫ t, Ξ t ∂(ν0.restrict (Ici T)) = (∫ t, Ξ t ∂κ) + δ * ∫ t in Ici T, ρ t * Ξ t := by
      rw [← hκ, integral_add_measure hΞκ hΞR, hRδ, integral_smul_measure, hray_eq,
        integral_withDensity_restrict_Ici hρc.measurable hρnn Ξ, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    -- integrability of `ρ Ξ` on the ray
    have hρΞ : IntegrableOn (fun t => ρ t * Ξ t) (Ici T) := by
      have h1 : Integrable Ξ (sourceRayMeasure C.src a T) :=
        (integrable_smul_measure (by simpa using hδ) ENNReal.ofReal_ne_top).1 hΞR
      rw [hray_eq] at h1
      have hm : Measurable fun t => ENNReal.ofReal (ρ t) := ENNReal.measurable_ofReal.comp hρc.measurable
      have h2 := (integrable_withDensity_iff_integrable_smul' hm
        (Filter.Eventually.of_forall fun t => ENNReal.ofReal_lt_top)).1 h1
      have h3 : IntegrableOn (fun t => (ENNReal.ofReal (ρ t)).toReal • Ξ t) (Ici T) := h2
      refine h3.congr_fun (fun t ht => ?_) measurableSet_Ici
      simp [ENNReal.toReal_ofReal (hρnn t ht)]
    obtain ⟨hgΞ, hgid⟩ := hg_id hβ
    have hsplit : ∫ t in Ici T, u t * Ξ t = δ * (∫ t in Ici T, ρ t * Ξ t) + ∫ t in Ici T, Ξ t * g t := by
      have e : ∀ t, u t * Ξ t = δ * (ρ t * Ξ t) + Ξ t * g t := fun t => by simp only [hu]; ring
      simp_rw [e]
      rw [integral_add (hρΞ.const_mul δ) hgΞ, integral_const_mul]
    have hsum : ∑ x ∈ S, m x * Ξ x = (∑ x ∈ S, (n x : ℝ) * Ξ x) + ∑ x ∈ S, f x * Ξ x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [f]; ring
    rw [hI1a, hI1b, hsplit, hI0a, hI0b, hsum, hgid]
    ring
  have hlam_supp : lam (Ici T)ᶜ = 0 := by
    have h1 : κ (Ici T)ᶜ = 0 := by
      refine le_antisymm ?_ bot_le
      calc κ (Ici T)ᶜ ≤ (κ + Rδ) (Ici T)ᶜ := by simp only [add_apply]; exact le_self_add
        _ = ν0.restrict (Ici T) (Ici T)ᶜ := by rw [hκ]
        _ = 0 := by rw [Measure.restrict_apply measurableSet_Ici.compl, Set.compl_inter_self, measure_empty]
    have h2 : lamD (Ici T)ᶜ = 0 :=
      withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply measurableSet_Ici.compl, Set.compl_inter_self, measure_empty])
    simp only [hlam, add_apply, h1, h2, add_zero]
  refine ⟨σ, lam, ⟨σ + lam, ?_, ?_, ?_⟩, rfl, hσcnt, hσS, hσx, hlam_supp, ?_⟩
  · refine le_antisymm ?_ bot_le
    calc (σ + lam) (Iio 0) ≤ ((2 : ℝ≥0∞) • ν0) (Iio 0) := Measure.le_iff'.1 hν1_le _
      _ = 0 := by simp [hν0, meas.supp_nonneg]
  · intro β hβ
    have hle : (σ + lam).restrict (Ici 0) ≤ (2 : ℝ≥0∞) • meas.ν.restrict (Ici 0) := by
      rw [← Measure.restrict_smul]; exact Measure.restrict_mono_measure hν1_le _
    exact ((meas.finite_laplace hβ).smul_measure (by simp : (2 : ℝ≥0∞) ≠ ∞)).mono_measure hle
  · intro β hβ
    have hsupp1 : (σ + lam) (Iio 0) = 0 := by
      refine le_antisymm ?_ bot_le
      calc (σ + lam) (Iio 0) ≤ ((2 : ℝ≥0∞) • ν0) (Iio 0) := Measure.le_iff'.1 hν1_le _
        _ = 0 := by simp [hν0, meas.supp_nonneg]
    rw [restrict_Ici_zero_eq_self hsupp1, hcross hβ]
    have h := meas.crossing hβ
    rw [restrict_Ici_zero_eq_self meas.supp_nonneg] at h
    exact h
  · exact hlamD_lo.trans (Measure.le_add_left le_rfl)

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_round_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_round_density

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_round_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_round_measure

end FormalResearch.ModularBootstrap.Integrality
