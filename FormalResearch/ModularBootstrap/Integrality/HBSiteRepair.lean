module

public import FormalResearch.ModularBootstrap.Integrality.ChebUKernel
public import FormalResearch.ModularBootstrap.Integrality.RepairHankel

/-!
# Moving the fractional site masses into a wide cell (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), proof, "A wide initial cell" and "Repair without
introducing forbidden support".  The prescribed Hermite--Biehler sites `x ∈ S` lie below the ray
`[T, ∞)`.  Rounding their real masses `m_x` down to `n_x = ⌊m_x⌋` leaves the fractional defect
`∑ f_x δ_x`, `f_x = m_x - n_x ∈ [0, 1)`.  Here the defect is moved into the wide cell `[T, B_w]` as the
signed density `G = ∑ f_x cellKernel M T B_w x` (`ChebUKernel`) with the same polynomial moments
through degree `M`, and the remaining non-polynomial part of the thermal moments is repaired exactly on
`(B_w, ∞)` by the Sonine--Hankel repair (`hankel_repair`).

* `siteDefectDensity`: `G`;
* `site_defect_repair`: there is `r`, continuous on `(B_w, ∞)`, with
  `-∑ f_x Ξ_β(x) + ∫_T^{B_w} Ξ_β G + ∫_{B_w}^∞ Ξ_β r = 0` for all `β > 0` and the Hankel--Sonine
  bound for `|r|` with the total mass `∑ f_x + ∫_T^{B_w} |G|`.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.WeightAxioms

/-- The signed density `G(t) = ∑_{x ∈ S} f_x cellKernel M T B_w x t` carrying the fractional site
masses `f_x` into the cell `[T, B_w]`. -/
noncomputable def siteDefectDensity (M : ℕ) (T Bw : ℝ) (S : Finset ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ S, f x * cellKernel M T Bw x t

lemma continuous_siteDefectDensity (M : ℕ) (T Bw : ℝ) (S : Finset ℝ) (f : ℝ → ℝ) :
    Continuous (siteDefectDensity M T Bw S f) := by
  unfold siteDefectDensity
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_cellKernel M T Bw x)

/-- The positive-part measure of `G` on the cell. -/
noncomputable def siteDefectPos (M : ℕ) (T Bw : ℝ) (S : Finset ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc T Bw)).withDensity fun t => ENNReal.ofReal (siteDefectDensity M T Bw S f t)

/-- The negative-part measure of `G` on the cell, plus the atoms `f_x δ_x`. -/
noncomputable def siteDefectNeg (M : ℕ) (T Bw : ℝ) (S : Finset ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc T Bw)).withDensity (fun t => ENNReal.ofReal (-siteDefectDensity M T Bw S f t)) +
    ∑ x ∈ S, ENNReal.ofReal (f x) • Measure.dirac x

section Moments

variable (M : ℕ) (T Bw : ℝ) (S : Finset ℝ) (f : ℝ → ℝ)

lemma integrableOn_cell_mul {φ : ℝ → ℝ} (hφ : Continuous φ) (G : ℝ → ℝ) (hG : Continuous G) :
    IntegrableOn (fun t => G t * φ t) (Icc T Bw) :=
  (hG.mul hφ).integrableOn_Icc

lemma isFiniteMeasure_siteDefectPos : IsFiniteMeasure (siteDefectPos M T Bw S f) := by
  unfold siteDefectPos
  have : IsFiniteMeasure (volume.restrict (Icc T Bw)) := ⟨by simp⟩
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact ((continuous_siteDefectDensity M T Bw S f).integrableOn_Icc).hasFiniteIntegral

lemma isFiniteMeasure_siteDefectNeg : IsFiniteMeasure (siteDefectNeg M T Bw S f) := by
  unfold siteDefectNeg
  have : IsFiniteMeasure (volume.restrict (Icc T Bw)) := ⟨by simp⟩
  have h1 : IsFiniteMeasure ((volume.restrict (Icc T Bw)).withDensity
      fun t => ENNReal.ofReal (-siteDefectDensity M T Bw S f t)) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact ((continuous_siteDefectDensity M T Bw S f).neg.integrableOn_Icc).hasFiniteIntegral
  have h3 : IsFiniteMeasure (∑ x ∈ S, ENNReal.ofReal (f x) • Measure.dirac x) :=
    ⟨by
      simp only [sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul]
      exact ENNReal.sum_lt_top.2 fun x _ => by simp⟩
  infer_instance

lemma integral_withDensity_ofReal_cell {g : ℝ → ℝ} (hg : Continuous g) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable φ ((volume.restrict (Icc T Bw)).withDensity fun t => ENNReal.ofReal (g t)) ∧
      ∫ t, φ t ∂((volume.restrict (Icc T Bw)).withDensity fun t => ENNReal.ofReal (g t)) =
        ∫ t in Icc T Bw, max (g t) 0 * φ t := by
  have hm : Measurable fun t => ENNReal.ofReal (g t) := hg.measurable.ennreal_ofReal
  have hlt : ∀ᵐ t ∂(volume.restrict (Icc T Bw)), ENNReal.ofReal (g t) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hto : ∀ t, (ENNReal.ofReal (g t)).toReal = max (g t) 0 := fun t => by
    rw [ENNReal.toReal_ofReal' ]
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul' hm hlt]
    simp_rw [hto, smul_eq_mul]
    exact ((hg.max continuous_const).mul hφ).integrableOn_Icc
  · rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
    simp_rw [hto, smul_eq_mul]

lemma integral_siteDefectPos {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t, φ t ∂(siteDefectPos M T Bw S f) =
      ∫ t in Icc T Bw, max (siteDefectDensity M T Bw S f t) 0 * φ t :=
  (integral_withDensity_ofReal_cell T Bw (g := siteDefectDensity M T Bw S f)
    (continuous_siteDefectDensity M T Bw S f) hφ).2

lemma integral_siteDefectNeg (hf : ∀ x ∈ S, 0 ≤ f x) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t, φ t ∂(siteDefectNeg M T Bw S f) =
      (∫ t in Icc T Bw, max (-siteDefectDensity M T Bw S f t) 0 * φ t) + ∑ x ∈ S, f x * φ x := by
  have hG := continuous_siteDefectDensity M T Bw S f
  obtain ⟨hint_neg, hval_neg⟩ := integral_withDensity_ofReal_cell T Bw
    (g := fun t => -siteDefectDensity M T Bw S f t) hG.neg hφ
  have hdirac : ∀ x ∈ S, Integrable φ (ENNReal.ofReal (f x) • Measure.dirac x) := fun x _ =>
    (integrable_dirac' hφ.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hsum_int : ∫ t, φ t ∂(∑ x ∈ S, ENNReal.ofReal (f x) • Measure.dirac x) =
      ∑ x ∈ S, f x * φ x := by
    rw [integral_finsetSum_measure hdirac]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hf x hx), smul_eq_mul]
  have hfin : Integrable φ (∑ x ∈ S, ENNReal.ofReal (f x) • Measure.dirac x) := by
    classical
    rw [integrable_finsetSum_measure]
    exact hdirac
  unfold siteDefectNeg
  rw [integral_add_measure hint_neg hfin, hval_neg, hsum_int]

lemma integral_siteDefect (hf : ∀ x ∈ S, 0 ≤ f x) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t, φ t ∂(siteDefectPos M T Bw S f)) - ∫ t, φ t ∂(siteDefectNeg M T Bw S f) =
      (∫ t in Icc T Bw, siteDefectDensity M T Bw S f t * φ t) - ∑ x ∈ S, f x * φ x := by
  have hG := continuous_siteDefectDensity M T Bw S f
  rw [integral_siteDefectPos M T Bw S f hφ, integral_siteDefectNeg M T Bw S f hf hφ]
  have h1 : IntegrableOn (fun t => max (siteDefectDensity M T Bw S f t) 0 * φ t) (Icc T Bw) :=
    ((hG.max continuous_const).mul hφ).integrableOn_Icc
  have h2 : IntegrableOn (fun t => max (-siteDefectDensity M T Bw S f t) 0 * φ t) (Icc T Bw) :=
    ((hG.neg.max continuous_const).mul hφ).integrableOn_Icc
  have : ∫ t in Icc T Bw, siteDefectDensity M T Bw S f t * φ t =
      (∫ t in Icc T Bw, max (siteDefectDensity M T Bw S f t) 0 * φ t) -
        ∫ t in Icc T Bw, max (-siteDefectDensity M T Bw S f t) 0 * φ t := by
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [← sub_mul]
    congr 1
    rcases le_total (siteDefectDensity M T Bw S f t) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [this]
  ring

end Moments


section Repair

variable {M : ℕ} {T Bw B0 : ℝ} {S : Finset ℝ} {f : ℝ → ℝ}

lemma siteDefectPos_supp (hB0 : B0 ≤ T) :
    siteDefectPos M T Bw S f (Icc B0 Bw)ᶜ = 0 := by
  unfold siteDefectPos
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (isClosed_Icc.isOpen_compl.measurableSet)]
  have : (Icc B0 Bw)ᶜ ∩ Icc T Bw = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun t ht => ht.1 ⟨by linarith [ht.2.1], ht.2.2⟩
  rw [this, measure_empty]

lemma siteDefectNeg_supp (hB0 : B0 ≤ T) (hS : ∀ x ∈ S, B0 ≤ x ∧ x ≤ Bw) :
    siteDefectNeg M T Bw S f (Icc B0 Bw)ᶜ = 0 := by
  unfold siteDefectNeg
  rw [add_apply, add_eq_zero]
  refine ⟨?_, ?_⟩
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (isClosed_Icc.isOpen_compl.measurableSet)]
    have : (Icc B0 Bw)ᶜ ∩ Icc T Bw = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun t ht => ht.1 ⟨by linarith [ht.2.1], ht.2.2⟩
    rw [this, measure_empty]
  · simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Measure.dirac_apply' _ (isClosed_Icc.isOpen_compl.measurableSet)]
    have : x ∉ (Icc B0 Bw)ᶜ := fun h => h ⟨(hS x hx).1, (hS x hx).2⟩
    simp [this]

/-- The signed measure `σ - μ` of the site defect annihilates polynomials of degree `≤ M`. -/
lemma siteDefect_moment (hT : T < Bw) (hf : ∀ x ∈ S, 0 ≤ f x) (P : ℝ[X]) (hP : P.degree ≤ M) :
    ∫ t, P.eval t ∂(siteDefectPos M T Bw S f) = ∫ t, P.eval t ∂(siteDefectNeg M T Bw S f) := by
  have h := integral_siteDefect M T Bw S f hf P.continuous
  have h2 : ∫ t in Icc T Bw, siteDefectDensity M T Bw S f t * P.eval t = ∑ x ∈ S, f x * P.eval x := by
    unfold siteDefectDensity
    simp_rw [Finset.sum_mul]
    have hint : ∀ x ∈ S, IntegrableOn (fun t => f x * cellKernel M T Bw x t * P.eval t) (Icc T Bw) :=
      fun x _ => ((continuous_const.mul (continuous_cellKernel M T Bw x)).mul
        P.continuous).integrableOn_Icc
    rw [integral_finsetSum S hint]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ t : ℝ, f x * cellKernel M T Bw x t * P.eval t =
        f x * (P.eval t * cellKernel M T Bw x t) := fun t => by ring
    simp_rw [this]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
      integral_cellKernel_poly hT x P hP]
  rw [h2, sub_self] at h
  linarith

/-- Total mass of the two measures: `σ(ℝ) + μ(ℝ) = ∑ f_x + ∫_T^{B_w} |G|`. -/
lemma siteDefect_mass (hf : ∀ x ∈ S, 0 ≤ f x) :
    (siteDefectPos M T Bw S f).real univ + (siteDefectNeg M T Bw S f).real univ =
      (∑ x ∈ S, f x) + ∫ t in Icc T Bw, |siteDefectDensity M T Bw S f t| := by
  have hG := continuous_siteDefectDensity M T Bw S f
  have h1 := integral_siteDefectPos M T Bw S f (φ := fun _ => (1 : ℝ)) continuous_const
  have h2 := integral_siteDefectNeg M T Bw S f hf (φ := fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one] at h1 h2
  rw [h1, h2]
  have hi1 : IntegrableOn (fun t => max (siteDefectDensity M T Bw S f t) 0) (Icc T Bw) :=
    (hG.max continuous_const).integrableOn_Icc
  have hi2 : IntegrableOn (fun t => max (-siteDefectDensity M T Bw S f t) 0) (Icc T Bw) :=
    (hG.neg.max continuous_const).integrableOn_Icc
  have : ∫ t in Icc T Bw, |siteDefectDensity M T Bw S f t| =
      (∫ t in Icc T Bw, max (siteDefectDensity M T Bw S f t) 0) +
        ∫ t in Icc T Bw, max (-siteDefectDensity M T Bw S f t) 0 := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rcases le_total (siteDefectDensity M T Bw S f t) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  rw [this]
  ring

end Repair

section Main

/-- **Repair of the fractional site masses** (`int:hb-integer`, "wide initial cell" and "repair without
introducing forbidden support").  Let `0 < B₀ ≤ x < T < B_w` for the sites `x ∈ S` and `f_x ≥ 0`.  Then
there is `r`, continuous on `(B_w, ∞)`, with
`-∑ f_x Ξ_β(x) + ∫_T^{B_w} Ξ_β G + ∫_{B_w}^∞ Ξ_β r = 0` for every `β > 0` (`Ξ_β = thermalDiff w β`,
`G = siteDefectDensity`) and the Hankel--Sonine bound of `hankel_repair` with total mass
`∑ f_x + ∫_T^{B_w} |G|`. -/
theorem site_defect_repair {w : ℕ} (hw : 1 ≤ w) {B0 T Bw : ℝ} (hB0 : 0 < B0) (hB0T : B0 ≤ T)
    (hT : T < Bw)
    (S : Finset ℝ) (hS : ∀ x ∈ S, B0 ≤ x ∧ x < T) (f : ℝ → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (M : ℕ) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi Bw) ∧
      (∀ {β : ℝ}, 0 < β →
        IntegrableOn (fun t => Real.exp (-2 * π * β * t) * |r t|) (Ioi Bw) ∧
        (-(∑ x ∈ S, f x * thermalDiff w β x) +
          (∫ t in Icc T Bw, thermalDiff w β t * siteDefectDensity M T Bw S f t) +
          (∫ t in Ioi Bw, thermalDiff w β t * r t) = 0)) ∧
      (∀ {t : ℝ}, Bw < t →
        let h := (Bw - B0) / 2
        let m : ℕ := M + 1
        |r t| ≤ 2 * π * ((∑ x ∈ S, f x) + ∫ s in Icc T Bw, |siteDefectDensity M T Bw S f s|) *
          (t / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) *
          (min 1 ((2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0)) ^ m) +
            sonineRepairConst * Real.exp (sonineRepairConst * (Bw + w)) *
              (2 * π * Real.exp 1 * h * Real.sqrt Bw / ((m : ℝ) * Real.sqrt B0)) ^ m)) := by
  have := isFiniteMeasure_siteDefectPos M T Bw S f
  have := isFiniteMeasure_siteDefectNeg M T Bw S f
  obtain ⟨r, hr_cont, hr_cross, hr_bd⟩ := hankel_repair hw hB0 (hB0T.trans_lt hT) M
    (σ := siteDefectPos M T Bw S f) (μ := siteDefectNeg M T Bw S f)
    (siteDefectPos_supp hB0T)
    (siteDefectNeg_supp hB0T (fun x hx => ⟨(hS x hx).1, (hS x hx).2.le.trans hT.le⟩))
    (fun P hP => siteDefect_moment hT hf P hP)
  refine ⟨r, hr_cont, fun {β} hβ => ⟨(hr_cross hβ).1, ?_⟩, fun {t} ht => ?_⟩
  · have hK : Continuous (thermalDiff w β) := by unfold thermalDiff; fun_prop
    have h1 := integral_siteDefect M T Bw S f hf hK
    have h2 := (hr_cross hβ).2
    have h3 : ∫ t in Icc T Bw, thermalDiff w β t * siteDefectDensity M T Bw S f t =
        ∫ t in Icc T Bw, siteDefectDensity M T Bw S f t * thermalDiff w β t :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)
    have h4 : ∑ x ∈ S, f x * thermalDiff w β x = ∑ x ∈ S, f x * thermalDiff w β x := rfl
    rw [h3]
    linarith
  · have := hr_bd ht
    rw [siteDefect_mass hf] at this
    exact this

end Main

/-- info: 'FormalResearch.ModularBootstrap.Integrality.site_defect_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_defect_repair


end FormalResearch.ModularBootstrap.Integrality
