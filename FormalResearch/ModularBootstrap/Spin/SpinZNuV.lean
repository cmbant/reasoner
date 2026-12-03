module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.Defs
public import FormalResearch.ModularBootstrap.Spin.SpinZVirasoroD
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainMeasure

/-!
# SPIN-Z Part A: the Virasoro reference measure `nu_V` (`spinnotes:L2`(1), `spinnotes:L0b`(1))

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(1) and `spinnotes:L0b`(1) ("`nu_V` bound").
In `(t_L, t_R)` spectral coordinates (matching `narainB`, `narainBeff` in `SpinZNarainMeasure` and
`integerSpinCone` in `Spin.Defs`), the Virasoro reference measure on the integer-spin cone is

`nuV a = sum_{J in Z} ((rhoV a E J) dE |_{E > |J|})_*(E -> ((E + J) / 2, (E - J) / 2))`.

Here `E = t_L + t_R`, `J = t_L - t_R`, and `r_u = sqrt(2 t_u)`.

Proved:
* `lintegral_nuV`: `∫⁻ p, f p ∂(nuV a) = ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f ((E + J)/2, (E - J)/2) * ofReal (rhoV a E J)`
  for measurable `f : ℝ × ℝ → ENNReal`.
* `nuV_omega` / `nuV_integerSpinCone`: `nuV a` is carried by `narOmega = integerSpinCone 0`
  (and in fact by `{p | 0 < p.1 ∧ 0 < p.2}`).
* `Da_sq_eq_spinV1`: `Da a (r ^ 2) = spinV1 a r` for `r ≥ 0`.
* `lintegral_nuV_slice_eq`: exact Jacobian change of variables `E = r_R^2 + J` (`J ≥ 0`),
  `r_{L,J} = sqrt(r_R^2 + 2J)`, `dE / sqrt(E^2 - J^2) = 2 dr_R / r_{L,J}`.
* `lintegral_abs_nuV_le`: `D_4`-symmetry reduction of `spinnotes:L0b`(1):
  `∫⁻ p, ofReal |spinEvalT Φ p| ∂(nuV a) ≤ 8 * ∫⁻ rR in Ioi 0, ofReal (spinV1 a rR) * ∑' J : ℕ, ...`.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The map `E ↦ ((E + J)/2, (E - J)/2)` sending energy `E` on spin slice `J` to `(t_L, t_R)`. -/
noncomputable def sliceMap (J : ℤ) (E : ℝ) : ℝ × ℝ :=
  ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)

lemma measurable_sliceMap (J : ℤ) : Measurable (sliceMap J) := by
  unfold sliceMap; fun_prop

lemma measurable_rhoV (a : ℝ) (J : ℤ) : Measurable (fun E : ℝ => rhoV a E J) := by
  unfold rhoV Da D0; fun_prop

/-- The density of `nu_V` on the spin-`J` slice as an `ENNReal`-valued measurable function. -/
noncomputable def nuVDens (a : ℝ) (J : ℤ) (E : ℝ) : ENNReal :=
  ENNReal.ofReal (rhoV a E J)

lemma measurable_nuVDens (a : ℝ) (J : ℤ) : Measurable (nuVDens a J) :=
  ENNReal.measurable_ofReal.comp (measurable_rhoV a J)

/-- The spin-`J` slice measure on `{E > |J|}` with density `rhoV a E J`. -/
noncomputable def nuVSlice (a : ℝ) (J : ℤ) : Measure ℝ :=
  (volume.restrict (Ioi |(J : ℝ)|)).withDensity (nuVDens a J)

/-- The Virasoro reference measure `nu_V` (`spinnotes:L2`(1)) on the `(t_L, t_R)` plane. -/
noncomputable def nuV (a : ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum (fun J : ℤ => (nuVSlice a J).map (sliceMap J))

/-- Explicit slice-integral formula for `nuV a` on nonnegative measurable functions. -/
theorem lintegral_nuV (a : ℝ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p, f p ∂(nuV a) =
      ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) * ENNReal.ofReal (rhoV a E J) := by
  unfold nuV
  rw [lintegral_sum_measure]
  congr 1
  ext J
  rw [lintegral_map hf (measurable_sliceMap J)]
  unfold nuVSlice
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi |(J : ℝ)|))
      (measurable_nuVDens a J) (g := fun E => f (sliceMap J E)) (hf.comp (measurable_sliceMap J))]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun E _ => ?_)
  simp [nuVDens, sliceMap, mul_comm]

lemma sliceMap_mem_narOmega {J : ℤ} {E : ℝ} (hE : |(J : ℝ)| < E) :
    sliceMap J E ∈ narOmega := by
  have h1 := abs_lt.mp hE
  refine ⟨by unfold sliceMap; linarith, by unfold sliceMap; linarith, J, ?_⟩
  unfold sliceMap; ring

lemma narOmega_eq_integerSpinCone_zero : narOmega = integerSpinCone 0 := by
  ext p
  simp only [narOmega, integerSpinCone, liouvilleCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- `nuV a` is carried by the integer-spin cone `narOmega`. -/
theorem nuV_omega (a : ℝ) : nuV a narOmegaᶜ = 0 := by
  unfold nuV
  rw [Measure.sum_apply _ measurableSet_narOmega.compl]
  have hslice : ∀ J : ℤ, ((nuVSlice a J).map (sliceMap J)) narOmegaᶜ = 0 := by
    intro J
    rw [Measure.map_apply (measurable_sliceMap J) measurableSet_narOmega.compl, nuVSlice,
      withDensity_apply _ ((measurable_sliceMap J) measurableSet_narOmega.compl)]
    have hdisj : Disjoint (Ioi |(J : ℝ)|) (sliceMap J ⁻¹' narOmegaᶜ) := by
      rw [Set.disjoint_left]
      intro E hE hnot
      exact hnot (sliceMap_mem_narOmega hE)
    have hzero : (volume.restrict (Ioi |(J : ℝ)|)) (sliceMap J ⁻¹' narOmegaᶜ) = 0 := by
      rw [Measure.restrict_apply ((measurable_sliceMap J) measurableSet_narOmega.compl)]
      have : sliceMap J ⁻¹' narOmegaᶜ ∩ Ioi |(J : ℝ)| = ∅ := hdisj.symm.inter_eq
      rw [this, measure_empty]
    exact setLIntegral_measure_zero _ _ hzero
  simp [hslice]

/-- `nuV a` is carried by `integerSpinCone 0`. -/
theorem nuV_integerSpinCone (a : ℝ) : nuV a (integerSpinCone 0)ᶜ = 0 := by
  rw [← narOmega_eq_integerSpinCone_zero]
  exact nuV_omega a

/-- `D_a(r^2) = V_1(r)` for `r ≥ 0` and `a ≥ 2`. -/
lemma Da_sq_eq_spinV1 {a r : ℝ} (ha : 2 ≤ a) (hr : 0 ≤ r) :
    Da a (r ^ 2) = spinV1 a r := by
  unfold Da spinV1
  have h1 : Real.sqrt (a * r ^ 2) = Real.sqrt a * r := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hr]
  have h2 : Real.sqrt ((a - 2) * r ^ 2) = Real.sqrt (a - 2) * r := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hr]
  rw [h1, h2]
  simp only [mul_assoc]

/-- Pointwise upper bound on `rhoV`: for `a ≥ 2` and `E > |J|`,
`rhoV a E J ≤ 2 / sqrt(E^2 - J^2) * Da a (E + J) * Da a (E - J)`. -/
lemma rhoV_le_Da {a E : ℝ} (_ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    rhoV a E J ≤ 2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * (Da a (E + J) * Da a (E - J)) := by
  have h1 := abs_lt.mp hEJ
  have hr : 0 ≤ 2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by positivity
  have hD0_pos : 0 ≤ D0 (E + J) * D0 (E - J) :=
    mul_nonneg (D0_le (by linarith)).1 (D0_le (by linarith)).1
  unfold rhoV
  nlinarith

/-- Radial left coordinate `r_{L,J}(r_R) = sqrt(r_R^2 + 2J)` on spin slice `J : ℕ`. -/
noncomputable def rLJ (rR : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (rR ^ 2 + 2 * (J : ℝ))

lemma rLJ_pos {rR : ℝ} (hrR : 0 < rR) (J : ℕ) : 0 < rLJ rR J :=
  Real.sqrt_pos.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) J])

lemma rLJ_sq {rR : ℝ} (J : ℕ) : rLJ rR J ^ 2 = rR ^ 2 + 2 * (J : ℝ) :=
  Real.sq_sqrt (by positivity)

lemma rR_le_rLJ {rR : ℝ} (hrR : 0 ≤ rR) (J : ℕ) : rR ≤ rLJ rR J := by
  unfold rLJ
  calc rR = Real.sqrt (rR ^ 2) := (Real.sqrt_sq hrR).symm
    _ ≤ Real.sqrt (rR ^ 2 + 2 * (J : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) J])

/-- Exact Jacobian change of variables on a nonnegative spin slice `J : ℕ`:
setting `E = r_R^2 + J` (`r_R > 0`), `dE = 2 r_R dr_R`. -/
theorem lintegral_Ioi_slice_change (J : ℕ) (g : ℝ → ENNReal) :
    ∫⁻ E in Ioi (J : ℝ), g E =
      ∫⁻ rR in Ioi (0 : ℝ), ENNReal.ofReal (2 * rR) * g (rR ^ 2 + (J : ℝ)) := by
  let φ : ℝ → ℝ := fun rR => rR ^ 2 + (J : ℝ)
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    simp only [mem_Ioi, φ] at hx hy hxy
    nlinarith
  have hφ_deriv : ∀ rR ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * rR) (Ioi (0 : ℝ)) rR := by
    intro rR _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * rR) rR := by
      simpa using hasDerivAt_pow 2 rR
    exact (h1.add_const (J : ℝ)).hasDerivWithinAt
  have himg : φ '' Ioi (0 : ℝ) = Ioi (J : ℝ) := by
    ext E
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨rR, hrR, rfl⟩; nlinarith
    · intro hE
      refine ⟨Real.sqrt (E - (J : ℝ)), Real.sqrt_pos.mpr (by linarith), ?_⟩
      rw [Real.sq_sqrt (by linarith)]; ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj g]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun rR hrR => ?_)
  rw [abs_of_pos (by linarith [mem_Ioi.mp hrR] : 0 < 2 * rR)]

/-- Slice upper bound for `J : ℕ` in `(r_{L,J}, r_R)` coordinates:
for `a ≥ 2` and measurable `f : ℝ × ℝ → ℝ` (in `(r_L, r_R)` coordinates),
the spin-`J` integral against `rhoV a E J dE` is at most
`4 * ∫⁻ rR in Ioi 0, ofReal (V_1(r_R) * (V_1(r_{L,J}) / r_{L,J}) * |f (r_{L,J}, r_R)|)`. -/
theorem lintegral_nuV_slice_nat_le {a : ℝ} (ha : 2 ≤ a) (J : ℕ)
    {Φ : ℝ × ℝ → ℝ} :
    ∫⁻ E in Ioi |((J : ℤ) : ℝ)|,
        ENNReal.ofReal |spinEvalT Φ ((E + (J : ℤ)) / 2, (E - (J : ℤ)) / 2)| *
          ENNReal.ofReal (rhoV a E (J : ℤ)) ≤
      4 * ∫⁻ rR in Ioi (0 : ℝ),
        ENNReal.ofReal (spinV1 a rR) *
          ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) := by
  have habsJ : |((J : ℤ) : ℝ)| = (J : ℝ) := by
    push_cast; exact abs_of_nonneg (Nat.cast_nonneg J)
  rw [habsJ, lintegral_Ioi_slice_change J, ← lintegral_const_mul' (4 : ENNReal) _ (by norm_num)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with rR hrR
  have hrR0 : 0 < rR := hrR
  have hrLJ0 : 0 < rLJ rR J := rLJ_pos hrR0 J
  set E : ℝ := rR ^ 2 + (J : ℝ) with hE_def
  have hEJ : |((J : ℤ) : ℝ)| < E := by
    rw [habsJ, hE_def]; nlinarith
  have hEplus : E + ((J : ℤ) : ℝ) = rLJ rR J ^ 2 := by
    rw [rLJ_sq, hE_def]; push_cast; ring
  have hEminus : E - ((J : ℤ) : ℝ) = rR ^ 2 := by
    rw [hE_def]; push_cast; ring
  have hsqrt_prod : Real.sqrt (E ^ 2 - ((J : ℤ) : ℝ) ^ 2) = rLJ rR J * rR := by
    have hfac : E ^ 2 - ((J : ℤ) : ℝ) ^ 2 = rLJ rR J ^ 2 * rR ^ 2 := by
      have : E ^ 2 - ((J : ℤ) : ℝ) ^ 2 = (E + ((J : ℤ) : ℝ)) * (E - ((J : ℤ) : ℝ)) := by ring
      rw [this, hEplus, hEminus]
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrLJ0.le, Real.sqrt_sq hrR0.le]
  have hEval : spinEvalT Φ ((E + ((J : ℤ) : ℝ)) / 2, (E - ((J : ℤ) : ℝ)) / 2) =
      Φ (rLJ rR J, rR) := by
    unfold spinEvalT
    have h1 : 2 * ((E + ((J : ℤ) : ℝ)) / 2) = rLJ rR J ^ 2 := by
      rw [mul_div_cancel₀ _ two_ne_zero, hEplus]
    have h2 : 2 * ((E - ((J : ℤ) : ℝ)) / 2) = rR ^ 2 := by
      rw [mul_div_cancel₀ _ two_ne_zero, hEminus]
    rw [h1, h2, Real.sqrt_sq hrLJ0.le, Real.sqrt_sq hrR0.le]
  have hrho_le : rhoV a E (J : ℤ) ≤
      2 / (rLJ rR J * rR) * (spinV1 a (rLJ rR J) * spinV1 a rR) := by
    have h1 := rhoV_le_Da ha hEJ
    rw [hsqrt_prod, hEplus, hEminus, Da_sq_eq_spinV1 ha hrLJ0.le,
      Da_sq_eq_spinV1 ha hrR0.le] at h1
    exact h1
  have hV1R : 0 ≤ spinV1 a rR := spinV1_nonneg ha rR
  have hV1L : 0 ≤ spinV1 a (rLJ rR J) := spinV1_nonneg ha (rLJ rR J)
  have hrho_nn : 0 ≤ rhoV a E (J : ℤ) := (rhoV_pos ha hEJ).le
  rw [hEval]
  have h4eq : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
  rw [h4eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbound : 2 * rR * (|Φ (rLJ rR J, rR)| * rhoV a E (J : ℤ)) ≤
      2 * rR * (|Φ (rLJ rR J, rR)| * (2 / (rLJ rR J * rR) * (spinV1 a (rLJ rR J) * spinV1 a rR))) := by
    gcongr
  refine hbound.trans_eq ?_
  field_simp [hrR0.ne', hrLJ0.ne']
  ring

lemma rhoV_neg (a E : ℝ) (J : ℤ) : rhoV a E (-J) = rhoV a E J := by
  unfold rhoV
  have h1 : E + ((-J : ℤ) : ℝ) = E - (J : ℝ) := by push_cast; ring
  have h2 : E - ((-J : ℤ) : ℝ) = E + (J : ℝ) := by push_cast; ring
  have h3 : ((-J : ℤ) : ℝ) ^ 2 = (J : ℝ) ^ 2 := by push_cast; ring
  rw [h1, h2, h3]
  ring

lemma ennreal_tsum_zero_add (f : ℕ → ENNReal) : (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  have h1 : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), f n = f 0 + ∑ n ∈ Finset.range N, f (n + 1) :=
    fun N => by rw [Finset.sum_range_succ', add_comm]
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => ?_)
  · cases N with
    | zero => simp
    | succ N => rw [h1 N]; exact le_iSup (fun k => f 0 + ∑ n ∈ Finset.range k, f (n + 1)) N
  · rw [← h1 N]; exact le_iSup (fun k => ∑ n ∈ Finset.range k, f n) (N + 1)

lemma ennreal_tsum_int_le_two_mul_nat (g : ℤ → ENNReal) (hg : ∀ J : ℤ, g (-J) = g J) :
    (∑' J : ℤ, g J) ≤ 2 * ∑' J : ℕ, g (J : ℤ) := by
  have hsplit : (∑' J : ℤ, g J) = (∑' n : ℕ, g ((n : ℤ) + 1)) +
      (g 0 + ∑' n : ℕ, g (-1 + -(n : ℤ))) := by
    have h1 := tsum_of_add_one_of_neg_add_one (f := g)
      CompleteLattice.summable CompleteLattice.summable
    simpa [add_comm, add_left_comm, add_assoc] using h1
  have hneg_eq : (∑' n : ℕ, g (-1 + -(n : ℤ))) = ∑' n : ℕ, g ((n : ℤ) + 1) := by
    congr 1; ext n
    have : (-1 + -(n : ℤ)) = -((n : ℤ) + 1) := by ring
    rw [this, hg]
  have hnat : (∑' J : ℕ, g (J : ℤ)) = g 0 + ∑' n : ℕ, g ((n : ℤ) + 1) := by
    simpa [Nat.cast_add] using ennreal_tsum_zero_add (fun J : ℕ => g (J : ℤ))
  rw [hsplit, hneg_eq, hnat, two_mul]
  exact add_le_add (le_add_self (a := ∑' n : ℕ, g ((n : ℤ) + 1)) (b := g 0)) le_rfl

/-- **`D_4`-symmetry reduction of `spinnotes:L0b`(1)**:
for `a ≥ 2` and `D_4`-invariant measurable `Φ : ℝ × ℝ → ℝ`,
`∫⁻ p, ofReal |spinEvalT Φ p| ∂(nuV a) ≤ 8 * ∫⁻ rR in Ioi 0, ofReal (V_1(r_R)) * ∑' J : ℕ, ofReal (V_1(r_{L,J}) / r_{L,J} * |Φ (r_{L,J}, r_R)|)`. -/
theorem lintegral_abs_nuV_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_d4 : IsD4Invariant Φ) :
    ∫⁻ p, ENNReal.ofReal |spinEvalT Φ p| ∂(nuV a) ≤
      8 * ∫⁻ rR in Ioi (0 : ℝ),
        ENNReal.ofReal (spinV1 a rR) *
          ∑' J : ℕ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) := by
  have hEval_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |spinEvalT Φ p|) := by
    refine ENNReal.measurable_ofReal.comp (measurable_abs.comp ?_)
    unfold spinEvalT
    exact hΦ_meas.comp ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_fst)).prodMk
      (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)))
  rw [lintegral_nuV a hEval_meas]
  set g : ℤ → ENNReal := fun J =>
    ∫⁻ E in Ioi |(J : ℝ)|,
      ENNReal.ofReal |spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)| *
        ENNReal.ofReal (rhoV a E J) with hg_def
  have hg_neg : ∀ J : ℤ, g (-J) = g J := by
    intro J
    dsimp only [g]
    have habs : |((-J : ℤ) : ℝ)| = |(J : ℝ)| := by push_cast; rw [abs_neg]
    rw [habs]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun E _ => ?_)
    rw [rhoV_neg]
    congr 2
    unfold spinEvalT
    have h1 : (E + ((-J : ℤ) : ℝ)) / 2 = (E - (J : ℝ)) / 2 := by push_cast; ring
    have h2 : (E - ((-J : ℤ) : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by push_cast; ring
    rw [h1, h2, hΦ_d4.2.2]
  have hsum_Z_le : (∑' J : ℤ, g J) ≤ 2 * ∑' J : ℕ, g (J : ℤ) :=
    ennreal_tsum_int_le_two_mul_nat g hg_neg
  have hterm_meas : ∀ J : ℕ, Measurable (fun rR : ℝ =>
      ENNReal.ofReal (spinV1 a rR) *
        ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|)) := by
    intro J
    have hV1 : Measurable (spinV1 a) := by unfold spinV1; fun_prop
    have hrLJ : Measurable (fun rR : ℝ => rLJ rR J) := by unfold rLJ; fun_prop
    refine (ENNReal.measurable_ofReal.comp hV1).mul (ENNReal.measurable_ofReal.comp ?_)
    exact ((hV1.comp hrLJ).div hrLJ).mul (measurable_abs.comp (hΦ_meas.comp (hrLJ.prodMk measurable_id)))
  calc (∑' J : ℤ, g J)
      ≤ 2 * ∑' J : ℕ, g (J : ℤ) := hsum_Z_le
    _ ≤ 2 * ∑' J : ℕ, (4 * ∫⁻ rR in Ioi (0 : ℝ),
          ENNReal.ofReal (spinV1 a rR) *
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|)) := by
        gcongr with J
        simpa [hg_def] using lintegral_nuV_slice_nat_le (Φ := Φ) ha J
    _ = 8 * ∑' J : ℕ, ∫⁻ rR in Ioi (0 : ℝ),
          ENNReal.ofReal (spinV1 a rR) *
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc]
        norm_num
    _ = 8 * ∫⁻ rR in Ioi (0 : ℝ),
          ∑' J : ℕ, ENNReal.ofReal (spinV1 a rR) *
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) := by
        rw [lintegral_tsum (fun J => (hterm_meas J).aemeasurable)]
    _ = 8 * ∫⁻ rR in Ioi (0 : ℝ),
          ENNReal.ofReal (spinV1 a rR) *
            ∑' J : ℕ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi (fun rR _ => ?_)
        rw [ENNReal.tsum_mul_left]

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_nuV

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuV_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.nuV_omega

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_abs_nuV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_abs_nuV_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
