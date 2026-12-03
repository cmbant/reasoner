module

public import FormalResearch.ModularBootstrap.Integrality.Kernel.PoincareIdent
public import FormalResearch.ModularBootstrap.Integrality.Lattice.RowAtom
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Weighted band space and finite reference measure `λ_B` (`int:lat-repair`)

Formalisation of the weighted band reference measure `λ_B = (E / B) dω_J` on the open band
`|J| < E ≤ B` (`J ∈ ℤ`) from Lemma INT-5C (`int:lat-repair`) in
`CFT/modular_bootstrap/paper/integrality_lattice.tex` (lines 162–168), using the regular
`t = √(E² - J²)` coordinate designed in `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`
("Smaller Lean target: bounded densities on a finite band measure").

In the coordinate `t = √(E² - J²) ∈ (0, √(B² - J²)]` (with inverse `E = √(t² + J²)`),
`dω_J(E) = dE / √(E² - J²) = dt / E`, so `λ_{B,J} = (E / B) dω_J = dt / B` has no singularity
at `E ↓ 0` even on the scalar row `J = 0`. Each active row `|J| < B` has mass
`√(B² - J²) / B ≤ 1`, and there are at most `2 B + 1` active rows, giving the finite band
measure `λ_B` on `ℤ × ℝ` with total mass `λ_B(univ) ≤ 2 B + 1`.
-/

@[expose] public section

open Real MeasureTheory Set Finset Filter
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.BandInverse

open FormalResearch.ModularBootstrap.Integrality.Kernel
open FormalResearch.ModularBootstrap.Integrality.Lattice

/-! ## Section 1: Active band rows `|J| < B` and `t ↔ E` coordinate maps -/

/-- The finite set of integer spin rows `|J| < B` intersecting the open band `|J| < E ≤ B`. -/
noncomputable def bandRows (B : ℝ) : Finset ℤ := by
  classical
  let N : ℕ := Nat.floor (max 0 B)
  exact (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun J => |(J : ℝ)| < B)

lemma mem_bandRows_iff {B : ℝ} {J : ℤ} : J ∈ bandRows B ↔ |(J : ℝ)| < B := by
  classical
  unfold bandRows
  simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hlt
  have hB_pos : 0 < B := lt_of_le_of_lt (abs_nonneg _) hlt
  have hmax : max 0 B = B := max_eq_right hB_pos.le
  set N : ℕ := Nat.floor (max 0 B)
  have hltN : |(J : ℝ)| < (N : ℝ) + 1 := hlt.trans (by rw [← hmax]; exact Nat.lt_floor_add_one _)
  have hnat_lt : (J.natAbs : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    have hna : (J.natAbs : ℝ) = |(J : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    simpa [Nat.cast_add, Nat.cast_one, hna] using hltN
  have hnat_le : J.natAbs ≤ N := Nat.lt_succ_iff.mp (by exact_mod_cast hnat_lt)
  have hJ_abs : |J| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat_le
  exact abs_le.mp hJ_abs

/-- Cardinality bound on the active band rows: `#{J ∈ ℤ : |J| < B} ≤ 2 B + 1` for `B ≥ 0`
(Lemma INT-5C, `int:lat-repair`, line 168). -/
theorem card_bandRows_le {B : ℝ} (hB : 0 ≤ B) : ((bandRows B).card : ℝ) ≤ 2 * B + 1 := by
  classical
  set N : ℕ := Nat.floor (max 0 B)
  have hsub : bandRows B ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    unfold bandRows
    exact Finset.filter_subset _ _
  have hcard_le : (bandRows B).card ≤ (Finset.Icc (-(N : ℤ)) (N : ℤ)).card :=
    Finset.card_le_card hsub
  have hcard_Icc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  have hN_le : (N : ℝ) ≤ B := by
    have hmax : max 0 B = B := max_eq_right hB
    simpa [N, hmax] using Nat.floor_le hB
  have hcast : ((bandRows B).card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    have : (bandRows B).card ≤ 2 * N + 1 := hcard_le.trans_eq hcard_Icc
    exact_mod_cast this
  linarith

/-- Upper endpoint `t_max(B, J) = √(B² - J²)` of the `t`-interval on row `J`. -/
noncomputable def bandTMax (B : ℝ) (J : ℤ) : ℝ :=
  Real.sqrt (B ^ 2 - (J : ℝ) ^ 2)

lemma bandTMax_nonneg (B : ℝ) (J : ℤ) : 0 ≤ bandTMax B J :=
  Real.sqrt_nonneg _

lemma bandTMax_pos {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) : 0 < bandTMax B J := by
  unfold bandTMax
  refine Real.sqrt_pos.mpr ?_
  have hsq : (J : ℝ) ^ 2 < B ^ 2 := by
    rw [← sq_abs (J : ℝ)]
    exact sq_lt_sq' (by linarith [abs_nonneg (J : ℝ)]) hJ
  linarith

lemma bandTMax_le {B : ℝ} (hB : 0 ≤ B) (J : ℤ) : bandTMax B J ≤ B := by
  unfold bandTMax
  calc Real.sqrt (B ^ 2 - (J : ℝ) ^ 2)
      ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (J : ℝ)])
    _ = B := Real.sqrt_sq hB

/-- Energy `E = √(t² + J²)` as a function of `t = √(E² - J²)` on spin row `J`. -/
noncomputable def energyOfT (J : ℤ) (t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + (J : ℝ) ^ 2)

/-- Regular coordinate `t = √(E² - J²)` as a function of energy `E` on spin row `J`. -/
noncomputable def tOfEnergy (J : ℤ) (E : ℝ) : ℝ :=
  Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)

lemma continuous_energyOfT (J : ℤ) : Continuous (energyOfT J) := by
  unfold energyOfT; fun_prop

lemma measurable_energyOfT (J : ℤ) : Measurable (energyOfT J) :=
  (continuous_energyOfT J).measurable

lemma continuous_tOfEnergy (J : ℤ) : Continuous (tOfEnergy J) := by
  unfold tOfEnergy; fun_prop

lemma measurable_tOfEnergy (J : ℤ) : Measurable (tOfEnergy J) :=
  (continuous_tOfEnergy J).measurable

lemma energyOfT_nonneg (J : ℤ) (t : ℝ) : 0 ≤ energyOfT J t :=
  Real.sqrt_nonneg _

lemma energyOfT_sq (J : ℤ) (t : ℝ) : (energyOfT J t) ^ 2 = t ^ 2 + (J : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma tOfEnergy_energyOfT {J : ℤ} {t : ℝ} (ht : 0 ≤ t) :
    tOfEnergy J (energyOfT J t) = t := by
  unfold tOfEnergy
  rw [energyOfT_sq]
  simp [Real.sqrt_sq ht]

lemma energyOfT_tOfEnergy {J : ℤ} {E : ℝ} (hE : |(J : ℝ)| ≤ E) :
    energyOfT J (tOfEnergy J E) = E := by
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hE
  have hdiff_nn : 0 ≤ E ^ 2 - (J : ℝ) ^ 2 := by
    have hsq : (J : ℝ) ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs (J : ℝ)]
      exact sq_le_sq' (by linarith [abs_nonneg (J : ℝ)]) hE
    linarith
  unfold energyOfT tOfEnergy
  rw [Real.sq_sqrt hdiff_nn]
  simp [Real.sqrt_sq hE_nn]

lemma energyOfT_pos_of_pos {J : ℤ} {t : ℝ} (ht : 0 < t) : 0 < energyOfT J t := by
  unfold energyOfT
  exact Real.sqrt_pos.mpr (by positivity)

lemma abs_lt_energyOfT_of_pos {J : ℤ} {t : ℝ} (ht : 0 < t) : |(J : ℝ)| < energyOfT J t := by
  unfold energyOfT
  calc |(J : ℝ)| = Real.sqrt ((J : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ < Real.sqrt (t ^ 2 + (J : ℝ) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

lemma energyOfT_le_of_le_bandTMax {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (htB : t ≤ bandTMax B J) : energyOfT J t ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hJ
  have hdiff : 0 ≤ B ^ 2 - (J : ℝ) ^ 2 := by
    have hsq : (J : ℝ) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (J : ℝ)]
      exact sq_le_sq' (by linarith [abs_nonneg (J : ℝ)]) hJ
    linarith
  have hsq_t : t ^ 2 ≤ B ^ 2 - (J : ℝ) ^ 2 := by
    calc t ^ 2 ≤ (bandTMax B J) ^ 2 := sq_le_sq' (by linarith [bandTMax_nonneg B J]) htB
      _ = B ^ 2 - (J : ℝ) ^ 2 := Real.sq_sqrt hdiff
  unfold energyOfT
  calc Real.sqrt (t ^ 2 + (J : ℝ) ^ 2)
      ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = B := Real.sqrt_sq hB

lemma energyOfT_mem_Ioc_iff {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) {t : ℝ} (ht : 0 ≤ t) :
    energyOfT J t ∈ Ioc |(J : ℝ)| B ↔ t ∈ Ioc 0 (bandTMax B J) := by
  simp only [Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hle
      have ht0 : t = 0 := le_antisymm (le_of_not_gt hle) ht
      rw [ht0, energyOfT] at h1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.sqrt_sq_eq_abs] at h1
      exact lt_irrefl _ h1
    · have hsq : t ^ 2 + (J : ℝ) ^ 2 ≤ B ^ 2 := by
        rw [← energyOfT_sq J t]
        exact sq_le_sq' (by linarith [energyOfT_nonneg J t, abs_nonneg (J : ℝ)]) h2
      unfold bandTMax
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht).symm
        _ ≤ Real.sqrt (B ^ 2 - (J : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  · rintro ⟨h1, h2⟩
    exact ⟨abs_lt_energyOfT_of_pos h1, energyOfT_le_of_le_bandTMax hJ.le ht h2⟩

lemma tOfEnergy_mem_Ioc_iff {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) {E : ℝ} (hE : |(J : ℝ)| ≤ E) :
    tOfEnergy J E ∈ Ioc 0 (bandTMax B J) ↔ E ∈ Ioc |(J : ℝ)| B := by
  have ht0 : 0 ≤ tOfEnergy J E := Real.sqrt_nonneg _
  rw [← energyOfT_mem_Ioc_iff hJ ht0, energyOfT_tOfEnergy hE]

lemma image_energyOfT_Ioc {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) :
    energyOfT J '' Ioc 0 (bandTMax B J) = Ioc |(J : ℝ)| B := by
  ext E
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (energyOfT_mem_Ioc_iff hJ ht.1.le).mpr ht
  · intro hE
    refine ⟨tOfEnergy J E, (tOfEnergy_mem_Ioc_iff hJ hE.1.le).mpr hE, energyOfT_tOfEnergy hE.1.le⟩

lemma hasDerivAt_energyOfT {J : ℤ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (energyOfT J) (t / energyOfT J t) t := by
  have hpos : 0 < t ^ 2 + (J : ℝ) ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + (J : ℝ) ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const ((J : ℝ) ^ 2)
  have h2 := h1.sqrt hpos.ne'
  have hne : Real.sqrt (t ^ 2 + (J : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq : t / energyOfT J t = 2 * t / (2 * Real.sqrt (t ^ 2 + (J : ℝ) ^ 2)) := by
    unfold energyOfT
    field_simp [hne]
  rw [heq]
  exact h2

lemma injOn_energyOfT (J : ℤ) : Set.InjOn (energyOfT J) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h
  have h1 := tOfEnergy_energyOfT (J := J) (le_of_lt ht₁)
  have h2 := tOfEnergy_energyOfT (J := J) (le_of_lt ht₂)
  rw [← h1, ← h2, h]

/-! ## Section 2: The band set `bandSet B` and slice measurability on `ℤ × ℝ` -/

/-- The band domain `{(J, t) ∈ ℤ × ℝ : |J| < B, 0 < t ≤ √(B² - J²)}` in regular coordinates. -/
def bandSet (B : ℝ) : Set (ℤ × ℝ) :=
  {p : ℤ × ℝ | |(p.1 : ℝ)| < B ∧ 0 < p.2 ∧ p.2 ≤ bandTMax B p.1}

lemma measurableSet_bandSet (B : ℝ) : MeasurableSet (bandSet B) := by
  have hrew : bandSet B = ⋃ J ∈ bandRows B, ({J} : Set ℤ) ×ˢ Ioc 0 (bandTMax B J) := by
    ext ⟨J, t⟩
    simp only [bandSet, Set.mem_ofPred_eq, mem_iUnion, mem_bandRows_iff, mem_prod, mem_singleton_iff,
      Set.mem_Ioc, exists_prop]
    constructor
    · rintro ⟨hJ, ht1, ht2⟩
      exact ⟨J, hJ, rfl, ht1, ht2⟩
    · rintro ⟨J', hJ', rfl, ht1, ht2⟩
      exact ⟨hJ', ht1, ht2⟩
  rw [hrew]
  exact Finset.measurableSet_biUnion _ fun J _ =>
    (MeasurableSet.singleton J).prod measurableSet_Ioc

/-- Measurability on `ℤ × ℝ` is equivalent to measurability of every `J`-slice `t ↦ f (J, t)`. -/
lemma measurable_prod_int_iff {f : ℤ × ℝ → ℝ} :
    Measurable f ↔ ∀ J : ℤ, Measurable (fun t : ℝ => f (J, t)) := by
  constructor
  · intro hf J
    exact hf.comp (measurable_const.prodMk measurable_id)
  · intro hJ s hs
    have hpre : f ⁻¹' s = ⋃ J : ℤ, ({J} : Set ℤ) ×ˢ ((fun t => f (J, t)) ⁻¹' s) := by
      ext ⟨J, t⟩
      simp only [Set.mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
      constructor
      · intro h; exact ⟨J, rfl, h⟩
      · rintro ⟨J', rfl, h⟩; exact h
    rw [hpre]
    exact MeasurableSet.iUnion fun J => (MeasurableSet.singleton J).prod (hJ J hs)

/-! ## Section 3: Row measures `λ_{B,J}` in `t`- and `E`-coordinates -/

/-- The weighted row measure `dt / B` on `t ∈ (0, √(B² - J²)]` (regular coordinate form of
`λ_{B,J} = (E / B) dω_J`; `INT6_LEAN_PATH.md`). -/
noncomputable def bandRowMeasureT (B : ℝ) (J : ℤ) : Measure ℝ :=
  ENNReal.ofReal B⁻¹ • volume.restrict (Ioc 0 (bandTMax B J))

instance isFiniteMeasure_bandRowMeasureT (B : ℝ) (J : ℤ) :
    IsFiniteMeasure (bandRowMeasureT B J) := by
  constructor
  simp only [bandRowMeasureT, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma bandRowMeasureT_real_univ {B : ℝ} (hB : 0 < B) (J : ℤ) :
    (bandRowMeasureT B J).real Set.univ = bandTMax B J / B := by
  simp only [bandRowMeasureT, Measure.real, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hB.le), ENNReal.toReal_ofReal (bandTMax_nonneg B J)]
  ring

lemma bandRowMeasureT_real_univ_le_one {B : ℝ} (hB : 0 < B) (J : ℤ) :
    (bandRowMeasureT B J).real Set.univ ≤ 1 := by
  rw [bandRowMeasureT_real_univ hB, div_le_one hB]
  exact bandTMax_le hB.le J

lemma ae_bandRowMeasureT (B : ℝ) (J : ℤ) :
    ∀ᵐ t ∂(bandRowMeasureT B J), 0 < t ∧ t ≤ bandTMax B J := by
  unfold bandRowMeasureT
  rw [ae_iff, smul_apply, smul_eq_mul]
  have h0 : (volume.restrict (Ioc 0 (bandTMax B J))) {t | ¬(0 < t ∧ t ≤ bandTMax B J)} = 0 :=
    ae_iff.mp (ae_restrict_mem measurableSet_Ioc)
  rw [h0, mul_zero]

/-- The weighted row measure `λ_{B,J}` in energy `E`-coordinates, defined as the pushforward of
`bandRowMeasureT B J` under `t ↦ √(t² + J²)`. -/
noncomputable def bandRowMeasureE (B : ℝ) (J : ℤ) : Measure ℝ :=
  (bandRowMeasureT B J).map (energyOfT J)

instance isFiniteMeasure_bandRowMeasureE (B : ℝ) (J : ℤ) :
    IsFiniteMeasure (bandRowMeasureE B J) := by
  constructor
  rw [bandRowMeasureE, Measure.map_apply (measurable_energyOfT J) MeasurableSet.univ, preimage_univ]
  exact measure_lt_top _ _

lemma bandRowMeasureE_real_univ {B : ℝ} (hB : 0 < B) (J : ℤ) :
    (bandRowMeasureE B J).real Set.univ = bandTMax B J / B := by
  rw [bandRowMeasureE, Measure.real, Measure.map_apply (measurable_energyOfT J) MeasurableSet.univ,
    preimage_univ]
  exact bandRowMeasureT_real_univ hB J

lemma ae_bandRowMeasureE {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) :
    ∀ᵐ E ∂(bandRowMeasureE B J), |(J : ℝ)| < E ∧ E ≤ B := by
  unfold bandRowMeasureE
  rw [ae_map_iff (measurable_energyOfT J).aemeasurable (measurableSet_Ioc (a := |(J : ℝ)|) (b := B))]
  filter_upwards [ae_bandRowMeasureT B J] with t ht
  exact (energyOfT_mem_Ioc_iff hJ ht.1.le).mpr ht

lemma ae_bandRowMeasureE_le_two_mul {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) :
    ∀ᵐ E ∂(bandRowMeasureE B J), |(J : ℝ)| ≤ E ∧ E ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hJ.le
  filter_upwards [ae_bandRowMeasureE hJ] with E hE
  exact ⟨hE.1.le, by linarith [hE.2]⟩

lemma ae_bandRowMeasureE_scaled {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) :
    ∀ᵐ E ∂(bandRowMeasureE B J), |E / B - 1| ≤ 1 := by
  have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) hJ
  filter_upwards [ae_bandRowMeasureE hJ] with E hE
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE.1.le
  rw [abs_le]
  have h1 : 0 ≤ E / B := div_nonneg hE0 hB.le
  have h2 : E / B ≤ 1 := (div_le_one hB).mpr hE.2
  constructor <;> linarith

/-- **Exact identification of `λ_{B,J}` with `(E / B) dω_J` on `(|J|, B]`**
(Lemma INT-5C, `int:lat-repair`, lines 162–168; `INT6_LEAN_PATH.md`).
Holds for every active row `|J| < B`, including the scalar row `J = 0`. -/
theorem bandRowMeasureE_eq_weighted_omegaMeasure {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B) :
    bandRowMeasureE B J =
      ((omegaMeasure J).restrict (Ioc |(J : ℝ)| B)).withDensity
        (fun E => ENNReal.ofReal (E / B)) := by
  have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) hJ
  ext A hA
  rw [bandRowMeasureE, Measure.map_apply (measurable_energyOfT J) hA,
    withDensity_apply _ hA, Measure.restrict_restrict hA,
    omegaMeasure, restrict_withDensity (hA.inter measurableSet_Ioc),
    Measure.restrict_restrict (hA.inter measurableSet_Ioc)]
  have hinter : (A ∩ Ioc |(J : ℝ)| B) ∩ Ioi |(J : ℝ)| = A ∩ Ioc |(J : ℝ)| B :=
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans Ioc_subset_Ioi_self)
  rw [hinter]
  have hdens1 : Measurable (fun E : ℝ => ENNReal.ofReal (Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹) := by
    fun_prop
  have hdens2 : Measurable (fun E : ℝ => ENNReal.ofReal (E / B)) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens1 hdens2]
  -- Change variable `E = energyOfT J t` on `s = Ioc 0 (bandTMax B J) ∩ energyOfT J ⁻¹' A`.
  let s : Set ℝ := Ioc 0 (bandTMax B J) ∩ energyOfT J ⁻¹' A
  have hs_meas : MeasurableSet s :=
    measurableSet_Ioc.inter (measurable_energyOfT J hA)
  have himg : energyOfT J '' s = A ∩ Ioc |(J : ℝ)| B := by
    ext E
    simp only [s, mem_image, mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨t, ⟨ht, htA⟩, rfl⟩
      exact ⟨htA, (energyOfT_mem_Ioc_iff hJ ht.1.le).mpr ht⟩
    · rintro ⟨hEA, hEIoc⟩
      refine ⟨tOfEnergy J E, ⟨(tOfEnergy_mem_Ioc_iff hJ hEIoc.1.le).mpr hEIoc, ?_⟩,
        energyOfT_tOfEnergy hEIoc.1.le⟩
      simpa only [energyOfT_tOfEnergy hEIoc.1.le] using hEA
  rw [← himg]
  have hderiv : ∀ t ∈ s, HasDerivWithinAt (energyOfT J) (t / energyOfT J t) s t :=
    fun t ht => (hasDerivAt_energyOfT ht.1.1).hasDerivWithinAt
  have hinj : Set.InjOn (energyOfT J) s :=
    (injOn_energyOfT J).mono (Set.inter_subset_left.trans Ioc_subset_Ioi_self)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hs_meas hderiv hinj]
  simp only [Pi.mul_apply]
  have hconst :
      ∫⁻ t in s, ENNReal.ofReal |t / energyOfT J t| *
        (ENNReal.ofReal (Real.sqrt (energyOfT J t ^ 2 - (J : ℝ) ^ 2))⁻¹ *
          ENNReal.ofReal (energyOfT J t / B)) =
      ∫⁻ _t in s, ENNReal.ofReal B⁻¹ := by
    refine setLIntegral_congr_fun hs_meas fun t ht => ?_
    have ht_pos : 0 < t := ht.1.1
    have hE_pos : 0 < energyOfT J t := energyOfT_pos_of_pos ht_pos
    have hsqrt : Real.sqrt (energyOfT J t ^ 2 - (J : ℝ) ^ 2) = t :=
      tOfEnergy_energyOfT ht_pos.le
    rw [hsqrt, abs_of_pos (div_pos ht_pos hE_pos),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le),
      ← ENNReal.ofReal_mul (div_pos ht_pos hE_pos).le]
    congr 1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hE_ne : energyOfT J t ≠ 0 := hE_pos.ne'
    have hB_ne : B ≠ 0 := hB.ne'
    field_simp [ht_ne, hE_ne, hB_ne]
  rw [hconst, setLIntegral_const]
  simp only [bandRowMeasureT, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_energyOfT J hA), s, Set.inter_comm]

/-- Compatibility note: `omegaMeasure` (`Kernel.PoincareIdent`) and `omegaRowMeasure`
(`Lattice.RowAtom`) are definitionally identical. -/
lemma omegaMeasure_eq_omegaRowMeasure (J : ℤ) : omegaMeasure J = omegaRowMeasure J := rfl

lemma integral_bandRowMeasureE_eq_bandRowMeasureT (B : ℝ) (J : ℤ) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ E, g E ∂(bandRowMeasureE B J) = ∫ t, g (energyOfT J t) ∂(bandRowMeasureT B J) :=
  integral_map (measurable_energyOfT J).aemeasurable hg.aestronglyMeasurable

lemma integrable_bandRowMeasureE_iff (B : ℝ) (J : ℤ) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (bandRowMeasureE B J) ↔
      Integrable (fun t => g (energyOfT J t)) (bandRowMeasureT B J) :=
  integrable_map_measure hg.aestronglyMeasurable (measurable_energyOfT J).aemeasurable

/-- Evaluating an integral against `bandRowMeasureE B J` directly as a Lebesgue integral
`∫ E in (|J|, B], (E / B) * g E / √(E² - J²) dE`. -/
theorem integral_bandRowMeasureE_eq_setIntegral {B : ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B)
    (g : ℝ → ℝ) :
    ∫ E, g E ∂(bandRowMeasureE B J) =
      ∫ E in Ioc |(J : ℝ)| B, (E / B) * g E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) hJ
  rw [bandRowMeasureE_eq_weighted_omegaMeasure hJ]
  have hdens : Measurable (fun E : ℝ => ENNReal.ofReal (E / B)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_indicator measurableSet_Ioc, integral_omegaMeasure_real]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1; ext E
  by_cases hE : E ∈ Ioc |(J : ℝ)| B
  · have hE_gt : E ∈ Ioi |(J : ℝ)| := Ioc_subset_Ioi_self hE
    have hE_nn : 0 ≤ E := (abs_nonneg _).trans hE.1.le
    simp only [Set.indicator_of_mem hE, Set.indicator_of_mem hE_gt, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg hE_nn hB.le)]
  · by_cases hE_gt : E ∈ Ioi |(J : ℝ)|
    · simp [Set.indicator_of_notMem hE, Set.indicator_of_mem hE_gt]
    · simp [Set.indicator_of_notMem hE, Set.indicator_of_notMem hE_gt]

/-! ## Section 4: The finite weighted band measure `λ_B` on `ℤ × ℝ` -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_measure_iff {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ) :
    Integrable f (∑ i ∈ s, μ i) ↔ ∀ i ∈ s, Integrable f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integrable_add_measure, ih]
    simp [Finset.mem_insert]

private lemma integral_finset_sum_measure_eq {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable f (∑ i ∈ s, μ i) :=
      (integrable_finset_sum_measure_iff s μ f).mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, integral_add_measure hfa hfs,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- The weighted reference measure `λ_B = ∑_{|J| < B} (dt / B) on (0, √(B² - J²)]`
on `ℤ × ℝ` (Lemma INT-5C, `int:lat-repair`, line 168; `INT6_LEAN_PATH.md`). -/
noncomputable def bandMeasure (B : ℝ) : Measure (ℤ × ℝ) :=
  ∑ J ∈ bandRows B, (bandRowMeasureT B J).map (Prod.mk J)

instance isFiniteMeasure_bandMeasure (B : ℝ) : IsFiniteMeasure (bandMeasure B) := by
  constructor
  rw [bandMeasure, finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun J _ => ?_
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
  exact measure_lt_top _ _

/-- Exact formula for the total mass of `λ_B`: `λ_B(univ) = ∑_{|J| < B} √(B² - J²) / B`. -/
theorem bandMeasure_real_univ {B : ℝ} (hB : 0 < B) :
    (bandMeasure B).real Set.univ = ∑ J ∈ bandRows B, bandTMax B J / B := by
  rw [bandMeasure, Measure.real, finset_sum_measure_apply,
    ENNReal.toReal_sum (fun J _ => by
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
      exact measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
  exact bandRowMeasureT_real_univ hB J

/-- **Total-mass bound for `λ_B`** (Lemma INT-5C, `int:lat-repair`, line 168;
`INT6_LEAN_PATH.md`): for `B > 0`, `λ_B(univ) ≤ 2 B + 1`. -/
theorem bandMeasure_real_univ_le {B : ℝ} (hB : 0 < B) :
    (bandMeasure B).real Set.univ ≤ 2 * B + 1 := by
  rw [bandMeasure_real_univ hB]
  calc ∑ J ∈ bandRows B, bandTMax B J / B
      ≤ ∑ _J ∈ bandRows B, (1 : ℝ) := by
        refine Finset.sum_le_sum fun J _ => ?_
        rw [div_le_one hB]
        exact bandTMax_le hB.le J
    _ = ((bandRows B).card : ℝ) := by simp
    _ ≤ 2 * B + 1 := card_bandRows_le hB.le

lemma ae_bandMeasure (B : ℝ) : ∀ᵐ x ∂(bandMeasure B), x ∈ bandSet B := by
  rw [ae_iff, bandMeasure, finset_sum_measure_apply, Finset.sum_eq_zero_iff]
  intro J hJ
  have hmeas : MeasurableSet {a : ℤ × ℝ | a ∉ bandSet B} := (measurableSet_bandSet B).compl
  rw [Measure.map_apply measurable_prodMk_left hmeas]
  have hsub : Prod.mk J ⁻¹' {a : ℤ × ℝ | a ∉ bandSet B} ⊆ {t : ℝ | ¬(0 < t ∧ t ≤ bandTMax B J)} := by
    intro t ht
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, bandSet] at ht ⊢
    intro h
    exact ht ⟨mem_bandRows_iff.mp hJ, h.1, h.2⟩
  exact measure_mono_null hsub (ae_iff.mp (ae_bandRowMeasureT B J))

lemma integrable_bandMeasure_iff {B : ℝ} {h : ℤ × ℝ → ℝ} (hh : Measurable h) :
    Integrable h (bandMeasure B) ↔
      ∀ J ∈ bandRows B, Integrable (fun t => h (J, t)) (bandRowMeasureT B J) := by
  rw [bandMeasure, integrable_finset_sum_measure_iff]
  refine forall₂_congr fun J _ => ?_
  rw [integrable_map_measure hh.aestronglyMeasurable measurable_prodMk_left.aemeasurable]
  rfl

lemma integral_bandMeasure_eq_sum {B : ℝ} {h : ℤ × ℝ → ℝ} (hh : Measurable h)
    (hint : Integrable h (bandMeasure B)) :
    ∫ x, h x ∂(bandMeasure B) = ∑ J ∈ bandRows B, ∫ t, h (J, t) ∂(bandRowMeasureT B J) := by
  have hrow : ∀ J ∈ bandRows B, Integrable h ((bandRowMeasureT B J).map (Prod.mk J)) := by
    rw [bandMeasure, integrable_finset_sum_measure_iff] at hint
    exact hint
  rw [bandMeasure, integral_finset_sum_measure_eq _ _ hrow]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_map measurable_prodMk_left.aemeasurable hh.aestronglyMeasurable]

lemma integral_bandMeasure_eq_sum_E {B : ℝ} {h : ℤ × ℝ → ℝ} (hh : Measurable h)
    (hint : Integrable h (bandMeasure B)) :
    ∫ x, h x ∂(bandMeasure B) =
      ∑ J ∈ bandRows B, ∫ E, h (J, tOfEnergy J E) ∂(bandRowMeasureE B J) := by
  rw [integral_bandMeasure_eq_sum hh hint]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hslice : Measurable (fun E => h (J, tOfEnergy J E)) :=
    (measurable_prod_int_iff.mp hh J).comp (measurable_tOfEnergy J)
  rw [integral_bandRowMeasureE_eq_bandRowMeasureT B J hslice]
  refine integral_congr_ae ?_
  filter_upwards [ae_bandRowMeasureT B J] with t ht
  rw [tOfEnergy_energyOfT ht.1.le]

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.card_bandRows_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.card_bandRows_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandRowMeasureE_eq_weighted_omegaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandRowMeasureE_eq_weighted_omegaMeasure

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandMeasure_real_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandMeasure_real_univ

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandMeasure_real_univ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandMeasure_real_univ_le

end FormalResearch.ModularBootstrap.Integrality.BandInverse
