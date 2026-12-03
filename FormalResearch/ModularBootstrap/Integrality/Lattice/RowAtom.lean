module

public import FormalResearch.ModularBootstrap.Integrality.ChebFiltered
public import FormalResearch.ModularBootstrap.Integrality.ShellInvDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Per-row affine atomisation on a lattice cell (`int:int-spin`, `int:cheb`)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, proof of Theorem INT-6
(`int:int-spin`), paragraph *Extraction and atomisation* (lines 189--204);
`CFT/modular_bootstrap/paper/integrality.tex`, Lemma INT-M (`int:cheb`).
Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`, package 4.

For a single spin row and a closed energy cell `[L, B]` (`L < B`, e.g. `L = max(B_{k-1}, |J|)`
with length `B - L ∈ (1, 2]`):
1. Affine rescaling `toUnit L B : [L, B] ≃ [-1, 1]` and `fromUnit L B : [-1, 1] ≃ [L, B]`
   with exact pushforward of Lebesgue measure (`map_volume_restrict_Icc_toUnit`).
2. Conversion of a `dω_J`-density floor (`omegaRowMeasure J`) to a `dE`-density floor and then
   to a rescaled `dx`-density floor on `[-1, 1]`, together with the `W_0` floor algebra check
   from `integrality_lattice.tex` (lines 189--194).
3. **Per-row atomisation** (`row_atomize`): given a finite positive measure `μ` supported on
   `[L, B]` of positive integer mass `Ntot ≥ 1` whose rescaled measure `μ.map (toUnit L B)` has
   Lebesgue density floor `W_0 ≥ 640 m²` (`m ≥ 1`), produces a finite positive integer-weighted
   atomic measure `σ` on `[L, B]` (`ShellSetup.IsIntAtomicOn (Set.Icc L B) σ`) matching all
   polynomial moments of degree `< m` (hence monomials `E^j` for `0 ≤ j < m`), with equal total
   mass `σ(cell) = μ(cell)` and total variation bound
   `‖σ - μ‖_TV ≤ 2 μ(cell)` (both in the signed-measure total variation sense and in the
   pair-TV form `σ.real univ + μ.real univ = 2 * μ.real univ` used by `Kernel.BasicBound` and
   `Kernel.MomentBound`).
-/

@[expose] public section

open Real MeasureTheory Set Finset Polynomial
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality

/-! ## Section 1: Affine rescaling between `[L, B]` and `[-1, 1]` -/

/-- Midpoint `(L + B) / 2` of the cell `[L, B]`. -/
noncomputable def cellMid (L B : ℝ) : ℝ := (L + B) / 2

/-- Half-width `(B - L) / 2` of the cell `[L, B]`. -/
noncomputable def cellHalfWidth (L B : ℝ) : ℝ := (B - L) / 2

/-- Affine rescaling mapping `[L, B]` onto `[-1, 1]`: `E ↦ (E - (L + B)/2) / ((B - L)/2)`. -/
noncomputable def toUnit (L B E : ℝ) : ℝ := (E - cellMid L B) / cellHalfWidth L B

/-- Inverse affine rescaling mapping `[-1, 1]` onto `[L, B]`: `x ↦ (L + B)/2 + ((B - L)/2) x`. -/
noncomputable def fromUnit (L B x : ℝ) : ℝ := cellMid L B + cellHalfWidth L B * x

lemma cellHalfWidth_pos {L B : ℝ} (hLB : L < B) : 0 < cellHalfWidth L B := by
  unfold cellHalfWidth; linarith

lemma measurable_toUnit (L B : ℝ) : Measurable (toUnit L B) := by
  unfold toUnit cellMid cellHalfWidth; fun_prop

lemma measurable_fromUnit (L B : ℝ) : Measurable (fromUnit L B) := by
  unfold fromUnit cellMid cellHalfWidth; fun_prop

lemma continuous_toUnit (L B : ℝ) : Continuous (toUnit L B) := by
  unfold toUnit cellMid cellHalfWidth; fun_prop

lemma continuous_fromUnit (L B : ℝ) : Continuous (fromUnit L B) := by
  unfold fromUnit cellMid cellHalfWidth; fun_prop

lemma toUnit_fromUnit {L B : ℝ} (hLB : L < B) (x : ℝ) :
    toUnit L B (fromUnit L B x) = x := by
  have hh : cellHalfWidth L B ≠ 0 := (cellHalfWidth_pos hLB).ne'
  unfold toUnit fromUnit
  field_simp [hh]
  ring

lemma fromUnit_toUnit {L B : ℝ} (hLB : L < B) (E : ℝ) :
    fromUnit L B (toUnit L B E) = E := by
  have hh : cellHalfWidth L B ≠ 0 := (cellHalfWidth_pos hLB).ne'
  unfold toUnit fromUnit
  field_simp [hh]
  ring

lemma toUnit_mem_Icc_iff {L B : ℝ} (hLB : L < B) {E : ℝ} :
    toUnit L B E ∈ Set.Icc (-1 : ℝ) 1 ↔ E ∈ Set.Icc L B := by
  have hh : 0 < cellHalfWidth L B := cellHalfWidth_pos hLB
  simp only [Set.mem_Icc, toUnit]
  rw [le_div_iff₀ hh, div_le_iff₀ hh]
  unfold cellMid cellHalfWidth
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma fromUnit_mem_Icc_iff {L B : ℝ} (hLB : L < B) {x : ℝ} :
    fromUnit L B x ∈ Set.Icc L B ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [← toUnit_mem_Icc_iff hLB, toUnit_fromUnit hLB]

lemma preimage_toUnit_Icc {L B : ℝ} (hLB : L < B) :
    toUnit L B ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc L B := by
  ext E; exact toUnit_mem_Icc_iff hLB

lemma preimage_toUnit_eq_preimage_mul_add (L B : ℝ) (A : Set ℝ) :
    toUnit L B ⁻¹' A = (fun E : ℝ => (cellHalfWidth L B)⁻¹ * E) ⁻¹'
      ((fun y : ℝ => y + (-cellMid L B / cellHalfWidth L B)) ⁻¹' A) := by
  ext E
  simp only [Set.mem_preimage, toUnit]
  have heq : (E - cellMid L B) / cellHalfWidth L B =
      (cellHalfWidth L B)⁻¹ * E + -cellMid L B / cellHalfWidth L B := by
    ring
  rw [heq]

/-- Lebesgue measure of the preimage under `toUnit L B` scales by the half-width `(B - L) / 2`. -/
lemma volume_preimage_toUnit {L B : ℝ} (hLB : L < B) {A : Set ℝ} (hA : MeasurableSet A) :
    volume (toUnit L B ⁻¹' A) = ENNReal.ofReal (cellHalfWidth L B) * volume A := by
  have hh : 0 < cellHalfWidth L B := cellHalfWidth_pos hLB
  have hinv_ne : (cellHalfWidth L B)⁻¹ ≠ 0 := (inv_pos.mpr hh).ne'
  rw [preimage_toUnit_eq_preimage_mul_add L B A,
    Real.volume_preimage_mul_left hinv_ne,
    (measurePreserving_add_right volume (-cellMid L B / cellHalfWidth L B)).measure_preimage
      hA.nullMeasurableSet]
  congr 1
  rw [inv_inv, abs_of_pos hh]

/-- Pushforward of `volume|_{[L, B]}` under `toUnit L B` equals `((B - L) / 2) • volume|_{[-1, 1]}`. -/
lemma map_volume_restrict_Icc_toUnit {L B : ℝ} (hLB : L < B) :
    (volume.restrict (Set.Icc L B)).map (toUnit L B) =
      ENNReal.ofReal (cellHalfWidth L B) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  ext A hA
  rw [Measure.map_apply (measurable_toUnit L B) hA, Measure.restrict_apply (measurable_toUnit L B hA),
    smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hinter : toUnit L B ⁻¹' A ∩ Set.Icc L B = toUnit L B ⁻¹' (A ∩ Set.Icc (-1 : ℝ) 1) := by
    rw [Set.preimage_inter, preimage_toUnit_Icc hLB]
  rw [hinter, volume_preimage_toUnit hLB (hA.inter measurableSet_Icc)]

/-- Transport of a `dE`-density floor on `[L, B]` to an `x`-density floor on `[-1, 1]`. -/
lemma rescaled_floor_of_lebesgue_floor {L B W_E : ℝ} (hLB : L < B)
    {μ : Measure ℝ}
    (hfloor : ENNReal.ofReal W_E • volume.restrict (Set.Icc L B) ≤ μ) :
    ENNReal.ofReal (cellHalfWidth L B * W_E) • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
      μ.map (toUnit L B) := by
  have hh : 0 < cellHalfWidth L B := cellHalfWidth_pos hLB
  refine Measure.le_iff.2 fun A hA => ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_toUnit L B) hA]
  have h1 := Measure.le_iff.1 hfloor (toUnit L B ⁻¹' A) (measurable_toUnit L B hA)
  have hmap := congrArg (fun m : Measure ℝ => m A) (map_volume_restrict_Icc_toUnit hLB)
  rw [Measure.map_apply (measurable_toUnit L B) hA] at hmap
  simp only [smul_apply, smul_eq_mul] at h1 hmap ⊢
  calc ENNReal.ofReal (cellHalfWidth L B * W_E) * volume.restrict (Set.Icc (-1 : ℝ) 1) A
      = ENNReal.ofReal W_E * (ENNReal.ofReal (cellHalfWidth L B) *
          volume.restrict (Set.Icc (-1 : ℝ) 1) A) := by
        rw [ENNReal.ofReal_mul hh.le]; ring
    _ = ENNReal.ofReal W_E * volume.restrict (Set.Icc L B) (toUnit L B ⁻¹' A) := by
        rw [← hmap]
    _ ≤ μ (toUnit L B ⁻¹' A) := h1

/-! ## Section 2: Row measure `dω_J(E) = dE / √(E² - J²)` and `W_0` floor algebra -/

/-- The row reference measure `dω_J(E) = dE / √(E² - J²)` on `( |J|, ∞ )`. -/
noncomputable def omegaRowMeasure (J : ℤ) : Measure ℝ :=
  (volume.restrict (Set.Ioi |(J : ℝ)|)).withDensity
    (fun E => ENNReal.ofReal (Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹)

lemma measurable_omegaRowDensity (J : ℤ) :
    Measurable (fun E : ℝ => ENNReal.ofReal (Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹) := by
  fun_prop

/-- On `[L, B]` with `|J| ≤ L`, we have `B⁻¹ dE ≤ dω_J(E)`. -/
lemma lebesgue_le_omegaRowMeasure_restrict {J : ℤ} {L B : ℝ}
    (hJL : |(J : ℝ)| ≤ L) :
    ENNReal.ofReal B⁻¹ • volume.restrict (Set.Icc L B) ≤
      (omegaRowMeasure J).restrict (Set.Icc L B) := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA, Measure.restrict_apply hA]
  unfold omegaRowMeasure
  rw [withDensity_apply _ (hA.inter measurableSet_Icc),
    Measure.restrict_restrict (hA.inter measurableSet_Icc)]
  have hsub_ae : volume (A ∩ Set.Icc L B) = volume ((A ∩ Set.Icc L B) ∩ Set.Ioi |(J : ℝ)|) := by
    have hdiff_sub : (A ∩ Set.Icc L B) \ ((A ∩ Set.Icc L B) ∩ Set.Ioi |(J : ℝ)|) ⊆ {|(J : ℝ)|} := by
      intro E hE
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_singleton_iff] at hE ⊢
      have hge : |(J : ℝ)| ≤ E := hJL.trans hE.1.2.1
      have hnot : ¬ |(J : ℝ)| < E := fun hlt => hE.2 ⟨hE.1, hlt⟩
      linarith
    have hnull : volume ((A ∩ Set.Icc L B) \ ((A ∩ Set.Icc L B) ∩ Set.Ioi |(J : ℝ)|)) = 0 :=
      measure_mono_null hdiff_sub Real.volume_singleton
    have hmeas_int : MeasurableSet ((A ∩ Set.Icc L B) ∩ Set.Ioi |(J : ℝ)|) :=
      (hA.inter measurableSet_Icc).inter measurableSet_Ioi
    have hsplit := measure_inter_add_sdiff (A ∩ Set.Icc L B) hmeas_int (μ := volume)
    have hinter : (A ∩ Set.Icc L B) ∩ ((A ∩ Set.Icc L B) ∩ Set.Ioi |(J : ℝ)|) =
        (A ∩ Set.Icc L B) ∩ Set.Ioi |(J : ℝ)| := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rw [hinter, hnull, add_zero] at hsplit
    exact hsplit.symm
  rw [hsub_ae, ← setLIntegral_const]
  refine setLIntegral_mono' ((hA.inter measurableSet_Icc).inter measurableSet_Ioi) fun E hE => ?_
  apply ENNReal.ofReal_le_ofReal
  have hEgt : |(J : ℝ)| < E := hE.2
  have hEle : E ≤ B := hE.1.2.2
  have hEpos : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEgt
  have hdiff_pos : 0 < E ^ 2 - (J : ℝ) ^ 2 := by
    have hsq : (J : ℝ) ^ 2 < E ^ 2 := by
      rw [← sq_abs (J : ℝ)]
      exact sq_lt_sq' (by linarith [abs_nonneg (J : ℝ)]) hEgt
    linarith
  have hsqrt_pos : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := Real.sqrt_pos.mpr hdiff_pos
  have hsqrt_le : Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) ≤ B := by
    calc Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)
        ≤ Real.sqrt (E ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (J : ℝ)])
      _ = E := Real.sqrt_sq hEpos.le
      _ ≤ B := hEle
  exact inv_anti₀ hsqrt_pos hsqrt_le

/-- A `dω_J`-density floor `c_ω` on `[L, B]` (`|J| ≤ L < B`, `0 < B`) implies a rescaled
`dx`-density floor `((B - L) / (2 B)) c_ω` on `[-1, 1]`. -/
lemma rescaled_floor_of_omega_floor {J : ℤ} {L B cω : ℝ}
    (hJL : |(J : ℝ)| ≤ L) (hLB : L < B) (hcω : 0 ≤ cω)
    {μ : Measure ℝ}
    (hfloor : ENNReal.ofReal cω • (omegaRowMeasure J).restrict (Set.Icc L B) ≤ μ) :
    ENNReal.ofReal ((B - L) / (2 * B) * cω) • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
      μ.map (toUnit L B) := by
  have hleb : ENNReal.ofReal (cω / B) • volume.restrict (Set.Icc L B) ≤ μ := by
    have h1 := smul_measure_mono (ENNReal.ofReal cω) (lebesgue_le_omegaRowMeasure_restrict (B := B) hJL)
    rw [smul_smul, ← ENNReal.ofReal_mul hcω, ← div_eq_mul_inv] at h1
    exact h1.trans hfloor
  have hres := rescaled_floor_of_lebesgue_floor hLB hleb
  have heq : cellHalfWidth L B * (cω / B) = (B - L) / (2 * B) * cω := by
    unfold cellHalfWidth; ring
  rwa [heq] at hres

/-- When the cell has length at least `1` (`1 ≤ B - L`, as in INT-6 where `L < B_k = B - 1`),
`dω_J ≥ dx / (2 B)` on `[-1, 1]`, giving rescaled floor `c_ω / (2 B)`. -/
lemma rescaled_floor_of_omega_floor_len_ge_one {J : ℤ} {L B cω : ℝ}
    (hJL : |(J : ℝ)| ≤ L) (hlen : 1 ≤ B - L) (hB : 0 < B) (hcω : 0 ≤ cω)
    {μ : Measure ℝ}
    (hfloor : ENNReal.ofReal cω • (omegaRowMeasure J).restrict (Set.Icc L B) ≤ μ) :
    ENNReal.ofReal (cω / (2 * B)) • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
      μ.map (toUnit L B) := by
  have hLB : L < B := by linarith
  have h1 := rescaled_floor_of_omega_floor hJL hLB hcω hfloor
  have hle : cω / (2 * B) ≤ (B - L) / (2 * B) * cω := by
    have h2B : 0 < 2 * B := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2B]
    nlinarith
  exact (Measure.le_iff.2 fun A _ => by
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le).trans h1

/-- **Floor algebra verification** (`integrality_lattice.tex`, lines 189--194):
from Lemma INT-5B (`int:amgm-floor`), multiplying `ρ_+^ω(E, J)` by `(δ/8) · (1/(2B))` with
`δ = a^{-42}`, `E ∈ [B - 2, B]`, `B ≥ 2`, `a > 0`, `c_5 ≥ 0`, `γ ≥ 0`, `κ ≥ 0` yields the
uniform floor `(c_5 / 16) a^{-43} (1 + B)^{-3} exp(κ √(a (B - 2)))`. -/
lemma int6_W0_floor_algebra {a B E c5 κ γ : ℝ}
    (ha : 0 < a) (hB : 2 ≤ B) (hE_lo : B - 2 ≤ E) (hE_hi : E ≤ B)
    (hc5 : 0 ≤ c5) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) :
    (c5 / 16) * a ^ (-43 : ℝ) * (1 + B) ^ (-3 : ℝ) * Real.exp (κ * Real.sqrt (a * (B - 2))) ≤
      (a ^ (-42 : ℝ) / 8) * (1 / (2 * B)) *
        (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (κ * Real.sqrt (a * E) + (10 / 7) * γ * a)) := by
  have hBpos : 0 < B := by linarith
  have h1E : 0 < 1 + E := by linarith
  have h1B : 1 ≤ 1 + B := by linarith
  have h1Bpos : 0 < 1 + B := by linarith
  have ha43 : a ^ (-43 : ℝ) = a ^ (-42 : ℝ) * a⁻¹ := by
    rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
    norm_num
  have hpowB : (1 + B) ^ (-3 : ℝ) ≤ B⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) := by
    have h1 : (1 + B) ^ (-(25 / 14 : ℝ)) ≤ (1 + E) ^ (-(25 / 14 : ℝ)) := by
      rw [Real.rpow_neg h1Bpos.le, Real.rpow_neg h1E.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1E _)
        (Real.rpow_le_rpow h1E.le (by linarith) (by norm_num))
    have h2 : (1 + B)⁻¹ ≤ B⁻¹ := inv_anti₀ hBpos (by linarith)
    have h3 : (1 + B) ^ (-3 : ℝ) ≤ (1 + B)⁻¹ * (1 + B) ^ (-(25 / 14 : ℝ)) := by
      rw [← Real.rpow_neg_one (1 + B), ← Real.rpow_add h1Bpos]
      exact Real.rpow_le_rpow_of_exponent_le h1B (by norm_num)
    exact h3.trans (mul_le_mul h2 h1 (Real.rpow_nonneg h1Bpos.le _) (inv_nonneg.mpr hBpos.le))
  have hexp : Real.exp (κ * Real.sqrt (a * (B - 2))) ≤
      Real.exp (κ * Real.sqrt (a * E) + (10 / 7) * γ * a) := by
    apply Real.exp_le_exp.mpr
    have hsq : Real.sqrt (a * (B - 2)) ≤ Real.sqrt (a * E) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE_lo ha.le)
    have h1 : κ * Real.sqrt (a * (B - 2)) ≤ κ * Real.sqrt (a * E) :=
      mul_le_mul_of_nonneg_left hsq hκ
    have h2 : 0 ≤ (10 / 7 : ℝ) * γ * a := by positivity
    linarith
  have hlhs : (c5 / 16) * a ^ (-43 : ℝ) * (1 + B) ^ (-3 : ℝ) * Real.exp (κ * Real.sqrt (a * (B - 2))) =
      ((c5 / 16) * (a ^ (-42 : ℝ) * a⁻¹)) *
        ((1 + B) ^ (-3 : ℝ) * Real.exp (κ * Real.sqrt (a * (B - 2)))) := by
    rw [ha43]; ring
  have hrhs : (a ^ (-42 : ℝ) / 8) * (1 / (2 * B)) *
        (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (κ * Real.sqrt (a * E) + (10 / 7) * γ * a)) =
      ((c5 / 16) * (a ^ (-42 : ℝ) * a⁻¹)) *
        ((B⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ))) *
          Real.exp (κ * Real.sqrt (a * E) + (10 / 7) * γ * a)) := by
    ring
  rw [hlhs, hrhs]
  have hcoef : 0 ≤ (c5 / 16) * (a ^ (-42 : ℝ) * a⁻¹) := by
    have : 0 ≤ a ^ (-42 : ℝ) := Real.rpow_nonneg ha.le _
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  exact mul_le_mul hpowB hexp (Real.exp_pos _).le
    (mul_nonneg (inv_nonneg.mpr hBpos.le) (Real.rpow_nonneg h1E.le _))

/-! ## Section 3: Polynomial moment transport and TV bound -/

/-- Integrating a polynomial against a finite sum of Dirac measures equals the weighted evaluation
sum. -/
lemma integral_finsetSum_dirac {κ : Type} [Fintype κ] (x : κ → ℝ) (d : κ → ℕ) (f : ℝ → ℝ)
    (hf : Measurable f) :
    ∫ E, f E ∂(∑ k : κ, (d k : ℝ≥0∞) • Measure.dirac (x k)) = ∑ k : κ, (d k : ℝ) * f (x k) := by
  have hint : ∀ k ∈ (Finset.univ : Finset κ),
      Integrable f ((d k : ℝ≥0∞) • Measure.dirac (x k)) := fun k _ =>
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure (by simp)
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable]
  simp [smul_eq_mul]

/-- Total variation bound for a difference `σ - μ` of finite positive measures of equal mass:
`(σ.toSignedMeasure - μ.toSignedMeasure).totalVariation Set.univ ≤ ENNReal.ofReal (2 * μ.real univ)`
and `σ.real univ + μ.real univ = 2 * μ.real univ`. -/
lemma signedMeasure_tv_le_two_mul {σ μ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (hmass : σ Set.univ = μ Set.univ) :
    (σ.toSignedMeasure - μ.toSignedMeasure).totalVariation Set.univ ≤
      ENNReal.ofReal (2 * μ.real Set.univ) := by
  have htv : (σ.toSignedMeasure - μ.toSignedMeasure).totalVariation Set.univ ≤ (σ + μ) Set.univ := by
    rw [SignedMeasure.totalVariation_eq_variation]
    apply VectorMeasure.variation_le_of_forall_eNorm_le
    intro A hA
    simp only [sub_apply, Measure.toSignedMeasure_apply, hA, ↓reduceIte, add_apply]
    rw [← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |σ.real A - μ.real A|
        ≤ ENNReal.ofReal (σ.real A + μ.real A) :=
          ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by
            rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]))
      _ = ENNReal.ofReal (σ.real A) + ENNReal.ofReal (μ.real A) :=
          ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg
      _ = σ A + μ A := by
          rw [Measure.real, Measure.real,
            ENNReal.ofReal_toReal (measure_ne_top σ A),
            ENNReal.ofReal_toReal (measure_ne_top μ A)]
  calc (σ.toSignedMeasure - μ.toSignedMeasure).totalVariation Set.univ
      ≤ (σ + μ) Set.univ := htv
    _ = σ Set.univ + μ Set.univ := by simp
    _ = μ Set.univ + μ Set.univ := by rw [hmass]
    _ = ENNReal.ofReal (2 * μ.real Set.univ) := by
        have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
        rw [Measure.real, two_mul, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hfin]

/-- Output package for per-row atomisation on a closed cell `[L, B]`. -/
structure RowAtomData (L B : ℝ) (m : ℕ) (μ : Measure ℝ) where
  /-- The finitely supported positive integer-weighted atomic measure `σ`. -/
  σ : Measure ℝ
  σ_fin : IsFiniteMeasure σ
  μ_fin : IsFiniteMeasure μ
  atomic : ShellSetup.IsIntAtomicOn (Set.Icc L B) σ
  supp : σ (Set.Icc L B)ᶜ = 0
  mass_eq : σ Set.univ = μ Set.univ
  mass_cell_eq : σ (Set.Icc L B) = μ (Set.Icc L B)
  poly_moments : ∀ P : ℝ[X], P.degree < m → ∫ E, P.eval E ∂σ = ∫ E, P.eval E ∂μ
  power_moments : ∀ j : ℕ, j < m → ∫ E, E ^ j ∂σ = ∫ E, E ^ j ∂μ
  pair_tv_eq : σ.real Set.univ + μ.real Set.univ = 2 * μ.real Set.univ
  signed_tv_le :
    letI : IsFiniteMeasure σ := σ_fin
    letI : IsFiniteMeasure μ := μ_fin
    (σ.toSignedMeasure - μ.toSignedMeasure).totalVariation Set.univ ≤
      ENNReal.ofReal (2 * μ.real Set.univ)

/-- **Per-row atomisation on a general closed cell `[L, B]`** (`int:int-spin`, `int:cheb`):
for any `L < B`, `m ≥ 1`, and finite positive measure `μ` supported on `[L, B]` of positive
integer total mass `Ntot ≥ 1` whose affine pushforward `μ.map (toUnit L B)` onto `[-1, 1]` has
Lebesgue density floor `W_0 ≥ 640 m²`, there exists a finitely supported positive integer-weighted
atomic measure `σ` on `[L, B]` with the same energy moments of degree `< m` (degrees `0, …, m - 1`),
equal mass `σ(cell) = μ(cell)`, and total variation bound `‖σ - μ‖_TV ≤ 2 μ(cell)`.

Uses `cheb_filtered` (`W_0 ≥ 640 (M+1)²`) for `m ≥ 2` (`M = m - 1`) and a single integer atom
`Ntot • δ_{(L+B)/2}` for `m = 1` (degree `0` only). -/
theorem row_atomize {L B : ℝ} (hLB : L < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc L B)ᶜ = 0)
    {Ntot : ℕ} (hNpos : 1 ≤ Ntot) (hN : μ Set.univ = (Ntot : ℝ≥0∞))
    {W0 : ℝ} (hW0 : 640 * (m : ℝ) ^ 2 ≤ W0)
    (hfloor : ENNReal.ofReal W0 • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤ μ.map (toUnit L B)) :
    Nonempty (RowAtomData L B m μ) := by
  have hcell_eq_univ : μ (Set.Icc L B) = μ Set.univ := by
    have h1 := measure_add_measure_compl (μ := μ) (s := Set.Icc L B) measurableSet_Icc
    rw [hsupp, add_zero] at h1
    exact h1
  -- Construct `(κ, x, d)` with `x k ∈ Icc L B`, `1 ≤ d k`, matching polynomials of degree `< m`
  have hatoms : ∃ (κ : Type) (_ : Fintype κ) (x : κ → ℝ) (d : κ → ℕ),
      (∀ k, x k ∈ Set.Icc L B) ∧ (∀ k, 1 ≤ d k) ∧
      ∀ P : ℝ[X], P.degree < m → ∫ E, P.eval E ∂μ = ∑ k, (d k : ℝ) * P.eval (x k) := by
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨Unit, inferInstance, fun _ => cellMid L B, fun _ => Ntot, ?_, fun _ => hNpos, ?_⟩
      · intro _; unfold cellMid; exact ⟨by linarith, by linarith⟩
      · intro P hP
        have hP0 : P.degree ≤ 0 := by
          by_cases hPzero : P = 0
          · simp [hPzero]
          · rw [Polynomial.degree_eq_natDegree hPzero] at hP ⊢
            have hlt : P.natDegree < 1 := by exact_mod_cast hP
            have h0 : P.natDegree = 0 := by omega
            simp [h0]
        have hconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hP0
        rw [hconst]
        simp only [Polynomial.eval_C, integral_const, smul_eq_mul, Fintype.sum_unique,
          Measure.real, hN, ENNReal.toReal_natCast]
    · have hm2 : 2 ≤ m := by omega
      set M : ℕ := m - 1 with hM_def
      have hM1 : 1 ≤ M := by omega
      have hMsucc : (M : ℝ) + 1 = (m : ℝ) := by
        have : M + 1 = m := by omega
        exact_mod_cast this
      let μ0 : Measure ℝ := μ.map (toUnit L B)
      have hfin0 : IsFiniteMeasure μ0 := Measure.isFiniteMeasure_map μ (toUnit L B)
      have hsupp0 : μ0 (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
        rw [Measure.map_apply (measurable_toUnit L B) measurableSet_Icc.compl]
        have hpre : toUnit L B ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ = (Set.Icc L B)ᶜ := by
          rw [Set.preimage_compl, preimage_toUnit_Icc hLB]
        rw [hpre]
        exact hsupp
      have hN0 : μ0 Set.univ = (Ntot : ℝ≥0∞) := by
        rw [Measure.map_apply (measurable_toUnit L B) MeasurableSet.univ, Set.preimage_univ, hN]
      have hW0' : 640 * ((M : ℝ) + 1) ^ 2 ≤ W0 := by rwa [hMsucc]
      obtain ⟨κ, hfin, x0, d, hx0_mem, hd_pos, hmatch0⟩ :=
        @cheb_filtered M hM1 μ0 hfin0 hsupp0 Ntot hN0 W0 hW0' hfloor
      refine ⟨κ, hfin, fun k => fromUnit L B (x0 k), d,
        fun k => (fromUnit_mem_Icc_iff hLB).mpr (hx0_mem k), hd_pos, ?_⟩
      intro P hP
      have hPdeg : P.degree ≤ M := by
        by_cases hPzero : P = 0
        · simp [hPzero]
        · rw [Polynomial.degree_eq_natDegree hPzero] at hP ⊢
          have hlt : P.natDegree < m := by exact_mod_cast hP
          have hle : P.natDegree ≤ M := by omega
          exact_mod_cast hle
      let affPoly : ℝ[X] := Polynomial.C (cellHalfWidth L B) * Polynomial.X + Polynomial.C (cellMid L B)
      let Q : ℝ[X] := P.comp affPoly
      have hQdeg : Q.degree ≤ M := by
        refine Polynomial.degree_le_natDegree.trans ?_
        have hnatP : P.natDegree ≤ M := Polynomial.natDegree_le_of_degree_le hPdeg
        have hnatAff : affPoly.natDegree ≤ 1 := by
          dsimp [affPoly]; compute_degree!
        have hnatQ : Q.natDegree ≤ M := by
          calc Q.natDegree ≤ P.natDegree * affPoly.natDegree := Polynomial.natDegree_comp_le
            _ ≤ M * 1 := Nat.mul_le_mul hnatP hnatAff
            _ = M := mul_one M
        exact_mod_cast hnatQ
      have hQeval : ∀ x : ℝ, Q.eval x = P.eval (fromUnit L B x) := fun x => by
        simp only [Q, affPoly, fromUnit, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        congr 1; ring
      have hP_eq_comp : ∀ E : ℝ, P.eval E = Q.eval (toUnit L B E) := fun E => by
        rw [hQeval, fromUnit_toUnit hLB]
      have hint : ∫ E, P.eval E ∂μ = ∫ x, Q.eval x ∂μ0 := by
        rw [integral_map (measurable_toUnit L B).aemeasurable Q.continuous.aestronglyMeasurable]
        congr 1; ext E; exact hP_eq_comp E
      rw [hint, hmatch0 Q hQdeg]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hQeval]
  obtain ⟨κ, hfin, x, d, hx_mem, hd_pos, hpoly⟩ := hatoms
  let σ : Measure ℝ := ∑ k : κ, (d k : ℝ≥0∞) • Measure.dirac (x k)
  have h_atomic : ShellSetup.IsIntAtomicOn (Set.Icc L B) σ :=
    ⟨κ, hfin, x, d, fun k => ⟨hd_pos k, hx_mem k⟩, rfl⟩
  have hσ_fin : IsFiniteMeasure σ := h_atomic.isFiniteMeasure
  have hσ_supp : σ (Set.Icc L B)ᶜ = 0 := by
    have hx : ∀ k : κ, x k ∉ (Set.Icc L B)ᶜ := fun k h => h (hx_mem k)
    simp [σ, Measure.dirac_apply' _ measurableSet_Icc.compl, hx]
  have hσ_poly : ∀ P : ℝ[X], P.degree < m → ∫ E, P.eval E ∂σ = ∫ E, P.eval E ∂μ := fun P hP => by
    rw [hpoly P hP]
    exact integral_finsetSum_dirac x d (fun E => P.eval E) P.continuous.measurable
  have hσ_mass_real : σ.real Set.univ = μ.real Set.univ := by
    have h1 : (1 : ℝ[X]).degree < m := by
      rw [Polynomial.degree_one]
      exact_mod_cast (show 0 < m by omega)
    have hdeg0 := hσ_poly 1 h1
    simpa [Measure.real] using hdeg0
  have hσ_mass : σ Set.univ = μ Set.univ := by
    rw [← ENNReal.ofReal_toReal (@measure_ne_top _ _ σ hσ_fin Set.univ),
      ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    exact congrArg ENNReal.ofReal hσ_mass_real
  have hσ_cell : σ (Set.Icc L B) = μ (Set.Icc L B) := by
    have h1 := measure_add_measure_compl (μ := σ) (s := Set.Icc L B) measurableSet_Icc
    rw [hσ_supp, add_zero] at h1
    rw [h1, hσ_mass, hcell_eq_univ]
  have hpow : ∀ j : ℕ, j < m → ∫ E, E ^ j ∂σ = ∫ E, E ^ j ∂μ := fun j hj => by
    have hdeg : (Polynomial.X ^ j : ℝ[X]).degree < m := by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast hj
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using hσ_poly (Polynomial.X ^ j) hdeg
  exact ⟨{
    σ := σ
    σ_fin := hσ_fin
    μ_fin := ‹IsFiniteMeasure μ›
    atomic := h_atomic
    supp := hσ_supp
    mass_eq := hσ_mass
    mass_cell_eq := hσ_cell
    poly_moments := hσ_poly
    power_moments := hpow
    pair_tv_eq := by rw [hσ_mass_real]; ring
    signed_tv_le := @signedMeasure_tv_le_two_mul σ μ hσ_fin _ hσ_mass
  }⟩

/-- **Per-row atomisation from a `dE`-density floor**: if `μ ≥ W_E · dE` on `[L, B]` with
`((B - L) / 2) * W_E ≥ 640 m²`, then `row_atomize` produces `RowAtomData L B m μ`. -/
theorem row_atomize_of_lebesgue_floor {L B : ℝ} (hLB : L < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc L B)ᶜ = 0)
    {Ntot : ℕ} (hNpos : 1 ≤ Ntot) (hN : μ Set.univ = (Ntot : ℝ≥0∞))
    {W_E : ℝ}
    (hW0 : 640 * (m : ℝ) ^ 2 ≤ cellHalfWidth L B * W_E)
    (hfloor : ENNReal.ofReal W_E • volume.restrict (Set.Icc L B) ≤ μ) :
    Nonempty (RowAtomData L B m μ) :=
  row_atomize hLB hm hsupp hNpos hN hW0 (rescaled_floor_of_lebesgue_floor hLB hfloor)

/-- **Per-row atomisation from a `dω_J`-density floor**: if `μ ≥ c_ω · dω_J` on `[L, B]`
(`|J| ≤ L < B`, `0 < B`) with `((B - L) / (2 B)) * c_ω ≥ 640 m²`, then `row_atomize` produces
`RowAtomData L B m μ`. -/
theorem row_atomize_of_omega_floor {J : ℤ} {L B : ℝ}
    (hJL : |(J : ℝ)| ≤ L) (hLB : L < B)
    {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc L B)ᶜ = 0)
    {Ntot : ℕ} (hNpos : 1 ≤ Ntot) (hN : μ Set.univ = (Ntot : ℝ≥0∞))
    {cω : ℝ} (hcω : 0 ≤ cω)
    (hW0 : 640 * (m : ℝ) ^ 2 ≤ (B - L) / (2 * B) * cω)
    (hfloor : ENNReal.ofReal cω • (omegaRowMeasure J).restrict (Set.Icc L B) ≤ μ) :
    Nonempty (RowAtomData L B m μ) :=
  row_atomize hLB hm hsupp hNpos hN hW0 (rescaled_floor_of_omega_floor hJL hLB hcω hfloor)

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.row_atomize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.row_atomize

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.row_atomize_of_omega_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.row_atomize_of_omega_floor

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_W0_floor_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_W0_floor_algebra

end FormalResearch.ModularBootstrap.Integrality.Lattice
