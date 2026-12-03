module

public import FormalResearch.ModularBootstrap.Integrality.BandInverse.BandInverse
public import FormalResearch.ModularBootstrap.Integrality.Lattice.RowFamily

/-!
# Summed leakage and exterior composite-repair bounds (`int:int-spin`, `int:K-bound`, `int:K-bound2`, `int:lat-r-bound`)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, proof of Theorem INT-6
(`int:int-spin`), paragraph *Repairs and exterior estimates* (lines 206--220), combining
Lemma INT-5A (`int:K-bound`, `int:K-bound2`) and Lemma INT-5C (`int:lat-repair`,
`int:band-inverse`, `int:lat-r-bound`).
Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`, package 5.

For any finite family of row seeds `η_{J₀} = σ_{J₀} - μ_{J₀}` (`J₀ ∈ rows`) supported a.e. in
`[|J₀|, B]` with equal energy moments of degrees `0 ≤ j < m` (`m ≥ 1`), and summed total variation
`N = rowFamilyTV rows σ μ = ∑_{J₀ ∈ rows} (σ_{J₀}.real univ + μ_{J₀}.real univ)`:
1. **Band leakage bound** (lines 216--219): for any `B > 0` and `D ≥ 1`,
   `∑_{J₀ ∈ rows} ∫ |leakageBandDensity B J₀ (σ J₀) (μ J₀) x| ∂(bandMeasure B) ≤
     4 * (2 * B + 1) * exp (4 * π * e * √D * B - 2 * m) * N`
   (`sum_integral_abs_leakageBandDensity_le`), proved from `abs_poincOpSigned_le_moment` at
   `U = D * B`, `r = e` and `bandMeasure_real_univ_le`. The paper's constant `4 (2 B + 1)` is exact.
2. **Summed exterior density bounds** (lines 211--220): for `B ≥ 2`, `D ≥ 1`, `E > B`, `|J| < E`,
   - far direct (`int:K-bound`): `∑ |K η_{J₀}(E, J)| ≤ 16 * π * √(2 * B * E) * N`,
   - near direct (`int:K-bound2` on `E ≤ D * B`): `∑ |K η_{J₀}(E, J)| ≤ 4 * exp(4 π e √D B - 2 m) * N`,
   - combined composite repair (`int:lat-r-bound`):
     `∑ |compositeRepairOmegaDensity B J₀ (σ J₀) (μ J₀) E J|` bounded by the near (`B < E ≤ D * B`)
     or far (`E ≥ D * B`) direct term plus `exp(bandInverseC * B) * √E` times the item-1 leakage
     bound (`sum_abs_compositeRepairOmegaDensity_exterior_far_le`,
     `sum_abs_compositeRepairOmegaDensity_exterior_near_le`,
     `sum_abs_compositeRepairOmegaDensity_exterior_split_le`).
3. **Specializations to `LatticePreRepairStep`**: directly feed the row family of
   `Integrality/Lattice/RowFamily.lean` into items 1 and 2.
-/

@[expose] public section

open Real MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality.Kernel
open FormalResearch.ModularBootstrap.Integrality.BandInverse

/-! ## Section 1: Total-variation sum and algebraic helpers -/

/-- Summed total-variation pair norm `N = ∑_{J₀ ∈ rows} (σ_{J₀}(univ) + μ_{J₀}(univ))` of a finite
family of row seeds `η_{J₀} = σ_{J₀} - μ_{J₀}` (`integrality_lattice.tex`, line 201). -/
noncomputable def rowFamilyTV (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ) : ℝ :=
  ∑ J0 ∈ rows, ((σ J0).real Set.univ + (μ J0).real Set.univ)

lemma rowFamilyTV_nonneg (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ) :
    0 ≤ rowFamilyTV rows σ μ :=
  Finset.sum_nonneg fun _ _ => add_nonneg measureReal_nonneg measureReal_nonneg

/-- Algebraic simplification of the moment-bound exponent at `U = D * B`, `r = e`:
`exp(4 π e √(B · (D B))) · (e^{2m})⁻¹ = exp(4 π e √D B - 2 m)`. -/
private lemma moment_exp_simplify {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (m : ℕ) :
    Real.exp (4 * π * Real.exp 1 * Real.sqrt (B * (D * B))) *
        (Real.exp 1 ^ (2 * m))⁻¹ =
      Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) := by
  have hsqrt : Real.sqrt (B * (D * B)) = Real.sqrt D * B := by
    have hrew : B * (D * B) = D * B ^ 2 := by ring
    rw [hrew, Real.sqrt_mul hD, Real.sqrt_sq hB]
  have hpow : Real.exp 1 ^ (2 * m) = Real.exp (2 * (m : ℝ)) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [hsqrt, hpow, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-! ## Section 2: Single-row and summed band leakage bounds (Item 1) -/

/-- Pointwise moment-decay bound on the INT-6 band leakage density `f = (B / E) (K η)|_{B_B}`
using `int:K-bound2` (`abs_poincOpSigned_le_moment`) at `U = D * B`, `r = e` (`D ≥ 1`, `m ≥ 1`). -/
theorem abs_leakageBandDensity_le_moment {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    (x : ℤ × ℝ) :
    |leakageBandDensity B J0 ηp ηm x| ≤
      4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
        (ηp.real Set.univ + ηm.real Set.univ) := by
  have htv_nn : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  by_cases hx : x ∈ bandSet B
  · classical
    simp only [leakageBandDensity, hx, ↓reduceIte, abs_mul]
    set E : ℝ := energyOfT x.1 x.2
    have hE_pos : 0 < E := energyOfT_pos_of_pos hx.2.1
    have hEJ : |(x.1 : ℝ)| ≤ E := (abs_lt_energyOfT_of_pos hx.2.1).le
    have hEB : E ≤ B := energyOfT_le_of_le_bandTMax hx.1.le hx.2.1.le hx.2.2
    have hU : 0 < D * B := mul_pos hD_pos hB
    have hEU : E ≤ D * B := hEB.trans (le_mul_of_one_le_left hB.le hD)
    have hr : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hmom_b := abs_poincOpSigned_le_moment J0 hB.le hsp hsm hm hmom hU hr hEJ hEU
    have hexp := moment_exp_simplify hB.le hD_pos.le m
    -- `(B / E) * (E / (D * B)) ^ m = D⁻¹ * (E / (D * B)) ^ (m - 1) ≤ 1`.
    have hpow_le : (B / E) * (E / (D * B)) ^ m ≤ 1 := by
      have hsucc : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      rw [hsucc, pow_succ]
      have hcancel : (B / E) * ((E / (D * B)) ^ (m - 1) * (E / (D * B))) =
          D⁻¹ * (E / (D * B)) ^ (m - 1) := by
        field_simp [hE_pos.ne', hB.ne', hD_pos.ne']
      rw [hcancel]
      have hDinv : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
      have hq : (E / (D * B)) ^ (m - 1) ≤ 1 :=
        pow_le_one₀ (div_nonneg hE_pos.le hU.le) ((div_le_one hU).mpr hEU)
      calc D⁻¹ * (E / (D * B)) ^ (m - 1)
          ≤ 1 * 1 := mul_le_mul hDinv hq (by positivity) zero_le_one
        _ = 1 := one_mul 1
    rw [abs_of_pos (div_pos hB hE_pos)]
    calc (B / E) * |poincOpSigned J0 ηp ηm E x.1|
        ≤ (B / E) * (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt (B * (D * B))) *
            (Real.exp 1 ^ (2 * m))⁻¹ * (E / (D * B)) ^ m *
            (ηp.real Set.univ + ηm.real Set.univ)) :=
          mul_le_mul_of_nonneg_left hmom_b (div_pos hB hE_pos).le
      _ = ((B / E) * (E / (D * B)) ^ m) *
            (4 * (Real.exp (4 * π * Real.exp 1 * Real.sqrt (B * (D * B))) *
              (Real.exp 1 ^ (2 * m))⁻¹) *
            (ηp.real Set.univ + ηm.real Set.univ)) := by ring
      _ = ((B / E) * (E / (D * B)) ^ m) *
            (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
            (ηp.real Set.univ + ηm.real Set.univ)) := by rw [hexp]
      _ ≤ 1 * (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
            (ηp.real Set.univ + ηm.real Set.univ)) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = 4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
            (ηp.real Set.univ + ηm.real Set.univ) := one_mul _
  · classical
    simp only [leakageBandDensity, hx, ↓reduceIte, abs_zero]
    positivity

/-- **Single-row band leakage TV bound** (Theorem INT-6, `int:int-spin`, lines 216--219):
for `B > 0`, `D ≥ 1`, `m ≥ 1`,
`∫ |leakageBandDensity B J₀ ηp ηm x| ∂λ_B ≤ 4 (2 B + 1) e^{4 π e √D B - 2 m} (ηp(univ) + ηm(univ))`. -/
theorem integral_abs_leakageBandDensity_le {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm) :
    ∫ x, |leakageBandDensity B J0 ηp ηm x| ∂(bandMeasure B) ≤
      4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
        (ηp.real Set.univ + ηm.real Set.univ) := by
  have hbm := leakageBandDensity_isBoundedMeasurable hB J0 hsp hsm hm hmom
  set C : ℝ := 4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
    (ηp.real Set.univ + ηm.real Set.univ) with hC
  have htv_nn : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  have hC_nn : 0 ≤ C := by positivity
  have hint : Integrable (fun x => |leakageBandDensity B J0 ηp ηm x|) (bandMeasure B) := by
    refine (integrable_const C).mono' hbm.1.abs.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_leakageBandDensity_le_moment hB hD J0 hsp hsm hm hmom x
  calc ∫ x, |leakageBandDensity B J0 ηp ηm x| ∂(bandMeasure B)
      ≤ ∫ _x, C ∂(bandMeasure B) :=
        integral_mono hint (integrable_const C)
          (abs_leakageBandDensity_le_moment hB hD J0 hsp hsm hm hmom)
    _ = (bandMeasure B).real Set.univ * C := by rw [integral_const, smul_eq_mul]
    _ ≤ (2 * B + 1) * C := mul_le_mul_of_nonneg_right (bandMeasure_real_univ_le hB) hC_nn
    _ = 4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
          (ηp.real Set.univ + ηm.real Set.univ) := by rw [hC]; ring

/-- **Summed band leakage bound (Item 1)** (Theorem INT-6, `int:int-spin`, lines 216--219):
for any finite family of row seeds `η_{J₀} = σ_{J₀} - μ_{J₀}` (`J₀ ∈ rows`) supported a.e. on
`[|J₀|, B]` with `m ≥ 1` matching energy moments and any `D ≥ 1`,
`∑_{J₀ ∈ rows} ∫ |leakageBandDensity B J₀ (σ J₀) (μ J₀)| ∂λ_B ≤
  4 (2 B + 1) exp(4 π e √D B - 2 m) · rowFamilyTV rows σ μ`. -/
theorem sum_integral_abs_leakageBandDensity_le {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D)
    (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0)) :
    ∑ J0 ∈ rows, ∫ x, |leakageBandDensity B J0 (σ J0) (μ J0) x| ∂(bandMeasure B) ≤
      4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
        rowFamilyTV rows σ μ := by
  unfold rowFamilyTV
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J0 hJ0 => ?_
  have := hσ_fin J0 hJ0
  have := hμ_fin J0 hJ0
  exact integral_abs_leakageBandDensity_le hB hD J0 (hsp J0 hJ0) (hsm J0 hJ0) hm (hmom J0 hJ0)

/-! ## Section 3: Summed direct and composite exterior bounds (Item 2) -/

/-- **Summed direct Poincaré global bound** (`int:K-bound`, used on `E ≥ D * B`):
for any `B ≥ 0`, `|J| ≤ E`, and zero-mass row family on `[|J₀|, B]`,
`∑_{J₀ ∈ rows} |(K η_{J₀})(E, J)| ≤ 16 π √(2 B E) · rowFamilyTV rows σ μ`. -/
theorem sum_abs_poincOpSigned_le {B : ℝ} (hB : 0 ≤ B)
    (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0))
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    ∑ J0 ∈ rows, |poincOpSigned J0 (σ J0) (μ J0) E J| ≤
      16 * π * Real.sqrt (2 * B * E) * rowFamilyTV rows σ μ := by
  unfold rowFamilyTV
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J0 hJ0 => ?_
  have := hσ_fin J0 hJ0
  have := hμ_fin J0 hJ0
  have hzero : (σ J0).real Set.univ = (μ J0).real Set.univ := by
    have h0 := hmom J0 hJ0 0 (by omega)
    simpa [Measure.real] using h0
  exact abs_poincOpSigned_le J0 hzero hB (hsp J0 hJ0) (hsm J0 hJ0) hEJ

/-- **Summed direct Poincaré near-exterior bound** (`int:K-bound2` at `U = D * B`, `r = e`,
Theorem INT-6, `int:int-spin`, line 215):
for `B > 0`, `D ≥ 1`, `m ≥ 1`, and `|J| ≤ E ≤ D * B`,
`∑_{J₀ ∈ rows} |(K η_{J₀})(E, J)| ≤ 4 exp(4 π e √D B - 2 m) · rowFamilyTV rows σ μ`. -/
theorem sum_abs_poincOpSigned_near_le {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D)
    (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0))
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) (hEDB : E ≤ D * B) :
    ∑ J0 ∈ rows, |poincOpSigned J0 (σ J0) (μ J0) E J| ≤
      4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
        rowFamilyTV rows σ μ := by
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hU : 0 < D * B := mul_pos hD_pos hB
  have hr : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hq : (E / (D * B)) ^ m ≤ 1 :=
    pow_le_one₀ (div_nonneg hE_nn hU.le) ((div_le_one hU).mpr hEDB)
  have hexp := moment_exp_simplify hB.le hD_pos.le m
  unfold rowFamilyTV
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J0 hJ0 => ?_
  have := hσ_fin J0 hJ0
  have := hμ_fin J0 hJ0
  have htv_nn : 0 ≤ (σ J0).real Set.univ + (μ J0).real Set.univ :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  have hmom_b := abs_poincOpSigned_le_moment J0 hB.le (hsp J0 hJ0) (hsm J0 hJ0) hm
    (hmom J0 hJ0) hU hr hEJ hEDB
  calc |poincOpSigned J0 (σ J0) (μ J0) E J|
      ≤ 4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt (B * (D * B))) *
          (Real.exp 1 ^ (2 * m))⁻¹ * (E / (D * B)) ^ m *
          ((σ J0).real Set.univ + (μ J0).real Set.univ) := hmom_b
    _ = 4 * (Real.exp (4 * π * Real.exp 1 * Real.sqrt (B * (D * B))) *
          (Real.exp 1 ^ (2 * m))⁻¹) * (E / (D * B)) ^ m *
          ((σ J0).real Set.univ + (μ J0).real Set.univ) := by ring
    _ = (E / (D * B)) ^ m *
          (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
          ((σ J0).real Set.univ + (μ J0).real Set.univ)) := by rw [hexp]; ring
    _ ≤ 1 * (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
          ((σ J0).real Set.univ + (μ J0).real Set.univ)) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
    _ = 4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
          ((σ J0).real Set.univ + (μ J0).real Set.univ) := one_mul _

/-- Common decomposition of the summed exterior composite-repair density into the summed direct
term and the summed inversion term (`int:lat-r-bound`). -/
lemma sum_abs_compositeRepairOmegaDensity_exterior_le_direct_add_inv
    {B : ℝ} (hB : 2 ≤ B) (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0))
    {E : ℝ} {J : ℤ} (hBE : B < E) (hEJ : |(J : ℝ)| < E) :
    ∑ J0 ∈ rows, |compositeRepairOmegaDensity B J0 (σ J0) (μ J0) E J| ≤
      (∑ J0 ∈ rows, |poincOpSigned J0 (σ J0) (μ J0) E J|) +
        Real.exp (bandInverseC * B) * Real.sqrt E *
          (∑ J0 ∈ rows, ∫ x, |leakageBandDensity B J0 (σ J0) (μ J0) x| ∂(bandMeasure B)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J0 hJ0 => ?_
  have := hσ_fin J0 hJ0
  have := hμ_fin J0 hJ0
  exact abs_compositeRepairOmegaDensity_exterior_le hB J0 (hsp J0 hJ0) (hsm J0 hJ0) hm
    (hmom J0 hJ0) hBE hEJ

/-- **Summed exterior composite-repair density bound, far regime (Item 2, `E ≥ D * B`)**
(Theorem INT-6, `int:int-spin`, lines 211--220; `int:K-bound`, `int:lat-r-bound`):
for `B ≥ 2`, `D ≥ 1`, `E > B`, `|J| < E` (used on `E ≥ D * B`),
`∑ |compositeRepairOmegaDensity B J₀ (σ J₀) (μ J₀) E J| ≤
  16 π √(2 B E) N + exp(bandInverseC * B) √E · (4 (2 B + 1) exp(4 π e √D B - 2 m) N)`. -/
theorem sum_abs_compositeRepairOmegaDensity_exterior_far_le
    {B D : ℝ} (hB : 2 ≤ B) (hD : 1 ≤ D)
    (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0))
    {E : ℝ} {J : ℤ} (hBE : B < E) (hEJ : |(J : ℝ)| < E) :
    ∑ J0 ∈ rows, |compositeRepairOmegaDensity B J0 (σ J0) (μ J0) E J| ≤
      16 * π * Real.sqrt (2 * B * E) * rowFamilyTV rows σ μ +
        Real.exp (bandInverseC * B) * Real.sqrt E *
          (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
            rowFamilyTV rows σ μ) := by
  have hB_pos : 0 < B := by linarith
  have h1 := sum_abs_compositeRepairOmegaDensity_exterior_le_direct_add_inv hB rows σ μ
    hσ_fin hμ_fin hsp hsm hm hmom hBE hEJ
  have hdir := sum_abs_poincOpSigned_le hB_pos.le rows σ μ hσ_fin hμ_fin hsp hsm hm hmom hEJ.le
  have hleak := sum_integral_abs_leakageBandDensity_le hB_pos hD rows σ μ hσ_fin hμ_fin
    hsp hsm hm hmom
  exact h1.trans (add_le_add hdir (mul_le_mul_of_nonneg_left hleak (by positivity)))

/-- **Summed exterior composite-repair density bound, near regime (Item 2, `B < E ≤ D * B`)**
(Theorem INT-6, `int:int-spin`, lines 215--220; `int:K-bound2`, `int:lat-r-bound`):
for `B ≥ 2`, `D ≥ 1`, `B < E ≤ D * B`, `|J| < E`,
`∑ |compositeRepairOmegaDensity B J₀ (σ J₀) (μ J₀) E J| ≤
  4 exp(4 π e √D B - 2 m) N + exp(bandInverseC * B) √E · (4 (2 B + 1) exp(4 π e √D B - 2 m) N)`. -/
theorem sum_abs_compositeRepairOmegaDensity_exterior_near_le
    {B D : ℝ} (hB : 2 ≤ B) (hD : 1 ≤ D)
    (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0))
    {E : ℝ} {J : ℤ} (hBE : B < E) (hEDB : E ≤ D * B) (hEJ : |(J : ℝ)| < E) :
    ∑ J0 ∈ rows, |compositeRepairOmegaDensity B J0 (σ J0) (μ J0) E J| ≤
      4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * rowFamilyTV rows σ μ +
        Real.exp (bandInverseC * B) * Real.sqrt E *
          (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
            rowFamilyTV rows σ μ) := by
  have hB_pos : 0 < B := by linarith
  have h1 := sum_abs_compositeRepairOmegaDensity_exterior_le_direct_add_inv hB rows σ μ
    hσ_fin hμ_fin hsp hsm hm hmom hBE hEJ
  have hdir := sum_abs_poincOpSigned_near_le hB_pos hD rows σ μ hσ_fin hμ_fin hsp hsm hm hmom
    hEJ.le hEDB
  have hleak := sum_integral_abs_leakageBandDensity_le hB_pos hD rows σ μ hσ_fin hμ_fin
    hsp hsm hm hmom
  exact h1.trans (add_le_add hdir (mul_le_mul_of_nonneg_left hleak (by positivity)))

/-- **Summed exterior composite-repair density bound, combined near/far split (Item 2)**
(Theorem INT-6, `int:int-spin`, lines 211--220):
for `B ≥ 2`, `D ≥ 1`, `E > B`, `|J| < E`, combines the `int:K-bound2` near bound on `B < E ≤ D B`
and the `int:K-bound` far bound on `E > D B` with the `int:band-inverse` inversion term. -/
theorem sum_abs_compositeRepairOmegaDensity_exterior_split_le
    {B D : ℝ} (hB : 2 ≤ B) (hD : 1 ≤ D)
    (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0))
    {E : ℝ} {J : ℤ} (hBE : B < E) (hEJ : |(J : ℝ)| < E) :
    ∑ J0 ∈ rows, |compositeRepairOmegaDensity B J0 (σ J0) (μ J0) E J| ≤
      (if E ≤ D * B then
          4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
            rowFamilyTV rows σ μ
        else
          16 * π * Real.sqrt (2 * B * E) * rowFamilyTV rows σ μ) +
        Real.exp (bandInverseC * B) * Real.sqrt E *
          (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) *
            rowFamilyTV rows σ μ) := by
  split_ifs with hnear
  · exact sum_abs_compositeRepairOmegaDensity_exterior_near_le hB hD rows σ μ
      hσ_fin hμ_fin hsp hsm hm hmom hBE hnear hEJ
  · exact sum_abs_compositeRepairOmegaDensity_exterior_far_le hB hD rows σ μ
      hσ_fin hμ_fin hsp hsm hm hmom hBE hEJ

/-! ## Section 4: Specializations to `LatticePreRepairStep` -/

/-- Specialization of the summed band leakage bound (Item 1) to `LatticePreRepairStep`. -/
theorem LatticePreRepairStep.sum_integral_abs_leakageBandDensity_le
    {T δ D : ℝ} {j m : ℕ} {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (hB : 0 < T + ((j + 2 : ℕ) : ℝ)) (hD : 1 ≤ D) (hm : 1 ≤ m) :
    ∑ J0 ∈ activeRows T j,
        ∫ x, |leakageBandDensity (T + ((j + 2 : ℕ) : ℝ)) J0 (P.σ_row J0) (P.μ_row J0) x|
          ∂(bandMeasure (T + ((j + 2 : ℕ) : ℝ))) ≤
      4 * (2 * (T + ((j + 2 : ℕ) : ℝ)) + 1) *
        Real.exp (4 * π * Real.exp 1 * Real.sqrt D * (T + ((j + 2 : ℕ) : ℝ)) - 2 * (m : ℝ)) *
        rowFamilyTV (activeRows T j) P.σ_row P.μ_row :=
  Lattice.sum_integral_abs_leakageBandDensity_le hB hD (activeRows T j) P.σ_row P.μ_row
    P.σ_row_fin P.μ_row_fin P.row_ae_band_σ P.row_ae_band_μ hm P.row_power_moments

/-- Specialization of the summed exterior near/far bound (Item 2) to `LatticePreRepairStep`. -/
theorem LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_exterior_split_le
    {T δ D : ℝ} {j m : ℕ} {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (hB : 2 ≤ T + ((j + 2 : ℕ) : ℝ)) (hD : 1 ≤ D) (hm : 1 ≤ m)
    {E : ℝ} {J : ℤ} (hBE : T + ((j + 2 : ℕ) : ℝ) < E) (hEJ : |(J : ℝ)| < E) :
    ∑ J0 ∈ activeRows T j,
        |compositeRepairOmegaDensity (T + ((j + 2 : ℕ) : ℝ)) J0 (P.σ_row J0) (P.μ_row J0) E J| ≤
      (if E ≤ D * (T + ((j + 2 : ℕ) : ℝ)) then
          4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * (T + ((j + 2 : ℕ) : ℝ)) - 2 * (m : ℝ)) *
            rowFamilyTV (activeRows T j) P.σ_row P.μ_row
        else
          16 * π * Real.sqrt (2 * (T + ((j + 2 : ℕ) : ℝ)) * E) *
            rowFamilyTV (activeRows T j) P.σ_row P.μ_row) +
        Real.exp (bandInverseC * (T + ((j + 2 : ℕ) : ℝ))) * Real.sqrt E *
          (4 * (2 * (T + ((j + 2 : ℕ) : ℝ)) + 1) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt D * (T + ((j + 2 : ℕ) : ℝ)) - 2 * (m : ℝ)) *
            rowFamilyTV (activeRows T j) P.σ_row P.μ_row) :=
  Lattice.sum_abs_compositeRepairOmegaDensity_exterior_split_le hB hD (activeRows T j)
    P.σ_row P.μ_row P.σ_row_fin P.μ_row_fin P.row_ae_band_σ P.row_ae_band_μ hm
    P.row_power_moments hBE hEJ

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.integral_abs_leakageBandDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.integral_abs_leakageBandDensity_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.sum_integral_abs_leakageBandDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.sum_integral_abs_leakageBandDensity_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_poincOpSigned_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_poincOpSigned_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_poincOpSigned_near_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_poincOpSigned_near_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_exterior_far_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_exterior_far_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_exterior_near_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_exterior_near_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_exterior_split_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_exterior_split_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_integral_abs_leakageBandDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_integral_abs_leakageBandDensity_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_exterior_split_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_exterior_split_le

end FormalResearch.ModularBootstrap.Integrality.Lattice
