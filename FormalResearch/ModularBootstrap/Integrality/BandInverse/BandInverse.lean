module

public import FormalResearch.ModularBootstrap.Integrality.BandInverse.BandOperator
public import FormalResearch.ModularBootstrap.Integrality.Kernel.PoincareIdent

/-!
# Density-only band inversion `D_B` and composite repair (`int:lat-repair`, `int:band-inverse`)

Formalisation of the density-only band inverse `D_B(f λ_B) = (I + K) R_B(g λ_B)` (where
`g = bandNeumann B f` solves `g + T g = f`) and the composite repair `D̃_B η` from Lemma INT-5C
(`int:lat-repair`) in `CFT/modular_bootstrap/paper/integrality_lattice.tex` (lines 119–171) and
`CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md` ("Smaller Lean target: bounded densities on a
finite band measure").

Main results (for `B ≥ 2` and any bounded measurable band density `f : ℤ × ℝ → ℝ`):
1. **Linearity** of the Neumann solution `bandNeumann` and band inverse `bandInverseOmegaDensity`
   (`bandNeumann_add`, `bandNeumann_neg`, `bandInverseOmegaDensity_add`,
   `bandInverseOmegaDensity_neg`).
2. **Band equality** (`[D_B(f λ_B)]_{≤ B} = f λ_B`):
   - pointwise on the open band `|J| < E < B` (`bandInverseOmegaDensity_eq_on_band_lt`),
   - `omegaMeasure J`-a.e. on `E ≤ B` (`bandInverseOmegaDensity_ae_eq_on_band`), including
     at `E = B` since the buffer has no atom at `B`,
   - exact pairing equality on `E ≤ B` (`bandInverseOmegaDensity_setIntegral_band_eq`).
3. **Exterior bound (`int:band-inverse`)**: for `B < E`, `|J| < E`, with explicit absolute
   constant `bandInverseC = 6 K₀ + 3 = 12 π e³ √2 + 15`,
   `|bandInverseOmegaDensity B f E J| ≤ exp(bandInverseC * B) * √E * ∫ |f| ∂λ_B`
   (`abs_bandInverseOmegaDensity_exterior_le`).
4. **No atoms** (`nullSingletonClass_bandInverseMeasurePos`/`Neg`, origin measure zero).
5. **Exact `PSL(2, ℤ)` crossing and absolute joint-Laplace convergence** for all real
   `β_L, β_R > 0`:
   `∑' J, ∫ E in Ioi |J|, X_{β_L, β_R}((E+J)/2, (E-J)/2) * (D_B[f](E, J) / √(E² - J²)) = 0`
   (`bandInverse_crossing`, `bandInverse_crossing_omegaMeasure`, `bandInverse_jointLaplace_abs_conv`).
6. **Composite repair `D̃_B η` for INT-6**: confirms directly that for any single-row seed
   `η = ηp - ηm` on `[|J₀|, B]` annihilating moments `j < m` (`m ≥ 1`), the band leakage
   `f = (B / E) (K η)|_{B_B}` is bounded measurable (`leakageBandDensity_isBoundedMeasurable`),
   so INT-6 only ever invokes the density-only inverse `D_B`; the resulting composite repair
   vanishes on the open band (`compositeRepairOmegaDensity_eq_zero_on_band_lt`), obeys exact
   crossing (`compositeRepair_crossing`), and satisfies the exterior bound `int:lat-r-bound`
   (`abs_compositeRepairOmegaDensity_exterior_le`).
-/

@[expose] public section

open Real MeasureTheory Set Finset Filter
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.BandInverse

open FormalResearch.ModularBootstrap.Integrality.BandRepair
open FormalResearch.ModularBootstrap.Integrality.Kernel

/-! ## Section 1: Linearity of `bandNeumann` and definition of `D_B(f λ_B)` -/

/-- Additivity of the Neumann solution `bandNeumann B` on bounded measurable densities. -/
theorem bandNeumann_add {B : ℝ} (hB : 2 ≤ B) {f₁ f₂ : ℤ × ℝ → ℝ}
    (hf₁ : IsBoundedMeasurable f₁) (hf₂ : IsBoundedMeasurable f₂) :
    bandNeumann B (f₁ + f₂) = bandNeumann B f₁ + bandNeumann B f₂ := by
  have hg₁ := bandNeumann_isBoundedMeasurable hB hf₁
  have hg₂ := bandNeumann_isBoundedMeasurable hB hf₂
  obtain ⟨M₁, hM₁0, hM₁⟩ := hf₁.exists_nonneg_bound
  obtain ⟨M₂, hM₂0, hM₂⟩ := hf₂.exists_nonneg_bound
  have hsol₁ := (bandNeumann_spec hB hf₁.1 hM₁0 hM₁).2.2.2.2.1
  have hsol₂ := (bandNeumann_spec hB hf₂.1 hM₂0 hM₂).2.2.2.2.1
  have hf12 := hf₁.add hf₂
  obtain ⟨M12, hM120, hM12⟩ := hf12.exists_nonneg_bound
  have huniq := (bandNeumann_spec hB hf12.1 hM120 hM12).2.2.2.2.2
  symm
  refine huniq (bandNeumann B f₁ + bandNeumann B f₂) (hg₁.add hg₂) fun x => ?_
  rw [Pi.add_apply, bandOp_add (by linarith) hg₁ hg₂ x, Pi.add_apply]
  linarith [hsol₁ x, hsol₂ x]

/-- Negation linearity of the Neumann solution `bandNeumann B` on bounded measurable densities. -/
theorem bandNeumann_neg {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ} (hf : IsBoundedMeasurable f) :
    bandNeumann B (-f) = -bandNeumann B f := by
  have hg := bandNeumann_isBoundedMeasurable hB hf
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  have hsol := (bandNeumann_spec hB hf.1 hM0 hM).2.2.2.2.1
  have hfn := hf.neg
  obtain ⟨Mn, hMn0, hMn⟩ := hfn.exists_nonneg_bound
  have huniq := (bandNeumann_spec hB hfn.1 hMn0 hMn).2.2.2.2.2
  symm
  refine huniq (-bandNeumann B f) hg.neg fun x => ?_
  rw [Pi.neg_apply, bandOp_neg B _ x, Pi.neg_apply]
  linarith [hsol x]

/-- The `dω_J`-density of the density-only band inverse `D_B(f λ_B) = (I + K) R_B(g λ_B)`
on `E > |J|`, where `g = bandNeumann B f` (Lemma INT-5C, `int:lat-repair`, line 170):
1. band term `(E / B) g(J, √(E² - J²))` on `|J| < B` and `E ≤ B`,
2. converted buffer term `√(E² - J²) · H_B(g_J λ_{B,J})(E)` on `|J| < B` (supported on `[B, 2 B)`),
3. Poincaré term `(K R_B(g λ_B))(E, J) = poincBuffered B (bandM B) g E J`. -/
noncomputable def bandInverseOmegaDensity (B : ℝ) (f : ℤ × ℝ → ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  (if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E) else 0) +
  (if |(J : ℝ)| < B then
    Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B (bandM B) (bandNeumann B f) J E
  else 0) +
  poincBuffered B (bandM B) (bandNeumann B f) E J

/-- Additivity of `bandInverseOmegaDensity` on bounded measurable band densities (for `|J| ≤ E`). -/
theorem bandInverseOmegaDensity_add {B : ℝ} (hB : 2 ≤ B) {f₁ f₂ : ℤ × ℝ → ℝ}
    (hf₁ : IsBoundedMeasurable f₁) (hf₂ : IsBoundedMeasurable f₂)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    bandInverseOmegaDensity B (f₁ + f₂) E J =
      bandInverseOmegaDensity B f₁ E J + bandInverseOmegaDensity B f₂ E J := by
  have hB_pos : 0 < B := by linarith
  have hm : 1 ≤ bandM B := one_le_bandM hB_pos
  have hg₁ := bandNeumann_isBoundedMeasurable hB hf₁
  have hg₂ := bandNeumann_isBoundedMeasurable hB hf₂
  unfold bandInverseOmegaDensity
  rw [bandNeumann_add hB hf₁ hf₂, poincBuffered_add hB_pos hm hg₁ hg₂ hEJ]
  have hbuf : ∀ hJ : |(J : ℝ)| < B,
      rowBuffer B (bandM B) (bandNeumann B f₁ + bandNeumann B f₂) J E =
        rowBuffer B (bandM B) (bandNeumann B f₁) J E +
          rowBuffer B (bandM B) (bandNeumann B f₂) J E := fun hJ => by
    unfold rowBuffer
    have hd : rowDensityE (bandNeumann B f₁ + bandNeumann B f₂) J =
        rowDensityE (bandNeumann B f₁) J + rowDensityE (bandNeumann B f₂) J := by
      ext E'; rfl
    rw [hd]
    exact bufferDensityOfFunc_add hB_pos hm (rowDensityE_integrable hg₁ J)
      (rowDensityE_integrable hg₂ J) (ae_bandRowMeasureE_scaled hJ) E
  by_cases hJ : |(J : ℝ)| < B
  · by_cases hEB : E ≤ B
    · simp only [hJ, hEB, and_self, ↓reduceIte, Pi.add_apply, hbuf hJ]; ring
    · simp only [hJ, hEB, and_false, ↓reduceIte, hbuf hJ]; ring
  · simp only [hJ, false_and, ↓reduceIte]; ring

/-- Negation linearity of `bandInverseOmegaDensity` on bounded measurable band densities. -/
theorem bandInverseOmegaDensity_neg {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) (E : ℝ) (J : ℤ) :
    bandInverseOmegaDensity B (-f) E J = -bandInverseOmegaDensity B f E J := by
  unfold bandInverseOmegaDensity
  rw [bandNeumann_neg hB hf, poincBuffered_neg]
  have hbuf : rowBuffer B (bandM B) (-bandNeumann B f) J E =
      -rowBuffer B (bandM B) (bandNeumann B f) J E := by
    unfold rowBuffer
    have hd : rowDensityE (-bandNeumann B f) J = -rowDensityE (bandNeumann B f) J := by
      ext E'; rfl
    rw [hd]
    exact bufferDensityOfFunc_neg B (bandM B) (bandRowMeasureE B J)
      (rowDensityE (bandNeumann B f) J) E
  rw [hbuf]
  by_cases hJ : |(J : ℝ)| < B
  · by_cases hEB : E ≤ B
    · simp only [hJ, hEB, and_self, ↓reduceIte, Pi.neg_apply]; ring
    · simp only [hJ, hEB, and_false, ↓reduceIte]; ring
  · simp only [hJ, false_and, ↓reduceIte]; ring

/-! ## Section 2: Band equality (`[D_B(f λ_B)]_{≤ B} = f λ_B`) -/

/-- **Pointwise band equality on `|J| < E < B`** (Lemma INT-5C, `int:lat-repair`, line 170):
in the open band `E < B`, the buffer vanishes and `(I + T) g = f` gives
`bandInverseOmegaDensity B f E J = (E / B) f(J, √(E² - J²))` (the `dω_J`-density of `f λ_B`). -/
theorem bandInverseOmegaDensity_eq_on_band_lt {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) {J : ℤ} {E : ℝ} (hEJ : |(J : ℝ)| < E) (hEB : E < B) :
    bandInverseOmegaDensity B f E J = (E / B) * f (J, tOfEnergy J E) := by
  have hB_pos : 0 < B := by linarith
  have hm : 1 ≤ bandM B := one_le_bandM hB_pos
  have hJ : |(J : ℝ)| < B := hEJ.trans hEB
  have hnot_buf : E ∉ Ico B (2 * B) := fun h => not_lt_of_ge h.1 hEB
  have hbuf0 : rowBuffer B (bandM B) (bandNeumann B f) J E = 0 :=
    bufferDensityOfFunc_eq_zero_of_notMem hB_pos hm _ _ hnot_buf
  unfold bandInverseOmegaDensity
  simp only [hJ, hEB.le, and_self, ↓reduceIte, hbuf0, mul_zero, add_zero]
  exact bandNeumann_eq_on_band_E hB hf hJ hEJ hEB.le

/-- **Almost-everywhere band equality on `E ≤ B` (including `E = B`)** (Lemma INT-5C,
`int:lat-repair`, line 170): for every active row `|J| < B`, the `dω_J`-density of `D_B(f λ_B)`
agrees with `(E / B) f(J, √(E² - J²))` `(omegaMeasure J)|_{(-∞, B]}`-a.e. (the endpoint `E = B`
is a null singleton under `omegaMeasure J`). -/
theorem bandInverseOmegaDensity_ae_eq_on_band {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) {J : ℤ} :
    ∀ᵐ E ∂((omegaMeasure J).restrict (Iic B)),
      bandInverseOmegaDensity B f E J = (E / B) * f (J, tOfEnergy J E) := by
  have hIoi : ∀ᵐ E ∂(omegaMeasure J), |(J : ℝ)| < E := by
    unfold omegaMeasure
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
  have hIoi_r : ∀ᵐ E ∂((omegaMeasure J).restrict (Iic B)), |(J : ℝ)| < E :=
    ae_restrict_of_ae hIoi
  have hIic : ∀ᵐ E ∂((omegaMeasure J).restrict (Iic B)), E ≤ B :=
    ae_restrict_mem measurableSet_Iic
  have hneB : ∀ᵐ E ∂((omegaMeasure J).restrict (Iic B)), E ≠ B := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬E ≠ B} = {B} := by ext E; simp
    rw [hset]
    exact le_antisymm
      ((Measure.restrict_le_self _).trans_eq ((nullSingletonClass_omegaMeasure J).measure_singleton B))
      bot_le
  filter_upwards [hIoi_r, hIic, hneB] with E hEJ hEB hne
  exact bandInverseOmegaDensity_eq_on_band_lt hB hf hEJ (lt_of_le_of_ne hEB hne)

/-- **Exact band pairing equality on `E ≤ B`** (Lemma INT-5C, `int:lat-repair`, line 170):
for every active row `|J| < B` and any function `φ : ℝ → ℝ`, integrating `φ` against
`D_B(f λ_B)` on `(|J|, B]` equals `∫ E, φ E * f(J, √(E² - J²)) ∂λ_{B,J}`. -/
theorem bandInverseOmegaDensity_setIntegral_band_eq {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) {J : ℤ} (hJ : |(J : ℝ)| < B) (φ : ℝ → ℝ) :
    ∫ E in Ioc |(J : ℝ)| B,
        φ E * (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
      ∫ E, φ E * rowDensityE f J E ∂(bandRowMeasureE B J) := by
  rw [integral_bandRowMeasureE_eq_setIntegral hJ]
  have hvol_B : ∀ᵐ E ∂(volume : Measure ℝ), E ≠ B := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬E ≠ B} = {B} := by ext E; simp
    rw [hset]
    exact Real.volume_singleton
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hvol_B] with E hne hE
  rw [bandInverseOmegaDensity_eq_on_band_lt hB hf hE.1 (lt_of_le_of_ne hE.2 hne), rowDensityE]
  ring

/-! ## Section 3: Exterior bound `int:band-inverse` (`E > B`, `E > |J|`) -/

/-- Explicit absolute exponential constant `C = 6 K₀ + 3 = 12 π e³ √2 + 15` for the exterior
bound `int:band-inverse` in Lemma INT-5C (`int:lat-repair`, lines 122–124, 170). -/
noncomputable def bandInverseC : ℝ :=
  6 * bandK0 + 3

lemma bandInverseC_pos : 0 < bandInverseC := by
  unfold bandInverseC; linarith [bandK0_pos]

/-- Explicit exterior bound before absorbing polynomial factors into `exp(C B)`:
for `B ≥ 2`, `E > B`, `E > |J|`,
`|D_B[f](E, J)| ≤ (4 m + 128 π √B) e^{4m} √E ∫ |f| ∂λ_B`. -/
theorem abs_bandInverseOmegaDensity_exterior_le_explicit {B : ℝ} (hB : 2 ≤ B)
    {f : ℤ × ℝ → ℝ} (hf : IsBoundedMeasurable f)
    {J : ℤ} {E : ℝ} (hBE : B < E) (hEJ : |(J : ℝ)| < E) :
    |bandInverseOmegaDensity B f E J| ≤
      (4 * (bandM B : ℝ) + 128 * π * Real.sqrt B) *
        Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E * ∫ x, |f x| ∂(bandMeasure B) := by
  have hB_pos : 0 < B := by linarith
  have hm : 1 ≤ bandM B := one_le_bandM hB_pos
  have hg := bandNeumann_isBoundedMeasurable hB hf
  have htv_g : ∫ x, |bandNeumann B f x| ∂(bandMeasure B) ≤ 2 * ∫ x, |f x| ∂(bandMeasure B) :=
    bandNeumann_integral_abs_le hB hf
  have hint_f_nn : 0 ≤ ∫ x, |f x| ∂(bandMeasure B) := integral_nonneg fun _ => abs_nonneg _
  have hsqrtE_ge1 : (1 : ℝ) ≤ Real.sqrt E := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt E := Real.sqrt_le_sqrt (by linarith)
  have hnot_le : ¬(E ≤ B) := not_le.mpr hBE
  unfold bandInverseOmegaDensity
  simp only [hnot_le, and_false, ↓reduceIte, zero_add]
  -- Bound 1: buffer `dω_J`-density ≤ 4 m exp(4 m) ∫ |f| ∂λ_B.
  have hbuf_le :
      |if |(J : ℝ)| < B then
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B (bandM B) (bandNeumann B f) J E
        else 0| ≤
      4 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E *
        ∫ x, |f x| ∂(bandMeasure B) := by
    by_cases hJ : |(J : ℝ)| < B
    · simp only [hJ, ↓reduceIte, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := bufferDensityOfFunc_omega_abs_le hB_pos hm (rowDensityE_integrable hg J)
        (ae_bandRowMeasureE_scaled hJ) (J : ℝ) E
      have hrow_le_sum :
          ∫ E', |rowDensityE (bandNeumann B f) J E'| ∂(bandRowMeasureE B J) ≤
            ∫ x, |bandNeumann B f x| ∂(bandMeasure B) := by
        rw [integral_bandMeasure_abs_eq_sum_rowDensityE hg]
        exact Finset.single_le_sum
          (f := fun J' => ∫ E', |rowDensityE (bandNeumann B f) J' E'| ∂(bandRowMeasureE B J'))
          (fun J' _ => integral_nonneg fun _ => abs_nonneg _) (mem_bandRows_iff.mpr hJ)
      have h2m_nn : 0 ≤ 2 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) := by positivity
      calc Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * |rowBuffer B (bandM B) (bandNeumann B f) J E|
          ≤ 2 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) *
              ∫ E', |rowDensityE (bandNeumann B f) J E'| ∂(bandRowMeasureE B J) := h1
        _ ≤ 2 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) *
              ∫ x, |bandNeumann B f x| ∂(bandMeasure B) :=
            mul_le_mul_of_nonneg_left hrow_le_sum h2m_nn
        _ ≤ 2 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) *
              (2 * ∫ x, |f x| ∂(bandMeasure B)) :=
            mul_le_mul_of_nonneg_left htv_g h2m_nn
        _ = 4 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) * 1 *
              ∫ x, |f x| ∂(bandMeasure B) := by ring
        _ ≤ 4 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E *
              ∫ x, |f x| ∂(bandMeasure B) := by
            gcongr
    · simp only [hJ, ↓reduceIte, abs_zero]
      positivity
  -- Bound 2: Poincaré correction ≤ 128 π √B e^{4m} √E ∫ |f| ∂λ_B.
  have hpoinc_le :
      |poincBuffered B (bandM B) (bandNeumann B f) E J| ≤
      128 * π * Real.sqrt B * Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E *
        ∫ x, |f x| ∂(bandMeasure B) := by
    have hK := abs_poincBuffered_le_global hB_pos hm hg hEJ.le
    have hsqrtBE : Real.sqrt (B * E) = Real.sqrt B * Real.sqrt E :=
      Real.sqrt_mul hB_pos.le E
    have hfac_nn : 0 ≤ 64 * π * Real.sqrt (B * E) * Real.exp (4 * (bandM B : ℝ)) := by positivity
    calc |poincBuffered B (bandM B) (bandNeumann B f) E J|
        ≤ 64 * π * Real.sqrt (B * E) * Real.exp (4 * (bandM B : ℝ)) *
            ∫ x, |bandNeumann B f x| ∂(bandMeasure B) := hK
      _ ≤ 64 * π * Real.sqrt (B * E) * Real.exp (4 * (bandM B : ℝ)) *
            (2 * ∫ x, |f x| ∂(bandMeasure B)) :=
          mul_le_mul_of_nonneg_left htv_g hfac_nn
      _ = 128 * π * Real.sqrt B * Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E *
            ∫ x, |f x| ∂(bandMeasure B) := by rw [hsqrtBE]; ring
  calc |(if |(J : ℝ)| < B then
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B (bandM B) (bandNeumann B f) J E
          else 0) + poincBuffered B (bandM B) (bandNeumann B f) E J|
      ≤ |if |(J : ℝ)| < B then
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B (bandM B) (bandNeumann B f) J E
          else 0| + |poincBuffered B (bandM B) (bandNeumann B f) E J| := abs_add_le _ _
    _ ≤ 4 * (bandM B : ℝ) * Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E *
            ∫ x, |f x| ∂(bandMeasure B) +
          128 * π * Real.sqrt B * Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E *
            ∫ x, |f x| ∂(bandMeasure B) := add_le_add hbuf_le hpoinc_le
    _ = (4 * (bandM B : ℝ) + 128 * π * Real.sqrt B) *
          Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E * ∫ x, |f x| ∂(bandMeasure B) := by ring

/-- **Exterior bound `int:band-inverse`** (Lemma INT-5C, `int:lat-repair`, equation
`int:band-inverse`, lines 122–124): for `B ≥ 2`, any bounded measurable band density `f`,
every `J : ℤ`, and every `E > max(B, |J|)`,
`|D_B[f](E, J)| ≤ exp(bandInverseC * B) * √E * ∫ |f| ∂λ_B`. -/
theorem abs_bandInverseOmegaDensity_exterior_le {B : ℝ} (hB : 2 ≤ B)
    {f : ℤ × ℝ → ℝ} (hf : IsBoundedMeasurable f)
    {J : ℤ} {E : ℝ} (hBE : B < E) (hEJ : |(J : ℝ)| < E) :
    |bandInverseOmegaDensity B f E J| ≤
      Real.exp (bandInverseC * B) * Real.sqrt E * ∫ x, |f x| ∂(bandMeasure B) := by
  have hexp_bound :
      (4 * (bandM B : ℝ) + 128 * π * Real.sqrt B) * Real.exp (4 * (bandM B : ℝ)) ≤
        Real.exp (bandInverseC * B) := by
    have hsqrtB_le : Real.sqrt B ≤ B := by
      calc Real.sqrt B ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = B := Real.sqrt_sq (by linarith)
    have hpi_lt : π < 4 := Real.pi_lt_four
    have h128_le : 128 * π * Real.sqrt B ≤ 4 * (bandM B : ℝ) := by
      have hK := bandK0_gt_128
      have hm := bandM_ge B
      have h1 : 128 * π * Real.sqrt B ≤ 128 * 4 * B := by
        have h1a : 128 * π ≤ 128 * 4 := by linarith
        exact mul_le_mul h1a hsqrtB_le (Real.sqrt_nonneg _) (by norm_num)
      nlinarith
    have hm3 : (3 : ℝ) ≤ (bandM B : ℝ) := by exact_mod_cast three_le_bandM hB
    have h8m_le : 8 * (bandM B : ℝ) ≤ Real.exp (2 * (bandM B : ℝ)) := by
      have h2m_nn : 0 ≤ 2 * (bandM B : ℝ) := by linarith
      have hsum := Real.sum_le_exp_of_nonneg h2m_nn 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hsum
      have hpoly : 8 * (bandM B : ℝ) ≤ 1 + 2 * (bandM B : ℝ) + (2 * (bandM B : ℝ)) ^ 2 / 2 := by
        nlinarith [sq_nonneg ((bandM B : ℝ) - 3)]
      linarith
    have h6m_le : 6 * (bandM B : ℝ) ≤ bandInverseC * B := by
      have hm_lt : (bandM B : ℝ) < bandK0 * B + 1 := bandM_lt_add_one (by linarith)
      unfold bandInverseC
      linarith
    calc (4 * (bandM B : ℝ) + 128 * π * Real.sqrt B) * Real.exp (4 * (bandM B : ℝ))
        ≤ (8 * (bandM B : ℝ)) * Real.exp (4 * (bandM B : ℝ)) := by
          gcongr; linarith
      _ ≤ Real.exp (2 * (bandM B : ℝ)) * Real.exp (4 * (bandM B : ℝ)) := by
          gcongr
      _ = Real.exp (6 * (bandM B : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (bandInverseC * B) := Real.exp_le_exp.mpr h6m_le
  have hint_f_nn : 0 ≤ ∫ x, |f x| ∂(bandMeasure B) := integral_nonneg fun _ => abs_nonneg _
  have h1 := abs_bandInverseOmegaDensity_exterior_le_explicit hB hf hBE hEJ
  calc |bandInverseOmegaDensity B f E J|
      ≤ (4 * (bandM B : ℝ) + 128 * π * Real.sqrt B) *
          Real.exp (4 * (bandM B : ℝ)) * Real.sqrt E * ∫ x, |f x| ∂(bandMeasure B) := h1
    _ ≤ Real.exp (bandInverseC * B) * Real.sqrt E * ∫ x, |f x| ∂(bandMeasure B) := by
        gcongr

/-! ## Section 4: Atomless 2D spectral measure `D_B(f λ_B)` (no atom at `(0, 0)`) -/

/-- Positive part of the row spectral measure `(D_B(f λ_B))_J` against `dω_J`. -/
noncomputable def bandInverseRowPos (B : ℝ) (f : ℤ × ℝ → ℝ) (J : ℤ) : Measure ℝ :=
  posPartMeasure (omegaMeasure J) (fun E => bandInverseOmegaDensity B f E J)

/-- Negative part of the row spectral measure `(D_B(f λ_B))_J` against `dω_J`. -/
noncomputable def bandInverseRowNeg (B : ℝ) (f : ℤ × ℝ → ℝ) (J : ℤ) : Measure ℝ :=
  negPartMeasure (omegaMeasure J) (fun E => bandInverseOmegaDensity B f E J)

/-- Positive part of the 2D spectral measure `D_B(f λ_B)` in `(t_L, t_R)` chiral coordinates. -/
noncomputable def bandInverseMeasurePos (B : ℝ) (f : ℤ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun J : ℤ => (bandInverseRowPos B f J).map (chiralMap J)

/-- Negative part of the 2D spectral measure `D_B(f λ_B)` in `(t_L, t_R)` chiral coordinates. -/
noncomputable def bandInverseMeasureNeg (B : ℝ) (f : ℤ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun J : ℤ => (bandInverseRowNeg B f J).map (chiralMap J)

private lemma nullSingletonClass_bandInverseRowPos (B : ℝ) (f : ℤ × ℝ → ℝ) (J : ℤ) :
    NullSingletonClass (bandInverseRowPos B f J) :=
  ⟨fun x => withDensity_absolutelyContinuous _ _ ((nullSingletonClass_omegaMeasure J).measure_singleton x)⟩

private lemma nullSingletonClass_bandInverseRowNeg (B : ℝ) (f : ℤ × ℝ → ℝ) (J : ℤ) :
    NullSingletonClass (bandInverseRowNeg B f J) :=
  ⟨fun x => withDensity_absolutelyContinuous _ _ ((nullSingletonClass_omegaMeasure J).measure_singleton x)⟩

/-- **No atoms (in particular none at `(0, 0)`)** for `D_B(f λ_B)` (Lemma INT-5C,
`int:lat-repair`, lines 121, 170). -/
theorem bandInverseMeasure_origin_eq_zero (B : ℝ) (f : ℤ × ℝ → ℝ) :
    bandInverseMeasurePos B f {(0, 0)} = 0 ∧ bandInverseMeasureNeg B f {(0, 0)} = 0 := by
  have hhelper : ∀ (μ : ℤ → Measure ℝ), (∀ J, NullSingletonClass (μ J)) →
      (Measure.sum fun J : ℤ => (μ J).map (chiralMap J)) {(0, 0)} = 0 := by
    intro μ hμ
    rw [Measure.sum_apply _ (MeasurableSet.singleton (0, 0))]
    have h0 : ∀ J : ℤ, ((μ J).map (chiralMap J)) {(0, 0)} = 0 := fun J => by
      rw [Measure.map_apply (measurable_chiralMap J) (MeasurableSet.singleton (0, 0))]
      by_cases hne : ((chiralMap J) ⁻¹' {(0, 0)}).Nonempty
      · obtain ⟨E0, hE0⟩ := hne
        have hsub : (chiralMap J) ⁻¹' {(0, 0)} = {E0} := by
          ext E
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hE0 ⊢
          exact ⟨fun hE => injective_chiralMap J (hE.trans hE0.symm), fun hE => hE ▸ hE0⟩
        rw [hsub]
        exact (hμ J).measure_singleton E0
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    simp [h0]
  exact ⟨hhelper _ (nullSingletonClass_bandInverseRowPos B f),
    hhelper _ (nullSingletonClass_bandInverseRowNeg B f)⟩

/-! ## Section 5: Joint-Laplace convergence and exact `PSL(2, ℤ)` crossing (`int:lat-repair`) -/

/-- Helper: `poincBufferedRow` is equal to `poincOpSigned` on the two-piece signed decomposition
of `R_B(h_{J'} λ_{B,J'})`, giving access to `jointLaplace_poincOpSigned_abs_conv` and
`spinThermalX_poincOpSigned_abs_conv`. -/
private lemma poincBufferedRow_abs_conv_aux {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {h : ℤ × ℝ → ℝ} (hh : IsBoundedMeasurable h) {J' : ℤ} (hJ' : |(J' : ℝ)| < B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ((∀ J : ℤ, IntegrableOn (fun E : ℝ =>
        Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
          (poincBufferedRow B m h J' E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
        (Ioi |(J : ℝ)|)) ∧
      (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
          (poincBufferedRow B m h J' E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|)) ∧
    ((∀ J : ℤ, IntegrableOn (fun E : ℝ =>
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (poincBufferedRow B m h J' E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
        (Ioi |(J : ℝ)|)) ∧
      (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        |Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (poincBufferedRow B m h J' E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|)) := by
  have hh_int := rowDensityE_integrable (B := B) hh J'
  have hb_int := rowBuffer_integrableOn hB hm hh hJ'
  have := isFiniteMeasure_posPartMeasure hh_int
  have := isFiniteMeasure_negPartMeasure hh_int
  have := isFiniteMeasure_posPartMeasure hb_int
  have := isFiniteMeasure_negPartMeasure hb_int
  have hzm : (posPartMeasure (bandRowMeasureE B J') (rowDensityE h J') +
        posPartMeasure (volume.restrict (Ico B (2 * B))) (rowBuffer B m h J')).real Set.univ =
      (negPartMeasure (bandRowMeasureE B J') (rowDensityE h J') +
        negPartMeasure (volume.restrict (Ico B (2 * B))) (rowBuffer B m h J')).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh_int (f := fun _ => 1) measurable_const
      (by simpa using hh_int)
    have h2 := integral_posPartMeasure_sub_negPartMeasure hb_int (f := fun _ => 1) measurable_const
      (by simpa using hb_int)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1 h2
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change (posPartMeasure _ _).real Set.univ + (posPartMeasure _ _).real Set.univ =
      (negPartMeasure _ _).real Set.univ + (negPartMeasure _ _).real Set.univ
    linarith [rowBuffer_zero_mass hB hm hh hJ']
  have hae_add : ∀ {α β : Measure ℝ} {p : ℝ → Prop},
      (∀ᵐ x ∂α, p x) → (∀ᵐ x ∂β, p x) → ∀ᵐ x ∂(α + β), p x := fun hα hβ => by
    rw [ae_iff, FunLike.coe_add, Pi.add_apply, ae_iff.mp hα, ae_iff.mp hβ, add_zero]
  have hsp : ∀ᵐ E' ∂(posPartMeasure (bandRowMeasureE B J') (rowDensityE h J') +
        posPartMeasure (volume.restrict (Ico B (2 * B))) (rowBuffer B m h J')),
      |(J' : ℝ)| ≤ E' ∧ E' ≤ 2 * B :=
    hae_add (ae_posPartMeasure (ae_bandRowMeasureE_le_two_mul hJ'))
      (ae_posPartMeasure (ae_restrict_Ico_buffer_support hJ'))
  have hsm : ∀ᵐ E' ∂(negPartMeasure (bandRowMeasureE B J') (rowDensityE h J') +
        negPartMeasure (volume.restrict (Ico B (2 * B))) (rowBuffer B m h J')),
      |(J' : ℝ)| ≤ E' ∧ E' ≤ 2 * B :=
    hae_add (ae_negPartMeasure (ae_bandRowMeasureE_le_two_mul hJ'))
      (ae_negPartMeasure (ae_restrict_Ico_buffer_support hJ'))
  have hB2 : |(J' : ℝ)| ≤ 2 * B := by linarith
  have hlap := jointLaplace_poincOpSigned_abs_conv J' (le_rfl : |(J' : ℝ)| ≤ |(J' : ℝ)|)
    hB2 hzm hsp hsm hL hR
  have hX := spinThermalX_poincOpSigned_abs_conv J' (le_rfl : |(J' : ℝ)| ≤ |(J' : ℝ)|)
    hB2 hzm hsp hsm hL hR
  have heq : ∀ E J, poincBufferedRow B m h J' E J =
      poincOpSigned J'
        (posPartMeasure (bandRowMeasureE B J') (rowDensityE h J') +
          posPartMeasure (volume.restrict (Ico B (2 * B))) (rowBuffer B m h J'))
        (negPartMeasure (bandRowMeasureE B J') (rowDensityE h J') +
          negPartMeasure (volume.restrict (Ico B (2 * B))) (rowBuffer B m h J')) E J :=
    fun E J => poincOpAddFunc_eq_poincOpSigned J' hh_int hb_int E J
  simpa only [heq] using And.intro hlap hX

/-- Helper: integrability of `w(E) * ((if |J| < B ∧ E ≤ B then (E/B) g(J, t) else 0) / √(E² - J²))`
on `Ioi |J|` for any continuous bounded weight `w` on `[|J|, B]`. -/
private lemma integrableOn_bandPiece {B : ℝ} (hB : 0 < B) {g : ℤ × ℝ → ℝ}
    (hg : IsBoundedMeasurable g) (J : ℤ) {w : ℝ → ℝ} (hw_cont : Continuous w) :
    IntegrableOn (fun E : ℝ =>
      w E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * g (J, tOfEnergy J E) else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) (Ioi |(J : ℝ)|) := by
  by_cases hJ : |(J : ℝ)| < B
  · obtain ⟨M, hM0, hM⟩ := hg.exists_nonneg_bound
    obtain ⟨W, hW⟩ := (isCompact_Icc (a := |(J : ℝ)|) (b := B)).exists_bound_of_continuousOn
      hw_cont.continuousOn
    set W₀ : ℝ := max W 0
    have hW₀_nn : 0 ≤ W₀ := le_max_right _ _
    have hbase : Integrable (fun _ : ℝ => W₀ * M) (bandRowMeasureE B J) := integrable_const _
    have hint_E : Integrable (fun E : ℝ => w E * rowDensityE g J E) (bandRowMeasureE B J) := by
      refine hbase.mono' (hw_cont.measurable.mul (rowDensityE_measurable hg.1 J)).aestronglyMeasurable ?_
      filter_upwards [ae_bandRowMeasureE hJ] with E hE
      rw [Real.norm_eq_abs, abs_mul]
      have hwE : |w E| ≤ W₀ := by
        have := hW E ⟨hE.1.le, hE.2⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul hwE (hM (J, tOfEnergy J E)) (abs_nonneg _) hW₀_nn
    rw [bandRowMeasureE_eq_weighted_omegaMeasure hJ] at hint_E
    have hdens : Measurable (fun E : ℝ => ENNReal.ofReal (E / B)) := by fun_prop
    rw [integrable_withDensity_iff_integrable_smul₀' hdens.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint_E
    have hint_on : IntegrableOn
        (fun E : ℝ => (ENNReal.ofReal (E / B)).toReal • (w E * rowDensityE g J E))
        (Ioc |(J : ℝ)| B) (omegaMeasure J) := hint_E
    rw [← integrable_indicator_iff measurableSet_Ioc] at hint_on
    rw [integrable_omegaMeasure_real_iff] at hint_on
    refine hint_on.congr_fun (fun E hE_gt => ?_) measurableSet_Ioi
    by_cases hEB : E ≤ B
    · have hE : E ∈ Ioc |(J : ℝ)| B := ⟨hE_gt, hEB⟩
      have hE_nn : 0 ≤ E := (abs_nonneg _).trans hE.1.le
      simp only [Set.indicator_of_mem hE, smul_eq_mul, hJ, hEB, and_self, ↓reduceIte,
        ENNReal.toReal_ofReal (div_nonneg hE_nn hB.le), rowDensityE]
      ring
    · have hE : E ∉ Ioc |(J : ℝ)| B := fun h => hEB h.2
      simp [hJ, hEB, hE]
  · have h0 : (fun E : ℝ => w E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * g (J, tOfEnergy J E)
        else 0) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) = fun _ => 0 := by
      ext E; simp [hJ]
    rw [h0]
    exact integrableOn_zero

/-- Helper: integrability of the buffer piece on `Ioi |J|`. -/
private lemma integrableOn_bufferPiece {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {g : ℤ × ℝ → ℝ} (hg : IsBoundedMeasurable g) (J : ℤ) {w : ℝ → ℝ} (hw_cont : Continuous w) :
    IntegrableOn (fun E : ℝ =>
      w E * ((if |(J : ℝ)| < B then
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B m g J E else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) (Ioi |(J : ℝ)|) := by
  by_cases hJ : |(J : ℝ)| < B
  · obtain ⟨W, hW⟩ := (isCompact_Icc (a := B) (b := 2 * B)).exists_bound_of_continuousOn
      hw_cont.continuousOn
    set W₀ : ℝ := max W 0
    have hbuf_int : Integrable (rowBuffer B m g J) (volume.restrict (Ico B (2 * B))) :=
      rowBuffer_integrableOn hB hm hg hJ
    have hint_Ico : IntegrableOn (fun E : ℝ => w E * rowBuffer B m g J E) (Ico B (2 * B)) volume := by
      refine (hbuf_int.abs.const_mul W₀).mono'
        (hw_cont.measurable.aestronglyMeasurable.mul hbuf_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with E hE
      rw [Real.norm_eq_abs, abs_mul]
      have hwE : |w E| ≤ W₀ := by
        have := hW E (Ico_subset_Icc_self hE)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hwE (abs_nonneg _)
    have hint_univ : Integrable (fun E : ℝ => (Ico B (2 * B)).indicator
        (fun E => w E * rowBuffer B m g J E) E) volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr hint_Ico
    refine hint_univ.integrableOn.congr_fun (fun E hE => ?_) measurableSet_Ioi
    have hsqrt_pos : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have hE' : |(J : ℝ)| < E := hE
      have hsq : (J : ℝ) ^ 2 < E ^ 2 := by
        rw [← sq_abs (J : ℝ)]
        exact sq_lt_sq' (by linarith [abs_nonneg (J : ℝ)]) hE'
      linarith
    by_cases hE_Ico : E ∈ Ico B (2 * B)
    · simp only [Set.indicator_of_mem hE_Ico, hJ, ↓reduceIte]
      rw [mul_div_cancel_left₀ _ hsqrt_pos.ne']
    · have h0 := bufferDensityOfFunc_eq_zero_of_notMem hB hm (bandRowMeasureE B J)
        (rowDensityE g J) hE_Ico
      simp only [Set.indicator_of_notMem hE_Ico, hJ, ↓reduceIte, rowBuffer, h0, mul_zero, zero_div]
  · have h0 : (fun E : ℝ => w E * ((if |(J : ℝ)| < B then
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B m g J E else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) = fun _ => 0 := by
      ext E; simp [hJ]
    rw [h0]
    exact integrableOn_zero

/-- Helper: exact integral identity for the band piece on `Ioi |J|` when `|J| < B`. -/
private lemma setIntegral_bandPiece_eq {B : ℝ} {g : ℤ × ℝ → ℝ} {J : ℤ} (hJ : |(J : ℝ)| < B)
    (w : ℝ → ℝ) :
    ∫ E in Ioi |(J : ℝ)|,
      w E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * g (J, tOfEnergy J E) else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
    ∫ E', w E' * rowDensityE g J E' ∂(bandRowMeasureE B J) := by
  rw [integral_bandRowMeasureE_eq_setIntegral hJ,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1; ext E
  by_cases hE : E ∈ Ioc |(J : ℝ)| B
  · have hE_gt : E ∈ Ioi |(J : ℝ)| := Ioc_subset_Ioi_self hE
    simp only [Set.indicator_of_mem hE, Set.indicator_of_mem hE_gt, hJ, hE.2, and_self, ↓reduceIte,
      rowDensityE]
    ring
  · by_cases hE_gt : E ∈ Ioi |(J : ℝ)|
    · have hnot : ¬(E ≤ B) := fun hEB => hE ⟨hE_gt, hEB⟩
      simp [Set.indicator_of_mem hE_gt, hJ, hnot]
    · simp [Set.indicator_of_notMem hE, Set.indicator_of_notMem hE_gt]

/-- Helper: exact integral identity for the buffer piece on `Ioi |J|` when `|J| < B`. -/
private lemma setIntegral_bufferPiece_eq {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (g : ℤ × ℝ → ℝ) {J : ℤ} (hJ : |(J : ℝ)| < B) (w : ℝ → ℝ) :
    ∫ E in Ioi |(J : ℝ)|,
      w E * ((if |(J : ℝ)| < B then
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B m g J E else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
    ∫ s in Ico B (2 * B), w s * rowBuffer B m g J s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ico]
  congr 1; ext E
  by_cases hE_Ico : E ∈ Ico B (2 * B)
  · have hE_gt : |(J : ℝ)| < E := lt_of_lt_of_le hJ hE_Ico.1
    have hE_gt_mem : E ∈ Ioi |(J : ℝ)| := hE_gt
    have hsqrt_pos : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have hsq : (J : ℝ) ^ 2 < E ^ 2 := by
        rw [← sq_abs (J : ℝ)]
        exact sq_lt_sq' (by linarith [abs_nonneg (J : ℝ)]) hE_gt
      linarith
    simp only [Set.indicator_of_mem hE_Ico, Set.indicator_of_mem hE_gt_mem, hJ, ↓reduceIte]
    rw [mul_div_cancel_left₀ _ hsqrt_pos.ne']
  · have h0 := bufferDensityOfFunc_eq_zero_of_notMem hB hm (bandRowMeasureE B J)
      (rowDensityE g J) hE_Ico
    by_cases hE_gt : E ∈ Ioi |(J : ℝ)|
    · simp [Set.indicator_of_notMem hE_Ico, Set.indicator_of_mem hE_gt, hJ, rowBuffer, h0]
    · simp [Set.indicator_of_notMem hE_Ico, Set.indicator_of_notMem hE_gt]

/-- Helper: finset sum of `IntegrableOn` functions is `IntegrableOn`, and its integral is the
finset sum of integrals. -/
private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (a : ℝ) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IntegrableOn (F i) (Ioi a)) :
    IntegrableOn (fun E => ∑ i ∈ s, F i E) (Ioi a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hF x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (a : ℝ) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IntegrableOn (F i) (Ioi a)) :
    ∫ E in Ioi a, (∑ i ∈ s, F i E) = ∑ i ∈ s, ∫ E in Ioi a, F i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hrest := integrableOn_finset_sum_Ioi s a F fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hF x (Finset.mem_insert_self x s)) hrest,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- **Absolute convergence of the joint Laplace transform of `D_B(f λ_B)`** for all real
`β_L, β_R > 0` (Lemma INT-5C, `int:lat-repair`, line 121, 170). -/
theorem bandInverse_jointLaplace_abs_conv {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    (∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
        (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
      |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
        (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
  have hB_pos : 0 < B := by linarith
  have hm : 1 ≤ bandM B := one_le_bandM hB_pos
  have hg := bandNeumann_isBoundedMeasurable hB hf
  let w : ℤ → ℝ → ℝ := fun J E =>
    Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2)))
  have hw_cont : ∀ J : ℤ, Continuous (w J) := fun J => by unfold w; fun_prop
  have hpoinc_row : ∀ J' ∈ bandRows B,
      (∀ J : ℤ, IntegrableOn (fun E => w J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) (Ioi |(J : ℝ)|)) ∧
      (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, |w J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) :=
    fun J' hJ' => (poincBufferedRow_abs_conv_aux hB_pos hm hg (mem_bandRows_iff.mp hJ') hL hR).1
  have hrow_int : ∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      w J E * (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Ioi |(J : ℝ)|) := by
    intro J
    have h1 := integrableOn_bandPiece hB_pos hg J (hw_cont J)
    have h2 := integrableOn_bufferPiece hB_pos hm hg J (hw_cont J)
    have h3 : IntegrableOn (fun E => w J E *
        (poincBuffered B (bandM B) (bandNeumann B f) E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
        (Ioi |(J : ℝ)|) := by
      have hrew : (fun E => w J E * (poincBuffered B (bandM B) (bandNeumann B f) E J /
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) =
          fun E => ∑ J' ∈ bandRows B, w J E *
            (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
              Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
        ext E; unfold poincBuffered; rw [Finset.sum_div, Finset.mul_sum]
      rw [hrew]
      exact integrableOn_finset_sum_Ioi (bandRows B) |(J : ℝ)| _ fun J' hJ' => (hpoinc_row J' hJ').1 J
    have hsum := (h1.add h2).add h3
    refine hsum.congr (Eventually.of_forall fun E => ?_)
    simp only [Pi.add_apply]
    unfold bandInverseOmegaDensity
    ring
  refine ⟨hrow_int, ?_⟩
  -- Bound each `J`-integral by finite-support terms (`J ∈ bandRows B`) plus `∑_{J'} poincRow`.
  let M_fin : ℤ → ℝ := fun J =>
    (∫ E in Ioi |(J : ℝ)|, |w J E *
      ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E) else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) +
    (∫ E in Ioi |(J : ℝ)|, |w J E *
      ((if |(J : ℝ)| < B then Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
          rowBuffer B (bandM B) (bandNeumann B f) J E else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|)
  have hM_fin_sum : Summable M_fin := by
    refine summable_of_ne_finset_zero (s := bandRows B) fun J hJ => ?_
    have hnot : ¬ |(J : ℝ)| < B := fun h => hJ (mem_bandRows_iff.mpr h)
    simp [M_fin, hnot]
  have hM_poinc_sum : Summable fun J : ℤ => ∑ J' ∈ bandRows B, ∫ E in Ioi |(J : ℝ)|,
      |w J E * (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| :=
    summable_sum fun J' hJ' => (hpoinc_row J' hJ').2
  refine (hM_fin_sum.add hM_poinc_sum).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => abs_nonneg _) fun J => ?_
  have h1 := (integrableOn_bandPiece hB_pos hg J (hw_cont J)).abs
  have h2 := (integrableOn_bufferPiece hB_pos hm hg J (hw_cont J)).abs
  have h3_all : ∀ J' ∈ bandRows B, IntegrableOn (fun E => |w J E *
      (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) (Ioi |(J : ℝ)|) :=
    fun J' hJ' => ((hpoinc_row J' hJ').1 J).abs
  have h3 := integrableOn_finset_sum_Ioi (bandRows B) |(J : ℝ)| _ h3_all
  have h12 : IntegrableOn (fun E =>
      |w J E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E)
          else 0) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| +
      |w J E * ((if |(J : ℝ)| < B then Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
          rowBuffer B (bandM B) (bandNeumann B f) J E else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) (Ioi |(J : ℝ)|) := h1.add h2
  have h123 : IntegrableOn (fun E =>
      (|w J E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E)
          else 0) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| +
        |w J E * ((if |(J : ℝ)| < B then Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
            rowBuffer B (bandM B) (bandNeumann B f) J E else 0) /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) +
       ∑ J' ∈ bandRows B, |w J E * (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) (Ioi |(J : ℝ)|) := h12.add h3
  have hle : ∫ E in Ioi |(J : ℝ)|,
        |w J E * (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| ≤
      ∫ E in Ioi |(J : ℝ)|,
        ((|w J E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E)
            else 0) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| +
          |w J E * ((if |(J : ℝ)| < B then Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
              rowBuffer B (bandM B) (bandNeumann B f) J E else 0) /
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) +
         ∑ J' ∈ bandRows B, |w J E * (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
    refine integral_mono (hrow_int J).abs h123 fun E => ?_
    have hsplit : w J E * (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
        (w J E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E)
            else 0) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) +
         w J E * ((if |(J : ℝ)| < B then Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
            rowBuffer B (bandM B) (bandNeumann B f) J E else 0) /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) +
        ∑ J' ∈ bandRows B, w J E * (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
      unfold bandInverseOmegaDensity poincBuffered
      rw [add_div, add_div, mul_add, mul_add, Finset.sum_div, Finset.mul_sum]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (Finset.abs_sum_le_sum_abs _ _))
  calc ∫ E in Ioi |(J : ℝ)|,
        |w J E * (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|
      ≤ _ := hle
    _ = M_fin J + ∑ J' ∈ bandRows B, ∫ E in Ioi |(J : ℝ)|,
          |w J E * (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| := by
        rw [integral_add h12 h3, integral_add h1 h2,
          integral_finset_sum_Ioi (bandRows B) |(J : ℝ)| _ h3_all]

/-- **Exact `PSL(2, ℤ)` crossing identity for the density-only band inverse `D_B(f λ_B)`**
(Lemma INT-5C, `int:lat-repair`, lines 121, 170; proved by summing `poincOpAddFunc_crossing`
over active source rows `|J'| < B`): for all `B ≥ 2`, bounded measurable `f`, and real
`β_L, β_R > 0`,
`∑_J ∫_{E > |J|} X_{β_L, β_R}((E+J)/2, (E-J)/2) · (D_B[f](E, J) / √(E² - J²)) dE = 0`. -/
theorem bandInverse_crossing {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) = 0 := by
  have hB_pos : 0 < B := by linarith
  have hm : 1 ≤ bandM B := one_le_bandM hB_pos
  have hg := bandNeumann_isBoundedMeasurable hB hf
  let X : ℤ → ℝ → ℝ := fun J E =>
    Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2)
  have hX_cont : ∀ J : ℤ, Continuous (X J) := fun J => by
    unfold X Spin.spinThermalX; fun_prop
  have hpoinc_row : ∀ J' ∈ bandRows B,
      (∀ J : ℤ, IntegrableOn (fun E => X J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) (Ioi |(J : ℝ)|)) ∧
      (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, |X J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) :=
    fun J' hJ' => (poincBufferedRow_abs_conv_aux hB_pos hm hg (mem_bandRows_iff.mp hJ') hL hR).2
  have hpoinc_sum : ∀ J' ∈ bandRows B,
      Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, X J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) :=
    fun J' hJ' => Summable.of_abs ((hpoinc_row J' hJ').2.of_nonneg_of_le
      (fun _ => abs_nonneg _) fun J => abs_integral_le_integral_abs)
  -- Per-row crossing from `poincOpAddFunc_crossing`, summed over `J' ∈ bandRows B`.
  have hrow_cross : ∀ J' ∈ bandRows B,
      ((∫ E', X J' E' * rowDensityE (bandNeumann B f) J' E' ∂(bandRowMeasureE B J')) +
       (∫ s in Ico B (2 * B), X J' s * rowBuffer B (bandM B) (bandNeumann B f) J' s)) +
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, X J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) = 0 := by
    intro J' hJ'
    have hJ'_lt : |(J' : ℝ)| < B := mem_bandRows_iff.mp hJ'
    exact poincOpAddFunc_crossing J' (rowDensityE_integrable hg J')
      (rowBuffer_integrableOn hB_pos hm hg hJ'_lt)
      (rowBuffer_zero_mass hB_pos hm hg hJ'_lt) (by linarith : |(J' : ℝ)| ≤ 2 * B)
      (ae_bandRowMeasureE_le_two_mul hJ'_lt) (ae_restrict_Ico_buffer_support hJ'_lt) hL hR
  have hsum_zero :
      (∑ J' ∈ bandRows B,
        ((∫ E', X J' E' * rowDensityE (bandNeumann B f) J' E' ∂(bandRowMeasureE B J')) +
         (∫ s in Ico B (2 * B), X J' s * rowBuffer B (bandM B) (bandNeumann B f) J' s))) +
      (∑ J' ∈ bandRows B, ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, X J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hrow_cross
  -- Express the first finset sum as a `tsum` over `J : ℤ` of the band + buffer integrals.
  let A_term : ℤ → ℝ := fun J =>
    (∫ E in Ioi |(J : ℝ)|, X J E *
      ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E) else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) +
    (∫ E in Ioi |(J : ℝ)|, X J E *
      ((if |(J : ℝ)| < B then Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
          rowBuffer B (bandM B) (bandNeumann B f) J E else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
  have hA_supp : ∀ J : ℤ, J ∉ bandRows B → A_term J = 0 := fun J hJ => by
    have hnot : ¬ |(J : ℝ)| < B := fun h => hJ (mem_bandRows_iff.mpr h)
    simp [A_term, hnot]
  have hA_summable : Summable A_term := summable_of_ne_finset_zero hA_supp
  have hA_tsum :
      (∑ J' ∈ bandRows B,
        ((∫ E', X J' E' * rowDensityE (bandNeumann B f) J' E' ∂(bandRowMeasureE B J')) +
         (∫ s in Ico B (2 * B), X J' s * rowBuffer B (bandM B) (bandNeumann B f) J' s))) =
      ∑' J : ℤ, A_term J := by
    rw [tsum_eq_sum hA_supp]
    refine Finset.sum_congr rfl fun J' hJ' => ?_
    have hJ'_lt : |(J' : ℝ)| < B := mem_bandRows_iff.mp hJ'
    rw [← setIntegral_bandPiece_eq hJ'_lt (X J'),
      ← setIntegral_bufferPiece_eq hB_pos hm (bandNeumann B f) hJ'_lt (X J')]
  -- Swap `∑ J' ∈ bandRows B` and `∑' J : ℤ` in the Poincaré term.
  have hP_tsum :
      (∑ J' ∈ bandRows B, ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, X J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) =
      ∑' J : ℤ, ∑ J' ∈ bandRows B, ∫ E in Ioi |(J : ℝ)|, X J E *
        (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) :=
    (Summable.tsum_finsetSum hpoinc_sum).symm
  have hP_summable : Summable fun J : ℤ => ∑ J' ∈ bandRows B, ∫ E in Ioi |(J : ℝ)|, X J E *
      (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) :=
    summable_sum hpoinc_sum
  rw [hA_tsum, hP_tsum, ← hA_summable.tsum_add hP_summable] at hsum_zero
  rw [← hsum_zero]
  refine tsum_congr fun J => ?_
  have h1 := integrableOn_bandPiece hB_pos hg J (hX_cont J)
  have h2 := integrableOn_bufferPiece hB_pos hm hg J (hX_cont J)
  have h3_all : ∀ J' ∈ bandRows B, IntegrableOn (fun E => X J E *
      (poincBufferedRow B (bandM B) (bandNeumann B f) J' E J /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) (Ioi |(J : ℝ)|) :=
    fun J' hJ' => (hpoinc_row J' hJ').1 J
  have h3 := integrableOn_finset_sum_Ioi (bandRows B) |(J : ℝ)| _ h3_all
  have h12 : IntegrableOn (fun E =>
      X J E * ((if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E)
          else 0) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) +
      X J E * ((if |(J : ℝ)| < B then Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
          rowBuffer B (bandM B) (bandNeumann B f) J E else 0) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) (Ioi |(J : ℝ)|) := h1.add h2
  rw [← integral_finset_sum_Ioi (bandRows B) |(J : ℝ)| _ h3_all]
  change ∫ E in Ioi |(J : ℝ)|, X J E *
      (bandInverseOmegaDensity B f E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
    ((∫ E in Ioi |(J : ℝ)|, _) + (∫ E in Ioi |(J : ℝ)|, _)) + (∫ E in Ioi |(J : ℝ)|, _)
  rw [← integral_add h1 h2, ← integral_add h12 h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  unfold bandInverseOmegaDensity poincBuffered
  rw [add_div, add_div, mul_add, mul_add, Finset.sum_div, Finset.mul_sum]

/-- `omegaMeasure` form of `bandInverse_crossing`:
`∑' J, ∫ E, X_{β_L, β_R}((E+J)/2, (E-J)/2) · D_B[f](E, J) ∂(omegaMeasure J) = 0`. -/
theorem bandInverse_crossing_omegaMeasure {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ∑' J : ℤ, ∫ E,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        bandInverseOmegaDensity B f E J ∂(omegaMeasure J) = 0 := by
  have h := bandInverse_crossing hB hf hL hR
  rw [← h]
  refine tsum_congr fun J => ?_
  rw [integral_omegaMeasure_real]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  ring

/-! ## Section 6: INT-6 leakage input and composite repair `D̃_B η` (`int:lat-r-bound`) -/

/-- The band leakage density `f(J, t) = (B / E) (K η)(E, J)` on `bandSet B` (and `0` outside)
for a single-row seed `η = ηp - ηm` in row `J₀` (Theorem INT-6, `integrality_lattice.tex`,
lines 127, 216–220; `INT6_LEAN_PATH.md`). -/
noncomputable def leakageBandDensity (B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ)
    (x : ℤ × ℝ) : ℝ := by
  classical
  exact if x ∈ bandSet B then
    (B / energyOfT x.1 x.2) * poincOpSigned J0 ηp ηm (energyOfT x.1 x.2) x.1
  else 0

/-- **Bounded measurability of the INT-6 leakage density**: if `η = ηp - ηm` is supported a.e. on
`[|J₀|, B]` (`B > 0`) and annihilates moments `j < m` with `m ≥ 1`, then `f = (B / E) (K η)|_{B_B}`
is bounded measurable on the band (with `|f x| ≤ 4 exp(4 π B) (ηp.real univ + ηm.real univ)`).
This confirms directly that INT-6 only ever applies `D_B` to bounded measurable densities `f λ_B`,
never to atomic band data. -/
theorem leakageBandDensity_isBoundedMeasurable {B : ℝ} (hB : 0 < B) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm) :
    IsBoundedMeasurable (leakageBandDensity B J0 ηp ηm) := by
  have hzero : ηp.real Set.univ = ηm.real Set.univ := by
    have h0 := hmom 0 (by omega)
    simpa [Measure.real] using h0
  refine ⟨?_, 4 * Real.exp (4 * π * B) * (ηp.real Set.univ + ηm.real Set.univ), ?_⟩
  · rw [measurable_prod_int_iff]
    intro J
    by_cases hJ : |(J : ℝ)| < B
    · have hEq : (fun t : ℝ => leakageBandDensity B J0 ηp ηm (J, t)) =
          (Ioc 0 (bandTMax B J)).indicator
            (fun t : ℝ => (B / energyOfT J t) * poincOpSigned J0 ηp ηm (energyOfT J t) J) := by
        ext t
        by_cases ht : t ∈ Ioc 0 (bandTMax B J)
        · have hx : (J, t) ∈ bandSet B := ⟨hJ, ht.1, ht.2⟩
          classical
          simp [Set.indicator_of_mem ht, leakageBandDensity, hx]
        · have hx : (J, t) ∉ bandSet B := fun hmem => ht ⟨hmem.2.1, hmem.2.2⟩
          classical
          simp [Set.indicator_of_notMem ht, leakageBandDensity, hx]
      rw [hEq]
      have hmaps : ∀ t : ℝ, energyOfT J t ∈ Ici |(J : ℝ)| := fun t => by
        change |(J : ℝ)| ≤ Real.sqrt (t ^ 2 + (J : ℝ) ^ 2)
        calc |(J : ℝ)| = Real.sqrt ((J : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (t ^ 2 + (J : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
      have hcont : Continuous (fun t : ℝ => poincOpSigned J0 ηp ηm (energyOfT J t) J) :=
        (continuousOn_poincOpSigned J0 hzero hB.le hsp hsm J).comp_continuous
          (continuous_energyOfT J) hmaps
      exact ((measurable_const.div (measurable_energyOfT J)).mul hcont.measurable).indicator
        measurableSet_Ioc
    · have hEq : (fun t : ℝ => leakageBandDensity B J0 ηp ηm (J, t)) = fun _ => 0 := by
        ext t
        have hx : (J, t) ∉ bandSet B := fun hmem => hJ hmem.1
        classical
        simp [leakageBandDensity, hx]
      rw [hEq]
      exact measurable_const
  · intro x
    have htv_nn : 0 ≤ ηp.real Set.univ + ηm.real Set.univ :=
      add_nonneg measureReal_nonneg measureReal_nonneg
    by_cases hx : x ∈ bandSet B
    · classical
      simp only [leakageBandDensity, hx, ↓reduceIte, abs_mul]
      set E : ℝ := energyOfT x.1 x.2
      have hE_pos : 0 < E := energyOfT_pos_of_pos hx.2.1
      have hEJ : |(x.1 : ℝ)| ≤ E := (abs_lt_energyOfT_of_pos hx.2.1).le
      have hEB : E ≤ B := energyOfT_le_of_le_bandTMax hx.1.le hx.2.1.le hx.2.2
      have hmom_b := abs_poincOpSigned_le_moment J0 hB.le hsp hsm hm hmom hB (le_rfl : (1 : ℝ) ≤ 1)
        hEJ hEB
      have hsqrt : Real.sqrt (B * B) = B := by
        rw [← sq, Real.sqrt_sq hB.le]
      rw [hsqrt, mul_one, one_pow, inv_one, mul_one] at hmom_b
      have hpow_le : (B / E) * (E / B) ^ m ≤ 1 := by
        have hsucc : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
        rw [hsucc, pow_succ]
        have hcancel : (B / E) * ((E / B) ^ (m - 1) * (E / B)) = (E / B) ^ (m - 1) := by
          field_simp [hE_pos.ne', hB.ne']
        rw [hcancel]
        exact pow_le_one₀ (div_nonneg hE_pos.le hB.le) ((div_le_one hB).mpr hEB)
      rw [abs_of_pos (div_pos hB hE_pos)]
      calc (B / E) * |poincOpSigned J0 ηp ηm E x.1|
          ≤ (B / E) * (4 * Real.exp (4 * π * B) * (E / B) ^ m *
              (ηp.real Set.univ + ηm.real Set.univ)) :=
            mul_le_mul_of_nonneg_left hmom_b (div_pos hB hE_pos).le
        _ = ((B / E) * (E / B) ^ m) *
              (4 * Real.exp (4 * π * B) * (ηp.real Set.univ + ηm.real Set.univ)) := by ring
        _ ≤ 1 * (4 * Real.exp (4 * π * B) * (ηp.real Set.univ + ηm.real Set.univ)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = 4 * Real.exp (4 * π * B) * (ηp.real Set.univ + ηm.real Set.univ) := one_mul _
    · classical
      simp only [leakageBandDensity, hx, ↓reduceIte, abs_zero]
      positivity

/-- The `dω_J`-density of the continuous correction `K η - D_B[(K η)|_{B_B}]` in the composite
repair `D̃_B η = η + K η - D_B[(K η)|_{B_B}]` (Lemma INT-5C, `int:lat-repair`, line 127). -/
noncomputable def compositeRepairOmegaDensity (B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ)
    (E : ℝ) (J : ℤ) : ℝ :=
  poincOpSigned J0 ηp ηm E J -
    bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J

/-- **Exact band cancellation of the composite repair** (Lemma INT-5C, `int:lat-repair`, line 129):
for `|J| < E < B`, `(K η - D_B[(K η)|_{B_B}])(E, J) = 0`, so `D̃_B η` agrees with `η` on the band. -/
theorem compositeRepairOmegaDensity_eq_zero_on_band_lt {B : ℝ} (hB : 2 ≤ B) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {J : ℤ} {E : ℝ} (hEJ : |(J : ℝ)| < E) (hEB : E < B) :
    compositeRepairOmegaDensity B J0 ηp ηm E J = 0 := by
  have hB_pos : 0 < B := by linarith
  have hE_pos : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hJ : |(J : ℝ)| < B := hEJ.trans hEB
  have hf := leakageBandDensity_isBoundedMeasurable hB_pos J0 hsp hsm hm hmom
  unfold compositeRepairOmegaDensity
  rw [bandInverseOmegaDensity_eq_on_band_lt hB hf hEJ hEB]
  have ht_mem : tOfEnergy J E ∈ Ioc 0 (bandTMax B J) :=
    (tOfEnergy_mem_Ioc_iff hJ hEJ.le).mpr ⟨hEJ, hEB.le⟩
  have hx : (J, tOfEnergy J E) ∈ bandSet B := ⟨hJ, ht_mem.1, ht_mem.2⟩
  classical
  simp only [leakageBandDensity, hx, ↓reduceIte, energyOfT_tOfEnergy hEJ.le]
  have hcancel : (E / B) * ((B / E) * poincOpSigned J0 ηp ηm E J) = poincOpSigned J0 ηp ηm E J := by
    field_simp [hB_pos.ne', hE_pos.ne']
  linarith

/-- **Composite repair exterior bound `int:lat-r-bound`** (Lemma INT-5C, `int:lat-repair`,
lines 130–133): for `B ≥ 2`, `B < E`, `|J| < E`,
`|r̃_{B,J}[η](E)| ≤ |(K η)(E, J)| + exp(C B) √E ‖(K η)|_{B_B}‖_TV`. -/
theorem abs_compositeRepairOmegaDensity_exterior_le {B : ℝ} (hB : 2 ≤ B) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {J : ℤ} {E : ℝ} (hBE : B < E) (hEJ : |(J : ℝ)| < E) :
    |compositeRepairOmegaDensity B J0 ηp ηm E J| ≤
      |poincOpSigned J0 ηp ηm E J| +
        Real.exp (bandInverseC * B) * Real.sqrt E *
          ∫ x, |leakageBandDensity B J0 ηp ηm x| ∂(bandMeasure B) := by
  have hf := leakageBandDensity_isBoundedMeasurable (by linarith) J0 hsp hsm hm hmom
  unfold compositeRepairOmegaDensity
  calc |poincOpSigned J0 ηp ηm E J -
          bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J|
      ≤ |poincOpSigned J0 ηp ηm E J| +
          |bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J| := abs_sub _ _
    _ ≤ |poincOpSigned J0 ηp ηm E J| +
          Real.exp (bandInverseC * B) * Real.sqrt E *
            ∫ x, |leakageBandDensity B J0 ηp ηm x| ∂(bandMeasure B) := by
        gcongr
        exact abs_bandInverseOmegaDensity_exterior_le hB hf hBE hEJ

/-- **Exact `PSL(2, ℤ)` crossing for the composite repair `D̃_B η`** (Lemma INT-5C,
`int:lat-repair`, line 129): for all real `β_L, β_R > 0`,
`∫ X dη + ∑_J ∫_{E > |J|} X · (r̃_{B,J}[η](E) / √(E² - J²)) dE = 0`. -/
theorem compositeRepair_crossing {B : ℝ} (hB : 2 ≤ B) (J0 : ℤ) (hJ0 : |(J0 : ℝ)| ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ((∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηp) -
     (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηm)) +
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) = 0 := by
  have hzero : ηp.real Set.univ = ηm.real Set.univ := by
    have h0 := hmom 0 (by omega)
    simpa [Measure.real] using h0
  have hf := leakageBandDensity_isBoundedMeasurable (by linarith) J0 hsp hsm hm hmom
  have hcross1 := poincOpSigned_crossing J0 (le_rfl : |(J0 : ℝ)| ≤ |(J0 : ℝ)|) hJ0 hzero hsp hsm hL hR
  have hcross2 := bandInverse_crossing hB hf hL hR
  -- Show both `J`-series are summable and row-integrable so we can subtract termwise.
  have hX1 := spinThermalX_poincOpSigned_abs_conv J0 (le_rfl : |(J0 : ℝ)| ≤ |(J0 : ℝ)|) hJ0 hzero hsp hsm hL hR
  have hsum1 : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) :=
    Summable.of_abs (hX1.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => abs_integral_le_integral_abs)
  -- For `bandInverseOmegaDensity`, deduce `spinThermalX` row integrability and summability
  -- from `bandInverse_jointLaplace_abs_conv` at `(βL, βR)` and `(βL⁻¹, βR⁻¹)`.
  have hlap1 := bandInverse_jointLaplace_abs_conv hB hf hL hR
  have hlap2 := bandInverse_jointLaplace_abs_conv hB hf (inv_pos.mpr hL) (inv_pos.mpr hR)
  have hX2_row : ∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) (Ioi |(J : ℝ)|) := by
    intro J
    have hsub : (fun E : ℝ => Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) =
        fun E : ℝ =>
          Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
            (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
              Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) -
          (βL * βR) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
              (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) := by
      ext E
      unfold Spin.spinThermalX
      have h1 : βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2) =
          βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2) := rfl
      have h2 : -(2 * π) * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2)) =
          -2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2)) := by ring
      have h3 : -(2 * π) * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2)) =
          -2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2)) := by ring
      simp only [div_eq_mul_inv, one_mul]
      ring_nf
    rw [hsub]
    exact (hlap1.1 J).sub ((hlap2.1 J).const_mul _)
  have hsum2 : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
    refine Summable.of_abs ?_
    refine (hlap1.2.add (hlap2.2.mul_left ((βL * βR) ^ (-(1 / 2 : ℝ))))).of_nonneg_of_le
      (fun _ => abs_nonneg _) fun J => ?_
    have hcoeff_nn : 0 ≤ (βL * βR) ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos (mul_pos hL hR) _).le
    calc |∫ E in Ioi |(J : ℝ)|, Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
            (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
              Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|
        ≤ ∫ E in Ioi |(J : ℝ)|, |Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
            (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
              Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| := abs_integral_le_integral_abs
      _ ≤ ∫ E in Ioi |(J : ℝ)|,
            (|Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
                (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                  Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| +
             (βL * βR) ^ (-(1 / 2 : ℝ)) *
              |Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
                (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                  Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
          refine integral_mono (hX2_row J).abs ((hlap1.1 J).abs.add ((hlap2.1 J).abs.const_mul _))
            fun E => ?_
          have heq : Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
              (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
            Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) -
            (βL * βR) ^ (-(1 / 2 : ℝ)) *
              (Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
                (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                  Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) := by
            unfold Spin.spinThermalX; simp only [div_eq_mul_inv, one_mul]; ring_nf
          rw [heq]
          calc |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
                  (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                    Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) -
                (βL * βR) ^ (-(1 / 2 : ℝ)) *
                  (Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
                    (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                      Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))|
              ≤ |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
                  (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                    Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| +
                |(βL * βR) ^ (-(1 / 2 : ℝ)) *
                  (Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
                    (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                      Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))| := abs_sub _ _
            _ = _ := by congr 1; rw [abs_mul, abs_of_nonneg hcoeff_nn]
      _ = (∫ E in Ioi |(J : ℝ)|,
            |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) +
          (βL * βR) ^ (-(1 / 2 : ℝ)) * ∫ E in Ioi |(J : ℝ)|,
            |Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
              (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| := by
          rw [integral_add (hlap1.1 J).abs ((hlap2.1 J).abs.const_mul _), integral_const_mul]
  have htsum_sub :
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) =
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) -
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
            Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) := by
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun J => ?_
    rw [← integral_sub (hX1.1 J) (hX2_row J)]
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    unfold compositeRepairOmegaDensity
    ring
  rw [htsum_sub]
  linarith

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandNeumann_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandNeumann_add

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_add

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_eq_on_band_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_eq_on_band_lt

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_ae_eq_on_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_ae_eq_on_band

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_setIntegral_band_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseOmegaDensity_setIntegral_band_eq

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_bandInverseOmegaDensity_exterior_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_bandInverseOmegaDensity_exterior_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseMeasure_origin_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverseMeasure_origin_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverse_jointLaplace_abs_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverse_jointLaplace_abs_conv

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverse_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverse_crossing

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverse_crossing_omegaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.bandInverse_crossing_omegaMeasure

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.leakageBandDensity_isBoundedMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.leakageBandDensity_isBoundedMeasurable

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.compositeRepairOmegaDensity_eq_zero_on_band_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.compositeRepairOmegaDensity_eq_zero_on_band_lt

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_compositeRepairOmegaDensity_exterior_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.abs_compositeRepairOmegaDensity_exterior_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandInverse.compositeRepair_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandInverse.compositeRepair_crossing

end FormalResearch.ModularBootstrap.Integrality.BandInverse
