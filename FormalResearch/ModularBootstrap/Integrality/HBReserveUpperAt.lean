module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveMeasure

/-!
# The matching upper bound, one-charge pairing (`int:hb-reserve`, "Matching upper bounds")

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), matching upper bounds: pair the weak extremal `g_*`
(`g_vac = 0`, `g_* ≥ 0` on `F ∪ [B, ∞)`) with a crossing measure `ν` on `F ∪ [T, ∞)` of ray reserve `R`.
Splitting `∫ g_* dν ≤ 0` over `(-∞, T)`, the shell `[T, B)` and `[B, ∞)`:

  `2π R ∫_B^∞ g_* V ≤ K μ_ν(A)`,

when `g_* ≥ -K w` on the shell, whose Airy coordinates lie in the window `A`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight

/-- **Shell pairing** (`int:hb-reserve`, matching upper bound): `2π R ∫_B^∞ g V ≤ K μ_ν(A)`. -/
lemma hb_upper_at (C : CommonSource) {c : ℝ} (hc : 0 < c) (hc12 : 12 * C.a₀ ≤ c)
    (meas : SourceCrossingMeasure C.src (c / 12)) {F : Set ℝ} {B T R K : ℝ} (hR0 : 0 ≤ R) (hK : 0 ≤ K)
    (hsupp : meas.ν (F ∪ Ici T)ᶜ = 0)
    (hray : ENNReal.ofReal R • sourceRayMeasure C.src (c / 12) T ≤ meas.ν)
    (hT0 : 0 < T) (hTB : T ≤ B) {g : ℝ → ℝ} (hg : TestClass C.src (c / 12) g)
    (hvac : C.src.gVac (c / 12) g = 0) (hgF : ∀ t ∈ F, 0 ≤ g t) (hgB : ∀ t, B ≤ t → 0 ≤ g t)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hshell : ∀ t, T ≤ t → t < B → -(K * spectralWeightSrc C.src c t) ≤ g t)
    (hshellA : ∀ t, T ≤ t → t < B → uAiry c t ∈ A)
    (hfin : spectralMeasureSrc C.src c meas.ν A < ⊤) :
    2 * Real.pi * R * ∫ t in Ioi B, g t * C.src.cardyV (c / 12) t ≤
      K * (spectralMeasureSrc C.src c meas.ν A).toReal := by
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  have hB0 : 0 < B := lt_of_lt_of_le hT0 hTB
  obtain ⟨hint, hle⟩ := (pmix_crossing_a hAt meas hg).1 ⟨B, hgB⟩
  have hae : ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici T :=
    (measure_eq_zero_iff_ae_notMem.1 hsupp).mono fun t ht => not_not.1 ht
  -- the window `W` and `μ_ν(A)`
  set W := (uAiry c ⁻¹' A) ∩ Ioi 0 with hW
  have hWm : MeasurableSet W := measurableSet_window c hA
  have hμ := spectralMeasureSrc_apply C.src c meas.ν hA
  rw [← hW] at hμ
  have hsw_nn : ∀ t ∈ W, 0 ≤ spectralWeightSrc C.src c t := fun t ht =>
    (spectralWeightSrc_pos hc hc12 ht.2).le
  have hsw_meas : Measurable (spectralWeightSrc C.src c) := measurable_spectralWeightSrc C.src c
  have hsw_nn_ae : 0 ≤ᵐ[meas.ν.restrict W] spectralWeightSrc C.src c :=
    ae_restrict_of_forall_mem hWm hsw_nn
  have hsw_int : Integrable (spectralWeightSrc C.src c) (meas.ν.restrict W) := by
    refine ⟨hsw_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hsw_nn_ae]
    rw [hμ] at hfin
    exact hfin
  have hsw_eq : ∫ t in W, spectralWeightSrc C.src c t ∂meas.ν =
      (spectralMeasureSrc C.src c meas.ν A).toReal := by
    rw [hμ, integral_eq_lintegral_of_nonneg_ae hsw_nn_ae hsw_meas.aestronglyMeasurable]
  -- decomposition of `∫ g dν`
  have hmIio : MeasurableSet (Iio T) := measurableSet_Iio
  have hmIco : MeasurableSet (Ico T B) := measurableSet_Ico
  have hmIciB : MeasurableSet (Ici B) := measurableSet_Ici
  have hsplit1 : ∫ t, g t ∂meas.ν = (∫ t in Iio T, g t ∂meas.ν) + ∫ t in Ici T, g t ∂meas.ν := by
    rw [← integral_add_compl hmIio hint, compl_Iio]
  have hsplit2 : ∫ t in Ici T, g t ∂meas.ν = (∫ t in Ico T B, g t ∂meas.ν) + ∫ t in Ici B, g t ∂meas.ν := by
    rw [← Ico_union_Ici_eq_Ici hTB]
    exact setIntegral_union (Set.disjoint_left.2 fun t ht ht' => absurd ht.2 (not_lt.2 ht'))
      hmIciB hint.integrableOn hint.integrableOn
  -- piece 1
  have h1 : 0 ≤ ∫ t in Iio T, g t ∂meas.ν := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    refine (ae_restrict_iff' hmIio).2 ?_
    filter_upwards [hae] with t ht htT
    rcases ht with ht | ht
    · exact hgF t ht
    · exact absurd htT (not_lt.2 ht)
  -- piece 2
  have h2 : -(K * (spectralMeasureSrc C.src c meas.ν A).toReal) ≤ ∫ t in Ico T B, g t ∂meas.ν := by
    have hsub : Ico T B ⊆ W := fun t ht => ⟨hshellA t ht.1 ht.2, lt_of_lt_of_le hT0 ht.1⟩
    have hKw : IntegrableOn (fun t => K * spectralWeightSrc C.src c t) W meas.ν := hsw_int.const_mul K
    have hint_w : IntegrableOn (fun t => K * spectralWeightSrc C.src c t) (Ico T B) meas.ν :=
      hKw.mono_set hsub
    have h3 : ∫ t in Ico T B, -(K * spectralWeightSrc C.src c t) ∂meas.ν ≤ ∫ t in Ico T B, g t ∂meas.ν :=
      setIntegral_mono_on hint_w.neg hint.integrableOn hmIco fun t ht => hshell t ht.1 ht.2
    rw [integral_neg] at h3
    have h4 : ∫ t in Ico T B, K * spectralWeightSrc C.src c t ∂meas.ν ≤
        ∫ t in W, K * spectralWeightSrc C.src c t ∂meas.ν :=
      setIntegral_mono_set hKw (ae_restrict_of_forall_mem hWm fun t ht => mul_nonneg hK (hsw_nn t ht))
        (Filter.Eventually.of_forall fun t ht => hsub ht)
    have h5 : ∫ t in W, K * spectralWeightSrc C.src c t ∂meas.ν =
        K * (spectralMeasureSrc C.src c meas.ν A).toReal := by
      rw [integral_const_mul, hsw_eq]
    linarith
  -- piece 3
  have h3 : 2 * Real.pi * R * ∫ t in Ioi B, g t * C.src.cardyV (c / 12) t ≤ ∫ t in Ici B, g t ∂meas.ν := by
    have hnnB : 0 ≤ᵐ[meas.ν.restrict (Ici B)] g :=
      ae_restrict_of_forall_mem hmIciB fun t ht => hgB t ht
    have hintB : Integrable g (meas.ν.restrict (Ici B)) := hint.integrableOn
    have hrestr : (ENNReal.ofReal R • sourceRayMeasure C.src (c / 12) T).restrict (Ici B) ≤
        meas.ν.restrict (Ici B) := Measure.restrict_mono (le_refl _) hray
    have hσB : (sourceRayMeasure C.src (c / 12) T).restrict (Ici B) = sourceRayMeasure C.src (c / 12) B := by
      unfold sourceRayMeasure
      rw [Measure.restrict_restrict hmIciB, Set.inter_eq_left.2 (Ici_subset_Ici.2 hTB)]
    rw [Measure.restrict_smul, hσB] at hrestr
    have hl := src_ray_lintegral C hAt hB0 hg hgB
    have hmono : ∫⁻ t, ENNReal.ofReal (g t) ∂(ENNReal.ofReal R • sourceRayMeasure C.src (c / 12) B) ≤
        ∫⁻ t, ENNReal.ofReal (g t) ∂(meas.ν.restrict (Ici B)) := lintegral_mono' hrestr le_rfl
    rw [lintegral_smul_measure, hl, smul_eq_mul, ← ENNReal.ofReal_mul hR0,
      ← ofReal_integral_eq_lintegral_ofReal hintB hnnB] at hmono
    have hI0 : 0 ≤ ∫ t in Ici B, g t ∂meas.ν := integral_nonneg_of_ae hnnB
    rw [ENNReal.ofReal_le_ofReal_iff hI0] at hmono
    linarith
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_upper_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_upper_at

/-- **Shell lower bound for the exact extremal** (`int-hb-shell`): if `g(B) = 0` and the transported
profile `r = Re Ψ̃` has the lower slope bound `-(1+δ) a` near `t_m`, then on the shell `[T, B]`
`g ≥ -K w` with `K = 2π M (1+δ)² a (B - T) / ((1-δ) c_* c^{1/3})`. -/
lemma hb_shell_lower (C : CommonSource) {c : ℝ} (hc : 0 < c) (hc12 : 12 * C.a₀ ≤ c)
    {g : ℝ → ℝ} (hg : TestClass C.src (c / 12) g) (hM : 0 < C.src.cardyNorm (c / 12) g)
    {B T : ℝ} (hT0 : 0 < T) (hTB : T ≤ B) {δ a ρ tm : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a)
    (hslope : ∀ x ∈ Icc (tm - ρ) (tm + ρ), ∀ y ∈ Icc (tm - ρ) (tm + ρ), x ≤ y →
      -((1 + δ) * a * (y - x)) ≤
        (psiTildeSrc C.src c g (y : ℂ)).re - (psiTildeSrc C.src c g (x : ℂ)).re)
    (huB : chartUT c B ∈ Icc (tm - ρ) (tm + ρ)) (hgB : g B = 0)
    (hη : (1 - δ) * (cStar * c ^ ((1 : ℝ) / 3)) * (chartUT c T - chartUT c B) ≤ B - T)
    (hord : chartUT c B ≤ chartUT c T)
    (hBvir : |chartUT c B| ≤ virasoroAC c ^ 2) (hBΔ : virasoroDeltaChart c (chartUT c B) = B)
    (hchart : ∀ t, T ≤ t → t ≤ B → chartUT c t ∈ Icc (tm - ρ) (tm + ρ) ∧
      |chartUT c t| ≤ virasoroAC c ^ 2 ∧ virasoroDeltaChart c (chartUT c t) = t ∧
      1 - δ ≤ jacRatio c t ∧ jacRatio c t ≤ 1 + δ) :
    ∀ t, T ≤ t → t ≤ B →
      -(2 * Real.pi * C.src.cardyNorm (c / 12) g * ((1 + δ) ^ 2 * a *
          ((B - T) / ((1 - δ) * (cStar * c ^ ((1 : ℝ) / 3))))) * spectralWeightSrc C.src c t) ≤ g t := by
  intro t htT htB
  set M := C.src.cardyNorm (c / 12) g with hMdef
  set r : ℝ → ℝ := fun x => (psiTildeSrc C.src c g (x : ℂ)).re with hr
  have hB0 : 0 < B := lt_of_lt_of_le hT0 hTB
  have hK0 : 0 < cStar * c ^ ((1 : ℝ) / 3) := mul_pos cStar_pos (Real.rpow_pos_of_pos hc _)
  have hδ' : 0 < 1 - δ := by linarith
  -- `r (u_B) = 0`
  obtain ⟨-, -, -, hjB, -⟩ := hchart B hTB le_rfl
  have hjBpos : 0 < jacRatio c B := by linarith
  have hgBeq := src_g_eq_jac C hc hc12 hg hM hB0 hBvir hBΔ
  have hswB := spectralWeightSrc_pos (C := C) hc hc12 hB0
  have hrB : r (chartUT c B) = 0 := by
    have h1 : 2 * Real.pi * M * (spectralWeightSrc C.src c B * jacRatio c B * r (chartUT c B)) = 0 :=
      hgBeq.symm.trans hgB
    have hpos : 0 < 2 * Real.pi * M * (spectralWeightSrc C.src c B * jacRatio c B) := by positivity
    have h2 : 2 * Real.pi * M * (spectralWeightSrc C.src c B * jacRatio c B) * r (chartUT c B) = 0 := by
      linarith [h1]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpos.ne'
    · exact h
  -- the transported point of `t`
  obtain ⟨hJt, hAC, hΔ, hjlo, hjhi⟩ := hchart t htT htB
  have ht0 : 0 < t := lt_of_lt_of_le hT0 htT
  have hut_le : chartUT c t ≤ chartUT c T := by
    by_contra hlt; push Not at hlt
    have h2 := (virasoroDeltaChart_strictAnti hc) (abs_le.mp (hchart T le_rfl hTB).2.1)
      (abs_le.mp hAC) hlt
    rw [(hchart T le_rfl hTB).2.2.1, hΔ] at h2
    linarith
  have hut_ge : chartUT c B ≤ chartUT c t := by
    by_contra hlt; push Not at hlt
    have h2 := (virasoroDeltaChart_strictAnti hc) (abs_le.mp hAC) (abs_le.mp hBvir) hlt
    rw [hBΔ, hΔ] at h2
    linarith
  -- lower bound for `r (u_t)`
  have hrt : -((1 + δ) * a * (chartUT c T - chartUT c B)) ≤ r (chartUT c t) := by
    have h1 := hslope (chartUT c B) huB (chartUT c t) hJt hut_ge
    have h2 : 0 ≤ (1 + δ) * a * (chartUT c t - chartUT c B) := by
      have : 0 ≤ chartUT c t - chartUT c B := sub_nonneg.2 hut_ge
      positivity
    have h3 : (1 + δ) * a * (chartUT c t - chartUT c B) ≤ (1 + δ) * a * (chartUT c T - chartUT c B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    simp only [hr] at h1 hrB ⊢
    linarith
  have hg_eq := src_g_eq_jac C hc hc12 hg hM ht0 hAC hΔ
  have hsw := spectralWeightSrc_pos (C := C) hc hc12 ht0
  set ρ0 : ℝ := (1 + δ) * a * (chartUT c T - chartUT c B) with hρ0
  have hρ0nn : 0 ≤ ρ0 := by
    have : 0 ≤ chartUT c T - chartUT c B := sub_nonneg.2 hord
    positivity
  have hjpos : 0 < jacRatio c t := by linarith
  have hJr : -((1 + δ) * ρ0) ≤ jacRatio c t * r (chartUT c t) := by
    have h1 : -(jacRatio c t * ρ0) ≤ jacRatio c t * r (chartUT c t) := by nlinarith [hrt, hjpos]
    have h2 : jacRatio c t * ρ0 ≤ (1 + δ) * ρ0 := mul_le_mul_of_nonneg_right hjhi hρ0nn
    linarith
  have hdiv : chartUT c T - chartUT c B ≤ (B - T) / ((1 - δ) * (cStar * c ^ ((1 : ℝ) / 3))) := by
    rw [le_div_iff₀ (mul_pos hδ' hK0)]
    linarith
  have hKc : (1 + δ) * ρ0 ≤ (1 + δ) ^ 2 * a * ((B - T) / ((1 - δ) * (cStar * c ^ ((1 : ℝ) / 3)))) := by
    have : (1 + δ) * ρ0 = (1 + δ) ^ 2 * a * (chartUT c T - chartUT c B) := by rw [hρ0]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  rw [hg_eq]
  have hpiM : 0 ≤ 2 * Real.pi * M := by positivity
  calc -(2 * Real.pi * M * ((1 + δ) ^ 2 * a * ((B - T) / ((1 - δ) * (cStar * c ^ ((1 : ℝ) / 3))))) *
          spectralWeightSrc C.src c t)
      = 2 * Real.pi * M * (spectralWeightSrc C.src c t *
          (-((1 + δ) ^ 2 * a * ((B - T) / ((1 - δ) * (cStar * c ^ ((1 : ℝ) / 3))))))) := by ring
    _ ≤ 2 * Real.pi * M * (spectralWeightSrc C.src c t * (jacRatio c t * r (chartUT c t))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hsw.le) hpiM
        linarith
    _ = 2 * Real.pi * M * (spectralWeightSrc C.src c t * jacRatio c t *
          (psiTildeSrc C.src c g (chartUT c t : ℂ)).re) := by simp only [hr]; ring

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_shell_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_shell_lower

end FormalResearch.ModularBootstrap.Integrality
