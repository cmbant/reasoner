module

public import FormalResearch.ModularBootstrap.Integrality.HBReservePair

/-!
# The terminal-atom pairing at a fixed charge (`int:hb-reserve`(a), single `n`)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), proof of (a): pair `g` with an attaining measure `ν_*` on
`F ∪ [B, ∞)`. All of `ν_*`'s terminal mass in the Cardy window `A` around `t_m` lies at `u ≤ u_B`, where
`r = Re Ψ̃` is at least `r(u_B) ≥ (1 - δ) a (u_T - u_B)` (the slope window and `r(u_T) ≥ 0`), so

  `(1 - δ)² a (ω - ε₁) (B - T) ≤ (1 + δ) c_* c^{1/3} M⁻¹ ∫_0^∞ g V`.

`hb_lower_at` is the deterministic one-`n` step; the sequence argument is in `HBReserveLower`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight

/-- **One-`n` terminal-atom pairing** (`int:hb-reserve`(a)). -/
lemma hb_lower_at (C : CommonSource) {c : ℝ} (hc : 0 < c) (hc12 : 12 * C.a₀ ≤ c)
    (meas : SourceCrossingMeasure C.src (c / 12)) {F : Set ℝ} {B T : ℝ}
    (hsupp : meas.ν (F ∪ Ici B)ᶜ = 0) {g : ℝ → ℝ} (hg : TestClass C.src (c / 12) g)
    (hM : 0 < C.src.cardyNorm (c / 12) g)
    (hgF : ∀ t ∈ F, 0 ≤ g t) (hgT : ∀ t, T ≤ t → 0 ≤ g t) (hTB : T ≤ B)
    {δ a ω ε₁ ρ tm δ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a)
    -- slope window
    (hslope : ∀ x ∈ Icc (tm - ρ) (tm + ρ), ∀ y ∈ Icc (tm - ρ) (tm + ρ), x ≤ y →
      (psiTildeSrc C.src c g (y : ℂ)).re - (psiTildeSrc C.src c g (x : ℂ)).re ≤ -((1 - δ) * a * (y - x)))
    (hsign : 0 ≤ (psiTildeSrc C.src c g ((chartUT c T : ℝ) : ℂ)).re)
    -- the chart points of `T` and `B`
    (huT : chartUT c T ∈ Icc (tm - ρ) (tm + ρ)) (huB : chartUT c B ∈ Icc (tm - ρ) (tm + ρ))
    (hBvir : |chartUT c B| ≤ virasoroAC c ^ 2) (hBΔ : virasoroDeltaChart c (chartUT c B) = B)
    (hη : B - T ≤ (1 + δ) * (cStar * c ^ ((1 : ℝ) / 3)) * (chartUT c T - chartUT c B))
    (hord : chartUT c B ≤ chartUT c T)
    -- the window `A = (tm - δ₀, tm + δ₀)` and its chart points
    (hchart : ∀ t : ℝ, B ≤ t → 0 < t → uAiry c t ∈ Ioo (tm - δ₀) (tm + δ₀) →
      chartUT c t ∈ Icc (tm - ρ) (tm + ρ) ∧ |chartUT c t| ≤ virasoroAC c ^ 2 ∧
        virasoroDeltaChart c (chartUT c t) = t ∧ 1 - δ ≤ jacRatio c t)
    (hFA : ∀ z ∈ F, uAiry c z ∉ Ioo (tm - δ₀) (tm + δ₀))
    (hmass : ω - ε₁ ≤ (spectralMeasureSrc C.src c meas.ν (Ioo (tm - δ₀) (tm + δ₀))).toReal)
    (hfin : spectralMeasureSrc C.src c meas.ν (Ioo (tm - δ₀) (tm + δ₀)) < ⊤) (hω : ε₁ ≤ ω) :
    (1 - δ) ^ 2 * a * (ω - ε₁) * (B - T) ≤
      (1 + δ) * (cStar * c ^ ((1 : ℝ) / 3)) *
        ((C.src.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t) := by
  set r : ℝ → ℝ := fun x => (psiTildeSrc C.src c g (x : ℂ)).re with hr
  set uT := chartUT c T with huT_def
  set uB := chartUT c B with huB_def
  set M := C.src.cardyNorm (c / 12) g with hMdef
  have hδ' : 0 < 1 - δ := by linarith
  have hrB : (1 - δ) * a * (uT - uB) ≤ r uB := by
    have := hslope uB huB uT huT hord
    simp only [hr] at this ⊢
    linarith
  have hprod_nn : 0 ≤ (1 - δ) * a * (uT - uB) := mul_nonneg (mul_nonneg hδ'.le ha.le) (sub_nonneg.2 hord)
  have hrB_nn : 0 ≤ r uB := hprod_nn.trans hrB
  set K : ℝ := 2 * Real.pi * M * ((1 - δ) * r uB) with hK
  have hwin : ∀ t, B ≤ t → 0 < t → uAiry c t ∈ Ioo (tm - δ₀) (tm + δ₀) →
      K * spectralWeightSrc C.src c t ≤ g t := by
    intro t htB ht0 htA
    obtain ⟨hJt, hAC, hΔ, hjac⟩ := hchart t htB ht0 htA
    have hut_le : chartUT c t ≤ uB := by
      by_contra hlt; push Not at hlt
      have h2 := (virasoroDeltaChart_strictAnti hc) (abs_le.mp hBvir) (abs_le.mp hAC) hlt
      rw [hBΔ, hΔ] at h2
      linarith
    have hr_t : r uB ≤ r (chartUT c t) := by
      have := hslope (chartUT c t) hJt uB huB hut_le
      have h2 : 0 ≤ (1 - δ) * a * (uB - chartUT c t) :=
        mul_nonneg (mul_nonneg hδ'.le ha.le) (sub_nonneg.2 hut_le)
      simp only [hr] at this ⊢
      linarith
    have hg_eq := src_g_eq_jac C hc hc12 hg hM ht0 hAC hΔ
    have hsw := spectralWeightSrc_pos (C := C) hc hc12 ht0
    have h3 : (1 - δ) * r uB ≤ jacRatio c t * r (chartUT c t) :=
      calc (1 - δ) * r uB ≤ jacRatio c t * r uB := mul_le_mul_of_nonneg_right hjac hrB_nn
        _ ≤ jacRatio c t * r (chartUT c t) :=
          mul_le_mul_of_nonneg_left hr_t (hδ'.le.trans hjac)
    rw [hg_eq, hK]
    have hpiM : 0 ≤ 2 * Real.pi * M := by positivity
    calc 2 * Real.pi * M * ((1 - δ) * r uB) * spectralWeightSrc C.src c t
        = 2 * Real.pi * M * (spectralWeightSrc C.src c t * ((1 - δ) * r uB)) := by ring
      _ ≤ 2 * Real.pi * M * (spectralWeightSrc C.src c t *
            (jacRatio c t * r (chartUT c t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hsw.le) hpiM
      _ = 2 * Real.pi * M * (spectralWeightSrc C.src c t * jacRatio c t * r (chartUT c t)) := by ring
  have hgnn : ∀ t ∈ F ∪ Ici B, 0 ≤ g t := by
    rintro t (ht | ht)
    · exact hgF t ht
    · exact hgT t (hTB.trans ht)
  have hpair := hb_pair_lower C hc hc12 meas hsupp hg hgnn ⟨T, hgT⟩ measurableSet_Ioo
    (K := K) hFA hwin hfin
  have hvac : -C.src.gVac (c / 12) g = 2 * Real.pi * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
    unfold ShiftSource.gVac; ring
  rw [hvac] at hpair
  -- `K μ ≤ 2π I`  ⟹  `(1-δ) r_B μ ≤ M⁻¹ I`
  have hμ_nn : 0 ≤ (spectralMeasureSrc C.src c meas.ν (Ioo (tm - δ₀) (tm + δ₀))).toReal := ENNReal.toReal_nonneg
  have h4 : (1 - δ) * r uB * (ω - ε₁) ≤ M⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
    have h5 : 2 * Real.pi * M * ((1 - δ) * r uB) * (ω - ε₁) ≤
        2 * Real.pi * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
      refine le_trans ?_ hpair
      rw [hK]
      exact mul_le_mul_of_nonneg_left hmass (by positivity)
    have h6 : (1 - δ) * r uB * (ω - ε₁) ≤ M⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
      rw [le_inv_mul_iff₀ hM]
      have hpi : 0 < 2 * Real.pi := by positivity
      nlinarith [h5, hpi]
    exact h6
  -- combine with `r_B ≥ (1-δ) a ΔU` and `B - T ≤ (1+δ) K₀ ΔU`
  have hK0 : 0 < cStar * c ^ ((1 : ℝ) / 3) := mul_pos cStar_pos (Real.rpow_pos_of_pos hc _)
  have hωε : 0 ≤ ω - ε₁ := sub_nonneg.2 hω
  have h7 : (1 - δ) * ((1 - δ) * a * (uT - uB)) * (ω - ε₁) ≤
      M⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
    refine le_trans ?_ h4
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrB hδ'.le) hωε
  have h8 : (1 - δ) ^ 2 * a * (ω - ε₁) * (B - T) ≤
      (1 + δ) * (cStar * c ^ ((1 : ℝ) / 3)) * ((1 - δ) * ((1 - δ) * a * (uT - uB)) * (ω - ε₁)) := by
    have hpos : 0 ≤ (1 - δ) ^ 2 * a * (ω - ε₁) := by positivity
    calc (1 - δ) ^ 2 * a * (ω - ε₁) * (B - T)
        ≤ (1 - δ) ^ 2 * a * (ω - ε₁) * ((1 + δ) * (cStar * c ^ ((1 : ℝ) / 3)) * (uT - uB)) :=
          mul_le_mul_of_nonneg_left hη hpos
      _ = (1 + δ) * (cStar * c ^ ((1 : ℝ) / 3)) * ((1 - δ) * ((1 - δ) * a * (uT - uB)) * (ω - ε₁)) := by ring
  refine h8.trans ?_
  exact mul_le_mul_of_nonneg_left h7 (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_lower_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_lower_at

end FormalResearch.ModularBootstrap.Integrality
