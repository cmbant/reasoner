module

public import FormalResearch.SignUncertainty.CePairCompactness

/-!
# Weighted Fatou and Scheffé lemmas for the Hankel weight `ρ₀` (Paper I, `prop:ce-finite-attainment`)

The proof of `prop:ce-finite-attainment` passes to the limit with "dominated convergence of the positive parts and Fatou for the
negative parts" and concludes with "Scheffé's lemma gives `L¹` convergence".  Both are used with the weight `ρ₀ = hankelRho0 c`
on `(0, ∞)` and nonnegative integrands; they are proved here in that form.

* `weighted_fatou`: `f k ≥ 0` continuous on `(0, ∞)`, `f k → F` pointwise on `(0, ∞)` and `∫ f k ρ₀ → A` give
  `F ρ₀ ∈ L¹(0, ∞)` and `∫ F ρ₀ ≤ A`.
* `weighted_scheffe`: `f k, F ≥ 0`, `f k → F` pointwise, `∫ f k ρ₀ → ∫ F ρ₀` give `∫ |f k - F| ρ₀ → 0`.
* `hankelRho0_integrableOn_Ioc'`: `ρ₀` is integrable on `(0, R]`.

Proved (unconditional).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

lemma hankelRho0_integrableOn_Ioc' {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    IntegrableOn (hankelRho0 c) (Ioc 0 R) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (by linarith : -1 < c - 1))
  exact hint.const_mul ((2 * π) ^ c / Real.Gamma c)

lemma aesm_rho0 {c : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    AEStronglyMeasurable (fun s => f s * hankelRho0 c s) (volume.restrict (Ioi 0)) :=
  (hf.mul (continuousOn_hankelRho0 c)).aestronglyMeasurable measurableSet_Ioi

/-- **Fatou for the weight `ρ₀`** (nonnegative integrands). -/
lemma weighted_fatou {c A : ℝ} (hc : 0 < c) {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hfc : ∀ k, ContinuousOn (f k) (Ioi 0)) (hFc : ContinuousOn F (Ioi 0))
    (hf0 : ∀ k s, 0 < s → 0 ≤ f k s)
    (hint : ∀ k, IntegrableOn (fun s => f k s * hankelRho0 c s) (Ioi 0))
    (hlim : ∀ s : ℝ, 0 < s → Tendsto (fun k => f k s) atTop (𝓝 (F s)))
    (hA : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), f k s * hankelRho0 c s) atTop (𝓝 A)) :
    IntegrableOn (fun s => F s * hankelRho0 c s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), F s * hankelRho0 c s ≤ A := by
  have hF0 : ∀ s : ℝ, 0 < s → 0 ≤ F s := fun s hs => ge_of_tendsto' (hlim s hs) fun k => hf0 k s hs
  have hnn : ∀ s : ℝ, 0 < s → 0 ≤ F s * hankelRho0 c s := fun s hs =>
    mul_nonneg (hF0 s hs) (hankelRho0_nonneg hc hs.le)
  have hA0 : 0 ≤ A := ge_of_tendsto' hA fun k => setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (hf0 k s hs) (hankelRho0_nonneg hc (le_of_lt hs))
  have hmeas : ∀ k, AEMeasurable (fun s => ENNReal.ofReal (f k s * hankelRho0 c s))
      (volume.restrict (Ioi 0)) := fun k => (aesm_rho0 (hfc k)).aemeasurable.ennreal_ofReal
  have hlim_ae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      liminf (fun k => ENNReal.ofReal (f k s * hankelRho0 c s)) atTop = ENNReal.ofReal (F s * hankelRho0 c s) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) =>
      ((ENNReal.continuous_ofReal.tendsto _).comp ((hlim s hs).mul_const _)).liminf_eq
  have hint_k : ∀ k, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f k s * hankelRho0 c s) =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), f k s * hankelRho0 c s) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hint k)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs =>
        mul_nonneg (hf0 k s hs) (hankelRho0_nonneg hc (le_of_lt hs))))).symm
  have hFat : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (F s * hankelRho0 c s) ≤ ENNReal.ofReal A := by
    calc ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (F s * hankelRho0 c s)
        = ∫⁻ s in Ioi (0 : ℝ), liminf (fun k => ENNReal.ofReal (f k s * hankelRho0 c s)) atTop :=
          (lintegral_congr_ae hlim_ae).symm
      _ ≤ liminf (fun k => ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f k s * hankelRho0 c s)) atTop :=
          lintegral_liminf_le' (μ := volume.restrict (Ioi (0 : ℝ))) (u := (atTop : Filter ℕ)) hmeas
      _ = ENNReal.ofReal A := by
          simp only [hint_k]
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hA).liminf_eq
  have hFint : IntegrableOn (fun s => F s * hankelRho0 c s) (Ioi 0) := by
    have haes : AEStronglyMeasurable (fun s => F s * hankelRho0 c s) (volume.restrict (Ioi 0)) :=
      aesm_rho0 hFc
    exact (lintegral_ofReal_ne_top_iff_integrable haes
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn))).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFat)
  refine ⟨hFint, ?_⟩
  have := (ofReal_integral_eq_lintegral_ofReal hFint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn))).trans_le hFat
  exact (ENNReal.ofReal_le_ofReal_iff hA0).mp this

/-- **Scheffé for the weight `ρ₀`** (nonnegative integrands): pointwise convergence on `(0, ∞)` and convergence of the integrals
give convergence in weighted `L¹`. -/
lemma weighted_scheffe {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hfc : ∀ k, ContinuousOn (f k) (Ioi 0)) (hFc : ContinuousOn F (Ioi 0))
    (hf0 : ∀ k s, 0 < s → 0 ≤ f k s)
    (hF0 : ∀ s : ℝ, 0 < s → 0 ≤ F s)
    (hint : ∀ k, IntegrableOn (fun s => f k s * hankelRho0 c s) (Ioi 0))
    (hFint : IntegrableOn (fun s => F s * hankelRho0 c s) (Ioi 0))
    (hlim : ∀ s : ℝ, 0 < s → Tendsto (fun k => f k s) atTop (𝓝 (F s)))
    (hmass : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), f k s * hankelRho0 c s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), F s * hankelRho0 c s))) :
    Tendsto (fun k => ∫ s in Ioi (0 : ℝ), |f k s - F s| * hankelRho0 c s) atTop (𝓝 0) := by
  set P : ℕ → ℝ → ℝ := fun k s => max (F s - f k s) 0 * hankelRho0 c s with hP
  have hPmeas : ∀ k, AEStronglyMeasurable (P k) (volume.restrict (Ioi 0)) := fun k =>
    aesm_rho0 (f := fun s => max (F s - f k s) 0)
      (Continuous.comp_continuousOn (g := fun t : ℝ => max t 0) (by fun_prop) (hFc.sub (hfc k)))
  have hPle : ∀ k s, 0 < s → ‖P k s‖ ≤ F s * hankelRho0 c s := fun k s hs => by
    have h0 := hankelRho0_nonneg hc hs.le
    simp only [hP, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) h0)]
    refine mul_le_mul_of_nonneg_right (max_le (by linarith [hf0 k s hs]) (hF0 s hs)) h0
  have hPint : ∀ k, IntegrableOn (P k) (Ioi 0) := fun k =>
    hFint.mono' (hPmeas k) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun s hs => hPle k s hs))
  have hPlim : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), P k s) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := P) (f := fun _ => (0 : ℝ)) (fun s => F s * hankelRho0 c s) hPmeas hFint
      (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => hPle k s hs))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => by
        have h1 : Tendsto (fun k => max (F s - f k s) 0) atTop (𝓝 (max (F s - F s) 0)) :=
          (continuous_id.max continuous_const).continuousAt.tendsto.comp
            (tendsto_const_nhds.sub (hlim s hs))
        simpa using h1.mul_const (hankelRho0 c s)))
    simpa using this
  have heq : ∀ k, ∫ s in Ioi (0 : ℝ), |f k s - F s| * hankelRho0 c s =
      ((∫ s in Ioi (0 : ℝ), f k s * hankelRho0 c s) - ∫ s in Ioi (0 : ℝ), F s * hankelRho0 c s) +
        2 * ∫ s in Ioi (0 : ℝ), P k s := fun k => by
    have hsub : IntegrableOn (fun s => f k s * hankelRho0 c s - F s * hankelRho0 c s) (Ioi 0) :=
      (hint k).sub hFint
    have h2 : IntegrableOn (fun s => 2 * P k s) (Ioi 0) := (hPint k).const_mul 2
    rw [← integral_sub (hint k) hFint, ← integral_const_mul]
    rw [← integral_add hsub h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    have h0 := hankelRho0_nonneg hc hs.le
    simp only [hP]
    rcases le_total (f k s) (F s) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp only [heq]
  have h1 := hmass.sub_const (∫ s in Ioi (0 : ℝ), F s * hankelRho0 c s)
  simp only [sub_self] at h1
  simpa using h1.add (hPlim.const_mul 2)

end FormalResearch.SignUncertainty
