/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeOriginMassAux

/-!
# Truncation of a mass integral by the cutoff `χ(L/3δ)` and the factor `γ` (component (E), origin matching, item (b))

`hat_trunc_mass`: let `G` be integrable on `(0, ∞)` with `|∫_{(0,∞)} G - I₀| ≤ A`, `|G(u)| ≤ B_n u^{1/2} + B_m u^{-1/2}` on `(0, 4δ]`
and `|G(u)| ≤ B_f u^{-1/2}` on `(0, ∞)`.  Then, for `|s| ≤ 3δ/4` and `γ(u) = 1 - κ u^{-3} ≥ 1/2` on `[3δ/4, ∞)`,
`|∫ χ((u+s)/3δ) (1 - κ u^{-3}) G(u) du - I₀| ≤ A + B_n (2/3)(4δ)^{3/2} + 2 B_m (4δ)^{1/2} + κ B_f (2/5)(4δ)^{-5/2}`
(`(1 - χγ) ∈ [0,1]`, and equals `κ u^{-3}` for `u ≥ 4δ`).  This is the cutoff/shift truncation and the `(γ - 1)` correction of
the origin matching of `fct:ce-band`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

lemma hat_trunc_mass {χ : ℝ → ℝ} (hχ : IsCutoff χ) {δ s κ I₀ A Bn Bm Bf : ℝ} {G : ℝ → ℝ} (hδ : 0 < δ)
    (hs : |s| ≤ 3 / 2 * δ / 2) (hκ : 0 ≤ κ) (_hBn : 0 ≤ Bn) (_hBm : 0 ≤ Bm) (_hBf : 0 ≤ Bf)
    (hγ : ∀ u, 3 / 4 * δ ≤ u → 1 / 2 ≤ 1 - κ * u ^ (-3 : ℝ))
    (hG : IntegrableOn G (Ioi 0)) (hmass : |(∫ u in Ioi 0, G u) - I₀| ≤ A)
    (hnear : ∀ u ∈ Ioc 0 (4 * δ), |G u| ≤ Bn * u ^ (1 / 2 : ℝ) + Bm * u ^ (-(1 / 2 : ℝ)))
    (hfar : ∀ u, 0 < u → |G u| ≤ Bf * u ^ (-(1 / 2 : ℝ))) :
    |(∫ u, χ ((u + s) / (3 * δ)) * (1 - κ * u ^ (-3 : ℝ)) * G u) - I₀| ≤
      A + (Bn * (2 / 3 * (4 * δ) ^ (3 / 2 : ℝ)) + Bm * (2 * (4 * δ) ^ (1 / 2 : ℝ))) +
        κ * Bf * (2 / 5 * (4 * δ) ^ (-(5 / 2 : ℝ))) := by
  set w : ℝ → ℝ := fun u => χ ((u + s) / (3 * δ)) * (1 - κ * u ^ (-3 : ℝ)) with hw
  have hw01 : ∀ u, 0 < u → 0 ≤ w u ∧ w u ≤ 1 := by
    intro u hu
    by_cases h1 : (u + s) / (3 * δ) ≤ 1 / 2
    · simp [hw, hχ.zero _ h1]
    · have h1' : 1 / 2 < (u + s) / (3 * δ) := not_le.mp h1
      have hu3 : 3 / 4 * δ ≤ u := by
        rw [lt_div_iff₀ (by positivity)] at h1'
        have := (abs_le.mp hs).2
        linarith
      have hg := hγ u hu3
      have hp : 0 ≤ κ * u ^ (-3 : ℝ) := mul_nonneg hκ (Real.rpow_nonneg hu.le _)
      obtain ⟨hc0, hc1⟩ := hχ.mem ((u + s) / (3 * δ))
      refine ⟨mul_nonneg hc0 (by linarith), ?_⟩
      calc w u ≤ 1 * 1 := mul_le_mul hc1 (by linarith) (by linarith) zero_le_one
        _ = 1 := one_mul 1
  have hwmeas : ContinuousOn w (Ioi 0) := by
    refine (hχ.smooth.continuous.comp (by fun_prop)).continuousOn.mul (continuousOn_const.sub (continuousOn_const.mul ?_))
    exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))
  have hGm : AEStronglyMeasurable G (volume.restrict (Ioi 0)) := hG.aestronglyMeasurable
  have hq : IntegrableOn (fun u => w u * G u) (Ioi 0) := by
    refine Integrable.mono' hG.norm ((hwmeas.aestronglyMeasurable measurableSet_Ioi).mul hGm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨h0, h1⟩ := hw01 u hu
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hE : IntegrableOn (fun u => (1 - w u) * G u) (Ioi 0) := by
    have := hG.sub hq
    refine this.congr_fun (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  -- the integral over ℝ is the integral over `(0, ∞)`
  have hsupp : ∀ u ∉ Ioi (0 : ℝ), χ ((u + s) / (3 * δ)) * (1 - κ * u ^ (-3 : ℝ)) * G u = 0 := by
    intro u hu
    have hu' : u ≤ 0 := not_lt.mp hu
    have : (u + s) / (3 * δ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (abs_le.mp hs).2
      linarith
    simp [hχ.zero _ this]
  have hI : (∫ u, χ ((u + s) / (3 * δ)) * (1 - κ * u ^ (-3 : ℝ)) * G u) = ∫ u in Ioi 0, w u * G u :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hsplit : (∫ u in Ioi 0, w u * G u) = (∫ u in Ioi 0, G u) - ∫ u in Ioi 0, (1 - w u) * G u := by
    rw [← integral_sub hG hE]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)
  -- bound on the correction
  have hrest : |∫ u in Ioi 0, (1 - w u) * G u| ≤
      (Bn * (2 / 3 * (4 * δ) ^ (3 / 2 : ℝ)) + Bm * (2 * (4 * δ) ^ (1 / 2 : ℝ))) +
        κ * Bf * (2 / 5 * (4 * δ) ^ (-(5 / 2 : ℝ))) := by
    have h4 : 0 < 4 * δ := by positivity
    have hU : Ioi (0 : ℝ) = Ioc 0 (4 * δ) ∪ Ioi (4 * δ) := (Ioc_union_Ioi_eq_Ioi h4.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (4 * δ)) (Ioi (4 * δ)) := Ioc_disjoint_Ioi le_rfl
    have hE1 : IntegrableOn (fun u => (1 - w u) * G u) (Ioc 0 (4 * δ)) := hE.mono_set (Ioc_subset_Ioi_self)
    have hE2 : IntegrableOn (fun u => (1 - w u) * G u) (Ioi (4 * δ)) := hE.mono_set (Ioi_subset_Ioi h4.le)
    have hsum : (∫ u in Ioi 0, (1 - w u) * G u) =
        (∫ u in Ioc 0 (4 * δ), (1 - w u) * G u) + ∫ u in Ioi (4 * δ), (1 - w u) * G u := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hE1 hE2, ← hU]
    -- near part
    have hnear' : |∫ u in Ioc 0 (4 * δ), (1 - w u) * G u| ≤
        Bn * (2 / 3 * (4 * δ) ^ (3 / 2 : ℝ)) + Bm * (2 * (4 * δ) ^ (1 / 2 : ℝ)) := by
      have hi1 : IntervalIntegrable (fun u : ℝ => u ^ (1 / 2 : ℝ)) volume 0 (4 * δ) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hi2 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (4 * δ) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hmaj : IntegrableOn (fun u : ℝ => Bn * u ^ (1 / 2 : ℝ) + Bm * u ^ (-(1 / 2 : ℝ))) (Ioc 0 (4 * δ)) := by
        have := (hi1.const_mul Bn).add (hi2.const_mul Bm)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h4.le).mp this
      have hle : ∫ u in Ioc 0 (4 * δ), |(1 - w u) * G u| ≤
          ∫ u in Ioc 0 (4 * δ), (Bn * u ^ (1 / 2 : ℝ) + Bm * u ^ (-(1 / 2 : ℝ))) := by
        refine setIntegral_mono_on hE1.abs hmaj measurableSet_Ioc (fun u hu => ?_)
        obtain ⟨h0, h1⟩ := hw01 u hu.1
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - w u)]
        calc (1 - w u) * |G u| ≤ 1 * |G u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |G u| := one_mul _
          _ ≤ _ := hnear u hu
      have hval : ∫ u in Ioc 0 (4 * δ), (Bn * u ^ (1 / 2 : ℝ) + Bm * u ^ (-(1 / 2 : ℝ))) =
          Bn * (2 / 3 * (4 * δ) ^ (3 / 2 : ℝ)) + Bm * (2 * (4 * δ) ^ (1 / 2 : ℝ)) := by
        rw [← intervalIntegral.integral_of_le h4.le, intervalIntegral.integral_add (hi1.const_mul Bn) (hi2.const_mul Bm),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
        have e1 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
        have e2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
        rw [e1, e2, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
        ring
      exact (abs_integral_le_integral_abs).trans (hle.trans hval.le)
    -- far part
    have hfar' : |∫ u in Ioi (4 * δ), (1 - w u) * G u| ≤ κ * Bf * (2 / 5 * (4 * δ) ^ (-(5 / 2 : ℝ))) := by
      have hmaj : IntegrableOn (fun u : ℝ => κ * Bf * u ^ (-(7 / 2 : ℝ))) (Ioi (4 * δ)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) h4).const_mul _
      have hle : ∫ u in Ioi (4 * δ), |(1 - w u) * G u| ≤ ∫ u in Ioi (4 * δ), κ * Bf * u ^ (-(7 / 2 : ℝ)) := by
        refine setIntegral_mono_on hE2.abs hmaj measurableSet_Ioi (fun u hu => ?_)
        have hu0 : 0 < u := lt_trans h4 hu
        have hχ1 : χ ((u + s) / (3 * δ)) = 1 := by
          apply hχ.one
          rw [le_div_iff₀ (by positivity)]
          have := (abs_le.mp hs).1
          have hu' : 4 * δ < u := hu
          linarith
        have h1w : 1 - w u = κ * u ^ (-3 : ℝ) := by simp [hw, hχ1]
        rw [abs_mul, h1w, abs_of_nonneg (mul_nonneg hκ (Real.rpow_nonneg hu0.le _))]
        calc κ * u ^ (-3 : ℝ) * |G u| ≤ κ * u ^ (-3 : ℝ) * (Bf * u ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hfar u hu0) (mul_nonneg hκ (Real.rpow_nonneg hu0.le _))
          _ = κ * Bf * u ^ (-(7 / 2 : ℝ)) := by
              rw [show (-(7 / 2 : ℝ)) = -3 + -(1 / 2) by norm_num, Real.rpow_add hu0]; ring
      have hval : ∫ u in Ioi (4 * δ), κ * Bf * u ^ (-(7 / 2 : ℝ)) = κ * Bf * (2 / 5 * (4 * δ) ^ (-(5 / 2 : ℝ))) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) h4]
        rw [show (-(7 / 2 : ℝ)) + 1 = -(5 / 2) by norm_num]
        congr 1; ring
      exact (abs_integral_le_integral_abs).trans (hle.trans hval.le)
    rw [hsum]
    exact (abs_add_le _ _).trans (add_le_add hnear' hfar')
  rw [hI, hsplit]
  have : (∫ u in Ioi 0, G u) - (∫ u in Ioi 0, (1 - w u) * G u) - I₀ =
      ((∫ u in Ioi 0, G u) - I₀) - ∫ u in Ioi 0, (1 - w u) * G u := by ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  linarith

/-- info: 'FormalResearch.SignUncertainty.hat_trunc_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hat_trunc_mass

end FormalResearch.SignUncertainty
