/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpInnerBridge

/-!
# `𝒮` of cut-off amplitudes is linear (`fct:warp-mid`)

For `f` continuous on `[0, U_c]`, `extUc c f` vanishes beyond `U_c`, so `𝒮_û[extUc c f]` is the absolutely
convergent integral over `(0, U_c)` (`fctS_extUc_eq`).  Hence `f ↦ 𝒮_û[extUc c f]` is linear on continuous
functions: `fctS_extUc_lin`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.SignUncertainty

/-- The integrand of `𝒮_û[extUc c f]` is integrable on `(0, U_c)` for continuous `f`. -/
lemma fctS_extUc_integrand_integrable {c û : ℝ} (hc : 0 < c) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (fctUc c))) :
    IntegrableOn (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * f u) (Ioo (0 : ℝ) (fctUc c)) := by
  have hUc0 : 0 < fctUc c := fctUc_pos hc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h_int_rpow : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioo 0 (fctUc c)) := by
    have hioc : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 (fctUc c)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hUc0.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    exact hioc.mono_set Ioo_subset_Ioc_self
  refine Integrable.mono' (h_int_rpow.const_mul M) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hrpow : ContinuousOn (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (Ioo 0 (fctUc c)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun x hx => Or.inl hx.1.ne')
    have hexp : Continuous (fun u : ℝ =>
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)))) := by fun_prop
    exact (hrpow.mul hexp.continuousOn).mul (hf.mono Ioo_subset_Icc_self)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
    have hn : ‖Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)) =
        ((-(û * u + u ^ 3 / 12) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), hn]
    calc u ^ (-(1 / 2 : ℝ)) * 1 * ‖f u‖ ≤ u ^ (-(1 / 2 : ℝ)) * 1 * M :=
          mul_le_mul_of_nonneg_left (hM u (Ioo_subset_Icc_self hu))
            (mul_nonneg (Real.rpow_nonneg hu.1.le _) zero_le_one)
      _ = M * u ^ (-(1 / 2 : ℝ)) := by ring

/-- **Linearity of `𝒮_û ∘ extUc c`** on continuous amplitudes. -/
theorem fctS_extUc_lin {c û : ℝ} (hc : 0 < c) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (fctUc c))) (hg : ContinuousOn g (Icc 0 (fctUc c))) (a b : ℂ) :
    fctS û (extUc c (fun u => a * f u + b * g u)) =
      a * fctS û (extUc c f) + b * fctS û (extUc c g) := by
  have hfg : ContinuousOn (fun u => a * f u + b * g u) (Icc 0 (fctUc c)) :=
    (continuousOn_const.mul hf).add (continuousOn_const.mul hg)
  rw [(fctS_extUc_eq (û := û) hc hfg).fctS_eq, (fctS_extUc_eq (û := û) hc hf).fctS_eq,
    (fctS_extUc_eq (û := û) hc hg).fctS_eq]
  have h1 := fctS_extUc_integrand_integrable (û := û) hc hf
  have h2 := fctS_extUc_integrand_integrable (û := û) hc hg
  have hint : ∫ u in Ioo (0 : ℝ) (fctUc c), ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * (a * f u + b * g u) =
      a * (∫ u in Ioo (0 : ℝ) (fctUc c), ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * f u) +
      b * (∫ u in Ioo (0 : ℝ) (fctUc c), ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * g u) := by
    calc _ = ∫ u in Ioo (0 : ℝ) (fctUc c), (a * (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * f u) +
          b * (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) * g u)) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
          ring
      _ = _ := by
          rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul]
  rw [hint]
  ring

/-- `𝒮` of a constant multiple of a cut-off amplitude. -/
theorem fctS_extUc_const_mul {c û : ℝ} (hc : 0 < c) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (fctUc c))) (a : ℂ) :
    fctS û (extUc c (fun u => a * f u)) = a * fctS û (extUc c f) := by
  have := fctS_extUc_lin (û := û) hc hf hf a 0
  simpa using this

end FormalResearch.SignUncertainty
