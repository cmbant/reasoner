/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeOriginHatV
public import FormalResearch.SignUncertainty.FctCeOriginHatAbs
public import FormalResearch.SignUncertainty.FctBhatSymbol
public import FormalResearch.SignUncertainty.FctTau0Global
public import FormalResearch.SignUncertainty.UctStripIntegrals
public import FormalResearch.SignUncertainty.FctHhatStmtA

/-!
# The deformed `ĥ`-side difference `G = I_osc^{ĥ,D^{CE}} - I_fl^{ĥ}`: mass and pointwise bounds (component (E), item (b))

With `G(u) = hhatIoscD h c u - uctIflHhat u = I_fl^{ĥ}(u) (e^{v(τ₀ u)} r_ĥ(τ₀ u) - 1)` (`I_osc^{ĥ} = r_ĥ I_fl^{ĥ}`):

* `uctIflHhat_integral`: `∫_0^∞ I_fl^{ĥ} = α_ĥ Γ(1/2) = (π²/4)|C_Ai|` (the Fourier-side floor mass, `(fct:Wce-warp-origins)`);
* `ceHat_G`: for large `c`, `G` is integrable on `(0, ∞)`, `|∫ G - ((π/2) α_osc - (π²/4)|C_Ai|)| ≤ M_z c^{-3/4}` (the `D^{CE}` correction
  `α_osc ∫_0^{10τ₁} (π²/4cosh²)(e^v - 1) = O(τ₁³)` with `|v| ≤ M τ₁²`, `v = 0` for `t ≥ 10τ₁`, `u ≤ τ₀(u)²`),
  `|G(u)| ≤ B_f u^{-1/2}` on `(0, ∞)` and `|G(u)| ≤ B_n u^{1/2} + B_m c^{-1/2} u^{-1/2}` on `(0, 1]` (`|r_ĥ - 1| ≤ P τ₀² ≤ P C u`).

`uct:strip-split` (2) is `uct_int_hhat`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **The Fourier-side floor mass** `∫_0^∞ I_fl^{ĥ} = α_ĥ Γ(1/2) = (π²/4)|C_Ai|` (`I_fl^{ĥ}(L) = α_ĥ L^{-1/2} e^{-L}`). -/
lemma uctIflHhat_integral :
    IntegrableOn uctIflHhat (Ioi 0) ∧ ∫ u in Ioi 0, uctIflHhat u = π ^ 2 / 4 * |uctCAi| := by
  have hconv := Real.GammaIntegral_convergent (show (0 : ℝ) < 1 / 2 by norm_num)
  have hfun : ∀ u : ℝ, uctIflHhat u = uctAlphaHhat * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ)) := by
    intro u; unfold uctIflHhat; rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]; ring
  have hfun' : uctIflHhat = fun u => uctAlphaHhat * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ)) := funext hfun
  rw [hfun']
  refine ⟨hconv.const_mul _, ?_⟩
  rw [integral_const_mul, ← Real.Gamma_eq_integral (by norm_num), Real.Gamma_one_half_eq]
  unfold uctAlphaHhat
  have h32 : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h32]
  have : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  calc π * √π / 4 * |uctCAi| * √π = π * (√π * √π) / 4 * |uctCAi| := by ring
    _ = _ := by rw [this]; ring

lemma ceHat_exp_bounds {v ε : ℝ} (hv : |v| ≤ ε) (hε : ε ≤ 1 / 2) :
    |Real.exp v - 1| ≤ 2 * ε ∧ 0 ≤ Real.exp v ∧ Real.exp v ≤ 2 := by
  have h1 := Real.abs_exp_sub_one_le (x := v) (hv.trans (by linarith))
  have h2 : |Real.exp v - 1| ≤ 2 * ε := h1.trans (by linarith)
  refine ⟨h2, (Real.exp_pos v).le, ?_⟩
  have := (abs_le.mp h2).2
  linarith

lemma ceHat_R_bound : ∃ P : ℝ, 0 ≤ P ∧ ∀ {t : ℝ}, 0 < t → |hhatR t - 1| ≤ P * min (t ^ 2) 1 := by
  obtain ⟨P, hP0, -, hP, -⟩ := hhatR_t_symbol
  refine ⟨P 0, hP0 0, fun {t} ht => ?_⟩
  have := hP 0 t ht
  simpa using this

/-- `I_osc^{ĥ} = r_ĥ(τ₀) I_fl^{ĥ}` pointwise for `u > 0`. -/
lemma uctIoscH_eq_hhatR_mul {u : ℝ} (hu : 0 < u) : uctIoscH u = hhatR (tau0 u) * uctIflHhat u := by
  have ht := tau0_pos hu
  have hm : uctM (tau0 u) = u := ceEll_tau0 hu
  have hr := hhatR_eq_div ht
  rw [hm] at hr
  rw [hr, div_mul_cancel₀ _ (uctIflHhat_pos hu).ne']

lemma uctIflHhat_le {u : ℝ} (hu : 0 < u) : uctIflHhat u ≤ uctAlphaHhat * u ^ (-(1 / 2 : ℝ)) := by
  unfold uctIflHhat
  have := uctAlphaHhat_pos
  have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 ≤ uctAlphaHhat * u ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

/-- **The deformed difference `G = I_osc^{ĥ,D^{CE}} - I_fl^{ĥ}`** (see the module docstring). -/
theorem ceHat_G {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ Bf Bn Bm Mz : ℝ, 0 ≤ Bf ∧ 0 ≤ Bn ∧ 0 ≤ Bm ∧ 0 ≤ Mz ∧ 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      (∀ u, 0 < u → |hhatIoscD h c u - uctIflHhat u| ≤ Bf * u ^ (-(1 / 2 : ℝ))) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, |hhatIoscD h c u - uctIflHhat u| ≤
        Bn * u ^ (1 / 2 : ℝ) + (Bm * c ^ (-(1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ))) ∧
      IntegrableOn (fun u => hhatIoscD h c u - uctIflHhat u) (Ioi 0) ∧
      |(∫ u in Ioi 0, (hhatIoscD h c u - uctIflHhat u)) - (π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|)| ≤
        Mz * c ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨Mv, cv, hMv0, hcv1, hV⟩ := ceV_small hK4 h
  obtain ⟨P, hP0, hP⟩ := ceHat_R_bound
  obtain ⟨Cτ, hCτ, hτ⟩ := tau0_sq_le
  have hα := uctAlphaHhat_pos
  set α := uctAlphaHhat with hαdef
  refine ⟨max cv ((2 * Mv + 1) ^ 2), (2 * P + 1) * α, 2 * α * P * Cτ, 2 * α * Mv, 40 * Mv * (1 + P) * α,
    by positivity, by positivity, by positivity, by positivity, le_max_of_le_left hcv1, fun {c} hc => ?_⟩
  have hcv : cv ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := hcv1.trans hcv
  have hc0 : 0 < c := by linarith
  have hcM : (2 * Mv + 1) ^ 2 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hvc, hvb, hvz⟩ := hV hcv
  set v := vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) with hvdef
  set ε : ℝ := Mv * c ^ (-(1 / 2 : ℝ)) with hεdef
  have hcp : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ 1 / 2 := by
    have hs : 2 * Mv + 1 ≤ c ^ (1 / 2 : ℝ) := by
      have : ((2 * Mv + 1) ^ 2) ^ (1 / 2 : ℝ) ≤ c ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hcM (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at this
    have hq : c ^ (-(1 / 2 : ℝ)) = (c ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
    rw [hεdef, hq]
    have hpos : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc0 _
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    nlinarith
  have hV' : ∀ t, |v t| ≤ ε := hvb
  -- pointwise identity and bounds
  have key : ∀ u, 0 < u → hhatIoscD h c u - uctIflHhat u =
      uctIflHhat u * (Real.exp (v (tau0 u)) * hhatR (tau0 u) - 1) := by
    intro u hu
    have h1 := hhatIoscD_div_uctIflHhat h c hu
    rw [div_eq_iff (uctIflHhat_pos hu).ne'] at h1
    rw [h1]; ring
  have hfac : ∀ u, 0 < u → |Real.exp (v (tau0 u)) * hhatR (tau0 u) - 1| ≤
      2 * |hhatR (tau0 u) - 1| + 2 * ε := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := ceHat_exp_bounds (hV' (tau0 u)) hε
    have : Real.exp (v (tau0 u)) * hhatR (tau0 u) - 1 =
        Real.exp (v (tau0 u)) * (hhatR (tau0 u) - 1) + (Real.exp (v (tau0 u)) - 1) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_mul, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have hRle : ∀ u, 0 < u → |hhatR (tau0 u) - 1| ≤ P := by
    intro u hu
    refine (hP (tau0_pos hu)).trans ?_
    exact mul_le_of_le_one_right hP0 (min_le_right _ _)
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rw [key u hu, abs_mul, abs_of_pos (uctIflHhat_pos hu)]
    have h1 := hfac u hu
    have h2 := hRle u hu
    calc uctIflHhat u * |Real.exp (v (tau0 u)) * hhatR (tau0 u) - 1|
        ≤ (α * u ^ (-(1 / 2 : ℝ))) * (2 * P + 1) :=
          mul_le_mul (uctIflHhat_le hu) (by linarith) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have hu0 := hu.1
    rw [key u hu0, abs_mul, abs_of_pos (uctIflHhat_pos hu0)]
    have h1 := hfac u hu0
    have h3 : |hhatR (tau0 u) - 1| ≤ P * (Cτ * u) :=
      (hP (tau0_pos hu0)).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hτ u hu)) hP0)
    have h4 : |Real.exp (v (tau0 u)) * hhatR (tau0 u) - 1| ≤ 2 * (P * (Cτ * u)) + 2 * ε := by linarith
    have hup : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
    calc uctIflHhat u * |Real.exp (v (tau0 u)) * hhatR (tau0 u) - 1|
        ≤ (α * u ^ (-(1 / 2 : ℝ))) * (2 * (P * (Cτ * u)) + 2 * ε) :=
          mul_le_mul (uctIflHhat_le hu0) h4 (abs_nonneg _) (by positivity)
      _ = 2 * α * P * Cτ * (u ^ (-(1 / 2 : ℝ)) * u) + (2 * α * Mv * c ^ (-(1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ)) := by
          rw [hεdef]; ring
      _ = _ := by rw [← Real.rpow_add_one hu0.ne']; norm_num
  · obtain ⟨hIint, hImass⟩ := uct_int_hhat
    obtain ⟨hFint, hFmass⟩ := uctIflHhat_integral
    have hD : ∀ u, hhatIoscD h c u = Real.exp (v (tau0 u)) * uctIoscH u := fun u => rfl
    set Z : ℝ → ℝ := fun u => (Real.exp (v (tau0 u)) - 1) * uctIoscH u with hZ
    have hGZ : ∀ u, 0 < u → hhatIoscD h c u - uctIflHhat u = (uctIoscH u - uctIflHhat u) + Z u := by
      intro u _; rw [hD]; simp only [hZ]; ring
    have hZb : ∀ u, 0 < u → |Z u| ≤ 2 * ε * uctIoscH u := by
      intro u hu
      obtain ⟨h1, -, -⟩ := ceHat_exp_bounds (hV' (tau0 u)) hε
      simp only [hZ]
      rw [abs_mul, abs_of_nonneg (uctIoscH_nonneg hu)]
      exact mul_le_mul_of_nonneg_right h1 (uctIoscH_nonneg hu)
    have hcont : ContinuousOn (fun u => Real.exp (v (tau0 u)) - 1) (Ioi 0) :=
      ((Real.continuous_exp.comp hvc).comp_continuousOn contDiffOn_tau0.continuousOn).sub continuousOn_const
    have hZm : AEStronglyMeasurable Z (volume.restrict (Ioi 0)) :=
      (hcont.aestronglyMeasurable measurableSet_Ioi).mul hIint.aestronglyMeasurable
    have hZint : IntegrableOn Z (Ioi 0) := by
      refine Integrable.mono' (hIint.const_mul (2 * ε)) hZm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs]; exact hZb u hu
    have hint1 : IntegrableOn (fun u => uctIoscH u - uctIflHhat u) (Ioi 0) := hIint.sub hFint
    have hGint : IntegrableOn (fun u => hhatIoscD h c u - uctIflHhat u) (Ioi 0) :=
      (hint1.add hZint).congr_fun (fun u hu => (hGZ u hu).symm) measurableSet_Ioi
    refine ⟨hGint, ?_⟩
    have hmass : (∫ u in Ioi 0, (hhatIoscD h c u - uctIflHhat u)) =
        ((π / 2 * uctAlphaOsc - π ^ 2 / 4 * |uctCAi|)) + ∫ u in Ioi 0, Z u := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => hGZ u hu), integral_add hint1 hZint,
        integral_sub hIint hFint, hImass, hFmass]
    rw [hmass, add_sub_cancel_left]
    -- the support of `Z`
    set a : ℝ := 100 * c ^ (-(1 / 2 : ℝ)) with hadef
    have ha : 0 < a := by positivity
    have hsq : (10 * c ^ (-(1 / 4 : ℝ))) ^ 2 = a := by
      have h4 : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      rw [mul_pow, h4, hadef]; norm_num
    have hZ0 : ∀ u ∈ Ioi a, Z u = 0 := by
      intro u hu
      have hu0 : 0 < u := lt_trans ha hu
      have hge : 10 * c ^ (-(1 / 4 : ℝ)) ≤ tau0 u := by
        by_contra hlt
        push_neg at hlt
        have h1 := tau0_sq_ge hu0
        have h2 : tau0 u ^ 2 < (10 * c ^ (-(1 / 4 : ℝ))) ^ 2 := pow_lt_pow_left₀ hlt (tau0_pos hu0).le two_ne_zero
        have : a < u := hu
        linarith
      simp only [hZ, hvz _ hge]; simp
    have hIb : ∀ u, 0 < u → uctIoscH u ≤ (1 + P) * α * u ^ (-(1 / 2 : ℝ)) := by
      intro u hu
      rw [uctIoscH_eq_hhatR_mul hu]
      have hr : hhatR (tau0 u) ≤ 1 + P := by linarith [le_abs_self (hhatR (tau0 u) - 1), hRle u hu]
      have hF := uctIflHhat_pos hu
      calc hhatR (tau0 u) * uctIflHhat u ≤ (1 + P) * uctIflHhat u := mul_le_mul_of_nonneg_right hr hF.le
        _ ≤ (1 + P) * (α * u ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (uctIflHhat_le hu) (by linarith)
        _ = _ := by ring
    have hZb' : ∀ u, 0 < u → |Z u| ≤ 2 * ε * ((1 + P) * α) * u ^ (-(1 / 2 : ℝ)) := by
      intro u hu
      calc |Z u| ≤ 2 * ε * uctIoscH u := hZb u hu
        _ ≤ 2 * ε * ((1 + P) * α * u ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (hIb u hu) (by positivity)
        _ = _ := by ring
    have hU : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := Ioc_disjoint_Ioi le_rfl
    have hZ1 : IntegrableOn Z (Ioc 0 a) := hZint.mono_set Ioc_subset_Ioi_self
    have hZ2 : IntegrableOn Z (Ioi a) := hZint.mono_set (Ioi_subset_Ioi ha.le)
    have hsum : (∫ u in Ioi 0, Z u) = (∫ u in Ioc 0 a, Z u) + ∫ u in Ioi a, Z u := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hZ1 hZ2, ← hU]
    rw [hsum, setIntegral_eq_zero_of_forall_eq_zero hZ0, add_zero]
    have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hmaj : IntegrableOn (fun u : ℝ => 2 * ε * ((1 + P) * α) * u ^ (-(1 / 2 : ℝ))) (Ioc 0 a) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp (hi.const_mul _)
    have hle : ∫ u in Ioc 0 a, |Z u| ≤ ∫ u in Ioc 0 a, 2 * ε * ((1 + P) * α) * u ^ (-(1 / 2 : ℝ)) :=
      setIntegral_mono_on hZ1.abs hmaj measurableSet_Ioc (fun u hu => hZb' u hu.1)
    have hval : ∫ u in Ioc 0 a, 2 * ε * ((1 + P) * α) * u ^ (-(1 / 2 : ℝ)) =
        2 * ε * ((1 + P) * α) * (2 * a ^ (1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num))]
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num)]
      ring
    have ha12 : a ^ (1 / 2 : ℝ) = 10 * c ^ (-(1 / 4 : ℝ)) := by
      rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hcc : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ)) = c ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    refine (abs_integral_le_integral_abs).trans (hle.trans (hval.le.trans (le_of_eq ?_)))
    rw [ha12, hεdef]
    calc 2 * (Mv * c ^ (-(1 / 2 : ℝ))) * ((1 + P) * α) * (2 * (10 * c ^ (-(1 / 4 : ℝ))))
        = 40 * Mv * (1 + P) * α * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ))) := by ring
      _ = _ := by rw [hcc]

/-- info: 'FormalResearch.SignUncertainty.uctIflHhat_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctIflHhat_integral

/-- info: 'FormalResearch.SignUncertainty.ceHat_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceHat_G

end FormalResearch.SignUncertainty
