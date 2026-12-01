module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Shell
public import FormalResearch.ModularBootstrap.Upper.Membership.Vacuum

/-!
# C14: fixed-gap lobe, band transform, and integrability of the vacuum pairing
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer

open UpperDesign
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership

/-- The integrable majorant from E9 bounds the absolute value of the signed lobe integral. -/
theorem c14_lobe_bound {u h V : ℝ → ℝ} {a e : ℝ}
    (hint : IntegrableOn (fun t => (|u t| + |h t|) * |V t|) (Ioc 0 a))
    (hbound : ∫ t in Ioc 0 a, (|u t| + |h t|) * |V t| ≤ e) :
    |∫ t in Ioc 0 a, (u t - h t) * V t| ≤ e := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint ?_).trans hbound
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub (u t) (h t)) (abs_nonneg (V t))

/-- The fixed-gap lobe contributes an error of order `c'^{-4/3}` after division by `FcVir`. -/
theorem c14_lobe_of (h9 : E9) : UniformEst fun rs C P c d =>
    1 ≤ c ∧
    |(∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2),
        (envProfile c (h0Vir P c d) t -
          hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c| ≤
      C * c ^ (-(4 / 3) : ℝ) := by
  obtain ⟨r₀, hr₀, h9⟩ := h9
  refine ⟨r₀, hr₀, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h9⟩ := h9 rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨K, hK, h9⟩ := h9 P₀ hP₀
  refine ⟨max 1 (6 * K ^ 4 / FcConst), le_max_left _ _, fun P hP hPR D hD => ?_⟩
  obtain ⟨c₀, h9⟩ := h9 P hP hPR D hD
  refine ⟨max 1 c₀, fun c hc d hd => ?_⟩
  have hc₁ := (le_max_left 1 c₀).trans hc
  have hcpos : 0 < c := zero_lt_one.trans_le hc₁
  obtain ⟨hint, hbound⟩ := h9 c ((le_max_right 1 c₀).trans hc) d hd
  refine ⟨hc₁, ?_⟩
  rw [abs_div, abs_of_pos (FcVir_pos hcpos)]
  exact ((div_le_div_of_nonneg_right (c14_lobe_bound hint hbound) (FcVir_pos hcpos).le).trans
    (lobe_over_Fc hK hc₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hcpos.le _))

/-- E3's signed band integral gives the normalized Hankel contribution on the open ray. -/
theorem c14_band_transform_of (h3 : E3) : UniformEst fun _ C P c d =>
    1 ≤ c ∧
    |(∫ t in Ioi (c / 3 * xsplit P.toCutoffParams c ^ 2),
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) / FcVir c| ≤
      C * c ^ (-(4 / 3) : ℝ) := by
  refine UniformEst.imp h3 ⟨1, fun _ C P c d hc h => ⟨hc, ?_⟩⟩
  have hFc := FcVir_pos (zero_lt_one.trans_le hc)
  rw [abs_div, abs_of_pos hFc, div_le_iff₀ hFc, ← integral_Ici_eq_integral_Ioi]
  exact h.2.2

/-- Both terms of the vacuum pairing are integrable by the continuity and decay clauses of E5. -/
theorem c14_pair_integrable (h5 : E5) : UniformEst fun _ _ P c d =>
    IntegrableOn (fun t => envProfile c (h0Vir P c d) t * Vker c t) (Ioi 0) ∧
    IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) (Ioi 0) := by
  refine UniformEst.imp h5 ⟨24, fun _ _ P c d hc h => ?_⟩
  obtain ⟨C, -, -, hu, hh, hdu, hdh, -⟩ := h
  have hcpos : 0 < c := by linarith only [hc]
  have hshift : virasoroProblem.totalShift ≤ c / 12 := by
    rw [virasoroProblem_totalShift]
    linarith only [hc]
  have hw : 1 ≤ virasoroProblem.w := srcVir.hw
  exact ⟨integrableOn_mul_cardyV hshift hu (kernelIntegrable_of_decay hw hcpos hu hdu),
    integrableOn_mul_cardyV hshift hh (kernelIntegrable_of_decay hw hcpos hh hdh)⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_lobe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_lobe_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_lobe_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_lobe_of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_band_transform_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_transform_of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_pair_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_pair_integrable

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer
