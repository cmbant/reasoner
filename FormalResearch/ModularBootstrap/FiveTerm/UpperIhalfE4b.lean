module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfOneSided
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfIntClause

/-!
# `E4b`: the Laplace-Airy kernel bounds

All six lines of `cts:Ihalf-bnds` (TeX lines 942-953), assembled from
`deltaI_sub_mker_bound`, `deltaI_j32_compact_bounds`, `deltaI_sub_mker_one_sided`, `j32_large_bound` and
`ihalf_integral_clause`.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open UpperDesign

/-- **`E4b`: the Laplace-Airy kernel bounds** (`cts:Ihalf-bnds`, lines 942-953 of `constant_term_slit_strip.tex`),
proved exactly as stated: uniformly in `τ ∈ (0, 1)`, `|ΔI - M| ≤ Cτ/v`, `|ΔI| ≤ Cτ`, the one-sided
`ΔI - M ≤ ½ c_A Ai(-v)² + C(τ v^{-5/2} + τ² v^{-3/2})`, `|J₃/₂ - (2^{2/3}v)^{1/2} e^{-2^{2/3}τv}| ≤ C/v`, `|J₃/₂| ≤ C` and
`∫_{-S}^∞ I_half = ∫_0^S ... + O(1/S)`.  The proof is the Duhamel argument in `deltaI_sub_mker_one_sided` (with the Airy
energy asymptotic) together with the boundary-cancellation bounds of `UpperAiryBCBounds`. -/
theorem e4b : E4b := by
  obtain ⟨Ca, hCa, ha⟩ := deltaI_sub_mker_bound
  obtain ⟨Cb, hCb, hb⟩ := deltaI_j32_compact_bounds
  obtain ⟨Cc, hCc, hc⟩ := deltaI_sub_mker_one_sided
  obtain ⟨Cd, hCd, hd⟩ := j32_large_bound
  obtain ⟨Ce, hCe, he⟩ := ihalf_integral_clause
  refine ⟨Ca + Cb + Cc + Cd + Ce, by positivity, fun τ hτ hτ1 => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    have hv0 : 0 < v := by linarith only [hv]
    refine (ha τ v hτ hτ1.le hv).trans (div_le_div_of_nonneg_right ?_ hv0.le)
    exact mul_le_mul_of_nonneg_right (by linarith only [hCb, hCc, hCd, hCe]) hτ.le
  · intro v hv
    refine (hb τ v hτ hv).1.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hCa, hCc, hCd, hCe]) hτ.le
  · intro v hv
    refine (hc τ v hτ hτ1 hv).trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_right (by linarith only [hCa, hCb, hCd, hCe])
      (add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (by linarith only [hv]) _))
        (mul_nonneg (sq_nonneg τ) (Real.rpow_nonneg (by linarith only [hv]) _)))
  · intro v hv
    have hv0 : 0 < v := by linarith only [hv]
    exact (hd τ v hτ hτ1.le hv).trans
      (div_le_div_of_nonneg_right (by linarith only [hCa, hCb, hCc, hCe]) hv0.le)
  · intro v hv
    exact (hb τ v hτ hv).2.trans (by linarith only [hCa, hCc, hCd, hCe])
  · intro S hS
    have hS0 : 0 < S := by linarith only [hS]
    obtain ⟨h1, h2⟩ := he τ hτ hτ1.le S hS
    exact ⟨h1, h2.trans (div_le_div_of_nonneg_right (by linarith only [hCa, hCb, hCc, hCd]) hS0.le)⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4b

end FormalResearch.ModularBootstrap.FiveTerm
