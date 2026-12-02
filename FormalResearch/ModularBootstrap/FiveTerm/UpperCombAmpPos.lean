module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperSmoothEnv
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroDatum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height

/-!
# Positivity of the comb amplitude

`combAmp δ x > 0` for `x > ξ_*`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open UpperE1 UpperE2 UpperE3 OuterStrip FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb

/-- `combAmp > 0` for `x > ξ_*`. -/
theorem combAmp_pos {δ x : ℝ} (hx : xiStar < x) : 0 < combAmp δ x := by
  have hy := OuterStrip.yOfX_mem hx
  have hmem : Complex.I * (yOfX x : ℂ) ∈ closure halfDisc \ singPts := by
    obtain ⟨h0, h1⟩ := hy
    refine ⟨mem_closure_halfDisc (by simp [abs_of_pos h0, h1.le]) (by simp), ?_⟩
    rw [mem_singPts_iff]
    rintro (h | h | h)
    · have := congrArg Complex.im h; simp at this; linarith
    · have := congrArg Complex.im h; simp at this; linarith
    · have := congrArg Complex.re h; simp at this
  have h1 : 0 < ‖fDelta Gout δ (Complex.I * (yOfX x : ℂ))‖ :=
    norm_pos_iff.mpr (fDelta_ne_zero gout_outerDatum_g1Out hmem)
  have h2 : 0 < (TXi x) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_pos_of_pos (by rw [FormalResearch.ModularBootstrap.FiveTerm.TXi_eq hx]; have := hy.1; positivity) _
  unfold combAmp
  positivity

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
