module

public import Mathlib
public import FormalResearch.ModularBootstrap.Mixtures.SigmaGapFixedWeight
public import FormalResearch.ModularBootstrap.FixedWeightTip.BlowupAndRigidity
public import FormalResearch.ModularBootstrap.FiveTerm.SingleLevelC0Star
public import FormalResearch.ModularBootstrap.Duality.Primal.OneLevelClusters

/-!
# `gt:hb` (1), the canonical Airy level, at every `FixedWeightProblem`

Source: `CFT/modular_bootstrap/paper/virasoro_two_level.tex`, Theorem HB (`gt:hb`) (1):

> The optimal gap obeys `T_opt(n) = ξ̄ n + A_opt n^{1/3} + O(1)`, is attained by locally finite atomic crossing measures
> supported on the zero set of a common analytic weak extremal (`ds:E`, `ds:primal`), equals the infinite-order
> derivative LP limit (`ds:LP`) and (for large `n`) the weak infimum (`int:strict-weak`). Near-optimal functionals
> obey `L¹` and Hurwitz rigidity (`rig:R`), near-optimal crossing measures satisfy `μ_{ν_j} → μ_A` vaguely
> (`sr:Sigma`), and real optimisers have exact one-level Airy clusters with unconditional first-atom asymptotic
> (`sr:single-level`).

Clause by clause (`prob : FixedWeightProblem`, i.e. every `(w, Q)` of setting `(H_w)`, in particular `𝒩 = 1`):

* `o1_levels`: `gt_hb_one_src (CommonSource.ofProblem prob)`: the `O(1)` law, `T_weak = T_V` for large `c`, and the
  `HBLevelStatement` (attainment by locally finite atomic crossing measures on the zero set of a common analytic weak
  extremal, LP limit, weak infimum, ray reserve).
* `att`, `rigidity_R1`, `rigidity_R2`, `rigidity_R3`: Theorem `R` (`rig:R`) in the affine tip variable of
  `FixedWeightTip`, under `Att`, which is the paper's meaning of "near-optimal functional" (`t_1 = ξ̄ c̃ + A_opt c̃^{1/3}
  + o(c̃^{1/3})`, equivalently a threshold `T ≤ ξ̄ c̃ + A_opt c̃^{1/3} + o`, `att`).  `L¹` rigidity is (R2), Hurwitz
  rigidity is (R3), and (R1) is the local-uniform convergence of the profile.  These are the qualitative parts of
  `rig:R`; the quantitative rates of (R1)-(R3) in the paper (`O(E^{1/6})`, `O(E^{1/12})`) are not used by `gt:hb` and
  are not formalised (the abstract (R3) step is `Rigidity/ZeroLocationRate.rate_R3`).
* `vague_gap`, `vague_hb`, `sr_cor`: `sr:Sigma` for every crossing sequence with (Gap) (`Mixtures/SigmaGapFixedWeight`),
  the same limit for crossing measures on `[τ_j, ∞)` with `τ_j ≥ ξ̄ c_j + A_opt c_j^{1/3} - o(c_j^{1/3})` in source form
  (`gt_hb_one_vagueLimit`), and `sr:cor` for them.
* `one_level`, `first_atom`, `near_opt_mass`: `sr:single-level` (a), (b) with the exact first-atom offset
  `b = c_0^*(w, Q)`.  The paper's position rate `u(t_k^*) = a_k + O(c^{-1/18} (log c)^{1/6})` of (a) is not in
  `one_level_clusters` (which gives `Tendsto`) and `gt:hb` does not state it.

Class: proved (a repackaging, plus the (Gap) generalisation of `sr:Sigma` in `Mixtures/SigmaGapFixedWeight`).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Summary

open FormalResearch.ModularBootstrap

/-- **`gt:hb` (1)** as the conjunction of its clauses at one fixed-weight problem; see the module docstring for the
reading of each field. -/
structure GtHb1.{u} (prob : Crossing.FixedWeightProblem) : Prop where
  /-- `O(1)` law, `T_weak = T_V`, `HBLevelStatement` at the canonical level. -/
  o1_levels : type_of% (@Mixtures.gt_hb_one_src (Mixtures.CommonSource.ofProblem prob))
  /-- `Att` from an upper threshold bound (`rig:R`, Step 0). -/
  att : type_of% (@FixedWeightTip.att_of_upper_threshold_general.{u} prob)
  /-- `rig:R` (R1) under `Att`. -/
  rigidity_R1 : type_of% (@FixedWeightTip.concrete_blowup_theorem_R1_general.{u} prob)
  /-- `rig:R` (R2) under `Att`: `L¹` rigidity. -/
  rigidity_R2 : type_of% (@FixedWeightTip.concrete_blowup_theorem_R2_general.{u} prob)
  /-- `rig:R` (R3) under `Att`: Hurwitz rigidity. -/
  rigidity_R3 : type_of% (@FixedWeightTip.concrete_blowup_theorem_R3_general.{u} prob)
  /-- `sr:Sigma` for every crossing sequence with (Gap). -/
  vague_gap : type_of% (@Mixtures.sr_Sigma_gap_fixedWeight prob)
  /-- The same limit in source form for near-optimal crossing measures on `[τ_j, ∞)`. -/
  vague_hb : type_of% (@Mixtures.gt_hb_one_vagueLimit (Mixtures.CommonSource.ofProblem prob))
  /-- `sr:cor` for (Gap) measures. -/
  sr_cor : type_of% (@Mixtures.sr_cor_gap_fixedWeight prob)
  /-- `sr:single-level` (a): exact one-level Airy clusters of every attaining measure. -/
  one_level : type_of% (@FixedWeight.one_level_clusters prob)
  /-- `sr:single-level` (a), `sr:ed1-asym`: first atom with `b = c_0^*(w,Q)`. -/
  first_atom : type_of% (@FiveTerm.SingleLevelC0Star.one_level_d1_asym_c0 prob)
  /-- `sr:single-level` (b): first-cluster mass of exponentially near-optimal measures with `b = c_0^*(w,Q)`. -/
  near_opt_mass : type_of% (@FiveTerm.SingleLevelC0Star.one_level_near_opt_mass_c0 prob)

/-- **`gt:hb` (1) at every fixed-weight problem `(w, Q)`**, no hypothesis beyond the paper's own (`Att`, `(Gap)` appear
inside the clauses). -/
theorem gt_hb_1_fixedWeight.{u} (prob : Crossing.FixedWeightProblem) : GtHb1.{u} prob :=
  { o1_levels := @Mixtures.gt_hb_one_src (Mixtures.CommonSource.ofProblem prob)
    att := @FixedWeightTip.att_of_upper_threshold_general.{u} prob
    rigidity_R1 := @FixedWeightTip.concrete_blowup_theorem_R1_general.{u} prob
    rigidity_R2 := @FixedWeightTip.concrete_blowup_theorem_R2_general.{u} prob
    rigidity_R3 := @FixedWeightTip.concrete_blowup_theorem_R3_general.{u} prob
    vague_gap := @Mixtures.sr_Sigma_gap_fixedWeight prob
    vague_hb := @Mixtures.gt_hb_one_vagueLimit (Mixtures.CommonSource.ofProblem prob)
    sr_cor := @Mixtures.sr_cor_gap_fixedWeight prob
    one_level := @FixedWeight.one_level_clusters prob
    first_atom := @FiveTerm.SingleLevelC0Star.one_level_d1_asym_c0 prob
    near_opt_mass := @FiveTerm.SingleLevelC0Star.one_level_near_opt_mass_c0 prob }

/-- info: 'FormalResearch.ModularBootstrap.Summary.gt_hb_1_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_1_fixedWeight

end FormalResearch.ModularBootstrap.Summary
