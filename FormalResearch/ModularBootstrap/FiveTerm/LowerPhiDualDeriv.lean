module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualIdLeft

/-!
# The `v`-derivative of the dual edge phase

`∂_v φ(v; x') = (4π/3)(F(v) - x')`.  Class: proved.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.ModularBootstrap.Upper.Saddle

/-- `∂_v φ(v; x') = (4π/3)(F(v) - x')`. -/
lemma phiDual_hasDerivAt (x' v : ℝ) :
    HasDerivAt (fun u => phiDual u x') ((4 * π / 3) * (edgeF v - x')) v := by
  have hFc : Continuous edgeF := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF t).continuousAt
  have hi : IntervalIntegrable (fun u => edgeF u - x') volume 0 v :=
    (hFc.sub continuous_const).intervalIntegrable 0 v
  unfold phiDual
  exact (intervalIntegral.integral_hasDerivAt_right hi
    ((hFc.sub continuous_const).stronglyMeasurableAtFilter _ _)
    (hFc.sub continuous_const).continuousAt).const_mul (4 * π / 3)

end FormalResearch.ModularBootstrap.FiveTerm
