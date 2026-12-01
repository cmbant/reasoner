module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Inverting the shifted Langer coordinate on a fixed disc

For each target, solve the shifted coordinate equation by contraction on a
closed disc. A strict radius margin places the solution in the interior,
where the local complex inverse function theorem applies.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

/-- A bounded holomorphic perturbation of the identity has a holomorphic
inverse on the half-radius disc under a derivative bound on the working disc. -/
theorem shiftedTipInverse {r M : ℝ} {h : ℂ → ℂ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (ball 0 r))
    (hsize : M ≤ r / 4) (hbound : ∀ z ∈ ball 0 r, ‖h z‖ ≤ M)
    (hderiv : ∀ z ∈ closedBall 0 (3 * r / 4), ‖deriv h z‖ ≤ 1 / 2) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 (r / 2)) ∧
      (∀ w ∈ ball 0 (r / 2), T w ∈ ball 0 (3 * r / 4) ∧
        T w + h (T w) = w ∧ ‖T w - w‖ ≤ M) ∧
      ∀ z ∈ ball 0 (3 * r / 4), z + h z ∈ ball 0 (r / 2) → T (z + h z) = z := by
  let U := closedBall (0 : ℂ) (3 * r / 4)
  let V := ball (0 : ℂ) (3 * r / 4)
  let W := ball (0 : ℂ) (r / 2)
  have hSub : U ⊆ ball 0 r := closedBall_subset_ball (by linarith only [hr])
  have hV : V ⊆ U := ball_subset_closedBall
  have hH : ∀ z ∈ U, DifferentiableAt ℂ h z :=
    fun z hz => hh.differentiableAt (isOpen_ball.mem_nhds (hSub hz))
  have hLip : ∀ x ∈ U, ∀ y ∈ U, ‖h x - h y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : ℂ) (3 * r / 4)).norm_image_sub_le_of_norm_deriv_le hH hderiv hy hx
  have hex : ∀ w ∈ W, ∃ z ∈ V, z + h z = w ∧ ‖z - w‖ ≤ M := by
    intro w hw
    let f : ℂ → ℂ := fun z => w - h z
    have hmap : MapsTo f U V := by
      intro z hz
      have hn := hbound z (hSub hz)
      have hw' := mem_ball_zero_iff.mp hw
      apply mem_ball_zero_iff.mpr
      exact (norm_sub_le w (h z)).trans_lt (by linarith only [hn, hw', hsize])
    have hf : MapsTo f U U := fun z hz => hV (hmap hz)
    have hcon : ContractingWith (1 / 2 : ℝ≥0) (hf.restrict f U U) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change dist (w - h (x : ℂ)) (w - h (y : ℂ)) ≤
        ((1 / 2 : ℝ≥0) : ℝ) * dist (x : ℂ) (y : ℂ)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      simpa only [sub_sub_sub_cancel_left, norm_sub_rev] using hLip x x.2 y y.2
    have h0 : (0 : ℂ) ∈ U := mem_closedBall_self (by linarith only [hr])
    obtain ⟨z, hz, hfix, -, -⟩ :=
      ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
        hf hcon h0 (edist_ne_top _ _)
    change w - h z = z at hfix
    have heq : z + h z = w := by linear_combination -hfix
    refine ⟨z, hfix ▸ hmap hz, heq, ?_⟩
    rw [← heq, show z - (z + h z) = -h z by ring, norm_neg]
    exact hbound z (hSub hz)
  classical
  let T : ℂ → ℂ := fun w => if hw : w ∈ W then (hex w hw).choose else 0
  have hT : ∀ w ∈ W, T w ∈ V ∧ T w + h (T w) = w ∧ ‖T w - w‖ ≤ M := by
    intro w hw
    simpa only [T, dite_eq_left hw] using (hex w hw).choose_spec
  let F : ℂ → ℂ := fun z => z + h z
  have hinj : InjOn F V := by
    intro x hx y hy heq
    have hsub : x - y = h y - h x := by
      change x + h x = y + h y at heq
      linear_combination heq
    have hle := hLip y (hV hy) x (hV hx)
    rw [← hsub, norm_sub_rev y x] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [hle]) (norm_nonneg _)))
  have hleft : ∀ z ∈ V, F z ∈ W → T (F z) = z := by
    intro z hz hw
    exact hinj (hT (F z) hw).1 hz (hT (F z) hw).2.1
  refine ⟨T, fun w hw => ?_, hT, hleft⟩
  obtain ⟨hp, heq, -⟩ := hT w hw
  change F (T w) = w at heq
  have hFa : AnalyticAt ℂ F (T w) :=
    analyticAt_id.add (hh.analyticAt (isOpen_ball.mem_nhds (hSub (hV hp))))
  have hd : HasDerivAt F (1 + deriv h (T w)) (T w) :=
    (hasDerivAt_id (T w)).add (hH (T w) (hV hp)).hasDerivAt
  have hne : deriv F (T w) ≠ 0 := by
    rw [hd.deriv]
    intro hz
    have he : deriv h (T w) = -1 := by linear_combination hz
    have hb := hderiv (T w) (hV hp)
    rw [he, norm_neg, norm_one] at hb
    norm_num at hb
  have hcomp : AnalyticAt ℂ (T ∘ F) (T w) := by
    apply analyticAt_id.congr
    filter_upwards [isOpen_ball.mem_nhds hp,
      hFa.continuousAt.eventually (isOpen_ball.mem_nhds (heq ▸ hw))] with z hz hFw
    exact (hleft z hz hFw).symm
  have han := (analyticAt_comp_iff_of_deriv_ne_zero hFa hne).mp hcomp
  rw [heq] at han
  exact han.differentiableAt.differentiableWithinAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.shiftedTipInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shiftedTipInverse

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
