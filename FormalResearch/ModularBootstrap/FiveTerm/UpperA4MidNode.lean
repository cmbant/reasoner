module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4

/-!
# FIVE-U assembly A4: the node of a Mid cell by continuity

`mid_node`: if the Mid floor `(1 - (E_0 + E_a |w - z| q)) (Ai(-w)² pref(w) + ½ A_base(w) K) ≤ Re W(-w)` holds for `w` in a
right punctured neighbourhood `(z, z + g)` of `z > |a_1|`, it holds at `w = z` (both sides are continuous at `z`).  Used with
`z = |a_n|`, where `|w - z| = |v - |a_n||` and `K = coshm1_n`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNode

open FormalResearch.Special UpperDesign UpperA4Low

/-- **The node by continuity, against a general continuous window** `W` (`W v` stands for `Re W^tip(-v)`): the floor holds at `z`
when it holds on a right punctured neighbourhood of `z`.  The Virasoro and datum forms are instances (`mid_node`, `mid_nodeOf`). -/
theorem mid_node_gen (W : ℝ → ℝ) (hW : Continuous W) (d E0 Ea q K : ℝ) {z : ℝ} (hz1 : |airyZero 1| < z) {g : ℝ} (hg : 0 < g)
    (hev : ∀ w : ℝ, z < w → w < z + g →
      (1 - (E0 + Ea * (abs (w - z) * q))) *
          (airyAi (-w) ^ 2 * ((w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d w * K) ≤ W w) :
    (1 - (E0 + Ea * (abs (z - z) * q))) *
        (airyAi (-z) ^ 2 * ((z - |airyZero 1| - d) / (z - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d z * K) ≤ W z := by
  have hz0 : 0 < z := lt_of_le_of_lt (abs_nonneg _) hz1
  have hne : z - |airyZero 1| ≠ 0 := by linarith only [hz1]
  have hAi : Continuous airyAi := continuous_airyAi
  have hF : ContinuousAt (fun w : ℝ => (1 - (E0 + Ea * (abs (w - z) * q))) *
      (airyAi (-w) ^ 2 * ((w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d w * K)) z := by
    unfold AbaseWtip
    have h1 : ContinuousAt (fun w : ℝ => w ^ (-(1 / 2) : ℝ)) z := Real.continuousAt_rpow_const _ _ (Or.inl hz0.ne')
    have h2 : ContinuousAt (fun w : ℝ => (w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2) z := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hne)
    have h3 : ContinuousAt (fun w : ℝ => airyAi (-w)) z := (hAi.comp continuous_neg).continuousAt
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.add (ContinuousAt.mul (h3.pow 2) h2) ?_)
    exact ContinuousAt.mul (ContinuousAt.mul continuousAt_const (ContinuousAt.mul (h1.div_const π) h2)) continuousAt_const
  have hev' : ∀ᶠ w in 𝓝[>] z, (1 - (E0 + Ea * (abs (w - z) * q))) *
      (airyAi (-w) ^ 2 * ((w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d w * K) ≤ W w := by
    filter_upwards [Ioo_mem_nhdsGT (show z < z + g by linarith only [hg])] with w hw using hev w hw.1 hw.2
  exact le_of_tendsto_of_tendsto (hF.tendsto.mono_left nhdsWithin_le_nhds)
    (hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev'

/-- The node by continuity over `P` (`Wtip`): the Virasoro instance of `mid_node_gen`. -/
theorem mid_node (P : UpperParams) (c d E0 Ea q K : ℝ) {z : ℝ} (hz1 : |airyZero 1| < z) {g : ℝ} (hg : 0 < g)
    (hev : ∀ w : ℝ, z < w → w < z + g →
      (1 - (E0 + Ea * (abs (w - z) * q))) *
          (airyAi (-w) ^ 2 * ((w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d w * K) ≤
        (Wtip P c d ((-w : ℝ) : ℂ)).re) :
    (1 - (E0 + Ea * (abs (z - z) * q))) *
        (airyAi (-z) ^ 2 * ((z - |airyZero 1| - d) / (z - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d z * K) ≤
      (Wtip P c d ((-z : ℝ) : ℂ)).re :=
  mid_node_gen (fun v => (Wtip P c d ((-v : ℝ) : ℂ)).re) (wtip_re_continuous P c d) d E0 Ea q K hz1 hg hev

/-- The node by continuity over `D : UpperDatum` (`WtipOf D`): the datum form of `mid_node`. -/
theorem mid_nodeOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c d E0 Ea q K : ℝ) {z : ℝ} (hz1 : |airyZero 1| < z)
    {g : ℝ} (hg : 0 < g)
    (hev : ∀ w : ℝ, z < w → w < z + g →
      (1 - (E0 + Ea * (abs (w - z) * q))) *
          (airyAi (-w) ^ 2 * ((w - |airyZero 1| - d) / (w - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d w * K) ≤
        (UpperE8.WtipOf D P c d ((-w : ℝ) : ℂ)).re) :
    (1 - (E0 + Ea * (abs (z - z) * q))) *
        (airyAi (-z) ^ 2 * ((z - |airyZero 1| - d) / (z - |airyZero 1|) ^ 2) + 1 / 2 * AbaseWtip d z * K) ≤
      (UpperE8.WtipOf D P c d ((-z : ℝ) : ℂ)).re :=
  mid_node_gen (fun v => (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re) (wtip_re_continuousOf D P c d) d E0 Ea q K hz1 hg hev

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNode.mid_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_node

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNode.mid_nodeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_nodeOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNode
