module

public import FormalResearch.ModularBootstrap.Upper.Rigidity.Nodes
public import FormalResearch.Special.AiryZeroDerivRatio

/-!
# Corollary `sr:cor`: `R_n → 1` in the node indexing of `single_level_ratio`

`single_level_ratio` (`SpectrumCorollaryRefine`) has limit `airyNodeWeight (m+1) / ((airyNode m -
airyNode (m+2))/2)`, which is the paper's `R_n = 1/(Ai'(a_n)² (|a_{n+1}| - |a_{n-1}|)/2)` with `n = m + 2`.
`node_ratio_tendsto`: this tends to `1` as `m → ∞` (the pure Airy statement is
`Special.airyZero_ratio_tendsto`).  Class: proved.
-/

@[expose] public section

open Filter Topology

namespace FormalResearch.ModularBootstrap.Upper.Rigidity

open FormalResearch.Special

/-- **`R_n → 1`**: `airyNodeWeight (m+1) / ((airyNode m - airyNode (m+2))/2) → 1` as `m → ∞`
(`R_n` with `n = m + 2`). -/
theorem node_ratio_tendsto :
    Tendsto (fun m : ℕ => airyNodeWeight (m + 1) / ((airyNode m - airyNode (m + 2)) / 2)) atTop (𝓝 1) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 airyZero_ratio_tendsto
  refine h.congr fun m => ?_
  unfold airyNodeWeight airyNode
  rw [one_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv, one_div]

end FormalResearch.ModularBootstrap.Upper.Rigidity

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.node_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Upper.Rigidity.node_ratio_tendsto
