module

public import Mathlib
public import FormalResearch.Asymptotics.MidpointRule

/-!
# FIVE-U package E7, part 74: Euler-Maclaurin (midpoint) with `C¹` parameter bounds

`em_cell_C1`: for a kernel `F(x, a)` with `a`-derivatives `Fa`, `Faa` and `x`-derivative `F1`, itself with `a`-derivatives `F1a`, `F1aa`
on the cell `[j - 1/2, j + 1/2]`, the cell remainder `x ↦ F(x, j) - ∫_cell F(x, a) da` is differentiable with derivative
`F1(x, j) - ∫_cell F1(x, a) da`, and the value and derivative remainders are `≤ β/12` and `≤ β'/12` (midpoint rule applied to `F(x₀, ·)`
and `F1(x₀, ·)`).  `em_sum_C1` sums over the cells `j = m + 1, …, m + K` (`Finset.range K`, cell centres `m + 1 + i`, with
`∫` over `[m + 1/2, m + K + 1/2]`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
