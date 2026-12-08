module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbTrackBAssembly

/-!
# Paper J, Theorem B (`thm:B`): public same-order proof

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Section `sec:thb-proof`
(*Local residual*, *Bulk seam*, *Soft seam*, and closing paragraph).

## Proved here

* **`thmB_proved : ThmB CI spl`** (`thm:B`): for a single order-`m` chart bundle `CI : ChartInputs`
  (with `TrackBInputs CI` and `EigGapBound F K`), proved directly by the public same-order route
  `thmB_trackB` (`TheoremB/ThbTrackBAssembly.lean`), without any order-`(m+1)` chart bundle `CI1`,
  `ChartPair`, or `TransferBundle`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ}
  {t0 : ℝ} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}

/-- **Theorem B** (`thm:B`, public same-order proof): `ThmB CI spl` from a single order-`m`
chart bundle `CI`, `TrackBInputs CI`, and `EigGapBound F K`. -/
theorem thmB_proved
    (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ)
    (hTB : TrackBInputs CI) (hgap : EigGapBound F K) : ThmB CI spl :=
  fun hm hKidx hq hK hH hD hsp => thmB_trackB CI spl hTB hgap hm hKidx hq hK hH hD hsp

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thmB_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thmB_proved

end FormalResearch.JacobiEigenvectors.TheoremB

end
