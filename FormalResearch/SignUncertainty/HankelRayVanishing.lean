module

public import FormalResearch.SignUncertainty.CeNonzeroNeg

/-!
# A Hankel eigenfunction vanishing on a ray is zero (`gt:7.9a`, strictness of `T_c^{+1} < T_c^{-1}`)

Thin re-export. The proof of `hankelEigenfn_eq_zero_of_ray` (`general_theorems.tex`, proof of `gt:7.9a` (3)) lives in
`CeNonzeroNeg.lean`, next to `ce_nonzero_neg`, which is derived from it. Importers of this module see the
declaration through the transitive public import.

Headline: `hankelEigenfn_eq_zero_of_ray`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
