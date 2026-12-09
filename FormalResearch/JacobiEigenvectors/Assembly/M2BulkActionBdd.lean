module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2Eigenvalues
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddStage0
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBddAsm

/-!
# Paper J, Milestone M2: the bulk action premise `BulkActionBddM1`

**`bulkActionBddM1_of_dm`** (proved): for compact `K` with `(D_1)` on `K`, the premise
`BulkActionBddM1 G K` of `Assembly/M2Eigenvalues.lean` holds: the `C^3` norms of
`(X, t) ↦ S_0(μ; X, t)` on `[Jlo, Jhi] × [-t0, t0]` are bounded uniformly in `μ ∈ K'`, for every
compact `K' ⊆ K`.

Proof outline.  `(H1)`--`(H3)` and the band margin are first transferred to a slightly larger
rectangle `K' × [-t_big, t_big]` (`Stage0`).  There `∂_X S_0` and `∂_t S_0` are the Beta-weighted
integrals of the substituted integrands `u = a + (b - a) s` (`Act`), whose `C^2` jets are bounded
uniformly in `μ` by a calculus of uniform jet bounds (`Calc`) applied to the turning points
(implicit-function bounds, `Root`), the Hestenes-extended symbols (`Data`) and the Hadamard quotient
`T = s (1 - s) H` with `H` bounded below (`Had`); `|S_0| ≤ π L` closes the `C^3` bound (`Asm`).
The hypothesis `HypOn G K` is not used (the frozen hypotheses are given on `K' × [-t0, t0]`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set FormalResearch.JacobiEigenvectors.Setting

variable {Par : Type*} [TopologicalSpace Par]

/-- **`BulkActionBddM1` holds under `(D_1)` on a compact `K`.** -/
theorem bulkActionBddM1_of_dm {G : SymbolFamily Par} {K : Set Par}
    (hK : IsCompact K) (_hH : HypOn G K) (hD : DM G K 1) : BulkActionBddM1 G K := by
  intro K' t0 Jlo Jhi hK' hsub ht0 hJ hH0 hband0
  obtain ⟨t_big, ε, htb, hε, h⟩ := exists_ctx hK hK' hsub hD ht0 hH0 hband0
  exact actionBdd_of_ctx h hε ht0 htb hJ

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulkActionBddM1_of_dm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkActionBddM1_of_dm

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.actionS0_frozen_contDiffOn_C3_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actionS0_frozen_contDiffOn_C3_of_compact

end FormalResearch.JacobiEigenvectors.TheoremA

end
