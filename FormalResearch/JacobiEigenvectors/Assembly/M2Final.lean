module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.ThmAiLoc
public import FormalResearch.JacobiEigenvectors.Assembly.M2Eigenvalues
public import FormalResearch.JacobiEigenvectors.Assembly.M2BandSlope
public import FormalResearch.JacobiEigenvectors.Assembly.M2BulkActionBdd

/-!
# Paper J, Milestone M2: `thm:A` (i) at `M ≤ 1` and `cor:eigen` (a)–(d), unconditional

The M2 headlines of `Assembly/M2Eigenvalues.lean` carry the bulk premise `BulkActionBddM1 G K`; it is
discharged here by `bulkActionBddM1_of_dm` (`Assembly/M2BulkActionBdd.lean`).  The soft premise
`SoftPhaseRegM1` is already discharged inside `M2Eigenvalues.lean` by `softPhaseRegM1_of_dm1`.  So the
headlines below hold from the paper's hypotheses: compact `K`, `(H1)`–`(H3)` on `K` (`HypOn`) and
`(D_1)` (`DM G K 1`), plus `[RegularSpace Par]` (finite-cover gluing; automatic for metric parameter
spaces).

* `thmAi_m2`: `thm:A` (i) at `M = 1`, in the `ThmAiFull` form (with the location clause "every
  eigenvalue lies in `[X_s^- - δ, X_s^+ + δ]` for `h ≤ h_M`", same `δ` as the extensions).
* `thmAi_m2_zero`: `thm:A` (i) at `M = 0`, under `(D_1)` (the paper needs only `(D_0)`; see
  `PLAN.md`, *Where the Lean statements are weaker*).
* `corEigen_m2_uncond`: `cor:eigen` (a)–(d) for every `M` (each part with its own `(D_·)` premise
  inside `CorEigen`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open FormalResearch.JacobiEigenvectors.Setting

variable {Par : Type*} [TopologicalSpace Par]

/-- **Milestone M2: `thm:A` (i) at `M = 1`**, with the location clause (`ThmAiFull`), from compact
`K`, `HypOn G K`, `DM G K 1` (the premises inside `ThmAiFull`) and `[RegularSpace Par]`. -/
theorem thmAi_m2 [RegularSpace Par] (G : SymbolFamily Par) (K : Set Par) : ThmAiFull G K 1 :=
  thmAiFull_of_thmAi fun hK hH hD => thmAi_m2_one (bulkActionBddM1_of_dm hK hH hD) hK hH hD

/-- **Milestone M2: `thm:A` (i) at `M = 0`**, from compact `K`, `HypOn G K`, `DM G K 1`. -/
theorem thmAi_m2_zero [RegularSpace Par] {G : SymbolFamily Par} {K : Set Par}
    (hK : IsCompact K) (hH : HypOn G K) (hD1 : DM G K 1) :
    ∃ (δ Cn C hM : ℝ) (S : ℕ → Par → ℝ → ℝ), 0 < δ ∧ SmoothExt G K 0 S δ Cn ∧
      ActionFormula G K S ∧ EigenRule G K 0 S hM C :=
  thmAi_m2_zero_of_dm1 hK hH hD1 (bulkActionBddM1_of_dm hK hH hD1)

/-- **Milestone M2: `cor:eigen` (a)**, `S_1 = ∂_t S_0^{(t)}` and its integral formula, under `(D_1)`. -/
theorem corEigenS1_m2_uncond [RegularSpace Par] (G : SymbolFamily Par) (K : Set Par) :
    CorEigenS1 G K := fun hK hH hD =>
  corEigenS1_m2 (bulkActionBddM1_of_dm hK hH hD) hK hH hD

/-- **Milestone M2: `cor:eigen` (a)–(d)**, for every `M`. -/
theorem corEigen_m2_uncond [RegularSpace Par] (G : SymbolFamily Par) (K : Set Par) (M : ℕ) :
    CorEigen G K M :=
  ⟨corEigenS1_m2_uncond G K, corEigenInverse_m2 G K M, corEigenGap1_m2 G K,
    corEigenGapM_m2 G K M, corEigenCount_m2 G K⟩

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmAi_m2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thmAi_m2

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmAi_m2_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thmAi_m2_zero

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigenS1_m2_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corEigenS1_m2_uncond

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.corEigen_m2_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corEigen_m2_uncond

end FormalResearch.JacobiEigenvectors.TheoremA

end
