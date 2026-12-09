module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2Eigenvalues
public import FormalResearch.JacobiEigenvectors.Charts.SpinSoftM0b

/-!
# Paper J, Milestone M2: Non-vacuity witness on the spin chain (`spinFamily`)

Verifies that all hypotheses of our M2 theorems (unconditional `M2BandSlope` results, `DM G K 1`,
`HypOn G K`, `BulkActionBddM1 G K`, and the `bandHi_reg` fields of `SoftPhaseRegM1 G K`) are
satisfied by the concrete spin-chain family `spinFamily` on `K = univ : Set Unit`:

* `spinFamily_DM1`: `DM spinFamily univ 1`.
* `spinFamily_bulkActionBddM1`: `BulkActionBddM1 spinFamily univ` (proved unconditionally via
  `actionS0_frozen_contDiffOn_C3_of_compact` and compactness of `[Jlo, Jhi] × [-t0, t0]`).
* `spinFamily_bandHi_reg` / `spinFamily_neg_bandHi_reg`: `ContDiffOn ℝ 3` of `t ↦ bandHi ((), t)`
  for both `Fz` and `negFamily Fz` (constant `1` in `t`).
* `spinFamily_corEigen_parts_uncond`: unconditional `CorEigenInverse`, `CorEigenGap1`,
  `CorEigenGapM`, and `CorEigenCount` on `spinFamily` (for every `M : ℕ`).
* `spinFamily_thmAi_one_of_soft` / `spinFamily_corEigen_of_soft`: `ThmAi spinFamily univ 1` and
  `CorEigen spinFamily univ M` modulo `SoftPhaseRegM1 spinFamily univ` alone.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts

/-- `spinFamily` satisfies `DM spinFamily univ 1`. -/
theorem spinFamily_DM1 : DM spinFamily (univ : Set Unit) 1 := by
  refine ⟨fun j hj => ⟨?_, ?_⟩, ⟨1, fun μ _ N s hs => ?_⟩⟩
  · exact spin_jetReg_const (if j = 0 then 1 else 0) _
  · exact spin_jetReg_const 0 _
  · have h0 : 0 ≤ spinFamily.step N := (FormalResearch.JB.stepSize_pos spinFamily.L_pos N).le
    simp [spinFamily] at h0 ⊢
    positivity

/-- The frozen truncated spin family has `bandHi ((), t) = 1` for all `t`. -/
lemma spinFamily_frozen_bandHi (t : ℝ) :
    (frozenFamily (truncSM spinFamily 1) 1).bandHi ((), t) = 1 := by
  have heq : (frozenFamily (truncSM spinFamily 1) 1).G 0 ((), t) = spinFamily.G 0 () ∧
      (frozenFamily (truncSM spinFamily 1) 1).B 0 ((), t) = spinFamily.B 0 () := by
    constructor <;> funext u
    · rw [frozen_truncSM_G0]; simp [spinFamily]
    · rw [frozen_truncSM_B0]; simp [spinFamily]
  unfold SymbolFamily.bandHi
  rw [heq.1, heq.2]
  exact spin_bandHi

/-- The negated frozen truncated spin family has `bandHi ((), t) = 1` for all `t`. -/
lemma spinFamily_neg_frozen_bandHi (t : ℝ) :
    (negFamily (frozenFamily (truncSM spinFamily 1) 1)).bandHi ((), t) = 1 := by
  have heq : (negFamily (frozenFamily (truncSM spinFamily 1) 1)).G 0 ((), t) = spinFamily.G 0 () ∧
      (negFamily (frozenFamily (truncSM spinFamily 1) 1)).B 0 ((), t) = spinFamily.B 0 () := by
    constructor <;> funext u
    · change (frozenFamily (truncSM spinFamily 1) 1).G 0 ((), t) u = spinFamily.G 0 () u
      rw [frozen_truncSM_G0]; simp [spinFamily]
    · change -((frozenFamily (truncSM spinFamily 1) 1).B 0 ((), t) u) = spinFamily.B 0 () u
      rw [frozen_truncSM_B0]; simp [spinFamily]
  unfold SymbolFamily.bandHi
  rw [heq.1, heq.2]
  exact spin_bandHi

/-- `bandHi_reg` holds unconditionally for `spinFamily` at both band ends. -/
theorem spinFamily_bandHi_reg (t0 : ℝ) (μ : Unit) :
    ContDiffOn ℝ 3 (fun t => (frozenFamily (truncSM spinFamily 1) 1).bandHi (μ, t)) (Icc (-t0) t0) ∧
    ContDiffOn ℝ 3 (fun t => (negFamily (frozenFamily (truncSM spinFamily 1) 1)).bandHi (μ, t)) (Icc (-t0) t0) := by
  cases μ
  constructor
  · exact contDiffOn_const.congr fun t _ => spinFamily_frozen_bandHi t
  · exact contDiffOn_const.congr fun t _ => spinFamily_neg_frozen_bandHi t

/-- `BulkActionBddM1 spinFamily univ` holds unconditionally (since `Par = Unit` has a single point
and `actionS0_frozen_contDiffOn_C3` gives `C^3` regularity on `[Jlo, Jhi] × [-t0, t0]`, hence bounded
iterated derivatives on the compact rectangle). -/
theorem spinFamily_bulkActionBddM1 : BulkActionBddM1 spinFamily (univ : Set Unit) := by
  intro K' t0 Jlo Jhi hK' hsub ht0 hJ hH hband
  rcases K'.eq_empty_or_nonempty with rfl | ⟨μ0, hμ0⟩
  · exact ⟨0, fun _ h => h.elim⟩
  cases μ0
  have hK'_eq : K' = univ := Set.eq_univ_of_forall fun u => by cases u; exact hμ0
  subst hK'_eq
  let Fz := frozenFamily (truncSM spinFamily 1) 1
  -- `Fz` is independent of `t`, so `HypOn` and `bandLo/bandHi` hold on `paramSet univ (t0 + 1)`
  have hH_big : HypOn Fz (paramSet (univ : Set Unit) (t0 + 1)) := by
    obtain ⟨gstar, hHg⟩ := spin_hypOn
    refine ⟨gstar, fun p _ => ?_⟩
    rcases p with ⟨⟨⟩, t⟩
    have hG : Fz.G 0 ((), t) = spinFamily.G 0 () := by
      funext u; rw [frozen_truncSM_G0]; simp [spinFamily]
    have hB : Fz.B 0 ((), t) = spinFamily.B 0 () := by
      funext u; rw [frozen_truncSM_B0]; simp [spinFamily]
    rw [hG, hB]
    exact hHg () trivial
  have hcontHi : ContinuousOn Fz.bandHi (paramSet (univ : Set Unit) (t0 + 1)) :=
    continuousOn_const.congr fun p _ => by rcases p with ⟨⟨⟩, t⟩; exact spinFamily_frozen_bandHi t
  have hcontLo : ContinuousOn Fz.bandLo (paramSet (univ : Set Unit) (t0 + 1)) :=
    continuousOn_const.congr fun p _ => by
      rcases p with ⟨⟨⟩, t⟩
      have h1 : Fz.bandLo ((), t) = -((negFamily Fz).bandHi ((), t)) := by rw [negFamily_bandHi, neg_neg]
      rw [h1, spinFamily_neg_frozen_bandHi]
  have hcd3 : ContDiffOn ℝ 3 (fun q : ℝ × ℝ => actionS0 Fz ((), q.2) q.1) (Icc Jlo Jhi ×ˢ Icc (-t0) t0) :=
    actionS0_frozen_contDiffOn_C3_of_compact isCompact_univ subset_rfl spinFamily_DM1 ht0
      (by linarith) hH_big hcontLo hcontHi hband trivial
  let Q : Set (ℝ × ℝ) := Icc Jlo Jhi ×ˢ Icc (-t0) t0
  have hQ_c : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_u : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc hJ).prod (uniqueDiffOn_Icc (by linarith : -t0 < t0))
  have hbdd : ∀ i : Fin 4, ∃ Ci : ℝ, ∀ p ∈ Q,
      ‖iteratedFDerivWithin ℝ i.val (fun q : ℝ × ℝ => actionS0 Fz ((), q.2) q.1) Q p‖ ≤ Ci := fun i =>
    hQ_c.exists_bound_of_continuousOn
      (hcd3.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hQ_u)
  choose C hC using hbdd
  refine ⟨max (max (C 0) (C 1)) (max (C 2) (C 3)), fun μ _ i hi p hp => ?_⟩
  cases μ
  interval_cases i
  · exact (hC 0 p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hC 1 p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hC 2 p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC 3 p hp).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Unconditional M2 spectral conclusions on `spinFamily`: `cor:eigen` (b), (c), (d) for all `M : ℕ`,
together with the non-vacuous hypotheses `IsCompact univ`, `HypOn spinFamily univ`, `DM spinFamily univ 1`. -/
theorem spinFamily_corEigen_parts_uncond (M : ℕ) :
    IsCompact (univ : Set Unit) ∧ HypOn spinFamily (univ : Set Unit) ∧ DM spinFamily (univ : Set Unit) 1 ∧
    CorEigenInverse spinFamily (univ : Set Unit) M ∧
    CorEigenGap1 spinFamily (univ : Set Unit) ∧
    CorEigenGapM spinFamily (univ : Set Unit) M ∧
    CorEigenCount spinFamily (univ : Set Unit) :=
  ⟨isCompact_univ, spin_hypOn, spinFamily_DM1,
    corEigenInverse_m2 spinFamily univ M,
    corEigenGap1_m2 spinFamily univ,
    corEigenGapM_m2 spinFamily univ M,
    corEigenCount_m2 spinFamily univ⟩

/-- `thm:A` (i) at `M = 1` on `spinFamily` (existential conclusion instantiated on `isCompact_univ`,
`spin_hypOn`, `spinFamily_DM1`, `spinFamily_bulkActionBddM1`), modulo `SoftPhaseRegM1 spinFamily univ` alone. -/
theorem spinFamily_thmAi_one_of_soft (hSoft : SoftPhaseRegM1 spinFamily (univ : Set Unit)) :
    ∃ (δ Cn C hM : ℝ) (S : ℕ → Unit → ℝ → ℝ), 0 < δ ∧ SmoothExt spinFamily univ 1 S δ Cn ∧
      ActionFormula spinFamily univ S ∧ EigenRule spinFamily univ 1 S hM C :=
  thmAi_m2_one spinFamily_bulkActionBddM1 hSoft isCompact_univ spin_hypOn spinFamily_DM1

/-- Full `cor:eigen` (a)–(d) on `spinFamily` for every `M : ℕ`, modulo `SoftPhaseRegM1 spinFamily univ` alone. -/
theorem spinFamily_corEigen_of_soft (M : ℕ) (hSoft : SoftPhaseRegM1 spinFamily (univ : Set Unit)) :
    CorEigen spinFamily (univ : Set Unit) M :=
  corEigen_m2 M spinFamily_bulkActionBddM1 hSoft

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.spinFamily_bulkActionBddM1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_bulkActionBddM1

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.spinFamily_corEigen_parts_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_corEigen_parts_uncond

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.spinFamily_thmAi_one_of_soft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_thmAi_one_of_soft

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.spinFamily_corEigen_of_soft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_corEigen_of_soft

end FormalResearch.JacobiEigenvectors.TheoremA

end
