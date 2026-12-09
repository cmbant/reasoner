module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.ChartInputs
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Turn
public import FormalResearch.JacobiEigenvectors.TheoremB.MirrorHyp
public import FormalResearch.JacobiEigenvectors.TheoremB.TwoOrdersBulk
public import FormalResearch.JacobiEigenvectors.TheoremB.StdDM

/-!
# Paper J, bulk half of `ChartCores` (m = 1), part 1: the standing hypotheses of the frozen family and its mirror

Source: `thm:cha-I` hypotheses (`sec:tha-standing`), `thmB.tex` (mirror symmetry of the right bulk charts).

`BulkStd Fz P Kidx` bundles the hypotheses under which the bulk core constructors of Phase III run on the parameter set `P`
(compact; `(H1)`--`(H3)`; `PrincipalReg Fz P 5`, i.e. `G_0, B_0 ∈ C^5` with jointly continuous jets; `(E_Kidx)` with some `r`).
`bulkStd_frozen` proves it for `Fz = frozenFamily F Kidx` on `paramSet K t'` for small `t'` from `HypOn F K` and `DM F K (2 Kidx + 1)`
(`stdAssump_frozen_all`; the regularity `5` is covered by the budget, `regBudget _ ≥ 14`).  `BulkStd.mirror` transfers it to `mirrorFamily Fz`
(`hypOn_mirror`, `principalReg_mirror`, `ek_mirror`), and `BulkStd.mono` restricts it to a compact subset.  Also here: the band ends of the mirror
(`bandHi_mirror'`, `bandLo_mirror'`) and the allowed-set facts of `(H2)` (`allowed_facts`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par]

/-- **Standing hypotheses of the bulk core constructors on `P`** (module docstring); proved, not assumed, for the frozen family
and its mirror by `bulkStd_frozen`, `BulkStd.mirror`. -/
structure BulkStd (Fz : SymbolFamily Par) (P : Set Par) (Kidx : ℕ) : Prop where
  compact : IsCompact P
  hyp : HypOn Fz P
  reg : PrincipalReg Fz P 5
  ek : ∃ r : ℕ, EK Fz P Kidx r

/-- `PrincipalReg` on a subset of the parameters. -/
theorem principalReg_mono_set {Fz : SymbolFamily Par} {P P' : Set Par} {r : ℕ} (h : PrincipalReg Fz P r) (hsub : P' ⊆ P) :
    PrincipalReg Fz P' r :=
  ⟨⟨fun μ hμ => h.1.1 μ (hsub hμ), fun i hi => (h.1.2 i hi).mono (Set.prod_mono hsub subset_rfl)⟩,
   ⟨fun μ hμ => h.2.1 μ (hsub hμ), fun i hi => (h.2.2 i hi).mono (Set.prod_mono hsub subset_rfl)⟩⟩

/-- `(E_Kidx)` with any `r` covers `PrincipalReg _ _ 5`: the budget gives `r ≥ regBudget _ ≥ 14`. -/
theorem principalReg_five_of_ek {Fz : SymbolFamily Par} {P : Set Par} {Kidx r : ℕ} (h : EK Fz P Kidx r) :
    PrincipalReg Fz P 5 := by
  have hr : 5 ≤ r := by
    have := h.budget
    unfold regBudget at this
    omega
  have h0 := h.reg 0 (Nat.zero_le _)
  simp only [mul_zero, Nat.sub_zero] at h0
  exact principalReg_mono ⟨h0.1, h0.2⟩ hr

/-- The standing hypotheses restrict to a compact subset of the parameters. -/
theorem BulkStd.mono {Fz : SymbolFamily Par} {P P' : Set Par} {Kidx : ℕ} (h : BulkStd Fz P Kidx) (hsub : P' ⊆ P)
    (hP' : IsCompact P') : BulkStd Fz P' Kidx :=
  ⟨hP', let ⟨g, hg⟩ := h.hyp; ⟨g, fun μ hμ => hg μ (hsub hμ)⟩, principalReg_mono_set h.reg hsub,
    let ⟨r, hr⟩ := h.ek; ⟨r, EK_mono_set hr hsub⟩⟩

/-- The standing hypotheses of the mirror family (`hypOn_mirror`, `principalReg_mirror`, `ek_mirror`). -/
theorem BulkStd.mirror {Fz : SymbolFamily Par} {P : Set Par} {Kidx : ℕ} (h : BulkStd Fz P Kidx) :
    BulkStd (mirrorFamily Fz) P Kidx :=
  ⟨h.compact, hypOn_mirror h.hyp, principalReg_mirror h.reg, let ⟨r, hr⟩ := h.ek; ⟨r, ek_mirror hr⟩⟩

/-- **The standing hypotheses of the frozen family** on `paramSet K t'`, for all small `t'`: from `HypOn F K` and `StdDM F K Kidx`
on a compact `K` (`stdAssump_frozen_all_of_stdDM`, i.e. `frozenStandard_of_reg`). -/
theorem bulkStd_frozen {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} (hK : IsCompact K) (hH : HypOn F K)
    (hD : StdDM F K Kidx) :
    ∃ t1 : ℝ, 0 < t1 ∧ ∀ t' : ℝ, 0 < t' → t' ≤ t1 → BulkStd (frozenFamily F Kidx) (paramSet K t') Kidx := by
  obtain ⟨t1, ht1, r, h⟩ := stdAssump_frozen_all_of_stdDM F K Kidx hK hH hD
  refine ⟨t1, ht1, fun t' h0 h1 => ?_⟩
  obtain ⟨hc, hE, hHyp⟩ := h t' h0 h1 Kidx le_rfl
  exact ⟨hc, hHyp, principalReg_five_of_ek hE, r, hE⟩

omit [TopologicalSpace Par] in
/-- `X_s^+` of the mirror family. -/
theorem bandHi_mirror' (Fz : SymbolFamily Par) (μ : Par) : (mirrorFamily Fz).bandHi μ = Fz.bandHi μ :=
  Xsp_mirror Fz.L (Fz.G 0 μ) (Fz.B 0 μ)

omit [TopologicalSpace Par] in
/-- `X_s^-` of the mirror family. -/
theorem bandLo_mirror' (Fz : SymbolFamily Par) (μ : Par) : (mirrorFamily Fz).bandLo μ = Fz.bandLo μ :=
  Xsm_mirror Fz.L (Fz.G 0 μ) (Fz.B 0 μ)

omit [TopologicalSpace Par] in
/-- **`(H2)` consequences at a bulk energy**: for `X` strictly inside the band at `p`, the allowed set is nonempty and lies in `[0, L]`, so
`0 ≤ u_-(X)` and `u_+(X) ≤ L`. -/
theorem allowed_facts {Fz : SymbolFamily Par} {P : Set Par} (hH : HypOn Fz P) {p : Par} (hp : p ∈ P) {X : ℝ}
    (h1 : Fz.bandLo p < X) (h2 : X < Fz.bandHi p) :
    (Icc 0 Fz.L ∩ {u | 0 ≤ Tfun Fz.L (Fz.G 0 p) (Fz.B 0 p) X u}).Nonempty ∧ 0 ≤ Fz.uMinus p X ∧ Fz.uPlus p X ≤ Fz.L := by
  obtain ⟨g, hg⟩ := hH
  obtain ⟨a, b, ha0, hab, hbL, hEqSet, -⟩ := (hg p hp).H2 X h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hEqSet]; exact ⟨a, left_mem_Icc.mpr hab⟩
  · rw [SymbolFamily.uMinus, hEqSet, csInf_Icc hab]; exact ha0
  · rw [SymbolFamily.uPlus, hEqSet, csSup_Icc hab]; exact hbL

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkStd_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkStd_frozen

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.BulkStd.mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BulkStd.mirror

end FormalResearch.JacobiEigenvectors.Charts
