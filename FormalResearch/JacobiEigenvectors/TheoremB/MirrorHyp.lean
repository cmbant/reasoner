module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.TheoremA.Statements
public import FormalResearch.JacobiEigenvectors.TheoremA.GeometryStatements
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZeroCore
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkProof
public import FormalResearch.JacobiEigenvectors.TheoremB.StdDM
public import FormalResearch.JacobiEigenvectors.TheoremB.NegColumns

/-!
# Paper J, the standing hypotheses under the mirror `s -> L - s` (`mirrorFamily`)

Source: Paper J, Section 4.1 (`thmA.tex`, the hypotheses (H1)--(H3) and the standing assumptions `StdAssump`), applied to the
mirror family `mirrorFamily F` (`s -> L - s` in `G_h`, `B_h`, `G_j`, `B_j`; the right-edge charts).  The analogue for the gauge
family is `TheoremB.NegColumns` (`hyp_neg`, `jetReg_neg`, `ek_neg`, `stdAssump_neg`).

Claim class: **proved** (every statement below is a pure reparametrisation argument; no analytic input).

## Proved here (axiom-pinned)

* `hyp_mirror`: `Hyp L G0 B0 g -> Hyp L (fun s => G0 (L - s)) (fun s => B0 (L - s)) g`.  `E_0`, `T`, `f_+`, `f_-` reflect, `X_s^{+-}` are unchanged,
  the H2 interval `[a,b]` becomes `[L-b, L-a]` (the two collision clauses swap), and the maximiser `u_c` of (H3) becomes `L - u_c`
  (the second derivative is unchanged, `deriv_deriv_refl`).  Nothing is added or weakened.
* `hypOn_mirror`, `jetReg_mirror`, `dm_mirror`, `ek_mirror`, `principalReg_mirror`, `coreReg_mirror`, `frozenReg_mirror`,
  `stdDM_mirror`, `stdAssump_mirror`: the mirror transfer of every standing predicate used by the charts (`HypOn`, `JetReg`, `DM`,
  `EK`, `PrincipalReg`, `CoreReg` of `StepZeroCore`, `HypMorse.FrozenReg`, `StdDM`, `StdAssump`).
* The identities of the family operations: `mirrorFamily_mirrorFamily` (`mirror (mirror F) = F`), `mirrorFamily_frozenFamily`
  (`mirror (frozen F K) = frozen (mirror F) K`), `mirrorFamily_negFamily` (`mirror (neg F) = neg (mirror F)`).

## Not here

The `geom` and `G_lb` fields of `SoftEdgeCore.FamilyInputs` are not transferred: `geom` mentions the core's `uc`, `eta`, `delta0`
(the mirror core has `uc = L - uc`, handled by `SoftEdgeCore.Mirror`), and `G_lb` is `g <= G_0` on `[0,L]`, which is
`(hyp).G0_lb` (it transfers with `hyp_mirror`).  No statement of the paper is stated or changed here.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Set Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open scoped Pointwise

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Scalar mirror identities for `E_0`, `f_+`, `f_-`, `X_s^{+-}` -/

section Scalar

variable (L : ℝ) (G0 B0 : ℝ → ℝ)

theorem E0_mirror_eq (s : ℝ) : E0 L (fun u => G0 (L - u)) s = E0 L G0 (L - s) := by
  simp only [E0]
  ring

theorem fPlus_mirror_eq (u : ℝ) :
    fPlus L (fun s => G0 (L - s)) (fun s => B0 (L - s)) u = fPlus L G0 B0 (L - u) := by
  simp only [fPlus, E0_mirror_eq]

theorem fMinus_mirror_eq (u : ℝ) :
    fMinus L (fun s => G0 (L - s)) (fun s => B0 (L - s)) u = fMinus L G0 B0 (L - u) := by
  simp only [fMinus, E0_mirror_eq]

theorem fPlus_mirror_fun :
    fPlus L (fun s => G0 (L - s)) (fun s => B0 (L - s)) = fun u => fPlus L G0 B0 (L - u) :=
  funext (fPlus_mirror_eq L G0 B0)

theorem fMinus_mirror_fun :
    fMinus L (fun s => G0 (L - s)) (fun s => B0 (L - s)) = fun u => fMinus L G0 B0 (L - u) :=
  funext (fMinus_mirror_eq L G0 B0)

theorem Tfun_mirror_fun (X : ℝ) :
    Tfun L (fun s => G0 (L - s)) (fun s => B0 (L - s)) X = fun u => Tfun L G0 B0 X (L - u) :=
  funext (tfun_mirror G0 B0 L X)

/-- The image of `[0, L]` under `f_+` of the mirror is the same set. -/
theorem fPlus_image_mirror :
    fPlus L (fun s => G0 (L - s)) (fun s => B0 (L - s)) '' Icc 0 L = fPlus L G0 B0 '' Icc 0 L := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨L - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, (fPlus_mirror_eq L G0 B0 u).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨L - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
    rw [fPlus_mirror_eq, sub_sub_cancel]

theorem fMinus_image_mirror :
    fMinus L (fun s => G0 (L - s)) (fun s => B0 (L - s)) '' Icc 0 L = fMinus L G0 B0 '' Icc 0 L := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨L - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, (fMinus_mirror_eq L G0 B0 u).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨L - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
    rw [fMinus_mirror_eq, sub_sub_cancel]

/-- `X_s^+` of the mirror symbols is that of the original (`max_{[0,L]} f_+` over the same image). -/
theorem Xsp_mirror : Xsp L (fun s => G0 (L - s)) (fun s => B0 (L - s)) = Xsp L G0 B0 := by
  unfold Xsp
  rw [fPlus_image_mirror]

/-- `X_s^-` of the mirror symbols is that of the original. -/
theorem Xsm_mirror : Xsm L (fun s => G0 (L - s)) (fun s => B0 (L - s)) = Xsm L G0 B0 := by
  unfold Xsm
  rw [fMinus_image_mirror]

end Scalar

/-- Reflection of a derivative: `d/du f(L - u) = -f'(L - u)` (unconditional, `deriv` is `0` at a non-differentiable point). -/
theorem deriv_refl_sub (f : ℝ → ℝ) (L u : ℝ) : deriv (fun v => f (L - v)) u = -deriv f (L - u) :=
  deriv_comp_const_sub f L u

/-- The second derivative of `f(L - .)` is the second derivative of `f` at `L - .` (two sign changes). -/
theorem deriv_deriv_refl (f : ℝ → ℝ) (L u : ℝ) :
    deriv (deriv (fun v => f (L - v))) u = deriv (deriv f) (L - u) := by
  have h1 : deriv (fun v => f (L - v)) = fun w => -deriv f (L - w) :=
    funext fun w => deriv_refl_sub f L w
  rw [h1, deriv.fun_neg, deriv_refl_sub (deriv f) L u, neg_neg]

/-! ### (H1)--(H3) under the mirror -/

/-- **(H1)--(H3) are invariant under the mirror** `s -> L - s` (`G_0`, `B_0` reflected): `f_+`, `f_-`, `T` and `X_s^{+-}` reflect or
stay fixed, the H2 interval `[a,b]` becomes `[L-b, L-a]` with the collision clauses swapped, and the maximiser/minimiser `u_c` becomes
`L - u_c` (the first derivative changes sign, the second does not). -/
theorem hyp_mirror {L : ℝ} {G0 B0 : ℝ → ℝ} {g : ℝ} (h : Hyp L G0 B0 g) :
    Hyp L (fun s => G0 (L - s)) (fun s => B0 (L - s)) g where
  gstar_pos := h.gstar_pos
  G0_lb := fun u hu => h.G0_lb (L - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  H2 := by
    intro X hX1 hX2
    rw [Xsm_mirror] at hX1
    rw [Xsp_mirror] at hX2
    obtain ⟨a, b, ha0, hab, hbL, hset, ha, hb, ha0', hbL'⟩ := h.H2 X hX1 hX2
    have hT := Tfun_mirror_fun L G0 B0 X
    refine ⟨L - b, L - a, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · have key : ∀ u : ℝ, (u ∈ Icc 0 L ∩ {u | 0 ≤ Tfun L (fun s => G0 (L - s)) (fun s => B0 (L - s)) X u}) ↔
          (L - u ∈ Icc 0 L ∩ {u | 0 ≤ Tfun L G0 B0 X u}) := by
        intro u
        simp only [mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, tfun_mirror]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨by linarith, by linarith⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨by linarith, by linarith⟩, h3⟩
      ext u
      rw [key u, hset]
      simp only [Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    · intro hpos
      obtain ⟨h1, h2⟩ := hb (by linarith)
      rw [hT]
      refine ⟨?_, ?_⟩
      · show Tfun L G0 B0 X (L - (L - b)) = 0
        rw [sub_sub_cancel]
        exact h1
      · rw [deriv_refl_sub (Tfun L G0 B0 X) L (L - b), sub_sub_cancel]
        exact neg_ne_zero.mpr h2
    · intro hlt
      obtain ⟨h1, h2⟩ := ha (by linarith)
      rw [hT]
      refine ⟨?_, ?_⟩
      · show Tfun L G0 B0 X (L - (L - a)) = 0
        rw [sub_sub_cancel]
        exact h1
      · rw [deriv_refl_sub (Tfun L G0 B0 X) L (L - a), sub_sub_cancel]
        exact neg_ne_zero.mpr h2
    · intro h0
      show X = B0 (L - 0)
      rw [sub_zero]
      exact hbL' (by linarith)
    · intro h0
      show X = B0 (L - L)
      rw [sub_self]
      exact ha0' (by linarith)
  H3p := by
    obtain ⟨uc, h0, hL, hu, hd⟩ := h.H3p
    refine ⟨L - uc, by linarith, by linarith, fun u hu' => ?_, ?_⟩
    · have hmem : L - u ∈ Icc 0 L := ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
      rw [fPlus_mirror_eq, Xsp_mirror]
      exact (hu (L - u) hmem).trans ⟨fun e => by linarith, fun e => by linarith⟩
    · rw [fPlus_mirror_fun, deriv_deriv_refl (fPlus L G0 B0) L (L - uc), sub_sub_cancel]
      exact hd
  H3m := by
    obtain ⟨uc, h0, hL, hu, hd⟩ := h.H3m
    refine ⟨L - uc, by linarith, by linarith, fun u hu' => ?_, ?_⟩
    · have hmem : L - u ∈ Icc 0 L := ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
      rw [fMinus_mirror_eq, Xsm_mirror]
      exact (hu (L - u) hmem).trans ⟨fun e => by linarith, fun e => by linarith⟩
    · rw [fMinus_mirror_fun, deriv_deriv_refl (fMinus L G0 B0) L (L - uc), sub_sub_cancel]
      exact hd

omit [TopologicalSpace Par] in
theorem hypOn_mirror {F : SymbolFamily Par} {K : Set Par} (h : HypOn F K) : HypOn (mirrorFamily F) K := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun μ hμ => hyp_mirror (hg μ hμ)⟩

/-! ### Regularity under the mirror -/

/-- The mirror of a `C^r` jet family with jointly continuous derivatives is one of the same kind (`JetReg`).  The derivatives of
`f(L - .)` on `[0,L]` are `(-1)^i` times those of `f` at `L - .`, by `iteratedDerivWithin_comp_const_sub`. -/
theorem jetReg_mirror {f : Par → ℝ → ℝ} {K : Set Par} {L : ℝ} {r : ℕ} (h : JetReg f K L r) :
    JetReg (fun μ s => f μ (L - s)) K L r := by
  have hmapI : MapsTo (fun s : ℝ => L - s) (Icc 0 L) (Icc 0 L) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have haff : ∀ n : WithTop ℕ∞, ContDiff ℝ n (fun s : ℝ => L - s) := fun n => contDiff_const.sub contDiff_id
  refine ⟨fun μ hμ => (h.1 μ hμ).comp (haff _).contDiffOn hmapI, fun i hi => ?_⟩
  have hcontMap : ContinuousOn (fun p : Par × ℝ => (p.1, L - p.2)) (K ×ˢ Icc 0 L) :=
    (Continuous.prodMk continuous_fst (continuous_const.sub continuous_snd)).continuousOn
  have hmapK : MapsTo (fun p : Par × ℝ => (p.1, L - p.2)) (K ×ˢ Icc 0 L) (K ×ˢ Icc 0 L) :=
    fun p hp => ⟨hp.1, hmapI hp.2⟩
  have hset : L +ᵥ -Icc (0 : ℝ) L = Icc 0 L := by
    ext x
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Set.mem_neg, Set.mem_Icc] at hy
      rw [vadd_eq_add, Set.mem_Icc]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · intro hx
      refine ⟨x - L, ?_, by rw [vadd_eq_add]; ring⟩
      rw [Set.mem_neg, Set.mem_Icc]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcont : ContinuousOn (fun p : Par × ℝ => (-1 : ℝ) ^ i * iteratedDerivWithin i (f p.1) (Icc 0 L) (L - p.2))
      (K ×ˢ Icc 0 L) :=
    continuousOn_const.mul ((h.2 i hi).comp hcontMap hmapK)
  refine hcont.congr (fun p _ => ?_)
  show iteratedDerivWithin i (fun s => f p.1 (L - s)) (Icc 0 L) p.2 = (-1 : ℝ) ^ i * iteratedDerivWithin i (f p.1) (Icc 0 L) (L - p.2)
  rw [iteratedDerivWithin_comp_const_sub (f := f p.1) (c := L) (s := Icc 0 L) (n := i), hset]
  simp only [smul_eq_mul]

theorem dm_mirror {F : SymbolFamily Par} {K : Set Par} {M : ℕ} (h : DM F K M) : DM (mirrorFamily F) K M where
  reg := fun j hj => ⟨jetReg_mirror (h.reg j hj).1, jetReg_mirror (h.reg j hj).2⟩
  rem := by
    obtain ⟨C, hC⟩ := h.rem
    refine ⟨C, fun μ hμ N s hs => ?_⟩
    have hs' : F.L - s ∈ Icc 0 F.L := ⟨by linarith [show s ≤ F.L from hs.2], by linarith [show (0 : ℝ) ≤ s from hs.1]⟩
    exact hC μ hμ N (F.L - s) hs'

theorem ek_mirror {F : SymbolFamily Par} {P : Set Par} {Kd r : ℕ} (h : EK F P Kd r) : EK (mirrorFamily F) P Kd r where
  budget := h.budget
  reg := fun j hj => ⟨jetReg_mirror (h.reg j hj).1, jetReg_mirror (h.reg j hj).2⟩
  rem := by
    obtain ⟨C, hC⟩ := h.rem
    refine ⟨C, fun μ hμ N s hs => ?_⟩
    have hs' : F.L - s ∈ Icc 0 F.L := ⟨by linarith [show s ≤ F.L from hs.2], by linarith [show (0 : ℝ) ≤ s from hs.1]⟩
    exact hC μ hμ N (F.L - s) hs'

theorem principalReg_mirror {F : SymbolFamily Par} {K : Set Par} {r : ℕ} (h : PrincipalReg F K r) :
    PrincipalReg (mirrorFamily F) K r :=
  ⟨jetReg_mirror h.1, jetReg_mirror h.2⟩

theorem coreReg_mirror {F : SymbolFamily Par} {P : Set Par} {e : ℕ} (h : CoreReg F P e) :
    CoreReg (mirrorFamily F) P e where
  compact := h.compact
  regG := jetReg_mirror h.regG
  regB := by
    have hmapI : MapsTo (fun s : ℝ => F.L - s) (Icc 0 F.L) (Icc 0 F.L) :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcontMap : ContinuousOn (fun p : Par × ℝ => (p.1, F.L - p.2)) (P ×ˢ Icc 0 F.L) :=
      (Continuous.prodMk continuous_fst (continuous_const.sub continuous_snd)).continuousOn
    have hmapK : MapsTo (fun p : Par × ℝ => (p.1, F.L - p.2)) (P ×ˢ Icc 0 F.L) (P ×ˢ Icc 0 F.L) :=
      fun p hp => ⟨hp.1, hmapI hp.2⟩
    exact h.regB.comp hcontMap hmapK
  rem := by
    obtain ⟨C0, hC⟩ := h.rem
    refine ⟨C0, fun μ hμ N hN s hs => ?_⟩
    have hs' : F.L - s ∈ Icc 0 F.L := ⟨by linarith [show s ≤ F.L from hs.2], by linarith [show (0 : ℝ) ≤ s from hs.1]⟩
    exact hC μ hμ N hN (F.L - s) hs'

/-- `FrozenReg` (the regularity and remainder of the frozen family) under the mirror; the budget is unchanged. -/
theorem frozenReg_mirror {F : SymbolFamily Par} {K : Set Par} {Kidx r : ℕ} (h : HypMorse.FrozenReg F K Kidx r) :
    HypMorse.FrozenReg (mirrorFamily F) K Kidx r where
  budget := h.budget
  reg := fun j hj => ⟨jetReg_mirror (h.reg j hj).1, jetReg_mirror (h.reg j hj).2.1,
    jetReg_mirror (h.reg j hj).2.2.1, jetReg_mirror (h.reg j hj).2.2.2⟩
  rem := by
    obtain ⟨C, hC⟩ := h.rem
    refine ⟨C, fun μ hμ N s hs => ?_⟩
    have hs' : F.L - s ∈ Icc 0 F.L := ⟨by linarith [show s ≤ F.L from hs.2], by linarith [show (0 : ℝ) ≤ s from hs.1]⟩
    exact hC μ hμ N (F.L - s) hs'

/-- The part of `(D_1)`, `(E_Kidx)` that `thm:B` uses, under the mirror. -/
theorem stdDM_mirror {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} (h : StdDM F K Kidx) :
    StdDM (mirrorFamily F) K Kidx :=
  ⟨dm_mirror h.d1, by
    obtain ⟨r, hr⟩ := h.frozen
    exact ⟨r, frozenReg_mirror hr⟩⟩

/-- **The standing assumptions are invariant under the mirror** (`StdAssump`: compactness, `(E_K)`, (H1)--(H3)). -/
theorem stdAssump_mirror {F : SymbolFamily Par} {P : Set Par} {Kd r : ℕ} (h : StdAssump F P Kd r) :
    StdAssump (mirrorFamily F) P Kd r :=
  ⟨h.1, ek_mirror h.2.1, hypOn_mirror h.2.2⟩

/-! ### Identities of the family operations -/

/-- `mirror (mirror F) = F`. -/
theorem mirrorFamily_mirrorFamily {Par : Type*} (F : SymbolFamily Par) : mirrorFamily (mirrorFamily F) = F := by
  cases F with
  | mk L L_pos Gh Bh G B =>
    simp only [mirrorFamily, sub_sub_cancel]

/-- `mirror (frozen F K) = frozen (mirror F) K`: the two reflections of the parity freezing agree. -/
theorem mirrorFamily_frozenFamily {Par : Type*} (F : SymbolFamily Par) (Kidx : ℕ) :
    mirrorFamily (frozenFamily F Kidx) = frozenFamily (mirrorFamily F) Kidx := rfl

/-- `mirror` and the gauge `neg` commute. -/
theorem mirrorFamily_negFamily {Par : Type*} (F : SymbolFamily Par) :
    mirrorFamily (negFamily F) = negFamily (mirrorFamily F) := rfl

/-- The standing assumptions of the mirror of the frozen family, from those of the frozen family. -/
theorem stdAssump_mirror_frozen {F : SymbolFamily Par} {Kidx : ℕ} {P : Set (Par × ℝ)} {Kd r : ℕ}
    (h : StdAssump (frozenFamily F Kidx) P Kd r) :
    StdAssump (frozenFamily (mirrorFamily F) Kidx) P Kd r := by
  rw [← mirrorFamily_frozenFamily]
  exact stdAssump_mirror h

/-- **The four families of the chart cores** (`frozen`, its mirror, its negation, and the mirror of the negation) all satisfy
`StdAssump` from the frozen family's alone (`stdAssump_mirror`, `stdAssump_neg`). -/
theorem stdAssump_chart_families {F : SymbolFamily Par} {Kidx : ℕ} {P : Set (Par × ℝ)} {Kd r : ℕ}
    (h : StdAssump (frozenFamily F Kidx) P Kd r) :
    StdAssump (frozenFamily F Kidx) P Kd r ∧ StdAssump (mirrorFamily (frozenFamily F Kidx)) P Kd r ∧
      StdAssump (negFamily (frozenFamily F Kidx)) P Kd r ∧
      StdAssump (mirrorFamily (negFamily (frozenFamily F Kidx))) P Kd r :=
  ⟨h, stdAssump_mirror h, stdAssump_neg h, stdAssump_mirror (stdAssump_neg h)⟩

end FormalResearch.JacobiEigenvectors.TheoremB

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.E0_mirror_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.E0_mirror_eq

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.fPlus_mirror_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.fPlus_mirror_eq

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.Xsp_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.Xsp_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.Xsm_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.Xsm_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.deriv_deriv_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.deriv_deriv_refl

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.hyp_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.hyp_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.hypOn_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.hypOn_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.jetReg_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.jetReg_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.dm_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.dm_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.ek_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.ek_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.principalReg_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.principalReg_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.coreReg_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.coreReg_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.frozenReg_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.frozenReg_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.stdDM_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.stdDM_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.stdAssump_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.stdAssump_mirror

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.mirrorFamily_mirrorFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.mirrorFamily_mirrorFamily

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.mirrorFamily_frozenFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.mirrorFamily_frozenFamily

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.mirrorFamily_negFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.mirrorFamily_negFamily

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.stdAssump_mirror_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.stdAssump_mirror_frozen

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.stdAssump_chart_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.stdAssump_chart_families
