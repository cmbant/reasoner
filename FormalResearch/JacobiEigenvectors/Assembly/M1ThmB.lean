module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M1SoftHalf
public import FormalResearch.JacobiEigenvectors.Assembly.HeadlinesOfCore
public import FormalResearch.JacobiEigenvectors.Assembly.CoverGlue

/-!
# Paper J, Milestone M1: `thm:B`, `cor:fermions` and `thm:A (ii)` at `m = 1` on all of a compact `K`

Source: `thm:B` and `cor:fermions` (`thmB.tex`, `main_results.tex`), `thm:A (ii)` (`thmA.tex`), finite-cover gluing (`Assembly/CoverGlue.lean`).

From the standing hypotheses `K` compact, `HypOn F K`, `DM F K 3` and the named soft-half input `SoftHalfAt F K 1` (`Assembly/M1SoftHalf.lean`), every `μ0 ∈ K`
has a compact neighbourhood `K'` in `K` with chart cores `D` on `paramSet K' t0` (`exists_localCore_m1`: bulk half `exists_bulkHalf_local` with the windows of `SoftHalfAt`),
`TrackBInputs (ChartInputs.ofCore D)` and `EigGapBound F K'`; `thmB_of_core` gives `ThmB` on each piece and `thmB_of_cover` glues finitely many of them
(`IsCompact.elim_nhdsWithin_subcover'`).  The splices are the midpoints of the bulk overlaps `(c', c)`, which lie in the open overlap (`SplicesInWindow`), so the
conclusion carries no splice premise.

* `ThmBOnCover`: the conclusion of `ThmB` on `K` for a finite family of chart bundles on pieces `Kα i` (the conclusion of `ThmBCover`): `C`, `h_m` uniform with `C h_m^m < 1`, and for each `μ ∈ K`
  a piece `i ∋ μ` with `‖Ĝ - U_h‖ ≤ C h^m`, the polar factor of `Ĝ` orthogonal and within `2 C h^m` of `U_h`, for every `h = F.step N ≤ h_m` and every eigen-system.
* `thmB_m1_of_softHalfAt` (**thm:B at `m = 1`**), `corFermions_m1_of_softHalfAt` (**cor:fermions at `m = 1`**), `thmAii_m1_of_softHalfAt` (**thm:A (ii) at `m = 1`**).
-/

@[expose] public section

noncomputable section

universe u

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB
open scoped Matrix.Norms.L2Operator MatrixOrder Matrix

variable {Par : Type u} [TopologicalSpace Par]

/-- The splices at the midpoints of the bulk overlaps `(c', c)` of the blocks of `CI`. -/
def midSplice {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) : Fin CI.nb → ℝ :=
  fun ν => ((CI.bulkL ν).c' + (CI.bulkL ν).c) / 2

/-- The midpoint splices lie in the open overlap (`geom_pos : c' < c`). -/
theorem splicesInWindow_mid {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) : SplicesInWindow CI (midSplice CI) := fun ν => by
  have h := (CI.bulkL ν).geom_pos.2.1
  unfold midSplice
  constructor <;> linarith

/-- **The conclusion of `ThmB` on `K` for a finite family of chart bundles** (the conclusion of `ThmBCover`, `Assembly/CoverGlue.lean`). -/
def ThmBOnCover (F : SymbolFamily Par) (K : Set Par) (m q Kidx : ℕ) (U V : ℝ → ℝ → ℝ) (cPC CPC : ℝ)
    {ι : Type*} (Kα : ι → Set Par) (t0α : ι → ℝ) (CI : ∀ i, ChartInputs F (Kα i) Kidx (t0α i) m q U V cPC CPC)
    (spl : ∀ i, Fin (CI i).nb → ℝ) : Prop :=
  ∃ C hm : ℝ, 0 < hm ∧ C * hm ^ m < 1 ∧ ∀ μ ∈ K, ∃ i, μ ∈ Kα i ∧ ∀ N : ℕ, F.step N ≤ hm →
    ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (F.jacobiMat μ N) Xs Um →
      ‖compMatrix (CI i) (spl i) μ N Xs - Um‖ ≤ C * F.step N ^ m ∧
      (compMatrix (CI i) (spl i) μ N Xs * (CFC.sqrt ((compMatrix (CI i) (spl i) μ N Xs)ᵀ * compMatrix (CI i) (spl i) μ N Xs))⁻¹)ᵀ *
          (compMatrix (CI i) (spl i) μ N Xs * (CFC.sqrt ((compMatrix (CI i) (spl i) μ N Xs)ᵀ * compMatrix (CI i) (spl i) μ N Xs))⁻¹) = 1 ∧
      ‖compMatrix (CI i) (spl i) μ N Xs * (CFC.sqrt ((compMatrix (CI i) (spl i) μ N Xs)ᵀ * compMatrix (CI i) (spl i) μ N Xs))⁻¹ - Um‖
        ≤ 2 * C * F.step N ^ m

/-- **The conclusion of `CorFermions` on `K` for a finite family of chart bundles**: `JB.FermionConcl` for `Ĝ` and `U_h` with error `C h^m`. -/
def CorFermionsOnCover (F : SymbolFamily Par) (K : Set Par) (m q Kidx : ℕ) (U V : ℝ → ℝ → ℝ) (cPC CPC : ℝ)
    {ι : Type*} (Kα : ι → Set Par) (t0α : ι → ℝ) (CI : ∀ i, ChartInputs F (Kα i) Kidx (t0α i) m q U V cPC CPC)
    (spl : ∀ i, Fin (CI i).nb → ℝ) : Prop :=
  ∃ C hm : ℝ, 0 < hm ∧ C * hm ^ m < 1 ∧ ∀ μ ∈ K, ∃ i, μ ∈ Kα i ∧ ∀ N : ℕ, F.step N ≤ hm →
    ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (F.jacobiMat μ N) Xs Um →
      FormalResearch.JB.FermionConcl (compMatrix (CI i) (spl i) μ N Xs) Um (C * F.step N ^ m)

/-- `cor:fermions` on a cover from `thm:B` on the cover (`JB.jb_fermions` from `‖Ĝ - U‖ ≤ C h^m < 1`, as `corFermions_of_thmB`). -/
theorem CorFermionsOnCover.of_thmB {F : SymbolFamily Par} {K : Set Par} {m q Kidx : ℕ} {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}
    {ι : Type*} {Kα : ι → Set Par} {t0α : ι → ℝ} {CI : ∀ i, ChartInputs F (Kα i) Kidx (t0α i) m q U V cPC CPC}
    {spl : ∀ i, Fin (CI i).nb → ℝ} (h : ThmBOnCover F K m q Kidx U V cPC CPC Kα t0α CI spl) :
    CorFermionsOnCover F K m q Kidx U V cPC CPC Kα t0α CI spl := by
  obtain ⟨C, hm, hm0, hCm, hall⟩ := h
  refine ⟨C, hm, hm0, hCm, fun μ hμ => ?_⟩
  obtain ⟨i, hi, hb⟩ := hall μ hμ
  refine ⟨i, hi, fun N hN Xs Um hE => ?_⟩
  have hst : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hlt : C * F.step N ^ m < 1 := by
    rcases le_or_gt 0 C with hC | hC
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hst.le hN m) hC).trans_lt hCm
    · have : C * F.step N ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.le (by positivity)
      linarith
  exact FormalResearch.JB.jb_fermions _ Um hE.orth (hb N hN Xs Um hE).1 hlt

variable {F : SymbolFamily Par} {K : Set Par}

/-- The local pieces at `m = 1` as one finite family: from `exists_localCore_m1` and a finite subcover of the compact `K`, finitely many compact `Kα i ⊆ K` covering `K`,
`t0α i > 0`, and chart cores `D i` on `paramSet (Kα i) (t0α i)` with `TrackBInputs (ChartInputs.ofCore (D i))` and `EigGapBound F (Kα i)`. -/
theorem exists_cover_cores_m1 [RegularSpace Par] (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K 1) (hsoft : SoftHalfAt F K 1) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ) (D : ∀ i, ChartCores F (Kα i) 1 (t0α i) 1 2),
      K ⊆ ⋃ i, Kα i ∧ (∀ i, Kα i ⊆ K) ∧ (∀ i, IsCompact (Kα i)) ∧ (∀ i, 0 < t0α i) ∧
      (∀ i, TrackBInputs (ChartInputs.ofCore (D i))) ∧ ∀ i, EigGapBound F (Kα i) := by
  have hloc : ∀ μ (hμ : μ ∈ K), ∃ K' : Set Par, K' ∈ 𝓝[K] μ ∧ K' ⊆ K ∧ IsCompact K' ∧ ∃ t0 : ℝ, 0 < t0 ∧
      ∃ D : ChartCores F K' 1 t0 1 2, TrackBInputs (ChartInputs.ofCore D) ∧ EigGapBound F K' :=
    fun μ hμ => exists_localCore_m1 (Kidx := 1) hK hH hD le_rfl hsoft hμ
  choose K' hn hsub hc t0 ht0 D hTB hgap using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover' (fun μ hμ => K' μ hμ) hn
  refine ⟨↥t, inferInstance, fun i => K' i.1.1 i.1.2, fun i => t0 i.1.1 i.1.2, fun i => D i.1.1 i.1.2, ?_, fun i => hsub _ _,
    fun i => hc _ _, fun i => ht0 _ _, fun i => hTB _ _, fun i => hgap _ _⟩
  intro x hx
  have := ht hx
  simp only [mem_iUnion] at this ⊢
  obtain ⟨i, hi, h⟩ := this
  exact ⟨⟨i, hi⟩, h⟩

/-- **thm:B at `m = 1` on all of a compact `K`**: under `HypOn F K`, `StdDM F K 1` and the soft-half input `SoftHalfAt F K 1`, finitely many chart bundles on compact pieces
`Kα i` of `K` (those of `exists_cover_cores_m1`, with the midpoint splices) give `C`, `h_m` with `C h_m < 1` and for every `μ ∈ K` a piece containing `μ` with
`‖Ĝ - U_h‖ ≤ C h`, the polar factor of `Ĝ` orthogonal and within `2 C h` of `U_h`, for all `h ≤ h_m`. -/
theorem thmB_m1_of_softHalfAt [RegularSpace Par] (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K 1) (hsoft : SoftHalfAt F K 1) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs F (Kα i) 1 (t0α i) 1 2 pcU pcV pcCs.1 pcCs.2),
      K ⊆ ⋃ i, Kα i ∧ (∀ i, Kα i ⊆ K) ∧ (∀ i, IsCompact (Kα i)) ∧ (∀ i, 0 < t0α i) ∧
      ThmBOnCover F K 1 2 1 pcU pcV pcCs.1 pcCs.2 Kα t0α CI (fun i => midSplice (CI i)) := by
  obtain ⟨ι, hι, Kα, t0α, D, hcov, hsub, hcpt, ht0, hTB, hgap⟩ := exists_cover_cores_m1 hK hH hD hsoft
  refine ⟨ι, hι, Kα, t0α, fun i => ChartInputs.ofCore (D i), hcov, hsub, hcpt, ht0, ?_⟩
  have hcover := thmB_of_cover (fun i => ChartInputs.ofCore (D i)) (fun i => midSplice (ChartInputs.ofCore (D i))) ht0 hcov hsub hcpt
    (fun i => thmB_of_core (D i) (hTB i) (hgap i) _)
  exact hcover le_rfl rfl rfl hK hH hD (fun i => splicesInWindow_mid _)

/-- **cor:fermions at `m = 1` on all of a compact `K`**: `JB.FermionConcl Ĝ U_h (C h)` with the chart bundles and constants of `thmB_m1_of_softHalfAt`. -/
theorem corFermions_m1_of_softHalfAt [RegularSpace Par] (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K 1) (hsoft : SoftHalfAt F K 1) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs F (Kα i) 1 (t0α i) 1 2 pcU pcV pcCs.1 pcCs.2),
      K ⊆ ⋃ i, Kα i ∧ (∀ i, Kα i ⊆ K) ∧ (∀ i, IsCompact (Kα i)) ∧ (∀ i, 0 < t0α i) ∧
      CorFermionsOnCover F K 1 2 1 pcU pcV pcCs.1 pcCs.2 Kα t0α CI (fun i => midSplice (CI i)) := by
  obtain ⟨ι, hι, Kα, t0α, CI, h1, h2, h3, h4, h5⟩ := thmB_m1_of_softHalfAt hK hH hD hsoft
  exact ⟨ι, hι, Kα, t0α, CI, h1, h2, h3, h4, CorFermionsOnCover.of_thmB h5⟩

/-- **thm:A (ii) at `m = 1` on all of a compact `K`** (in the glued form `ThmAiiCover` of `Assembly/CoverGlue.lean`, whose own hypotheses are `1 ≤ 1`, `1 = (1+1)/2`, `K` compact, `HypOn`, `StdDM F K 1`):
`thmAii_of_local_cores` with the local cores of `exists_localCore_m1`.  `ThmAii` needs neither `TrackBInputs` nor `EigGapBound`. -/
theorem thmAii_m1_of_softHalfAt [RegularSpace Par] (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K 1) (hsoft : SoftHalfAt F K 1) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs F (Kα i) 1 (t0α i) 1 (2 * 1) pcU pcV pcCs.1 pcCs.2),
      ThmAiiCover F K 1 1 pcU pcV pcCs.1 pcCs.2 Kα t0α CI :=
  thmAii_of_local_cores hK fun μ hμ => by
    obtain ⟨K', hn, -, -, t0, ht0, D, -, -⟩ := exists_localCore_m1 (Kidx := 1) hK hH hD le_rfl hsoft hμ
    exact ⟨K', hn, t0, ht0, ⟨D⟩⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thmB_m1_of_softHalfAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thmB_m1_of_softHalfAt

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.corFermions_m1_of_softHalfAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corFermions_m1_of_softHalfAt

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thmAii_m1_of_softHalfAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thmAii_m1_of_softHalfAt

end FormalResearch.JacobiEigenvectors.Charts
