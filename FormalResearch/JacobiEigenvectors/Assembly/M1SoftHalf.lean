module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.BulkHalfCores
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbTrackBAssembly
public import FormalResearch.JacobiEigenvectors.Assembly.CoverGlue

/-!
# Paper J, Milestone M1: the soft half `SoftHalfAt` and the local chart cores at `m = 1`

Source: `thm:cha-II` (soft-edge charts, supplied by the soft half of Phase III, in progress), `thm:B`, `thmB.tex` (*Local residual*, *Soft seam*).

The bulk half of `ChartCores` at `m = 1` is proved (`BulkHalf`, `exists_bulkHalf_local`, `Assembly/BulkHalf*.lean`).  What the assembly still needs from the soft
half is exactly the data below.

* `SoftHalf F K Kidx t0 δup δlo`: the four soft-edge cores on `paramSet K t0` at `m = 1`, `q = 2 Kidx`, `Lm = fun _ => 1`, with the upper window half-width
  `softUpL.δ0 = δup` and the lower one `softLoL.δ0 = δlo`, the standing assumptions `fam_upL`, `fam_loL`, the mirror relations `mirror_up`, `mirror_lo`, and the two
  analytic premises of `TrackBInputs` for the four charts of `ChartInputs.ofCore` (`SoftRowReg`) and the two mirror-corrector premises `SoftMirrorCorr`.
  The charts are those `ChartInputs.ofCore` builds, at the common threshold of each mirror pair (`SoftEdgeCore.pairChartL/R`).
* `SoftHalfAt F K Kidx` (**the named soft-half input; supplied by the soft half of Phase III, in progress**): for every `μ0 ∈ K` there are windows `δup, δlo > 0`
  and `t_s > 0` and a neighbourhood `S` of `μ0` in `K` such that on every compact `K' ⊆ S ∩ K` and every `0 < t0 ≤ t_s` the soft half exists.  The order of choices is
  the `δ0`-first order of the bulk half (`exists_bulkHalf_local` takes the windows first and then shrinks `K'`, `t0`): the windows depend on `μ0` only.
* `SoftHalf.toChartCores`: `ChartCores` from a `BulkHalf` and a `SoftHalf` (`ChartCores.ofBulkHalf`, the cover relation `BandCover δup δlo` being the only link).
* `SoftHalf.trackB`: `TrackBInputs (ChartInputs.ofCore ..)`; `SoftHalf.eigGap`: `EigGapBound F K`.
* `exists_localCore_m1`: for `μ0 ∈ K`, a compact neighbourhood `K'` of `μ0` in `K`, `t0 > 0`, `D : ChartCores F K' Kidx t0 1 (2 Kidx)` with `TrackBInputs` and `EigGapBound F K'`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par]

/-- The left soft chart of a mirror pair of cores, as `ChartInputs.ofCore` builds it: `SoftEdgeChart.ofCore` at the common threshold of the pair. -/
def SoftEdgeCore.pairChartL {F : SymbolFamily Par} {P : Set Par} {m q : ℕ} (CL : SoftEdgeCore F P m q pcU pcV (fun _ => 1))
    (CR : SoftEdgeCore (mirrorFamily F) P m q pcU pcV (fun _ => 1)) (hM : CL.Mirror CR) (hL : CL.FamilyInputs) :
    SoftEdgeChart F P m q pcU pcV (fun _ => 1) :=
  SoftEdgeChart.ofCore CL hL (max (CL.chartN0 hL) (CR.chartN0 (SoftEdgeCore.familyInputs_of_mirror hM hL))) (le_max_left _ _)

/-- The right soft chart of a mirror pair of cores, as `ChartInputs.ofCore` builds it. -/
def SoftEdgeCore.pairChartR {F : SymbolFamily Par} {P : Set Par} {m q : ℕ} (CL : SoftEdgeCore F P m q pcU pcV (fun _ => 1))
    (CR : SoftEdgeCore (mirrorFamily F) P m q pcU pcV (fun _ => 1)) (hM : CL.Mirror CR) (hL : CL.FamilyInputs) :
    SoftEdgeChart (mirrorFamily F) P m q pcU pcV (fun _ => 1) :=
  SoftEdgeChart.ofCore CR (SoftEdgeCore.familyInputs_of_mirror hM hL)
    (max (CL.chartN0 hL) (CR.chartN0 (SoftEdgeCore.familyInputs_of_mirror hM hL))) (le_max_right _ _)

/-- **The soft half of `ChartCores` at `m = 1`** (module docstring): exactly the data and the analytic premises that the assembly consumes beyond the bulk half. -/
structure SoftHalf (F : SymbolFamily Par) (K : Set Par) (Kidx : ℕ) (t0 δup δlo : ℝ) where
  softUpL : SoftEdgeCore (frozenFamily F Kidx) (paramSet K t0) 1 (2 * Kidx) pcU pcV (fun _ => 1)
  softUpR : SoftEdgeCore (mirrorFamily (frozenFamily F Kidx)) (paramSet K t0) 1 (2 * Kidx) pcU pcV (fun _ => 1)
  softLoL : SoftEdgeCore (negFamily (frozenFamily F Kidx)) (paramSet K t0) 1 (2 * Kidx) pcU pcV (fun _ => 1)
  softLoR : SoftEdgeCore (mirrorFamily (negFamily (frozenFamily F Kidx))) (paramSet K t0) 1 (2 * Kidx) pcU pcV (fun _ => 1)
  fam_upL : softUpL.FamilyInputs
  fam_loL : softLoL.FamilyInputs
  mirror_up : softUpL.Mirror softUpR
  mirror_lo : softLoL.Mirror softLoR
  /-- the window half-widths are the prescribed `δup`, `δlo` (the `cover` field of `ChartCores`). -/
  δup_eq : softUpL.δ0 = δup
  δlo_eq : softLoL.δ0 = δlo
  /-- `SoftRowReg` of the four charts of `ChartInputs.ofCore`: `TrackBInputs.softUpL_reg`, `softUpR_reg`, `softLoL_reg`, `softLoR_reg`. -/
  rowReg_upL : SoftRowReg (softUpL.pairChartL softUpR mirror_up fam_upL)
  rowReg_upR : SoftRowReg (softUpL.pairChartR softUpR mirror_up fam_upL)
  rowReg_loL : SoftRowReg (softLoL.pairChartL softLoR mirror_lo fam_loL)
  rowReg_loR : SoftRowReg (softLoL.pairChartR softLoR mirror_lo fam_loL)
  /-- `SoftMirrorCorr` at both edges: `TrackBInputs.mirrorCorr_up`, `mirrorCorr_lo`. -/
  corr_up : SoftMirrorCorr (softUpL.pairChartL softUpR mirror_up fam_upL) (softUpL.pairChartR softUpR mirror_up fam_upL)
  corr_lo : SoftMirrorCorr (softLoL.pairChartL softLoR mirror_lo fam_loL) (softLoL.pairChartR softLoR mirror_lo fam_loL)

/-- **The soft-half input of Milestone M1** (*supplied by the soft half of Phase III, in progress*).  For every `μ0 ∈ K`: windows `δup, δlo > 0` and `t_s > 0`
(chosen first, depending on `μ0` only) and a neighbourhood `S` of `μ0` in `K` such that for every compact `K' ⊆ K ∩ S` and every `0 < t0 ≤ t_s` the soft half
`SoftHalf F K' Kidx t0 δup δlo` exists.  The bulk half then supplies `K'`, `t0` and the bulk energies `Jlo < Jhi` with `bandLo < Jlo`, `Jhi < bandHi < Jhi + δup`,
`Jlo - δlo < bandLo` (`exists_bulkHalf_local`), which is the cover relation of `ChartCores`. -/
def SoftHalfAt (F : SymbolFamily Par) (K : Set Par) (Kidx : ℕ) : Prop :=
  ∀ μ0 ∈ K, ∃ δup δlo t_s : ℝ, 0 < δup ∧ 0 < δlo ∧ 0 < t_s ∧ ∃ S ∈ 𝓝[K] μ0,
    ∀ K' : Set Par, IsCompact K' → K' ⊆ K → K' ⊆ S → ∀ t0 : ℝ, 0 < t0 → t0 ≤ t_s → Nonempty (SoftHalf F K' Kidx t0 δup δlo)

variable {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 δup δlo : ℝ}

/-- `ChartCores` at `m = 1` from a bulk half and a soft half whose windows are those of the bulk cover. -/
def SoftHalf.toChartCores (S : SoftHalf F K Kidx t0 δup δlo) (B : BulkHalf F K Kidx t0) (hcover : B.BandCover δup δlo) :
    ChartCores F K Kidx t0 1 (2 * Kidx) :=
  ChartCores.ofBulkHalf B S.softUpL S.softUpR S.softLoL S.softLoR S.fam_upL S.fam_loL S.mirror_up S.mirror_lo
    (by rw [S.δup_eq, S.δlo_eq]; exact hcover)

/-- **`TrackBInputs` from the two halves**: the bulk premises are `BulkHalf.rowRegL/R`, the soft ones the fields of `SoftHalf`. -/
theorem SoftHalf.trackB (S : SoftHalf F K Kidx t0 δup δlo) (B : BulkHalf F K Kidx t0) (hcover : B.BandCover δup δlo) :
    TrackBInputs (ChartInputs.ofCore (S.toChartCores B hcover)) :=
  ⟨B.rowRegL, B.rowRegR, S.rowReg_upL, S.rowReg_upR, S.corr_up, S.rowReg_loL, S.rowReg_loR, S.corr_lo⟩

/-- **`EigGapBound` from the two halves.** -/
theorem SoftHalf.eigGap (S : SoftHalf F K Kidx t0 δup δlo) (B : BulkHalf F K Kidx t0) (hcover : B.BandCover δup δlo) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1)) : EigGapBound F K :=
  eigGapBound_of_bulkHalf B S.softUpL S.softUpR S.softLoL S.softLoR S.fam_upL S.fam_loL S.mirror_up S.mirror_lo
    (by rw [S.δup_eq, S.δlo_eq]; exact hcover) rfl ht0 hK hH hD

/-- **The local chart cores at `m = 1`** (module docstring): from `SoftHalfAt` and the bulk half, a compact neighbourhood `K'` of `μ0` in `K` carries chart cores
`D` on `paramSet K' t0` whose chart inputs satisfy `TrackBInputs`, with `EigGapBound F K'`.  Premises: `K` compact, `HypOn F K`, `DM F K (2 Kidx + 1)`, `1 ≤ Kidx`. -/
theorem exists_localCore_m1 [RegularSpace Par] (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1)) (hk : 1 ≤ Kidx)
    (hsoft : SoftHalfAt F K Kidx) {μ0 : Par} (hμ0 : μ0 ∈ K) :
    ∃ K' : Set Par, K' ∈ 𝓝[K] μ0 ∧ K' ⊆ K ∧ IsCompact K' ∧ ∃ t0 : ℝ, 0 < t0 ∧
      ∃ D : ChartCores F K' Kidx t0 1 (2 * Kidx), TrackBInputs (ChartInputs.ofCore D) ∧ EigGapBound F K' := by
  obtain ⟨δup, δlo, ts, hδup, hδlo, hts, S0, hS0, hS⟩ := hsoft μ0 hμ0
  obtain ⟨K', hK'n, hK'K, hK'S, hK'c, -, t0, ht0, ht0s, B, hB⟩ := exists_bulkHalf_local hK hH hD hk hμ0 hδup hδlo hts hS0
  obtain ⟨S⟩ := hS K' hK'c hK'K hK'S t0 ht0 ht0s
  exact ⟨K', hK'n, hK'K, hK'c, t0, ht0, S.toChartCores B hB, S.trackB B hB,
    S.eigGap B hB ht0 hK'c (hH.mono_set hK'K) (hD.mono_set hK'K)⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_localCore_m1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_localCore_m1

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.SoftHalf.trackB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SoftHalf.trackB

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.SoftHalf.eigGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SoftHalf.eigGap

end FormalResearch.JacobiEigenvectors.Charts
