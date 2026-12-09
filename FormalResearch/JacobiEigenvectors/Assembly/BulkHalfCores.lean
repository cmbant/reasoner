module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.BulkHalf
public import FormalResearch.JacobiEigenvectors.Charts.ChartCores
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsOfCore

/-!
# Paper J, bulk half of `ChartCores` (m = 1), part 4: `ChartCores` from a `BulkHalf` and the soft half

`ChartCores.ofBulkHalf` builds `ChartCores F K Kidx t0 1 q` from a `BulkHalf F K Kidx t0`, the four soft cores of the soft half with their standing
assumptions and mirror relations, and the cover relation `B.BandCover softUpL.δ0 softLoL.δ0` (the only link between the two halves: the bulk energies
`Jlo < Jhi` lie in the band, and the soft windows of half-width `δ0` reach over the band ends).  `ChartCores.ofBulkHalf_rowReg` returns the bulk
`BulkRowReg` premises of `TrackBInputs` and `eigGapBound_of_cores_rowReg`, and `eigGapBound_of_bulkHalf` is `EigGapBound` from the two halves.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {q : ℕ}

/-- **`ChartCores` at `m = 1` from the bulk half and the soft half** (module docstring). -/
def ChartCores.ofBulkHalf (B : BulkHalf F K Kidx t0)
    (softUpL : SoftEdgeCore (frozenFamily F Kidx) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softUpR : SoftEdgeCore (mirrorFamily (frozenFamily F Kidx)) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softLoL : SoftEdgeCore (negFamily (frozenFamily F Kidx)) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softLoR : SoftEdgeCore (mirrorFamily (negFamily (frozenFamily F Kidx))) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (fam_upL : softUpL.FamilyInputs) (fam_loL : softLoL.FamilyInputs)
    (mirror_up : softUpL.Mirror softUpR) (mirror_lo : softLoL.Mirror softLoR)
    (hcover : B.BandCover softUpL.δ0 softLoL.δ0) : ChartCores F K Kidx t0 1 q where
  Jlo := B.Jlo
  Jhi := B.Jhi
  nb := B.nb
  lo := B.lo
  hi := B.hi
  bulkL := B.bulkL
  bulkR := B.bulkR
  softUpL := softUpL
  softUpR := softUpR
  softLoL := softLoL
  softLoR := softLoR
  fam_upL := fam_upL
  fam_loL := fam_loL
  overlap_match := B.overlap_match
  mirror_up := mirror_up
  mirror_lo := mirror_lo
  cover_bulk := B.cover_bulk
  blocks_in_J := B.blocks_in_J
  cover := fun p hp => let h := hcover p hp; ⟨h.1, B.Jlo_lt.le, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The bulk `BulkRowReg` premises for `ChartInputs.ofCore (ChartCores.ofBulkHalf ..)`: the bulk part of `TrackBInputs` and the hypothesis `hrow` of
`eigGapBound_of_cores_rowReg`. -/
theorem ChartCores.ofBulkHalf_rowReg (B : BulkHalf F K Kidx t0)
    (softUpL : SoftEdgeCore (frozenFamily F Kidx) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softUpR : SoftEdgeCore (mirrorFamily (frozenFamily F Kidx)) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softLoL : SoftEdgeCore (negFamily (frozenFamily F Kidx)) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softLoR : SoftEdgeCore (mirrorFamily (negFamily (frozenFamily F Kidx))) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (fam_upL : softUpL.FamilyInputs) (fam_loL : softLoL.FamilyInputs)
    (mirror_up : softUpL.Mirror softUpR) (mirror_lo : softLoL.Mirror softLoR)
    (hcover : B.BandCover softUpL.δ0 softLoL.δ0) (ν : Fin B.nb) :
    BulkRowReg ((ChartInputs.ofCore (ChartCores.ofBulkHalf B softUpL softUpR softLoL softLoR fam_upL fam_loL mirror_up mirror_lo
        hcover)).bulkL ν) ∧
      BulkRowReg ((ChartInputs.ofCore (ChartCores.ofBulkHalf B softUpL softUpR softLoL softLoR fam_upL fam_loL mirror_up mirror_lo
        hcover)).bulkR ν) :=
  ⟨B.rowRegL ν, B.rowRegR ν⟩

/-- **`EigGapBound` from the bulk half and the soft half** (`eigGapBound_of_cores_rowReg` with the bulk premises supplied by `BulkHalf`).
Premises: `0 < t0`, and the standing hypotheses of the theorem on the parameter set `K`. -/
theorem eigGapBound_of_bulkHalf (B : BulkHalf F K Kidx t0)
    (softUpL : SoftEdgeCore (frozenFamily F Kidx) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softUpR : SoftEdgeCore (mirrorFamily (frozenFamily F Kidx)) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softLoL : SoftEdgeCore (negFamily (frozenFamily F Kidx)) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (softLoR : SoftEdgeCore (mirrorFamily (negFamily (frozenFamily F Kidx))) (paramSet K t0) 1 q pcU pcV (fun _ => 1))
    (fam_upL : softUpL.FamilyInputs) (fam_loL : softLoL.FamilyInputs)
    (mirror_up : softUpL.Mirror softUpR) (mirror_lo : softLoL.Mirror softLoR)
    (hcover : B.BandCover softUpL.δ0 softLoL.δ0) (hq : q = 2 * Kidx) (ht0 : 0 < t0)
    (hK : IsCompact K) (hH : HypOn F K) (hD : DM F K (2 * Kidx + 1)) : EigGapBound F K := by
  subst hq
  exact eigGapBound_of_cores_rowReg (ChartCores.ofBulkHalf B softUpL softUpR softLoL softLoR fam_upL fam_loL mirror_up mirror_lo hcover)
    ht0 hK hH hD (ChartCores.ofBulkHalf_rowReg B softUpL softUpR softLoL softLoR fam_upL fam_loL mirror_up mirror_lo hcover) B.Jlo_lt

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.eigGapBound_of_bulkHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eigGapBound_of_bulkHalf

end FormalResearch.JacobiEigenvectors.Charts
