/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelBandClass
public import FormalResearch.SignUncertainty.FctRayHG
public import FormalResearch.SignUncertainty.FctSplittingHol
public import FormalResearch.SignUncertainty.FctSplittingCont
public import FormalResearch.SignUncertainty.FctWarpAdmiss

/-!
# The star kernel-factor facts (`KernelBandFacts .star`)

The facts of `KernelBandFacts` for the star kernel `H_*`, as the existing `ctHG_*` lemmas (`ctHGk .star ε = ctHG ε` by `rfl`).

Class: proved (the existing star lemmas; no new mathematics).
-/

@[expose] public section

open Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **The star kernel-factor facts** (`KernelBandFacts .star`), for every `ε`. -/
instance starBandFacts : KernelBandFacts .star :=
  { cont := fun ε => ctHG_continuousOn ε
    diff := fun ε => ctHG_differentiableOn ε
    conj := fun ε _ hζ => ctHG_conj ε hζ
    norm_eq := fun ε _ h0 h1 => ctHG_norm_eq ε h0 h1
    ne_band := fun ε _ h0 h1 => ctHG_ne_zero_of_band ε h0 h1
    ne_closed := fun ε _ h0 h1 h2 => ctHG_ne_zero_of_closed_band ε h0 h1 h2
    near := fun ε => ctHG_near ε
    far := fun ε => ctHG_far ε
    band := ctHG_band_two_sided
    inv_near := fun ε => ctHG_inv_near_zero ε }

end FormalResearch.SignUncertainty
