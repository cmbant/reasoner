module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailCore
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceGeo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceTau

/-!
# FIVE-U package E7, part 99: `TauTailReg`

`tauTailReg : TauTailReg`: `PieceReg` for the site and pair tails `pieceTauTail` (`UpperE7PieceTau`), on the uniform window of
`window_geo_unif`.  `G = pieceTauTail` itself, `D` is the termwise derivative (`tauTail_core`), `B` the finite `Bad7` window set.
Unconditional: no decay input is needed (the integrability of `2 M_c' realLogT x` follows from the sign and the cell sums,
`tail_integrable`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauTailReg : TauTailReg := by
  obtain ⟨r, hr0, hrξ, hU⟩ := window_geo_unif
  refine ⟨r, hr0, kTip / 10, by have := kTip_pos; positivity, fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hP
  obtain ⟨C, c1, hC, hc1, hcore⟩ := tauTail_core P hP
  refine ⟨C, max c1 c1g, hC, le_trans hc1 (le_max_left _ _), fun c d hc hH _ _ _ _ lo hlo1 hlo2 => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcg : c1g ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  have hfin := bad7_window_finite P c lo (by omega) hmono hge
  obtain ⟨D, hDd, hDc, hDb⟩ := hcore c hcc1 Ce d hH
  have hlo0 : 0 < lo := by linarith
  refine ⟨pieceTauTail P c d, D, {x | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ Bad7 P c x}, hfin,
    fun x hx hb => ⟨hx, hb⟩, fun x hx => (hDd x (by linarith [hx.1]) hx.2).hasDerivWithinAt,
    hDc.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩), fun x _ _ => rfl, ?_⟩
  intro x hx _
  have hx0 : 0 < x := by linarith [hx.1]
  have hxs : x ≤ xsplit P.toCutoffParams c := hx.2.le
  have := hDb x hx0 hxs
  rw [(hDd x hx0 hxs).deriv]
  exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauTailReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauTailReg

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauTailRegOf (D : UpperDatum) : TauTailRegOf D := by
  obtain ⟨r, hr0, hrξ, hU⟩ := window_geo_unifOf D.toOuterTipDatum
  refine ⟨r, hr0, kTip / 10, by have := kTip_pos; positivity, fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hP
  obtain ⟨C, c1, hC, hc1, hcore⟩ := tauTail_coreOf D P hP
  refine ⟨C, max c1 c1g, hC, le_trans hc1 (le_max_left _ _), fun c d hc hH _ _ _ _ lo hlo1 hlo2 => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcg : c1g ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  have hfin := bad7_window_finiteOf D.toOuterTipDatum P c lo (by omega) hmono hge
  obtain ⟨Dd, hDd, hDc, hDb⟩ := hcore c hcc1 Ce d hH
  have hlo0 : 0 < lo := by linarith
  refine ⟨pieceTauTailOf D P c d, Dd, {x | x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧ Bad7Of D.toOuterTipDatum P c x}, hfin,
    fun x hx hb => ⟨hx, hb⟩, fun x hx => (hDd x (by linarith [hx.1]) hx.2).hasDerivWithinAt,
    hDc.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩), fun x _ _ => rfl, ?_⟩
  intro x hx _
  have hx0 : 0 < x := by linarith [hx.1]
  have hxs : x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := hx.2.le
  have := hDb x hx0 hxs
  rw [(hDd x hx0 hxs).deriv]
  exact this


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauTailRegOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauTailRegOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
