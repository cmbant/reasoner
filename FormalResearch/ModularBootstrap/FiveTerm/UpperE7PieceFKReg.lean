module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceGeo

/-!
# FIVE-U package E7, part 88: `pieceReg_FK` (item (C), assembly)

`kernel_y_bounds`: a function `Θ` of class `C²` on `(0, ∞)²` has `y`-slices `Θ(x, ·)` that are `C²` on `kerWin` with `|∂_y Θ|, |∂_y² Θ| ≤ Cg` on
`[ξ_*, ξ_* + 1]`, uniformly in `x` in a compact interval inside `(0, ∞)`.  Then `pieceReg_FK` (under `PieceL2Bound`).  Class: proved under `PieceL2Bound`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

lemma kernel_y_bounds {Θ : ℝ × ℝ → ℝ} (hΘ : ContDiffOn ℝ 2 Θ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) {a1 a2 : ℝ}
    (ha : 0 < a1) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x ∈ Icc a1 a2, ContDiffOn ℝ 2 (fun y => Θ (x, y)) kerWin ∧
      ∀ y ∈ Icc xiStar (xiStar + 1), |deriv (fun y' => Θ (x, y')) y| ≤ Cg ∧
        |deriv (deriv (fun y' => Θ (x, y'))) y| ≤ Cg := by
  have hxs := xiStar_pos
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := contDiffOn_prod_pos
  set U := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) with hUdef
  have hcd : ∀ p ∈ U, ContDiffAt ℝ 2 Θ p := fun p hp => hΘ.contDiffAt (hU.mem_nhds hp)
  have hG1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ Θ q (0, 1)) U :=
    (hΘ.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hG1c : ContinuousOn (fun q => fderiv ℝ Θ q (0, 1)) U := hG1.continuousOn
  have hG2c : ContinuousOn (fun q => fderiv ℝ (fun q' => fderiv ℝ Θ q' (0, 1)) q (0, 1)) U :=
    (hG1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  set Kc : Set (ℝ × ℝ) := Icc a1 (max a2 a1) ×ˢ Icc xiStar (xiStar + 1) with hKc
  have hKcpt : IsCompact Kc := isCompact_Icc.prod isCompact_Icc
  have hKsub : Kc ⊆ U := fun q hq => ⟨by have := hq.1.1; show 0 < q.1; linarith, by have := hq.2.1; show 0 < q.2; linarith⟩
  obtain ⟨C1, hC1⟩ := hKcpt.exists_bound_of_continuousOn (hG1c.mono hKsub)
  obtain ⟨C2, hC2⟩ := hKcpt.exists_bound_of_continuousOn (hG2c.mono hKsub)
  refine ⟨max C1 C2 ⊔ 0, le_max_right _ _, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · have hx0 : 0 < x := by linarith [hx.1]
    have hmap : MapsTo (fun y : ℝ => (x, y)) kerWin U := fun y hy => ⟨show 0 < x from hx0, show 0 < y by have := hy.1; linarith⟩
    exact hΘ.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  · have hx0 : 0 < x := by linarith [hx.1]
    have hxK : x ∈ Icc a1 (max a2 a1) := ⟨hx.1, hx.2.trans (le_max_left _ _)⟩
    have hdy : ∀ y' : ℝ, 0 < y' → deriv (fun y'' => Θ (x, y'')) y' = fderiv ℝ Θ (x, y') (0, 1) := fun y' hy' =>
      (hasDerivAt_y' ((hcd (x, y') ⟨show 0 < x from hx0, show 0 < y' from hy'⟩).differentiableAt (by norm_num))).deriv
    have h1 : deriv (fun y'' => Θ (x, y'')) =ᶠ[𝓝 y] fun y' => fderiv ℝ Θ (x, y') (0, 1) := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < y by linarith [hy.1])] with y' hy' using hdy y' hy'
    have hy0 : 0 < y := by linarith [hy.1]
    have hG1d : DifferentiableAt ℝ (fun q => fderiv ℝ Θ q (0, 1)) (x, y) :=
      (hG1.contDiffAt (hU.mem_nhds (show ((x, y) : ℝ × ℝ) ∈ U from ⟨hx0, hy0⟩))).differentiableAt one_ne_zero
    have h2 : deriv (deriv (fun y'' => Θ (x, y''))) y = fderiv ℝ (fun q => fderiv ℝ Θ q (0, 1)) (x, y) (0, 1) := by
      rw [h1.deriv_eq]; exact (hasDerivAt_y' hG1d).deriv
    rw [hdy y hy0, h2]
    have b1 := hC1 (x, y) ⟨hxK, hy⟩
    have b2 := hC2 (x, y) ⟨hxK, hy⟩
    rw [Real.norm_eq_abs] at b1 b2
    exact ⟨b1.trans ((le_max_left _ _).trans (le_max_left _ _)), b2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-- `PieceL2Bound` for all admissible `P` (the uniform form used by `pieceReg_FK`). -/
def PieceL2BoundAll : Prop := ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → PieceL2Bound P

/-- **`PieceReg` for `F_K`, absolute radius**, under the second-order Euler-Maclaurin input `PieceL2BoundAll`. -/
theorem pieceReg_FK (hL2 : PieceL2BoundAll) : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧
    ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs → ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (pieceFK P) := by
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unif
  have hxs := xiStar_pos
  refine ⟨min rg (xiStar / 4), lt_min hrg (by linarith), kTip / 10, by have := kTip_pos; positivity,
    fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP
  have hρrg : ρ₂ ≤ rg := hρ₂.trans (min_le_left _ _)
  have hρxs : ρ₂ ≤ xiStar / 4 := hρ₂.trans (min_le_right _ _)
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hν
  obtain ⟨Cb, c1b, hCb, hc1b, hFb⟩ := pieceFK_bound P hν (hL2 P hν)
  obtain ⟨c1h, hc1h, hhd⟩ := pieceL_hasDerivAt P hν
  obtain ⟨Cl, c1l, hCl, hc1l, hLb⟩ := pieceL_bound P hν (hL2 P hν)
  obtain ⟨Bt, Kw, hBt, hKw, c1t, hc1t, htd⟩ := tilde_derivs P.toCutoffParams hν
  have hU2 : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := contDiffOn_prod_pos
  have hK3 := contDiffOn_langerK_joint 3
  have hK2 : ContDiffOn ℝ 2 (Function.uncurry langerK) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    hK3.of_le (by norm_num)
  have hΨ1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry langerK) p (1, 0))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (hK3.fderiv_of_isOpen hU2 (m := 2) (by norm_num)).clm_apply contDiffOn_const
  obtain ⟨Cg, hCg, hky⟩ := kernel_y_bounds hΨ1 (a1 := xiStar / 2) (a2 := xiStar + 1) (by linarith)
  refine ⟨Cb + Cl * Cg, max (max (max c1g c1b) (max c1h c1l)) c1t,
    by positivity, le_trans hc1g ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg, hcb⟩, hch, hcl⟩, hct⟩ := hc
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  have hc0 : 0 < c := by linarith
  -- `x_split ≤ ξ_* + 1`
  have hxsplit : xsplit P.toCutoffParams c ≤ xiStar + 1 := by
    obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
    have h1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nsplit P.toCutoffParams c)
    have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact (hchi _ h1 h2).2.1
  have hwin : ∀ x ∈ Icc lo (xsplit P.toCutoffParams c), x ∈ kerWin ∧ x ∈ Icc (xiStar / 2) (xiStar + 1) := by
    intro x hx
    have h1 : xiStar / 2 < x := by linarith [hx.1, hlo1, hρxs, hxs]
    have h2 : x ≤ xiStar + 1 := hx.2.trans hxsplit
    exact ⟨⟨h1, by linarith⟩, h1.le, h2⟩
  have hFeq : pieceFK P c d = fun x' => pieceL P c d (langerK x') := by
    funext x'; exact pieceFK_eq_pieceL P c d x'
  set Ψ1 : ℝ → ℝ → ℝ := fun x y => fderiv ℝ (Function.uncurry langerK) (x, y) (1, 0) with hΨ1def
  have hΨ1c : ContDiffOn ℝ 2 (Function.uncurry Ψ1) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := hΨ1
  have hD1 : ∀ x ∈ kerWin, HasDerivAt (pieceFK P c d) (pieceL P c d (Ψ1 x)) x := fun x hx => by
    rw [hFeq]; exact hhd c (by linarith) d hd _ hK2 x hx
  have hD2 : ∀ x ∈ kerWin, HasDerivAt (fun x' => pieceL P c d (Ψ1 x')) _ x := fun x hx =>
    hhd c (by linarith) d hd Ψ1 hΨ1c x hx
  have hfin : {x : ℝ | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ Bad7 P c x}.Finite :=
    bad7_window_finite P c lo (by omega) hmono hge
  refine ⟨pieceFK P c d, fun x => pieceL P c d (Ψ1 x),
    {x : ℝ | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ Bad7 P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hD1 x (hwin x hx).1).hasDerivWithinAt, ?_, fun x hx hb => rfl, ?_⟩
  · intro x hx
    exact ((hD2 x (hwin x hx).1).continuousAt).continuousWithinAt
  · intro x hx hxB
    have hxw := hwin x (Ioo_subset_Icc_self hx)
    have hdv := (hD1 x hxw.1).deriv
    rw [hdv]
    have b1 := hFb c (by linarith) d hd hd3 x hxw.2
    obtain ⟨hcdg, hbd⟩ := hky x ⟨hxw.2.1.trans' (by linarith), hxw.2.2⟩
    have b2 := hLb c (by linarith) d hd hd3 (Ψ1 x |> fun g => g) Cg hCg hcdg hbd
    have e : Cl * Cg / c = Cl * Cg / c := rfl
    have : (Cb + Cl * Cg) / c = Cb / c + Cl * Cg / c := by rw [add_div]
    rw [this]
    exact add_le_add b1 b2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_FK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_FK

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `PieceL2Bound` for all admissible `P` (the uniform form used by `pieceReg_FK`). -/
def PieceL2BoundAllOf (D : OuterTipDatum) : Prop := ∀ P : UpperParams, P.ν0 ≤ kTip / 10 → PieceL2BoundOf D P




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`PieceReg` for `F_K`, absolute radius**, under the second-order Euler-Maclaurin input `PieceL2BoundAll`. -/
theorem pieceReg_FKOf (D : UpperDatum) (hL2 : PieceL2BoundAllOf D.toOuterTipDatum) : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧
    ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs → ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (pieceFKOf D.toOuterTipDatum P) := by
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unifOf D.toOuterTipDatum
  have hxs := xiStar_pos
  refine ⟨min rg (xiStar / 4), lt_min hrg (by linarith), kTip / 10, by have := kTip_pos; positivity,
    fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP
  have hρrg : ρ₂ ≤ rg := hρ₂.trans (min_le_left _ _)
  have hρxs : ρ₂ ≤ xiStar / 4 := hρ₂.trans (min_le_right _ _)
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hν
  obtain ⟨Cb, c1b, hCb, hc1b, hFb⟩ := pieceFK_boundOf D.toOuterTipDatum P hν (hL2 P hν)
  obtain ⟨c1h, hc1h, hhd⟩ := pieceL_hasDerivAtOf D.toOuterTipDatum P hν
  obtain ⟨Cl, c1l, hCl, hc1l, hLb⟩ := pieceL_boundOf D.toOuterTipDatum P hν (hL2 P hν)
  obtain ⟨Bt, Kw, hBt, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  have hU2 : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := contDiffOn_prod_pos
  have hK3 := contDiffOn_langerK_joint 3
  have hK2 : ContDiffOn ℝ 2 (Function.uncurry langerK) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    hK3.of_le (by norm_num)
  have hΨ1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry langerK) p (1, 0))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (hK3.fderiv_of_isOpen hU2 (m := 2) (by norm_num)).clm_apply contDiffOn_const
  obtain ⟨Cg, hCg, hky⟩ := kernel_y_bounds hΨ1 (a1 := xiStar / 2) (a2 := xiStar + 1) (by linarith)
  refine ⟨Cb + Cl * Cg, max (max (max c1g c1b) (max c1h c1l)) c1t,
    by positivity, le_trans hc1g ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg, hcb⟩, hch, hcl⟩, hct⟩ := hc
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  have hc0 : 0 < c := by linarith
  -- `x_split ≤ ξ_* + 1`
  have hxsplit : xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ xiStar + 1 := by
    obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
    have h1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nsplit P.toCutoffParams c)
    have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact (hchi _ h1 h2).2.1
  have hwin : ∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), x ∈ kerWin ∧ x ∈ Icc (xiStar / 2) (xiStar + 1) := by
    intro x hx
    have h1 : xiStar / 2 < x := by linarith [hx.1, hlo1, hρxs, hxs]
    have h2 : x ≤ xiStar + 1 := hx.2.trans hxsplit
    exact ⟨⟨h1, by linarith⟩, h1.le, h2⟩
  have hFeq : pieceFKOf D.toOuterTipDatum P c d = fun x' => pieceLOf D.toOuterTipDatum P c d (langerK x') := by
    funext x'; exact pieceFK_eq_pieceLOf D.toOuterTipDatum P c d x'
  set Ψ1 : ℝ → ℝ → ℝ := fun x y => fderiv ℝ (Function.uncurry langerK) (x, y) (1, 0) with hΨ1def
  have hΨ1c : ContDiffOn ℝ 2 (Function.uncurry Ψ1) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := hΨ1
  have hD1 : ∀ x ∈ kerWin, HasDerivAt (pieceFKOf D.toOuterTipDatum P c d) (pieceLOf D.toOuterTipDatum P c d (Ψ1 x)) x := fun x hx => by
    rw [hFeq]; exact hhd c (by linarith) d hd _ hK2 x hx
  have hD2 : ∀ x ∈ kerWin, HasDerivAt (fun x' => pieceLOf D.toOuterTipDatum P c d (Ψ1 x')) _ x := fun x hx =>
    hhd c (by linarith) d hd Ψ1 hΨ1c x hx
  have hfin : {x : ℝ | x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧ Bad7Of D.toOuterTipDatum P c x}.Finite :=
    bad7_window_finiteOf D.toOuterTipDatum P c lo (by omega) hmono hge
  refine ⟨pieceFKOf D.toOuterTipDatum P c d, fun x => pieceLOf D.toOuterTipDatum P c d (Ψ1 x),
    {x : ℝ | x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧ Bad7Of D.toOuterTipDatum P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hD1 x (hwin x hx).1).hasDerivWithinAt, ?_, fun x hx hb => rfl, ?_⟩
  · intro x hx
    exact ((hD2 x (hwin x hx).1).continuousAt).continuousWithinAt
  · intro x hx hxB
    have hxw := hwin x (Ioo_subset_Icc_self hx)
    have hdv := (hD1 x hxw.1).deriv
    rw [hdv]
    have b1 := hFb c (by linarith) d hd hd3 x hxw.2
    obtain ⟨hcdg, hbd⟩ := hky x ⟨hxw.2.1.trans' (by linarith), hxw.2.2⟩
    have b2 := hLb c (by linarith) d hd hd3 (Ψ1 x |> fun g => g) Cg hCg hcdg hbd
    have e : Cl * Cg / c = Cl * Cg / c := rfl
    have : (Cb + Cl * Cg) / c = Cb / c + Cl * Cg / c := by rw [add_div]
    rw [this]
    exact add_le_add b1 b2


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_FKOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_FKOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
