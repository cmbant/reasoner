module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7EsmWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Dense

/-!
# FIVE-U package E7, part 76: `Esm2Win` from regularity plus bounds off the junk set

`win_bound_of_offB`: if `G` has a continuous one-sided derivative `D` on `[a, b]`, `G = Es` off a finite set `B`, and `|Es| + |Es'| ≤ K` at the points of `(a, b) \ B`, then
`|G| + |D| ≤ K` on all of `[a, b]` (density plus continuity).  `Esm2Reg` is `Esm2Win` with the quantitative content moved off the junk set (where `Esm2` is an honest
sum of differentiable terms, no `log 0` values) and the junk set only required to be finite; `esm2Win_of_reg` is the reduction.  Class: proved.
-/

@[expose] public section

open Set Filter Topology

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special

/-- A bound off a finite set propagates to a continuous extension. -/
theorem win_bound_of_offB {a b K : ℝ} {G D Es : ℝ → ℝ} {B : Set ℝ} (hab : a < b) (hB : B.Finite)
    (hGD : ∀ x ∈ Icc a b, HasDerivWithinAt G (D x) (Icc a b) x) (hDc : ContinuousOn D (Icc a b))
    (hGE : ∀ x ∈ Icc a b, x ∉ B → G x = Es x)
    (hbd : ∀ x ∈ Ioo a b, x ∉ B → |Es x| + |deriv Es x| ≤ K) : ∀ x ∈ Icc a b, |G x| + |D x| ≤ K := by
  have hGc : ContinuousOn G (Icc a b) := fun x hx => (hGD x hx).continuousWithinAt
  have hB' : (B ∪ {a, b}).Finite := hB.union (by simp)
  refine le_on_Icc_of_off_finite hab ((hGc.abs).add hDc.abs) continuousOn_const hB' ?_
  intro x hx hxB
  have hxB' : x ∉ B := fun h => hxB (Or.inl h)
  have hxa : x ≠ a := fun h => hxB (Or.inr (Or.inl h))
  have hxb : x ≠ b := fun h => hxB (Or.inr (Or.inr h))
  have hxo : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
  have hev : G =ᶠ[𝓝 x] Es := by
    filter_upwards [Ioo_mem_nhds hxo.1 hxo.2, (hB.isClosed.isOpen_compl).mem_nhds hxB'] with y hy1 hy2
    exact hGE y (Ioo_subset_Icc_self hy1) hy2
  have hd : HasDerivAt G (D x) x := (hGD x hx).hasDerivAt (Icc_mem_nhds hxo.1 hxo.2)
  have hdE : deriv Es x = D x := by
    rw [← hev.deriv_eq]; exact hd.deriv
  have := hbd x hxo hxB'
  rw [hdE, ← hGE x hx hxB'] at this
  exact this

/-- `Esm2Win` with the quantitative content stated off the (finite) junk set. -/
def Esm2Reg (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHyps P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar → ∃ G D : ℝ → ℝ, ∃ B : Set ℝ, B.Finite ∧
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), Bad7 P c x → x ∈ B) ∧
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), HasDerivWithinAt G (D x) (Icc lo (xsplit P.toCutoffParams c)) x) ∧
      ContinuousOn D (Icc lo (xsplit P.toCutoffParams c)) ∧
      (∀ x ∈ Icc lo (xsplit P.toCutoffParams c), ¬ Bad7 P c x → G x = Esm2 P c d x) ∧
      ∀ x ∈ Ioo lo (xsplit P.toCutoffParams c), x ∉ B → |Esm2 P c d x| + |deriv (Esm2 P c d) x| ≤ C₂ / c

theorem esm2Win_of_reg {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (hν : P.toCutoffParams.ν0 ≤ kTip / 10)
    (h : Esm2Reg ρ₂ P Ce Cs) : Esm2Win ρ₂ P Ce Cs := by
  obtain ⟨C₂, c₂, hC, hc₂, h⟩ := h
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_ge P.toCutoffParams hν
  refine ⟨C₂, max c₂ c1g, hC, le_trans hc₂ (le_max_left _ _), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  obtain ⟨G, D, B, hBf, hBad, hGD, hDc, hGE, hbd⟩ := h c d ((le_max_left _ _).trans hc) hH hdisp heps hd hd3 lo hlo1 hlo2
  have hX := hg c ((le_max_right _ _).trans hc)
  have hab : lo < xsplit P.toCutoffParams c := by linarith
  refine ⟨G, D, hGD, hDc, hGE, ?_⟩
  refine win_bound_of_offB hab hBf hGD hDc (fun x hx hxB => hGE x hx (fun hb => hxB (hBad x hx hb))) hbd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm2Win_of_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm2Win_of_reg

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `Esm2Win` with the quantitative content stated off the (finite) junk set. -/
def Esm2RegOf (D : UpperDatum) (ρ₂ : ℝ) (P : UpperParams) (Ce Cs : ℝ) : Prop :=
  ∃ C₂ c₂ : ℝ, 0 ≤ C₂ ∧ 1 ≤ c₂ ∧ ∀ c d : ℝ, c₂ ≤ c → HeightHypsOf D P Ce c →
    (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cs * lam c) →
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ lo : ℝ, xiStar - ρ₂ ≤ lo → lo ≤ xiStar → ∃ G Dd : ℝ → ℝ, ∃ B : Set ℝ, B.Finite ∧
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), Bad7Of D.toOuterTipDatum P c x → x ∈ B) ∧
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), HasDerivWithinAt G (Dd x) (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) x) ∧
      ContinuousOn Dd (Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) ∧
      (∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), ¬ Bad7Of D.toOuterTipDatum P c x → G x = Esm2Of D P c d x) ∧
      ∀ x ∈ Ioo lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), x ∉ B → |Esm2Of D P c d x| + |deriv (Esm2Of D P c d) x| ≤ C₂ / c


theorem esm2Win_of_regOf (D : UpperDatum) {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (hν : P.toCutoffParams.ν0 ≤ kTip / 10)
    (h : Esm2RegOf D ρ₂ P Ce Cs) : Esm2WinOf D ρ₂ P Ce Cs := by
  obtain ⟨C₂, c₂, hC, hc₂, h⟩ := h
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  refine ⟨C₂, max c₂ c1g, hC, le_trans hc₂ (le_max_left _ _), fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  obtain ⟨G, Dd, B, hBf, hBad, hGD, hDc, hGE, hbd⟩ := h c d ((le_max_left _ _).trans hc) hH hdisp heps hd hd3 lo hlo1 hlo2
  have hX := hg c ((le_max_right _ _).trans hc)
  have hab : lo < xsplitOf D.toOuterTipDatum P.toCutoffParams c := by linarith
  refine ⟨G, Dd, hGD, hDc, hGE, ?_⟩
  refine win_bound_of_offB hab hBf hGD hDc (fun x hx hxB => hGE x hx (fun hb => hxB (hBad x hx hb))) hbd


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm2Win_of_regOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm2Win_of_regOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
