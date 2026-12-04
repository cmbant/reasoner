module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceTail
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Pot

/-!
# FIVE-U package E7, part 89: `pieceReg_tau` from the site/pair-tail piece and the lattice-vs-Airy core

`pieceFTau = pieceTauTail + pieceTauCore` with

* `pieceTauTail = -∫_{Y_c}^∞ 2 M_c' log|T_y(x)| dy + log pairTail_K`: the site and pair tails beyond `Y_c` (a midpoint rule for the smooth
  kernel `log|T_y(x)|`, `y ≥ Y_c > x_split`; TeX `cts:shifted-langer` proof, item *Site and pair tails*);
* `pieceTauCore = pieceFTau - pieceTauTail`: the lobe/continuum-versus-Airy comparison (`ctu:tip-kernel (1)`, Cauchy on `D_T^+`), with the
  finite Airy product, `Σ GPair`, `log T_red`, and the constants `-log A - log B - 2(K+1) log κ`.

`TauTailReg` and `TauCoreReg` are the two named inputs (`PieceReg` statements in the shape of `pieceReg_tail`); `pieceReg_tau` is the conditional
assembly.  `pieceReg_add`: `PieceReg` is additive.  `tau_potential_closed`: the exact elimination of the continuum potential, valid on the whole
window (the lobe term cancels the lobe part of `Θ`).  Class: proved (algebra and closed form); `TauTailReg`, `TauCoreReg` open.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Comb

/-- The site and pair tails beyond the cutoff `Y_c`: `-∫_{Y_c}^∞ 2 M_c' log|T_y(x)| dy + log pairTail_K`. -/
noncomputable def pieceTauTail (P : UpperParams) (c _d x : ℝ) : ℝ :=
  -(∫ y in Ioi (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * realLogT x y) +
    Real.log (pairTail P c (2 * Nsplit P.toCutoffParams c - 1) x)

/-- The core of `F_τ`: everything except the tails (lobe/continuum vs Airy, the finite Airy product, `Σ GPair`, `T_red`, constants). -/
noncomputable def pieceTauCore (P : UpperParams) (c d x : ℝ) : ℝ := pieceFTau P c d x - pieceTauTail P c d x

theorem pieceFTau_split (P : UpperParams) :
    pieceFTau P = fun c d x => pieceTauTail P c d x + pieceTauCore P c d x := by
  funext c d x
  unfold pieceTauCore
  ring

/-- Named input 1 (site and pair tails; midpoint rule for the smooth kernel `realLogT`, same machinery as `PieceL2Bound`). -/
def TauTailReg : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (pieceTauTail P)

/-- Named input 2 (`ctu:tip-kernel (1)`: exact lobe and continuum versus the Airy model, Cauchy on `D_T^+`). -/
def TauCoreReg : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (pieceTauCore P)

/-- `PieceReg` is additive. -/
theorem pieceReg_add {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} {F₁ F₂ : ℝ → ℝ → ℝ → ℝ}
    (h₁ : PieceReg ρ₂ P Ce Cs F₁) (h₂ : PieceReg ρ₂ P Ce Cs F₂) :
    PieceReg ρ₂ P Ce Cs (fun c d x => F₁ c d x + F₂ c d x) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := h₁
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := h₂
  refine ⟨C₁ + C₂, max c₁ c₂, by positivity, le_trans hc₁ (le_max_left _ _),
    fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2 : c₂ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G₁, D₁, B₁, hf₁, hB₁, hGD₁, hDc₁, hGE₁, hb₁⟩ := H₁ c d hc1 hH hdisp heps hd hd3 lo hlo1 hlo2
  obtain ⟨G₂, D₂, B₂, hf₂, hB₂, hGD₂, hDc₂, hGE₂, hb₂⟩ := H₂ c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  set xs := xsplit P.toCutoffParams c with hxs
  have hBf : (B₁ ∪ B₂).Finite := hf₁.union hf₂
  refine ⟨fun x => G₁ x + G₂ x, fun x => D₁ x + D₂ x, B₁ ∪ B₂, hBf, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hb
    exact Or.inl (hB₁ x hx hb)
  · intro x hx
    exact (hGD₁ x hx).add (hGD₂ x hx)
  · exact hDc₁.add hDc₂
  · intro x hx hb
    show G₁ x + G₂ x = _
    rw [hGE₁ x hx hb, hGE₂ x hx hb]
  · intro x hx hxB
    have hx1 : x ∉ B₁ := fun h => hxB (Or.inl h)
    have hx2 : x ∉ B₂ := fun h => hxB (Or.inr h)
    have hopen : (B₁ ∪ B₂)ᶜ ∈ 𝓝 x := (hBf.isClosed.isOpen_compl).mem_nhds hxB
    have hnb : ∀ᶠ y in 𝓝 x, y ∈ Ioo lo xs ∧ y ∉ B₁ ∪ B₂ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2, hopen] with y hy1 hy2 using ⟨hy1, hy2⟩
    have hnbad : ∀ y, y ∈ Ioo lo xs → y ∉ B₁ ∪ B₂ → ¬ Bad7 P c y := fun y hy hyB hb =>
      hyB (Or.inl (hB₁ y (Ioo_subset_Icc_self hy) hb))
    have hdr : ∀ (G D : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ),
        (∀ y ∈ Icc lo xs, HasDerivWithinAt G (D y) (Icc lo xs) y) →
        (∀ y ∈ Icc lo xs, ¬ Bad7 P c y → G y = F c d y) → HasDerivAt (F c d) (D x) x := by
      intro G D F hGD hGE
      have h1 : HasDerivAt G (D x) x := (hGD x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hnb] with y hy
      exact (hGE y (Ioo_subset_Icc_self hy.1) (hnbad y hy.1 hy.2)).symm
    have d1 := hdr G₁ D₁ F₁ hGD₁ hGE₁
    have d2 := hdr G₂ D₂ F₂ hGD₂ hGE₂
    have b1 := hb₁ x hx hx1
    have b2 := hb₂ x hx hx2
    rw [d1.deriv] at b1
    rw [d2.deriv] at b2
    have hsum : deriv (fun y => F₁ c d y + F₂ c d y) x = D₁ x + D₂ x := (d1.add d2).deriv
    rw [hsum]
    have habs : |F₁ c d x + F₂ c d x| ≤ |F₁ c d x| + |F₂ c d x| := abs_add_le _ _
    have habs2 : |D₁ x + D₂ x| ≤ |D₁ x| + |D₂ x| := abs_add_le _ _
    have : (C₁ + C₂) / c = C₁ / c + C₂ / c := by ring
    rw [this]
    show |F₁ c d x + F₂ c d x| + _ ≤ _
    linarith

/-- **`PieceReg` for `F_τ`, conditional on the two named inputs.** -/
theorem pieceReg_tau (hT : TauTailReg) (hC : TauCoreReg) :
    ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
      ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (pieceFTau P) := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := hT
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := hC
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min ν₁ ν₂, lt_min hν₁ hν₂, fun ρ₂ hρ P hP Ce Cs hCs => ?_⟩
  rw [pieceFTau_split P]
  exact pieceReg_add (H₁ ρ₂ (hρ.trans (min_le_left _ _)) P (hP.trans (min_le_left _ _)) Ce Cs hCs)
    (H₂ ρ₂ (hρ.trans (min_le_right _ _)) P (hP.trans (min_le_right _ _)) Ce Cs hCs)

/-- **Exact elimination of the continuum potential on the whole window**: `-Θ + lobeTerm = c L(x) - Re ΔΦ_δ(x) + 3π k m^{1/2} Ψ_δ(τ)`,
`m = (-τ)_+` (the lobe part of `Θ` cancels the first term of `lobeTerm`). -/
theorem tau_potential_closed (P : CutoffParams) {c : ℝ} (hc : 0 < c) (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {x : ℝ} (hx : 0 < x) :
    -thetaPot P c x + lobeTerm P c x =
      c * Lfun x - (DeltaPhi (delta P c) (x : ℂ)).re +
        3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * psiDelta (delta P c) (langerTau x) := by
  rw [thetaPot_unified P hc hδ0 hδ1 hx]
  unfold lobeTerm
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_tau

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tau_potential_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_potential_closed

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Exact elimination of the continuum potential on the whole window**: `-Θ + lobeTerm = c L(x) - Re ΔΦ_δ(x) + 3π k m^{1/2} Ψ_δ(τ)`,
`m = (-τ)_+` (the lobe part of `Θ` cancels the first term of `lobeTerm`). -/
theorem tau_potential_closedOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {x : ℝ} (hx : 0 < x) :
    -thetaPotOf D.toOuterStripDatum P c x + lobeTermOf D P c x =
      c * Lfun x - (D.DeltaPhi (delta P c) (x : ℂ)).re +
        3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * UpperE0.psiDeltaOf D (delta P c) (langerTau x) := by
  rw [thetaPotOf_unified D.toOuterStripDatum P hc hδ0 hδ1 hx]
  unfold lobeTermOf
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tau_potential_closedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_potential_closedOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The site and pair tails beyond the cutoff `Y_c`: `-∫_{Y_c}^∞ 2 M_c' log|T_y(x)| dy + log pairTail_K`. -/
noncomputable def pieceTauTailOf (D : UpperDatum) (P : UpperParams) (c _d x : ℝ) : ℝ :=
  -(∫ y in Ioi (pieceYcOf D.toOuterTipDatum P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * realLogT x y) +
    Real.log (pairTailOf D P c (2 * Nsplit P.toCutoffParams c - 1) x)


/-- The core of `F_τ`: everything except the tails (lobe/continuum vs Airy, the finite Airy product, `Σ GPair`, `T_red`, constants). -/
noncomputable def pieceTauCoreOf (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ := pieceFTauOf D P c d x - pieceTauTailOf D P c d x


theorem pieceFTau_splitOf (D : UpperDatum) (P : UpperParams) :
    pieceFTauOf D P = fun c d x => pieceTauTailOf D P c d x + pieceTauCoreOf D P c d x := by
  funext c d x
  unfold pieceTauCoreOf
  ring


/-- Named input 1 (site and pair tails; midpoint rule for the smooth kernel `realLogT`, same machinery as `PieceL2Bound`). -/
def TauTailRegOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (pieceTauTailOf D P)


/-- Named input 2 (`ctu:tip-kernel (1)`: exact lobe and continuum versus the Airy model, Cauchy on `D_T^+`). -/
def TauCoreRegOf (D : UpperDatum) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (pieceTauCoreOf D P)


/-- `PieceReg` is additive. -/
theorem pieceReg_addOf (D : UpperDatum) {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} {F₁ F₂ : ℝ → ℝ → ℝ → ℝ}
    (h₁ : PieceRegOf D ρ₂ P Ce Cs F₁) (h₂ : PieceRegOf D ρ₂ P Ce Cs F₂) :
    PieceRegOf D ρ₂ P Ce Cs (fun c d x => F₁ c d x + F₂ c d x) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := h₁
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := h₂
  refine ⟨C₁ + C₂, max c₁ c₂, by positivity, le_trans hc₁ (le_max_left _ _),
    fun c d hc hH hdisp heps hd hd3 lo hlo1 hlo2 => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2 : c₂ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨G₁, Dd₁, B₁, hf₁, hB₁, hGD₁, hDc₁, hGE₁, hb₁⟩ := H₁ c d hc1 hH hdisp heps hd hd3 lo hlo1 hlo2
  obtain ⟨G₂, Dd₂, B₂, hf₂, hB₂, hGD₂, hDc₂, hGE₂, hb₂⟩ := H₂ c d hc2 hH hdisp heps hd hd3 lo hlo1 hlo2
  set xs := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hxs
  have hBf : (B₁ ∪ B₂).Finite := hf₁.union hf₂
  refine ⟨fun x => G₁ x + G₂ x, fun x => Dd₁ x + Dd₂ x, B₁ ∪ B₂, hBf, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hb
    exact Or.inl (hB₁ x hx hb)
  · intro x hx
    exact (hGD₁ x hx).add (hGD₂ x hx)
  · exact hDc₁.add hDc₂
  · intro x hx hb
    show G₁ x + G₂ x = _
    rw [hGE₁ x hx hb, hGE₂ x hx hb]
  · intro x hx hxB
    have hx1 : x ∉ B₁ := fun h => hxB (Or.inl h)
    have hx2 : x ∉ B₂ := fun h => hxB (Or.inr h)
    have hopen : (B₁ ∪ B₂)ᶜ ∈ 𝓝 x := (hBf.isClosed.isOpen_compl).mem_nhds hxB
    have hnb : ∀ᶠ y in 𝓝 x, y ∈ Ioo lo xs ∧ y ∉ B₁ ∪ B₂ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2, hopen] with y hy1 hy2 using ⟨hy1, hy2⟩
    have hnbad : ∀ y, y ∈ Ioo lo xs → y ∉ B₁ ∪ B₂ → ¬ Bad7Of D.toOuterTipDatum P c y := fun y hy hyB hb =>
      hyB (Or.inl (hB₁ y (Ioo_subset_Icc_self hy) hb))
    have hdr : ∀ (G Dd : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ),
        (∀ y ∈ Icc lo xs, HasDerivWithinAt G (Dd y) (Icc lo xs) y) →
        (∀ y ∈ Icc lo xs, ¬ Bad7Of D.toOuterTipDatum P c y → G y = F c d y) → HasDerivAt (F c d) (Dd x) x := by
      intro G Dd F hGD hGE
      have h1 : HasDerivAt G (Dd x) x := (hGD x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hnb] with y hy
      exact (hGE y (Ioo_subset_Icc_self hy.1) (hnbad y hy.1 hy.2)).symm
    have d1 := hdr G₁ Dd₁ F₁ hGD₁ hGE₁
    have d2 := hdr G₂ Dd₂ F₂ hGD₂ hGE₂
    have b1 := hb₁ x hx hx1
    have b2 := hb₂ x hx hx2
    rw [d1.deriv] at b1
    rw [d2.deriv] at b2
    have hsum : deriv (fun y => F₁ c d y + F₂ c d y) x = Dd₁ x + Dd₂ x := (d1.add d2).deriv
    rw [hsum]
    have habs : |F₁ c d x + F₂ c d x| ≤ |F₁ c d x| + |F₂ c d x| := abs_add_le _ _
    have habs2 : |Dd₁ x + Dd₂ x| ≤ |Dd₁ x| + |Dd₂ x| := abs_add_le _ _
    have : (C₁ + C₂) / c = C₁ / c + C₂ / c := by ring
    rw [this]
    show |F₁ c d x + F₂ c d x| + _ ≤ _
    linarith


/-- **`PieceReg` for `F_τ`, conditional on the two named inputs.** -/
theorem pieceReg_tauOf (D : UpperDatum) (hT : TauTailRegOf D) (hC : TauCoreRegOf D) :
    ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
      ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (pieceFTauOf D P) := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := hT
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := hC
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min ν₁ ν₂, lt_min hν₁ hν₂, fun ρ₂ hρ P hP Ce Cs hCs => ?_⟩
  rw [pieceFTau_splitOf D P]
  exact pieceReg_addOf D (H₁ ρ₂ (hρ.trans (min_le_left _ _)) P (hP.trans (min_le_left _ _)) Ce Cs hCs)
    (H₂ ρ₂ (hρ.trans (min_le_right _ _)) P (hP.trans (min_le_right _ _)) Ce Cs hCs)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceFTau_splitOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceFTau_splitOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_addOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_addOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_tauOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_tauOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
