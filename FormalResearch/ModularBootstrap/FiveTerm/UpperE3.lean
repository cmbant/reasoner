module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final

/-!
# `E3`: Region-II branch-cut-wrapped descent (`cts:SDV-upper`, Lemma C11 (2))

`e3 : E1 → E2 → E3`, assembled from the three clauses: the pointwise descent (`e3_clause1`), the integrability of `ĥ_0 V` on the
band (`e3_clause2`), and the signed band integral bound (`e3_clause3_cond`, one integration by parts).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.Crossing

/-! ### 1. General-weight `E3` (`D : UpperDatum`) -/

/-- **`E3Of D`: Region-II branch-cut-wrapped descent at general weight** (`cts:SDV-upper`,
`ctu:upper-transfer`, Lemma C11 (2)): uniformly for `x ≥ x_split^{(D)}`,
`ĥ_0^{(D)}(c'x²/3) e^{c'L(x)} = hankelAmpOf D δ x · (cos(2π M_c^{(D)}(x) + π/2 + Δφ_δ(x) + θ(x)) + e(x))`
with `|θ| ≤ C c'^{-2/3}` and `|e| ≤ C ((c' N(x))^{-1} + c'^{-1})`, integrability of `ĥ_0^{(D)} V^{(D)}`
on `[t(x_split^{(D)}), ∞)`, and the signed band integral bound
`|∫_{t(x_split^{(D)})}^∞ ĥ_0^{(D)} V^{(D)}| ≤ C c'^{-4/3} F_c^{(D)}`. -/
def E3Of (D : UpperDatum) : Prop := UniformEst fun _ C P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  (∃ θ e : ℝ → ℝ, ∀ x : ℝ, UpperE1.xsplitOf D.toOuterTipDatum P0 c ≤ x →
      |θ x| ≤ C * c ^ (-(2 / 3) : ℝ) ∧ |e x| ≤ C * ((c * Upper.Comb.cumulN x)⁻¹ + c⁻¹) ∧
      hhatProfOf D P c d x * Real.exp (c * Lfun x) =
        hankelAmpOf D δ x *
          (Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P0 c x + π / 2 + DphiPh δ x + θ x) + e x)) ∧
  IntegrableOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t)
      (Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P0 c ^ 2)) ∧
  |∫ t in Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P0 c ^ 2),
      hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t| ≤
      C * c ^ (-(4 / 3) : ℝ) * FcOf D c

/-- **`E3Of D` from `E1Of D` and `E2Of D`** (`cts:SDV-upper`, `ctu:upper-transfer`). -/
theorem e3Of_of_e1_e2 (D : UpperDatum) (h₁ : UpperE1.E1Of D) (h₂ : UpperE2.E2Of D) : E3Of D := by
  have hlift := lift_integrableOf_of_e1 D h₁
  have mono3 : ∀ (rs C C' : ℝ) (P : UpperParams) (c d : ℝ), 1 ≤ c → 1 ≤ C → C ≤ C' →
      (IntegrableOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t)
        (Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2)) →
      Integrable (radialLift D.prob.w (envProfile c (h0Of D P c d))) →
      |∫ t in Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2),
          hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t| ≤
        C * c ^ (-(4 / 3) : ℝ) * FcOf D c) →
      (IntegrableOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t)
        (Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2)) →
      Integrable (radialLift D.prob.w (envProfile c (h0Of D P c d))) →
      |∫ t in Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2),
          hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t| ≤
        C' * c ^ (-(4 / 3) : ℝ) * FcOf D c) := by
    intro rs C C' P c d hc hC hCC h hi hl
    refine (h hi hl).trans ?_
    have hc0 : 0 < c := by linarith
    have hF := FcOf_pos D hc0
    have h0 : 0 ≤ c ^ (-(4 / 3) : ℝ) * FcOf D c := mul_nonneg (Real.rpow_nonneg hc0.le _) hF.le
    calc C * c ^ (-(4 / 3) : ℝ) * FcOf D c = C * (c ^ (-(4 / 3) : ℝ) * FcOf D c) := by ring
      _ ≤ C' * (c ^ (-(4 / 3) : ℝ) * FcOf D c) := mul_le_mul_of_nonneg_right hCC h0
      _ = C' * c ^ (-(4 / 3) : ℝ) * FcOf D c := by ring
  have h12 := (e3_clause2Of D h₁ h₂).and hlift (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)
  have h123 := h12.and (e3_clause3_condOf D h₁ h₂) (fun _ _ _ _ _ _ _ _ _ h => h) mono3
  have hall := (e3_clause1Of D h₁ h₂).and h123 (fun rs C C' P c d hc hC hCC h => E3Clause1Of.mono hc hC hCC h)
    (fun rs C C' P c d hc hC hCC h => ⟨h.1, mono3 rs C C' P c d hc hC hCC h.2⟩)
  refine hall.imp ⟨1, fun rs C P c d hc h => ?_⟩
  obtain ⟨⟨hθ, -, -⟩, ⟨hI, hl⟩, h3⟩ := h
  obtain ⟨θ, e, he⟩ := hθ
  refine ⟨⟨θ, e, fun x hx => ?_⟩, hI, h3 hI hl⟩
  obtain ⟨h1, h2, h4, -⟩ := he x hx
  exact ⟨h1, h2, h4⟩

/-- **Unconditional `E3Of D`** for every `D : UpperDatum` (`cts:SDV-upper`, `ctu:upper-transfer`),
supplying `UpperE1.e1Of D` and `UpperE2.e2Of D`. -/
theorem e3Of (D : UpperDatum) : E3Of D :=
  e3Of_of_e1_e2 D (UpperE1.e1Of D) (UpperE2.e2Of D)

/-- Virasoro bridge: `E3Of virasoroUpperDatum` implies Virasoro `E3`. -/
theorem e3_of_virasoro (h : E3Of virasoroUpperDatum) : E3 := by
  obtain ⟨r0, hr0, hE⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hRν, hRP⟩ := hE rs hrs hsr
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P0 hν
  refine ⟨C, hC, fun P hPP hok Db hDb => ?_⟩
  subst hPP
  obtain ⟨c0, hc0⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩ Db hDb
  refine ⟨max (max c0 c1m) (max (2 / P.ν0 + 1) 1), fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcν : 2 / P.ν0 ≤ c := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hc; linarith
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith [(UpperE1.nsplit_ge P.toCutoffParams hcν).1]
  have hxsp : UpperE1.xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c =
      xsplit P.toCutoffParams c := by
    rw [virasoroUpperDatum_toOuterTipDatum]
    exact UpperE1.xsplitOf_virasoro P.toCutoffParams c (UpperE1.chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hh0 := h0Of_virasoro P c d hsh hct
  have hhat := hhatProfOf_virasoro P c d hsh hct
  have hamp := fun x => hankelAmpOf_virasoro (delta P.toCutoffParams c) x
  have hFc := FcOf_virasoro c
  have hres := hc0 c hc_c0 d hd
  dsimp only at hres ⊢
  rw [hxsp, hh0, hhat, hFc] at hres
  have hMc : UpperE1.McOf virasoroUpperDatum.toOuterStripDatum P.toCutoffParams c =
      Mc P.toCutoffParams c := rfl
  have hV : VkerOf virasoroUpperDatum = Vker := VkerOf_virasoro
  have hw : virasoroUpperDatum.prob.w = srcVir.w := rfl
  obtain ⟨⟨θ, e, h1⟩, h2, h3⟩ := hres
  refine ⟨⟨θ, e, fun x hx => ?_⟩, ?_, ?_⟩
  · obtain ⟨ha, hb, hc'⟩ := h1 x hx
    rw [hamp x, hMc] at hc'
    exact ⟨ha, hb, hc'⟩
  · simpa only [hw, hV] using h2
  · simpa only [hw, hV] using h3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3Of_of_e1_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3Of_of_e1_e2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_of_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_of_virasoro

/-! ### 2. Virasoro `E3` (exact original name and statement, re-derived from `e3Of`) -/

/-- **`E3`** (`cts:SDV-upper`, Lemma C11 (2), lines 917-923): the Region-II descent with the explicit comb-remainder phase
`θ = Im F(b_x)`, the integrability of `ĥ_0 V` on the band `t ≥ t(x_split)`, and the signed band integral bound
`|∫_{t(x_split)}^∞ ĥ_0 V| ≤ C c'^{-4/3} F_c` (one integration by parts in the oscillatory factor).  Class: proved
(re-derived from the general-weight theorem `e3Of virasoroUpperDatum`, preserving the exact original signature). -/
theorem e3 (h₁ : E1) (h₂ : E2) : E3 := by
  let _ := h₁
  let _ := h₂
  exact e3_of_virasoro (e3Of virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
