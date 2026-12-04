module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauLip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TauD

/-!
# FIVE-U package E7, part 45: `τ̂'` is bounded above on the window

`tauHat_deriv_upper`: `∃ ρ B c₁`, for `c ≥ c₁` and `t ∈ [ξ_* - ρ, ξ_* + 2]`: `τ̂` is differentiable at `t` with
`1/4 ≤ τ̂'(t) ≤ B`.  From `tauHat_lip` (Lipschitz `τ̂'`, lower bound `1/4`) and the jet bound `|t₁| ≤ B` at `ξ_* + 1`
(`tauHat_jet2`).  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauHat_deriv_upper (P : CutoffParams) : ∃ ρ B c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < B ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHat P c) t ∧
      1 / 4 ≤ deriv (tauHat P c) t ∧ deriv (tauHat P c) t ≤ B := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lip P
  obtain ⟨B, Kw, hB, hKw, c1j, hc1j, hj⟩ := tauHat_jet2 P
  have hxs := xiStar_pos
  refine ⟨ρ, B + M * (ρ + 1), max c1 (max c1j (Kw + 1)), hρ, hρξ, by positivity,
    le_trans hc1 (le_max_left _ _), fun c hc t ht => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcj : c1j ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcK : Kw + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcj
  have hc0 : 0 < c := by linarith
  have hx0 : xiStar + Kw / c < xiStar + 1 := by
    have : Kw / c < 1 := by rw [div_lt_one hc0]; linarith
    linarith
  obtain ⟨-, hb1, -⟩ := hb (xiStar + 1) hx0 le_rfl
  have hd0 : deriv (tauHat P c) (xiStar + 1) = t1 (xiStar + 1) :=
    (hch (xiStar + 1) (by linarith)).1.deriv
  have hx0m : xiStar + 1 ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  obtain ⟨hdiff, hlow, hlip⟩ := h c hc1' t ht
  refine ⟨hdiff, hlow, ?_⟩
  have := hlip (xiStar + 1) hx0m
  have hts : |t - (xiStar + 1)| ≤ ρ + 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h3 : deriv (tauHat P c) t ≤ deriv (tauHat P c) (xiStar + 1) + M * |t - (xiStar + 1)| := by
    linarith [(abs_le.mp this).2]
  have h4 : M * |t - (xiStar + 1)| ≤ M * (ρ + 1) := by gcongr
  have h5 : t1 (xiStar + 1) ≤ B := (abs_le.mp hb1).2
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_upper

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem tauHat_deriv_upperOf (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ B c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < B ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHatOf D P c) t ∧
      1 / 4 ≤ deriv (tauHatOf D P c) t ∧ deriv (tauHatOf D P c) t ≤ B := by
  obtain ⟨ρ, M, c1, hρ, hρξ, hM, hc1, h⟩ := tauHat_lipOf D P
  obtain ⟨B, Kw, hB, hKw, c1j, hc1j, hj⟩ := tauHatOf_jet2 D P
  have hxs := xiStar_pos
  refine ⟨ρ, B + M * (ρ + 1), max c1 (max c1j (Kw + 1)), hρ, hρξ, by positivity,
    le_trans hc1 (le_max_left _ _), fun c hc t ht => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcj : c1j ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcK : Kw + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcj
  have hc0 : 0 < c := by linarith
  have hx0 : xiStar + Kw / c < xiStar + 1 := by
    have : Kw / c < 1 := by rw [div_lt_one hc0]; linarith
    linarith
  obtain ⟨-, hb1, -⟩ := hb (xiStar + 1) hx0 le_rfl
  have hd0 : deriv (tauHatOf D P c) (xiStar + 1) = t1 (xiStar + 1) :=
    (hch (xiStar + 1) (by linarith)).1.deriv
  have hx0m : xiStar + 1 ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  obtain ⟨hdiff, hlow, hlip⟩ := h c hc1' t ht
  refine ⟨hdiff, hlow, ?_⟩
  have := hlip (xiStar + 1) hx0m
  have hts : |t - (xiStar + 1)| ≤ ρ + 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h3 : deriv (tauHatOf D P c) t ≤ deriv (tauHatOf D P c) (xiStar + 1) + M * |t - (xiStar + 1)| := by
    linarith [(abs_le.mp this).2]
  have h4 : M * |t - (xiStar + 1)| ≤ M * (ρ + 1) := by gcongr
  have h5 : t1 (xiStar + 1) ≤ B := (abs_le.mp hb1).2
  linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_upperOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_upperOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
