module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Pot

/-!
# FIVE-U package E6: the pointwise floor from a lower bound for the comparison comb
(Lemma C12 (1), `cts:regII-fl`; assembly step S8, pointwise form)

`floor_of_comparison`: for `x ≥ ξ_*`, `x > χ'_1` and any comb `BDw e` with widths `0 ≤ e_k ≤ ε'_k ≤ 1/8`, a lower bound
`X ≤ B_{D,e}(x) e^{-Θ(x)}` for the comparison comb gives `u(x) e^{cL(x)} ≥ ‖F_δ(iy(x))‖ X`.  With
`X = 2 T_{ξ_*}(x)^{-3/2}(1 + ε_tip)(1 + coshm1II - cos 2πu')(1 - C c^{-1} log c)` this is the floor of `E6`
(`combAmp = 2‖F_δ(iy)‖ T_{ξ_*}^{-3/2}`); the lower bound `X ≤ B_{D,e} e^{-Θ}` is the analytic core (S2-S5 of the
plan).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- **The pointwise floor over `D : UpperDatum`**: `u^{(D)}(x) e^{cL(x)} ≥ ‖F_δ^{(D)}(iy(x))‖ · X`. -/
theorem floorOf_of_comparison (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrimeOf D P c k) (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    {x : ℝ} (hxi : xiStar ≤ x) (hx : UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d < x)
    (e : ℕ → ℝ) (he0 : ∀ k, 2 ≤ k → 0 ≤ e k) (hele : ∀ k, 2 ≤ k → e k ≤ epsPrimeOf D P c k) {X : ℝ}
    (hcore : ∀ r : ℝ, BDwOf D.toOuterTipDatum P c d e (x : ℂ) = (r : ℂ) →
      X ≤ r * Real.exp (-thetaPotOf D.toOuterStripDatum P.toCutoffParams c x)) :
    ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * X ≤
      uProfOf D P c d x * Real.exp (c * Lfun x) := by
  obtain ⟨r, hr0, hBD, hu⟩ := uProfOf_potential D P hc d h0 h8 hδ0 hδ1 hxi hx
  obtain ⟨re, r', hre0, hrr, hre, hr'⟩ := bdOf_ge_comparison D P hc d e he0 hele h8 hx
  have hr'r : r' = r := by
    have : ((r' : ℝ) : ℂ) = ((r : ℝ) : ℂ) := hr'.symm.trans hBD
    exact_mod_cast this
  rw [hu]
  have hFn : 0 ≤ ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ := norm_nonneg _
  have h1 : X ≤ r * Real.exp (-thetaPotOf D.toOuterStripDatum P.toCutoffParams c x) :=
    (hcore re hre).trans (mul_le_mul_of_nonneg_right (hr'r ▸ hrr) (Real.exp_pos _).le)
  calc ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * X
      ≤ ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ *
          (r * Real.exp (-thetaPotOf D.toOuterStripDatum P.toCutoffParams c x)) := mul_le_mul_of_nonneg_left h1 hFn
    _ = _ := by ring

/-- **The pointwise floor** `u(x) e^{cL(x)} ≥ ‖F_δ(iy(x))‖ · X` from `X ≤ r_e e^{-Θ(x)}`, `r_e = B_{D,e}(x) ≥ 0`. -/
theorem floor_of_comparison (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4)
    {x : ℝ} (hxi : xiStar ≤ x) (hx : chi1 P.toCutoffParams c d < x) (e : ℕ → ℝ) (he0 : ∀ k, 2 ≤ k → 0 ≤ e k)
    (hele : ∀ k, 2 ≤ k → e k ≤ epsPrime P c k) {X : ℝ}
    (hcore : ∀ r : ℝ, BDw P c d e (x : ℂ) = (r : ℂ) → X ≤ r * Real.exp (-thetaPot P.toCutoffParams c x)) :
    ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * X ≤
      uProf P c d x * Real.exp (c * Lfun x) := by
  obtain ⟨r, hr0, hBD, hu⟩ := uProf_potential P hc d h0 h8 hδ0 hδ1 hxi hx
  obtain ⟨re, r', hre0, hrr, hre, hr'⟩ := bd_ge_comparison P hc d e he0 hele h8 hx
  have hr'r : r' = r := by
    have : ((r' : ℝ) : ℂ) = ((r : ℝ) : ℂ) := hr'.symm.trans hBD
    exact_mod_cast this
  rw [hu]
  have hFn : 0 ≤ ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ := norm_nonneg _
  have h1 : X ≤ r * Real.exp (-thetaPot P.toCutoffParams c x) :=
    (hcore re hre).trans (mul_le_mul_of_nonneg_right (hr'r ▸ hrr) (Real.exp_pos _).le)
  calc ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * X
      ≤ ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ *
          (r * Real.exp (-thetaPot P.toCutoffParams c x)) := mul_le_mul_of_nonneg_left h1 hFn
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.floor_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_of_comparison

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
