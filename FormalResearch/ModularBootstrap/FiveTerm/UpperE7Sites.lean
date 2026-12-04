module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos

/-!
# FIVE-U package E7, part 2: the window sites in the `σ̂` chart (`cts:shifted-langer`, definition of `W_D^tip`)

The tapered Airy product `W_D^tip` has sites `u_k = a_k` (`k ≤ N_split`), `u_k = -κ σ̂(χ̃_k)` (`N_split < k ≤ 2N_split`)
and first zero `u_1 = a_1 - d`.  This module proves that **all of these are the image of the comb sites under the chart
`x ↦ u(x) = -κ σ̂(x)`**: `u_k = -κ σ̂(χ̃_k)` for every `2 ≤ k ≤ 2N_split` (`uSite_eq_chart`), `u_1 = -κ σ̂(χ'_1)`
(`u1_eq_chart`); hence `ε_{k,u} = κ σ̂'(χ̃_k) ε'_k` (the definition of `epsU`) is the width of the *same* pair factor in the chart.
This is what makes the pair-by-pair comparison `Ξ_k^tip` of the TeX proof (1) possible.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma sigmaHat_eq_div (P0 : CutoffParams) {c : ℝ} (_hc : 0 < c) (x : ℝ) :
    sigmaHat P0 c x = tauHat P0 c x / lam c := rfl

/-- `S(a) = λ s_Ai(a)` for `a ≤ N_split`: the taper is inactive. -/
lemma Sfun_eq_of_le (P0 : CutoffParams) (c a : ℝ) (h : a ≤ (Nsplit P0 c : ℝ)) (hN : 0 < (Nsplit P0 c : ℝ)) :
    Sfun P0 c a = lam c * airySite a := by
  have h1 : thS (Nsplit P0 c : ℝ) a = 1 := by
    unfold thS thetaCut
    have : Real.smoothTransition (a / (Nsplit P0 c : ℝ) - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have : a / (Nsplit P0 c : ℝ) ≤ 1 := (div_le_one hN).2 h
        linarith)
    rw [this]; ring
  unfold Sfun Gfun
  rw [h1]; ring

/-- **The comb sites in the `σ̂` chart**: for `2 ≤ k ≤ 2 N_split`, `u_k = -κ σ̂(χ̃_k)`. -/
theorem uSite_eq_chart (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P0 c →
      uSite P0 c k = -(kappaComb * sigmaHat P0 c (chiTilde P0 c (k : ℝ))) := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, h⟩ := tilde_derivs P0 hν
  refine ⟨max c1 (2 / P0.ν0), le_trans hc1 (le_max_left _ _), fun c hc k hk2 hk2N => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcN : 2 / P0.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hNge := nsplit_ge P0 hcN
  have hNpos : (0 : ℝ) < (Nsplit P0 c : ℝ) := by linarith [hNge.1]
  have hlam : 0 < lam c := by
    have := kTip_pos
    unfold lam lambdaComb; positivity
  unfold uSite
  by_cases hkN : k ≤ Nsplit P0 c
  · simp only [hkN, ↓reduceIte]
    obtain ⟨t1, t2, t3, -, -, hdd⟩ := h c hc1'
    obtain ⟨-, -, ht, -⟩ := hdd (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k))
      (by exact_mod_cast hk2N)
    have hk1 : 1 ≤ k := by omega
    have hS : tauHat P0 c (chiTilde P0 c (k : ℝ)) = lam c * airySite (k : ℝ) := by
      rw [ht]; exact Sfun_eq_of_le P0 c _ (by exact_mod_cast hkN) hNpos
    have hsig : sigmaHat P0 c (chiTilde P0 c (k : ℝ)) = airySite (k : ℝ) := by
      rw [sigmaHat_eq_div P0 hc0, hS]; field_simp
    rw [hsig]
    have := abs_airyZero_eq k hk1
    have hneg : airyZero k < 0 := airyZero_neg k
    rw [abs_of_neg hneg] at this
    linarith
  · simp only [hkN, hk2N, ↓reduceIte]

/-- **The first zero in the chart**: `u_1 = a_1 - d = -κ σ̂(χ'_1(d))`, for `|d| ≤ 1/100`. -/
theorem u1_eq_chart (P0 : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    airyZero 1 - d = -(kappaComb * sigmaHat P0 c (chi1 P0 c d)) := by
  obtain ⟨c1, hc1, h⟩ := chi1_spec P0
  refine ⟨c1, hc1, fun c hc d hd => ?_⟩
  obtain ⟨-, ht⟩ := h c hc d hd
  have hc0 : 0 < c := by linarith
  have hlam : 0 < lam c := by
    have := kTip_pos
    unfold lam lambdaComb; positivity
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hsig : sigmaHat P0 c (chi1 P0 c d) = (|airyZero 1| + d) / kappaComb := by
    rw [sigmaHat_eq_div P0 hc0, ht]; field_simp
  rw [hsig]
  have hneg : airyZero 1 < 0 := airyZero_neg 1
  rw [abs_of_neg hneg]
  field_simp
  ring

/-! ### Over a datum (`FIVE-W` U9) -/

lemma sigmaHatOf_eq_div (D : OuterTipDatum) (P0 : CutoffParams) (c x : ℝ) :
    sigmaHatOf D P0 c x = tauHatOf D P0 c x / lam c := rfl

/-- `S^{(D)}(a) = λ s_Ai(a)` for `a ≤ N_split`: the taper is inactive. -/
lemma SfunOf_eq_of_le (D : OuterTipDatum) (P0 : CutoffParams) (c a : ℝ) (h : a ≤ (Nsplit P0 c : ℝ))
    (hN : 0 < (Nsplit P0 c : ℝ)) : SfunOf D P0 c a = lam c * airySite a := by
  have h1 : thS (Nsplit P0 c : ℝ) a = 1 := by
    unfold thS thetaCut
    have : Real.smoothTransition (a / (Nsplit P0 c : ℝ) - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have : a / (Nsplit P0 c : ℝ) ≤ 1 := (div_le_one hN).2 h
        linarith)
    rw [this]; ring
  unfold SfunOf GfunOf
  rw [h1]; ring

/-- **The comb sites in the `σ̂` chart over `D : OuterTipDatum`**: for `2 ≤ k ≤ 2 N_split`, `u_k^{(D)} = -κ σ̂^{(D)}(χ̃_k^{(D)})`. -/
theorem uSiteOf_eq_chart (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P0 c →
      UpperE8.uSiteOf D P0 c k = -(kappaComb * sigmaHatOf D P0 c (chiTildeOf D P0 c (k : ℝ))) := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, h⟩ := tilde_derivsOf D P0 hν
  refine ⟨max c1 (2 / P0.ν0), le_trans hc1 (le_max_left _ _), fun c hc k hk2 hk2N => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcN : 2 / P0.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hNge := nsplit_ge P0 hcN
  have hNpos : (0 : ℝ) < (Nsplit P0 c : ℝ) := by linarith [hNge.1]
  have hlam : 0 < lam c := by
    have := kTip_pos
    unfold lam lambdaComb; positivity
  unfold UpperE8.uSiteOf
  by_cases hkN : k ≤ Nsplit P0 c
  · simp only [hkN, ↓reduceIte]
    obtain ⟨t1, t2, t3, -, -, hdd⟩ := h c hc1'
    obtain ⟨-, -, ht, -⟩ := hdd (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k))
      (by exact_mod_cast hk2N)
    have hk1 : 1 ≤ k := by omega
    have hS : tauHatOf D P0 c (chiTildeOf D P0 c (k : ℝ)) = lam c * airySite (k : ℝ) := by
      rw [ht]; exact SfunOf_eq_of_le D P0 c _ (by exact_mod_cast hkN) hNpos
    have hsig : sigmaHatOf D P0 c (chiTildeOf D P0 c (k : ℝ)) = airySite (k : ℝ) := by
      rw [sigmaHatOf_eq_div, hS]; field_simp
    rw [hsig]
    have := abs_airyZero_eq k hk1
    have hneg : airyZero k < 0 := airyZero_neg k
    rw [abs_of_neg hneg] at this
    linarith
  · simp only [hkN, hk2N, ↓reduceIte]

/-- **The first zero in the chart over `D : OuterTipDatum`**: `u_1 = a_1 - d = -κ σ̂^{(D)}(χ'_1^{(D)}(d))`, for `|d| ≤ 1/100`. -/
theorem u1Of_eq_chart (D : OuterTipDatum) (P0 : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    airyZero 1 - d = -(kappaComb * sigmaHatOf D P0 c (chi1Of D P0 c d)) := by
  obtain ⟨c1, hc1, h⟩ := chi1Of_spec D P0
  refine ⟨c1, hc1, fun c hc d hd => ?_⟩
  obtain ⟨-, ht⟩ := h c hc d hd
  have hc0 : 0 < c := by linarith
  have hlam : 0 < lam c := by
    have := kTip_pos
    unfold lam lambdaComb; positivity
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hsig : sigmaHatOf D P0 c (chi1Of D P0 c d) = (|airyZero 1| + d) / kappaComb := by
    rw [sigmaHatOf_eq_div, ht]; field_simp
  rw [hsig]
  have hneg : airyZero 1 < 0 := airyZero_neg 1
  rw [abs_of_neg hneg]
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.uSiteOf_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uSiteOf_eq_chart

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.u1Of_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u1Of_eq_chart

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.uSite_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uSite_eq_chart

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.u1_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u1_eq_chart

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
