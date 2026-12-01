module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Sites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5QSig

/-! # A5 step (3) input: the chart at real index

For real `1 ≤ a ≤ N_split`: `τ̂(χ̃_a) = λ s_Ai(a)` (so `κ σ̂(χ̃_a) = κ s_Ai(a)`), and the signed `q_sub` function `qsAmp` equals `qSub (χ̃_a)`
at every REAL index (`qs_eq_qSub` is the integer version).  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

theorem tauHat_chiTilde_real (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) → tauHat P c (chiTilde P c a) = lam c * airySite a := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, hv⟩ := tilde_derivs P hν
  refine ⟨c1, hc1, fun c hc a ha haN => ?_⟩
  obtain ⟨t1, t2, t3, -, -, h⟩ := hv c hc
  have hN : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  have h1 := (h a ha (by linarith only [haN, hN])).2.2.1
  rw [h1]
  exact UpperE7.Sfun_eq_of_le P c a haN (by linarith only [ha, haN])

theorem sigmaHat_chiTilde_real (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) → sigmaHat P c (chiTilde P c a) = airySite a := by
  obtain ⟨c1, hc1, h⟩ := tauHat_chiTilde_real P hν
  refine ⟨c1, hc1, fun c hc a ha haN => ?_⟩
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  unfold sigmaHat; rw [h c hc a ha haN]; field_simp

theorem qsAmp_eq_qSub_real (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) → qsAmp P c a = qSub P c (chiTilde P c a) := by
  obtain ⟨c1, hc1, h⟩ := sigmaHat_chiTilde_real P hν
  refine ⟨c1, hc1, fun c hc a ha haN => ?_⟩
  have hsig := h c hc a ha haN
  unfold qsAmp gAmp eAmp ampAv qSub phiF
  rw [hsig, mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb (airySite a)]
  ring_nf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.qsAmp_eq_qSub_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qsAmp_eq_qSub_real

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.sigmaHat_chiTilde_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_chiTilde_real

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
