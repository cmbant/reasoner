module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Interp

/-! # A5 step (3.1d): the derivative of the chart `χ̃` on the Airy range

For `1 ≤ a ≤ N_split`: `χ̃` is differentiable at `a` with `χ̃'(a) = λ s_Ai'(a) / τ̂'(χ̃_a)`, where `τ̂'` is the derivative of `tauHat`, and `τ̂' ≥ 1/2`
there (E1, `tilde_derivs`; the taper `θ` is `1` on `a ≤ N` with vanishing derivative, one-sided at `N`).  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv

open UpperDesign UpperE1 UpperE8 FormalResearch.Special

theorem sj1_eq (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ) {a : ℝ} (ha : 1 ≤ a) (haN : a ≤ (Nsplit P c : ℝ)) :
    sj1 P c t1 a = lam c * airySite1 a := by
  have hN : 0 < (Nsplit P c : ℝ) := by linarith only [ha, haN]
  obtain ⟨B, hB, hj⟩ := thetaScale_jet
  obtain ⟨hd, -, -, hone, hzero⟩ := hj _ hN
  have h1 : thS (Nsplit P c : ℝ) a = 1 := hone a haN
  have h2 : thS1 (Nsplit P c : ℝ) a = 0 := by
    rcases haN.lt_or_eq with h | h
    · exact thS1_eq_zero hN (Or.inl h) (hd a).1 hone hzero
    · -- at the corner `a = N`: one-sided derivative along `Iic N`
      subst h
      have hw : HasDerivWithinAt (thS (Nsplit P c : ℝ)) (thS1 (Nsplit P c : ℝ) (Nsplit P c : ℝ)) (Set.Iic (Nsplit P c : ℝ))
          (Nsplit P c : ℝ) := (hd _).1.hasDerivWithinAt
      have hc : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Iic (Nsplit P c : ℝ)) (Nsplit P c : ℝ) :=
        (hasDerivAt_const _ _).hasDerivWithinAt
      have hc' : HasDerivWithinAt (thS (Nsplit P c : ℝ)) 0 (Set.Iic (Nsplit P c : ℝ)) (Nsplit P c : ℝ) :=
        hc.congr (fun y hy => hone y hy) (hone _ le_rfl)
      exact (uniqueDiffWithinAt_Iic _).eq_deriv _ hw hc'
  unfold sj1
  rw [h1, h2]; ring

theorem chart_deriv (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t1 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → HasDerivAt (tauHat P c) (t1 x) x) ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) →
        xiStar < chiTilde P c a ∧ 1 / 2 ≤ t1 (chiTilde P c a) ∧
        HasDerivAt (chiTilde P c) ((t1 (chiTilde P c a))⁻¹ * (lam c * airySite1 a)) a := by
  obtain ⟨B, Kw, hB, hKw, c1, hc1, hv⟩ := tilde_derivs P hν
  refine ⟨c1, hc1, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith only [hc1, hc]
  obtain ⟨t1, t2, t3, hch, hwin, hmain⟩ := hv c hc
  refine ⟨t1, fun x hx => (hch x hx).1, fun a ha haN => ?_⟩
  have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  obtain ⟨hxl, hxr, -, hd1, -⟩ := hmain a ha (by linarith only [haN, hN0])
  have hKc : 0 < Kw / c := by positivity
  have hx : xiStar < chiTilde P c a := by linarith only [hxl, hKc]
  have ht1 : 1 / 2 ≤ t1 (chiTilde P c a) := (hwin _ hxl hxr).1
  refine ⟨hx, ht1, ?_⟩
  rw [sj1_eq P c t1 ha haN] at hd1
  have hs1 : 0 < airySite1 a := by
    have := airySite_scaleHyp.pos a ha
    exact this
  have hla := UpperE7.lam_pos' hc0
  have hne : deriv (chiTilde P c) a ≠ 0 := by
    rw [hd1]
    have : 0 < t1 (chiTilde P c a) := by linarith only [ht1]
    positivity
  have hdiff := differentiableAt_of_deriv_ne_zero hne
  rw [← hd1]
  exact hdiff.hasDerivAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv.chart_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_deriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv
