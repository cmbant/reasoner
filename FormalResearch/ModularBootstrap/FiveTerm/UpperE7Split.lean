module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Window

/-!
# FIVE-U package E7, part 14: the window log-ratio in potential form (E7.5, step 1)

On the window the log-ratio `Ewin = log (numE7/denE7) - tipE7` of `e7_E_window` is rewritten *exactly* in terms of the
continuum potential `Θ = thetaPot`: the exact outer function `‖F_δ(ζ_D)‖` and `Re ℰ_δ` cancel (`EeExt_modulus_all`,
`thetaPot_unified`), leaving (`ewin_potential`)

`E = -Θ - c 2π k m^{3/2} + 3π k m^{1/2} Ψ_δ(τ) + log T_red + log r - log A + (3/2) K_s - log B - 2 log κ - log S_red(-κσ̂) - tip`,

`m = max(-τ, 0)`, `r` the real pair product.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special

/-- The tip-layer potential terms of `F_even^exact` and `Θ`: `-c 2π k m^{3/2} + 3π k m^{1/2} Ψ_δ(τ)`, `m = (-τ)_+`. -/
noncomputable def lobeTerm (P : CutoffParams) (c x : ℝ) : ℝ :=
  -(c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ))) +
    3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * psiDelta (delta P c) (langerTau x)

/-- **E7.5 (step 1): `E` in potential form.**  At `x > 0` with `T_red(x) > 0`, `S_red(-κσ̂(x)) > 0`. -/
theorem ewin_potential (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 < epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ1 : delta P.toCutoffParams c < 1 / 4) {x : ℝ} (hx : 0 < x)
    (hT : 0 < Tred P.toCutoffParams c d x) (hS : 0 < Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x))) :
    Ewin P c d x =
      -thetaPot P.toCutoffParams c x + lobeTerm P.toCutoffParams c x + Real.log (Tred P.toCutoffParams c d x) +
        Real.log (pairProdR P c x) - Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) + 3 / 2 * Ks x -
        Real.log (4 * π * Real.sqrt kappaComb) - 2 * Real.log kappaComb -
        Real.log (Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x))) - tipE7 c x := by
  have hlam : 0 < lam c := lam_pos' hc
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hApos : 0 < (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) := by positivity
  have hBpos : 0 < 4 * π * Real.sqrt kappaComb := by have := Real.sqrt_pos.2 hκ; positivity
  have hr := pairProdR_pos P hc h0 h8 x
  obtain ⟨hEpos, -⟩ := EeExt_real_pos hδ0 hδ1 x
  have hFn := fnorm_pos hδ0 hδ1 hx
  have hmod := EeExt_modulus_all hδ0 hδ1 hx
  have hnorm : ‖EeExt (delta P.toCutoffParams c) (x : ℂ)‖ = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re := by
    obtain ⟨-, him⟩ := EeExt_real_pos hδ0 hδ1 x
    have : EeExt (delta P.toCutoffParams c) (x : ℂ) = (((EeExt (delta P.toCutoffParams c) (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [this]
    rw [Complex.norm_real, Real.norm_of_nonneg hEpos.le]
  rw [hnorm] at hmod
  set Ee := (EeExt (delta P.toCutoffParams c) (x : ℂ)).re with hEe
  set ReD := (DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re with hReD
  set Fn := ‖fDelta Gout (delta P.toCutoffParams c) (zetaD (x : ℂ))‖ with hFn'
  have hlogEe : Real.log Ee = Real.log Fn - ReD := by
    rw [← hmod, Real.log_mul hEpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hth := thetaPot_unified P.toCutoffParams hc hδ0 hδ1 hx
  have hLf : Real.log (Fexact P.toCutoffParams c x) =
      Real.log Fn - 3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * psiDelta (delta P.toCutoffParams c) (langerTau x) := by
    unfold Fexact
    rw [Real.log_mul hFn.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hFex : 0 < Fexact P.toCutoffParams c x := by unfold Fexact; positivity
  have hnum : 0 < numE7 P c d x := by
    unfold numE7; positivity
  have hden : 0 < denE7 P c d x := by
    unfold denE7; positivity
  have hlnum : Real.log (numE7 P c d x) = Real.log Ee + Real.log (Tred P.toCutoffParams c d x) +
      Real.log (pairProdR P c x) + c * Lfun x := by
    unfold numE7
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hr.ne',
      Real.log_mul hEpos.ne' hT.ne', Real.log_exp]
  have hlden : Real.log (denE7 P c d x) = Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) - 3 / 2 * Ks x +
      Real.log (4 * π * Real.sqrt kappaComb) + 2 * Real.log kappaComb +
      Real.log (Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x))) +
      Real.log (Fexact P.toCutoffParams c x) := by
    unfold denE7
    rw [Real.log_mul (by positivity) hFex.ne', Real.log_mul (by positivity) hS.ne',
      Real.log_mul (by positivity) hκ.ne', Real.log_mul (by positivity) hκ.ne',
      Real.log_mul (by positivity) hBpos.ne', Real.log_mul hApos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  unfold Ewin lobeTerm
  rw [Real.log_div hnum.ne' hden.ne', hlnum, hlden, hlogEe, hLf]
  have : c * Lfun x = -thetaPot P.toCutoffParams c x - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ)) +
      ReD := by rw [hth]; ring
  rw [this]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.ewin_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_potential

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
