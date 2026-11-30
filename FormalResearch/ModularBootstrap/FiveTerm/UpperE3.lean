module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause3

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
  FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.Crossing

/-- **`E3`** (`cts:SDV-upper`, Lemma C11 (2), lines 917-923): the Region-II descent with the explicit comb-remainder phase
`θ = Im F(b_x)`, the integrability of `ĥ_0 V` on the band `t ≥ t(x_split)`, and the signed band integral bound
`|∫_{t(x_split)}^∞ ĥ_0 V| ≤ C c'^{-4/3} F_c` (one integration by parts in the oscillatory factor).  Class: proved from `E1`, `E2`
(the Lean statement `E3` is exactly the TeX statement as recorded in `UpperEstimates.lean`). -/
theorem e3 (h₁ : E1) (h₂ : E2) : E3 := by
  have hlift : UniformEst fun _ _ P c d => Integrable (radialLift 1 (envProfile c (h0Vir P c d))) := by
    refine (h0Vir_edgeHankelHyp_of_e1 h₁).imp ⟨1, fun rs C P c d hc1 h => ?_⟩
    obtain ⟨hc0, -, -, hSD⟩ := h
    exact lift_integrable hc0 (by positivity) hSD
  have mono3 : ∀ (rs C C' : ℝ) (P : UpperParams) (c d : ℝ), 1 ≤ c → 1 ≤ C → C ≤ C' →
      (IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t)
        (Ici (c / 3 * xsplit P.toCutoffParams c ^ 2)) →
      Integrable (radialLift 1 (envProfile c (h0Vir P c d))) →
      |∫ t in Ici (c / 3 * xsplit P.toCutoffParams c ^ 2),
          hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t| ≤ C * c ^ (-(4 / 3) : ℝ) * FcVir c) →
      (IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t)
        (Ici (c / 3 * xsplit P.toCutoffParams c ^ 2)) →
      Integrable (radialLift 1 (envProfile c (h0Vir P c d))) →
      |∫ t in Ici (c / 3 * xsplit P.toCutoffParams c ^ 2),
          hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t| ≤ C' * c ^ (-(4 / 3) : ℝ) * FcVir c) := by
    intro rs C C' P c d hc hC hCC h hi hl
    refine (h hi hl).trans ?_
    have hc0 : 0 < c := by linarith
    have hF := FcVir_pos hc0
    have h0 : 0 ≤ c ^ (-(4 / 3) : ℝ) * FcVir c := mul_nonneg (Real.rpow_nonneg hc0.le _) hF.le
    calc C * c ^ (-(4 / 3) : ℝ) * FcVir c = C * (c ^ (-(4 / 3) : ℝ) * FcVir c) := by ring
      _ ≤ C' * (c ^ (-(4 / 3) : ℝ) * FcVir c) := mul_le_mul_of_nonneg_right hCC h0
      _ = C' * c ^ (-(4 / 3) : ℝ) * FcVir c := by ring
  have h12 := (e3_clause2 h₁ h₂).and hlift (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)
  have h123 := h12.and (e3_clause3_cond h₁ h₂) (fun _ _ _ _ _ _ _ _ _ h => h) mono3
  have hall := (e3_clause1 h₁ h₂).and h123 (fun rs C C' P c d hc hC hCC h => E3Clause1.mono hc hC hCC h)
    (fun rs C C' P c d hc hC hCC h => ⟨h.1, mono3 rs C C' P c d hc hC hCC h.2⟩)
  refine hall.imp ⟨1, fun rs C P c d hc h => ?_⟩
  obtain ⟨⟨hθ, -, -⟩, ⟨hI, hl⟩, h3⟩ := h
  obtain ⟨θ, e, he⟩ := hθ
  refine ⟨⟨θ, e, fun x hx => ?_⟩, hI, h3 hI hl⟩
  obtain ⟨h1, h2, h4, -⟩ := he x hx
  exact ⟨h1, h2, h4⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
