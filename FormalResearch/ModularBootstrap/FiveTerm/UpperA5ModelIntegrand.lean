module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel

/-! # A5 step (3): the model integrand in the chart variable (`cts:upper-vac`, `ctu:upper-transfer`)

For real `t` with `max 2 (2 a_0) ≤ t ≤ N`, the integrand of the site model,
`Re A(-κ s_Ai(t)) * (mt t * W t)`, equals
`G_geo^{(D,T)}(χ̃^{(D)}_t) * (κ s'(t)² / (2π² s(t))) * (R_δ(χ̃^{(D)}_t) Θ^{(D)}(t) - q^{(D)}(t))`:
the tip factor `exp(-(|a_1| λ/κ) ∂_y 𝒦)` of the `E10Of` weight cancels the tip factor of `Υ`, and
`(1 - s(1)/s(t)) / (s(t) - s(1)) = 1/s(t)`. Generalised over `(D, T)` (`model_integrand_eqOf`),
sharing `alg_cancel` with the Virasoro `model_integrand_eq`. Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelIntegrand

open UpperDesign OuterStrip UpperA5WindowCombQuad UpperA5WindowSiteModel UpperA5WindowJets
open UpperA5WindowDensity UpperE1 UpperE8 UpperE10 FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Ramped

theorem airySite_gt_one {t : ℝ} (ht : 2 ≤ t) : airySite 1 < airySite t := by
  have h2 : airySite ((2 : ℕ) : ℝ) ≤ airySite t := airySite_monotoneOn (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by linarith only [ht])) (by exact_mod_cast ht)
  have h12 : airySite 1 < airySite ((2 : ℕ) : ℝ) := by
    have hk := kappaComb_pos
    have e1 := airySite_nodes (k := 1) le_rfl
    have e2 := airySite_nodes (k := 2) (by norm_num)
    simp only [Nat.cast_one] at e1
    rw [e1, e2]
    have h : airyZero 2 < airyZero 1 := airyZero_lt_of_lt le_rfl (by norm_num)
    rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg 2)]
    exact div_lt_div_of_pos_right (by linarith only [h]) hk
  exact h12.trans_le h2

theorem alg_cancel (Gg X s s1 sp κ Q : ℝ) (hs : s ≠ 0) (hne : s - s1 ≠ 0) :
    Gg * Real.exp (-X) * (κ * sp ^ 2 / (2 * π ^ 2) / (s - s1) * ((1 - s1 / s) * Real.exp X * Q)) =
      Gg * (κ * sp ^ 2 / (2 * π ^ 2) / s) * Q := by
  have hex : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add]; simp
  have h1 : (1 - s1 / s) / (s - s1) = 1 / s := by field_simp
  calc Gg * Real.exp (-X) * (κ * sp ^ 2 / (2 * π ^ 2) / (s - s1) * ((1 - s1 / s) * Real.exp X * Q))
      = Gg * (κ * sp ^ 2 / (2 * π ^ 2)) * Q * (Real.exp (-X) * Real.exp X) * ((1 - s1 / s) / (s - s1)) := by ring
    _ = _ := by rw [hex, h1]; ring

/-- General-weight chart-variable model integrand identity over `D : UpperDatum` and
`T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem model_integrand_eqOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    {τ0 a0 rs C C' : ℝ} {P : UpperParams} {c d : ℝ}
    (hout : SiteModelOutOf D T τ0 a0 rs C C' P c d) :
    ∃ (A : ℂ → ℂ) (mt W : ℝ → ℝ), ∀ t : ℝ, 2 ≤ t → 2 * a0 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t) =
        GgeoOf D.toOuterTipDatum T P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) *
          (kappaComb * airySite1 t ^ 2 / (2 * π ^ 2) / airySite t) *
          (Rdel (delta P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c
                (aOfX (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t)) *
                (kappaComb * airySite t)))) -
            qsAmpOf D P.toCutoffParams c t) := by
  obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, -, -, -, -, -, -, -, -, -, hmt, hW, -, hwin, -⟩ := hout
  refine ⟨A, mt, W, fun t ht2 hta htN => ?_⟩
  rw [(hwin t ht2 htN).2.2.2, hmt t hta, hW t hta htN]
  have hgt := airySite_gt_one ht2
  have hs : 0 < airySite t := by
    have := airySite_gt (a := 1) le_rfl
    linarith only [hgt, this]
  have hne : airySite t - airySite 1 ≠ 0 := by linarith only [hgt]
  unfold windowCombWeightOf
  exact alg_cancel _ _ _ _ _ _ _ hs.ne' hne

/-- Virasoro chart-variable model integrand identity. -/
theorem model_integrand_eq {τ0 a0 rs C C' : ℝ} {P : UpperParams} {c d : ℝ}
    (hout : SiteModelOut τ0 a0 rs C C' P c d) :
    ∃ (A : ℂ → ℂ) (mt W : ℝ → ℝ), ∀ t : ℝ, 2 ≤ t → 2 * a0 ≤ t → t ≤ (Nsplit P.toCutoffParams c : ℝ) →
      (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t) =
        Ggeo P.toCutoffParams c (chiTilde P.toCutoffParams c t) *
          (kappaComb * airySite1 t ^ 2 / (2 * π ^ 2) / airySite t) *
          (Rdel (delta P.toCutoffParams c) (chiTilde P.toCutoffParams c t) *
              (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX (chiTilde P.toCutoffParams c t)) *
                (kappaComb * airySite t)))) -
            qsAmp P.toCutoffParams c t) := by
  obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, -, -, -, -, -, -, -, -, -, hmt, hW, -, hwin, -⟩ := hout
  refine ⟨A, mt, W, fun t ht2 hta htN => ?_⟩
  rw [(hwin t ht2 htN).2.2.2, hmt t hta, hW t hta htN]
  have hgt := airySite_gt_one ht2
  have hs : 0 < airySite t := by
    have := airySite_gt (a := 1) le_rfl
    linarith only [hgt, this]
  have hne : airySite t - airySite 1 ≠ 0 := by linarith only [hgt]
  unfold windowCombWeight
  exact alg_cancel _ _ _ _ _ _ _ hs.ne' hne

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelIntegrand.model_integrand_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_integrand_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelIntegrand.model_integrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_integrand_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelIntegrand
