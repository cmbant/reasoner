module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCombData

/-!
# The comb remainder and the conjugated Hankel representation, packaged for `E3` (`cts:SDV-upper`)

From `E1`, `E2` (through `upperCfu_comb_data`, `h0Vir_edgeHankelHyp_of_e1`, `upperCfu_hankel_of_edgeHyp`): over the `UniformEst`
shell, for large `c'`, one comb remainder `F` with `CombData C F` (the `E2` bounds on `λ ≤ 1`, holomorphy, Hermitian symmetry),
`Re F = 0` on the edge, and the conjugated Hankel representation of `-ĥ_0 e^{c'L}` through the same `F`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

lemma lam_eq (c : ℝ) (hc : 0 < c) : lam c = kTip ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
  unfold lam lambdaComb
  exact Real.mul_rpow kTip_pos.le hc.le

lemma lam_le_one {c : ℝ} (hc : 1 / kTip ≤ c) : lam c ≤ 1 := by
  have hk := kTip_pos
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h1 : 1 ≤ kTip * c := by
    have := mul_le_mul_of_nonneg_left hc hk.le
    rwa [mul_one_div_cancel hk.ne'] at this
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)

/-- `CombData 1 F` from the `E2` bounds once `C λ ≤ 1`. -/
lemma combData_of_small {C c : ℝ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (bandUpper (1 / 8)))
    (hb : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
      ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧ ‖deriv (deriv F) b‖ ≤ C * lam c)
    (hherm : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (hsmall : C * lam c ≤ 1) : CombData 1 F :=
  ⟨hF, fun b hbb => ⟨(hb b hbb).1.trans hsmall, (hb b hbb).2.1.trans hsmall, (hb b hbb).2.2.trans hsmall⟩, hherm⟩

theorem e3_comb_rep (h₁ : E1) (h₂ : E2) :
    UniformEst fun _ C P c d =>
      let δ := delta P.toCutoffParams c
      1 < c ∧ 0 < δ ∧ δ < 1 / 10 ∧ lam c ≤ 1 ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (bandUpper (1 / 8)) ∧
        (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧ ‖deriv (deriv F) b‖ ≤ C * lam c) ∧
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) ∧
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) ∧
        ∀ x : ℝ, 0 < x →
          ((-hhatProf P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
            (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
              ∫ v : ℝ, starRingEnd ℂ (upperAmp δ F (4 * π * c * x / 3) ((v : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((c * phiDual v x : ℝ) : ℂ)) := by
  obtain ⟨r₁, hr₁, h₁'⟩ := h0Vir_edgeHankelHyp_of_e1 h₁
  obtain ⟨r₂, hr₂, h₂'⟩ := upperCfu_comb_data h₁ h₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁'⟩ := h₁' rs hrs (hsr.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂'⟩ := h₂' rs hrs (hsr.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν),
      max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩
  refine ⟨R, lt_min hR₁ hR₂, fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₂ : R₂.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), (le_max_right _ _).trans hP₀.2⟩
  obtain ⟨_, _, h₁'⟩ := h₁' P₀ hP₁
  obtain ⟨C, hC, h₂'⟩ := h₂' P₀ hP₂
  refine ⟨C, hC, fun P hP hPR D hD => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1,
      (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1,
      (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨c₁, h₁'⟩ := h₁' P hP hPR₁ D hD
  obtain ⟨c₂, h₂'⟩ := h₂' P hP hPR₂ D hD
  refine ⟨max (max c₁ c₂) (max 2 (1 / kTip)), fun c hc d hd => ?_⟩
  have hc₁ : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc₂ : c₂ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3 : 2 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : 1 / kTip ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  obtain ⟨hcpos, hδ, hδ10, hSD⟩ := h₁' c hc₁ d hd
  obtain ⟨-, -, -, F, hF, hF0, hB, hFb, hFre, hFherm⟩ := h₂' c hc₂ d hd
  have hδ4 := hδ10.trans (by norm_num : (1 : ℝ) / 10 < 1 / 4)
  have hlam := lam_le_one hc4
  have hlam0 : 0 ≤ lam c := by
    unfold lam lambdaComb; exact Real.rpow_nonneg (mul_nonneg kTip_pos.le hcpos.le) _
  refine ⟨by linarith, hδ, hδ10, hlam, F, hF, hFb, hFherm, hFre, fun x hx => ?_⟩
  · exact upperCfu_hankel_of_edgeHyp hcpos hx (by positivity) hδ hδ4 hSD hB

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
