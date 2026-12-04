module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Hat
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Real
public import FormalResearch.ModularBootstrap.SlitStrip.Majorant

/-!
# FIVE-U package E9, part 6: the pointwise bound `|u| V ≤ C δ^{-1/2} e^{-κ_1 c'}` below the tip

For `0 < x ≤ ξ_* - r_*`: `|h_0(x)| ≤ ‖ℰ_δ(x)‖ ‖B_D(x)‖ ≤ C_E δ^{-1/2} e^{c' U(x) + A + B C_e}` (`norm_BD_real_le`), `0 ≤ V ≤ 2 e^{c' L(x)}`
(`Vker_bounds`) and `U(x) + L(x) ≤ -2.228 r_*^{3/2}` (`majorantReal_g_deficit`, `slitDeficit_ge`).  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

/-- `U(x) + L(x) ≤ -2.228 r^{3/2}` for `0 ≤ x ≤ ξ_* - r`. -/
lemma majorant_add_L_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hxr : x ≤ xiStar - r) :
    majorantReal x + Lfun x ≤ -((2.228 : ℝ) * r ^ ((3 : ℝ) / 2)) := by
  have hmem : x ∈ Ico 0 xiStar := ⟨hx, by linarith⟩
  have h1 := majorantReal_g_deficit hmem
  have h2 := slitDeficit_ge (δ := xiStar - x) (by linarith) (by linarith)
  have h3 : r ^ ((3 : ℝ) / 2) ≤ (xiStar - x) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
  have e : Lfun x = (2 * π / 3) * x := by unfold Lfun; ring
  rw [e]
  nlinarith only [h1, h2, h3]

/-- **The real profile times the Cardy weight**: `|h_0(x)| V(c' x²/3) ≤ 2 C_E δ^{-1/2} e^{A + B C_e} e^{-κ_1 c'}`. -/
theorem u_mul_V_le {rs : ℝ} (hrs : 0 < rs) (P0 : CutoffParams) : ∃ A B CE δ₀ : ℝ, 0 < CE ∧ 0 < δ₀ ∧ 0 ≤ B ∧
    ∃ c1 : ℝ, 24 ≤ c1 ∧ ∀ Ce : ℝ, 0 ≤ Ce → ∀ P : UpperParams, P.toCutoffParams = P0 → P0.ν0 ≤ kTip / 10 →
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
    |chi1 P0 c d - chiSh P0 c 1| + ∑ k ∈ Finset.Icc 2 (2 * Nsplit P0 c),
        |chiTilde P0 c (k : ℝ) - chiSh P0 c (k : ℝ)| ≤ Ce * lam c →
    (∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧
      epsPrime P c k ≤ Ce * lam c) →
    Summable (fun j : ℕ => Real.exp (-(π * chiTilde P0 c ((j + 2 : ℕ) : ℝ)))) →
    Ce * lam c ≤ rs / 2 → 0 < delta P0 c → delta P0 c < δ₀ →
    ∀ x : ℝ, 0 < x → x ≤ xiStar - rs →
      |(h0Vir P c d (x : ℂ)).re| * |Vker c (c * x ^ 2 / 3)| ≤
        2 * CE * (delta P0 c) ^ (-(1 : ℝ) / 2) * Real.exp (A + B * Ce) *
          Real.exp (-((2.228 : ℝ) * rs ^ ((3 : ℝ) / 2) * c)) := by
  obtain ⟨A, B, hB, c1b, hc1b, hbd⟩ := norm_BD_real_le hrs P0
  obtain ⟨δ0, CE, hδ0, hδ4, hCE, hEE⟩ := eeExt_le
  refine ⟨A, B, CE, δ0, hCE, hδ0, hB, max c1b 24, le_max_right _ _, ?_⟩
  intro Ce hCe P hP hν c hc d hchi hw hsum hCes hδpos hδlt x hx hxr
  subst hP
  have hc1 : c1b ≤ c := (le_max_left _ _).trans hc
  have hc24 : 24 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hBD := hbd Ce hCe P rfl hν c hc1 d hchi hw hsum hCes x hx hxr
  have hEe := hEE (delta P.toCutoffParams c) hδpos hδlt (x : ℂ) (by simp)
  obtain ⟨hV0, hV1⟩ := Vker_bounds hc24 hx.le
  have hUL := majorant_add_L_le hx.le hrs hxr
  have h1 : |(h0Vir P c d (x : ℂ)).re| ≤ ‖OuterStrip.EeExt (delta P.toCutoffParams c) (x : ℂ)‖ * ‖BD P c d (x : ℂ)‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold h0Vir
    rw [norm_mul]
  have hEe' : ‖OuterStrip.EeExt (delta P.toCutoffParams c) (x : ℂ)‖ ≤ CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) := by
    refine hEe.trans ?_
    have : Real.exp (-(2 * π) * |((x : ℝ) : ℂ).re|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := Real.pi_pos
        have : 0 ≤ |((x : ℝ) : ℂ).re| := abs_nonneg _
        nlinarith)
    calc _ ≤ CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * 1 := by gcongr
      _ = _ := mul_one _
  rw [abs_of_nonneg hV0]
  have hD0 : 0 ≤ (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hδpos.le _
  calc |(h0Vir P c d (x : ℂ)).re| * Vker c (c * x ^ 2 / 3)
      ≤ (CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * Real.exp (c * majorantReal x + A + B * Ce)) *
          (2 * Real.exp (c * Lfun x)) := by
        refine mul_le_mul (h1.trans (mul_le_mul hEe' hBD (norm_nonneg _) (by positivity))) hV1 hV0 (by positivity)
    _ = 2 * CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * Real.exp (A + B * Ce) *
          Real.exp (c * (majorantReal x + Lfun x)) := by
        have e1 : Real.exp (c * majorantReal x + A + B * Ce) =
            Real.exp (A + B * Ce) * Real.exp (c * majorantReal x) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (c * (majorantReal x + Lfun x)) =
            Real.exp (c * majorantReal x) * Real.exp (c * Lfun x) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1, e2]; ring
    _ ≤ _ := by
        gcongr
        have := mul_le_mul_of_nonneg_left hUL hc0.le
        nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.u_mul_V_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u_mul_V_le

/-- **General-weight real profile times the Cardy weight** (`ctu:upper-transfer`):
for every `D : UpperDatum` and `0 < x ≤ ξ_* - r_*`,
`|(h_0^{(D)}(x)).re| * |V^{(D)}(c x²/3)| ≤ 2^{w - 1} C_E δ^{-1/2} exp(A + B (C_e + C_e²)) e^{-2.228 r_*^{3/2} c}`. -/
theorem uOf_mul_V_le (D : OuterStrip.UpperDatum) {rs : ℝ} (hrs : 0 < rs) :
    ∃ A B CE δ₀ : ℝ, 0 < CE ∧ 0 < δ₀ ∧ 0 ≤ B ∧
      ∀ Ce : ℝ, 0 ≤ Ce → ∀ (P : UpperParams) (c d : ℝ),
        max 1 (12 * D.prob.totalShift) ≤ c →
        |UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d -
            UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c 1| +
          ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
            |UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) -
              UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ)| ≤ Ce * lam c →
        (∀ k : ℕ, 2 ≤ k → 0 ≤ OuterStrip.epsPrimeOf D P c k ∧
          OuterStrip.epsPrimeOf D P c k ≤ 1 / 8 ∧
          OuterStrip.epsPrimeOf D P c k ≤ Ce * lam c) →
        Ce * lam c ≤ min (rs / 2) 1 →
        0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ₀ →
        ∀ x : ℝ, 0 < x → x ≤ xiStar - rs →
          |(OuterStrip.h0Of D P c d (x : ℂ)).re| * |OuterStrip.VkerOf D c (c * x ^ 2 / 3)| ≤
            2 ^ (D.prob.w - 1) * CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) *
              Real.exp (A + B * (Ce + Ce ^ 2)) *
              Real.exp (-((2.228 : ℝ) * rs ^ ((3 : ℝ) / 2) * c)) := by
  obtain ⟨A, B, hB, hbd⟩ := norm_BDOf_real_le D hrs
  obtain ⟨δ0, CE, hδ0, -, hCE, hEE⟩ := D.hEeExt_strip_le
  refine ⟨A, B, CE, δ0, hCE, hδ0, hB, fun Ce hCe P c d hc hchi hw hCes hδpos hδlt x hx hxr => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hBD := hbd Ce hCe P c d hc1 hchi hw hCes x hx hxr
  have hEe := hEE (delta P.toCutoffParams c) hδpos hδlt (x : ℂ) (by simp)
  obtain ⟨hV0, hV1⟩ := VkerOf_bounds D.prob hc hx.le
  have hUL := majorant_add_L_le hx.le hrs hxr
  have h1 : |(OuterStrip.h0Of D P c d (x : ℂ)).re| ≤
      ‖D.EeExt (delta P.toCutoffParams c) (x : ℂ)‖ * ‖OuterStrip.BDOf D P c d (x : ℂ)‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold OuterStrip.h0Of; rw [norm_mul]
  have hEe' : ‖D.EeExt (delta P.toCutoffParams c) (x : ℂ)‖ ≤
      CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) := by
    refine hEe.trans ?_
    have : Real.exp (-(2 * π) * |((x : ℝ) : ℂ).re|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg ((x : ℝ) : ℂ).re])
    calc _ ≤ CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * 1 := by gcongr
      _ = _ := mul_one _
  have h2x_le : (2 * x) ^ (D.prob.w - 1) ≤ (2 : ℝ) ^ (D.prob.w - 1) := by
    have hx1 : x ≤ 1 := by linarith [xiStar_lt_one]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hV1' : D.prob.cardyV (c / 12) (c * x ^ 2 / 3) ≤ 2 ^ (D.prob.w - 1) * Real.exp (c * Lfun x) :=
    hV1.trans (mul_le_mul_of_nonneg_right h2x_le (Real.exp_pos _).le)
  rw [show OuterStrip.VkerOf D c (c * x ^ 2 / 3) = D.prob.cardyV (c / 12) (c * x ^ 2 / 3) from rfl,
    abs_of_nonneg hV0]
  have hD0 : 0 ≤ (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hδpos.le _
  calc |(OuterStrip.h0Of D P c d (x : ℂ)).re| * D.prob.cardyV (c / 12) (c * x ^ 2 / 3)
      ≤ (CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) *
            Real.exp (c * majorantReal x + A + B * (Ce + Ce ^ 2))) *
          (2 ^ (D.prob.w - 1) * Real.exp (c * Lfun x)) :=
        mul_le_mul (h1.trans (mul_le_mul hEe' hBD (norm_nonneg _) (by positivity))) hV1' hV0 (by positivity)
    _ = 2 ^ (D.prob.w - 1) * CE * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) *
          Real.exp (A + B * (Ce + Ce ^ 2)) * Real.exp (c * (majorantReal x + Lfun x)) := by
        have e1 : Real.exp (c * majorantReal x + A + B * (Ce + Ce ^ 2)) =
            Real.exp (A + B * (Ce + Ce ^ 2)) * Real.exp (c * majorantReal x) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (c * (majorantReal x + Lfun x)) =
            Real.exp (c * majorantReal x) * Real.exp (c * Lfun x) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1, e2]; ring
    _ ≤ _ := by
        gcongr
        have := mul_le_mul_of_nonneg_left hUL hc0.le
        nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.uOf_mul_V_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOf_mul_V_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
