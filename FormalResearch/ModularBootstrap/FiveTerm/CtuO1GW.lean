module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond
public import FormalResearch.ModularBootstrap.Crossing.MehlerOddMoment

/-!
# `ctu:O1` (Corollary ctu.5a): bounded remainder, Airy order and constant term, general weight

Source: `CFT/modular_bootstrap/paper/constant_term_universality.tex`, `ctu:O1` (`ctu:Airy`, `ctu:c0`).

For every `prob : FixedWeightProblem` (the paper's `(H_w)`) there are `c₀` and `C` such that for `c ≥ c₀`

* `|Δ_best(c) - c/Λ_V - A_opt c^{1/3}| ≤ C`;
* `|Δ_best(c) - c/Λ_V - A_opt c^{1/3} - c₀*| ≤ C c^{-1/3}`, `c₀* = Mixtures.c0StarOf` (`= α_tip g₁`);
* the upper inequality bounds every admissible spectrum of `(H_w)` (Theorem FW-C): for an `AdmissibleSpectrum prob (c/12)`
  whose levels are all `≥ T_gap`, `c/12 + T_gap ≤ c/Λ_V + A_opt c^{1/3} + c₀* + C c^{-1/3}`.

Both displays are corollaries of the unconditional two-sided `UpperGWUncond.ctu_main_gw_uncond` (the first needs only the
bounded remainder; the paper also gives an independent route through `pmix_o1_common`, which we do not need since
`ctu:five` is now unconditional).  The spectrum clause is `theorem_fwC_le_T_V_unconditional` with
`Δ_best = c/12 + T_V`.  Class: proved.
-/

@[expose] public section

open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FiveTerm

universe u

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuO1GW

/-- For `c ≥ 1`: the error scales `c^{-2/3}`, `c^{-1}`, `c^{-1} log c` are all `≤ c^{-1/3}` (up to the factor `3/2`). -/
lemma error_scales {c : ℝ} (hc : 1 ≤ c) :
    c ^ (-(1 / 3) : ℝ) ≤ 1 ∧ 0 ≤ c ^ (-(1 / 3) : ℝ) ∧
    c ^ (-(2 / 3) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) ∧ 0 ≤ c ^ (-(2 / 3) : ℝ) ∧
    c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3) : ℝ) ∧ 0 ≤ c ^ (-1 : ℝ) ∧
    c ^ (-1 : ℝ) * Real.log c ≤ 3 / 2 * c ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith only [hc]
  have h1 : c ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  refine ⟨h1, Real.rpow_nonneg hc0.le _, Real.rpow_le_rpow_of_exponent_le hc (by norm_num),
    Real.rpow_nonneg hc0.le _, Real.rpow_le_rpow_of_exponent_le hc (by norm_num),
    Real.rpow_nonneg hc0.le _, ?_⟩
  have hlog : Real.log c ≤ c ^ (2 / 3 : ℝ) / (2 / 3) := Real.log_le_rpow_div hc0.le (by norm_num)
  have hZ : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
  have hmul : c ^ (-1 : ℝ) * c ^ (2 / 3 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  calc c ^ (-1 : ℝ) * Real.log c ≤ c ^ (-1 : ℝ) * (c ^ (2 / 3 : ℝ) / (2 / 3)) :=
        mul_le_mul_of_nonneg_left hlog hZ
    _ = 3 / 2 * (c ^ (-1 : ℝ) * c ^ (2 / 3 : ℝ)) := by ring
    _ = 3 / 2 * c ^ (-(1 / 3) : ℝ) := by rw [hmul]

/-- **`ctu:O1` (Corollary ctu.5a), general weight** (`constant_term_universality.tex`): for every `prob : FixedWeightProblem`
there are `c₀, C` such that for all `c ≥ c₀`
`|Δ_best(c) - c/Λ_V - A_opt c^{1/3}| ≤ C`, `|Δ_best(c) - c/Λ_V - A_opt c^{1/3} - c₀*| ≤ C c^{-1/3}`
(`c₀* = Mixtures.c0StarOf = α_tip g₁`), and for every admissible spectrum of `(H_w)` at `a = c/12` with all levels `≥ T_gap`
(Theorem FW-C), `c/12 + T_gap ≤ c/Λ_V + A_opt c^{1/3} + c₀* + C c^{-1/3}`. -/
theorem ctu_O1_gw (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c₀ ≤ c →
      |prob.Delta_best c - c / lambdaV - Aopt * c ^ (1 / 3 : ℝ)| ≤ C ∧
      |prob.Delta_best c - c / lambdaV - Aopt * c ^ (1 / 3 : ℝ) -
          Mixtures.c0StarOf prob.w prob.hw prob| ≤ C * c ^ (-(1 / 3) : ℝ) ∧
      ∀ (spec : AdmissibleSpectrum.{u} prob (c / 12)) (T_gap : ℝ), (∀ n : spec.ι, T_gap ≤ spec.t n) →
        c / 12 + T_gap ≤ c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + Mixtures.c0StarOf prob.w prob.hw prob +
          C * c ^ (-(1 / 3) : ℝ) := by
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hmain⟩ := UpperGWUncond.ctu_main_gw_uncond prob
  set c0s : ℝ := Mixtures.c0StarOf prob.w prob.hw prob with hc0s
  set k : ℝ := c1Langer
  set d : ℝ := FiveTerm.d2StarOf (Mixtures.g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob))
    (Mixtures.g3OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)) with hd
  have hc0s' : FiveTerm.c0StarOf
      (Mixtures.g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)) = c0s := rfl
  set K : ℝ := |k| + |d| + Cm + 3 / 2 * Cp with hK
  have hKnn : 0 ≤ K := by positivity
  set C : ℝ := |c0s| + K with hC
  have hCnn : 0 ≤ C := by positivity
  refine ⟨max (max c₁ 1) (12 * prob.totalShift), C, hCnn, fun c hc => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc1' : 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcs : 12 * prob.totalShift ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc1']
  obtain ⟨hX1, hX0, hYX, hY0, hZX, hZ0, hWX⟩ := error_scales hc1'
  obtain ⟨hL, hU⟩ := hmain c hc1
  rw [hc0s'] at hL hU
  set X := c ^ (-(1 / 3) : ℝ)
  set Y := c ^ (-(2 / 3) : ℝ)
  set Z := c ^ (-1 : ℝ)
  set B := c / lambdaV + Aopt * c ^ (1 / 3 : ℝ)
  have hkX : k * X ≤ |k| * X := mul_le_mul_of_nonneg_right (le_abs_self k) hX0
  have hkX' : -(|k| * X) ≤ k * X := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le k) hX0; linarith only [this]
  have hdY : d * Y ≤ |d| * X :=
    (mul_le_mul_of_nonneg_right (le_abs_self d) hY0).trans (mul_le_mul_of_nonneg_left hYX (abs_nonneg d))
  have hdY' : -(|d| * X) ≤ d * Y := by
    have h1 := mul_le_mul_of_nonneg_right (neg_abs_le d) hY0
    have h2 := mul_le_mul_of_nonneg_left hYX (abs_nonneg d)
    linarith only [h1, h2]
  have hCmZ : Cm * Z ≤ Cm * X := mul_le_mul_of_nonneg_left hZX hCm.le
  have hCpW : Cp * Z * Real.log c ≤ Cp * (3 / 2 * X) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hWX hCp.le
  have hKX : K * X = |k| * X + |d| * X + Cm * X + 3 / 2 * Cp * X := by rw [hK]; ring
  -- the two-sided `K X` bound on the five-term remainder
  have hup : prob.Delta_best c - B - c0s ≤ K * X := by
    nlinarith only [hU, hkX, hdY, hCpW, hKX, mul_nonneg hCm.le hX0]
  have hlo : -(K * X) ≤ prob.Delta_best c - B - c0s := by
    nlinarith only [hL, hkX', hdY', hCmZ, hKX, mul_nonneg hCp.le hX0]
  have hKXC : K * X ≤ C * X := mul_le_mul_of_nonneg_right (by rw [hC]; linarith only [abs_nonneg c0s]) hX0
  have hKX1 : K * X ≤ K := by nlinarith only [hX1, hKnn]
  have h2 : |prob.Delta_best c - B - c0s| ≤ C * X := abs_le.mpr ⟨by linarith only [hlo, hKXC], by linarith only [hup, hKXC]⟩
  have h6 : prob.Delta_best c - c / lambdaV - Aopt * c ^ (1 / 3 : ℝ) - c0s =
      prob.Delta_best c - B - c0s := by simp only [B]; ring
  refine ⟨?_, by rw [h6]; exact h2, ?_⟩
  · -- bounded remainder
    have h3 : |prob.Delta_best c - B - c0s| ≤ K := abs_le.mpr ⟨by linarith only [hlo, hKX1], by linarith only [hup, hKX1]⟩
    have h4 : |prob.Delta_best c - B| ≤ |prob.Delta_best c - B - c0s| + |c0s| := by
      have := abs_add_le (prob.Delta_best c - B - c0s) c0s
      rwa [sub_add_cancel] at this
    have h5 : prob.Delta_best c - c / lambdaV - Aopt * c ^ (1 / 3 : ℝ) = prob.Delta_best c - B := by
      simp only [B]; ring
    rw [h5]; rw [hC]; linarith only [h3, h4]
  · intro spec T_gap hgap
    have hTV := theorem_fwC_le_T_V_unconditional prob hcs hc0 spec hgap
    have hD : prob.Delta_best c = c / 12 + prob.T_V c := rfl
    linarith only [(abs_le.mp h2).2, hTV, hD]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuO1GW.ctu_O1_gw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_O1_gw

end FormalResearch.ModularBootstrap.FiveTerm.CtuO1GW
