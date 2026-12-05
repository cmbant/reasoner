module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond
public import FormalResearch.ModularBootstrap.Integrality.IntMain

/-!
# `int:main`, five-term corollary at fixed weight (wiring of FIVE-W `ctu:main`)

Source: `CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`), the sentence "for fixed `(w,Q)`,
`Δ_best^{(w,Q),ℤ}(c̃)` has the same five-term expansion as `Δ_best^{(w,Q),ℝ}(c̃)` (`ctu:main`), with the same `c_0^*`,
and the two agree to every power-law order in `c̃^{-1/3}`".

* `int_main_gap_all_orders`: for every `k : ℕ` the gap bound of `Integrality.IntMain.int_main_gap` is `O(c^{-k})`;
* `int_main_five_term`: the integer optimum `Δ_best^ℤ = c̃/12 + T_ℤ` obeys the two-sided five-term expansion of
  `UpperGWUncond.ctu_main_gw_uncond` (same constants, `-C_- c^{-1} ≤ remainder ≤ C_+ c^{-1} log c`).

Class: proved. General mixtures and dominated sources claim no five-term expansion (`pmix:nonscope`), as in the paper.
-/

@[expose] public section

open Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Integrality

/-- **`int:main` gap, every power-law order**: for every `k : ℕ` there are `C, c₀` with
`0 ≤ Δ_best^ℝ(c) - Δ_best^ℤ(c) ≤ C c^{-k}` for `c ≥ c₀`. -/
theorem int_main_gap_all_orders (prob : FixedWeightProblem) (k : ℕ) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      0 ≤ prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ∧
      prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ≤ C * c ^ (-(k : ℝ)) := by
  obtain ⟨C, c₂, hC, hc₂, h⟩ := int_main_gap prob
  set L : ℝ := 2 / 3 * Real.arsinh 1 with hL
  have hLpos : 0 < L := by
    have : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
    rw [hL]; positivity
  set N : ℕ := k + 3 with hN
  refine ⟨C * (N.factorial / L ^ N), max (max c₂ 1) (Real.exp 1), by positivity, ?_, fun c hc => ?_⟩
  · exact (le_max_right _ _).trans (le_max_left _ _)
  have hc2 : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hce : Real.exp 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨h0, h1⟩ := h hc2
  refine ⟨h0, h1.trans ?_⟩
  -- the three factors
  have hlog : 1 ≤ Real.log c := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hce
  have hpow : c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 ≤ c ^ ((17 : ℝ) / 6) := by
    apply div_le_self (Real.rpow_nonneg hc0.le _)
    nlinarith only [hlog]
  have hG : 0 ≤ Real.pi * Aopt / xiStar * c ^ ((1 : ℝ) / 3) := by
    have := Aopt_pos; have := xiStar_pos
    positivity
  have hexp : Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) ≤
      N.factorial / (L * c) ^ N := by
    have h1 : Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) ≤
        Real.exp (-(L * c)) := by
      apply Real.exp_le_exp.mpr
      rw [hL]; linarith only [hG]
    have h2 := Real.pow_div_factorial_le_exp (L * c) (by positivity) N
    have h3 : Real.exp (-(L * c)) = (Real.exp (L * c))⁻¹ := Real.exp_neg _
    have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have hp : (0 : ℝ) < (L * c) ^ N := by positivity
    refine h1.trans ?_
    rw [h3]
    calc (Real.exp (L * c))⁻¹ ≤ ((L * c) ^ N / N.factorial)⁻¹ :=
          inv_anti₀ (by positivity) h2
      _ = N.factorial / (L * c) ^ N := by rw [inv_div]
  have hcN : c ^ ((17 : ℝ) / 6) / c ^ N ≤ c ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hc0]
    apply Real.rpow_le_rpow_of_exponent_le hc1
    rw [hN]; push_cast; linarith
  have hE : 0 ≤ Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) :=
    (Real.exp_pos _).le
  have hP : 0 ≤ c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 := by
    have : 0 < Real.log c := by linarith
    positivity
  calc C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
        Real.exp (-((2 / 3 * Real.arsinh 1) * c + (Real.pi * Aopt / xiStar) * c ^ ((1 : ℝ) / 3)))
      ≤ C * c ^ ((17 : ℝ) / 6) * (N.factorial / (L * c) ^ N) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp hE (by positivity)
    _ = C * (N.factorial / L ^ N) * (c ^ ((17 : ℝ) / 6) / c ^ N) := by
        rw [mul_pow]; field_simp
    _ ≤ C * (N.factorial / L ^ N) * c ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hcN (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm.int_main_gap_all_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_all_orders

/-- **`int:main`, five-term expansion of the integer optimum at fixed `(w,Q)`** (`integrality.tex` Theorem INT-3,
"in particular" clause, with `ctu:main`): for every `prob : FixedWeightProblem` there are `C₋, C₊ > 0` and `c₀` such that for
all `c ≥ c₀`, with `Δ_best^ℤ = c̃/12 + T_ℤ` (`constrainedDeltaBestInt prob c ∅`), the five terms are those of `ctu:main`
(`c₀* = c0StarOf g₁`, `d₂* = d2StarOf g₁ g₃`, `g₁ = g1OutWA`, `g₃ = g3OutWA` of `jetAmplitude_nullAmp prob`):
`c/Λ_V + A_opt c^{1/3} + c₀* + c₁^Langer c^{-1/3} + d₂* c^{-2/3} - C₋ c^{-1} ≤ Δ_best^ℤ(c)` and
`Δ_best^ℤ(c) ≤ c/Λ_V + A_opt c^{1/3} + c₀* + c₁^Langer c^{-1/3} + d₂* c^{-2/3} + C₊ c^{-1} log c`. -/
theorem int_main_five_term (prob : FixedWeightProblem) :
    let g1 := Mixtures.g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    let g3 := Mixtures.g3OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    ∃ Cm Cp c₀ : ℝ, 0 < Cm ∧ 0 < Cp ∧ ∀ c : ℝ, c₀ ≤ c →
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) - Cm * c ^ (-1 : ℝ) ≤
          constrainedDeltaBestInt prob c ∅ ∧
      constrainedDeltaBestInt prob c ∅ ≤
        c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c := by
  intro g1 g3
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hmain⟩ := UpperGWUncond.ctu_main_gw_uncond prob
  obtain ⟨C, c₂, hC, hc₂, hgap⟩ := int_main_gap_all_orders prob 1
  refine ⟨Cm + C, Cp, max c₁ c₂, by positivity, hCp, fun c hc => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2' : c₂ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hL, hU⟩ := hmain c hc1
  obtain ⟨hg0, hg1⟩ := hgap c hc2'
  have hneg : c ^ (-((1 : ℕ) : ℝ)) = c ^ (-1 : ℝ) := by norm_num
  rw [hneg] at hg1
  refine ⟨?_, ?_⟩
  · nlinarith only [hL, hg1, hg0]
  · linarith only [hU, hg0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm.int_main_five_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_five_term

end FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm
