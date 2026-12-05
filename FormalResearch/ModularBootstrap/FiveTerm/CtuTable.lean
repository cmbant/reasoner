module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTableTau

/-!
# `ctu:table` (Corollary ctu.6): the closed forms of the five families

Source: `CFT/modular_bootstrap/paper/constant_term_universality.tex`, `ctu:table` (closed forms), `ctu:piece4`, `ctu:g13`, `ctu:consts`.

With `ξ_* = xiStar`, `τ₁(μ) = (8/π) I₁(A_μ)`, `τ₃(μ) = -(24/π) I₁(A_μ) - (128/(3π)) I₃(A_μ)` (`ctu:tau`), the odd jets of
a `FixedWeightProblem` are `g₁ = 2w - 3 - 2/π + ∑ τ₁(μ_ℓ)`, `g₃ = (7/3)(2w-3) - 10/(9π) + ∑ τ₃(μ_ℓ)` (`ctu:g13`).
The `τ`-values for `μ = 1/2, 1, 2, 3` are proved in `CtuTableTau` (`ctu:piece4`); here the families are assembled
(`g1OutWA`, `g3OutWA` of `jetAmplitude_nullAmp prob`; `c₀^* = Mixtures.c0StarOf`, `γ₀ = GeneralWeight.gamma0WA`):

* Virasoro `(1, (1-q)²)`: `g₁ = 3 + 6/π - 16√2 ξ_*`, `g₃ = 7 - 18/π - (16√2/3) ξ_*`;
* `𝒩 = 1` NS `(1, (1-q^{1/2})²)`: `g₁ = 3 - 2/π - 8√2 ξ_*`, `g₃ = 7 - 106/(9π) - (8√2/3) ξ_*`,
  `c₀^* = (3-2/π)ξ_*/(4√2) - 2ξ_*²`, `γ₀ = (63π - 122 + 12√2 π ξ_*)/120`;
* `U(1)^k × Vir` `(k+1, (1-q)²)`: `g₁ = g₁(Vir) + 2k`, `g₃ = g₃(Vir) + 14k/3`, `c₀^* = c₀^*(Vir) + k ξ_*/(2√2)`,
  `γ₀ = γ₀(Vir) + 7πk/20`;
* `𝒲₃` `(2, (1-q)⁴(1-q²)²)`: `g₁ = 13 + 22/π + 32√3/9 - 64√2 ξ_*`, `g₃ = 91/3 - 130/π + 1184√3/81 - (64√2/3) ξ_*`;
* `𝒲₄` `(3, (1-q)⁶(1-q²)⁴(1-q³)²)`: `g₁`, `g₃` in terms of `√3` and the two arctangent constants `M₁/₄`, `M₃/₄`
  (the paper's `√15 arctan(√15/5)` and `√7 arctan(1/√7)`).

The decimal values of the table are quadrature evidence and are not part of this file.  Class: proved.
-/

@[expose] public section

open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.Crossing

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTable

/-- `τ₁(μ) = (8/π) I₁(μ)` (`ctu:tau`). -/
noncomputable def tau1 (μ : ℝ) : ℝ := 8 / π * I1Amp (Aexp μ)

/-- `τ₃(μ) = -(24/π) I₁(μ) - (128/(3π)) I₃(μ)` (`ctu:tau`). -/
noncomputable def tau3 (μ : ℝ) : ℝ := -(24 / π) * I1Amp (Aexp μ) - 128 / (3 * π) * I3Amp (Aexp μ)

lemma arsinh_one_eq : Real.arsinh 1 = π * xiStar := by
  unfold xiStar; field_simp

section tauValues

variable {ξ : ℝ}

lemma tau1_half : tau1 (1 / 2) = 2 - 4 * √2 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau1; rw [I1Amp_half, arsinh_one_eq]; field_simp; ring

lemma tau3_half : tau3 (1 / 2) = 14 / 3 - 16 / (3 * π) - 4 * √2 / 3 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau3; rw [I1Amp_half, I3Amp_half, arsinh_one_eq]; field_simp; ring

lemma tau1_one : tau1 1 = 2 + 4 / π - 8 * √2 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau1; rw [I1Amp_one', arsinh_one_eq]; field_simp; ring

lemma tau3_one : tau3 1 = 14 / 3 - 76 / (9 * π) - 8 * √2 / 3 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau3; rw [I1Amp_one', I3Amp_one', arsinh_one_eq]; field_simp; ring

lemma tau1_two : tau1 2 = 2 + 4 / π + 16 * √3 / 9 - 16 * √2 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau1; rw [I1Amp_two, arsinh_one_eq]; field_simp; ring

lemma tau3_two : tau3 2 = 14 / 3 - 428 / (9 * π) + 592 * √3 / 81 - 16 * √2 / 3 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau3; rw [I1Amp_two, I3Amp_two, arsinh_one_eq]; field_simp; ring

lemma tau1_three : tau1 3 = 2 + 4 / π + 8 * (M14 + M34) / π - 24 * √2 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau1; rw [I1Amp_three, arsinh_one_eq]; field_simp; ring

lemma tau3_three : tau3 3 = 14 / 3 - 36004 / (315 * π) + 968 * M14 / (45 * π) + 1544 * M34 / (21 * π) -
    8 * √2 * xiStar := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold tau3; rw [I1Amp_three, I3Amp_three, arsinh_one_eq]; field_simp; ring

end tauValues

/-! ### The jets of a fixed-weight problem (`ctu:g13`) -/

lemma g1_prob (prob : FixedWeightProblem) :
    g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob) =
      2 * (prob.w : ℝ) - 3 - 2 / π + ∑ l, tau1 (prob.μ l) := by
  rw [g1OutWA_eq prob.hw (jetAmplitude_nullAmp prob), I1Amp_nullAmp]
  unfold tau1
  rw [← Finset.mul_sum]
  ring

lemma g3_prob (prob : FixedWeightProblem) :
    g3OutWA prob.w prob.hw (jetAmplitude_nullAmp prob) =
      7 / 3 * (2 * (prob.w : ℝ) - 3) - 10 / (9 * π) + ∑ l, tau3 (prob.μ l) := by
  rw [g3OutWA_eq prob.hw (jetAmplitude_nullAmp prob), I1Amp_nullAmp, I3Amp_nullAmp]
  unfold tau3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ### The five families -/

/-- `U(1)^k × Vir`: `w = k + 1`, `Q = (1-q)²` (`c_vac = k + 1`). -/
def u1VirProblem (k : ℕ) : FixedWeightProblem where
  w := k + 1
  hw := by omega
  m := 2
  μ := ![1, 1]
  hμ := fun l => by fin_cases l <;> norm_num

/-- `𝒲₃`: `w = 2`, `Q = (1-q)⁴(1-q²)²`. -/
def w3Problem : FixedWeightProblem where
  w := 2
  hw := by norm_num
  m := 6
  μ := ![1, 1, 1, 1, 2, 2]
  hμ := fun l => by fin_cases l <;> norm_num

/-- `𝒲₄`: `w = 3`, `Q = (1-q)⁶(1-q²)⁴(1-q³)²`. -/
def w4Problem : FixedWeightProblem where
  w := 3
  hw := by norm_num
  m := 12
  μ := ![1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]
  hμ := fun l => by fin_cases l <;> norm_num

/-- The odd jets `g₁`, `g₃` of the paper (`ctu:g13`) and the constants `c₀^*`, `γ₀` (`ctu:consts`) of a problem. -/
noncomputable abbrev g1P (prob : FixedWeightProblem) : ℝ :=
  g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
noncomputable abbrev g3P (prob : FixedWeightProblem) : ℝ :=
  g3OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)

lemma c0StarOf_eq (prob : FixedWeightProblem) :
    Mixtures.c0StarOf prob.w prob.hw prob = alphaTip * g1P prob := rfl

/-- **Virasoro row** (`w = 1`, `Q = (1-q)²`): `g₁ = 3 + 6/π - 16√2 ξ_*`, `g₃ = 7 - 18/π - (16√2/3) ξ_*`. -/
theorem table_virasoro :
    g1P virasoroProblem = 3 + 6 / π - 16 * √2 * xiStar ∧
      g3P virasoroProblem = 7 - 18 / π - 16 * √2 / 3 * xiStar := by
  have hs : ∀ f : ℝ → ℝ, ∑ l, f (virasoroProblem.μ l) = f 1 + f 1 := fun f => by
    show ∑ l : Fin 2, f (![1, 1] l) = _
    simp [Fin.sum_univ_two]
  constructor
  · unfold g1P; rw [g1_prob, hs, tau1_one]; simp [virasoroProblem]; ring
  · unfold g3P; rw [g3_prob, hs, tau3_one]; simp [virasoroProblem]; ring

/-- **`𝒩 = 1` NS row** (`w = 1`, `Q = (1-q^{1/2})²`). -/
theorem table_ns :
    g1P n1SuperVirasoroProblem = 3 - 2 / π - 8 * √2 * xiStar ∧
      g3P n1SuperVirasoroProblem = 7 - 106 / (9 * π) - 8 * √2 / 3 * xiStar ∧
      Mixtures.c0StarOf n1SuperVirasoroProblem.w n1SuperVirasoroProblem.hw n1SuperVirasoroProblem =
        (3 - 2 / π) * xiStar / (4 * √2) - 2 * xiStar ^ 2 ∧
      gamma0Of (g1P n1SuperVirasoroProblem) (g3P n1SuperVirasoroProblem) =
        (63 * π - 122 + 12 * √2 * π * xiStar) / 120 := by
  have hs : ∀ f : ℝ → ℝ, ∑ l, f (n1SuperVirasoroProblem.μ l) = f (1 / 2) + f (1 / 2) := fun f => by
    show ∑ l : Fin 2, f (![1 / 2, 1 / 2] l) = _
    simp [Fin.sum_univ_two]
  have h1 : g1P n1SuperVirasoroProblem = 3 - 2 / π - 8 * √2 * xiStar := by
    unfold g1P; rw [g1_prob, hs, tau1_half]; simp [n1SuperVirasoroProblem]; ring
  have h3 : g3P n1SuperVirasoroProblem = 7 - 106 / (9 * π) - 8 * √2 / 3 * xiStar := by
    unfold g3P; rw [g3_prob, hs, tau3_half]; simp [n1SuperVirasoroProblem]; ring
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨h1, h3, ?_, ?_⟩
  · rw [c0StarOf_eq, h1]; unfold alphaTip; field_simp; ring
  · rw [h1, h3]; unfold gamma0Of; field_simp; ring

/-- **`U(1)^k × Vir` row** (`w = k+1`, `Q = (1-q)²`). -/
theorem table_u1vir (k : ℕ) :
    g1P (u1VirProblem k) = g1Vir + 2 * k ∧ g3P (u1VirProblem k) = g3Vir + 14 / 3 * k ∧
      Mixtures.c0StarOf (u1VirProblem k).w (u1VirProblem k).hw (u1VirProblem k) =
        c0Star + k * xiStar / (2 * √2) ∧
      gamma0Of (g1P (u1VirProblem k)) (g3P (u1VirProblem k)) = gamma0 + 7 * π * k / 20 := by
  have hs : ∀ f : ℝ → ℝ, ∑ l, f ((u1VirProblem k).μ l) = f 1 + f 1 := fun f => by
    show ∑ l : Fin 2, f (![1, 1] l) = _
    simp [Fin.sum_univ_two]
  have h1 : g1P (u1VirProblem k) = g1Vir + 2 * k := by
    unfold g1P; rw [g1_prob, hs, tau1_one]; simp [u1VirProblem, g1Vir]; ring
  have h3 : g3P (u1VirProblem k) = g3Vir + 14 / 3 * k := by
    unfold g3P; rw [g3_prob, hs, tau3_one]; simp [u1VirProblem, g3Vir]; ring
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨h1, h3, ?_, ?_⟩
  · rw [c0StarOf_eq, h1, c0Star_eq_alphaTip_mul_g1Vir]; unfold alphaTip; field_simp; ring
  · rw [h1, h3, gamma0_eq_gamma0Of]; unfold gamma0Of; ring

/-- **`𝒲₃` row** (`w = 2`, `Q = (1-q)⁴(1-q²)²`). -/
theorem table_w3 :
    g1P w3Problem = 13 + 22 / π + 32 * √3 / 9 - 64 * √2 * xiStar ∧
      g3P w3Problem = 91 / 3 - 130 / π + 1184 * √3 / 81 - 64 * √2 / 3 * xiStar := by
  have hs : ∀ f : ℝ → ℝ, ∑ l, f (w3Problem.μ l) = f 1 + f 1 + f 1 + f 1 + f 2 + f 2 := fun f => by
    show ∑ l : Fin 6, f (![1, 1, 1, 1, 2, 2] l) = _
    simp [Fin.sum_univ_succ]
    ring
  constructor
  · unfold g1P; rw [g1_prob, hs, tau1_one, tau1_two]; simp [w3Problem]; ring
  · unfold g3P; rw [g3_prob, hs, tau3_one, tau3_two]; simp [w3Problem]; ring

/-- **`𝒲₄` row** (`w = 3`, `Q = (1-q)⁶(1-q²)⁴(1-q³)²`); `M₁/₄ = (8/√15) arctan(√15/5)`,
`M₃/₄ = (8√7/7) arctan(1/√7)`. -/
theorem table_w4 :
    g1P w4Problem = 27 + 46 / π + 64 * √3 / 9 + 16 * (M14 + M34) / π - 160 * √2 * xiStar ∧
      g3P w4Problem = 63 - 148238 / (315 * π) + 2368 * √3 / 81 + 1936 * M14 / (45 * π) +
        3088 * M34 / (21 * π) - 160 * √2 / 3 * xiStar := by
  have hs : ∀ f : ℝ → ℝ, ∑ l, f (w4Problem.μ l) =
      6 * f 1 + 4 * f 2 + 2 * f 3 := fun f => by
    show ∑ l : Fin 12, f (![1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3] l) = _
    simp [Fin.sum_univ_succ]
    ring
  constructor
  · unfold g1P; rw [g1_prob, hs, tau1_one, tau1_two, tau1_three]; simp [w4Problem]; ring
  · unfold g3P; rw [g3_prob, hs, tau3_one, tau3_two, tau3_three]; simp [w4Problem]; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.table_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_virasoro

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.table_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_ns

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.table_u1vir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_u1vir

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.table_w3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_w3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.table_w4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_w4

end FormalResearch.ModularBootstrap.FiveTerm.CtuTable
