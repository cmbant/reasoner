module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Freg

/-!
# `ctu:tip-kernel` (3): the paper's σ-variable objects and the scaling `w = κ σ` (piece 6a)

`Fas`, `Gas`, `muBar`: `𝓕_as(S)`, `𝓖_as(S)`, `μ̄(σ)` of `ctu:tip-kernel` (3) (`κ = κ_comb`, `α = |a_1|`), and
`s0 Ψ λ c σ = Re Ψ(λσ)/(λ c)`.  `P0_kappa`, `P1_kappa`, `muBar_eq`: `P0(κS) = 𝓕_as(S)`, `P1(κS) = κ 𝓖_as(S)`,
`κ ρ(κσ) = μ̄(σ)` (`P0, P1, ρ` of `CtuT3Freg`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Scaling

open UpperA5WindowAiry FormalResearch.Special UpperDesign CtuT3Freg

/-- `s_0(σ) = Re Ψ(λσ) / (λ c̃)`. -/
noncomputable def s0 (Ψ : ℂ → ℂ) (lamv c σ : ℝ) : ℝ := (Ψ ((lamv * σ : ℝ) : ℂ)).re / (lamv * c)

/-- `𝓕_as(S)`. -/
noncomputable def Fas (S : ℝ) : ℝ :=
  -(S ^ (-(1 / 2) : ℝ) / (π * √kappaComb)) - (-airyZero 1) * S ^ (-(3 / 2) : ℝ) / (3 * π * (kappaComb * √kappaComb))

/-- `𝓖_as(S)`. -/
noncomputable def Gas (S : ℝ) : ℝ :=
  S ^ (1 / 2 : ℝ) / (π * √kappaComb) - (-airyZero 1) * S ^ (-(1 / 2) : ℝ) / (π * (kappaComb * √kappaComb))

/-- `μ̄(σ)`. -/
noncomputable def muBar (σ : ℝ) : ℝ :=
  1 / (2 * π * √kappaComb) * σ ^ (-(3 / 2) : ℝ) * (1 + (-airyZero 1) / (kappaComb * σ))

lemma kappa_rpow (κ : ℝ) (hκ : 0 < κ) : κ ^ (-(1 / 2) : ℝ) = (√κ)⁻¹ ∧ κ ^ (-(3 / 2) : ℝ) = (κ * √κ)⁻¹ ∧
    κ ^ (1 / 2 : ℝ) = √κ := by
  have h1 : κ ^ (1 / 2 : ℝ) = √κ := (Real.sqrt_eq_rpow κ).symm
  refine ⟨by rw [Real.rpow_neg hκ.le, h1], ?_, h1⟩
  have : κ ^ (3 / 2 : ℝ) = κ * √κ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hκ, Real.rpow_one, h1]
  rw [Real.rpow_neg hκ.le, this]

lemma P0_kappa {S : ℝ} (hS : 0 < S) : P0 (kappaComb * S) = Fas S := by
  have hκ := kappaComb_pos
  obtain ⟨e1, e2, -⟩ := kappa_rpow kappaComb hκ
  unfold P0 Fas
  rw [Real.mul_rpow hκ.le hS.le, Real.mul_rpow hκ.le hS.le, e1, e2]
  have hs : 0 < √kappaComb := Real.sqrt_pos.mpr hκ
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

lemma P1_kappa {S : ℝ} (hS : 0 < S) : P1 (kappaComb * S) = kappaComb * Gas S := by
  have hκ := kappaComb_pos
  obtain ⟨e1, e2, e3⟩ := kappa_rpow kappaComb hκ
  have hs : 0 < √kappaComb := Real.sqrt_pos.mpr hκ
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold P1 Gas
  rw [Real.sqrt_mul hκ.le, Real.sqrt_eq_rpow S, Real.mul_rpow hκ.le hS.le, e1]
  have hss : √kappaComb * √kappaComb = kappaComb := Real.mul_self_sqrt hκ.le
  field_simp
  rw [Real.sq_sqrt hκ.le]
  ring

lemma muBar_eq {σ : ℝ} (hσ : 0 < σ) : kappaComb * airyWindowDensity (kappaComb * σ) = muBar σ := by
  have hκ := kappaComb_pos
  obtain ⟨e1, e2, -⟩ := kappa_rpow kappaComb hκ
  have hs : 0 < √kappaComb := Real.sqrt_pos.mpr hκ
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hss : √kappaComb * √kappaComb = kappaComb := Real.mul_self_sqrt hκ.le
  have e5 : (kappaComb * σ) ^ (-(5 / 2) : ℝ) = (kappaComb * kappaComb * √kappaComb)⁻¹ * σ ^ (-(5 / 2) : ℝ) := by
    rw [Real.mul_rpow hκ.le hσ.le]
    congr 1
    have : kappaComb ^ (-(5 / 2) : ℝ) = (kappaComb ^ (5 / 2 : ℝ))⁻¹ := Real.rpow_neg hκ.le _
    rw [this, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hκ, (kappa_rpow kappaComb hκ).2.2]
    norm_num [sq]
  unfold airyWindowDensity muBar
  rw [Real.mul_rpow hκ.le hσ.le, e2, e5]
  have h35 : σ ^ (-(5 / 2) : ℝ) = σ ^ (-(3 / 2) : ℝ) * σ⁻¹ := by
    rw [show (-(5 / 2) : ℝ) = -(3 / 2) + (-1) by norm_num, Real.rpow_add hσ, Real.rpow_neg_one]
  rw [h35]
  field_simp

lemma muBar_eq_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : kappaComb * airyWindowDensity (kappaComb * σ) = muBar σ := by
  rcases hσ.eq_or_lt with h | h
  · subst h
    have h1 : (0 : ℝ) ^ (-(3 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have h2 : (0 : ℝ) ^ (-(5 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp [airyWindowDensity, muBar, h1, h2]
  · exact muBar_eq h

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Scaling
