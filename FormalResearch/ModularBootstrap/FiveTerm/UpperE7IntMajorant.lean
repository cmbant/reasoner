module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# FIVE-U package E7, part 47: the substitution step of the integral clause (E7.9c)

`integral_le_of_majorant`: if `g ≤ σ' (a₁/(1 + σm + σ) + a₂/√(1 + σm + σ))` on `[lo, X]` for a `C¹` increasing `σ ≥ -σm`, then
`∫_lo^X g ≤ a₁ log (1 + σm + σ X) + 2 a₂ √(1 + σm + σ X)` (fundamental theorem of calculus for
`a₁ log (1 + σm + σ) + 2 a₂ √(1 + σm + σ)`, i.e. the substitution `s = σ̂ x` against the envelope `(1 + |s|)^{-3/2}` of `E8` (i)
times the refined `Ξ` bound `A λ² (1 + |s|)^{1/2} + B c^{-5/3} (1 + |s|)`).  `inv_one_add_abs_le`,
`inv_sqrt_one_add_abs_le`: the elementary comparison `(1 + |s|)^{-1} ≤ (1 + σm) (1 + σm + s)^{-1}`.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- `1/(1 + |s|) ≤ (1 + σm)/(1 + σm + s)` for `s ≥ -σm`. -/
lemma inv_one_add_abs_le {σm s : ℝ} (hσm : 0 ≤ σm) (hs : -σm ≤ s) :
    1 / (1 + |s|) ≤ (1 + σm) / (1 + σm + s) := by
  have h1 : 0 < 1 + σm + s := by linarith
  rw [div_le_div_iff₀ (by positivity) h1]
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

/-- `1/√(1 + |s|) ≤ √(1 + σm)/√(1 + σm + s)` for `s ≥ -σm`. -/
lemma inv_sqrt_one_add_abs_le {σm s : ℝ} (hσm : 0 ≤ σm) (hs : -σm ≤ s) :
    1 / √(1 + |s|) ≤ √(1 + σm) / √(1 + σm + s) := by
  have h1 : 0 < 1 + σm + s := by linarith
  have h := inv_one_add_abs_le hσm hs
  have h2 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_div (by linarith), Real.sqrt_one] at h2

/-- **Substitution bound.** -/
theorem integral_le_of_majorant {lo X : ℝ} (hlo : lo ≤ X) {σ σ' g : ℝ → ℝ} {σm a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hσ : ∀ x ∈ Icc lo X, HasDerivAt σ (σ' x) x) (hσ'c : ContinuousOn σ' (Icc lo X))
    (hlow : ∀ x ∈ Icc lo X, -σm ≤ σ x)
    (hg : IntervalIntegrable g volume lo X)
    (hmaj : ∀ x ∈ Icc lo X, g x ≤ σ' x * (a₁ / (1 + σm + σ x) + a₂ / √(1 + σm + σ x))) :
    ∫ x in lo..X, g x ≤ a₁ * Real.log (1 + σm + σ X) + 2 * a₂ * √(1 + σm + σ X) := by
  have hpos : ∀ x ∈ Icc lo X, 0 < 1 + σm + σ x := fun x hx => by linarith [hlow x hx]
  set F : ℝ → ℝ := fun x => a₁ * Real.log (1 + σm + σ x) + 2 * a₂ * √(1 + σm + σ x) with hF
  set f' : ℝ → ℝ := fun x => σ' x * (a₁ / (1 + σm + σ x) + a₂ / √(1 + σm + σ x)) with hf'
  have hderiv : ∀ x ∈ Set.uIcc lo X, HasDerivAt F (f' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hlo] at hx
    have hu : HasDerivAt (fun y => 1 + σm + σ y) (σ' x) x := ((hσ x hx).const_add (1 + σm))
    have hne : 1 + σm + σ x ≠ 0 := (hpos x hx).ne'
    have h1 := (hu.log hne).const_mul a₁
    have h2 := (hu.sqrt hne).const_mul (2 * a₂)
    refine (h1.add h2).congr_deriv ?_
    have hs : 0 < √(1 + σm + σ x) := Real.sqrt_pos.2 (hpos x hx)
    have hs2 := Real.sq_sqrt (hpos x hx).le
    simp only [hf']
    field_simp
  have hσc : ContinuousOn σ (Icc lo X) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hcont : ContinuousOn f' (Icc lo X) := by
    refine hσ'c.mul (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.div (continuousOn_const.add hσc) fun x hx => (hpos x hx).ne'
    · exact continuousOn_const.div (continuousOn_const.add hσc).sqrt fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne'
  have hint : IntervalIntegrable f' volume lo X := hcont.intervalIntegrable_of_Icc hlo
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hle : ∫ x in lo..X, g x ≤ ∫ x in lo..X, f' x :=
    intervalIntegral.integral_mono_on hlo hg hint hmaj
  rw [hftc] at hle
  refine hle.trans ?_
  have hl1 : 1 ≤ 1 + σm + σ lo := by linarith [hlow lo ⟨le_rfl, hlo⟩]
  have h1 : 0 ≤ Real.log (1 + σm + σ lo) := Real.log_nonneg hl1
  have h2 : 0 ≤ √(1 + σm + σ lo) := Real.sqrt_nonneg _
  simp only [hF]
  nlinarith [mul_nonneg ha₁ h1, mul_nonneg ha₂ h2]

/-- The pointwise product bound: `W ≤ Cg t^{-3/2}`, `D ≤ A t^{1/2} + B t` give `W D ≤ Cg A / t + Cg B / √t`. -/
lemma env_mul_le {t Wv Dv Cg A B : ℝ} (ht : 0 < t) (_hW : 0 ≤ Wv) (hWb : Wv ≤ Cg * t ^ (-(3 / 2) : ℝ))
    (hD : Dv ≤ A * t ^ (1 / 2 : ℝ) + B * t) (hD0 : 0 ≤ Dv) (hCg : 0 ≤ Cg) :
    Wv * Dv ≤ Cg * A / t + Cg * B / √t := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs2 := Real.sq_sqrt ht.le
  have e1 : t ^ (1 / 2 : ℝ) = √t := (Real.sqrt_eq_rpow t).symm
  have e2 : t ^ (-(3 / 2) : ℝ) = 1 / (t * √t) := by
    rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one, e1]
    simp
  rw [e1] at hD
  rw [e2] at hWb
  have hmul : Wv * Dv ≤ Cg * (1 / (t * √t)) * (A * √t + B * t) :=
    mul_le_mul hWb hD hD0 (by positivity)
  refine hmul.trans (le_of_eq ?_)
  field_simp

/-- **The integral clause from the envelopes** (abstract): `W ≥ 0`, `W ≤ Cg (1 + |σ|)^{-3/2}`, `0 ≤ D ≤ A (1 + |σ|)^{1/2} + B (1 + |σ|)`,
`σ' ≥ 0`, `σ ≥ -σm` give `∫ W D σ' ≤ Cg A (1 + σm) log (1 + σm + σ X) + 2 Cg B √(1 + σm) √(1 + σm + σ X)`. -/
theorem integral_clause_abstract {lo X : ℝ} (hlo : lo ≤ X) {σ σ' Wf Df : ℝ → ℝ} {σm Cg A B : ℝ}
    (hσm : 0 ≤ σm) (hCg : 0 ≤ Cg) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ x ∈ Icc lo X, HasDerivAt σ (σ' x) x) (hσ'c : ContinuousOn σ' (Icc lo X))
    (hσ'0 : ∀ x ∈ Icc lo X, 0 ≤ σ' x) (hlow : ∀ x ∈ Icc lo X, -σm ≤ σ x)
    (hW0 : ∀ x ∈ Icc lo X, 0 ≤ Wf x) (hWb : ∀ x ∈ Icc lo X, Wf x ≤ Cg * (1 + |σ x|) ^ (-(3 / 2) : ℝ))
    (hD0 : ∀ x ∈ Icc lo X, 0 ≤ Df x)
    (hDb : ∀ x ∈ Icc lo X, Df x ≤ A * (1 + |σ x|) ^ (1 / 2 : ℝ) + B * (1 + |σ x|))
    (hg : IntervalIntegrable (fun x => Wf x * Df x * σ' x) volume lo X) :
    ∫ x in lo..X, Wf x * Df x * σ' x ≤
      Cg * A * (1 + σm) * Real.log (1 + σm + σ X) + 2 * (Cg * B * √(1 + σm)) * √(1 + σm + σ X) := by
  refine integral_le_of_majorant hlo (σ := σ) (σ' := σ') (σm := σm)
    (a₁ := Cg * A * (1 + σm)) (a₂ := Cg * B * √(1 + σm)) (by positivity) (by positivity) hσ hσ'c hlow hg ?_
  intro x hx
  have ht : 0 < 1 + |σ x| := by positivity
  have h1 := env_mul_le ht (hW0 x hx) (hWb x hx) (hDb x hx) (hD0 x hx) hCg
  have hinv := inv_one_add_abs_le hσm (hlow x hx)
  have hinv2 := inv_sqrt_one_add_abs_le hσm (hlow x hx)
  have hu : 0 < 1 + σm + σ x := by linarith [hlow x hx]
  have e1 : Cg * A / (1 + |σ x|) ≤ Cg * A * (1 + σm) / (1 + σm + σ x) := by
    calc Cg * A / (1 + |σ x|) = Cg * A * (1 / (1 + |σ x|)) := by ring
      _ ≤ Cg * A * ((1 + σm) / (1 + σm + σ x)) := mul_le_mul_of_nonneg_left hinv (mul_nonneg hCg hA)
      _ = _ := by ring
  have e2 : Cg * B / √(1 + |σ x|) ≤ Cg * B * √(1 + σm) / √(1 + σm + σ x) := by
    calc Cg * B / √(1 + |σ x|) = Cg * B * (1 / √(1 + |σ x|)) := by ring
      _ ≤ Cg * B * (√(1 + σm) / √(1 + σm + σ x)) := mul_le_mul_of_nonneg_left hinv2 (mul_nonneg hCg hB)
      _ = _ := by ring
  have h2 : Wf x * Df x ≤ Cg * A * (1 + σm) / (1 + σm + σ x) + Cg * B * √(1 + σm) / √(1 + σm + σ x) :=
    h1.trans (add_le_add e1 e2)
  calc Wf x * Df x * σ' x = σ' x * (Wf x * Df x) := by ring
    _ ≤ σ' x * (Cg * A * (1 + σm) / (1 + σm + σ x) + Cg * B * √(1 + σm) / √(1 + σm + σ x)) :=
        mul_le_mul_of_nonneg_left h2 (hσ'0 x hx)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_clause_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_clause_abstract

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
