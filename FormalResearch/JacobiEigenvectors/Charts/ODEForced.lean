module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.ODEFlow

/-!
# Paper J, charts: forced second-order linear ODEs (existence and Grönwall bound)

Shared helper for the `h`-expansion of the Weber propagators (`ODEFlowParam.lean`).  For `q, f : ℝ → ℝ`
continuous, `ForcedODE q f y y'` is the system `y' = y'`, `(y')' = q y + f` on `ℝ`.

* `exists_forced`: variation of constants, `y(s) = r(s) ∫₀ˢ p f - p(s) ∫₀ˢ r f` with `(p, r)` the columns of
  `odeFund q`; the solution with `y(0) = y'(0) = 0`.
* `ode_bound`: a priori bound `|y|, |y'| ≤ gronwallBound d (1 + Q) F S` on `|s| ≤ S` from
  `|q| ≤ Q`, `|f| ≤ F`, `|y(0)|, |y'(0)| ≤ d` (Mathlib's Grönwall, forward in time, and the reflection `s ↦ -s`).
-/

@[expose] public section

noncomputable section

open Set

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

/-- `y'' = q y + f` as a first-order pair. -/
def ForcedODE (q f y y' : ℝ → ℝ) : Prop :=
  ∀ s, HasDerivAt y (y' s) s ∧ HasDerivAt y' (q s * y s + f s) s

lemma ForcedODE.continuous {q f y y' : ℝ → ℝ} (h : ForcedODE q f y y') : Continuous y :=
  continuous_iff_continuousAt.2 fun s => (h s).1.continuousAt

lemma ForcedODE.continuous' {q f y y' : ℝ → ℝ} (h : ForcedODE q f y y') : Continuous y' :=
  continuous_iff_continuousAt.2 fun s => (h s).2.continuousAt

/-- Variation of constants: the solution of `y'' = q y + f` with zero data at `0`. -/
theorem exists_forced {q f : ℝ → ℝ} (hq : Continuous q) (hf : Continuous f) :
    ∃ y y' : ℝ → ℝ, y 0 = 0 ∧ y' 0 = 0 ∧ ForcedODE q f y y' := by
  set X := odeFund q hq 0 with hX
  have d0 := fun s => odeFund_hasDerivAt q hq 0 0 s
  have d1 := fun s => odeFund_hasDerivAt q hq 0 1 s
  have hdet : ∀ s, X s 0 0 * X s 1 1 - X s 0 1 * X s 1 0 = 1 := fun s => by
    have := odeFund_det q hq 0 s
    rwa [Matrix.det_fin_two] at this
  have cp : Continuous fun s => X s 0 0 := continuous_iff_continuousAt.2 fun s => (d0 s).1.continuousAt
  have cr : Continuous fun s => X s 0 1 := continuous_iff_continuousAt.2 fun s => (d1 s).1.continuousAt
  set A : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, X τ 0 0 * f τ with hA
  set B : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, X τ 0 1 * f τ with hB
  have hAd : ∀ s, HasDerivAt A (X s 0 0 * f s) s := fun s =>
    ((cp.mul hf).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hBd : ∀ s, HasDerivAt B (X s 0 1 * f s) s := fun s =>
    ((cr.mul hf).integral_hasStrictDerivAt 0 s).hasDerivAt
  refine ⟨fun s => X s 0 1 * A s - X s 0 0 * B s, fun s => X s 1 1 * A s - X s 1 0 * B s,
    by simp [hA, hB], by simp [hA, hB], fun s => ⟨?_, ?_⟩⟩
  · have := ((d1 s).1.mul (hAd s)).sub ((d0 s).1.mul (hBd s))
    refine this.congr_deriv ?_
    ring
  · have h1 := ((d1 s).2.mul (hAd s)).sub ((d0 s).2.mul (hBd s))
    have h2 : HasDerivAt (fun t => X t 1 1 * A t - X t 1 0 * B t)
        (q s * X s 0 1 * A s + X s 1 1 * (X s 0 0 * f s) - (q s * X s 0 0 * B s + X s 1 0 * (X s 0 1 * f s))) s :=
      h1
    refine h2.congr_deriv ?_
    have := hdet s
    linear_combination (f s) * this

lemma gronwallBound_zero_mul (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- Forward Grönwall bound for a forced pair on `[0, S]`. -/
theorem ode_bound_fwd {q f y y' : ℝ → ℝ} (hy : ForcedODE q f y y') {Q F S d : ℝ}
    (hQ : ∀ s ∈ Icc 0 S, |q s| ≤ Q) (hF : ∀ s ∈ Icc 0 S, |f s| ≤ F)
    (h0 : |y 0| ≤ d) (h0' : |y' 0| ≤ d) (hQ0 : 0 ≤ Q) (hF0 : 0 ≤ F) (hd0 : 0 ≤ d) :
    ∀ s ∈ Icc 0 S, |y s| ≤ gronwallBound d (1 + Q) F S ∧ |y' s| ≤ gronwallBound d (1 + Q) F S := by
  intro s hs
  let g : ℝ → ℝ × ℝ := fun t => (y t, y' t)
  let g' : ℝ → ℝ × ℝ := fun t => (y' t, q t * y t + f t)
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t => ((hy t).1).prodMk (hy t).2
  have hnorm : ∀ x ∈ Ico 0 S, ‖g' x‖ ≤ (1 + Q) * ‖g x‖ + F := by
    intro x hx
    have hx' : x ∈ Icc 0 S := Ico_subset_Icc_self hx
    have hqx := hQ x hx'
    have hfx := hF x hx'
    have e1 : |y x| ≤ ‖g x‖ := by
      simp only [g, Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    have e2 : |y' x| ≤ ‖g x‖ := by
      simp only [g, Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
    have hm : 0 ≤ ‖g x‖ := norm_nonneg _
    have e0 : ‖g' x‖ = max |y' x| |q x * y x + f x| := by
      simp only [g', Prod.norm_def, Real.norm_eq_abs]
    rw [e0]
    refine max_le ?_ ?_
    · nlinarith only [e2, hm, hQ0, hF0]
    · calc |q x * y x + f x| ≤ |q x * y x| + |f x| := abs_add_le _ _
        _ = |q x| * |y x| + |f x| := by rw [abs_mul]
        _ ≤ Q * ‖g x‖ + F := by
            have := mul_le_mul hqx e1 (abs_nonneg _) hQ0
            linarith only [this, hfx]
        _ ≤ (1 + Q) * ‖g x‖ + F := by nlinarith only [hm]
  have hcont : ContinuousOn g (Icc 0 S) :=
    (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt).continuousOn
  have h0n : ‖g 0‖ ≤ d := by
    simp only [g, Prod.norm_def, Real.norm_eq_abs]; exact max_le h0 h0'
  have := norm_le_gronwallBound_of_norm_deriv_right_le hcont (fun x _ => (hg x).hasDerivWithinAt)
    h0n hnorm s hs
  have hmono := gronwallBound_mono hd0 hF0 (by linarith : 0 ≤ 1 + Q) (show s - 0 ≤ S by linarith [hs.2])
  have e1 : |y s| ≤ ‖g s‖ := by simp only [g, Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have e2 : |y' s| ≤ ‖g s‖ := by simp only [g, Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  exact ⟨e1.trans (this.trans hmono), e2.trans (this.trans hmono)⟩

/-- The reflection `s ↦ -s` of a forced pair is a forced pair. -/
lemma ForcedODE.reflect {q f y y' : ℝ → ℝ} (hy : ForcedODE q f y y') :
    ForcedODE (fun t => q (-t)) (fun t => f (-t)) (fun t => y (-t)) (fun t => -y' (-t)) := by
  intro t
  have h1 := (hy (-t)).1.comp t (hasDerivAt_neg t)
  have h2 := ((hy (-t)).2.comp t (hasDerivAt_neg t)).neg
  refine ⟨h1.congr_deriv (by ring), ?_⟩
  refine h2.congr_deriv ?_
  simp

/-- **A priori bound** for a forced pair on `|s| ≤ S` (both time directions). -/
theorem ode_bound {q f y y' : ℝ → ℝ} (hy : ForcedODE q f y y') {Q F S d : ℝ}
    (hQ : ∀ s, |s| ≤ S → |q s| ≤ Q) (hF : ∀ s, |s| ≤ S → |f s| ≤ F)
    (h0 : |y 0| ≤ d) (h0' : |y' 0| ≤ d) (hQ0 : 0 ≤ Q) (hF0 : 0 ≤ F) (hd0 : 0 ≤ d) :
    ∀ s, |s| ≤ S → |y s| ≤ gronwallBound d (1 + Q) F S ∧ |y' s| ≤ gronwallBound d (1 + Q) F S := by
  intro s hs
  rcases le_total 0 s with hs0 | hs0
  · refine ode_bound_fwd hy (fun t ht => hQ t ?_) (fun t ht => hF t ?_) h0 h0' hQ0 hF0 hd0 s
      ⟨hs0, by rwa [abs_of_nonneg hs0] at hs⟩
    · rw [abs_of_nonneg ht.1]; exact ht.2
    · rw [abs_of_nonneg ht.1]; exact ht.2
  · have hr := hy.reflect
    have hS : -s ∈ Icc 0 S := ⟨by linarith, by rwa [abs_of_nonpos hs0] at hs⟩
    have := ode_bound_fwd hr (fun t ht => hQ (-t) ?_) (fun t ht => hF (-t) ?_) (by simpa using h0)
      (by simpa using h0') hQ0 hF0 hd0 (-s) hS
    · simpa using this
    · rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2
    · rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2

end FormalResearch.JacobiEigenvectors.Charts
