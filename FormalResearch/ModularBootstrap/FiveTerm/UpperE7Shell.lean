module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# FIVE-U package E7, part 1: the single-function reduction of `E7` (Lemma C13 (1), `cts:sh-langer`)

`E7` asks for two functions `E_sm` (`C^1`) and `Ξ` (continuous) with `E_win = E_sm + Ξ`.  Only the sum enters the identity,
and the other clauses are bounds on `E_win` and on its variation from `E_win(ξ_*)`; so the pair can be taken as
`E_sm := E_win(ξ_*)` (a constant) and `Ξ := E_win - E_win(ξ_*)`.  This module proves that reduction
(`e7Body_of_log_ratio`): `E7` at a point `(P, c, d, r_*)` follows from **one continuous function `E`** with

* the identity `h_0 e^{c'L} = pref · Re W · F_even^exact · exp(tip + E)` on the window (this is the content of `E7.2`-`E7.5`),
* `|E(ξ_*)| ≤ C/c'`,
* the pointwise bound `|E| ≤ C(c'^{-1} + λ (1+|σ̂|)^{-1/2})`,
* `∫ |W| |E - E(ξ_*)| σ̂' dx ≤ C c'^{-4/3} log c'` (with interval integrability).

`E7Body` is the body of `E7` after the shell `UniformEstBuf` (second constant; `e7_iff`).  Class: proved (pure reduction; no analysis).
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-- The window identity of `E7` with `E_win` replaced by a function `E` (the right-hand side minus the `exp (E_win)` factor
is `Pref`). -/
noncomputable def prefE7 (P : UpperParams) (c d x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
      Fexact P.toCutoffParams c x

/-- The tip exponent `-(|a_1| λ/κ) ∂_y 𝒦(x, ξ_*)`. -/
noncomputable def tipE7 (c x : ℝ) : ℝ :=
  -(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)

/-- **The body of `E7`, abstract in the five weight-dependent objects** (`FIVE-W` U9): the profile `u`, the window product `W`
(a real-argument section `s ↦ W_D^tip(s)`), the exact outer factor `F`, the chart `σ` and the split point `xs`.  `E7Body` and the
general-weight body `E7BodyOf D` (`UpperE7Of`) are the instances `(uProf, Wtip, Fexact, sigmaHat, xsplit)` and
`(uProfOf D, WtipOf D, FexactOf D, sigmaHatOf D, xsplitOf D)`. -/
def E7BodyG (rs C c : ℝ) (u : ℝ → ℝ) (W : ℝ → ℂ) (F σ : ℝ → ℝ) (xs : ℝ) : Prop :=
  ∃ Esm Xi : ℝ → ℝ, ContDiff ℝ 1 Esm ∧ Continuous Xi ∧
    IntervalIntegrable (fun x => ‖W (-(kappaComb * σ x))‖ * |Xi x - Xi xiStar| * deriv σ x) volume (xiStar - rs) xs ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xs →
      u x * Real.exp (c * Lfun x) =
        (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
          kappaComb * (W (-(kappaComb * σ x))).re * F x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) +
            (Esm x + Xi x))) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xs →
        |Esm x| + |deriv Esm x| ≤ C / c ∧
        |Xi x| ≤ C * (lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ) + c⁻¹) ∧
        |Esm x + Xi x| ≤ C * (c⁻¹ + lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ))) ∧
    |Xi xiStar| ≤ C / c ∧
    ∫ x in (xiStar - rs)..xs, ‖W (-(kappaComb * σ x))‖ * |Xi x - Xi xiStar| * deriv σ x ≤
      C * c ^ (-(4 / 3) : ℝ) * Real.log c

/-- The body of `E7` after the shell: the statement `S r_* C P c d`. -/
def E7Body (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  ∃ Esm Xi : ℝ → ℝ, ContDiff ℝ 1 Esm ∧ Continuous Xi ∧
    IntervalIntegrable (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
      deriv (sigmaHat P0 c) x) volume (xiStar - rs) (xsplit P0 c) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
      uProf P c d x * Real.exp (c * Lfun x) =
        (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
          kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)).re * Fexact P0 c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) +
            (Esm x + Xi x))) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
        |Esm x| + |deriv Esm x| ≤ C / c ∧
        |Xi x| ≤ C * (lam c * (1 + |sigmaHat P0 c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) ∧
        |Esm x + Xi x| ≤ C * (c⁻¹ + lam c * (1 + |sigmaHat P0 c x|) ^ (-(1 / 2) : ℝ))) ∧
    |Xi xiStar| ≤ C / c ∧
    ∫ x in (xiStar - rs)..(xsplit P0 c),
        ‖Wtip P c d ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv (sigmaHat P0 c) x ≤
      C * c ^ (-(4 / 3) : ℝ) * Real.log c

/-- `E7Body` is the instance `(uProf, Wtip, Fexact, sigmaHat, xsplit)` of `E7BodyG` (definitional). -/
theorem e7Body_iff_G (rs C : ℝ) (P : UpperParams) (c d : ℝ) :
    E7Body rs C P c d ↔ E7BodyG rs C c (uProf P c d) (fun s => Wtip P c d (s : ℂ)) (Fexact P.toCutoffParams c)
      (sigmaHat P.toCutoffParams c) (xsplit P.toCutoffParams c) := Iff.rfl

/-- `E7` is `UniformEstBuf` of `E7Body` with the second constant (definitional). -/
theorem e7_iff : E7 ↔ UniformEstBuf (fun rs _C C P c d => E7Body rs C P c d) := Iff.rfl

/-- **Single-function reduction of `E7`, abstract form** (`FIVE-W` U9).  Given a continuous `E` with the identity on the window
(`u e^{cL} = pref(W, F) · exp(tip + E)`) and the three bounds (constant `C₁`), `E7BodyG` holds with `C = 2 C₁` (any `C ≥ 2 C₁`),
for `c > 1`.  Instances: `e7Body_of_log_ratio` (Virasoro) and `e7BodyOf_of_log_ratio` (`UpperE7Of`). -/
theorem e7BodyG_of_log_ratio {rs C C₁ c : ℝ} {u : ℝ → ℝ} {W : ℝ → ℂ} {F σ : ℝ → ℝ} {xs : ℝ} (hc : 1 < c)
    (hC₁ : 0 ≤ C₁) (hC : 2 * C₁ ≤ C) (E : ℝ → ℝ) (hE : Continuous E)
    (hid : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xs →
      u x * Real.exp (c * Lfun x) =
        (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
          kappaComb * (W (-(kappaComb * σ x))).re * F x * Real.exp (tipE7 c x + E x))
    (hb1 : |E xiStar| ≤ C₁ / c)
    (hb2 : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xs →
      |E x| ≤ C₁ * (c⁻¹ + lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ)))
    (hint : IntervalIntegrable (fun x => ‖W (-(kappaComb * σ x))‖ * |E x - E xiStar| * deriv σ x) volume
      (xiStar - rs) xs)
    (hb3 : ∫ x in (xiStar - rs)..xs, ‖W (-(kappaComb * σ x))‖ * |E x - E xiStar| * deriv σ x ≤
      C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c) :
    E7BodyG rs C c u W F σ xs := by
  have hc0 : 0 < c := by linarith
  have hk := kTip_pos
  have hlam : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc.le
  have hcr : 0 ≤ c⁻¹ := by positivity
  have hC0 : 0 ≤ C := by linarith
  refine ⟨fun _ => E xiStar, fun x => E x - E xiStar, contDiff_const, hE.sub continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_self, sub_zero] using hint
  · intro x hx1 hx2
    have := hid x hx1 hx2
    rw [this]
    rw [show ∀ (A B : ℝ), A * Real.exp (B + E x) = A * Real.exp (B + (E xiStar + (E x - E xiStar))) by
      intro A B; congr 3; ring]
    unfold tipE7
    rfl
  · intro x hx1 hx2
    have h2 := hb2 x hx1 hx2
    have hw : 0 ≤ lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ) :=
      mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)
    have hb1' : |E xiStar| ≤ C₁ * c⁻¹ := by rw [← div_eq_mul_inv]; exact hb1
    refine ⟨?_, ?_, ?_⟩
    · simp only [deriv_const', abs_zero, add_zero]
      calc |E xiStar| ≤ C₁ / c := hb1
        _ ≤ C / c := by gcongr; linarith
    · calc |E x - E xiStar| ≤ |E x| + |E xiStar| := abs_sub _ _
        _ ≤ C₁ * (c⁻¹ + lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ)) + C₁ * c⁻¹ := add_le_add h2 hb1'
        _ ≤ C * (lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
          nlinarith only [mul_nonneg hC₁ hw, mul_nonneg hC₁ hcr, mul_nonneg (sub_nonneg.2 hC) hw,
            mul_nonneg (sub_nonneg.2 hC) hcr, hC₁]
    · have : E xiStar + (E x - E xiStar) = E x := by ring
      simp only [this]
      calc |E x| ≤ _ := h2
        _ ≤ C * (c⁻¹ + lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ)) := by
          nlinarith only [mul_nonneg hC₁ hw, mul_nonneg hC₁ hcr, mul_nonneg (sub_nonneg.2 hC) hw,
            mul_nonneg (sub_nonneg.2 hC) hcr, hC₁]
  · simp only [sub_self, abs_zero]
    positivity
  · simp only [sub_self, sub_zero]
    refine hb3.trans ?_
    have h43 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) hlog
    nlinarith only [mul_nonneg (sub_nonneg.2 (show C₁ ≤ C by linarith)) h43]

/-- **Single-function reduction of `E7`.**  Given a continuous `E` with the identity on the window and the three bounds
(constant `C₁`), `E7Body` holds with `C = 2 C₁` (any `C ≥ 2 C₁`), for `c > 1`. -/
theorem e7Body_of_log_ratio {rs C C₁ : ℝ} {P : UpperParams} {c d : ℝ} (hc : 1 < c) (hC₁ : 0 ≤ C₁) (hC : 2 * C₁ ≤ C)
    (E : ℝ → ℝ) (hE : Continuous E)
    (hid : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
      uProf P c d x * Real.exp (c * Lfun x) = prefE7 P c d x * Real.exp (tipE7 c x + E x))
    (hb1 : |E xiStar| ≤ C₁ / c)
    (hb2 : ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P.toCutoffParams c →
      |E x| ≤ C₁ * (c⁻¹ + lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)))
    (hint : IntervalIntegrable (fun x =>
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |E x - E xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x) volume (xiStar - rs) (xsplit P.toCutoffParams c))
    (hb3 : ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |E x - E xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x ≤ C₁ * c ^ (-(4 / 3) : ℝ) * Real.log c) :
    E7Body rs C P c d :=
  (e7Body_iff_G rs C P c d).2 <| e7BodyG_of_log_ratio (u := uProf P c d) (W := fun s => Wtip P c d (s : ℂ))
    (F := Fexact P.toCutoffParams c) (σ := sigmaHat P.toCutoffParams c) hc hC₁ hC E hE hid hb1 hb2 hint hb3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7BodyG_of_log_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7BodyG_of_log_ratio

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Body_of_log_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Body_of_log_ratio

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
