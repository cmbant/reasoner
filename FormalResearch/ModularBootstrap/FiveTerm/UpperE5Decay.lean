module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.Upper.Membership.Vacuum
public import FormalResearch.ModularBootstrap.Upper.Membership.HankelTransform
public import FormalResearch.ModularBootstrap.Upper.Membership.DecayIntegrability

/-!
# FIVE-U package E5, the deterministic assembly of the decay and continuity clauses (Lemma C11 (3))

Fix `P, c, d`.  Suppose `u = Re h_0` is continuous on `[0, ∞)` and that, for `x ≥ X`, `|u(x)|` and
`|ĥ_0(c' x²/3)|` are at most `A e^{-c'L(x) - 2πx}`, `B e^{-c'L(x) - 2πx}` (with `L(x) = 2πx/3`, so the exponent is
`-r x`, `r = 2π c'/3 + 2π`).  Then the whole statement of `E5` (apart from the strip continuation) holds with
`C = A' + B'`, where the constants absorb the compact range `[0, X]` by continuity:

* `u` is bounded on `[0, X]`; the decay `DecayBound` of `h = envProfile c' h_0` gives an integrable radial lift
  (`radialLift_integrable_of_decay`), hence `ĥ_0 = 𝓗_w h` is continuous (`continuousOn_hankelTransform`), hence bounded on
  `[0, X]` (after `t = c' x²/3`);
* `DecayBound c' C` is weaker than `|·| ≤ C e^{-c'L - 2πx}` since `e^{-2πx} ≤ e^{-πx}`.

Class: proved.
-/

@[expose] public section

open Real Filter Topology Set Complex MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE5

local notation "xO" => FormalResearch.ModularBootstrap.Upper.Membership.xOf

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- A function continuous on `[0, X]` and bounded by `A e^{-r x}` for `x ≥ X` is bounded by `C e^{-r x}` on `[0, ∞)`. -/
lemma exp_bound_of_continuousOn {f : ℝ → ℝ} {r X A : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Icc 0 X)) (hA : ∀ x : ℝ, X ≤ x → |f x| ≤ A * Real.exp (-(r * x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-(r * x)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn hf
  refine ⟨max (max A 0) (max M 0 * Real.exp (r * X)), le_trans (le_max_right _ _) (le_max_left _ _), fun x hx => ?_⟩
  rcases le_total X x with hxX | hxX
  · calc |f x| ≤ A * Real.exp (-(r * x)) := hA x hxX
      _ ≤ max (max A 0) (max M 0 * Real.exp (r * X)) * Real.exp (-(r * x)) :=
        mul_le_mul_of_nonneg_right ((le_max_left A 0).trans (le_max_left _ _)) (Real.exp_pos _).le
  · have h1 : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x ⟨hx, hxX⟩
    have h2 : Real.exp (r * X) * Real.exp (-(r * x)) ≥ 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith only [hr, hxX])
    calc |f x| ≤ M := h1
      _ ≤ max M 0 * (Real.exp (r * X) * Real.exp (-(r * x))) := by
        have := le_max_left M 0
        nlinarith only [this, h2, le_max_right M 0]
      _ = max M 0 * Real.exp (r * X) * Real.exp (-(r * x)) := by ring
      _ ≤ max (max A 0) (max M 0 * Real.exp (r * X)) * Real.exp (-(r * x)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The exponent `-(c' L(x)) - 2πx` is `-(r x)` with `r = 2π c'/3 + 2π`. -/
lemma exponent_eq (c x : ℝ) : -(c * Lfun x) - 2 * π * x = -((2 * π * c / 3 + 2 * π) * x) := by
  unfold Lfun; ring

/-- **Generic deterministic assembly** of the decay, continuity, and `DecayBound` clauses of `E5`
at arbitrary weight `w ≥ 1` and comb `h0 : ℂ → ℂ` (`cts:upper-design` (3), `ctu:upper-transfer`). -/
theorem e5_clauses_gen {w : ℕ} (hw : 1 ≤ w) (h0 : ℂ → ℂ) {c X A B : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn (envProfile c h0) (Ici 0))
    (hu : ∀ x : ℝ, X ≤ x → |(h0 (x : ℂ)).re| ≤ A * Real.exp (-(c * Lfun x) - 2 * π * x))
    (hh : ∀ x : ℝ, X ≤ x → |hankelTransform w (envProfile c h0) (c * x ^ 2 / 3)| ≤ B * Real.exp (-(c * Lfun x) - 2 * π * x)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : ℝ, 0 ≤ x → |(h0 (x : ℂ)).re| + |hankelTransform w (envProfile c h0) (c * x ^ 2 / 3)| ≤
          C * Real.exp (-(c * Lfun x) - 2 * π * x)) ∧
      ContinuousOn (envProfile c h0) (Ici 0) ∧
      ContinuousOn (hankelTransform w (envProfile c h0)) (Ici 0) ∧
      DecayBound c C (envProfile c h0) ∧
      DecayBound c C (hankelTransform w (envProfile c h0)) := by
  set r : ℝ := 2 * π * c / 3 + 2 * π with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hexp : ∀ x : ℝ, -(c * Lfun x) - 2 * π * x = -(r * x) := fun x => exponent_eq c x
  have hsq : ∀ x : ℝ, 0 ≤ x → xO c (c * x ^ 2 / 3) = x := fun x hx => xOf_comp hc hx
  have hcontu : ContinuousOn (fun x : ℝ => (h0 (x : ℂ)).re) (Ici 0) := by
    have h1 : ContinuousOn (fun x : ℝ => envProfile c h0 (c * x ^ 2 / 3)) (Ici 0) :=
      hcont.comp (by fun_prop) (fun x _ => by show 0 ≤ c * x ^ 2 / 3; positivity)
    refine h1.congr fun x hx => ?_
    unfold envProfile
    show _ = (h0 ((xO c (c * x ^ 2 / 3) : ℝ) : ℂ)).re
    rw [hsq x hx]
  obtain ⟨Cu, hCu0, hCu⟩ := exp_bound_of_continuousOn (r := r) (X := X) (A := A) hr0
    (hcontu.mono (fun x hx => hx.1)) (fun x hx => by rw [← hexp x]; exact hu x hx)
  have hdecu : DecayBound c Cu (envProfile c h0) := by
    intro t ht
    have hx0 : 0 ≤ xO c t := xOf_nonneg c t
    have h1 : |envProfile c h0 t| = |(h0 ((xO c t : ℝ) : ℂ)).re| := rfl
    rw [h1]
    refine (hCu _ hx0).trans ?_
    unfold decayEnv
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCu0
    have : (c * (2 * π * xO c t / 3)) + π * xO c t ≤ r * xO c t := by
      rw [hr]; nlinarith only [hx0, Real.pi_pos]
    linarith only [this]
  have hint := radialLift_integrable_of_decay (w := w) hw hc hcont hdecu
  have hcont' := continuousOn_hankelTransform hw hint
  have hcontb : ContinuousOn (fun x : ℝ => hankelTransform w (envProfile c h0) (c * x ^ 2 / 3)) (Ici 0) :=
    hcont'.comp (by fun_prop) (fun x _ => by show 0 ≤ c * x ^ 2 / 3; positivity)
  obtain ⟨Ch, hCh0, hCh⟩ := exp_bound_of_continuousOn (r := r) (X := X) (A := B) hr0
    (hcontb.mono (fun x hx => hx.1)) (fun x hx => by rw [← hexp x]; exact hh x hx)
  have hdech : DecayBound c Ch (hankelTransform w (envProfile c h0)) := by
    intro t ht
    have hx0 : 0 ≤ xO c t := xOf_nonneg c t
    have hts : c * xO c t ^ 2 / 3 = t := by
      rw [sq_xOf hc ht]; field_simp
    have h1 : |hankelTransform w (envProfile c h0) t| =
        |hankelTransform w (envProfile c h0) (c * xO c t ^ 2 / 3)| := by rw [hts]
    rw [h1]
    refine (hCh _ hx0).trans ?_
    unfold decayEnv
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh0
    have : (c * (2 * π * xO c t / 3)) + π * xO c t ≤ r * xO c t := by
      rw [hr]; nlinarith only [hx0, Real.pi_pos]
    linarith only [this]
  refine ⟨Cu + Ch, add_nonneg hCu0 hCh0, fun x hx => ?_, hcont, hcont', ?_, ?_⟩
  · rw [hexp x, add_mul]
    exact add_le_add (hCu x hx) (hCh x hx)
  · intro t ht
    exact (hdecu t ht).trans (by unfold decayEnv; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · intro t ht
    exact (hdech t ht).trans (by unfold decayEnv; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- **The deterministic assembly over `D : UpperDatum`** (`cts:upper-design` (3), `ctu:upper-transfer`). -/
theorem e5_clausesOf (D : OuterStrip.UpperDatum) {P : UpperParams} {c d X A B : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn (envProfile c (OuterStrip.h0Of D P c d)) (Ici 0))
    (hu : ∀ x : ℝ, X ≤ x → |OuterStrip.uProfOf D P c d x| ≤ A * Real.exp (-(c * Lfun x) - 2 * π * x))
    (hh : ∀ x : ℝ, X ≤ x → |OuterStrip.hhatProfOf D P c d x| ≤ B * Real.exp (-(c * Lfun x) - 2 * π * x)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : ℝ, 0 ≤ x → |OuterStrip.uProfOf D P c d x| + |OuterStrip.hhatProfOf D P c d x| ≤
          C * Real.exp (-(c * Lfun x) - 2 * π * x)) ∧
      ContinuousOn (envProfile c (OuterStrip.h0Of D P c d)) (Ici 0) ∧
      ContinuousOn (hankelTransform D.prob.w (envProfile c (OuterStrip.h0Of D P c d))) (Ici 0) ∧
      DecayBound c C (envProfile c (OuterStrip.h0Of D P c d)) ∧
      DecayBound c C (hankelTransform D.prob.w (envProfile c (OuterStrip.h0Of D P c d))) :=
  e5_clauses_gen D.prob.hw (OuterStrip.h0Of D P c d) hc hcont hu hh

/-- **The deterministic assembly** of the decay, continuity and `DecayBound` clauses of `E5`. -/
theorem e5_clauses {P : UpperParams} {c d X A B : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0))
    (hu : ∀ x : ℝ, X ≤ x → |uProf P c d x| ≤ A * Real.exp (-(c * Lfun x) - 2 * π * x))
    (hh : ∀ x : ℝ, X ≤ x → |hhatProf P c d x| ≤ B * Real.exp (-(c * Lfun x) - 2 * π * x)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : ℝ, 0 ≤ x → |uProf P c d x| + |hhatProf P c d x| ≤ C * Real.exp (-(c * Lfun x) - 2 * π * x)) ∧
      ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) ∧
      ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0) ∧
      DecayBound c C (envProfile c (h0Vir P c d)) ∧
      DecayBound c C (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) :=
  e5_clauses_gen srcVir.hw (h0Vir P c d) hc hcont hu hh

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE5.e5_clausesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5_clausesOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE5.e5_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5_clauses

end FormalResearch.ModularBootstrap.FiveTerm.UpperE5
