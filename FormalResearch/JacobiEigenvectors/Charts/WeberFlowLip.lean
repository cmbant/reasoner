module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberFlowTaylor
public import FormalResearch.JacobiEigenvectors.Charts.ODEForced

/-!
# Paper J, Phase III P5a: the Weber flow is Lipschitz in its parameters

Source: `lem:cha-weber-ladder` (the propagators `Π_±` are `wFlow` times a polynomial matrix), `thmB.tex` *Local residual*
(the `O(h)` row step of `Π_+`).

`wFlow Z V h σ` is the fundamental matrix of `y'' = ((Z + h s)²/4 - V) y` at time `σ`.  `wFlow_lip` is the Lipschitz estimate
`|wFlow Z₁ V₁ h σ₁ - wFlow Z₂ V₂ h σ₂| ≤ C (|Z₁ - Z₂| + |V₁ - V₂| + |σ₁ - σ₂|)` for `|h| ≤ 1`, with `C` depending only on
bounds for `Z, V, σ`: the difference of the two solutions is a forced solution of the first equation with forcing
`(q₁ - q₂) y₂` (`wFlow_forced_diff`), so `ode_bound` applies, and the dependence on `σ` is the mean value theorem with the
derivative bound of `ode_bound`.  Used for the Lipschitz bound of `Π_±(u, h)` in `u`, uniformly in `h`
(`BulkRowRegModel.lean`), and for the continuity in `u` of the model defect rows.
-/

@[expose] public section

noncomputable section

open Set

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

/-- The difference of two Weber flows solves the first ODE forced by `(q₁ - q₂) y₂`. -/
lemma wFlow_forced_diff (Z1 V1 Z2 V2 h : ℝ) (c : Fin 2) :
    ForcedODE (qWeb Z1 V1 h) (fun s => (qWeb Z1 V1 h s - qWeb Z2 V2 h s) * wFlow Z2 V2 h s 0 c)
      (fun t => wFlow Z1 V1 h t 0 c - wFlow Z2 V2 h t 0 c) (fun t => wFlow Z1 V1 h t 1 c - wFlow Z2 V2 h t 1 c) := by
  intro s
  have h1 := wFlow_hasDerivAt Z1 V1 h c s
  have h2 := wFlow_hasDerivAt Z2 V2 h c s
  refine ⟨h1.1.sub h2.1, ?_⟩
  refine (h1.2.sub h2.2).congr_deriv ?_
  ring

/-- The constants of the flow estimates. -/
def flowQ (BZ BV S : ℝ) : ℝ := (BZ + S) ^ 2 / 4 + BV

/-- Entries of the Weber flow are bounded on `|s| ≤ S` by a constant depending only on `B_Z, B_V, S`. -/
lemma wFlow_entry_bound {BZ BV S : ℝ} (hBV : 0 ≤ BV) {Z V h : ℝ} (hZ : |Z| ≤ BZ)
    (hV : |V| ≤ BV) (hh : |h| ≤ 1) (c i : Fin 2) {s : ℝ} (hs : |s| ≤ S) :
    |wFlow Z V h s i c| ≤ gronwallBound 1 (1 + flowQ BZ BV S) 0 S := by
  have hQ0 : 0 ≤ flowQ BZ BV S := by unfold flowQ; positivity
  have h0 : ∀ j : Fin 2, |wFlow Z V h 0 j c| ≤ 1 := fun j => by
    rw [wFlow_zero_entry]; split_ifs <;> simp
  have := ode_bound (wFlow_forced Z V h c) (Q := flowQ BZ BV S) (F := 0) (S := S) (d := 1)
    (fun t ht => qWeb_abs_le hZ hV hh ht) (fun t _ => by simp) (h0 0) (h0 1) hQ0 le_rfl zero_le_one s hs
  fin_cases i
  · exact this.1
  · exact this.2

/-- The Weber flow is Lipschitz in the time variable. -/
lemma wFlow_lip_time {BZ BV S : ℝ} (_hBZ : 0 ≤ BZ) (hBV : 0 ≤ BV) (hS : 0 ≤ S) {Z V h : ℝ} (hZ : |Z| ≤ BZ)
    (hV : |V| ≤ BV) (hh : |h| ≤ 1) (c i : Fin 2) {s1 s2 : ℝ} (h1 : |s1| ≤ S) (h2 : |s2| ≤ S) :
    |wFlow Z V h s1 i c - wFlow Z V h s2 i c| ≤
      (1 + flowQ BZ BV S) * gronwallBound 1 (1 + flowQ BZ BV S) 0 S * |s1 - s2| := by
  set Q := flowQ BZ BV S with hQ
  set G := gronwallBound 1 (1 + Q) 0 S with hG
  have hQ0 : 0 ≤ Q := by rw [hQ]; unfold flowQ; positivity
  have hG0 : 0 ≤ G := gronwallBound_nonneg zero_le_one (by linarith) le_rfl hS
  have hb : ∀ j s, |s| ≤ S → |wFlow Z V h s j c| ≤ G := fun j s hs => wFlow_entry_bound hBV hZ hV hh c j hs
  have hmem : ∀ s, |s| ≤ S → s ∈ Icc (-S) S := fun s hs => abs_le.mp hs
  have key : ∀ (f f' : ℝ → ℝ) (M : ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, |x| ≤ S → |f' x| ≤ M) →
      |f s1 - f s2| ≤ M * |s1 - s2| := by
    intro f f' M hf hM
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Icc (-S) S) (C := M)
      (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs]; exact hM x (abs_le.mpr hx)) (convex_Icc _ _) (hmem s2 h2) (hmem s1 h1)
    simpa [Real.norm_eq_abs] using this
  fin_cases i
  · refine (key (fun t => wFlow Z V h t 0 c) (fun t => wFlow Z V h t 1 c) G
      (fun x => (wFlow_hasDerivAt Z V h c x).1) (fun x hx => hb 1 x hx)).trans ?_
    nlinarith [abs_nonneg (s1 - s2), mul_nonneg (mul_nonneg hQ0 hG0) (abs_nonneg (s1 - s2))]
  · refine (key (fun t => wFlow Z V h t 1 c) (fun t => qWeb Z V h t * wFlow Z V h t 0 c) (Q * G)
      (fun x => (wFlow_hasDerivAt Z V h c x).2) (fun x hx => ?_)).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (qWeb_abs_le hZ hV hh hx) (hb 0 x hx) (abs_nonneg _) hQ0
    · nlinarith [abs_nonneg (s1 - s2), mul_nonneg hQ0 hG0]

/-- The Weber flow is Lipschitz in `Z, V` (at fixed time `σ`). -/
lemma wFlow_lip_param {BZ BV S : ℝ} (hBZ : 0 ≤ BZ) (hBV : 0 ≤ BV) (hS : 0 ≤ S) {Z1 V1 Z2 V2 h : ℝ} (hZ1 : |Z1| ≤ BZ)
    (hV1 : |V1| ≤ BV) (hZ2 : |Z2| ≤ BZ) (hV2 : |V2| ≤ BV) (hh : |h| ≤ 1) (c i : Fin 2) {σ : ℝ} (hσ : |σ| ≤ S) :
    |wFlow Z1 V1 h σ i c - wFlow Z2 V2 h σ i c| ≤
      gronwallBound 0 (1 + flowQ BZ BV S) 1 S * gronwallBound 1 (1 + flowQ BZ BV S) 0 S *
        ((BZ + S) / 2 * |Z1 - Z2| + |V1 - V2|) := by
  set Q := flowQ BZ BV S with hQ
  set G := gronwallBound 1 (1 + Q) 0 S with hG
  set Gd := gronwallBound 0 (1 + Q) 1 S with hGd
  have hQ0 : 0 ≤ Q := by rw [hQ]; unfold flowQ; positivity
  have hG0 : 0 ≤ G := gronwallBound_nonneg zero_le_one (by linarith) le_rfl hS
  have hGd0 : 0 ≤ Gd := gronwallBound_nonneg le_rfl (by linarith) zero_le_one hS
  set ε : ℝ := (BZ + S) / 2 * |Z1 - Z2| + |V1 - V2| with hε
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hqd : ∀ s, |s| ≤ S → |qWeb Z1 V1 h s - qWeb Z2 V2 h s| ≤ ε := by
    intro s hs
    have e : qWeb Z1 V1 h s - qWeb Z2 V2 h s = (Z1 - Z2) * (Z1 + Z2 + 2 * (h * s)) / 4 - (V1 - V2) := by
      unfold qWeb; ring
    have h3 : |Z1 + Z2 + 2 * (h * s)| ≤ 2 * (BZ + S) := by
      have a1 := abs_Zhs_le hZ1 hh hs
      have a2 := abs_Zhs_le hZ2 hh hs
      calc |Z1 + Z2 + 2 * (h * s)| = |(Z1 + h * s) + (Z2 + h * s)| := by ring_nf
        _ ≤ |Z1 + h * s| + |Z2 + h * s| := abs_add_le _ _
        _ ≤ 2 * (BZ + S) := by linarith
    rw [e]
    calc |(Z1 - Z2) * (Z1 + Z2 + 2 * (h * s)) / 4 - (V1 - V2)|
        ≤ |(Z1 - Z2) * (Z1 + Z2 + 2 * (h * s)) / 4| + |V1 - V2| := abs_sub _ _
      _ ≤ (BZ + S) / 2 * |Z1 - Z2| + |V1 - V2| := by
          refine add_le_add ?_ le_rfl
          rw [abs_div, abs_mul]
          have : |Z1 - Z2| * |Z1 + Z2 + 2 * (h * s)| ≤ |Z1 - Z2| * (2 * (BZ + S)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
          rw [h4]
          linarith
  have hF : ∀ s, |s| ≤ S → |(qWeb Z1 V1 h s - qWeb Z2 V2 h s) * wFlow Z2 V2 h s 0 c| ≤ ε * G := by
    intro s hs
    rw [abs_mul]
    exact mul_le_mul (hqd s hs) (wFlow_entry_bound hBV hZ2 hV2 hh c 0 hs) (abs_nonneg _) hε0
  have := ode_bound (wFlow_forced_diff Z1 V1 Z2 V2 h c) (Q := Q) (F := ε * G) (S := S) (d := 0)
    (fun t ht => qWeb_abs_le hZ1 hV1 hh ht) hF (by simp [wFlow_zero_entry]) (by simp [wFlow_zero_entry]) hQ0
    (by positivity) le_rfl σ hσ
  rw [gronwallBound_zero_mul] at this
  have hfin : ∀ y : ℝ, |y| ≤ ε * G * Gd → |y| ≤ Gd * G * ε := fun y hy => by nlinarith
  fin_cases i
  · exact hfin _ this.1
  · exact hfin _ this.2

/-- **The Weber flow is Lipschitz in `(Z, V, σ)`**, with a constant depending only on the bounds of the arguments. -/
theorem wFlow_lip (BZ BV S : ℝ) (hBZ : 0 ≤ BZ) (hBV : 0 ≤ BV) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z1 V1 Z2 V2 h σ1 σ2 : ℝ) (i c : Fin 2), |Z1| ≤ BZ → |V1| ≤ BV → |Z2| ≤ BZ → |V2| ≤ BV →
      |h| ≤ 1 → |σ1| ≤ S → |σ2| ≤ S →
      |wFlow Z1 V1 h σ1 i c - wFlow Z2 V2 h σ2 i c| ≤ C * (|Z1 - Z2| + |V1 - V2| + |σ1 - σ2|) := by
  set Q := flowQ BZ BV S with hQ
  set G := gronwallBound 1 (1 + Q) 0 S with hG
  set Gd := gronwallBound 0 (1 + Q) 1 S with hGd
  have hQ0 : 0 ≤ Q := by rw [hQ]; unfold flowQ; positivity
  have hG0 : 0 ≤ G := gronwallBound_nonneg zero_le_one (by linarith) le_rfl hS
  have hGd0 : 0 ≤ Gd := gronwallBound_nonneg le_rfl (by linarith) zero_le_one hS
  refine ⟨(1 + Q) * G + Gd * G * ((BZ + S) / 2 + 1), by positivity, fun Z1 V1 Z2 V2 h σ1 σ2 i c hZ1 hV1 hZ2 hV2 hh h1 h2 => ?_⟩
  have e1 := wFlow_lip_time hBZ hBV hS hZ1 hV1 hh c i h1 h2
  have e2 := wFlow_lip_param hBZ hBV hS hZ1 hV1 hZ2 hV2 hh c i h2
  have ht : |wFlow Z1 V1 h σ1 i c - wFlow Z2 V2 h σ2 i c| ≤
      |wFlow Z1 V1 h σ1 i c - wFlow Z1 V1 h σ2 i c| + |wFlow Z1 V1 h σ2 i c - wFlow Z2 V2 h σ2 i c| := by
    have := abs_add_le (wFlow Z1 V1 h σ1 i c - wFlow Z1 V1 h σ2 i c) (wFlow Z1 V1 h σ2 i c - wFlow Z2 V2 h σ2 i c)
    rwa [sub_add_sub_cancel] at this
  refine ht.trans ?_
  have a1 : 0 ≤ |Z1 - Z2| := abs_nonneg _
  have a2 : 0 ≤ |V1 - V2| := abs_nonneg _
  have a3 : 0 ≤ |σ1 - σ2| := abs_nonneg _
  have hc1 : (1 + Q) * G * |σ1 - σ2| ≤ (1 + Q) * G * (|Z1 - Z2| + |V1 - V2| + |σ1 - σ2|) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hc2 : Gd * G * ((BZ + S) / 2 * |Z1 - Z2| + |V1 - V2|) ≤
      Gd * G * ((BZ + S) / 2 + 1) * (|Z1 - Z2| + |V1 - V2| + |σ1 - σ2|) := by
    have hBS : 0 ≤ (BZ + S) / 2 := by positivity
    have : (BZ + S) / 2 * |Z1 - Z2| + |V1 - V2| ≤ ((BZ + S) / 2 + 1) * (|Z1 - Z2| + |V1 - V2| + |σ1 - σ2|) := by
      nlinarith [mul_nonneg hBS a2, mul_nonneg hBS a3]
    calc Gd * G * ((BZ + S) / 2 * |Z1 - Z2| + |V1 - V2|) ≤ Gd * G * (((BZ + S) / 2 + 1) *
          (|Z1 - Z2| + |V1 - V2| + |σ1 - σ2|)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  nlinarith [hc1, hc2, e1, e2]

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.wFlow_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wFlow_lip

end FormalResearch.JacobiEigenvectors.Charts
