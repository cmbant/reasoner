module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadder
public import FormalResearch.JacobiEigenvectors.Engine.CorrectorLocal

/-!
# Paper J, charts (Phase III, `P2b`): the `h = 0` propagators of the Weber ladder

Source: `charts.tex` `lem:cha-L` (`eq:cha-G4`, `eq:cha-V0`), `app_engine.tex` (proof of `lem:cha-L`).

At `h = 0` the Weber ODE `y'' = (Z²/4 - u) y` has constant coefficient `q = Z²/4 - u` (`Ω² = q`), so its
fundamental matrix is explicit.  With the entire functions
`f₁(w) = cosh √w = ∑ wⁿ/(2n)!` and `f₂(w) = sinh √w / √w = ∑ wⁿ/(2n+1)!` (`weberF1`, `weberF2`; `cos`, `sin/·` for
`w < 0`, `1` at `w = 0`) it is `[[f₁(q x²), x f₂(q x²)], [q x f₂(q x²), f₁(q x²)]]` (`odeFund_const`).  Hence, for
`Z = Y u`, `Z' = Y' u`, `a = f₁(q Z'²)`, `b = Z' f₂(q Z'²)`:

* `weberPiP_zero`, `weberPiM_zero` (`eq:cha-G4`, the form valid through the turning point):
  `Π_±(u, 0) = (Z a/2 - q b) I ∓ (a - Z b/2) [[0, 1], [q, 0]]`; the *Langer symbol* is
  `weberLanger0 = Z a - 2 q b` and the *`V₀` symbol* is `weberV0sym = a - Z b/2`;
* `weberPiP_add_weberPiM_zero`: `Π₊₁₁ + Π₋₁₁ = weberLanger0` (the left side of `eq:eng-langer` up to `P₀`),
  `V0fun_weber`: `V₀ = P₀ (a - Z b/2)` (`eq:cha-V0`), `M0fun_weber`: `M₀ = P₀ q (a - Z b/2)`;
* `weberLanger0_sq_add`: `weberLanger0² + (4u - Z²) weberV0sym² = 4u` (from `a² - q b² = 1`).

All of it is smooth: `weberF1`, `weberF2` are entire (`weberF1_contDiff`), so `V₀`, `M₀`, `weberLanger0` are as
smooth as `Y'` (`Y ∈ C^{k+1}` gives `C^k`).  Nothing here uses the bulk geometry.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine
open FormalMultilinearSeries Filter Topology

/-! ### The entire functions `f₁`, `f₂` -/

/-- `f₁(w) = cosh √w = ∑ wⁿ/(2n)!` (`lem:cha-L`), entire in `w`. -/
def weberF1 (w : ℝ) : ℝ := ∑' n : ℕ, w ^ n / ((2 * n).factorial : ℝ)

/-- `f₂(w) = sinh √w / √w = ∑ wⁿ/(2n+1)!` (`lem:cha-L`), entire in `w`. -/
def weberF2 (w : ℝ) : ℝ := ∑' n : ℕ, w ^ n / ((2 * n + 1).factorial : ℝ)

lemma weberF1_eq_ofScalarsSum :
    weberF1 = ofScalarsSum (𝕜 := ℝ) (E := ℝ) (fun n : ℕ => 1 / ((2 * n).factorial : ℝ)) := by
  rw [ofScalarsSum_eq_tsum]; funext w; simp [weberF1, div_eq_inv_mul]

lemma weberF2_eq_ofScalarsSum :
    weberF2 = ofScalarsSum (𝕜 := ℝ) (E := ℝ) (fun n : ℕ => 1 / ((2 * n + 1).factorial : ℝ)) := by
  rw [ofScalarsSum_eq_tsum]; funext w; simp [weberF2, div_eq_inv_mul]

lemma ofScalars_radius_top_fact (k : ℕ) :
    (ofScalars ℝ (fun n : ℕ => 1 / ((2 * n + k).factorial : ℝ))).radius = ⊤ := by
  refine ofScalars_radius_eq_top_of_tendsto ℝ _ (Eventually.of_forall fun n => by positivity) ?_
  have h : ∀ n : ℕ, ‖(1 : ℝ) / ((2 * n.succ + k).factorial : ℝ)‖ / ‖(1 : ℝ) / ((2 * n + k).factorial : ℝ)‖ =
      1 / (((2 * n + k + 1 : ℕ) : ℝ) * ((2 * n + k + 2 : ℕ) : ℝ)) := by
    intro n
    have e : 2 * n.succ + k = (2 * n + k) + 2 := by omega
    rw [e, Nat.factorial_succ, Nat.factorial_succ]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    field_simp
    ring
  simp only [h]
  refine tendsto_const_nhds.div_atTop ?_
  refine Tendsto.atTop_mul_atTop₀ ?_ ?_
  · exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + k + 1)) tendsto_id)
  · exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + k + 2)) tendsto_id)

lemma contDiff_ofScalarsSum_of_radius {c : ℕ → ℝ} (hr : (ofScalars ℝ c).radius = ⊤) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ofScalarsSum (𝕜 := ℝ) (E := ℝ) c) := by
  have hb := (ofScalars ℝ c).hasFPowerSeriesOnBall (by rw [hr]; exact WithTop.top_pos)
  rw [contDiff_iff_contDiffAt]
  intro x
  have han : AnalyticAt ℝ (ofScalarsSum (𝕜 := ℝ) (E := ℝ) c) x := hb.analyticOnNhd x (by rw [hr]; simp)
  exact han.contDiffAt

/-- `f₁` is entire (smooth in `w`). -/
lemma weberF1_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n weberF1 := by
  rw [weberF1_eq_ofScalarsSum]
  exact contDiff_ofScalarsSum_of_radius (by simpa using ofScalars_radius_top_fact 0)

/-- `f₂` is entire (smooth in `w`). -/
lemma weberF2_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n weberF2 := by
  rw [weberF2_eq_ofScalarsSum]
  exact contDiff_ofScalarsSum_of_radius (ofScalars_radius_top_fact 1)

lemma weberF1_continuous : Continuous weberF1 := contDiff_zero.mp weberF1_contDiff
lemma weberF2_continuous : Continuous weberF2 := contDiff_zero.mp weberF2_contDiff

lemma weberF1_zero : weberF1 0 = 1 := by
  unfold weberF1
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

lemma weberF2_zero : weberF2 0 = 1 := by
  unfold weberF2
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

/-- `f₁(w) = cosh √w` for `w ≥ 0`. -/
lemma weberF1_of_nonneg {w : ℝ} (hw : 0 ≤ w) : weberF1 w = Real.cosh (Real.sqrt w) := by
  refine ((Real.hasSum_cosh (Real.sqrt w)).congr_fun ?_).tsum_eq
  intro n
  rw [pow_mul, Real.sq_sqrt hw]

/-- `f₁(w) = cos √(-w)` for `w < 0`. -/
lemma weberF1_of_neg {w : ℝ} (hw : w < 0) : weberF1 w = Real.cos (Real.sqrt (-w)) := by
  refine ((Real.hasSum_cos (Real.sqrt (-w))).congr_fun ?_).tsum_eq
  intro n
  rw [pow_mul, Real.sq_sqrt (by linarith)]
  rw [← mul_pow]; ring_nf

/-- `f₂(w) = sinh √w / √w` for `w > 0`. -/
lemma weberF2_of_pos {w : ℝ} (hw : 0 < w) : weberF2 w = Real.sinh (Real.sqrt w) / Real.sqrt w := by
  have hr : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  refine (((Real.hasSum_sinh (Real.sqrt w)).div_const (Real.sqrt w)).congr_fun ?_).tsum_eq
  intro n
  rw [pow_succ, pow_mul, Real.sq_sqrt hw.le]
  field_simp

/-- `f₂(w) = sin √(-w) / √(-w)` for `w < 0`. -/
lemma weberF2_of_neg {w : ℝ} (hw : w < 0) : weberF2 w = Real.sin (Real.sqrt (-w)) / Real.sqrt (-w) := by
  have hr : 0 < Real.sqrt (-w) := Real.sqrt_pos.mpr (by linarith)
  refine (((Real.hasSum_sin (Real.sqrt (-w))).div_const (Real.sqrt (-w))).congr_fun ?_).tsum_eq
  intro n
  rw [pow_succ, pow_mul, Real.sq_sqrt (by linarith)]
  field_simp
  rw [← mul_pow]; ring_nf

/-- `f₁² - w f₂² = 1` (`cosh² - sinh² = 1`, `cos² + sin² = 1`). -/
lemma weberF1_sq_sub (w : ℝ) : weberF1 w ^ 2 - w * weberF2 w ^ 2 = 1 := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hr : 0 < Real.sqrt (-w) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt (-w) ^ 2 = -w := Real.sq_sqrt (by linarith)
    rw [weberF1_of_neg hw, weberF2_of_neg hw]
    generalize Real.sqrt (-w) = r at hr hsq
    have hwr : w = -r ^ 2 := by linarith
    have := Real.sin_sq_add_cos_sq r
    rw [hwr, div_pow]
    field_simp
    linarith only [this]
  · simp [weberF1_zero, weberF2_zero]
  · have hr : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
    have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
    rw [weberF1_of_nonneg hw.le, weberF2_of_pos hw, div_pow, hsq]
    have := Real.cosh_sq (Real.sqrt w)
    field_simp
    nlinarith only [this, hsq]

/-! ### The constant-coefficient flow -/

/-- `A_q(x) = f₁(q x²)` (the `cosh(Ωx)` entry). -/
def weberFlowA (q x : ℝ) : ℝ := weberF1 (q * x ^ 2)

/-- `B_q(x) = x f₂(q x²)` (the `sinh(Ωx)/Ω` entry). -/
def weberFlowB (q x : ℝ) : ℝ := x * weberF2 (q * x ^ 2)

lemma weberFlowA_neg (q x : ℝ) : weberFlowA q (-x) = weberFlowA q x := by simp [weberFlowA]
lemma weberFlowB_neg (q x : ℝ) : weberFlowB q (-x) = -weberFlowB q x := by simp [weberFlowB]
lemma weberFlowA_zero (q : ℝ) : weberFlowA q 0 = 1 := by simp [weberFlowA, weberF1_zero]
lemma weberFlowB_zero (q : ℝ) : weberFlowB q 0 = 0 := by simp [weberFlowB]

/-- `x f₂(q x²) = sinh(ωx)/ω` for `q = ω² > 0`. -/
lemma weberFlowB_pos {q : ℝ} (hq : 0 < q) (x : ℝ) :
    weberFlowB q x = Real.sinh (Real.sqrt q * x) / Real.sqrt q := by
  have hω : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hωsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hw : 0 < q * x ^ 2 := mul_pos hq (sq_pos_of_neg hx)
    have hs : Real.sqrt (q * x ^ 2) = -(Real.sqrt q * x) := by
      rw [Real.sqrt_mul hq.le, Real.sqrt_sq_eq_abs, abs_of_neg hx]; ring
    have hpos : 0 < -(Real.sqrt q * x) := by nlinarith only [hω, hx]
    have hx0 : x ≠ 0 := hx.ne
    unfold weberFlowB
    rw [weberF2_of_pos hw, hs, Real.sinh_neg]
    field_simp
  · simp [weberFlowB]
  · have hw : 0 < q * x ^ 2 := mul_pos hq (sq_pos_of_pos hx)
    have hs : Real.sqrt (q * x ^ 2) = Real.sqrt q * x := by
      rw [Real.sqrt_mul hq.le, Real.sqrt_sq_eq_abs, abs_of_pos hx]
    have hpos : 0 < Real.sqrt q * x := by positivity
    unfold weberFlowB
    rw [weberF2_of_pos hw, hs]
    field_simp

/-- `x f₂(q x²) = sin(νx)/ν` for `q = -ν² < 0`. -/
lemma weberFlowB_neg_q {q : ℝ} (hq : q < 0) (x : ℝ) :
    weberFlowB q x = Real.sin (Real.sqrt (-q) * x) / Real.sqrt (-q) := by
  have hν : 0 < Real.sqrt (-q) := Real.sqrt_pos.mpr (by linarith)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hw : q * x ^ 2 < 0 := by nlinarith only [hq, sq_pos_of_neg hx]
    have hs : Real.sqrt (-(q * x ^ 2)) = -(Real.sqrt (-q) * x) := by
      rw [show -(q * x ^ 2) = (-q) * x ^ 2 by ring, Real.sqrt_mul (by linarith), Real.sqrt_sq_eq_abs,
        abs_of_neg hx]; ring
    have hpos : 0 < -(Real.sqrt (-q) * x) := by nlinarith only [hν, hx]
    have hx0 : x ≠ 0 := hx.ne
    unfold weberFlowB
    rw [weberF2_of_neg hw, hs, Real.sin_neg]
    field_simp
  · simp [weberFlowB]
  · have hw : q * x ^ 2 < 0 := by nlinarith only [hq, sq_pos_of_pos hx]
    have hs : Real.sqrt (-(q * x ^ 2)) = Real.sqrt (-q) * x := by
      rw [show -(q * x ^ 2) = (-q) * x ^ 2 by ring, Real.sqrt_mul (by linarith), Real.sqrt_sq_eq_abs,
        abs_of_pos hx]
    have hpos : 0 < Real.sqrt (-q) * x := by positivity
    unfold weberFlowB
    rw [weberF2_of_neg hw, hs]
    field_simp

lemma weberFlowA_pos {q : ℝ} (hq : 0 < q) (x : ℝ) : weberFlowA q x = Real.cosh (Real.sqrt q * x) := by
  have hω : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  unfold weberFlowA
  rw [weberF1_of_nonneg (by positivity), Real.sqrt_mul hq.le, Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, mul_neg, Real.cosh_neg]

lemma weberFlowA_neg_q {q : ℝ} (hq : q < 0) (x : ℝ) : weberFlowA q x = Real.cos (Real.sqrt (-q) * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [weberFlowA_zero]
  have hw : q * x ^ 2 < 0 := by nlinarith only [hq, sq_pos_of_ne_zero hx]
  unfold weberFlowA
  rw [weberF1_of_neg hw, show -(q * x ^ 2) = (-q) * x ^ 2 by ring, Real.sqrt_mul (by linarith),
    Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]

/-- `A_q' = q B_q` and `B_q' = A_q`: the constant-coefficient Weber ODE `y'' = q y`. -/
lemma weberFlow_hasDerivAt (q x : ℝ) :
    HasDerivAt (weberFlowA q) (q * weberFlowB q x) x ∧ HasDerivAt (weberFlowB q) (weberFlowA q x) x := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have hν : 0 < Real.sqrt (-q) := Real.sqrt_pos.mpr (by linarith)
    have hνsq : Real.sqrt (-q) ^ 2 = -q := Real.sq_sqrt (by linarith)
    have hA : weberFlowA q = fun y => Real.cos (Real.sqrt (-q) * y) := funext (weberFlowA_neg_q hq)
    have hB : weberFlowB q = fun y => Real.sin (Real.sqrt (-q) * y) / Real.sqrt (-q) :=
      funext (weberFlowB_neg_q hq)
    have hlin : HasDerivAt (fun y : ℝ => Real.sqrt (-q) * y) (Real.sqrt (-q)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt (-q))
    refine ⟨?_, ?_⟩
    · rw [hA]
      refine (hlin.cos).congr_deriv ?_
      rw [weberFlowB_neg_q hq]
      field_simp
      rw [hνsq]; ring
    · rw [hB]
      refine ((hlin.sin).div_const _).congr_deriv ?_
      rw [weberFlowA_neg_q hq]
      field_simp
  · have hA : weberFlowA 0 = fun _ => 1 := funext fun y => by simp [weberFlowA, weberF1_zero]
    have hB : weberFlowB 0 = fun y => y := funext fun y => by simp [weberFlowB, weberF2_zero]
    refine ⟨?_, ?_⟩
    · rw [hA]; simpa [weberFlowB] using hasDerivAt_const x (1 : ℝ)
    · rw [hB]; simpa [weberFlowA, weberF1_zero] using hasDerivAt_id' x
  · have hω : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
    have hωsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have hA : weberFlowA q = fun y => Real.cosh (Real.sqrt q * y) := funext (weberFlowA_pos hq)
    have hB : weberFlowB q = fun y => Real.sinh (Real.sqrt q * y) / Real.sqrt q := funext (weberFlowB_pos hq)
    have hlin : HasDerivAt (fun y : ℝ => Real.sqrt q * y) (Real.sqrt q) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt q)
    refine ⟨?_, ?_⟩
    · rw [hA]
      refine (hlin.cosh).congr_deriv ?_
      rw [weberFlowB_pos hq]
      field_simp
      rw [hωsq]; ring
    · rw [hB]
      refine ((hlin.sinh).div_const _).congr_deriv ?_
      rw [weberFlowA_pos hq]
      field_simp

/-- The closed form of the fundamental matrix of the constant-coefficient ODE `y'' = c y`:
`odeFund q _ 0 x = [[f₁(c x²), x f₂(c x²)], [c x f₂(c x²), f₁(c x²)]]` whenever `q ≡ c`. -/
theorem odeFund_const (q : ℝ → ℝ) (hq : Continuous q) (c : ℝ) (hc : ∀ s, q s = c) (x : ℝ) :
    odeFund q hq 0 x = !![weberFlowA c x, weberFlowB c x; c * weberFlowB c x, weberFlowA c x] := by
  set M : ℝ → M2 := fun s => !![weberFlowA c s, weberFlowB c s; c * weberFlowB c s, weberFlowA c s] with hM
  have hM0 : M 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM, weberFlowA_zero, weberFlowB_zero]
  have key := odeFund_right_mul (q := q) hq 0 (M := M) (fun j s => by
    have h := weberFlow_hasDerivAt c s
    rw [hc s]
    fin_cases j
    · exact ⟨by simpa [hM] using h.1, by simpa [hM] using h.2.const_mul c⟩
    · exact ⟨by simpa [hM] using h.2, by simpa [hM] using h.1⟩) x
  rw [hM0, Matrix.mul_one] at key
  exact key.symm

/-! ### The propagators at `h = 0` (`eq:cha-G4`) -/

/-- `Ω² = q = Z²/4 - u` of the Weber ODE at coordinate `Z = Y(u)`. -/
def weberQ0 (Z u : ℝ) : ℝ := Z ^ 2 / 4 - u

/-- `a = f₁(Ω² Z'²) = cosh(Ω Z')`. -/
def weberA0 (Z Z' u : ℝ) : ℝ := weberFlowA (weberQ0 Z u) Z'

/-- `b = Z' f₂(Ω² Z'²) = sinh(Ω Z')/Ω`. -/
def weberB0 (Z Z' u : ℝ) : ℝ := weberFlowB (weberQ0 Z u) Z'

/-- The *Langer symbol* `Z a - 2 q b`: `Π₊₁₁ + Π₋₁₁` at `h = 0` (`eq:eng-langer`, divided by `P₀`). -/
def weberLanger0 (Z Z' u : ℝ) : ℝ := Z * weberA0 Z Z' u - 2 * weberQ0 Z u * weberB0 Z Z' u

/-- The *`V₀` symbol* `a - Z b/2`: `V₀ = P₀ ·` this (`eq:cha-V0`). -/
def weberV0sym (Z Z' u : ℝ) : ℝ := weberA0 Z Z' u - Z * weberB0 Z Z' u / 2

/-- **`h = 0` value of `Π₊`** (`eq:cha-G4`, form valid through the turning point `q = 0`):
`Π₊(u,0) = (L/2) I - V [[0, 1], [q, 0]]` with `L = weberLanger0`, `V = weberV0sym`, `q = Z²/4 - u`,
`Z = Y u`, `Z' = Y' u`. -/
theorem weberPiP_zero (Y : ℝ → ℝ) (u : ℝ) :
    weberPiP Y u 0 =
      !![weberLanger0 (Y u) (deriv Y u) u / 2, -weberV0sym (Y u) (deriv Y u) u;
        -(weberQ0 (Y u) u * weberV0sym (Y u) (deriv Y u) u), weberLanger0 (Y u) (deriv Y u) u / 2] := by
  have hc : ∀ s, qWeb (Y u) (u + 0) 0 s = weberQ0 (Y u) u := fun s => by simp [qWeb, weberQ0]
  have h := odeFund_const (qWeb (Y u) (u + 0) 0) (continuous_qWeb _ _ _) _ hc (weberStepUp Y u 0)
  have hstep : weberStepUp Y u 0 = deriv Y u := by simp [weberStepUp]
  rw [hstep] at h
  unfold weberPiP weberPhiP
  rw [hstep, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [weberM_up, weberLanger0, weberV0sym, weberA0, weberB0, weberQ0, Matrix.mul_apply, Fin.sum_univ_two]
     ; ring)

/-- **`h = 0` value of `Π₋`**: `Π₋(u,0) = (L/2) I + V [[0, 1], [q, 0]]`. -/
theorem weberPiM_zero (Y : ℝ → ℝ) (u : ℝ) :
    weberPiM Y u 0 =
      !![weberLanger0 (Y u) (deriv Y u) u / 2, weberV0sym (Y u) (deriv Y u) u;
        weberQ0 (Y u) u * weberV0sym (Y u) (deriv Y u) u, weberLanger0 (Y u) (deriv Y u) u / 2] := by
  have hc : ∀ s, qWeb (Y u) (u - 0) 0 s = weberQ0 (Y u) u := fun s => by simp [qWeb, weberQ0]
  have h := odeFund_const (qWeb (Y u) (u - 0) 0) (continuous_qWeb _ _ _) _ hc (weberStepDn Y u 0)
  have hstep : weberStepDn Y u 0 = -deriv Y u := by simp [weberStepDn]
  rw [hstep] at h
  unfold weberPiM weberPhiM
  rw [hstep, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [weberM_dn, weberLanger0, weberV0sym, weberA0, weberB0, weberQ0, weberFlowA_neg, weberFlowB_neg,
      Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- `Π₊₁₁ + Π₋₁₁` at `h = 0` is the Langer symbol (the left side of `eq:eng-langer` is `P₀` times this). -/
theorem weberPiP_add_weberPiM_zero (Y : ℝ → ℝ) (u : ℝ) :
    weberPiP Y u 0 0 0 + weberPiM Y u 0 0 0 = weberLanger0 (Y u) (deriv Y u) u := by
  rw [weberPiP_zero, weberPiM_zero]; simp

/-- `V₀ = P₀ Π₋(u,0)₁₂ = P₀ (a - Z b/2)` (`eq:cha-V0`, the form with no branch of `Ω`). -/
theorem V0fun_weber (pp : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (u : ℝ) :
    V0fun pp (weberPiM Y) u = pp u 0 * weberV0sym (Y u) (deriv Y u) u := by
  rw [V0fun, weberPiM_zero]; simp

/-- `M₀ = P₀ Π₋(u,0)₂₁ = P₀ Ω² (a - Z b/2) = Ω₀² V₀` (`eq:eng-omega`). -/
theorem M0fun_weber (pp : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (u : ℝ) :
    M0fun pp (weberPiM Y) u = pp u 0 * (weberQ0 (Y u) u * weberV0sym (Y u) (deriv Y u) u) := by
  rw [M0fun, weberPiM_zero]; simp

/-- `a² - q b² = 1`. -/
lemma weberA0_sq_sub (Z Z' u : ℝ) :
    weberA0 Z Z' u ^ 2 - weberQ0 Z u * weberB0 Z Z' u ^ 2 = 1 := by
  have := weberF1_sq_sub (weberQ0 Z u * Z' ^ 2)
  unfold weberA0 weberB0 weberFlowA weberFlowB
  rw [mul_pow]
  linarith only [this, show weberQ0 Z u * (Z' ^ 2 * weberF2 (weberQ0 Z u * Z' ^ 2) ^ 2) =
    weberQ0 Z u * Z' ^ 2 * weberF2 (weberQ0 Z u * Z' ^ 2) ^ 2 by ring]

/-- **The Pythagorean identity of the Weber propagators**: `Λ² + (4u - Z²) V² = 4u`, where
`Λ = weberLanger0`, `V = weberV0sym`.  With `P₀² u = E₀` it is `V₀² (4u - Y²) = 4E₀ - Q₀²` whenever the Langer
condition `P₀ Λ = Q₀` holds (`eq:cha-V0`, `-4Ω²V₀² = T`). -/
theorem weberLanger0_sq_add (Z Z' u : ℝ) :
    weberLanger0 Z Z' u ^ 2 + (4 * u - Z ^ 2) * weberV0sym Z Z' u ^ 2 = 4 * u := by
  have h := weberA0_sq_sub Z Z' u
  unfold weberLanger0 weberV0sym
  have hq : weberQ0 Z u = Z ^ 2 / 4 - u := rfl
  have e : 4 * u - Z ^ 2 = -4 * weberQ0 Z u := by rw [hq]; ring
  rw [e]
  have hZ : Z ^ 2 = 4 * (weberQ0 Z u + u) := by rw [hq]; ring
  linear_combination (Z ^ 2 - 4 * weberQ0 Z u) * h + hZ

/-! ### Regularity: the symbols are as smooth as `Y'` -/

section Regularity

variable {Y P0 : ℝ → ℝ} {u : ℝ} {n : ℕ}

private lemma inner_contDiffAt (hY : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Y u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => weberQ0 (Y v) v * deriv Y v ^ 2) u := by
  have hY0 : ContDiffAt ℝ (n : WithTop ℕ∞) Y u := hY.of_le (by exact_mod_cast Nat.le_succ n)
  have hY1 : ContDiffAt ℝ (n : WithTop ℕ∞) (deriv Y) u := hY.derivWithin (m := (n : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
  unfold weberQ0
  exact (((hY0.pow 2).div_const 4).sub contDiffAt_id).mul (hY1.pow 2)

/-- `a = weberA0` is `C^n` when `Y` is `C^{n+1}`. -/
lemma weberA0_contDiffAt (hY : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Y u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => weberA0 (Y v) (deriv Y v) v) u := by
  have := (weberF1_contDiff (n := (n : WithTop ℕ∞))).contDiffAt.comp u (inner_contDiffAt hY)
  exact this

/-- `b = weberB0` is `C^n` when `Y` is `C^{n+1}`. -/
lemma weberB0_contDiffAt (hY : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Y u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => weberB0 (Y v) (deriv Y v) v) u := by
  have hY1 : ContDiffAt ℝ (n : WithTop ℕ∞) (deriv Y) u := hY.derivWithin (m := (n : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
  have h2 := (weberF2_contDiff (n := (n : WithTop ℕ∞))).contDiffAt.comp u (inner_contDiffAt hY)
  exact hY1.mul h2

/-- The Langer symbol `Z a - 2 q b` is `C^n` when `Y` is `C^{n+1}`. -/
lemma weberLanger0_contDiffAt (hY : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Y u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => weberLanger0 (Y v) (deriv Y v) v) u := by
  have hY0 : ContDiffAt ℝ (n : WithTop ℕ∞) Y u := hY.of_le (by exact_mod_cast Nat.le_succ n)
  have hq : ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => weberQ0 (Y v) v) u := by
    unfold weberQ0; exact ((hY0.pow 2).div_const 4).sub contDiffAt_id
  exact (hY0.mul (weberA0_contDiffAt hY)).sub (((contDiffAt_const.mul hq).mul (weberB0_contDiffAt hY)))

/-- The `V₀` symbol `a - Z b/2` is `C^n` when `Y` is `C^{n+1}`. -/
lemma weberV0sym_contDiffAt (hY : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Y u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => weberV0sym (Y v) (deriv Y v) v) u := by
  have hY0 : ContDiffAt ℝ (n : WithTop ℕ∞) Y u := hY.of_le (by exact_mod_cast Nat.le_succ n)
  exact (weberA0_contDiffAt hY).sub ((hY0.mul (weberB0_contDiffAt hY)).div_const 2)

/-- `V₀ = P₀ (a - Z b/2)` is `C^n` when `Y` is `C^{n+1}` and `P₀` is `C^n` (`eq:cha-V0`). -/
lemma V0fun_contDiffAt {pp : ℝ → ℝ → ℝ} (hY : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Y u)
    (hP : ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => pp v 0) u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (V0fun pp (weberPiM Y)) u := by
  have : V0fun pp (weberPiM Y) = fun v => pp v 0 * weberV0sym (Y v) (deriv Y v) v :=
    funext (V0fun_weber pp Y)
  rw [this]; exact hP.mul (weberV0sym_contDiffAt hY)

/-- `M₀ = P₀ Ω² (a - Z b/2)` is `C^n` when `Y` is `C^{n+1}` and `P₀` is `C^n`. -/
lemma M0fun_contDiffAt {pp : ℝ → ℝ → ℝ} (hY : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Y u)
    (hP : ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => pp v 0) u) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (M0fun pp (weberPiM Y)) u := by
  have hY0 : ContDiffAt ℝ (n : WithTop ℕ∞) Y u := hY.of_le (by exact_mod_cast Nat.le_succ n)
  have hq : ContDiffAt ℝ (n : WithTop ℕ∞) (fun v => weberQ0 (Y v) v) u := by
    unfold weberQ0; exact ((hY0.pow 2).div_const 4).sub contDiffAt_id
  have : M0fun pp (weberPiM Y) = fun v => pp v 0 * (weberQ0 (Y v) v * weberV0sym (Y v) (deriv Y v) v) :=
    funext (M0fun_weber pp Y)
  rw [this]; exact hP.mul (hq.mul (weberV0sym_contDiffAt hY))

end Regularity


/-- info: 'FormalResearch.JacobiEigenvectors.Charts.odeFund_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms odeFund_const

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weberPiP_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weberPiP_zero

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weberPiM_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weberPiM_zero

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weberLanger0_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weberLanger0_sq_add

end FormalResearch.JacobiEigenvectors.Charts
