module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberLadder
public import FormalResearch.JacobiEigenvectors.Charts.ODEFlowParam

/-!
# Paper J, charts: the Weber flow `wFlow` and its second-order Taylor formula in the time variable

`wFlow Z V h = odeFund (qWeb Z V h) _ 0` is the fundamental matrix of the Weber ODE `y'' = ((Z + h s)²/4 - V) y`
(`lem:cha-weber-ladder`).  This file proves

* `taylor2_chain`: a third-order Taylor bound along a `HasDerivAt` chain (no continuity of the third derivative);
* `weber_taylor_entries`: `wFlow Z V h (x₀ + δ) = (I + δ B + δ²(B' + B²)/2) wFlow Z V h x₀ + O(|δ|³)`, entrywise,
  with a constant depending only on bounds `|Z| ≤ B_Z`, `|V| ≤ B_V`, `|x₀| ≤ S₀` (and `|h|, |δ| ≤ 1`).

It is the step of `weber_symbolExpOn` that moves the end point `s_+(u,h)` of the propagator to an
`h`-independent base point.
-/

@[expose] public section

noncomputable section

open Set

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

/-- One step of the iterated mean-value bound: `g(0) = 0` and `|g'(s)| ≤ c |s|^k` on `|s| ≤ |t|` give
`|g(t)| ≤ c |t|^{k+1}`. -/
lemma bd_step {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (h0 : g 0 = 0) {t c : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (hb : ∀ s, |s| ≤ |t| → |g' s| ≤ c * |s| ^ k) : |g t| ≤ c * |t| ^ (k + 1) := by
  have hmem : ∀ x ∈ Metric.closedBall (0 : ℝ) |t|, |x| ≤ |t| := fun x hx => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Metric.closedBall (0 : ℝ) |t|)
    (C := c * |t| ^ k) (fun x _ => (hg x).differentiableAt)
    (fun x hx => by
      rw [(hg x).deriv, Real.norm_eq_abs]
      exact (hb x (hmem x hx)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg x) (hmem x hx) k) hc))
    (convex_closedBall _ _) (Metric.mem_closedBall_self (abs_nonneg t))
    (show t ∈ Metric.closedBall (0 : ℝ) |t| by simp [Metric.mem_closedBall, dist_zero_right])
  simp only [Real.norm_eq_abs, h0, sub_zero, sub_zero] at hmv
  calc |g t| ≤ c * |t| ^ k * |t| := hmv
    _ = c * |t| ^ (k + 1) := by ring

/-- **Third-order Taylor bound** along a `HasDerivAt` chain `f → f₁ → f₂ → f₃`. -/
lemma taylor2_chain {f f1 f2 f3 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x, HasDerivAt f1 (f2 x) x) (hf2 : ∀ x, HasDerivAt f2 (f3 x) x) (x0 δ B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ t, |t| ≤ |δ| → |f3 (x0 + t)| ≤ B) :
    |f (x0 + δ) - (f x0 + f1 x0 * δ + f2 x0 * δ ^ 2 / 2)| ≤ B * |δ| ^ 3 := by
  -- `φ2 t = f₂(x₀ + t) - f₂(x₀)`
  have d2 : ∀ t, HasDerivAt (fun t => f2 (x0 + t) - f2 x0) (f3 (x0 + t)) t := fun t =>
    ((hf2 (x0 + t)).comp_const_add x0 t).sub_const _
  have b2 : ∀ s, |s| ≤ |δ| → |f2 (x0 + s) - f2 x0| ≤ B * |s| ^ 1 := fun s hs =>
    bd_step (g := fun t => f2 (x0 + t) - f2 x0) d2 (by simp) (k := 0) hB0
      (fun r hr => by simpa using hB r (hr.trans hs))
  have d1 : ∀ t, HasDerivAt (fun t => f1 (x0 + t) - f1 x0 - f2 x0 * t) (f2 (x0 + t) - f2 x0) t := fun t => by
    have h1 := ((hf1 (x0 + t)).comp_const_add x0 t).sub_const (f1 x0)
    have h2 := ((hasDerivAt_id t).const_mul (f2 x0))
    exact (h1.sub h2).congr_deriv (by ring)
  have b1 : ∀ s, |s| ≤ |δ| → |f1 (x0 + s) - f1 x0 - f2 x0 * s| ≤ B * |s| ^ 2 := fun s hs =>
    bd_step (g := fun t => f1 (x0 + t) - f1 x0 - f2 x0 * t) d1 (by simp) hB0
      (fun r hr => b2 r (hr.trans hs))
  have d0 : ∀ t, HasDerivAt (fun t => f (x0 + t) - f x0 - f1 x0 * t - f2 x0 * t ^ 2 / 2)
      (f1 (x0 + t) - f1 x0 - f2 x0 * t) t := fun t => by
    have h1 := ((hf (x0 + t)).comp_const_add x0 t).sub_const (f x0)
    have h2 := ((hasDerivAt_id t).const_mul (f1 x0))
    have h3 := (((hasDerivAt_pow 2 t).const_mul (f2 x0)).div_const 2)
    refine (h1.sub h2 |>.sub h3).congr_deriv ?_
    simp; ring
  have := bd_step (g := fun t => f (x0 + t) - f x0 - f1 x0 * t - f2 x0 * t ^ 2 / 2) d0 (by simp) (k := 2) hB0
    (t := δ) (fun r hr => b1 r hr)
  have e : f (x0 + δ) - (f x0 + f1 x0 * δ + f2 x0 * δ ^ 2 / 2) =
      f (x0 + δ) - f x0 - f1 x0 * δ - f2 x0 * δ ^ 2 / 2 := by ring
  rw [e]
  exact this

/-- The Weber flow: fundamental matrix of `y'' = ((Z + h s)²/4 - V) y`, normalised at `s = 0`. -/
def wFlow (Z V h : ℝ) : ℝ → M2 := odeFund (qWeb Z V h) (continuous_qWeb Z V h) 0

lemma wFlow_hasDerivAt (Z V h : ℝ) (c : Fin 2) (s : ℝ) :
    HasDerivAt (fun t => wFlow Z V h t 0 c) (wFlow Z V h s 1 c) s ∧
      HasDerivAt (fun t => wFlow Z V h t 1 c) (qWeb Z V h s * wFlow Z V h s 0 c) s :=
  odeFund_hasDerivAt (qWeb Z V h) (continuous_qWeb Z V h) 0 c s

lemma wFlow_zero (Z V h : ℝ) : wFlow Z V h 0 = 1 := odeFund_self _ _ _

lemma wFlow_zero_entry (Z V h : ℝ) (i j : Fin 2) : wFlow Z V h 0 i j = if i = j then 1 else 0 := by
  rw [wFlow_zero, Matrix.one_apply]

lemma wFlow_forced (Z V h : ℝ) (c : Fin 2) :
    ForcedODE (qWeb Z V h) (fun _ => 0) (fun t => wFlow Z V h t 0 c) (fun t => wFlow Z V h t 1 c) :=
  fun s => ⟨(wFlow_hasDerivAt Z V h c s).1, by simpa using (wFlow_hasDerivAt Z V h c s).2⟩

lemma hasDerivAt_qWeb (Z V h s : ℝ) : HasDerivAt (qWeb Z V h) (h * (Z + h * s) / 2) s := by
  have := ((((hasDerivAt_id s).const_mul h).const_add Z).pow 2).div_const 4 |>.sub_const V
  refine this.congr_deriv ?_
  simp; ring

lemma hasDerivAt_qWeb' (Z h s : ℝ) : HasDerivAt (fun s => h * (Z + h * s) / 2) (h ^ 2 / 2) s := by
  have := ((((hasDerivAt_id s).const_mul h).const_add Z).const_mul h).div_const 2
  refine this.congr_deriv ?_
  simp; ring

lemma qWeb_abs_le {Z V h s BZ BV S : ℝ} (hZ : |Z| ≤ BZ) (hV : |V| ≤ BV) (hh : |h| ≤ 1) (hs : |s| ≤ S) : |qWeb Z V h s| ≤ (BZ + S) ^ 2 / 4 + BV := by
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have h1 : |Z + h * s| ≤ BZ + S := by
    calc |Z + h * s| ≤ |Z| + |h * s| := abs_add_le _ _
      _ ≤ BZ + S := add_le_add hZ (by
          rw [abs_mul]; nlinarith only [hh, hs, abs_nonneg h, abs_nonneg s])
  unfold qWeb
  calc |(Z + h * s) ^ 2 / 4 - V| ≤ |(Z + h * s) ^ 2 / 4| + |V| := abs_sub _ _
    _ ≤ (BZ + S) ^ 2 / 4 + BV := by
        refine add_le_add ?_ hV
        have e : |(Z + h * s) ^ 2 / 4| = (Z + h * s) ^ 2 / 4 := abs_of_nonneg (by positivity)
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [e]
        rw [sq_abs] at this
        linarith

lemma abs_Zhs_le {Z h s BZ S : ℝ} (hZ : |Z| ≤ BZ) (hh : |h| ≤ 1) (hs : |s| ≤ S) : |Z + h * s| ≤ BZ + S := by
  calc |Z + h * s| ≤ |Z| + |h * s| := abs_add_le _ _
    _ ≤ BZ + S := add_le_add hZ (by
        rw [abs_mul]; nlinarith only [hh, hs, abs_nonneg h, abs_nonneg s])

lemma abs_dq_le {Z h s BZ S : ℝ} (hZ : |Z| ≤ BZ) (hh : |h| ≤ 1) (hs : |s| ≤ S) :
    |h * (Z + h * s) / 2| ≤ (BZ + S) / 2 := by
  have h1 := abs_Zhs_le hZ hh hs
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  rw [abs_div, abs_mul]
  norm_num
  nlinarith only [h1, hh, abs_nonneg h, abs_nonneg (Z + h * s)]

/-- **Taylor formula in the time variable for the Weber flow.**  Entrywise, with a constant depending only
on `B_Z, B_V, S₀`. -/
theorem weber_taylor_entries (BZ BV S0 : ℝ) (hBZ : 0 ≤ BZ) (hBV : 0 ≤ BV) (hS0 : 0 ≤ S0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z V h x0 δ : ℝ) (c : Fin 2), |Z| ≤ BZ → |V| ≤ BV → |h| ≤ 1 → |x0| ≤ S0 →
      |δ| ≤ 1 →
      |wFlow Z V h (x0 + δ) 0 c - (wFlow Z V h x0 0 c + wFlow Z V h x0 1 c * δ +
          qWeb Z V h x0 * wFlow Z V h x0 0 c * δ ^ 2 / 2)| ≤ C * |δ| ^ 3 ∧
      |wFlow Z V h (x0 + δ) 1 c - (wFlow Z V h x0 1 c + qWeb Z V h x0 * wFlow Z V h x0 0 c * δ +
          (h * (Z + h * x0) / 2 * wFlow Z V h x0 0 c + qWeb Z V h x0 * wFlow Z V h x0 1 c) * δ ^ 2 / 2)|
        ≤ C * |δ| ^ 3 := by
  set S := S0 + 1 with hS
  set Q := (BZ + S) ^ 2 / 4 + BV with hQ
  set Q1 := (BZ + S) / 2 with hQ1
  set Gp := gronwallBound 1 (1 + Q) 0 S with hGp
  have hSn : 0 ≤ S := by positivity
  have hQn : 0 ≤ Q := by positivity
  have hQ1n : 0 ≤ Q1 := by positivity
  have hGpn : 0 ≤ Gp := gronwallBound_nonneg zero_le_one (by linarith) le_rfl hSn
  set C := Gp * (Q1 + Q + 1 / 2 + 2 * Q1 + Q ^ 2) with hC
  have hCn : 0 ≤ C := by positivity
  refine ⟨C, hCn, ?_⟩
  intro Z V h x0 δ c hZ hV hh hx0 hδ
  -- bounds on the segment
  have hseg : ∀ t, |t| ≤ |δ| → |x0 + t| ≤ S := fun t ht => by
    calc |x0 + t| ≤ |x0| + |t| := abs_add_le _ _
      _ ≤ S0 + 1 := add_le_add hx0 (ht.trans hδ)
  have hq : ∀ s, |s| ≤ S → |qWeb Z V h s| ≤ Q := fun s hs => qWeb_abs_le hZ hV hh hs
  have hb := ode_bound (wFlow_forced Z V h c) (Q := Q) (F := 0) (S := S) (d := 1) hq (fun s _ => by simp)
    (by rw [wFlow_zero_entry]; fin_cases c <;> simp)
    (by rw [wFlow_zero_entry]; fin_cases c <;> simp) hQn le_rfl zero_le_one
  have hy : ∀ s, |s| ≤ S → |wFlow Z V h s 0 c| ≤ Gp := fun s hs => (hb s hs).1
  have hy' : ∀ s, |s| ≤ S → |wFlow Z V h s 1 c| ≤ Gp := fun s hs => (hb s hs).2
  have hdq : ∀ s, |s| ≤ S → |h * (Z + h * s) / 2| ≤ Q1 := fun s hs => abs_dq_le hZ hh hs
  have dy := fun s => (wFlow_hasDerivAt Z V h c s).1
  have dy' := fun s => (wFlow_hasDerivAt Z V h c s).2
  have dq := hasDerivAt_qWeb Z V h
  have dq' := hasDerivAt_qWeb' Z h
  constructor
  · -- row 0: chain y → y' → q y → q' y + q y'
    have hf2 : ∀ s, HasDerivAt (fun t => qWeb Z V h t * wFlow Z V h t 0 c)
        (h * (Z + h * s) / 2 * wFlow Z V h s 0 c + qWeb Z V h s * wFlow Z V h s 1 c) s :=
      fun s => (dq s).mul (dy s)
    refine (taylor2_chain (f := fun t => wFlow Z V h t 0 c) (f1 := fun t => wFlow Z V h t 1 c)
      (f2 := fun t => qWeb Z V h t * wFlow Z V h t 0 c)
      (f3 := fun t => h * (Z + h * t) / 2 * wFlow Z V h t 0 c + qWeb Z V h t * wFlow Z V h t 1 c)
      dy dy' hf2 x0 δ C hCn (fun t ht => ?_)).trans_eq' ?_
    · have hs := hseg t ht
      calc _ ≤ |h * (Z + h * (x0 + t)) / 2 * wFlow Z V h (x0 + t) 0 c| +
            |qWeb Z V h (x0 + t) * wFlow Z V h (x0 + t) 1 c| := abs_add_le _ _
        _ ≤ Q1 * Gp + Q * Gp := by
            refine add_le_add ?_ ?_
            · rw [abs_mul]; exact mul_le_mul (hdq _ hs) (hy _ hs) (abs_nonneg _) hQ1n
            · rw [abs_mul]; exact mul_le_mul (hq _ hs) (hy' _ hs) (abs_nonneg _) hQn
        _ ≤ C := by
            rw [hC]; nlinarith only [hGpn, hQ1n, hQn, sq_nonneg Q, mul_nonneg hGpn hQ1n, mul_nonneg hGpn hQn,
              mul_nonneg hGpn (sq_nonneg Q)]
    · rfl
  · -- row 1
    have hf2 : ∀ s, HasDerivAt (fun t => h * (Z + h * t) / 2 * wFlow Z V h t 0 c + qWeb Z V h t * wFlow Z V h t 1 c)
        (h ^ 2 / 2 * wFlow Z V h s 0 c + h * (Z + h * s) / 2 * wFlow Z V h s 1 c +
          (h * (Z + h * s) / 2 * wFlow Z V h s 1 c + qWeb Z V h s * (qWeb Z V h s * wFlow Z V h s 0 c))) s :=
      fun s => ((dq' s).mul (dy s)).add ((dq s).mul (dy' s))
    refine (taylor2_chain (f := fun t => wFlow Z V h t 1 c)
      (f1 := fun t => qWeb Z V h t * wFlow Z V h t 0 c)
      (f2 := fun t => h * (Z + h * t) / 2 * wFlow Z V h t 0 c + qWeb Z V h t * wFlow Z V h t 1 c)
      (f3 := fun t => h ^ 2 / 2 * wFlow Z V h t 0 c + h * (Z + h * t) / 2 * wFlow Z V h t 1 c +
          (h * (Z + h * t) / 2 * wFlow Z V h t 1 c + qWeb Z V h t * (qWeb Z V h t * wFlow Z V h t 0 c)))
      dy' (fun s => (dq s).mul (dy s)) hf2 x0 δ C hCn (fun t ht => ?_)).trans_eq' ?_
    · have hs := hseg t ht
      have h2 : |h ^ 2 / 2| ≤ 1 / 2 := by
        have p := pow_le_one₀ (n := 2) (abs_nonneg h) hh
        rw [abs_div, abs_pow, abs_two]; linarith
      have t1 : |h ^ 2 / 2 * wFlow Z V h (x0 + t) 0 c| ≤ 1 / 2 * Gp :=
        by rw [abs_mul]; exact mul_le_mul h2 (hy _ hs) (abs_nonneg _) (by norm_num)
      have t2 : |h * (Z + h * (x0 + t)) / 2 * wFlow Z V h (x0 + t) 1 c| ≤ Q1 * Gp :=
        by rw [abs_mul]; exact mul_le_mul (hdq _ hs) (hy' _ hs) (abs_nonneg _) hQ1n
      have t3 : |qWeb Z V h (x0 + t) * (qWeb Z V h (x0 + t) * wFlow Z V h (x0 + t) 0 c)| ≤ Q * (Q * Gp) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hq _ hs) (mul_le_mul (hq _ hs) (hy _ hs) (abs_nonneg _) hQn) (by positivity) hQn
      calc _ ≤ |h ^ 2 / 2 * wFlow Z V h (x0 + t) 0 c| + |h * (Z + h * (x0 + t)) / 2 * wFlow Z V h (x0 + t) 1 c| +
            (|h * (Z + h * (x0 + t)) / 2 * wFlow Z V h (x0 + t) 1 c| +
              |qWeb Z V h (x0 + t) * (qWeb Z V h (x0 + t) * wFlow Z V h (x0 + t) 0 c)|) := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            · exact abs_add_le _ _
            · exact abs_add_le _ _
        _ ≤ C := by
            rw [hC]; nlinarith only [t1, t2, t3, hGpn, hQ1n, hQn, mul_nonneg hGpn hQ1n, mul_nonneg hGpn hQn,
              mul_nonneg hGpn (sq_nonneg Q)]
    · rfl

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_taylor_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.weber_taylor_entries

end FormalResearch.JacobiEigenvectors.Charts
