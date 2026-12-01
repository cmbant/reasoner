module

public import Mathlib
public import FormalResearch.Special.LangerHadamard

/-!
# FIVE-U package E7, part 99 (K3a): derivative bounds for the divided slope from the Hadamard integral

`hadInt w K c q = ∫₀¹ w t · K (c + t (q - c)) dt`, and `dslope F c q = hadInt 1 (F') c q` on a ball
(`dslope_eq_hadInt`).  This file gives, with all hypotheses on a ball `ball c ρ` (resp. `ball q ρ`):

* `k3_hadInt_bound`: `|hadInt w K c q| ≤ M` when `|w| ≤ 1` on `[0,1]` and `|K| ≤ M` on the ball;
* `k3_hadInt_swap`, `k3_hasDerivAt_c`: the centre-slot derivative of a Hadamard integral is `hadInt ((1 - t) w) K'`;
* `k3_dslope_comm`: `dslope F a b = dslope F b a`, so the centre slot of `dslope F · q` is the second slot of `dslope F q ·`;
* `k3_dslope_q_deriv1_bound`, `k3_dslope_q_deriv2_bound`: `|∂_q dslope F c q| ≤ M₂`, `|∂_q² dslope F c q| ≤ M₃`
  (`M_k` bounds `|F^{(k)}|` on the ball);
* `k3_dslope_c_deriv1_bound`: `|∂_c dslope F c q| ≤ M₂`.

The balls are the reason for the hypotheses: a derivative at `q` of the Hadamard integral with centre `c` needs
`F ∈ C^k` on `ball c ρ ∋ q`.  The chart application chooses a ball containing the working interval with margin.
Class: proved (no inputs beyond the stated hypotheses).
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.Special

/-- Substitution `t ↦ 1 - t` swaps the two arguments of the Hadamard integral. -/
lemma k3_hadInt_swap (w K : ℝ → ℝ) (c q : ℝ) :
    hadInt w K c q = hadInt (fun t => w (1 - t)) K q c := by
  unfold hadInt
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ => w s * K (c + s * (q - c))) (1 : ℝ)
    (a := 0) (b := 1)
  norm_num at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only
  rw [show c + (1 - t) * (q - c) = q + t * (c - q) by ring]

/-- Bound for a Hadamard integral: `|w| ≤ 1` on `[0,1]` and `|K| ≤ M` on the ball give `|hadInt w K c q| ≤ M`. -/
lemma k3_hadInt_bound {w K : ℝ → ℝ} {c ρ q M : ℝ} (hw1 : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ 1)
    (hKM : ∀ s ∈ ball c ρ, |K s| ≤ M) (hq : q ∈ ball c ρ) :
    |hadInt w K c q| ≤ M := by
  unfold hadInt
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w t * K (c + t * (q - c))‖ ≤ M := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    calc |w t| * |K (c + t * (q - c))| ≤ 1 * M :=
          mul_le_mul (hw1 t ht') (hKM _ (hadInt_mem_ball hq ht')) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at h
  simpa using h

/-- Centre-slot derivative of a Hadamard integral: `∂_c hadInt w K c q = hadInt ((1 - t) w) K' c q`. -/
lemma k3_hasDerivAt_c {w K : ℝ → ℝ} {c ρ q : ℝ} (hw : Continuous w)
    (hK : ContDiffOn ℝ 1 K (ball q ρ)) (hc : c ∈ ball q ρ) :
    HasDerivAt (fun c' => hadInt w K c' q) (hadInt (fun t => (1 - t) * w t) (deriv K) c q) c := by
  have hw' : Continuous (fun t => w (1 - t)) := hw.comp (continuous_const.sub continuous_id)
  have heq : (fun c' => hadInt w K c' q) = hadInt (fun t => w (1 - t)) K q :=
    funext fun c' => k3_hadInt_swap w K c' q
  rw [heq]
  have h := hasDerivAt_hadInt hw' hK hc
  convert h using 1
  rw [k3_hadInt_swap]
  congr 1
  funext t
  ring_nf

/-- The divided slope is symmetric. -/
lemma k3_dslope_comm (F : ℝ → ℝ) (a b : ℝ) : dslope F a b = dslope F b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [dslope_of_ne F (Ne.symm h), dslope_of_ne F h, slope_comm]

/-- The first `q`-derivative of `dslope F c` on a ball is `hadInt t F''`, pointwise on the ball. -/
lemma k3_dslope_hasDerivAt_q {F : ℝ → ℝ} {c ρ : ℝ} (hF : ContDiffOn ℝ 2 F (ball c ρ)) {x : ℝ} (hx : x ∈ ball c ρ) :
    HasDerivAt (dslope F c) (hadInt (fun t => t * 1) (deriv (deriv F)) c x) x := by
  have hF1 : ContDiffOn ℝ 1 F (ball c ρ) := hF.of_le (by norm_num)
  have hK1 : ContDiffOn ℝ 1 (deriv F) (ball c ρ) := hF.deriv_of_isOpen isOpen_ball (by norm_num)
  have h := hasDerivAt_hadInt (w := fun _ => 1) continuous_const hK1 hx
  refine h.congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => dslope_eq_hadInt hF1 hy

/-- `|∂_q dslope F c q| ≤ M₂` where `|F''| ≤ M₂` on the ball. -/
theorem k3_dslope_q_deriv1_bound {F : ℝ → ℝ} {c ρ q M : ℝ} (hF : ContDiffOn ℝ 2 F (ball c ρ))
    (hM : ∀ s ∈ ball c ρ, |deriv (deriv F) s| ≤ M) (hq : q ∈ ball c ρ) :
    |deriv (dslope F c) q| ≤ M := by
  rw [(k3_dslope_hasDerivAt_q hF hq).deriv]
  refine k3_hadInt_bound (w := fun t => t * 1) (fun t ht => ?_) hM hq
  rw [mul_one, abs_of_nonneg ht.1]
  exact ht.2

/-- `|∂_q² dslope F c q| ≤ M₃` where `|F'''| ≤ M₃` on the ball. -/
theorem k3_dslope_q_deriv2_bound {F : ℝ → ℝ} {c ρ q M : ℝ} (hF : ContDiffOn ℝ 3 F (ball c ρ))
    (hM : ∀ s ∈ ball c ρ, |deriv (deriv (deriv F)) s| ≤ M) (hq : q ∈ ball c ρ) :
    |deriv (deriv (dslope F c)) q| ≤ M := by
  have hF2 : ContDiffOn ℝ 2 F (ball c ρ) := hF.of_le (by norm_num)
  have hK1 : ContDiffOn ℝ 2 (deriv F) (ball c ρ) := hF.deriv_of_isOpen isOpen_ball (by norm_num)
  have hK2 : ContDiffOn ℝ 1 (deriv (deriv F)) (ball c ρ) := hK1.deriv_of_isOpen isOpen_ball (by norm_num)
  have hev : deriv (dslope F c) =ᶠ[𝓝 q] hadInt (fun t => t * 1) (deriv (deriv F)) c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun x hx => (k3_dslope_hasDerivAt_q hF2 hx).deriv
  rw [hev.deriv_eq]
  have h := hasDerivAt_hadInt (w := fun t => t * 1) (continuous_id.mul continuous_const) hK2 hq
  rw [h.deriv]
  refine k3_hadInt_bound (w := fun t => t * (t * 1)) (fun t ht => ?_) hM hq
  rw [mul_one, abs_of_nonneg (mul_nonneg ht.1 ht.1)]
  nlinarith [ht.1, ht.2]

/-- `|∂_c dslope F c q| ≤ M₂` (centre slot, by symmetry of the divided slope). -/
theorem k3_dslope_c_deriv1_bound {F : ℝ → ℝ} {c ρ q M : ℝ} (hF : ContDiffOn ℝ 2 F (ball q ρ))
    (hM : ∀ s ∈ ball q ρ, |deriv (deriv F) s| ≤ M) (hc : c ∈ ball q ρ) :
    |deriv (fun c' => dslope F c' q) c| ≤ M := by
  have e : (fun c' => dslope F c' q) = dslope F q := funext fun c' => k3_dslope_comm F c' q
  rw [e]
  exact k3_dslope_q_deriv1_bound hF hM hc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_hadInt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_hadInt_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_hasDerivAt_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_hasDerivAt_c

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_dslope_q_deriv1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_dslope_q_deriv1_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_dslope_q_deriv2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_dslope_q_deriv2_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_dslope_c_deriv1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_dslope_c_deriv1_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_dslope_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_dslope_comm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_hadInt_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_hadInt_swap

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
