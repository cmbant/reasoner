module

public import FormalResearch.ModularBootstrap.Spin.SpinZSzF12Diff

/-!
# SPIN-Z: quadratic bound `eq:K29` and far-regime antitonicity from `SpinZEnclosures` (`spinnotes:K4a`)

Paper II `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.4a
(`spinnotes:K4a`), `eq:K29`:
from `iteratedDeriv 2 (szF12 kappaStar) Δ < -(1176 / 10)` on `[0, 4 / 1000]` (field `k4a_quad` of
`SpinZEnclosures`), deduce
`szF12 kappaStar Δ - szD0 * Δ ≤ -(588 / 10) * Δ ^ 2` for all `Δ ∈ [0, 4 / 1000]`.

The strict bound on `iteratedDeriv 2 (szF12 kappaStar) Δ = deriv (deriv (szF12 kappaStar)) Δ`
forces `deriv (szF12 kappaStar)` to be differentiable at each point of `[0, 4 / 1000]`, while
`SpinZSzF12Diff` provides ordinary differentiability of `szF12 kappaStar` on
`(-kappaStar / 2, kappaStar / 2) ⊇ [0, 4 / 1000]` and `deriv (szF12 kappaStar) 0 = szD0`.
Two applications of `antitoneOn_of_deriv_nonpos` (first to `Δ ↦ deriv f Δ + 117.6 Δ`, then to
`Δ ↦ f Δ - f 0 - d_0 Δ + 58.8 Δ²`) together with `szF12_kappaStar_zero` yield `eq:K29`.

Also derived from `SpinZSzF12Diff` and `E.k4a_far`: on any convex subset (in particular on the
interval `[72 / 1000, (κ - 4 * (8 / 100) ^ 2) / 2]`) of `[72 / 1000, κ / 2)` where
`btOf κ Δ ≥ 8 / 100`, `szF12 κ` is antitone (and strictly decreasing with slope `≤ -1 / 2`).
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Elementary lower bounds on `xiStar` and `kappaStar` -/

lemma one_eighth_lt_xiStar : (1 / 8 : ℝ) < xiStar := by
  have hexp1 : Real.exp 1 < 4 := by
    linarith [Real.exp_one_lt_d9]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hsqrt2 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have harsinh : (1 / 2 : ℝ) < Real.arsinh 1 := by
    change (1 / 2 : ℝ) < Real.log (1 + √(1 + 1 ^ 2))
    have hlt : Real.exp (1 / 2 : ℝ) < 1 + √(1 + 1 ^ 2) := by
      norm_num
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hlt
    rwa [Real.log_exp] at hlog
  unfold xiStar
  have hpi4 : π < 4 := Real.pi_lt_four
  rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
  nlinarith [Real.pi_pos]

lemma one_sixteenth_lt_kappaStar : (1 / 16 : ℝ) < kappaStar := by
  unfold kappaStar
  nlinarith [one_eighth_lt_xiStar]

/-! ### General two-step monotonicity lemma -/

/-- Two-step monotonicity comparison from a strict upper bound on `iteratedDeriv 2`:
if `f` is differentiable at every point of `[0, b]` (`0 ≤ b`) and `iteratedDeriv 2 f x < -C` on
`[0, b]` with `0 < C`, then `f x - f 0 - deriv f 0 * x ≤ -(C / 2) * x ^ 2` for all
`x ∈ [0, b]`. -/
theorem quadratic_upper_of_iteratedDeriv_two_lt {f : ℝ → ℝ} {b C : ℝ}
    (hb : 0 ≤ b) (hC : 0 < C)
    (hf : ∀ x ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ f x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) b, iteratedDeriv 2 f x < -C) :
    ∀ x ∈ Icc (0 : ℝ) b, f x - f 0 - deriv f 0 * x ≤ -(C / 2) * x ^ 2 := by
  have h2' : ∀ x ∈ Icc (0 : ℝ) b, deriv (deriv f) x < -C := by
    intro x hx
    have := h2 x hx
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have hdiff_d : ∀ x ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ (deriv f) x := by
    intro x hx
    have hne : deriv (deriv f) x ≠ 0 := by linarith [h2' x hx]
    exact differentiableAt_of_deriv_ne_zero hne
  -- Step 1: `g x = deriv f x + C * x` is antitone on `[0, b]`.
  let g : ℝ → ℝ := fun x => deriv f x + C * x
  have hg_hasDeriv : ∀ x ∈ Icc (0 : ℝ) b, HasDerivAt g (deriv (deriv f) x + C) x := by
    intro x hx
    have h1 := (hdiff_d x hx).hasDerivAt
    have h2l : HasDerivAt (fun t : ℝ => C * t) C x := by
      simpa using (hasDerivAt_id x).const_mul C
    exact h1.add h2l
  have hg_anti : AntitoneOn g (Icc (0 : ℝ) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
      (fun x hx => (hg_hasDeriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg_hasDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Icc (0 : ℝ) b := interior_subset hx
    rw [(hg_hasDeriv x hx').deriv]
    linarith [h2' x hx']
  have hg_le : ∀ x ∈ Icc (0 : ℝ) b, deriv f x + C * x ≤ deriv f 0 := by
    intro x hx
    have h := hg_anti (left_mem_Icc.mpr hb) hx hx.1
    dsimp only [g] at h
    linarith
  -- Step 2: `h x = f x - f 0 - deriv f 0 * x + (C / 2) * x ^ 2` is antitone on `[0, b]`.
  let h : ℝ → ℝ := fun x => f x - f 0 - deriv f 0 * x + C / 2 * x ^ 2
  have hh_hasDeriv : ∀ x ∈ Icc (0 : ℝ) b, HasDerivAt h (deriv f x - deriv f 0 + C * x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => f t - f 0) (deriv f x) x :=
      (hf x hx).hasDerivAt.sub_const (f 0)
    have h2l : HasDerivAt (fun t : ℝ => deriv f 0 * t) (deriv f 0) x := by
      simpa using (hasDerivAt_id x).const_mul (deriv f 0)
    have h3 : HasDerivAt (fun t : ℝ => C / 2 * t ^ 2) (C * x) x := by
      have hp := ((hasDerivAt_id' x).pow 2).const_mul (C / 2)
      refine hp.congr_deriv ?_
      ring
    exact (h1.sub h2l).add h3
  have hh_anti : AntitoneOn h (Icc (0 : ℝ) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
      (fun x hx => (hh_hasDeriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh_hasDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Icc (0 : ℝ) b := interior_subset hx
    rw [(hh_hasDeriv x hx').deriv]
    linarith [hg_le x hx']
  intro x hx
  have hle := hh_anti (left_mem_Icc.mpr hb) hx hx.1
  dsimp only [h] at hle
  linarith

/-! ### `eq:K29` (`spinnotes:K4a`(1)) -/

/-- **`eq:K29`** (`spinnotes:K4a`(1)): from the curvature bound
`iteratedDeriv 2 (szF12 kappaStar) Δ < -(1176 / 10)` on `[0, 4 / 1000]`,
`szF12 kappaStar Δ - szD0 * Δ ≤ -(588 / 10) * Δ ^ 2` for all `Δ ∈ [0, 4 / 1000]`. -/
theorem szF12_k29_of_curvature
    (h : ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000), iteratedDeriv 2 (szF12 kappaStar) Δ < -(1176 / 10)) :
    ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000),
      szF12 kappaStar Δ - szD0 * Δ ≤ -(588 / 10) * Δ ^ 2 := by
  have hk := one_sixteenth_lt_kappaStar
  have hdiff : ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000), DifferentiableAt ℝ (szF12 kappaStar) Δ := by
    intro Δ hΔ
    exact differentiableAt_szF12 ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩
  have hquad := quadratic_upper_of_iteratedDeriv_two_lt
    (b := (4 / 1000 : ℝ)) (C := (1176 / 10 : ℝ)) (by norm_num) (by norm_num) hdiff h
  intro Δ hΔ
  have h1 := hquad Δ hΔ
  rw [szF12_kappaStar_zero, sub_zero, deriv_szF12_kappaStar_zero] at h1
  linarith

/-- **`eq:K29`** (`spinnotes:K4a`(1)) directly from a `SpinZEnclosures` record (`E.k4a_quad`). -/
theorem szF12_k29 (E : SpinZEnclosures) :
    ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000),
      szF12 kappaStar Δ - szD0 * Δ ≤ -(588 / 10) * Δ ^ 2 :=
  szF12_k29_of_curvature E.k4a_quad

/-! ### Far-regime antitonicity from `k4a_far` (`spinnotes:K4a`(2)) -/

/-- From `E.k4a_far`'s slope clause and differentiability of `szF12 κ`,
`Δ ↦ szF12 κ Δ + (1 / 2) * Δ` is antitone on every convex subset `S ⊆ [72 / 1000, κ / 2)`
on which `btOf κ Δ ≥ 8 / 100` (`spinnotes:K4a`(2)). -/
theorem szF12_k4a_far_slope_antitoneOn (E : SpinZEnclosures)
    {κ : ℝ} (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar)
    {S : Set ℝ} (hS_conv : Convex ℝ S) (hS_sub : S ⊆ Ico (72 / 1000 : ℝ) (κ / 2))
    (hbt : ∀ Δ ∈ S, (8 / 100 : ℝ) ≤ btOf κ Δ) :
    AntitoneOn (fun Δ : ℝ => szF12 κ Δ + (1 / 2) * Δ) S := by
  have hk_pos : 0 < κ := by linarith [one_sixteenth_lt_kappaStar, hκ.1]
  have hhas : ∀ Δ ∈ S, HasDerivAt (fun t : ℝ => szF12 κ t + (1 / 2) * t)
      (deriv (szF12 κ) Δ + 1 / 2) Δ := by
    intro Δ hΔ
    have hΔ_mem := hS_sub hΔ
    have hd : DifferentiableAt ℝ (szF12 κ) Δ :=
      differentiableAt_szF12 ⟨by linarith [hΔ_mem.1], hΔ_mem.2⟩
    have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t) (1 / 2) Δ := by
      simpa using (hasDerivAt_id Δ).const_mul (1 / 2 : ℝ)
    exact hd.hasDerivAt.add hlin
  refine antitoneOn_of_deriv_nonpos hS_conv
    (fun Δ hΔ => (hhas Δ hΔ).continuousAt.continuousWithinAt)
    (fun Δ hΔ => (hhas Δ (interior_subset hΔ)).differentiableAt.differentiableWithinAt)
    (fun Δ hΔ => ?_)
  have hΔ' : Δ ∈ S := interior_subset hΔ
  have hΔ_mem := hS_sub hΔ'
  rw [(hhas Δ hΔ').deriv]
  have hslope := (E.k4a_far.1 κ hκ Δ hΔ_mem.1 hΔ_mem.2).2.2 (hbt Δ hΔ')
  linarith

/-- From `E.k4a_far`'s slope clause and differentiability of `szF12 κ`, `szF12 κ` is antitone
on every convex subset `S ⊆ [72 / 1000, κ / 2)` on which `btOf κ Δ ≥ 8 / 100`
(`spinnotes:K4a`(2)). -/
theorem szF12_k4a_far_antitoneOn (E : SpinZEnclosures)
    {κ : ℝ} (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar)
    {S : Set ℝ} (hS_conv : Convex ℝ S) (hS_sub : S ⊆ Ico (72 / 1000 : ℝ) (κ / 2))
    (hbt : ∀ Δ ∈ S, (8 / 100 : ℝ) ≤ btOf κ Δ) :
    AntitoneOn (szF12 κ) S := by
  have hanti := szF12_k4a_far_slope_antitoneOn E hκ hS_conv hS_sub hbt
  intro a ha b hb hab
  have h := hanti ha hb hab
  linarith

/-- Specialisation of `szF12_k4a_far_antitoneOn` to the maximal far-regime interval
`[72 / 1000, (κ - 4 * (8 / 100) ^ 2) / 2]` where `btOf κ Δ ≥ 8 / 100` (`spinnotes:K4a`(2)). -/
theorem szF12_k4a_far_antitoneOn_Icc (E : SpinZEnclosures)
    {κ : ℝ} (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar) :
    AntitoneOn (szF12 κ) (Icc (72 / 1000 : ℝ) ((κ - 4 * (8 / 100) ^ 2) / 2)) := by
  refine szF12_k4a_far_antitoneOn E hκ (convex_Icc _ _) (fun Δ hΔ => ?_) (fun Δ hΔ => ?_)
  · exact ⟨hΔ.1, by linarith [hΔ.2]⟩
  · rw [btOf_eq_sqrt (by linarith [hΔ.2])]
    have hle : (8 / 100 : ℝ) ^ 2 ≤ (κ - 2 * Δ) / 4 := by linarith [hΔ.2]
    calc (8 / 100 : ℝ) = √((8 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √((κ - 2 * Δ) / 4) := Real.sqrt_le_sqrt hle

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.quadratic_upper_of_iteratedDeriv_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.quadratic_upper_of_iteratedDeriv_two_lt

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k29_of_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k29_of_curvature

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k29

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k4a_far_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k4a_far_antitoneOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k4a_far_antitoneOn_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_k4a_far_antitoneOn_Icc

end FormalResearch.ModularBootstrap.Spin.SpinZ
