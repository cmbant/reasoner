module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK3Bound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK3Jet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK2

/-!
# FIVE-U package E7, part 102 (K3 bound, headline): uniform bounds for the chart kernel near the tip

Headline `k3_chartKer_bounds`: there are `ρ > 0`, `c₀ ≥ 1` and `Cg ≥ 0` such that for every `UpperParams` `P`,
`c ≥ c₀` with `0 < delta P c < 1/4`, and `x, y ∈ [ξ* - ρ, ξ* + ρ]`:

* `|chartKer P c x y| ≤ Cg / c`,
* `|∂_y chartKer P c x y| ≤ Cg / c`, `|∂_y² chartKer P c x y| ≤ Cg / c`,
* `|∂_x chartKer P c x y| ≤ Cg / c`.

The four bounds are the inputs `pieceL_bound` needs for `g = chartKer P c x` on the tip window (value, first and second
`y`-derivative) and for `g = ∂_x chartKer P c · y` (value).  The mixed bounds `∂_y ∂_x chartKer` and
`∂_y² ∂_x chartKer` (the `g'`, `g''` of the `∂_x` kernel) are not in this file.

Route: `dslope (τ̂) y x = dslope τ y x + c⁻¹ dslope (Ψ∘τ) y x` at a centre where both are differentiable
(`k3_dslope_add_smul`), and `dslope_comm` moves the centre to `x` (for the `y`-slots).  The four bounds are then the
abstract log-difference bounds with `a = dslope τ c`, `b = dslope (Ψ∘τ) c` on the ball `ball c (3ρ)`, centre `c ∈ [ξ*-ρ, ξ*+ρ]`.
The window radius `m` comes from `tau_psi_jet_near_tip` (its `Mτ`, `MH` bounds), `exists_psiDelta_window` (the `Ψ_δ`
smoothness window) and continuity at `ξ*` (`langerTau ξ* = 0`, `langerTau' ξ* = 1`).
Class: proved (no inputs beyond `tau_psi_jet_near_tip`, `exists_psiDelta_window` and the Hadamard lemmas).
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Ramped

lemma k3_iter_two (F : ℝ → ℝ) : iteratedDeriv 2 F = deriv (deriv F) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

lemma k3_iter_three (F : ℝ → ℝ) : iteratedDeriv 3 F = deriv (deriv (deriv F)) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, k3_iter_two]

/-- The tip window: radius `m > 0` with the smoothness, lower slope and derivative bounds of `langerTau` and `Ψ_δ ∘ langerTau`
on `(ξ* - m, ξ* + m)`, uniformly in `δ ∈ (0, 1/4)`. -/
theorem k3_tip_window :
    ∃ m : ℝ, 0 < m ∧ ∃ Mt Mh : ℝ, 0 ≤ Mt ∧ 0 ≤ Mh ∧
      ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), 1 / 2 ≤ deriv langerTau y) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv langerTau y| ≤ Mt ∧
        |deriv (deriv langerTau) y| ≤ Mt ∧ |deriv (deriv (deriv langerTau)) y| ≤ Mt) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ContDiffOn ℝ 4 (fun s => psiDelta δ (langerTau s)) (Ioo (xiStar - m) (xiStar + m))) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ y ∈ Ioo (xiStar - m) (xiStar + m),
        |deriv (fun s => psiDelta δ (langerTau s)) y| ≤ Mh ∧
        |deriv (deriv (fun s => psiDelta δ (langerTau s))) y| ≤ Mh ∧
        |deriv (deriv (deriv (fun s => psiDelta δ (langerTau s)))) y| ≤ Mh) := by
  obtain ⟨τ0j, r, MH, hτ0j, hr, hr2, hf, hwin, ⟨Mτ, hMτ⟩, hMH⟩ := tau_psi_jet_near_tip
  obtain ⟨τ0p, hτ0p, hψ⟩ := exists_psiDelta_window
  have hpos : (0 : ℝ) < xiStar := xiStar_pos
  have hcontτ : ContinuousAt langerTau xiStar :=
    hf.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hd3 : ContDiffOn ℝ 3 (deriv langerTau) (Ioo (xiStar - 2 * r) (xiStar + 2 * r)) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hcontd : ContinuousAt (deriv langerTau) xiStar :=
    hd3.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  obtain ⟨s0, hs0, hb0⟩ := Metric.continuousAt_iff.1 hcontd (1 / 2) (by norm_num)
  obtain ⟨s1, hs1, hb1⟩ := Metric.continuousAt_iff.1 hcontτ τ0p hτ0p
  have hd0 : ∀ {x : ℝ}, dist x xiStar < s0 → 1 / 2 ≤ deriv langerTau x := by
    intro x hx
    have h := hb0 hx
    rw [hasDerivAt_langerTau_xiStar.deriv, Real.dist_eq] at h
    have := (abs_lt.mp h).1
    linarith
  have hτ0' : ∀ {x : ℝ}, dist x xiStar < s1 → |langerTau x| < τ0p := by
    intro x hx
    have h := hb1 hx
    rw [langerTau_xiStar, Real.dist_eq, sub_zero] at h
    exact h
  set m : ℝ := min r (min s0 s1) with hm
  have hmpos : 0 < m := lt_min hr (lt_min hs0 hs1)
  have hmr : m ≤ r := min_le_left _ _
  have hms0 : m ≤ s0 := (min_le_right _ _).trans (min_le_left _ _)
  have hms1 : m ≤ s1 := (min_le_right _ _).trans (min_le_right _ _)
  have hVmem : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), dist y xiStar < m := by
    intro y hy
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hVI : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), y ∈ Icc (xiStar - r) (xiStar + r) := by
    intro y hy
    have := hVmem y hy
    rw [Real.dist_eq, abs_lt] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsubV : Ioo (xiStar - m) (xiStar + m) ⊆ Ioo (xiStar - 2 * r) (xiStar + 2 * r) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨m, hmpos, max Mτ 0, max MH 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.mono hsubV |>.of_le (by norm_num)
  · intro y hy
    exact hd0 (lt_of_lt_of_le (hVmem y hy) hms0)
  · intro y hy
    refine ⟨?_, ?_, ?_⟩
    · have h := hMτ y (hVI y hy) 1 (by norm_num)
      rw [iteratedDeriv_one] at h
      exact h.trans (le_max_left _ _)
    · have h := hMτ y (hVI y hy) 2 (by norm_num)
      rw [k3_iter_two] at h
      exact h.trans (le_max_left _ _)
    · have h := hMτ y (hVI y hy) 3 (by norm_num)
      rw [k3_iter_three] at h
      exact h.trans (le_max_left _ _)
  · intro δ hδ0 hδ1
    have hgδ : ContDiffOn ℝ 4 (psiDelta δ) (Ioo (-τ0p) τ0p) := (hψ δ hδ0 hδ1).of_le le_top
    have hmaps : MapsTo langerTau (Ioo (xiStar - m) (xiStar + m)) (Ioo (-τ0p) τ0p) := by
      intro y hy
      exact abs_lt.mp (hτ0' (lt_of_lt_of_le (hVmem y hy) hms1))
    have hf4 : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)) := hf.mono hsubV
    exact hgδ.comp hf4 hmaps
  · intro δ hδ0 hδ1 y hy
    have hI := hVI y hy
    have h1 := hMH δ hδ0 hδ1 y hI 1 (by norm_num)
    have h2 := hMH δ hδ0 hδ1 y hI 2 (by norm_num)
    have h3 := hMH δ hδ0 hδ1 y hI 3 (by norm_num)
    rw [iteratedDeriv_one] at h1
    rw [k3_iter_two] at h2
    rw [k3_iter_three] at h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩

/-- Ball around a point of the tip set lies in the tip window. -/
lemma k3_ball_sub {m c y : ℝ} (hm : 0 < m) (hc : c ∈ Icc (xiStar - m / 5) (xiStar + m / 5))
    (hy : y ∈ ball c (3 * (m / 5))) : y ∈ Ioo (xiStar - m) (xiStar + m) := by
  obtain ⟨h1, h2⟩ := hc
  rw [mem_ball, Real.dist_eq, abs_lt] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- The four bounds for the log-difference kernel with fixed centre `c` and variable `q` in `ball c R`:
value, first and second `q`-derivative. -/
theorem k3_K_bounds {F G : ℝ → ℝ} {c R Mt Mh ε : ℝ}
    (hF3 : ContDiffOn ℝ 3 F (ball c R)) (hG3 : ContDiffOn ℝ 3 G (ball c R))
    (hFlow : ∀ s ∈ ball c R, 1 / 2 ≤ deriv F s)
    (hF0 : ∀ s ∈ ball c R, |deriv F s| ≤ Mt) (hF1 : ∀ s ∈ ball c R, |deriv (deriv F) s| ≤ Mt)
    (hF2 : ∀ s ∈ ball c R, |deriv (deriv (deriv F)) s| ≤ Mt)
    (hG0 : ∀ s ∈ ball c R, |deriv G s| ≤ Mh) (hG1 : ∀ s ∈ ball c R, |deriv (deriv G) s| ≤ Mh)
    (hG2 : ∀ s ∈ ball c R, |deriv (deriv (deriv G)) s| ≤ Mh)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεN : ε * Mh ≤ 1 / 4) :
    ∀ q ∈ ball c R,
      |Real.log (dslope F c q) - Real.log (dslope F c q + ε * dslope G c q)| ≤ 4 * (ε * Mh) ∧
      |deriv (fun s => Real.log (dslope F c s) - Real.log (dslope F c s + ε * dslope G c s)) q|
        ≤ 16 * ε * (Mt * Mh + Mh * Mt) ∧
      |deriv (deriv (fun s => Real.log (dslope F c s) - Real.log (dslope F c s + ε * dslope G c s))) q|
        ≤ 256 * ε * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
          (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh))) := by
  have hFf : ∀ s ∈ ball c R, 1 / 2 ≤ dslope F c s ∧ |dslope F c s| ≤ Mt ∧ |deriv (dslope F c) s| ≤ Mt ∧
      |deriv (deriv (dslope F c)) s| ≤ Mt ∧ DifferentiableAt ℝ (dslope F c) s ∧
      DifferentiableAt ℝ (deriv (dslope F c)) s := fun s hs =>
    k3_centre_facts hF3 hs hFlow hF0 hF1 hF2
  have hGf : ∀ s ∈ ball c R, |dslope G c s| ≤ Mh ∧ |deriv (dslope G c) s| ≤ Mh ∧
      |deriv (deriv (dslope G c)) s| ≤ Mh ∧ DifferentiableAt ℝ (dslope G c) s ∧
      DifferentiableAt ℝ (deriv (dslope G c)) s := fun s hs => by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ :=
      k3_centre_facts hG3 hs (fun s hs => (abs_le.mp (hG0 s hs)).1) hG0 hG1 hG2
    exact ⟨h1, h2, h3, h4, h5⟩
  intro q hq
  have hval := k3_chart_val (U := ball c R) (a := dslope F c) (b := dslope G c) (ε := ε) (N0 := Mh)
    hε1 hε (fun s hs => (hFf s hs).1) hεN (fun s hs => (hGf s hs).1) q hq
  have hd1 := k3_chart_d1 (U := ball c R) (a := dslope F c) (a1 := deriv (dslope F c))
    (b := dslope G c) (b1 := deriv (dslope G c)) (M0 := Mt) (M1 := Mt) (N0 := Mh) (N1 := Mh)
    hε1 hε (fun s hs => (hFf s hs).2.2.2.2.1.hasDerivAt) (fun s hs => (hGf s hs).2.2.2.1.hasDerivAt)
    (fun s hs => (hFf s hs).1) hεN (fun s hs => (hFf s hs).2.1) (fun s hs => (hFf s hs).2.2.1)
    (fun s hs => (hGf s hs).1) (fun s hs => (hGf s hs).2.1)
  have hd2 := k3_chart_d2 (U := ball c R) isOpen_ball (a := dslope F c) (a1 := deriv (dslope F c))
    (a2 := deriv (deriv (dslope F c))) (b := dslope G c) (b1 := deriv (dslope G c))
    (b2 := deriv (deriv (dslope G c))) (M0 := Mt) (M1 := Mt) (M2 := Mt) (N0 := Mh) (N1 := Mh) (N2 := Mh)
    hε1 hε (fun s hs => (hFf s hs).2.2.2.2.1.hasDerivAt) (fun s hs => (hFf s hs).2.2.2.2.2.hasDerivAt)
    (fun s hs => (hGf s hs).2.2.2.1.hasDerivAt) (fun s hs => (hGf s hs).2.2.2.2.hasDerivAt)
    (fun s hs => (hFf s hs).1) hεN (fun s hs => (hFf s hs).2.1) (fun s hs => (hFf s hs).2.2.1)
    (fun s hs => (hFf s hs).2.2.2.1) (fun s hs => (hGf s hs).1) (fun s hs => (hGf s hs).2.1)
    (fun s hs => (hGf s hs).2.2.1)
  refine ⟨hval, ?_, ?_⟩
  · rw [(hd1 q hq).1.deriv]
    exact (hd1 q hq).2
  · exact (hd2 q hq).2

/-- Identity at a fixed `x` (the `y`-slots after the symmetry of `dslope`). -/
lemma k3_chartKer_eq_centre_x (P : CutoffParams) (c : ℝ) {x : ℝ}
    (hxF : DifferentiableAt ℝ langerTau x)
    (hxG : DifferentiableAt ℝ (fun s => psiDelta (delta P c) (langerTau s)) x) :
    (fun y => chartKer P c x y) = fun y => Real.log (dslope langerTau x y) -
      Real.log (dslope langerTau x y + c⁻¹ * dslope (fun s => psiDelta (delta P c) (langerTau s)) x y) := by
  funext y
  have hT : dslope (fun s => langerTau s + c⁻¹ * psiDelta (delta P c) (langerTau s)) x y =
      dslope langerTau x y + c⁻¹ * dslope (fun s => psiDelta (delta P c) (langerTau s)) x y :=
    k3_dslope_add_smul hxF hxG
  have e1 : dslope langerTau y x = dslope langerTau x y := k3_dslope_comm langerTau y x
  have e2 : dslope (tauHat P c) y x = dslope (tauHat P c) x y := k3_dslope_comm _ y x
  have e3 : dslope (tauHat P c) x y = dslope langerTau x y + c⁻¹ * dslope (fun s => psiDelta (delta P c) (langerTau s)) x y := by
    rw [show tauHat P c = fun s => langerTau s + c⁻¹ * psiDelta (delta P c) (langerTau s) from rfl]
    exact hT
  unfold chartKer
  rw [e1, e2, e3]

/-- Identity at a fixed `y` (the `x`-slots, no symmetry needed). -/
lemma k3_chartKer_eq_centre_y (P : CutoffParams) (c : ℝ) {y : ℝ}
    (hyF : DifferentiableAt ℝ langerTau y)
    (hyG : DifferentiableAt ℝ (fun s => psiDelta (delta P c) (langerTau s)) y) :
    (fun x => chartKer P c x y) = fun x => Real.log (dslope langerTau y x) -
      Real.log (dslope langerTau y x + c⁻¹ * dslope (fun s => psiDelta (delta P c) (langerTau s)) y x) := by
  funext x
  have hT : dslope (fun s => langerTau s + c⁻¹ * psiDelta (delta P c) (langerTau s)) y x =
      dslope langerTau y x + c⁻¹ * dslope (fun s => psiDelta (delta P c) (langerTau s)) y x :=
    k3_dslope_add_smul hyF hyG
  unfold chartKer
  rw [show tauHat P c = fun s => langerTau s + c⁻¹ * psiDelta (delta P c) (langerTau s) from rfl]
  rw [hT]

/-- **Headline (K3 chart kernel bounds).** There are a radius `ρ > 0`, a threshold `c₀ ≥ 1` and a constant `Cg ≥ 0`
such that for every `UpperParams` `P`, every `c ≥ c₀` with `0 < delta P c < 1/4`, and all `x, y ∈ [ξ* - ρ, ξ* + ρ]`:
the value `|chartKer P c x y|`, the first and second `y`-derivatives, and the `x`-derivative of `chartKer P c · y` at `x`
are all bounded by `Cg / c`. -/
theorem k3_chartKer_bounds :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ P : UpperParams, ∀ c : ℝ, c₀ ≤ c → 0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 / 4 →
        ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ y ∈ Icc (xiStar - ρ) (xiStar + ρ),
          |chartKer P.toCutoffParams c x y| ≤ Cg / c ∧
          |deriv (fun y' => chartKer P.toCutoffParams c x y') y| ≤ Cg / c ∧
          |deriv (deriv (fun y' => chartKer P.toCutoffParams c x y')) y| ≤ Cg / c ∧
          |deriv (fun x' => chartKer P.toCutoffParams c x' y) x| ≤ Cg / c := by
  obtain ⟨m, hm, Mt, Mh, hMt, hMh, hV4, hVlow, hVτ, hVψ, hVψb⟩ := k3_tip_window
  set Cg : ℝ := 4 * Mh + 16 * (Mt * Mh + Mh * Mt) + 256 * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
    (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh))) with hCg
  have hQ : 0 ≤ Mt * Mh + Mh * Mt := add_nonneg (mul_nonneg hMt hMh) (mul_nonneg hMh hMt)
  have hP : 0 ≤ Mt * (Mt + Mh) := mul_nonneg hMt (add_nonneg hMt hMh)
  have hX : 0 ≤ (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
      (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh)) :=
    add_nonneg (mul_nonneg hQ hP) (mul_nonneg hQ (add_nonneg hP hP))
  have hA1 : 4 * Mh ≤ Cg := by rw [hCg]; nlinarith [hQ, hX]
  have hA2 : 16 * (Mt * Mh + Mh * Mt) ≤ Cg := by rw [hCg]; nlinarith [hX, hMh]
  have hA3 : 256 * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
      (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh))) ≤ Cg := by
    rw [hCg]; nlinarith [hQ, hMh]
  have hCg0 : 0 ≤ Cg := le_trans (by nlinarith [hMh]) hA1
  have key : ∀ A : ℝ, A ≤ Cg → ∀ c : ℝ, 0 < c → A * c⁻¹ ≤ Cg / c := fun A hA c hc => by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hA (inv_nonneg.2 hc.le)
  refine ⟨m / 5, div_pos hm (by norm_num), max 1 (4 * Mh), le_max_left _ _, Cg, hCg0, ?_⟩
  intro P c hc hδ0 hδ1 x hx y hy
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
  have hc4 : 4 * Mh ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  have hε : 0 < c⁻¹ := inv_pos.2 hc0
  have hε1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hεN : c⁻¹ * Mh ≤ 1 / 4 := by
    rw [inv_mul_le_iff₀ hc0]
    linarith
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hxV : x ∈ Ioo (xiStar - m) (xiStar + m) := ⟨by linarith, by linarith⟩
  have hyV : y ∈ Ioo (xiStar - m) (xiStar + m) := ⟨by linarith, by linarith⟩
  have hxmem : x ∈ Icc (xiStar - m / 5) (xiStar + m / 5) := ⟨hx1, hx2⟩
  have hymem : y ∈ Icc (xiStar - m / 5) (xiStar + m / 5) := ⟨hy1, hy2⟩
  have hxy : y ∈ ball x (3 * (m / 5)) := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hyx : x ∈ ball y (3 * (m / 5)) := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hxF : DifferentiableAt ℝ langerTau x :=
    ((hV4.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxV))
  have hyF : DifferentiableAt ℝ langerTau y :=
    ((hV4.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hyV))
  have hxG : DifferentiableAt ℝ (fun s => psiDelta (delta P.toCutoffParams c) (langerTau s)) x :=
    (((hVψ _ hδ0 hδ1).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxV))
  have hyG : DifferentiableAt ℝ (fun s => psiDelta (delta P.toCutoffParams c) (langerTau s)) y :=
    (((hVψ _ hδ0 hδ1).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hyV))
  -- the kernel with centre `x` (variable `y`) and centre `y` (variable `x`)
  have hKx := k3_K_bounds (F := langerTau) (G := fun s => psiDelta (delta P.toCutoffParams c) (langerTau s))
    (c := x) (R := 3 * (m / 5)) (Mt := Mt) (Mh := Mh) (ε := c⁻¹)
    ((hV4.mono (fun q hq => k3_ball_sub hm hxmem hq)).of_le (by norm_num))
    (((hVψ _ hδ0 hδ1).mono (fun q hq => k3_ball_sub hm hxmem hq)).of_le (by norm_num))
    (fun s hs => hVlow s (k3_ball_sub hm hxmem hs))
    (fun s hs => (hVτ s (k3_ball_sub hm hxmem hs)).1)
    (fun s hs => (hVτ s (k3_ball_sub hm hxmem hs)).2.1)
    (fun s hs => (hVτ s (k3_ball_sub hm hxmem hs)).2.2)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hxmem hs)).1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hxmem hs)).2.1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hxmem hs)).2.2)
    hε hε1 hεN
  have hKy := k3_K_bounds (F := langerTau) (G := fun s => psiDelta (delta P.toCutoffParams c) (langerTau s))
    (c := y) (R := 3 * (m / 5)) (Mt := Mt) (Mh := Mh) (ε := c⁻¹)
    ((hV4.mono (fun q hq => k3_ball_sub hm hymem hq)).of_le (by norm_num))
    (((hVψ _ hδ0 hδ1).mono (fun q hq => k3_ball_sub hm hymem hq)).of_le (by norm_num))
    (fun s hs => hVlow s (k3_ball_sub hm hymem hs))
    (fun s hs => (hVτ s (k3_ball_sub hm hymem hs)).1)
    (fun s hs => (hVτ s (k3_ball_sub hm hymem hs)).2.1)
    (fun s hs => (hVτ s (k3_ball_sub hm hymem hs)).2.2)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hymem hs)).1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hymem hs)).2.1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hymem hs)).2.2)
    hε hε1 hεN
  have hfx := k3_chartKer_eq_centre_x P.toCutoffParams c hxF hxG
  have hfy := k3_chartKer_eq_centre_y P.toCutoffParams c hyF hyG
  have hpt : chartKer P.toCutoffParams c x y = Real.log (dslope langerTau x y) -
      Real.log (dslope langerTau x y + c⁻¹ * dslope (fun s => psiDelta (delta P.toCutoffParams c) (langerTau s)) x y) :=
    congrFun hfx y
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |chartKer P.toCutoffParams c x y| ≤ 4 * (c⁻¹ * Mh) := by rw [hpt]; exact (hKx y hxy).1
      _ = (4 * Mh) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA1 c hc0
  · calc |deriv (fun y' => chartKer P.toCutoffParams c x y') y|
        ≤ 16 * c⁻¹ * (Mt * Mh + Mh * Mt) := by rw [hfx]; exact (hKx y hxy).2.1
      _ = (16 * (Mt * Mh + Mh * Mt)) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA2 c hc0
  · calc |deriv (deriv (fun y' => chartKer P.toCutoffParams c x y')) y|
        ≤ 256 * c⁻¹ * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
          (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh))) := by rw [hfx]; exact (hKx y hxy).2.2
      _ = (256 * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
          (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh)))) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA3 c hc0
  · calc |deriv (fun x' => chartKer P.toCutoffParams c x' y) x|
        ≤ 16 * c⁻¹ * (Mt * Mh + Mh * Mt) := by rw [hfy]; exact (hKy x hyx).2.1
      _ = (16 * (Mt * Mh + Mh * Mt)) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA2 c hc0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_tip_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_tip_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_K_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_K_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chartKer_eq_centre_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chartKer_eq_centre_x

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chartKer_eq_centre_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chartKer_eq_centre_y

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chartKer_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chartKer_bounds

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The tip window: radius `m > 0` with the smoothness, lower slope and derivative bounds of `langerTau` and `Ψ_δ ∘ langerTau`
on `(ξ* - m, ξ* + m)`, uniformly in `δ ∈ (0, 1/4)`. -/
theorem k3_tip_windowOf (D : OuterTipDatum) :
    ∃ m : ℝ, 0 < m ∧ ∃ Mt Mh : ℝ, 0 ≤ Mt ∧ 0 ≤ Mh ∧
      ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), 1 / 2 ≤ deriv langerTau y) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv langerTau y| ≤ Mt ∧
        |deriv (deriv langerTau) y| ≤ Mt ∧ |deriv (deriv (deriv langerTau)) y| ≤ Mt) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ContDiffOn ℝ 4 (fun s => UpperE0.psiDeltaOf D δ (langerTau s)) (Ioo (xiStar - m) (xiStar + m))) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ y ∈ Ioo (xiStar - m) (xiStar + m),
        |deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s)) y| ≤ Mh ∧
        |deriv (deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s))) y| ≤ Mh ∧
        |deriv (deriv (deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s)))) y| ≤ Mh) := by
  obtain ⟨τ0j, r, MH, hτ0j, hr, hr2, hf, hwin, ⟨Mτ, hMτ⟩, hMH⟩ := tau_psi_jet_near_tipOf D
  obtain ⟨τ0p, hτ0p, hψ⟩ := exists_psiDelta_windowOf D
  have hpos : (0 : ℝ) < xiStar := xiStar_pos
  have hcontτ : ContinuousAt langerTau xiStar :=
    hf.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hd3 : ContDiffOn ℝ 3 (deriv langerTau) (Ioo (xiStar - 2 * r) (xiStar + 2 * r)) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hcontd : ContinuousAt (deriv langerTau) xiStar :=
    hd3.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  obtain ⟨s0, hs0, hb0⟩ := Metric.continuousAt_iff.1 hcontd (1 / 2) (by norm_num)
  obtain ⟨s1, hs1, hb1⟩ := Metric.continuousAt_iff.1 hcontτ τ0p hτ0p
  have hd0 : ∀ {x : ℝ}, dist x xiStar < s0 → 1 / 2 ≤ deriv langerTau x := by
    intro x hx
    have h := hb0 hx
    rw [hasDerivAt_langerTau_xiStar.deriv, Real.dist_eq] at h
    have := (abs_lt.mp h).1
    linarith
  have hτ0' : ∀ {x : ℝ}, dist x xiStar < s1 → |langerTau x| < τ0p := by
    intro x hx
    have h := hb1 hx
    rw [langerTau_xiStar, Real.dist_eq, sub_zero] at h
    exact h
  set m : ℝ := min r (min s0 s1) with hm
  have hmpos : 0 < m := lt_min hr (lt_min hs0 hs1)
  have hmr : m ≤ r := min_le_left _ _
  have hms0 : m ≤ s0 := (min_le_right _ _).trans (min_le_left _ _)
  have hms1 : m ≤ s1 := (min_le_right _ _).trans (min_le_right _ _)
  have hVmem : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), dist y xiStar < m := by
    intro y hy
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hVI : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), y ∈ Icc (xiStar - r) (xiStar + r) := by
    intro y hy
    have := hVmem y hy
    rw [Real.dist_eq, abs_lt] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsubV : Ioo (xiStar - m) (xiStar + m) ⊆ Ioo (xiStar - 2 * r) (xiStar + 2 * r) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨m, hmpos, max Mτ 0, max MH 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.mono hsubV |>.of_le (by norm_num)
  · intro y hy
    exact hd0 (lt_of_lt_of_le (hVmem y hy) hms0)
  · intro y hy
    refine ⟨?_, ?_, ?_⟩
    · have h := hMτ y (hVI y hy) 1 (by norm_num)
      rw [iteratedDeriv_one] at h
      exact h.trans (le_max_left _ _)
    · have h := hMτ y (hVI y hy) 2 (by norm_num)
      rw [k3_iter_two] at h
      exact h.trans (le_max_left _ _)
    · have h := hMτ y (hVI y hy) 3 (by norm_num)
      rw [k3_iter_three] at h
      exact h.trans (le_max_left _ _)
  · intro δ hδ0 hδ1
    have hgδ : ContDiffOn ℝ 4 (UpperE0.psiDeltaOf D δ) (Ioo (-τ0p) τ0p) := (hψ δ hδ0 hδ1).of_le le_top
    have hmaps : MapsTo langerTau (Ioo (xiStar - m) (xiStar + m)) (Ioo (-τ0p) τ0p) := by
      intro y hy
      exact abs_lt.mp (hτ0' (lt_of_lt_of_le (hVmem y hy) hms1))
    have hf4 : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)) := hf.mono hsubV
    exact hgδ.comp hf4 hmaps
  · intro δ hδ0 hδ1 y hy
    have hI := hVI y hy
    have h1 := hMH δ hδ0 hδ1 y hI 1 (by norm_num)
    have h2 := hMH δ hδ0 hδ1 y hI 2 (by norm_num)
    have h3 := hMH δ hδ0 hδ1 y hI 3 (by norm_num)
    rw [iteratedDeriv_one] at h1
    rw [k3_iter_two] at h2
    rw [k3_iter_three] at h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩


/-- Identity at a fixed `x` (the `y`-slots after the symmetry of `dslope`). -/
lemma k3_chartKer_eq_centre_xOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {x : ℝ}
    (hxF : DifferentiableAt ℝ langerTau x)
    (hxG : DifferentiableAt ℝ (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x) :
    (fun y => chartKerOf D P c x y) = fun y => Real.log (dslope langerTau x y) -
      Real.log (dslope langerTau x y + c⁻¹ * dslope (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x y) := by
  funext y
  have hT : dslope (fun s => langerTau s + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x y =
      dslope langerTau x y + c⁻¹ * dslope (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x y :=
    k3_dslope_add_smul hxF hxG
  have e1 : dslope langerTau y x = dslope langerTau x y := k3_dslope_comm langerTau y x
  have e2 : dslope (tauHatOf D P c) y x = dslope (tauHatOf D P c) x y := k3_dslope_comm _ y x
  have e3 : dslope (tauHatOf D P c) x y = dslope langerTau x y + c⁻¹ * dslope (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x y := by
    rw [show tauHatOf D P c = fun s => langerTau s + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau s) from rfl]
    exact hT
  unfold chartKerOf
  rw [e1, e2, e3]


/-- Identity at a fixed `y` (the `x`-slots, no symmetry needed). -/
lemma k3_chartKer_eq_centre_yOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {y : ℝ}
    (hyF : DifferentiableAt ℝ langerTau y)
    (hyG : DifferentiableAt ℝ (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) y) :
    (fun x => chartKerOf D P c x y) = fun x => Real.log (dslope langerTau y x) -
      Real.log (dslope langerTau y x + c⁻¹ * dslope (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) y x) := by
  funext x
  have hT : dslope (fun s => langerTau s + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau s)) y x =
      dslope langerTau y x + c⁻¹ * dslope (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) y x :=
    k3_dslope_add_smul hyF hyG
  unfold chartKerOf
  rw [show tauHatOf D P c = fun s => langerTau s + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau s) from rfl]
  rw [hT]


/-- **Headline (K3 chart kernel bounds).** There are a radius `ρ > 0`, a threshold `c₀ ≥ 1` and a constant `Cg ≥ 0`
such that for every `UpperParams` `P`, every `c ≥ c₀` with `0 < delta P c < 1/4`, and all `x, y ∈ [ξ* - ρ, ξ* + ρ]`:
the value `|chartKer P c x y|`, the first and second `y`-derivatives, and the `x`-derivative of `chartKer P c · y` at `x`
are all bounded by `Cg / c`. -/
theorem k3_chartKer_boundsOf (D : OuterTipDatum) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ P : UpperParams, ∀ c : ℝ, c₀ ≤ c → 0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 / 4 →
        ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ y ∈ Icc (xiStar - ρ) (xiStar + ρ),
          |chartKerOf D P.toCutoffParams c x y| ≤ Cg / c ∧
          |deriv (fun y' => chartKerOf D P.toCutoffParams c x y') y| ≤ Cg / c ∧
          |deriv (deriv (fun y' => chartKerOf D P.toCutoffParams c x y')) y| ≤ Cg / c ∧
          |deriv (fun x' => chartKerOf D P.toCutoffParams c x' y) x| ≤ Cg / c := by
  obtain ⟨m, hm, Mt, Mh, hMt, hMh, hV4, hVlow, hVτ, hVψ, hVψb⟩ := k3_tip_windowOf D
  set Cg : ℝ := 4 * Mh + 16 * (Mt * Mh + Mh * Mt) + 256 * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
    (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh))) with hCg
  have hQ : 0 ≤ Mt * Mh + Mh * Mt := add_nonneg (mul_nonneg hMt hMh) (mul_nonneg hMh hMt)
  have hP : 0 ≤ Mt * (Mt + Mh) := mul_nonneg hMt (add_nonneg hMt hMh)
  have hX : 0 ≤ (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
      (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh)) :=
    add_nonneg (mul_nonneg hQ hP) (mul_nonneg hQ (add_nonneg hP hP))
  have hA1 : 4 * Mh ≤ Cg := by rw [hCg]; nlinarith [hQ, hX]
  have hA2 : 16 * (Mt * Mh + Mh * Mt) ≤ Cg := by rw [hCg]; nlinarith [hX, hMh]
  have hA3 : 256 * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
      (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh))) ≤ Cg := by
    rw [hCg]; nlinarith [hQ, hMh]
  have hCg0 : 0 ≤ Cg := le_trans (by nlinarith [hMh]) hA1
  have key : ∀ A : ℝ, A ≤ Cg → ∀ c : ℝ, 0 < c → A * c⁻¹ ≤ Cg / c := fun A hA c hc => by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hA (inv_nonneg.2 hc.le)
  refine ⟨m / 5, div_pos hm (by norm_num), max 1 (4 * Mh), le_max_left _ _, Cg, hCg0, ?_⟩
  intro P c hc hδ0 hδ1 x hx y hy
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
  have hc4 : 4 * Mh ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  have hε : 0 < c⁻¹ := inv_pos.2 hc0
  have hε1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hεN : c⁻¹ * Mh ≤ 1 / 4 := by
    rw [inv_mul_le_iff₀ hc0]
    linarith
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hxV : x ∈ Ioo (xiStar - m) (xiStar + m) := ⟨by linarith, by linarith⟩
  have hyV : y ∈ Ioo (xiStar - m) (xiStar + m) := ⟨by linarith, by linarith⟩
  have hxmem : x ∈ Icc (xiStar - m / 5) (xiStar + m / 5) := ⟨hx1, hx2⟩
  have hymem : y ∈ Icc (xiStar - m / 5) (xiStar + m / 5) := ⟨hy1, hy2⟩
  have hxy : y ∈ ball x (3 * (m / 5)) := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hyx : x ∈ ball y (3 * (m / 5)) := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hxF : DifferentiableAt ℝ langerTau x :=
    ((hV4.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxV))
  have hyF : DifferentiableAt ℝ langerTau y :=
    ((hV4.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hyV))
  have hxG : DifferentiableAt ℝ (fun s => UpperE0.psiDeltaOf D (delta P.toCutoffParams c) (langerTau s)) x :=
    (((hVψ _ hδ0 hδ1).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxV))
  have hyG : DifferentiableAt ℝ (fun s => UpperE0.psiDeltaOf D (delta P.toCutoffParams c) (langerTau s)) y :=
    (((hVψ _ hδ0 hδ1).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hyV))
  -- the kernel with centre `x` (variable `y`) and centre `y` (variable `x`)
  have hKx := k3_K_bounds (F := langerTau) (G := fun s => UpperE0.psiDeltaOf D (delta P.toCutoffParams c) (langerTau s))
    (c := x) (R := 3 * (m / 5)) (Mt := Mt) (Mh := Mh) (ε := c⁻¹)
    ((hV4.mono (fun q hq => k3_ball_sub hm hxmem hq)).of_le (by norm_num))
    (((hVψ _ hδ0 hδ1).mono (fun q hq => k3_ball_sub hm hxmem hq)).of_le (by norm_num))
    (fun s hs => hVlow s (k3_ball_sub hm hxmem hs))
    (fun s hs => (hVτ s (k3_ball_sub hm hxmem hs)).1)
    (fun s hs => (hVτ s (k3_ball_sub hm hxmem hs)).2.1)
    (fun s hs => (hVτ s (k3_ball_sub hm hxmem hs)).2.2)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hxmem hs)).1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hxmem hs)).2.1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hxmem hs)).2.2)
    hε hε1 hεN
  have hKy := k3_K_bounds (F := langerTau) (G := fun s => UpperE0.psiDeltaOf D (delta P.toCutoffParams c) (langerTau s))
    (c := y) (R := 3 * (m / 5)) (Mt := Mt) (Mh := Mh) (ε := c⁻¹)
    ((hV4.mono (fun q hq => k3_ball_sub hm hymem hq)).of_le (by norm_num))
    (((hVψ _ hδ0 hδ1).mono (fun q hq => k3_ball_sub hm hymem hq)).of_le (by norm_num))
    (fun s hs => hVlow s (k3_ball_sub hm hymem hs))
    (fun s hs => (hVτ s (k3_ball_sub hm hymem hs)).1)
    (fun s hs => (hVτ s (k3_ball_sub hm hymem hs)).2.1)
    (fun s hs => (hVτ s (k3_ball_sub hm hymem hs)).2.2)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hymem hs)).1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hymem hs)).2.1)
    (fun s hs => (hVψb _ hδ0 hδ1 s (k3_ball_sub hm hymem hs)).2.2)
    hε hε1 hεN
  have hfx := k3_chartKer_eq_centre_xOf D P.toCutoffParams c hxF hxG
  have hfy := k3_chartKer_eq_centre_yOf D P.toCutoffParams c hyF hyG
  have hpt : chartKerOf D P.toCutoffParams c x y = Real.log (dslope langerTau x y) -
      Real.log (dslope langerTau x y + c⁻¹ * dslope (fun s => UpperE0.psiDeltaOf D (delta P.toCutoffParams c) (langerTau s)) x y) :=
    congrFun hfx y
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |chartKerOf D P.toCutoffParams c x y| ≤ 4 * (c⁻¹ * Mh) := by rw [hpt]; exact (hKx y hxy).1
      _ = (4 * Mh) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA1 c hc0
  · calc |deriv (fun y' => chartKerOf D P.toCutoffParams c x y') y|
        ≤ 16 * c⁻¹ * (Mt * Mh + Mh * Mt) := by rw [hfx]; exact (hKx y hxy).2.1
      _ = (16 * (Mt * Mh + Mh * Mt)) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA2 c hc0
  · calc |deriv (deriv (fun y' => chartKerOf D P.toCutoffParams c x y')) y|
        ≤ 256 * c⁻¹ * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
          (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh))) := by rw [hfx]; exact (hKx y hxy).2.2
      _ = (256 * ((Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh)) +
          (Mt * Mh + Mh * Mt) * (Mt * (Mt + Mh) + Mt * (Mt + Mh)))) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA3 c hc0
  · calc |deriv (fun x' => chartKerOf D P.toCutoffParams c x' y) x|
        ≤ 16 * c⁻¹ * (Mt * Mh + Mh * Mt) := by rw [hfy]; exact (hKy x hyx).2.1
      _ = (16 * (Mt * Mh + Mh * Mt)) * c⁻¹ := by ring
      _ ≤ Cg / c := key _ hA2 c hc0


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_tip_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_tip_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chartKer_boundsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chartKer_boundsOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
