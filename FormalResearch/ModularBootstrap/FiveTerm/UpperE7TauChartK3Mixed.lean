module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK3Bound2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK3MixedAlg

/-!
# FIVE-U package E7, part 104 (K3 mixed, headline): the mixed `x`-`y` derivatives of the chart kernel

Items (5) and (6) of the K3 chart-kernel bounds: with `ρ`, `c₀` as in `k3_chartKer_bounds`,

* `|∂_y (∂_x chartKer P c x' y') at (x, y)| ≤ Cg / c`,
* `|∂_y² (∂_x chartKer P c x' y') at (x, y)| ≤ Cg / c`,

and the combined headline `k3_chartKer_bounds_full`, which gives all six items (items 1–4 from `k3_chartKer_bounds`).

Route. Fix the `y`-centre `s` and the variable `x`. Then `∂_x chartKer(·, s)` at `x` is
`ε (α b - β a) / (a (a + ε b))` with `a = dslope τ s x`, `b = dslope G s x`, `α = hadInt(t·1) τ'' s x`,
`β = hadInt(t·1) G'' s x` (`k3_dslope_hasDerivAt_q`, `ε = c⁻¹`). Its `s`-derivatives come from the centre-slot
derivatives of the Hadamard integrals (`k3_hasDerivAt_c`), which need the fourth derivatives of `τ = langerTau` and
`G = Ψ_δ ∘ τ` on a tip window (`k3m_tip_window`, reproving `k3_tip_window` with the fourth-order bounds). The
abstract quotient bounds are `k3m_mixed_bounds` (file `UpperE7TauChartK3MixedAlg`).

Class: proved (no inputs beyond `tau_psi_jet_near_tip`, `exists_psiDelta_window` and the Hadamard lemmas).
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.Special
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Ramped

lemma k3m_iter_four (F : ℝ → ℝ) : iteratedDeriv 4 F = deriv (deriv (deriv (deriv F))) := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, k3_iter_three]

/-- Tip window with the fourth-order bounds (copy of `k3_tip_window`, extended to `k = 4`). -/
theorem k3m_tip_window :
    ∃ m : ℝ, 0 < m ∧ ∃ Mt Mh : ℝ, 0 ≤ Mt ∧ 0 ≤ Mh ∧
      ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), 1 / 2 ≤ deriv langerTau y) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv langerTau y| ≤ Mt ∧
        |deriv (deriv langerTau) y| ≤ Mt ∧ |deriv (deriv (deriv langerTau)) y| ≤ Mt ∧
        |deriv (deriv (deriv (deriv langerTau))) y| ≤ Mt) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ContDiffOn ℝ 4 (fun s => psiDelta δ (langerTau s)) (Ioo (xiStar - m) (xiStar + m))) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ y ∈ Ioo (xiStar - m) (xiStar + m),
        |deriv (fun s => psiDelta δ (langerTau s)) y| ≤ Mh ∧
        |deriv (deriv (fun s => psiDelta δ (langerTau s))) y| ≤ Mh ∧
        |deriv (deriv (deriv (fun s => psiDelta δ (langerTau s)))) y| ≤ Mh ∧
        |deriv (deriv (deriv (deriv (fun s => psiDelta δ (langerTau s))))) y| ≤ Mh) := by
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
  have hτ0' : ∀ {x : ℝ}, dist x xiStar < s1 → |langerTau x| < τ0p := by
    intro x hx
    have h := hb1 hx
    rw [langerTau_xiStar, Real.dist_eq, sub_zero] at h
    exact h
  refine ⟨m, hmpos, max Mτ 0, max MH 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.mono hsubV |>.of_le (by norm_num)
  · intro y hy
    exact hd0 (lt_of_lt_of_le (hVmem y hy) hms0)
  · intro y hy
    have h1 := hMτ y (hVI y hy) 1 (by norm_num)
    have h2 := hMτ y (hVI y hy) 2 (by norm_num)
    have h3 := hMτ y (hVI y hy) 3 (by norm_num)
    have h4 := hMτ y (hVI y hy) 4 (by norm_num)
    rw [iteratedDeriv_one] at h1
    rw [k3_iter_two] at h2
    rw [k3_iter_three] at h3
    rw [k3m_iter_four] at h4
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _),
      h4.trans (le_max_left _ _)⟩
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
    have h4 := hMH δ hδ0 hδ1 y hI 4 (by norm_num)
    rw [iteratedDeriv_one] at h1
    rw [k3_iter_two] at h2
    rw [k3_iter_three] at h3
    rw [k3m_iter_four] at h4
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _),
      h4.trans (le_max_left _ _)⟩

/-! ### Ball facts on the tip window -/

lemma k3m_ball_sub {m c : ℝ} (hm : 0 < m) (hc : c ∈ Ioo (xiStar - m / 5) (xiStar + m / 5)) :
    ball c (m / 2) ⊆ Ioo (xiStar - m) (xiStar + m) := by
  intro s hs
  rw [mem_ball, Real.dist_eq, abs_lt] at hs
  obtain ⟨h1, h2⟩ := hc
  constructor <;> linarith [hs.1, hs.2]

lemma k3m_ball_sub_x {m x : ℝ} (hm : 0 < m) (hx : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10)) :
    ball x (m / 2) ⊆ Ioo (xiStar - m) (xiStar + m) := by
  intro s hs
  rw [mem_ball, Real.dist_eq, abs_lt] at hs
  obtain ⟨h1, h2⟩ := hx
  constructor <;> linarith [hs.1, hs.2]

lemma k3m_mem_ball {m x c : ℝ} (hm : 0 < m) (hx : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10))
    (hc : c ∈ Ioo (xiStar - m / 5) (xiStar + m / 5)) :
    x ∈ ball c (m / 2) ∧ c ∈ ball x (m / 2) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hc
  have hd : |x - c| < m / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · rw [mem_ball, Real.dist_eq]
    exact hd
  · rw [mem_ball, Real.dist_eq, abs_sub_comm]
    exact hd

/-! ### Block lemma: the centre-slot and `x`-slot derivatives of `dslope F · x` -/

/-- For a function `F` that is `C^4` on the tip window with derivatives of order `1..4` bounded by `M`, on the
centre set `U = (ξ* - m/5, ξ* + m/5)` and the point `x ∈ [ξ* - m/10, ξ* + m/10]`:
the centre derivatives of `dslope F · x` and of its three successive Hadamard weights, and the bounds. -/
theorem k3m_block (F : ℝ → ℝ) {m M : ℝ} (hm : 0 < m)
    (hF : ContDiffOn ℝ 4 F (Ioo (xiStar - m) (xiStar + m)))
    (hM : ∀ s ∈ Ioo (xiStar - m) (xiStar + m), |deriv F s| ≤ M ∧ |deriv (deriv F) s| ≤ M ∧
      |deriv (deriv (deriv F)) s| ≤ M ∧ |deriv (deriv (deriv (deriv F))) s| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10)) :
    ∀ c ∈ Ioo (xiStar - m / 5) (xiStar + m / 5),
      HasDerivAt (fun c' => dslope F c' x) (hadInt (fun t => (1 - t) * 1) (deriv (deriv F)) c x) c ∧
      HasDerivAt (fun c' => hadInt (fun t => (1 - t) * 1) (deriv (deriv F)) c' x)
        (hadInt (fun t => (1 - t) * ((1 - t) * 1)) (deriv (deriv (deriv F))) c x) c ∧
      HasDerivAt (fun c' => hadInt (fun t => t * 1) (deriv (deriv F)) c' x)
        (hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv F))) c x) c ∧
      HasDerivAt (fun c' => hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv F))) c' x)
        (hadInt (fun t => (1 - t) * ((1 - t) * (t * 1))) (deriv (deriv (deriv (deriv F)))) c x) c ∧
      |dslope F c x| ≤ M ∧
      |hadInt (fun t => (1 - t) * 1) (deriv (deriv F)) c x| ≤ M ∧
      |hadInt (fun t => (1 - t) * ((1 - t) * 1)) (deriv (deriv (deriv F))) c x| ≤ M ∧
      |hadInt (fun t => t * 1) (deriv (deriv F)) c x| ≤ M ∧
      |hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv F))) c x| ≤ M ∧
      |hadInt (fun t => (1 - t) * ((1 - t) * (t * 1))) (deriv (deriv (deriv (deriv F)))) c x| ≤ M := by
  have hWx := k3m_ball_sub_x hm hx
  have hF1 : ContDiffOn ℝ 3 (deriv F) (Ioo (xiStar - m) (xiStar + m)) :=
    hF.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF2 : ContDiffOn ℝ 2 (deriv (deriv F)) (Ioo (xiStar - m) (xiStar + m)) :=
    hF1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF3 : ContDiffOn ℝ 1 (deriv (deriv (deriv F))) (Ioo (xiStar - m) (xiStar + m)) :=
    hF2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hK1 : ContDiffOn ℝ 1 (deriv F) (ball x (m / 2)) := ((hF1.mono hWx).of_le (by norm_num))
  have hK2 : ContDiffOn ℝ 1 (deriv (deriv F)) (ball x (m / 2)) := ((hF2.mono hWx).of_le (by norm_num))
  have hK3 : ContDiffOn ℝ 1 (deriv (deriv (deriv F))) (ball x (m / 2)) := hF3.mono hWx
  have hidc : ∀ c' ∈ Ioo (xiStar - m / 5) (xiStar + m / 5),
      dslope F c' x = hadInt (fun _ => 1) (deriv F) c' x := fun c' hc' =>
    dslope_eq_hadInt ((hF.mono (k3m_ball_sub hm hc')).of_le (by norm_num)) (k3m_mem_ball hm hx hc').1
  intro c hc
  obtain ⟨hxc, hcx⟩ := k3m_mem_ball hm hx hc
  have hWc := k3m_ball_sub hm hc
  have hh1 : HasDerivAt (fun c' => hadInt (fun _ => 1) (deriv F) c' x)
      (hadInt (fun t => (1 - t) * 1) (deriv (deriv F)) c x) c :=
    k3_hasDerivAt_c (w := fun _ => 1) continuous_const hK1 hcx
  have hh2 : HasDerivAt (fun c' => hadInt (fun t => (1 - t) * 1) (deriv (deriv F)) c' x)
      (hadInt (fun t => (1 - t) * ((1 - t) * 1)) (deriv (deriv (deriv F))) c x) c :=
    k3_hasDerivAt_c (w := fun t => (1 - t) * 1) (by fun_prop) hK2 hcx
  have hh3 : HasDerivAt (fun c' => hadInt (fun t => t * 1) (deriv (deriv F)) c' x)
      (hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv F))) c x) c :=
    k3_hasDerivAt_c (w := fun t => t * 1) (by fun_prop) hK2 hcx
  have hh4 : HasDerivAt (fun c' => hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv F))) c' x)
      (hadInt (fun t => (1 - t) * ((1 - t) * (t * 1))) (deriv (deriv (deriv (deriv F)))) c x) c :=
    k3_hasDerivAt_c (w := fun t => (1 - t) * (t * 1)) (by fun_prop) hK3 hcx
  refine ⟨hh1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun c' hc' => hidc c' hc'),
    hh2, hh3, hh4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hidc c hc]
    exact k3_hadInt_bound (w := fun _ => 1) (fun t _ => by simp)
      (fun s hs => (hM s (hWc hs)).1) hxc
  · refine k3_hadInt_bound (w := fun t => (1 - t) * 1) (fun t ht => ?_)
      (fun s hs => (hM s (hWc hs)).2.1) hxc
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · refine k3_hadInt_bound (w := fun t => (1 - t) * ((1 - t) * 1)) (fun t ht => ?_)
      (fun s hs => (hM s (hWc hs)).2.2.1) hxc
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · refine k3_hadInt_bound (w := fun t => t * 1) (fun t ht => ?_)
      (fun s hs => (hM s (hWc hs)).2.1) hxc
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · refine k3_hadInt_bound (w := fun t => (1 - t) * (t * 1)) (fun t ht => ?_)
      (fun s hs => (hM s (hWc hs)).2.2.1) hxc
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · refine k3_hadInt_bound (w := fun t => (1 - t) * ((1 - t) * (t * 1))) (fun t ht => ?_)
      (fun s hs => (hM s (hWc hs)).2.2.2) hxc
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2, mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ht.2)) ht.1, mul_nonneg (sub_nonneg.2 ht.2) ht.1, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ht.2)]


/-- The lower bound `1/2 ≤ dslope τ · x` on the centre set. -/
lemma k3m_lower {m : ℝ} (hm : 0 < m) (hF : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)))
    (hlow : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), 1 / 2 ≤ deriv langerTau y)
    {x : ℝ} (hx : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10)) :
    ∀ c ∈ Ioo (xiStar - m / 5) (xiStar + m / 5), 1 / 2 ≤ dslope langerTau c x := fun c hc =>
  k3_dslope_lower ((hF.mono (k3m_ball_sub hm hc)).of_le (by norm_num))
    (fun s hs => hlow s (k3m_ball_sub hm hc hs)) (k3m_mem_ball hm hx hc).1

/-- **Mixed chart-kernel bounds at one point.** For `c > 0` with `c⁻¹ (Mt + Mh + 1) ≤ 1/4`, the mixed derivatives
`∂_y (∂_x chartKer)` and `∂_y² (∂_x chartKer)` at `(x, y)` in `[ξ* - m/10, ξ* + m/10]` are bounded by
`1024 c⁻¹ K⁴` and `98304 c⁻¹ K⁶` with `K = Mt + Mh + 1`. -/
theorem k3m_mixed_pt (Q : CutoffParams) {m Mt Mh : ℝ} (hm : 0 < m) (hMt : 0 ≤ Mt) (hMh : 0 ≤ Mh)
    (hV4 : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)))
    (hVlow : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), 1 / 2 ≤ deriv langerTau y)
    (hVτ : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv langerTau y| ≤ Mt ∧
      |deriv (deriv langerTau) y| ≤ Mt ∧ |deriv (deriv (deriv langerTau)) y| ≤ Mt ∧
      |deriv (deriv (deriv (deriv langerTau))) y| ≤ Mt)
    {G : ℝ → ℝ} (hG4 : ContDiffOn ℝ 4 G (Ioo (xiStar - m) (xiStar + m)))
    (hGb : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv G y| ≤ Mh ∧ |deriv (deriv G) y| ≤ Mh ∧
      |deriv (deriv (deriv G)) y| ≤ Mh ∧ |deriv (deriv (deriv (deriv G))) y| ≤ Mh)
    {c : ℝ} (hc : 0 < c)
    (hchart : ∀ y' ∈ Ioo (xiStar - m) (xiStar + m), (fun x' => chartKer Q c x' y') =
      fun x' => Real.log (dslope langerTau y' x') - Real.log (dslope langerTau y' x' + c⁻¹ * dslope G y' x'))
    (hK : c⁻¹ * (Mt + Mh + 1) ≤ 1 / 4) {x y : ℝ} (hx : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10))
    (hy : y ∈ Icc (xiStar - m / 10) (xiStar + m / 10)) :
    |deriv (fun y' => deriv (fun x' => chartKer Q c x' y') x) y| ≤ 1024 * c⁻¹ * (Mt + Mh + 1) ^ 4 ∧
    |deriv (deriv (fun y' => deriv (fun x' => chartKer Q c x' y') x)) y| ≤
      98304 * c⁻¹ * (Mt + Mh + 1) ^ 6 := by
  have hKt : Mt ≤ Mt + Mh + 1 := by linarith
  have hKh : Mh ≤ Mt + Mh + 1 := by linarith
  have hK1 : 1 ≤ Mt + Mh + 1 := by linarith
  have hK0 : 0 ≤ Mt + Mh + 1 := by linarith
  have hτb := k3m_block langerTau hm hV4 hVτ hx
  have hGb' := k3m_block G hm hG4 hGb hx
  have hlw := k3m_lower hm hV4 hVlow hx
  have hεpos : 0 < c⁻¹ := inv_pos.2 hc
  have hcinv1 : c⁻¹ ≤ 1 := by
    have h0 : c⁻¹ ≤ c⁻¹ * (Mt + Mh + 1) := le_mul_of_one_le_right hεpos.le hK1
    linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hyU : y ∈ Ioo (xiStar - m / 5) (xiStar + m / 5) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the `x`-derivative of `chartKer · s` at `x`, for `s` in the centre set
  have hstep : ∀ s ∈ Ioo (xiStar - m / 5) (xiStar + m / 5),
      HasDerivAt (fun x' => chartKer Q c x' s)
        (c⁻¹ * (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x * dslope G s x -
          hadInt (fun t => t * 1) (deriv (deriv G)) s x * dslope langerTau s x) /
          (dslope langerTau s x * (dslope langerTau s x + c⁻¹ * dslope G s x))) x := by
    intro s hs
    have hsW : s ∈ Ioo (xiStar - m) (xiStar + m) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hxs, -⟩ := k3m_mem_ball hm hx hs
    have hF2 : ContDiffOn ℝ 2 langerTau (ball s (m / 2)) :=
      (hV4.mono (k3m_ball_sub hm hs)).of_le (by norm_num)
    have hG2 : ContDiffOn ℝ 2 G (ball s (m / 2)) :=
      (hG4.mono (k3m_ball_sub hm hs)).of_le (by norm_num)
    have hA := k3_dslope_hasDerivAt_q hF2 hxs
    have hB := k3_dslope_hasDerivAt_q hG2 hxs
    have ha0 : dslope langerTau s x ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlw s hs)).ne'
    have hbE : |c⁻¹ * dslope G s x| ≤ 1 / 4 := by
      have hb : |dslope G s x| ≤ Mt + Mh + 1 := by
        have := (hGb' s hs).2.2.2.2.1
        linarith
      rw [abs_mul, abs_of_pos hεpos]
      exact (mul_le_mul_of_nonneg_left hb hεpos.le).trans hK
    have hs0 : dslope langerTau s x + c⁻¹ * dslope G s x ≠ 0 := by
      intro h
      linarith [(abs_le.1 hbE).1, hlw s hs]
    have hd : HasDerivAt (fun x' => Real.log (dslope langerTau s x') -
        Real.log (dslope langerTau s x' + c⁻¹ * dslope G s x'))
        (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x / dslope langerTau s x -
          (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x +
            c⁻¹ * hadInt (fun t => t * 1) (deriv (deriv G)) s x) /
            (dslope langerTau s x + c⁻¹ * dslope G s x)) x :=
      (hA.log ha0).sub ((hA.add (hB.const_mul c⁻¹)).log hs0)
    rw [hchart s hsW]
    refine hd.congr_deriv ?_
    generalize hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x = α
    generalize hadInt (fun t => t * 1) (deriv (deriv G)) s x = β
    generalize dslope langerTau s x = a at ha0 hs0 ⊢
    generalize dslope G s x = b at hs0 ⊢
    generalize c⁻¹ = e at hs0 ⊢
    field_simp
    ring
  have hev : (fun y' => deriv (fun x' => chartKer Q c x' y') x) =ᶠ[𝓝 y]
      (fun s => c⁻¹ * (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x * dslope G s x -
          hadInt (fun t => t * 1) (deriv (deriv G)) s x * dslope langerTau s x) /
          (dslope langerTau s x * (dslope langerTau s x + c⁻¹ * dslope G s x))) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyU) fun s hs => (hstep s hs).deriv
  have key := k3m_mixed_bounds (U := Ioo (xiStar - m / 5) (xiStar + m / 5)) isOpen_Ioo
    (a := fun s => dslope langerTau s x)
    (a1 := fun s => hadInt (fun t => (1 - t) * 1) (deriv (deriv langerTau)) s x)
    (a2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * 1)) (deriv (deriv (deriv langerTau))) s x)
    (b := fun s => dslope G s x)
    (b1 := fun s => hadInt (fun t => (1 - t) * 1) (deriv (deriv G)) s x)
    (b2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * 1)) (deriv (deriv (deriv G))) s x)
    (α := fun s => hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x)
    (α1 := fun s => hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv langerTau))) s x)
    (α2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * (t * 1)))
      (deriv (deriv (deriv (deriv langerTau)))) s x)
    (β := fun s => hadInt (fun t => t * 1) (deriv (deriv G)) s x)
    (β1 := fun s => hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv G))) s x)
    (β2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * (t * 1))) (deriv (deriv (deriv (deriv G)))) s x)
    (ε := c⁻¹) (K := Mt + Mh + 1) hεpos hK hK1
    (fun s hs => (hτb s hs).1) (fun s hs => (hτb s hs).2.1)
    (fun s hs => (hGb' s hs).1) (fun s hs => (hGb' s hs).2.1)
    (fun s hs => (hτb s hs).2.2.1) (fun s hs => (hτb s hs).2.2.2.1)
    (fun s hs => (hGb' s hs).2.2.1) (fun s hs => (hGb' s hs).2.2.2.1)
    (fun s hs => hlw s hs)
    (fun s hs => ((hτb s hs).2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hGb' s hs).2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.2.2.2).trans hKt)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.2.2.2).trans hKh)
    hyU
  have e1 := hev.deriv_eq
  have e2 := hev.deriv.deriv_eq
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact key.1
  · rw [e2]
    exact key.2

/-- **K3 mixed chart-kernel bounds (full headline).** There are `ρ > 0`, `c₀ ≥ 1` and `Cg ≥ 0` such that for every
`UpperParams` `P`, `c ≥ c₀` with `0 < delta P c < 1/4` and `x, y ∈ [ξ* - ρ, ξ* + ρ]`, all six bounds hold with
right-hand side `Cg / c`: the value `|chartKer P c x y|`, the first and second `y`-derivatives, the `x`-derivative
`∂_x chartKer P c · y` at `x`, and the two mixed derivatives `∂_y ∂_x` and `∂_y² ∂_x` at `(x, y)`. -/
theorem k3_chartKer_bounds_full :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ P : UpperParams, ∀ c : ℝ, c₀ ≤ c → 0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 / 4 →
        ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ y ∈ Icc (xiStar - ρ) (xiStar + ρ),
          |chartKer P.toCutoffParams c x y| ≤ Cg / c ∧
          |deriv (fun y' => chartKer P.toCutoffParams c x y') y| ≤ Cg / c ∧
          |deriv (deriv (fun y' => chartKer P.toCutoffParams c x y')) y| ≤ Cg / c ∧
          |deriv (fun x' => chartKer P.toCutoffParams c x' y) x| ≤ Cg / c ∧
          |deriv (fun y' => deriv (fun x' => chartKer P.toCutoffParams c x' y') x) y| ≤ Cg / c ∧
          |deriv (deriv (fun y' => deriv (fun x' => chartKer P.toCutoffParams c x' y') x)) y| ≤ Cg / c := by
  obtain ⟨ρ1, hρ1, c1, hc1, Cg1, hCg1, H1⟩ := k3_chartKer_bounds
  obtain ⟨m, hm, Mt, Mh, hMt, hMh, hV4, hVlow, hVτ, hVψ, hVψb⟩ := k3m_tip_window
  have hK1 : (1 : ℝ) ≤ Mt + Mh + 1 := by linarith
  refine ⟨min ρ1 (m / 10), lt_min hρ1 (by linarith), max c1 (4 * (Mt + Mh + 1)),
    le_max_of_le_right (by linarith), max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)),
    le_max_of_le_left hCg1, ?_⟩
  intro P c hc hδ0 hδ1 x hx y hy
  have hc4 : 4 * (Mt + Mh + 1) ≤ c := le_trans (le_max_right _ _) hc
  have hcpos : 0 < c := by linarith
  have hc1' : c1 ≤ c := le_trans (le_max_left _ _) hc
  have hmin1 : min ρ1 (m / 10) ≤ ρ1 := min_le_left _ _
  have hmin2 : min ρ1 (m / 10) ≤ m / 10 := min_le_right _ _
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + ρ1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy1 : y ∈ Icc (xiStar - ρ1) (xiStar + ρ1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hx2 : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy2 : y ∈ Icc (xiStar - m / 10) (xiStar + m / 10) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdiv : ∀ A B : ℝ, A ≤ B → A / c ≤ B / c := fun A B h => div_le_div_of_nonneg_right h hcpos.le
  have hK : c⁻¹ * (Mt + Mh + 1) ≤ 1 / 4 := by
    rw [inv_mul_le_iff₀ hcpos]
    linarith
  have hCg1le : Cg1 ≤ max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)) :=
    le_max_left _ _
  have hCg4 : 1024 * (Mt + Mh + 1) ^ 4 ≤ max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hCg6 : 98304 * (Mt + Mh + 1) ^ 6 ≤ max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨A1, A2, A3, A4⟩ := H1 P c hc1' hδ0 hδ1 x hx1 y hy1
  have hG4 := hVψ (delta P.toCutoffParams c) hδ0 hδ1
  have hGb := hVψb (delta P.toCutoffParams c) hδ0 hδ1
  have hchart : ∀ y' ∈ Ioo (xiStar - (m : ℝ)) (xiStar + m),
      (fun x' => chartKer P.toCutoffParams c x' y') = fun x' => Real.log (dslope langerTau y' x') -
        Real.log (dslope langerTau y' x' + c⁻¹ * dslope (fun s => psiDelta (delta P.toCutoffParams c) (langerTau s)) y' x') :=
    fun y' hy' => k3_chartKer_eq_centre_y P.toCutoffParams c
      ((hV4.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy'))
      (((hG4).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy'))
  obtain ⟨B5, B6⟩ := k3m_mixed_pt P.toCutoffParams hm hMt hMh hV4 hVlow hVτ hG4 hGb hcpos hchart hK hx2 hy2
  refine ⟨A1.trans (hdiv _ _ hCg1le), A2.trans (hdiv _ _ hCg1le), A3.trans (hdiv _ _ hCg1le),
    A4.trans (hdiv _ _ hCg1le), ?_, ?_⟩
  · refine B5.trans ?_
    rw [show 1024 * c⁻¹ * (Mt + Mh + 1) ^ 4 = (1024 * (Mt + Mh + 1) ^ 4) / c by ring]
    exact hdiv _ _ hCg4
  · refine B6.trans ?_
    rw [show 98304 * c⁻¹ * (Mt + Mh + 1) ^ 6 = (98304 * (Mt + Mh + 1) ^ 6) / c by ring]
    exact hdiv _ _ hCg6

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3m_mixed_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3m_mixed_pt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chartKer_bounds_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chartKer_bounds_full

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- Tip window with the fourth-order bounds (copy of `k3_tip_window`, extended to `k = 4`). -/
theorem k3m_tip_windowOf (D : OuterTipDatum) :
    ∃ m : ℝ, 0 < m ∧ ∃ Mt Mh : ℝ, 0 ≤ Mt ∧ 0 ≤ Mh ∧
      ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), 1 / 2 ≤ deriv langerTau y) ∧
      (∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv langerTau y| ≤ Mt ∧
        |deriv (deriv langerTau) y| ≤ Mt ∧ |deriv (deriv (deriv langerTau)) y| ≤ Mt ∧
        |deriv (deriv (deriv (deriv langerTau))) y| ≤ Mt) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ContDiffOn ℝ 4 (fun s => UpperE0.psiDeltaOf D δ (langerTau s)) (Ioo (xiStar - m) (xiStar + m))) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ y ∈ Ioo (xiStar - m) (xiStar + m),
        |deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s)) y| ≤ Mh ∧
        |deriv (deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s))) y| ≤ Mh ∧
        |deriv (deriv (deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s)))) y| ≤ Mh ∧
        |deriv (deriv (deriv (deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s))))) y| ≤ Mh) := by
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
  have hτ0' : ∀ {x : ℝ}, dist x xiStar < s1 → |langerTau x| < τ0p := by
    intro x hx
    have h := hb1 hx
    rw [langerTau_xiStar, Real.dist_eq, sub_zero] at h
    exact h
  refine ⟨m, hmpos, max Mτ 0, max MH 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.mono hsubV |>.of_le (by norm_num)
  · intro y hy
    exact hd0 (lt_of_lt_of_le (hVmem y hy) hms0)
  · intro y hy
    have h1 := hMτ y (hVI y hy) 1 (by norm_num)
    have h2 := hMτ y (hVI y hy) 2 (by norm_num)
    have h3 := hMτ y (hVI y hy) 3 (by norm_num)
    have h4 := hMτ y (hVI y hy) 4 (by norm_num)
    rw [iteratedDeriv_one] at h1
    rw [k3_iter_two] at h2
    rw [k3_iter_three] at h3
    rw [k3m_iter_four] at h4
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _),
      h4.trans (le_max_left _ _)⟩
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
    have h4 := hMH δ hδ0 hδ1 y hI 4 (by norm_num)
    rw [iteratedDeriv_one] at h1
    rw [k3_iter_two] at h2
    rw [k3_iter_three] at h3
    rw [k3m_iter_four] at h4
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _),
      h4.trans (le_max_left _ _)⟩


/-- **Mixed chart-kernel bounds at one point.** For `c > 0` with `c⁻¹ (Mt + Mh + 1) ≤ 1/4`, the mixed derivatives
`∂_y (∂_x chartKer)` and `∂_y² (∂_x chartKer)` at `(x, y)` in `[ξ* - m/10, ξ* + m/10]` are bounded by
`1024 c⁻¹ K⁴` and `98304 c⁻¹ K⁶` with `K = Mt + Mh + 1`. -/
theorem k3m_mixed_ptOf (D : OuterTipDatum) (Q : CutoffParams) {m Mt Mh : ℝ} (hm : 0 < m) (hMt : 0 ≤ Mt) (hMh : 0 ≤ Mh)
    (hV4 : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - m) (xiStar + m)))
    (hVlow : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), 1 / 2 ≤ deriv langerTau y)
    (hVτ : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv langerTau y| ≤ Mt ∧
      |deriv (deriv langerTau) y| ≤ Mt ∧ |deriv (deriv (deriv langerTau)) y| ≤ Mt ∧
      |deriv (deriv (deriv (deriv langerTau))) y| ≤ Mt)
    {G : ℝ → ℝ} (hG4 : ContDiffOn ℝ 4 G (Ioo (xiStar - m) (xiStar + m)))
    (hGb : ∀ y ∈ Ioo (xiStar - m) (xiStar + m), |deriv G y| ≤ Mh ∧ |deriv (deriv G) y| ≤ Mh ∧
      |deriv (deriv (deriv G)) y| ≤ Mh ∧ |deriv (deriv (deriv (deriv G))) y| ≤ Mh)
    {c : ℝ} (hc : 0 < c)
    (hchart : ∀ y' ∈ Ioo (xiStar - m) (xiStar + m), (fun x' => chartKerOf D Q c x' y') =
      fun x' => Real.log (dslope langerTau y' x') - Real.log (dslope langerTau y' x' + c⁻¹ * dslope G y' x'))
    (hK : c⁻¹ * (Mt + Mh + 1) ≤ 1 / 4) {x y : ℝ} (hx : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10))
    (hy : y ∈ Icc (xiStar - m / 10) (xiStar + m / 10)) :
    |deriv (fun y' => deriv (fun x' => chartKerOf D Q c x' y') x) y| ≤ 1024 * c⁻¹ * (Mt + Mh + 1) ^ 4 ∧
    |deriv (deriv (fun y' => deriv (fun x' => chartKerOf D Q c x' y') x)) y| ≤
      98304 * c⁻¹ * (Mt + Mh + 1) ^ 6 := by
  have hKt : Mt ≤ Mt + Mh + 1 := by linarith
  have hKh : Mh ≤ Mt + Mh + 1 := by linarith
  have hK1 : 1 ≤ Mt + Mh + 1 := by linarith
  have hK0 : 0 ≤ Mt + Mh + 1 := by linarith
  have hτb := k3m_block langerTau hm hV4 hVτ hx
  have hGb' := k3m_block G hm hG4 hGb hx
  have hlw := k3m_lower hm hV4 hVlow hx
  have hεpos : 0 < c⁻¹ := inv_pos.2 hc
  have hcinv1 : c⁻¹ ≤ 1 := by
    have h0 : c⁻¹ ≤ c⁻¹ * (Mt + Mh + 1) := le_mul_of_one_le_right hεpos.le hK1
    linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hyU : y ∈ Ioo (xiStar - m / 5) (xiStar + m / 5) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the `x`-derivative of `chartKer · s` at `x`, for `s` in the centre set
  have hstep : ∀ s ∈ Ioo (xiStar - m / 5) (xiStar + m / 5),
      HasDerivAt (fun x' => chartKerOf D Q c x' s)
        (c⁻¹ * (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x * dslope G s x -
          hadInt (fun t => t * 1) (deriv (deriv G)) s x * dslope langerTau s x) /
          (dslope langerTau s x * (dslope langerTau s x + c⁻¹ * dslope G s x))) x := by
    intro s hs
    have hsW : s ∈ Ioo (xiStar - m) (xiStar + m) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hxs, -⟩ := k3m_mem_ball hm hx hs
    have hF2 : ContDiffOn ℝ 2 langerTau (ball s (m / 2)) :=
      (hV4.mono (k3m_ball_sub hm hs)).of_le (by norm_num)
    have hG2 : ContDiffOn ℝ 2 G (ball s (m / 2)) :=
      (hG4.mono (k3m_ball_sub hm hs)).of_le (by norm_num)
    have hA := k3_dslope_hasDerivAt_q hF2 hxs
    have hB := k3_dslope_hasDerivAt_q hG2 hxs
    have ha0 : dslope langerTau s x ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlw s hs)).ne'
    have hbE : |c⁻¹ * dslope G s x| ≤ 1 / 4 := by
      have hb : |dslope G s x| ≤ Mt + Mh + 1 := by
        have := (hGb' s hs).2.2.2.2.1
        linarith
      rw [abs_mul, abs_of_pos hεpos]
      exact (mul_le_mul_of_nonneg_left hb hεpos.le).trans hK
    have hs0 : dslope langerTau s x + c⁻¹ * dslope G s x ≠ 0 := by
      intro h
      linarith [(abs_le.1 hbE).1, hlw s hs]
    have hd : HasDerivAt (fun x' => Real.log (dslope langerTau s x') -
        Real.log (dslope langerTau s x' + c⁻¹ * dslope G s x'))
        (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x / dslope langerTau s x -
          (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x +
            c⁻¹ * hadInt (fun t => t * 1) (deriv (deriv G)) s x) /
            (dslope langerTau s x + c⁻¹ * dslope G s x)) x :=
      (hA.log ha0).sub ((hA.add (hB.const_mul c⁻¹)).log hs0)
    rw [hchart s hsW]
    refine hd.congr_deriv ?_
    generalize hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x = α
    generalize hadInt (fun t => t * 1) (deriv (deriv G)) s x = β
    generalize dslope langerTau s x = a at ha0 hs0 ⊢
    generalize dslope G s x = b at hs0 ⊢
    generalize c⁻¹ = e at hs0 ⊢
    field_simp
    ring
  have hev : (fun y' => deriv (fun x' => chartKerOf D Q c x' y') x) =ᶠ[𝓝 y]
      (fun s => c⁻¹ * (hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x * dslope G s x -
          hadInt (fun t => t * 1) (deriv (deriv G)) s x * dslope langerTau s x) /
          (dslope langerTau s x * (dslope langerTau s x + c⁻¹ * dslope G s x))) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyU) fun s hs => (hstep s hs).deriv
  have key := k3m_mixed_bounds (U := Ioo (xiStar - m / 5) (xiStar + m / 5)) isOpen_Ioo
    (a := fun s => dslope langerTau s x)
    (a1 := fun s => hadInt (fun t => (1 - t) * 1) (deriv (deriv langerTau)) s x)
    (a2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * 1)) (deriv (deriv (deriv langerTau))) s x)
    (b := fun s => dslope G s x)
    (b1 := fun s => hadInt (fun t => (1 - t) * 1) (deriv (deriv G)) s x)
    (b2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * 1)) (deriv (deriv (deriv G))) s x)
    (α := fun s => hadInt (fun t => t * 1) (deriv (deriv langerTau)) s x)
    (α1 := fun s => hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv langerTau))) s x)
    (α2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * (t * 1)))
      (deriv (deriv (deriv (deriv langerTau)))) s x)
    (β := fun s => hadInt (fun t => t * 1) (deriv (deriv G)) s x)
    (β1 := fun s => hadInt (fun t => (1 - t) * (t * 1)) (deriv (deriv (deriv G))) s x)
    (β2 := fun s => hadInt (fun t => (1 - t) * ((1 - t) * (t * 1))) (deriv (deriv (deriv (deriv G)))) s x)
    (ε := c⁻¹) (K := Mt + Mh + 1) hεpos hK hK1
    (fun s hs => (hτb s hs).1) (fun s hs => (hτb s hs).2.1)
    (fun s hs => (hGb' s hs).1) (fun s hs => (hGb' s hs).2.1)
    (fun s hs => (hτb s hs).2.2.1) (fun s hs => (hτb s hs).2.2.2.1)
    (fun s hs => (hGb' s hs).2.2.1) (fun s hs => (hGb' s hs).2.2.2.1)
    (fun s hs => hlw s hs)
    (fun s hs => ((hτb s hs).2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hGb' s hs).2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.2.2.1).trans hKt)
    (fun s hs => ((hτb s hs).2.2.2.2.2.2.2.2.2).trans hKt)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.2.2.1).trans hKh)
    (fun s hs => ((hGb' s hs).2.2.2.2.2.2.2.2.2).trans hKh)
    hyU
  have e1 := hev.deriv_eq
  have e2 := hev.deriv.deriv_eq
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact key.1
  · rw [e2]
    exact key.2


/-- **K3 mixed chart-kernel bounds (full headline).** There are `ρ > 0`, `c₀ ≥ 1` and `Cg ≥ 0` such that for every
`UpperParams` `P`, `c ≥ c₀` with `0 < delta P c < 1/4` and `x, y ∈ [ξ* - ρ, ξ* + ρ]`, all six bounds hold with
right-hand side `Cg / c`: the value `|chartKer P c x y|`, the first and second `y`-derivatives, the `x`-derivative
`∂_x chartKer P c · y` at `x`, and the two mixed derivatives `∂_y ∂_x` and `∂_y² ∂_x` at `(x, y)`. -/
theorem k3_chartKer_bounds_fullOf (D : OuterTipDatum) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ P : UpperParams, ∀ c : ℝ, c₀ ≤ c → 0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 / 4 →
        ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ y ∈ Icc (xiStar - ρ) (xiStar + ρ),
          |chartKerOf D P.toCutoffParams c x y| ≤ Cg / c ∧
          |deriv (fun y' => chartKerOf D P.toCutoffParams c x y') y| ≤ Cg / c ∧
          |deriv (deriv (fun y' => chartKerOf D P.toCutoffParams c x y')) y| ≤ Cg / c ∧
          |deriv (fun x' => chartKerOf D P.toCutoffParams c x' y) x| ≤ Cg / c ∧
          |deriv (fun y' => deriv (fun x' => chartKerOf D P.toCutoffParams c x' y') x) y| ≤ Cg / c ∧
          |deriv (deriv (fun y' => deriv (fun x' => chartKerOf D P.toCutoffParams c x' y') x)) y| ≤ Cg / c := by
  obtain ⟨ρ1, hρ1, c1, hc1, Cg1, hCg1, H1⟩ := k3_chartKer_boundsOf D
  obtain ⟨m, hm, Mt, Mh, hMt, hMh, hV4, hVlow, hVτ, hVψ, hVψb⟩ := k3m_tip_windowOf D
  have hK1 : (1 : ℝ) ≤ Mt + Mh + 1 := by linarith
  refine ⟨min ρ1 (m / 10), lt_min hρ1 (by linarith), max c1 (4 * (Mt + Mh + 1)),
    le_max_of_le_right (by linarith), max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)),
    le_max_of_le_left hCg1, ?_⟩
  intro P c hc hδ0 hδ1 x hx y hy
  have hc4 : 4 * (Mt + Mh + 1) ≤ c := le_trans (le_max_right _ _) hc
  have hcpos : 0 < c := by linarith
  have hc1' : c1 ≤ c := le_trans (le_max_left _ _) hc
  have hmin1 : min ρ1 (m / 10) ≤ ρ1 := min_le_left _ _
  have hmin2 : min ρ1 (m / 10) ≤ m / 10 := min_le_right _ _
  have hx1 : x ∈ Icc (xiStar - ρ1) (xiStar + ρ1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy1 : y ∈ Icc (xiStar - ρ1) (xiStar + ρ1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hx2 : x ∈ Icc (xiStar - m / 10) (xiStar + m / 10) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy2 : y ∈ Icc (xiStar - m / 10) (xiStar + m / 10) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdiv : ∀ A B : ℝ, A ≤ B → A / c ≤ B / c := fun A B h => div_le_div_of_nonneg_right h hcpos.le
  have hK : c⁻¹ * (Mt + Mh + 1) ≤ 1 / 4 := by
    rw [inv_mul_le_iff₀ hcpos]
    linarith
  have hCg1le : Cg1 ≤ max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)) :=
    le_max_left _ _
  have hCg4 : 1024 * (Mt + Mh + 1) ^ 4 ≤ max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hCg6 : 98304 * (Mt + Mh + 1) ^ 6 ≤ max Cg1 (max (1024 * (Mt + Mh + 1) ^ 4) (98304 * (Mt + Mh + 1) ^ 6)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨A1, A2, A3, A4⟩ := H1 P c hc1' hδ0 hδ1 x hx1 y hy1
  have hG4 := hVψ (delta P.toCutoffParams c) hδ0 hδ1
  have hGb := hVψb (delta P.toCutoffParams c) hδ0 hδ1
  have hchart : ∀ y' ∈ Ioo (xiStar - (m : ℝ)) (xiStar + m),
      (fun x' => chartKerOf D P.toCutoffParams c x' y') = fun x' => Real.log (dslope langerTau y' x') -
        Real.log (dslope langerTau y' x' + c⁻¹ * dslope (fun s => UpperE0.psiDeltaOf D (delta P.toCutoffParams c) (langerTau s)) y' x') :=
    fun y' hy' => k3_chartKer_eq_centre_yOf D P.toCutoffParams c
      ((hV4.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy'))
      (((hG4).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy'))
  obtain ⟨B5, B6⟩ := k3m_mixed_ptOf D P.toCutoffParams hm hMt hMh hV4 hVlow hVτ hG4 hGb hcpos hchart hK hx2 hy2
  refine ⟨A1.trans (hdiv _ _ hCg1le), A2.trans (hdiv _ _ hCg1le), A3.trans (hdiv _ _ hCg1le),
    A4.trans (hdiv _ _ hCg1le), ?_, ?_⟩
  · refine B5.trans ?_
    rw [show 1024 * c⁻¹ * (Mt + Mh + 1) ^ 4 = (1024 * (Mt + Mh + 1) ^ 4) / c by ring]
    exact hdiv _ _ hCg4
  · refine B6.trans ?_
    rw [show 98304 * c⁻¹ * (Mt + Mh + 1) ^ 6 = (98304 * (Mt + Mh + 1) ^ 6) / c by ring]
    exact hdiv _ _ hCg6


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3m_tip_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3m_tip_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3m_mixed_ptOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3m_mixed_ptOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k3_chartKer_bounds_fullOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k3_chartKer_bounds_fullOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
