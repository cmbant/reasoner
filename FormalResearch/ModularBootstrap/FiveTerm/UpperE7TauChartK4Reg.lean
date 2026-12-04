module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK4Cut
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartKernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK3Mixed
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceL2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceGeo

/-!
# FIVE-U package E7, part 102 (K4): `TauChartKernel` from the uniform node location

`tauChartKernel_reg`-type assembly: with the cutoff kernel `Ψ̃(x, y) = χ(x) χ(y) chartKer P c x y`,

* `chartKer` is `C^3` on the tip window `U × U`, `U = (ξ_* - σ, ξ_* + σ)` (K2; slope positivity from `τ' ≥ 1/2`
  and `τ̂' ≥ 1/4` for `c ≥ 4 M_H`; `δ ∈ (0, 1/4)` for `(16 K_δ)² + 1 ≤ c`);
* `Ψ̃` is `C^3` on `ℝ²` (K4 cut), equal to `chartKer` on `I × I`, `I = [ξ_* - σ/4, ξ_* + σ/4]`;
* on the `PieceReg` window `[lo, x_split]` (inside `ξ_* ± σ/8`), `pieceL (Ψ̃ x ·) = pieceL (chartKer x ·)` and the `x`-derivative
  is `pieceL (∂_x Ψ̃(x, ·))`; both are bounded by `pieceL_bound` with the six K3 bounds (`k3_chartKer_bounds_full`).

The one input not proved here is `NodeLocAll`: the nodes `χ̃_k` (`2 ≤ k ≤ 2N`), `χ'_1(d)`, `x_split` and `Y_c` lie within
`w` of `ξ_*` *uniformly in `P`* with `ν_0 ≤ ν_n(w)`. The library gives this for `k ≤ N` (`mid_point`), for `Y_c`
(`chiSh_sizes`), but the tapered sites `N < k ≤ 2N` and `k = 1` only with constants existential in `P` (`taper_zeroth`,
`sigmaHat_site_error`).  Class: proved modulo `NodeLocAll`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform node location (input).** For every window `w > 0` there is `ν_n`, uniform in `P`, such that for `ν_0 ≤ ν_n` and
`c` large (threshold depending on `P`), for every `|d| ≤ min(1/100, c^{-1/3})`: `N_split ≥ 1`, the nodes `χ̃_k` (`2 ≤ k ≤ 2N_split`),
`χ'_1(d)`, `x_split = χ̃_{N_split}` and `Y_c` lie within `w` of `ξ_*`. -/
def NodeLoc (w : ℝ) : Prop :=
  ∃ νn : ℝ, 0 < νn ∧ ∀ P : UpperParams, P.ν0 ≤ νn → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      1 ≤ Nsplit P.toCutoffParams c ∧
      (∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
        |chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) - xiStar| ≤ w) ∧
      |chi1 P.toCutoffParams c d - xiStar| ≤ w ∧
      |xsplit P.toCutoffParams c - xiStar| ≤ w ∧
      |pieceYc P.toCutoffParams c - xiStar| ≤ w

/-- The uniform node-location input for every window. -/
def NodeLocAll : Prop := ∀ w : ℝ, 0 < w → NodeLoc w

/-- A continuous function is bounded on a compact interval. -/
theorem bound_on_Icc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun t ht => by
    rw [← Real.norm_eq_abs]; exact (hC t ht).trans (le_max_left _ _)⟩

/-- The tip derivative of `τ̂` is at least `1/4` when `c ≥ 4 M_H` (`τ' ≥ 1/2` and `|c⁻¹ (ψ_δ ∘ τ)'| ≤ 1/4`). -/
theorem k4_tauHat_deriv_quarter (P : CutoffParams) {a b T MH c : ℝ} (hc0 : 0 < c) (hc : 4 * MH ≤ c)
    (hψ : ContDiffOn ℝ ⊤ (psiDelta (delta P c)) (Ioo (-T) T))
    (hτ : ∀ x ∈ Icc a b, langerTau x ∈ Ioo (-T) T ∧ 1 / 2 ≤ deriv langerTau x ∧ DifferentiableAt ℝ langerTau x)
    (hD : ∀ x ∈ Icc a b, |deriv (fun s => psiDelta (delta P c) (langerTau s)) x| ≤ MH) :
    ∀ x ∈ Icc a b, DifferentiableAt ℝ (tauHat P c) x ∧ 1 / 4 ≤ deriv (tauHat P c) x := by
  intro x hx
  obtain ⟨hTx, hd1, hdτ⟩ := hτ x hx
  have hψd : DifferentiableAt ℝ (psiDelta (delta P c)) (langerTau x) :=
    (hψ.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hTx.1 hTx.2)
  have hcomp : DifferentiableAt ℝ (fun s => psiDelta (delta P c) (langerTau s)) x := hψd.comp x hdτ
  have hderiv : HasDerivAt (fun s => langerTau s + c⁻¹ * psiDelta (delta P c) (langerTau s))
      (deriv langerTau x + c⁻¹ * deriv (fun s => psiDelta (delta P c) (langerTau s)) x) x :=
    hdτ.hasDerivAt.add (hcomp.hasDerivAt.const_mul c⁻¹)
  have htau : tauHat P c = fun s => langerTau s + c⁻¹ * psiDelta (delta P c) (langerTau s) := rfl
  refine ⟨?_, ?_⟩
  · rw [htau]; exact hderiv.differentiableAt
  · rw [htau, hderiv.deriv]
    have hinv : c⁻¹ * MH ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ hc0]; linarith
    have hDx := abs_le.mp (hD x hx)
    have hc' : 0 < c⁻¹ := inv_pos.mpr hc0
    have h1 : c⁻¹ * -MH ≤ c⁻¹ * deriv (fun s => psiDelta (delta P c) (langerTau s)) x :=
      mul_le_mul_of_nonneg_left hDx.1 hc'.le
    have h2 : c⁻¹ * -MH = -(c⁻¹ * MH) := by ring
    linarith

/-- **`C^3` regularity of the chart kernel on the tip window** (K2 with its slope-positivity hypothesis discharged). -/
theorem chartKer_C3_k4 (P : UpperParams) {σ T MH : ℝ} (hσ1 : σ < xiStar)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-T) T))
    (hτ : ∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      langerTau x ∈ Ioo (-T) T ∧ 1 / 2 ≤ deriv langerTau x ∧ DifferentiableAt ℝ langerTau x)
    (hD : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      |deriv (fun s => psiDelta δ (langerTau s)) x| ≤ MH) :
    ∃ c0 : ℝ, 2 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKer P.toCutoffParams c p.1 p.2)
      (Ioo (xiStar - σ) (xiStar + σ) ×ˢ Ioo (xiStar - σ) (xiStar + σ)) := by
  refine ⟨max (max 2 (4 * MH)) ((16 * P.Kδ) ^ 2 + 1), le_trans (le_max_left _ _) (le_max_left _ _),
    fun c hc => ?_⟩
  have hc2 : 2 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc4 : 4 * MH ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  have hδ0 : 0 < delta P.toCutoffParams c := delta_pos P.toCutoffParams (by linarith)
  have hδ1 : delta P.toCutoffParams c < 1 / 4 := delta_lt_quarter P.toCutoffParams hcK
  have hUpos : Ioo (xiStar - σ) (xiStar + σ) ⊆ Ioi 0 := fun x hx => by
    show (0 : ℝ) < x
    linarith [hx.1]
  have hIcc : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), t ∈ Icc (xiStar - σ) (xiStar + σ) :=
    fun t ht => ⟨ht.1.le, ht.2.le⟩
  have hpos : ∀ x ∈ Ioo (xiStar - σ) (xiStar + σ), ∀ y ∈ Ioo (xiStar - σ) (xiStar + σ),
      0 < dslope langerTau y x ∧ 0 < dslope (tauHat P.toCutoffParams c) y x := by
    intro x hx y hy
    refine ⟨?_, ?_⟩
    · exact dslope_pos_of_deriv_ge (fun t ht => (hτ t ht).2.2)
        (fun t ht => by linarith [(hτ t ht).2.1]) (hIcc y hy) (hIcc x hx)
    · have hq := k4_tauHat_deriv_quarter P.toCutoffParams hc0 hc4 (hψ _ hδ0 hδ1) hτ
        (hD _ hδ0 hδ1)
      exact dslope_pos_of_deriv_ge (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2)
        (hIcc y hy) (hIcc x hx)
  exact chartKer_contDiffOn_three P.toCutoffParams c isOpen_Ioo (convex_Ioo _ _) hUpos T
    (fun δ h0 h1 => hψ δ h0 h1) (fun x hx => (hτ x (hIcc x hx)).1) ⟨hδ0, hδ1⟩ hpos

/-- Geometry of the tip window: `σ` (below `ρ_3`, `1` and `ξ_*`), `T` and `M_H` with all the needed facts on `[ξ_* - σ, ξ_* + σ]`. -/
theorem k4_window (ρ3 : ℝ) (hρ3 : 0 < ρ3) : ∃ σ T MH : ℝ, 0 < σ ∧ σ ≤ ρ3 ∧ σ ≤ 1 ∧ σ < xiStar ∧ 0 < T ∧ 0 ≤ MH ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-T) T)) ∧
    (∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      langerTau x ∈ Ioo (-T) T ∧ 1 / 2 ≤ deriv langerTau x ∧ DifferentiableAt ℝ langerTau x) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      |deriv (fun s => psiDelta δ (langerTau s)) x| ≤ MH) := by
  obtain ⟨m, hm, Mt, Mh, hMt, hMh, hV4, hVlow, -, -, -⟩ := k3m_tip_window
  obtain ⟨τ0, ρj, MH0, hτ0, hρj, h2ρ, hC4j, -, -, hjet⟩ := tau_psi_jet_near_tip
  obtain ⟨T0, hT0, hψ0⟩ := exists_psiDelta_window
  have hxs0 := xiStar_pos
  have hcont : ContinuousAt langerTau xiStar :=
    hC4j.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δτ, hδτ, hδτb⟩ := Metric.continuousAt_iff.mp hcont T0 hT0
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ,
      σ = min (min (min ρ3 1) (xiStar / 2)) (min (min (m / 2) (ρj / 2)) (δτ / 2)) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by
    rw [hσdef]
    exact lt_min (lt_min (lt_min hρ3 one_pos) (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  have hσρ3 : σ ≤ ρ3 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ1 : σ ≤ 1 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσξ : σ ≤ xiStar / 2 := by
    rw [hσdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hσm : σ ≤ m / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσρj : σ ≤ ρj / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσδ : σ ≤ δτ / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have habs : ∀ x ∈ Icc (xiStar - σ) (xiStar + σ), |x - xiStar| ≤ σ :=
    fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨σ, T0, max MH0 0, hσpos, hσρ3, hσ1, by linarith, hT0, le_max_right _ _, hψ0,
    fun x hx => ?_, fun δ h0 h1 x hx => ?_⟩
  · have hxa := habs x hx
    have hxm : x ∈ Ioo (xiStar - m) (xiStar + m) := by
      have := abs_le.mp hxa
      constructor <;> linarith [this.1, this.2]
    have hxd : dist x xiStar < δτ := by
      rw [Real.dist_eq]; linarith
    have hτb := hδτb hxd
    rw [Real.dist_eq, langerTau_xiStar, sub_zero] at hτb
    refine ⟨⟨(abs_lt.mp hτb).1, (abs_lt.mp hτb).2⟩, hVlow x hxm, ?_⟩
    exact (hV4.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hxm.1 hxm.2)
  · have hxa := habs x hx
    have hxρ : x ∈ Icc (xiStar - ρj) (xiStar + ρj) := by
      constructor <;> linarith [(abs_le.mp hxa).1, (abs_le.mp hxa).2]
    have hb := hjet δ h0 h1 x hxρ 1 (by norm_num)
    rw [iteratedDeriv_one] at hb
    exact hb.trans (le_max_left _ _)

/-- Bounds of a `χ`-cutoff of a slice, at every `y`, from bounds on the slice on the open set `U`. -/
theorem cut_slice_all {χ f : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {a b : ℝ} (hab : Icc a b ⊆ U) (hχ0 : ∀ t, t ∉ Icc a b → χ t = 0)
    {K B M0 M1 M2 : ℝ} (hK : (M1 + M0) ≤ K ∧ (M2 + 2 * M1 + M0) ≤ K) (hKB : 0 ≤ K * B) (hB : 0 ≤ B)
    (hM0 : ∀ t ∈ U, |χ t| ≤ M0) (hM1 : ∀ t ∈ U, |deriv χ t| ≤ M1) (hM2 : ∀ t ∈ U, |deriv (deriv χ) t| ≤ M2)
    (hf0 : ∀ t ∈ U, |f t| ≤ B) (hf1 : ∀ t ∈ U, |deriv f t| ≤ B) (hf2 : ∀ t ∈ U, |deriv (deriv f) t| ≤ B)
    (y : ℝ) :
    |deriv (fun t => χ t * f t) y| ≤ K * B ∧ |deriv (deriv (fun t => χ t * f t)) y| ≤ K * B := by
  by_cases hy : y ∈ Icc a b
  · have hyU : y ∈ U := hab hy
    obtain ⟨h1, h2⟩ := cut_bounds hχ hU hf hyU (hM0 y hyU) (hM1 y hyU) (hM2 y hyU) (hf0 y hyU) (hf1 y hyU)
      (hf2 y hyU)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK.1 hB), h2.trans (mul_le_mul_of_nonneg_right hK.2 hB)⟩
  · have hev : (fun t => χ t * f t) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with t ht
      simp [hχ0 t ht]
    have hd := hev.deriv
    rw [hev.deriv_eq, hd.deriv_eq]
    simp only [deriv_const', abs_zero]
    exact ⟨hKB, hKB⟩

/-- **`PieceReg` for `pieceL ∘ chartKer`**, from the uniform node location `NodeLocAll`. -/
theorem tauChartKernel_of_nodeLoc (hN : NodeLocAll) : TauChartKernel := by
  obtain ⟨ρ3, hρ3, c3, hc3, Cg, hCg, hK3⟩ := k3_chartKer_bounds_full
  obtain ⟨σ, T, MH, hσ, hσρ, hσ1, hσξ, hT, hMH, hψ, hτ, hD⟩ := k4_window ρ3 hρ3
  obtain ⟨νn, hνn, hNL⟩ := hN (σ / 8) (by positivity)
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unif
  obtain ⟨χ, hχC, hχ1, hχ0⟩ := exists_chartCutoff xiStar (σ / 4) (σ / 2) (by positivity) (by linarith)
  have hxs0 := xiStar_pos
  have hχ'C : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχC).2
  have hχ''C : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ'C).2
  obtain ⟨M0, hM0n, hM0⟩ := bound_on_Icc hχC.continuous (xiStar - σ) (xiStar + σ)
  obtain ⟨M1, hM1n, hM1⟩ := bound_on_Icc hχ'C.continuous (xiStar - σ) (xiStar + σ)
  obtain ⟨M2, hM2n, hM2⟩ := bound_on_Icc hχ''C.continuous (xiStar - σ) (xiStar + σ)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * (M0 + M1 + M2) + 1 := ⟨_, rfl⟩
  have hKge : (M1 + M0) ≤ K ∧ (M2 + 2 * M1 + M0) ≤ K := by
    constructor <;> rw [hKdef] <;> linarith
  have hKpos : 0 ≤ K := by rw [hKdef]; linarith
  have hUsub : Ioo (xiStar - σ) (xiStar + σ) ⊆ Icc (xiStar - σ) (xiStar + σ) := Ioo_subset_Icc_self
  have hIR : Icc (xiStar - σ / 2) (xiStar + σ / 2) ⊆ Ioo (xiStar - σ) (xiStar + σ) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨min rg (σ / 8), lt_min hrg (by positivity), min νn (kTip / 10),
    lt_min hνn (div_pos kTip_pos (by norm_num)), fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans (min_le_right _ _)
  have hνn' : P.ν0 ≤ νn := hP.trans (min_le_left _ _)
  have hρr : ρ₂ ≤ rg := hρ₂.trans (min_le_left _ _)
  have hρσ : ρ₂ ≤ σ / 8 := hρ₂.trans (min_le_right _ _)
  obtain ⟨c1N, hc1N, hNL'⟩ := hNL P hνn'
  obtain ⟨Cb, c1b, hCb, hc1b, hLb⟩ := pieceL_bound P hν (pieceL2BoundAll P hν)
  obtain ⟨c1h, hc1h, hhd⟩ := pieceL_hasDerivAt P hν
  obtain ⟨c0K, hc0K, hK2⟩ := chartKer_C3_k4 P hσξ hψ hτ hD
  obtain ⟨B1, c1g, hB1, hc1g, hgeo⟩ := hU P hν
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = max (max (max c1N c1b) (max c1h c0K)) (max (max (max c3 c1g) 2) ((16 * P.Kδ) ^ 2 + 1)) :=
    ⟨_, rfl⟩
  have hthr : c1N ≤ c₂ ∧ c1b ≤ c₂ ∧ c1h ≤ c₂ ∧ c0K ≤ c₂ ∧ c3 ≤ c₂ ∧ c1g ≤ c₂ ∧ 2 ≤ c₂ ∧
      (16 * P.Kδ) ^ 2 + 1 ≤ c₂ := by
    rw [hc₂]; simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  refine ⟨2 * Cb * K * Cg, c₂, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCb) hKpos) hCg,
    by linarith [hthr.2.2.2.2.2.2.1], fun c d hc _ _ _ hd hd3 lo hlo1 hlo2 => ?_⟩
  have hcN : c1N ≤ c := hthr.1.trans hc
  have hcb : c1b ≤ c := hthr.2.1.trans hc
  have hch : c1h ≤ c := hthr.2.2.1.trans hc
  have hc0K' : c0K ≤ c := hthr.2.2.2.1.trans hc
  have hc3' : c3 ≤ c := hthr.2.2.2.2.1.trans hc
  have hcg : c1g ≤ c := hthr.2.2.2.2.2.1.trans hc
  have h2c : 2 ≤ c := hthr.2.2.2.2.2.2.1.trans hc
  have hcδ : (16 * P.Kδ) ^ 2 + 1 ≤ c := hthr.2.2.2.2.2.2.2.trans hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hδ0 : 0 < delta P.toCutoffParams c := delta_pos P.toCutoffParams (by linarith)
  have hδ1 : delta P.toCutoffParams c < 1 / 4 := delta_lt_quarter P.toCutoffParams hcδ
  obtain ⟨hN1, hnodes, hchi1, hxsp, hYc⟩ := hNL' c hcN d hd hd3
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  have hfin := bad7_window_finite P c lo (by omega) hmono hge
  have hW : ∀ x ∈ Icc lo (xsplit P.toCutoffParams c), |x - xiStar| ≤ σ / 8 := by
    intro x hx
    have h1 := abs_le.mp hxsp
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, h1.1, h1.2, hlo1, hρσ]
  have hxI : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 → x ∈ Ioo (xiStar - σ / 4) (xiStar + σ / 4) := by
    intro x hx
    have h1 := abs_le.mp hx
    constructor <;> linarith [h1.1, h1.2]
  have hker : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 → x ∈ kerWin := by
    intro x hx
    have h1 := abs_le.mp hx
    show x ∈ Ioo (xiStar / 2) (xiStar + 2)
    constructor <;> linarith [h1.1, h1.2]
  -- the cutoff kernel
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ → ℝ → ℝ, ∀ x y, Ψ x y = χ x * χ y * chartKer P.toCutoffParams c x y :=
    ⟨fun x y => χ x * χ y * chartKer P.toCutoffParams c x y, fun _ _ => rfl⟩
  have hK2c : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKer P.toCutoffParams c p.1 p.2)
      (Ioo (xiStar - σ) (xiStar + σ) ×ˢ Ioo (xiStar - σ) (xiStar + σ)) := hK2 c hc0K'
  have hΨu : Function.uncurry Ψ = fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P.toCutoffParams c p.1 p.2 :=
    funext fun p => hΨdef p.1 p.2
  have hΨC : ContDiff ℝ 3 (Function.uncurry Ψ) := by
    rw [hΨu]
    exact cutoff_chartKer_contDiff3 P.toCutoffParams c isOpen_Ioo xiStar (σ / 2) hIR χ hχC hχ0 hK2c
  have hΨ2 : ContDiffOn ℝ 2 (Function.uncurry Ψ) (Ioi 0 ×ˢ Ioi 0) := (hΨC.of_le (by norm_num)).contDiffOn
  have hΨd : ContDiff ℝ 2 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) p (1, 0)) :=
    (hΨC.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hΨ1 : ContDiffOn ℝ 2 (Function.uncurry (fun x y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)))
      (Ioi 0 ×ˢ Ioi 0) := hΨd.contDiffOn
  have hΨdiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry Ψ) p :=
    fun p => hΨC.differentiable (by norm_num) p
  -- `x`-slice of the cutoff kernel
  have hgx : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 → ∀ y : ℝ,
      fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0) = χ y * deriv (fun t => chartKer P.toCutoffParams c t y) x := by
    intro x hx y
    rw [fderiv_pair_eq_deriv (hΨdiff (x, y))]
    have hfun : (fun t => Function.uncurry Ψ (t, y)) =
        fun t => χ t * χ y * chartKer P.toCutoffParams c t y := funext fun t => hΨdef t y
    rw [hfun]
    exact cut_slice_deriv χ hχ1 (hxI x hx) y
  -- `pieceL` is unchanged by the cutoff on the window
  have hGE : ∀ x ∈ Ioo (xiStar - σ / 4) (xiStar + σ / 4),
      pieceL P c d (Ψ x) = pieceL P c d (chartKer P.toCutoffParams c x) := by
    intro x hx
    refine pieceL_congr_of_eq P c d (σ / 4) (by linarith) (Ψ x) (chartKer P.toCutoffParams c x) ?_ ?_ ?_ ?_
    · intro y hy
      have hxI4 : x ∈ Icc (xiStar - σ / 4) (xiStar + σ / 4) := ⟨hx.1.le, hx.2.le⟩
      rw [hΨdef, hχ1 x hxI4, hχ1 y hy]
      ring
    · have h := abs_le.mp hYc
      linarith [h.2]
    · intro j hj
      have h := abs_le.mp (hnodes j hj)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h := abs_le.mp hchi1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- bounds on the two slices of the cutoff kernel, at every `y`
  have hbdslice : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 →
      (∀ y : ℝ, |deriv (fun y' => Ψ x y') y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => Ψ x y')) y| ≤ K * (Cg / c)) ∧
      (∀ y : ℝ, |deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0)) y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0))) y| ≤ K * (Cg / c)) := by
    intro x hx
    have hxa := abs_le.mp hx
    have hxU : x ∈ Ioo (xiStar - σ) (xiStar + σ) := ⟨by linarith [hxa.1], by linarith [hxa.2]⟩
    have hxρ : x ∈ Icc (xiStar - ρ3) (xiStar + ρ3) := ⟨by linarith [hxa.1], by linarith [hxa.2]⟩
    have hK6 : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ),
        |chartKer P.toCutoffParams c x t| ≤ Cg / c ∧
        |deriv (fun y' => chartKer P.toCutoffParams c x y') t| ≤ Cg / c ∧
        |deriv (deriv (fun y' => chartKer P.toCutoffParams c x y')) t| ≤ Cg / c ∧
        |deriv (fun x' => chartKer P.toCutoffParams c x' t) x| ≤ Cg / c ∧
        |deriv (fun y' => deriv (fun x' => chartKer P.toCutoffParams c x' y') x) t| ≤ Cg / c ∧
        |deriv (deriv (fun y' => deriv (fun x' => chartKer P.toCutoffParams c x' y') x)) t| ≤ Cg / c := by
      intro t ht
      exact hK3 P c hc3' hδ0 hδ1 x hxρ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hB : 0 ≤ Cg / c := div_nonneg hCg hc0.le
    have hKB : 0 ≤ K * (Cg / c) := mul_nonneg hKpos hB
    have hM0' : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), |χ t| ≤ M0 := fun t ht => hM0 t (hUsub ht)
    have hM1' : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), |deriv χ t| ≤ M1 := fun t ht => hM1 t (hUsub ht)
    have hM2' : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), |deriv (deriv χ) t| ≤ M2 := fun t ht => hM2 t (hUsub ht)
    have hxχ : χ x = 1 := hχ1 x ⟨(hxI x hx).1.le, (hxI x hx).2.le⟩
    -- value slice: `Ψ x · = χ · · chartKer x ·`
    have hfU : ContDiffOn ℝ 2 (fun y' => chartKer P.toCutoffParams c x y') (Ioo (xiStar - σ) (xiStar + σ)) := by
      have h3 : ContDiffOn ℝ 3 (fun y' => chartKer P.toCutoffParams c x y') (Ioo (xiStar - σ) (xiStar + σ)) :=
        hK2c.comp ((contDiffOn_const (c := x)).prodMk contDiffOn_id) (fun y hy => ⟨hxU, hy⟩)
      exact h3.of_le (by norm_num)
    have hΨx : (fun y' => Ψ x y') = fun t => χ t * (fun y' => chartKer P.toCutoffParams c x y') t := by
      funext t; rw [hΨdef, hxχ]; ring
    have hval : ∀ y : ℝ, |deriv (fun y' => Ψ x y') y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => Ψ x y')) y| ≤ K * (Cg / c) := by
      intro y
      rw [hΨx]
      exact cut_slice_all hχC isOpen_Ioo hfU hIR hχ0 hKge hKB hB hM0' hM1' hM2'
        (fun t ht => (hK6 t ht).1) (fun t ht => (hK6 t ht).2.1) (fun t ht => (hK6 t ht).2.2.1) y
    -- derivative slice: `∂_x Ψ(x, ·) = χ · ∂_x chartKer(x, ·)`
    have hFd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => chartKer P.toCutoffParams c q.1 q.2) p (1, 0))
        (Ioo (xiStar - σ) (xiStar + σ) ×ˢ Ioo (xiStar - σ) (xiStar + σ)) :=
      (hK2c.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (m := 2) (by norm_num)).clm_apply contDiffOn_const
    have hfA : ContDiffOn ℝ 2 (fun y => deriv (fun s => chartKer P.toCutoffParams c s y) x)
        (Ioo (xiStar - σ) (xiStar + σ)) := by
      have hc2 := hFd.comp ((contDiffOn_const (c := x)).prodMk contDiffOn_id) (fun y hy => ⟨hxU, hy⟩)
      refine hc2.congr fun y hy => ?_
      have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => chartKer P.toCutoffParams c q.1 q.2) (x, y) :=
        (hK2c.differentiableOn (by norm_num)).differentiableAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hxU, hy⟩)
      exact (fderiv_pair_eq_deriv hdiff).symm
    have hΦe : (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) =
        fun t => χ t * (fun y => deriv (fun s => chartKer P.toCutoffParams c s y) x) t :=
      funext fun y => hgx x hx y
    have hval' : ∀ y : ℝ, |deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0)) y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0))) y| ≤ K * (Cg / c) := by
      intro y
      rw [hΦe]
      exact cut_slice_all hχC isOpen_Ioo hfA hIR hχ0 hKge hKB hB hM0' hM1' hM2'
        (fun t ht => (hK6 t ht).2.2.2.1) (fun t ht => (hK6 t ht).2.2.2.2.1)
        (fun t ht => (hK6 t ht).2.2.2.2.2) y
    exact ⟨hval, hval'⟩
  have hg0C : ∀ x : ℝ, ContDiff ℝ 2 (fun y => Ψ x y) := fun x =>
    (hΨC.of_le (by norm_num)).comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have hg1C : ∀ x : ℝ, ContDiff ℝ 2 (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) := fun x =>
    hΨd.comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have hKB' : 0 ≤ K * (Cg / c) := mul_nonneg hKpos (div_nonneg hCg hc0.le)
  -- the derivative of `F` is the `x`-derivative of the cutoff
  have hdF : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 →
      deriv (fun x' => pieceL P c d (chartKer P.toCutoffParams c x')) x =
        pieceL P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) := by
    intro x hx
    have hD' := hhd c hch d hd Ψ hΨ2 x (hker x hx)
    have hev : (fun x' => pieceL P c d (chartKer P.toCutoffParams c x')) =ᶠ[𝓝 x]
        (fun x' => pieceL P c d (Ψ x')) := by
      filter_upwards [Ioo_mem_nhds (hxI x hx).1 (hxI x hx).2] with x' hx'
      exact (hGE x' hx').symm
    exact (hD'.congr_of_eventuallyEq hev).deriv
  have hnum : ∀ Cq : ℝ, 0 ≤ Cq → Cb * (K * (Cg / c)) / c ≤ Cb * K * Cg / c := by
    intro Cq _
    have hpos : 0 ≤ Cb * K * Cg / c := div_nonneg (mul_nonneg (mul_nonneg hCb hKpos) hCg) hc0.le
    have e : Cb * (K * (Cg / c)) / c = (Cb * K * Cg / c) * (1 / c) := by ring
    rw [e]
    exact mul_le_of_le_one_right hpos (by rw [div_le_one hc0]; linarith)
  have hbdx : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 →
      |pieceL P c d (chartKer P.toCutoffParams c x)| +
        |deriv (fun x' => pieceL P c d (chartKer P.toCutoffParams c x')) x| ≤ 2 * Cb * K * Cg / c := by
    intro x hx
    rw [hdF x hx]
    have hA : |pieceL P c d (chartKer P.toCutoffParams c x)| ≤ Cb * (K * (Cg / c)) / c := by
      rw [← hGE x (hxI x hx)]
      exact hLb c hcb d hd hd3 (Ψ x) (K * (Cg / c)) hKB' (hg0C x).contDiffOn
        (fun y _ => (hbdslice x hx).1 y)
    have hB' : |pieceL P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0))| ≤
        Cb * (K * (Cg / c)) / c :=
      hLb c hcb d hd hd3 _ (K * (Cg / c)) hKB' (hg1C x).contDiffOn (fun y _ => (hbdslice x hx).2 y)
    have h1 := hnum 0 le_rfl
    have hfin2 : 2 * Cb * K * Cg / c = 2 * (Cb * K * Cg / c) := by ring
    linarith
  refine ⟨fun x' => pieceL P c d (Ψ x'),
    fun x' => pieceL P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x', y) (1, 0)),
    {x : ℝ | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ Bad7 P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hhd c hch d hd Ψ hΨ2 x (hker x (hW x hx))).hasDerivWithinAt, ?_,
    fun x hx _ => hGE x (hxI x (hW x hx)), fun x hx _ => hbdx x (hW x (Ioo_subset_Icc_self hx))⟩
  intro x hx
  exact ((hhd c hch d hd (fun x y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) hΨ1 x
    (hker x (hW x hx))).continuousAt).continuousWithinAt


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartKernel_of_nodeLoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartKernel_of_nodeLoc

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform node location (input).** For every window `w > 0` there is `ν_n`, uniform in `P`, such that for `ν_0 ≤ ν_n` and
`c` large (threshold depending on `P`), for every `|d| ≤ min(1/100, c^{-1/3})`: `N_split ≥ 1`, the nodes `χ̃_k` (`2 ≤ k ≤ 2N_split`),
`χ'_1(d)`, `x_split = χ̃_{N_split}` and `Y_c` lie within `w` of `ξ_*`. -/
def NodeLocOf (D : OuterTipDatum) (w : ℝ) : Prop :=
  ∃ νn : ℝ, 0 < νn ∧ ∀ P : UpperParams, P.ν0 ≤ νn → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ,
    |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      1 ≤ Nsplit P.toCutoffParams c ∧
      (∀ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1),
        |chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ) - xiStar| ≤ w) ∧
      |chi1Of D P.toCutoffParams c d - xiStar| ≤ w ∧
      |xsplitOf D P.toCutoffParams c - xiStar| ≤ w ∧
      |pieceYcOf D P.toCutoffParams c - xiStar| ≤ w


/-- The uniform node-location input for every window. -/
def NodeLocAllOf (D : OuterTipDatum) : Prop := ∀ w : ℝ, 0 < w → NodeLocOf D w


/-- The tip derivative of `τ̂` is at least `1/4` when `c ≥ 4 M_H` (`τ' ≥ 1/2` and `|c⁻¹ (ψ_δ ∘ τ)'| ≤ 1/4`). -/
theorem k4_tauHat_deriv_quarterOf (D : OuterTipDatum) (P : CutoffParams) {a b T MH c : ℝ} (hc0 : 0 < c) (hc : 4 * MH ≤ c)
    (hψ : ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D (delta P c)) (Ioo (-T) T))
    (hτ : ∀ x ∈ Icc a b, langerTau x ∈ Ioo (-T) T ∧ 1 / 2 ≤ deriv langerTau x ∧ DifferentiableAt ℝ langerTau x)
    (hD : ∀ x ∈ Icc a b, |deriv (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x| ≤ MH) :
    ∀ x ∈ Icc a b, DifferentiableAt ℝ (tauHatOf D P c) x ∧ 1 / 4 ≤ deriv (tauHatOf D P c) x := by
  intro x hx
  obtain ⟨hTx, hd1, hdτ⟩ := hτ x hx
  have hψd : DifferentiableAt ℝ (UpperE0.psiDeltaOf D (delta P c)) (langerTau x) :=
    (hψ.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hTx.1 hTx.2)
  have hcomp : DifferentiableAt ℝ (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x := hψd.comp x hdτ
  have hderiv : HasDerivAt (fun s => langerTau s + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau s))
      (deriv langerTau x + c⁻¹ * deriv (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x) x :=
    hdτ.hasDerivAt.add (hcomp.hasDerivAt.const_mul c⁻¹)
  have htau : tauHatOf D P c = fun s => langerTau s + c⁻¹ * UpperE0.psiDeltaOf D (delta P c) (langerTau s) := rfl
  refine ⟨?_, ?_⟩
  · rw [htau]; exact hderiv.differentiableAt
  · rw [htau, hderiv.deriv]
    have hinv : c⁻¹ * MH ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ hc0]; linarith
    have hDx := abs_le.mp (hD x hx)
    have hc' : 0 < c⁻¹ := inv_pos.mpr hc0
    have h1 : c⁻¹ * -MH ≤ c⁻¹ * deriv (fun s => UpperE0.psiDeltaOf D (delta P c) (langerTau s)) x :=
      mul_le_mul_of_nonneg_left hDx.1 hc'.le
    have h2 : c⁻¹ * -MH = -(c⁻¹ * MH) := by ring
    linarith


/-- **`C^3` regularity of the chart kernel on the tip window** (K2 with its slope-positivity hypothesis discharged). -/
theorem chartKer_C3_k4Of (D : OuterTipDatum) (P : UpperParams) {σ T MH : ℝ} (hσ1 : σ < xiStar)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-T) T))
    (hτ : ∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      langerTau x ∈ Ioo (-T) T ∧ 1 / 2 ≤ deriv langerTau x ∧ DifferentiableAt ℝ langerTau x)
    (hD : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      |deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s)) x| ≤ MH) :
    ∃ c0 : ℝ, 2 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKerOf D P.toCutoffParams c p.1 p.2)
      (Ioo (xiStar - σ) (xiStar + σ) ×ˢ Ioo (xiStar - σ) (xiStar + σ)) := by
  refine ⟨max (max 2 (4 * MH)) ((16 * P.Kδ) ^ 2 + 1), le_trans (le_max_left _ _) (le_max_left _ _),
    fun c hc => ?_⟩
  have hc2 : 2 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc4 : 4 * MH ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  have hδ0 : 0 < delta P.toCutoffParams c := delta_pos P.toCutoffParams (by linarith)
  have hδ1 : delta P.toCutoffParams c < 1 / 4 := delta_lt_quarter P.toCutoffParams hcK
  have hUpos : Ioo (xiStar - σ) (xiStar + σ) ⊆ Ioi 0 := fun x hx => by
    show (0 : ℝ) < x
    linarith [hx.1]
  have hIcc : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), t ∈ Icc (xiStar - σ) (xiStar + σ) :=
    fun t ht => ⟨ht.1.le, ht.2.le⟩
  have hpos : ∀ x ∈ Ioo (xiStar - σ) (xiStar + σ), ∀ y ∈ Ioo (xiStar - σ) (xiStar + σ),
      0 < dslope langerTau y x ∧ 0 < dslope (tauHatOf D P.toCutoffParams c) y x := by
    intro x hx y hy
    refine ⟨?_, ?_⟩
    · exact dslope_pos_of_deriv_ge (fun t ht => (hτ t ht).2.2)
        (fun t ht => by linarith [(hτ t ht).2.1]) (hIcc y hy) (hIcc x hx)
    · have hq := k4_tauHat_deriv_quarterOf D P.toCutoffParams hc0 hc4 (hψ _ hδ0 hδ1) hτ
        (hD _ hδ0 hδ1)
      exact dslope_pos_of_deriv_ge (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2)
        (hIcc y hy) (hIcc x hx)
  exact chartKer_contDiffOn_threeOf D P.toCutoffParams c isOpen_Ioo (convex_Ioo _ _) hUpos T
    (fun δ h0 h1 => hψ δ h0 h1) (fun x hx => (hτ x (hIcc x hx)).1) ⟨hδ0, hδ1⟩ hpos


/-- Geometry of the tip window: `σ` (below `ρ_3`, `1` and `ξ_*`), `T` and `M_H` with all the needed facts on `[ξ_* - σ, ξ_* + σ]`. -/
theorem k4_windowOf (D : OuterTipDatum) (ρ3 : ℝ) (hρ3 : 0 < ρ3) : ∃ σ T MH : ℝ, 0 < σ ∧ σ ≤ ρ3 ∧ σ ≤ 1 ∧ σ < xiStar ∧ 0 < T ∧ 0 ≤ MH ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-T) T)) ∧
    (∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      langerTau x ∈ Ioo (-T) T ∧ 1 / 2 ≤ deriv langerTau x ∧ DifferentiableAt ℝ langerTau x) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - σ) (xiStar + σ),
      |deriv (fun s => UpperE0.psiDeltaOf D δ (langerTau s)) x| ≤ MH) := by
  obtain ⟨m, hm, Mt, Mh, hMt, hMh, hV4, hVlow, -, -, -⟩ := k3m_tip_windowOf D
  obtain ⟨τ0, ρj, MH0, hτ0, hρj, h2ρ, hC4j, -, -, hjet⟩ := tau_psi_jet_near_tipOf D
  obtain ⟨T0, hT0, hψ0⟩ := exists_psiDelta_windowOf D
  have hxs0 := xiStar_pos
  have hcont : ContinuousAt langerTau xiStar :=
    hC4j.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δτ, hδτ, hδτb⟩ := Metric.continuousAt_iff.mp hcont T0 hT0
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ,
      σ = min (min (min ρ3 1) (xiStar / 2)) (min (min (m / 2) (ρj / 2)) (δτ / 2)) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by
    rw [hσdef]
    exact lt_min (lt_min (lt_min hρ3 one_pos) (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  have hσρ3 : σ ≤ ρ3 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ1 : σ ≤ 1 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσξ : σ ≤ xiStar / 2 := by
    rw [hσdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hσm : σ ≤ m / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσρj : σ ≤ ρj / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσδ : σ ≤ δτ / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have habs : ∀ x ∈ Icc (xiStar - σ) (xiStar + σ), |x - xiStar| ≤ σ :=
    fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨σ, T0, max MH0 0, hσpos, hσρ3, hσ1, by linarith, hT0, le_max_right _ _, hψ0,
    fun x hx => ?_, fun δ h0 h1 x hx => ?_⟩
  · have hxa := habs x hx
    have hxm : x ∈ Ioo (xiStar - m) (xiStar + m) := by
      have := abs_le.mp hxa
      constructor <;> linarith [this.1, this.2]
    have hxd : dist x xiStar < δτ := by
      rw [Real.dist_eq]; linarith
    have hτb := hδτb hxd
    rw [Real.dist_eq, langerTau_xiStar, sub_zero] at hτb
    refine ⟨⟨(abs_lt.mp hτb).1, (abs_lt.mp hτb).2⟩, hVlow x hxm, ?_⟩
    exact (hV4.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hxm.1 hxm.2)
  · have hxa := habs x hx
    have hxρ : x ∈ Icc (xiStar - ρj) (xiStar + ρj) := by
      constructor <;> linarith [(abs_le.mp hxa).1, (abs_le.mp hxa).2]
    have hb := hjet δ h0 h1 x hxρ 1 (by norm_num)
    rw [iteratedDeriv_one] at hb
    exact hb.trans (le_max_left _ _)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k4_tauHat_deriv_quarterOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k4_tauHat_deriv_quarterOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartKer_C3_k4Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartKer_C3_k4Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.k4_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k4_windowOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`PieceReg` for `pieceL ∘ chartKer`**, from the uniform node location `NodeLocAll`. -/
theorem tauChartKernel_of_nodeLocOf (D : UpperDatum) (hN : NodeLocAllOf D.toOuterTipDatum) : TauChartKernelOf D := by
  obtain ⟨ρ3, hρ3, c3, hc3, Cg, hCg, hK3⟩ := k3_chartKer_bounds_fullOf D.toOuterTipDatum
  obtain ⟨σ, T, MH, hσ, hσρ, hσ1, hσξ, hT, hMH, hψ, hτ, hD⟩ := k4_windowOf D.toOuterTipDatum ρ3 hρ3
  obtain ⟨νn, hνn, hNL⟩ := hN (σ / 8) (by positivity)
  obtain ⟨rg, hrg, hrgξ, hU⟩ := window_geo_unifOf D.toOuterTipDatum
  obtain ⟨χ, hχC, hχ1, hχ0⟩ := exists_chartCutoff xiStar (σ / 4) (σ / 2) (by positivity) (by linarith)
  have hxs0 := xiStar_pos
  have hχ'C : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχC).2
  have hχ''C : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ'C).2
  obtain ⟨M0, hM0n, hM0⟩ := bound_on_Icc hχC.continuous (xiStar - σ) (xiStar + σ)
  obtain ⟨M1, hM1n, hM1⟩ := bound_on_Icc hχ'C.continuous (xiStar - σ) (xiStar + σ)
  obtain ⟨M2, hM2n, hM2⟩ := bound_on_Icc hχ''C.continuous (xiStar - σ) (xiStar + σ)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * (M0 + M1 + M2) + 1 := ⟨_, rfl⟩
  have hKge : (M1 + M0) ≤ K ∧ (M2 + 2 * M1 + M0) ≤ K := by
    constructor <;> rw [hKdef] <;> linarith
  have hKpos : 0 ≤ K := by rw [hKdef]; linarith
  have hUsub : Ioo (xiStar - σ) (xiStar + σ) ⊆ Icc (xiStar - σ) (xiStar + σ) := Ioo_subset_Icc_self
  have hIR : Icc (xiStar - σ / 2) (xiStar + σ / 2) ⊆ Ioo (xiStar - σ) (xiStar + σ) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨min rg (σ / 8), lt_min hrg (by positivity), min νn (kTip / 10),
    lt_min hνn (div_pos kTip_pos (by norm_num)), fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans (min_le_right _ _)
  have hνn' : P.ν0 ≤ νn := hP.trans (min_le_left _ _)
  have hρr : ρ₂ ≤ rg := hρ₂.trans (min_le_left _ _)
  have hρσ : ρ₂ ≤ σ / 8 := hρ₂.trans (min_le_right _ _)
  obtain ⟨c1N, hc1N, hNL'⟩ := hNL P hνn'
  obtain ⟨Cb, c1b, hCb, hc1b, hLb⟩ := pieceL_boundOf D.toOuterTipDatum P hν (pieceL2BoundAllOf D.toOuterTipDatum P hν)
  obtain ⟨c1h, hc1h, hhd⟩ := pieceL_hasDerivAtOf D.toOuterTipDatum P hν
  obtain ⟨c0K, hc0K, hK2⟩ := chartKer_C3_k4Of D.toOuterTipDatum P hσξ hψ hτ hD
  obtain ⟨B1, c1g, hB1, hc1g, hgeo⟩ := hU P hν
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = max (max (max c1N c1b) (max c1h c0K)) (max (max (max c3 c1g) 2) ((16 * P.Kδ) ^ 2 + 1)) :=
    ⟨_, rfl⟩
  have hthr : c1N ≤ c₂ ∧ c1b ≤ c₂ ∧ c1h ≤ c₂ ∧ c0K ≤ c₂ ∧ c3 ≤ c₂ ∧ c1g ≤ c₂ ∧ 2 ≤ c₂ ∧
      (16 * P.Kδ) ^ 2 + 1 ≤ c₂ := by
    rw [hc₂]; simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  refine ⟨2 * Cb * K * Cg, c₂, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCb) hKpos) hCg,
    by linarith [hthr.2.2.2.2.2.2.1], fun c d hc _ _ _ hd hd3 lo hlo1 hlo2 => ?_⟩
  have hcN : c1N ≤ c := hthr.1.trans hc
  have hcb : c1b ≤ c := hthr.2.1.trans hc
  have hch : c1h ≤ c := hthr.2.2.1.trans hc
  have hc0K' : c0K ≤ c := hthr.2.2.2.1.trans hc
  have hc3' : c3 ≤ c := hthr.2.2.2.2.1.trans hc
  have hcg : c1g ≤ c := hthr.2.2.2.2.2.1.trans hc
  have h2c : 2 ≤ c := hthr.2.2.2.2.2.2.1.trans hc
  have hcδ : (16 * P.Kδ) ^ 2 + 1 ≤ c := hthr.2.2.2.2.2.2.2.trans hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hδ0 : 0 < delta P.toCutoffParams c := delta_pos P.toCutoffParams (by linarith)
  have hδ1 : delta P.toCutoffParams c < 1 / 4 := delta_lt_quarter P.toCutoffParams hcδ
  obtain ⟨hN1, hnodes, hchi1, hxsp, hYc⟩ := hNL' c hcN d hd hd3
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  have hfin := bad7_window_finiteOf D.toOuterTipDatum P c lo (by omega) hmono hge
  have hW : ∀ x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c), |x - xiStar| ≤ σ / 8 := by
    intro x hx
    have h1 := abs_le.mp hxsp
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, h1.1, h1.2, hlo1, hρσ]
  have hxI : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 → x ∈ Ioo (xiStar - σ / 4) (xiStar + σ / 4) := by
    intro x hx
    have h1 := abs_le.mp hx
    constructor <;> linarith [h1.1, h1.2]
  have hker : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 → x ∈ kerWin := by
    intro x hx
    have h1 := abs_le.mp hx
    show x ∈ Ioo (xiStar / 2) (xiStar + 2)
    constructor <;> linarith [h1.1, h1.2]
  -- the cutoff kernel
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ → ℝ → ℝ, ∀ x y, Ψ x y = χ x * χ y * chartKerOf D.toOuterTipDatum P.toCutoffParams c x y :=
    ⟨fun x y => χ x * χ y * chartKerOf D.toOuterTipDatum P.toCutoffParams c x y, fun _ _ => rfl⟩
  have hK2c : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKerOf D.toOuterTipDatum P.toCutoffParams c p.1 p.2)
      (Ioo (xiStar - σ) (xiStar + σ) ×ˢ Ioo (xiStar - σ) (xiStar + σ)) := hK2 c hc0K'
  have hΨu : Function.uncurry Ψ = fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D.toOuterTipDatum P.toCutoffParams c p.1 p.2 :=
    funext fun p => hΨdef p.1 p.2
  have hΨC : ContDiff ℝ 3 (Function.uncurry Ψ) := by
    rw [hΨu]
    exact cutoff_chartKer_contDiff3Of D.toOuterTipDatum P.toCutoffParams c isOpen_Ioo xiStar (σ / 2) hIR χ hχC hχ0 hK2c
  have hΨ2 : ContDiffOn ℝ 2 (Function.uncurry Ψ) (Ioi 0 ×ˢ Ioi 0) := (hΨC.of_le (by norm_num)).contDiffOn
  have hΨd : ContDiff ℝ 2 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) p (1, 0)) :=
    (hΨC.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hΨ1 : ContDiffOn ℝ 2 (Function.uncurry (fun x y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)))
      (Ioi 0 ×ˢ Ioi 0) := hΨd.contDiffOn
  have hΨdiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry Ψ) p :=
    fun p => hΨC.differentiable (by norm_num) p
  -- `x`-slice of the cutoff kernel
  have hgx : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 → ∀ y : ℝ,
      fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0) = χ y * deriv (fun t => chartKerOf D.toOuterTipDatum P.toCutoffParams c t y) x := by
    intro x hx y
    rw [fderiv_pair_eq_deriv (hΨdiff (x, y))]
    have hfun : (fun t => Function.uncurry Ψ (t, y)) =
        fun t => χ t * χ y * chartKerOf D.toOuterTipDatum P.toCutoffParams c t y := funext fun t => hΨdef t y
    rw [hfun]
    exact cut_slice_deriv χ hχ1 (hxI x hx) y
  -- `pieceL` is unchanged by the cutoff on the window
  have hGE : ∀ x ∈ Ioo (xiStar - σ / 4) (xiStar + σ / 4),
      pieceLOf D.toOuterTipDatum P c d (Ψ x) = pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x) := by
    intro x hx
    refine pieceL_congr_of_eqOf D.toOuterTipDatum P c d (σ / 4) (by linarith) (Ψ x) (chartKerOf D.toOuterTipDatum P.toCutoffParams c x) ?_ ?_ ?_ ?_
    · intro y hy
      have hxI4 : x ∈ Icc (xiStar - σ / 4) (xiStar + σ / 4) := ⟨hx.1.le, hx.2.le⟩
      rw [hΨdef, hχ1 x hxI4, hχ1 y hy]
      ring
    · have h := abs_le.mp hYc
      linarith [h.2]
    · intro j hj
      have h := abs_le.mp (hnodes j hj)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h := abs_le.mp hchi1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- bounds on the two slices of the cutoff kernel, at every `y`
  have hbdslice : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 →
      (∀ y : ℝ, |deriv (fun y' => Ψ x y') y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => Ψ x y')) y| ≤ K * (Cg / c)) ∧
      (∀ y : ℝ, |deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0)) y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0))) y| ≤ K * (Cg / c)) := by
    intro x hx
    have hxa := abs_le.mp hx
    have hxU : x ∈ Ioo (xiStar - σ) (xiStar + σ) := ⟨by linarith [hxa.1], by linarith [hxa.2]⟩
    have hxρ : x ∈ Icc (xiStar - ρ3) (xiStar + ρ3) := ⟨by linarith [hxa.1], by linarith [hxa.2]⟩
    have hK6 : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ),
        |chartKerOf D.toOuterTipDatum P.toCutoffParams c x t| ≤ Cg / c ∧
        |deriv (fun y' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x y') t| ≤ Cg / c ∧
        |deriv (deriv (fun y' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x y')) t| ≤ Cg / c ∧
        |deriv (fun x' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x' t) x| ≤ Cg / c ∧
        |deriv (fun y' => deriv (fun x' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x' y') x) t| ≤ Cg / c ∧
        |deriv (deriv (fun y' => deriv (fun x' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x' y') x)) t| ≤ Cg / c := by
      intro t ht
      exact hK3 P c hc3' hδ0 hδ1 x hxρ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hB : 0 ≤ Cg / c := div_nonneg hCg hc0.le
    have hKB : 0 ≤ K * (Cg / c) := mul_nonneg hKpos hB
    have hM0' : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), |χ t| ≤ M0 := fun t ht => hM0 t (hUsub ht)
    have hM1' : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), |deriv χ t| ≤ M1 := fun t ht => hM1 t (hUsub ht)
    have hM2' : ∀ t ∈ Ioo (xiStar - σ) (xiStar + σ), |deriv (deriv χ) t| ≤ M2 := fun t ht => hM2 t (hUsub ht)
    have hxχ : χ x = 1 := hχ1 x ⟨(hxI x hx).1.le, (hxI x hx).2.le⟩
    -- value slice: `Ψ x · = χ · · chartKer x ·`
    have hfU : ContDiffOn ℝ 2 (fun y' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x y') (Ioo (xiStar - σ) (xiStar + σ)) := by
      have h3 : ContDiffOn ℝ 3 (fun y' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x y') (Ioo (xiStar - σ) (xiStar + σ)) :=
        hK2c.comp ((contDiffOn_const (c := x)).prodMk contDiffOn_id) (fun y hy => ⟨hxU, hy⟩)
      exact h3.of_le (by norm_num)
    have hΨx : (fun y' => Ψ x y') = fun t => χ t * (fun y' => chartKerOf D.toOuterTipDatum P.toCutoffParams c x y') t := by
      funext t; rw [hΨdef, hxχ]; ring
    have hval : ∀ y : ℝ, |deriv (fun y' => Ψ x y') y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => Ψ x y')) y| ≤ K * (Cg / c) := by
      intro y
      rw [hΨx]
      exact cut_slice_all hχC isOpen_Ioo hfU hIR hχ0 hKge hKB hB hM0' hM1' hM2'
        (fun t ht => (hK6 t ht).1) (fun t ht => (hK6 t ht).2.1) (fun t ht => (hK6 t ht).2.2.1) y
    -- derivative slice: `∂_x Ψ(x, ·) = χ · ∂_x chartKer(x, ·)`
    have hFd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => chartKerOf D.toOuterTipDatum P.toCutoffParams c q.1 q.2) p (1, 0))
        (Ioo (xiStar - σ) (xiStar + σ) ×ˢ Ioo (xiStar - σ) (xiStar + σ)) :=
      (hK2c.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (m := 2) (by norm_num)).clm_apply contDiffOn_const
    have hfA : ContDiffOn ℝ 2 (fun y => deriv (fun s => chartKerOf D.toOuterTipDatum P.toCutoffParams c s y) x)
        (Ioo (xiStar - σ) (xiStar + σ)) := by
      have hc2 := hFd.comp ((contDiffOn_const (c := x)).prodMk contDiffOn_id) (fun y hy => ⟨hxU, hy⟩)
      refine hc2.congr fun y hy => ?_
      have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => chartKerOf D.toOuterTipDatum P.toCutoffParams c q.1 q.2) (x, y) :=
        (hK2c.differentiableOn (by norm_num)).differentiableAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hxU, hy⟩)
      exact (fderiv_pair_eq_deriv hdiff).symm
    have hΦe : (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) =
        fun t => χ t * (fun y => deriv (fun s => chartKerOf D.toOuterTipDatum P.toCutoffParams c s y) x) t :=
      funext fun y => hgx x hx y
    have hval' : ∀ y : ℝ, |deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0)) y| ≤ K * (Cg / c) ∧
        |deriv (deriv (fun y' => fderiv ℝ (Function.uncurry Ψ) (x, y') (1, 0))) y| ≤ K * (Cg / c) := by
      intro y
      rw [hΦe]
      exact cut_slice_all hχC isOpen_Ioo hfA hIR hχ0 hKge hKB hB hM0' hM1' hM2'
        (fun t ht => (hK6 t ht).2.2.2.1) (fun t ht => (hK6 t ht).2.2.2.2.1)
        (fun t ht => (hK6 t ht).2.2.2.2.2) y
    exact ⟨hval, hval'⟩
  have hg0C : ∀ x : ℝ, ContDiff ℝ 2 (fun y => Ψ x y) := fun x =>
    (hΨC.of_le (by norm_num)).comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have hg1C : ∀ x : ℝ, ContDiff ℝ 2 (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) := fun x =>
    hΨd.comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have hKB' : 0 ≤ K * (Cg / c) := mul_nonneg hKpos (div_nonneg hCg hc0.le)
  -- the derivative of `F` is the `x`-derivative of the cutoff
  have hdF : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 →
      deriv (fun x' => pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x')) x =
        pieceLOf D.toOuterTipDatum P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) := by
    intro x hx
    have hD' := hhd c hch d hd Ψ hΨ2 x (hker x hx)
    have hev : (fun x' => pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x')) =ᶠ[𝓝 x]
        (fun x' => pieceLOf D.toOuterTipDatum P c d (Ψ x')) := by
      filter_upwards [Ioo_mem_nhds (hxI x hx).1 (hxI x hx).2] with x' hx'
      exact (hGE x' hx').symm
    exact (hD'.congr_of_eventuallyEq hev).deriv
  have hnum : ∀ Cq : ℝ, 0 ≤ Cq → Cb * (K * (Cg / c)) / c ≤ Cb * K * Cg / c := by
    intro Cq _
    have hpos : 0 ≤ Cb * K * Cg / c := div_nonneg (mul_nonneg (mul_nonneg hCb hKpos) hCg) hc0.le
    have e : Cb * (K * (Cg / c)) / c = (Cb * K * Cg / c) * (1 / c) := by ring
    rw [e]
    exact mul_le_of_le_one_right hpos (by rw [div_le_one hc0]; linarith)
  have hbdx : ∀ x : ℝ, |x - xiStar| ≤ σ / 8 →
      |pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x)| +
        |deriv (fun x' => pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x')) x| ≤ 2 * Cb * K * Cg / c := by
    intro x hx
    rw [hdF x hx]
    have hA : |pieceLOf D.toOuterTipDatum P c d (chartKerOf D.toOuterTipDatum P.toCutoffParams c x)| ≤ Cb * (K * (Cg / c)) / c := by
      rw [← hGE x (hxI x hx)]
      exact hLb c hcb d hd hd3 (Ψ x) (K * (Cg / c)) hKB' (hg0C x).contDiffOn
        (fun y _ => (hbdslice x hx).1 y)
    have hB' : |pieceLOf D.toOuterTipDatum P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0))| ≤
        Cb * (K * (Cg / c)) / c :=
      hLb c hcb d hd hd3 _ (K * (Cg / c)) hKB' (hg1C x).contDiffOn (fun y _ => (hbdslice x hx).2 y)
    have h1 := hnum 0 le_rfl
    have hfin2 : 2 * Cb * K * Cg / c = 2 * (Cb * K * Cg / c) := by ring
    linarith
  refine ⟨fun x' => pieceLOf D.toOuterTipDatum P c d (Ψ x'),
    fun x' => pieceLOf D.toOuterTipDatum P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x', y) (1, 0)),
    {x : ℝ | x ∈ Icc lo (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧ Bad7Of D.toOuterTipDatum P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hhd c hch d hd Ψ hΨ2 x (hker x (hW x hx))).hasDerivWithinAt, ?_,
    fun x hx _ => hGE x (hxI x (hW x hx)), fun x hx _ => hbdx x (hW x (Ioo_subset_Icc_self hx))⟩
  intro x hx
  exact ((hhd c hch d hd (fun x y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0)) hΨ1 x
    (hker x (hW x hx))).continuousAt).continuousWithinAt



/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartKernel_of_nodeLocOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartKernel_of_nodeLocOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
