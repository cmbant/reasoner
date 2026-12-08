module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkComplete
public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge

/-!
# Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`) in full at every fixed weight (`FixedWeightProblem`)

`CFT/modular_bootstrap/paper/virasoro_two_level.tex`, Corollary 2.2 (`gt:2.4`, aliases `gt:2.5`, `gt:2.6`),
for an arbitrary fixed-weight problem `prob : FixedWeightProblem` (setting `(H_w)`: Virasoro, `N = 1`, `W_N`,
every integer weight `w ≥ 1` and null polynomial `Q`), stated purely in the native `FixedWeightProblem` API
(`AdmissibleCrossingMeasure`, `constrainedThreshold`, `Crossing.TestClass`, `prob.gVac`, `prob.IsWeaklyFeasible`,
`spectralMeasure`, `spectralDensity`, `clusterWeight`), via `CommonSource.ofProblem prob`:

* `gt_2_4_moving_lower_fixedWeight`: `gt:2.4`(a), moving-site lower bound (`se:3.2`) for both weakly feasible
  tests and `constrainedThreshold prob c {t₁}`.
* `gt_2_4_a_fixedWeight`: full `gt:2.4`(a) with arbitrary `o(n^{1/3})` first-level offsets `t₁`:
  attainment and leading-order asymptotic `T₂(n; t₁ n) = ξ̄ n + (A₂*(A₁) + o(1)) n^{1/3}`, existence below
  `A₂*(A₁)` with strictly positive mass at `t₁ n`, and strictly positive exclusion test `g(t₁ n) > 0` and
  `g > 0` on `[ξ̄ n + A₂ n^{1/3}, ∞)` above `A₂*(A₁)` (by `ds:M` perturbation).
* `gt_2_4_tau_upper_fixedWeight`: unconditional sequence-indexed upper bound
  `τ_j ≤ ξ̄ n_j + (A₂*(A₁) + ε) n_j^{1/3}` for any sequence of crossing measures on `{t₁ j} ∪ [τ_j, ∞)`
  (no lower-bound hypothesis on `τ_j`).
* `gt_2_4_b_fixedWeight`: full `gt:2.4`(b) under the exact minimal TeX hypotheses (`c_j → ∞`, `ν_j` on
  `{t₁ j} ∪ [τ_j, ∞)`, `t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`, `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}`):
  vague limit `μ_{ν_j} → clarkMeasure α`, prescribed atom weight `→ 1/K(u₁, u₁)`, terminal levels
  `(τ_j - ξ̄ c_j)/c_j^{1/3} → A₂*(A₁)`, and higher-level clustering at `-c_* z_k` in units of `c_j^{1/3}`
  with weights `1/K_k` (in `t`-windows, `u`-windows, off-node vanishing, and `c_j^{-1/3} * clusterWeight → c_* / K_k`).
* `gt_2_4_b_nearOptimal_fixedWeight`, `gt_2_4_b_extremal_fixedWeight`: near-optimal
  (`τ_j ≥ T₂(c_j; t₁ j) - o(c_j^{1/3})`) and extremal (`τ_j = T₂(c_j; t₁ j)`) versions of `gt:2.4`(b),
  deriving the `τ_j` lower half rather than assuming it.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.TwoLevel

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Mixtures

private lemma spectralDensitySrc_ofProblem (prob : FixedWeightProblem) :
    spectralDensitySrc (ShiftSource.ofProblem prob) = spectralDensity prob := by
  funext c t
  unfold spectralDensitySrc spectralDensity
  rw [spectralWeightSrc_ofProblem]

/-- Cardy-normalised `clusterWeight` convergence `c_j^{-1/3} ∫_{|u(t) - z_k| ≤ r} (2π V)^{-1} dν_j → c_* / K_k`
from vague convergence `spectralMeasure prob (c j) (ν j) → clarkMeasure α` (analogous to `sr:cor`
`cluster_mass_tendsto`). -/
theorem clark_clusterWeight_tendsto {prob : FixedWeightProblem} {α : ℝ} {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    (hct : Tendsto c atTop atTop)
    (hν : IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) (clarkMeasure α))
    (hlf : ∀ᶠ j in atTop, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j)))
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) :
    Tendsto (fun j => (clusterWeight prob (c j) (ν j)
        (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal / (c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (cStar * (clarkKernel α k)⁻¹)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlf.and ((hct.eventually_gt_atTop 0).and (hct.eventually_ge_atTop (12 * prob.totalShift))))
  have hsh : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  let _ : ∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c (j + N)) (ν (j + N))) :=
    fun j => (hN (j + N) (by omega)).1
  have hνN : IsVagueLimit atTop (fun j => spectralMeasure prob (c (j + N)) (ν (j + N)))
      (clarkMeasure α) := fun g hg hcs => (hν g hg hcs).comp hsh
  set a := clarkNode α k with ha
  set B : Set ℝ := Icc (a - r) (a + r) with hBdef
  set M : ℝ := |a| + r with hM
  have hBM : ∀ u ∈ B, |u| ≤ M := fun u hu => by
    have h1 : |u - a| ≤ r := abs_le.2 ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have h2 := abs_sub_abs_le_abs_sub u a
    linarith only [h1, h2]
  set e : ℕ → ℝ := fun j => M * epsAiry (c (j + N)) / (betaTip * xiStar) with he
  have hd : 0 < betaTip * xiStar := mul_pos betaTip_pos xiStar_pos
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h := ((tendsto_epsAiry (hct.comp hsh)).const_mul M).div_const (betaTip * xiStar)
    simpa [he] using h
  have hm := vague_clark_node_mass hνN hk hr hsep
  have hlow : Tendsto (fun j => cStar * (1 - e j) *
      (spectralMeasure prob (c (j + N)) (ν (j + N)) B).toReal) atTop
      (𝓝 (cStar * (clarkKernel α k)⁻¹)) := by
    have h := ((he0.const_sub 1).const_mul cStar).mul hm
    simpa using h
  have hup : Tendsto (fun j => cStar * (1 + e j) *
      (spectralMeasure prob (c (j + N)) (ν (j + N)) B).toReal) atTop
      (𝓝 (cStar * (clarkKernel α k)⁻¹)) := by
    have h := ((he0.const_add 1).const_mul cStar).mul hm
    simpa using h
  rw [← tendsto_add_atTop_iff_nat N]
  have hsand : ∀ j, e j < 1 →
      cStar * (1 - e j) * (spectralMeasure prob (c (j + N)) (ν (j + N)) B).toReal ≤
          (clusterWeight prob (c (j + N)) (ν (j + N)) B).toReal / (c (j + N)) ^ ((1 : ℝ) / 3) ∧
        (clusterWeight prob (c (j + N)) (ν (j + N)) B).toReal / (c (j + N)) ^ ((1 : ℝ) / 3) ≤
          cStar * (1 + e j) * (spectralMeasure prob (c (j + N)) (ν (j + N)) B).toReal := by
    intro j hj
    have hc : 0 < c (j + N) := (hN (j + N) (by omega)).2.1
    have hshj : prob.totalShift ≤ c (j + N) / 12 := by
      have h := (hN (j + N) (by omega)).2.2; linarith only [h]
    have hK : 0 < (c (j + N)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
    have hKc : 0 < cStar * (c (j + N)) ^ ((1 : ℝ) / 3) := mul_pos cStar_pos hK
    have hM0 : 0 < M := by have := abs_nonneg a; linarith only [this, hr, hM]
    have he_nn : 0 ≤ e j := div_nonneg (mul_nonneg hM0.le (epsAiry_pos hc).le) hd.le
    have hbd : ∀ t, 0 < t → uAiry (c (j + N)) t ∈ B →
        |jAiry (c (j + N)) t - cStar * (c (j + N)) ^ ((1 : ℝ) / 3)| ≤
          cStar * (c (j + N)) ^ ((1 : ℝ) / 3) * e j := fun t _ ht =>
      jAiry_bounds hc (hBM _ ht)
    have hA0 : 0 ≤ cStar * (c (j + N)) ^ ((1 : ℝ) / 3) * (1 - e j) :=
      mul_nonneg hKc.le (by linarith only [hj])
    have hA0' : 0 ≤ cStar * (c (j + N)) ^ ((1 : ℝ) / 3) * (1 + e j) :=
      mul_nonneg hKc.le (by linarith only [he_nn])
    have hWl := le_clusterWeight hc hshj (ν (j + N)) measurableSet_Icc hA0
      (fun t ht1 ht2 => by linarith only [(abs_le.1 (hbd t ht1 ht2)).1])
    have hWu := clusterWeight_le hc hshj (ν (j + N)) measurableSet_Icc hA0'
      (fun t ht1 ht2 => by linarith only [(abs_le.1 (hbd t ht1 ht2)).2])
    have hμfin : spectralMeasure prob (c (j + N)) (ν (j + N)) B < ∞ := isCompact_Icc.measure_lt_top
    have hWfin : clusterWeight prob (c (j + N)) (ν (j + N)) B ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin.ne) hWu
    have h1 := ENNReal.toReal_mono hWfin hWl
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin.ne) hWu
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0] at h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0'] at h2
    exact ⟨(le_div_iff₀ hK).2 (by linarith only [h1]), (div_le_iff₀ hK).2 (by linarith only [h2])⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [he0.eventually (gt_mem_nhds one_pos)] with j hj using (hsand j hj).1
  · filter_upwards [he0.eventually (gt_mem_nhds one_pos)] with j hj using (hsand j hj).2

/-! ### Complete Clause (a) for every `FixedWeightProblem` (`gt:2.4`(a)) -/

/-- **`gt:2.4`(a), moving-site lower bound (`se:3.2`) at every fixed weight `(w, Q)`**: for every
compact `J ⊂ (-∞, A_opt)` there exist `c₂, D_J` such that for all `c ≥ c₂` and `t₁` with
`A₁ := (t₁ - ξ̄ c)/c^{1/3} ∈ J`, every weakly feasible test `g` with `g(t₁) ≥ 0` obeys
`T₂ ≥ ξ̄ c + A₂*(A₁) c^{1/3} - D_J`, and `constrainedThreshold prob c {t₁} ≥ ξ̄ c + A₂*(A₁) c^{1/3} - D_J`. -/
theorem gt_2_4_moving_lower_fixedWeight (prob : FixedWeightProblem) {J : Set ℝ} (hJ : IsCompact J)
    (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D_J : ℝ, ∀ c : ℝ, c₂ ≤ c → ∀ t₁ : ℝ,
      (t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3) ∈ J →
      (∀ (T₂ : ℝ) (g : ℝ → ℝ), 0 ≤ g t₁ → prob.IsWeaklyFeasible (c / 12) T₂ g →
        xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤ T₂) ∧
      xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤
        constrainedThreshold prob c {t₁} := by
  obtain ⟨c₂, D_J, h⟩ := gt_2_4_moving_lower_src (CommonSource.ofProblem prob) hJ hJsub
  refine ⟨c₂, D_J, fun c hc t₁ hJt => ?_⟩
  obtain ⟨h1, h2⟩ := h c hc t₁ hJt
  refine ⟨fun T₂ g hg hwf => h1 T₂ g hg ((ofProblem_isWeaklyFeasible_iff prob).2 hwf), ?_⟩
  simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using h2

/-- **Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`), part (a) in full at every fixed weight `(w, Q)`**:
for `A₁ < A_opt` and any first-level curve `t₁ c = ξ̄ c + A₁ c^{1/3} + o(c^{1/3})`:
1. `T₂(c; t₁ c) = constrainedThreshold prob c {t₁ c}` is attained for large `c` and satisfies
   `(T₂(c; t₁ c) - ξ̄ c) / c^{1/3} → A₂*(A₁)`;
2. for every fixed `A₂ < A₂*(A₁)` and large `c`, there is an admissible crossing measure supported
   in `{t₁ c} ∪ [ξ̄ c + A₂ c^{1/3}, ∞)` with strictly positive mass at `t₁ c`;
3. for every fixed `A₂ > A₂*(A₁)` and large `c`, there is a strictly positive exclusion test
   `g ∈ \overline{\mathcal A}_w` with `g_vac > 0`, `g(t₁ c) > 0`, and `g > 0` on `[ξ̄ c + A₂ c^{1/3}, ∞)`
   (excluding every admissible crossing measure on `{t₁ c} ∪ [ξ̄ c + A₂ c^{1/3}, ∞)`). -/
theorem gt_2_4_a_fixedWeight (prob : FixedWeightProblem) {A₁ : ℝ} (hA₁ : A₁ < Aopt) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      |t₁ c - levelTime A₁ c| ≤ ε * c ^ ((1 : ℝ) / 3)) :
    (∀ᶠ c : ℝ in atTop, 0 < constrainedThreshold prob c {t₁ c} ∧
      ∃ meas : AdmissibleCrossingMeasure prob (c / 12),
        meas.ν ({t₁ c} ∪ Ici (constrainedThreshold prob c {t₁ c}))ᶜ = 0) ∧
    Tendsto (fun c => (constrainedThreshold prob c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3))
      atTop (𝓝 (A2star A₁)) ∧
    (∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop,
      ∃ meas : AdmissibleCrossingMeasure prob (c / 12),
        meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0 ∧ 0 < meas.ν {t₁ c}) ∧
    (∀ A₂ : ℝ, A2star A₁ < A₂ → ∀ᶠ c : ℝ in atTop,
      (∃ g : ℝ → ℝ, Crossing.TestClass prob (c / 12) g ∧ 0 < prob.gVac (c / 12) g ∧
        0 < g (t₁ c) ∧ ∀ t, levelTime A₂ c ≤ t → 0 < g t) ∧
      ∀ meas : AdmissibleCrossingMeasure prob (c / 12),
        ¬ meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := gt_2_4_a_src (CommonSource.ofProblem prob) hA₁ t₁ ht₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h1] with c ⟨hpos, meas, hν⟩
    simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] at hpos hν
    exact ⟨hpos, meas.toAdmissible, hν⟩
  · simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using h2
  · intro A₂ hA₂
    filter_upwards [h3 A₂ hA₂] with c ⟨meas, hν, hpos⟩
    exact ⟨meas.toAdmissible, hν, hpos⟩
  · intro A₂ hA₂
    filter_upwards [h4 A₂ hA₂] with c ⟨⟨g, hTc, hVac, hgt1, hgpos⟩, hnone⟩
    simp only [CommonSource.ofProblem_src, ofProblem_testClass_iff, ofProblem_gVac] at hTc hVac
    exact ⟨⟨g, hTc, hVac, hgt1, hgpos⟩, fun meas hν => hnone (SourceCrossingMeasure.ofAdmissible meas) hν⟩

/-! ### Complete Clause (b) for every `FixedWeightProblem` (`gt:2.4`(b)) -/

/-- **Unconditional sequence-indexed terminal-level upper bound (`gt:2.4`(b), every fixed weight)**:
for any sequence of crossing measures `ν_j` on `{t₁ j} ∪ [τ_j, ∞)` with `t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`
(with *no* lower-bound hypothesis on `τ_j`), eventually `τ_j ≤ ξ̄ c_j + (A₂*(A₁) + ε) c_j^{1/3}` for every `ε > 0`. -/
theorem gt_2_4_tau_upper_fixedWeight (prob : FixedWeightProblem) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, AdmissibleCrossingMeasure prob (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, τ j ≤ levelTime (A2star A₁ + ε) (c j) :=
  src_two_level_tau_upper_of_supp (CommonSource.ofProblem prob) hA₁ hc
    (fun j => SourceCrossingMeasure.ofAdmissible (meas j)) hsupp ht₁ hε

/-- **Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`), part (b) in full at every fixed weight `(w, Q)`**:
under the exact minimal TeX hypotheses (`c_j → ∞`, `ν_j` on `{t₁ j} ∪ [τ_j, ∞)`,
`t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`, `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}`),
with `α = α(-A₁/c_*)`:
1. `μ_{ν_j} → clarkMeasure α` vaguely;
2. the normalised weight of the atom at `t₁ j` tends to `1/K(u₁, u₁) = (clarkKernel α 1)⁻¹`;
3. `(τ_j - ξ̄ c_j) / c_j^{1/3} → A₂*(A₁)`;
4. higher-level clustering at `-c_* z_k` in units of `c_j^{1/3}` with weights `1/K_k` (for every `k ≥ 1`,
   in particular every higher level `k ≥ 2`): in physical `t`-windows, in `u`-windows, off-node vanishing
   in both `t`- and `u`-units, and Cardy-normalised `c_j^{-1/3} * clusterWeight → c_* / K_k`. -/
theorem gt_2_4_b_fixedWeight (prob : FixedWeightProblem) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, AdmissibleCrossingMeasure prob (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    (hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensity prob (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (clusterWeight prob (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal / (c j) ^ ((1 : ℝ) / 3))
        atTop (𝓝 (cStar * (clarkKernel α k)⁻¹))) := by
  intro α
  have hsrc := gt_2_4_b_src (CommonSource.ofProblem prob) hA₁ hc
    (fun j => SourceCrossingMeasure.ofAdmissible (meas j)) hsupp ht₁ hτ_lower
  simp only [CommonSource.ofProblem_src, spectralMeasureSrc_ofProblem,
    spectralDensitySrc_ofProblem, SourceCrossingMeasure.ofAdmissible_ν] at hsrc
  obtain ⟨hvl, hatom, hτ, ht_cl, hu_cl, ht_off, hu_off⟩ := hsrc
  have hlf : ∀ᶠ j in atTop, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (meas j).ν) := by
    have hgap : 0 < A2star A₁ - A₁ := by linarith only [hA₁, (A2star_mem_Ioo hA₁).1]
    set δ : ℝ := (A2star A₁ - A₁) / 3 with hδ_def
    have hδ : 0 < δ := by linarith only [hgap, hδ_def]
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * (CommonSource.ofProblem prob).a₀),
      ht₁ 1 one_pos, hc.eventually (eventually_le_levelTime (A₁ - 1) 1),
      ht₁ δ hδ, hτ_lower δ hδ, hsupp] with j hc0 hc12 h1 h2 h1δ h2δ hsup
    have ht1_pos : 0 < t₁ j := by
      have e : levelTime A₁ (c j) - levelTime (A₁ - 1) (c j) = (c j) ^ ((1 : ℝ) / 3) := by
        rw [levelTime_sub]; ring
      linarith only [(abs_le.1 h1).1, h2, e]
    have ht1_lt : t₁ j < τ j := by
      have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
      have e := levelTime_sub (A2star A₁ - δ) A₁ (c j)
      nlinarith only [(abs_le.1 h1δ).2, h2δ, e, hp, hδ_def, hgap]
    have hlow : (meas j).ν (Iio (t₁ j)) = 0 := by
      refine measure_mono_null (fun t (ht : t < t₁ j) => ?_) hsup
      rintro (h | h)
      · exact absurd h (ne_of_lt ht)
      · exact absurd (lt_trans ht ht1_lt) (not_lt.2 (mem_Ici.1 h))
    have h := isLocallyFiniteMeasure_spectralMeasureSrc (CommonSource.ofProblem prob) hc0 hc12
      (SourceCrossingMeasure.ofAdmissible (meas j)) ht1_pos hlow
    simpa only [CommonSource.ofProblem_src, spectralMeasureSrc_ofProblem,
      SourceCrossingMeasure.ofAdmissible_ν] using h
  exact ⟨hvl, hatom, hτ, ht_cl, hu_cl, ht_off, hu_off,
    fun k hk r hr hsep => clark_clusterWeight_tendsto hc hvl hlf hk hr hsep⟩

/-- **Corollary 2.2 (`gt:2.4`(b)), near-optimal form at every fixed weight `(w, Q)` (derives `τ_j` lower half)**:
for any sequence of near-optimal crossing measures `ν_j` on `{t₁ j} ∪ [τ_j, ∞)` with
`t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})` and `τ_j ≥ T₂(c_j; t₁ j) - o(c_j^{1/3})`
(*no* `A₂*(A₁)` lower bound is assumed), the lower half `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}` is
derived from `src_two_level_threshold_seq` and all conclusions of `gt:2.4`(b) hold. -/
theorem gt_2_4_b_nearOptimal_fixedWeight (prob : FixedWeightProblem) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, AdmissibleCrossingMeasure prob (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      constrainedThreshold prob (c j) {t₁ j} - ε * (c j) ^ ((1 : ℝ) / 3) ≤ τ j) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensity prob (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (clusterWeight prob (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal / (c j) ^ ((1 : ℝ) / 3))
        atTop (𝓝 (cStar * (clarkKernel α k)⁻¹))) := by
  have hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j := by
    intro ε hε
    have hthr := src_two_level_threshold_seq (CommonSource.ofProblem prob) hA₁ hc ht₁
    simp only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] at hthr
    filter_upwards [hthr.eventually (lt_mem_nhds (show A2star A₁ - ε / 2 < A2star A₁ by
        linarith only [hε])),
      hnear (ε / 2) (half_pos hε), hc.eventually_gt_atTop 0] with j hj hnj hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have h1 : (A2star A₁ - ε / 2) * (c j) ^ ((1 : ℝ) / 3) <
        constrainedThreshold prob (c j) {t₁ j} - xiBar * c j := (lt_div_iff₀ hp).1 hj
    unfold levelTime
    nlinarith only [h1, hnj]
  exact gt_2_4_b_fixedWeight prob hA₁ hc meas hsupp ht₁ hτ_lower

/-- **Corollary 2.2 (`gt:2.4`(b)), extremal specialization at every fixed weight `(w, Q)`**:
along attaining crossing measures on `{t₁ j} ∪ [T₂(c_j; t₁ j), ∞)`, all conclusions of `gt:2.4`(b)
hold with no hypothesis on `T₂`. -/
theorem gt_2_4_b_extremal_fixedWeight (prob : FixedWeightProblem) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, AdmissibleCrossingMeasure prob (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (constrainedThreshold prob (c j) {t₁ j}))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (constrainedThreshold prob (c j) {t₁ j} - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3))
      atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensity prob (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasure prob (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (clusterWeight prob (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal / (c j) ^ ((1 : ℝ) / 3))
        atTop (𝓝 (cStar * (clarkKernel α k)⁻¹))) :=
  gt_2_4_b_nearOptimal_fixedWeight prob hA₁ hc meas hsupp ht₁ (fun ε hε => by
    filter_upwards [hc.eventually_gt_atTop 0] with j hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    nlinarith only [hε, hp])

/-! ### Guard checks -/

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.clark_clusterWeight_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clark_clusterWeight_tendsto

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.gt_2_4_moving_lower_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_moving_lower_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.gt_2_4_a_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_a_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.gt_2_4_tau_upper_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_tau_upper_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.gt_2_4_b_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.gt_2_4_b_nearOptimal_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_nearOptimal_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.gt_2_4_b_extremal_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_extremal_fixedWeight

end FormalResearch.ModularBootstrap.TwoLevel
