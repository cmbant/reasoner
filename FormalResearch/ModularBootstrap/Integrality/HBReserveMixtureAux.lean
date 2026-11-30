module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB
public import FormalResearch.ModularBootstrap.Integrality.ReserveVarSource

/-!
# Rebase dictionary for the sharp Hermite-Biehler reserve of positive finite mixtures (`pmix:rebase`)

Auxiliary facts for transporting `int:hb-reserve` (`Integrality/HBReserve*`) from the rebased `CommonSource`
`M.rebase.commonSource` (charge `c' = c - 12 r_min`) to the positive finite mixture `M` in its original parameter `c`:

* `isLittleO_shift`: `H = o(c^{1/3})` gives `c' ↦ H(c' + δ) = o(c'^{1/3})`.
* `eventually_negpow_shift`: for `θ > 0`, eventually `c^{-1/3} ≤ (c - δ)^{-1/3} ≤ (1 + θ) c^{-1/3}`
  (the normalisation `n^{-1/3}` of `int:hb-reserve` changes by a factor `1 + o(1)`).
* `sourceRayMeasure_rebase`, `rebase_reserveSet`: the ray reference measure `ρ 1_{[T,∞)} dt` and the set of
  reserves `{r | ∃ ν ≥ r ρ 1_{[T,∞)}}` are unchanged by rebasing (the crossing measures are the same measures).
* `MixtureData.cardyNorm_nonneg`, `MixtureData.eventually_at`: charge bounds for the rebased floor.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Crossing FormalResearch.SignUncertainty
  FormalResearch.ModularBootstrap.Mixtures

/-- `c^{1/3} ≤ l (c - δ)^{1/3}` when `c ≤ l³ (c - δ)`, `0 < c`, `0 < c - δ`, `0 ≤ l`. -/
lemma rpow_third_le_mul {c δ l : ℝ} (hc : 0 < c) (hcd : 0 < c - δ) (hl : 0 ≤ l)
    (h : c ≤ l ^ 3 * (c - δ)) : c ^ ((1 : ℝ) / 3) ≤ l * (c - δ) ^ ((1 : ℝ) / 3) := by
  set p : ℝ := c ^ ((1 : ℝ) / 3) with hp
  set q : ℝ := (c - δ) ^ ((1 : ℝ) / 3) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hcd _
  have hp3 : p ^ 3 = c := by rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hq3 : q ^ 3 = c - δ := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hcd.le]; norm_num
  by_contra hcon
  push Not at hcon
  have h3 : (l * q) ^ 3 < p ^ 3 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  rw [mul_pow, hp3, hq3] at h3
  linarith

/-- `H = o(c^{1/3})` gives `c' ↦ H (c' + δ) = o(c'^{1/3})` for `δ ≥ 0`. -/
lemma isLittleO_shift {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (fun c' : ℝ => H (c' + δ)) =o[atTop] fun c' : ℝ => c' ^ ((1 : ℝ) / 3) := by
  have h1 := hHo.comp_tendsto (tendsto_add_const_atTop' δ)
  have h2 : (fun c' : ℝ => (c' + δ) ^ ((1 : ℝ) / 3)) =O[atTop] fun c' : ℝ => c' ^ ((1 : ℝ) / 3) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop δ] with c' h0 h3
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
    have := rpow_third_le_two_mul (c := c' + δ) (δ := δ) (by linarith) (by linarith)
    rwa [add_sub_cancel_right] at this
  exact h1.trans_isBigO h2

/-- For `θ > 0` and `δ ≥ 0`, eventually `c^{-1/3} ≤ (c - δ)^{-1/3} ≤ (1 + θ) c^{-1/3}`. -/
lemma eventually_negpow_shift {δ : ℝ} (hδ : 0 ≤ δ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ c : ℝ in atTop, c ^ (-(1 / 3 : ℝ)) ≤ (c - δ) ^ (-(1 / 3 : ℝ)) ∧
      (c - δ) ^ (-(1 / 3 : ℝ)) ≤ (1 + θ) * c ^ (-(1 / 3 : ℝ)) := by
  set L : ℝ := (1 + θ) ^ 3 with hL
  have hL1 : 1 < L := one_lt_pow₀ (by linarith) (by norm_num)
  filter_upwards [eventually_gt_atTop δ, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (L * δ / (L - 1))] with c h1 h0 h2
  have hcd : 0 < c - δ := by linarith
  refine ⟨Real.rpow_le_rpow_of_nonpos hcd (by linarith) (by norm_num), ?_⟩
  have hcl : c ≤ (1 + θ) ^ 3 * (c - δ) := by
    have h3 : L * δ ≤ c * (L - 1) := by
      rwa [div_le_iff₀ (by linarith)] at h2
    nlinarith
  have hpq := rpow_third_le_mul (c := c) (δ := δ) (l := 1 + θ) h0 hcd (by linarith) hcl
  have hp0 : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
  have hq0 : 0 < (c - δ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcd _
  rw [Real.rpow_neg h0.le, Real.rpow_neg hcd.le, ← sub_nonneg]
  have e : (1 + θ) * (c ^ ((1 : ℝ) / 3))⁻¹ - ((c - δ) ^ ((1 : ℝ) / 3))⁻¹ =
      ((1 + θ) * (c - δ) ^ ((1 : ℝ) / 3) - c ^ ((1 : ℝ) / 3)) /
        (c ^ ((1 : ℝ) / 3) * (c - δ) ^ ((1 : ℝ) / 3)) := by
    field_simp
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

end FormalResearch.ModularBootstrap.Integrality

/-! ### The rebased reserve set -/

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Integrality

namespace MixtureData

variable (M : MixtureData)

/-- The ray reference measure `ρ 1_{[T,∞)} dt` is unchanged by rebasing. -/
lemma sourceRayMeasure_rebase (c T : ℝ) :
    sourceRayMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12) T = sourceRayMeasure M.toSource (c / 12) T := by
  unfold sourceRayMeasure
  simp only [M.rebase_cardyDensity']

/-- The set of reserves `{r ≥ 0 | ∃ ν on F ∪ [T,∞), ν ≥ r ρ 1_{[T,∞)}}` is unchanged by rebasing. -/
lemma rebase_reserveSet (c : ℝ) (F : Set ℝ) (T : ℝ) :
    {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12),
        meas.ν (F ∪ Ici T)ᶜ = 0 ∧
          ENNReal.ofReal r • sourceRayMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12) T ≤ meas.ν} =
    {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (F ∪ Ici T)ᶜ = 0 ∧ ENNReal.ofReal r • sourceRayMeasure M.toSource (c / 12) T ≤ meas.ν} := by
  ext r
  constructor
  · rintro ⟨h0, m, h1, h2⟩
    refine ⟨h0, M.crossingUnrebaseAt m, h1, ?_⟩
    rw [M.sourceRayMeasure_rebase] at h2
    exact h2
  · rintro ⟨h0, m, h1, h2⟩
    refine ⟨h0, M.crossingRebaseAt m, h1, ?_⟩
    rw [M.sourceRayMeasure_rebase]
    exact h2

/-- At charges `c ≥ M.chargeBound` the rebased floor holds at `c' = c - 12 r_min`. -/
lemma floorAt_of_chargeBound {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) {c : ℝ} (hc : M.chargeBound ≤ c) :
    (M.rebase.commonSource hi₀).F.At ((c - 12 * M.rmin) / 12) :=
  (M.rebase.commonSource hi₀).at_ (by
    unfold chargeBound at hc
    show max M.rebase.Smax 1 ≤ (c - 12 * M.rmin) / 12
    linarith)

/-- The norm `M[g]` of the original mixture is nonnegative at charges `c ≥ M.chargeBound`. -/
lemma cardyNorm_nonneg {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) {c : ℝ} (hc : M.chargeBound ≤ c)
    (g : ℝ → ℝ) : 0 ≤ M.toSource.cardyNorm (c / 12) g := by
  have hAt := M.floorAt_of_chargeBound hi₀ hc
  rw [M.rebase_charge] at hAt
  rw [← M.rebase_cardyNorm]
  unfold ShiftSource.cardyNorm
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (abs_nonneg _) (hAt.nonneg_V (le_of_lt ht))

/-- The test class of the rebased common source at `c - 12 r_min` is that of the original mixture. -/
lemma testClass_commonSource_iff {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (c : ℝ) (g : ℝ → ℝ) :
    TestClass (M.rebase.commonSource hi₀).src ((c - 12 * M.rmin) / 12) g ↔ TestClass M.toSource (c / 12) g := by
  show TestClass M.rebase.toSource ((c - 12 * M.rmin) / 12) g ↔ _
  rw [M.rebase_charge]
  exact M.rebase_testClass_iff

/-- The norm `M[g]` of the rebased common source at `c - 12 r_min` is that of the original mixture. -/
lemma cardyNorm_commonSource {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (c : ℝ) (g : ℝ → ℝ) :
    (M.rebase.commonSource hi₀).src.cardyNorm ((c - 12 * M.rmin) / 12) g = M.toSource.cardyNorm (c / 12) g := by
  show M.rebase.toSource.cardyNorm ((c - 12 * M.rmin) / 12) g = _
  rw [M.rebase_charge, M.rebase_cardyNorm]

/-- The vacuum pairing of the rebased common source at `c - 12 r_min` is that of the original mixture. -/
lemma gVac_commonSource {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (c : ℝ) (g : ℝ → ℝ) :
    (M.rebase.commonSource hi₀).src.gVac ((c - 12 * M.rmin) / 12) g = M.toSource.gVac (c / 12) g := by
  show M.rebase.toSource.gVac ((c - 12 * M.rmin) / 12) g = _
  rw [M.rebase_charge, M.rebase_gVac]

/-- The ray integral `∫_0^∞ g V` of the rebased common source at `c - 12 r_min` is that of the original mixture. -/
lemma rayInt_commonSource {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (c : ℝ) (g : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), g t * (M.rebase.commonSource hi₀).src.cardyV ((c - 12 * M.rmin) / 12) t =
      ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t := by
  show ∫ t in Ioi (0 : ℝ), g t * M.rebase.toSource.cardyV ((c - 12 * M.rmin) / 12) t = _
  rw [M.rebase_charge]
  simp only [M.rebase_cardyV]

end MixtureData

end FormalResearch.ModularBootstrap.Mixtures
