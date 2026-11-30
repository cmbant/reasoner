module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveMixtureAux
public import FormalResearch.ModularBootstrap.Integrality.HBReserveSharp
public import FormalResearch.ModularBootstrap.Integrality.HBReserveTest

/-!
# `int:hb-reserve` (Theorem INT-2HB) for positive finite mixtures, in the original parameter (`pmix:rebase`)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`) for a positive finite mixture `M : MixtureData` of setting
`(H_{w,mix})` (not necessarily rebased), at the original charge `c = n`, prescribed sites `F : HBSiteFamily D`
(`s_{j,n} = ξ̄ n - c_* z_j n^{1/3} + o(n^{1/3})`), `B_n = M.hbB D F n` (`MixtureData.hbB`), `κ_N^res = hbKappa D`,
`p_N = hbPN D`, `H = o(n^{1/3})`.

As in the paper's proof, the mixture is rebased to `n' = n - 12 r_min` (`MixtureData.rebase`, `pmix:rebase` (a)),
where it is a `CommonSource`, the `CommonSource` theorems `Integrality/HBReserve*` are applied there, and the result
is transported back: the Cardy weight, test class, norm, vacuum pairing, ray reference measure and constrained
threshold `B` are unchanged, the crossing measures are the same measures, `η ≤ H(n)` becomes
`η ≤ H'(n') = H(n' + 12 r_min)` with `H' = o(n'^{1/3})`, and the normalisation `n'^{-1/3}` differs from `n^{-1/3}` by
a factor `1 + o(1)` (`eventually_negpow_shift`): the lower statements (a), (b) hold in the original parameter with the
same `ε` because `n^{-1/3} ≤ n'^{-1/3}`, and the sharp statements with `ε` replaced by a smaller `ε'`.

* `int_hb_reserve_lower_mixture` (a), `int_hb_reserve_measure_mixture` (b), `int_hb_reserve_weak_mixture` (c),
* `int_hb_reserve_sharp_inf_mixture`, `int_hb_reserve_sharp_R_mixture` (first and second line of `int:hb-res-sharp`),
* `int_hb_reserve_upper_mixture` (the matching upper bound on every reserve).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Asymptotics
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

/-- **`int:hb-reserve`(a), positive finite mixtures** (`integrality.tex` Theorem INT-2HB (a), original parameter
`n = c`; hypotheses as in the paper): for `ε ∈ (0,1)` and `H = o(c^{1/3})`, for all large `c`, every
`0 < η ≤ H c` and every nonzero test `g` nonnegative at the prescribed sites and on `[B_n - η, ∞)`,
`(1 - ε) κ_N^res c^{-1/3} η M[g] ≤ ∫_0^∞ g V`.  (`int_hb_reserve_lower` through `pmix:rebase`.) -/
theorem int_hb_reserve_lower_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass M.toSource (c / 12) g →
      (∃ t ≥ 0, g t ≠ 0) → (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) →
      (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) →
      (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * M.toSource.cardyNorm (c / 12) g ≤
        ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hδ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  have h := int_hb_reserve_lower (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) hε0 hε1
    (isLittleO_shift hHo hδ)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h,
    eventually_ge_atTop M.chargeBound, eventually_gt_atTop (12 * M.rmin),
    eventually_negpow_shift hδ one_pos] with c hc hcb hcpos hxy η hη hηH g hg hne hsites hge
  have hη' : η ≤ H (c - 12 * M.rmin + 12 * M.rmin) := by rwa [sub_add_cancel]
  have key := hc η hη hη' g ((M.testClass_commonSource_iff hi₀ c g).2 hg) hne
    (fun z hz hzt => by rw [HBSiteFamily.rebase_s_sub]; exact hsites z hz hzt)
    (fun t ht => by rw [M.hbB_rebase hi₀ D F c] at ht; exact hge t ht)
  rw [M.cardyNorm_commonSource hi₀, M.rayInt_commonSource hi₀] at key
  have hN := M.cardyNorm_nonneg hi₀ hcb g
  have hk : 0 ≤ (1 - ε) * hbKappa D := mul_nonneg (by linarith) (hbKappa_pos D).le
  have h3 : 0 ≤ (1 - ε) * hbKappa D * η * M.toSource.cardyNorm (c / 12) g :=
    mul_nonneg (mul_nonneg hk hη.le) hN
  nlinarith [mul_le_mul_of_nonneg_left hxy.1 h3]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_lower_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_lower_mixture

/-- **`int:hb-reserve`(b), positive finite mixtures** (original parameter): for `ε ∈ (0,1)` and `H = o(c^{1/3})`, for
all large `c` and `0 < η ≤ H c` there is a mixed crossing measure on `{prescribed sites} ∪ [B_n - η, ∞)` whose
restriction to `[B_n - η, ∞)` dominates `(1-ε)(κ_N^res/p_N) c^{-1/3} η · ρ 1_{[B_n-η,∞)} dt`. -/
theorem int_hb_reserve_measure_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c →
      ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c - η))ᶜ = 0 ∧
          ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) •
            sourceRayMeasure M.toSource (c / 12) (M.hbB D F c - η) ≤ meas.ν := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hδ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  have h := int_hb_reserve_measure (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) hε0 hε1
    (isLittleO_shift hHo hδ)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h,
    eventually_negpow_shift hδ one_pos] with c hc hxy η hη hηH
  have hη' : η ≤ H (c - 12 * M.rmin + 12 * M.rmin) := by rwa [sub_add_cancel]
  obtain ⟨meas, hsupp, hray⟩ := hc η hη hη'
  rw [M.hbB_rebase hi₀ D F c, HBSiteFamily.rebase_s_sub] at hsupp
  rw [M.hbB_rebase hi₀ D F c] at hray
  refine ⟨M.crossingUnrebaseAt meas, hsupp, ?_⟩
  have hk : 0 ≤ (1 - ε) * (hbKappa D / hbPN D) * η := by
    have := hbKappa_pos D
    have := hbPN_pos D
    have : 0 ≤ (1 - ε) := by linarith
    positivity
  have hle : ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) ≤
      ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * ((c - 12 * M.rmin) ^ (-(1 / 3 : ℝ)) * η)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left hxy.1 hk]
  calc ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) •
        sourceRayMeasure M.toSource (c / 12) (M.hbB D F c - η)
      = ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) •
        sourceRayMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12) (M.hbB D F c - η) := by
        rw [M.sourceRayMeasure_rebase]
    _ ≤ ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * ((c - 12 * M.rmin) ^ (-(1 / 3 : ℝ)) * η)) •
        sourceRayMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12) (M.hbB D F c - η) := by
        rw [Measure.le_iff']
        intro s
        simp only [smul_apply, smul_eq_mul]
        gcongr
    _ ≤ meas.ν := hray

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_measure_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_measure_mixture

/-- **`int:hb-reserve`(c), positive finite mixtures** (original parameter): for all large `c`, `B_n` is the least `τ`
for which some nonzero mixed test `g ≥ 0` on `{prescribed sites} ∪ [τ, ∞)` has `g_vac ≥ 0`
(`T_weak,mix(n; s_1,…,s_{m_0-1}) = B_n`). -/
theorem int_hb_reserve_weak_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, IsLeast
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g}
      (M.hbB D F c) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually
    (int_hb_reserve_weak (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg))] with c hc
  rw [M.hbB_rebase hi₀ D F c] at hc
  simp only [HBSiteFamily.rebase_s_sub] at hc
  have hset : {τ : ℝ | ∃ g : ℝ → ℝ, TestClass (M.rebase.commonSource hi₀).src ((c - 12 * M.rmin) / 12) g ∧
        (∃ t ≥ 0, g t ≠ 0) ∧ (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧
        0 ≤ (M.rebase.commonSource hi₀).src.gVac ((c - 12 * M.rmin) / 12) g} =
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g} := by
    ext τ
    simp only [mem_ofPred_eq, M.testClass_commonSource_iff hi₀, M.gVac_commonSource hi₀]
  rw [← hset]
  exact hc

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_weak_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_weak_mixture

/-- Elementary: the `ε`-budget of the sharp statements.  If `u ≤ v ≤ (1 + θ) u`, `|R - K v| ≤ (ε/4) v`, `K ≥ 0`,
`θ = min 1 (ε / (2K))` (or `1` when `K = 0`) then `|R - K u| ≤ ε u`. -/
lemma sharp_budget {K ε θ u v R : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hθ1 : θ ≤ 1)
    (hθK : K * θ ≤ ε / 2) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ (1 + θ) * u)
    (hR : |R - K * v| ≤ ε / 4 * v) : |R - K * u| ≤ ε * u := by
  obtain ⟨h1, h2⟩ := abs_le.1 hR
  have hc : ε / 4 * (1 + θ) ≤ ε / 2 := by nlinarith [mul_nonneg hε.le (sub_nonneg.2 hθ1)]
  have e1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ ε / 4 by positivity)
  have e2 := mul_le_mul_of_nonneg_left hv hK
  have e3 := mul_le_mul_of_nonneg_right hc hu
  have e4 := mul_le_mul_of_nonneg_right hθK hu
  have e5 := mul_le_mul_of_nonneg_left huv hK
  rw [abs_le]
  constructor <;> nlinarith

/-- The choice of `θ` in `sharp_budget`. -/
lemma exists_theta {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ K * θ ≤ ε / 2 := by
  refine ⟨min 1 (ε / (2 * K + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h1 : min 1 (ε / (2 * K + 1)) ≤ ε / (2 * K + 1) := min_le_right _ _
  have h2 : K * (ε / (2 * K + 1)) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc K * min 1 (ε / (2 * K + 1)) ≤ K * (ε / (2 * K + 1)) := mul_le_mul_of_nonneg_left h1 hK
    _ ≤ ε / 2 := h2

/-- **Sharp infimum** (`int:hb-res-sharp`, first line), positive finite mixtures, original parameter: for `ε > 0`,
all large `c` and `0 < η ≤ H c`, the infimum of `∫_0^∞ g V / M[g]` over nonzero mixed tests nonnegative at the
prescribed sites and on `[B_n - η, ∞)` exists and lies within `ε c^{-1/3} η` of `κ_N^res c^{-1/3} η`. -/
theorem int_hb_reserve_sharp_inf_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ m : ℝ,
      IsGLB {s : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧ (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) ∧
        s = (M.toSource.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t} m ∧
      |m - hbKappa D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hδ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  have hκ := hbKappa_pos D
  obtain ⟨θ, hθ0, hθ1, hθK⟩ := exists_theta hκ.le hε0
  have h := int_hb_reserve_sharp_inf (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
    (show 0 < ε / 4 by positivity) (isLittleO_shift hHo hδ)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h,
    eventually_negpow_shift hδ hθ0, eventually_gt_atTop (12 * M.rmin), eventually_gt_atTop (0 : ℝ)]
    with c hc hxy hcpos hc0 η hη hηH
  have hη' : η ≤ H (c - 12 * M.rmin + 12 * M.rmin) := by rwa [sub_add_cancel]
  obtain ⟨m, hm, hmb⟩ := hc η hη hη'
  rw [M.hbB_rebase hi₀ D F c] at hm
  simp only [HBSiteFamily.rebase_s_sub] at hm
  have hset : {s : ℝ | ∃ g : ℝ → ℝ, TestClass (M.rebase.commonSource hi₀).src ((c - 12 * M.rmin) / 12) g ∧
        (∃ t ≥ 0, g t ≠ 0) ∧ (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧
        (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) ∧
        s = ((M.rebase.commonSource hi₀).src.cardyNorm ((c - 12 * M.rmin) / 12) g)⁻¹ *
          ∫ t in Ioi (0 : ℝ), g t * (M.rebase.commonSource hi₀).src.cardyV ((c - 12 * M.rmin) / 12) t} =
      {s : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧ (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) ∧
        s = (M.toSource.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t} := by
    ext s
    simp only [mem_ofPred_eq, M.testClass_commonSource_iff hi₀, M.cardyNorm_commonSource hi₀,
      M.rayInt_commonSource hi₀]
  refine ⟨m, by rw [← hset]; exact hm, ?_⟩
  have hx : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hv := mul_le_mul_of_nonneg_right hxy.2 hη.le
  have hu := mul_le_mul_of_nonneg_right hxy.1 hη.le
  have := sharp_budget (K := hbKappa D) (θ := θ) (u := c ^ (-(1 / 3 : ℝ)) * η)
    (v := (c - 12 * M.rmin) ^ (-(1 / 3 : ℝ)) * η) (R := m) hκ.le hε0 hθ1 hθK
    (mul_nonneg hx.le hη.le) hu (by linarith) hmb
  exact this

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_sharp_inf_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_sharp_inf_mixture

/-- **Matching upper bound on the reserve** (`int:hb-res-sharp`, second line, upper half), positive finite mixtures,
original parameter: for `ε > 0` and `H = o(c^{1/3})`, for all large `c` and `0 < η ≤ H c`, every mixed crossing measure
on `{prescribed sites} ∪ [B_n - η, ∞)` with ray reserve `R` (`R ρ dt ≤ ν` on `[B_n-η, ∞)`) satisfies
`R ≤ (κ_N^res/p_N + ε) c^{-1/3} η`. -/
theorem int_hb_reserve_upper_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ R : ℝ, 0 ≤ R →
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c - η))ᶜ = 0 →
        ENNReal.ofReal R • sourceRayMeasure M.toSource (c / 12) (M.hbB D F c - η) ≤ meas.ν →
        R ≤ (hbKappa D / hbPN D + ε) * (c ^ (-(1 / 3 : ℝ)) * η) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hδ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  have hK : 0 < hbKappa D / hbPN D := div_pos (hbKappa_pos D) (hbPN_pos D)
  have h := int_hb_reserve_upper (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
    (show 0 < ε / 2 by positivity) (isLittleO_shift hHo hδ)
  obtain ⟨θ, hθ0, hθ1, hθK⟩ := exists_theta (K := hbKappa D / hbPN D + ε / 2) (by positivity) hε0
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h,
    eventually_negpow_shift hδ hθ0, eventually_gt_atTop (0 : ℝ)] with c hc hxy hc0 η hη hηH R hR meas hsupp hray
  have hη' : η ≤ H (c - 12 * M.rmin + 12 * M.rmin) := by rwa [sub_add_cancel]
  have e := M.sourceRayMeasure_rebase c (M.hbB D F c - η)
  have key := hc η hη hη' R hR (M.crossingRebaseAt meas)
    (by rw [M.hbB_rebase hi₀ D F c, HBSiteFamily.rebase_s_sub]; exact hsupp)
    (by
      rw [M.hbB_rebase hi₀ D F c]
      show ENNReal.ofReal R • sourceRayMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12) _ ≤ meas.ν
      rw [e]; exact hray)
  have hx : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hv := mul_le_mul_of_nonneg_right hxy.2 hη.le
  have hxη := mul_nonneg hx.le hη.le
  have hK2 : 0 ≤ hbKappa D / hbPN D + ε / 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hv hK2
  have e2 := mul_le_mul_of_nonneg_right hθK hxη
  nlinarith [mul_nonneg hK2 hθ0.le]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_upper_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_upper_mixture

/-- **Sharp maximal reserve** (`int:hb-res-sharp`, second line), positive finite mixtures, original parameter: for
`ε > 0` and `H = o(c^{1/3})`, for all large `c` and `0 < η ≤ H c` the maximal ray reserve `R = R(B_n - η; F_n)` of
mixed crossing measures on `F_n ∪ [B_n - η, ∞)` exists and `|R - (κ_N^res/p_N) c^{-1/3} η| ≤ ε c^{-1/3} η`. -/
theorem int_hb_reserve_sharp_R_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ R : ℝ,
      IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c - η))ᶜ = 0 ∧
            ENNReal.ofReal r • sourceRayMeasure M.toSource (c / 12) (M.hbB D F c - η) ≤ meas.ν} R ∧
      |R - hbKappa D / hbPN D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hδ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  have hK : 0 < hbKappa D / hbPN D := div_pos (hbKappa_pos D) (hbPN_pos D)
  obtain ⟨θ, hθ0, hθ1, hθK⟩ := exists_theta hK.le hε0
  have h := int_hb_reserve_sharp_R (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
    (show 0 < ε / 4 by positivity) (isLittleO_shift hHo hδ)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h,
    eventually_negpow_shift hδ hθ0, eventually_gt_atTop (0 : ℝ)] with c hc hxy hc0 η hη hηH
  have hη' : η ≤ H (c - 12 * M.rmin + 12 * M.rmin) := by rwa [sub_add_cancel]
  obtain ⟨R, hRg, hRb⟩ := hc η hη hη'
  rw [M.hbB_rebase hi₀ D F c] at hRg
  simp only [HBSiteFamily.rebase_s_sub] at hRg
  refine ⟨R, ?_, ?_⟩
  · rw [← M.rebase_reserveSet c (hbSiteSet D (F.s c)) (M.hbB D F c - η)]
    exact hRg
  · have hx : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hv := mul_le_mul_of_nonneg_right hxy.2 hη.le
    have hu := mul_le_mul_of_nonneg_right hxy.1 hη.le
    exact sharp_budget (K := hbKappa D / hbPN D) (θ := θ) (u := c ^ (-(1 / 3 : ℝ)) * η)
      (v := (c - 12 * M.rmin) ^ (-(1 / 3 : ℝ)) * η) (R := R) hK.le hε0 hθ1 hθK
      (mul_nonneg hx.le hη.le) hu (by linarith) hRb

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_sharp_R_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_sharp_R_mixture

end FormalResearch.ModularBootstrap.Integrality
