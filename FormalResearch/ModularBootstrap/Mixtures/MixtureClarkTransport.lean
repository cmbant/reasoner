module

public import FormalResearch.ModularBootstrap.Mixtures.PmixMain
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkUniform
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkTwoLevel
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBLower
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBShift
public import FormalResearch.ModularBootstrap.TwoLevel.A2StarCurve

/-!
# The two-level Clark boundary for positive finite mixtures (`pmix:main` clause (4))

`positive_mixtures.tex`, Theorem PM clause (4) (`pmix:main`), for a positive finite mixture `M : MixtureData` of setting
`(H_{w,mix})`, at the original charge `c = n`. Both formalised parts follow the paper's rebasing (`pmix:rebase`): the
rebased mixture `M.rebase` is a `CommonSource` (`M.rebase.commonSource`), the `CommonSource` theorem is applied there,
and the result is transported back. The crossing measures are the same measures (`crossingUnrebaseAt`), the test class,
norm, vacuum pairing and constrained thresholds are unchanged (`rebase_isWeaklyFeasible_iff`, `rebase_constrainedThresholdS`),
and the levels move by `O(1)` (`levelTime_shift_cmp`, `rebase_c_u`-type bounds), which is absorbed in the offset.

* `genlower_two_mixture`: the uniform `D_2` lower bound `T_2 ≥ ξ̄ n + A_2^*(A_1) n^{1/3} - D_2` for every weakly feasible
  test with `g(t_1) ≥ 0` at a prescribed level `|t_1 - (ξ̄ n + A_1 n^{1/3})| ≤ R_off`, uniform for `A_1` in a compact
  `J ⊂ (-∞, A_opt)`. Source: `genlower_two_src` (`Mixtures/SourceClarkUniform`), the `CommonSource` form.
* `mix_two_level_positive_mass`: for `A_2 < A_2^*(A_1)` and all large `n`, a mixed crossing measure on
  `{t_1} ∪ [ξ̄ n + A_2 n^{1/3}, ∞)` with strictly positive mass at `t_1`. Source: `two_level_atom_src`, which takes the
  Clark datum `clarkDatumA` (`ShellHBData.clark` at the angle `clarkAngle(-A_1/c_*)`: its prescribed top set is
  `{clarkNode α 1} = {-A_1/c_*}`, so its prescribed site is at level `ξ̄ n + A_1 n^{1/3}`, and its terminal node has
  `c_* |z_2| = A_2^*(A_1)`), the attained threshold `src_hb_attained`, the threshold asymptotics `src_hb_threshold`,
  and the positive mass at the prescribed site `src_hb_occupancy`.
* `pmix_main_4`: the packaging of these two parts for a compact `J`.

The exclusion above `A_2^*(A_1)` and the vague convergence `mu_{nu_j} -> mu_alpha` to the Clark quadrature measure are in
`MixtureClarkExclusion` and `MixtureClarkVague` (through the affine transport of `RebaseAffine`).

Differences from the TeX: the lower bound is stated for every weakly feasible test `g` (the two-level threshold `T_2` is
the infimum of such tests) with `g(t_1) ≥ 0`, at zero vacuum slack; the positive-mass clause is stated for prescribed
sites `t_1 c` with `|t_1 c - (ξ̄ c + A_1 c^{1/3})| ≤ R_off` for all large `c` (the offset family of the paper's
clause), and its measures are crossing measures in the sense of `SourceCrossingMeasure`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.TwoLevel

/-! ### Elementary estimates -/

/-- The cube-root increment under a shift by `δ ≥ 0`: `c^{1/3} - (c - δ)^{1/3} ≤ δ / (c^{1/3})^2`. -/
lemma cbrt_sub_shift_le {c δ : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hcδ : 0 ≤ c - δ) :
    c ^ ((1 : ℝ) / 3) - (c - δ) ^ ((1 : ℝ) / 3) ≤ δ / (c ^ ((1 : ℝ) / 3)) ^ 2 := by
  set p : ℝ := c ^ ((1 : ℝ) / 3) with hp
  set q : ℝ := (c - δ) ^ ((1 : ℝ) / 3) with hq
  have hp0 : 0 < p := Real.rpow_pos_of_pos hc _
  have hq0 : 0 ≤ q := Real.rpow_nonneg hcδ _
  have hqp : q ≤ p := Real.rpow_le_rpow hcδ (by linarith) (by norm_num)
  have hp3 : p ^ 3 = c := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hq3 : q ^ 3 = c - δ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hcδ]; norm_num
  have hid : (p - q) * (p ^ 2 + p * q + q ^ 2) = δ := by
    have e : (p - q) * (p ^ 2 + p * q + q ^ 2) = p ^ 3 - q ^ 3 := by ring
    rw [e, hp3, hq3]; ring
  have hpq : 0 ≤ p * q := mul_nonneg hp0.le hq0
  have hle : p ^ 2 ≤ p ^ 2 + p * q + q ^ 2 := by linarith [sq_nonneg q]
  have h1 : (p - q) * p ^ 2 ≤ δ := by
    have := mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hqp)
    linarith
  rw [le_div_iff₀ (pow_pos hp0 2)]
  exact h1

/-- For `K ≥ 0` and `δ ≥ 0`, eventually the cube-root increment is nonnegative and `K (c^{1/3} - (c-δ)^{1/3}) ≤ 1`. -/
lemma eventually_cbrt_shift {K : ℝ} (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᶠ c : ℝ in atTop, 0 ≤ c ^ ((1 : ℝ) / 3) - (c - δ) ^ ((1 : ℝ) / 3) ∧
      K * (c ^ ((1 : ℝ) / 3) - (c - δ) ^ ((1 : ℝ) / 3)) ≤ 1 := by
  have hsq : Tendsto (fun c : ℝ => (c ^ ((1 : ℝ) / 3)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_rpow_atTop (by norm_num))
  filter_upwards [hsq.eventually_ge_atTop (K * δ + 1), eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop δ] with c h1 hc hcδ
  have hcδ' : 0 ≤ c - δ := by linarith
  have hqp : (c - δ) ^ ((1 : ℝ) / 3) ≤ c ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hcδ' (by linarith) (by norm_num)
  have hKδ : 0 ≤ K * δ := mul_nonneg hK hδ
  have hp2 : 0 < (c ^ ((1 : ℝ) / 3)) ^ 2 := by linarith
  refine ⟨by linarith, ?_⟩
  calc K * (c ^ ((1 : ℝ) / 3) - (c - δ) ^ ((1 : ℝ) / 3))
      ≤ K * (δ / (c ^ ((1 : ℝ) / 3)) ^ 2) :=
        mul_le_mul_of_nonneg_left (cbrt_sub_shift_le hδ hc hcδ') hK
    _ = (K * δ) / (c ^ ((1 : ℝ) / 3)) ^ 2 := by ring
    _ ≤ 1 := by rw [div_le_one hp2]; linarith

/-- A compact set of reals is bounded in absolute value. -/
lemma compact_abs_le {J : Set ℝ} (hJ : IsCompact J) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A ∈ J, |A| ≤ K := by
  obtain ⟨u, hu⟩ := hJ.bddAbove
  obtain ⟨l, hl⟩ := hJ.bddBelow
  refine ⟨|l| + |u|, by positivity, fun A hA => ?_⟩
  have h1 : A ≤ u := hu hA
  have h2 : l ≤ A := hl hA
  rw [abs_le]
  constructor
  · linarith [neg_abs_le l, abs_nonneg u]
  · linarith [le_abs_self u, abs_nonneg l]

/-- `|A_2^*|` is bounded on a compact subset of `(-∞, A_opt)`, by monotonicity of `A_2^*`. -/
lemma A2star_abs_le {J : Set ℝ} (hJ : IsCompact J) (hJsub : J ⊆ Iio Aopt) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A ∈ J, |A2star A| ≤ K := by
  rcases J.eq_empty_or_nonempty with hE | hne
  · exact ⟨0, le_rfl, fun A hA => by simp [hE] at hA⟩
  obtain ⟨a, ha, hamin⟩ := hJ.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hb, hbmax⟩ := hJ.exists_isMaxOn hne continuousOn_id
  have hmono := A2star_strictMonoOn.monotoneOn
  refine ⟨|A2star a| + |A2star b|, by positivity, fun A hA => ?_⟩
  have h1 : a ≤ A := isMinOn_iff.1 hamin A hA
  have h2 : A ≤ b := isMaxOn_iff.1 hbmax A hA
  have h3 : A2star a ≤ A2star A := hmono (hJsub ha) (hJsub hA) h1
  have h4 : A2star A ≤ A2star b := hmono (hJsub hA) (hJsub hb) h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (A2star a), abs_nonneg (A2star b)]
  · linarith [le_abs_self (A2star b), abs_nonneg (A2star a)]

/-! ### The uniform `D_2` lower bound for mixtures -/

/-- **`pmix:main`(4), the two-level lower bound `T_2 ≥ ξ̄ n + A_2^*(A_1) n^{1/3} - D_2` for positive finite mixtures**
(`genlower_two_mixture`), original parameter `n = c`, uniform for `A_1` in a compact `J ⊂ (-∞, A_opt)`, any `R_off ≥ 0`.
For `c ≥ c₂`, every level `t_1` with `|t_1 - (ξ̄ c + A_1 c^{1/3})| ≤ R_off`, `g(t_1) ≥ 0`, and every weakly feasible `g`
of `M.toSource` at `(c/12, T_2)`: `T_2 ≥ ξ̄ c + A_2^*(A_1) c^{1/3} - D_2`.  Proof: `genlower_two_src` for the rebased
mixture at `c - 12 r_min` with offset `R_off + 12 ξ̄ r_min + 1`, the cube-root increments
`c^{1/3} - (c - 12 r_min)^{1/3}` being `O(c^{-2/3})` uniformly on `J` (`eventually_cbrt_shift`), and the
rebasing identities `rebase_isWeaklyFeasible_iff`, `rebase_charge`. -/
theorem genlower_two_mixture (M : MixtureData) {R_off : ℝ} (hR_off : 0 ≤ R_off)
    {J : Set ℝ} (hJ : IsCompact J) (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D₂ : ℝ, ∀ A₁ ∈ J, ∀ c : ℝ, c₂ ≤ c → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      M.toSource.IsWeaklyFeasible (c / 12) T₂ g →
      xiBar * c + A2star A₁ * c ^ (1 / 3 : ℝ) - D₂ ≤ T₂ := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hδ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  have hxi : 0 ≤ xiBar := by unfold xiBar; have := xiStar_pos; positivity
  have hR' : 0 ≤ R_off + 12 * xiBar * M.rmin + 1 := by have := M.rmin_nonneg; positivity
  obtain ⟨c₂, D₂, h⟩ := genlower_two_src (M.rebase.commonSource hi₀) hR' hJ hJsub
  obtain ⟨K₁, hK₁0, hK₁⟩ := compact_abs_le hJ
  obtain ⟨K₂, hK₂0, hK₂⟩ := A2star_abs_le hJ hJsub
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_cbrt_shift hK₁0 hδ).and (eventually_cbrt_shift hK₂0 hδ))
  refine ⟨max N (c₂ + 12 * M.rmin), D₂ + 12 * xiBar * M.rmin + 1,
    fun A₁ hA₁ c hc T₂ g t₁ ht hg hw => ?_⟩
  have hcN : N ≤ c := (le_max_left _ _).trans hc
  have hcc : c₂ + 12 * M.rmin ≤ c := (le_max_right _ _).trans hc
  obtain ⟨⟨hΔ0, hΔ1⟩, ⟨-, hΔ2⟩⟩ := hN c hcN
  have hc'₂ : c₂ ≤ c - 12 * M.rmin := by linarith
  have hpos : 0 ≤ 12 * xiBar * M.rmin := by have := M.rmin_nonneg; positivity
  have hoff : |t₁ - (xiBar * (c - 12 * M.rmin) + A₁ * (c - 12 * M.rmin) ^ (1 / 3 : ℝ))| ≤
      R_off + 12 * xiBar * M.rmin + 1 := by
    have e : t₁ - (xiBar * (c - 12 * M.rmin) + A₁ * (c - 12 * M.rmin) ^ (1 / 3 : ℝ)) =
        (t₁ - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))) +
          (12 * xiBar * M.rmin +
            A₁ * (c ^ ((1 : ℝ) / 3) - (c - 12 * M.rmin) ^ ((1 : ℝ) / 3))) := by
      ring
    have hAΔ : |A₁ * (c ^ ((1 : ℝ) / 3) - (c - 12 * M.rmin) ^ ((1 : ℝ) / 3))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hΔ0]
      exact (mul_le_mul_of_nonneg_right (hK₁ A₁ hA₁) hΔ0).trans hΔ1
    have htri : |12 * xiBar * M.rmin +
        A₁ * (c ^ ((1 : ℝ) / 3) - (c - 12 * M.rmin) ^ ((1 : ℝ) / 3))| ≤ 12 * xiBar * M.rmin + 1 := by
      have h' := abs_add_le (12 * xiBar * M.rmin)
        (A₁ * (c ^ ((1 : ℝ) / 3) - (c - 12 * M.rmin) ^ ((1 : ℝ) / 3)))
      rw [abs_of_nonneg hpos] at h'
      linarith
    rw [e]
    calc _ ≤ |t₁ - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| +
          |12 * xiBar * M.rmin +
            A₁ * (c ^ ((1 : ℝ) / 3) - (c - 12 * M.rmin) ^ ((1 : ℝ) / 3))| := abs_add_le _ _
      _ ≤ R_off + (12 * xiBar * M.rmin + 1) := add_le_add ht htri
      _ = R_off + 12 * xiBar * M.rmin + 1 := by ring
  have hwr : (M.rebase.commonSource hi₀).src.IsWeaklyFeasible ((c - 12 * M.rmin) / 12) T₂ g := by
    show M.rebase.toSource.IsWeaklyFeasible ((c - 12 * M.rmin) / 12) T₂ g
    rw [M.rebase_charge c]
    exact M.rebase_isWeaklyFeasible_iff.2 hw
  have key := h A₁ hA₁ (c - 12 * M.rmin) hc'₂ T₂ g t₁ hoff hg hwr
  have h4 : A2star A₁ * (c ^ ((1 : ℝ) / 3) - (c - 12 * M.rmin) ^ ((1 : ℝ) / 3)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (hK₂ A₁ hA₁)) hΔ0).trans hΔ2
  have e2 : xiBar * c + A2star A₁ * c ^ (1 / 3 : ℝ) =
      (xiBar * (c - 12 * M.rmin) + A2star A₁ * (c - 12 * M.rmin) ^ (1 / 3 : ℝ)) +
        12 * xiBar * M.rmin +
          A2star A₁ * (c ^ ((1 : ℝ) / 3) - (c - 12 * M.rmin) ^ ((1 : ℝ) / 3)) := by
    ring
  linarith [key, e2, h4]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.genlower_two_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms genlower_two_mixture

/-! ### The Clark datum at a first level and its attained two-level threshold -/

/-- The Clark datum for the first level `A_1 < A_opt`: `ShellHBData.clark` at `α = clarkAngle (-A_1/c_*)`. Its prescribed
top set is `{z_1(α)}` with `z_1(α) = -A_1/c_*`, and its terminal node is `z_2(α)`. -/
noncomputable def clarkDatumA {A₁ : ℝ} (hA₁ : A₁ < Aopt) : ShellHBData :=
  ShellHBData.clark (sin_clarkAngle_ne_zero (mem_gap_one_of_lt_Aopt hA₁))

lemma clarkDatumA_S {A₁ : ℝ} (hA₁ : A₁ < Aopt) :
    (clarkDatumA hA₁).S = {clarkNode (clarkAngle (-A₁ / cStar)) 1, clarkNode (clarkAngle (-A₁ / cStar)) 2} :=
  shellClark_S_eq _

lemma clarkDatumA_tm {A₁ : ℝ} (hA₁ : A₁ < Aopt) :
    (clarkDatumA hA₁).tm = clarkNode (clarkAngle (-A₁ / cStar)) 2 :=
  shellClark_tm_eq _

lemma clarkDatumA_z1 {A₁ : ℝ} (hA₁ : A₁ < Aopt) :
    clarkNode (clarkAngle (-A₁ / cStar)) 1 = -A₁ / cStar :=
  (clarkAngle_spec (mem_gap_one_of_lt_Aopt hA₁)).2

/-- For the Clark datum, the prescribed sites are the single value `s (z_1(α))`. -/
lemma clarkDatumA_hbSiteSet {A₁ : ℝ} (hA₁ : A₁ < Aopt) (s : ℝ → ℝ) :
    hbSiteSet (clarkDatumA hA₁) s = {s (clarkNode (clarkAngle (-A₁ / cStar)) 1)} := by
  have hset : {z : ℝ | z ∈ (clarkDatumA hA₁).S ∧ z ≠ (clarkDatumA hA₁).tm} =
      {clarkNode (clarkAngle (-A₁ / cStar)) 1} := by
    ext z
    simp only [clarkDatumA_S, clarkDatumA_tm, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz | hz, hzt⟩
      · exact hz
      · exact absurd hz hzt
    · rintro rfl
      exact ⟨Or.inl rfl, (clarkNode_one_gt_two _).ne'⟩
  unfold hbSiteSet
  rw [hset, Set.image_singleton]

/-- **Two-level attainment with positive mass at the prescribed site, `CommonSource`.** For `A_1 < A_opt`, `A_2 < A_2^*(A_1)`
and an HB site family of the Clark datum (prescribed site `F.s c` at level `ξ̄ c + A_1 c^{1/3} + o(c^{1/3})`), for all large
`c` there is a crossing measure carried by `{F.s c} ∪ [ξ̄ c + A_2 c^{1/3}, ∞)` with positive mass at `F.s c`.
Proof: the attaining measure at the threshold `B(c) ≥ ξ̄ c + A_2 c^{1/3}` (`src_hb_attained`, `src_hb_threshold`), and
positive mass at the site for every large `c`, by contradiction along a sequence and `src_hb_occupancy`. -/
theorem two_level_atom_src (C : CommonSource) {A₁ A₂ : ℝ} (hA₁ : A₁ < Aopt) (hA₂ : A₂ < A2star A₁)
    (F : HBSiteFamily (clarkDatumA hA₁)) :
    ∀ᶠ c : ℝ in atTop, ∃ meas : SourceCrossingMeasure C.src (c / 12),
      meas.ν (hbSiteSet (clarkDatumA hA₁) (F.s c) ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0 ∧
        0 < meas.ν (hbSiteSet (clarkDatumA hA₁) (F.s c)) := by
  have hz1S : clarkNode (clarkAngle (-A₁ / cStar)) 1 ∈ (clarkDatumA hA₁).S := by
    rw [clarkDatumA_S]; exact Finset.mem_insert_self _ _
  have hz1tm : clarkNode (clarkAngle (-A₁ / cStar)) 1 ≠ (clarkDatumA hA₁).tm := by
    rw [clarkDatumA_tm]; exact (clarkNode_one_gt_two _).ne'
  have hA2tm : -cStar * (clarkDatumA hA₁).tm = A2star A₁ := by
    rw [clarkDatumA_tm]
    unfold A2star
    rw [abs_of_neg (clarkNode_two_lt_zero _)]
    ring
  have hεpos : 0 < (A2star A₁ - A₂) / 2 := by linarith
  have hthr := src_hb_threshold C (clarkDatumA hA₁) F hεpos
  have hatt := src_hb_attained C (clarkDatumA hA₁) F
  have hgood : ∀ᶠ c : ℝ in atTop,
      (0 < F.B C c ∧ ∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet (clarkDatumA hA₁) (F.s c) ∪ Ici (F.B C c))ᶜ = 0) ∧
      xiBar * c + A₂ * c ^ (1 / 3 : ℝ) ≤ F.B C c ∧ 0 < c ∧ 12 * C.a₀ ≤ c ∧
      ∀ z ∈ (clarkDatumA hA₁).S, z ≠ (clarkDatumA hA₁).tm → 0 < F.s c z := by
    filter_upwards [hatt, hthr, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.a₀),
      F.eventually_pos] with c h1 h2 hc0 hc12 hpos
    refine ⟨⟨h1.1, h1.2.1⟩, ?_, hc0, hc12, hpos⟩
    have hmono : xiBar * c + A₂ * c ^ (1 / 3 : ℝ) ≤
        levelTime (-cStar * (clarkDatumA hA₁).tm - (A2star A₁ - A₂) / 2) c :=
      levelTime_mono hc0.le (by rw [hA2tm]; linarith)
    exact hmono.trans h2.1
  have hP : ∀ᶠ c : ℝ in atTop, ∃ meas : SourceCrossingMeasure C.src (c / 12),
      meas.ν (hbSiteSet (clarkDatumA hA₁) (F.s c) ∪ Ici (F.B C c))ᶜ = 0 ∧
        0 < meas.ν (hbSiteSet (clarkDatumA hA₁) (F.s c)) := by
    by_contra hcon
    obtain ⟨c, hc, hcP⟩ := Filter.exists_seq_forall_of_frequently
      ((Filter.not_eventually.1 hcon).and_eventually hgood)
    have hex : ∀ j, ∃ meas : SourceCrossingMeasure C.src (c j / 12),
        meas.ν (hbSiteSet (clarkDatumA hA₁) (F.s (c j)) ∪ Ici (F.B C (c j)))ᶜ = 0 :=
      fun j => (hcP j).2.1.2
    choose meas hmeas using hex
    let S : SrcHBSequence C (clarkDatumA hA₁) :=
      { c := c
        meas := meas
        s := fun j => F.s (c j)
        τ := fun j => F.B C (c j)
        tendsto_c := hc
        c_pos := fun j => (hcP j).2.2.2.1
        shift_le := fun j => (hcP j).2.2.2.2.1
        s_pos := fun j => (hcP j).2.2.2.2.2
        τ_pos := fun j => (hcP j).2.1.1
        supp := hmeas
        s_asymp := fun z hz hzt ε hε => hc.eventually (F.s_asymp z hz hzt ε hε)
        τ_lower := fun ε hε =>
          hc.eventually ((src_hb_threshold C (clarkDatumA hA₁) F hε).mono fun _ h => h.1) }
    obtain ⟨j, hj⟩ := (src_hb_occupancy C (clarkDatumA hA₁) S hz1S hz1tm).exists
    apply (hcP j).1
    refine ⟨meas j, hmeas j, ?_⟩
    rw [clarkDatumA_hbSiteSet hA₁]
    exact hj
  filter_upwards [hP, hgood] with c hPc hgc
  obtain ⟨meas, h1, h2⟩ := hPc
  refine ⟨meas, ?_, h2⟩
  refine measure_mono_null ?_ h1
  exact compl_subset_compl.2 (Set.union_subset_union le_rfl (Ici_subset_Ici.2 hgc.2.1))

/-! ### Positive mass at the first level for mixtures -/

/-- **`pmix:main`(4), positive mass below `A_2^*(A_1)`, positive finite mixtures** (`mix_two_level_positive_mass_o`, offsets `o(c^{1/3})`): for
`A_1 < A_opt`, `A_2 < A_2^*(A_1)`, and a prescribed level `t_1 c = ξ̄ c + A_1 c^{1/3} + o(c^{1/3})`, for all large `c` there is a mixed crossing measure `ν` of
`M.toSource` at `c/12` with `ν({t_1} ∪ [ξ̄ c + A_2 c^{1/3}, ∞))ᶜ = 0` and `ν({t_1}) > 0`.
Proof: `two_level_atom_src` for the rebased mixture with the rebased site `F.rebase`, the shift
`levelTime_shift_cmp` (with the intermediate level `(A_2 + A_2^*)/2`), and `crossingUnrebaseAt` (same measure). -/
theorem mix_two_level_positive_mass_o (M : MixtureData) {A₁ A₂ : ℝ} (hA₁ : A₁ < Aopt)
    (hA₂ : A₂ < A2star A₁) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      |t₁ c - (xiBar * c + A₁ * c ^ ((1 : ℝ) / 3))| ≤ ε * c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
      meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0 ∧ 0 < meas.ν {t₁ c} := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hasymp : ∀ z ∈ (clarkDatumA hA₁).S, z ≠ (clarkDatumA hA₁).tm → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ c : ℝ in atTop, |t₁ c - levelTime (-cStar * z) c| ≤ ε * c ^ ((1 : ℝ) / 3) := by
    intro z hz hzt ε hε
    have hz1 : z = clarkNode (clarkAngle (-A₁ / cStar)) 1 := by
      rw [clarkDatumA_S, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [clarkDatumA_tm] at hzt
      rcases hz with hz | hz
      · exact hz
      · exact absurd hz hzt
    have e : -cStar * z = A₁ := by
      rw [hz1, clarkDatumA_z1 hA₁]
      field_simp [cStar_pos.ne']
    rw [e]
    exact ht₁ ε hε
  let F : HBSiteFamily (clarkDatumA hA₁) := { s := fun c _ => t₁ c, s_asymp := hasymp }
  have hA₂le : A₂ < (A₂ + A2star A₁) / 2 := by linarith
  have hA₂'lt : (A₂ + A2star A₁) / 2 < A2star A₁ := by linarith
  have h := two_level_atom_src (M.rebase.commonSource hi₀) hA₁ hA₂'lt (F.rebase M.rmin_nonneg)
  have hsh := levelTime_shift_cmp (A := A₂) (B := (A₂ + A2star A₁) / 2) hA₂le M.rmin_nonneg
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h, hsh] with c hc hs
  rw [HBSiteFamily.rebase_s_sub] at hc
  obtain ⟨meas, h1, h2⟩ := hc
  have hset : hbSiteSet (clarkDatumA hA₁) (F.s c) = {t₁ c} := by
    rw [clarkDatumA_hbSiteSet hA₁]
  rw [hset] at h1 h2
  refine ⟨M.crossingUnrebaseAt meas, ?_, h2⟩
  show meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0
  refine measure_mono_null ?_ h1
  exact compl_subset_compl.2 (Set.union_subset_union le_rfl (Ici_subset_Ici.2 hs.1))

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_two_level_positive_mass_o' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_two_level_positive_mass_o

/-- **`pmix:main`(4), positive mass below `A_2^*(A_1)`, positive finite mixtures** (`mix_two_level_positive_mass`): for
`A_1 < A_opt`, `A_2 < A_2^*(A_1)`, and a prescribed level `t_1 c` with `|t_1 c - (ξ̄ c + A_1 c^{1/3})| ≤ R_off` for all
large `c` (some `R_off`), for all large `c` there is a mixed crossing measure `ν` of
`M.toSource` at `c/12` with `ν({t_1} ∪ [ξ̄ c + A_2 c^{1/3}, ∞))ᶜ = 0` and `ν({t_1}) > 0`.
Proof: `two_level_atom_src` for the rebased mixture with the rebased site `F.rebase`, the shift
`levelTime_shift_cmp` (with the intermediate level `(A_2 + A_2^*)/2`), and `crossingUnrebaseAt` (same measure). -/
theorem mix_two_level_positive_mass (M : MixtureData) {A₁ A₂ R_off : ℝ} (hA₁ : A₁ < Aopt)
    (hA₂ : A₂ < A2star A₁) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ᶠ c : ℝ in atTop, |t₁ c - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off) :
    ∀ᶠ c : ℝ in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
      meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0 ∧ 0 < meas.ν {t₁ c} := by
  have hlim : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  refine mix_two_level_positive_mass_o M hA₁ hA₂ t₁ (fun ε hε => ?_)
  filter_upwards [ht₁, hlim.eventually_ge_atTop (R_off / ε)] with c h1 h2
  have h3 : R_off ≤ ε * c ^ ((1 : ℝ) / 3) := by
    rw [div_le_iff₀ hε] at h2
    linarith
  exact h1.trans h3

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_two_level_positive_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_two_level_positive_mass

/-! ### Packaging: `pmix:main`(4) -/

/-- **`pmix:main`(4), two-level Clark boundary, positive finite mixtures** (`pmix_main_4`), packaging the two formalised
parts for a compact `J ⊂ (-∞, A_opt)` and `R_off ≥ 0`:
(i) the uniform lower bound `T_2 ≥ ξ̄ n + A_2^*(A_1) n^{1/3} - D_2` (`genlower_two_mixture`), and
(ii) for every `A_1 ∈ J`, every prescribed level `t_1` with `|t_1 - (ξ̄ n + A_1 n^{1/3})| ≤ R_off` eventually, and every
`A_2 < A_2^*(A_1)`, mixed crossing measures with positive mass at `t_1` on `{t_1} ∪ [ξ̄ n + A_2 n^{1/3}, ∞)` for all large
`n` (`mix_two_level_positive_mass`).
Not packaged: the exclusion above `A_2^*(A_1)` at bounded offsets, and the vague convergence `μ_{ν_j} → μ_α`. -/
theorem pmix_main_4 (M : MixtureData) {R_off : ℝ} (hR_off : 0 ≤ R_off) {J : Set ℝ} (hJ : IsCompact J)
    (hJsub : J ⊆ Iio Aopt) :
    (∃ c₂ D₂ : ℝ, ∀ A₁ ∈ J, ∀ c : ℝ, c₂ ≤ c → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      M.toSource.IsWeaklyFeasible (c / 12) T₂ g →
      xiBar * c + A2star A₁ * c ^ (1 / 3 : ℝ) - D₂ ≤ T₂) ∧
    (∀ A₁ ∈ J, ∀ t₁ : ℝ → ℝ,
      (∀ᶠ c : ℝ in atTop, |t₁ c - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off) →
      ∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0 ∧ 0 < meas.ν {t₁ c}) :=
  ⟨genlower_two_mixture M hR_off hJ hJsub, fun _ hA₁ t₁ ht _ hA₂ =>
    mix_two_level_positive_mass M (hJsub hA₁) hA₂ t₁ ht⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_4

end FormalResearch.ModularBootstrap.Mixtures
