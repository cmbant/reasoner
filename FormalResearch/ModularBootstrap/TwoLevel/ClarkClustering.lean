module

public import FormalResearch.ModularBootstrap.TwoLevel.ClarkRigidityNodes
public import FormalResearch.ModularBootstrap.TwoLevel.ClarkRigiditySequence
public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollary

/-!
# Clark-measure portmanteau, higher-level clustering, and terminal-level upper bound (`virasoro_two_level.tex`, `gt:2.4`(b))

Setting-independent consequences of vague convergence `μ_j → clarkMeasure α` (`μ_α = Σ_{k ≥ 1} δ_{z_k}/K_k`)
of locally finite measures on `ℝ`, shared by `FixedWeightProblem`, `CommonSource`, and `MixtureData`:

* `vague_clark_node_mass`, `vague_clark_node_mass_open`: for every `k ≥ 1` and every `r > 0` isolating `z_k(α)`
  from the other Clark nodes (`∀ m ≥ 1, m ≠ k → r < |z_m - z_k|`), the `μ_j`-mass of `[z_k - r, z_k + r]`
  and `(z_k - r, z_k + r)` tends to `1 / K_k = (clarkKernel α k)⁻¹`.
* `vague_clark_off_nodes`: for every compact `K ⊂ ℝ` and `r > 0`, the `μ_j`-mass of
  `K ∩ {u | ∀ k ≥ 1, r ≤ |u - z_k|}` tends to `0`.
* `vague_clark_t_cluster_mass`: in physical `t`-units (`levelTime A c = ξ̄ c + A c^{1/3}`), for every `k ≥ 1`
  and every `ρ > 0` isolating `-c_* z_k` from the other Clark levels `-c_* z_m` (`m ≠ k`), the `μ_j`-mass of
  the `u`-image of `[ξ̄ c_j + (-c_* z_k - ρ) c_j^{1/3}, ξ̄ c_j + (-c_* z_k + ρ) c_j^{1/3}]` tends to `1 / K_k`.
* `vague_clark_t_off_nodes`: for every compact `K ⊂ ℝ` (in scaled level `(t - ξ̄ c_j)/c_j^{1/3}`) and `ρ > 0`,
  the `μ_j`-mass off the `ρ`-neighbourhoods of `{-c_* z_k : k ≥ 1}` tends to `0`.
* `vague_clark_tau_upper`: the paper's exact argument in `gt:2.4`(b) (`virasoro_two_level.tex` line 68) — if
  `μ_j` vanishes on `(u(τ_j), u(t_{1,j}))`, `u(t_{1,j}) → z_1`, and `μ_j → μ_α` vaguely, then
  `τ_j ≤ ξ̄ c_j + (A_2^*(A_1) + ε) c_j^{1/3}` eventually for every `ε > 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.TwoLevel

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### Portmanteau for `clarkMeasure α` -/

/-- `limsup μ_j(C) ≤ b` for compact `C ⊆ U` open with `clarkMeasure α U ≤ ofReal b`. -/
lemma vague_clark_limsup_le {α : ℝ} {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hν : IsVagueLimit atTop μ (clarkMeasure α)) {C U : Set ℝ} (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) {b : ℝ} (hb0 : 0 ≤ b) (hb : clarkMeasure α U ≤ ENNReal.ofReal b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (μ j C).toReal ≤ b + ε := by
  obtain ⟨f, hfC, hfU, hfcs, hf01⟩ := exists_continuous_one_zero_of_isCompact hC hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hCU)
  have hlim := hν f f.continuous hfcs
  have hfν : ∫ u, f u ∂(clarkMeasure α) ≤ b := by
    have h1 : ENNReal.ofReal (∫ u, f u ∂(clarkMeasure α)) ≤ clarkMeasure α U :=
      integral_le_measure (fun x _ => (hf01 x).2) (fun x hx => by simp [hfU hx])
    exact (ENNReal.ofReal_le_ofReal_iff hb0).1 (h1.trans hb)
  filter_upwards [hlim.eventually (gt_mem_nhds (show ∫ u, f u ∂(clarkMeasure α) < b + ε by
    linarith only [hfν, hε]))] with j hj
  have hint := integrable_of_cs (μ := μ j) f.continuous hfcs
  have h1 : μ j C ≤ ENNReal.ofReal (∫ u, f u ∂(μ j)) :=
    hint.measure_le_integral (Eventually.of_forall fun x => (hf01 x).1)
      (fun x hx => by simp [hfC hx])
  have hnn : 0 ≤ ∫ u, f u ∂(μ j) := integral_nonneg fun x => (hf01 x).1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal hnn] at h2
  linarith only [h2, hj]

/-- The Clark measure of a measurable set containing no Clark node vanishes. -/
lemma clarkMeasure_eq_zero_of_forall {α : ℝ} {U : Set ℝ} (hU : MeasurableSet U)
    (h : ∀ i, cNode α i ∉ U) : clarkMeasure α U = 0 := by
  unfold clarkMeasure
  rw [Measure.sum_apply _ hU]
  refine tsum_eq_zero_iff.2 fun i => ?_
  simp [Measure.dirac_apply' _ hU, Set.indicator, h i]

/-- Integral of `nodeBump (clarkNode α k) s` against `clarkMeasure α` when `s` separates `z_k`
from all other Clark nodes. -/
lemma integral_nodeBump_clark {α : ℝ} {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ m : ℕ, 1 ≤ m → m ≠ k → s ≤ |clarkNode α m - clarkNode α k|) :
    ∫ u, nodeBump (clarkNode α k) s u ∂(clarkMeasure α) = (clarkKernel α k)⁻¹ := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [node_integral_eq_tsum_atoms (cNode_injective α) (clarkMeasure_compl_range α)
    (continuous_nodeBump _ _) (hasCompactSupport_nodeBump hs _), tsum_eq_single (k - 1)]
  · rw [clarkMeasure_singleton, ENNReal.toReal_ofReal (cWeight_pos α (k - 1)).le]
    have hc : cNode α (k - 1) = clarkNode α k := by unfold cNode; rw [hk1]
    have hw : cWeight α (k - 1) = (clarkKernel α k)⁻¹ := by unfold cWeight; rw [hk1]
    rw [hc, hw, nodeBump_self hs, one_mul]
  · intro i hi
    have hne : i + 1 ≠ k := by omega
    have hle : s ≤ |cNode α i - clarkNode α k| := hsep (i + 1) (by omega) hne
    rw [nodeBump_eq_zero hs hle, zero_mul]

/-- The minimum distance from `z_k(α)` to the nearest other Clark node is strictly positive. -/
lemma exists_clarkNode_sep (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, 1 ≤ m → m ≠ k → d ≤ |clarkNode α m - clarkNode α k| := by
  have hdn : clarkNode α (k + 1) < clarkNode α k :=
    clarkNode_lt_of_lt hk (Nat.lt_succ_self k) α
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨clarkNode α 1 - clarkNode α 2, by linarith only [hdn], fun m hm hne => ?_⟩
    have hm2 : 2 ≤ m := by omega
    have hle : clarkNode α m ≤ clarkNode α 2 := by
      rcases eq_or_lt_of_le hm2 with rfl | hgt
      · exact le_rfl
      · exact (clarkNode_lt_of_lt (by norm_num) hgt α).le
    rw [abs_of_neg (by linarith only [hle, hdn])]
    linarith only [hle]
  · have hup : clarkNode α k < clarkNode α (k - 1) :=
      clarkNode_lt_of_lt (by omega) (by omega) α
    refine ⟨min (clarkNode α (k - 1) - clarkNode α k) (clarkNode α k - clarkNode α (k + 1)),
      lt_min (by linarith only [hup]) (by linarith only [hdn]), fun m hm hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmle : m ≤ k - 1 := by omega
      have hge : clarkNode α (k - 1) ≤ clarkNode α m := by
        rcases eq_or_lt_of_le hmle with rfl | hlt'
        · exact le_rfl
        · exact (clarkNode_lt_of_lt hm hlt' α).le
      rw [abs_of_pos (by linarith only [hge, hup])]
      exact (min_le_left _ _).trans (by linarith only [hge])
    · have hmge : k + 1 ≤ m := by omega
      have hle : clarkNode α m ≤ clarkNode α (k + 1) := by
        rcases eq_or_lt_of_le hmge with rfl | hgt'
        · exact le_rfl
        · exact (clarkNode_lt_of_lt (by omega) hgt' α).le
      rw [abs_of_neg (by linarith only [hle, hdn])]
      exact (min_le_right _ _).trans (by linarith only [hle])

/-- If `r > 0` is strictly less than every distance `|z_m(α) - z_k(α)|` (`m ≠ k`), there is a
strictly larger radius `s > r` still strictly inside the nearest-neighbour gap. -/
lemma exists_sep_between {α : ℝ} {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hsep : ∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) :
    ∃ s : ℝ, r < s ∧ ∀ m : ℕ, 1 ≤ m → m ≠ k → s ≤ |clarkNode α m - clarkNode α k| := by
  have hdn : clarkNode α (k + 1) < clarkNode α k :=
    clarkNode_lt_of_lt hk (Nat.lt_succ_self k) α
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h1 := hsep 2 (by norm_num) (by norm_num)
    rw [abs_of_neg (by linarith only [hdn])] at h1
    refine ⟨(r + (clarkNode α 1 - clarkNode α 2)) / 2, by linarith only [h1], fun m hm hne => ?_⟩
    have hm2 : 2 ≤ m := by omega
    have hle : clarkNode α m ≤ clarkNode α 2 := by
      rcases eq_or_lt_of_le hm2 with rfl | hgt
      · exact le_rfl
      · exact (clarkNode_lt_of_lt (by norm_num) hgt α).le
    rw [abs_of_neg (by linarith only [hle, hdn])]
    linarith only [hle, h1]
  · have hup : clarkNode α k < clarkNode α (k - 1) :=
      clarkNode_lt_of_lt (by omega) (by omega) α
    have h1 := hsep (k - 1) (by omega) (by omega)
    have h2 := hsep (k + 1) (by omega) (by omega)
    rw [abs_of_pos (by linarith only [hup])] at h1
    rw [abs_of_neg (by linarith only [hdn])] at h2
    set d : ℝ := min (clarkNode α (k - 1) - clarkNode α k) (clarkNode α k - clarkNode α (k + 1))
    have hrd : r < d := lt_min h1 (by linarith only [h2])
    refine ⟨(r + d) / 2, by linarith only [hrd], fun m hm hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmle : m ≤ k - 1 := by omega
      have hge : clarkNode α (k - 1) ≤ clarkNode α m := by
        rcases eq_or_lt_of_le hmle with rfl | hlt'
        · exact le_rfl
        · exact (clarkNode_lt_of_lt hm hlt' α).le
      rw [abs_of_pos (by linarith only [hge, hup])]
      have hdl : d ≤ clarkNode α (k - 1) - clarkNode α k := min_le_left _ _
      linarith only [hge, hdl, hrd]
    · have hmge : k + 1 ≤ m := by omega
      have hle : clarkNode α m ≤ clarkNode α (k + 1) := by
        rcases eq_or_lt_of_le hmge with rfl | hgt'
        · exact le_rfl
        · exact (clarkNode_lt_of_lt (by omega) hgt' α).le
      rw [abs_of_neg (by linarith only [hle, hdn])]
      have hdr : d ≤ clarkNode α k - clarkNode α (k + 1) := min_le_right _ _
      linarith only [hle, hdr, hrd]

/-- **Clark cluster mass (closed `u`-window)** (`gt:2.4`(b)): if `μ_j → clarkMeasure α` vaguely and
`r > 0` isolates `z_k(α)` from all other Clark nodes (`∀ m ≥ 1, m ≠ k → r < |z_m - z_k|`), then
`μ_j([z_k - r, z_k + r]) → 1 / K_k`. -/
theorem vague_clark_node_mass {α : ℝ} {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hν : IsVagueLimit atTop μ (clarkMeasure α)) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) :
    Tendsto (fun j => (μ j (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop
      (𝓝 (clarkKernel α k)⁻¹) := by
  set z := clarkNode α k with hz
  set w := (clarkKernel α k)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.2 (clarkKernel_pos α k)
  obtain ⟨s, hrs, hseps⟩ := exists_sep_between hk hsep
  have hs0 : 0 < s := hr.trans hrs
  -- lower bound: bump of width `r`
  have hlow : Tendsto (fun j => ∫ u, nodeBump z r u ∂(μ j)) atTop (𝓝 w) := by
    have h := hν (nodeBump z r) (continuous_nodeBump _ _) (hasCompactSupport_nodeBump hr _)
    rwa [integral_nodeBump_clark hk hr (fun m hm hne => (hsep m hm hne).le)] at h
  have hlow_le : ∀ j, ∫ u, nodeBump z r u ∂(μ j) ≤ (μ j (Icc (z - r) (z + r))).toReal := by
    intro j
    have h1 : ENNReal.ofReal (∫ u, nodeBump z r u ∂(μ j)) ≤ μ j (Icc (z - r) (z + r)) :=
      integral_le_measure (fun x _ => nodeBump_le_one hr _ _) (fun x hx => by
        refine le_of_eq (nodeBump_eq_zero hr ?_)
        by_contra h
        push Not at h
        rw [abs_lt] at h
        exact hx ⟨by linarith only [h.1], by linarith only [h.2]⟩)
    have hfin : μ j (Icc (z - r) (z + r)) < ∞ := isCompact_Icc.measure_lt_top
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 h1
  -- upper bound: `limsup ≤ w + ε` via open set `(z - s, z + s)`
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (μ j (Icc (z - r) (z + r))).toReal ≤ w + ε := by
    intro ε hε
    refine vague_clark_limsup_le hν isCompact_Icc (U := Ioo (z - s) (z + s)) isOpen_Ioo
      (fun x hx => ⟨by linarith only [hx.1, hrs], by linarith only [hx.2, hrs]⟩) hw0.le ?_ hε
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    unfold clarkMeasure
    rw [Measure.sum_apply _ isOpen_Ioo.measurableSet, tsum_eq_single (k - 1)]
    · have hc : cNode α (k - 1) = z := by unfold cNode; rw [hk1]
      have hwt : cWeight α (k - 1) = w := by unfold cWeight; rw [hk1]
      have hmem : z ∈ Ioo (z - s) (z + s) := ⟨by linarith only [hs0], by linarith only [hs0]⟩
      rw [smul_apply, hc, hwt, Measure.dirac_apply_of_mem hmem, smul_eq_mul, mul_one]
    · intro i hi
      have hne : i + 1 ≠ k := by omega
      have hsepi : s ≤ |cNode α i - z| := hseps (i + 1) (by omega) hne
      have hnot : cNode α i ∉ Ioo (z - s) (z + s) := fun hmem => by
        have hlt : |cNode α i - z| < s := abs_lt.2 ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩
        linarith only [hsepi, hlt]
      simp [Measure.dirac_apply' _ isOpen_Ioo.measurableSet, Set.indicator, hnot]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlow.eventually (lt_mem_nhds (show w - ε < w by linarith only [hε])),
    hup (ε / 2) (half_pos hε)] with j h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [h1, hlow_le j], by linarith only [h2, hε]⟩

/-- **Clark cluster mass (open `u`-window)** (`gt:2.4`(b)). -/
theorem vague_clark_node_mass_open {α : ℝ} {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hν : IsVagueLimit atTop μ (clarkMeasure α)) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) :
    Tendsto (fun j => (μ j (Ioo (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop
      (𝓝 (clarkKernel α k)⁻¹) := by
  have hup := vague_clark_node_mass hν hk hr hsep
  have hlo := vague_clark_node_mass hν hk (half_pos hr)
    (fun m hm hne => lt_trans (by linarith only [hr]) (hsep m hm hne))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun j => ?_) (fun j => ?_)
  · have hfin : μ j (Ioo (clarkNode α k - r) (clarkNode α k + r)) ≠ ∞ :=
      ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self)
    exact ENNReal.toReal_mono hfin (measure_mono fun u hu =>
      ⟨by linarith only [hu.1, hr], by linarith only [hu.2, hr]⟩)
  · exact ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self)

/-- **No mass off the Clark nodes in `u`-coordinates** (`gt:2.4`(b)): for every compact `K ⊂ ℝ`
and `r > 0`, `μ_j(K ∩ {u | ∀ k ≥ 1, r ≤ |u - z_k(α)|}) → 0`. -/
theorem vague_clark_off_nodes {α : ℝ} {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hν : IsVagueLimit atTop μ (clarkMeasure α)) {K : Set ℝ} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => (μ j (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop
      (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set F : Set ℕ := {i | -(|R| + 1) ≤ cNode α i} with hF
  have hFfin : F.Finite := by
    have h1 : ∀ᶠ i in atTop, cNode α i < -(|R| + 1) :=
      (tendsto_cNode α).eventually (eventually_lt_atBot _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine (Set.finite_lt_nat N).subset fun i hi => ?_
    show i < N
    by_contra hcon
    exact absurd (hN i (not_lt.mp hcon)) (not_lt.mpr hi)
  set C : Set ℝ := K ∩ {u | ∀ i ∈ F, r ≤ |u - cNode α i|} with hC
  have hCclosed : IsClosed {u : ℝ | ∀ i ∈ F, r ≤ |u - cNode α i|} := by
    have heq : {u : ℝ | ∀ i ∈ F, r ≤ |u - cNode α i|} = ⋂ i ∈ F, {u | r ≤ |u - cNode α i|} := by
      ext u; simp
    rw [heq]
    exact isClosed_biInter fun i _ => isClosed_le continuous_const (by fun_prop)
  have hCcpt : IsCompact C := hK.inter_right hCclosed
  set U : Set ℝ := Ioo (-(|R| + 1)) (|R| + 1) ∩ ⋂ i ∈ F, {u | r / 2 < |u - cNode α i|} with hU
  have hUopen : IsOpen U :=
    isOpen_Ioo.inter (hFfin.isOpen_biInter fun i _ => isOpen_lt continuous_const (by fun_prop))
  have hCU : C ⊆ U := fun u hu => by
    refine ⟨?_, ?_⟩
    · have h1 := hR hu.1
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      exact ⟨by linarith only [(abs_le.mp h1).1, le_abs_self R],
        by linarith only [(abs_le.mp h1).2, le_abs_self R]⟩
    · simp only [mem_iInter]
      intro i hi
      have h2 := hu.2 i hi
      show r / 2 < |u - cNode α i|
      linarith only [h2, hr]
  have hν0 : clarkMeasure α U = 0 := by
    refine clarkMeasure_eq_zero_of_forall hUopen.measurableSet fun i hi => ?_
    by_cases hiF : i ∈ F
    · have h1 := (mem_iInter₂.1 hi.2) i hiF
      simp only [mem_ofPred_eq, sub_self, abs_zero] at h1
      linarith only [h1, hr]
    · have hi' : cNode α i < -(|R| + 1) := not_le.mp hiF
      linarith only [hi', hi.1.1]
  have hlim := fun ε (hε : 0 < ε) =>
    vague_clark_limsup_le hν hCcpt hUopen hCU le_rfl (by rw [hν0]; simp) hε
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlim (ε / 2) (half_pos hε)] with j hj
  have hsub : K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|} ⊆ C := fun u hu =>
    ⟨hu.1, fun i _ => hu.2 (i + 1) (by omega)⟩
  have hfin : μ j C < ∞ := hCcpt.measure_lt_top
  have h1 : (μ j (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal ≤ (μ j C).toReal :=
    ENNReal.toReal_mono hfin.ne (measure_mono hsub)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  linarith only [h1, hj, hε]

/-! ### Physical `t`-coordinate clustering (`-c_* z_k` in units of `n_j^{1/3}`) -/

/-- `uAiry c` is strictly antitone on `[0, ∞)` when `c > 0`. -/
lemma uAiry_strictAntiOn {c : ℝ} (hc : 0 < c) : StrictAntiOn (uAiry c) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  unfold uAiry
  have hβ : 0 < betaTip * c ^ ((2 : ℝ) / 3) :=
    mul_pos betaTip_pos (Real.rpow_pos_of_pos hc _)
  have hsq : Real.sqrt (3 * t₁ / c) < Real.sqrt (3 * t₂ / c) := by
    refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num) ht₁) hc.le) ?_
    exact div_lt_div_of_pos_right (by linarith only [hlt]) hc
  nlinarith only [hβ, hsq]

/-- For `c > 0` and `0 < a ≤ b`, the preimage of `[u(b), u(a)]` under `uAiry c` in `(0, ∞)`
is exactly `[a, b]`. -/
lemma uAiry_preimage_Icc_inter_Ioi {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    uAiry c ⁻¹' Icc (uAiry c b) (uAiry c a) ∩ Ioi 0 = Icc a b := by
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_Ioi]
  constructor
  · rintro ⟨⟨h1, h2⟩, ht⟩
    constructor
    · by_contra hlt
      exact absurd (uAiry_strictAntiOn hc ht.le ha.le (not_le.1 hlt)) (not_lt.2 h2)
    · by_contra hlt
      exact absurd (uAiry_strictAntiOn hc (ha.le.trans hab) ht.le (not_le.1 hlt)) (not_lt.2 h1)
  · rintro ⟨hat, htb⟩
    exact ⟨⟨uAiry_antitone hc htb, uAiry_antitone hc hat⟩, ha.trans_le hat⟩

/-- **Higher-level clustering in physical `t`-units (`gt:2.4`(b))**: if `μ_j → clarkMeasure α`
vaguely and `ρ > 0` isolates `-c_* z_k(α)` from the other Clark levels
(`∀ m ≥ 1, m ≠ k → ρ < c_* |z_m - z_k|`), then the `μ_j`-mass of the `u`-image of
`[ξ̄ c_j + (-c_* z_k - ρ) c_j^{1/3}, ξ̄ c_j + (-c_* z_k + ρ) c_j^{1/3}]` tends to `1 / K_k`. -/
theorem vague_clark_t_cluster_mass {α : ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hν : IsVagueLimit atTop μ (clarkMeasure α)) {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) :
    Tendsto (fun j => (μ j (Icc (uAiry (c j) (levelTime (-cStar * clarkNode α k + ρ) (c j)))
        (uAiry (c j) (levelTime (-cStar * clarkNode α k - ρ) (c j))))).toReal) atTop
      (𝓝 (clarkKernel α k)⁻¹) := by
  have hcs := cStar_pos
  set r := ρ / cStar with hr_def
  have hr0 : 0 < r := div_pos hρ hcs
  have hrsep : ∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k| := fun m hm hne => by
    rw [hr_def, div_lt_iff₀ hcs, mul_comm]
    exact hsep m hm hne
  obtain ⟨r₂, hrr₂, hsepr₂⟩ := exists_sep_between hk hrsep
  set r₁ := r / 2 with hr₁_def
  have hr₁0 : 0 < r₁ := half_pos hr0
  have hr₁r : r₁ < r := half_lt_self hr0
  set r₂' := (r + r₂) / 2 with hr₂'_def
  have hrr₂' : r < r₂' := by linarith only [hrr₂, hr₂'_def]
  have hr₂'sep : ∀ m : ℕ, 1 ≤ m → m ≠ k → r₂' < |clarkNode α m - clarkNode α k| := fun m hm hne =>
    lt_of_lt_of_le (by linarith only [hrr₂, hr₂'_def]) (hsepr₂ m hm hne)
  have hlo := vague_clark_node_mass hν hk hr₁0 (fun m hm hne => hr₁r.trans (hrsep m hm hne))
  have hhi := vague_clark_node_mass hν hk (hr0.trans hrr₂') hr₂'sep
  have hlim_hi : Tendsto (fun j => uAiry (c j) (levelTime (-cStar * clarkNode α k + ρ) (c j)))
      atTop (𝓝 (clarkNode α k - r)) := by
    have h := (tendsto_uAiry_levelTime (-cStar * clarkNode α k + ρ)).comp hc
    have e : -(-cStar * clarkNode α k + ρ) / cStar = clarkNode α k - r := by
      rw [hr_def]; field_simp [hcs.ne']; ring
    rwa [e] at h
  have hlim_lo : Tendsto (fun j => uAiry (c j) (levelTime (-cStar * clarkNode α k - ρ) (c j)))
      atTop (𝓝 (clarkNode α k + r)) := by
    have h := (tendsto_uAiry_levelTime (-cStar * clarkNode α k - ρ)).comp hc
    have e : -(-cStar * clarkNode α k - ρ) / cStar = clarkNode α k + r := by
      rw [hr_def]; field_simp [hcs.ne']; ring
    rwa [e] at h
  have hev_in : ∀ᶠ j in atTop,
      Icc (clarkNode α k - r₁) (clarkNode α k + r₁) ⊆
        Icc (uAiry (c j) (levelTime (-cStar * clarkNode α k + ρ) (c j)))
          (uAiry (c j) (levelTime (-cStar * clarkNode α k - ρ) (c j))) := by
    filter_upwards [hlim_hi.eventually (gt_mem_nhds (show clarkNode α k - r < clarkNode α k - r₁ by
        linarith only [hr₁r])),
      hlim_lo.eventually (lt_mem_nhds (show clarkNode α k + r₁ < clarkNode α k + r by
        linarith only [hr₁r]))] with j h1 h2
    exact Icc_subset_Icc h1.le h2.le
  have hev_out : ∀ᶠ j in atTop,
      Icc (uAiry (c j) (levelTime (-cStar * clarkNode α k + ρ) (c j)))
          (uAiry (c j) (levelTime (-cStar * clarkNode α k - ρ) (c j))) ⊆
        Icc (clarkNode α k - r₂') (clarkNode α k + r₂') := by
    filter_upwards [hlim_hi.eventually (lt_mem_nhds (show clarkNode α k - r₂' < clarkNode α k - r by
        linarith only [hrr₂'])),
      hlim_lo.eventually (gt_mem_nhds (show clarkNode α k + r < clarkNode α k + r₂' by
        linarith only [hrr₂']))] with j h1 h2
    exact Icc_subset_Icc h1.le h2.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev_in, hev_out] with j hin hout
    have hfin : μ j (Icc (uAiry (c j) (levelTime (-cStar * clarkNode α k + ρ) (c j)))
        (uAiry (c j) (levelTime (-cStar * clarkNode α k - ρ) (c j)))) ≠ ∞ :=
      ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono hout)
    exact ENNReal.toReal_mono hfin (measure_mono hin)
  · filter_upwards [hev_out] with j hout
    exact ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono hout)

/-- **No mass off the Clark levels in physical `t`-units (`gt:2.4`(b))**: for every compact
`K ⊂ ℝ` (in scaled level `(t - ξ̄ c_j)/c_j^{1/3}`) and `ρ > 0`, the `μ_j`-mass of the `u`-image
of `{t > 0 | (t - ξ̄ c_j)/c_j^{1/3} ∈ K ∧ ∀ k ≥ 1, ρ ≤ |(t - ξ̄ c_j)/c_j^{1/3} - (-c_* z_k)|}`
tends to `0`. -/
theorem vague_clark_t_off_nodes {α : ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hν : IsVagueLimit atTop μ (clarkMeasure α)) {K : Set ℝ} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun j => (μ j (uAiry (c j) '' {t : ℝ | 0 < t ∧
        (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
        ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
          (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0) := by
  have hcs := cStar_pos
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' : ℝ := |R| + 1 with hR'
  have hR'pos : 0 < R' := by positivity
  set Ku : Set ℝ := Icc (-(R' / cStar + 1)) (R' / cStar + 1) with hKu
  set r : ℝ := ρ / (2 * cStar) with hr
  have hr0 : 0 < r := by positivity
  have hlim_u := vague_clark_off_nodes hν (isCompact_Icc : IsCompact Ku) hr0
  have hbound : ∀ᶠ j in atTop,
      uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
          ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
            (-cStar * clarkNode α k)|} ⊆
        Ku ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|} := by
    have hhi := (tendsto_uAiry_levelTime R').comp hc
    have hlo := (tendsto_uAiry_levelTime (-R')).comp hc
    have heps : Tendsto (fun j => epsAiry (c j) * (R' / cStar + 1) ^ 2 / (3 * betaTip ^ 2))
        atTop (𝓝 0) := by
      have h := ((tendsto_epsAiry hc).mul_const ((R' / cStar + 1) ^ 2)).div_const (3 * betaTip ^ 2)
      simpa using h
    have he1 : ∀ᶠ j in atTop, -(R' / cStar + 1) < uAiry (c j) (levelTime R' (c j)) :=
      hhi.eventually (lt_mem_nhds (by
        have e : -R' / cStar = -(R' / cStar) := by ring
        linarith only [e]))
    have he2 : ∀ᶠ j in atTop, uAiry (c j) (levelTime (-R') (c j)) < R' / cStar + 1 :=
      hlo.eventually (gt_mem_nhds (by
        have e : -(-R') / cStar = R' / cStar := by ring
        linarith only [e]))
    have he3 : ∀ᶠ j in atTop, epsAiry (c j) * (R' / cStar + 1) ^ 2 / (3 * betaTip ^ 2) < ρ / 2 :=
      heps.eventually (gt_mem_nhds (half_pos hρ))
    filter_upwards [he1, he2, he3, hc.eventually_gt_atTop 0] with j h1 h2 h3 hc0
    rintro u ⟨t, ⟨ht0, htK, htoff⟩, rfl⟩
    have hA := hR htK
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hA
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have hAabs : |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)| ≤ R' :=
      hA.trans (by linarith only [le_abs_self R])
    have htlo : levelTime (-R') (c j) ≤ t := by
      have h := (abs_le.1 hAabs).1
      rw [le_div_iff₀ hp] at h
      unfold levelTime; linarith only [h]
    have hthi : t ≤ levelTime R' (c j) := by
      have h := (abs_le.1 hAabs).2
      rw [div_le_iff₀ hp] at h
      unfold levelTime; linarith only [h]
    have huKu : uAiry (c j) t ∈ Ku :=
      ⟨h1.le.trans (uAiry_antitone hc0 hthi), (uAiry_antitone hc0 htlo).trans h2.le⟩
    refine ⟨huKu, fun k hk => ?_⟩
    have hpos := position_identity hc0 ht0.le
    have hid : (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) =
        -cStar * uAiry (c j) t + epsAiry (c j) * uAiry (c j) t ^ 2 / (3 * betaTip ^ 2) := by
      rw [hpos, mul_div_cancel_left₀ _ hp.ne']
    have huabs : |uAiry (c j) t| ≤ R' / cStar + 1 := abs_le.2 huKu
    have husq : uAiry (c j) t ^ 2 ≤ (R' / cStar + 1) ^ 2 := by
      rw [← sq_abs (uAiry (c j) t)]
      exact pow_le_pow_left₀ (abs_nonneg _) huabs 2
    have hrem : epsAiry (c j) * uAiry (c j) t ^ 2 / (3 * betaTip ^ 2) ≤
        epsAiry (c j) * (R' / cStar + 1) ^ 2 / (3 * betaTip ^ 2) := by
      have hb : 0 < 3 * betaTip ^ 2 := by have := betaTip_pos; positivity
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left husq (epsAiry_pos hc0).le) hb.le
    have hrem_nn : 0 ≤ epsAiry (c j) * uAiry (c j) t ^ 2 / (3 * betaTip ^ 2) := by
      have := epsAiry_pos hc0; have := betaTip_pos; positivity
    have htk := htoff k hk
    rw [hid] at htk
    have htri : |-cStar * uAiry (c j) t + epsAiry (c j) * uAiry (c j) t ^ 2 / (3 * betaTip ^ 2) -
        (-cStar * clarkNode α k)| ≤
        cStar * |uAiry (c j) t - clarkNode α k| +
          epsAiry (c j) * uAiry (c j) t ^ 2 / (3 * betaTip ^ 2) := by
      have e : -cStar * uAiry (c j) t + epsAiry (c j) * uAiry (c j) t ^ 2 / (3 * betaTip ^ 2) -
          (-cStar * clarkNode α k) =
          -(cStar * (uAiry (c j) t - clarkNode α k)) +
            epsAiry (c j) * uAiry (c j) t ^ 2 / (3 * betaTip ^ 2) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos hcs, abs_of_nonneg hrem_nn]
    have hcs_r : cStar * r = ρ / 2 := by rw [hr]; field_simp [hcs.ne']
    have hge : cStar * r ≤ cStar * |uAiry (c j) t - clarkNode α k| := by
      linarith only [htk, htri, hrem, h3, hcs_r]
    exact le_of_mul_le_mul_left hge hcs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_u
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hbound] with j hj
  have hfin : μ j (Ku ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|}) ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top (μ := μ j)).ne
      (measure_mono Set.inter_subset_left)
  exact ENNReal.toReal_mono hfin (measure_mono hj)

/-! ### Terminal-level upper bound directly from vague convergence (`gt:2.4`(b)) -/

/-- **Terminal-level upper bound from vague convergence (`virasoro_two_level.tex`, `gt:2.4`(b))**:
if `μ_j → clarkMeasure α` vaguely (`α = α(-A_1/c_*)`), `μ_j` vanishes on `(u(τ_j), u(t_{1,j}))`,
and `u(t_{1,j}) → z_1(α)`, then `τ_j ≤ ξ̄ c_j + (A_2^*(A_1) + ε) c_j^{1/3}` eventually for every
`ε > 0`.  (Matches the paper's proof word for word: otherwise `μ_j` vanishes on a neighbourhood of
`z_2(α)` along a subsequence, contradicting `μ_α({z_2}) = 1/K_2 > 0`.) -/
theorem vague_clark_tau_upper {A₁ : ℝ} (hA₁ : A₁ < Aopt) {c t₁ τ : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {μ : ℕ → Measure ℝ}
    (hν : IsVagueLimit atTop μ (clarkMeasure (clarkAngle (-A₁ / cStar))))
    (hgap : ∀ᶠ j in atTop, μ j (Ioo (uAiry (c j) (τ j)) (uAiry (c j) (t₁ j))) = 0)
    (ht₁ : Tendsto (fun j => uAiry (c j) (t₁ j)) atTop (𝓝 (clarkNode (clarkAngle (-A₁ / cStar)) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, τ j ≤ levelTime (A2star A₁ + ε) (c j) := by
  set α := clarkAngle (-A₁ / cStar) with hα
  have hcs := cStar_pos
  have hz12 : clarkNode α 2 < clarkNode α 1 := clarkNode_lt_of_lt le_rfl (by norm_num) α
  have hz23 : clarkNode α 3 < clarkNode α 2 := clarkNode_lt_of_lt (by norm_num) (by norm_num) α
  obtain ⟨d, hd0, hdsep⟩ := exists_clarkNode_sep α (k := 2) (by norm_num)
  set δ : ℝ := min (ε / (3 * cStar)) (min d ((clarkNode α 1 - clarkNode α 2) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min hd0 (by linarith only [hz12]))
  have hδ_e : δ ≤ ε / (3 * cStar) := min_le_left _ _
  have hδ_d : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_z : δ ≤ (clarkNode α 1 - clarkNode α 2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  by_contra hcon
  have hfreq : ∃ᶠ j in atTop, levelTime (A2star A₁ + ε) (c j) < τ j :=
    (Filter.not_eventually.1 hcon).mono fun j h => not_le.1 h
  have hlim_u : Tendsto (fun j => uAiry (c j) (levelTime (A2star A₁ + ε) (c j))) atTop
      (𝓝 (clarkNode α 2 - ε / cStar)) := by
    have h := (tendsto_uAiry_levelTime (A2star A₁ + ε)).comp hc
    have hA2 : A2star A₁ = -(cStar * clarkNode α 2) := A2star_eq_neg_cStar_mul hA₁
    have e : -(A2star A₁ + ε) / cStar = clarkNode α 2 - ε / cStar := by
      rw [hA2]; field_simp [hcs.ne']; ring
    rwa [e] at h
  have he1 : ∀ᶠ j in atTop,
      uAiry (c j) (levelTime (A2star A₁ + ε) (c j)) < clarkNode α 2 - δ := by
    refine hlim_u.eventually (gt_mem_nhds ?_)
    have h1 : ε / (3 * cStar) < ε / cStar := by
      rw [div_lt_div_iff₀ (by positivity) hcs]; nlinarith only [hε, hcs]
    linarith only [hδ_e, h1]
  have he2 : ∀ᶠ j in atTop, clarkNode α 2 + δ < uAiry (c j) (t₁ j) :=
    ht₁.eventually (lt_mem_nhds (by linarith only [hδ_z, hz12]))
  have hbump := hν (nodeBump (clarkNode α 2) δ) (continuous_nodeBump _ _)
    (hasCompactSupport_nodeBump hδ0 _)
  rw [integral_nodeBump_clark (by norm_num) hδ0
    (fun m hm hne => hδ_d.trans (hdsep m hm hne))] at hbump
  have hpos_int : ∀ᶠ j in atTop, 0 < ∫ u, nodeBump (clarkNode α 2) δ u ∂(μ j) :=
    hbump.eventually (lt_mem_nhds (inv_pos.2 (clarkKernel_pos α 2)))
  obtain ⟨j, hτgt, hjgap, hj1, hj2, hc0, hpos⟩ :=
    (hfreq.and_eventually (hgap.and (he1.and (he2.and ((hc.eventually_gt_atTop 0).and hpos_int))))).exists
  have hsub : Ioo (clarkNode α 2 - δ) (clarkNode α 2 + δ) ⊆
      Ioo (uAiry (c j) (τ j)) (uAiry (c j) (t₁ j)) := fun u hu =>
    ⟨lt_of_le_of_lt (uAiry_antitone hc0 hτgt.le) (lt_trans hj1 hu.1), lt_trans hu.2 hj2⟩
  have hnull : μ j (Ioo (clarkNode α 2 - δ) (clarkNode α 2 + δ)) = 0 :=
    measure_mono_null hsub hjgap
  have hae : ∀ᵐ u ∂(μ j), nodeBump (clarkNode α 2) δ u = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu
    refine nodeBump_eq_zero hδ0 ?_
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    exact hu ⟨by linarith only [hlt.1], by linarith only [hlt.2]⟩
  have hzero : ∫ u, nodeBump (clarkNode α 2) δ u ∂(μ j) = 0 := by
    rw [integral_congr_ae hae, integral_zero]
  linarith only [hpos, hzero]

/-- Combining `τ_lower` and `τ_upper` into `Tendsto (fun j => (τ j - ξ̄ c_j) / c_j^{1/3}) atTop (𝓝 A)`. -/
lemma tendsto_scaled_level_of_bounds {c τ : ℕ → ℝ} {A : ℝ} (hc : Tendsto c atTop atTop)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A - ε) (c j) ≤ τ j)
    (hhi : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, τ j ≤ levelTime (A + ε) (c j)) :
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlo (ε / 2) (half_pos hε), hhi (ε / 2) (half_pos hε),
    hc.eventually_gt_atTop 0] with j h1 h2 hc0
  have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  unfold levelTime at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1' : (A - ε / 2) * (c j) ^ ((1 : ℝ) / 3) ≤ τ j - xiBar * c j := by linarith only [h1]
    have h1'' : A - ε / 2 ≤ (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) :=
      (le_div_iff₀ hp).2 h1'
    linarith only [h1'', hε]
  · have h2' : τ j - xiBar * c j ≤ (A + ε / 2) * (c j) ^ ((1 : ℝ) / 3) := by linarith only [h2]
    have h2'' : (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ≤ A + ε / 2 :=
      (div_le_iff₀ hp).2 h2'
    linarith only [h2'', hε]

/-! ### Guard checks -/

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.vague_clark_node_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vague_clark_node_mass

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.vague_clark_node_mass_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vague_clark_node_mass_open

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.vague_clark_off_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vague_clark_off_nodes

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.vague_clark_t_cluster_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vague_clark_t_cluster_mass

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.vague_clark_t_off_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vague_clark_t_off_nodes

/-- info: 'FormalResearch.ModularBootstrap.TwoLevel.vague_clark_tau_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vague_clark_tau_upper

end FormalResearch.ModularBootstrap.TwoLevel
