module

public import FormalResearch.ModularBootstrap.Duality.Primal.ClusterZerosAndBounds
public import FormalResearch.ModularBootstrap.Duality.Primal.NodeBridge

/-!
# Common exact clusters at prescribed Hermite–Biehler levels (`dsl:hb-clusters`)

Formalizes `Theorem E'-HB` (`dsl:hb-clusters`, parts (a) and (b)) in `dual_spectrum_limit.tex` for
any `FixedWeightProblem`, arbitrary Hermite–Biehler limit datum `H : HermiteBiehlerData` (including
both `HermiteBiehlerData.airy` and general `(P, Q)` via `HermiteBiehlerData.ofQNeZero`), and any
compact window `[a, b]` isolating the first `K` nodes `z_0 > z_1 > … > z_{K-1}`.

Main results:
* `hb_clusters`: existence of measure-independent support points `tStar k n`, simple/double
  multiplicity at every weak extremal, convergence `uAiry (c n) (tStar k n) → z k`, uniform
  normalised weight convergence to `ω k`, uniform `dsl:hb-raw` asymptotic for attaining measures,
  and `dsl:hb-raw` at prescribed sites for near-optimal measures;
* `hb_clusters_inactive`: part (b) inactivity of additional compact sets `E_n` whose Airy images lie
  in a fixed compact subset of `{u > H.tm : (normProfile H.G u).re > 0}`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FixedWeight

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple

/-! ### 1. Setup data, cluster measure, and continuous bump helpers -/

/-- Window data for `dsl:hb-clusters` around a fixed `HermiteBiehlerData` datum `H`:
ordered real nodes `z 0 > z 1 > … > z (K-1)` inside `(a, b)`, exhausting all zeros of
`normProfile H.G` in `{w : ℂ | w.re ∈ [a, b]}` with analytic orders `1` on `H.S` and `2`
elsewhere, and positive limiting weights `ω k`. -/
structure HbClusterData (H : HermiteBiehlerData) where
  K : ℕ
  hK : 1 ≤ K
  z : Fin K → ℝ
  hz_anti : StrictAnti z
  hz_zero : ∀ k : Fin K, H.G (z k : ℂ) = 0
  a : ℝ
  b : ℝ
  ha : a < z ⟨K - 1, by omega⟩
  hb : z ⟨0, by omega⟩ < b
  hzero_win : ∀ w : ℂ, w.re ∈ Icc a b →
    (normProfile H.G w = 0 ↔ ∃ k : Fin K, w = (z k : ℂ))
  hord : ∀ k : Fin K,
    analyticOrderNatAt (normProfile H.G) (z k : ℂ) = if z k ∈ H.S then 1 else 2
  hS_sub : ∀ i ∈ H.S, ∃ k : Fin K, i = z k
  hS_top : ∀ k : Fin K, z k ∈ H.S ↔ H.tm ≤ z k
  ω : Fin K → ℝ
  hω_pos : ∀ k : Fin K, 0 < ω k

/-- The prescribed discrete support set `F_n = {s_{i,n} : i ∈ H.S \ {H.tm}}`. -/
def hbPrescribedSet {H : HermiteBiehlerData} (s : HbNodes H → ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Set.range fun i : HbNodes H => s i n

private instance (H : HermiteBiehlerData) : Finite (HbNodes H) :=
  Finite.of_injective (fun i : HbNodes H => (⟨i.1, i.2.1⟩ : H.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

lemma isCompact_hbPrescribedSet {H : HermiteBiehlerData} (s : HbNodes H → ℕ → ℝ) (n : ℕ) :
    IsCompact (hbPrescribedSet s n) :=
  Set.Finite.isCompact (Set.finite_range _)

lemma hbPrescribedSet_subset_Ioi {H : HermiteBiehlerData} {s : HbNodes H → ℕ → ℝ}
    (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n) :
    ∀ᶠ n in atTop, hbPrescribedSet s n ⊆ Ioi 0 := by
  have hall : ∀ᶠ n in atTop, ∀ i : HbNodes H, 0 < s i n :=
    eventually_all.2 hs_pos
  filter_upwards [hall] with n hn t ⟨i, hi⟩
  exact hi ▸ hn i

/-- Limiting atomic measure on the cluster window `[a, b]`. -/
noncomputable def hbClusterMeasure {H : HermiteBiehlerData} (CD : HbClusterData H) :
    Measure ℝ :=
  ∑ k : Fin CD.K, ENNReal.ofReal (CD.ω k) • Measure.dirac (CD.z k)

lemma exists_bump_near {x₀ r : ℝ} (hr : 0 < r) :
    ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧
      (∀ u ∈ Icc (x₀ - r / 2) (x₀ + r / 2), f u = 1) ∧
      (∀ u ∉ Ioo (x₀ - r) (x₀ + r), f u = 0) ∧
      tsupport f ⊆ Icc (x₀ - r) (x₀ + r) := by
  have hK : IsCompact (Icc (x₀ - r / 2) (x₀ + r / 2)) := isCompact_Icc
  have hU : IsOpen (Ioo (x₀ - r) (x₀ + r)) := isOpen_Ioo
  have hKU : Icc (x₀ - r / 2) (x₀ + r / 2) ⊆ Ioo (x₀ - r) (x₀ + r) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨f, hfK, hfU, -, hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU)
  have hsupp : Function.support f ⊆ Icc (x₀ - r) (x₀ + r) := fun u hu => by
    by_contra hn
    have hnot : u ∉ Ioo (x₀ - r) (x₀ + r) := fun h => hn (Ioo_subset_Icc_self h)
    exact hu (hfU hnot)
  have htsupp : tsupport f ⊆ Icc (x₀ - r) (x₀ + r) :=
    closure_minimal hsupp isClosed_Icc
  exact ⟨f, f.continuous, isCompact_Icc.of_isClosed_subset isClosed_closure htsupp,
    hf01, hfK, hfU, htsupp⟩

/-! ### 2. Weak-extremal definition, `psiTilde` sign dictionary, and `bl:norm` -/

/-- A normalised weak extremal of `theorem_primal` at charge `c` on `F ∪ [B, ∞)`. -/
def IsWeakExtremal (prob : FixedWeightProblem) (c : ℝ) (F : Set ℝ) (B : ℝ) (gs : ℝ → ℝ) : Prop :=
  TestClass prob (c / 12) gs ∧ prob.cardyNorm (c / 12) gs = 1 ∧
    prob.gVac (c / 12) gs = 0 ∧ ∀ t ∈ F ∪ Ici B, 0 ≤ gs t

lemma virasoroAC_sq_eventually_ge {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, R ≤ virasoroAC (c n) ^ 2 := by
  have h1 : Tendsto (fun n => virasoroAC (c n) ^ 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (mul_pos two_pos (pow_pos virasoroBV_pos 2))).comp hc |>.congr'
      (by filter_upwards [hc.eventually_ge_atTop 0] with n hn
          dsimp only [Function.comp_apply]; rw [virasoroAC_sq (c n) hn])
  exact h1.eventually_ge_atTop R

lemma chartAC_sq_eventually_ge {r1 : ℝ} (hr1 : 0 < r1) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, R ≤ chartAC r1 (c n) ^ 2 := by
  have h1 : Tendsto (fun n => chartAC r1 (c n) ^ 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (mul_pos two_pos (pow_pos (chartBV_pos hr1) 2))).comp hc |>.congr'
      (by filter_upwards [hc.eventually_ge_atTop 0] with n hn
          dsimp only [Function.comp_apply]; rw [chartAC_sq r1 (c n) hn])
  exact h1.eventually_ge_atTop R

/-! ### 3. Hurwitz disc isolation on a window for any HB cluster setup -/

lemma exists_window_radius {H : HermiteBiehlerData} (CD : HbClusterData H) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ k : Fin CD.K, CD.a < CD.z k - 2 * r₀ ∧ CD.z k + 2 * r₀ < CD.b) ∧
      (∀ j k : Fin CD.K, j ≠ k → 4 * r₀ ≤ |CD.z j - CD.z k|) ∧
      (∀ k : Fin CD.K, CD.z k ≠ H.tm → 2 * r₀ ≤ |CD.z k - H.tm|) := by
  have hK1 : CD.K - 1 < CD.K := Nat.sub_lt CD.hK zero_lt_one
  have hK0 : 0 < CD.K := CD.hK
  let margin : ℝ := min (CD.z ⟨CD.K - 1, hK1⟩ - CD.a) (CD.b - CD.z ⟨0, hK0⟩) / 4
  have hmargin : 0 < margin := by
    have := CD.ha; have := CD.hb; positivity
  let sepSet : Finset ℝ :=
    (Finset.univ.product Finset.univ |>.filter (fun p : Fin CD.K × Fin CD.K => p.1 ≠ p.2)).image
      (fun p => |CD.z p.1 - CD.z p.2| / 5)
  let tmSet : Finset ℝ :=
    (Finset.univ.filter (fun k : Fin CD.K => CD.z k ≠ H.tm)).image (fun k => |CD.z k - H.tm| / 3)
  let allR : Finset ℝ := insert margin (sepSet ∪ tmSet)
  have hpos_all : ∀ x ∈ allR, 0 < x := by
    intro x hx
    simp only [allR, Finset.mem_insert, Finset.mem_union, sepSet, tmSet, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨⟨j, k⟩, hjk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact hmargin
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (CD.hz_anti.injective.ne hjk.2))) (by norm_num)
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hk)) (by norm_num)
  have hne : allR.Nonempty := ⟨margin, Finset.mem_insert_self _ _⟩
  refine ⟨allR.min' hne, hpos_all _ (allR.min'_mem hne), ?_, ?_, ?_⟩
  · intro k
    have hm : allR.min' hne ≤ margin := allR.min'_le _ (Finset.mem_insert_self _ _)
    have hk_lo : CD.z ⟨CD.K - 1, hK1⟩ ≤ CD.z k := by
      rcases eq_or_lt_of_le (show (k : ℕ) ≤ CD.K - 1 by omega) with h | h
      · exact (congrArg CD.z (Fin.ext h.symm)).le
      · exact (CD.hz_anti h).le
    have hk_hi : CD.z k ≤ CD.z ⟨0, hK0⟩ := by
      rcases eq_or_lt_of_le (Nat.zero_le (k : ℕ)) with h | h
      · exact (congrArg CD.z (Fin.ext h.symm)).le
      · exact (CD.hz_anti h).le
    have hm1 : 2 * margin < CD.z ⟨CD.K - 1, hK1⟩ - CD.a := by
      have hml := min_le_left (CD.z ⟨CD.K - 1, hK1⟩ - CD.a) (CD.b - CD.z ⟨0, hK0⟩)
      have := CD.ha
      dsimp [margin]; linarith
    have hm2 : 2 * margin < CD.b - CD.z ⟨0, hK0⟩ := by
      have hmr := min_le_right (CD.z ⟨CD.K - 1, hK1⟩ - CD.a) (CD.b - CD.z ⟨0, hK0⟩)
      have := CD.hb
      dsimp [margin]; linarith
    constructor <;> linarith [hpos_all _ (allR.min'_mem hne)]
  · intro j k hjk
    have hle : allR.min' hne ≤ |CD.z j - CD.z k| / 5 := by
      refine allR.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
      simp only [sepSet, Finset.mem_image, Finset.mem_filter]
      exact ⟨(j, k), ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hjk⟩, rfl⟩
    linarith [hpos_all _ (allR.min'_mem hne)]
  · intro k hk
    have hle : allR.min' hne ≤ |CD.z k - H.tm| / 3 := by
      refine allR.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
      simp only [tmSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨k, hk, rfl⟩
    linarith [hpos_all _ (allR.min'_mem hne)]

lemma unique_double_zero_of_zeroCount_two {f : ℂ → ℂ} {c₀ u₀ : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c₀ R))
    (hne : ∀ z ∈ sphere c₀ r, f z ≠ 0) (hzc : zeroCount f c₀ r = 2)
    (hu₀ : u₀ ∈ ball c₀ r) (hord2 : 2 ≤ analyticOrderNatAt f u₀) :
    analyticOrderNatAt f u₀ = 2 ∧ ∀ z ∈ ball c₀ r, f z = 0 → z = u₀ := by
  obtain ⟨hw, hfw⟩ := exists_nonzero_of_sphere hr hrR hne
  have hfin := support_orderNat_finite hf hw hfw hrR
  have hsum : zeroCount f c₀ r = ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z := by
    unfold zeroCount
    rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hu_mem : u₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hu₀, show analyticOrderNatAt f u₀ ≠ 0 by omega⟩
  have hle2 : analyticOrderNatAt f u₀ ≤ zeroCount f c₀ r := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun z => analyticOrderNatAt f z) (fun _ _ => Nat.zero_le _) hu_mem
  have hord_eq : analyticOrderNatAt f u₀ = 2 := by omega
  refine ⟨hord_eq, fun z hz hfz => ?_⟩
  by_contra hzu
  have hz_pos : 0 < analyticOrderNatAt f z :=
    Nat.pos_of_ne_zero ((orderNat_ne_zero_iff hf hw hfw (ball_subset_ball hrR.le hz)).mpr hfz)
  have hz_mem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz, hz_pos.ne'⟩
  have hsub : ({u₀, z} : Finset ℂ) ⊆ hfin.toFinset := by
    intro w hw'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl <;> assumption
  have hsum2 : analyticOrderNatAt f u₀ + analyticOrderNatAt f z ≤ zeroCount f c₀ r := by
    rw [hsum, ← Finset.sum_pair (Ne.symm hzu)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  omega

lemma exists_atom_in_set {ν : Measure ℝ} {S Z : Set ℝ}
    (hZ : Z.Finite) (hνS : 0 < ν S) (hnull : ν (S \ Z) = 0) :
    ∃ t ∈ S ∩ Z, 0 < ν {t} := by
  have hsub : S ⊆ (S \ Z) ∪ (S ∩ Z) := fun t ht => by
    by_cases htZ : t ∈ Z <;> [exact Or.inr ⟨ht, htZ⟩; exact Or.inl ⟨ht, htZ⟩]
  have hpos_int : 0 < ν (S ∩ Z) := by
    have h1 := measure_mono hsub (μ := ν) |>.trans (measure_union_le (S \ Z) (S ∩ Z))
    rw [hnull, zero_add] at h1
    exact lt_of_lt_of_le hνS h1
  have hfin_int : (S ∩ Z).Finite := hZ.subset Set.inter_subset_right
  have hbi : S ∩ Z = ⋃ t ∈ hfin_int.toFinset, ({t} : Set ℝ) := by
    ext t; simp [hfin_int.mem_toFinset]
  have hle : ν (S ∩ Z) ≤ ∑ t ∈ hfin_int.toFinset, ν {t} := by
    conv_lhs => rw [hbi]
    exact measure_biUnion_finset_le _ _
  have hsum_pos : 0 < ∑ t ∈ hfin_int.toFinset, ν {t} := lt_of_lt_of_le hpos_int hle
  by_contra hcon
  push Not at hcon
  have hsum0 : ∑ t ∈ hfin_int.toFinset, ν {t} = 0 :=
    Finset.sum_eq_zero fun t ht => le_antisymm (hcon t (hfin_int.mem_toFinset.mp ht)) (zero_le)
  exact hsum_pos.ne' hsum0

lemma setIntegral_Ioi_of_singleton {ν : Measure ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioi (0 : ℝ))
    (F : ℝ → ℝ) (hnull : ν ((Ioi (0 : ℝ) ∩ {t | F t ≠ 0}) \ {t₀}) = 0) :
    ∫ t in Ioi (0 : ℝ), F t ∂ν = (ν {t₀}).toReal * F t₀ := by
  have hae0 : ∀ᵐ t ∂ν, t ∉ ((Ioi (0 : ℝ) ∩ {t | F t ≠ 0}) \ {t₀}) :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  have hae : ∀ᵐ t ∂(ν.restrict (Ioi (0 : ℝ))), t ∉ ({t₀} : Set ℝ) → F t = 0 := by
    have h1 := ae_restrict_of_ae (μ := ν) (s := Ioi (0 : ℝ)) hae0
    have h2 := ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := (0 : ℝ)))
    filter_upwards [h1, h2] with t ht1 ht2 ht0
    by_contra hFt
    exact ht1 ⟨⟨ht2, hFt⟩, ht0⟩
  have hrest : (ν.restrict (Ioi (0 : ℝ))).restrict {t₀} = ν {t₀} • Measure.dirac t₀ := by
    rw [Measure.restrict_restrict (measurableSet_singleton t₀), singleton_inter_of_mem ht₀,
      Measure.restrict_singleton]
  have h_ae_ind : F =ᵐ[ν.restrict (Ioi (0 : ℝ))] ({t₀} : Set ℝ).indicator F := by
    filter_upwards [hae] with t ht
    by_cases h : t ∈ ({t₀} : Set ℝ)
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h, ht h]
  rw [integral_congr_ae h_ae_ind, integral_indicator (measurableSet_singleton t₀), hrest,
    integral_smul_measure, integral_dirac, smul_eq_mul]

/-! ### 4. Hurwitz disc isolation on a window for any weak-extremal sequence -/

/-- Equivalence of `uAiry` and `chartUT` limits on bounded windows. -/
lemma chartUT_tendsto_of_uAiry {c t : ℕ → ℝ} {z : ℝ} (hc : Tendsto c atTop atTop)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hu : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z)) :
    Tendsto (fun n => chartUT (c n) (t n)) atTop (𝓝 z) := by
  obtain ⟨C, c0, _, _, hC⟩ := chartUT_sub_uAiry_err (show 0 ≤ |z| + 1 by positivity)
  have hbu := hu.eventually (Metric.ball_mem_nhds z zero_lt_one)
  have hev : ∀ᶠ n in atTop, |uAiry (c n) (t n) - chartUT (c n) (t n)| ≤ C * (c n) ^ (-(2 / 3 : ℝ)) := by
    filter_upwards [hc.eventually_ge_atTop c0, ht, hbu] with n hcn htn hb
    rw [Real.dist_eq, abs_lt] at hb
    have huM : |uAiry (c n) (t n)| ≤ |z| + 1 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le z, le_abs_self z]
    exact (hC hcn htn huM).2.2
  have h0 : Tendsto (fun n => C * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul C
  have hsub : Tendsto (fun n => uAiry (c n) (t n) - chartUT (c n) (t n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0
      (hev.mono fun _ h => by linarith [(abs_le.mp h).1])
      (hev.mono fun _ h => by linarith [(abs_le.mp h).2])
  simpa using hu.sub hsub

lemma uAiry_antitoneOn {c : ℝ} (hc : 0 < c) :
    AntitoneOn (uAiry c) (Ici (0 : ℝ)) := by
  intro t1 ht1 t2 ht2 hle
  unfold uAiry
  have h1 : 0 ≤ 3 * t1 / c := div_nonneg (mul_nonneg (by norm_num) ht1) hc.le
  have h2 : 3 * t1 / c ≤ 3 * t2 / c := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hc.le
  have hsq : Real.sqrt (3 * t1 / c) ≤ Real.sqrt (3 * t2 / c) := Real.sqrt_le_sqrt h2
  have hc23 : 0 ≤ betaTip * c ^ ((2 : ℝ) / 3) := mul_nonneg betaTip_pos.le (Real.rpow_nonneg hc.le _)
  nlinarith

lemma uAiry_sub_shift_tendsto {c B η : ℕ → ℝ} {tm : ℝ}
    (hc : Tendsto c atTop atTop)
    (hB : Tendsto (fun n => uAiry (c n) (B n)) atTop (𝓝 tm))
    (_hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) :
    Tendsto (fun n => uAiry (c n) (B n - η n)) atTop (𝓝 tm) ∧
      ∀ᶠ n in atTop, 0 < B n - η n := by
  let xB : ℕ → ℝ := fun n => Real.sqrt (3 * B n / c n)
  have hB_pos := eventually_pos_of_uAiry_tendsto hc hB
  have hxB_tend : Tendsto xB atTop (𝓝 xiStar) := by
    have heq : ∀ᶠ n in atTop, xB n = xiStar - uAiry (c n) (B n) * ((betaTip)⁻¹ * (c n) ^ (-(2 / 3 : ℝ))) := by
      filter_upwards [hc.eventually_gt_atTop 0] with n hcn
      have hp : (c n) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hcn _).ne'
      dsimp [xB]; unfold uAiry
      rw [Real.rpow_neg hcn.le]; field_simp [betaTip_pos.ne', hp]; ring
    have h0 : Tendsto (fun n => xiStar - uAiry (c n) (B n) * ((betaTip)⁻¹ * (c n) ^ (-(2 / 3 : ℝ))))
        atTop (𝓝 xiStar) := by
      have h23 : Tendsto (fun n => (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
      simpa using tendsto_const_nhds.sub (hB.mul (h23.const_mul betaTip⁻¹))
    exact h0.congr' (heq.mono fun _ h => h.symm)
  have hxB_sq : Tendsto (fun n => 3 * B n / c n) atTop (𝓝 (xiStar ^ 2)) := by
    refine (hxB_tend.pow 2).congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0, hB_pos] with n hcn hBn
    dsimp [xB]; exact Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hBn.le) hcn.le)
  have hshift_tend : Tendsto (fun n => 3 * (B n - η n) / c n) atTop (𝓝 (xiStar ^ 2)) := by
    have heq : ∀ᶠ n in atTop, 3 * (B n - η n) / c n =
        3 * B n / c n - 3 * (η n / (c n) ^ ((1 : ℝ) / 3)) * (c n) ^ (-(2 / 3 : ℝ)) := by
      filter_upwards [hc.eventually_gt_atTop 0] with n hcn
      have hp13 : (c n) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hcn _).ne'
      have hp23 : (c n) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hcn _).ne'
      rw [Real.rpow_neg hcn.le]
      have hmul : (c n) ^ ((1 : ℝ) / 3) * (c n) ^ ((2 : ℝ) / 3) = c n := by
        rw [← Real.rpow_add hcn]; norm_num
      field_simp [hcn.ne', hp13, hp23]
      simp only [mul_assoc, hmul]
      ring
    have h0 : Tendsto (fun n => 3 * B n / c n - 3 * (η n / (c n) ^ ((1 : ℝ) / 3)) * (c n) ^ (-(2 / 3 : ℝ)))
        atTop (𝓝 (xiStar ^ 2)) := by
      have h23 : Tendsto (fun n => (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
      simpa using hxB_sq.sub ((hη_o.const_mul 3).mul h23)
    exact h0.congr' (heq.mono fun _ h => h.symm)
  have hBη_pos : ∀ᶠ n in atTop, 0 < B n - η n := by
    have hxi2 : 0 < xiStar ^ 2 := pow_pos xiStar_pos 2
    filter_upwards [hc.eventually_gt_atTop 0, hshift_tend.eventually (lt_mem_nhds (by linarith [hxi2] : xiStar ^ 2 / 2 < xiStar ^ 2))]
      with n hcn hgt
    have hpos_div : 0 < 3 * (B n - η n) / c n := lt_trans (half_pos hxi2) hgt
    have hmul_pos : 0 < 3 * (B n - η n) := by
      have := mul_pos hpos_div hcn
      rwa [div_mul_cancel₀ _ hcn.ne'] at this
    linarith
  let y : ℕ → ℝ := fun n => Real.sqrt (3 * (B n - η n) / c n)
  have hy_tend : Tendsto y atTop (𝓝 xiStar) := by
    simpa [Real.sqrt_sq xiStar_pos.le] using hshift_tend.sqrt
  have hdiff_tend : Tendsto (fun n => uAiry (c n) (B n - η n) - uAiry (c n) (B n)) atTop (𝓝 0) := by
    have heq : ∀ᶠ n in atTop, uAiry (c n) (B n - η n) - uAiry (c n) (B n) =
        3 * betaTip * (η n / (c n) ^ ((1 : ℝ) / 3)) / (xB n + y n) := by
      filter_upwards [hc.eventually_gt_atTop 0, hB_pos, hBη_pos,
        hxB_tend.eventually (lt_mem_nhds (by linarith [xiStar_pos] : xiStar / 2 < xiStar)),
        hy_tend.eventually (lt_mem_nhds (by linarith [xiStar_pos] : xiStar / 2 < xiStar))]
        with n hcn hBn hBη hxgt hygt
      have hxy_pos : 0 < xB n + y n := add_pos (lt_trans (half_pos xiStar_pos) hxgt)
        (lt_trans (half_pos xiStar_pos) hygt)
      have hsq_diff : xB n ^ 2 - y n ^ 2 = 3 * η n / c n := by
        dsimp [xB, y]
        rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hBn.le) hcn.le),
          Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hBη.le) hcn.le)]
        ring
      have hsub_eq : xB n - y n = (3 * η n / c n) / (xB n + y n) := by
        rw [eq_div_iff hxy_pos.ne']; linarith [hsq_diff]
      have hpow : (c n) ^ ((2 : ℝ) / 3) * (c n) ^ ((1 : ℝ) / 3) = c n := by
        rw [← Real.rpow_add hcn]; norm_num
      have hp13 : (c n) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hcn _).ne'
      unfold uAiry
      have e1 : -betaTip * (y n - xiStar) * c n ^ ((2 : ℝ) / 3) -
          -betaTip * (xB n - xiStar) * c n ^ ((2 : ℝ) / 3) =
          betaTip * c n ^ ((2 : ℝ) / 3) * (xB n - y n) := by ring
      dsimp [xB, y] at e1
      rw [e1, hsub_eq]
      field_simp [hcn.ne', hp13, hxy_pos.ne']
      calc betaTip * c n ^ ((2 : ℝ) / 3) * η n * c n ^ ((1 : ℝ) / 3)
          = betaTip * η n * (c n ^ ((2 : ℝ) / 3) * c n ^ ((1 : ℝ) / 3)) := by ring
        _ = betaTip * η n * c n := by rw [hpow]
    have h0 : Tendsto (fun n => 3 * betaTip * (η n / (c n) ^ ((1 : ℝ) / 3)) / (xB n + y n))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n => xB n + y n) atTop (𝓝 (xiStar + xiStar)) := hxB_tend.add hy_tend
      have hdiv : Tendsto (fun n => 3 * betaTip * (η n / (c n) ^ ((1 : ℝ) / 3)) / (xB n + y n))
          atTop (𝓝 (3 * betaTip * 0 / (xiStar + xiStar))) :=
        (hη_o.const_mul (3 * betaTip)).div hden (by linarith [xiStar_pos])
      simpa using hdiv
    exact h0.congr' (heq.mono fun _ h => h.symm)
  exact ⟨by simpa using hB.add hdiff_tend, hBη_pos⟩

end FormalResearch.ModularBootstrap.FixedWeight


