module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Integrable
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearTau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Sites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Pieces
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif5

/-!
# FIVE-U package E7, part 79: window geometry for the pieces

For a fixed cutoff `P` with `ν₀ ≤ k_tip/10` there are `r, c₁` such that for `c ≥ c₁` and `lo ∈ [ξ_* - r, ξ_*]` on the window
`[lo, x_split]`: `σ̂` is strictly increasing, `C¹` with `|σ̂'| ≤ B/λ`, the Airy chart satisfies `-κ σ̂(x) ≥ a_N` (`N = N_split`),
and the junk set `Bad7` meets the window in a finite set.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `-κ σ̂(x_split) = a_N` for `N = N_split ≥ 2`. -/
theorem chart_xsplit (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P.toCutoffParams c ∧
      -(kappaComb * sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c)) = airyZero (Nsplit P.toCutoffParams c) := by
  obtain ⟨c1, hc1, hU⟩ := uSite_eq_chart P.toCutoffParams hν
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max c1 (3 / P.toCutoffParams.ν0), le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcN : 3 / P.toCutoffParams.ν0 ≤ c := (le_max_right _ _).trans hc
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have h2 : 2 / P.toCutoffParams.ν0 ≤ c := by
      refine le_trans ?_ hcN
      exact div_le_div_of_nonneg_right (by norm_num) hν0.le
    have h3 : 3 ≤ P.toCutoffParams.ν0 * c := by
      rwa [div_le_iff₀ hν0, mul_comm] at hcN
    unfold Nsplit
    exact (Nat.le_floor (by push_cast; linarith))
  refine ⟨hN2, ?_⟩
  have h := hU c hc1' (Nsplit P.toCutoffParams c) hN2 (by omega)
  have h2 : uSite P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by
    unfold uSite; exact if_pos le_rfl
  rw [h2] at h
  unfold xsplit
  rw [h]

/-- **Window geometry.** -/
theorem window_geo (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P.toCutoffParams c ∧
      ∀ lo : ℝ, xiStar - r ≤ lo → lo ≤ xiStar →
        StrictMonoOn (sigmaHat P.toCutoffParams c) (Icc lo (xsplit P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplit P.toCutoffParams c),
          HasDerivAt (sigmaHat P.toCutoffParams c) (deriv (sigmaHat P.toCutoffParams c) x) x ∧
            |deriv (sigmaHat P.toCutoffParams c) x| ≤ B / lam c) ∧
        ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc lo (xsplit P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplit P.toCutoffParams c),
          airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHat P.toCutoffParams c x)) := by
  obtain ⟨r1, hr1, hr1ξ, c1m, hc1m, hmono⟩ := sigmaHat_strictMonoOn P.toCutoffParams hν
  obtain ⟨ρ, M, c1l, hρ, hρξ, hM, hc1l, hlip⟩ := tauHat_lip P.toCutoffParams
  obtain ⟨ρ', c1c, hρ', hρ'ξ, hc1c, hcont⟩ := sigmaHat_c1_window P.toCutoffParams
  obtain ⟨Bd, c1d, hBd, hc1d, hbd⟩ := tauHat_deriv_le P.toCutoffParams hν
  obtain ⟨c1x, hc1x, hx⟩ := chart_xsplit P hν
  obtain ⟨r2, hr2, hr2ξ, c1w, hc1w, hw⟩ := sigmaHat_window P.toCutoffParams hν
  refine ⟨min (min r1 ρ) (min ρ' r2), lt_min (lt_min hr1 hρ) (lt_min hρ' hr2),
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hr1ξ, Bd + M * xiStar + 1,
    max (max (max c1m c1l) (max c1c c1d)) (max c1x c1w), by have := mul_pos hM xiStar_pos; linarith,
    le_trans hc1m ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm, hcl⟩, hcc, hcd⟩, hcx, hcw⟩ := hc
  obtain ⟨hN2, hxs⟩ := hx c hcx
  have hc0 : 0 < c := by have := hc1m; linarith
  have hlam : 0 < lam c := lam_pos7 hc0
  refine ⟨hN2, fun lo hlo1 hlo2 => ?_⟩
  have hlo1' : xiStar - r1 ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_left r1 ρ]) hlo1
  have hlo_ρ : xiStar - ρ ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_right r1 ρ]) hlo1
  have hlo_ρ' : xiStar - ρ' ≤ lo := le_trans (by
    have := min_le_right (min r1 ρ) (min ρ' r2)
    linarith [min_le_left ρ' r2]) hlo1
  have hxsplit := (hw c hcw).1
  have hmon := hmono c hcm lo hlo1'
  have hsub : Icc lo (xsplit P.toCutoffParams c) ⊆ Icc (xiStar - ρ) (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ (by linarith)
  have hsub' : Icc lo (xsplit P.toCutoffParams c) ⊆ Icc (xiStar - ρ') (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ' (by linarith)
  refine ⟨hmon, fun x hxm => ?_, (hcont c hcc).2.mono hsub', fun x hxm => ?_⟩
  · obtain ⟨hdx, h14, -⟩ := hlip c hcl x (hsub hxm)
    have hd : HasDerivAt (sigmaHat P.toCutoffParams c) (deriv (tauHat P.toCutoffParams c) x / lam c) x := by
      unfold sigmaHat; exact hdx.hasDerivAt.div_const _
    have hdd : deriv (sigmaHat P.toCutoffParams c) x = deriv (tauHat P.toCutoffParams c) x / lam c := hd.deriv
    refine ⟨hd.congr_deriv hdd.symm, ?_⟩
    rw [hdd, abs_div, abs_of_pos hlam, abs_of_nonneg (by linarith)]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    -- upper bound for `τ̂'`
    by_cases hge : xiStar ≤ x
    · have := (hbd c hcd x ⟨hge, by linarith [hxm.2]⟩).2.2
      nlinarith [mul_pos hM (xiStar_pos)]
    · push_neg at hge
      have h1 := (hbd c hcd xiStar ⟨le_rfl, by linarith⟩).2.2
      obtain ⟨-, -, hL⟩ := hlip c hcl x (hsub hxm)
      have h2 := hL xiStar ⟨by linarith [hxm.1, hρ], by linarith [xiStar_pos]⟩
      have h3 : |x - xiStar| ≤ xiStar := by
        rw [abs_of_neg (by linarith)]; linarith [hxm.1, hlo_ρ, hρξ]
      have h4 := abs_le.mp h2
      nlinarith [mul_le_mul_of_nonneg_left h3 hM.le]
  · have hx2 := hxm.2
    have hmx := hmon.monotoneOn hxm ⟨by linarith [hxm.1, hxm.2], le_rfl⟩ hx2
    rw [← hxs]
    have := mul_le_mul_of_nonneg_left hmx (kappaComb_pos.le)
    linarith

/-- The conclusion of `window_geo` for given constants `r, B, c₁` (the `∀ c ≥ c₁` clause). -/
def WindowGeo (P : UpperParams) (r B c1 : ℝ) : Prop :=
  ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P.toCutoffParams c ∧
      ∀ lo : ℝ, xiStar - r ≤ lo → lo ≤ xiStar →
        StrictMonoOn (sigmaHat P.toCutoffParams c) (Icc lo (xsplit P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplit P.toCutoffParams c),
          HasDerivAt (sigmaHat P.toCutoffParams c) (deriv (sigmaHat P.toCutoffParams c) x) x ∧
            |deriv (sigmaHat P.toCutoffParams c) x| ≤ B / lam c) ∧
        ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc lo (xsplit P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplit P.toCutoffParams c),
          airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHat P.toCutoffParams c x))

/-- **Window geometry, uniform radius**: `r` is absolute (chosen before `P`); only `B` and `c₁` depend on `P`. -/
theorem window_geo_unif : ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∀ P : UpperParams, P.toCutoffParams.ν0 ≤ kTip / 10 →
    ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ WindowGeo P r B c1 := by
  obtain ⟨r1, hr1, hr1ξ, smU⟩ := sigmaHat_strictMonoOn_unif
  obtain ⟨ρ, M, hρ, hρξ, hM, lipU⟩ := tauHat_lip_unif
  obtain ⟨ρ', hρ', hρ'ξ, contU⟩ := sigmaHat_c1_window_unif
  obtain ⟨r2, hr2, hr2ξ, swU⟩ := sigmaHat_window_unif
  refine ⟨min (min r1 ρ) (min ρ' r2), lt_min (lt_min hr1 hρ) (lt_min hρ' hr2),
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1m, hc1m, hmono⟩ := smU P.toCutoffParams hν
  obtain ⟨c1l, hc1l, hlip⟩ := lipU P.toCutoffParams
  obtain ⟨c1c, hc1c, hcont⟩ := contU P.toCutoffParams
  obtain ⟨Bd, c1d, hBd, hc1d, hbd⟩ := tauHat_deriv_le P.toCutoffParams hν
  obtain ⟨c1x, hc1x, hx⟩ := chart_xsplit P hν
  obtain ⟨c1w, hc1w, hw⟩ := swU P.toCutoffParams hν
  refine ⟨Bd + M * xiStar + 1,
    max (max (max c1m c1l) (max c1c c1d)) (max c1x c1w), by have := mul_pos hM xiStar_pos; linarith,
    le_trans hc1m ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm, hcl⟩, hcc, hcd⟩, hcx, hcw⟩ := hc
  obtain ⟨hN2, hxs⟩ := hx c hcx
  have hc0 : 0 < c := by have := hc1m; linarith
  have hlam : 0 < lam c := lam_pos7 hc0
  refine ⟨hN2, fun lo hlo1 hlo2 => ?_⟩
  have hlo1' : xiStar - r1 ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_left r1 ρ]) hlo1
  have hlo_ρ : xiStar - ρ ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_right r1 ρ]) hlo1
  have hlo_ρ' : xiStar - ρ' ≤ lo := le_trans (by
    have := min_le_right (min r1 ρ) (min ρ' r2)
    linarith [min_le_left ρ' r2]) hlo1
  have hxsplit := (hw c hcw).1
  have hmon := hmono c hcm lo hlo1'
  have hsub : Icc lo (xsplit P.toCutoffParams c) ⊆ Icc (xiStar - ρ) (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ (by linarith)
  have hsub' : Icc lo (xsplit P.toCutoffParams c) ⊆ Icc (xiStar - ρ') (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ' (by linarith)
  refine ⟨hmon, fun x hxm => ?_, (hcont c hcc).2.mono hsub', fun x hxm => ?_⟩
  · obtain ⟨hdx, h14, -⟩ := hlip c hcl x (hsub hxm)
    have hd : HasDerivAt (sigmaHat P.toCutoffParams c) (deriv (tauHat P.toCutoffParams c) x / lam c) x := by
      unfold sigmaHat; exact hdx.hasDerivAt.div_const _
    have hdd : deriv (sigmaHat P.toCutoffParams c) x = deriv (tauHat P.toCutoffParams c) x / lam c := hd.deriv
    refine ⟨hd.congr_deriv hdd.symm, ?_⟩
    rw [hdd, abs_div, abs_of_pos hlam, abs_of_nonneg (by linarith)]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    -- upper bound for `τ̂'`
    by_cases hge : xiStar ≤ x
    · have := (hbd c hcd x ⟨hge, by linarith [hxm.2]⟩).2.2
      nlinarith [mul_pos hM (xiStar_pos)]
    · push_neg at hge
      have h1 := (hbd c hcd xiStar ⟨le_rfl, by linarith⟩).2.2
      obtain ⟨-, -, hL⟩ := hlip c hcl x (hsub hxm)
      have h2 := hL xiStar ⟨by linarith [hxm.1, hρ], by linarith [xiStar_pos]⟩
      have h3 : |x - xiStar| ≤ xiStar := by
        rw [abs_of_neg (by linarith)]; linarith [hxm.1, hlo_ρ, hρξ]
      have h4 := abs_le.mp h2
      nlinarith [mul_le_mul_of_nonneg_left h3 hM.le]
  · have hx2 := hxm.2
    have hmx := hmon.monotoneOn hxm ⟨by linarith [hxm.1, hxm.2], le_rfl⟩ hx2
    rw [← hxs]
    have := mul_le_mul_of_nonneg_left hmx (kappaComb_pos.le)
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.window_geo_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_geo_unif

/-- **`Bad7` meets the window in a finite set** (the `σ̂`-preimages of the Airy zeros `a_1, …, a_N` and the sites `χ̃_2, …, χ̃_N`). -/
theorem bad7_window_finite (P : UpperParams) (c lo : ℝ) (hN : 1 ≤ Nsplit P.toCutoffParams c)
    (hmono : StrictMonoOn (sigmaHat P.toCutoffParams c) (Icc lo (xsplit P.toCutoffParams c)))
    (hge : ∀ x ∈ Icc lo (xsplit P.toCutoffParams c),
      airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHat P.toCutoffParams c x)) :
    {x : ℝ | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ Bad7 P c x}.Finite := by
  have hsub : {x : ℝ | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ Bad7 P c x} ⊆
      (⋃ k ∈ Finset.Icc 1 (Nsplit P.toCutoffParams c),
        {x : ℝ | x ∈ Icc lo (xsplit P.toCutoffParams c) ∧ -(kappaComb * sigmaHat P.toCutoffParams c x) = airyZero k}) ∪
      ⋃ m ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), {chiTilde P.toCutoffParams c (m : ℝ)} := by
    rintro x ⟨hx, hb⟩
    rcases hb with ⟨k, hk1, hk⟩ | ⟨m, hm2, hmN, hxm⟩
    · left
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_Icc]
      refine ⟨k, ⟨hk1, ?_⟩, hx, hk⟩
      by_contra hlt
      push_neg at hlt
      have := airyZero_lt_of_lt hN hlt
      have h2 := hge x hx
      rw [hk] at h2
      linarith
    · right
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_Icc]
      exact ⟨m, ⟨hm2, hmN⟩, hxm⟩
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
  · refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
    refine Set.Subsingleton.finite ?_
    intro x hx y hy
    have h : sigmaHat P.toCutoffParams c x = sigmaHat P.toCutoffParams c y := by
      have := hx.2.trans hy.2.symm
      have hκ := kappaComb_pos
      nlinarith [this]
    exact hmono.injOn hx.1 hy.1 h
  · exact Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => Set.finite_singleton _

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chart_xsplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_xsplit

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.window_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_geo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.bad7_window_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bad7_window_finite

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `-κ σ̂(x_split) = a_N` for `N = N_split ≥ 2`. -/
theorem chart_xsplitOf (D : OuterTipDatum) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P.toCutoffParams c ∧
      -(kappaComb * sigmaHatOf D P.toCutoffParams c (xsplitOf D P.toCutoffParams c)) = airyZero (Nsplit P.toCutoffParams c) := by
  obtain ⟨c1, hc1, hU⟩ := uSiteOf_eq_chart D P.toCutoffParams hν
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max c1 (3 / P.toCutoffParams.ν0), le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcN : 3 / P.toCutoffParams.ν0 ≤ c := (le_max_right _ _).trans hc
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have h2 : 2 / P.toCutoffParams.ν0 ≤ c := by
      refine le_trans ?_ hcN
      exact div_le_div_of_nonneg_right (by norm_num) hν0.le
    have h3 : 3 ≤ P.toCutoffParams.ν0 * c := by
      rwa [div_le_iff₀ hν0, mul_comm] at hcN
    unfold Nsplit
    exact (Nat.le_floor (by push_cast; linarith))
  refine ⟨hN2, ?_⟩
  have h := hU c hc1' (Nsplit P.toCutoffParams c) hN2 (by omega)
  have h2 : UpperE8.uSiteOf D P.toCutoffParams c (Nsplit P.toCutoffParams c) = airyZero (Nsplit P.toCutoffParams c) := by
    unfold UpperE8.uSiteOf; exact if_pos le_rfl
  rw [h2] at h
  unfold xsplitOf
  rw [h]


/-- **Window geometry.** -/
theorem window_geoOf (D : OuterTipDatum) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P.toCutoffParams c ∧
      ∀ lo : ℝ, xiStar - r ≤ lo → lo ≤ xiStar →
        StrictMonoOn (sigmaHatOf D P.toCutoffParams c) (Icc lo (xsplitOf D P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplitOf D P.toCutoffParams c),
          HasDerivAt (sigmaHatOf D P.toCutoffParams c) (deriv (sigmaHatOf D P.toCutoffParams c) x) x ∧
            |deriv (sigmaHatOf D P.toCutoffParams c) x| ≤ B / lam c) ∧
        ContinuousOn (deriv (sigmaHatOf D P.toCutoffParams c)) (Icc lo (xsplitOf D P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplitOf D P.toCutoffParams c),
          airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHatOf D P.toCutoffParams c x)) := by
  obtain ⟨r1, hr1, hr1ξ, c1m, hc1m, hmono⟩ := sigmaHatOf_strictMonoOn D P.toCutoffParams hν
  obtain ⟨ρ, M, c1l, hρ, hρξ, hM, hc1l, hlip⟩ := tauHat_lipOf D P.toCutoffParams
  obtain ⟨ρ', c1c, hρ', hρ'ξ, hc1c, hcont⟩ := sigmaHat_c1_windowOf D P.toCutoffParams
  obtain ⟨Bd, c1d, hBd, hc1d, hbd⟩ := tauHat_deriv_leOf D P.toCutoffParams hν
  obtain ⟨c1x, hc1x, hx⟩ := chart_xsplitOf D P hν
  obtain ⟨r2, hr2, hr2ξ, c1w, hc1w, hw⟩ := sigmaHatOf_window D P.toCutoffParams hν
  refine ⟨min (min r1 ρ) (min ρ' r2), lt_min (lt_min hr1 hρ) (lt_min hρ' hr2),
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hr1ξ, Bd + M * xiStar + 1,
    max (max (max c1m c1l) (max c1c c1d)) (max c1x c1w), by have := mul_pos hM xiStar_pos; linarith,
    le_trans hc1m ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm, hcl⟩, hcc, hcd⟩, hcx, hcw⟩ := hc
  obtain ⟨hN2, hxs⟩ := hx c hcx
  have hc0 : 0 < c := by have := hc1m; linarith
  have hlam : 0 < lam c := lam_pos7 hc0
  refine ⟨hN2, fun lo hlo1 hlo2 => ?_⟩
  have hlo1' : xiStar - r1 ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_left r1 ρ]) hlo1
  have hlo_ρ : xiStar - ρ ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_right r1 ρ]) hlo1
  have hlo_ρ' : xiStar - ρ' ≤ lo := le_trans (by
    have := min_le_right (min r1 ρ) (min ρ' r2)
    linarith [min_le_left ρ' r2]) hlo1
  have hxsplit := (hw c hcw).1
  have hmon := hmono c hcm lo hlo1'
  have hsub : Icc lo (xsplitOf D P.toCutoffParams c) ⊆ Icc (xiStar - ρ) (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ (by linarith)
  have hsub' : Icc lo (xsplitOf D P.toCutoffParams c) ⊆ Icc (xiStar - ρ') (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ' (by linarith)
  refine ⟨hmon, fun x hxm => ?_, (hcont c hcc).2.mono hsub', fun x hxm => ?_⟩
  · obtain ⟨hdx, h14, -⟩ := hlip c hcl x (hsub hxm)
    have hd : HasDerivAt (sigmaHatOf D P.toCutoffParams c) (deriv (tauHatOf D P.toCutoffParams c) x / lam c) x := by
      unfold sigmaHatOf; exact hdx.hasDerivAt.div_const _
    have hdd : deriv (sigmaHatOf D P.toCutoffParams c) x = deriv (tauHatOf D P.toCutoffParams c) x / lam c := hd.deriv
    refine ⟨hd.congr_deriv hdd.symm, ?_⟩
    rw [hdd, abs_div, abs_of_pos hlam, abs_of_nonneg (by linarith)]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    -- upper bound for `τ̂'`
    by_cases hge : xiStar ≤ x
    · have := (hbd c hcd x ⟨hge, by linarith [hxm.2]⟩).2.2
      nlinarith [mul_pos hM (xiStar_pos)]
    · push_neg at hge
      have h1 := (hbd c hcd xiStar ⟨le_rfl, by linarith⟩).2.2
      obtain ⟨-, -, hL⟩ := hlip c hcl x (hsub hxm)
      have h2 := hL xiStar ⟨by linarith [hxm.1, hρ], by linarith [xiStar_pos]⟩
      have h3 : |x - xiStar| ≤ xiStar := by
        rw [abs_of_neg (by linarith)]; linarith [hxm.1, hlo_ρ, hρξ]
      have h4 := abs_le.mp h2
      nlinarith [mul_le_mul_of_nonneg_left h3 hM.le]
  · have hx2 := hxm.2
    have hmx := hmon.monotoneOn hxm ⟨by linarith [hxm.1, hxm.2], le_rfl⟩ hx2
    rw [← hxs]
    have := mul_le_mul_of_nonneg_left hmx (kappaComb_pos.le)
    linarith


/-- The conclusion of `window_geo` for given constants `r, B, c₁` (the `∀ c ≥ c₁` clause). -/
def WindowGeoOf (D : OuterTipDatum) (P : UpperParams) (r B c1 : ℝ) : Prop :=
  ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P.toCutoffParams c ∧
      ∀ lo : ℝ, xiStar - r ≤ lo → lo ≤ xiStar →
        StrictMonoOn (sigmaHatOf D P.toCutoffParams c) (Icc lo (xsplitOf D P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplitOf D P.toCutoffParams c),
          HasDerivAt (sigmaHatOf D P.toCutoffParams c) (deriv (sigmaHatOf D P.toCutoffParams c) x) x ∧
            |deriv (sigmaHatOf D P.toCutoffParams c) x| ≤ B / lam c) ∧
        ContinuousOn (deriv (sigmaHatOf D P.toCutoffParams c)) (Icc lo (xsplitOf D P.toCutoffParams c)) ∧
        (∀ x ∈ Icc lo (xsplitOf D P.toCutoffParams c),
          airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHatOf D P.toCutoffParams c x))


/-- **Window geometry, uniform radius**: `r` is absolute (chosen before `P`); only `B` and `c₁` depend on `P`. -/
theorem window_geo_unifOf (D : OuterTipDatum) : ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∀ P : UpperParams, P.toCutoffParams.ν0 ≤ kTip / 10 →
    ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ WindowGeoOf D P r B c1 := by
  obtain ⟨r1, hr1, hr1ξ, smU⟩ := sigmaHat_strictMonoOn_unifOf D
  obtain ⟨ρ, M, hρ, hρξ, hM, lipU⟩ := tauHat_lip_unifOf D
  obtain ⟨ρ', hρ', hρ'ξ, contU⟩ := sigmaHat_c1_window_unifOf D
  obtain ⟨r2, hr2, hr2ξ, swU⟩ := sigmaHat_window_unifOf D
  refine ⟨min (min r1 ρ) (min ρ' r2), lt_min (lt_min hr1 hρ) (lt_min hρ' hr2),
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hr1ξ, fun P hν => ?_⟩
  obtain ⟨c1m, hc1m, hmono⟩ := smU P.toCutoffParams hν
  obtain ⟨c1l, hc1l, hlip⟩ := lipU P.toCutoffParams
  obtain ⟨c1c, hc1c, hcont⟩ := contU P.toCutoffParams
  obtain ⟨Bd, c1d, hBd, hc1d, hbd⟩ := tauHat_deriv_leOf D P.toCutoffParams hν
  obtain ⟨c1x, hc1x, hx⟩ := chart_xsplitOf D P hν
  obtain ⟨c1w, hc1w, hw⟩ := swU P.toCutoffParams hν
  refine ⟨Bd + M * xiStar + 1,
    max (max (max c1m c1l) (max c1c c1d)) (max c1x c1w), by have := mul_pos hM xiStar_pos; linarith,
    le_trans hc1m ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm, hcl⟩, hcc, hcd⟩, hcx, hcw⟩ := hc
  obtain ⟨hN2, hxs⟩ := hx c hcx
  have hc0 : 0 < c := by have := hc1m; linarith
  have hlam : 0 < lam c := lam_pos7 hc0
  refine ⟨hN2, fun lo hlo1 hlo2 => ?_⟩
  have hlo1' : xiStar - r1 ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_left r1 ρ]) hlo1
  have hlo_ρ : xiStar - ρ ≤ lo := le_trans (by
    have := min_le_left (min r1 ρ) (min ρ' r2)
    linarith [min_le_right r1 ρ]) hlo1
  have hlo_ρ' : xiStar - ρ' ≤ lo := le_trans (by
    have := min_le_right (min r1 ρ) (min ρ' r2)
    linarith [min_le_left ρ' r2]) hlo1
  have hxsplit := (hw c hcw).1
  have hmon := hmono c hcm lo hlo1'
  have hsub : Icc lo (xsplitOf D P.toCutoffParams c) ⊆ Icc (xiStar - ρ) (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ (by linarith)
  have hsub' : Icc lo (xsplitOf D P.toCutoffParams c) ⊆ Icc (xiStar - ρ') (xiStar + 2) :=
    Icc_subset_Icc hlo_ρ' (by linarith)
  refine ⟨hmon, fun x hxm => ?_, (hcont c hcc).2.mono hsub', fun x hxm => ?_⟩
  · obtain ⟨hdx, h14, -⟩ := hlip c hcl x (hsub hxm)
    have hd : HasDerivAt (sigmaHatOf D P.toCutoffParams c) (deriv (tauHatOf D P.toCutoffParams c) x / lam c) x := by
      unfold sigmaHatOf; exact hdx.hasDerivAt.div_const _
    have hdd : deriv (sigmaHatOf D P.toCutoffParams c) x = deriv (tauHatOf D P.toCutoffParams c) x / lam c := hd.deriv
    refine ⟨hd.congr_deriv hdd.symm, ?_⟩
    rw [hdd, abs_div, abs_of_pos hlam, abs_of_nonneg (by linarith)]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    -- upper bound for `τ̂'`
    by_cases hge : xiStar ≤ x
    · have := (hbd c hcd x ⟨hge, by linarith [hxm.2]⟩).2.2
      nlinarith [mul_pos hM (xiStar_pos)]
    · push_neg at hge
      have h1 := (hbd c hcd xiStar ⟨le_rfl, by linarith⟩).2.2
      obtain ⟨-, -, hL⟩ := hlip c hcl x (hsub hxm)
      have h2 := hL xiStar ⟨by linarith [hxm.1, hρ], by linarith [xiStar_pos]⟩
      have h3 : |x - xiStar| ≤ xiStar := by
        rw [abs_of_neg (by linarith)]; linarith [hxm.1, hlo_ρ, hρξ]
      have h4 := abs_le.mp h2
      nlinarith [mul_le_mul_of_nonneg_left h3 hM.le]
  · have hx2 := hxm.2
    have hmx := hmon.monotoneOn hxm ⟨by linarith [hxm.1, hxm.2], le_rfl⟩ hx2
    rw [← hxs]
    have := mul_le_mul_of_nonneg_left hmx (kappaComb_pos.le)
    linarith


/-- **`Bad7` meets the window in a finite set** (the `σ̂`-preimages of the Airy zeros `a_1, …, a_N` and the sites `χ̃_2, …, χ̃_N`). -/
theorem bad7_window_finiteOf (D : OuterTipDatum) (P : UpperParams) (c lo : ℝ) (hN : 1 ≤ Nsplit P.toCutoffParams c)
    (hmono : StrictMonoOn (sigmaHatOf D P.toCutoffParams c) (Icc lo (xsplitOf D P.toCutoffParams c)))
    (hge : ∀ x ∈ Icc lo (xsplitOf D P.toCutoffParams c),
      airyZero (Nsplit P.toCutoffParams c) ≤ -(kappaComb * sigmaHatOf D P.toCutoffParams c x)) :
    {x : ℝ | x ∈ Icc lo (xsplitOf D P.toCutoffParams c) ∧ Bad7Of D P c x}.Finite := by
  have hsub : {x : ℝ | x ∈ Icc lo (xsplitOf D P.toCutoffParams c) ∧ Bad7Of D P c x} ⊆
      (⋃ k ∈ Finset.Icc 1 (Nsplit P.toCutoffParams c),
        {x : ℝ | x ∈ Icc lo (xsplitOf D P.toCutoffParams c) ∧ -(kappaComb * sigmaHatOf D P.toCutoffParams c x) = airyZero k}) ∪
      ⋃ m ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), {chiTildeOf D P.toCutoffParams c (m : ℝ)} := by
    rintro x ⟨hx, hb⟩
    rcases hb with ⟨k, hk1, hk⟩ | ⟨m, hm2, hmN, hxm⟩
    · left
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_Icc]
      refine ⟨k, ⟨hk1, ?_⟩, hx, hk⟩
      by_contra hlt
      push_neg at hlt
      have := airyZero_lt_of_lt hN hlt
      have h2 := hge x hx
      rw [hk] at h2
      linarith
    · right
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_Icc]
      exact ⟨m, ⟨hm2, hmN⟩, hxm⟩
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
  · refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
    refine Set.Subsingleton.finite ?_
    intro x hx y hy
    have h : sigmaHatOf D P.toCutoffParams c x = sigmaHatOf D P.toCutoffParams c y := by
      have := hx.2.trans hy.2.symm
      have hκ := kappaComb_pos
      nlinarith [this]
    exact hmono.injOn hx.1 hy.1 h
  · exact Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => Set.finite_singleton _


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chart_xsplitOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_xsplitOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.window_geoOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_geoOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.window_geo_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_geo_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.bad7_window_finiteOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bad7_window_finiteOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
