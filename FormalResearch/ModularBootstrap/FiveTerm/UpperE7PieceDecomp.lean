module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipInt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipClose

/-!
# FIVE-U package E7, part 87: `L g` for `g` vanishing to second order at `ξ_*`, as comb-minus-cell defects (item (B), algebra)

`pieceL_decomp`: if `g` is continuous on `[ξ_*, ξ_* + 1]` with `g(ξ_*) = 0 = g'(ξ_*)`, then for `c` large, `N_split ≥ 1`,
`L g = 2 Σ_{k=2}^{2N} (g(χ̃_k) - ∫_{k-1/2}^{k+1/2} g(χ^sh_t) dt) - ∫_{(ξ_*, χ^sh_1]} 2 M_c' g - 2 ∫_1^{3/2} g(χ^sh_t) dt + g(χ'_1)`
(the change of variables `y = χ^sh_a` on `(χ^sh_1, Y_c]` and the splitting of `[3/2, 2N + 1/2]` into unit cells).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

/-- The window facts used below: for `c` large, `ξ_* < χ^sh_a ≤ ξ_* + 1` for `1 ≤ a ≤ 2N + 1/2`, `N ≥ 1`. -/
theorem chiSh_window (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    1 ≤ Nsplit P c ∧ ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) + 1 / 2 →
      xiStar < chiSh P c a ∧ chiSh P c a ≤ xiStar + 1 := by
  obtain ⟨K, hK, c1s, hc1s, hsz⟩ := chiSh_sizes P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max c1s (max (20 / kTip) (2 / P.ν0)), le_trans hc1s (le_max_left _ _), fun c hc => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc20 : 20 / kTip ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcν : 2 / P.ν0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hcν
  have hkc : 20 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc20; linarith
  have hNr : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hNg := nsplit_ge_half P hcν
  have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by linarith
  refine ⟨by exact_mod_cast hN1, fun a ha1 ha2 => ?_⟩
  have haK : a ≤ kTip / 4 * c := by nlinarith only [ha2, hNr, hν10, hkc, hk, hc0]
  obtain ⟨hlt, -, -, hr1, -⟩ := hsz c hcs a ha1 haK
  exact ⟨hlt, by linarith⟩

/-- **`L` on a function vanishing to second order at `ξ_*`**. -/
theorem pieceL_decomp (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ g : ℝ → ℝ, ContinuousOn g (Icc xiStar (xiStar + 1)) → g xiStar = 0 →
      deriv g xiStar = 0 →
      pieceL P c d g =
        2 * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
            (g (chiTilde P.toCutoffParams c k) -
              ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c t)) -
          (∫ y in Ioc xiStar (chiSh P.toCutoffParams c 1), 2 * deriv (Mc P.toCutoffParams c) y * g y) -
          2 * (∫ t in (1 : ℝ)..(3 / 2), g (chiSh P.toCutoffParams c t)) + g (chi1 P.toCutoffParams c d) := by
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_window P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hcov⟩ := chiSh_cov_Ioc P.toCutoffParams
  obtain ⟨c1j, hc1j, hcal⟩ := chiSh_calculus P.toCutoffParams
  have hKd := P.Kδ_pos
  refine ⟨max (max c1w c1v) (max c1j ((16 * P.Kδ) ^ 2 + 1)), le_trans hc1w ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc d hd g hg hg0 hg1 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcw, hcv⟩, hcj, hc4⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_lt_quarter P.toCutoffParams hc4
  obtain ⟨hN1', hw⟩ := hwin c hcw
  set N := Nsplit P.toCutoffParams c with hNdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hb : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 / 2 := by linarith
  have hYc : pieceYc P.toCutoffParams c = chiSh P.toCutoffParams c (2 * (N : ℝ) + 1 / 2) := rfl
  -- the cut-off function
  set gm : ℝ → ℝ := fun y => g (min y (xiStar + 1)) with hgm
  have hgmc : ContinuousOn gm (Ioi xiStar) := by
    refine hg.comp (continuous_id.min continuous_const).continuousOn (fun y hy => ?_)
    exact ⟨le_min (le_of_lt hy) (by linarith), min_le_right _ _⟩
  have hgm_eq : ∀ y : ℝ, y ≤ xiStar + 1 → gm y = g y := fun y hy => by simp [hgm, min_eq_left hy]
  obtain ⟨hle, hIc1', hIc2'⟩ := hcov c hcv (2 * (N : ℝ) + 1 / 2) hb gm hgmc
  obtain ⟨hlt1, hY1'⟩ := hw 1 le_rfl (by linarith)
  obtain ⟨hltY, hY1⟩ := hw (2 * (N : ℝ) + 1 / 2) hb le_rfl
  rw [← hYc] at hltY hY1 hle hIc1' hIc2'
  -- `g ∘ χ^sh` on `[1, 2N + 1/2]`
  have hchc : ContinuousOn (chiSh P.toCutoffParams c) (Icc 1 (2 * (N : ℝ) + 1 / 2)) := fun a ha =>
    ((hcal c hcj).1 a (by linarith [ha.1])).1.continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun a => g (chiSh P.toCutoffParams c a)) (Icc 1 (2 * (N : ℝ) + 1 / 2)) := by
    refine hg.comp hchc (fun a ha => ?_)
    obtain ⟨h1, h2⟩ := hw a ha.1 ha.2
    exact ⟨h1.le, h2⟩
  have hFint : ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 * (N : ℝ) + 1 / 2 →
      IntervalIntegrable (fun a => g (chiSh P.toCutoffParams c a)) volume u v := by
    intro u v hu huv hv
    exact (hFc.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable
  -- the tip piece
  have hmtip : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Ioc xiStar (chiSh P.toCutoffParams c 1)) :=
    (integrableOn_deriv_Mc_Ioc P.toCutoffParams (x := chiSh P.toCutoffParams c 1) rfl hδ0 hδ1).const_mul 2
  have hAint : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * g y)
      (Ioc xiStar (chiSh P.toCutoffParams c 1)) := by
    have hI : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Icc xiStar (chiSh P.toCutoffParams c 1)) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hmtip
    have hgc : ContinuousOn g (Icc xiStar (chiSh P.toCutoffParams c 1)) :=
      hg.mono (Icc_subset_Icc le_rfl hY1')
    exact (hI.mul_continuousOn hgc isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hBint : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * g y)
      (Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c)) := by
    refine hIc1'.congr_fun (fun y hy => ?_) measurableSet_Ioc
    show 2 * deriv (Mc P.toCutoffParams c) y * gm y = 2 * deriv (Mc P.toCutoffParams c) y * g y
    rw [hgm_eq y (hy.2.trans hY1)]
  have hU : Ioc xiStar (chiSh P.toCutoffParams c 1) ∪ Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c) =
      Ioc xiStar (pieceYc P.toCutoffParams c) := Ioc_union_Ioc_eq_Ioc hlt1.le hle
  have hDj : Disjoint (Ioc xiStar (chiSh P.toCutoffParams c 1))
      (Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c)) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hB2 : (∫ y in Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c),
      2 * deriv (Mc P.toCutoffParams c) y * g y) =
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c a) := by
    have e1 : (∫ y in Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c),
        2 * deriv (Mc P.toCutoffParams c) y * g y) =
        ∫ y in Ioc (chiSh P.toCutoffParams c 1) (pieceYc P.toCutoffParams c),
          2 * deriv (Mc P.toCutoffParams c) y * gm y := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      show 2 * deriv (Mc P.toCutoffParams c) y * g y = 2 * deriv (Mc P.toCutoffParams c) y * gm y
      rw [hgm_eq y (hy.2.trans hY1)]
    have e2 : (∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), gm (chiSh P.toCutoffParams c a)) =
        ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c a) := by
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [uIcc_of_le hb] at ha
      exact hgm_eq _ (hw a ha.1 ha.2).2
    rw [e1, hIc2', e2]
  have hint_eq : (∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * g y) =
      (∫ y in Ioc xiStar (chiSh P.toCutoffParams c 1), 2 * deriv (Mc P.toCutoffParams c) y * g y) +
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c a) := by
    rw [← hU, setIntegral_union hDj measurableSet_Ioc hAint hBint, hB2]
  -- the cells
  have hK : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcell1 : ∀ i < 2 * N - 1, IntervalIntegrable (fun a => g (chiSh P.toCutoffParams c a)) volume
      ((3 / 2 : ℝ) + (i : ℝ)) ((3 / 2 : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ 2 * (N : ℝ) - 1 := by
      have : ((i + 1 : ℕ) : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast hi
      push_cast at this; rw [hK] at this; linarith
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    refine hFint _ _ (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (3 / 2 : ℝ) + (i : ℝ))
    (μ := volume) (f := fun a => g (chiSh P.toCutoffParams c a)) (n := 2 * N - 1) hcell1
  have hs0 : ((3 / 2 : ℝ) + ((0 : ℕ) : ℝ)) = 3 / 2 := by simp
  have hs1 : ((3 / 2 : ℝ) + ((2 * N - 1 : ℕ) : ℝ)) = 2 * (N : ℝ) + 1 / 2 := by rw [hK]; ring
  rw [hs0, hs1] at hadj
  have hsum1 := sum_Icc_two_eq_range
    (fun k : ℕ => ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c t)) N hN1'
  have hsum1' : ∑ k ∈ Finset.Icc 2 (2 * N), (∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c t)) =
      ∫ a in (3 / 2 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c a) := by
    rw [hsum1, ← hadj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ((j + 2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 + (j : ℝ) := by push_cast; ring
    have e2 : ((j + 2 : ℕ) : ℝ) + 1 / 2 = 3 / 2 + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [e1, e2]
  have hsplit : (∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c a)) =
      (∫ a in (1 : ℝ)..(3 / 2), g (chiSh P.toCutoffParams c a)) +
        ∫ a in (3 / 2 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiSh P.toCutoffParams c a) :=
    (intervalIntegral.integral_add_adjacent_intervals (hFint 1 (3 / 2) le_rfl (by norm_num) (by linarith))
      (hFint (3 / 2) _ (by norm_num) (by linarith) le_rfl)).symm
  have hsumg := sum_Icc_two_eq_range (fun k : ℕ => g (chiTilde P.toCutoffParams c (k : ℝ))) N hN1'
  rw [Finset.sum_sub_distrib, hsum1', hsumg]
  unfold pieceL
  rw [hint_eq, hsplit]
  simp only [hg0, hg1, mul_zero, add_zero]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiSh_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiSh_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_decomp

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The window facts used below: for `c` large, `ξ_* < χ^sh_a ≤ ξ_* + 1` for `1 ≤ a ≤ 2N + 1/2`, `N ≥ 1`. -/
theorem chiSh_windowOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    1 ≤ Nsplit P c ∧ ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) + 1 / 2 →
      xiStar < chiShOf D.toOuterStripDatum P c a ∧ chiShOf D.toOuterStripDatum P c a ≤ xiStar + 1 := by
  obtain ⟨K, hK, c1s, hc1s, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max c1s (max (20 / kTip) (2 / P.ν0)), le_trans hc1s (le_max_left _ _), fun c hc => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc20 : 20 / kTip ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcν : 2 / P.ν0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hcν
  have hkc : 20 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc20; linarith
  have hNr : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hNg := nsplit_ge_half P hcν
  have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by linarith
  refine ⟨by exact_mod_cast hN1, fun a ha1 ha2 => ?_⟩
  have haK : a ≤ kTip / 4 * c := by nlinarith only [ha2, hNr, hν10, hkc, hk, hc0]
  obtain ⟨hlt, -, -, hr1, -⟩ := hsz c hcs a ha1 haK
  exact ⟨hlt, by linarith⟩


/-- **`L` on a function vanishing to second order at `ξ_*`**. -/
theorem pieceL_decompOf (D : OuterTipDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ g : ℝ → ℝ, ContinuousOn g (Icc xiStar (xiStar + 1)) → g xiStar = 0 →
      deriv g xiStar = 0 →
      pieceLOf D P c d g =
        2 * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
            (g (chiTildeOf D P.toCutoffParams c k) -
              ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)) -
          (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) -
          2 * (∫ t in (1 : ℝ)..(3 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)) + g (chi1Of D P.toCutoffParams c d) := by
  obtain ⟨c1w, hc1w, hwin⟩ := chiSh_windowOf D P.toCutoffParams hν
  obtain ⟨c1v, hc1v, hcov⟩ := chiSh_cov_IocOf D P.toCutoffParams
  obtain ⟨c1j, hc1j, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P.toCutoffParams
  have hKd := P.Kδ_pos
  refine ⟨max (max c1w c1v) (max c1j ((16 * P.Kδ) ^ 2 + 1)), le_trans hc1w ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc d hd g hg hg0 hg1 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcw, hcv⟩, hcj, hc4⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_lt_quarter P.toCutoffParams hc4
  obtain ⟨hN1', hw⟩ := hwin c hcw
  set N := Nsplit P.toCutoffParams c with hNdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hb : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 / 2 := by linarith
  have hYc : pieceYcOf D P.toCutoffParams c = chiShOf D.toOuterStripDatum P.toCutoffParams c (2 * (N : ℝ) + 1 / 2) := rfl
  -- the cut-off function
  set gm : ℝ → ℝ := fun y => g (min y (xiStar + 1)) with hgm
  have hgmc : ContinuousOn gm (Ioi xiStar) := by
    refine hg.comp (continuous_id.min continuous_const).continuousOn (fun y hy => ?_)
    exact ⟨le_min (le_of_lt hy) (by linarith), min_le_right _ _⟩
  have hgm_eq : ∀ y : ℝ, y ≤ xiStar + 1 → gm y = g y := fun y hy => by simp [hgm, min_eq_left hy]
  obtain ⟨hle, hIc1', hIc2'⟩ := hcov c hcv (2 * (N : ℝ) + 1 / 2) hb gm hgmc
  obtain ⟨hlt1, hY1'⟩ := hw 1 le_rfl (by linarith)
  obtain ⟨hltY, hY1⟩ := hw (2 * (N : ℝ) + 1 / 2) hb le_rfl
  rw [← hYc] at hltY hY1 hle hIc1' hIc2'
  -- `g ∘ χ^sh` on `[1, 2N + 1/2]`
  have hchc : ContinuousOn (chiShOf D.toOuterStripDatum P.toCutoffParams c) (Icc 1 (2 * (N : ℝ) + 1 / 2)) := fun a ha =>
    ((hcal c hcj).1 a (by linarith [ha.1])).1.continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun a => g (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) (Icc 1 (2 * (N : ℝ) + 1 / 2)) := by
    refine hg.comp hchc (fun a ha => ?_)
    obtain ⟨h1, h2⟩ := hw a ha.1 ha.2
    exact ⟨h1.le, h2⟩
  have hFint : ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 2 * (N : ℝ) + 1 / 2 →
      IntervalIntegrable (fun a => g (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) volume u v := by
    intro u v hu huv hv
    exact (hFc.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable
  -- the tip piece
  have hmtip : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1)) :=
    (integrableOn_deriv_McOf_Ioc D.toOuterStripDatum P.toCutoffParams (x := chiShOf D.toOuterStripDatum P.toCutoffParams c 1) rfl hδ0 hδ1).const_mul 2
  have hAint : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y)
      (Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1)) := by
    have hI : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Icc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1)) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hmtip
    have hgc : ContinuousOn g (Icc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1)) :=
      hg.mono (Icc_subset_Icc le_rfl hY1')
    exact (hI.mul_continuousOn hgc isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hBint : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y)
      (Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c)) := by
    refine hIc1'.congr_fun (fun y hy => ?_) measurableSet_Ioc
    show 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * gm y = 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y
    rw [hgm_eq y (hy.2.trans hY1)]
  have hU : Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) ∪ Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c) =
      Ioc xiStar (pieceYcOf D P.toCutoffParams c) := Ioc_union_Ioc_eq_Ioc hlt1.le hle
  have hDj : Disjoint (Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1))
      (Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c)) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hB2 : (∫ y in Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c),
      2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) =
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c a) := by
    have e1 : (∫ y in Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c),
        2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) =
        ∫ y in Ioc (chiShOf D.toOuterStripDatum P.toCutoffParams c 1) (pieceYcOf D P.toCutoffParams c),
          2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * gm y := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      show 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y = 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * gm y
      rw [hgm_eq y (hy.2.trans hY1)]
    have e2 : (∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), gm (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) =
        ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c a) := by
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [uIcc_of_le hb] at ha
      exact hgm_eq _ (hw a ha.1 ha.2).2
    rw [e1, hIc2', e2]
  have hint_eq : (∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) =
      (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P.toCutoffParams c 1), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) +
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c a) := by
    rw [← hU, setIntegral_union hDj measurableSet_Ioc hAint hBint, hB2]
  -- the cells
  have hK : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcell1 : ∀ i < 2 * N - 1, IntervalIntegrable (fun a => g (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) volume
      ((3 / 2 : ℝ) + (i : ℝ)) ((3 / 2 : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ 2 * (N : ℝ) - 1 := by
      have : ((i + 1 : ℕ) : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast hi
      push_cast at this; rw [hK] at this; linarith
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    refine hFint _ _ (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (3 / 2 : ℝ) + (i : ℝ))
    (μ := volume) (f := fun a => g (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) (n := 2 * N - 1) hcell1
  have hs0 : ((3 / 2 : ℝ) + ((0 : ℕ) : ℝ)) = 3 / 2 := by simp
  have hs1 : ((3 / 2 : ℝ) + ((2 * N - 1 : ℕ) : ℝ)) = 2 * (N : ℝ) + 1 / 2 := by rw [hK]; ring
  rw [hs0, hs1] at hadj
  have hsum1 := sum_Icc_two_eq_range
    (fun k : ℕ => ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)) N hN1'
  have hsum1' : ∑ k ∈ Finset.Icc 2 (2 * N), (∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c t)) =
      ∫ a in (3 / 2 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c a) := by
    rw [hsum1, ← hadj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ((j + 2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 + (j : ℝ) := by push_cast; ring
    have e2 : ((j + 2 : ℕ) : ℝ) + 1 / 2 = 3 / 2 + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [e1, e2]
  have hsplit : (∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) =
      (∫ a in (1 : ℝ)..(3 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c a)) +
        ∫ a in (3 / 2 : ℝ)..(2 * (N : ℝ) + 1 / 2), g (chiShOf D.toOuterStripDatum P.toCutoffParams c a) :=
    (intervalIntegral.integral_add_adjacent_intervals (hFint 1 (3 / 2) le_rfl (by norm_num) (by linarith))
      (hFint (3 / 2) _ (by norm_num) (by linarith) le_rfl)).symm
  have hsumg := sum_Icc_two_eq_range (fun k : ℕ => g (chiTildeOf D P.toCutoffParams c (k : ℝ))) N hN1'
  rw [Finset.sum_sub_distrib, hsum1', hsumg]
  unfold pieceLOf
  rw [hint_eq, hsplit]
  simp only [hg0, hg1, mul_zero, add_zero]
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiSh_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiSh_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_decompOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_decompOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
