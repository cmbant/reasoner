module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HeightUp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Close
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Tiny

/-!
# FIVE-U package E6, step 5c(iii): the width data of the true comb `ε'`

For the true heights `e = ε'` (`epsPrime`): `comb_theta` (the size of `θ = thetaOf ε'` on a window, for any widths satisfying the
window closeness), `eta_mid_close` (`|η_k² - η♯_k²| ≤ C log c/c` for `N/2 < k ≤ N`, from `coshm1_ge_II`, `coshm1_le_II` and
`arcosh_sq_lip`), and `epsPrime_close` (the closeness for all `k > N/2`, with `C = C(P)`).  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

set_option maxHeartbeats 1000000 in
/-- **Size of `θ` for arbitrary widths** with the window closeness `|e_k² - cmbW_k| ≤ C_η T xj1Of D.toOuterStripDatum(k)²`. -/
theorem comb_thetaOf (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K0 : ℝ, 0 ≤ K0 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ Cη : ℝ, 0 ≤ Cη → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → ∀ e : ℕ → ℝ,
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        |e k ^ 2 - cmbWOf D P c (k : ℝ)| ≤ Cη * (Real.log c / c) * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        e k ^ 2 = cmbWOf D P c (k : ℝ) * (1 + thetaOfD D P c e (k : ℝ))) ∧
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊,
        0 ≤ 1 + thetaOfD D P c e ((n : ℝ) + m) ∧ 0 ≤ 1 + thetaOfD D P c e ((n : ℝ) - m)) ∧
      |thetaOfD D P c e (n : ℝ)| ≤ 1 / 2 ∧
      |thetaOfD D P c e (n : ℝ)| ≤ K0 * Cη * (Real.log c / c) ∧
      thetaCostOf D P c n ⌊c / Real.log c⌋₊ (thetaOfD D P c e) ≤ K0 * Cη * (Real.log c / c) := by
  obtain ⟨Kθ, Kn, hKθ, hKn, htheta'⟩ := theta_sizeOf D P0 hν
  refine ⟨Kθ + Kn, by positivity, fun P hP Cη hCη => ?_⟩
  subst hP
  obtain ⟨c1t, hc1t, htheta⟩ := htheta' P rfl
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  set K : ℝ := (Kθ + Kn) * Cη with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max c1t (max (max (20 / P.ν0) (Real.exp (8 / P.ν0))) (max (16 * (K + 1) ^ 2) 3)), hc1t.trans (le_max_left _ _), ?_⟩
  intro c hc n hnN e hH
  simp only [max_le_iff] at hc
  obtain ⟨hct, ⟨hc12, hcexp⟩, hcK, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log c := by linarith
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨hE3, hpos, hθn, hcost⟩ := htheta c hct n hnN Cη e hCη hH
  have hsq : Real.log c ≤ 2 * Real.sqrt c := log_le_two_sqrt hc0
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hsc : 4 * (K + 1) ≤ Real.sqrt c := by
    have h16 : (4 * (K + 1)) ^ 2 ≤ c := by nlinarith only [hcK]
    exact Real.le_sqrt_of_sq_le h16
  have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hTs : T ≤ 2 / Real.sqrt c := by
    rw [hT, div_le_div_iff₀ hc0 hsc0]
    nlinarith only [hsq, hsqc, hsc0]
  have hKT : K * T ≤ 1 / 2 := by
    have h1 : K * T ≤ K * (2 / Real.sqrt c) := mul_le_mul_of_nonneg_left hTs hK0
    have h2 : K * (2 / Real.sqrt c) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hsc0]
      nlinarith only [hsc, hK0]
    linarith
  have hnT : |thetaOfD D P c e (n : ℝ)| ≤ K * T := by
    refine hθn.trans ?_
    rw [hK]; nlinarith only [hT0, hKθ, hKn, hCη, mul_nonneg hKn hCη, mul_nonneg hKθ hCη, mul_nonneg hT0 (mul_nonneg hKn hCη),
      mul_nonneg hT0 (mul_nonneg hKθ hCη)]
  refine ⟨hE3, hpos, hnT.trans hKT, hnT, ?_⟩
  refine hcost.trans ?_
  rw [hK]; nlinarith only [hT0, hKθ, hKn, hCη, mul_nonneg hKn hCη, mul_nonneg hKθ hCη, mul_nonneg hT0 (mul_nonneg hKn hCη),
      mul_nonneg hT0 (mul_nonneg hKθ hCη)]

theorem comb_theta (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K0 : ℝ, 0 ≤ K0 ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∀ Cη : ℝ, 0 ≤ Cη → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → ∀ e : ℕ → ℝ,
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        |e k ^ 2 - cmbW P c (k : ℝ)| ≤ Cη * (Real.log c / c) * xj1 P.toCutoffParams c (k : ℝ) ^ 2) →
      (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
        e k ^ 2 = cmbW P c (k : ℝ) * (1 + thetaOf P c e (k : ℝ))) ∧
      (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊,
        0 ≤ 1 + thetaOf P c e ((n : ℝ) + m) ∧ 0 ≤ 1 + thetaOf P c e ((n : ℝ) - m)) ∧
      |thetaOf P c e (n : ℝ)| ≤ 1 / 2 ∧
      |thetaOf P c e (n : ℝ)| ≤ K0 * Cη * (Real.log c / c) ∧
      thetaCost P c n ⌊c / Real.log c⌋₊ (thetaOf P c e) ≤ K0 * Cη * (Real.log c / c) := by
  obtain ⟨K0, hK0, h⟩ := comb_thetaOf virasoroOuterTipDatum P0 hν
  refine ⟨K0, hK0, fun P hP Cη hCη => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP Cη hCη
  refine ⟨c1, hc1, fun c hcc n hnN e hH => ?_⟩
  have hc0 : 0 < c := by linarith
  have hH' : ∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
      |e k ^ 2 - cmbWOf virasoroOuterTipDatum P c (k : ℝ)| ≤ Cη * (Real.log c / c) * xj1Of virasoroOuterTipDatum.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 := by
    intro k h1 h2; rw [cmbWOf_virasoro P hc0]; exact hH k h1 h2
  have hθ : thetaOfD virasoroOuterTipDatum P c e = thetaOf P c e := funext fun a => thetaOfD_virasoro P hc0 e a
  have h1 := hc c hcc n hnN e hH'
  simp only [cmbWOf_virasoro P hc0, hθ, thetaCostOf_virasoro P hc0] at h1
  exact h1

set_option maxHeartbeats 1000000 in
/-- **The true comb has the comparison widths** (`C = C(P)`): for `k > N_split/2`,
`ε'_k² ≤ 4 xj1Of D.toOuterStripDatum(k)²` (given `η_k < 1/4`) and `|ε'_k² - cmbW_k| ≤ C (log c/c) xj1Of D.toOuterStripDatum(k)²`. -/
theorem epsPrimeOf_close (D : UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → etaOf D P c k < 1 / 4) →
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        epsPrimeOf D P c k ^ 2 ≤ 4 * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) ∧
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        |epsPrimeOf D P c k ^ 2 - cmbWOf D.toOuterTipDatum P c (k : ℝ)| ≤ Cη * (Real.log c / c) * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) := by
  obtain ⟨ν1, hν1, Km1, hge⟩ := coshm1Of_ge_II D
  obtain ⟨ν2, hν2, Km2, hle⟩ := coshm1Of_le_II D
  have hk := kTip_pos
  refine ⟨min (min ν1 ν2) (kTip / 10), lt_min (lt_min hν1 hν2) (by positivity), fun ν => max (Km1 ν) (Km2 ν),
    fun P hνP hKP hCI => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans (min_le_right _ _)
  have hν1P : P.ν0 ≤ ν1 := hνP.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν2P : P.ν0 ≤ ν2 := hνP.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨c1g, hc1g, hgeP⟩ := hge P hν1P ((le_max_left _ _).trans hKP) hCI
  obtain ⟨C2, c1l, hC2, hc1l, hleP⟩ := hle P hν2P ((le_max_right _ _).trans hKP) hCI
  obtain ⟨C, hC, hhi'⟩ := UpperE8.high_closeOf D P.toCutoffParams hν
  obtain ⟨c1h, hc1h, hhi⟩ := hhi' P rfl
  obtain ⟨c1f, hc1f, hfar⟩ := etaOf_far D P hν
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max C C2, le_trans hC (le_max_left _ _), max (max (max c1g c1l) (max c1h c1f)) (max c1m (max (4 / P.ν0) ((16 * P.Kδ) ^ 2 + 1))),
    le_trans hc1g (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)), ?_⟩
  intro c hc hη
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg, hcl⟩, hch, hcf⟩, hcm, hc2, hcd⟩ := hc
  have hKd := P.Kδ_pos
  have hc1 : 1 < c := by nlinarith only [hcd, mul_pos (show 0 < 16 * P.Kδ by positivity) (show 0 < 16 * P.Kδ by positivity)]
  have hc0 : 0 < c := by linarith
  have hT : c ^ (-1 : ℝ) * Real.log c = Real.log c / c := by rw [Real.rpow_neg_one, inv_mul_eq_div]
  have hT0 : 0 ≤ Real.log c / c := by
    have : 0 ≤ Real.log c := Real.log_nonneg hc1.le
    positivity
  have hxj : ∀ k : ℕ, 0 ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 := fun k => sq_nonneg _
  have h2c : 2 / P.ν0 ≤ c := le_trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hν0.le) hc2
  have hNge := nsplit_ge P.toCutoffParams h2c
  set N : ℕ := Nsplit P.toCutoffParams c with hN
  have hN2 : 2 ≤ N := by
    have h4 : 4 ≤ P.ν0 * c := by have := (div_le_iff₀ hν0).mp hc2; linarith
    have : (2 : ℝ) ≤ N := by linarith only [hNge.2, h4]
    exact_mod_cast this
  have hk2 : ∀ k : ℕ, N / 2 + 1 ≤ k → 2 ≤ k := fun k hk => by omega
  have hid : ∀ k : ℕ, epsPrimeOf D P c k ^ 2 - cmbWOf D.toOuterTipDatum P c (k : ℝ) =
      xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 * (etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2) := fun k => by
    rw [epsPrimeOf_eq D]; unfold cmbWOf; ring
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h1 := hη k (hk2 k hk)
    have h0 : 0 ≤ etaOf D P c k := etaOfCoshm1_nonneg _
    rw [epsPrimeOf_eq D, mul_pow]
    have : etaOf D P c k ^ 2 ≤ 4 := by nlinarith only [h1, h0]
    nlinarith only [mul_le_mul_of_nonneg_right this (hxj k)]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk; omega : 1 ≤ k)
    have hq : |etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2| ≤ max C C2 * (Real.log c / c) := by
      by_cases hkN : k ≤ N
      · have hlt : N < 2 * k := by have := hk; omega
        have hxs : xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := (hm c hcm).2 (k : ℝ) hk1
        have hδ0 := delta_pos P.toCutoffParams hc1
        have hδ1 := (delta_lt_quarter P.toCutoffParams hcd).le
        have hB := (coshm1II_facts P hc1 hxs hδ0 hδ1).1
        have h1 := hgeP c hcg k hlt hkN
        have h3 := hleP c hcl k hlt hkN
        rw [hT] at h3
        set A := coshm1Of D P c k with hA
        set B := coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) with hBdef
        have hA0 : 0 < A := lt_of_lt_of_le hB h1
        have he : etaOf D P c k = Real.arcosh (1 + A) / (2 * π) := by
          unfold etaOf etaOfCoshm1; rw [max_eq_left hA0.le]
        have hs : etaSharpOf D.toOuterTipDatum P c (k : ℝ) = Real.arcosh (1 + B) / (2 * π) := rfl
        have hlip := UpperE8.arcosh_sq_lip hA0 hB
        have hpi := Real.pi_gt_three
        have hpi2 : 0 < (2 * π) ^ 2 := by positivity
        have e1 : etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 =
            (Real.arcosh (1 + A) ^ 2 - Real.arcosh (1 + B) ^ 2) / (2 * π) ^ 2 := by
          rw [he, hs, div_pow, div_pow]; ring
        rw [e1, abs_div, abs_of_pos hpi2, div_le_iff₀ hpi2]
        have h4 : |A - B| = A - B := abs_of_nonneg (by linarith)
        rw [h4] at hlip
        have hmax : C2 * (Real.log c / c) ≤ max C C2 * (Real.log c / c) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hT0
        have hm0 : 0 ≤ max C C2 * (Real.log c / c) := mul_nonneg (le_trans hC (le_max_left _ _)) hT0
        have h36 : 36 ≤ (2 * π) ^ 2 := by nlinarith only [hpi]
        nlinarith only [hlip, h3, hmax, hm0, mul_le_mul_of_nonneg_left h36 hm0]
      · by_cases h2 : k ≤ 2 * N
        · have hh := hhi c hch k (by omega) h2
          rw [hT] at hh
          refine hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)
        · obtain ⟨hX, hel⟩ := hfar c hcf k (by omega)
          have hceq : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) = chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := by unfold chiTildeOf; rw [ite_eq_right (not_le.mpr (by exact_mod_cast (by omega : 2 * Nsplit P.toCutoffParams c < k)))]
          have : etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 = 0 := by
            rw [hel]; unfold etaSharpOf; rw [hceq]; ring
          rw [this, abs_zero]
          exact mul_nonneg (le_trans hC (le_max_left _ _)) hT0
    rw [hid k, abs_mul, abs_of_nonneg (hxj k)]
    calc xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 * |etaOf D P c k ^ 2 - etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2|
        ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 * (max C C2 * (Real.log c / c)) :=
          mul_le_mul_of_nonneg_left hq (hxj k)
      _ = _ := by ring

/-- **The true comb has the comparison widths** (Virasoro specialisation). -/
theorem epsPrime_close :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4) →
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        epsPrime P c k ^ 2 ≤ 4 * xj1 P.toCutoffParams c (k : ℝ) ^ 2) ∧
      (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k →
        |epsPrime P c k ^ 2 - cmbW P c (k : ℝ)| ≤ Cη * (Real.log c / c) * xj1 P.toCutoffParams c (k : ℝ) ^ 2) := by
  obtain ⟨νs, hνs, Km, h⟩ := epsPrimeOf_close virasoroUpperDatum
  refine ⟨min νs (kTip / 10), lt_min hνs (by have := kTip_pos; positivity), Km, fun P hν hK hCI => ?_⟩
  obtain ⟨Cη, hCη, c1, hc1, hc⟩ := h P (hν.trans (min_le_left _ _)) hK hCI
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P.toCutoffParams (hν.trans (min_le_right _ _))
  refine ⟨Cη, hCη, max (max c1 c1m) (4 / P.ν0 + 1), le_trans hc1 ((le_max_left _ _).trans (le_max_left _ _)), fun c hcc hη => ?_⟩
  have hc1' : c1 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hcc
  have hcm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hcc
  have hc4 : 4 / P.ν0 + 1 ≤ c := (le_max_right _ _).trans hcc
  have hν0 := P.toCutoffParams.ν0_pos
  have h4p : 0 < 4 / P.ν0 := by positivity
  have hc0 : 0 < c := by linarith
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have h4 : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp (by linarith : 4 / P.ν0 ≤ c)
      linarith
    have h2ν : 2 / P.ν0 ≤ c := by
      have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
      linarith
    have h2 : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
      have := (nsplit_ge P.toCutoffParams h2ν).2
      linarith
    exact_mod_cast h2
  have heq_eta : ∀ k : ℕ, 2 ≤ k → etaOf virasoroUpperDatum P c k = eta P c k := by
    intro k hk2
    have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hsh : xiStar ≤ chiSh P.toCutoffParams c (k : ℝ) :=
      (chiSh_spec_half P.toCutoffParams hc0 (by linarith)).1.le
    unfold etaOf eta
    by_cases hkN : k ≤ Nsplit P.toCutoffParams c
    · rw [coshm1Of_virasoro_mid P c hsh (hm c hcm k hk2 hkN).1.le]
    · unfold coshm1Of coshm1; split_ifs <;> rfl
  have heq_eps : ∀ k : ℕ, 2 ≤ k → epsPrimeOf virasoroUpperDatum P c k = epsPrime P c k := by
    intro k hk2; unfold epsPrimeOf epsPrime; rw [heq_eta k hk2]; rfl
  obtain ⟨h1, h2⟩ := hc c hc1' (fun k hk2 => by rw [heq_eta k hk2]; exact hη k hk2)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hk2 : 2 ≤ k := by omega
    have h1' := h1 k hk
    rwa [heq_eps k hk2] at h1'
  · have hk2 : 2 ≤ k := by omega
    have h2' := h2 k hk
    rwa [heq_eps k hk2, virasoroUpperDatum_toOuterTipDatum, cmbWOf_virasoro P hc0] at h2'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.comb_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_theta

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.epsPrime_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsPrime_close

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
