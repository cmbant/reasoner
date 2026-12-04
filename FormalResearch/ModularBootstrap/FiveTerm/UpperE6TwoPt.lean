module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCombAmpPos
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6EpsComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6SmallK
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6PhaseMc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6NodeCont

/-!
# FIVE-U package E6, step 5c(iv): the two-sided asymptotic at a non-node point

`two_sided_point`: at every `x ≥ x_split` that is not a node,
`|u e^{cL}/(combAmp (1 + ε_tip)) - (1 + coshm1II - cos(2π M_c(x) + π/2))| ≤ C' c⁻¹ log c`, with `C' = C'(P, C_e)`
chosen after `P` and the E1 constant `C_e` (the comb of the true heights `ε'`, `log_assembly` with the small-`k` block,
`exp_assembly`, `phase_mc`).  The E1 data of the heights is a hypothesis.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

/-- The widths of the true comb, with the two unused slots `k < 2` zeroed. -/
noncomputable def epsW (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ := if k < 2 then 0 else epsPrime P c k

lemma BDw_epsW (P : UpperParams) (c d : ℝ) (b : ℂ) : BDw P c d (epsW P c) b = BD P c d b := by
  unfold BDw BD epsW
  congr 2

/-- The widths of the true comb over `D`, with the two unused slots `k < 2` zeroed. -/
noncomputable def epsWOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  if k < 2 then 0 else epsPrimeOf D P c k

lemma BDwOf_epsWOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) (b : ℂ) :
    BDwOf D.toOuterTipDatum P c d (epsWOf D P c) b = BDOf D P c d b := by
  unfold BDwOf BDOf epsWOf
  congr 2

set_option maxHeartbeats 2000000 in
theorem two_sided_pointOf (D : UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, 0 ≤ Ce →
      (∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
        (∀ k : ℕ, 2 ≤ k → etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) ∧
        (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c)) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ Dd : ℝ, 0 < Dd → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
        |d| ≤ Dd * c ^ (-(4 / 3) : ℝ) * Real.log c →
        ∀ x : ℝ, xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
        (∀ k : ℕ, x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
        (∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
          chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
          Real.cos (2 * π * ((chiTildeOf D.toOuterTipDatum P.toCutoffParams c n - x) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n)) ≠ 1) →
        |uProfOf D P c d x * Real.exp (c * Lfun x) / (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤ C' * (c⁻¹ * Real.log c) := by
  obtain ⟨νs0, hνs0, Km0, hcl⟩ := epsPrimeOf_close D
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), min_le_right _ _, Km0, fun P hνP hKP hCI Ce hCe hE => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans (min_le_right _ _)
  have hν0' : P.ν0 ≤ νs0 := hνP.trans (min_le_left _ _)
  set P0 := P.toCutoffParams with hP0
  obtain ⟨Cη, hCη, c1e, hc1e, hclose⟩ := hcl P hν0' hKP hCI
  obtain ⟨K, Cθ, Kq, hK, hCθ, hKq, hA'⟩ := log_assemblyOf D.toOuterTipDatum P0 hν 1 zero_le_one
  obtain ⟨K0, hK0, hth'⟩ := comb_thetaOf D.toOuterTipDatum P0 hν
  obtain ⟨Ke, hKe, hex'⟩ := exp_assemblyOf D.toOuterTipDatum P0 hν
  obtain ⟨Ks, rg, hKs, hrg, hsm'⟩ := small_sumOf D P0 hν
  obtain ⟨Kp, c1p, hKp, hc1p, hph⟩ := phase_mcOf D.toOuterTipDatum P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D.toOuterTipDatum P0 hν
  obtain ⟨ce, hce1, hce⟩ := epsTip_le_one_far hrx
  obtain ⟨Q, c1q, hQ, hc1q, hchi⟩ := chi1Of_close D.toOuterTipDatum P0
  obtain ⟨cl, hcl1, hcl'⟩ := lam_le_of_large (show 0 < rx / (2 * (Q + 1)) by positivity)
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P0 hν
  obtain ⟨c1a, hc1a, haT⟩ := aTildeOf_spec D.toOuterTipDatum P0 hν
  set E : ℝ := K + 2 * (K0 * Cη) + Cθ * (K0 * Cη) + Kq * ((1 + Ce) * Ks) with hE'
  have hE0 : 0 ≤ E := by positivity
  refine ⟨Ke * (1 + E) + Kp, by positivity, fun Dd hDd => ?_⟩
  obtain ⟨c1A, hc1A, hA⟩ := hA' P rfl
  obtain ⟨c1T, hc1T, hth⟩ := hth' P rfl Cη hCη
  obtain ⟨c1X, hc1X, hex⟩ := hex' P rfl
  obtain ⟨c1S, hc1S, hsm⟩ := hsm' Ce hCe P rfl
  obtain ⟨c1E, hE1⟩ := hE
  have hν0 : 0 < P.ν0 := P0.ν0_pos
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max c1A c1T) (max c1S c1X)) (max (max c1e c1E) (max c1x c1q)))
    (max (max (max cl c1m) (max c1a c1p)) (max (max (max (16 * (E + 1) ^ 2) (4 * Dd ^ 2)) (max (10 ^ 6) ((16 * P.Kδ) ^ 2 + 1)))
    (max (20 / P.ν0 + 2 + Real.exp (8 / P.ν0)) 3))), fun c hc d hd x hx hne hcos => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcA, hcT⟩, ⟨hcS, hcX⟩⟩, ⟨⟨hce', hcE⟩, ⟨hcx, hcq⟩⟩⟩, ⟨⟨⟨hccl, hcm⟩, ⟨hca, hcp⟩⟩, ⟨⟨⟨hcEE, hcDd⟩, ⟨hc6, hcd⟩⟩, ⟨hc4big, hc3⟩⟩⟩⟩ := hc
  have hc12 : 20 / P.ν0 ≤ c := by linarith [Real.exp_pos (8 / P.ν0)]
  have hcexp : Real.exp (8 / P.ν0) ≤ c := by linarith [show 0 ≤ 20 / P.ν0 by positivity]
  have hc4 : 4 / P.ν0 + 2 ≤ c := by
    have : 4 / P.ν0 ≤ 20 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith [Real.exp_pos (8 / P.ν0)]
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  have hcinv : c⁻¹ * Real.log c = T := by rw [hT, inv_mul_eq_div]
  -- smallness of `T` and of `d`
  have hsq : Real.log c ≤ 2 * Real.sqrt c := log_le_two_sqrt hc0
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hsc : 4 * (E + 1) ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcEE])
  have hsDd : 2 * Dd ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcDd])
  have hTs : T ≤ 2 / Real.sqrt c := by
    rw [hT, div_le_div_iff₀ hc0 hsc0]; nlinarith only [hsq, hsqc, hsc0]
  have hET : E * T ≤ 1 / 2 := by
    have h1 : E * T ≤ E * (2 / Real.sqrt c) := mul_le_mul_of_nonneg_left hTs hE0
    have h2 : E * (2 / Real.sqrt c) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hsc0]; nlinarith only [hsc, hE0]
    linarith
  have hdc : |d| ≤ c ^ (-(1 / 3) : ℝ) := by
    refine hd.trans ?_
    have h43 : c ^ (-(4 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have hq0 : 0 ≤ c ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
    have : Dd * Real.log c ≤ c := by
      nlinarith only [hsq, hsqc, hsDd, hDd, hsc0]
    calc Dd * c ^ (-(4 / 3) : ℝ) * Real.log c = c ^ (-(1 / 3) : ℝ) * (c⁻¹ * (Dd * Real.log c)) := by rw [h43]; ring
      _ ≤ c ^ (-(1 / 3) : ℝ) * (c⁻¹ * c) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hq0
      _ = c ^ (-(1 / 3) : ℝ) := by rw [inv_mul_cancel₀ hc0.ne']; ring
  have hd100 : |d| ≤ 1 / 100 := by
    refine hdc.trans ?_
    have h100 : (100 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) ≤ c ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hc6 (by norm_num)
      have h2 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) = 100 := by
        rw [show ((10 : ℝ) ^ 6) = (100 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    rw [Real.rpow_neg hc0.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h100
    simpa using this
  -- the point
  have h2c : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 + 2 := by
      have : 0 ≤ 2 / P.ν0 := by positivity
      have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
      linarith
    linarith
  have hNge := nsplit_ge P.toCutoffParams h2c
  have hN2 : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have h4 : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp (by linarith : 4 / P.ν0 ≤ c); linarith
    have := hNge.2
    linarith
  obtain ⟨ha1, haχ, haN⟩ := haT c hca x hx
  set a : ℝ := aTildeOf D.toOuterTipDatum P.toCutoffParams c x with ha
  set n : ℕ := ⌊a + 1 / 2⌋₊ with hn
  have hn1 : (n : ℝ) ≤ a + 1 / 2 := Nat.floor_le (by linarith)
  have hn2 : a + 1 / 2 < n + 1 := Nat.lt_floor_add_one _
  have han : |a - n| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hnN : (Nsplit P.toCutoffParams c : ℝ) ≤ n := by
    have : Nsplit P.toCutoffParams c ≤ n := Nat.le_floor (by linarith)
    exact_mod_cast this
  have hmono := (hm c hcm).1
  have hx1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x := by
    rw [← haχ]; exact hmono (mem_Ici.2 (by linarith)) (mem_Ici.2 ha1) (by linarith)
  have hx2 : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) := by
    rw [← haχ]; exact hmono (mem_Ici.2 ha1) (mem_Ici.2 (by linarith)) (by linarith)
  have hcosn := hcos n hnN hx1 hx2
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := delta_lt_quarter P.toCutoffParams hcd
  have hxξ : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  -- the E1 data of the heights
  obtain ⟨hw8, hη1, hη2⟩ := hE1 c hcE
  have h0 : ∀ k : ℕ, 2 ≤ k → 0 ≤ epsPrimeOf D P c k := fun k hk => (hw8 k hk).2.1
  have h8 : ∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8 := fun k hk => (hw8 k hk).2.2
  have hηlt : ∀ k : ℕ, 2 ≤ k → etaOf D P c k < 1 / 4 := fun k hk => (hw8 k hk).1
  obtain ⟨hE1c, hHc⟩ := hclose c hce' hηlt
  obtain ⟨hgap, hS1, hS2⟩ := hsm c hcS hη1 hη2 x hx
  have hepsW : ∀ k : ℕ, 2 ≤ k → epsWOf D P c k = epsPrimeOf D P c k := fun k hk => by unfold epsWOf; simp [show ¬(k < 2) by omega]
  set N : ℕ := Nsplit P.toCutoffParams c with hN
  have hlog0 : 0 < Real.log c := by linarith
  have hN1 : P.ν0 * c - 1 < (N : ℝ) := by
    unfold Nsplit at hN; rw [hN]; exact Nat.sub_one_lt_floor _
  have hνc : 20 ≤ P.ν0 * c := by have := (div_le_iff₀ hν0).mp hc12; linarith
  have hjle : ((⌊c / Real.log c⌋₊ : ℕ) : ℝ) ≤ c / Real.log c := Nat.floor_le (by positivity)
  have hjn : ((⌊c / Real.log c⌋₊ : ℕ) : ℝ) ≤ P.ν0 * c / 8 := by
    have h8' : 8 / P.ν0 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hcexp
    have : c / Real.log c ≤ P.ν0 * c / 8 := by
      rw [div_le_iff₀ hlog0]
      have : 8 ≤ Real.log c * P.ν0 := by rwa [div_le_iff₀ hν0] at h8'
      nlinarith only [this, hc0]
    linarith
  have hnN' : N ≤ n := by exact_mod_cast hnN
  have hN2n : 2 ≤ N := by exact_mod_cast hN2
  have hlow : N / 2 + 1 ≤ n - ⌊c / Real.log c⌋₊ := by
    have h1 : (N / 2 + 1 + ⌊c / Real.log c⌋₊ : ℕ) ≤ n := by
      have : ((N / 2 + 1 + ⌊c / Real.log c⌋₊ : ℕ) : ℝ) ≤ n := by
        have h2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          have : 2 * (N / 2) ≤ N := by omega
          have : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
          linarith
        push_cast
        have : (N : ℝ) ≤ n := hnN
        nlinarith only [h2, hjn, hN1, hνc, this]
      exact_mod_cast this
    omega
  obtain ⟨hE3, hpos, hθh, hθT, hcost⟩ := hth c hcT n hnN (epsWOf D P c) (fun k hk1 _ => by
    rw [hepsW k (by omega)]; exact hHc k (by omega))
  have hE0w : ∀ k : ℕ, k < N / 2 + 1 → |epsWOf D P c k| ≤ 1 / 8 := by
    intro k hk
    by_cases hk2 : k < 2
    · unfold epsWOf; simp [hk2]
    · rw [hepsW k (by omega), abs_of_nonneg (h0 k (by omega))]; exact h8 k (by omega)
  have hS1w : ∑ k ∈ Finset.Icc 2 (N / 2), epsWOf D P c k ^ 2 / (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2 ≤
      (1 + Ce) * Ks / c := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k hk => ?_))) hS1
    rw [hepsW k (Finset.mem_Icc.mp hk).1]
  have hS2w : ∑ k ∈ Finset.Icc 2 (N / 2), epsWOf D P c k ^ 2 / (1 + (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) ^ 2) ≤
      (1 + Ce) * Ks / c := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k hk => ?_))) hS2
    rw [hepsW k (Finset.mem_Icc.mp hk).1]
  have hE1w : ∀ k : ℕ, N / 2 + 1 ≤ k → epsWOf D P c k ^ 2 ≤ 4 * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 := by
    intro k hk
    rw [hepsW k (by omega)]; exact hE1c k hk
  -- the log assembly
  obtain ⟨r, hr0, hBD, hlog⟩ := hA c hcA d hd100 (by simpa using hdc) x hx n hnN hx1 hx2 hcosn (epsWOf D P c)
    (thetaOfD D.toOuterTipDatum P c (epsWOf D P c)) ((1 + Ce) * Ks / c) hE0w hS1w hS2w hE1w hE3 hθh hpos hne
  have h1c : c⁻¹ ≤ T := by
    rw [hT, inv_eq_one_div]; exact div_le_div_of_nonneg_right hlogc hc0.le
  have hSc : (1 + Ce) * Ks / c ≤ (1 + Ce) * Ks * T := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1c (by positivity)
  have hεle : K * T + 2 * |thetaOfD D.toOuterTipDatum P c (epsWOf D P c) (n : ℝ)| + Cθ * thetaCostOf D.toOuterTipDatum P c n ⌊c / Real.log c⌋₊
      (thetaOfD D.toOuterTipDatum P c (epsWOf D P c)) + Kq * ((1 + Ce) * Ks / c) ≤ E * T := by
    have h1 := mul_le_mul_of_nonneg_left hcost hCθ
    have h2 := mul_le_mul_of_nonneg_left hSc hKq
    rw [hE']
    nlinarith only [hθT, hcost, hCθ, hT0, h1, h2]
  have hε0 : 0 ≤ E * T := by positivity
  have hε1 : E * T ≤ 1 := by linarith
  set L : ℝ := Real.log r - thetaPotOf D.toOuterStripDatum P.toCutoffParams c x with hLdef
  obtain ⟨hLpos, hLb⟩ := hex c hcX x hx a n (by simpa using hnN) haχ han L (E * T) hε0 hε1
    (by rw [hLdef]; exact (hlog.trans hεle))
  have hxi : xiStar < x := by linarith
  obtain ⟨hTp, hTe⟩ := TXi_pos_exp hxi
  have heps0 : 0 ≤ epsTip c x := epsTip_nonneg hxi hc0
  set G : ℝ := 2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x) with hG
  have hG0 : 0 < G := by
    have : 0 < TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hTp _
    rw [hG]; positivity
  have hchi1 : chi1Of D.toOuterTipDatum P.toCutoffParams c d < x := by
    have hch := (hchi c hcq d hd100).2
    have hlam := hcl' c hccl
    have : Q * lam c ≤ rx / 2 := by
      have h1 : Q * lam c ≤ Q * (rx / (2 * (Q + 1))) := mul_le_mul_of_nonneg_left hlam hQ
      have h2 : Q * (rx / (2 * (Q + 1))) ≤ rx / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hrx, hQ]
      linarith
    linarith
  obtain ⟨r', hr'0, hBD', hu⟩ := uProfOf_potential D P hc0 d h0 h8 hδ0 hδ1 hxi.le hchi1
  have hr'r : r' = r := by
    have h1 : ((r' : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
      rw [← hBD', ← hBD, BDwOf_epsWOf D]
    exact_mod_cast h1
  have hexpL : Real.exp L = r * Real.exp (-thetaPotOf D.toOuterStripDatum P.toCutoffParams c x) := by
    rw [hLdef, sub_eq_add_neg, Real.exp_add, Real.exp_log hr0]
  have hcomb : combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x =
      2 * ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * TXi x ^ (-(3 / 2) : ℝ) := rfl
  have hFn : 0 < ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ := by
    have h := combAmpOf_pos D hδ0 (by linarith) hxi
    rw [hcomb] at h
    have h2 : 0 < TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hTp _
    by_contra hneg
    have : ‖fDelta D.Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ ≤ 0 := not_lt.mp hneg
    nlinarith only [h, h2, this]
  have hratio : uProfOf D P c d x * Real.exp (c * Lfun x) / (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) =
      Real.exp L / G := by
    rw [hu, hr'r, hcomb, hexpL, hG]
    field_simp
  have hph' := hph c hcp a haN
  rw [haχ] at hph'
  have hKpT : Kp / c ≤ Kp * T := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1c hKp
  rw [hratio]
  have h1 := abs_le.mp hLb
  have h2 := abs_le.mp hph'
  have hcT' : c⁻¹ * Real.log c = T := hcinv
  rw [hcT', abs_le]
  have hLb' : Real.exp L / G - (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋))) ≤ Ke * (T + E * T) ∧
      -(Ke * (T + E * T)) ≤ Real.exp L / G - (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋))) := by
    exact ⟨h1.2, h1.1⟩
  constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hKpT]

set_option maxHeartbeats 2000000 in
theorem two_sided_point :
    ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, 0 ≤ Ce →
      (∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
        (∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) ∧
        (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c)) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
        |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
        ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
        (∀ k : ℕ, x ≠ chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
        (∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
          chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
          Real.cos (2 * π * ((chiTilde P.toCutoffParams c n - x) / deriv (chiTilde P.toCutoffParams c) n)) ≠ 1) →
        |uProf P c d x * Real.exp (c * Lfun x) / (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2))| ≤ C' * (c⁻¹ * Real.log c) := by
  obtain ⟨νs0, hνs0, Km0, hcl⟩ := epsPrime_close
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), min_le_right _ _, Km0, fun P hνP hKP hCI Ce hCe hE => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans (min_le_right _ _)
  have hν0' : P.ν0 ≤ νs0 := hνP.trans (min_le_left _ _)
  set P0 := P.toCutoffParams with hP0
  obtain ⟨Cη, hCη, c1e, hc1e, hclose⟩ := hcl P hν0' hKP hCI
  obtain ⟨K, Cθ, Kq, hK, hCθ, hKq, hA'⟩ := log_assembly P0 hν 1 zero_le_one
  obtain ⟨K0, hK0, hth'⟩ := comb_theta P0 hν
  obtain ⟨Ke, hKe, hex'⟩ := exp_assembly P0 hν
  obtain ⟨Ks, rg, hKs, hrg, hsm'⟩ := small_sum P0 hν
  obtain ⟨Kp, c1p, hKp, hc1p, hph⟩ := phase_mc P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_ge P0 hν
  obtain ⟨ce, hce1, hce⟩ := epsTip_le_one_far hrx
  obtain ⟨Q, c1q, hQ, hc1q, hchi⟩ := chi1_close P0
  obtain ⟨cl, hcl1, hcl'⟩ := lam_le_of_large (show 0 < rx / (2 * (Q + 1)) by positivity)
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTilde_mono P0 hν
  obtain ⟨c1a, hc1a, haT⟩ := aTilde_spec P0 hν
  set E : ℝ := K + 2 * (K0 * Cη) + Cθ * (K0 * Cη) + Kq * ((1 + Ce) * Ks) with hE'
  have hE0 : 0 ≤ E := by positivity
  refine ⟨Ke * (1 + E) + Kp, by positivity, fun D hD => ?_⟩
  obtain ⟨c1A, hc1A, hA⟩ := hA' P rfl
  obtain ⟨c1T, hc1T, hth⟩ := hth' P rfl Cη hCη
  obtain ⟨c1X, hc1X, hex⟩ := hex' P rfl
  obtain ⟨c1S, hc1S, hsm⟩ := hsm' Ce hCe P rfl
  obtain ⟨c1E, hE1⟩ := hE
  have hν0 : 0 < P.ν0 := P0.ν0_pos
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max c1A c1T) (max c1S c1X)) (max (max c1e c1E) (max c1x c1q)))
    (max (max (max cl c1m) (max c1a c1p)) (max (max (max (16 * (E + 1) ^ 2) (4 * D ^ 2)) (max (10 ^ 6) ((16 * P.Kδ) ^ 2 + 1)))
    (max (20 / P.ν0 + 2 + Real.exp (8 / P.ν0)) 3))), fun c hc d hd x hx hne hcos => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcA, hcT⟩, ⟨hcS, hcX⟩⟩, ⟨⟨hce', hcE⟩, ⟨hcx, hcq⟩⟩⟩, ⟨⟨⟨hccl, hcm⟩, ⟨hca, hcp⟩⟩, ⟨⟨⟨hcEE, hcD⟩, ⟨hc6, hcd⟩⟩, ⟨hc4big, hc3⟩⟩⟩⟩ := hc
  have hc12 : 20 / P.ν0 ≤ c := by linarith [Real.exp_pos (8 / P.ν0)]
  have hcexp : Real.exp (8 / P.ν0) ≤ c := by linarith [show 0 ≤ 20 / P.ν0 by positivity]
  have hc4 : 4 / P.ν0 + 2 ≤ c := by
    have : 4 / P.ν0 ≤ 20 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith [Real.exp_pos (8 / P.ν0)]
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  set T : ℝ := Real.log c / c with hT
  have hT0 : 0 ≤ T := by positivity
  have hcinv : c⁻¹ * Real.log c = T := by rw [hT, inv_mul_eq_div]
  -- smallness of `T` and of `d`
  have hsq : Real.log c ≤ 2 * Real.sqrt c := log_le_two_sqrt hc0
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hsc : 4 * (E + 1) ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcEE])
  have hsD : 2 * D ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith only [hcD])
  have hTs : T ≤ 2 / Real.sqrt c := by
    rw [hT, div_le_div_iff₀ hc0 hsc0]; nlinarith only [hsq, hsqc, hsc0]
  have hET : E * T ≤ 1 / 2 := by
    have h1 : E * T ≤ E * (2 / Real.sqrt c) := mul_le_mul_of_nonneg_left hTs hE0
    have h2 : E * (2 / Real.sqrt c) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hsc0]; nlinarith only [hsc, hE0]
    linarith
  have hdc : |d| ≤ c ^ (-(1 / 3) : ℝ) := by
    refine hd.trans ?_
    have h43 : c ^ (-(4 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have hq0 : 0 ≤ c ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
    have : D * Real.log c ≤ c := by
      nlinarith only [hsq, hsqc, hsD, hD, hsc0]
    calc D * c ^ (-(4 / 3) : ℝ) * Real.log c = c ^ (-(1 / 3) : ℝ) * (c⁻¹ * (D * Real.log c)) := by rw [h43]; ring
      _ ≤ c ^ (-(1 / 3) : ℝ) * (c⁻¹ * c) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hq0
      _ = c ^ (-(1 / 3) : ℝ) := by rw [inv_mul_cancel₀ hc0.ne']; ring
  have hd100 : |d| ≤ 1 / 100 := by
    refine hdc.trans ?_
    have h100 : (100 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) ≤ c ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hc6 (by norm_num)
      have h2 : ((10 : ℝ) ^ 6) ^ (1 / 3 : ℝ) = 100 := by
        rw [show ((10 : ℝ) ^ 6) = (100 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    rw [Real.rpow_neg hc0.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h100
    simpa using this
  -- the point
  have h2c : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 + 2 := by
      have : 0 ≤ 2 / P.ν0 := by positivity
      have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
      linarith
    linarith
  have hNge := nsplit_ge P.toCutoffParams h2c
  have hN2 : (2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have h4 : 4 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp (by linarith : 4 / P.ν0 ≤ c); linarith
    have := hNge.2
    linarith
  obtain ⟨ha1, haχ, haN⟩ := haT c hca x hx
  set a : ℝ := aTilde P.toCutoffParams c x with ha
  set n : ℕ := ⌊a + 1 / 2⌋₊ with hn
  have hn1 : (n : ℝ) ≤ a + 1 / 2 := Nat.floor_le (by linarith)
  have hn2 : a + 1 / 2 < n + 1 := Nat.lt_floor_add_one _
  have han : |a - n| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hnN : (Nsplit P.toCutoffParams c : ℝ) ≤ n := by
    have : Nsplit P.toCutoffParams c ≤ n := Nat.le_floor (by linarith)
    exact_mod_cast this
  have hmono := (hm c hcm).1
  have hx1 : chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x := by
    rw [← haχ]; exact hmono (mem_Ici.2 (by linarith)) (mem_Ici.2 ha1) (by linarith)
  have hx2 : x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) := by
    rw [← haχ]; exact hmono (mem_Ici.2 ha1) (mem_Ici.2 (by linarith)) (by linarith)
  have hcosn := hcos n hnN hx1 hx2
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := delta_lt_quarter P.toCutoffParams hcd
  have hxξ : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  -- the E1 data of the heights
  obtain ⟨hw8, hη1, hη2⟩ := hE1 c hcE
  have h0 : ∀ k : ℕ, 2 ≤ k → 0 ≤ epsPrime P c k := fun k hk => (hw8 k hk).2.1
  have h8 : ∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8 := fun k hk => (hw8 k hk).2.2
  have hηlt : ∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 := fun k hk => (hw8 k hk).1
  obtain ⟨hE1c, hHc⟩ := hclose c hce' hηlt
  obtain ⟨hgap, hS1, hS2⟩ := hsm c hcS hη1 hη2 x hx
  have hepsW : ∀ k : ℕ, 2 ≤ k → epsW P c k = epsPrime P c k := fun k hk => by unfold epsW; simp [show ¬(k < 2) by omega]
  set N : ℕ := Nsplit P.toCutoffParams c with hN
  have hlog0 : 0 < Real.log c := by linarith
  have hN1 : P.ν0 * c - 1 < (N : ℝ) := by
    unfold Nsplit at hN; rw [hN]; exact Nat.sub_one_lt_floor _
  have hνc : 20 ≤ P.ν0 * c := by have := (div_le_iff₀ hν0).mp hc12; linarith
  have hjle : ((⌊c / Real.log c⌋₊ : ℕ) : ℝ) ≤ c / Real.log c := Nat.floor_le (by positivity)
  have hjn : ((⌊c / Real.log c⌋₊ : ℕ) : ℝ) ≤ P.ν0 * c / 8 := by
    have h8' : 8 / P.ν0 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hcexp
    have : c / Real.log c ≤ P.ν0 * c / 8 := by
      rw [div_le_iff₀ hlog0]
      have : 8 ≤ Real.log c * P.ν0 := by rwa [div_le_iff₀ hν0] at h8'
      nlinarith only [this, hc0]
    linarith
  have hnN' : N ≤ n := by exact_mod_cast hnN
  have hN2n : 2 ≤ N := by exact_mod_cast hN2
  have hlow : N / 2 + 1 ≤ n - ⌊c / Real.log c⌋₊ := by
    have h1 : (N / 2 + 1 + ⌊c / Real.log c⌋₊ : ℕ) ≤ n := by
      have : ((N / 2 + 1 + ⌊c / Real.log c⌋₊ : ℕ) : ℝ) ≤ n := by
        have h2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          have : 2 * (N / 2) ≤ N := by omega
          have : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
          linarith
        push_cast
        have : (N : ℝ) ≤ n := hnN
        nlinarith only [h2, hjn, hN1, hνc, this]
      exact_mod_cast this
    omega
  obtain ⟨hE3, hpos, hθh, hθT, hcost⟩ := hth c hcT n hnN (epsW P c) (fun k hk1 _ => by
    rw [hepsW k (by omega)]; exact hHc k (by omega))
  have hE0w : ∀ k : ℕ, k < N / 2 + 1 → |epsW P c k| ≤ 1 / 8 := by
    intro k hk
    by_cases hk2 : k < 2
    · unfold epsW; simp [hk2]
    · rw [hepsW k (by omega), abs_of_nonneg (h0 k (by omega))]; exact h8 k (by omega)
  have hS1w : ∑ k ∈ Finset.Icc 2 (N / 2), epsW P c k ^ 2 / (x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 ≤
      (1 + Ce) * Ks / c := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k hk => ?_))) hS1
    rw [hepsW k (Finset.mem_Icc.mp hk).1]
  have hS2w : ∑ k ∈ Finset.Icc 2 (N / 2), epsW P c k ^ 2 / (1 + (x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2) ≤
      (1 + Ce) * Ks / c := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k hk => ?_))) hS2
    rw [hepsW k (Finset.mem_Icc.mp hk).1]
  have hE1w : ∀ k : ℕ, N / 2 + 1 ≤ k → epsW P c k ^ 2 ≤ 4 * xj1 P.toCutoffParams c (k : ℝ) ^ 2 := by
    intro k hk
    rw [hepsW k (by omega)]; exact hE1c k hk
  -- the log assembly
  obtain ⟨r, hr0, hBD, hlog⟩ := hA c hcA d hd100 (by simpa using hdc) x hx n hnN hx1 hx2 hcosn (epsW P c)
    (thetaOf P c (epsW P c)) ((1 + Ce) * Ks / c) hE0w hS1w hS2w hE1w hE3 hθh hpos hne
  have h1c : c⁻¹ ≤ T := by
    rw [hT, inv_eq_one_div]; exact div_le_div_of_nonneg_right hlogc hc0.le
  have hSc : (1 + Ce) * Ks / c ≤ (1 + Ce) * Ks * T := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1c (by positivity)
  have hεle : K * T + 2 * |thetaOf P c (epsW P c) (n : ℝ)| + Cθ * thetaCost P c n ⌊c / Real.log c⌋₊
      (thetaOf P c (epsW P c)) + Kq * ((1 + Ce) * Ks / c) ≤ E * T := by
    have h1 := mul_le_mul_of_nonneg_left hcost hCθ
    have h2 := mul_le_mul_of_nonneg_left hSc hKq
    rw [hE']
    nlinarith only [hθT, hcost, hCθ, hT0, h1, h2]
  have hε0 : 0 ≤ E * T := by positivity
  have hε1 : E * T ≤ 1 := by linarith
  set L : ℝ := Real.log r - thetaPot P.toCutoffParams c x with hLdef
  obtain ⟨hLpos, hLb⟩ := hex c hcX x hx a n (by simpa using hnN) haχ han L (E * T) hε0 hε1
    (by rw [hLdef]; exact (hlog.trans hεle))
  have hxi : xiStar < x := by linarith
  obtain ⟨hTp, hTe⟩ := TXi_pos_exp hxi
  have heps0 : 0 ≤ epsTip c x := epsTip_nonneg hxi hc0
  set G : ℝ := 2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x) with hG
  have hG0 : 0 < G := by
    have : 0 < TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hTp _
    rw [hG]; positivity
  have hchi1 : chi1 P.toCutoffParams c d < x := by
    have hch := (hchi c hcq d hd100).2
    have hlam := hcl' c hccl
    have : Q * lam c ≤ rx / 2 := by
      have h1 : Q * lam c ≤ Q * (rx / (2 * (Q + 1))) := mul_le_mul_of_nonneg_left hlam hQ
      have h2 : Q * (rx / (2 * (Q + 1))) ≤ rx / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hrx, hQ]
      linarith
    linarith
  obtain ⟨r', hr'0, hBD', hu⟩ := uProf_potential P hc0 d h0 h8 hδ0 hδ1 hxi.le hchi1
  have hr'r : r' = r := by
    have h1 : ((r' : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
      rw [← hBD', ← hBD, BDw_epsW]
    exact_mod_cast h1
  have hexpL : Real.exp L = r * Real.exp (-thetaPot P.toCutoffParams c x) := by
    rw [hLdef, sub_eq_add_neg, Real.exp_add, Real.exp_log hr0]
  have hcomb : combAmp (delta P.toCutoffParams c) x =
      2 * ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ * TXi x ^ (-(3 / 2) : ℝ) := rfl
  have hFn : 0 < ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ := by
    have h := combAmp_pos (δ := delta P.toCutoffParams c) hxi
    rw [hcomb] at h
    have h2 : 0 < TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hTp _
    by_contra hneg
    have : ‖fDelta Gout (delta P.toCutoffParams c) (Complex.I * (yOfX x : ℂ))‖ ≤ 0 := not_lt.mp hneg
    nlinarith only [h, h2, this]
  have hratio : uProf P c d x * Real.exp (c * Lfun x) / (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) =
      Real.exp L / G := by
    rw [hu, hr'r, hcomb, hexpL, hG]
    field_simp
  have hph' := hph c hcp a haN
  rw [haχ] at hph'
  have hKpT : Kp / c ≤ Kp * T := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1c hKp
  rw [hratio]
  have h1 := abs_le.mp hLb
  have h2 := abs_le.mp hph'
  have hcT' : c⁻¹ * Real.log c = T := hcinv
  rw [hcT', abs_le]
  have hLb' : Real.exp L / G - (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋))) ≤ Ke * (T + E * T) ∧
      -(Ke * (T + E * T)) ≤ Real.exp L / G - (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋))) := by
    exact ⟨h1.2, h1.1⟩
  constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hKpT]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.two_sided_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_sided_point

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
