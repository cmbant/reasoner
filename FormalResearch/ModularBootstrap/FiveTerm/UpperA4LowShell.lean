module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4First
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5BridgeGlobal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Wmid
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1QHalf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale

/-!
# FIVE-U assembly A4: `E8cellLow` (the uniform assembly)

`e8cellLow : UniformEstBuf E8cellLow` (`C` depends on the cutoff parameters `P_0` only, `C' = 0`).  Ingredients: the cell
floor `UpperA4Low.low_floor` (comb `≥ 1`, `Ai(-v)² ≥ c_A n^{1/3}(v-|a_n|)²` from `UpperA4AiryCell.airy_cell_lower`,
`pref ≥ 1/(8 n^{2/3})`, `ε_n ≥ c_L η_n n^{-1/3}`), with (L2) `ε_n = (t'/χ̃')(η_n ξ_1) ≥ η_n t'(n)/Q`, `Q = 1 + 2C_E`
(`epsU_eq`, `taper_deriv`, `chiSh_jet`), `t'(n) ≥ e^{-C_0}(n+1)^{-1/3}` (`t1_lower`, scale `t` of `bridge_global`),
`η_n² = C_I² c^{-1/3} δ` (`eta_low`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowShell

open FormalResearch.Special UpperDesign UpperA4Low UpperA4First UpperE8 UpperE1 UpperE6 OuterStrip

/-- `N^{-1/3} (5 + log 2N) ≤ 11` for `N ≥ 1`. -/
lemma nlog_le {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) ≤ 11 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set m : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hN0 _
  have hm1 : 1 ≤ m := Real.one_le_rpow hN1 (by norm_num)
  have hneg : (N : ℝ) ^ (-(1 / 3) : ℝ) = m⁻¹ := by rw [Real.rpow_neg hN0.le]
  have h2 : Real.log (2 * N) ≤ 3 * (2 * m) := by
    have := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * N by positivity) (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [Real.mul_rpow (by norm_num) hN0.le] at this
    have h2le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by simp
    calc Real.log (2 * N) ≤ (2 ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) / (1 / 3) := this
      _ ≤ (2 * m) / (1 / 3) := by gcongr
      _ = 3 * (2 * m) := by ring
  rw [hneg]
  have : m⁻¹ * (5 + Real.log (2 * N)) ≤ m⁻¹ * (5 + 3 * (2 * m)) := by gcongr
  have e : m⁻¹ * (5 + 3 * (2 * m)) = 5 * m⁻¹ + 6 := by field_simp; ring
  have h5 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  nlinarith


/-- The datum form of `E8cellLow` (`WtipOf Dt`): the floor of the window product on the cells `2 ≤ n ≤ n_0`. -/
def E8cellLowOf (Dt : OuterStrip.UpperDatum) (_rs C _C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ P.n0 → ∀ v : ℝ, AiryCell n v →
    C⁻¹ / (P.n0 : ℝ) * (P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) ≤
      (UpperE8.WtipOf Dt P c d ((-v : ℝ) : ℂ)).re

set_option maxHeartbeats 1000000 in
/-- **`E8cellLow` over `Dt : UpperDatum`**: the floor of the window product on the cells `2 ≤ n ≤ n_0`
(`WtipOf Dt`, `etaOf Dt`, `epsUOf Dt`). -/
theorem e8cellLowOf (Dt : OuterStrip.UpperDatum) : UniformEstBuf (E8cellLowOf Dt) := by
  obtain ⟨cA, hcA, hL1⟩ := UpperA4AiryCell.airy_cell_lower
  obtain ⟨r0, hr0, hS3⟩ := site_data3Of Dt
  obtain ⟨a0, ha0, νs, hνs, Km, hbr⟩ := bridge_globalOf Dt
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R2, hR2, hP2⟩ := hS3 rs hrs hrs'
  refine ⟨⟨min R2.ν0max (min νs (kTip / 10)), fun ν => max (R2.Kmin ν) (Km ν), max R2.CIlin 8, R2.n0min⟩,
    lt_min hR2 (lt_min hνs (by positivity)), fun P0 hP0 => ?_⟩
  have hok2 : R2.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), (le_max_left _ _).trans hP0.2⟩
  have hνs0 : P0.ν0 ≤ νs := hP0.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν10 : P0.ν0 ≤ kTip / 10 := hP0.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Cs, hCs, hPS⟩ := hP2 P0 hok2
  obtain ⟨C0, hC0, Ch, hCh, hbrP⟩ := hbr P0 hνs0
  obtain ⟨c1e, hc1e, he⟩ := epsUOf_eq Dt P0 hν10
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTildeOf_scaleHyp Dt.toOuterTipDatum P0 hν10
  obtain ⟨c1j, hc1j, hjet⟩ := chiShOf_jet Dt.toOuterStripDatum P0
  obtain ⟨c1q, hc1q, hq⟩ := McOf_pos_quantile Dt.toOuterStripDatum P0
  obtain ⟨CE, hCE, c1T, hc1T, htap⟩ := taper_derivOf Dt.toOuterTipDatum P0 hν10
  have hCs0 : 0 ≤ Cs := by linarith only [hCs]
  have hQ : 0 < 1 + 2 * CE := by linarith only [hCE]
  set Q : ℝ := 1 + 2 * CE with hQdef
  set cL : ℝ := Real.exp (-C0) / (2 * Q) with hcL
  have hcL0 : 0 < cL := by rw [hcL]; positivity
  have hfl : 0 < cA * cL ^ 2 / 16 := by positivity
  refine ⟨max 1 (cA * cL ^ 2 / 16)⁻¹, le_max_left _ _, fun P hPP hPR => ⟨0, le_rfl, fun D hD => ?_⟩⟩
  subst hPP
  have hKδ : Km P.toCutoffParams.ν0 ≤ P.Kδ := (le_max_right _ _).trans hPR.1.2
  have hCI : 2 * P.Cbuf + 8 ≤ P.CI := (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1
  have hR2ok : R2.ok P := ⟨hok2, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1, hPR.2.2⟩
  obtain ⟨Cθ, c1b, hCθ, hc1b, hbc⟩ := hbrP P rfl hKδ hCI
  obtain ⟨c0S, hSc⟩ := hPS P rfl hR2ok D hD
  obtain ⟨cl, hcl1, hl⟩ := UpperE1.lam_le_of_large (show 0 < 1 / (1000 * (Cs + 1)) by positivity)
  have ha12 : 0 < (|airyZero 2| - |airyZero 1|) / 4 := by
    have := airyZero_strictAnti (n := 1) le_rfl
    rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg 2)]; linarith
  obtain ⟨cd, hcd1, hdd⟩ := d_small hD ha12
  have hν0 := P.ν0_pos
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop c0S, Filter.eventually_ge_atTop c1b, Filter.eventually_ge_atTop c1e,
    Filter.eventually_ge_atTop c1c, Filter.eventually_ge_atTop c1j, Filter.eventually_ge_atTop c1q,
    Filter.eventually_ge_atTop c1T, Filter.eventually_ge_atTop cl, Filter.eventually_ge_atTop cd,
    Filter.eventually_ge_atTop ((P.n0 : ℝ) / P.ν0)] with
    c hcS hcb hce hcc hcj hcq hcT hcl hcd hcN d hd
  have hc1 : 1 ≤ c := hc1c.trans hcc
  have hc0 : 0 < c := by linarith only [hc1]
  obtain ⟨hdisp, hAe, -⟩ := hSc c hcS d hd
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, -⟩ := hbc c hcb
  have hsc := hcs c hcc
  have hlc : lam c ≤ 1 / (1000 * (Cs + 1)) := hl c hcl
  have hCsl : Cs * lam c ≤ 1 / 1000 := by
    have h1 : lam c * (1000 * (Cs + 1)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * (Cs + 1))).1 hlc; exact this
    have hl0 : 0 ≤ lam c := (lam_pos' hc0).le
    nlinarith only [h1, hl0, hCs0]
  have hdabs : |d| ≤ (|airyZero 2| - |airyZero 1|) / 4 := hd.trans (hdd c hcd)
  have hN : P.n0 ≤ Nsplit P.toCutoffParams c := by
    have h1 : (P.n0 : ℝ) ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).1 hcN; linarith only [this]
    exact Nat.le_floor h1
  have hn02 := P.two_le_n0
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by omega
  have hSbound : 4 * (5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * (Cs * lam c) ^ 2) ≤ 1 / 4 := by
    have h1 := nlog_le hN1
    have hl0 : 0 ≤ Cs * lam c := mul_nonneg hCs0 (lam_pos' hc0).le
    set X := (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)))
    have e : 5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
        (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) = 5 * (Cs * lam c) * X := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 5 * (Cs * lam c)), mul_nonneg hl0 hl0]
  intro n hn2 hnn0 v hv
  have hnN : n ≤ Nsplit P.toCutoffParams c := hnn0.trans hN
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  -- t1
  have ht1 := t1_lower hS (N := Nsplit P.toCutoffParams c) (n := n) hn2 (by omega) hts2 hdisp
    (by linarith only [hCsl])
  have ht1' : Real.exp (-C0) / (2 * r) ≤ t1 n := by
    have h2 := succ_rpow_ge hn1
    have : Real.exp (-C0) / (2 * r) = Real.exp (-C0) * (1 / (2 * r)) := by ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ht1
  have ht1p : 0 ≤ t1 n := le_trans (by positivity) ht1'
  -- the scale of chi tilde and xi
  have hnR : (1 : ℝ) ≤ (n : ℝ) := hnr
  have hdc : 0 < deriv (chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c) (n : ℝ) := hsc.pos (n : ℝ) hnR
  have hxj : 0 < xj1Of Dt.toOuterStripDatum P.toCutoffParams c (n : ℝ) := by
    have := (hq c hcq (n : ℝ) (by linarith only [hnR])).2.2.2
    unfold xj1Of; exact inv_pos.2 this
  have hn2N : (n : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
    have : n ≤ 2 * Nsplit P.toCutoffParams c := by omega
    exact_mod_cast this
  have hQb : deriv (chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c) (n : ℝ) ≤ Q * xj1Of Dt.toOuterStripDatum P.toCutoffParams c (n : ℝ) := by
    have hd1 := (hjet c hcj (n : ℝ) (by linarith only [hnR])).1.deriv
    have ht := (htap c hcT (n : ℝ) hnR hn2N).2.1
    rw [hd1] at ht
    have hp1 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
    have hp2 : c ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := by
      have a1 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have a2 : (n : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
      have a3 : 0 ≤ (n : ℝ) ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
      nlinarith [Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)]
    have h2 : |deriv (chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c) (n : ℝ) / xj1Of Dt.toOuterStripDatum P.toCutoffParams c (n : ℝ) - 1| ≤ 2 * CE := by
      refine ht.trans ?_
      nlinarith
    have h3 := (abs_le.mp h2).2
    have : deriv (chiTildeOf Dt.toOuterTipDatum P.toCutoffParams c) (n : ℝ) / xj1Of Dt.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ Q := by
      rw [hQdef]; linarith
    rwa [div_le_iff₀ hxj] at this
  -- epsU
  have hεeq := he c hce t t1 t2 t3 C0 hS hts1 P rfl n hn2 (by omega)
  have hη0 : 0 ≤ OuterStrip.etaOf Dt P c n := etaOfCoshm1_nonneg _
  have hεl := eps_lower_alg hη0 hεeq ht1p hxj hdc hQb
  have hε : cL * OuterStrip.etaOf Dt P c n / r ≤ UpperE8.epsUOf Dt P c n := by
    refine le_trans ?_ hεl
    have : cL * OuterStrip.etaOf Dt P c n / r = Real.exp (-C0) / (2 * r) * OuterStrip.etaOf Dt P c n / Q := by
      rw [hcL]; field_simp
    rw [this]
    gcongr
  have hfloor := low_floorOf Dt P c d hn2 hnN hcA hcL0 (hL1 n hn2) hε hdabs (mul_nonneg hCs0 (lam_pos' hc0).le)
    (fun k hk => (hdisp k (by omega)).trans (le_of_eq (by ring))) hSbound hv
  have hη2 := eta_lowOf Dt P hc1 hnn0 (by linarith only [P.one_le_CI])
  rw [hη2] at hfloor
  have hX : 0 ≤ P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c := by
    have := UpperE1.delta_nonneg P.toCutoffParams hc1
    have := Real.rpow_nonneg hc0.le (-(1 / 3) : ℝ)
    positivity
  have hCC : (max 1 (cA * cL ^ 2 / 16)⁻¹)⁻¹ ≤ cA * cL ^ 2 / 16 := by
    have := inv_anti₀ (inv_pos.2 hfl) (le_max_right 1 (cA * cL ^ 2 / 16)⁻¹)
    rwa [inv_inv] at this
  have hn0P : (0 : ℝ) < P.n0 := by exact_mod_cast (by omega : 0 < P.n0)
  have hnn : P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c / P.n0 ≤
      P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c / n :=
    div_le_div_of_nonneg_left hX hn0 (by exact_mod_cast hnn0)
  have hmul := mul_le_mul hCC hnn (by positivity) hfl.le
  calc (max 1 (cA * cL ^ 2 / 16)⁻¹)⁻¹ / (P.n0 : ℝ) *
        (P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)
      = (max 1 (cA * cL ^ 2 / 16)⁻¹)⁻¹ *
        (P.CI ^ 2 * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c / P.n0) := by ring
    _ ≤ _ := hmul
    _ ≤ _ := hfloor


/-- **`E8cellLow`**: the Virasoro floor of the window product on the cells `2 ≤ n ≤ n_0`, the Virasoro instance of
`e8cellLowOf` (for `c` large the Virasoro window agrees with `WtipOf virasoroUpperDatum`, `wtipOf_virasoro_eventually`). -/
theorem e8cellLow : UniformEstBuf E8cellLow := by
  obtain ⟨r0, hr0, hS⟩ := e8cellLowOf OuterStrip.virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dr hDr => ?_⟩
  obtain ⟨c0', hc0'⟩ := hD Dr hDr
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have hW := (hvir c ((le_max_right _ _).trans hc)).2.2.1 P hPP d
  have h := hc0' c ((le_max_left _ _).trans hc) d hd
  unfold E8cellLowOf at h
  unfold E8cellLow
  simp only [hW] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowShell.e8cellLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellLow

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowShell
