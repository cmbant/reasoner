module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl5

/-!
# FIVE-U assembly A4: `E8cellMid` (the uniform assembly)

`e8cellMid : UniformEstBuf E8cellMid`, in the shell of `UpperE8Cl5.e8cl5P` (same ranges, same `P_0`-constants, same data of the
cells).  The cell floor is `UpperA4MidAll.mid_pt_all`; the constants `(n_1, A, B, B_0, E_a)` it produces are `P_0`-constants, and
`C = 1 + 2(A + B_0 + E_a) + n_1²`, `C' = 2 B C_θ (1 + K_n)` (`slot_mid` with `G = 2`).  If `n < n_1`, or if the gate `T ≤ 1/2` of
`mid_pt_all` fails, then `cellRelErr ≥ 1` and the claim is `X (1 - cellRelErr) ≤ 0 ≤ Re W` (`wtip_re_nonneg_cell`).  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE8
  UpperA4MidAux UpperA4MidAll

/-- The datum form of `E8cellMid` (`UpperEstimatesA4.E8cellMid`): the pointwise cell floor of the Region-I window over
`D : UpperDatum` (`WtipOf D`, `coshm1Of D`). -/
def E8cellMidOf (D : OuterStrip.UpperDatum) (_rs C C' : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  ∀ n : ℕ, P.n0 < n → n ≤ Nsplit P.toCutoffParams c → ∀ v : ℝ, AiryCell n v →
    |airyZero 1| + d ≤ v → 0 ≤ OuterStrip.coshm1Of D P c n →
    (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
        1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of D P c n) * (1 - cellRelErr C C' P c n v) ≤
      (UpperE8.WtipOf D P c d ((-v : ℝ) : ℂ)).re

set_option maxHeartbeats 4000000 in
theorem e8cellMidOf (D : OuterStrip.UpperDatum) : UniformEstBuf (E8cellMidOf D) := by
  obtain ⟨r1, hr1, hE1⟩ := UpperE1.e1Of D
  obtain ⟨r2, hr2, hS3⟩ := UpperE8.site_data3Of D
  obtain ⟨a0, ha0, νs, hνs, Km, hbr⟩ := UpperE8.bridge_globalOf D
  obtain ⟨Ca, hCa, na, hinv⟩ := inv_airyAi'_sq_close
  have hkt := kTip_pos
  refine ⟨min r1 r2, lt_min hr1 hr2, fun rs hrs hrs' => ?_⟩
  obtain ⟨R1, hR1, hP1⟩ := hE1 rs hrs (hrs'.trans (min_le_left _ _))
  obtain ⟨R2, hR2, hP2⟩ := hS3 rs hrs (hrs'.trans (min_le_right _ _))
  refine ⟨⟨min (min R1.ν0max R2.ν0max) (min νs (kTip / 10)),
    fun ν => max (max (R1.Kmin ν) (R2.Kmin ν)) (Km ν), max (max R1.CIlin R2.CIlin) 8,
    max (max R1.n0min R2.n0min) (max 2 ⌈3 * a0⌉₊)⟩,
    lt_min (lt_min hR1 hR2) (lt_min hνs (by positivity)), fun P0 hP0 => ?_⟩
  have hν1 : P0.ν0 ≤ R1.ν0max := hP0.1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : P0.ν0 ≤ R2.ν0max := hP0.1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνs0 : P0.ν0 ≤ νs := hP0.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν10 : P0.ν0 ≤ kTip / 10 := hP0.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hok1 : R1.ok0 P0 := ⟨hν1, (le_max_left _ _).trans ((le_max_left _ _).trans hP0.2)⟩
  have hok2 : R2.ok0 P0 := ⟨hν2, (le_max_right _ _).trans ((le_max_left _ _).trans hP0.2)⟩
  obtain ⟨CE, hCE, hPE⟩ := hP1 P0 hok1
  obtain ⟨Cs, hCs, hPS⟩ := hP2 P0 hok2
  obtain ⟨C0, hC0, Ch, hCh, hbrP⟩ := hbr P0 hνs0
  obtain ⟨K0, c1l, hK0, hc1l, hlam⟩ := lam_eps_bounds P0
  obtain ⟨c1e, hc1e, he⟩ := UpperE8.epsUOf_eq D P0 hν10
  obtain ⟨c1j, hc1j, hjet⟩ := UpperE1.chiShOf_jet D.toOuterStripDatum P0
  obtain ⟨c1q, hc1q, hq⟩ := UpperE1.McOf_pos_quantile D.toOuterStripDatum P0
  have hν0 := P0.ν0_pos
  have hCs0 : 0 ≤ Cs := by linarith only [hCs]
  have hCE0 : 0 ≤ CE := by linarith only [hCE]
  set K : ℝ := (5 * Cs + 40 * Cs ^ 2 + 1) * K0 with hKdef
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  set Kn : ℝ := 2 / P0.ν0 with hKndef
  have hKn : 0 ≤ Kn := by rw [hKndef]; positivity
  set CT : ℝ := CE * (1 + (2 * P0.ν0) ^ (2 / 3 : ℝ)) with hCTdef
  have hCT : 0 ≤ CT := by rw [hCTdef]; positivity
  obtain ⟨n1, A, B, B0, Ea, hA, hB, hB0, hEa, hmid⟩ := mid_pt_allOf D (C0 := max C0 400000) (C1 := CE) (Cs := Cs)
    (CT := CT) (Ca := Ca) (K := K) (a0 := a0) (na := na) (le_max_right _ _) (by linarith only [ha0]) hCE0 hCs0 hCT
    hCa hK
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 1 + 2 * (A + B0 + Ea) + n1 ^ 2 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCd]; nlinarith only [hA, hB0, hEa, sq_nonneg n1]
  refine ⟨C, hC1, fun P hPP hPR => ?_⟩
  subst hPP
  have hν : P.toCutoffParams.ν0 ≤ kTip := hν10.trans (by linarith only [hkt])
  have hn0 : (3 * a0 : ℝ) ≤ (P.n0 : ℝ) := by
    have h1 : ⌈3 * a0⌉₊ ≤ P.n0 := (le_max_right _ _).trans ((le_max_right _ _).trans hPR.2.2)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hKδ : Km P.toCutoffParams.ν0 ≤ P.Kδ := (le_max_right _ _).trans hPR.1.2
  have hCI : 2 * P.Cbuf + 8 ≤ P.CI :=
    (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1
  obtain ⟨Cθ, c1b, hCθ, hc1b, hbc⟩ := hbrP P rfl hKδ hCI
  obtain ⟨C', hC'd⟩ : ∃ C' : ℝ, C' = 2 * B * Cθ * (1 + Kn) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC'd]; positivity
  refine ⟨C', hC'0, fun Dr hD => ?_⟩
  have hR1ok : R1.ok P := ⟨hok1, (add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _))).trans hPR.2.1,
    (le_max_left _ _).trans ((le_max_left _ _).trans hPR.2.2)⟩
  have hR2ok : R2.ok P := ⟨hok2, (add_le_add le_rfl ((le_max_right _ _).trans (le_max_left _ _))).trans hPR.2.1,
    (le_max_right _ _).trans ((le_max_left _ _).trans hPR.2.2)⟩
  obtain ⟨c0E, hEc⟩ := hPE P rfl hR1ok Dr hD
  obtain ⟨c0S, hSc⟩ := hPS P rfl hR2ok Dr hD
  obtain ⟨cK, hcK3, hcK⟩ := eps_le_of_large (show 0 < 1 / (16 * (K + 1)) by positivity)
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop c0E, Filter.eventually_ge_atTop c0S,
    Filter.eventually_ge_atTop c1b, Filter.eventually_ge_atTop c1e, Filter.eventually_ge_atTop c1j,
    Filter.eventually_ge_atTop c1q, Filter.eventually_ge_atTop c1l, Filter.eventually_ge_atTop cK,
    Filter.eventually_ge_atTop (2 / P.ν0)] with
    c hcE hcS hcb hce hcj hcq hcl hcK' hcN d hd
  have hc3 : 3 ≤ c := hcK3.trans hcK'
  have hc1 : 1 ≤ c := by linarith only [hc3]
  have hc0 : 0 < c := by linarith only [hc3]
  have hν0P := P.ν0_pos
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hlog1 := one_le_log_three hc3
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (by linarith only [hlog1])
  have hSE := hEc c hcE d hd
  have hSS := hSc c hcS d hd
  dsimp only at hSE hSS
  obtain ⟨-, -, -, -, hEt, -, -, -, hI, hJ, -, -⟩ := hSE
  obtain ⟨hdisp, hAe, hAq⟩ := hSS
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, ⟨w, w1, w2, hW, hwex, hwbr⟩, -⟩ := hbc c hcb
  have hlc := hlam c hcl
  have hεK : c⁻¹ * Real.log c ≤ 1 / (16 * (K + 1)) := hcK c hcK'
  have hKε16 : K * (c⁻¹ * Real.log c) ≤ 1 / 16 := by
    calc K * (c⁻¹ * Real.log c) ≤ K * (1 / (16 * (K + 1))) := mul_le_mul_of_nonneg_left hεK hK
      _ ≤ 1 / 16 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hK]
  have hS5 : 5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * (Cs * lam c) ^ 2 ≤
        K * (c⁻¹ * Real.log c) := by
    obtain ⟨hX, hY⟩ := hlc
    have e : 5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * (Cs * lam c) ^ 2 =
        5 * Cs * (lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
          (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ)))) + 40 * Cs ^ 2 * lam c ^ 2 := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 5 * Cs)
    have h2 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 40 * Cs ^ 2)
    have h3 : 0 ≤ K0 * (c⁻¹ * Real.log c) := mul_nonneg hK0 hε0
    rw [hKdef]
    nlinarith only [h1, h2, h3, hε0, hK0, mul_nonneg hK0 hε0, hCs0]
  have hSb : 4 * (5 * (Cs * lam c) * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
      (5 + Real.log (2 * (Nsplit P.toCutoffParams c : ℝ))) + 40 * (Cs * lam c) ^ 2) ≤ 1 / 4 := by
    linarith only [hS5, hKε16]
  have hCs' : 0 ≤ Cs * lam c := mul_nonneg hCs0 (lam_pos' hc0).le
  -- the per-cell data
  have hper : ∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c → 0 < OuterStrip.coshm1Of D P c k ∧ OuterStrip.etaOf D P c k < 1 / 4 ∧
      OuterStrip.etaOf D P c k ^ 2 ≤ CE * lam c * (k : ℝ) ^ (2 / 3 : ℝ) ∧ 0 < UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c k ∧
      |deriv (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c) k / UpperE1.xj1Of D.toOuterStripDatum P.toCutoffParams c k - 1| ≤ CT * (k : ℝ) ^ (-2 : ℝ) := by
    intro k hk hk2N
    have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : (0 : ℝ) < k := by linarith only [hk1r]
    obtain ⟨hco, hη, -⟩ := hI k hk2
    refine ⟨hco, hη, hJ k hk hk2N, ?_, ?_⟩
    · have := (hq c hcq (k : ℝ) (by linarith only [hk1r])).2.2.2
      unfold UpperE1.xj1Of
      exact inv_pos.2 this
    · have hd := (hjet c hcj (k : ℝ) (by linarith only [hk1r])).1.deriv
      have hk2Nr : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
      have ht := (hEt (k : ℝ) hk1r (by linarith only [hk2Nr])).2.1
      rw [hd] at ht
      have hcv := taper_conv (a := (k : ℝ)) (c := c) (κ := 2 * P.ν0) hk0 hc0 (by positivity)
        (by nlinarith only [hk2Nr, hNle])
      refine ht.trans ?_
      have hp : 0 ≤ (k : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hk0.le _
      calc CE * ((k : ℝ) ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(4 / 3) : ℝ))
          ≤ CE * ((k : ℝ) ^ (-2 : ℝ) + (2 * P.ν0) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hcv]) hCE0
        _ = CT * (k : ℝ) ^ (-2 : ℝ) := by rw [hCTdef]; ring
  have hKnc : 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ Kn * (c⁻¹ * Real.log c) := by
    have hNp : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNge.1]
    have h1 : 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ 1 / (Nsplit P.toCutoffParams c : ℝ) := by
      apply one_div_le_one_div_of_le hNp
      nlinarith only [hNge.1]
    have h1' : 1 / (Nsplit P.toCutoffParams c : ℝ) ≤ 1 / (P.ν0 * c / 2) :=
      one_div_le_one_div_of_le (by positivity) hNge.2
    have h2 : 1 / (P.ν0 * c / 2) = (2 / P.ν0) * c⁻¹ := by field_simp
    have h3 : c⁻¹ ≤ c⁻¹ * Real.log c := by
      have : 0 ≤ c⁻¹ := inv_nonneg.2 hc0.le
      nlinarith only [this, hlog1]
    have hKn2 : Kn = 2 / P.ν0 := rfl
    rw [hKn2]
    calc 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2 ≤ (2 / P.ν0) * c⁻¹ := by linarith only [h1, h1', h2]
      _ ≤ 2 / P.ν0 * (c⁻¹ * Real.log c) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hrpow : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  -- the cell claim
  intro n hn hnN v hv hpref' hcosh0
  have hn2 : 2 ≤ n := by have := P.two_le_n0; omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn0r : (P.n0 : ℝ) < n := by exact_mod_cast hn
  have hnNr : (n : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hnN
  have hpref : 0 ≤ v - |airyZero 1| - d := by linarith only [hpref']
  have hmm : 0 < (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by linarith only [hnNr]
  have habsn : |(n : ℝ) - Nsplit P.toCutoffParams c| + 1 = (Nsplit P.toCutoffParams c : ℝ) - n + 1 := by
    rw [abs_of_nonpos (by linarith only [hnNr])]; ring
  have hmn : 0 < (n : ℝ) - P.n0 := by linarith only [hnn0r]
  obtain ⟨hcosh, hη4, hη2, hxj, hq'⟩ := hper n hn (by omega)
  have ha : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn0r.le _
  have hb : 0 ≤ lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg (lam_pos' hc0).le (Real.rpow_nonneg hn0r.le _)
  have hJ0 : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) :=
    div_nonneg (mul_nonneg (lam_pos' hc0).le (Real.rpow_nonneg hn0r.le _)) hmn.le
  have hH0 : 0 ≤ abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hn0r.le _)
  have hvpos : 0 < v := by
    obtain ⟨h1, -⟩ := hv
    have : 0 < |airyZero (n - 1)| := abs_pos.2 (airyZero_neg (n - 1)).ne
    have : 0 < |airyZero n| := abs_pos.2 (airyZero_neg n).ne
    linarith only [h1, ‹0 < |airyZero (n - 1)|›, this]
  have hX : 0 ≤ airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
      1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of D P c n := by
    have hpref0 : 0 ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 := by positivity
    have : 0 ≤ AbaseWtip d v := by unfold AbaseWtip; positivity
    have := hcosh.le
    positivity
  have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by exact_mod_cast hNge.1
  have hW0 := wtip_re_nonneg_cellOf D P c d hn2 hnN hCs' (fun k hk => hdisp k (by omega)) hSb hv hpref
  unfold cellRelErr
  rw [habsn]
  have hCe0 : 0 ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
      lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
      C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)) := by
    have : 0 ≤ C := by linarith only [hC1]
    positivity
  -- the budget against `cellRelErr`
  have hslot := slot_mid (G := 2) (A := A) (B0 := B0) (B := B) (Cθ := Cθ) (Ea := Ea) (C := C) (C' := C') (Kn := Kn)
    (a := (n : ℝ) ^ (-2 : ℝ)) (b := lam c * (n : ℝ) ^ (-(1 / 3) : ℝ)) (e := c⁻¹ * Real.log c)
    (J := lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) (H := abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ))
    (q := 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) (m := (Nsplit P.toCutoffParams c : ℝ) - n + 1)
    (by norm_num) hA hB0 hB hCθ hEa ha hb hε0 hJ0 hH0 hKnc (by positivity) hmm
    (by rw [hCd]; nlinarith only [hA, hB0, hEa, sq_nonneg n1])
    (by rw [hCd]; nlinarith only [hA, hB0, hEa, sq_nonneg n1])
    (by rw [hCd]; nlinarith only [hA, hB0, hEa, sq_nonneg n1])
    (le_of_eq (by rw [hC'd]))
  by_cases hn1 : n1 ≤ (n : ℝ)
  · by_cases hgate : A * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c) +
        B * Cθ * (c⁻¹ * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) /
          ((Nsplit P.toCutoffParams c : ℝ) - n + 1) +
        B0 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0)) ≤ 1 / 2
    · have hmain := hmid P c Cθ t t1 t2 t3 w w1 w2 n d v hCθ hν hc1 hn0
        (scaleHyp_mono hS (le_max_left _ _)) hts2 (weightHyp_mono hW (le_max_left _ _)) hwex hwbr
        (fun k hk2 hk => he c hce t t1 t2 t3 C0 hS hts1 P rfl k hk2 hk) hdisp hAe hS5 (by linarith only [hKε16])
        hinv hn1 hnN hn hcosh hη4 hη2 hxj hq' hgate hv hpref
      rw [mul_comm] at hmain
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hX) hmain
      have h1 : 0 ≤ Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := mul_nonneg hEa hH0
      nlinarith only [hslot, hCe0, hgate, h1]
    · push_neg at hgate
      have h1 : 0 ≤ Ea * (abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := mul_nonneg hEa hH0
      have h2 : 1 < C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
          lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
          C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)) := by
        nlinarith only [hslot, hgate, h1]
      have : (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
          1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of D P c n) * (1 - (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
            c⁻¹ * Real.log c + lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
            abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
          C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hX (by linarith only [h2])
      linarith only [this, hW0]
  · push_neg at hn1
    have hn1pos : 0 < n1 := lt_of_le_of_lt hn0r.le hn1
    have h2 : 1 ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹ * Real.log c +
          lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) + abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
          C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)) := by
      have hC0' : 0 ≤ C := by linarith only [hC1]
      have hn2' : (n : ℝ) ^ 2 ≤ n1 ^ 2 := by nlinarith only [hn1, hn0r]
      have hCn : 1 ≤ C * (n : ℝ) ^ (-2 : ℝ) := by
        rw [rpow_neg_two_eq hn0r, mul_one_div, le_div_iff₀ (by positivity)]
        have : n1 ^ 2 ≤ C := by rw [hCd]; nlinarith only [hA, hB0, hEa]
        linarith only [this, hn2']
      have h3 : C * (n : ℝ) ^ (-2 : ℝ) ≤ C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
          c⁻¹ * Real.log c + lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
          abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb, hε0, hJ0, hH0]) hC0'
      have h4 : 0 ≤ C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)) :=
        mul_nonneg hC'0 (div_nonneg hε0 hmm.le)
      linarith only [hCn, h3, h4]
    have : (airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) +
          1 / 2 * AbaseWtip d v * OuterStrip.coshm1Of D P c n) * (1 - (C * ((n : ℝ) ^ (-2 : ℝ) + lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) +
            c⁻¹ * Real.log c + lam c * (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) - P.n0) +
            abs (v - |airyZero n|) * (n : ℝ) ^ (-(2 / 3) : ℝ)) +
          C' * (c⁻¹ * Real.log c / ((Nsplit P.toCutoffParams c : ℝ) - n + 1)))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX (by linarith only [h2])
    linarith only [this, hW0]

set_option maxHeartbeats 4000000 in
/-- **`e8cellMid`** (the Virasoro instance): `e8cellMidOf virasoroUpperDatum`, with `WtipOf` and `coshm1Of` equal to `Wtip`
and `coshm1` on the large-`c` range (`wtipOf_virasoro_eventually`). -/
theorem e8cellMid : UniformEstBuf E8cellMid := by
  obtain ⟨r0, hr0, hS⟩ := e8cellMidOf OuterStrip.virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := UpperE8.wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dr hDr => ?_⟩
  obtain ⟨c0', hc0'⟩ := hD Dr hDr
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have hv := hvir c ((le_max_right _ _).trans hc)
  have hW := hv.2.2.1 P hPP d
  have hco := hv.2.2.2.2.1 P hPP
  have h := hc0' c ((le_max_left _ _).trans hc) d hd
  unfold E8cellMidOf at h
  unfold E8cellMid
  intro n hn hnN v hv' hpref hcosh
  have hN : Nsplit P0 c = Nsplit P.toCutoffParams c := by rw [hPP]
  have hk := (hco n (by omega) (by omega)).1
  have h' := h n hn hnN v hv' hpref (by rw [hk]; exact hcosh)
  rw [hk, hW] at h'
  exact h'


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell.e8cellMid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellMid

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell.e8cellMidOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cellMidOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell
