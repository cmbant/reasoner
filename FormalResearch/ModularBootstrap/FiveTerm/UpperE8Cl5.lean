module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Cl5Core
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5BridgeGlobal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5HiClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1QHalf

/-!
# FIVE-U package E8, part 100: clause (iii), the uniform assembly `e8cl5 : UniformEstBuf E8Cl5`

The shell `UniformEstBuf` for clause (iii): the ranges of `E1` and `site_data3` (`R₁`, `R₂`), `ν₀ ≤ ν_*` and `K_δ ≥ K_m(ν₀)`, `C_I ≥ 2C_buf + 8`
of `bridge_global`, and `n_0 ≥ max(2, ⌈3 a_0⌉)`.  The constants of the E8 construction (`C_0`, `C_h`, `C_s`, `C_1`, `C_T`, `K`, `K_n`, `g`, `V_l`, `C_a`, `n_a`) are
P₀-constants; `C_θ` (after `P`) is the constant of `bridge_global`; `core` is `cl5_core`.  For `c` large (after `D`) every hypothesis of
`cl5_core` holds.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.Special

lemma one_le_log_three {c : ℝ} (h : 3 ≤ c) : 1 ≤ Real.log c := by
  have h3 : Real.exp 1 ≤ c := by have := Real.exp_one_lt_d9; linarith only [this, h]
  simpa using Real.log_le_log (Real.exp_pos 1) h3

lemma taper_conv {a c κ : ℝ} (ha : 0 < a) (_hc : 0 < c) (hκ : 0 < κ) (hac : a ≤ κ * c) :
    c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ κ ^ (2 / 3 : ℝ) * a ^ (-2 : ℝ) := by
  have hca : a / κ ≤ c := by rw [div_le_iff₀ hκ]; linarith only [hac]
  have h1 : c ^ (-(2 / 3) : ℝ) ≤ (a / κ) ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hca (by norm_num)
  have h2 : (a / κ) ^ (-(2 / 3) : ℝ) = κ ^ (2 / 3 : ℝ) * a ^ (-(2 / 3) : ℝ) := by
    rw [Real.div_rpow ha.le hκ.le, Real.rpow_neg hκ.le]
    have : 0 < κ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hκ _
    field_simp
  have h3 : a ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) = a ^ (-2 : ℝ) := by
    rw [← Real.rpow_add ha]; norm_num
  have h4 : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha.le _
  calc c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ (κ ^ (2 / 3 : ℝ) * a ^ (-(2 / 3) : ℝ)) * a ^ (-(4 / 3) : ℝ) :=
        mul_le_mul_of_nonneg_right (h1.trans h2.le) h4
    _ = κ ^ (2 / 3 : ℝ) * a ^ (-2 : ℝ) := by rw [mul_assoc, h3]

/-- `ε = c⁻¹ log c` tends to `0` (`c⁻¹` form). -/
lemma eps_le_of_large {ε : ℝ} (hε : 0 < ε) : ∃ c0 : ℝ, 3 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → c⁻¹ * Real.log c ≤ ε := by
  obtain ⟨c0, hc0, h⟩ := ell_le_eps hε
  exact ⟨max c0 3, le_max_right _ _, fun c hc => by
    have := h c ((le_max_left _ _).trans hc)
    rwa [Real.rpow_neg_one] at this⟩


set_option maxHeartbeats 2000000 in
/-- **`E8` (iii) over `D : UpperDatum`, the cell asymptotics with the positivity of the heights** (`E8Cl5POf D`). -/
theorem e8cl5POf (D : OuterStrip.UpperDatum) : UniformEstBuf (E8Cl5POf D) := by
  obtain ⟨r1, hr1, hE1⟩ := e1Of D
  obtain ⟨r2, hr2, hS3⟩ := site_data3Of D
  obtain ⟨a0, ha0, νs, hνs, Km, hbr⟩ := bridge_globalOf D
  obtain ⟨Ca, hCa, na, hinv⟩ := inv_airyAi'_sq_close
  obtain ⟨Vl, hVl, hVl'⟩ := inv_airyAi'_sq_lower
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
  obtain ⟨g0, hg0, hgP⟩ := etaSharpOf_high_bounds D.toOuterTipDatum P0 hν10
  obtain ⟨Chc, hChc, hhcP⟩ := high_closeOf D P0 hν10
  obtain ⟨c1e, hc1e, he⟩ := epsUOf_eq D P0 hν10
  obtain ⟨c1j, hc1j, hjet⟩ := chiShOf_jet D.toOuterStripDatum P0
  obtain ⟨c1q, hc1q, hq⟩ := McOf_pos_quantile D.toOuterStripDatum P0
  have hν0 := P0.ν0_pos
  have hCs0 : 0 ≤ Cs := by linarith only [hCs]
  have hCE0 : 0 ≤ CE := by linarith only [hCE]
  set K : ℝ := (5 * Cs + 40 * Cs ^ 2 + 1) * K0 with hKdef
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  set Kn : ℝ := 2 / P0.ν0 with hKndef
  have hKn : 0 ≤ Kn := by rw [hKndef]; positivity
  set CT : ℝ := CE * (1 + (2 * P0.ν0) ^ (2 / 3 : ℝ)) with hCTdef
  have hCT : 0 ≤ CT := by rw [hCTdef]; positivity
  obtain ⟨n1, C, hC1, hcore⟩ := cl5_coreOf D (C0 := max C0 400000) (C1 := CE) (Cs := Cs) (CT := CT) (Ca := Ca)
    (K := K) (Kn := Kn) (g := g0 / 2) (Ch := Ch) (a0 := a0) (Vl := Vl) (na := na)
    (le_max_right _ _) (by linarith only [ha0]) hCE0 hCs0 hCT hCa hK hKn hCh (by positivity) hVl hinv hVl'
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
  obtain ⟨C', hC'0, hcc⟩ := hcore P Cθ hCθ hν hn0
  have hR1ok : R1.ok P := ⟨hok1, (add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _))).trans hPR.2.1,
    (le_max_left _ _).trans ((le_max_left _ _).trans hPR.2.2)⟩
  have hR2ok : R2.ok P := ⟨hok2, (add_le_add le_rfl ((le_max_right _ _).trans (le_max_left _ _))).trans hPR.2.1,
    (le_max_right _ _).trans ((le_max_left _ _).trans hPR.2.2)⟩
  obtain ⟨c1g, hc1g, hgc⟩ := hgP P rfl
  obtain ⟨c1h, hc1h, hhc⟩ := hhcP P rfl
  refine ⟨C', hC'0, fun D' hD => ?_⟩
  obtain ⟨c0E, hEc⟩ := hPE P rfl hR1ok D' hD
  obtain ⟨c0S, hSc⟩ := hPS P rfl hR2ok D' hD
  obtain ⟨cK, hcK3, hcK⟩ := eps_le_of_large (show 0 < 1 / (4 * (K + 1)) by positivity)
  obtain ⟨cCh, hcCh3, hcCh⟩ := eps_le_of_large (show 0 < 1 / (2 * (Ch + 1)) by positivity)
  obtain ⟨cg, hcg3, hcg⟩ := eps_le_of_large (show 0 < g0 / (2 * (Chc + 1)) by positivity)
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop c0E, Filter.eventually_ge_atTop c0S,
    Filter.eventually_ge_atTop c1b, Filter.eventually_ge_atTop c1e, Filter.eventually_ge_atTop c1j,
    Filter.eventually_ge_atTop c1q, Filter.eventually_ge_atTop c1g, Filter.eventually_ge_atTop c1h,
    Filter.eventually_ge_atTop c1l, Filter.eventually_ge_atTop cK, Filter.eventually_ge_atTop cCh,
    Filter.eventually_ge_atTop cg,
    Filter.eventually_ge_atTop (max (2 / P.ν0) (2 * n1 / P.ν0))] with
    c hcE hcS hcb hce hcj hcq hcg1 hch hcl hcK' hcCh' hcg' hcN d hd
  have hc3 : 3 ≤ c := hcK3.trans hcK'
  have hc1 : 1 ≤ c := by linarith only [hc3]
  have hc0 : 0 < c := by linarith only [hc3]
  have hν0P := P.ν0_pos
  have hcν : 2 / P.ν0 ≤ c := (le_max_left _ _).trans hcN
  have hcn1 : 2 * n1 / P.ν0 ≤ c := (le_max_right _ _).trans hcN
  have hNge := nsplit_ge P.toCutoffParams hcν
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hlog1 := one_le_log_three hc3
  have hε0 : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.2 hc0.le) (by linarith only [hlog1])
  have hrpow : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hSE := hEc c hcE d hd
  have hSS := hSc c hcS d hd
  dsimp only at hSE hSS
  obtain ⟨-, -, -, -, hEt, -, -, -, hI, hJ, -, -⟩ := hSE
  obtain ⟨hdisp, hAe, hAq⟩ := hSS
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, ⟨w, w1, w2, hW, hwex, hwbr⟩, ⟨v, v1, v2, hV, hvt, hvh⟩⟩ := hbc c hcb
  have hlc := hlam c hcl
  have hεK : c⁻¹ * Real.log c ≤ 1 / (4 * (K + 1)) := hcK c hcK'
  have hεCh : c⁻¹ * Real.log c ≤ 1 / (2 * (Ch + 1)) := hcCh c hcCh'
  have hεg : c⁻¹ * Real.log c ≤ g0 / (2 * (Chc + 1)) := hcg c hcg'
  refine ⟨hcc rs c d (Nsplit P.toCutoffParams c) hc1 rfl ?_ hdisp hAe hAq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    fun n hn hn2 => (hI n (by have := P.two_le_n0; omega)).1.le⟩
  · refine ⟨t, t1, t2, t3, scaleHyp_mono hS (le_max_left _ _), hts2,
      fun k hk2 hk => he c hce t t1 t2 t3 C0 hS hts1 P rfl k hk2 hk,
      ⟨w, w1, w2, weightHyp_mono hW (le_max_left _ _), hwex, hwbr⟩,
      ⟨v, v1, v2, weightHyp_mono hV (le_max_left _ _), hvt, hvh⟩⟩
  · obtain ⟨hX, hY⟩ := hlc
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
  · have h3 : 0 ≤ K0 * (c⁻¹ * Real.log c) := mul_nonneg hK0 hε0
    refine hlc.2.trans ?_
    rw [hKdef]
    nlinarith only [h3, hCs0, mul_nonneg (mul_nonneg hCs0 hCs0) h3, mul_nonneg hCs0 h3]
  · calc K * (c⁻¹ * Real.log c) ≤ K * (1 / (4 * (K + 1))) := mul_le_mul_of_nonneg_left hεK hK
      _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hK]
  · calc Ch * (c⁻¹ * Real.log c) ≤ Ch * (1 / (2 * (Ch + 1))) := mul_le_mul_of_nonneg_left hεCh hCh
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCh]
  · have hNp : (0 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hNge.1]
    have h1 : 1 / (Nsplit P.toCutoffParams c : ℝ) ≤ 1 / (P.ν0 * c / 2) :=
      one_div_le_one_div_of_le (by positivity) hNge.2
    have h2 : 1 / (P.ν0 * c / 2) = (2 / P.ν0) * c⁻¹ := by field_simp
    have h3 : c⁻¹ ≤ c⁻¹ * Real.log c := by
      have : 0 ≤ c⁻¹ := inv_nonneg.2 hc0.le
      nlinarith only [this, hlog1]
    have hKn2 : Kn = 2 / P.ν0 := rfl
    rw [hKn2]
    calc 1 / (Nsplit P.toCutoffParams c : ℝ) ≤ (2 / P.ν0) * c⁻¹ := h2 ▸ h1
      _ ≤ 2 / P.ν0 * (c⁻¹ * Real.log c) := mul_le_mul_of_nonneg_left h3 (by positivity)
  · have h1 : 2 * n1 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0P).1 hcn1
      linarith only [this]
    linarith only [hNge.2, h1]
  · intro k hk hk2N
    have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : (0 : ℝ) < k := by linarith only [hk1r]
    obtain ⟨hco, hη, -⟩ := hI k hk2
    refine ⟨hco, hη, hJ k hk hk2N, ?_, ?_⟩
    · have := (hq c hcq (k : ℝ) (by linarith only [hk1r])).2.2.2
      unfold xj1Of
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
  · intro k hk hk2N
    have h1 := (hgc c hcg1 k hk.le hk2N).1
    have h2 := hhc c hch k hk hk2N
    rw [hrpow] at h2
    have h3 : Chc * (c⁻¹ * Real.log c) ≤ g0 / 2 := by
      calc Chc * (c⁻¹ * Real.log c) ≤ Chc * (g0 / (2 * (Chc + 1))) := mul_le_mul_of_nonneg_left hεg hChc
        _ ≤ g0 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hChc, hg0]
    have := (abs_le.mp h2).1
    linarith only [this, h1, h3]

/-- **`E8` (iii) over `D : UpperDatum`, the cell asymptotics**. -/
theorem e8cl5Of (D : OuterStrip.UpperDatum) : UniformEstBuf (E8Cl5Of D) :=
  UniformEstBuf.imp (e8cl5POf D) ⟨0, fun _ _ _ _ _ _ _ h => h.1⟩

/-- Virasoro bridge for `E8Cl5P`. -/
theorem e8cl5P_of_virasoro (h : UniformEstBuf (E8Cl5POf OuterStrip.virasoroUpperDatum)) :
    UniformEstBuf E8Cl5P := by
  obtain ⟨r0, hr0, hE⟩ := h
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hE rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun D' hD' => ?_⟩
  obtain ⟨c0', hP1c⟩ := hD D' hD'
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  obtain ⟨h5, hpos⟩ := hP1c c ((le_max_left _ _).trans hc) d hd
  obtain ⟨-, -, -, hPi, hco, -⟩ := hvir c ((le_max_right _ _).trans hc)
  subst hPP
  refine ⟨fun n hn hn2 => ?_, fun n hn hn2 => ?_⟩
  · have h1 := h5 n hn hn2
    rwa [hPi P rfl n, (hco P rfl n (by have := P.two_le_n0; omega) hn2).1] at h1
  · have h1 := hpos n hn hn2
    rwa [(hco P rfl n (by have := P.two_le_n0; omega) hn2).1] at h1

/-- **`E8` (iii), the cell asymptotics with the positivity of the heights** (`E8Cl5P`, the form entering `e8_of_clauses`). -/
theorem e8cl5P : UniformEstBuf E8Cl5P :=
  e8cl5P_of_virasoro (e8cl5POf OuterStrip.virasoroUpperDatum)

/-- **`E8` (iii), the cell asymptotics** (clause (iii) in the `UniformEstBuf` shell). -/
theorem e8cl5 : UniformEstBuf E8Cl5 :=
  UniformEstBuf.imp e8cl5P ⟨0, fun _ _ _ _ _ _ _ h => h.1⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl5POf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl5POf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl5Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl5Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl5P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl5P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl5

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
