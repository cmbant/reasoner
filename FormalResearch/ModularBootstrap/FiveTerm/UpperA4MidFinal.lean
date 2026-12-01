module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Core
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred

/-!
# FIVE-U assembly A4: the Mid-cell shell `mid_core` and `a4_regionI'`

`mid_core : E4 → E7 → MidCore` instantiates `far_cell` (`4n ≤ 3 N_split`) and `near_cell` (`3 N_split < 4n`) with the shells of
`E4`, `E7`, `ETauReg`, `E8cellMid`, `E8cellMidNear` and the `P_0`-level geometry `mid_geo_all`, and selects the Voronoi cell
`n_0 < n ≤ N_split` of `v = κ σ̂(x)` (`cell_exists_ge`).  Class: proved (given `E4`, `E7`).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal

open UpperDesign FormalResearch.Special UpperA4Cell1Shell UpperA4Core UpperA4MidFarGeo UpperA4MidNearCell UpperA4MidFarCell

/-- The Voronoi cells of `a_{n_0 + 1}, …, a_N` cover `[(|a_{n_0}| + |a_{n_0+1}|)/2, (|a_N| + |a_{N+1}|)/2]`. -/
theorem cell_exists_ge {n0 N : ℕ} (hN : n0 + 1 ≤ N) {v : ℝ} (h1 : (|airyZero n0| + |airyZero (n0 + 1)|) / 2 ≤ v)
    (h2 : v ≤ (|airyZero N| + |airyZero (N + 1)|) / 2) :
    ∃ n : ℕ, n0 < n ∧ n ≤ N ∧ AiryCell n v := by
  classical
  set Q : ℕ → Prop := fun k => n0 + 1 ≤ k ∧ (|airyZero (k - 1)| + |airyZero k|) / 2 ≤ v with hQ
  have hQ2 : Q (n0 + 1) := ⟨le_rfl, by simpa using h1⟩
  have hspec := Nat.findGreatest_spec (P := Q) hN hQ2
  have hle := Nat.findGreatest_le (P := Q) N
  set n := Nat.findGreatest Q N with hn
  refine ⟨n, by have := hspec.1; omega, hle, hspec.2, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hcon
    have hnQ : ¬ Q (n + 1) := Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self n) hlt
    exact hnQ ⟨by have := hspec.1; omega, by simpa using not_le.mp hcon |>.le⟩
  · rw [heq]; exact h2


set_option maxHeartbeats 4000000 in
/-- **`MidCore` from `E4`, `E7`** (the other inputs are proved). -/
theorem mid_core (h4 : E4) (h7 : E7) : MidCore := by
  obtain ⟨r4, hr4, H4⟩ := h4
  obtain ⟨r7, hr7, H7⟩ := h7
  obtain ⟨rt, hrt, Ht⟩ := etauReg_of_E1 UpperE1.e1
  obtain ⟨rF, hrF, HF⟩ := UpperA4MidShell.e8cellMid
  obtain ⟨rN, hrN, HN⟩ := UpperA4MidNear.e8cellMidNear
  obtain ⟨cap, r, c0p, e0p, hcap, hr0, hr1, hc0p, he0p, hcpl, hgeoAll⟩ := mid_geo_all
  obtain ⟨νs, hνs, Km, hm0⟩ := mid0_stmt
  have hkT := kTip_pos
  have hκ := kappaComb_pos
  set rs : ℝ := min (min (min r4 r7) (min rt rF)) rN with hrs
  have hrs0 : 0 < rs := lt_min (lt_min (lt_min hr4 hr7) (lt_min hrt hrF)) hrN
  have hrs4 : rs ≤ r4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrs7 : rs ≤ r7 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrst : rs ≤ rt := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrsF : rs ≤ rF := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hrsN : rs ≤ rN := min_le_right _ _
  obtain ⟨R4, hR4, K4⟩ := H4 rs hrs0 hrs4
  obtain ⟨R7, hR7, K7⟩ := H7 rs hrs0 hrs7
  obtain ⟨Rt, hRt, Kt⟩ := Ht rs hrs0 hrst
  obtain ⟨RF, hRF, KF⟩ := HF rs hrs0 hrsF
  obtain ⟨RN, hRN, KN⟩ := HN rs hrs0 hrsN
  let Rcap : ParamRange := ⟨min (min (min cap 1) νs) (kTip / 10), Km, 0, 0⟩
  have hcap' : 0 < Rcap.ν0max := lt_min (lt_min (lt_min hcap one_pos) hνs) (by positivity)
  refine ⟨mergeR (mergeR (mergeR (mergeR R4 R7) (mergeR Rt RF)) RN) Rcap,
    lt_min (lt_min (lt_min (lt_min hR4 hR7) (lt_min hRt hRF)) hRN) hcap', fun P0 hP0 nmin => ?_⟩
  obtain ⟨h01, h0c⟩ := mergeR_ok0 hP0
  obtain ⟨h02, h0N⟩ := mergeR_ok0 h01
  obtain ⟨h03, h04F⟩ := mergeR_ok0 h02
  obtain ⟨h04, h07⟩ := mergeR_ok0 h03
  obtain ⟨h0t, h0F⟩ := mergeR_ok0 h04F
  have hνk : P0.ν0 ≤ kTip / 10 := h0c.1.trans (min_le_right _ _)
  have hνcap : P0.ν0 ≤ cap := h0c.1.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hν1 : P0.ν0 ≤ 1 := h0c.1.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hνs' : P0.ν0 ≤ νs := h0c.1.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨C4, hC4, K4'⟩ := K4 P0 h04
  obtain ⟨_C7, -, K7'⟩ := K7 P0 h07
  obtain ⟨Cτ, hCτ, Kt'⟩ := Kt P0 h0t
  obtain ⟨CF, hCF, KF'⟩ := KF P0 h0F
  obtain ⟨CN, hCN, KN'⟩ := KN P0 h0N
  have hgeo := hgeoAll P0 hνcap
  obtain ⟨nF, CIfar, HFc⟩ := far_cell P0 r c0p e0p hr0 hr1 hc0p he0p hcpl hgeo hν1 rs C4 Cτ CF hrs0 hC4 hCτ hCF
  obtain ⟨nN, Cbn, HNc⟩ := near_cell P0 r c0p e0p hr0 hr1 hc0p he0p hcpl hgeo hν1 νs Km hm0 hνs' rs C4 Cτ CN hrs0 hC4 hCτ hCN
  obtain ⟨n0s, hn0def⟩ : ∃ n0s : ℕ, n0s = max (max (max nmin 2) (max (max R4.n0min R7.n0min) (max Rt.n0min RF.n0min)))
      (max RN.n0min (max ⌈nF⌉₊ ⌈nN⌉₊)) := ⟨_, rfl⟩
  refine ⟨n0s, max 1 Cbn, CIfar, ?_, ?_, ?_, le_max_left _ _, ?_⟩
  · rw [hn0def]; omega
  · rw [hn0def]; omega
  · show max (max (max (max R4.n0min R7.n0min) (max Rt.n0min RF.n0min)) RN.n0min) 0 ≤ n0s
    rw [hn0def]; omega
  intro P hP hPR hn hCb hCI D hD
  obtain ⟨hPR1, hPRc⟩ := mergeR_ok hPR
  obtain ⟨hPR2, hPRN⟩ := mergeR_ok hPR1
  obtain ⟨hPR3, hPR4F⟩ := mergeR_ok hPR2
  obtain ⟨hPR4, hPR7⟩ := mergeR_ok hPR3
  obtain ⟨hPRt, hPRF⟩ := mergeR_ok hPR4F
  obtain ⟨CpF, hCpF, KF''⟩ := KF' P hP hPRF
  obtain ⟨CpN, hCpN, KN''⟩ := KN' P hP hPRN
  obtain ⟨c04, h04'⟩ := K4' P hP hPR4 D hD
  obtain ⟨C7, hC7, K7''⟩ := K7' P hP hPR7
  obtain ⟨c07, h07'⟩ := K7'' D hD
  obtain ⟨c0t, h0t'⟩ := Kt' P hP hPRt D hD
  obtain ⟨c0F, h0F'⟩ := KF'' D hD
  obtain ⟨c0N, h0N'⟩ := KN'' D hD
  have hKmP : Km P0.ν0 ≤ P.Kδ := by subst hP; exact hPRc.1.2
  have hnF : nF ≤ (P.n0 : ℝ) := by
    have : ⌈nF⌉₊ ≤ P.n0 := by rw [hn, hn0def]; omega
    exact (Nat.le_ceil nF).trans (by exact_mod_cast this)
  have hnN : nN ≤ (P.n0 : ℝ) := by
    have : ⌈nN⌉₊ ≤ P.n0 := by rw [hn, hn0def]; omega
    exact (Nat.le_ceil nN).trans (by exact_mod_cast this)
  obtain ⟨cmF, hcmF⟩ := HFc P hP hCI hnF C7 CpF hC7 hCpF D hD
  obtain ⟨cmN, hcmN⟩ := HNc P hP hKmP (le_trans (le_max_right _ _) hCb) hnN C7 CpN hC7 hCpN D hD
  subst hP
  subst hn
  have hν0 := P.ν0_pos
  obtain ⟨c1s, hc1s, hxsp⟩ := UpperA4Cell.kappa_sigmaHat_xsplit P.toCutoffParams hνk
  obtain ⟨r1, hr1', hr1ξ, c1m, hc1m, hmono⟩ := UpperE7.sigmaHat_strictMonoOn P.toCutoffParams hνk
  obtain ⟨c1c, hc1c, hs⟩ := UpperE1.chi1_spec P.toCutoffParams
  refine ⟨max (max (max (max c04 c07) (max c0t c0F)) (max (max c0N cmF) (max cmN c1s)))
    (max (max c1m c1c) (max (max (300 * D + 1) 3) ((P.n0 + 3 : ℝ) / P.ν0 + 1))), fun c hc d hd x hx1 hx2 hx3 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hc04, hc07⟩, hc0t, hc0F⟩, ⟨hc0N, hcmF'⟩, hcmN', hc1s'⟩, ⟨hc1m', hc1c'⟩, ⟨hcD, hc3⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith
  have hdsm : |d| ≤ 1 / 100 := UpperA4.d_small hD hcD hd
  obtain ⟨hξ1, -⟩ := hs c hc1c' d hdsm
  have hxξ : xiStar < x := lt_of_lt_of_le hξ1 hx1
  -- N_split is large
  have hNge : P.ν0 * c < (Nsplit P.toCutoffParams c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hν0c : (P.n0 : ℝ) + 3 + P.ν0 ≤ P.ν0 * c := by
    have e : P.ν0 * ((P.n0 + 3 : ℝ) / P.ν0 + 1) = (P.n0 : ℝ) + 3 + P.ν0 := by field_simp
    have := mul_le_mul_of_nonneg_left hcN hν0.le
    linarith only [this, e]
  have hNn : P.n0 + 1 ≤ Nsplit P.toCutoffParams c := by
    have : (P.n0 : ℝ) + 1 < (Nsplit P.toCutoffParams c : ℝ) := by
      nlinarith only [hNge, hν0c, hν0]
    have h2 : P.n0 + 1 < Nsplit P.toCutoffParams c := by exact_mod_cast this
    omega
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by have := P.two_le_n0; omega
  -- the cell
  have hvx : kappaComb * sigmaHat P.toCutoffParams c x ≤ kappaComb * sigmaHat P.toCutoffParams c (xsplit P.toCutoffParams c) := by
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    exact (hmono c hc1m' x (by linarith)).monotoneOn ⟨le_rfl, hx2⟩ ⟨hx2, le_rfl⟩ hx2
  rw [hxsp c hc1s' hN2] at hvx
  have hup : kappaComb * sigmaHat P.toCutoffParams c x ≤ (|airyZero (Nsplit P.toCutoffParams c)| +
      |airyZero (Nsplit P.toCutoffParams c + 1)|) / 2 := by
    refine hvx.trans ?_
    have : |airyZero (Nsplit P.toCutoffParams c)| ≤ |airyZero (Nsplit P.toCutoffParams c + 1)| := by
      rw [abs_of_neg (airyZero_neg _), abs_of_neg (airyZero_neg _)]
      have := airyZero_lt_of_lt (n := Nsplit P.toCutoffParams c) (m := Nsplit P.toCutoffParams c + 1) (by omega) (by omega)
      linarith only [this]
    linarith only [this]
  obtain ⟨n, hn1, hn2, hcell⟩ := cell_exists_ge hNn hx3 hup
  have hE4 := h04' c hc04 d hd
  have hE7 := h07' c hc07 d hd
  have hET := h0t' c hc0t d hd
  by_cases hfar : 4 * n ≤ 3 * Nsplit P.toCutoffParams c
  · exact hcmF c hcmF' d hd hE4 hE7 (h0F' c hc0F d hd) hET x n hx1 hx2 hn1 hn2 hfar hcell
  · exact hcmN c hcmN' d hd hE4 hE7 (h0N' c hc0N d hd) hET x n hx1 hx2 (by omega) hn2 hcell

/-- `A4` with no remaining `MidCore` hypothesis. -/
theorem a4_regionI' (h4 : E4) (h7 : E7) : UpperA4.A4Concl := a4_regionI h4 h7 (mid_core h4 h7)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal.mid_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_core

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal.a4_regionI'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_regionI'

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal
