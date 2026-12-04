module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCmp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell

/-!
# FIVE-U assembly A4: the low cells `2 ≤ n ≤ n_0` in the `UniformEst` shell

`LowCore` is the low-cell part of `A4Core` (`UpperA4Shell`): for every `n_0^* ≥ 2` there is a threshold `C_I^{low}(n_0^*)`
(`UpperA4LowCmp.ciLow`) such that for every `P` over `P_0` with `P.n_0 = n_0^*`, `C_I ≥ C_I^{low}`, `ĥ_0(x) ≤ u(x)` for
`x ∈ [χ'_1, x_split]` with `κσ̂(x) ∈ [(|a_1|+|a_2|)/2, (|a_{n_0}| + |a_{n_0+1}|)/2]` (the union of the Voronoi cells `2..n_0`).
`low_core : E4 → E7 → LowCore` is `cell1_core` with `E8cellLow` (`UpperA4LowShell.e8cellLow`) in place of `E8cellFirst`
and `UpperA4LowCmp.low_pt` in place of `cell1_pt`.  Quantifier order (checked against `A4Core`): the constants
`C` (`E8cellLow`), `C_{E4}, C_τ, C_{E7}, K, c_S` depend on `P_0` only; `V` and `C_I^{low}` on `n_0^*`; `c_min` on `P, D`.
Class: proved (given `E4`, `E7`).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCore

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4Cell1 UpperA4Pref
  UpperA4Cell1Shell UpperA4LowCmp

/-- The low-cell part of `A4Core`. -/
def LowCore : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∀ n0s : ℕ, 2 ≤ n0s →
    ∃ CIlow : ℝ,
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → CIlow ≤ P.CI →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, chi1 P0 c d ≤ x → x ≤ xsplit P0 c →
              (|airyZero 1| + |airyZero 2|) / 2 ≤ kappaComb * sigmaHat P0 c x →
                kappaComb * sigmaHat P0 c x ≤ (|airyZero n0s| + |airyZero (n0s + 1)|) / 2 →
                  hhatProf P c d x ≤ uProf P c d x

theorem low_core (h4 : E4) (h7 : E7) : LowCore := by
  obtain ⟨r4, hr4, H4⟩ := h4
  obtain ⟨r7, hr7, H7⟩ := h7
  obtain ⟨rt, hrt, Ht⟩ := etauReg_of_E1 UpperE1.e1
  obtain ⟨rF, hrF, HF⟩ := UpperA4LowShell.e8cellLow
  obtain ⟨C4b, hC4b, hb⟩ := e4b
  obtain ⟨rW, δ0, Cσ, Cs, hrW, hrW1, hδ0, hCσ, hCs, hwin⟩ := UpperE1.window_const
  obtain ⟨cS, hcS, hPL⟩ := UpperA4PrefLower.a4PrefLower xiStar (xiStar + 1) le_rfl
  obtain ⟨L, hL, hcp⟩ := UpperA4Neg.cpre_upper
  have hkT := kTip_pos
  have hκ := kappaComb_pos
  have hξ := xiStar_pos
  set rs : ℝ := min (min r4 r7) (min rt rF) with hrs
  have hrs0 : 0 < rs := lt_min (lt_min hr4 hr7) (lt_min hrt hrF)
  have hrs4 : rs ≤ r4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrs7 : rs ≤ r7 := (min_le_left _ _).trans (min_le_right _ _)
  have hrst : rs ≤ rt := (min_le_right _ _).trans (min_le_left _ _)
  have hrsF : rs ≤ rF := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R4, hR4, K4⟩ := H4 rs hrs0 hrs4
  obtain ⟨R7, hR7, K7⟩ := H7 rs hrs0 hrs7
  obtain ⟨Rt, hRt, Kt⟩ := Ht rs hrs0 hrst
  obtain ⟨RF, hRF, KF⟩ := HF rs hrs0 hrsF
  let Rcap : ParamRange := ⟨min (kTip / 10) (rW ^ 2 / 24), fun _ => 0, 0, 0⟩
  have hcap : 0 < Rcap.ν0max := lt_min (by positivity) (by positivity)
  refine ⟨mergeR (mergeR (mergeR R4 R7) (mergeR Rt RF)) Rcap,
    lt_min (lt_min (lt_min hR4 hR7) (lt_min hRt hRF)) hcap, fun P0 hP0 n0s hn0s => ?_⟩
  obtain ⟨h01, h0c⟩ := mergeR_ok0 hP0
  obtain ⟨h02, h03⟩ := mergeR_ok0 h01
  obtain ⟨h04, h07⟩ := mergeR_ok0 h02
  obtain ⟨h0t, h0F⟩ := mergeR_ok0 h03
  have hνk : P0.ν0 ≤ kTip / 10 := h0c.1.trans (min_le_left _ _)
  have hνW : P0.ν0 ≤ rW ^ 2 / 24 := h0c.1.trans (min_le_right _ _)
  obtain ⟨C4, hC4, K4'⟩ := K4 P0 h04
  obtain ⟨_C7, -, K7'⟩ := K7 P0 h07
  obtain ⟨Cτ, hCτ, Kt'⟩ := Kt P0 h0t
  obtain ⟨CL, hCL, KF'⟩ := KF P0 h0F
  have hCL0 : 0 < CL := by linarith
  -- constants of the negative side
  set Cp : ℝ := (1 + 2 * C4) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C4 * 1 with hCp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  obtain ⟨K, hK0, hKneg⟩ := UpperA4Neg.neg_bdd_pt (Cp := Cp) (Cs := Cs) (CB := C4) (CE := C4) (C4 := C4b)
    hCp0 hCs.le (by linarith) (by linarith) hC4b.le
  set V : ℝ := (|airyZero n0s| + |airyZero (n0s + 1)|) / 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨ciLow cS CL (n0s : ℝ) K V Cτ P0.Kδ, fun P hP hPR hn hCI D hD => ?_⟩
  obtain ⟨hPR1, hPRc⟩ := mergeR_ok hPR
  obtain ⟨hPR2, hPR3⟩ := mergeR_ok hPR1
  obtain ⟨hPR4, hPR7⟩ := mergeR_ok hPR2
  obtain ⟨hPRt, hPRF⟩ := mergeR_ok hPR3
  obtain ⟨C', hC', KF''⟩ := KF' P hP hPRF
  obtain ⟨c04, h04'⟩ := K4' P hP hPR4 D hD
  obtain ⟨C7, hC7, K7''⟩ := K7' P hP hPR7
  obtain ⟨c07, h07'⟩ := K7'' D hD
  obtain ⟨c0t, h0t'⟩ := Kt' P hP hPRt D hD
  obtain ⟨c0F, h0F'⟩ := KF'' D hD
  subst hP
  subst hn
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1_spec P.toCutoffParams
  obtain ⟨c1xl, hc1xl, hxl⟩ := UpperE1.xsplit_lt P.toCutoffParams hνk hrW hνW
  obtain ⟨c1pl, hc1pl, hpl⟩ := hPL P.toCutoffParams
  obtain ⟨c1e, hc1e, he⟩ := ewin_small (by linarith : (0:ℝ) ≤ C7)
  obtain ⟨c1m, hc1m, hm⟩ := small_log (A := Cτ * P.Kδ) (by have := P.Kδ_pos; positivity)
  refine ⟨max c04 (max c07 (max c0t (max c0F (max (300 * D + 1) (max c1s
    (max c1xl (max c1pl (max c1e (max c1m 3))))))))), fun c hc d hd x hx1 hx2 hx3 hx4 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc4, hc7, hct, hcF, hcD, hcs, hcxl, hcpl, hce, hcm, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hdsm := UpperA4.d_small hD hcD hd
  obtain ⟨hξ1, hτ1⟩ := hs c hcs d hdsm
  have hlog := log_ge_one hc3
  have hxξ : xiStar < x := lt_of_lt_of_le hξ1 hx1
  have hxW : x < xiStar + rW := lt_of_le_of_lt hx2 (hxl c hcxl)
  have hv1 : 1 ≤ kappaComb * sigmaHat P.toCutoffParams c x := by
    have h1 : (233 / 100 : ℝ) < -airyZero 1 := by linarith [airyZero_one.2]
    have h2 : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
    have h3 : |airyZero 1| ≤ |airyZero 2| := by
      rw [h2, abs_of_neg (airyZero_neg 2)]
      have := airyZero_strictAnti (n := 1) le_rfl; linarith
    linarith only [hx3, h1, h2, h3]
  have hxmem : xiStar - rs ≤ x := by linarith
  -- δ, τ
  have hKδ := P.Kδ_pos
  have hcm' := hm c hcm
  have hp1 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hp1' : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
  have hlogp : 0 < Real.log c := by linarith
  have hδ0' : 0 < delta P.toCutoffParams c := by
    unfold delta
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  have hid1 : c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c = P.Kδ * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    unfold delta
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [← this]; ring
  have hτbd : Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c < 1 := by
    have : Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c =
        Cτ * (c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c) := by ring
    rw [this, hid1]; nlinarith only [hcm']
  have hδ1 : delta P.toCutoffParams c ≤ 1 := by
    have : delta P.toCutoffParams c ≤ Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c := by
      have h1 : 1 ≤ Cτ * c ^ (1 / 3 : ℝ) := by nlinarith only [hCτ, hp1']
      nlinarith only [h1, hδ0']
    linarith only [this, hτbd]
  obtain ⟨hσ, -, -⟩ := h0t' c hct d hd
  obtain ⟨hσ1, hσ2⟩ := hσ x ⟨hxmem, hx2⟩
  have hτ0 : 0 < tauReg P.toCutoffParams c (aOfX x) := by
    unfold tauReg
    have : 0 < delta P.toCutoffParams c / Cτ := div_pos hδ0' (by linarith)
    exact mul_pos hp1 (lt_of_lt_of_le this hσ1)
  have hτC : tauReg P.toCutoffParams c (aOfX x) ≤ Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c := by
    unfold tauReg
    have := mul_le_mul_of_nonneg_left hσ2 hp1.le
    nlinarith only [this]
  have hτ1' : tauReg P.toCutoffParams c (aOfX x) < 1 := lt_of_le_of_lt hτC hτbd
  -- E4, E7
  obtain ⟨Esm, Xi, -, -, -, hid, hbd, -, -⟩ := h07' c hc7 d hd
  obtain ⟨Cpre, B1, hCpreC, -, hH⟩ := h04' c hc4 d hd
  obtain ⟨hCpos, -, hBB, -, -, hEtil⟩ := hH x hxmem hx2
  obtain ⟨hEt, -⟩ := hEtil
  have hCpre_le : Cpre x ≤ Cp := by
    have := hcp Cpre C4 (delta P.toCutoffParams c) c x 1 hCpreC (by linarith) hδ0'.le hδ1 hc1 hxξ.le
      (by linarith [hxW, hrW1])
      (fun y hy => (hH y (by linarith [hy.1, hrs0]) (hy.2.trans hx2)).2.1)
      ((hH xiStar (by linarith) (by linarith)).2.2.2.1 le_rfl)
    exact this
  have hBB' : |B1 (aOfX x)| ≤ C4 * c ^ (-(2 / 3) : ℝ) :=
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) hBB
  have hCsub := (hwin x hxξ hxW).2.1
  obtain ⟨-, -, h3b, h4b, -, -⟩ := hb _ hτ0 hτ1'
  have hneg := hKneg c (kappaComb * sigmaHat P.toCutoffParams c x) V (tauReg P.toCutoffParams c (aOfX x)) x
    (-hhatProf P c d x * Real.exp (c * Lfun x)) (Cpre x) (CsubUp x) (B1 (aOfX x)) _ hc1 hv1 hx4 hτ0 hτ1'
    hxξ.le hCpos.le hCpre_le hCsub hBB' (hEt (by linarith)) (h3b _ hv1) (h4b _ hv1) (by ring)
  -- the cell
  obtain ⟨n, hn2, hnn, hcell⟩ := UpperA4Cell.cell_exists hn0s hx3 hx4
  have hW := h0F' c hcF d hd n hn2 hnn _ hcell
  have hPref := hpl c hcpl x hxξ.le (by linarith [hxW, hrW1])
  have hE := he c hce (sigmaHat P.toCutoffParams c x) (Esm x + Xi x) (hbd x hxmem hx2).2.2
  have hn0P : (0 : ℝ) < P.n0 := by exact_mod_cast (by omega : 0 < P.n0)
  exact low_pt hcS (by linarith) hn0P hK0 hV0 (by linarith) hc3 (hid x hxmem hx2) hE hPref hW hneg hτC hCI

/-- The datum form of `LowCore` (the low-cell part of `A4CoreOf D`). `E4` is `e4Of D`; `E7Of D` is the input. -/
def LowCoreOf (D : OuterStrip.UpperDatum) : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∀ n0s : ℕ, 2 ≤ n0s →
    ∃ CIlow : ℝ,
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → CIlow ≤ P.CI →
        ∀ Dc : ℝ, 0 < Dc → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ Dc * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, UpperE1.chi1Of D.toOuterTipDatum P0 c d ≤ x → x ≤ UpperE1.xsplitOf D.toOuterTipDatum P0 c →
              (|airyZero 1| + |airyZero 2|) / 2 ≤ kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x →
                kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x ≤ (|airyZero n0s| + |airyZero (n0s + 1)|) / 2 →
                  OuterStrip.hhatProfOf D P c d x ≤ OuterStrip.uProfOf D P c d x

/-- **Low-cell core over `D`** (datum form of `low_core`): the Virasoro proof with the `Of` objects. -/
theorem low_coreOf (D : OuterStrip.UpperDatum) (h7 : UpperE7.E7Of D) : LowCoreOf D := by
  obtain ⟨r4, hr4, H4⟩ := e4Of D
  obtain ⟨r7, hr7, H7⟩ := h7
  obtain ⟨rt, hrt, Ht⟩ := etauRegOf_of_E1Of D (UpperE1.e1Of D)
  obtain ⟨rF, hrF, HF⟩ := UpperA4LowShell.e8cellLowOf D
  obtain ⟨C4b, hC4b, hb⟩ := e4b
  obtain ⟨rW, δ0, Cσ, Cs, hrW, hrW1, hδ0, hCσ, hCs, hwin⟩ := UpperE1.window_constOf D
  obtain ⟨cS, hcS, hPL⟩ := UpperA4PrefLower.a4PrefLowerOf_thm D xiStar (xiStar + 1) le_rfl
  obtain ⟨L, hL, hcp⟩ := UpperA4Neg.cpre_upperOf D
  have hkT := kTip_pos
  have hκ := kappaComb_pos
  have hξ := xiStar_pos
  set rs : ℝ := min (min r4 r7) (min rt rF) with hrs
  have hrs0 : 0 < rs := lt_min (lt_min hr4 hr7) (lt_min hrt hrF)
  have hrs4 : rs ≤ r4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrs7 : rs ≤ r7 := (min_le_left _ _).trans (min_le_right _ _)
  have hrst : rs ≤ rt := (min_le_right _ _).trans (min_le_left _ _)
  have hrsF : rs ≤ rF := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R4, hR4, K4⟩ := H4 rs hrs0 hrs4
  obtain ⟨R7, hR7, K7⟩ := H7 rs hrs0 hrs7
  obtain ⟨Rt, hRt, Kt⟩ := Ht rs hrs0 hrst
  obtain ⟨RF, hRF, KF⟩ := HF rs hrs0 hrsF
  let Rcap : ParamRange := ⟨min (kTip / 10) (rW ^ 2 / 24), fun _ => 0, 0, 0⟩
  have hcap : 0 < Rcap.ν0max := lt_min (by positivity) (by positivity)
  refine ⟨mergeR (mergeR (mergeR R4 R7) (mergeR Rt RF)) Rcap,
    lt_min (lt_min (lt_min hR4 hR7) (lt_min hRt hRF)) hcap, fun P0 hP0 n0s hn0s => ?_⟩
  obtain ⟨h01, h0c⟩ := mergeR_ok0 hP0
  obtain ⟨h02, h03⟩ := mergeR_ok0 h01
  obtain ⟨h04, h07⟩ := mergeR_ok0 h02
  obtain ⟨h0t, h0F⟩ := mergeR_ok0 h03
  have hνk : P0.ν0 ≤ kTip / 10 := h0c.1.trans (min_le_left _ _)
  have hνW : P0.ν0 ≤ rW ^ 2 / 24 := h0c.1.trans (min_le_right _ _)
  obtain ⟨C4, hC4, K4'⟩ := K4 P0 h04
  obtain ⟨_C7, -, K7'⟩ := K7 P0 h07
  obtain ⟨Cτ, hCτ, Kt'⟩ := Kt P0 h0t
  obtain ⟨CL, hCL, KF'⟩ := KF P0 h0F
  have hCL0 : 0 < CL := by linarith
  -- constants of the negative side
  set Cp : ℝ := (1 + 2 * C4) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C4 * 1 with hCp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  obtain ⟨K, hK0, hKneg⟩ := UpperA4Neg.neg_bdd_pt (Cp := Cp) (Cs := Cs) (CB := C4) (CE := C4) (C4 := C4b)
    hCp0 hCs.le (by linarith) (by linarith) hC4b.le
  set V : ℝ := (|airyZero n0s| + |airyZero (n0s + 1)|) / 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨ciLow cS CL (n0s : ℝ) K V Cτ P0.Kδ, fun P hP hPR hn hCI Dc hDc => ?_⟩
  obtain ⟨hPR1, hPRc⟩ := mergeR_ok hPR
  obtain ⟨hPR2, hPR3⟩ := mergeR_ok hPR1
  obtain ⟨hPR4, hPR7⟩ := mergeR_ok hPR2
  obtain ⟨hPRt, hPRF⟩ := mergeR_ok hPR3
  obtain ⟨C', hC', KF''⟩ := KF' P hP hPRF
  obtain ⟨c04, h04'⟩ := K4' P hP hPR4 Dc hDc
  obtain ⟨C7, hC7, K7''⟩ := K7' P hP hPR7
  obtain ⟨c07, h07'⟩ := K7'' Dc hDc
  obtain ⟨c0t, h0t'⟩ := Kt' P hP hPRt Dc hDc
  obtain ⟨c0F, h0F'⟩ := KF'' Dc hDc
  subst hP
  subst hn
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1xl, hc1xl, hxl⟩ := UpperE1.xsplit_ltOf D.toOuterTipDatum P.toCutoffParams hνk hrW hνW
  obtain ⟨c1pl, hc1pl, hpl⟩ := hPL P.toCutoffParams
  obtain ⟨c1e, hc1e, he⟩ := ewin_small (by linarith : (0:ℝ) ≤ C7)
  obtain ⟨c1m, hc1m, hm⟩ := small_log (A := Cτ * P.Kδ) (by have := P.Kδ_pos; positivity)
  refine ⟨max c04 (max c07 (max c0t (max c0F (max (300 * Dc + 1) (max c1s
    (max c1xl (max c1pl (max c1e (max c1m 3))))))))), fun c hc d hd x hx1 hx2 hx3 hx4 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc4, hc7, hct, hcF, hcD, hcs, hcxl, hcpl, hce, hcm, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hdsm := UpperA4.d_small hDc hcD hd
  obtain ⟨hξ1, hτ1⟩ := hs c hcs d hdsm
  have hlog := log_ge_one hc3
  have hxξ : xiStar < x := lt_of_lt_of_le hξ1 hx1
  have hxW : x < xiStar + rW := lt_of_le_of_lt hx2 (hxl c hcxl)
  have hv1 : 1 ≤ kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := by
    have h1 : (233 / 100 : ℝ) < -airyZero 1 := by linarith [airyZero_one.2]
    have h2 : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
    have h3 : |airyZero 1| ≤ |airyZero 2| := by
      rw [h2, abs_of_neg (airyZero_neg 2)]
      have := airyZero_strictAnti (n := 1) le_rfl; linarith
    linarith only [hx3, h1, h2, h3]
  have hxmem : xiStar - rs ≤ x := by linarith
  -- δ, τ
  have hKδ := P.Kδ_pos
  have hcm' := hm c hcm
  have hp1 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hp1' : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
  have hlogp : 0 < Real.log c := by linarith
  have hδ0' : 0 < delta P.toCutoffParams c := by
    unfold delta
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  have hid1 : c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c = P.Kδ * (c ^ (-(2 / 3) : ℝ) * Real.log c) := by
    unfold delta
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [← this]; ring
  have hτbd : Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c < 1 := by
    have : Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c =
        Cτ * (c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c) := by ring
    rw [this, hid1]; nlinarith only [hcm']
  have hδ1 : delta P.toCutoffParams c ≤ 1 := by
    have : delta P.toCutoffParams c ≤ Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c := by
      have h1 : 1 ≤ Cτ * c ^ (1 / 3 : ℝ) := by nlinarith only [hCτ, hp1']
      nlinarith only [h1, hδ0']
    linarith only [this, hτbd]
  obtain ⟨hσ, -, -⟩ := h0t' c hct d hd
  obtain ⟨hσ1, hσ2⟩ := hσ x ⟨hxmem, hx2⟩
  have hτ0 : 0 < tauReg P.toCutoffParams c (aOfX x) := by
    unfold tauReg
    have : 0 < delta P.toCutoffParams c / Cτ := div_pos hδ0' (by linarith)
    exact mul_pos hp1 (lt_of_lt_of_le this hσ1)
  have hτC : tauReg P.toCutoffParams c (aOfX x) ≤ Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c := by
    unfold tauReg
    have := mul_le_mul_of_nonneg_left hσ2 hp1.le
    nlinarith only [this]
  have hτ1' : tauReg P.toCutoffParams c (aOfX x) < 1 := lt_of_le_of_lt hτC hτbd
  -- E4, E7
  obtain ⟨Esm, Xi, -, -, -, hid, hbd, -, -⟩ := h07' c hc7 d hd
  obtain ⟨Cpre, B1, hCpreC, -, hH⟩ := h04' c hc4 d hd
  obtain ⟨hCpos, -, hBB, -, -, hEtil⟩ := hH x hxmem hx2
  obtain ⟨hEt, -⟩ := hEtil
  have hCpre_le : Cpre x ≤ Cp := by
    have := hcp Cpre C4 (delta P.toCutoffParams c) c x 1 hCpreC (by linarith) hδ0'.le hδ1 hc1 hxξ.le
      (by linarith [hxW, hrW1])
      (fun y hy => (hH y (by linarith [hy.1, hrs0]) (hy.2.trans hx2)).2.1)
      ((hH xiStar (by linarith) (by linarith)).2.2.2.1 le_rfl)
    exact this
  have hBB' : |B1 (aOfX x)| ≤ C4 * c ^ (-(2 / 3) : ℝ) :=
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) hBB
  have hCsub := (hwin x hxξ hxW).2.1
  obtain ⟨-, -, h3b, h4b, -, -⟩ := hb _ hτ0 hτ1'
  have hneg := hKneg c (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) V (tauReg P.toCutoffParams c (aOfX x)) x
    (-OuterStrip.hhatProfOf D P c d x * Real.exp (c * Lfun x)) (Cpre x) (D.CsubUp x) (B1 (aOfX x)) _ hc1 hv1 hx4 hτ0 hτ1'
    hxξ.le hCpos.le hCpre_le hCsub hBB' (hEt (by linarith)) (h3b _ hv1) (h4b _ hv1) (by ring)
  -- the cell
  obtain ⟨n, hn2, hnn, hcell⟩ := UpperA4Cell.cell_exists hn0s hx3 hx4
  have hW := h0F' c hcF d hd n hn2 hnn _ hcell
  have hPref := hpl c hcpl x hxξ.le (by linarith [hxW, hrW1])
  have hE := he c hce (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (Esm x + Xi x) (hbd x hxmem hx2).2.2
  have hn0P : (0 : ℝ) < P.n0 := by exact_mod_cast (by omega : 0 < P.n0)
  exact low_ptOf D hcS (by linarith) hn0P hK0 hV0 (by linarith) hc3 (hid x hxmem hx2) hE hPref hW hneg hτC hCI


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCore.low_coreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_coreOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCore.low_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_core

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4LowCore
