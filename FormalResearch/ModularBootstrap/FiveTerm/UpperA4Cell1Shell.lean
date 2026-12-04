module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefLower
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4First
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfE4b
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauRegOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Window
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Slope
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Of
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref

/-!
# FIVE-U assembly A4, cell 1: the `UniformEst`-shell instantiation

`Cell1Core` is the cell-1 part of `A4Core` (`UpperA4Shell`): `ĥ_0(x) ≤ u(x)` for
`x ∈ [χ'_1 + C_1^x c'^{-2} log c', x_split]` with `κ σ̂(x) ≤ (|a_1| + |a_2|)/2` (the Voronoi cell of the first Airy zero), in the
quantifier shape of `A4Core` without the data `n_0^*, C_b, C_I^{low}` (which cell 1 does not use):
`∃ R, ∀ P_0 ∈ R, ∃ C_1^x, ∀ P over P_0 in R, ∀ D, ∃ c_min, ∀ c ≥ c_min, ∀ d, ∀ x, …`.

`cell1_core : E4 → E7 → Cell1Core` combines the shells of `E4`, `E7`, `ETauReg` (`etauReg_of_E1 e1`), `E8cellFirst` (`e8cellFirst`)
(each keeps its own constant: no monotonicity in `C` is needed), the proved `E4b`, `a4PrefLower` on `[ξ_*, ξ_* + 1]`,
`UpperE1.window_const` (`C^up_sub`), `cpre_upper`, `neg_bdd_pt`, `cell1_pt`.
Quantifier check (A4 run 5): the constant `C_1^x = c1x …` depends on `P_0` only (through `C_{E4}, C_{ETauReg}, C_w`, `K_δ`), and is chosen before `P`;
`C'` of `e8cellFirst` is not used.  No mismatch with `A4Core` was found; the cell window enters only as `κσ̂(x) ≤ V`, `V = (|a_1| + |a_2|)/2`.
Class: proved (given `E4`, `E7`).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1Shell

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4Cell1 UpperA4Pref

/-- The cell-1 part of `A4Core`. -/
def Cell1Core : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ C1x : ℝ, 0 ≤ C1x ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, chi1 P0 c d + C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ x → x ≤ xsplit P0 c →
              kappaComb * sigmaHat P0 c x ≤ (|airyZero 1| + |airyZero 2|) / 2 →
                hhatProf P c d x ≤ uProf P c d x

/-- `A c^{-2/3} log c < 1` for `c` large. -/
lemma small_log {A : ℝ} (hA : 0 ≤ A) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → A * (c ^ (-(2 / 3) : ℝ) * Real.log c) < 1 := by
  refine ⟨max 1 ((3 * A + 1) ^ 3), le_max_left _ _, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc3 : (3 * A + 1) ^ 3 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl := UpperA4.log_le_three_rpow hc1
  have hp : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hq : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hcube : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have ht : 3 * A + 1 ≤ c ^ (1 / 3 : ℝ) := by
    by_contra hcon
    push Not at hcon
    have := pow_lt_pow_left₀ hcon hp.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [hcube] at this
    linarith only [this, hc3]
  have e : c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
  have h1 : c ^ (-(2 / 3) : ℝ) * Real.log c ≤ c ^ (-(2 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left hl hq.le
  -- `A q log c ≤ 3 A q t`, and `q t t = 1`, `t ≥ 3A+1`  ⇒  `3 A q t < 1`
  have h2 : A * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ 3 * A * (c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h1 hA
    nlinarith only [this]
  have hqt : 0 < c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) := mul_pos hq hp
  have h3 : (3 * A + 1) * (c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht hqt.le
    nlinarith only [this, e]
  nlinarith only [h2, h3, hqt]

/-- `|a_1| + d ≥ 1` for `|d| ≤ 1/100`. -/
lemma first_ge_one {d : ℝ} (hd : |d| ≤ 1 / 100) : 1 ≤ |airyZero 1| + d := by
  have h1 : (233 / 100 : ℝ) < -airyZero 1 := by linarith [airyZero_one.2]
  have h2 : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have := (abs_le.mp hd).1
  linarith only [h1, h2, this]

/-- Merge of two parameter ranges (`UniformEstBuf.and`). -/
def mergeR (R1 R2 : ParamRange) : ParamRange :=
  ⟨min R1.ν0max R2.ν0max, fun ν => max (R1.Kmin ν) (R2.Kmin ν), max R1.CIlin R2.CIlin, max R1.n0min R2.n0min⟩

lemma mergeR_ok0 {R1 R2 : ParamRange} {P0 : CutoffParams} (h : (mergeR R1 R2).ok0 P0) :
    R1.ok0 P0 ∧ R2.ok0 P0 :=
  ⟨⟨h.1.trans (min_le_left _ _), (le_max_left _ _).trans h.2⟩,
    ⟨h.1.trans (min_le_right _ _), (le_max_right _ _).trans h.2⟩⟩

lemma mergeR_ok {R1 R2 : ParamRange} {P : UpperParams} (h : (mergeR R1 R2).ok P) : R1.ok P ∧ R2.ok P :=
  ⟨⟨(mergeR_ok0 h.1).1, (add_le_add le_rfl (le_max_left _ _)).trans h.2.1, (le_max_left _ _).trans h.2.2⟩,
    ⟨(mergeR_ok0 h.1).2, (add_le_add le_rfl (le_max_right _ _)).trans h.2.1, (le_max_right _ _).trans h.2.2⟩⟩

/-- `Cell1Core` from `E4`, `E7` (the other inputs are proved). -/
theorem cell1_core (h4 : E4) (h7 : E7) : Cell1Core := by
  obtain ⟨r4, hr4, H4⟩ := h4
  obtain ⟨r7, hr7, H7⟩ := h7
  obtain ⟨rt, hrt, Ht⟩ := etauReg_of_E1 UpperE1.e1
  obtain ⟨rF, hrF, HF⟩ := UpperA4First.e8cellFirst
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
    lt_min (lt_min (lt_min hR4 hR7) (lt_min hRt hRF)) hcap, fun P0 hP0 => ?_⟩
  obtain ⟨h01, h0c⟩ := mergeR_ok0 hP0
  obtain ⟨h02, h03⟩ := mergeR_ok0 h01
  obtain ⟨h04, h07⟩ := mergeR_ok0 h02
  obtain ⟨h0t, h0F⟩ := mergeR_ok0 h03
  have hνk : P0.ν0 ≤ kTip / 10 := h0c.1.trans (min_le_left _ _)
  have hνW : P0.ν0 ≤ rW ^ 2 / 24 := h0c.1.trans (min_le_right _ _)
  obtain ⟨C4, hC4, K4'⟩ := K4 P0 h04
  obtain ⟨_C7, -, K7'⟩ := K7 P0 h07
  obtain ⟨Cτ, hCτ, Kt'⟩ := Kt P0 h0t
  obtain ⟨Cw, hCw, KF'⟩ := KF P0 h0F
  have hCw0 : 0 < Cw := by linarith
  -- constants of the negative side
  set Cp : ℝ := (1 + 2 * C4) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C4 * 1 with hCp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  obtain ⟨K, hK0, hKneg⟩ := UpperA4Neg.neg_bdd_pt (Cp := Cp) (Cs := Cs) (CB := C4) (CE := C4) (C4 := C4b)
    hCp0 hCs.le (by linarith) (by linarith) hC4b.le
  set V : ℝ := (|airyZero 1| + |airyZero 2|) / 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨c1x cS Cw kappaComb kTip K V Cτ P0.Kδ, ?_, fun P hP hPR D hD => ?_⟩
  · unfold c1x
    have := P0.Kδ_pos
    positivity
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
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1_spec P.toCutoffParams
  obtain ⟨c1v, hc1v, hv⟩ := UpperA4.v_ge_first P.toCutoffParams hνk
  obtain ⟨c1sl, hc1sl, hsl⟩ := UpperA4Slope.sigma_slope P.toCutoffParams
  obtain ⟨c1xl, hc1xl, hxl⟩ := UpperE1.xsplit_lt P.toCutoffParams hνk hrW hνW
  obtain ⟨c1pl, hc1pl, hpl⟩ := hPL P.toCutoffParams
  obtain ⟨c1e, hc1e, he⟩ := ewin_small (by linarith : (0:ℝ) ≤ C7)
  obtain ⟨c1m, hc1m, hm⟩ := small_log (A := Cτ * P.Kδ) (by have := P.Kδ_pos; positivity)
  refine ⟨max c04 (max c07 (max c0t (max c0F (max (300 * D + 1) (max c1s (max c1v (max c1sl
    (max c1xl (max c1pl (max c1e (max c1m 3))))))))))), fun c hc d hd x hx1 hx2 hx3 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc4, hc7, hct, hcF, hcD, hcs, hcv, hcsl, hcxl, hcpl, hce, hcm, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hdsm := UpperA4.d_small hD hcD hd
  obtain ⟨hξ1, hτ1⟩ := hs c hcs d hdsm
  have hlog := log_ge_one hc3
  have hq : 0 ≤ c ^ (-2 : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) (by linarith)
  have hC1x0 : 0 ≤ c1x cS Cw kappaComb kTip K V Cτ P.Kδ := by
    unfold c1x
    have := P.Kδ_pos
    positivity
  have hx1' : chi1 P.toCutoffParams c d ≤ x :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hC1x0 hq)) hx1
  have hxξ : xiStar < x := lt_of_lt_of_le hξ1 hx1'
  have hxW : x < xiStar + rW := lt_of_le_of_lt hx2 (hxl c hcxl)
  have hκc := UpperA4.kappa_sigmaHat_chi1 hc0 hτ1
  have hvfirst := hv c hcv d hξ1 hκc x hx1' hx2
  have hv1 : 1 ≤ kappaComb * sigmaHat P.toCutoffParams c x := (first_ge_one hdsm).trans hvfirst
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
    (-hhatProf P c d x * Real.exp (c * Lfun x)) (Cpre x) (CsubUp x) (B1 (aOfX x)) _ hc1 hv1 hx3 hτ0 hτ1'
    hxξ.le hCpos.le hCpre_le hCsub hBB' (hEt (by linarith)) (h3b _ hv1) (h4b _ hv1) (by ring)
  have hW := h0F' c hcF d hd _ hvfirst hx3
  have hW' : Cw⁻¹ * (kappaComb * sigmaHat P.toCutoffParams c x - (|airyZero 1| + d)) ≤
      (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re := by
    have e : kappaComb * sigmaHat P.toCutoffParams c x - |airyZero 1| - d =
        kappaComb * sigmaHat P.toCutoffParams c x - (|airyZero 1| + d) := by ring
    rw [e] at hW; exact hW
  have hPref := hpl c hcpl x hxξ.le (by linarith [hxW, hrW1])
  have hE := he c hce (sigmaHat P.toCutoffParams c x) (Esm x + Xi x) (hbd x hxmem hx2).2.2
  exact cell1_pt hcS hCw hK0 hV0 (by linarith) hc3 (hid x hxmem hx2) hE hPref hW'
    (hsl c hcsl d hdsm x hx1' (by linarith [hxW, hrW1])) hneg hτC hx1

/-- The datum form of `Cell1Core` (the cell-1 part of `A4CoreOf D`). `E4` is `e4Of D` (unconditional); `E7Of D` is the input. -/
def Cell1CoreOf (D : OuterStrip.UpperDatum) : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ C1x : ℝ, 0 ≤ C1x ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P →
        ∀ Dc : ℝ, 0 < Dc → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ Dc * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, UpperE1.chi1Of D.toOuterTipDatum P0 c d + C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ x →
              x ≤ UpperE1.xsplitOf D.toOuterTipDatum P0 c →
                kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x ≤ (|airyZero 1| + |airyZero 2|) / 2 →
                  OuterStrip.hhatProfOf D P c d x ≤ OuterStrip.uProfOf D P c d x

/-- **Cell-1 core over `D`** (datum form of `cell1_core`): the same comparison with the `Of` objects; the proof is the Virasoro one. -/
theorem cell1_coreOf (D : OuterStrip.UpperDatum) (h7 : UpperE7.E7Of D) : Cell1CoreOf D := by
  obtain ⟨r4, hr4, H4⟩ := e4Of D
  obtain ⟨r7, hr7, H7⟩ := h7
  obtain ⟨rt, hrt, Ht⟩ := etauRegOf_of_E1Of D (UpperE1.e1Of D)
  obtain ⟨rF, hrF, HF⟩ := UpperA4First.e8cellFirstOf D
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
    lt_min (lt_min (lt_min hR4 hR7) (lt_min hRt hRF)) hcap, fun P0 hP0 => ?_⟩
  obtain ⟨h01, h0c⟩ := mergeR_ok0 hP0
  obtain ⟨h02, h03⟩ := mergeR_ok0 h01
  obtain ⟨h04, h07⟩ := mergeR_ok0 h02
  obtain ⟨h0t, h0F⟩ := mergeR_ok0 h03
  have hνk : P0.ν0 ≤ kTip / 10 := h0c.1.trans (min_le_left _ _)
  have hνW : P0.ν0 ≤ rW ^ 2 / 24 := h0c.1.trans (min_le_right _ _)
  obtain ⟨C4, hC4, K4'⟩ := K4 P0 h04
  obtain ⟨_C7, -, K7'⟩ := K7 P0 h07
  obtain ⟨Cτ, hCτ, Kt'⟩ := Kt P0 h0t
  obtain ⟨Cw, hCw, KF'⟩ := KF P0 h0F
  have hCw0 : 0 < Cw := by linarith
  -- constants of the negative side
  set Cp : ℝ := (1 + 2 * C4) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C4 * 1 with hCp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  obtain ⟨K, hK0, hKneg⟩ := UpperA4Neg.neg_bdd_pt (Cp := Cp) (Cs := Cs) (CB := C4) (CE := C4) (C4 := C4b)
    hCp0 hCs.le (by linarith) (by linarith) hC4b.le
  set V : ℝ := (|airyZero 1| + |airyZero 2|) / 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨c1x cS Cw kappaComb kTip K V Cτ P0.Kδ, ?_, fun P hP hPR Dc hDc => ?_⟩
  · unfold c1x
    have := P0.Kδ_pos
    positivity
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
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1v, hc1v, hv⟩ := UpperA4.v_ge_firstOf D.toOuterTipDatum P.toCutoffParams hνk
  obtain ⟨c1sl, hc1sl, hsl⟩ := UpperA4Slope.sigma_slopeOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1xl, hc1xl, hxl⟩ := UpperE1.xsplit_ltOf D.toOuterTipDatum P.toCutoffParams hνk hrW hνW
  obtain ⟨c1pl, hc1pl, hpl⟩ := hPL P.toCutoffParams
  obtain ⟨c1e, hc1e, he⟩ := ewin_small (by linarith : (0:ℝ) ≤ C7)
  obtain ⟨c1m, hc1m, hm⟩ := small_log (A := Cτ * P.Kδ) (by have := P.Kδ_pos; positivity)
  refine ⟨max c04 (max c07 (max c0t (max c0F (max (300 * Dc + 1) (max c1s (max c1v (max c1sl
    (max c1xl (max c1pl (max c1e (max c1m 3))))))))))), fun c hc d hd x hx1 hx2 hx3 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc4, hc7, hct, hcF, hcD, hcs, hcv, hcsl, hcxl, hcpl, hce, hcm, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hdsm := UpperA4.d_small hDc hcD hd
  obtain ⟨hξ1, hτ1⟩ := hs c hcs d hdsm
  have hlog := log_ge_one hc3
  have hq : 0 ≤ c ^ (-2 : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) (by linarith)
  have hC1x0 : 0 ≤ c1x cS Cw kappaComb kTip K V Cτ P.Kδ := by
    unfold c1x
    have := P.Kδ_pos
    positivity
  have hx1' : UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d ≤ x :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hC1x0 hq)) hx1
  have hxξ : xiStar < x := lt_of_lt_of_le hξ1 hx1'
  have hxW : x < xiStar + rW := lt_of_le_of_lt hx2 (hxl c hcxl)
  have hκc := UpperA4.kappa_sigmaHatOf_chi1 D.toOuterTipDatum hc0 hτ1
  have hvfirst := hv c hcv d hξ1 hκc x hx1' hx2
  have hv1 : 1 ≤ kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := (first_ge_one hdsm).trans hvfirst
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
    (-OuterStrip.hhatProfOf D P c d x * Real.exp (c * Lfun x)) (Cpre x) (D.CsubUp x) (B1 (aOfX x)) _ hc1 hv1 hx3 hτ0 hτ1'
    hxξ.le hCpos.le hCpre_le hCsub hBB' (hEt (by linarith)) (h3b _ hv1) (h4b _ hv1) (by ring)
  have hW := h0F' c hcF d hd _ hvfirst hx3
  have hW' : Cw⁻¹ * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - (|airyZero 1| + d)) ≤
      (UpperE8.WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re := by
    have e : kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - |airyZero 1| - d =
        kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - (|airyZero 1| + d) := by ring
    rw [e] at hW; exact hW
  have hPref := hpl c hcpl x hxξ.le (by linarith [hxW, hrW1])
  have hE := he c hce (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (Esm x + Xi x) (hbd x hxmem hx2).2.2
  exact cell1_ptOf D hcS hCw hK0 hV0 (by linarith) hc3 (hid x hxmem hx2) hE hPref hW'
    (hsl c hcsl d hdsm x hx1' (by linarith [hxW, hrW1])) hneg hτC hx1


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1Shell.cell1_coreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell1_coreOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1Shell.cell1_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell1_core

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1Shell
