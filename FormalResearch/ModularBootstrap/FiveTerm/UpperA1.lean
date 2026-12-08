module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA1Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Final

/-!
# FIVE-U assembly A1: `c12_regionII` from `E3` and `E6` (Lemma C12 (2), `cts:regionII-floor`)

`a1_regionII : E3 → E6 → ...`: with `C_2` (`E3`) and `C_1` (`E6`) both chosen before `C_buf, C_I, n_0`, every parameter set
`P` of the combined range with `C_buf ≥ C_b := 4 (C_1 + C_2) + 1` has `g ≥ 0` on `x ≥ x_split` (for `D > 0`, `c ≥ c_min(D)`,
`|d| ≤ D c^{-4/3} log c`).  The proof is the triangle inequality of the TeX: `E6` floor
`u e^{cL} ≥ A (1+ε)(1 + cm - cos u')(1 - C_1 l)`, `cm = R/(1+ε) + C_buf R l`, `l = c^{-1} log c`, and `E3`
`ĥ e^{cL} = A R (cos Θ + e)` (`hankelAmp = A R`, `UpperA1Amp`), `|e| ≤ C_2((cN)^{-1} + c^{-1}) ≤ 2 C_2 l`.
Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.Mixtures UpperE1 UpperE6

/-- The pure inequality of C12 (2). -/
lemma key_ineq {A R E cu cT ex cm Cb C1 C2 l U Hh : ℝ} (hA : 0 < A) (hR : 0 < R) (hE : 1 ≤ E) (hcu : cu ≤ 1)
    (hcT : cT ≤ 1) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCb : 4 * (C1 + C2) + 1 ≤ Cb) (hl : 0 ≤ l)
    (hCl : C1 * l ≤ 1 / 2) (hex : |ex| ≤ 2 * C2 * l) (hcm : cm = R / E + Cb * R * l)
    (hU : A * E * (1 + cm - cu) * (1 - C1 * l) ≤ U) (hH : Hh = A * R * (cT + ex)) : Hh ≤ U := by
  have hE0 : 0 < E := by linarith
  have hcmE : E * cm = R + E * Cb * R * l := by
    rw [hcm]; field_simp
  have h1 : E * cm ≤ E * (1 + cm - cu) := by nlinarith only [hE0, hcu]
  have h2 : 1 / 2 ≤ 1 - C1 * l := by linarith only [hCl]
  have hCb0 : 0 ≤ Cb := by nlinarith only [hCb, hC1, hC2]
  have h3 : A * (1 - C1 * l) * (E * cm) ≤ U := by
    refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
    nlinarith only [hU]
  have h4 : Cb / 2 ≤ E * Cb * (1 - C1 * l) := by
    have : Cb * 1 * (1 / 2) ≤ Cb * E * (1 - C1 * l) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE hCb0) h2 (by norm_num) (by positivity)
    linarith only [this]
  have h5 : R + R * (2 * C2 * l) ≤ (1 - C1 * l) * (R + E * Cb * R * l) := by
    have : 0 ≤ R * l * (E * Cb * (1 - C1 * l) - C1 - 2 * C2) := by
      refine mul_nonneg (by positivity) ?_
      linarith only [h4, hCb, hC1, hC2]
    nlinarith only [this]
  have h6 : Hh ≤ A * R * (1 + 2 * C2 * l) := by
    rw [hH]
    have : cT + ex ≤ 1 + 2 * C2 * l := by linarith only [hcT, (abs_le.mp hex).2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [hcmE] at h3
  calc Hh ≤ A * R * (1 + 2 * C2 * l) := h6
    _ = A * (R + R * (2 * C2 * l)) := by ring
    _ ≤ A * ((1 - C1 * l) * (R + E * Cb * R * l)) := mul_le_mul_of_nonneg_left h5 hA.le
    _ = A * (1 - C1 * l) * (R + E * Cb * R * l) := by ring
    _ ≤ U := h3


/-- `log c ≥ 1` for `c ≥ 3`. -/
lemma one_le_log {c : ℝ} (hc : 3 ≤ c) : 1 ≤ Real.log c := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `c⁻¹ log c ≤ 1/(4 C)` when `c ≥ (4 C)^2 + 3` (`C ≥ 0`): `log c ≤ 2 √c`. -/
lemma l_small {c C : ℝ} (hC : 0 ≤ C) (hc : (4 * C) ^ 2 + 3 ≤ c) : C * (c⁻¹ * Real.log c) ≤ 1 / 2 := by
  have hc0 : 0 < c := by nlinarith only [hc, sq_nonneg (4 * C)]
  have hs : 0 < √c := Real.sqrt_pos.mpr hc0
  have hsq : √c * √c = c := Real.mul_self_sqrt hc0.le
  have hlog : Real.log c ≤ 2 * √c := by
    have h1 : Real.log (√c) ≤ √c - 1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log c = 2 * Real.log (√c) := by
      rw [Real.log_sqrt hc0.le]; ring
    linarith only [h1, h2]
  have h4 : 4 * C ≤ √c := Real.le_sqrt_of_sq_le (by nlinarith only [hc])
  rw [inv_mul_eq_div, ← mul_div_assoc]
  have : C * Real.log c / c ≤ C * (2 * √c) / c := by
    gcongr
  refine this.trans ?_
  rw [div_le_iff₀ hc0]
  nlinarith only [h4, hsq, hs, hC]

/-- **A1 (shell form) over any `D : UpperDatum`** (Lemma C12 (2), `cts:regionII-floor`, `ctu:upper-transfer`).
From `E3Of D` and `E6Of D`: there are ranges (cutoffs `ν_0 ≤ k_tip/10`, `K_δ`, `C_I`, `n_0`) such that for each
admissible `(ν_0, K_δ)` there is `C_b = 4(C_1 + C_2) + 1` with: every `P` over these cutoffs in the range with
`C_buf ≥ C_b` has `g ≥ 0` on `t ≥ c x_split^{(D)2}/3`, for `D_ > 0`, `c ≥ c_min(D_)`, `|d| ≤ D_ c^{-4/3} log c`. -/
theorem a1_regionIIOf (D : UpperDatum) (h3 : UpperE3.E3Of D) (h6 : UpperE6.E6Of D) :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplitOf D.toOuterTipDatum P0 c ^ 2 ≤ t →
              0 ≤ upperTest (srcOf D) (h0Of D P c d) c t := by
  obtain ⟨r3, hr3, H3⟩ := h3
  obtain ⟨r6, hr6, H6⟩ := h6
  obtain ⟨R3, hR3, K3⟩ := H3 (min r3 r6) (lt_min hr3 hr6) (min_le_left _ _)
  obtain ⟨R6, hR6, K6⟩ := H6 (min r3 r6) (lt_min hr3 hr6) (min_le_right _ _)
  have hk := kTip_pos
  refine ⟨⟨min (min R3.ν0max R6.ν0max) (kTip / 10), fun ν => max (R3.Kmin ν) (R6.Kmin ν),
    max R3.CIlin R6.CIlin, max R3.n0min R6.n0min⟩,
    lt_min (lt_min hR3 hR6) (by positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hKb : max (R3.Kmin P0.ν0) (R6.Kmin P0.ν0) ≤ P0.Kδ := hP0b
  have h3ok : R3.ok0 P0 := ⟨hP0a.trans (((min_le_left _ _).trans (min_le_left _ _))), (le_max_left _ _).trans hKb⟩
  have h6ok : R6.ok0 P0 := ⟨hP0a.trans (((min_le_left _ _).trans (min_le_right _ _))), (le_max_right _ _).trans hKb⟩
  obtain ⟨C2, hC2, f3⟩ := K3 P0 h3ok
  obtain ⟨C1, hC1, f6⟩ := K6 P0 h6ok
  refine ⟨4 * (C1 + C2) + 1, by linarith, fun P hP hPR hCb D_ hD => ?_⟩
  subst hP
  obtain ⟨-, hPc, hPd⟩ := hPR
  have hPc' : 2 * P.Cbuf + max R3.CIlin R6.CIlin ≤ P.CI := hPc
  have hPd' : max R3.n0min R6.n0min ≤ P.n0 := hPd
  have hPR3 : R3.ok P := ⟨h3ok, by linarith [le_max_left R3.CIlin R6.CIlin],
    (le_max_left _ _).trans hPd'⟩
  have hPR6 : R6.ok P := ⟨h6ok, by linarith [le_max_right R3.CIlin R6.CIlin],
    (le_max_right _ _).trans hPd'⟩
  obtain ⟨c3, hc3⟩ := f3 P rfl hPR3 D_ hD
  obtain ⟨C', hC', hD6⟩ := f6 P rfl hPR6
  obtain ⟨c6, hc6⟩ := hD6 D_ hD
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  have hN0 : 0 < cumulN (xiStar + rx) := cumulN_pos (by linarith)
  refine ⟨max (max (max c3 c6) (max c1x ((4 * C1) ^ 2 + 3))) (max (Real.exp (1 / cumulN (xiStar + rx)))
    ((16 * P.Kδ) ^ 2 + 1)), fun c hc d hd t ht => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc3', hc6'⟩, ⟨hcx, hcC⟩⟩, ⟨hcexp, hcd⟩⟩ := hc
  have hc3le : 3 ≤ c := by nlinarith only [hcC, sq_nonneg (4 * C1)]
  have hcpos : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlog1 := one_le_log hc3le
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_lt_quarter P.toCutoffParams hcd
  have hl0 : 0 ≤ c⁻¹ * Real.log c := by positivity
  have hCl := l_small (by linarith : 0 ≤ C1) hcC
  have hc1l : c⁻¹ ≤ c⁻¹ * Real.log c := by
    nlinarith only [hlog1, inv_pos.mpr hcpos]
  have hxsp : xiStar + rx ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := hxs c hcx
  have hxs0 : 0 ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := by linarith [xiStar_pos]
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  set x : ℝ := Upper.Membership.xOf c t with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
  have hxs2 : xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2 ≤ 3 * t / c := by
    rw [le_div_iff₀ hcpos]; linarith only [ht]
  have hxge : xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x :=
    (pow_le_pow_iff_left₀ hxs0 hx0 (two_ne_zero)).1 (by rw [hx2]; exact hxs2)
  have hxi : xiStar < x := by linarith
  have ht_eq : c * x ^ 2 / 3 = t := by rw [hx2]; field_simp
  have hgoal : upperTest (srcOf D) (h0Of D P c d) c t = (uProfOf D P c d x - hhatProfOf D P c d x) / 2 := by
    unfold upperTest pairOdd hhatProfOf uProfOf envProfile srcOf
    rw [Mixtures.ofProblem_w, ht_eq]
  rw [hgoal]
  obtain ⟨⟨θ, ex, hθ⟩, -, -⟩ := hc3 c hc3' d hd
  obtain ⟨hfl, -⟩ := hc6 c hc6' d hd
  obtain ⟨-, hexb, hheq⟩ := hθ x hxge
  have hfl := hfl x hxge
  have hAmp := hankelAmpOf_eq_comb D hxi hδ0 (by linarith : delta P.toCutoffParams c < 1)
  obtain ⟨hR0, -, -⟩ := Rdel_facts hxi hδ0 hδ4.le
  have hA := combAmpOf_pos D hδ0 (by linarith : delta P.toCutoffParams c < 1) hxi
  have hE1 : 1 ≤ 1 + epsTip c x := by linarith [epsTip_nonneg hxi hcpos]
  have hNx : cumulN (xiStar + rx) ≤ cumulN x :=
    cumulN_strictMonoOn.monotoneOn (by simp [Set.mem_Ici]; linarith [xiStar_pos]) (by simp [Set.mem_Ici]; linarith [xiStar_pos])
      (by linarith)
  have hlogN : (cumulN (xiStar + rx))⁻¹ ≤ Real.log c := by
    have h1 : 1 / cumulN (xiStar + rx) ≤ Real.log c := by
      rw [Real.le_log_iff_exp_le hcpos]; exact hcexp
    simpa using h1
  have hw : (c * cumulN x)⁻¹ ≤ c⁻¹ * Real.log c := by
    rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcpos.le)
    exact (inv_anti₀ hN0 hNx).trans hlogN
  have hex2 : |ex x| ≤ 2 * C2 * (c⁻¹ * Real.log c) := by
    refine hexb.trans ?_
    have : 0 ≤ C2 := by linarith
    nlinarith only [hw, hc1l, this]
  have hcm : coshm1II P c x = Rdel (delta P.toCutoffParams c) x / (1 + epsTip c x) +
      P.Cbuf * Rdel (delta P.toCutoffParams c) x * (c⁻¹ * Real.log c) := by
    unfold coshm1II
    rw [Real.rpow_neg_one]; ring
  have hU : combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) *
      (1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P.toCutoffParams c x -
        ⌊aTildeOf D.toOuterTipDatum P.toCutoffParams c x⌋))) *
      (1 - C1 * (c⁻¹ * Real.log c)) ≤ uProfOf D P c d x * Real.exp (c * Lfun x) := by
    have e : C1 * c⁻¹ * Real.log c = C1 * (c⁻¹ * Real.log c) := by ring
    rw [e] at hfl
    exact hfl
  have hH : hhatProfOf D P c d x * Real.exp (c * Lfun x) =
      combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + ex x) := by
    rw [hheq, hAmp]
  have hmain := key_ineq hA hR0 hE1 (Real.cos_le_one _) (Real.cos_le_one _) (by linarith : 0 ≤ C1)
    (by linarith : 0 ≤ C2) hCb hl0 hCl hex2 hcm hU hH
  have hexp := Real.exp_pos (c * Lfun x)
  have : hhatProfOf D P c d x ≤ uProfOf D P c d x := le_of_mul_le_mul_right hmain hexp
  linarith

/-- **A1 (shell form).**  From `E3` and `E6`: there are ranges (cutoffs `ν_0 ≤ k_tip/10`, `K_δ`, `C_I`, `n_0`) such that for each
admissible `(ν_0, K_δ)` there is `C_b = 4(C_1 + C_2) + 1` (`C_1`, `C_2` the absolute constants of `E6`, `E3`) with: every
`P` over these cutoffs in the range with `C_buf ≥ C_b` has `g ≥ 0` on `t ≥ c x_split²/3`, for `D > 0`, `c ≥ c_min(D)`,
`|d| ≤ D c^{-4/3} log c`. -/
theorem a1_regionII (h3 : E3) (h6 : E6) :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplit P0 c ^ 2 ≤ t → 0 ≤ upperTest srcVir (h0Vir P c d) c t := by
  obtain ⟨r3, hr3, H3⟩ := h3
  obtain ⟨r6, hr6, H6⟩ := h6
  obtain ⟨R3, hR3, K3⟩ := H3 (min r3 r6) (lt_min hr3 hr6) (min_le_left _ _)
  obtain ⟨R6, hR6, K6⟩ := H6 (min r3 r6) (lt_min hr3 hr6) (min_le_right _ _)
  have hk := kTip_pos
  refine ⟨⟨min (min R3.ν0max R6.ν0max) (kTip / 10), fun ν => max (R3.Kmin ν) (R6.Kmin ν),
    max R3.CIlin R6.CIlin, max R3.n0min R6.n0min⟩,
    lt_min (lt_min hR3 hR6) (by positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hKb : max (R3.Kmin P0.ν0) (R6.Kmin P0.ν0) ≤ P0.Kδ := hP0b
  have h3ok : R3.ok0 P0 := ⟨hP0a.trans (((min_le_left _ _).trans (min_le_left _ _))), (le_max_left _ _).trans hKb⟩
  have h6ok : R6.ok0 P0 := ⟨hP0a.trans (((min_le_left _ _).trans (min_le_right _ _))), (le_max_right _ _).trans hKb⟩
  obtain ⟨C2, hC2, f3⟩ := K3 P0 h3ok
  obtain ⟨C1, hC1, f6⟩ := K6 P0 h6ok
  refine ⟨4 * (C1 + C2) + 1, by linarith, fun P hP hPR hCb D hD => ?_⟩
  subst hP
  obtain ⟨-, hPc, hPd⟩ := hPR
  have hPc' : 2 * P.Cbuf + max R3.CIlin R6.CIlin ≤ P.CI := hPc
  have hPd' : max R3.n0min R6.n0min ≤ P.n0 := hPd
  have hPR3 : R3.ok P := ⟨h3ok, by linarith [le_max_left R3.CIlin R6.CIlin],
    (le_max_left _ _).trans hPd'⟩
  have hPR6 : R6.ok P := ⟨h6ok, by linarith [le_max_right R3.CIlin R6.CIlin],
    (le_max_right _ _).trans hPd'⟩
  obtain ⟨c3, hc3⟩ := f3 P rfl hPR3 D hD
  obtain ⟨C', hC', hD6⟩ := f6 P rfl hPR6
  obtain ⟨c6, hc6⟩ := hD6 D hD
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_ge P.toCutoffParams hν
  have hN0 : 0 < cumulN (xiStar + rx) := cumulN_pos (by linarith)
  refine ⟨max (max (max c3 c6) (max c1x ((4 * C1) ^ 2 + 3))) (max (Real.exp (1 / cumulN (xiStar + rx)))
    ((16 * P.Kδ) ^ 2 + 1)), fun c hc d hd t ht => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc3', hc6'⟩, ⟨hcx, hcC⟩⟩, ⟨hcexp, hcd⟩⟩ := hc
  have hc3le : 3 ≤ c := by nlinarith only [hcC, sq_nonneg (4 * C1)]
  have hcpos : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlog1 := one_le_log hc3le
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_lt_quarter P.toCutoffParams hcd
  have hl0 : 0 ≤ c⁻¹ * Real.log c := by positivity
  have hCl := l_small (by linarith : 0 ≤ C1) hcC
  have hc1l : c⁻¹ ≤ c⁻¹ * Real.log c := by
    nlinarith only [hlog1, inv_pos.mpr hcpos]
  -- the point `x = x(t)`
  have hxsp : xiStar + rx ≤ xsplit P.toCutoffParams c := hxs c hcx
  have hxs0 : 0 ≤ xsplit P.toCutoffParams c := by linarith [xiStar_pos]
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  set x : ℝ := Upper.Membership.xOf c t with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
  have hxs2 : xsplit P.toCutoffParams c ^ 2 ≤ 3 * t / c := by
    rw [le_div_iff₀ hcpos]; linarith only [ht]
  have hxge : xsplit P.toCutoffParams c ≤ x :=
    (pow_le_pow_iff_left₀ hxs0 hx0 (two_ne_zero)).1 (by rw [hx2]; exact hxs2)
  have hxi : xiStar < x := by linarith
  have ht_eq : c * x ^ 2 / 3 = t := by rw [hx2]; field_simp
  have hgoal : upperTest srcVir (h0Vir P c d) c t = (uProf P c d x - hhatProf P c d x) / 2 := by
    unfold upperTest pairOdd hhatProf
    rw [ht_eq]; rfl
  rw [hgoal]
  -- data of `E3`, `E6`
  obtain ⟨⟨θ, ex, hθ⟩, -, -⟩ := hc3 c hc3' d hd
  obtain ⟨hfl, -⟩ := hc6 c hc6' d hd
  obtain ⟨-, hexb, hheq⟩ := hθ x hxge
  have hfl := hfl x hxge
  have hAmp := hankelAmp_eq_comb hxi hδ0 (by linarith : delta P.toCutoffParams c < 1)
  obtain ⟨hR0, -, -⟩ := Rdel_facts hxi hδ0 hδ4.le
  have hA := combAmp_pos (δ := delta P.toCutoffParams c) hxi
  have hE1 : 1 ≤ 1 + epsTip c x := by linarith [epsTip_nonneg hxi hcpos]
  have hNx : cumulN (xiStar + rx) ≤ cumulN x :=
    cumulN_strictMonoOn.monotoneOn (by simp [Set.mem_Ici]; linarith [xiStar_pos]) (by simp [Set.mem_Ici]; linarith [xiStar_pos])
      (by linarith)
  have hlogN : (cumulN (xiStar + rx))⁻¹ ≤ Real.log c := by
    have h1 : 1 / cumulN (xiStar + rx) ≤ Real.log c := by
      rw [Real.le_log_iff_exp_le hcpos]; exact hcexp
    simpa using h1
  have hw : (c * cumulN x)⁻¹ ≤ c⁻¹ * Real.log c := by
    rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcpos.le)
    exact (inv_anti₀ hN0 hNx).trans hlogN
  have hex2 : |ex x| ≤ 2 * C2 * (c⁻¹ * Real.log c) := by
    refine hexb.trans ?_
    have : 0 ≤ C2 := by linarith
    nlinarith only [hw, hc1l, this]
  have hcm : coshm1II P c x = Rdel (delta P.toCutoffParams c) x / (1 + epsTip c x) +
      P.Cbuf * Rdel (delta P.toCutoffParams c) x * (c⁻¹ * Real.log c) := by
    unfold coshm1II
    rw [Real.rpow_neg_one]; ring
  have hU : combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) *
      (1 + coshm1II P c x - Real.cos (2 * π * (aTilde P.toCutoffParams c x - ⌊aTilde P.toCutoffParams c x⌋))) *
      (1 - C1 * (c⁻¹ * Real.log c)) ≤ uProf P c d x * Real.exp (c * Lfun x) := by
    have e : C1 * c⁻¹ * Real.log c = C1 * (c⁻¹ * Real.log c) := by ring
    rw [e] at hfl
    exact hfl
  have hH : hhatProf P c d x * Real.exp (c * Lfun x) =
      combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + ex x) := by
    rw [hheq, hAmp]
  have hmain := key_ineq hA hR0 hE1 (Real.cos_le_one _) (Real.cos_le_one _) (by linarith : 0 ≤ C1)
    (by linarith : 0 ≤ C2) hCb hl0 hCl hex2 hcm hU hH
  have hexp := Real.exp_pos (c * Lfun x)
  have : hhatProf P c d x ≤ uProf P c d x := le_of_mul_le_mul_right hmain hexp
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.a1_regionIIOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a1_regionIIOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.a1_regionII' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a1_regionII

end FormalResearch.ModularBootstrap.FiveTerm.UpperA1
