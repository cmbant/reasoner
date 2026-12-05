module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Reduce
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Window
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# FIVE-U assembly A4, step A4.6 (shell): from the pointwise `x`-statement `A4Core` to the `t`-statement of `c13_regionI`

`A4Concl` is the shell form of the `c13_regionI` field of `UpperMainInputs` for the concrete comb `h0Vir P`
(`I.x1 = χ'_1`, `I.xs = x_split`), in the quantifier shape forced by the TeX (C13 (3); notes `a4_notes.md` section (b)):

* the cutoffs `(ν_0, K_δ)` are fixed first (`P0`, in the range `R`);
* then `n_0^*`, the buffer threshold `C_b` (for `C_buf`), the threshold `C_I^{low}` for `C_I` (which depends on `n_0^*`:
  the cells `2 ≤ n ≤ n_0` need `C_I ≥ √(2 n_0 C'_neg/c_dip)`) and the shift constant `C_1`;
* every `P` over `P0` with `P.n_0 = n_0^*`, `C_buf ≥ C_b`, `C_I ≥ C_I^{low}` in the range has `g ≥ 0` on the `t`-window.

`A4Core` is the same statement in the variable `x = √(3t/c')` (`UpperA4Reduce.x_window`) and in the form the proof delivers,
`ĥ_0(x) ≤ u(x)` (`g = (u - ĥ_0)/2`) for `x ∈ [χ'_1 + C_1^x c'^{-2} log c', x_split]`; `a4_regionI_of_core` is the passage
(TeX: "hence for all `t ∈ [t(χ'_1) + C'_1 c'^{-1} log c', t(x_split)]`") with `C_1 = (2/3)(ξ_* + 1) C_1^x`.

The passage is proved once over every `D : UpperDatum` (`a4_regionI_of_coreOf`, `A4CoreOf D ⟹ A4ConclOf D`); the Virasoro
statements are instances, through the side conditions of `h0Of_virasoro` (for `c` large, `chiSh`/`chiTilde ≥ ξ_*`).
Class: proved (shell; no analysis beyond `x_window`, `sigmaHatOf_window`, `chi1Of_spec`, `xsplit_geOf`, `mid_point`).
-/

@[expose] public section

open Set
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Membership

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4
open UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  (UpperDatum srcOf h0Of uProfOf hhatProfOf virasoroUpperDatum srcOf_virasoro h0Of_virasoro hhatProfOf_virasoro
    uProfOf_virasoro virasoroUpperDatum_toOuterTipDatum)
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1 (chi1Of xsplitOf chi1Of_virasoro xsplitOf_virasoro)

/-- The pointwise `x`-statement behind `c13_regionI`: `ĥ_0 ≤ u` on `[χ'_1 + C_1^x c^{-2} log c, x_split]`. -/
def A4Core : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ (n0s : ℕ) (Cb CIlow C1x : ℝ), 1 ≤ Cb ∧ 0 ≤ C1x ∧ R.n0min ≤ n0s ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → Cb ≤ P.Cbuf → CIlow ≤ P.CI →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, chi1 P0 c d + C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ x → x ≤ xsplit P0 c →
              hhatProf P c d x ≤ uProf P c d x

/-- The shell form of the `c13_regionI` field for the concrete comb (the `t`-window, Lemma C13 (3)). -/
def A4Concl : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ (n0s : ℕ) (Cb CIlow C1 : ℝ), 1 ≤ Cb ∧ 0 ≤ C1 ∧ R.n0min ≤ n0s ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → Cb ≤ P.Cbuf → CIlow ≤ P.CI →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * chi1 P0 c d ^ 2 + C1 * c ^ (-1 : ℝ) * Real.log c ≤ t → t ≤ c / 3 * xsplit P0 c ^ 2 →
              0 ≤ upperTest srcVir (h0Vir P c d) c t

/-- The pointwise `x`-statement over the datum `D` (`A4Core` with `chi1Of`, `xsplitOf`, `hhatProfOf`, `uProfOf`). -/
def A4CoreOf (D : UpperDatum) : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ (n0s : ℕ) (Cb CIlow C1x : ℝ), 1 ≤ Cb ∧ 0 ≤ C1x ∧ R.n0min ≤ n0s ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → Cb ≤ P.Cbuf → CIlow ≤ P.CI →
        ∀ Dc : ℝ, 0 < Dc → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ Dc * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, chi1Of D.toOuterTipDatum P0 c d + C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ x →
              x ≤ xsplitOf D.toOuterTipDatum P0 c → hhatProfOf D P c d x ≤ uProfOf D P c d x

/-- The shell form of the `c13_regionI` field over the datum `D`. -/
def A4ConclOf (D : UpperDatum) : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
    ∃ (n0s : ℕ) (Cb CIlow C1 : ℝ), 1 ≤ Cb ∧ 0 ≤ C1 ∧ R.n0min ≤ n0s ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → Cb ≤ P.Cbuf → CIlow ≤ P.CI →
        ∀ Dc : ℝ, 0 < Dc → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ Dc * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * chi1Of D.toOuterTipDatum P0 c d ^ 2 + C1 * c ^ (-1 : ℝ) * Real.log c ≤ t →
              t ≤ c / 3 * xsplitOf D.toOuterTipDatum P0 c ^ 2 → 0 ≤ upperTest (srcOf D) (h0Of D P c d) c t

lemma log_le_three_rpow {c : ℝ} (hc : 1 ≤ c) : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hp : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have h1 : Real.log (c ^ (1 / 3 : ℝ)) ≤ c ^ (1 / 3 : ℝ) - 1 := Real.log_le_sub_one_of_pos hp
  have h2 : Real.log (c ^ (1 / 3 : ℝ)) = 1 / 3 * Real.log c := Real.log_rpow hc0 _
  linarith only [h1, h2]

/-- `|d| ≤ D c^{-4/3} log c ≤ 1/100` for `c ≥ 300 D + 1`. -/
lemma d_small {D c d : ℝ} (hD : 0 < D) (hc : 300 * D + 1 ≤ c)
    (hd : |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c) : |d| ≤ 1 / 100 := by
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hl := log_le_three_rpow hc1
  have hr : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) + 1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hp : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have h1 : D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ D * (c ^ (-(4 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hl (mul_nonneg hD.le hp.le)
    linarith only [this]
  have h2 : D * (c ^ (-(4 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ))) = 3 * D * c⁻¹ := by
    have : c ^ (-(4 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) = 3 * (c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by ring
    rw [this, hr]; ring
  have h3 : 3 * D * c⁻¹ ≤ 1 / 100 := by
    rw [mul_inv_le_iff₀ hc0]; linarith only [hc]
  linarith only [hd, h1, h2, h3]

/-- **A4.6 over `D`: `A4CoreOf D ⟹ A4ConclOf D`** (the `t`-window of `c13_regionI` from the `x`-statement). -/
theorem a4_regionI_of_coreOf (D : UpperDatum) (h : A4CoreOf D) : A4ConclOf D := by
  obtain ⟨R, hR, H⟩ := h
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩,
    lt_min hR (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hok0 : R.ok0 P0 := ⟨hP0a.trans (min_le_left _ _), hP0b⟩
  obtain ⟨n0s, Cb, CIlow, C1x, hCb, hC1x, hn0, K⟩ := H P0 hok0
  obtain ⟨r1, hr1, -, c1w, hc1w, hw⟩ := UpperE7.sigmaHatOf_window D.toOuterTipDatum P0 hν
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P0 hν
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec D.toOuterTipDatum P0
  set C1 : ℝ := 2 / 3 * (xiStar + 1) * C1x with hC1
  have hC10 : 0 ≤ C1 := by
    have := xiStar_pos
    positivity
  refine ⟨n0s, Cb, CIlow, C1, hCb, hC10, hn0, fun P hP hPR hn hCbP hCI Dc hDc => ?_⟩
  have hPR' : R.ok P := ⟨by rw [hP]; exact hok0, hPR.2.1, hPR.2.2⟩
  obtain ⟨cm, hcm⟩ := K P hP hPR' hn hCbP hCI Dc hDc
  refine ⟨max (max (max cm c1w) (max c1g c1s)) (300 * Dc + 1), fun c hc d hd t ht1 ht2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm', hcw⟩, hcg, hcs⟩, hcD⟩ := hc
  have hc1 : 1 ≤ c := by linarith [hcw, hc1w]
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hdsm := d_small hDc hcD hd
  obtain ⟨hξ, -⟩ := hs c hcs d hdsm
  obtain ⟨hxs1, -⟩ := hw c hcw
  have hxsge := hg c hcg
  have hx1 : 0 < chi1Of D.toOuterTipDatum P0 c d := by linarith [xiStar_pos]
  have hxs_pos : 0 < xsplitOf D.toOuterTipDatum P0 c := by linarith [xiStar_pos]
  obtain ⟨hxa, hxb, hxc⟩ := x_window hc0 hx1 hlog hC10 ht1 ht2
  rw [abs_of_pos hxs_pos] at hxb hxc
  have hCk : C1x ≤ 3 * C1 / (2 * xsplitOf D.toOuterTipDatum P0 c) := by
    rw [le_div_iff₀ (by positivity), hC1]
    nlinarith only [hxs1, hC1x]
  have hq : 0 ≤ c ^ (-2 : ℝ) * Real.log c :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) hlog
  have hxlow : chi1Of D.toOuterTipDatum P0 c d + C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ Upper.Membership.xOf c t := by
    have hmul : C1x * (c ^ (-2 : ℝ) * Real.log c) ≤
        3 * C1 / (2 * xsplitOf D.toOuterTipDatum P0 c) * (c ^ (-2 : ℝ) * Real.log c) :=
      mul_le_mul_of_nonneg_right hCk hq
    linarith only [hxc, hmul]
  have hmain := hcm c hcm' d hd (Upper.Membership.xOf c t) hxlow hxb
  have ht0 : 0 ≤ t := le_trans (by
    have : 0 ≤ C1 * c ^ (-1 : ℝ) * Real.log c := mul_nonneg (mul_nonneg hC10 (Real.rpow_nonneg hc0.le _)) hlog
    positivity) ht1
  have hx2 : Upper.Membership.xOf c t ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
  have ht_eq : c * Upper.Membership.xOf c t ^ 2 / 3 = t := by rw [hx2]; field_simp
  have hgoal : upperTest (srcOf D) (h0Of D P c d) c t =
      (uProfOf D P c d (Upper.Membership.xOf c t) - hhatProfOf D P c d (Upper.Membership.xOf c t)) / 2 := by
    unfold upperTest pairOdd hhatProfOf uProfOf
    rw [ht_eq]; rfl
  rw [hgoal]
  linarith only [hmain]

/-! ### Virasoro bridge: side conditions for `c` large -/

/-- `chiSh P c (j+2) ≥ ξ_*` for every `j` and every `c > 0` (`chiSh_spec_half`). -/
lemma vir_hsh (P : UpperParams) {c : ℝ} (hc0 : 0 < c) :
    ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
  (UpperE1.chiSh_spec_half P.toCutoffParams hc0 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le

/-- `chiSh P c N_split ≥ ξ_*` once `N_split ≥ 1`. -/
lemma vir_hsN (P : UpperParams) {c : ℝ} (hc0 : 0 < c) (hN : 1 ≤ (Nsplit P.toCutoffParams c : ℝ)) :
    xiStar ≤ chiSh P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) :=
  (UpperE1.chiSh_spec_half P.toCutoffParams hc0 (by linarith)).1.le

/-- **The Virasoro `A4Core` is the instance of `A4CoreOf virasoroUpperDatum`** (the datum and Virasoro objects agree for `c` large). -/
theorem a4Core_vir (h : A4Core) : A4CoreOf virasoroUpperDatum := by
  obtain ⟨R, hR, H⟩ := h
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩,
    lt_min hR (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hok0 : R.ok0 P0 := ⟨hP0a.trans (min_le_left _ _), hP0b⟩
  obtain ⟨n0s, Cb, CIlow, C1x, hCb, hC1x, hn0, K⟩ := H P0 hok0
  obtain ⟨c1m, hc1m, hm⟩ := UpperE1.mid_point P0 hν
  refine ⟨n0s, Cb, CIlow, C1x, hCb, hC1x, hn0, fun P hP hPR hn hCbP hCI Dc hDc => ?_⟩
  have hPR' : R.ok P := ⟨by rw [hP]; exact hok0, hPR.2.1, hPR.2.2⟩
  subst hP
  obtain ⟨cm, hcm⟩ := K P rfl hPR' hn hCbP hCI Dc hDc
  refine ⟨max (max cm c1m) (2 / P.toCutoffParams.ν0), fun c hc d hd x hx1 hx2 => ?_⟩
  have hcm' : cm ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc1' : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc2 : 2 / P.toCutoffParams.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := le_trans hc1m hc1'
  have hc0 : 0 < c := by linarith
  have hsh := vir_hsh P hc0
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c → xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) :=
    fun k hk2 hkN => (hm c hc1' k hk2 hkN).1.le
  have hsN := vir_hsN P hc0 (UpperE1.nsplit_ge P.toCutoffParams hc2).1
  have hxc : chi1Of virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c d = chi1 P.toCutoffParams c d := by
    rw [virasoroUpperDatum_toOuterTipDatum, chi1Of_virasoro]
  have hxs : xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c := by
    rw [virasoroUpperDatum_toOuterTipDatum]; exact xsplitOf_virasoro _ _ hsN
  have e1 : hhatProfOf virasoroUpperDatum P c d x = hhatProf P c d x :=
    congrFun (hhatProfOf_virasoro P c d hsh hct) x
  have e2 : uProfOf virasoroUpperDatum P c d x = uProf P c d x :=
    congrFun (uProfOf_virasoro P c d hsh hct) x
  rw [e1, e2]
  rw [hxc] at hx1
  rw [hxs] at hx2
  exact hcm c hcm' d hd x hx1 hx2

/-- **The Virasoro transfer of `A4ConclOf virasoroUpperDatum` to the shell `A4Concl`**: the side conditions `chiSh ≥ ξ_*` and
`chiTilde ≥ ξ_*` hold for `c` large (`vir_hsh`, `vir_hsN`, `UpperE1.mid_point`), so the datum statement at `virasoroUpperDatum` gives
the Virasoro one. Used by `a4_regionI_of_core` and by `UpperE7.a4` (`UpperFinalA4`). -/
theorem a4Concl_of_vir (h : A4ConclOf virasoroUpperDatum) : A4Concl := by
  obtain ⟨R, hR, H⟩ := h
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩,
    lt_min hR (by have := kTip_pos; positivity), fun P0 hP0 => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hok0 : R.ok0 P0 := ⟨hP0a.trans (min_le_left _ _), hP0b⟩
  obtain ⟨n0s, Cb, CIlow, C1, hCb, hC1, hn0, K⟩ := H P0 hok0
  obtain ⟨c1m, hc1m, hm⟩ := UpperE1.mid_point P0 hν
  refine ⟨n0s, Cb, CIlow, C1, hCb, hC1, hn0, fun P hP hPR hn hCbP hCI Dc hDc => ?_⟩
  have hPR' : R.ok P := ⟨by rw [hP]; exact hok0, hPR.2.1, hPR.2.2⟩
  subst hP
  obtain ⟨cm, hcm⟩ := K P rfl hPR' hn hCbP hCI Dc hDc
  refine ⟨max (max cm c1m) (2 / P.toCutoffParams.ν0), fun c hc d hd t ht1 ht2 => ?_⟩
  have hcm' : cm ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc1' : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc2 : 2 / P.toCutoffParams.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := le_trans hc1m hc1'
  have hc0 : 0 < c := by linarith
  have hsh := vir_hsh P hc0
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c → xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) :=
    fun k hk2 hkN => (hm c hc1' k hk2 hkN).1.le
  have hsN := vir_hsN P hc0 (UpperE1.nsplit_ge P.toCutoffParams hc2).1
  have hxc : chi1Of virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c d = chi1 P.toCutoffParams c d := by
    rw [virasoroUpperDatum_toOuterTipDatum, chi1Of_virasoro]
  have hxs : xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c := by
    rw [virasoroUpperDatum_toOuterTipDatum]; exact xsplitOf_virasoro _ _ hsN
  have hres := hcm c hcm' d hd t (by rw [hxc]; exact ht1) (by rw [hxs]; exact ht2)
  rw [srcOf_virasoro, h0Of_virasoro P c d hsh hct] at hres
  exact hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.a4Concl_of_vir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4Concl_of_vir

/-- **A4.6 (Virasoro): `A4Core ⟹ A4Concl`**, the instance of `a4_regionI_of_coreOf virasoroUpperDatum` through
`a4Concl_of_vir`. -/
theorem a4_regionI_of_core (h : A4Core) : A4Concl :=
  a4Concl_of_vir (a4_regionI_of_coreOf virasoroUpperDatum (a4Core_vir h))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.a4_regionI_of_coreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_regionI_of_coreOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.a4Core_vir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4Core_vir

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.a4_regionI_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_regionI_of_core

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4
