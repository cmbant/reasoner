module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Final

/-!
# FIVE-U final assembly, step 1: A4 with a lower bound on `n_0`

`A4Concl` fixes `P.n_0 = n_0^*` where `n_0^*` is chosen after `P_0` but only above the `n0min` of its own range, so
the ranges of the other packages (A1, A3, A5) cannot be merged with it at one `P`.  `A4ConclN` is `A4Concl` with a
universally quantified lower bound `nmin` for `n_0^*` (`MidCore` already accepts one; larger `n_0^*` is harmless), proved
here from the same three parts `cell1_core`, `low_core`, `mid_core` by the same two merge steps
(`a4_core_of_parts`, `a4_regionI_of_core` with `nmin` threaded through).  `a4N : E7 → A4ConclN`.
Class: proved modulo `E7`.
-/

@[expose] public section

open Set
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Membership

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperFinalA4

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4 UpperA4Cell1Shell
  UpperA4LowCore UpperA4Core UpperA4MidFinal

/-- `A4Core` with a lower bound `nmin` for `n_0^*`. -/
def A4CoreN : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∀ nmin : ℕ,
    ∃ (n0s : ℕ) (Cb CIlow C1x : ℝ), 1 ≤ Cb ∧ 0 ≤ C1x ∧ nmin ≤ n0s ∧ R.n0min ≤ n0s ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → Cb ≤ P.Cbuf → CIlow ≤ P.CI →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ x : ℝ, chi1 P0 c d + C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ x → x ≤ xsplit P0 c →
              hhatProf P c d x ≤ uProf P c d x

/-- `A4Concl` with a lower bound `nmin` for `n_0^*`. -/
def A4ConclN : Prop :=
  ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∀ nmin : ℕ,
    ∃ (n0s : ℕ) (Cb CIlow C1 : ℝ), 1 ≤ Cb ∧ 0 ≤ C1 ∧ nmin ≤ n0s ∧ R.n0min ≤ n0s ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → P.n0 = n0s → Cb ≤ P.Cbuf → CIlow ≤ P.CI →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * chi1 P0 c d ^ 2 + C1 * c ^ (-1 : ℝ) * Real.log c ≤ t → t ≤ c / 3 * xsplit P0 c ^ 2 →
              0 ≤ upperTest srcVir (h0Vir P c d) c t

theorem a4_core_of_partsN (h1 : Cell1Core) (hl : LowCore) (hm : MidCore) : A4CoreN := by
  obtain ⟨R1, hR1, H1⟩ := h1
  obtain ⟨R2, hR2, H2⟩ := hl
  obtain ⟨R3, hR3, H3⟩ := hm
  refine ⟨mergeR (mergeR R1 R2) R3, lt_min (lt_min hR1 hR2) hR3, ?_⟩
  intro P0 hP0 nmin
  obtain ⟨h012, h03⟩ := mergeR_ok0 hP0
  obtain ⟨h01, h02⟩ := mergeR_ok0 h012
  obtain ⟨C1x, hC1x, H1'⟩ := H1 P0 h01
  obtain ⟨n0s, Cb, CIm, hnmin, hn2, hn3, hCb, Hm⟩ := H3 P0 h03 (max nmin (max R1.n0min R2.n0min))
  obtain ⟨CIl, H2'⟩ := H2 P0 h02 n0s hn2
  refine ⟨n0s, Cb, max CIm CIl, C1x, hCb, hC1x, (le_max_left _ _).trans hnmin, ?_, ?_⟩
  · exact max_le (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans hnmin))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hnmin))) hn3
  intro P hP hok hn0 hCbP hCI D hD
  obtain ⟨hok12, hok3⟩ := mergeR_ok hok
  obtain ⟨hok1, hok2⟩ := mergeR_ok hok12
  obtain ⟨c1, K1⟩ := H1' P hP hok1 D hD
  obtain ⟨c2, K2⟩ := H2' P hP hok2 hn0 ((le_max_right _ _).trans hCI) D hD
  obtain ⟨c3, K3⟩ := Hm P hP hok3 hn0 hCbP ((le_max_left _ _).trans hCI) D hD
  refine ⟨max (max c1 c2) (max c3 1), fun c hc d hd x hx1 hx2 => ?_⟩
  have hc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3 : c3 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc4
  have hcl : 0 ≤ C1x * (c ^ (-2 : ℝ) * Real.log c) :=
    mul_nonneg hC1x (mul_nonneg (Real.rpow_nonneg (by linarith) _) hlog)
  have hx1' : chi1 P0 c d ≤ x := by linarith only [hx1, hcl]
  by_cases ha : kappaComb * sigmaHat P0 c x ≤ (|airyZero 1| + |airyZero 2|) / 2
  · exact K1 c hc1 d hd x hx1 hx2 ha
  · push Not at ha
    by_cases hb : kappaComb * sigmaHat P0 c x ≤ (|airyZero n0s| + |airyZero (n0s + 1)|) / 2
    · exact K2 c hc2 d hd x hx1' hx2 ha.le hb
    · push Not at hb
      exact K3 c hc3 d hd x hx1' hx2 hb.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFinalA4.a4_core_of_partsN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_core_of_partsN

theorem a4_regionI_of_coreN (h : A4CoreN) : A4ConclN := by
  obtain ⟨R, hR, H⟩ := h
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩,
    lt_min hR (by have := kTip_pos; positivity), fun P0 hP0 nmin => ?_⟩
  obtain ⟨hP0a, hP0b⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hP0a.trans (min_le_right _ _)
  have hok0 : R.ok0 P0 := ⟨hP0a.trans (min_le_left _ _), hP0b⟩
  obtain ⟨n0s, Cb, CIlow, C1x, hCb, hC1x, hnm, hn0, K⟩ := H P0 hok0 nmin
  obtain ⟨r1, hr1, -, c1w, hc1w, hw⟩ := UpperE7.sigmaHat_window P0 hν
  obtain ⟨rg, hrg, c1g, hc1g, hg⟩ := UpperE1.xsplit_ge P0 hν
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1_spec P0
  set C1 : ℝ := 2 / 3 * (xiStar + 1) * C1x with hC1
  have hC10 : 0 ≤ C1 := by
    have := xiStar_pos
    positivity
  refine ⟨n0s, Cb, CIlow, C1, hCb, hC10, hnm, hn0, fun P hP hPR hn hCbP hCI D hD => ?_⟩
  have hPR' : R.ok P := ⟨by rw [hP]; exact hok0, hPR.2.1, hPR.2.2⟩
  obtain ⟨cm, hcm⟩ := K P hP hPR' hn hCbP hCI D hD
  refine ⟨max (max (max cm c1w) (max c1g c1s)) (300 * D + 1), fun c hc d hd t ht1 ht2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm', hcw⟩, hcg, hcs⟩, hcD⟩ := hc
  have hc1 : 1 ≤ c := by linarith [hcw, hc1w]
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hdsm := d_small hD hcD hd
  obtain ⟨hξ, -⟩ := hs c hcs d hdsm
  obtain ⟨hxs1, -⟩ := hw c hcw
  have hxsge := hg c hcg
  have hx1 : 0 < chi1 P0 c d := by linarith [xiStar_pos]
  have hxs_pos : 0 < xsplit P0 c := by linarith [xiStar_pos]
  obtain ⟨hxa, hxb, hxc⟩ := x_window hc0 hx1 hlog hC10 ht1 ht2
  rw [abs_of_pos hxs_pos] at hxb hxc
  have hCk : C1x ≤ 3 * C1 / (2 * xsplit P0 c) := by
    rw [le_div_iff₀ (by positivity), hC1]
    nlinarith only [hxs1, hC1x]
  have hq : 0 ≤ c ^ (-2 : ℝ) * Real.log c :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) hlog
  have hxlow : chi1 P0 c d + C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ Upper.Membership.xOf c t := by
    have hmul : C1x * (c ^ (-2 : ℝ) * Real.log c) ≤ 3 * C1 / (2 * xsplit P0 c) * (c ^ (-2 : ℝ) * Real.log c) :=
      mul_le_mul_of_nonneg_right hCk hq
    have : 3 * C1 / (2 * xsplit P0 c) = 3 * C1 / (2 * xsplit P0 c) := rfl
    linarith only [hxc, hmul]
  have hmain := hcm c hcm' d hd (Upper.Membership.xOf c t) hxlow hxb
  have ht0 : 0 ≤ t := le_trans (by
    have : 0 ≤ C1 * c ^ (-1 : ℝ) * Real.log c := mul_nonneg (mul_nonneg hC10 (Real.rpow_nonneg hc0.le _)) hlog
    positivity) ht1
  have hx2 : Upper.Membership.xOf c t ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
  have ht_eq : c * Upper.Membership.xOf c t ^ 2 / 3 = t := by rw [hx2]; field_simp
  have hgoal : upperTest srcVir (h0Vir P c d) c t = (uProf P c d (Upper.Membership.xOf c t) - hhatProf P c d (Upper.Membership.xOf c t)) / 2 := by
    unfold upperTest pairOdd hhatProf
    rw [ht_eq]; rfl
  rw [hgoal]
  linarith only [hmain]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFinalA4.a4_regionI_of_coreN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_regionI_of_coreN

/-- **A4 with a lower bound on `n_0`**, modulo `E7` (`a4_of_e7` with `nmin`). -/
theorem a4N (h7 : E7) : A4ConclN :=
  a4_regionI_of_coreN (a4_core_of_partsN
    (cell1_core (e4 UpperE0.e0 UpperE1.e1 UpperE2.e2 UpperE0.e0ii') h7)
    (low_core (e4 UpperE0.e0 UpperE1.e1 UpperE2.e2 UpperE0.e0ii') h7)
    (mid_core (e4 UpperE0.e0 UpperE1.e1 UpperE2.e2 UpperE0.e0ii') h7))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFinalA4.a4N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4N

end FormalResearch.ModularBootstrap.FiveTerm.UpperFinalA4
