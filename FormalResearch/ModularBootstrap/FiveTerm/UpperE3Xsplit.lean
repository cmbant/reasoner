module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# `x_split` is separated from the tip by a gap depending on `ν_0` only (`E3`)

The proof of `UpperE1.xsplit_ge`, with the gap `r = (min 1 (ν_0/(8K)))²/2` made explicit as a function of `ν_0`, so that the threshold
`K_min(ν_0)` of the shell can be chosen before `K_δ`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The explicit gap of `x_split` from `ξ_*`. -/
noncomputable def xsplitGap (ν : ℝ) : ℝ := (min 1 (ν / (8 * (3 * kTip + 4 / 3)))) ^ 2 / 2

lemma xsplitGap_pos {ν : ℝ} (hν : 0 < ν) : 0 < xsplitGap ν := by
  unfold xsplitGap
  have := kTip_pos
  have : 0 < min 1 (ν / (8 * (3 * kTip + 4 / 3))) := lt_min one_pos (by positivity)
  positivity

/-- **`xsplitOf D ≥ ξ_* + gap(ν_0)`** over any `D : OuterTipDatum` (`cts:SDV-upper`, `ctu:tip-window`),
with the explicit gap `gap(ν) = (min 1 (ν/(8K)))²/2`, `K = 3 k_tip + 4/3` (`ν_0 ≤ k_tip/10`, `c` large;
the threshold on `c` depends on `D` and `P`, the gap on `ν_0` only). -/
theorem xsplitOf_ge_explicit (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xiStar + xsplitGap P.ν0 ≤ xsplitOf D P c := by
  obtain ⟨C, hC, c1t, hc1t, hT⟩ := taperOf_zeroth D P hν
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_boundsOf D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set K : ℝ := 3 * kTip + 4 / 3 with hK
  have hK0 : 0 < K := by positivity
  set s : ℝ := min 1 (P.ν0 / (8 * K)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsν : s ≤ P.ν0 / (8 * K) := min_le_right _ _
  set r1 : ℝ := s ^ 2 with hr1
  have hr10 : 0 < r1 := by positivity
  obtain ⟨cl, hcl, hL⟩ := lam_le_of_large (show 0 < r1 / (4 * C) by positivity)
  have hgap : xsplitGap P.ν0 = r1 / 2 := rfl
  refine ⟨max (max (max c1t c1q) cl) (2 / P.ν0 + 1), ?_, fun c hc => ?_⟩
  · exact le_trans hc1t (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  rw [hgap]
  have hct : c1t ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc))
  have hcq : c1q ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc))
  have hcl' : cl ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcν : 2 / P.ν0 ≤ c := by
    have := (le_max_right _ _).trans hc
    linarith
  have hc1 : 1 ≤ c := hc1t.trans hct
  have hc0 : 0 < c := by linarith
  obtain ⟨hN1, hN2⟩ := nsplit_ge P hcν
  set N : ℝ := (Nsplit P c : ℝ) with hN
  obtain ⟨hxs, hM, hlo, -⟩ := hq c hcq N hN1
  -- chiShOf N ≥ ξ* + r1
  have hsh : xiStar + r1 ≤ chiShOf D.toOuterStripDatum P c N := by
    by_contra hlt
    push Not at hlt
    have hmono := cumulN_strictMonoOn.monotoneOn (mem_Ici.mpr hxs.le) (mem_Ici.mpr (by linarith : xiStar ≤ xiStar + r1))
      hlt.le
    have hcum : cumulN (xiStar + r1) ≤ r1 * rhoU (xiStar + r1) / 2 := by
      have := cumulN_le_half_mul (x := xiStar + r1) (by linarith)
      simpa using this
    have hrho : rhoU (xiStar + r1) ≤ K * √r1 := by
      have := rhoU_le_sqrt (x := xiStar + r1) (by linarith) (by
        rw [add_sub_cancel_left]; nlinarith only [hs1, hs0, hr1])
      simpa using this
    have hsq : √r1 = s := by rw [hr1]; exact Real.sqrt_sq hs0.le
    rw [hsq] at hrho
    have hcum2 : cumulN (xiStar + r1) ≤ K * s / 2 := by
      have h1 : r1 * rhoU (xiStar + r1) ≤ r1 * (K * s) := mul_le_mul_of_nonneg_left hrho hr10.le
      have h2 : r1 * (K * s) ≤ K * s := by
        have : r1 ≤ 1 := by rw [hr1]; nlinarith only [hs1, hs0]
        nlinarith only [this, mul_pos hK0 hs0]
      linarith only [hcum, h1, h2]
    have hKs : K * s ≤ P.ν0 / 8 := by
      calc K * s ≤ K * (P.ν0 / (8 * K)) := mul_le_mul_of_nonneg_left hsν hK0.le
        _ = P.ν0 / 8 := by field_simp
    have hupper : cumulN (chiShOf D.toOuterStripDatum P c N) ≤ P.ν0 / 16 := by
      linarith only [hmono, hcum2, hKs]
    have hNn : N - 1 / 4 ≥ P.ν0 * c / 4 := by
      have : 1 / 4 ≤ P.ν0 * c / 4 := by
        have h2 : 2 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hcν
        linarith
      linarith
    have hlo' : (N - 1 / 4) / 2 ≤ c * cumulN (chiShOf D.toOuterStripDatum P c N) := hlo
    have : c * cumulN (chiShOf D.toOuterStripDatum P c N) ≤ c * (P.ν0 / 16) := mul_le_mul_of_nonneg_left hupper hc0.le
    nlinarith only [hlo', this, hNn, hν0, hc0]
  have htap := hT c hct N hN1 (by linarith)
  have hlam := hL c hcl'
  have hN43 : N ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hN23 : N ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hc23 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hsum : N ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ 2 := by
    have : c ^ (-(2 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ 1 * 1 :=
      mul_le_mul hc23 hN23 (by positivity) (by norm_num)
    linarith
  have herr : |chiTildeOf D P c N - chiShOf D.toOuterStripDatum P c N| ≤ r1 / 2 := by
    refine htap.trans ?_
    have h1 : C * lam c * (N ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ)) ≤ C * lam c * 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : C * lam c ≤ r1 / 4 := by
      have := mul_le_mul_of_nonneg_left hlam hC.le
      calc C * lam c ≤ C * (r1 / (4 * C)) := this
        _ = r1 / 4 := by field_simp
    linarith only [h1, h2]
  have hx : xsplitOf D P c = chiTildeOf D P c N := rfl
  rw [hx]
  have := (abs_le.mp herr).1
  linarith only [this, hsh]

/-- **`x_split ≥ ξ_* + gap(ν_0)`** with the explicit gap `gap(ν) = (min 1 (ν/(8K)))²/2`, `K = 3 k_tip + 4/3`
(`ν_0 ≤ k_tip/10`, `c` large; the threshold on `c` depends on `P`, the gap on `ν_0` only). -/
theorem xsplit_ge_explicit (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xiStar + xsplitGap P.ν0 ≤ xsplit P c := by
  obtain ⟨c1, hc1, h⟩ := xsplitOf_ge_explicit virasoroOuterTipDatum P hν
  refine ⟨max c1 (2 / P.ν0 + 1), le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcν : 2 / P.ν0 ≤ c := by have := (le_max_right _ _).trans hc; linarith
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1.trans hc1')
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P c : ℝ) := by linarith [(nsplit_ge P hcν).1]
  have hxsp := xsplitOf_virasoro P c (chiSh_spec_half P hc0 hN1).1.le
  rw [← hxsp]
  exact h c hc1'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.xsplitOf_ge_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplitOf_ge_explicit

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.xsplit_ge_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_ge_explicit


end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
