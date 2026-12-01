module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Close
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Eb

/-!
# FIVE-U package E8, part 66: a constant lower bound for the comparison height `coshm1II` away from the tip

`coshm1II_lower`: for `ρ₀ > 0` there is `y₁ > 0` with `coshm1II P c x ≥ y₁` whenever `ξ_* + ρ₀ ≤ x`, `δ ≤ 1/4` and `ε_tip(x) ≤ 1`
(`R_δ(x) ≥ y₁'` from `detuneR_pow4_bounds` and `y(x) ≥ y₀`, then `coshm1II ≥ R/(1+ε) ≥ R/2`).  It is used once, at the join `k = N_split`,
to turn the additive closeness of the two height formulas into a bounded log-ratio of the weights.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6 OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb

lemma yOfX_lower {ρ0 : ℝ} (hρ : 0 < ρ0) : ∃ y0 : ℝ, 0 < y0 ∧ ∀ x : ℝ, xiStar + ρ0 ≤ x → y0 ≤ yOfX x := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  set ch0 : ℝ := Real.cosh (π * (xiStar + ρ0)) with hch0
  have hlt : √2 < ch0 := by
    rw [← cosh_pi_xiStar, hch0, Real.cosh_lt_cosh]
    rw [abs_of_pos (mul_pos hpi xiStar_pos), abs_of_pos (mul_pos hpi (by linarith [xiStar_pos]))]
    nlinarith only [hpi, hρ]
  refine ⟨√((ch0 - √2) / (ch0 + √2)), Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)), fun x hx => ?_⟩
  have hxi : xiStar ≤ x := by linarith
  unfold yOfX
  apply Real.sqrt_le_sqrt
  have hc : ch0 ≤ Real.cosh (π * x) := by
    rw [hch0, Real.cosh_le_cosh]
    rw [abs_of_pos (mul_pos hpi (by linarith [xiStar_pos])), abs_of_pos (mul_pos hpi (by linarith [xiStar_pos]))]
    nlinarith only [hpi, hx]
  set t := Real.cosh (π * x)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hc, hs2, hlt]

lemma Rdel_lower {ρ0 : ℝ} (hρ : 0 < ρ0) : ∃ r0 : ℝ, 0 < r0 ∧ ∀ δ x : ℝ, 0 < δ → δ ≤ 1 / 4 → xiStar + ρ0 ≤ x → r0 ≤ Rdel δ x := by
  obtain ⟨y0, hy0, hy⟩ := yOfX_lower hρ
  refine ⟨9 / 25 * y0 ^ 10 / 8, by positivity, fun δ x hδ0 hδ1 hx => ?_⟩
  have hxi : xiStar < x := by linarith
  obtain ⟨hR0, hR2, -⟩ := Rdel_facts hxi hδ0 hδ1
  obtain ⟨hyp, hy1⟩ := UpperE1.yOfX_mem hxi
  have hyy := hy x hx
  have h4 := (detuneR_pow4_bounds hyp hy1 hδ0 hδ1).1
  have hden : (δ + yOfX x) ^ 2 ≤ 25 / 16 := by nlinarith only [hδ1, hy1, hyp, hδ0]
  have h5 : 9 / 25 * yOfX x ^ 10 ≤ 9 / 16 * (yOfX x ^ 10 / (δ + yOfX x) ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have : 0 ≤ yOfX x ^ 10 := by positivity
    nlinarith only [hden, this]
  have h6 : 9 / 25 * y0 ^ 10 ≤ 9 / 25 * yOfX x ^ 10 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hyy 10) (by norm_num)
  have h7 : Rdel δ x ^ 4 ≤ 8 * Rdel δ x := by
    have hs : Rdel δ x ≤ 2 := hR2.trans (by
      have : (√2 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact this.le)
    have : Rdel δ x ^ 3 ≤ 8 := by
      have := pow_le_pow_left₀ hR0.le hs 3
      norm_num at this; exact this
    nlinarith only [this, hR0]
  have h8 : Rdel δ x ^ 4 = detuneR δ (yOfX x) ^ 4 := rfl
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  nlinarith only [h4, h5, h6, h7, h8]

theorem coshm1II_lower {ρ0 : ℝ} (hρ : 0 < ρ0) : ∃ y1 : ℝ, 0 < y1 ∧ ∀ (P : UpperParams) (c x : ℝ), 1 < c →
    0 < delta P.toCutoffParams c → delta P.toCutoffParams c ≤ 1 / 4 → xiStar + ρ0 ≤ x → epsTip c x ≤ 1 →
      y1 ≤ coshm1II P c x := by
  obtain ⟨r0, hr0, hr⟩ := Rdel_lower hρ
  refine ⟨r0 / 2, by positivity, fun P c x hc hδ0 hδ1 hx he => ?_⟩
  have hxi : xiStar < x := by linarith
  have hR := hr _ x hδ0 hδ1 hx
  obtain ⟨hR0, -, -⟩ := Rdel_facts hxi hδ0 hδ1
  have hc0 : 0 < c := by linarith
  have he0 := epsTip_nonneg hxi hc0
  have hcb : 0 ≤ P.Cbuf * Rdel (delta P.toCutoffParams c) x * c ^ (-1 : ℝ) * Real.log c := by
    have : 0 ≤ Real.log c := Real.log_nonneg hc.le
    have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
    have := P.one_le_Cbuf
    positivity
  unfold coshm1II
  have : r0 / 2 ≤ Rdel (delta P.toCutoffParams c) x / (1 + epsTip c x) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith only [hR, he, he0, hr0]
  linarith only [this, hcb]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.coshm1II_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1II_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
