module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorAll

/-!
# FIVE-U package E6, step 5c(iv): the two-sided clause at every `x ≥ x_split` (node closure)

`two_sided_clause`: `two_sided_point` holds off the countable set `excSet` of nodes; the quantity
`u e^{cL}/(combAmp (1 + ε_tip)) - (1 + coshm1II - cos(2π M_c + π/2))` is continuous on `[x_split, ∞)` (`uProf_continuous`,
`continuousOn_Mc`, `combAmp_continuousOn`, `epsTip_continuousOn`, `coshm1II_continuousOn`, and `combAmp > 0`), so the bound
holds everywhere (`ge_of_countable_exc`, twice).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

set_option maxHeartbeats 2000000 in
theorem two_sided_clauseOf (D : UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, 0 ≤ Ce →
      (∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
        (∀ k : ℕ, 2 ≤ k → etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) ∧
        (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c)) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ Dd : ℝ, 0 < Dd → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
        |d| ≤ Dd * c ^ (-(4 / 3) : ℝ) * Real.log c →
        ∀ x : ℝ, xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
        |uProfOf D P c d x * Real.exp (c * Lfun x) / (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤ C' * c⁻¹ * Real.log c := by
  obtain ⟨νs, hνs, hνk, Km, hpt⟩ := two_sided_pointOf D
  refine ⟨νs, hνs, hνk, Km, fun P hνP hKP hCI Ce hCe hE => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans hνk
  obtain ⟨C', hC', hpt'⟩ := hpt P hνP hKP hCI Ce hCe hE
  refine ⟨C', hC', fun Dd hDd => ?_⟩
  obtain ⟨c0, hc0⟩ := hpt' Dd hDd
  obtain ⟨c1E, hE1⟩ := hE
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Cr, c1r, hCr, hc1r, hrat⟩ := tilde_ratio_sharpOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨cA, hAc⟩ := Acoef_le_one
  have hCb1 := P.one_le_Cbuf
  obtain ⟨cb, hcb, hb⟩ := UpperE8.ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by positivity)
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max c0 c1E) (max c1x c1r)) (max cA cb)) (max ((21 * P.Kδ) ^ 2 + 1) (2 * Cr + 2)),
    fun c hc d hd x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hc0', hcE⟩, ⟨hcx, hcr⟩⟩, ⟨hcA', hcb'⟩⟩, hcd, hcCr⟩ := hc
  have hKd1 : 0 ≤ 21 * P.Kδ := by positivity
  have hc1 : 1 < c := by nlinarith only [hcCr, hCr]
  have hc0p : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams (by nlinarith only [hcd, hKd] : (8 * P.Kδ) ^ 2 + 1 ≤ c)
  have hδ10 : delta P.toCutoffParams c < 1 / 10 := by
    refine lt_of_le_of_lt (delta_le P.toCutoffParams hc1.le) ?_
    have hs : 21 * P.Kδ < √c := Real.lt_sqrt_of_sq_lt (by nlinarith only [hcd, hKd])
    have hs0 : 0 < √c := by linarith
    rw [div_lt_iff₀ hs0]; linarith
  have hxi : xiStar + rx ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c := hxs c hcx
  have hw1 : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8 := by
    intro k hk
    obtain ⟨-, h0, h1⟩ := (hE1 c hcE).1 k hk
    rw [abs_of_nonneg h0]; exact h1
  have hCb : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have := hb c hcb'
    calc P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ P.Cbuf * (1 / (4 * P.Cbuf)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / 4 := by field_simp
  have hfc : ContinuousOn (fun x => uProfOf D P c d x * Real.exp (c * Lfun x)) (Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := by
    refine ((uProfOf_continuous D P hc0p d hδ0 hδ10 hw1).mul ?_).continuousOn
    exact Real.continuous_exp.comp (continuous_const.mul (by unfold Lfun; fun_prop))
  have hsub1 : Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ⊆ Ioi xiStar := fun x hx =>
    lt_of_lt_of_le (by linarith) (mem_Ici.1 hx)
  have hsub2 : Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ⊆ Ici (xiStar + rx) := fun x hx =>
    le_trans hxi (mem_Ici.1 hx)
  have hsub3 : Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ⊆ Ici xiStar := fun x hx => (hsub1 hx).le
  have hden : ContinuousOn (fun x => combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x))
      (Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) :=
    ((combAmpOf_continuousOn D hδ0 (by linarith)).mono hsub1).mul
      (continuousOn_const.add ((epsTip_continuousOn c).mono hsub1))
  have hne : ∀ x ∈ Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c), combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) ≠ 0 := by
    intro x hx
    have hxi' : xiStar < x := hsub1 hx
    have := combAmpOf_pos D hδ0 (by linarith) hxi'
    have h2 : 0 ≤ 1 + epsTip c x := by linarith [epsTip_nonneg hxi' hc0p]
    have h3 : 0 < 1 + epsTip c x := by linarith [epsTip_nonneg hxi' hc0p]
    positivity
  have hΦ : ContinuousOn (fun x => uProfOf D P c d x * Real.exp (c * Lfun x) /
        (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
      (1 + coshm1II P c x - Real.cos (2 * π * McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))) (Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := by
    refine ContinuousOn.sub (hfc.div hden hne) (ContinuousOn.sub (continuousOn_const.add ?_) ?_)
    · exact (coshm1II_continuousOn P hc1 hrx hδ0 hδ4 hCb (hAc c hcA')).mono hsub2
    · exact Real.continuous_cos.comp_continuousOn
        ((continuousOn_const.mul ((continuousOn_McOf D.toOuterStripDatum P.toCutoffParams c).mono hsub3)).add continuousOn_const)
  have hder : ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ) ≠ 0 := by
    intro n hn
    obtain ⟨hxj, habs⟩ := hrat c hcr (n : ℝ) hn
    have hCc : Cr / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0p]; linarith
    have h1 := (abs_le.1 (habs.trans hCc)).1
    have h2 : 0 < deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ) / xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) := by linarith
    exact (div_pos_iff_of_pos_right hxj).1 h2 |>.ne'
  have hpt1 : ∀ x : ℝ, xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x → x ∉ excSetOf D.toOuterTipDatum P.toCutoffParams c →
      |uProfOf D P c d x * Real.exp (c * Lfun x) / (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
        (1 + coshm1II P c x - Real.cos (2 * π * McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2))| ≤ C' * (c⁻¹ * Real.log c) := by
    intro x hx hxe
    exact hc0 c hc0' d hd x hx (fun k hk => hxe (Or.inl ⟨k, hk⟩))
      (fun n hn _ _ => cos_ne_one_of_not_excOf D.toOuterTipDatum P.toCutoffParams c hxe (hder n hn))
  have hup := ge_of_countable_exc (excSetOf_countable D.toOuterTipDatum P.toCutoffParams c)
    (f := fun _ => C' * (c⁻¹ * Real.log c)) continuousOn_const hΦ
  have hlo := ge_of_countable_exc (excSetOf_countable D.toOuterTipDatum P.toCutoffParams c)
    (g := fun _ => -(C' * (c⁻¹ * Real.log c))) hΦ continuousOn_const
  have h1 := hup (fun x hx hxe => (abs_le.1 (hpt1 x hx hxe)).2) x hx
  have h2 := hlo (fun x hx hxe => (abs_le.1 (hpt1 x hx hxe)).1) x hx
  have e : C' * c⁻¹ * Real.log c = C' * (c⁻¹ * Real.log c) := mul_assoc _ _ _
  rw [e]
  exact abs_le.2 ⟨h2, h1⟩

set_option maxHeartbeats 2000000 in
theorem two_sided_clause :
    ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, 0 ≤ Ce →
      (∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
        (∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) ∧
        (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
          eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c)) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
        |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
        ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
        |uProf P c d x * Real.exp (c * Lfun x) / (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2))| ≤ C' * c⁻¹ * Real.log c := by
  obtain ⟨νs, hνs, hνk, Km, hpt⟩ := two_sided_point
  refine ⟨νs, hνs, hνk, Km, fun P hνP hKP hCI Ce hCe hE => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans hνk
  obtain ⟨C', hC', hpt'⟩ := hpt P hνP hKP hCI Ce hCe hE
  refine ⟨C', hC', fun D hD => ?_⟩
  obtain ⟨c0, hc0⟩ := hpt' D hD
  obtain ⟨c1E, hE1⟩ := hE
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_ge P.toCutoffParams hν
  obtain ⟨Cr, c1r, hCr, hc1r, hrat⟩ := tilde_ratio_sharp P.toCutoffParams hν
  obtain ⟨cA, hAc⟩ := Acoef_le_one
  have hCb1 := P.one_le_Cbuf
  obtain ⟨cb, hcb, hb⟩ := UpperE8.ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by positivity)
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max c0 c1E) (max c1x c1r)) (max cA cb)) (max ((21 * P.Kδ) ^ 2 + 1) (2 * Cr + 2)),
    fun c hc d hd x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hc0', hcE⟩, ⟨hcx, hcr⟩⟩, ⟨hcA', hcb'⟩⟩, hcd, hcCr⟩ := hc
  have hKd1 : 0 ≤ 21 * P.Kδ := by positivity
  have hc1 : 1 < c := by nlinarith only [hcCr, hCr]
  have hc0p : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams (by nlinarith only [hcd, hKd] : (8 * P.Kδ) ^ 2 + 1 ≤ c)
  have hδ10 : delta P.toCutoffParams c < 1 / 10 := by
    refine lt_of_le_of_lt (delta_le P.toCutoffParams hc1.le) ?_
    have hs : 21 * P.Kδ < √c := Real.lt_sqrt_of_sq_lt (by nlinarith only [hcd, hKd])
    have hs0 : 0 < √c := by linarith
    rw [div_lt_iff₀ hs0]; linarith
  have hxi : xiStar + rx ≤ xsplit P.toCutoffParams c := hxs c hcx
  have hw1 : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8 := by
    intro k hk
    obtain ⟨-, h0, h1⟩ := (hE1 c hcE).1 k hk
    rw [abs_of_nonneg h0]; exact h1
  have hCb : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have := hb c hcb'
    calc P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ P.Cbuf * (1 / (4 * P.Cbuf)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / 4 := by field_simp
  have hfc : ContinuousOn (fun x => uProf P c d x * Real.exp (c * Lfun x)) (Ici (xsplit P.toCutoffParams c)) := by
    refine ((uProf_continuous P hc0p d hδ0 hδ10 hw1).mul ?_).continuousOn
    exact Real.continuous_exp.comp (continuous_const.mul (by unfold Lfun; fun_prop))
  have hsub1 : Ici (xsplit P.toCutoffParams c) ⊆ Ioi xiStar := fun x hx =>
    lt_of_lt_of_le (by linarith) (mem_Ici.1 hx)
  have hsub2 : Ici (xsplit P.toCutoffParams c) ⊆ Ici (xiStar + rx) := fun x hx =>
    le_trans hxi (mem_Ici.1 hx)
  have hsub3 : Ici (xsplit P.toCutoffParams c) ⊆ Ici xiStar := fun x hx => (hsub1 hx).le
  have hden : ContinuousOn (fun x => combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x))
      (Ici (xsplit P.toCutoffParams c)) :=
    ((combAmp_continuousOn hδ0 (by linarith)).mono hsub1).mul
      (continuousOn_const.add ((epsTip_continuousOn c).mono hsub1))
  have hne : ∀ x ∈ Ici (xsplit P.toCutoffParams c), combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) ≠ 0 := by
    intro x hx
    have hxi' : xiStar < x := hsub1 hx
    have := combAmp_pos (δ := delta P.toCutoffParams c) hxi'
    have h2 : 0 ≤ 1 + epsTip c x := by linarith [epsTip_nonneg hxi' hc0p]
    have h3 : 0 < 1 + epsTip c x := by linarith [epsTip_nonneg hxi' hc0p]
    positivity
  have hΦ : ContinuousOn (fun x => uProf P c d x * Real.exp (c * Lfun x) /
        (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
      (1 + coshm1II P c x - Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2))) (Ici (xsplit P.toCutoffParams c)) := by
    refine ContinuousOn.sub (hfc.div hden hne) (ContinuousOn.sub (continuousOn_const.add ?_) ?_)
    · exact (coshm1II_continuousOn P hc1 hrx hδ0 hδ4 hCb (hAc c hcA')).mono hsub2
    · exact Real.continuous_cos.comp_continuousOn
        ((continuousOn_const.mul ((continuousOn_Mc P.toCutoffParams c).mono hsub3)).add continuousOn_const)
  have hder : ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → deriv (chiTilde P.toCutoffParams c) (n : ℝ) ≠ 0 := by
    intro n hn
    obtain ⟨hxj, habs⟩ := hrat c hcr (n : ℝ) hn
    have hCc : Cr / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0p]; linarith
    have h1 := (abs_le.1 (habs.trans hCc)).1
    have h2 : 0 < deriv (chiTilde P.toCutoffParams c) (n : ℝ) / xj1 P.toCutoffParams c (n : ℝ) := by linarith
    exact (div_pos_iff_of_pos_right hxj).1 h2 |>.ne'
  have hpt1 : ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x → x ∉ excSet P.toCutoffParams c →
      |uProf P c d x * Real.exp (c * Lfun x) / (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
        (1 + coshm1II P c x - Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2))| ≤ C' * (c⁻¹ * Real.log c) := by
    intro x hx hxe
    exact hc0 c hc0' d hd x hx (fun k hk => hxe (Or.inl ⟨k, hk⟩))
      (fun n hn _ _ => cos_ne_one_of_not_exc P.toCutoffParams c hxe (hder n hn))
  have hup := ge_of_countable_exc (excSet_countable P.toCutoffParams c)
    (f := fun _ => C' * (c⁻¹ * Real.log c)) continuousOn_const hΦ
  have hlo := ge_of_countable_exc (excSet_countable P.toCutoffParams c)
    (g := fun _ => -(C' * (c⁻¹ * Real.log c))) hΦ continuousOn_const
  have h1 := hup (fun x hx hxe => (abs_le.1 (hpt1 x hx hxe)).2) x hx
  have h2 := hlo (fun x hx hxe => (abs_le.1 (hpt1 x hx hxe)).1) x hx
  have e : C' * c⁻¹ * Real.log c = C' * (c⁻¹ * Real.log c) := mul_assoc _ _ _
  rw [e]
  exact abs_le.2 ⟨h2, h1⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.two_sided_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_sided_clause

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
