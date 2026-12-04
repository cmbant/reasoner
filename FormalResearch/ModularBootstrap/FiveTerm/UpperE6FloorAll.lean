module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6NodeCont
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Cont
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6RatioSharp

/-!
# FIVE-U package E6, S8: the floor at every `x ≥ x_split` (node closure)

`floor_clause`: `floor_point` holds off the countable set `excSet` of nodes; both sides of the floor are continuous on
`[x_split, ∞)` (`uProf_continuous`, `combAmp_continuousOn`, `epsTip_continuousOn`, `coshm1II_continuousOn`,
`aTilde_continuousOn`), so it holds everywhere (`ge_of_countable_exc`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

set_option maxHeartbeats 1000000 in
theorem floor_clauseOf (D : UpperDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ≤ coshm1Of D P c k) →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) →
    ∀ Dd : ℝ, 0 < Dd → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ Dd * c ^ (-(4 / 3) : ℝ) * Real.log c →
      ∀ x : ℝ, xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ x →
      uProfOf D P c d x * Real.exp (c * Lfun x) ≥
        combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) *
          (1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P.toCutoffParams c x - ⌊aTildeOf D.toOuterTipDatum P.toCutoffParams c x⌋))) *
          (1 - C * c⁻¹ * Real.log c) := by
  obtain ⟨C, hC, hfp⟩ := floor_pointOf D P0 hν
  obtain ⟨c1a, hc1a, hcA⟩ := aTildeOf_continuousOn D.toOuterTipDatum P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D.toOuterTipDatum P0 hν
  obtain ⟨Cr, c1r, hCr, hc1r, hrat⟩ := tilde_ratio_sharpOf D.toOuterTipDatum P0 hν
  obtain ⟨cA, hAc⟩ := Acoef_le_one
  refine ⟨max C 1, le_max_right _ _, fun P hP hge hw8 Dd hDd => ?_⟩
  subst hP
  obtain ⟨c0, hcfp⟩ := hfp P rfl hge hw8 Dd hDd
  obtain ⟨c1L, hc1L, hL⟩ := floorCombOf_le_epsOf D P hν hge
  obtain ⟨c1w, hc1w, hw⟩ := hw8
  have hCb1 := P.one_le_Cbuf
  obtain ⟨cb, hcb, hb⟩ := UpperE8.ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by positivity)
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max c0 c1a) (max c1x c1r)) (max (max cA cb) (max c1L c1w)))
    (max ((21 * P.Kδ) ^ 2 + 1) (2 * Cr + 2)), fun c hc d hd x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hc0', hca⟩, ⟨hcx, hcr⟩⟩, ⟨⟨hcA', hcb'⟩, ⟨hcL, hcw⟩⟩⟩, hcd, hcCr⟩ := hc
  have hKd1 : 0 ≤ 21 * P.Kδ := by positivity
  have hc1 : 1 < c := by nlinarith only [hcCr, hCr]
  have hc0 : 0 < c := by linarith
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
    obtain ⟨h0, h1⟩ := hL c hcL k (by omega)
    rw [abs_of_nonneg (h0.trans h1)]
    exact hw c hcw k hk
  have hfrac : ∀ a : ℝ, Real.cos (2 * π * (a - ⌊a⌋)) = Real.cos (2 * π * a) := by
    intro a
    rw [← Real.cos_sub_int_mul_two_pi (2 * π * a) ⌊a⌋]; congr 1; ring
  have hCb : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have := hb c hcb'
    calc P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ P.Cbuf * (1 / (4 * P.Cbuf)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / 4 := by field_simp
  have hfc : ContinuousOn (fun x => uProfOf D P c d x * Real.exp (c * Lfun x)) (Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := by
    refine ((uProfOf_continuous D P hc0 d hδ0 hδ10 hw1).mul ?_).continuousOn
    exact Real.continuous_exp.comp (continuous_const.mul (by unfold Lfun; fun_prop))
  have hsub1 : Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ⊆ Ioi xiStar := fun x hx =>
    lt_of_lt_of_le (by linarith) (mem_Ici.1 hx)
  have hsub2 : Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ⊆ Ici (xiStar + rx) := fun x hx =>
    le_trans hxi (mem_Ici.1 hx)
  have hca' := hcA c hca
  have hgc : ContinuousOn (fun x => combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) *
          (1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P.toCutoffParams c x - ⌊aTildeOf D.toOuterTipDatum P.toCutoffParams c x⌋))) *
          (1 - C * c⁻¹ * Real.log c)) (Ici (xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := by
    simp only [hfrac]
    refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_) continuousOn_const
    · exact (combAmpOf_continuousOn D hδ0 (by linarith)).mono hsub1
    · exact continuousOn_const.add ((epsTip_continuousOn c).mono hsub1)
    · refine ContinuousOn.sub (continuousOn_const.add ?_) ?_
      · exact (coshm1II_continuousOn P hc1 hrx hδ0 hδ4 hCb (hAc c hcA')).mono hsub2
      · exact Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hca')
  have hder : ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ) ≠ 0 := by
    intro n hn
    obtain ⟨hxj, habs⟩ := hrat c hcr (n : ℝ) hn
    have hCc : Cr / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    have h1 := (abs_le.1 (habs.trans hCc)).1
    have h2 : 0 < deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (n : ℝ) / xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) := by linarith
    exact (div_pos_iff_of_pos_right hxj).1 h2 |>.ne'
  have hkey := ge_of_countable_exc (excSetOf_countable D.toOuterTipDatum P.toCutoffParams c) hfc hgc (fun x hx hxe => ?_) x hx
  · -- enlarge the constant: the amplitude is nonnegative
    refine le_trans ?_ hkey
    have hxi' : xiStar < x := lt_of_lt_of_le (by linarith) hx
    have hA0 : 0 ≤ combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) *
        (1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P.toCutoffParams c x - ⌊aTildeOf D.toOuterTipDatum P.toCutoffParams c x⌋))) := by
      have h1 : 0 ≤ combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x := by
        unfold combAmpOf
        rw [TXi_eq hxi']
        have := (UpperE1.yOfX_mem hxi').1
        positivity
      have h2 : 0 ≤ 1 + epsTip c x := by linarith [epsTip_nonneg hxi' hc0]
      have h3 : 0 ≤ 1 + coshm1II P c x - Real.cos (2 * π * (aTildeOf D.toOuterTipDatum P.toCutoffParams c x - ⌊aTildeOf D.toOuterTipDatum P.toCutoffParams c x⌋)) := by
        linarith [(coshm1II_facts P hc1 hxi' hδ0 hδ4).1, Real.cos_le_one (2 * π * (aTildeOf D.toOuterTipDatum P.toCutoffParams c x - ⌊aTildeOf D.toOuterTipDatum P.toCutoffParams c x⌋))]
      positivity
    have hT : 0 ≤ c⁻¹ * Real.log c := by
      have := Real.log_nonneg hc1.le; positivity
    have : C * c⁻¹ * Real.log c ≤ max C 1 * c⁻¹ * Real.log c := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT
    exact mul_le_mul_of_nonneg_left (by linarith) hA0
  · refine hcfp c hc0' d hd x hx (fun k hk => hxe (Or.inl ⟨k, hk⟩)) (fun n hn _ _ => ?_)
    exact cos_ne_one_of_not_excOf D.toOuterTipDatum P.toCutoffParams c hxe (hder n hn)

set_option maxHeartbeats 1000000 in
theorem floor_clause (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTilde P.toCutoffParams c k) ≤ coshm1 P c k) →
    (∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8) →
    ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
      ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
      uProf P c d x * Real.exp (c * Lfun x) ≥
        combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) *
          (1 + coshm1II P c x - Real.cos (2 * π * (aTilde P.toCutoffParams c x - ⌊aTilde P.toCutoffParams c x⌋))) *
          (1 - C * c⁻¹ * Real.log c) := by
  obtain ⟨C, hC, hfp⟩ := floor_point P0 hν
  obtain ⟨c1a, hc1a, hcA⟩ := aTilde_continuousOn P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_ge P0 hν
  obtain ⟨Cr, c1r, hCr, hc1r, hrat⟩ := tilde_ratio_sharp P0 hν
  obtain ⟨cA, hAc⟩ := Acoef_le_one
  refine ⟨max C 1, le_max_right _ _, fun P hP hge hw8 D hD => ?_⟩
  subst hP
  obtain ⟨c0, hcfp⟩ := hfp P rfl hge hw8 D hD
  obtain ⟨c1L, hc1L, hL⟩ := floorComb_le_eps P hν hge
  obtain ⟨c1w, hc1w, hw⟩ := hw8
  have hCb1 := P.one_le_Cbuf
  obtain ⟨cb, hcb, hb⟩ := UpperE8.ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by positivity)
  have hKd := P.Kδ_pos
  refine ⟨max (max (max (max c0 c1a) (max c1x c1r)) (max (max cA cb) (max c1L c1w)))
    (max ((21 * P.Kδ) ^ 2 + 1) (2 * Cr + 2)), fun c hc d hd x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hc0', hca⟩, ⟨hcx, hcr⟩⟩, ⟨⟨hcA', hcb'⟩, ⟨hcL, hcw⟩⟩⟩, hcd, hcCr⟩ := hc
  have hKd1 : 0 ≤ 21 * P.Kδ := by positivity
  have hc1 : 1 < c := by nlinarith only [hcCr, hCr]
  have hc0 : 0 < c := by linarith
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
    obtain ⟨h0, h1⟩ := hL c hcL k (by omega)
    rw [abs_of_nonneg (h0.trans h1)]
    exact hw c hcw k hk
  have hfrac : ∀ a : ℝ, Real.cos (2 * π * (a - ⌊a⌋)) = Real.cos (2 * π * a) := by
    intro a
    rw [← Real.cos_sub_int_mul_two_pi (2 * π * a) ⌊a⌋]; congr 1; ring
  have hCb : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have := hb c hcb'
    calc P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ P.Cbuf * (1 / (4 * P.Cbuf)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / 4 := by field_simp
  have hfc : ContinuousOn (fun x => uProf P c d x * Real.exp (c * Lfun x)) (Ici (xsplit P.toCutoffParams c)) := by
    refine ((uProf_continuous P hc0 d hδ0 hδ10 hw1).mul ?_).continuousOn
    exact Real.continuous_exp.comp (continuous_const.mul (by unfold Lfun; fun_prop))
  have hsub1 : Ici (xsplit P.toCutoffParams c) ⊆ Ioi xiStar := fun x hx =>
    lt_of_lt_of_le (by linarith) (mem_Ici.1 hx)
  have hsub2 : Ici (xsplit P.toCutoffParams c) ⊆ Ici (xiStar + rx) := fun x hx =>
    le_trans hxi (mem_Ici.1 hx)
  have hca' := hcA c hca
  have hgc : ContinuousOn (fun x => combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) *
          (1 + coshm1II P c x - Real.cos (2 * π * (aTilde P.toCutoffParams c x - ⌊aTilde P.toCutoffParams c x⌋))) *
          (1 - C * c⁻¹ * Real.log c)) (Ici (xsplit P.toCutoffParams c)) := by
    simp only [hfrac]
    refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_) continuousOn_const
    · exact (combAmp_continuousOn hδ0 (by linarith)).mono hsub1
    · exact continuousOn_const.add ((epsTip_continuousOn c).mono hsub1)
    · refine ContinuousOn.sub (continuousOn_const.add ?_) ?_
      · exact (coshm1II_continuousOn P hc1 hrx hδ0 hδ4 hCb (hAc c hcA')).mono hsub2
      · exact Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hca')
  have hder : ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n → deriv (chiTilde P.toCutoffParams c) (n : ℝ) ≠ 0 := by
    intro n hn
    obtain ⟨hxj, habs⟩ := hrat c hcr (n : ℝ) hn
    have hCc : Cr / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    have h1 := (abs_le.1 (habs.trans hCc)).1
    have h2 : 0 < deriv (chiTilde P.toCutoffParams c) (n : ℝ) / xj1 P.toCutoffParams c (n : ℝ) := by linarith
    exact (div_pos_iff_of_pos_right hxj).1 h2 |>.ne'
  have hkey := ge_of_countable_exc (excSet_countable P.toCutoffParams c) hfc hgc (fun x hx hxe => ?_) x hx
  · -- enlarge the constant: the amplitude is nonnegative
    refine le_trans ?_ hkey
    have hxi' : xiStar < x := lt_of_lt_of_le (by linarith) hx
    have hA0 : 0 ≤ combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) *
        (1 + coshm1II P c x - Real.cos (2 * π * (aTilde P.toCutoffParams c x - ⌊aTilde P.toCutoffParams c x⌋))) := by
      have h1 : 0 ≤ combAmp (delta P.toCutoffParams c) x := by
        unfold combAmp
        rw [TXi_eq hxi']
        have := (UpperE1.yOfX_mem hxi').1
        positivity
      have h2 : 0 ≤ 1 + epsTip c x := by linarith [epsTip_nonneg hxi' hc0]
      have h3 : 0 ≤ 1 + coshm1II P c x - Real.cos (2 * π * (aTilde P.toCutoffParams c x - ⌊aTilde P.toCutoffParams c x⌋)) := by
        linarith [(coshm1II_facts P hc1 hxi' hδ0 hδ4).1, Real.cos_le_one (2 * π * (aTilde P.toCutoffParams c x - ⌊aTilde P.toCutoffParams c x⌋))]
      positivity
    have hT : 0 ≤ c⁻¹ * Real.log c := by
      have := Real.log_nonneg hc1.le; positivity
    have : C * c⁻¹ * Real.log c ≤ max C 1 * c⁻¹ * Real.log c := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT
    exact mul_le_mul_of_nonneg_left (by linarith) hA0
  · refine hcfp c hc0' d hd x hx (fun k hk => hxe (Or.inl ⟨k, hk⟩)) (fun n hn _ _ => ?_)
    exact cos_ne_one_of_not_exc P.toCutoffParams c hxe (hder n hn)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.floor_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_clause

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
