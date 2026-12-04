module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorComb

/-!
# FIVE-U package E6, S8: the floor comb lies between `0` and `ε'`

`floorComb_le_eps`: for `k ≥ 1`, `0 ≤ floorComb_k ≤ ε'_k` (`k ≤ N/2`: `0 ≤ ε'`; `N/2 < k ≤ N`: `η♯_k ≤ η_k` from the height comparison
`coshm1II(χ̃_k) ≤ coshm1 k` (`E6` `coshm1_ge_II`, passed as the hypothesis `hge`), `arcosh` monotone; `k > N`: equality).
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

theorem floorCombOf_le_epsOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10)
    (hge : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ≤ coshm1Of D P c k) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k →
      0 ≤ floorCombOf D P c k ∧ floorCombOf D P c k ≤ epsPrimeOf D P c k := by
  obtain ⟨cg, hcg1, hg⟩ := hge
  obtain ⟨c1e, hc1e, heta⟩ := etaSharp_le P
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨c1i, hc1i, hi⟩ := invMcOf_le D.toOuterStripDatum P.toCutoffParams
  have hKd := P.Kδ_pos
  refine ⟨max (max (max cg c1e) (max c1m c1i)) ((16 * P.Kδ) ^ 2 + 1), le_trans hcg1
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun c hc k hk1 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg, hce⟩, hcm, hci⟩, hcd⟩ := hc
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := (delta_lt_quarter P.toCutoffParams hcd).le
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hxj : 0 ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := by
    unfold xj1Of; exact inv_nonneg.2 (hi c hci (k : ℝ) hk1r).1.le
  have hetap : 0 ≤ etaOf D P c k := etaOfCoshm1_nonneg _
  have hε : 0 ≤ epsPrimeOf D P c k := by rw [epsPrimeOf_eq D]; exact mul_nonneg hetap hxj
  unfold floorCombOf
  split_ifs with h1 h2
  · exact ⟨le_rfl, hε⟩
  · have hxi := (hm c hcm).2 (k : ℝ) hk1r
    have hs0 := (heta c hce _ hxi).1
    refine ⟨mul_nonneg hs0 hxj, ?_⟩
    rw [epsPrimeOf_eq D]
    refine mul_le_mul_of_nonneg_right ?_ hxj
    have hY := (coshm1II_facts P hc1 hxi hδ0 hδ1).1
    have hle := hg c hcg k (by omega) h2
    unfold etaSharpOf etaOf etaOfCoshm1
    rw [max_eq_left (hY.le.trans hle)]
    exact div_le_div_of_nonneg_right
      ((Real.arcosh_le_arcosh (by linarith) (by linarith [hY.le, hle])).2 (by linarith)) (by positivity)
  · exact ⟨hε, le_rfl⟩

theorem floorComb_le_eps (P : UpperParams) (hν : P.ν0 ≤ kTip / 10)
    (hge : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTilde P.toCutoffParams c k) ≤ coshm1 P c k) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k →
      0 ≤ floorComb P c k ∧ floorComb P c k ≤ epsPrime P c k := by
  obtain ⟨cg, hcg1, hg⟩ := hge
  obtain ⟨c1e, hc1e, heta⟩ := etaSharp_le P
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTilde_mono P.toCutoffParams hν
  obtain ⟨c1i, hc1i, hi⟩ := invMc_le P.toCutoffParams
  have hKd := P.Kδ_pos
  refine ⟨max (max (max cg c1e) (max c1m c1i)) ((16 * P.Kδ) ^ 2 + 1), le_trans hcg1
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun c hc k hk1 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg, hce⟩, hcm, hci⟩, hcd⟩ := hc
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ1 := (delta_lt_quarter P.toCutoffParams hcd).le
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hxj : 0 ≤ xj1 P.toCutoffParams c (k : ℝ) := by
    unfold xj1; exact inv_nonneg.2 (hi c hci (k : ℝ) hk1r).1.le
  have hetap : 0 ≤ eta P c k := etaOfCoshm1_nonneg _
  have hε : 0 ≤ epsPrime P c k := by rw [epsPrime_eq]; exact mul_nonneg hetap hxj
  unfold floorComb
  split_ifs with h1 h2
  · exact ⟨le_rfl, hε⟩
  · have hxi := (hm c hcm).2 (k : ℝ) hk1r
    have hs0 := (heta c hce _ hxi).1
    refine ⟨mul_nonneg hs0 hxj, ?_⟩
    rw [epsPrime_eq]
    refine mul_le_mul_of_nonneg_right ?_ hxj
    have hY := (coshm1II_facts P hc1 hxi hδ0 hδ1).1
    have hle := hg c hcg k (by omega) h2
    unfold etaSharp eta etaOfCoshm1
    rw [max_eq_left (hY.le.trans hle)]
    exact div_le_div_of_nonneg_right
      ((Real.arcosh_le_arcosh (by linarith) (by linarith [hY.le, hle])).2 (by linarith)) (by positivity)
  · exact ⟨hε, le_rfl⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.floorComb_le_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floorComb_le_eps

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
