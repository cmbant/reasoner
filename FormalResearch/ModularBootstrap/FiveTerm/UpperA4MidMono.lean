module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Window
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau

/-!
# FIVE-U assembly A4, Mid cells: the nodes lie in the window `[χ'_1, x_split]`

`node_mem`: for `2 ≤ n ≤ N_split` the node `χ̃_n` satisfies `χ̃_n ≤ x_split` and (for `|d| ≤ 1/100`, `chi1 ≤ x ≤ ξ_* + 1`)
`χ'_1(d) ≤ χ̃_n`; both from the strict monotonicity of `κσ̂` (`sigma_two_point`) and `κσ̂(χ̃_n) = |a_n|`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4MidLin

theorem node_memOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) {r : ℝ} (hr : 4 * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r)
    (hr1 : r ≤ 1) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P0 c →
      UpperE1.chiTildeOf D P0 c (n : ℝ) ≤ UpperE1.xsplitOf D P0 c ∧
      ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ x : ℝ, UpperE1.chi1Of D P0 c d ≤ x → x ≤ xiStar + 1 → UpperE1.chi1Of D P0 c d ≤ UpperE1.chiTildeOf D P0 c (n : ℝ) := by
  obtain ⟨c1g, hc1g, k, K, hk, hK, hg⟩ := mid_geoOf D P0 hν hr
  obtain ⟨r2, c1a, hr2, hc1a, h2⟩ := UpperA4MidX.sigma_two_pointOf D P0
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec D P0
  refine ⟨max (max c1g c1a) c1s, le_trans hc1g ((le_max_left _ _).trans (le_max_left _ _)), fun c hc n hn hnN => ?_⟩
  have hcg : c1g ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hca : c1a ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1g]
  have hκ := kappaComb_pos
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  obtain ⟨hg1, hg2, hg3, -⟩ := hg c hcg n hn hnN
  have hN2 : 2 ≤ Nsplit P0 c := le_trans hn hnN
  obtain ⟨hN1, hN2', hN3, -⟩ := hg c hcg (Nsplit P0 c) hN2 le_rfl
  refine ⟨?_, fun d hd x hx hx1 => ?_⟩
  · by_contra hcon
    push Not at hcon
    have hxs : UpperE1.xsplitOf D P0 c = UpperE1.chiTildeOf D P0 c (Nsplit P0 c : ℝ) := rfl
    rw [hxs] at hcon
    have := h2 c hca (UpperE1.chiTildeOf D P0 c (n : ℝ)) (UpperE1.chiTildeOf D P0 c (Nsplit P0 c : ℝ)) (by linarith [hN1]) hcon.le
      (by linarith [hg2])
    rw [hg3, hN3] at this
    have hlt : |airyZero n| ≤ |airyZero (Nsplit P0 c)| := by
      rcases hnN.eq_or_lt with h | h
      · rw [h]
      · have := airyZero_lt_of_lt (show 1 ≤ n by omega) h
        rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg _)]; linarith
    have hp : 0 < kappaComb * (UpperE1.chiTildeOf D P0 c (n : ℝ) - UpperE1.chiTildeOf D P0 c (Nsplit P0 c : ℝ)) / (4 * lam c) := by
      apply div_pos (mul_pos hκ (by linarith)) (by positivity)
    linarith only [this, hlt, hp]
  · obtain ⟨hξ1, hτ1⟩ := hs c hcs d hd
    have hkc := UpperA4.kappa_sigmaHatOf_chi1 D hc0 hτ1
    by_contra hcon
    push Not at hcon
    have := h2 c hca (UpperE1.chi1Of D P0 c d) (UpperE1.chiTildeOf D P0 c (n : ℝ)) (by linarith [hg1, hr2]) hcon.le (by linarith)
    rw [hg3, hkc] at this
    have hp : 0 < kappaComb * (UpperE1.chi1Of D P0 c d - UpperE1.chiTildeOf D P0 c (n : ℝ)) / (4 * lam c) :=
      div_pos (mul_pos hκ (by linarith)) (by positivity)
    have h2n : |airyZero 2| ≤ |airyZero n| := by
      rcases hn.eq_or_lt with h | h
      · rw [← h]
      · have := airyZero_lt_of_lt (show 1 ≤ 2 by omega) h
        rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 2)]; linarith
    have h12' : |airyZero 1| + 1 < |airyZero 2| := by
      have h1 := airyZero_one.1
      have h2' := airyZero_two.2
      rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg 2)]
      linarith
    have := (abs_le.mp hd).2
    linarith only [‹_ ≤ _ - _›, h2n, h12', this, hp]


theorem node_mem (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) {r : ℝ} (hr : 4 * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r)
    (hr1 : r ≤ 1) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ, 2 ≤ n → n ≤ Nsplit P0 c →
      chiTilde P0 c (n : ℝ) ≤ xsplit P0 c ∧
      ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ x : ℝ, chi1 P0 c d ≤ x → x ≤ xiStar + 1 → chi1 P0 c d ≤ chiTilde P0 c (n : ℝ) := by
  obtain ⟨c1g, hc1g, k, K, hk, hK, hg⟩ := mid_geo P0 hν hr
  obtain ⟨r2, c1a, hr2, hc1a, h2⟩ := UpperA4MidX.sigma_two_point P0
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1_spec P0
  refine ⟨max (max c1g c1a) c1s, le_trans hc1g ((le_max_left _ _).trans (le_max_left _ _)), fun c hc n hn hnN => ?_⟩
  have hcg : c1g ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hca : c1a ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcs : c1s ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1g]
  have hκ := kappaComb_pos
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  obtain ⟨hg1, hg2, hg3, -⟩ := hg c hcg n hn hnN
  have hN2 : 2 ≤ Nsplit P0 c := le_trans hn hnN
  obtain ⟨hN1, hN2', hN3, -⟩ := hg c hcg (Nsplit P0 c) hN2 le_rfl
  refine ⟨?_, fun d hd x hx hx1 => ?_⟩
  · by_contra hcon
    push Not at hcon
    have hxs : xsplit P0 c = chiTilde P0 c (Nsplit P0 c : ℝ) := rfl
    rw [hxs] at hcon
    have := h2 c hca (chiTilde P0 c (n : ℝ)) (chiTilde P0 c (Nsplit P0 c : ℝ)) (by linarith [hN1]) hcon.le
      (by linarith [hg2])
    rw [hg3, hN3] at this
    have hlt : |airyZero n| ≤ |airyZero (Nsplit P0 c)| := by
      rcases hnN.eq_or_lt with h | h
      · rw [h]
      · have := airyZero_lt_of_lt (show 1 ≤ n by omega) h
        rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg _)]; linarith
    have hp : 0 < kappaComb * (chiTilde P0 c (n : ℝ) - chiTilde P0 c (Nsplit P0 c : ℝ)) / (4 * lam c) := by
      apply div_pos (mul_pos hκ (by linarith)) (by positivity)
    linarith only [this, hlt, hp]
  · obtain ⟨hξ1, hτ1⟩ := hs c hcs d hd
    have hkc := UpperA4.kappa_sigmaHat_chi1 hc0 hτ1
    by_contra hcon
    push Not at hcon
    have := h2 c hca (chi1 P0 c d) (chiTilde P0 c (n : ℝ)) (by linarith [hg1, hr2]) hcon.le (by linarith)
    rw [hg3, hkc] at this
    have hp : 0 < kappaComb * (chi1 P0 c d - chiTilde P0 c (n : ℝ)) / (4 * lam c) :=
      div_pos (mul_pos hκ (by linarith)) (by positivity)
    have h2n : |airyZero 2| ≤ |airyZero n| := by
      rcases hn.eq_or_lt with h | h
      · rw [← h]
      · have := airyZero_lt_of_lt (show 1 ≤ 2 by omega) h
        rw [abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg 2)]; linarith
    have h12' : |airyZero 1| + 1 < |airyZero 2| := by
      have h1 := airyZero_one.1
      have h2' := airyZero_two.2
      rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg 2)]
      linarith
    have := (abs_le.mp hd).2
    linarith only [‹_ ≤ _ - _›, h2n, h12', this, hp]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono.node_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms node_mem

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono.node_memOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms node_memOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono
