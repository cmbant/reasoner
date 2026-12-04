module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Cmp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Width
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleInst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub

/-!
# FIVE-U package E8, part 46: the taper site curve against the Airy curve (step C5.3, 1)

`t1_cmp_airy`: if `t` is a `ScaleHyp` curve with `t k = -u_k` for `1 ≤ k ≤ 2N_split` (as produced by `width_weight`), then at an integer
`3 ≤ n`, `n + 1 ≤ 2N_split`, its derivative differs from that of the Airy curve `κ s_Ai` (`|a_k| = κ s_Ai(k)`) by the two
neighbouring site displacements `|a_{n±1} - u_{n±1}|` plus `2 C₀ e^{C₀} n^{-2} κ s_Ai'(n)`.  No analytic input beyond `ScaleHyp`;
the displacement is `≤ C λ k^{-2/3}` by `site_data3`.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.Special

theorem t1_cmp_airyOf (D : OuterStrip.OuterTipDatum) {t t1 t2 t3 : ℝ → ℝ} {C0 : ℝ} (hC0 : 400000 ≤ C0)
    (ht : ScaleHyp t t1 t2 t3 C0) (P0 : CutoffParams) (c : ℝ)
    (hnode : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSiteOf D P0 c k) {n : ℕ} (hn3 : 3 ≤ n)
    (hn : n + 1 ≤ 2 * Nsplit P0 c) (hA : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2) :
    |t1 n - kappaComb * airySite1 n| ≤
      (|airyZero (n + 1) - uSiteOf D P0 c (n + 1)| + |airyZero (n - 1) - uSiteOf D P0 c (n - 1)|) +
        2 * C0 * Real.exp C0 / (n : ℝ) ^ 2 * (kappaComb * airySite1 n) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hs := UpperE6.scaleHyp_enlarge (scaleHyp_smul airySite_scaleHyp hκ) hC0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have c1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have c2 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hnd : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c →
      t k - kappaComb * airySite k = airyZero k - uSiteOf D P0 c k := by
    intro k hk1 hk2
    have h1 := UpperE1.abs_airyZero_eq k hk1
    rw [abs_of_neg (airyZero_neg k)] at h1
    rw [hnode k hk1 hk2]
    linarith only [h1]
  have hD0 : 0 ≤ |airyZero (n + 1) - uSiteOf D P0 c (n + 1)| + |airyZero (n - 1) - uSiteOf D P0 c (n - 1)| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcmp := scale_ratio_cmp hs ht hn2 hA hD0 (by
    rw [c1, c2]
    have e : t ((n + 1 : ℕ) : ℝ) - t ((n - 1 : ℕ) : ℝ) - (kappaComb * airySite ((n + 1 : ℕ) : ℝ) - kappaComb * airySite ((n - 1 : ℕ) : ℝ)) =
        (airyZero (n + 1) - uSiteOf D P0 c (n + 1)) - (airyZero (n - 1) - uSiteOf D P0 c (n - 1)) := by
      rw [← hnd (n + 1) (by omega) hn, ← hnd (n - 1) (by omega) (by omega)]; ring
    rw [e]
    exact abs_sub _ _)
  exact hcmp

theorem t1_cmp_airy {t t1 t2 t3 : ℝ → ℝ} {C0 : ℝ} (hC0 : 400000 ≤ C0) (ht : ScaleHyp t t1 t2 t3 C0)
    (P0 : CutoffParams) (c : ℝ)
    (hnode : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSite P0 c k) {n : ℕ} (hn3 : 3 ≤ n)
    (hn : n + 1 ≤ 2 * Nsplit P0 c) (hA : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2) :
    |t1 n - kappaComb * airySite1 n| ≤
      (|airyZero (n + 1) - uSite P0 c (n + 1)| + |airyZero (n - 1) - uSite P0 c (n - 1)|) +
        2 * C0 * Real.exp C0 / (n : ℝ) ^ 2 * (kappaComb * airySite1 n) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hs := UpperE6.scaleHyp_enlarge (scaleHyp_smul airySite_scaleHyp hκ) hC0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have c1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have c2 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hnd : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c →
      t k - kappaComb * airySite k = airyZero k - uSite P0 c k := by
    intro k hk1 hk2
    have h1 := UpperE1.abs_airyZero_eq k hk1
    rw [abs_of_neg (airyZero_neg k)] at h1
    rw [hnode k hk1 hk2]
    linarith only [h1]
  have hD0 : 0 ≤ |airyZero (n + 1) - uSite P0 c (n + 1)| + |airyZero (n - 1) - uSite P0 c (n - 1)| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcmp := scale_ratio_cmp hs ht hn2 hA hD0 (by
    rw [c1, c2]
    have e : t ((n + 1 : ℕ) : ℝ) - t ((n - 1 : ℕ) : ℝ) - (kappaComb * airySite ((n + 1 : ℕ) : ℝ) - kappaComb * airySite ((n - 1 : ℕ) : ℝ)) =
        (airyZero (n + 1) - uSite P0 c (n + 1)) - (airyZero (n - 1) - uSite P0 c (n - 1)) := by
      rw [← hnd (n + 1) (by omega) hn, ← hnd (n - 1) (by omega) (by omega)]; ring
    rw [e]
    exact abs_sub _ _)
  exact hcmp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.t1_cmp_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1_cmp_airy

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
