module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Comb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Cmp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Wmid
public import FormalResearch.Special.AirySiteCurve

/-!
# FIVE-U package E8, part 56: the comb lemma on the Airy zeros (step C5.3, 3)

`comb_airy`: `comb_log_site` for the curve `s = airySite` (`airySite k = |a_k|/κ`), widths `ε_k` and weight `w` on the *unscaled*
side: for a `WeightHyp w C0` (`C0 ≥ 400000`), `W = w(n)/(κ s_Ai'(n))²`, if `|ε_{n±m}² - w(n±m)| ≤ J_m (κ s_Ai'(n))²` for
`1 ≤ m ≤ M`, then `∑_{k ∈ [2,L]∖{n}} log(1 + ε_k²/(a_n - a_k)²)` is `2 log(sinh(π√W)/(π√W))` up to
`C (W_b/n + ∑ J_m/m²) + 4 W_b/(M+1)` plus the far sum `∑_{|k-n|>M} ε_k²/(a_n - a_k)²`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.Special

theorem comb_airy {C0 c0 : ℝ} (hC0 : 400000 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (w w1 w2 : ℝ → ℝ) (ε : ℕ → ℝ), WeightHyp w w1 w2 C0 →
      ∀ (n M L : ℕ) (Wb : ℝ) (J : ℕ → ℝ), n1 ≤ (n : ℝ) → 2 * M ≤ n → n + M ≤ L →
        w n / (kappaComb * airySite1 n) ^ 2 ≤ Wb → Wb ≤ c0 → (∀ m ∈ Icc 1 M, 0 ≤ J m) →
        (∀ m ∈ Icc 1 M, |ε (n + m) ^ 2 - w ((n + m : ℕ) : ℝ)| ≤ J m * (kappaComb * airySite1 n) ^ 2 ∧
          |ε (n - m) ^ 2 - w ((n - m : ℕ) : ℝ)| ≤ J m * (kappaComb * airySite1 n) ^ 2) →
        |∑ k ∈ (Icc 2 L).erase n, Real.log (1 + ε k ^ 2 / (airyZero n - airyZero k) ^ 2) -
            2 * Real.log (Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) /
              (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)))| ≤
          C * (Wb / n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) + 4 * Wb / ((M : ℝ) + 1) +
            ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
              ε k ^ 2 / (airyZero n - airyZero k) ^ 2 := by
  have hκ : 0 < kappaComb := kappaComb_pos
  obtain ⟨C, n1, hC, h⟩ := comb_log_site (C0 := C0) (c0 := c0) (by linarith) hc0
  refine ⟨C, max n1 4, hC, fun w w1 w2 ε hw n M L Wb J hn hMn hnL hW hWc hJ0 hJ => ?_⟩
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn1' : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hk2 : 0 < 1 / kappaComb ^ 2 := by positivity
  have hw' := weightHyp_smul hw hk2
  have hs := scaleHyp_mono airySite_scaleHyp hC0
  have hsn : airySite n = |airyZero n| / kappaComb := airySite_nodes hn1'
  have hQ : ∀ x : ℝ, 1 / kappaComb ^ 2 * x / airySite1 n ^ 2 = x / (kappaComb * airySite1 n) ^ 2 := by
    intro x; field_simp
  have hd : ∀ k : ℕ, 2 ≤ k → (ε k / kappaComb) ^ 2 / (airySite n - airySite k) ^ 2 =
      ε k ^ 2 / (airyZero n - airyZero k) ^ 2 := by
    intro k hk
    rw [hsn, airySite_nodes (by omega : 1 ≤ k), abs_of_neg (airyZero_neg n), abs_of_neg (airyZero_neg k)]
    field_simp
    ring
  have h1 := h airySite airySite1 airySite2 airySite3 (fun x => 1 / kappaComb ^ 2 * w x)
    (fun x => 1 / kappaComb ^ 2 * w1 x) (fun x => 1 / kappaComb ^ 2 * w2 x) (fun k => ε k / kappaComb)
    hs hw' n M L Wb J hn1 hMn hnL (by simpa only [hQ] using hW) hWc hJ0 (fun m hm => by
      obtain ⟨a1, a2⟩ := hJ m hm
      have e : ∀ x y : ℝ, (x / kappaComb) ^ 2 - 1 / kappaComb ^ 2 * y = (x ^ 2 - y) / kappaComb ^ 2 := by
        intro x y; field_simp
      have e2 : J m * airySite1 n ^ 2 = J m * (kappaComb * airySite1 n) ^ 2 / kappaComb ^ 2 := by
        field_simp
      simp only [e, e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < kappaComb ^ 2)]
      exact ⟨div_le_div_of_nonneg_right a1 (by positivity), div_le_div_of_nonneg_right a2 (by positivity)⟩)
  have hS1 : ∑ k ∈ (Icc 2 L).erase n, Real.log (1 + (ε k / kappaComb) ^ 2 / (airySite n - airySite k) ^ 2) =
      ∑ k ∈ (Icc 2 L).erase n, Real.log (1 + ε k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_erase, mem_Icc] at hk
    rw [hd k hk.2.1]
  have hS2 : ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
      (ε k / kappaComb) ^ 2 / (airySite n - airySite k) ^ 2 =
      ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
        ε k ^ 2 / (airyZero n - airyZero k) ^ 2 := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_filter, mem_erase, mem_Icc] at hk
    rw [hd k hk.1.2.1]
  rw [hS1, hS2, hQ] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_airy

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
