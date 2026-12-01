module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAiry

/-!
# FIVE-U assembly A4: the point comb on the Airy zeros

`comb_pt_airy`: `comb_pt_lower` for the curve `s = airySite` (`airySite k = |a_k|/κ`), at the point `v` (`x = v/κ`), widths `ε_k`
and a weight `w` on the unscaled side.  With `σ = κ s'(n)`, `W = w(n)/σ²`, `ς = (|a_n| - v)/σ` the equispaced comb
`∑_{m=1}^M [log(1 + W/(m+ς)²) + log(1 + W/(m-ς)²)]` is at most
`∑_{k ∈ [2,L]∖{n}} log(1 + ε_k²/(-v - a_k)²) + C (W_b/n + ∑ J_m/m²)`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.Special

theorem comb_pt_airy {C0 c0 : ℝ} (hC0 : 400000 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (w w1 w2 : ℝ → ℝ) (ε : ℕ → ℝ), WeightHyp w w1 w2 C0 →
      ∀ (n M L : ℕ) (Wb v : ℝ) (J : ℕ → ℝ), n1 ≤ (n : ℝ) → 1 ≤ M → 2 * M ≤ n → n + M ≤ L →
        w n / (kappaComb * airySite1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
        airySite ((n : ℝ) - 1 / 2) ≤ v / kappaComb → v / kappaComb ≤ airySite ((n : ℝ) + 1 / 2) →
        (∀ m ∈ Icc 1 M, 0 ≤ J m) →
        (∀ m ∈ Icc 1 M, |ε (n + m) ^ 2 - w ((n + m : ℕ) : ℝ)| ≤ J m * (kappaComb * airySite1 n) ^ 2 ∧
          |ε (n - m) ^ 2 - w ((n - m : ℕ) : ℝ)| ≤ J m * (kappaComb * airySite1 n) ^ 2) →
        ∑ m ∈ Icc 1 M,
            (Real.log (1 + (w n / (kappaComb * airySite1 n) ^ 2) /
                ((m : ℝ) + (|airyZero n| - v) / (kappaComb * airySite1 n)) ^ 2) +
              Real.log (1 + (w n / (kappaComb * airySite1 n) ^ 2) /
                ((m : ℝ) - (|airyZero n| - v) / (kappaComb * airySite1 n)) ^ 2)) ≤
          ∑ k ∈ (Icc 2 L).erase n, Real.log (1 + ε k ^ 2 / (-v - airyZero k) ^ 2) +
            C * (Wb / n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  obtain ⟨C, n1, hC, h⟩ := comb_pt_lower (C0 := C0) (c0 := c0) (by linarith) hc0
  refine ⟨C, max n1 4, hC, fun w w1 w2 ε hw n M L Wb v J hn hM hMn hnL hW hWc hx1 hx2 hJ0 hJ => ?_⟩
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn1' : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hk2 : 0 < 1 / kappaComb ^ 2 := by positivity
  have hw' := weightHyp_smul hw hk2
  have hs := scaleHyp_mono airySite_scaleHyp hC0
  have hsn : airySite n = |airyZero n| / kappaComb := airySite_nodes hn1'
  have hQ : ∀ x : ℝ, 1 / kappaComb ^ 2 * x / airySite1 n ^ 2 = x / (kappaComb * airySite1 n) ^ 2 := by
    intro x; field_simp
  have hd : ∀ k : ℕ, 2 ≤ k → (ε k / kappaComb) ^ 2 / (airySite k - v / kappaComb) ^ 2 =
      ε k ^ 2 / (-v - airyZero k) ^ 2 := by
    intro k hk
    rw [airySite_nodes (by omega : 1 ≤ k), abs_of_neg (airyZero_neg k)]
    have : (-airyZero k / kappaComb - v / kappaComb) = (-v - airyZero k) / kappaComb := by ring
    rw [this]
    field_simp
  have h1 := h airySite airySite1 airySite2 airySite3 (fun x => 1 / kappaComb ^ 2 * w x)
    (fun x => 1 / kappaComb ^ 2 * w1 x) (fun x => 1 / kappaComb ^ 2 * w2 x) (fun k => ε k / kappaComb)
    hs hw' n M L Wb (v / kappaComb) J hn1 hM hMn hnL (by simpa only [hQ] using hW) hWc hx1 hx2 hJ0 (fun m hm => by
      obtain ⟨a1, a2⟩ := hJ m hm
      have e : ∀ x y : ℝ, (x / kappaComb) ^ 2 - 1 / kappaComb ^ 2 * y = (x ^ 2 - y) / kappaComb ^ 2 := by
        intro x y; field_simp
      have e2 : J m * airySite1 n ^ 2 = J m * (kappaComb * airySite1 n) ^ 2 / kappaComb ^ 2 := by
        field_simp
      simp only [e, e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < kappaComb ^ 2)]
      exact ⟨div_le_div_of_nonneg_right a1 (by positivity), div_le_div_of_nonneg_right a2 (by positivity)⟩)
  have hS1 : ∑ k ∈ (Icc 2 L).erase n, Real.log (1 + (ε k / kappaComb) ^ 2 / (airySite k - v / kappaComb) ^ 2) =
      ∑ k ∈ (Icc 2 L).erase n, Real.log (1 + ε k ^ 2 / (-v - airyZero k) ^ 2) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_erase, mem_Icc] at hk
    rw [hd k hk.2.1]
  have hς : (airySite n - v / kappaComb) / airySite1 n = (|airyZero n| - v) / (kappaComb * airySite1 n) := by
    rw [hsn]
    have : airySite1 n ≠ 0 := (hs.pos n (by linarith)).ne'
    field_simp
  rw [hS1, hQ, hς] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_pt_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_pt_airy

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
