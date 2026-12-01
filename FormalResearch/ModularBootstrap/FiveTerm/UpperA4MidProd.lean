module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGlue
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCombAiry

/-!
# FIVE-U assembly A4: the window comb against the shifted Euler product

`comb_prod_pt`: at a point `v` of the curve cell of `a_n` (`airySite(n ± 1/2)`), `ς = (|a_n| - v)/σ ∉ ℤ`, `|ς| ≤ 3/4`,
`σ = κ s'(n)`, `W = w(n)/σ²`, `ε_n² = w(n)`:
`Eul(ς, W) · exp(-Ec) ≤ ∏_{k ∈ [2,L]} (1 + ε_k²/(-v - a_k)²)`, `Ec = C (W_b/n + ∑ J_m/m²) + 2W/(M - 3/4)`.
(`comb_pt_airy`, `prod_erase_exp`, `euler_glue`.)  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.Special UpperA4MidGlue

theorem comb_prod_pt {C0 c0 : ℝ} (hC0 : 400000 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (w w1 w2 : ℝ → ℝ) (ε : ℕ → ℝ), WeightHyp w w1 w2 C0 →
      ∀ (n M L : ℕ) (Wb v : ℝ) (J : ℕ → ℝ), n1 ≤ (n : ℝ) → 1 ≤ M → 2 * M ≤ n → n + M ≤ L →
        w n / (kappaComb * airySite1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
        airySite ((n : ℝ) - 1 / 2) ≤ v / kappaComb → v / kappaComb ≤ airySite ((n : ℝ) + 1 / 2) →
        (∀ m ∈ Icc 1 M, 0 ≤ J m) →
        (∀ m ∈ Icc 1 M, |ε (n + m) ^ 2 - w ((n + m : ℕ) : ℝ)| ≤ J m * (kappaComb * airySite1 n) ^ 2 ∧
          |ε (n - m) ^ 2 - w ((n - m : ℕ) : ℝ)| ≤ J m * (kappaComb * airySite1 n) ^ 2) →
        ε n ^ 2 = w n →
        (∀ m : ℤ, (|airyZero n| - v) / (kappaComb * airySite1 n) ≠ m) →
        |(|airyZero n| - v) / (kappaComb * airySite1 n)| ≤ 3 / 4 →
        (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 *
          Real.exp (-(C * (Wb / n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) +
            2 * (w n / (kappaComb * airySite1 n) ^ 2) / ((M : ℝ) - 3 / 4))) ≤
        ∏ k ∈ Icc 2 L, (1 + ε k ^ 2 / (-v - airyZero k) ^ 2) := by
  have hκ : 0 < kappaComb := kappaComb_pos
  obtain ⟨C, n1, hC, h⟩ := comb_pt_airy (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C, max n1 4, hC, fun w w1 w2 ε hw n M L Wb v J hn hM hMn hnL hW hWc hx1 hx2 hJ0 hJ hεn hςn hςb => ?_⟩
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hs := scaleHyp_mono airySite_scaleHyp hC0
  set σ : ℝ := kappaComb * airySite1 n with hσ
  have hσ0 : 0 < σ := mul_pos hκ (hs.pos n (by linarith))
  set ς : ℝ := (|airyZero n| - v) / σ with hς
  set W : ℝ := w n / σ ^ 2 with hWdef
  have hW0 : 0 ≤ W := by
    have := hw.pos n (by linarith); positivity
  have hcomb := h w w1 w2 ε hw n M L Wb v J hn1 hM hMn hnL hW hWc hx1 hx2 hJ0 hJ
  have ha : ∀ k : ℕ, 0 ≤ ε k ^ 2 / (-v - airyZero k) ^ 2 := fun k => by positivity
  have hnI : n ∈ Icc 2 L := mem_Icc.2 ⟨by omega, by omega⟩
  rw [prod_erase_exp ha hnI]
  have hς0 : ς ≠ 0 := by
    have := hςn 0; simpa using this
  have hcenter : ε n ^ 2 / (-v - airyZero n) ^ 2 = W / ς ^ 2 := by
    have e1 : (-v - airyZero n) ^ 2 = (ς * σ) ^ 2 := by
      rw [hς]; field_simp
      rw [abs_of_neg (airyZero_neg n)]; ring
    rw [e1, hεn, hWdef]; field_simp
  rw [hcenter]
  set P : ℝ := ∑ m ∈ Icc 1 M, (Real.log (1 + W / ((m : ℝ) + ς) ^ 2) + Real.log (1 + W / ((m : ℝ) - ς) ^ 2)) with hP
  have hg := euler_glue hςn hςb hW0 hM (P := P) hP
  set Sk := ∑ k ∈ (Icc 2 L).erase n, Real.log (1 + ε k ^ 2 / (-v - airyZero k) ^ 2) with hSk
  set Cc := C * (Wb / n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) with hCc
  have hSk' : P - Cc ≤ Sk := by linarith [hcomb]
  have hexp : Real.exp (P - Cc) ≤ Real.exp Sk := Real.exp_le_exp.2 hSk'
  have hpos : 0 < 1 + W / ς ^ 2 := by positivity
  calc _ = (Real.sin (π * ς) ^ 2 + Real.sinh (π * Real.sqrt W) ^ 2) / Real.sin (π * ς) ^ 2 *
          Real.exp (-(2 * W / ((M : ℝ) - 3 / 4))) * Real.exp (-Cc) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (1 + W / ς ^ 2) * Real.exp P * Real.exp (-Cc) :=
        mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
    _ = (1 + W / ς ^ 2) * Real.exp (P - Cc) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hpos.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_prod_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_prod_pt

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
