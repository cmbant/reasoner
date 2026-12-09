module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberFlowTaylor
public import FormalResearch.JacobiEigenvectors.Charts.PApproxFam

/-!
# Paper J, charts: the Weber flow depends on `h` to order three (`PAF` form)

For families `Z, V, σ : α → ℝ → ℝ` with polynomial `h`-expansions of order `3` that are uniform over an
index set `S` (`PAF S 3`), every entry of `wFlow (Z a h) (V a h) h (σ a h)` has a uniform polynomial
expansion of order `3` in `h` (`weber_flow_paf`).  Constants depend only on the constants of the three inputs.

* `weber_fixed_paf`: for a base point `s₀ a` that does not depend on `h`: a-posteriori Grönwall expansion
  (`flow_expansion_bound`) around the explicit coefficient solutions of `exists_flow_sol`;
* `weber_flow_paf`: the moving end point `σ a h = s₀ a + (σ a h - s₀ a)` through the Taylor formula
  `weber_taylor_entries`.

This is the parameter dependence of the fundamental solution `odeFund` (existence only in `ODEFlow.lean`)
needed for `weber_symbolExpOn`.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

variable {α : Type*} {S : Set α}

/-- **Fixed base point.**  `h ↦ wFlow (Z a h) (V a h) h (s₀ a)` has a uniform order-3 expansion. -/
theorem weber_fixed_paf {Z V : α → ℝ → ℝ} (hZ : PAF S 3 Z) (hV : PAF S 3 V) (s0 : α → ℝ) {B0 : ℝ}
    (hs0 : ∀ a ∈ S, |s0 a| ≤ B0) (i c : Fin 2) :
    PAF S 3 (fun a h => wFlow (Z a h) (V a h) h (s0 a) i c) := by
  classical
  have hα : PAF S 3 (fun a h => Z a h ^ 2 / 4 - V a h) :=
    ((PAF.mul_left_const (1 / 4) (hZ.pow 2)).sub hV).congr fun a _ h => by ring
  have hβ : PAF S 2 (fun a h => Z a h / 2) :=
    (PAF.mul_left_const (1 / 2) (hZ.mono (by norm_num : 2 ≤ 3))).congr fun a _ h => by ring
  obtain ⟨cα, Cα, Kα, δα, hCα, hKα, hδα, hδα1, hcα, hrα⟩ := hα.trunc
  obtain ⟨cβ, Cβ, Kβ, δβ, hCβ, hKβ, hδβ, hδβ1, hcβ, hrβ⟩ := hβ.trunc
  set M := max Cα Cβ with hM
  have hM0 : 0 ≤ M := le_max_of_le_left hCα
  set S0 := max B0 0 with hS0
  have hS00 : 0 ≤ S0 := le_max_right _ _
  set K := max Kα Kβ with hK
  have hK0 : 0 ≤ K := le_max_of_le_left hKα
  obtain ⟨G, hG0, hG⟩ := exists_flow_sol M S0 hM0 hS00
  obtain ⟨C, hC0, hCb⟩ := flow_expansion_bound M S0 K G hM0 hS00 hK0 hG0
  set d0 : ℝ := if (0 : Fin 2) = c then 1 else 0 with hd0
  set d1 : ℝ := if (1 : Fin 2) = c then 1 else 0 with hd1
  have hd0b : |d0| ≤ 1 := by rw [hd0]; split_ifs <;> simp
  have hd1b : |d1| ≤ 1 := by rw [hd1]; split_ifs <;> simp
  have hex : ∀ a ∈ S, ∃ u0 u0' u1 u1' u2 u2' : ℝ → ℝ,
      FlowSol (cα 0 a) (cα 1 a) (cα 2 a) (cβ 0 a) (cβ 1 a) d0 d1 u0 u0' u1 u1' u2 u2' ∧
        ∀ s, |s| ≤ S0 → |u0 s| ≤ G ∧ |u0' s| ≤ G ∧ |u1 s| ≤ G ∧ |u1' s| ≤ G ∧ |u2 s| ≤ G ∧ |u2' s| ≤ G :=
    fun a ha => hG _ _ _ _ _ d0 d1
      ((hcα 0 a ha).trans (le_max_left _ _)) ((hcα 1 a ha).trans (le_max_left _ _))
      ((hcα 2 a ha).trans (le_max_left _ _)) ((hcβ 0 a ha).trans (le_max_right _ _))
      ((hcβ 1 a ha).trans (le_max_right _ _)) hd0b hd1b
  choose! u0 u0' u1 u1' u2 u2' hsol using hex
  have hs0S : ∀ a ∈ S, |s0 a| ≤ S0 := fun a ha => (hs0 a ha).trans (le_max_left _ _)
  -- the remainder estimate, for both rows
  have key : ∀ a ∈ S, ∀ h : ℝ, |h| < min δα δβ →
      |wFlow (Z a h) (V a h) h (s0 a) 0 c - (u0 a (s0 a) + h * u1 a (s0 a) + h ^ 2 * u2 a (s0 a))| ≤
        C * |h| ^ 3 ∧
      |wFlow (Z a h) (V a h) h (s0 a) 1 c - (u0' a (s0 a) + h * u1' a (s0 a) + h ^ 2 * u2' a (s0 a))| ≤
        C * |h| ^ 3 := by
    intro a ha h hh
    have hhα : |h| < δα := lt_of_lt_of_le hh (min_le_left _ _)
    have hhβ : |h| < δβ := lt_of_lt_of_le hh (min_le_right _ _)
    have h1 : |h| ≤ 1 := (hhα.trans_le hδα1).le
    obtain ⟨hsolF, hbd⟩ := hsol a ha
    have rα := hrα a ha h hhα
    have rβ := hrβ a ha h hhβ
    have eα : ∑ n ∈ range 3, cα n a * h ^ n = cα 0 a + cα 1 a * h + cα 2 a * h ^ 2 := by
      simp [Finset.sum_range_succ]
    have eβ : ∑ n ∈ range 2, cβ n a * h ^ n = cβ 0 a + cβ 1 a * h := by
      simp [Finset.sum_range_succ]
    rw [eα] at rα
    rw [eβ] at rβ
    have hq : qWeb (Z a h) (V a h) h = fun s => (cα 0 a + cα 1 a * h + cα 2 a * h ^ 2 +
        (Z a h ^ 2 / 4 - V a h - (cα 0 a + cα 1 a * h + cα 2 a * h ^ 2))) +
        h * s * (cβ 0 a + cβ 1 a * h + (Z a h / 2 - (cβ 0 a + cβ 1 a * h))) + h ^ 2 * s ^ 2 / 4 := by
      funext s; unfold qWeb; ring
    have hode := wFlow_forced (Z a h) (V a h) h c
    rw [hq] at hode
    have := hCb (cα 0 a) (cα 1 a) (cα 2 a) (cβ 0 a) (cβ 1 a) d0 d1
      (Z a h ^ 2 / 4 - V a h - (cα 0 a + cα 1 a * h + cα 2 a * h ^ 2))
      (Z a h / 2 - (cβ 0 a + cβ 1 a * h)) h (u0 a) (u0' a) (u1 a) (u1' a) (u2 a) (u2' a) _ _
      ((hcα 0 a ha).trans (le_max_left _ _)) ((hcα 1 a ha).trans (le_max_left _ _))
      ((hcα 2 a ha).trans (le_max_left _ _)) ((hcβ 0 a ha).trans (le_max_right _ _))
      ((hcβ 1 a ha).trans (le_max_right _ _)) h1
      (rα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (rβ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      hsolF hbd hode (by rw [wFlow_zero_entry]) (by rw [wFlow_zero_entry]) (s0 a) (hs0S a ha)
    exact this
  have hb0 : ∀ a ∈ S, |u0 a (s0 a)| ≤ G ∧ |u1 a (s0 a)| ≤ G ∧ |u2 a (s0 a)| ≤ G := fun a ha => by
    obtain ⟨-, hbd⟩ := hsol a ha
    obtain ⟨b0, -, b1, -, b2, -⟩ := hbd (s0 a) (hs0S a ha)
    exact ⟨b0, b1, b2⟩
  have hb1 : ∀ a ∈ S, |u0' a (s0 a)| ≤ G ∧ |u1' a (s0 a)| ≤ G ∧ |u2' a (s0 a)| ≤ G := fun a ha => by
    obtain ⟨-, hbd⟩ := hsol a ha
    obtain ⟨-, b0, -, b1, -, b2⟩ := hbd (s0 a) (hs0S a ha)
    exact ⟨b0, b1, b2⟩
  have r0 : PAF S 3 (fun a h => wFlow (Z a h) (V a h) h (s0 a) 0 c) :=
    PAF.of_three (fun a => u0 a (s0 a)) (fun a => u1 a (s0 a)) (fun a => u2 a (s0 a)) hb0 C
      (min δα δβ) (lt_min hδα hδβ) (fun a ha h hh => (key a ha h hh).1)
  have r1 : PAF S 3 (fun a h => wFlow (Z a h) (V a h) h (s0 a) 1 c) :=
    PAF.of_three (fun a => u0' a (s0 a)) (fun a => u1' a (s0 a)) (fun a => u2' a (s0 a)) hb1 C
      (min δα δβ) (lt_min hδα hδβ) (fun a ha h hh => (key a ha h hh).2)
  fin_cases i
  · exact r0
  · exact r1

/-- **The Weber flow to order three in `h`.**  If `Z, V, σ` have uniform order-3 expansions then so does every
entry of `wFlow (Z a h) (V a h) h (σ a h)`. -/
theorem weber_flow_paf {Z V σ : α → ℝ → ℝ} (hZ : PAF S 3 Z) (hV : PAF S 3 V) (hσ : PAF S 3 σ)
    (i c : Fin 2) : PAF S 3 (fun a h => wFlow (Z a h) (V a h) h (σ a h) i c) := by
  classical
  obtain ⟨BZ0, δZ, hδZ, hBZ0⟩ := hZ.bdd
  obtain ⟨BV0, δV, hδV, hBV0⟩ := hV.bdd
  obtain ⟨cσ, Cσ, Kσ, δσ, hCσ, hKσ, hδσ, hδσ1, hcσ, hrσ⟩ := hσ.trunc
  set BZ := max BZ0 0 with hBZ
  set BV := max BV0 0 with hBV
  set s0 : α → ℝ := fun a => cσ 0 a with hs0def
  have hs0 : ∀ a ∈ S, |s0 a| ≤ Cσ := fun a ha => hcσ 0 a ha
  obtain ⟨CT, hCT0, hT⟩ := weber_taylor_entries BZ BV Cσ (le_max_right _ _) (le_max_right _ _) hCσ
  set Cδ := 2 * Cσ + Kσ with hCδ
  have hCδ0 : 0 ≤ Cδ := by positivity
  -- `|σ - s₀| ≤ Cδ |h|`
  have hδb : ∀ a ∈ S, ∀ h : ℝ, |h| < δσ → |σ a h - s0 a| ≤ Cδ * |h| := by
    intro a ha h hh
    have h1 : |h| ≤ 1 := (hh.trans_le hδσ1).le
    have r := hrσ a ha h hh
    have e : ∑ n ∈ range 3, cσ n a * h ^ n = cσ 0 a + cσ 1 a * h + cσ 2 a * h ^ 2 := by
      simp [Finset.sum_range_succ]
    rw [e] at r
    have e2 : σ a h - s0 a = (σ a h - (cσ 0 a + cσ 1 a * h + cσ 2 a * h ^ 2)) + (cσ 1 a * h + cσ 2 a * h ^ 2) := by
      simp only [hs0def]; ring
    have p2 : |h| ^ 2 ≤ |h| := by nlinarith only [h1, abs_nonneg h]
    have p3 : |h| ^ 3 ≤ |h| := by
      have := pow_le_pow_of_le_one (abs_nonneg h) h1 (show 1 ≤ 3 by norm_num); simpa using this
    have t1 : |cσ 1 a * h| ≤ Cσ * |h| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcσ 1 a ha) (abs_nonneg _)
    have t2 : |cσ 2 a * h ^ 2| ≤ Cσ * |h| := by
      rw [abs_mul, abs_pow]
      calc |cσ 2 a| * |h| ^ 2 ≤ Cσ * |h| ^ 2 := mul_le_mul_of_nonneg_right (hcσ 2 a ha) (by positivity)
        _ ≤ Cσ * |h| := mul_le_mul_of_nonneg_left p2 hCσ
    have t3 : Kσ * |h| ^ 3 ≤ Kσ * |h| := mul_le_mul_of_nonneg_left p3 hKσ
    rw [e2]
    calc _ ≤ |σ a h - (cσ 0 a + cσ 1 a * h + cσ 2 a * h ^ 2)| + |cσ 1 a * h + cσ 2 a * h ^ 2| := abs_add_le _ _
      _ ≤ Kσ * |h| ^ 3 + (|cσ 1 a * h| + |cσ 2 a * h ^ 2|) := add_le_add r (abs_add_le _ _)
      _ ≤ Kσ * |h| + (Cσ * |h| + Cσ * |h|) := by linarith only [t1, t2, t3]
      _ = Cδ * |h| := by rw [hCδ]; ring
  set ρr := min (min (min δZ δV) δσ) (1 / (Cδ + 1)) with hρr
  have hρr0 : 0 < ρr := lt_min (lt_min (lt_min hδZ hδV) hδσ) (by positivity)
  have hρ1 : ρr ≤ 1 / (Cδ + 1) := min_le_right _ _
  -- fixed-time expansions and the auxiliary families
  have F0 := weber_fixed_paf hZ hV s0 hs0 0 c
  have F1 := weber_fixed_paf hZ hV s0 hs0 1 c
  have hδf : PAF S 3 (fun a h => σ a h - s0 a) := hσ.sub (PAF.of_bdd s0 hs0)
  have hZh : PAF S 3 (fun a h => Z a h + h * s0 a) := hZ.add ((PAF.hid 3).mul (PAF.of_bdd s0 hs0))
  have hq0 : PAF S 3 (fun a h => qWeb (Z a h) (V a h) h (s0 a)) :=
    ((PAF.mul_left_const (1 / 4) (hZh.pow 2)).sub hV).congr fun a _ h => by unfold qWeb; ring
  have hdq0 : PAF S 3 (fun a h => h * (Z a h + h * s0 a) / 2) :=
    (PAF.mul_left_const (1 / 2) ((PAF.hid 3).mul hZh)).congr fun a _ h => by ring
  -- the Taylor remainder, for all `|h| < ρr`
  have key : ∀ a ∈ S, ∀ h : ℝ, |h| < ρr →
      |wFlow (Z a h) (V a h) h (σ a h) 0 c - (wFlow (Z a h) (V a h) h (s0 a) 0 c +
          wFlow (Z a h) (V a h) h (s0 a) 1 c * (σ a h - s0 a) +
          qWeb (Z a h) (V a h) h (s0 a) * wFlow (Z a h) (V a h) h (s0 a) 0 c * (σ a h - s0 a) ^ 2 / 2)|
        ≤ CT * Cδ ^ 3 * |h| ^ 3 ∧
      |wFlow (Z a h) (V a h) h (σ a h) 1 c - (wFlow (Z a h) (V a h) h (s0 a) 1 c +
          qWeb (Z a h) (V a h) h (s0 a) * wFlow (Z a h) (V a h) h (s0 a) 0 c * (σ a h - s0 a) +
          (h * (Z a h + h * s0 a) / 2 * wFlow (Z a h) (V a h) h (s0 a) 0 c +
            qWeb (Z a h) (V a h) h (s0 a) * wFlow (Z a h) (V a h) h (s0 a) 1 c) * (σ a h - s0 a) ^ 2 / 2)|
        ≤ CT * Cδ ^ 3 * |h| ^ 3 := by
    intro a ha h hh
    have hhZ : |h| < δZ := lt_of_lt_of_le hh (le_trans (min_le_left _ _ |>.trans (min_le_left _ _) |>.trans (min_le_left _ _)) le_rfl)
    have hhV : |h| < δV := lt_of_lt_of_le hh (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hhσ : |h| < δσ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
    have hh1 : |h| ≤ 1 / (Cδ + 1) := (hh.trans_le hρ1).le
    have hh1' : |h| ≤ 1 := hh1.trans (by rw [div_le_one (by positivity)]; linarith)
    have hd := hδb a ha h hhσ
    have hd1 : |σ a h - s0 a| ≤ 1 := by
      refine hd.trans ?_
      calc Cδ * |h| ≤ Cδ * (1 / (Cδ + 1)) := mul_le_mul_of_nonneg_left hh1 hCδ0
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have tz : |Z a h| ≤ BZ := (hBZ0 a ha h hhZ).trans (le_max_left _ _)
    have tv : |V a h| ≤ BV := (hBV0 a ha h hhV).trans (le_max_left _ _)
    obtain ⟨T0, T1⟩ := hT (Z a h) (V a h) h (s0 a) (σ a h - s0 a) c tz tv hh1' (hs0 a ha) hd1
    have e : s0 a + (σ a h - s0 a) = σ a h := by ring
    rw [e] at T0 T1
    have hd3 : |σ a h - s0 a| ^ 3 ≤ (Cδ * |h|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hd 3
    have e3 : CT * (Cδ * |h|) ^ 3 = CT * Cδ ^ 3 * |h| ^ 3 := by ring
    constructor
    · exact T0.trans (by rw [← e3]; exact mul_le_mul_of_nonneg_left hd3 hCT0)
    · exact T1.trans (by rw [← e3]; exact mul_le_mul_of_nonneg_left hd3 hCT0)
  have hPE0 : PAF S 3 (fun a h => wFlow (Z a h) (V a h) h (s0 a) 0 c +
      wFlow (Z a h) (V a h) h (s0 a) 1 c * (σ a h - s0 a) +
      qWeb (Z a h) (V a h) h (s0 a) * wFlow (Z a h) (V a h) h (s0 a) 0 c * (σ a h - s0 a) ^ 2 / 2) :=
    (F0.add (F1.mul hδf)).add (PAF.mul_left_const (1 / 2) ((hq0.mul F0).mul (hδf.pow 2)) |>.congr
      fun a _ h => by ring)
  have hPE1 : PAF S 3 (fun a h => wFlow (Z a h) (V a h) h (s0 a) 1 c +
      qWeb (Z a h) (V a h) h (s0 a) * wFlow (Z a h) (V a h) h (s0 a) 0 c * (σ a h - s0 a) +
      (h * (Z a h + h * s0 a) / 2 * wFlow (Z a h) (V a h) h (s0 a) 0 c +
        qWeb (Z a h) (V a h) h (s0 a) * wFlow (Z a h) (V a h) h (s0 a) 1 c) * (σ a h - s0 a) ^ 2 / 2) :=
    (F1.add ((hq0.mul F0).mul hδf)).add (PAF.mul_left_const (1 / 2) (((hdq0.mul F0).add (hq0.mul F1)).mul
      (hδf.pow 2)) |>.congr fun a _ h => by ring)
  fin_cases i
  · exact PAF.of_remainder hPE0 (CT * Cδ ^ 3) ρr hρr0 fun a ha h hh => (key a ha h hh).1
  · exact PAF.of_remainder hPE1 (CT * Cδ ^ 3) ρr hρr0 fun a ha h hh => (key a ha h hh).2

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_flow_paf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.weber_flow_paf

end FormalResearch.JacobiEigenvectors.Charts
