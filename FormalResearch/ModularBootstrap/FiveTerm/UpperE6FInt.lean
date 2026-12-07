module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HHole
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Quant

/-!
# FIVE-U package E6, step S8 (D5): integrability of `F = realLogT x ∘ χ̃` on `[k₀ - 1/2, ∞)`

`realLogT_continuousAt`: `y ↦ realLogT x y` is continuous at `y ≥ 0`, `y ≠ x` (`x > 0`).
`integrableOn_F`: for a taper `s` with `ScaleHyp`, `s > 0` on `[1, ∞)`, `s p < x < s q`, the interval integrability of `F` on the
hole `[p, q]` and the integrability of `F` on a tail `(b, ∞)`, `F` is integrable on `[a₀, ∞)` (continuous on the compact pieces).
`F_tail_integrable`: the tail hypothesis for `χ̃` (`χ̃ = χ^sh` beyond `2N`, `thetaPot_split`).  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign

lemma tanh_ne_zero_of_ne {t : ℝ} (ht : t ≠ 0) : Real.tanh t ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_ne_zero (fun h => ht (Real.sinh_eq_zero.mp h)) (Real.cosh_pos t).ne'

lemma continuous_tanh' : Continuous Real.tanh := by
  have : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')

lemma realLogT_continuousAt {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hxy : y ≠ x) :
    ContinuousAt (realLogT x) y := by
  have hform : realLogT x = fun y => Real.log |Real.tanh (π * (x - y) / 2) * Real.tanh (π * (x + y) / 2)| :=
    funext fun y => realLogT_eq x y
  rw [hform]
  have h1 : Real.tanh (π * (x - y) / 2) ≠ 0 := by
    refine tanh_ne_zero_of_ne ?_
    have : x - y ≠ 0 := sub_ne_zero.mpr hxy.symm
    have := Real.pi_pos
    positivity
  have h2 : Real.tanh (π * (x + y) / 2) ≠ 0 := by
    refine tanh_ne_zero_of_ne ?_
    have := Real.pi_pos
    positivity
  refine ContinuousAt.log ?_ (by simpa using mul_ne_zero h1 h2)
  refine ContinuousAt.abs (ContinuousAt.mul ?_ ?_)
  · exact (continuous_tanh'.comp (by fun_prop)).continuousAt
  · exact (continuous_tanh'.comp (by fun_prop)).continuousAt

theorem integrableOn_F {s s1 s2 s3 : ℝ → ℝ} {C0 : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hs0 : ∀ a, 1 ≤ a → 0 < s a)
    {x : ℝ} (hx : 0 < x) {a0 p q b : ℝ} (ha0 : 1 ≤ a0) (hap : a0 ≤ p) (hpq : p ≤ q)
    (hxp : s p < x) (hxq : x < s q)
    (hhole : IntervalIntegrable (fun t => realLogT x (s t)) MeasureTheory.volume p q)
    (htail : IntegrableOn (fun t => realLogT x (s t)) (Ioi b)) :
    IntegrableOn (fun t => realLogT x (s t)) (Ici a0) := by
  have hmono := s_strictMono hs
  have hcont := s_contOn hs
  have hF : ∀ t, 1 ≤ t → s t ≠ x → ContinuousAt (fun t => realLogT x (s t)) t := by
    intro t ht hne
    have hd : ContinuousAt s t := (hs.d0 t ht).continuousAt
    exact (realLogT_continuousAt hx (hs0 t ht).le hne).comp hd
  -- left piece
  have hL : IntegrableOn (fun t => realLogT x (s t)) (Icc a0 p) := by
    refine ContinuousOn.integrableOn_Icc (fun t ht => ?_)
    refine (hF t (le_trans ha0 ht.1) ?_).continuousWithinAt
    have : s t ≤ s p := hmono.monotoneOn (mem_Ici.mpr (le_trans ha0 ht.1)) (mem_Ici.mpr (le_trans ha0 hap)) ht.2
    exact ne_of_lt (lt_of_le_of_lt this hxp)
  have hH : IntegrableOn (fun t => realLogT x (s t)) (Icc p q) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mp hhole
  have hR1 : IntegrableOn (fun t => realLogT x (s t)) (Icc q b) := by
    refine ContinuousOn.integrableOn_Icc (fun t ht => ?_)
    have hq1 : 1 ≤ q := le_trans ha0 (hap.trans hpq)
    refine (hF t (le_trans hq1 ht.1) ?_).continuousWithinAt
    have : s q ≤ s t := hmono.monotoneOn (mem_Ici.mpr hq1) (mem_Ici.mpr (le_trans hq1 ht.1)) ht.1
    exact ne_of_gt (lt_of_lt_of_le hxq this)
  have hU := ((hL.union hH).union hR1).union htail
  refine hU.mono_set ?_
  intro t ht
  rcases le_or_gt t p with h1 | h1
  · exact Or.inl (Or.inl (Or.inl ⟨ht, h1⟩))
  rcases le_or_gt t q with h2 | h2
  · exact Or.inl (Or.inl (Or.inr ⟨h1.le, h2⟩))
  rcases le_or_gt t b with h3 | h3
  · exact Or.inl (Or.inr ⟨h2.le, h3⟩)
  · exact Or.inr h3

/-- Tail integrability of `realLogT x ∘ chiTildeOf D` beyond `2 N_split`. -/
theorem F_tail_integrableOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, ∀ b : ℝ,
    (Nsplit P c : ℝ) * 2 ≤ b → 1 ≤ b →
    IntegrableOn (fun t => realLogT x (UpperE1.chiTildeOf D P c t)) (Ioi b) := by
  obtain ⟨c1, hc1, h⟩ := thetaPotOf_split D.toOuterStripDatum P
  refine ⟨c1, hc1, fun c hc x b hb hb1 => ?_⟩
  have hi := (h c hc x).1
  have hsub : Ioi b ⊆ Ioi 1 := Ioi_subset_Ioi hb1
  refine (hi.mono_set hsub).congr_fun (fun t ht => ?_) measurableSet_Ioi
  have : (Nsplit P c : ℝ) * 2 < t := lt_of_le_of_lt hb ht
  show realLogT x (UpperE1.chiShOf D.toOuterStripDatum P c t) = realLogT x (UpperE1.chiTildeOf D P c t)
  unfold UpperE1.chiTildeOf
  rw [ite_eq_right (not_le.mpr (by linarith))]

theorem F_tail_integrable (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, ∀ b : ℝ,
    (Nsplit P c : ℝ) * 2 ≤ b → 1 ≤ b →
    IntegrableOn (fun t => realLogT x (chiTilde P c t)) (Ioi b) := by
  obtain ⟨c1, hc1, h⟩ := F_tail_integrableOf OuterStrip.virasoroOuterTipDatum P
  refine ⟨c1, hc1, fun c hc x b hb hb1 => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using h c hc x b hb hb1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.integrableOn_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_F

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.F_tail_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_tail_integrable

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
