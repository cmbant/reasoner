module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ShiftLog
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HHole

/-!
# FIVE-U package E6, S5 (abstract form): two site curves against the real-axis comb potential

For two increasing continuous curves `p, q` (`χ̃`, `χ^sh`) and `x ≥ ξ_*`, `f = realLogT x = log|x - ·| + hfun x`:
`|∫_{a₀}^{a₁} (f(p_a) - f(q_a)) da| ≤ (log-shift bound of `log_shift`) + (π + 1/ξ_*) ∫|p - q|`
(`s5_abstract`).  The smooth part `hfun` is replaced by its Lipschitz extension `G` (they agree off `{p_a = x}`, a null
set by strict monotonicity); the logarithmic part is `log_shift`.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

lemma ae_ne_of_strictMono {p : ℝ → ℝ} {a0 a1 : ℝ} (x : ℝ) (hpm : StrictMonoOn p (Icc a0 a1)) :
    ∀ᵐ a ∂(volume.restrict (Icc a0 a1)), p a ≠ x := by
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  have hnull : volume {t : ℝ | t ∈ Icc a0 a1 ∧ p t = x} = 0 := by
    refine Set.Subsingleton.measure_zero ?_ _
    intro t1 h1 t2 h2
    exact hpm.injOn h1.1 h2.1 (h1.2.trans h2.2.symm)
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro t ht
  simp only [mem_ofPred_eq, not_imp, not_not] at ht
  exact ht

/-- **S5, abstract form.**  Hypotheses of `log_shift` for `P = p - x`, `Q = q - x`, plus continuity, strict monotonicity
and `p, q ≥ 0` on `[a₀, a₁]`, integrability of the two potentials and `∫|p - q| ≤ D`. -/
theorem s5_abstract {p q m : ℝ → ℝ} {x ã ã' a0 a1 ρ0 κ e m0 r1 r2 D : ℝ} (hx : xiStar ≤ x)
    (hκ : 0 < κ) (he : 0 < e) (he4 : e ≤ 1 / 4) (hm0 : 0 < m0) (hr1 : 2 * e = κ * r1) (hr2 : 3 * e = κ * r2)
    (hr2ρ : r2 ≤ ρ0) (hr21 : r2 ≤ 1) (hab : a0 ≤ a1)
    (hm : ∀ a ∈ Icc a0 a1, m0 ≤ m a ∧ m a ≤ 1)
    (hp : ∀ a ∈ Icc a0 a1, κ * m a * min |a - ã| ρ0 ≤ |p a - x|)
    (hq : ∀ a ∈ Icc a0 a1, κ * m a * min |a - ã'| ρ0 ≤ |q a - x|)
    (hroot : ã ∈ Icc a0 a1 → p ã = x) (hroot' : ã' ∈ Icc a0 a1 → q ã' = x)
    (hpq : ∀ a ∈ Icc a0 a1, |p a - q a| ≤ e * m a)
    (hpm : StrictMonoOn p (Icc a0 a1)) (hqm : StrictMonoOn q (Icc a0 a1))
    (hpc : ContinuousOn p (Icc a0 a1)) (hqc : ContinuousOn q (Icc a0 a1))
    (hp0 : ∀ a ∈ Icc a0 a1, 0 ≤ p a) (hq0 : ∀ a ∈ Icc a0 a1, 0 ≤ q a)
    (hFp : IntervalIntegrable (fun a => realLogT x (p a)) volume a0 a1)
    (hFq : IntervalIntegrable (fun a => realLogT x (q a)) volume a0 a1)
    (hDi : IntervalIntegrable (fun a => |p a - q a|) volume a0 a1) (hD : ∫ a in a0..a1, |p a - q a| ≤ D) :
    |∫ a in a0..a1, (realLogT x (p a) - realLogT x (q a))| ≤
      4 * r1 * Real.log (1 + (a1 - a0) / r1) + 2 * r1 * (a1 - a0) / ρ0 +
      2 * r1 * (|Real.log (κ * m0)| + 1 + |Real.log r1|) + 2 * r2 * (|Real.log (κ * m0)| + 1 + |Real.log r2|) +
      (π + xiStar⁻¹) * D := by
  obtain ⟨G, hGl, hGe⟩ := hfun_ext hx
  have hL0 : 0 ≤ π + xiStar⁻¹ := by have := xiStar_pos; positivity
  have hGc : Continuous G := lipG_continuous hL0 hGl
  have hGp : IntervalIntegrable (fun a => G (p a)) volume a0 a1 :=
    (hGc.comp_continuousOn hpc).intervalIntegrable_of_Icc hab
  have hGq : IntervalIntegrable (fun a => G (q a)) volume a0 a1 :=
    (hGc.comp_continuousOn hqc).intervalIntegrable_of_Icc hab
  have haeP := ae_ne_of_strictMono x hpm
  have haeQ := ae_ne_of_strictMono x hqm
  have hae : ∀ᵐ a ∂(volume.restrict (Icc a0 a1)), p a ≠ x ∧ q a ≠ x := by
    filter_upwards [haeP, haeQ] with a h1 h2 using ⟨h1, h2⟩
  have hae' : ∀ᵐ a ∂(volume.restrict (Icc a0 a1)), a ∈ Icc a0 a1 :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (fun a ha => ha))
  -- the decomposition, a.e.
  have hdec : ∀ᵐ a ∂(volume.restrict (Icc a0 a1)),
      realLogT x (p a) - realLogT x (q a) =
        (Real.log (|p a - x|) - Real.log (|q a - x|)) + (G (p a) - G (q a)) := by
    filter_upwards [hae, hae'] with a h ha
    have e1 : realLogT x (p a) = Real.log (|p a - x|) + G (p a) := by
      rw [hGe _ (hp0 a ha) h.1]; unfold hfun; rw [abs_sub_comm]; ring
    have e2 : realLogT x (q a) = Real.log (|q a - x|) + G (q a) := by
      rw [hGe _ (hq0 a ha) h.2]; unfold hfun; rw [abs_sub_comm]; ring
    rw [e1, e2]; ring
  have hdecI : ∀ᵐ a ∂(volume.restrict (Ι a0 a1)),
      realLogT x (p a) - realLogT x (q a) =
        (Real.log (|p a - x|) - Real.log (|q a - x|)) + (G (p a) - G (q a)) := by
    rw [uIoc_of_le hab]
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdec
  have hlI : IntervalIntegrable (fun a => Real.log (|p a - x|) - Real.log (|q a - x|)) volume a0 a1 := by
    have := ((hFp.sub hFq).sub (hGp.sub hGq))
    refine this.congr_ae ?_
    filter_upwards [hdecI] with a h
    linarith [h]
  have hlabs := hlI.abs
  have hL := log_shift (p := p) (q := q) (m := m) hκ he he4 hm0 hr1 hr2 hr2ρ hr21 hab hm hp hq hroot hroot' hpq hlabs
  -- integral bound
  have h1 : ∫ a in a0..a1, (realLogT x (p a) - realLogT x (q a)) =
      ∫ a in a0..a1, ((Real.log (|p a - x|) - Real.log (|q a - x|)) + (G (p a) - G (q a))) :=
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hdecI)
  have hGd : ∀ a ∈ Icc a0 a1, |G (p a) - G (q a)| ≤ (π + xiStar⁻¹) * |p a - q a| := fun a _ => hGl _ _
  have h2 : |∫ a in a0..a1, ((Real.log (|p a - x|) - Real.log (|q a - x|)) + (G (p a) - G (q a)))| ≤
      ∫ a in a0..a1, (|Real.log (|p a - x|) - Real.log (|q a - x|)| + (π + xiStar⁻¹) * |p a - q a|) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine intervalIntegral.integral_mono_on hab ?_ (hlabs.add (hDi.const_mul _)) (fun a ha => ?_)
    · exact (hlI.add (hGp.sub hGq)).abs
    · exact (abs_add_le _ _).trans (add_le_add le_rfl (hGd a ha))
  rw [h1]
  refine h2.trans ?_
  rw [intervalIntegral.integral_add hlabs (hDi.const_mul _), intervalIntegral.integral_const_mul]
  have := mul_le_mul_of_nonneg_left hD hL0
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.s5_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s5_abstract

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
