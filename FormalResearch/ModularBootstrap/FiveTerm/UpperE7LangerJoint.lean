module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKBound

/-!
# FIVE-U package E7, part 86: joint smoothness of the Langer kernel `𝒦(x, y)` on `(0, ∞)²`

`langerD_eq_integral`: `D(x, y) = ∫_0^1 τ'(x + t (y - x)) dt` on `(0, ∞)²` (Hadamard), hence (`ContDiffOn.parametric_integral`)
`contDiffOn_langerD_joint`, and `contDiffOn_langerK_joint`: `(x, y) ↦ 𝒦(x, y)` is `C^m` on `(0, ∞)²` for every `m`.  This is the joint regularity
needed to differentiate `F_K(x) = L(𝒦(x, ·))` in `x` (item (C)); before, only smoothness in `y` for fixed `x` was available.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb

lemma segment_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < x + t * (y - x) := by
  rcases le_total t (1 / 2) with h | h
  · nlinarith [ht.1, mul_nonneg ht.1 hy.le, mul_nonneg (sub_nonneg.2 ht.2) hx.le]
  · nlinarith [ht.2, mul_nonneg ht.1 hy.le, mul_nonneg (sub_nonneg.2 ht.2) hx.le]

/-- Hadamard form of the divided difference. -/
lemma langerD_eq_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    langerD x y = ∫ t in (0 : ℝ)..1, deriv langerTau (x + t * (y - x)) := by
  by_cases hxy : y = x
  · subst hxy
    rw [langerD_diag]; simp
  · have hne : y - x ≠ 0 := sub_ne_zero.2 hxy
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => langerTau (x + t * (y - x)))
        (deriv langerTau (x + t * (y - x)) * (y - x)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).mul_const (y - x)).const_add x
      exact (hasDerivAt_langerTau_pos (segment_pos hx hy ht)).comp t h1
    have hcont : ContinuousOn (fun t : ℝ => deriv langerTau (x + t * (y - x)) * (y - x)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have h1 : ContinuousAt (fun t : ℝ => x + t * (y - x)) t := by fun_prop
      have h2 : ContinuousAt (deriv langerTau) (x + t * (y - x)) :=
        ((contDiffOn_langerTau 2).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt
          (Ioi_mem_nhds (segment_pos hx hy ht))
      exact ((h2.comp_of_eq h1 rfl).mul continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    rw [langerD_of_ne hxy]
    field_simp
    rw [← neg_sub (langerTau y) (langerTau x)] at *
    have : (∫ t in (0 : ℝ)..1, deriv langerTau (x + t * (y - x))) * (y - x) = langerTau y - langerTau x := hftc
    nlinarith [this]

lemma contDiffOn_langerD_joint (m : ℕ) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ => langerD p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hdt : ContDiffOn ℝ m (deriv langerTau) (Ioi 0) :=
    (contDiffOn_langerTau (m + 1)).deriv_of_isOpen isOpen_Ioi (by norm_cast)
  have hf : ContDiffOn ℝ (m : ℕ∞) (Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) => deriv langerTau (p.1 + t * (p.2 - p.1))))
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ Icc (0 : ℝ) 1) := by
    refine hdt.comp (f := fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1)) ?_ ?_
    · exact (by fun_prop : ContDiff ℝ m (fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1))).contDiffOn
    · intro q hq
      exact segment_pos hq.1.1 hq.1.2 hq.2
  have hI := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume)
    (f := fun (p : ℝ × ℝ) (t : ℝ) => deriv langerTau (p.1 + t * (p.2 - p.1)))
    (u := Ioi 0 ×ˢ Ioi 0) (isOpen_Ioi.prod isOpen_Ioi) (k := Icc (0 : ℝ) 1) isCompact_Icc
    (n := (m : ℕ∞)) (s₀ := Ioc (0 : ℝ) 1) Ioc_subset_Icc_self hf (by simp)
  refine hI.congr (fun p hp => ?_)
  rw [langerD_eq_integral hp.1 hp.2, intervalIntegral.integral_of_le zero_le_one]

lemma contDiffOn_langerK_joint (m : ℕ) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ => langerK p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hD := contDiffOn_langerD_joint m
  have hT : ContDiffOn ℝ m (fun p : ℝ × ℝ => langerT (p.1 - p.2)) (Ioi 0 ×ˢ Ioi 0) :=
    ((contDiff_langerT m).comp (by fun_prop : ContDiff ℝ m (fun p : ℝ × ℝ => p.1 - p.2))).contDiffOn
  have hQ : ContDiffOn ℝ m (fun p : ℝ × ℝ => langerQ2 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
    refine (hT.div hD (fun p hp => (langerD_pos hp.1 hp.2).ne'))
  have hH : ContDiffOn ℝ m (fun p : ℝ × ℝ => Real.tanh (π * (p.1 + p.2) / 2)) (Ioi 0 ×ˢ Ioi 0) := by
    have h1 : ContDiff ℝ m (fun p : ℝ × ℝ => π * (p.1 + p.2) / 2) := by fun_prop
    have := (contDiff_tanhHalf (n := m)).comp (by fun_prop : ContDiff ℝ m (fun p : ℝ × ℝ => p.1 + p.2))
    exact this.contDiffOn
  unfold langerK
  refine (hQ.log (fun p hp => (langerQ2_pos hp.1 hp.2).ne')).add (hH.log (fun p hp => ?_))
  have : 0 < π * (p.1 + p.2) / 2 := by
    have := Real.pi_pos; have := hp.1; have := hp.2; simp only [mem_Ioi] at *; positivity
  exact (tanh_pos_of_pos this).ne'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.contDiffOn_langerK_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_langerK_joint

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
