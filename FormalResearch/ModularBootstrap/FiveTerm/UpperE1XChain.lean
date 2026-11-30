module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1QHalf

/-!
# FIVE-U package E1, the derivative chain of the quantile curve `a ↦ χ^sh_a` (Lemma C11 (1), taper derivative clauses)

For `c` large and `a > 3/4`: `χ^sh` is continuous at `a` (`chiSh_continuousAt`, from the first-crossing property and
`M_c' > 0` at the quantile) and has the derivative chain
`X' = 1/M_c'`, `X'' = -M_c'' X'^3`, `X''' = -(M_c''' X'^4 + 3 M_c'' X'^2 X'')` evaluated at `x = χ^sh_a`
(`chiSh_jet`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The derivative chain of `χ^sh` (`X`): first, second and third derivatives in `a`. -/
noncomputable def xj1 (P : CutoffParams) (c a : ℝ) : ℝ := (deriv (Mc P c) (chiSh P c a))⁻¹
noncomputable def xj2 (P : CutoffParams) (c a : ℝ) : ℝ :=
  -(deriv (deriv (Mc P c)) (chiSh P c a) * xj1 P c a ^ 3)
noncomputable def xj3 (P : CutoffParams) (c a : ℝ) : ℝ :=
  -(deriv (deriv (deriv (Mc P c))) (chiSh P c a) * xj1 P c a ^ 4 +
    3 * deriv (deriv (Mc P c)) (chiSh P c a) * xj1 P c a ^ 2 * xj2 P c a)

lemma chiSh_continuousAt (P : CutoffParams) {c a0 : ℝ} (hc : 0 < c) (ha0 : 3 / 4 < a0)
    (hM1 : 0 < deriv (Mc P c) (chiSh P c a0)) : ContinuousAt (chiSh P c) a0 := by
  obtain ⟨hlt, hM, hbef⟩ := chiSh_spec_half P (a := a0) hc (by linarith)
  set x0 := chiSh P c a0 with hx0
  have hbdd : ∀ a : ℝ, BddBelow {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ Mc P c x} := fun a => ⟨xiStar, fun x hx => hx.1⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- upper side: `M_c` strictly increases just to the right of `x0`
  have hd1 : ContinuousAt (deriv (Mc P c)) x0 := (hasDerivAt_deriv_Mc P c hlt).continuousAt
  have hev : ∀ᶠ y in 𝓝 x0, 0 < deriv (Mc P c) y := hd1.eventually (lt_mem_nhds hM1)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set η : ℝ := min (ε / 2) (ρ / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηρ : η ≤ ρ / 2 := min_le_right _ _
  have hsm : StrictMonoOn (Mc P c) (Icc x0 (x0 + η)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact (continuousOn_Mc P c).mono (fun y hy => le_trans hlt.le hy.1)
    · intro y hy
      rw [interior_Icc] at hy
      refine hball ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
  have hup : Mc P c x0 < Mc P c (x0 + η) :=
    hsm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  set δ1 : ℝ := Mc P c (x0 + η) - (a0 - 1 / 4) with hδ1
  have hδ10 : 0 < δ1 := by rw [hδ1]; linarith
  -- lower side: compactness on `[ξ_*, x0 - η2]`
  set η2 : ℝ := min (ε / 2) ((x0 - xiStar) / 2) with hη2
  have hη20 : 0 < η2 := lt_min (by linarith) (by linarith)
  have hη2ε : η2 ≤ ε / 2 := min_le_left _ _
  have hη2r : η2 ≤ (x0 - xiStar) / 2 := min_le_right _ _
  have hKc : IsCompact (Icc xiStar (x0 - η2)) := isCompact_Icc
  have hKne : (Icc xiStar (x0 - η2)).Nonempty := ⟨xiStar, le_rfl, by linarith⟩
  obtain ⟨x1, hx1, hmax⟩ := hKc.exists_isMaxOn hKne
    ((continuousOn_Mc P c).mono (fun y hy => hy.1))
  have hx1lt : x1 < x0 := by linarith [hx1.2]
  have hMx1 : Mc P c x1 < a0 - 1 / 4 := hbef x1 hx1.1 hx1lt
  set δ2 : ℝ := a0 - 1 / 4 - Mc P c x1 with hδ2
  have hδ20 : 0 < δ2 := by rw [hδ2]; linarith
  refine ⟨min (min δ1 δ2) (a0 - 3 / 4), lt_min (lt_min hδ10 hδ20) (by linarith), fun a ha => ?_⟩
  rw [Real.dist_eq] at ha
  have hlo := (abs_lt.mp ha).1
  have hhi := (abs_lt.mp ha).2
  have hm1 : min (min δ1 δ2) (a0 - 3 / 4) ≤ min δ1 δ2 := min_le_left _ _
  have hm2 : min (min δ1 δ2) (a0 - 3 / 4) ≤ a0 - 3 / 4 := min_le_right _ _
  have hm3 : min δ1 δ2 ≤ δ1 := min_le_left _ _
  have hm4 : min δ1 δ2 ≤ δ2 := min_le_right _ _
  have ha34 : 3 / 4 < a := by linarith
  obtain ⟨hlta, hMa, -⟩ := chiSh_spec_half P (a := a) hc (by linarith)
  have hX_le : chiSh P c a ≤ x0 + η := by
    refine csInf_le (hbdd a) ⟨by linarith, ?_⟩
    linarith
  have hX_ge : x0 - η2 < chiSh P c a := by
    by_contra hcon
    push Not at hcon
    have hmem : chiSh P c a ∈ Icc xiStar (x0 - η2) := ⟨hlta.le, hcon⟩
    have := hmax hmem
    simp only [mem_setOf_eq] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma chiSh_jet (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 3 / 4 < a →
    HasDerivAt (chiSh P c) (xj1 P c a) a ∧ HasDerivAt (xj1 P c) (xj2 P c a) a ∧
      HasDerivAt (xj2 P c) (xj3 P c a) a := by
  obtain ⟨c1, hc1, hq⟩ := Mc_pos_quantile P
  obtain ⟨C3, hC3, h3⟩ := dphi_third
  refine ⟨max c1 ((16 * P.Kδ) ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc a ha => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hK := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 : 0 ≤ delta P c := (delta_pos P hc1').le
  have hδ1 : delta P c ≤ 1 := (delta_lt_quarter P hcK).le.trans (by norm_num)
  obtain ⟨hlt, hM, -, hM1⟩ := hq c hcc1 a ha.le
  set x := chiSh P c a with hx
  have hcont := chiSh_continuousAt P hc0 ha hM1
  have hne : deriv (Mc P c) x ≠ 0 := hM1.ne'
  -- first derivative
  have hf : HasDerivAt (fun y => Mc P c y + 1 / 4) (deriv (Mc P c) x) x :=
    (hasDerivAt_Mc P c hlt).add_const (1 / 4) |>.congr_deriv (deriv_Mc P c hlt).symm
  have hinv : ∀ᶠ y in 𝓝 a, (fun z => Mc P c z + 1 / 4) (chiSh P c y) = y := by
    filter_upwards [Ioi_mem_nhds ha] with y hy
    obtain ⟨-, hMy, -⟩ := chiSh_spec_half P (a := y) hc0 (by have : (3 / 4 : ℝ) < y := hy; linarith)
    show Mc P c (chiSh P c y) + 1 / 4 = y
    rw [hMy]; ring
  have h1 : HasDerivAt (chiSh P c) (xj1 P c a) a := by
    have := HasDerivAt.of_local_left_inverse hcont hf hne hinv
    exact this
  refine ⟨h1, ?_, ?_⟩
  · -- second derivative
    have hD2 : HasDerivAt (deriv (Mc P c)) (deriv (deriv (Mc P c)) x) x :=
      (hasDerivAt_deriv_Mc P c hlt).congr_deriv (deriv_deriv_Mc P c hlt).symm
    have hcomp := hD2.comp a h1
    have hinv' := hcomp.inv hne
    refine hinv'.congr_deriv ?_
    simp only [Function.comp_apply]
    unfold xj2 xj1
    rw [← hx]
    field_simp
  · -- third derivative
    have hD2 : HasDerivAt (deriv (Mc P c)) (deriv (deriv (Mc P c)) x) x :=
      (hasDerivAt_deriv_Mc P c hlt).congr_deriv (deriv_deriv_Mc P c hlt).symm
    have hdiff := (h3 (delta P c) hδ0 hδ1 x hlt).1
    have hD3 := hasDerivAt_deriv_deriv_Mc P (c := c) (δ := delta P c) rfl hlt hdiff
    have hD3' : HasDerivAt (deriv (deriv (Mc P c))) (deriv (deriv (deriv (Mc P c))) x) x := by
      rw [hD3.deriv]; exact hD3
    have hc3 := hD3'.comp a h1
    have h2 : HasDerivAt (xj1 P c) (xj2 P c a) a := by
      have hcomp := hD2.comp a h1
      have hinv' := hcomp.inv hne
      refine hinv'.congr_deriv ?_
      simp only [Function.comp_apply]
      unfold xj2 xj1
      rw [← hx]
      field_simp
    have hp := h2.pow 3
    have hprod := hc3.mul hp
    have hneg := hprod.neg
    refine (show HasDerivAt (xj2 P c) _ a from hneg).congr_deriv ?_
    simp only [Function.comp_apply, Pi.pow_apply]
    unfold xj3
    rw [← hx]
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chiSh_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiSh_jet

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
