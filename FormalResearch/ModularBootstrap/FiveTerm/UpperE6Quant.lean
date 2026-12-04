module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Pot
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip

/-!
# FIVE-U package E6, step S6 (continued): the potential `Θ` in quantile coordinates

For `x ≥ ξ_*` the real-axis potential `Θ(x) = ∫_{ξ_*}^∞ 2 M_c'(y) log |T_y(x)| dy` splits at the first quantile `χ^sh_1`
into the tip piece `∫_{ξ_*}^{χ^sh_1} 2 M_c' log |T_y(x)| dy` and the quantile integral `2 ∫_1^∞ log |T_{χ^sh_a}(x)| da`
(change of variables `y = χ^sh_a`, `M_c(χ^sh_a) = a - 1/4`; `thetaPot_split`).  This is the real-axis form of
`UpperE2Tip.integral_F_eq`; the integral `2 ∫_1^∞` is then compared with the sum over the comb sites by the
Euler-Maclaurin steps S3-S5.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `y ↦ 2 M_c^{(D)}'(y) log |T_y(x)|` is integrable on `(ξ_*, ∞)`. -/
lemma integrableOn_two_deriv_McOf_realLogT (D : OuterStripDatum) (P : CutoffParams) (c : ℝ)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4) (x : ℝ) :
    IntegrableOn (fun y : ℝ => 2 * deriv (McOf D P c) y * realLogT x y) (Ioi xiStar) := by
  have h1 : IntegrableOn (fun y : ℝ => rhoU y * realLogT x y) (Ioi xiStar) :=
    integrableOn_rieszU (b := (x : ℂ)) (by simp)
  have h2 := integrableOn_dphiOf_realLogT D hδ0 hδ1 x
  have h3 : IntegrableOn (fun y : ℝ => c * (rhoU y * realLogT x y) +
      (1 / π) * (deriv (D.dphi (delta P c)) y * realLogT x y)) (Ioi xiStar) :=
    (h1.const_mul c).add (h2.const_mul (1 / π))
  refine h3.congr_fun (fun y (hy : y ∈ Ioi xiStar) => ?_) measurableSet_Ioi
  have hy' : xiStar < y := hy
  rw [two_deriv_McOf D P c hy']
  have := Real.pi_pos
  field_simp

/-- `y ↦ 2 M_c'(y) log |T_y(x)|` is integrable on `(ξ_*, ∞)`. -/
lemma integrableOn_two_deriv_Mc_realLogT (P : CutoffParams) (c : ℝ) (hδ0 : 0 < delta P c)
    (hδ1 : delta P c < 1 / 4) (x : ℝ) :
    IntegrableOn (fun y : ℝ => 2 * deriv (Mc P c) y * realLogT x y) (Ioi xiStar) :=
  integrableOn_two_deriv_McOf_realLogT virasoroOuterStripDatum P c hδ0 hδ1 x

/-- **Change of variables** `y = χ^sh_a^{(D)}` over any `D : OuterStripDatum`. -/
theorem integral_realLogT_eqOf (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ,
      IntegrableOn (fun a : ℝ => 2 * realLogT x (chiShOf D P c a)) (Ioi 1) ∧
        ∫ a in Ioi 1, 2 * realLogT x (chiShOf D P c a) =
          ∫ y in Ioi (chiShOf D P c 1), 2 * deriv (McOf D P c) y * realLogT x y := by
  obtain ⟨c1, hc1, hcal⟩ := chiShOf_calculus D P
  have hKd := P.Kδ_pos
  refine ⟨max c1 ((16 * P.Kδ) ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc x => ?_⟩
  have hcc : c1 ≤ c := (le_max_left _ _).trans hc
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a := fun a ha => (hj a ha).1
  have hmono := chiShOf_strictMonoOn hjet hpos
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiShOf D P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  have himg := chiShOf_image hmono hcont (chiShOf_tendsto_atTop hc0)
  have hder : ∀ a ∈ Ioi (1 : ℝ), HasDerivWithinAt (chiShOf D P c) (xj1Of D P c a) (Ioi 1) a := fun a ha =>
    (hjet a (by have := ha.out; linarith)).hasDerivWithinAt
  have hinj : InjOn (chiShOf D P c) (Ioi 1) := hmono.injOn.mono (fun a ha => le_of_lt ha)
  set G : ℝ → ℝ := fun y => 2 * deriv (McOf D P c) y * realLogT x y with hG
  have hGint : IntegrableOn G (chiShOf D P c '' Ioi 1) := by
    rw [himg]
    obtain ⟨hlt, -, -⟩ := chiShOf_spec D P hc0 (le_refl (1 : ℝ))
    exact (integrableOn_two_deriv_McOf_realLogT D P c hδ0 hδ1 x).mono_set (Ioi_subset_Ioi hlt.le)
  have heq : ∀ a ∈ Ioi (1 : ℝ), |xj1Of D P c a| • G (chiShOf D P c a) = 2 * realLogT x (chiShOf D P c a) := by
    intro a ha
    have ha1 : 1 ≤ a := le_of_lt ha
    have hx : 0 < xj1Of D P c a := hpos a ha1
    have hM : deriv (McOf D P c) (chiShOf D P c a) ≠ 0 := by
      intro h0
      have : xj1Of D P c a = 0 := by unfold xj1Of; rw [h0]; simp
      exact hx.ne' this
    rw [abs_of_pos hx, smul_eq_mul]
    simp only [hG]
    have hone : xj1Of D P c a * deriv (McOf D P c) (chiShOf D P c a) = 1 := by
      unfold xj1Of; exact inv_mul_cancel₀ hM
    calc xj1Of D P c a * (2 * deriv (McOf D P c) (chiShOf D P c a) * realLogT x (chiShOf D P c a)) =
        2 * (xj1Of D P c a * deriv (McOf D P c) (chiShOf D P c a)) * realLogT x (chiShOf D P c a) := by ring
      _ = _ := by rw [hone]; ring
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj G).mp hGint
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj G
  rw [himg] at h2
  calc ∫ a in Ioi (1 : ℝ), 2 * realLogT x (chiShOf D P c a)
      = ∫ a in Ioi (1 : ℝ), |xj1Of D P c a| • G (chiShOf D P c a) :=
        (setIntegral_congr_fun measurableSet_Ioi heq).symm
    _ = ∫ y in Ioi (chiShOf D P c 1), G y := h2.symm

/-- **Change of variables** `y = χ^sh_a`: `∫_1^∞ 2 log |T_{χ^sh_a}(x)| da = ∫_{χ^sh_1}^∞ 2 M_c'(y) log |T_y(x)| dy`. -/
theorem integral_realLogT_eq (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ,
    IntegrableOn (fun a : ℝ => 2 * realLogT x (chiSh P c a)) (Ioi 1) ∧
      ∫ a in Ioi 1, 2 * realLogT x (chiSh P c a) =
        ∫ y in Ioi (chiSh P c 1), 2 * deriv (Mc P c) y * realLogT x y :=
  integral_realLogT_eqOf virasoroOuterStripDatum P

/-- **`Θ^{(D)}` in quantile coordinates** over any `D : OuterStripDatum`. -/
theorem thetaPotOf_split (D : OuterStripDatum) (P : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ,
      IntegrableOn (fun a : ℝ => realLogT x (chiShOf D P c a)) (Ioi 1) ∧
      thetaPotOf D P c x = (∫ y in Ioc xiStar (chiShOf D P c 1), 2 * deriv (McOf D P c) y * realLogT x y) +
        2 * ∫ a in Ioi 1, realLogT x (chiShOf D P c a) := by
  obtain ⟨c1, hc1, hI⟩ := integral_realLogT_eqOf D P
  have hKd := P.Kδ_pos
  refine ⟨max c1 ((16 * P.Kδ) ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc x => ?_⟩
  have hcc : c1 ≤ c := (le_max_left _ _).trans hc
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  obtain ⟨hint, heq⟩ := hI c hcc x
  obtain ⟨hlt, -, -⟩ := chiShOf_spec D P hc0 (le_refl (1 : ℝ))
  have hfull := integrableOn_two_deriv_McOf_realLogT D P c hδ0 hδ1 x
  refine ⟨?_, ?_⟩
  · have this' : IntegrableOn (fun a : ℝ => (1 / 2 : ℝ) * (2 * realLogT x (chiShOf D P c a))) (Ioi 1) :=
      hint.const_mul (1 / 2 : ℝ)
    refine this'.congr_fun (fun a _ => ?_) measurableSet_Ioi
    ring
  · unfold thetaPotOf
    rw [← Ioc_union_Ioi_eq_Ioi hlt.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hfull.mono_set (by intro y hy; exact hy.1)) (hfull.mono_set (Ioi_subset_Ioi hlt.le)), ← heq,
      integral_const_mul]

/-- **`Θ` in quantile coordinates**: `Θ(x) = ∫_{ξ_*}^{χ^sh_1} 2 M_c' log |T_y(x)| dy + 2 ∫_1^∞ log |T_{χ^sh_a}(x)| da`. -/
theorem thetaPot_split (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ,
    IntegrableOn (fun a : ℝ => realLogT x (chiSh P c a)) (Ioi 1) ∧
    thetaPot P c x = (∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * realLogT x y) +
      2 * ∫ a in Ioi 1, realLogT x (chiSh P c a) :=
  thetaPotOf_split virasoroOuterStripDatum P

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.thetaPot_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaPot_split

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
