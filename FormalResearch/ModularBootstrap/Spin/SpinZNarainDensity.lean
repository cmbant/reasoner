module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainMeasure
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceC1

/-!
# SPIN-Z Part A: the spin-`J` energy density of `B` dominates the Narain fibre densities

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2): "on the `(J,1)` Narain fibre ... `rho_B >=` the
fibre density", the input `NarainDominates` of `SpinZDominanceLow`.  `narainBJ a J` is the marginal of `B` in
`E = t_L + t_R` on the line `t_L - t_R = J`.  For one Narain vector `(m, w)` with `m w = J` whose radius is
parametrised by `E` (`R = r(E)`, `r` injective and differentiable on a set `s`, `narVec (r E) (m,w) =
((E+J)/2, (E-J)/2)`), the change of variables gives

`int_s 2 Lambda_a g_sing(r(E)) |r'(E)| dE <= narainBJ a J S`  (`fibre_le_narainBJ`, `s subset S`),

i.e. `B` dominates the fibre measure `rhoFib dE` (`SpinZNarainFibre`); in particular for the `(J,1)` fibre
(`R_+`, `|J| >= 1`) and the `(1,0)` fibre (`R = E^{-1/2}`, `J = 0`).
-/

@[expose] public section

open scoped Real
open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The energy marginal of `B` on the line `t_L - t_R = J`: `B({E in S, t_L - t_R = J})`. -/
noncomputable def narainBJ (a : ℝ) (J : ℤ) : Measure ℝ :=
  ((narainB a).restrict {p : ℝ × ℝ | p.1 - p.2 = J}).map (fun p => p.1 + p.2)

lemma measurableSet_diagJ (J : ℤ) : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = J} :=
  measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const

lemma narainBJ_apply (a : ℝ) (J : ℤ) {S : Set ℝ} (hS : MeasurableSet S) :
    narainBJ a J S = narainB a ({p : ℝ × ℝ | p.1 + p.2 ∈ S} ∩ {p : ℝ × ℝ | p.1 - p.2 = J}) := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  unfold narainBJ
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS)]
  rfl

/-- **Fibre domination** (change of variables on one Narain fibre). -/
theorem fibre_le_narainBJ (a : ℝ) {mw : ℤ × ℤ} {r r' : ℝ → ℝ} {s S : Set ℝ}
    (hs : MeasurableSet s) (hS : MeasurableSet S) (hsS : s ⊆ S)
    (hd : ∀ x ∈ s, HasDerivWithinAt r (r' x) s x) (hinj : InjOn r s) (hpos : ∀ x ∈ s, 0 < r x)
    (hvec : ∀ x ∈ s, narVec (r x) mw = ((x + (mw.1 * mw.2 : ℤ)) / 2, (x - (mw.1 * mw.2 : ℤ)) / 2)) :
    ENNReal.ofReal (2 * lamA a) *
        ∫⁻ x in s, ENNReal.ofReal |r' x| * gDens (r x) ≤ narainBJ a (mw.1 * mw.2) S := by
  set J : ℤ := mw.1 * mw.2 with hJ
  rw [narainBJ_apply a J hS]
  set T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ∈ S} ∩ {p : ℝ × ℝ | p.1 - p.2 = J} with hT
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hTm : MeasurableSet T := (hm hS).inter (measurableSet_diagJ J)
  unfold narainB
  rw [smul_apply, Measure.sum_apply _ hTm, smul_eq_mul]
  gcongr
  refine le_trans ?_ (le_tsum (fun mw' : ℤ × ℤ => (gMeas.map (fun R => narVec R mw')) T) mw)
  rw [Measure.map_apply (measurable_narVec mw) hTm]
  have hsub : r '' s ⊆ (fun R => narVec R mw) ⁻¹' T := by
    rintro _ ⟨x, hx, rfl⟩
    have := hvec x hx
    refine ⟨?_, ?_⟩
    · show (narVec (r x) mw).1 + (narVec (r x) mw).2 ∈ S
      rw [this]
      have : (x + (J : ℝ)) / 2 + (x - (J : ℝ)) / 2 = x := by ring
      simp only [this]; exact hsS hx
    · show (narVec (r x) mw).1 - (narVec (r x) mw).2 = J
      rw [this]; ring
  refine le_trans ?_ (measure_mono hsub)
  refine le_trans ?_ (withDensity_apply_le _ _)
  rw [Measure.restrict_restrict_of_subset (by rintro _ ⟨x, hx, rfl⟩; exact hpos x hx)]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hs hd hinj]

lemma Rplus_strictMonoOn (J : ℝ) : StrictMonoOn (fun E => Rplus E J) (Ioi |J|) := by
  intro x hx y hy hxy
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  unfold Rplus
  have h1 : Real.sqrt (x + J) < Real.sqrt (y + J) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h2 : Real.sqrt (x - J) ≤ Real.sqrt (y - J) := Real.sqrt_le_sqrt (by linarith)
  simp only
  linarith

lemma Rone_strictAntiOn : StrictAntiOn Rone (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  unfold Rone
  have : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx0.le hxy
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr hx0) this

/-- The `(J, 1)` fibre, `|J| >= 1`: `B` dominates `2 Lambda_a g_sing(R_+(E)) R_+'(E) dE` on `E > |J|`. -/
theorem fibre_J1_le_narainBJ (a : ℝ) (J : ℤ) {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal (2 * lamA a) *
      ∫⁻ x in S ∩ Ioi |(J : ℝ)|,
        ENNReal.ofReal |Rplus x J / (2 * Real.sqrt (x ^ 2 - (J : ℝ) ^ 2))| * gDens (Rplus x J) ≤
      narainBJ a J S := by
  have h := fibre_le_narainBJ a (mw := (J, 1)) (r := fun E => Rplus E (J : ℝ))
    (r' := fun x => Rplus x J / (2 * Real.sqrt (x ^ 2 - (J : ℝ) ^ 2)))
    (s := S ∩ Ioi |(J : ℝ)|) (S := S) (hS.inter measurableSet_Ioi) hS inter_subset_left
    (fun x hx => (hasDerivAt_Rplus (J := (J : ℝ)) hx.2).hasDerivWithinAt)
    ((Rplus_strictMonoOn (J : ℝ)).injOn.mono inter_subset_right)
    (fun x hx => Rplus_pos hx.2)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := narT_Rplus (J := J) (E := x) hx.2
      simp only [narVec, h1, h2, mul_one])
  simpa using h

/-- The `(1, 0)` fibre: `B` dominates `2 Lambda_a g_sing(E^{-1/2}) |d(E^{-1/2})/dE| dE` on `E > 0`, `J = 0`. -/
theorem fibre_10_le_narainBJ (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal (2 * lamA a) *
      ∫⁻ x in S ∩ Ioi (0 : ℝ),
        ENNReal.ofReal |(-(1 / (2 * x * Real.sqrt x)))| * gDens (Rone x) ≤ narainBJ a 0 S := by
  have h := fibre_le_narainBJ a (mw := (1, 0)) (r := Rone)
    (r' := fun x => -(1 / (2 * x * Real.sqrt x)))
    (s := S ∩ Ioi (0 : ℝ)) (S := S) (hS.inter measurableSet_Ioi) hS inter_subset_left
    (fun x hx => (hasDerivAt_Rone (E := x) hx.2).hasDerivWithinAt)
    (Rone_strictAntiOn.injOn.mono inter_subset_right)
    (fun x hx => by
      have : (0 : ℝ) < x := hx.2
      unfold Rone; exact inv_pos.mpr (Real.sqrt_pos.mpr this))
    (fun x hx => by
      have hx0 : (0 : ℝ) < x := hx.2
      obtain ⟨h1, h2⟩ := narT_Rone hx0
      simp only [narVec, h1, h2]
      simp)
  simpa using h

/-- `B` is finite on the sublevel sets `{t_L + t_R <= n}` (thermal weight bound). -/
lemma narainB_sublevel_lt_top (a n : ℝ) : narainB a {p : ℝ × ℝ | p.1 + p.2 ≤ n} < ⊤ := by
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ n} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  rw [← lintegral_indicator_one hA]
  have hpt : ∀ p : ℝ × ℝ, {p : ℝ × ℝ | p.1 + p.2 ≤ n}.indicator (1 : ℝ × ℝ → ENNReal) p ≤
      ENNReal.ofReal (Real.exp (2 * π * n)) * thermF p := by
    intro p
    by_cases h : p ∈ {p : ℝ × ℝ | p.1 + p.2 ≤ n}
    · rw [Set.indicator_of_mem h]
      unfold thermF
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have : (1 : ENNReal) = ENNReal.ofReal (Real.exp 0) := by simp
      show (1 : ENNReal) ≤ _
      rw [this]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      have := Real.pi_pos
      have h' : p.1 + p.2 ≤ n := h
      nlinarith
    · rw [Set.indicator_of_notMem h]; exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul _ measurable_thermF, lintegral_thermal_B]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top CSingE_lt_top)

instance narainBJ_sigmaFinite (a : ℝ) (J : ℤ) : SigmaFinite (narainBJ a J) := by
  refine ⟨⟨⟨fun n => Iic (n : ℝ), fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [narainBJ_apply a J measurableSet_Iic]
    refine lt_of_le_of_lt (measure_mono ?_) (narainB_sublevel_lt_top a n)
    intro p hp; exact hp.1
  · ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x

/-- `mu_f <= nu` for a measurable density `f` forces `f <= d nu/dx` a.e. (Lebesgue decomposition). -/
lemma ae_le_rnDeriv {ν : Measure ℝ} [SigmaFinite ν] {f : ℝ → ENNReal} (hf : Measurable f)
    (h : ∀ S : Set ℝ, MeasurableSet S → ∫⁻ x in S, f x ≤ ν S) :
    ∀ᵐ x, f x ≤ ν.rnDeriv volume x := by
  have hdec := Measure.haveLebesgueDecomposition_add ν volume
  obtain ⟨A, hAm, hA0, hAc⟩ := Measure.mutuallySingular_singularPart ν volume
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf (fun S hS _ => ?_)
  have hSAc : volume (S ∩ Aᶜ) = 0 := measure_mono_null inter_subset_right hAc
  calc ∫⁻ x in S, f x ≤ ∫⁻ x in S ∩ A ∪ S ∩ Aᶜ, f x :=
        lintegral_mono_set (fun x hx => (em (x ∈ A)).elim (fun hxA => Or.inl ⟨hx, hxA⟩)
          (fun hxA => Or.inr ⟨hx, hxA⟩))
    _ ≤ (∫⁻ x in S ∩ A, f x) + ∫⁻ x in S ∩ Aᶜ, f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in S ∩ A, f x := by rw [setLIntegral_measure_zero _ _ hSAc, add_zero]
    _ ≤ ν (S ∩ A) := h _ (hS.inter hAm)
    _ = ∫⁻ x in S ∩ A, ν.rnDeriv volume x := by
        calc ν (S ∩ A) = (ν.singularPart volume + volume.withDensity (ν.rnDeriv volume)) (S ∩ A) := by
              rw [← hdec]
          _ = _ := by
              rw [add_apply, measure_mono_null inter_subset_right hA0, zero_add,
                withDensity_apply _ (hS.inter hAm)]
    _ ≤ ∫⁻ x in S, ν.rnDeriv volume x := lintegral_mono_set inter_subset_left

/-- The measurable (extended-nonnegative) form of the fibre density of the `(J,1)` fibre (`J != 0`)
resp. the `(1,0)` fibre (`J = 0`): `2 Lambda_a g_sing(r(E)) |r'(E)|` on `E > |J|`, `0` elsewhere. -/
noncomputable def fibF (a : ℝ) (J : ℤ) : ℝ → ENNReal :=
  if J = 0 then
    (Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (2 * lamA a) *
      (ENNReal.ofReal |(-(1 / (2 * x * Real.sqrt x)))| * gDens (Rone x)))
  else
    (Ioi |(J : ℝ)|).indicator (fun x => ENNReal.ofReal (2 * lamA a) *
      (ENNReal.ofReal |Rplus x J / (2 * Real.sqrt (x ^ 2 - (J : ℝ) ^ 2))| * gDens (Rplus x J)))

lemma measurable_fibF (a : ℝ) (J : ℤ) : Measurable (fibF a J) := by
  have hR : Measurable (fun x : ℝ => Rplus x J) := by unfold Rplus; fun_prop
  have hR1 : Measurable Rone := by unfold Rone; fun_prop
  unfold fibF
  split_ifs
  · refine Measurable.indicator ?_ measurableSet_Ioi
    exact measurable_const.mul ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (measurable_gDens.comp hR1))
  · refine Measurable.indicator ?_ measurableSet_Ioi
    exact measurable_const.mul ((ENNReal.measurable_ofReal.comp (by unfold Rplus; fun_prop)).mul
      (measurable_gDens.comp hR))

lemma lintegral_fibF_le (a : ℝ) (J : ℤ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ x in S, fibF a J x ≤ narainBJ a J S := by
  have hind : ∀ (t : Set ℝ) (g : ℝ → ENNReal), MeasurableSet t →
      ∫⁻ x in S, t.indicator g x = ∫⁻ x in S ∩ t, g x := by
    intro t g ht
    rw [lintegral_indicator ht, Measure.restrict_restrict ht, inter_comm]
  unfold fibF
  split_ifs with h0
  · subst h0
    rw [hind _ _ measurableSet_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact fibre_10_le_narainBJ a hS
  · rw [hind _ _ measurableSet_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact fibre_J1_le_narainBJ a J hS

/-- The fibre densities are dominated by the energy density of `B` (a.e.). -/
lemma fibF_ae_le (a : ℝ) (J : ℤ) : ∀ᵐ x, fibF a J x ≤ (narainBJ a J).rnDeriv volume x :=
  ae_le_rnDeriv (measurable_fibF a J) (fun _ hS => lintegral_fibF_le a J hS)

/-- `fibF` is `ofReal` of the fibre density `rhoFib` on the fibre's energy range, and `0` elsewhere. -/
noncomputable def fibJ (a : ℝ) (J : ℤ) (E : ℝ) : ℝ :=
  if J = 0 then (if 0 < E then rhoFib Rone a E else 0)
  else (if |(J : ℝ)| < E then rhoFib (fun E => Rplus E (J : ℝ)) a E else 0)

lemma fibJ_nonneg (a : ℝ) (J : ℤ) (E : ℝ) : 0 ≤ fibJ a J E := by
  unfold fibJ rhoFib
  split_ifs with h0 h1 h2
  · have : 0 < Rone E := inv_pos.mpr (Real.sqrt_pos.mpr h1)
    have := gSing_pos this; have := lamA_pos a; positivity
  · exact le_rfl
  · have := gSing_pos (Rplus_pos h2); have := lamA_pos a; positivity
  · exact le_rfl

lemma ofReal_fibJ (a : ℝ) (J : ℤ) (E : ℝ) : ENNReal.ofReal (fibJ a J E) = fibF a J E := by
  unfold fibJ fibF
  by_cases h0 : J = 0
  · subst h0
    by_cases hE : 0 < E
    · simp only [ite_true, hE, Set.indicator_of_mem (show E ∈ Ioi (0 : ℝ) from hE)]
      have hR : 0 < Rone E := inv_pos.mpr (Real.sqrt_pos.mpr hE)
      unfold rhoFib
      rw [(hasDerivAt_Rone hE).deriv, gDens_eq hR,
        ENNReal.ofReal_mul (by have := lamA_pos a; have := gSing_pos hR; positivity),
        ENNReal.ofReal_mul (by have := lamA_pos a; positivity),
        ENNReal.ofReal_mul (by have := gSing_pos hR; positivity)]
      ring
    · simp [hE, show E ∉ Ioi (0 : ℝ) from hE]
  · by_cases hE : |(J : ℝ)| < E
    · simp only [h0, ite_false, hE, ite_true, Set.indicator_of_mem (show E ∈ Ioi |(J : ℝ)| from hE)]
      have hR := Rplus_pos hE
      unfold rhoFib
      have hq : 0 < Rplus E J / (2 * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
        have := sqrt_E2_pos hE; positivity
      rw [deriv_Rplus hE, gDens_eq hR, abs_of_pos hq,
        ENNReal.ofReal_mul (by have := lamA_pos a; have := gSing_pos hR; positivity),
        ENNReal.ofReal_mul (by have := lamA_pos a; positivity),
        ENNReal.ofReal_mul (by have := gSing_pos hR; positivity)]
      ring
    · simp [h0, hE, show E ∉ Ioi |(J : ℝ)| from hE]

/-- **`NarainDominates` is discharged by the Narain measure `B`** (`spinnotes:L2`(2): `rho_B` is the density of
`B`, which dominates every nonnegative fibre density): there is `rho_B : R -> Z -> R`, nonnegative, with
`rho_B(., J) dE <= narainBJ a J` for every spin `J` (equal to `B`'s energy marginal iff the latter is
absolutely continuous, `Measure.withDensity_rnDeriv_eq`), satisfying `NarainDominates a rho_B`.
`rho_B` is the Radon--Nikodym density `d(narainBJ a J)/dE` modified on a null set so that the two fibre
inequalities hold pointwise (they hold a.e. by `fibF_ae_le`). -/
theorem exists_narainDominates (a : ℝ) :
    ∃ ρB : ℝ → ℤ → ℝ, (∀ E J, 0 ≤ ρB E J) ∧ NarainDominates a ρB ∧
      ∀ J : ℤ, volume.withDensity (fun E => ENNReal.ofReal (ρB E J)) ≤ narainBJ a J := by
  set ρ0 : ℝ → ℤ → ℝ := fun E J => ((narainBJ a J).rnDeriv volume E).toReal with hρ0
  refine ⟨fun E J => max (ρ0 E J) (fibJ a J E), fun E J => le_max_of_le_left ENNReal.toReal_nonneg,
    ⟨fun E J hJ hE => ?_, fun E hE => ?_⟩, fun J => ?_⟩
  · have hJ0 : J ≠ 0 := fun h => by simp [h] at hJ
    have : fibJ a J E = rhoFib (fun E => Rplus E (J : ℝ)) a E := by
      simp [fibJ, hJ0, hE]
    rw [← this]; exact le_max_right _ _
  · have : fibJ a 0 E = rhoFib Rone a E := by simp [fibJ, hE]
    rw [← this]; exact le_max_right _ _
  · have hae1 := fibF_ae_le a J
    have hae2 := Measure.rnDeriv_lt_top (narainBJ a J) volume
    have hae : ∀ᵐ E ∂(volume : Measure ℝ), fibJ a J E ≤ ρ0 E J := by
      filter_upwards [hae1, hae2] with E h1 h2
      rw [← ofReal_fibJ] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal h2.ne).mp h1
    have heq : (fun E => ENNReal.ofReal (max (ρ0 E J) (fibJ a J E))) =ᵐ[volume]
        (narainBJ a J).rnDeriv volume := by
      filter_upwards [hae, hae2] with E h1 h2
      rw [max_eq_left h1]
      exact ENNReal.ofReal_toReal h2.ne
    rw [withDensity_congr_ae heq]
    exact Measure.withDensity_rnDeriv_le _ _

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.exists_narainDominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.exists_narainDominates

end FormalResearch.ModularBootstrap.Spin.SpinZ
