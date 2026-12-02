module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainCSing
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceLow

/-!
# SPIN-Z Part A: the Narain measure `B`, `B_eff >= B/2` and the thermal integral bound

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(1).  Let `(t_L, t_R)` be the Narain weights
(`narTL`, `narTR`: `t_L = (m/R + wR/2)^2/2`, `t_R = (m/R - wR/2)^2/2`, so `t_L - t_R = m w`).  The positive
Narain measure of `2 Lambda_a sqrt y int_0^infty Theta_R g_sing dR` is the measure on the `(t_L, t_R)` plane

`B = 2 Lambda_a int_0^infty g_sing(R) (sum_{(m,w) in Z^2} delta_{(t_L, t_R)(R,m,w)}) dR`,

formalised as `narainB a = ofReal(2 Lambda_a) * sum_{(m,w)} (g_sing dR)_*(R -> (t_L, t_R)(R,m,w))`
(`gMeas` = `g_sing dR` on `(0, infty)`).  Proved:

* `lintegral_narainB`: `int f dB = 2 Lambda_a int_0^infty (sum_{(m,w)} f(t_L,t_R)) g_sing dR`;
* `narainB_omega`: `B` lives on the integer-spin cone `{t_L, t_R >= 0, t_L - t_R in Z}`;
* `narainB_atom_ge`: the `(0,0)` atom has `B{(0,0)} >= 2 Lambda_a int g_sing >= 2 Lambda_a > 2` (`int g = 1`);
* `narainBeff` `= B - delta_{(0,0)} + delta_{(1,0)} + delta_{(0,1)}` (`Measure.sub`, legitimate by the atom), with
  **`narainBeff_ge`**: `B/2 <= B_eff`, and **`thermal_le`**: `int e^{-2 pi (t_L + t_R)} dB_eff <= 2 C_sing Lambda_a + 2`
  (`C_sing` of `SpinZNarainCSing`).
-/

@[expose] public section

open scoped Real
open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The density of `g_sing` as an extended-nonnegative measurable function:
`ofReal(g) + sum_J ofReal(singular term J)`; equal to `ofReal(g_sing)` on `(0, infty)` (`gDens_eq`). -/
noncomputable def gDens (R : ℝ) : ENNReal :=
  ENNReal.ofReal (gNar R) + ∑' J : ℕ, ENNReal.ofReal (singTerm J R)

lemma measurable_gDens : Measurable gDens :=
  (ENNReal.measurable_ofReal.comp measurable_gNar).add
    (Measurable.tsum (fun J => ENNReal.measurable_ofReal.comp (measurable_singTerm J)))

lemma gDens_eq {R : ℝ} (hR : 0 < R) : gDens R = ENNReal.ofReal (gSing R) :=
  (ofReal_gSing hR).symm

/-- The measure `g_sing(R) dR` on `(0, infty)`. -/
noncomputable def gMeas : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity gDens

/-- The weight pair `(t_L, t_R)` of the Narain vector `(m, w)` at radius `R`. -/
noncomputable def narVec (R : ℝ) (mw : ℤ × ℤ) : ℝ × ℝ := (narTL R mw.1 mw.2, narTR R mw.1 mw.2)

lemma measurable_narVec (mw : ℤ × ℤ) : Measurable (fun R : ℝ => narVec R mw) := by
  unfold narVec narTL narTR
  fun_prop

/-- The Narain measure `B` of `2 Lambda_a int g_sing(R) Theta_R dR`, on the `(t_L, t_R)` plane. -/
noncomputable def narainB (a : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (2 * lamA a) •
    Measure.sum (fun mw : ℤ × ℤ => gMeas.map (fun R => narVec R mw))

/-- `int f dB = 2 Lambda_a int_0^infty (sum_{(m,w)} f(t_L, t_R)) g_sing(R) dR`. -/
theorem lintegral_narainB (a : ℝ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p, f p ∂(narainB a) =
      ENNReal.ofReal (2 * lamA a) *
        ∫⁻ R in Ioi (0 : ℝ), (∑' mw : ℤ × ℤ, f (narVec R mw)) * ENNReal.ofReal (gSing R) := by
  unfold narainB
  rw [lintegral_smul_measure, lintegral_sum_measure]
  congr 1
  have h1 : ∀ mw : ℤ × ℤ, ∫⁻ p, f p ∂(gMeas.map (fun R => narVec R mw)) =
      ∫⁻ R in Ioi (0 : ℝ), gDens R * f (narVec R mw) := by
    intro mw
    rw [lintegral_map hf (measurable_narVec mw), gMeas]
    exact lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ))) measurable_gDens
      (hf.comp (measurable_narVec mw))
  simp_rw [h1]
  rw [← lintegral_tsum (f := fun (mw : ℤ × ℤ) (R : ℝ) => gDens R * f (narVec R mw))
    (fun mw => (measurable_gDens.mul (hf.comp (measurable_narVec mw))).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun R hR => ?_)
  rw [gDens_eq hR, ENNReal.tsum_mul_left, mul_comm]

/-- The integer-spin cone `{t_L, t_R >= 0, t_L - t_R in Z}`. -/
def narOmega : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∃ k : ℤ, p.1 - p.2 = k}

lemma measurableSet_narOmega : MeasurableSet narOmega := by
  have : narOmega = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩
      ⋃ k : ℤ, {p : ℝ × ℝ | p.1 - p.2 = k} := by
    ext p; simp [narOmega, and_assoc]
  rw [this]
  refine ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)).inter (MeasurableSet.iUnion fun k => ?_)
  exact measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const

lemma narVec_mem_omega (R : ℝ) (mw : ℤ × ℤ) : narVec R mw ∈ narOmega := by
  refine ⟨by unfold narVec narTL; positivity, by unfold narVec narTR; positivity, ?_⟩
  by_cases hR : R = 0
  · exact ⟨0, by subst hR; simp [narVec, narTL, narTR]⟩
  · exact ⟨mw.1 * mw.2, by simpa [narVec] using narTL_sub_narTR hR mw.1 mw.2⟩

/-- `B` lives on the integer-spin cone. -/
theorem narainB_omega (a : ℝ) : narainB a narOmegaᶜ = 0 := by
  unfold narainB
  simp only [smul_apply, Measure.sum_apply _ measurableSet_narOmega.compl, smul_eq_mul]
  have : ∀ mw : ℤ × ℤ, (gMeas.map (fun R => narVec R mw)) narOmegaᶜ = 0 := by
    intro mw
    rw [Measure.map_apply (measurable_narVec mw) measurableSet_narOmega.compl]
    have : (fun R => narVec R mw) ⁻¹' narOmegaᶜ = ∅ := by
      ext R; simp [narVec_mem_omega]
    rw [this]; simp
  simp [this]

lemma one_le_gMeas_univ : 1 ≤ gMeas Set.univ := by
  unfold gMeas
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 : ENNReal.ofReal (∫ R in Ioi (0 : ℝ), gNar R) =
      ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (gNar R) :=
    ofReal_integral_eq_lintegral_ofReal integrableOn_gNar
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR using (gNar_pos hR).le)
  rw [integral_gNar, ENNReal.ofReal_one] at h1
  rw [h1]
  exact lintegral_mono (fun R => le_self_add)

/-- The `(0,0)` atom of `B`: `B{(0,0)} >= 2 Lambda_a int g_sing >= 2 Lambda_a`. -/
theorem narainB_atom_ge (a : ℝ) : ENNReal.ofReal (2 * lamA a) ≤ narainB a {(0, 0)} := by
  unfold narainB
  rw [smul_apply, Measure.sum_apply _ (measurableSet_singleton _), smul_eq_mul]
  calc ENNReal.ofReal (2 * lamA a) = ENNReal.ofReal (2 * lamA a) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (2 * lamA a) * (gMeas.map (fun R => narVec R (0, 0))) {(0, 0)} := by
        gcongr
        rw [Measure.map_apply (measurable_narVec (0, 0)) (measurableSet_singleton _)]
        have : (fun R => narVec R (0, 0)) ⁻¹' {(0, 0)} = Set.univ := by
          ext R; simp [narVec, narTL, narTR]
        rw [this]; exact one_le_gMeas_univ
    _ ≤ _ := by
        gcongr
        exact le_tsum (fun mw : ℤ × ℤ => (gMeas.map (fun R => narVec R mw)) {(0, 0)}) (0, 0)

/-- `B_eff = B - delta_{(0,0)} + delta_{(1,0)} + delta_{(0,1)}`. -/
noncomputable def narainBeff (a : ℝ) : Measure (ℝ × ℝ) :=
  narainB a - Measure.dirac (0, 0) + Measure.dirac (1, 0) + Measure.dirac (0, 1)

lemma two_lt_atom {a : ℝ} (ha : 0 < a) : (2 : ENNReal) ≤ narainB a {(0, 0)} := by
  refine le_trans ?_ (narainB_atom_ge a)
  have : (1 : ℝ) ≤ lamA a := by
    unfold lamA; exact Real.one_le_exp (by have := gammaK_pos; positivity)
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
  rw [h2]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma dirac_le_B {a : ℝ} (ha : 0 < a) : Measure.dirac ((0 : ℝ), (0 : ℝ)) ≤ narainB a := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.dirac_apply' _ hs]
  by_cases h : ((0 : ℝ), (0 : ℝ)) ∈ s
  · rw [Set.indicator_of_mem h]
    have : narainB a {(0, 0)} ≤ narainB a s := measure_mono (by simpa using h)
    exact (le_trans (by norm_num) (two_lt_atom ha)).trans this
  · rw [Set.indicator_of_notMem h]; exact zero_le

/-- **`B_eff >= B/2`** (`spinnotes:L2`(1)). -/
theorem narainBeff_ge {a : ℝ} (ha : 0 < a) : (2⁻¹ : ENNReal) • narainB a ≤ narainBeff a := by
  have hle : (2⁻¹ : ENNReal) • narainB a ≤ narainB a - Measure.dirac (0, 0) := by
    refine Measure.le_iff.mpr (fun s hs => ?_)
    rw [Measure.sub_apply hs (dirac_le_B ha), smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    by_cases h : ((0 : ℝ), (0 : ℝ)) ∈ s
    · rw [Set.indicator_of_mem h]
      have hB : (2 : ENNReal) ≤ narainB a s :=
        (two_lt_atom ha).trans (measure_mono (by simpa using h))
      refine ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top ?_
      have h1 : (1 : ENNReal) ≤ 2⁻¹ * narainB a s := by
        calc (1 : ENNReal) = 2⁻¹ * 2 := by
              rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
          _ ≤ _ := by gcongr
      calc 2⁻¹ * narainB a s + 1 ≤ 2⁻¹ * narainB a s + 2⁻¹ * narainB a s := by gcongr
        _ = narainB a s := by rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · rw [Set.indicator_of_notMem h, tsub_zero]
      exact mul_le_of_le_one_left zero_le (by norm_num)
  exact hle.trans (by unfold narainBeff; exact Measure.le_add_right (Measure.le_add_right le_rfl))

/-- The thermal weight `e^{-2 pi E} = e^{-2 pi (t_L + t_R)}` on the `(t_L, t_R)` plane. -/
noncomputable def thermF (p : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(2 * π) * (p.1 + p.2)))

lemma measurable_thermF : Measurable thermF := by
  unfold thermF
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

lemma thermF_sum (R : ℝ) : ∑' mw : ℤ × ℤ, thermF (narVec R mw) = thetaE R := rfl

/-- `int e^{-2 pi E} dB = 2 Lambda_a C_sing`. -/
theorem lintegral_thermal_B (a : ℝ) :
    ∫⁻ p, thermF p ∂(narainB a) = ENNReal.ofReal (2 * lamA a) * CSingE := by
  rw [lintegral_narainB a measurable_thermF]
  simp_rw [thermF_sum]
  rfl

lemma thermF_le_one (p : ℝ × ℝ) (h0 : 0 ≤ p.1) (h1 : 0 ≤ p.2) : thermF p ≤ 1 := by
  unfold thermF
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_one_iff.mpr
  have := Real.pi_pos
  nlinarith

/-- **Thermal integral bound** (`spinnotes:L2`(1)):
`int e^{-2 pi E} dB_eff <= 2 C_sing e^{2 gamma a} + 2` (`B_eff` lives on the cone, `narainBeff_omega`). -/
theorem thermal_le (a : ℝ) :
    ∫⁻ p, thermF p ∂(narainBeff a) ≤ ENNReal.ofReal (2 * CSing * lamA a + 2) := by
  have hCfin : CSingE ≠ ⊤ := CSingE_lt_top.ne
  unfold narainBeff
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_dirac' _ measurable_thermF,
    lintegral_dirac' _ measurable_thermF]
  have h1 : ∫⁻ p, thermF p ∂(narainB a - Measure.dirac (0, 0)) ≤ ∫⁻ p, thermF p ∂(narainB a) :=
    lintegral_mono' Measure.sub_le le_rfl
  have h2 : thermF (1, 0) ≤ 1 := thermF_le_one _ (by norm_num) (by norm_num)
  have h3 : thermF (0, 1) ≤ 1 := thermF_le_one _ (by norm_num) (by norm_num)
  have h4 : ∫⁻ p, thermF p ∂(narainB a) = ENNReal.ofReal (2 * lamA a * CSing) := by
    have hc : CSingE = ENNReal.ofReal CSing := (ENNReal.ofReal_toReal hCfin).symm
    rw [lintegral_thermal_B, hc, ← ENNReal.ofReal_mul (by have := lamA_pos a; positivity)]
  have e : ENNReal.ofReal (2 * CSing * lamA a + 2) =
      ENNReal.ofReal (2 * lamA a * CSing) + 1 + 1 := by
    have hC : 0 ≤ CSing := ENNReal.toReal_nonneg
    have hL := lamA_pos a
    rw [show 2 * CSing * lamA a + 2 = 2 * lamA a * CSing + 1 + 1 by ring,
      ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_add (by positivity) (by norm_num)]
    simp
  rw [e, ← h4]
  gcongr

/-- `B_eff` lives on the integer-spin cone. -/
theorem narainBeff_omega {a : ℝ} : narainBeff a narOmegaᶜ = 0 := by
  have hB := narainB_omega a
  unfold narainBeff
  have hd : ∀ p : ℝ × ℝ, p ∈ narOmega → Measure.dirac p narOmegaᶜ = 0 := by
    intro p hp
    rw [Measure.dirac_apply' _ measurableSet_narOmega.compl, Set.indicator_of_notMem (by simpa using hp)]
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ narOmega := ⟨by norm_num, by norm_num, 1, by norm_num⟩
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ narOmega := ⟨by norm_num, by norm_num, -1, by norm_num⟩
  have hs : (narainB a - Measure.dirac ((0 : ℝ), (0 : ℝ))) narOmegaᶜ = 0 :=
    le_antisymm ((Measure.sub_le narOmegaᶜ).trans hB.le) zero_le
  simp [hs, hd _ h10, hd _ h01]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.thermal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.thermal_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.narainBeff_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.narainBeff_ge

end FormalResearch.ModularBootstrap.Spin.SpinZ
