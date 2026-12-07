module

public import FormalResearch.SignUncertainty.AirySquareBound
public import FormalResearch.SignUncertainty.ShellLaplaceBase

/-!
# Weak witnesses and the two-profile system (`cor:ce-projection-mass`, last paragraph)

* `airyWitness_pos_far`: a nonzero real `H ∈ 𝒢` with `ℒ_y(H) ≥ 0` for all `y ≥ 0` takes positive values
  arbitrarily far to the right (Laplace nonnegativity against the negative contribution of an interval
  of strict negativity).
* `isAiryWeakWitness_pos_far`: the same for `IsAiryWeakWitness`.
* `twoProfile_exact_of_oneProfile`: from a one-profile witness `H_0` the two-profile system with the
  exact negative mass `1/2`: `S = 0`, `2 Q_∞ = -H_0/(2 ∫ (H_0)_+)`.
* `projectionMass_feasible_iff`: the system `eq:ce-laplace-constraint` (with `∫_v^∞ (2Q_∞)_- = 1/2`) is
  feasible exactly when there is a weak witness for `S_0 = D.S \ {t_m}` at `v`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

lemma airyClass_l1_pos {H : ℂ → ℂ} (hH : InAiryClass H) (hne : ∃ z : ℂ, H z ≠ 0) :
    0 < ∫ x : ℝ, ‖H (x : ℂ)‖ := by
  by_contra hle
  push Not at hle
  have h0 : ∫ x : ℝ, ‖H (x : ℂ)‖ = 0 := le_antisymm hle (integral_nonneg fun _ => norm_nonneg _)
  have hae : (fun x : ℝ => ‖H (x : ℂ)‖) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hH.2.1.norm).mp h0
  have hcont : Continuous (fun x : ℝ => ‖H (x : ℂ)‖) :=
    (hH.1.continuous.comp Complex.continuous_ofReal).norm
  have hzero : ∀ x : ℝ, H (x : ℂ) = 0 := fun x =>
    norm_eq_zero.mp (congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).mp hae) x)
  obtain ⟨z, hz⟩ := hne
  exact hz (airy_entire_eq_zero_of_real_interval hH.1 (by norm_num : (0 : ℝ) < 1)
    (fun x _ _ => hzero x) z)

/-- A nonzero real `H ∈ 𝒢` with `ℒ_y(H) ≥ 0` (`y ≥ 0`) is positive somewhere to the right of any `U`. -/
theorem airyWitness_pos_far {H : ℂ → ℂ} (hH : InAiryClass H) (hne : ∃ z : ℂ, H z ≠ 0)
    (hL : ∀ y : ℝ, 0 ≤ y → 0 ≤ ∫ u : ℝ, (H (u : ℂ)).re * Real.exp (y * u)) (U : ℝ) :
    ∃ x : ℝ, U < x ∧ 0 < (H (x : ℂ)).re := by
  by_contra hcon
  push Not at hcon
  set h : ℝ → ℝ := fun u => (H (u : ℂ)).re with hh
  have hhc : Continuous h :=
    Complex.continuous_re.comp (hH.1.continuous.comp Complex.continuous_ofReal)
  obtain ⟨x0, hx0U, hx0⟩ : ∃ x0 : ℝ, U < x0 ∧ h x0 < 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨z, hz⟩ := hne
    refine hz (airy_entire_eq_zero_of_real_interval hH.1 (a := U) (b := U + 1) (by linarith)
      (fun x hx _ => ?_) z)
    have : (H (x : ℂ)).re = 0 := le_antisymm (hcon x hx) (hn x hx)
    exact Complex.ext this (hH.2.2.2 x)
  -- an interval `[a, b] ⊆ (U, ∞)` on which `h ≤ -c`
  set c : ℝ := -h x0 / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hhc.continuousAt.eventually (eventually_lt_nhds (show h x0 < h x0 / 2 by linarith)))
  set r : ℝ := min (δ / 2) ((x0 - U) / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r ≤ δ / 2 := min_le_left _ _
  have hr2 : r ≤ (x0 - U) / 2 := min_le_right _ _
  set a : ℝ := x0 - r with ha
  set b : ℝ := x0 + r with hb
  have haU : U < a := by rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hneg : ∀ u ∈ Icc a b, h u ≤ -c := by
    intro u hu
    have hd : dist u x0 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith [hu.1]; linarith [hu.2]]
    have := hball hd
    rw [hc]; linarith
  -- the Laplace integral at height `y`
  set N : ℝ := ∫ u : ℝ, ‖H (u : ℂ)‖ with hN
  have hKpos : 0 < c * (b - a) := mul_pos hcpos (by linarith)
  have hdpos : 0 < a - U := by linarith
  set y : ℝ := N / (c * (b - a) * (a - U)) + 1 with hy
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hy0 : 0 ≤ y := by rw [hy]; have : 0 ≤ N / (c * (b - a) * (a - U)) := by positivity
                         linarith
  have hfi : Integrable (fun u : ℝ => h u * Real.exp (y * u)) := hH.integrable_exp_nonneg hy0
  have hLy := hL y hy0
  have hsplit := integral_add_compl (μ := volume) (measurableSet_Iic (a := U)) hfi
  rw [compl_Iic] at hsplit
  -- the part `u ≤ U`
  have hI1 : ∫ u in Iic U, h u * Real.exp (y * u) ≤ N * Real.exp (y * U) := by
    have hgi : Integrable (fun u : ℝ => ‖H (u : ℂ)‖ * Real.exp (y * U)) :=
      hH.2.1.norm.mul_const _
    calc ∫ u in Iic U, h u * Real.exp (y * u)
        ≤ ∫ u in Iic U, ‖H (u : ℂ)‖ * Real.exp (y * U) := by
          refine setIntegral_mono_on hfi.integrableOn hgi.integrableOn measurableSet_Iic
            fun u hu => ?_
          have h1 : h u ≤ ‖H (u : ℂ)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
          have h2 : Real.exp (y * u) ≤ Real.exp (y * U) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hy0)
          have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (y * u)).le
          have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (H (u : ℂ)))
          linarith
      _ ≤ ∫ u : ℝ, ‖H (u : ℂ)‖ * Real.exp (y * U) :=
          setIntegral_le_integral hgi (Eventually.of_forall fun u =>
            mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      _ = N * Real.exp (y * U) := by rw [integral_mul_const]
  -- the part `u > U`
  have hnpos : ∀ u ∈ Ioi U, h u * Real.exp (y * u) ≤ 0 := fun u hu =>
    mul_nonpos_of_nonpos_of_nonneg (hcon u hu) (Real.exp_pos _).le
  have hI2 : ∫ u in Ioi U, h u * Real.exp (y * u) ≤
      ∫ u in Icc a b, h u * Real.exp (y * u) := by
    have hmono : ∫ u in Icc a b, -(h u * Real.exp (y * u)) ≤
        ∫ u in Ioi U, -(h u * Real.exp (y * u)) := by
      refine setIntegral_mono_set hfi.neg.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
          have := hnpos u hu; simp only [Pi.zero_apply]; linarith)
        (Eventually.of_forall fun u hu => ?_)
      exact haU.trans_le hu.1
    rw [integral_neg, integral_neg] at hmono
    linarith
  have hI3 : ∫ u in Icc a b, h u * Real.exp (y * u) ≤ (b - a) * (-c * Real.exp (y * a)) := by
    calc ∫ u in Icc a b, h u * Real.exp (y * u)
        ≤ ∫ _u in Icc a b, (-c * Real.exp (y * a)) := by
          refine setIntegral_mono_on hfi.integrableOn continuousOn_const.integrableOn_Icc
            measurableSet_Icc fun u hu => ?_
          have h1 := hneg u hu
          have h2 : Real.exp (y * a) ≤ Real.exp (y * u) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 hy0)
          have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (y * u)).le
          have h4 := mul_le_mul_of_nonneg_left h2 hcpos.le
          linarith
      _ = (b - a) * (-c * Real.exp (y * a)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
  have hmain : c * (b - a) * Real.exp (y * a) ≤ N * Real.exp (y * U) := by nlinarith only
    [hLy, hsplit, hI1, hI2, hI3]
  -- contradiction for large `y`
  have hexp : Real.exp (y * a) = Real.exp (y * U) * Real.exp (y * (a - U)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hyd : N / (c * (b - a)) < y * (a - U) := by
    have : y * (a - U) = N / (c * (b - a)) + (a - U) := by
      rw [hy]; field_simp
    rw [this]; linarith
  have h1 := Real.add_one_le_exp (y * (a - U))
  have h2 : N < c * (b - a) * Real.exp (y * (a - U)) := by
    have : N / (c * (b - a)) < Real.exp (y * (a - U)) := by linarith
    rwa [div_lt_iff₀ hKpos, mul_comm] at this
  rw [hexp] at hmain
  have hpos := Real.exp_pos (y * U)
  nlinarith only [hmain, h2, hpos]

/-- `airyWitness_pos_far` for `IsAiryWeakWitness`: every weak witness takes positive values arbitrarily
far to the right (last sentence of `cor:ce-projection-mass`). -/
theorem isAiryWeakWitness_pos_far {S : Set ℝ} {v : ℝ} {H : ℂ → ℂ} (hH : IsAiryWeakWitness S v H)
    (U : ℝ) : ∃ x : ℝ, U < x ∧ 0 < (H (x : ℂ)).re := by
  obtain ⟨h1, h2, -, -, h5⟩ := hH
  refine airyWitness_pos_far h1 h2 (fun y hy => ?_) U
  have hLy := h5 y hy
  unfold airyLaplace at hLy
  exact nonneg_of_mul_nonneg_right hLy (Real.exp_pos _)

/-- From a one-profile witness `H_0` the two-profile system with the exact negative mass `1/2`
(paper normalisation `S = 0`, `2 Q_∞ = -H_0/(2 ∫ (H_0)_+)`). -/
theorem twoProfile_exact_of_oneProfile (D : ShellHBData) {ustar : ℝ} {H : ℂ → ℂ}
    (hW : OneProfileFeasibleWitness D ustar H) :
    ∃ P Q : ℂ → ℂ, TwoProfileFeasibleWitness D ustar P Q ∧
      ∫ u in Ioi ustar, max (-((2 : ℂ) * Q (u : ℂ)).re) 0 = 1 / 2 := by
  obtain ⟨hH, hne, hS, hleft, hL⟩ := hW
  have hNpos : 0 < ∫ x : ℝ, ‖H (x : ℂ)‖ := airyClass_l1_pos hH hne
  set N : ℝ := ∫ x : ℝ, ‖H (x : ℂ)‖ with hN
  have hHre_int : Integrable (fun u : ℝ => (H (u : ℂ)).re) := by simpa using hH.2.1.re
  have hpos_eq : (fun u : ℝ => max ((H (u : ℂ)).re) 0) =
      fun (u : ℝ) => (‖H (u : ℂ)‖ + (H (u : ℂ)).re) / 2 := by
    ext u
    have hnr : ‖H (u : ℂ)‖ = |(H (u : ℂ)).re| := by
      have hc : H (u : ℂ) = ((H (u : ℂ)).re : ℂ) := Complex.ext rfl (hH.2.2.2 u)
      conv_lhs => rw [hc, Complex.norm_real, Real.norm_eq_abs]
    rw [hnr, posPart_eq_abs_add_div_two]
  have hint_pos : Integrable (fun u : ℝ => max ((H (u : ℂ)).re) 0) := by
    rw [hpos_eq]; exact (hH.2.1.norm.add hHre_int).div_const 2
  have hL0 : 0 ≤ ∫ u : ℝ, (H (u : ℂ)).re := by simpa using hL 0 le_rfl
  set A : ℝ := ∫ u : ℝ, max ((H (u : ℂ)).re) 0 with hA
  have hAeq : A = (N + ∫ u : ℝ, (H (u : ℂ)).re) / 2 := by
    rw [hA, hpos_eq, integral_div, integral_add hH.2.1.norm hHre_int]
  have hA2 : N / 2 ≤ A := by rw [hAeq]; linarith
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA2
  have hleft_zero : ∫ u in Iic ustar, max ((H (u : ℂ)).re) 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    exact max_eq_right (hleft u (mem_Iic.mp hu))
  have hIoi : ∫ u in Ioi ustar, max ((H (u : ℂ)).re) 0 = A := by
    have hsp : (∫ u in Iic ustar, max ((H (u : ℂ)).re) 0) +
        ∫ u in Ioi ustar, max ((H (u : ℂ)).re) 0 = A := by
      rw [← compl_Iic]; exact integral_add_compl measurableSet_Iic hint_pos
    linarith
  set s : ℝ := 1 / (2 * A) with hs
  have hspos : 0 < s := by rw [hs]; positivity
  let P : ℂ → ℂ := fun _ => 0
  let Q : ℂ → ℂ := fun z => (-(s / 2) : ℝ) * H z
  have h2Q : ∀ z : ℂ, (2 : ℂ) * Q z = ((-s : ℝ) : ℂ) * H z := fun z => by
    dsimp [Q]; push_cast; ring
  have hPQ : ∀ z : ℂ, P z - 2 * Q z = ((s : ℝ) : ℂ) * H z := fun z => by
    dsimp [P]; rw [h2Q]; push_cast; ring
  have hmass : ∫ u in Ioi ustar, max (-((2 : ℂ) * Q (u : ℂ)).re) 0 = 1 / 2 := by
    have heq : (fun u : ℝ => max (-((2 : ℂ) * Q (u : ℂ)).re) 0) =
        fun (u : ℝ) => s * max ((H (u : ℂ)).re) 0 := by
      ext u
      rw [h2Q, Complex.re_ofReal_mul, show -(-s * (H (u : ℂ)).re) = s * (H (u : ℂ)).re by ring]
      rcases le_total ((H (u : ℂ)).re) 0 with hx | hx
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hspos.le hx), max_eq_right hx, mul_zero]
      · rw [max_eq_left (mul_nonneg hspos.le hx), max_eq_left hx]
    rw [heq, integral_const_mul, hIoi, hs]
    field_simp
  refine ⟨P, Q, ⟨InAiryClass.zero, hH.smul _, fun _ => le_rfl, ?_, ?_, hmass.ge, ?_, ?_, ?_⟩, hmass⟩
  · have heq : (fun u : ℝ => ‖(2 : ℂ) * Q (u : ℂ)‖) = fun (u : ℝ) => s * ‖H (u : ℂ)‖ := by
      ext u
      rw [h2Q, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hspos]
    rw [heq, integral_const_mul]
    have : s * N ≤ 1 := by
      rw [hs, one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    exact this
  · have heq : (fun u : ℝ => ((2 : ℂ) * Q (u : ℂ)).re) = fun (u : ℝ) => (-s) * (H (u : ℂ)).re := by
      ext u; rw [h2Q, Complex.re_ofReal_mul]
    rw [heq, integral_const_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hspos.le) hL0
  · intro t ht htm
    rw [hPQ, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hspos.le (hS t ht htm)
  · intro u hu
    rw [hPQ, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hspos.le (hleft u hu)
  · intro y hy
    have heq : (fun u : ℝ => (P (u : ℂ) - 2 * Q (u : ℂ)).re * Real.exp (y * u)) =
        fun (u : ℝ) => s * ((H (u : ℂ)).re * Real.exp (y * u)) := by
      ext u; rw [hPQ, Complex.re_ofReal_mul]; ring
    rw [heq, integral_const_mul]
    exact mul_nonneg hspos.le (hL y hy)

/-- `cor:ce-projection-mass`, feasibility clause: the system `eq:ce-laplace-constraint`, with the exact
negative mass `∫_v^∞ (2 Q_∞)_- = 1/2`, is feasible in `𝒢` exactly when there is a weak witness for
`S_0 = D.S \ {t_m}` at `v`. -/
theorem projectionMass_feasible_iff (D : ShellHBData) (ustar : ℝ) :
    (∃ P Q : ℂ → ℂ, TwoProfileFeasibleWitness D ustar P Q ∧
        ∫ u in Ioi ustar, max (-((2 : ℂ) * Q (u : ℂ)).re) 0 = 1 / 2) ↔
      ∃ H : ℂ → ℂ, IsAiryWeakWitness ((D.S : Set ℝ) \ {D.tm}) ustar H := by
  constructor
  · rintro ⟨P, Q, hw, -⟩
    obtain ⟨H, h1, h2, h3, h4, h5⟩ := (one_profile_feasible_iff D ustar).mp ⟨P, Q, hw⟩
    refine ⟨H, h1, h2, fun t ht => h3 t ht.1 ht.2, h4, fun y hy => ?_⟩
    unfold airyLaplace
    exact mul_nonneg (Real.exp_pos _).le (h5 y hy)
  · rintro ⟨H, h1, h2, h3, h4, h5⟩
    refine twoProfile_exact_of_oneProfile D (H := H) ⟨h1, h2, fun t ht htm => h3 t ⟨ht, htm⟩, h4,
      fun y hy => ?_⟩
    have hLy := h5 y hy
    unfold airyLaplace at hLy
    exact nonneg_of_mul_nonneg_right hLy (Real.exp_pos _)

/-- info: 'FormalResearch.SignUncertainty.airyWitness_pos_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyWitness_pos_far

/-- info: 'FormalResearch.SignUncertainty.isAiryWeakWitness_pos_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isAiryWeakWitness_pos_far

/-- info: 'FormalResearch.SignUncertainty.projectionMass_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projectionMass_feasible_iff

end FormalResearch.SignUncertainty
