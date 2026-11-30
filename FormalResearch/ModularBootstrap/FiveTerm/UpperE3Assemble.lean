module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Ibp

/-!
# Deterministic assembly of the band integral (`E3`, third clause)

The change of variables `t = c x²/3` and the splitting `g(c x²/3)·(2cx/3) = -√c Re(W e^{iΩ}) + E` reduce the band integral
`∫_{t ≥ c x_s²/3} g` to one integration by parts (`ibp_osc`) and an absolutely integrable remainder.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

/-- The deterministic assembly. -/
theorem clause3_det {c xs κ Λ : ℝ} {g E Bw Bw' Eb Ω Ω' Ω'' : ℝ → ℝ} {W W' : ℝ → ℂ}
    (hc : 0 < c) (hxs : 0 < xs) (hκ : 0 < κ)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_int : IntegrableOn g (Ici (c / 3 * xs ^ 2)))
    (hW : ∀ x ∈ Ici xs, HasDerivAt W (W' x) x) (hΩ : ∀ x ∈ Ici xs, HasDerivAt Ω (Ω' x) x)
    (hΩ' : ∀ x ∈ Ici xs, HasDerivAt Ω' (Ω'' x) x) (hκΩ : ∀ x ∈ Ici xs, κ ≤ Ω' x)
    (hΛ : ∀ x ∈ Ici xs, |Ω'' x| ≤ Λ) (hWB : ∀ x ∈ Ici xs, ‖W x‖ ≤ Bw x) (hWB' : ∀ x ∈ Ici xs, ‖W' x‖ ≤ Bw' x)
    (hBw : IntegrableOn Bw (Ioi xs)) (hBw' : IntegrableOn Bw' (Ioi xs)) (hBw0 : Tendsto Bw atTop (𝓝 0))
    (hEb : IntegrableOn Eb (Ioi xs))
    (hrep : ∀ x ∈ Ici xs, g (c * x ^ 2 / 3) * (2 * c * x / 3) =
      -Real.sqrt c * (W x * Complex.exp (Complex.I * (Ω x : ℂ))).re + E x)
    (hE : ∀ x ∈ Ici xs, |E x| ≤ Eb x) :
    |∫ t in Ici (c / 3 * xs ^ 2), g t| ≤
      Real.sqrt c * (Bw xs / κ + (∫ x in Ioi xs, Bw' x) / κ + Λ / κ ^ 2 * ∫ x in Ioi xs, Bw x) +
        ∫ x in Ioi xs, Eb x := by
  set f : ℝ → ℝ := fun x => c * x ^ 2 / 3 with hf
  set f' : ℝ → ℝ := fun x => 2 * c * x / 3 with hf'
  have hfd : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have h := ((((hasDerivAt_id x).const_mul c).mul (hasDerivAt_id x)).div_const 3)
    have hfe : f = fun y => c * id y * id y / 3 := by funext y; simp only [hf, id]; ring
    rw [hfe]
    exact h.congr_deriv (by simp only [hf', id]; ring)
  have hxs' : ∀ x ∈ Ici xs, x ∈ Ici (0 : ℝ) := fun x hx => le_trans hxs.le hx
  -- the pieces
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi xs)), x ∈ Ici xs :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => Ioi_subset_Ici_self hx
  set G : ℝ → ℝ := fun x => g (f x) * f' x with hG
  have hGc : ContinuousOn G (Ici xs) := by
    refine ContinuousOn.mul (hg_cont.comp ?_ ?_) ?_
    · exact (by fun_prop : Continuous f).continuousOn
    · intro x hx
      have : 0 ≤ x := le_trans hxs.le hx
      show 0 ≤ c * x ^ 2 / 3
      positivity
    · exact (by fun_prop : Continuous f').continuousOn
  set main : ℝ → ℝ := fun x => -Real.sqrt c * (W x * Complex.exp (Complex.I * (Ω x : ℂ))).re with hmain
  have hWc : ContinuousOn W (Ici xs) := fun x hx => (hW x hx).continuousAt.continuousWithinAt
  have hΩc : ContinuousOn Ω (Ici xs) := fun x hx => (hΩ x hx).continuousAt.continuousWithinAt
  have hmainc : ContinuousOn main (Ici xs) := by
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hWc.mul ?_))
    exact (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΩc)))
  have hmain_int : IntegrableOn main (Ioi xs) := by
    refine Integrable.mono' (hBw.const_mul (Real.sqrt c)) ((hmainc.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : x ∈ Ici xs := Ioi_subset_Ici_self hx
    simp only [hmain, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg c)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg c)
    calc |(W x * Complex.exp (Complex.I * (Ω x : ℂ))).re| ≤ ‖W x * Complex.exp (Complex.I * (Ω x : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖W x‖ := by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      _ ≤ Bw x := hWB x hx'
  have hGE : ∀ x ∈ Ici xs, G x = main x + E x := fun x hx => hrep x hx
  have hEeq : ∀ x ∈ Ici xs, E x = G x - main x := fun x hx => by rw [hGE x hx]; ring
  have hEc : ContinuousOn E (Ici xs) := (hGc.sub hmainc).congr hEeq
  have hE_int : IntegrableOn E (Ioi xs) := by
    refine Integrable.mono' hEb ((hEc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]; exact hE x (Ioi_subset_Ici_self hx)
  have hG_int : IntegrableOn G (Ioi xs) := by
    refine (hmain_int.add hE_int).congr_fun (fun x hx => (hGE x (Ioi_subset_Ici_self hx)).symm) measurableSet_Ioi
  -- change of variables
  have hcv : (∫ x in Ioi xs, (g ∘ f) x * f' x) = ∫ u in Ioi (f xs), g u := by
    refine integral_comp_mul_deriv_Ioi (f := f) (f' := f') (g := g) (a := xs)
      (by fun_prop : Continuous f).continuousOn ?_ (fun x _ => (hfd x).hasDerivWithinAt) ?_ ?_ ?_
    · have : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact (this.const_mul_atTop (by positivity : 0 < c)).atTop_div_const (by norm_num : (0 : ℝ) < 3) |>.congr
        (fun x => by simp [hf])
    · refine hg_cont.mono ?_
      rintro _ ⟨x, hx, rfl⟩
      have : 0 ≤ x := le_trans hxs.le (le_of_lt hx)
      simp only [hf, mem_Ici]; positivity
    · refine hg_int.mono_set ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : xs ≤ x := hx
      simp only [hf, mem_Ici]
      have : xs ^ 2 ≤ x ^ 2 := by nlinarith
      nlinarith
    · have := hG_int
      rwa [← integrableOn_Ici_iff_integrableOn_Ioi] at this
  have hI : ∫ t in Ici (c / 3 * xs ^ 2), g t = ∫ x in Ioi xs, G x := by
    rw [integral_Ici_eq_integral_Ioi]
    have : f xs = c / 3 * xs ^ 2 := by simp only [hf]; ring
    rw [← this]
    exact hcv.symm
  rw [hI, show (∫ x in Ioi xs, G x) = (∫ x in Ioi xs, main x) + ∫ x in Ioi xs, E x by
    rw [← integral_add hmain_int hE_int]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => hGE x (Ioi_subset_Ici_self hx))]
  -- the main term through `ibp_osc`
  have hibp := ibp_osc hκ hW hΩ hΩ' hκΩ hΛ hWB hWB' hBw hBw' hBw0
  have hWe_int : IntegrableOn (fun x => W x * Complex.exp (Complex.I * (Ω x : ℂ))) (Ioi xs) := by
    refine Integrable.mono' hBw ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      refine (hWc.mono Ioi_subset_Ici_self).mul ?_
      exact (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hΩc.mono Ioi_subset_Ici_self))))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact hWB x (Ioi_subset_Ici_self hx)
  have hmain_eq : ∫ x in Ioi xs, main x =
      -Real.sqrt c * (∫ x in Ioi xs, W x * Complex.exp (Complex.I * (Ω x : ℂ))).re := by
    simp only [hmain]
    rw [integral_const_mul]
    exact congrArg (-Real.sqrt c * ·) (integral_re hWe_int)
  have hmain_le : |∫ x in Ioi xs, main x| ≤
      Real.sqrt c * (Bw xs / κ + (∫ x in Ioi xs, Bw' x) / κ + Λ / κ ^ 2 * ∫ x in Ioi xs, Bw x) := by
    rw [hmain_eq, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg c)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hibp) (Real.sqrt_nonneg c)
  have hE_le : |∫ x in Ioi xs, E x| ≤ ∫ x in Ioi xs, Eb x := by
    have := norm_integral_le_of_norm_le hEb (μ := volume.restrict (Ioi xs)) (f := E) (by
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs]; exact hE x hx)
    rwa [Real.norm_eq_abs] at this
  calc |(∫ x in Ioi xs, main x) + ∫ x in Ioi xs, E x| ≤ |∫ x in Ioi xs, main x| + |∫ x in Ioi xs, E x| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add hmain_le hE_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.clause3_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.clause3_det

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
