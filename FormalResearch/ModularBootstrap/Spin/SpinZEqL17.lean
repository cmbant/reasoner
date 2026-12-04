module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL16
public import FormalResearch.ModularBootstrap.Spin.SpinZRefCrossing

/-!
# SPIN-Z Part L (L2, part iv): global elimination of `|σ_err|` (`eq:L17`)

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L3`(2), equation `eq:L17`.

Proved:
* `lintegral_sigmaErrAbs`: unpacks `∫⁻ p, f p ∂(sigmaErrAbs a)` into the integer-spin slice sum
  against `‖rhoSigTail a 0 E J‖` plus the `(1, 1)` Dirac atom.
* `lintegral_Ioi_inv_sqrt_mul_exp`: exact evaluation `∫⁻ u in Ioi 0, (1 / √u) exp(-√u / 2) = 4`.
* `tsum_int_exp_neg_half_sqrt_le`: elementary bound `∑' J : ℤ, exp(-√|J| / 2) ≤ 1538`.
* **`spinZ_eqL17`** (`eq:L17`, `spinnotes:L3`(2)): splitting `σ_err` into `{Y ≤ γ a}` (controlled
  by `eq:L12`, `spinZ_L11_L12` and `tsum_lintegral_rhoB_le`), `{Y > γ a}` (controlled by
  `spinZ_eqL16_strong` against `rhoSigma_le`, `isl:eq-F20`), and the `(1, 1)` atom (using
  `1.958 * 2 π √2 > 17.38 > 17`), proves for all `a ≥ 100` and `Φ ∈ SpinTestClass a`:
  `Integrable (spinEvalT Φ) (sigmaErrAbs a)` and
  `∫ p, |spinEvalT Φ p| ∂(sigmaErrAbs a) ≤ C₄ * a³ * exp(-17 √a) * M[Φ]`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Unpacking `lintegral` against `sigmaErrAbs a` -/

/-- Unpacking `∫⁻ p, f p ∂(sigmaErrAbs a)` into the slice sum over `‖rhoSigTail a 0 E J‖`
plus the `(1, 1)` atom (`spinnotes:L2`(1), `spinnotes:L3`(2)). -/
theorem lintegral_sigmaErrAbs {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p, f p ∂(sigmaErrAbs a) =
      (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        f (sliceMap J E) * ENNReal.ofReal ‖rhoSigTail a 0 E J‖) + f (1, 1) := by
  unfold sigmaErrAbs sigmaErrPos sigmaErrNeg sigmaGe2Pos sigmaGe2Neg
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_dirac' _ hf, ← add_assoc]
  congr 1
  have hmPos : ∀ J : ℤ, Measurable (fun E : ℝ => rhoSigTailPos a E J) := fun J =>
    (measurable_rhoSigTailReal a J).max measurable_const
  have hmNeg : ∀ J : ℤ, Measurable (fun E : ℝ => rhoSigTailNeg a E J) := fun J =>
    (measurable_rhoSigTailReal a J).neg.max measurable_const
  rw [lintegral_sliceMeasure _ hmPos hf, lintegral_sliceMeasure _ hmNeg hf, ← tsum_add]
  congr 1
  ext J
  have hm1 : Measurable (fun E : ℝ => f (sliceMap J E) * ENNReal.ofReal (rhoSigTailPos a E J)) :=
    (hf.comp (measurable_sliceMap J)).mul (ENNReal.measurable_ofReal.comp (hmPos J))
  rw [← lintegral_add_left hm1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  rw [← mul_add]
  congr 1
  unfold rhoSigTailPos rhoSigTailNeg
  rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  congr 1
  have hreal : ((rhoSigTailReal a E J : ℝ) : ℂ) = rhoSigTail a 0 E J :=
    rhoSigTailReal_coe ha (mem_Ioi.mp hE).le
  have hnorm : ‖rhoSigTail a 0 E J‖ = |rhoSigTailReal a E J| := by
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  rcases le_total 0 (rhoSigTailReal a E J) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

/-! ### Section 2: Elementary high-`Y` integral and spin sum -/

/-- Exact integral `∫⁻ u in Ioi 0, ENNReal.ofReal ((1 / √u) * exp(-√u / 2)) = 4`. -/
lemma lintegral_Ioi_inv_sqrt_mul_exp :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 / √u) * Real.exp (-(1 / 2) * √u)) =
      ENNReal.ofReal 4 := by
  have himg : (fun s : ℝ => s ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; positivity
    · intro hu; exact ⟨√u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * s) (Ioi 0) s :=
    fun s _ => by simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ => s ^ 2) (Ioi (0 : ℝ)) := fun s₁ hs₁ s₂ hs₂ h => by
    have hs1 : 0 ≤ s₁ := (mem_Ioi.mp hs₁).le
    have hs2 : 0 ≤ s₂ := (mem_Ioi.mp hs₂).le
    nlinarith
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hcongr : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal |2 * s| * ENNReal.ofReal ((1 / √(s ^ 2)) * Real.exp (-(1 / 2) * √(s ^ 2))) =
        ENNReal.ofReal (2 * Real.exp (-(1 / 2) * s)) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [abs_of_pos (by positivity), Real.sqrt_sq hs0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hs0.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  -- Evaluate `∫ s in Ioi 0, 2 * exp(-(1/2) * s) = 4` via FTC on `Ioi 0`
  let F : ℝ → ℝ := fun s => -4 * Real.exp (-(1 / 2) * s)
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (2 * Real.exp (-(1 / 2) * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2) * t))
        (Real.exp (-(1 / 2) * s) * -(1 / 2)) s := h1.exp
    exact (h2.const_mul (-4)).congr_deriv (by ring)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ => -(1 / 2 : ℝ) * s) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa [F, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-4)
  have hF_cont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 :=
    (show Continuous F by dsimp [F]; fun_prop).continuousWithinAt
  have hInt : IntegrableOn (fun s : ℝ => 2 * Real.exp (-(1 / 2) * s)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont
      (fun s hs => hF_deriv s hs.le) (fun s _ => by positivity) hF_lim
  have hVal : ∫ s in Ioi (0 : ℝ), 2 * Real.exp (-(1 / 2) * s) = 4 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg hF_cont
      (fun s hs => hF_deriv s hs.le) (fun s _ => by positivity) hF_lim
    simp only [F, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at h
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => by positivity), hVal]

/-- Elementary `ℤ`-sum bound: `∑' J : ℤ, ENNReal.ofReal (exp(-(1/2) √|J|)) ≤ 1538`. -/
lemma tsum_int_exp_neg_half_sqrt_le :
    (∑' J : ℤ, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) ≤ ENNReal.ofReal 1538 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let K : ℕ := (s.sup Int.natAbs) + 1
  have hsub : s ⊆ (Finset.range K).image (fun n : ℕ => (n : ℤ)) ∪
      (Finset.range K).image (fun n : ℕ => -(n : ℤ)) := by
    intro J hJ
    have hlt : J.natAbs < K := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hJ)
    rcases le_total 0 J with h | h
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨J.natAbs, Finset.mem_range.mpr hlt, ?_⟩)
      exact Int.natAbs_of_nonneg h
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨J.natAbs, Finset.mem_range.mpr hlt, ?_⟩)
      have hneg : 0 ≤ -J := neg_nonneg.mpr h
      have := Int.natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at this
      linarith
  have h1 : (∑ J ∈ s, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) ≤
      (∑ n ∈ Finset.range K, ENNReal.ofReal (Real.exp (-(1 / 2) * √(n : ℝ)))) +
      (∑ n ∈ Finset.range K, ENNReal.ofReal (Real.exp (-(1 / 2) * √(n : ℝ)))) := by
    calc ∑ J ∈ s, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))
        ≤ ∑ J ∈ (Finset.range K).image (fun n : ℕ => (n : ℤ)) ∪
            (Finset.range K).image (fun n : ℕ => -(n : ℤ)),
            ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|)) :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ (∑ J ∈ (Finset.range K).image (fun n : ℕ => (n : ℤ)),
              ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) +
            (∑ J ∈ (Finset.range K).image (fun n : ℕ => -(n : ℤ)),
              ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) :=
          le_self_add.trans_eq Finset.sum_union_inter
      _ = _ := by
          rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
            Finset.sum_image (fun a _ b _ h => by
              have : (a : ℤ) = (b : ℤ) := neg_injective h
              exact_mod_cast this)]
          congr 1
          · refine Finset.sum_congr rfl fun n _ => ?_
            simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
          · refine Finset.sum_congr rfl fun n _ => ?_
            simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hK_le : (∑ n ∈ Finset.range K, Real.exp (-(1 / 2) * √(n : ℝ))) ≤ 769 := by
    have h := sum_range_exp_neg_mul_sqrt_le (c := 1 / 2) (by norm_num) K
    have hnum : (1 : ℝ) + 48 / (1 / 2 : ℝ) ^ 4 = 769 := by norm_num
    linarith
  have hK_enn : (∑ n ∈ Finset.range K, ENNReal.ofReal (Real.exp (-(1 / 2) * √(n : ℝ)))) ≤
      ENNReal.ofReal 769 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hK_le
  calc _ ≤ ENNReal.ofReal 769 + ENNReal.ofReal 769 := h1.trans (add_le_add hK_enn hK_enn)
    _ = ENNReal.ofReal 1538 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ### Section 3: Elementary exponential comparison lemmas -/

lemma exp_neg_gamma_le_exp_17 {a : ℝ} (ha : 0 ≤ a) :
    a ^ 4 * Real.exp (-(gammaK * a)) ≤ 20 * Real.exp 85 * a ^ 3 * Real.exp (-17 * √a) := by
  have hg : (9 : ℝ) / 10 < gammaK := gammaK_gt
  have h1 : a * Real.exp (-0.05 * a) ≤ 20 := by
    have he := Real.add_one_le_exp (0.05 * a)
    have hpos : 0 < Real.exp (0.05 * a) := Real.exp_pos _
    have hmul : a ≤ 20 * Real.exp (0.05 * a) := by linarith
    have hinv : Real.exp (-0.05 * a) = (Real.exp (0.05 * a))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos]
    exact hmul
  have h2 : Real.exp (-0.85 * a) ≤ Real.exp 85 * Real.exp (-17 * √a) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : √a ^ 2 = a := Real.sq_sqrt ha
    nlinarith [sq_nonneg (√a - 10), hsq]
  have h3 : Real.exp (-(gammaK * a)) ≤ Real.exp (-0.05 * a) * Real.exp (-0.85 * a) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc a ^ 4 * Real.exp (-(gammaK * a))
      ≤ a ^ 4 * (Real.exp (-0.05 * a) * Real.exp (-0.85 * a)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (a * Real.exp (-0.05 * a)) * a ^ 3 * Real.exp (-0.85 * a) := by ring
    _ ≤ 20 * a ^ 3 * (Real.exp 85 * Real.exp (-17 * √a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (Real.exp_pos _).le (by positivity)
    _ = 20 * Real.exp 85 * a ^ 3 * Real.exp (-17 * √a) := by ring

lemma exp_neg_08_le_exp_17 {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-0.8 * a) ≤ Real.exp 91 * Real.exp (-17 * √a) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : √a ^ 2 = a := Real.sq_sqrt ha
  nlinarith [sq_nonneg (√a - 17 / 1.6), hsq]

lemma atom_11_exponent_gt {a : ℝ} (_ha : 0 ≤ a) :
    17 * √a ≤ 1.958 * (π * √(2 * a * 1) + π * √(2 * a * 1)) := by
  have hsq2 : (1.414 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hfac : (17 : ℝ) ≤ 1.958 * (2 * π * √2) := by
    have h1 : 3.14 * 1.414 ≤ π * √2 := mul_le_mul hpi.le hsq2 (by norm_num) Real.pi_pos.le
    linarith
  have heq : 1.958 * (π * √(2 * a * 1) + π * √(2 * a * 1)) =
      (1.958 * (2 * π * √2)) * √a := by
    rw [mul_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg a)

/-- Pointwise high-`Y` (`gammaK * a < yExp a E J`) decay bound for `E > |J|`, `a ≥ 100`. -/
private lemma highY_factor_le {a E : ℝ} (ha : 100 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E)
    (hY : gammaK * a < yExp a E J) :
    (E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * yExp a E J) * Real.exp (yExp a E J)) ≤
      Real.exp (-0.8 * a) *
        ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
          Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
  have ha0 : 0 < a := by linarith
  set Y : ℝ := yExp a E J with hY_def
  set u : ℝ := E - |(J : ℝ)| with hu_def
  have hu_pos : 0 < u := by linarith
  have hE_pos : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hE2J2 : E ^ 2 - (J : ℝ) ^ 2 = u * (u + 2 * |(J : ℝ)|) := by
    rw [hu_def, ← sq_abs (J : ℝ)]; ring
  have hfac_ratio : E / √(E ^ 2 - (J : ℝ) ^ 2) ≤ √E / √u := by
    rw [hE2J2, Real.sqrt_mul hu_pos.le]
    have hu2J : 0 < u + 2 * |(J : ℝ)| := by linarith [abs_nonneg (J : ℝ)]
    rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_pos.mpr hu2J))
      (Real.sqrt_pos.mpr hu_pos)]
    have h1 : E ≤ √E * √(u + 2 * |(J : ℝ)|) := by
      calc E = √(E ^ 2) := (Real.sqrt_sq hE_pos.le).symm
        _ ≤ √(E * (u + 2 * |(J : ℝ)|)) :=
            Real.sqrt_le_sqrt (by rw [hu_def]; nlinarith [abs_nonneg (J : ℝ)])
        _ = √E * √(u + 2 * |(J : ℝ)|) := Real.sqrt_mul hE_pos.le _
    have hsu : 0 < √u := Real.sqrt_pos.mpr hu_pos
    nlinarith
  have hY_ge_E : π * √(2 * a * E) ≤ Y := by
    rw [hY_def, yExp_eq ha0.le]
    have hsq : √(2 * E) ≤ √(E + (J : ℝ)) + √(E - (J : ℝ)) := by
      have h1 : 0 ≤ E + (J : ℝ) := by linarith [(abs_le.mp hEJ.le).1]
      have h2 : 0 ≤ E - (J : ℝ) := by linarith [(abs_le.mp hEJ.le).2]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √(E + (J : ℝ)) + √(E - (J : ℝ)))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
      nlinarith [Real.sqrt_nonneg (E + (J : ℝ)), Real.sqrt_nonneg (E - (J : ℝ))]
    have hEq : √(2 * a * E) = √a * √(2 * E) := by
      rw [show 2 * a * E = a * (2 * E) by ring, Real.sqrt_mul ha0.le]
    rw [hEq]
    have hpa : 0 ≤ π * √a := by positivity
    nlinarith
  have h005Y : 2 * √E ≤ 0.05 * Y := by
    have hsq2a : (14 : ℝ) ≤ √(2 * a) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hcoef : (2 : ℝ) ≤ 0.05 * π * √(2 * a) := by nlinarith [Real.pi_gt_three]
    have hEq : √(2 * a * E) = √(2 * a) * √E := Real.sqrt_mul (by positivity) E
    calc 2 * √E ≤ (0.05 * π * √(2 * a)) * √E := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg E)
      _ = 0.05 * (π * √(2 * a * E)) := by rw [hEq]; ring
      _ ≤ 0.05 * Y := by linarith
  have h0908Y : 0.8 * a ≤ 0.908 * Y := by
    have hg : (9 : ℝ) / 10 < gammaK := gammaK_gt
    nlinarith
  have hsqE_split : (1 / 2 : ℝ) * √u + (1 / 2 : ℝ) * √|(J : ℝ)| ≤ √E := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * √u + (1 / 2 : ℝ) * √|(J : ℝ)|)]
    refine Real.sqrt_le_sqrt ?_
    have hcs : (√u + √|(J : ℝ)|) ^ 2 ≤ 2 * (√u ^ 2 + √|(J : ℝ)| ^ 2) := by
      nlinarith [sq_nonneg (√u - √|(J : ℝ)|)]
    rw [Real.sq_sqrt hu_pos.le, Real.sq_sqrt (abs_nonneg _)] at hcs
    rw [hu_def] at hcs
    nlinarith
  have hsqE_exp : √E * Real.exp (-√E) ≤ 1 := by
    have h := Real.add_one_le_exp (√E)
    have hinv : Real.exp (-√E) = (Real.exp (√E))⁻¹ := Real.exp_neg _
    rw [hinv, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have hexp_comb : Real.exp (-1.958 * Y) * Real.exp Y ≤
      Real.exp (-0.8 * a) * Real.exp (-√E) * Real.exp (-(1 / 2) * √u) *
        Real.exp (-(1 / 2) * √|(J : ℝ)|) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [h0908Y, h005Y, hsqE_split]
  calc (E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * Y) * Real.exp Y)
      ≤ (√E / √u) * (Real.exp (-0.8 * a) * Real.exp (-√E) *
          Real.exp (-(1 / 2) * √u) * Real.exp (-(1 / 2) * √|(J : ℝ)|)) :=
        mul_le_mul hfac_ratio hexp_comb (by positivity) (by positivity)
    _ = (√E * Real.exp (-√E)) *
          (Real.exp (-0.8 * a) * ((1 / √u) * Real.exp (-(1 / 2) * √u) * Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
        ring
    _ ≤ 1 * (Real.exp (-0.8 * a) * ((1 / √u) * Real.exp (-(1 / 2) * √u) * Real.exp (-(1 / 2) * √|(J : ℝ)|))) :=
        mul_le_mul_of_nonneg_right hsqE_exp (by positivity)
    _ = _ := one_mul _

/-! ### Section 4: Global `|σ_err|` elimination (`eq:L17`) -/

/-- **`eq:L17`** (`spinnotes:L3`(2), global elimination of `|σ_err|`):
for all `a ≥ 100` and `Φ ∈ SpinTestClass a`, `spinEvalT Φ` is `sigmaErrAbs a`-integrable and
`∫ p, |spinEvalT Φ p| ∂(sigmaErrAbs a) ≤ C₄ * a³ * exp(-17 √a) * M[Φ]`. -/
theorem spinZ_eqL17 : ∃ C4 : ℝ, 0 < C4 ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    Integrable (spinEvalT Φ) (sigmaErrAbs a) ∧
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a) ≤
      C4 * a ^ 3 * Real.exp (-17 * √a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C3, hC3_pos, hL16⟩ := spinZ_eqL16_strong
  set Csig : ℝ := 32 * π ^ 2 * (π ^ 2 / 6 - 1) with hCsig_def
  have hCsig_pos : 0 < Csig := by
    have : 0 < π ^ 2 / 6 - 1 := by nlinarith [Real.pi_gt_three]
    dsimp [Csig]; positivity
  set Clo : ℝ := 2 * (102400 * π ^ 2 / 3) * (20 * Real.exp 85) with hClo_def
  set Chi : ℝ := C3 * Csig * 4 * 1538 * Real.exp 91 with hChi_def
  set C4 : ℝ := Clo + Chi + C3 with hC4_def
  have hC4_pos : 0 < C4 := by dsimp [C4, Clo, Chi]; positivity
  refine ⟨C4, hC4_pos, fun {a} ha {Φ} hΦ => ?_⟩
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  obtain ⟨ρB, hρB_nn, hρB_meas, hd, hρB_le⟩ := exists_measurable_narainDominates a
  obtain ⟨_, hmu_abs_int, _⟩ := (spinZ_L0b_part1 ha2).choose_spec.2 hΦ
  have hEval_cont : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  let f : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal |spinEvalT Φ p|
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp hEval_cont.measurable)
  set μM : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hμM_def
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  -- Pointwise low-`Y` + high-`Y` domination on every slice `(J, E)` with `E > |J|`
  set Klo : ℝ := 102400 * π ^ 2 / 3 * a ^ 4 * Real.exp (-(gammaK * a)) with hKlo_def
  have hKlo_nn : 0 ≤ Klo := by dsimp [Klo]; positivity
  set Khi : ℝ := C3 * Csig * a ^ 3 * Real.exp (-0.8 * a) * μM with hKhi_def
  have hKhi_nn : 0 ≤ Khi := by dsimp [Khi]; positivity
  have hpt : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
      f (sliceMap J E) * ENNReal.ofReal ‖rhoSigTail a 0 E J‖ ≤
        ENNReal.ofReal Klo * (f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
        ENNReal.ofReal Khi *
          (ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|))) *
            ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
    intro J E hEJ
    by_cases hY : yExp a E J ≤ gammaK * a
    · -- Low-`Y` region: apply `eq:L12` (`spinZ_L11_L12`)
      have hL12 := (spinZ_L11_L12 ha hd).2 hEJ hY
      refine le_trans ?_ le_self_add
      dsimp only [f]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal Klo), mul_assoc,
        ← ENNReal.ofReal_mul hKlo_nn]
      gcongr
    · -- High-`Y` region: apply `spinZ_eqL16_strong` + `rhoSigma_le`
      push Not at hY
      refine le_trans ?_ le_add_self
      have hmem : sliceMap J E ∈ narOmega := sliceMap_mem_narOmega hEJ
      have h16 := hL16 ha hΦ hmem
      have hsig := rhoSigma_le ha0 hEJ.le
      set Y : ℝ := yExp a E J with hY_def
      have hY_eq1 : π * √(2 * a * (sliceMap J E).1) + π * √(2 * a * (sliceMap J E).2) = Y := rfl
      have hY_eq2 : π * √(2 * a) * (√((E + (J : ℝ)) / 2) + √((E - (J : ℝ)) / 2)) = Y := by
        rw [hY_def]; unfold yExp
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
        ring
      rw [hY_eq1] at h16
      rw [hY_eq2] at hsig
      have hinner := highY_factor_le ha hEJ hY
      have hreal_bd : |spinEvalT Φ (sliceMap J E)| * ‖rhoSigTail a 0 E J‖ ≤
          Khi * ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
            Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
        have hmul := mul_le_mul h16 hsig (norm_nonneg _) (by positivity)
        have h1 : (C3 * a ^ 2 * Real.exp (-1.958 * Y) * μM) *
              (Csig * a * E * Real.exp Y / √(E ^ 2 - (J : ℝ) ^ 2)) =
            (C3 * Csig * a ^ 3 * μM) * ((E / √(E ^ 2 - (J : ℝ) ^ 2)) *
              (Real.exp (-1.958 * Y) * Real.exp Y)) := by ring
        rw [h1] at hmul
        refine hmul.trans ?_
        calc (C3 * Csig * a ^ 3 * μM) * ((E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * Y) * Real.exp Y))
            ≤ (C3 * Csig * a ^ 3 * μM) *
                (Real.exp (-0.8 * a) * ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
                  Real.exp (-(1 / 2) * √|(J : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = Khi * ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
                Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
              rw [hKhi_def]; ring
      dsimp only [f]
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hKhi_nn]
      exact ENNReal.ofReal_le_ofReal hreal_bd
  -- Integrate each slice and sum over `J : ℤ`
  have hrow : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal ‖rhoSigTail a 0 E J‖) ≤
        ENNReal.ofReal Klo * (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
        ENNReal.ofReal (Khi * 4) * ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
    intro J
    have hm_lo : Measurable (fun E : ℝ => ENNReal.ofReal Klo * (f (sliceMap J E) * ENNReal.ofReal (ρB E J))) :=
      measurable_const.mul ((hf_meas.comp (measurable_sliceMap J)).mul (hρB_meas J))
    have hstep : (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal ‖rhoSigTail a 0 E J‖) ≤
        (∫⁻ E in Ioi |(J : ℝ)|, ENNReal.ofReal Klo * (f (sliceMap J E) * ENNReal.ofReal (ρB E J))) +
        ∫⁻ E in Ioi |(J : ℝ)|, ENNReal.ofReal Khi *
          (ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|))) *
            ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
      rw [← lintegral_add_left hm_lo]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun E hE => hpt J hE)
    refine hstep.trans (add_le_add ?_ ?_)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      -- Translate `E ↦ E - |J|` on `Ioi |J|` to `Ioi 0`
      have htrans : (∫⁻ E in Ioi |(J : ℝ)|,
            ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)))) =
          ENNReal.ofReal 4 := by
        have himg : (fun u : ℝ => u + |(J : ℝ)|) '' Ioi (0 : ℝ) = Ioi |(J : ℝ)| := by
          ext E; simp only [mem_image, mem_Ioi]
          constructor
          · rintro ⟨u, hu, rfl⟩; linarith
          · intro hE; exact ⟨E - |(J : ℝ)|, by linarith, by ring⟩
        have hderiv : ∀ u ∈ Ioi (0 : ℝ),
            HasDerivWithinAt (fun t : ℝ => t + |(J : ℝ)|) 1 (Ioi 0) u :=
          fun u _ => ((hasDerivAt_id u).add_const |(J : ℝ)|).hasDerivWithinAt
        have hinj : InjOn (fun u : ℝ => u + |(J : ℝ)|) (Ioi 0) := fun x _ y _ h => by linarith
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
        simp only [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_right]
        exact lintegral_Ioi_inv_sqrt_mul_exp
      rw [htrans, ← mul_assoc, ← ENNReal.ofReal_mul hKhi_nn]
  -- Sum over `J : ℤ`
  have hsum_lo : ENNReal.ofReal Klo *
      (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) ≤
      ENNReal.ofReal (Clo * a ^ 3 * Real.exp (-17 * √a) * μM) := by
    have hB := tsum_lintegral_rhoB_le ha0 hρB_meas hρB_le hf_meas
    have hBeff_le : ∫⁻ p, f p ∂(narainBeff a) ≤ ∫⁻ p, f p ∂(muPlus a) := by
      unfold muPlus; rw [lintegral_add_measure]; exact le_add_self
    have hmu_eq : ∫⁻ p, f p ∂(muPlus a) = ENNReal.ofReal μM :=
      (ofReal_integral_eq_lintegral_ofReal hmu_abs_int
        (Eventually.of_forall fun _ => abs_nonneg _)).symm
    calc ENNReal.ofReal Klo *
            (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J))
        ≤ ENNReal.ofReal Klo * (2 * ENNReal.ofReal μM) := by
          gcongr
          refine hB.trans ?_
          rw [← hmu_eq]
          gcongr
      _ = ENNReal.ofReal (2 * Klo * μM) := by
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← mul_assoc, mul_comm (ENNReal.ofReal Klo),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Clo * a ^ 3 * Real.exp (-17 * √a) * μM) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp := exp_neg_gamma_le_exp_17 ha0.le
          rw [hKlo_def, hClo_def]
          have h1 : 2 * (102400 * π ^ 2 / 3 * a ^ 4 * Real.exp (-(gammaK * a))) =
              2 * (102400 * π ^ 2 / 3) * (a ^ 4 * Real.exp (-(gammaK * a))) := by ring
          rw [h1]
          have h2 : 2 * (102400 * π ^ 2 / 3) * (a ^ 4 * Real.exp (-(gammaK * a))) ≤
              2 * (102400 * π ^ 2 / 3) * (20 * Real.exp 85 * a ^ 3 * Real.exp (-17 * √a)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          have h3 : 2 * (102400 * π ^ 2 / 3) * (20 * Real.exp 85 * a ^ 3 * Real.exp (-17 * √a)) =
              2 * (102400 * π ^ 2 / 3) * (20 * Real.exp 85) * a ^ 3 * Real.exp (-17 * √a) := by ring
          rw [h3] at h2
          exact mul_le_mul_of_nonneg_right h2 hμM_nn
  have hsum_hi : ENNReal.ofReal (Khi * 4) *
      (∑' J : ℤ, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) ≤
      ENNReal.ofReal (Chi * a ^ 3 * Real.exp (-17 * √a) * μM) := by
    calc ENNReal.ofReal (Khi * 4) *
            (∑' J : ℤ, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|)))
        ≤ ENNReal.ofReal (Khi * 4) * ENNReal.ofReal 1538 := by
          gcongr
          exact tsum_int_exp_neg_half_sqrt_le
      _ = ENNReal.ofReal (Khi * 4 * 1538) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (Chi * a ^ 3 * Real.exp (-17 * √a) * μM) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp := exp_neg_08_le_exp_17 ha0.le
          rw [hKhi_def, hChi_def]
          have h1 : C3 * Csig * a ^ 3 * Real.exp (-0.8 * a) * μM * 4 * 1538 =
              (C3 * Csig * 4 * 1538 * a ^ 3 * μM) * Real.exp (-0.8 * a) := by ring
          rw [h1]
          calc (C3 * Csig * 4 * 1538 * a ^ 3 * μM) * Real.exp (-0.8 * a)
              ≤ (C3 * Csig * 4 * 1538 * a ^ 3 * μM) * (Real.exp 91 * Real.exp (-17 * √a)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = C3 * Csig * 4 * 1538 * Real.exp 91 * a ^ 3 * Real.exp (-17 * √a) * μM := by ring
  -- `(1, 1)` atom bound
  have hatom : f (1, 1) ≤ ENNReal.ofReal (C3 * a ^ 3 * Real.exp (-17 * √a) * μM) := by
    have hmem11 : ((1 : ℝ), (1 : ℝ)) ∈ narOmega := ⟨zero_le_one, zero_le_one, ⟨0, by norm_num⟩⟩
    have h16 := hL16 ha hΦ hmem11
    have hexp : Real.exp (-1.958 * (π * √(2 * a * 1) + π * √(2 * a * 1))) ≤
        Real.exp (-17 * √a) := by
      refine Real.exp_le_exp.mpr ?_
      linarith [atom_11_exponent_gt ha0.le]
    have ha23 : a ^ 2 ≤ a ^ 3 := by nlinarith
    have hbd : |spinEvalT Φ (1, 1)| ≤ C3 * a ^ 3 * Real.exp (-17 * √a) * μM := by
      refine h16.trans ?_
      have h1 : C3 * a ^ 2 * Real.exp (-1.958 * (π * √(2 * a * 1) + π * √(2 * a * 1))) ≤
          C3 * a ^ 3 * Real.exp (-17 * √a) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha23 hC3_pos.le) hexp (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hμM_nn
    exact ENNReal.ofReal_le_ofReal hbd
  -- Total `lintegral` bound
  have htot_enn : ∫⁻ p, f p ∂(sigmaErrAbs a) ≤
      ENNReal.ofReal (C4 * a ^ 3 * Real.exp (-17 * √a) * μM) := by
    rw [lintegral_sigmaErrAbs ha0 hf_meas]
    have htsum : (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal ‖rhoSigTail a 0 E J‖) ≤
        ENNReal.ofReal (Clo * a ^ 3 * Real.exp (-17 * √a) * μM) +
        ENNReal.ofReal (Chi * a ^ 3 * Real.exp (-17 * √a) * μM) := by
      calc _ ≤ ∑' J : ℤ,
              (ENNReal.ofReal Klo * (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
               ENNReal.ofReal (Khi * 4) * ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) :=
            tsum_le_tsum hrow
        _ = (ENNReal.ofReal Klo * ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
            (ENNReal.ofReal (Khi * 4) * ∑' J : ℤ, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ ≤ _ := add_le_add hsum_lo hsum_hi
    calc _ ≤ (ENNReal.ofReal (Clo * a ^ 3 * Real.exp (-17 * √a) * μM) +
              ENNReal.ofReal (Chi * a ^ 3 * Real.exp (-17 * √a) * μM)) +
              ENNReal.ofReal (C3 * a ^ 3 * Real.exp (-17 * √a) * μM) := add_le_add htsum hatom
      _ = ENNReal.ofReal (C4 * a ^ 3 * Real.exp (-17 * √a) * μM) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), hC4_def]
          congr 1; ring
  -- Convert `lintegral` bound to `Integrable` and Bochner integral bound
  have hInt : Integrable (spinEvalT Φ) (sigmaErrAbs a) := by
    refine ⟨hEval_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun p : ℝ × ℝ => ‖spinEvalT Φ p‖ₑ) = f := by
      ext p; simp [f, ← ofReal_norm, Real.norm_eq_abs]
    rw [hcongr]
    exact htot_enn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C4 * a ^ 3 * Real.exp (-17 * √a) * μM),
    ofReal_integral_eq_lintegral_ofReal hInt.abs (Eventually.of_forall fun _ => abs_nonneg _)]
  exact htot_enn

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_sigmaErrAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_sigmaErrAbs

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL17

end FormalResearch.ModularBootstrap.Spin.SpinZ
