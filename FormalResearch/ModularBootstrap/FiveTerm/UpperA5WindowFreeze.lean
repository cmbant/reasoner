module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad

/-! Freezing the small Cardy, Jacobian, and smooth E7 factors against a signed integral. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFreeze

theorem window_multiplier_remainder {r h e : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hh : |h| ≤ r) (he : |e| ≤ r) :
    |(1 + h) * Real.exp e - 1 - (h + e)| ≤ 3 * r ^ 2 := by
  rw [show (1 + h) * Real.exp e - 1 - (h + e) =
    (1 + h) * (Real.exp e - 1 - e) + h * e by ring]
  have hplus : |1 + h| ≤ 2 := by
    have hh' := (abs_add_le (1 : ℝ) h).trans (add_le_add le_rfl (hh.trans hr1))
    rw [abs_one] at hh'
    norm_num at hh'
    exact hh'
  have he₂ : e ^ 2 ≤ r ^ 2 := by rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
  have hex := (Real.abs_exp_sub_one_sub_id_le (he.trans hr1)).trans he₂
  calc
    _ ≤ |(1 + h) * (Real.exp e - 1 - e)| + |h * e| := abs_add_le _ _
    _ ≤ 2 * r ^ 2 + r * r := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hplus hex (abs_nonneg _) (by norm_num))
        (mul_le_mul hh he (abs_nonneg _) hr)
    _ = _ := by ring

/-- A uniform quadratic remainder and the weighted E7 variation control the
prefactor error. The frozen part multiplies the signed window integral. -/
theorem freeze_signed_window {lo hi x₀ r M S T V X ℓ : ℝ} (hlo : lo ≤ hi) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ)
    {A W J H Esm Xi : ℝ → ℝ}
    (hA : ContinuousOn A (Icc lo hi)) (hW : ContinuousOn W (Icc lo hi))
    (hJ : ContinuousOn J (Icc lo hi)) (hH : ContinuousOn H (Icc lo hi))
    (hE : ContinuousOn Esm (Icc lo hi)) (hX : ContinuousOn Xi (Icc lo hi))
    (hJ0 : ∀ x ∈ Icc lo hi, 0 ≤ J x) (hAb : ∀ x ∈ Icc lo hi, |A x| ≤ M)
    (hHb : ∀ x ∈ Icc lo hi, |H x| ≤ r) (hEb : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤ r)
    (hvar : ∀ x ∈ Icc lo hi, |H x + Esm x - (H x₀ + Esm x₀)| ≤ ℓ * |x - x₀|)
    (hs : |∫ x in lo..hi, A x * W x * J x| ≤ S)
    (ht : (∫ x in lo..hi, |W x| * J x) ≤ T)
    (hv : (∫ x in lo..hi, |W x| * J x * |x - x₀|) ≤ V)
    (hx : (∫ x in lo..hi, |W x| * J x * |Xi x - Xi x₀|) ≤ X) :
    |(∫ x in lo..hi, A x * W x * J x * ((1 + H x) * Real.exp (Esm x + Xi x))) -
      ∫ x in lo..hi, A x * W x * J x| ≤
      |H x₀ + Esm x₀ + Xi x₀| * S + M * (ℓ * V + X + 3 * r ^ 2 * T) := by
  let F : ℝ → ℝ := fun x => A x * W x * J x
  let k := H x₀ + Esm x₀ + Xi x₀
  let G : ℝ → ℝ := fun x => (1 + H x) * Real.exp (Esm x + Xi x)
  let P : ℝ → ℝ := fun x => F x * (G x - 1 - k)
  let g0 : ℝ → ℝ := fun x => |W x| * J x
  let g1 : ℝ → ℝ := fun x => |W x| * J x * |x - x₀|
  let g2 : ℝ → ℝ := fun x => |W x| * J x * |Xi x - Xi x₀|
  have hFi : IntervalIntegrable F volume lo hi := ((hA.mul hW).mul hJ).intervalIntegrable_of_Icc hlo
  have hGc : ContinuousOn G (Icc lo hi) :=
    (continuousOn_const.add hH).mul (Real.continuous_exp.comp_continuousOn (hE.add hX))
  have hGi : IntervalIntegrable (fun x => F x * G x) volume lo hi :=
    (((hA.mul hW).mul hJ).mul hGc).intervalIntegrable_of_Icc hlo
  have hPi : IntervalIntegrable P volume lo hi :=
    (((hA.mul hW).mul hJ).mul ((hGc.sub continuousOn_const).sub continuousOn_const)).intervalIntegrable_of_Icc hlo
  have hg0 : IntervalIntegrable g0 volume lo hi :=
    (hW.abs.mul hJ).intervalIntegrable_of_Icc hlo
  have hg1 : IntervalIntegrable g1 volume lo hi :=
    ((hW.abs.mul hJ).mul ((continuous_id.sub continuous_const).abs.continuousOn)).intervalIntegrable_of_Icc hlo
  have hg2 : IntervalIntegrable g2 volume lo hi :=
    ((hW.abs.mul hJ).mul ((hX.sub continuousOn_const).abs)).intervalIntegrable_of_Icc hlo
  have hlin : (∫ x in lo..hi, F x * G x) - ∫ x in lo..hi, F x =
      k * (∫ x in lo..hi, F x) + ∫ x in lo..hi, P x := by
    rw [← intervalIntegral.integral_sub hGi hFi,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hFi.const_mul k) hPi]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [P]
    ring
  have hpoint (x : ℝ) (hx' : x ∈ Icc lo hi) : |G x - 1 - k| ≤
      ℓ * |x - x₀| + |Xi x - Xi x₀| + 3 * r ^ 2 := by
    rw [show G x - 1 - k = (H x + Esm x - (H x₀ + Esm x₀)) + (Xi x - Xi x₀) +
      (G x - 1 - (H x + (Esm x + Xi x))) by dsimp only [k]; ring]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (hvar x hx') le_rfl))
        (window_multiplier_remainder hr hr1 (hHb x hx') (hEb x hx')))
  have hPbd : |∫ x in lo..hi, P x| ≤ M * (ℓ * V + X + 3 * r ^ 2 * T) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hlo
      (f := P) (g := fun x => M * (ℓ * g1 x + g2 x + (3 * r ^ 2) * g0 x))
      (Filter.Eventually.of_forall fun x hx' => by
        have hxm : x ∈ Icc lo hi := ⟨hx'.1.le, hx'.2⟩
        have hpos : 0 ≤ |W x| * J x := mul_nonneg (abs_nonneg _) (hJ0 x hxm)
        rw [Real.norm_eq_abs]
        dsimp only [P, F, g0, g1, g2]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hJ0 x hxm),
          show |A x| * |W x| * J x * |G x - 1 - k| = |A x| * (|W x| * J x * |G x - 1 - k|) by ring]
        calc
          _ ≤ M * (|W x| * J x *
            (ℓ * |x - x₀| + |Xi x - Xi x₀| + 3 * r ^ 2)) :=
              mul_le_mul (hAb x hxm) (mul_le_mul_of_nonneg_left (hpoint x hxm) hpos) (by positivity) hM
          _ = _ := by ring)
      ((((hg1.const_mul ℓ).add hg2).add (hg0.const_mul (3 * r ^ 2))).const_mul M)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hg1.const_mul ℓ).add hg2) (hg0.const_mul (3 * r ^ 2)),
      intervalIntegral.integral_add (hg1.const_mul ℓ) hg2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv hℓ) hx) (mul_le_mul_of_nonneg_left ht (by positivity))) hM)
  change |(∫ x in lo..hi, F x * G x) - ∫ x in lo..hi, F x| ≤ _
  rw [hlin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hPbd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFreeze.freeze_signed_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms freeze_signed_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFreeze.window_multiplier_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_multiplier_remainder

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowFreeze
