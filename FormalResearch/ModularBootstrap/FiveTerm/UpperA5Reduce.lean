module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit

/-!
# C14: assembly once the band and window have been matched to the slit primitives
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce

open UpperDesign UpperA5Slit OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Mixtures

/-- The exact signed-comb band estimate used by C14. -/
def C14Band (_ C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let s := xsplit P.toCutoffParams c
  |(∫ t in Ioi (c / 3 * s ^ 2), envProfile c (h0Vir P c d) t * Vker c t) / FcVir c +
      slitVacuumMain c (yOfX s)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The signed vacuum pairing in the window, including the first Airy sample. -/
def C14Window (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let s := xsplit P.toCutoffParams c
  |(∫ t in Ioc (c / 3 * (xiStar - rs) ^ 2) (c / 3 * s ^ 2),
      (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c +
      d - slitVacuumMain c (yOfX s)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- Pointwise C14 assembly with the two normalized slit approximations. -/
theorem c14_vacuum_from_band_window (P : UpperParams) {rs c d CL CH CB CW : ℝ}
    (hc : Real.exp 1 ≤ c) (ha : 0 ≤ xiStar - rs) (hab : xiStar - rs ≤ xsplit P.toCutoffParams c)
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1)
    (hu : IntegrableOn (fun t => envProfile c (h0Vir P c d) t * Vker c t) (Ioi 0))
    (hh : IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) (Ioi 0))
    (hL : |(∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2), (envProfile c (h0Vir P c d) t -
      hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c| ≤
      CL * c ^ (-(4 / 3) : ℝ))
    (hH : |(∫ t in Ioi (c / 3 * xsplit P.toCutoffParams c ^ 2),
      hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) / FcVir c| ≤
      CH * c ^ (-(4 / 3) : ℝ))
    (hB : C14Band rs CB P c d) (hW : C14Window rs CW P c d) :
    0 < FcVir c ∧
    |(-(srcVir.gVac (c / 12) (upperTest srcVir (h0Vir P c d) c)) / π) / FcVir c +
      d - c ^ (-(1 / 3) : ℝ) / cStar * combB Wslit Kedge (fDelta Gout (delta P.toCutoffParams c))| ≤
      (CL + CH + CB + CW + (alphaTip / 2 + 25 * alphaC) * P.Kδ / cStar) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc₀ := (Real.exp_pos (1 : ℝ)).trans_le hc
  have hFc := FcVir_pos hc₀
  have hlog : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc₀).mpr hc
  let p := c ^ (-(4 / 3) : ℝ)
  have hp : 0 < p := Real.rpow_pos_of_pos hc₀ _
  let a := c / 3 * (xiStar - rs) ^ 2
  let b := c / 3 * xsplit P.toCutoffParams c ^ 2
  have ha' : 0 ≤ a := by unfold a; positivity
  have hab' : a ≤ b :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (by positivity)
  let m := c ^ (-(1 / 3) : ℝ) / cStar
  have hm : m ≠ 0 := by unfold m; exact div_ne_zero (Real.rpow_pos_of_pos hc₀ _).ne' cStar_pos.ne'
  let J := slitVacuumMain c (yOfX (xsplit P.toCutoffParams c))
  have hLraw : |∫ t in Ioc 0 a, (envProfile c (h0Vir P c d) t -
      hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t| ≤ (CL * p) * FcVir c := by
    rw [abs_div, abs_of_pos hFc] at hL
    exact (div_le_iff₀ hFc).mp hL
  have hHraw : |∫ t in Ioi b, hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t| ≤
      (CH * p) * FcVir c := by
    rw [abs_div, abs_of_pos hFc] at hH
    exact (div_le_iff₀ hFc).mp hH
  have hJ : m * (J / m) = J := by field_simp
  have hnegJ : m * (-J / m) = -J := by field_simp
  have hB' : |(∫ t in Ioi b, envProfile c (h0Vir P c d) t * Vker c t) / FcVir c -
        m * (-J / m)| ≤ CB * (p * Real.log c) := by
    rw [hnegJ, sub_neg_eq_add]
    exact hB
  have hW' : |(∫ t in Ioc a b, (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c +
        d - m * (J / m)| ≤ CW * (p * Real.log c) := by
    rw [hJ]
    exact hW
  have hfp : |J / m + -J / m - 0| ≤ 0 := by rw [neg_div, add_neg_cancel, sub_zero, abs_zero]
  have hsplit := c14_assembly P hc₀ ha' hab' hu hh (-J / m) (J / m) 0
    _ _ _ _ 0 hLraw hHraw hB' hW' hfp
  simp only [mul_zero, sub_zero, add_zero, mul_div_cancel_right₀ _ hFc.ne'] at hsplit
  have hCL : 0 ≤ CL * p := (abs_nonneg _).trans hL
  have hCH : 0 ≤ CH * p := (abs_nonneg _).trans hH
  have hleft := mul_le_mul_of_nonneg_left hlog hCL
  have hright := mul_le_mul_of_nonneg_left hlog hCH
  have hBsmall := c14_combB_small hc₀ hδ₀ hδ₁
  refine ⟨hFc, (abs_sub ..).trans ?_⟩
  change |(-(srcVir.gVac (c / 12) (upperTest srcVir (h0Vir P c d) c)) / π) / FcVir c + d| +
    |m * combB Wslit Kedge (fDelta Gout (delta P.toCutoffParams c))| ≤ _
  change |(-(srcVir.gVac (c / 12) (upperTest srcVir (h0Vir P c d) c)) / π) / FcVir c + d| ≤
    CL * p + CH * p + CB * (p * Real.log c) + CW * (p * Real.log c) at hsplit
  change |m * combB Wslit Kedge (fDelta Gout (delta P.toCutoffParams c))| ≤
    ((alphaTip / 2 + 25 * alphaC) * P.Kδ / cStar) * (p * Real.log c) at hBsmall
  linarith only [hsplit, hleft, hright, hBsmall]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce.c14_vacuum_from_band_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum_from_band_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce
