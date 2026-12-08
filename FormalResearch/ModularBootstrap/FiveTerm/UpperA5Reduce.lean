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

/-- General-weight exact signed-comb band estimate used by C14 (`cts:upper-vac`, `ctu:upper-transfer`). -/
def C14BandOf (D : UpperDatum) (_ C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let s := UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c
  |(∫ t in Ioi (c / 3 * s ^ 2), envProfile c (h0Of D P c d) t * VkerOf D c t) / FcOf D c +
      slitVacuumMain c (yOfX s)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The exact signed-comb band estimate used by C14. -/
def C14Band (_ C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let s := xsplit P.toCutoffParams c
  |(∫ t in Ioi (c / 3 * s ^ 2), envProfile c (h0Vir P c d) t * Vker c t) / FcVir c +
      slitVacuumMain c (yOfX s)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- General-weight signed vacuum pairing in the window, including the first Airy sample
(`cts:upper-vac`, `ctu:upper-transfer`). -/
def C14WindowOf (D : UpperDatum) (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let s := UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c
  |(∫ t in Ioc (c / 3 * (xiStar - rs) ^ 2) (c / 3 * s ^ 2),
      (envProfile c (h0Of D P c d) t -
        hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t) * VkerOf D c t) / FcOf D c +
      d - slitVacuumMain c (yOfX s)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The signed vacuum pairing in the window, including the first Airy sample. -/
def C14Window (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let s := xsplit P.toCutoffParams c
  |(∫ t in Ioc (c / 3 * (xiStar - rs) ^ 2) (c / 3 * s ^ 2),
      (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c +
      d - slitVacuumMain c (yOfX s)| ≤ C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

private theorem c14_vacuum_from_band_window_gen (src : ShiftSource) (h : ℂ → ℂ)
    {W : ℝ → ℝ} {K : ℝ → ℂ} {g1 : ℝ} {G : ℂ → ℂ} (hG : OuterDatum W K g1 G)
    (P : UpperParams) {Fc s rs c d CL CH CB CW : ℝ}
    (hc : Real.exp 1 ≤ c) (hFc : 0 < Fc) (ha : 0 ≤ xiStar - rs) (hab : xiStar - rs ≤ s)
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1)
    (hu : IntegrableOn (fun t => envProfile c h t * src.cardyV (c / 12) t) (Ioi 0))
    (hh : IntegrableOn (fun t => hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t) (Ioi 0))
    (hL : |(∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2), (envProfile c h t -
      hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t) / Fc| ≤
      CL * c ^ (-(4 / 3) : ℝ))
    (hH : |(∫ t in Ioi (c / 3 * s ^ 2),
      hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t) / Fc| ≤
      CH * c ^ (-(4 / 3) : ℝ))
    (hB : |(∫ t in Ioi (c / 3 * s ^ 2), envProfile c h t * src.cardyV (c / 12) t) / Fc +
      slitVacuumMain c (yOfX s)| ≤ CB * (c ^ (-(4 / 3) : ℝ) * Real.log c))
    (hW : |(∫ t in Ioc (c / 3 * (xiStar - rs) ^ 2) (c / 3 * s ^ 2), (envProfile c h t -
      hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t) / Fc +
      d - slitVacuumMain c (yOfX s)| ≤ CW * (c ^ (-(4 / 3) : ℝ) * Real.log c)) :
    0 < Fc ∧
    |(-(src.gVac (c / 12) (upperTest src h c)) / π) / Fc +
      d - c ^ (-(1 / 3) : ℝ) / cStar * combB W K (fDelta G (delta P.toCutoffParams c))| ≤
      (CL + CH + CB + CW + (alphaTip / 2 + 25 * alphaC) * P.Kδ / cStar) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc₀ := (Real.exp_pos (1 : ℝ)).trans_le hc
  have hlog : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc₀).mpr hc
  let p := c ^ (-(4 / 3) : ℝ)
  have hp : 0 < p := Real.rpow_pos_of_pos hc₀ _
  let a := c / 3 * (xiStar - rs) ^ 2
  let b := c / 3 * s ^ 2
  have ha' : 0 ≤ a := by unfold a; positivity
  have hab' : a ≤ b :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (by positivity)
  let m := c ^ (-(1 / 3) : ℝ) / cStar
  have hm : m ≠ 0 := by unfold m; exact div_ne_zero (Real.rpow_pos_of_pos hc₀ _).ne' cStar_pos.ne'
  let J := slitVacuumMain c (yOfX s)
  have hLraw : |∫ t in Ioc 0 a, (envProfile c h t -
      hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t| ≤ (CL * p) * Fc := by
    rw [abs_div, abs_of_pos hFc] at hL
    exact (div_le_iff₀ hFc).mp hL
  have hHraw : |∫ t in Ioi b, hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t| ≤
      (CH * p) * Fc := by
    rw [abs_div, abs_of_pos hFc] at hH
    exact (div_le_iff₀ hFc).mp hH
  have hJ : m * (J / m) = J := by field_simp
  have hnegJ : m * (-J / m) = -J := by field_simp
  have hB' : |(∫ t in Ioi b, envProfile c h t * src.cardyV (c / 12) t) / Fc -
        m * (-J / m)| ≤ CB * (p * Real.log c) := by
    rw [hnegJ, sub_neg_eq_add]
    exact hB
  have hW' : |(∫ t in Ioc a b, (envProfile c h t -
        hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t) / Fc +
        d - m * (J / m)| ≤ CW * (p * Real.log c) := by
    rw [hJ]
    exact hW
  have hfp : |J / m + -J / m - 0| ≤ 0 := by rw [neg_div, add_neg_cancel, sub_zero, abs_zero]
  have hsplit := c14_assembly_gen src h hFc hc₀ ha' hab' hu hh (-J / m) (J / m) 0
    _ _ _ _ 0 hLraw hHraw hB' hW' hfp
  simp only [mul_zero, sub_zero, add_zero, mul_div_cancel_right₀ _ hFc.ne'] at hsplit
  have hCL : 0 ≤ CL * p := (abs_nonneg _).trans hL
  have hCH : 0 ≤ CH * p := (abs_nonneg _).trans hH
  have hleft := mul_le_mul_of_nonneg_left hlog hCL
  have hright := mul_le_mul_of_nonneg_left hlog hCH
  have hBsmall := c14_combB_smallOf hG hc₀ hδ₀ hδ₁
  refine ⟨hFc, (abs_sub ..).trans ?_⟩
  change |(-(src.gVac (c / 12) (upperTest src h c)) / π) / Fc + d| +
    |m * combB W K (fDelta G (delta P.toCutoffParams c))| ≤ _
  change |(-(src.gVac (c / 12) (upperTest src h c)) / π) / Fc + d| ≤
    CL * p + CH * p + CB * (p * Real.log c) + CW * (p * Real.log c) at hsplit
  change |m * combB W K (fDelta G (delta P.toCutoffParams c))| ≤
    ((alphaTip / 2 + 25 * alphaC) * P.Kδ / cStar) * (p * Real.log c) at hBsmall
  linarith only [hsplit, hleft, hright, hBsmall]

/-- General-weight pointwise C14 assembly with the two normalized slit approximations
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem c14_vacuum_from_band_windowOf (D : UpperDatum)
    (hG : OuterDatum D.Wslit (KedgeW D.prob.w) D.g1 D.Gout)
    (P : UpperParams) {rs c d CL CH CB CW : ℝ}
    (hc : Real.exp 1 ≤ c) (ha : 0 ≤ xiStar - rs)
    (hab : xiStar - rs ≤ UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1)
    (hu : IntegrableOn (fun t => envProfile c (h0Of D P c d) t * VkerOf D c t) (Ioi 0))
    (hh : IntegrableOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t) (Ioi 0))
    (hL : |(∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2), (envProfile c (h0Of D P c d) t -
      hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t) * VkerOf D c t) / FcOf D c| ≤
      CL * c ^ (-(4 / 3) : ℝ))
    (hH : |(∫ t in Ioi (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2),
      hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t) / FcOf D c| ≤
      CH * c ^ (-(4 / 3) : ℝ))
    (hB : C14BandOf D rs CB P c d) (hW : C14WindowOf D rs CW P c d) :
    0 < FcOf D c ∧
    |(-((srcOf D).gVac (c / 12) (upperTest (srcOf D) (h0Of D P c d) c)) / π) / FcOf D c +
      d - c ^ (-(1 / 3) : ℝ) / cStar *
        combB D.Wslit (KedgeW D.prob.w) (fDelta D.Gout (delta P.toCutoffParams c))| ≤
      (CL + CH + CB + CW + (alphaTip / 2 + 25 * alphaC) * P.Kδ / cStar) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  by
    have e : VkerOf D c = (srcOf D).cardyV (c / 12) :=
      funext fun t => (Mixtures.ofProblem_cardyV D.prob _ t).symm
    unfold C14BandOf at hB
    unfold C14WindowOf at hW
    rw [e] at hu hh hL hH hB hW
    exact c14_vacuum_from_band_window_gen (srcOf D) (h0Of D P c d) hG P hc
      (FcOf_pos D ((Real.exp_pos (1 : ℝ)).trans_le hc)) ha hab hδ₀ hδ₁ hu hh hL hH hB hW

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
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  c14_vacuum_from_band_window_gen srcVir (h0Vir P c d) (g1Out_eq_g1Vir ▸ gout_outerDatum_g1Out) P hc
    (FcVir_pos ((Real.exp_pos (1 : ℝ)).trans_le hc)) ha hab hδ₀ hδ₁ hu hh hL hH hB hW

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce.c14_vacuum_from_band_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum_from_band_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce.c14_vacuum_from_band_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum_from_band_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce
