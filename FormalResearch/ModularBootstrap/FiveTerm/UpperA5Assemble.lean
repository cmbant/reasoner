module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Shell

/-!
# C14: uniform vacuum assembly from the window estimate
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble

open UpperDesign UpperA5Outer UpperA5Reduce UpperA5Band OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Mixtures

/-- The concrete C14 field at a single admissible charge and first-site correction. -/
def C14Vacuum (CV : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  0 < FcVir c ∧
    |(-(srcVir.gVac (c / 12) (upperTest srcVir (h0Vir P c d) c)) / π) / FcVir c + d -
        c ^ (-(1 / 3) : ℝ) / cStar * combB Wslit Kedge (fDelta Gout (delta P.toCutoffParams c))| ≤
      CV * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The quantitative vacuum expansion follows from the signed window estimate,
with a common admissible range and with `CV` chosen before `D`. -/
theorem c14_vacuum_of_window (h1 : E1) (h3 : E3) (h5 : E5) (h6 : E6) (h9 : E9)
    (hwin : UniformEstBuf fun rs _ C P c d => C14Window rs C P c d) :
    UniformEstBuf fun _ _ CV P c d => C14Vacuum CV P c d := by
  have hout := UniformEst.and (c14_lobe_of h9) (c14_band_transform_of h3)
    (fun _ _ _ _ c _ hc _ hCD ⟨h, hb⟩ =>
      ⟨h, hb.trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) _))⟩)
    (fun _ _ _ _ c _ hc _ hCD ⟨h, hb⟩ =>
      ⟨h, hb.trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) _))⟩)
  have hout' := UniformEst.and hout (c14_pair_integrable h5)
    (fun _ _ _ _ c _ hc _ hCD ⟨⟨h, hl⟩, ⟨h', hh⟩⟩ =>
      let hmul := mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) (-(4 / 3) : ℝ))
      ⟨⟨h, hl.trans hmul⟩, ⟨h', hh.trans hmul⟩⟩)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  have hbw := UpperE8.UniformEstBuf.and (c14_comb_band_of h1 h5 h6) hwin
    (fun rs _ C _ C' P c d hc _ _ _ hCC' hb => by
      unfold C14Band at hb ⊢
      exact hb.trans (mul_le_mul_of_nonneg_right hCC'
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hc) _) (Real.log_nonneg hc))))
    (fun rs _ C _ C' P c d hc _ _ _ hCC' hw => by
      unfold C14Window at hw ⊢
      exact hw.trans (mul_le_mul_of_nonneg_right hCC'
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hc) _) (Real.log_nonneg hc))))
  have hall := UpperE8.UniformEstBuf.and (UpperE8.UniformEst.toBuf hout') hbw
    (fun _ _ _ _ _ _ c _ hc _ hCD _ _ ⟨⟨⟨h, hl⟩, ⟨h', hh⟩⟩, hi⟩ =>
      let hmul := mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) (-(4 / 3) : ℝ))
      ⟨⟨⟨h, hl.trans hmul⟩, ⟨h', hh.trans hmul⟩⟩, hi⟩)
    (fun rs _ C _ C' P c d hc _ _ _ hCC' ⟨hb, hw⟩ => by
      unfold C14Band at hb ⊢
      unfold C14Window at hw ⊢
      have hmul := mul_le_mul_of_nonneg_right hCC'
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hc) (-(4 / 3) : ℝ)) (Real.log_nonneg hc))
      exact ⟨hb.trans hmul, hw.trans hmul⟩)
  obtain ⟨r₀, hr₀, hall⟩ := hall
  refine ⟨min r₀ xiStar, lt_min hr₀ xiStar_pos, fun rs hrs hsr => ?_⟩
  have hrsξ : rs ≤ xiStar := hsr.trans (min_le_right _ _)
  obtain ⟨R₀, hR₀, hall⟩ := hall rs hrs (hsr.trans (min_le_left _ _))
  let R : ParamRange := { R₀ with ν0max := min R₀.ν0max (kTip / 10) }
  have hk := kTip_pos
  refine ⟨R, lt_min hR₀ (by positivity), fun P₀ hP₀ => ?_⟩
  have hP₀' : R₀.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hall⟩ := hall P₀ hP₀'
  obtain ⟨r, hr, cg, -, hgap⟩ := UpperE1.xsplit_ge P₀ hν
  refine ⟨C, hC, fun P hP hPR => ?_⟩
  have hPR' : R₀.ok P := ⟨hP ▸ hP₀', hPR.2⟩
  obtain ⟨C', hC', hall⟩ := hall P hP hPR'
  let CV := C + C + C' + C' + (alphaTip / 2 + 25 * alphaC) * P.Kδ / cStar
  have hCV : 0 ≤ CV := by
    unfold CV
    have := alphaTip_pos
    have := alphaC_pos
    have := cStar_pos
    have := P.Kδ_pos
    have : 0 ≤ C := zero_le_one.trans hC
    positivity
  refine ⟨CV, hCV, fun D hD => ?_⟩
  obtain ⟨ct, hall⟩ := hall D hD
  classical
  let limits : Finset ℝ := {ct, cg, Real.exp 1, (16 * P.Kδ) ^ 2 + 1}
  have hne : limits.Nonempty := ⟨ct, by simp [limits]⟩
  refine ⟨limits.max' hne, fun c hc d hd => ?_⟩
  have large : ∀ m ∈ limits, m ≤ c := fun m hm => (Finset.le_max' _ _ hm).trans hc
  obtain ⟨⟨⟨⟨-, hl⟩, ⟨-, hh⟩⟩, hu, hhi⟩, hb, hw⟩ :=
    hall c (large ct (by simp [limits])) d hd
  have hexp : Real.exp 1 ≤ c := large _ (by simp [limits])
  have hc' : 1 < c := (Real.one_lt_exp_iff.2 zero_lt_one).trans_le hexp
  have hlarge : (16 * P.Kδ) ^ 2 + 1 ≤ c := large _ (by simp [limits])
  have hδ₀ := UpperE1.delta_pos P.toCutoffParams hc'
  have hδ₁ := (UpperE1.delta_lt_quarter P.toCutoffParams hlarge).trans (by norm_num : (1 : ℝ) / 4 < 1)
  have hg : xiStar + r ≤ xsplit P.toCutoffParams c := hP.symm ▸ hgap c (large cg (by simp [limits]))
  have hab : xiStar - rs ≤ xsplit P.toCutoffParams c := by linarith only [hg, hr, hrs]
  exact c14_vacuum_from_band_window P hexp (sub_nonneg.mpr hrsξ) hab hδ₀ hδ₁ hu hhi hl hh hb hw

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble.c14_vacuum_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum_of_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble
