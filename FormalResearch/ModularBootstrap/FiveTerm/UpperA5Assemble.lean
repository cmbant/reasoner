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

/-- General-weight concrete C14 field at a single admissible charge and first-site correction
(`cts:upper-vac`, `ctu:upper-transfer`). -/
def C14VacuumOf (D : UpperDatum) (CV : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  0 < FcOf D c ∧
    |(-((srcOf D).gVac (c / 12) (upperTest (srcOf D) (h0Of D P c d) c)) / π) / FcOf D c + d -
        c ^ (-(1 / 3) : ℝ) / cStar *
          combB D.Wslit (KedgeW D.prob.w) (fDelta D.Gout (delta P.toCutoffParams c))| ≤
      CV * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The concrete C14 field at a single admissible charge and first-site correction. -/
def C14Vacuum (CV : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  0 < FcVir c ∧
    |(-(srcVir.gVac (c / 12) (upperTest srcVir (h0Vir P c d) c)) / π) / FcVir c + d -
        c ^ (-(1 / 3) : ℝ) / cStar * combB Wslit Kedge (fDelta Gout (delta P.toCutoffParams c))| ≤
      CV * (c ^ (-(4 / 3) : ℝ) * Real.log c)

private theorem c14_vacuum_of_window_coreOf (D : UpperDatum)
    (hG : OuterDatum D.Wslit (KedgeW D.prob.w) D.g1 D.Gout)
    (h3 : UpperE3.E3Of D) (h5 : E5Of D) (h9 : UpperE9.E9Of D)
    (hband : UniformEstBuf fun rs _ C P c d => C14BandOf D rs C P c d)
    (hwin : UniformEstBuf fun rs _ C P c d => C14WindowOf D rs C P c d) :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf D CV P c d := by
  have hout := UniformEst.and (c14_lobe_ofOf D h9) (c14_band_transform_ofOf D h3)
    (fun _ _ _ _ c _ hc _ hCD ⟨h, hb⟩ =>
      ⟨h, hb.trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) _))⟩)
    (fun _ _ _ _ c _ hc _ hCD ⟨h, hb⟩ =>
      ⟨h, hb.trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) _))⟩)
  have hout' := UniformEst.and hout (c14_pair_integrableOf D h5)
    (fun _ _ _ _ c _ hc _ hCD ⟨⟨h, hl⟩, ⟨h', hh⟩⟩ =>
      let hmul := mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) (-(4 / 3) : ℝ))
      ⟨⟨h, hl.trans hmul⟩, ⟨h', hh.trans hmul⟩⟩)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  have hbw := UpperE8.UniformEstBuf.and hband hwin
    (fun rs _ C _ C' P c d hc _ _ _ hCC' hb => by
      unfold C14BandOf at hb ⊢
      exact hb.trans (mul_le_mul_of_nonneg_right hCC'
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hc) _) (Real.log_nonneg hc))))
    (fun rs _ C _ C' P c d hc _ _ _ hCC' hw => by
      unfold C14WindowOf at hw ⊢
      exact hw.trans (mul_le_mul_of_nonneg_right hCC'
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hc) _) (Real.log_nonneg hc))))
  have hall := UpperE8.UniformEstBuf.and (UpperE8.UniformEst.toBuf hout') hbw
    (fun _ _ _ _ _ _ c _ hc _ hCD _ _ ⟨⟨⟨h, hl⟩, ⟨h', hh⟩⟩, hi⟩ =>
      let hmul := mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (zero_le_one.trans hc) (-(4 / 3) : ℝ))
      ⟨⟨⟨h, hl.trans hmul⟩, ⟨h', hh.trans hmul⟩⟩, hi⟩)
    (fun rs _ C _ C' P c d hc _ _ _ hCC' ⟨hb, hw⟩ => by
      unfold C14BandOf at hb ⊢
      unfold C14WindowOf at hw ⊢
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
  obtain ⟨r, hr, cg, -, hgap⟩ := UpperE1.xsplit_geOf D.toOuterTipDatum P₀ hν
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
  refine ⟨CV, hCV, fun Db hD => ?_⟩
  obtain ⟨ct, hall⟩ := hall Db hD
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
  have hg : xiStar + r ≤ UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c :=
    hP.symm ▸ hgap c (large cg (by simp [limits]))
  have hab : xiStar - rs ≤ UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c := by
    linarith only [hg, hr, hrs]
  exact c14_vacuum_from_band_windowOf D hG P hexp (sub_nonneg.mpr hrsξ) hab hδ₀ hδ₁ hu hhi hl hh hb hw

/-- General-weight quantitative vacuum expansion from the signed window estimate
(`cts:upper-vac`, `ctu:upper-transfer`), with a common admissible range and with `CV`
chosen before `D`. -/
theorem c14_vacuum_of_windowOf (D : UpperDatum)
    (hG : OuterDatum D.Wslit (KedgeW D.prob.w) D.g1 D.Gout)
    (h1 : UpperE1.E1Of D) (h3 : UpperE3.E3Of D) (h5 : E5Of D)
    (h6 : UpperE6.E6Of D) (h9 : UpperE9.E9Of D)
    (hwin : UniformEstBuf fun rs _ C P c d => C14WindowOf D rs C P c d) :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf D CV P c d :=
  c14_vacuum_of_window_coreOf D hG h3 h5 h9 (c14_comb_band_ofOf D h1 h5 h6) hwin

/-- The quantitative vacuum expansion follows from the signed window estimate,
with a common admissible range and with `CV` chosen before `D`. -/
theorem c14_vacuum_of_window (h1 : E1) (h3 : E3) (h5 : E5) (h6 : E6) (h9 : E9)
    (hwin : UniformEstBuf fun rs _ C P c d => C14Window rs C P c d) :
    UniformEstBuf fun _ _ CV P c d => C14Vacuum CV P c d := by
  have hK1 : KedgeW virasoroUpperDatum.prob.w = Kedge := by
    funext y
    simp [KedgeW, virasoroUpperDatum_prob, Crossing.virasoroProblem_w]
  have hW : virasoroUpperDatum.Wslit = Wslit := rfl
  have hGeq : virasoroUpperDatum.Gout = Gout := rfl
  have hg1 : virasoroUpperDatum.g1 = g1Vir := rfl
  have hG_vir : OuterDatum virasoroUpperDatum.Wslit (KedgeW virasoroUpperDatum.prob.w)
      virasoroUpperDatum.g1 virasoroUpperDatum.Gout := by
    rw [hK1, hW, hGeq, hg1]
    exact g1Out_eq_g1Vir ▸ gout_outerDatum_g1Out
  have hw : virasoroUpperDatum.prob.w = srcVir.w := rfl
  have h3Of : UpperE3.E3Of virasoroUpperDatum :=
    uniformEst_virasoro_transfer h3 fun _ _ P c d _ hh0 hxsp h => by
      obtain ⟨⟨θ, e, h1'⟩, h2', h3'⟩ := h
      refine ⟨⟨θ, e, fun x hx => ?_⟩, ?_, ?_⟩
      · have hx' : xsplit P.toCutoffParams c ≤ x := by
          rwa [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx
        obtain ⟨ha, hb, hc'⟩ := h1' x hx'
        refine ⟨ha, hb, ?_⟩
        have hhat : hhatProfOf virasoroUpperDatum P c d x = hhatProf P c d x := by
          unfold hhatProfOf hhatProf; rw [hh0]; rfl
        rw [hhat, hankelAmpOf_virasoro]
        exact hc'
      · simpa only [virasoroUpperDatum_toOuterTipDatum, hxsp, hh0, VkerOf_virasoro, hw] using h2'
      · simpa only [virasoroUpperDatum_toOuterTipDatum, hxsp, hh0, VkerOf_virasoro, FcOf_virasoro, hw] using h3'
  have h5Of : E5Of virasoroUpperDatum :=
    uniformEst_virasoro_transfer h5 fun _ _ P c d _ hh0 _ h => by
      obtain ⟨C, hC, hbd, hcu, hch, hdu, hdh, hst⟩ := h
      refine ⟨C, hC, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hu : uProfOf virasoroUpperDatum P c d x = uProf P c d x := by
          unfold uProfOf uProf; rw [hh0]
        have hh : hhatProfOf virasoroUpperDatum P c d x = hhatProf P c d x := by
          unfold hhatProfOf hhatProf; rw [hh0]; rfl
        rw [hu, hh]; exact hbd x hx
      · simpa only [hh0] using hcu
      · simpa only [hh0, hw] using hch
      · simpa only [hh0] using hdu
      · simpa only [hh0, hw] using hdh
      · simpa only [hh0] using hst
  have h9Of : UpperE9.E9Of virasoroUpperDatum :=
    uniformEst_virasoro_transfer h9 fun _ _ _ _ _ _ hh0 _ h => by
      simpa only [hh0, VkerOf_virasoro, hw] using h
  have hbandOf : UniformEstBuf fun rs _ C P c d => C14BandOf virasoroUpperDatum rs C P c d :=
    uniformEstBuf_virasoro_transfer (c14_comb_band_of h1 h5 h6) fun _ _ _ _ _ _ _ hh0 hxsp h => by
      simpa only [C14BandOf, C14Band, virasoroUpperDatum_toOuterTipDatum, hxsp, hh0,
        VkerOf_virasoro, FcOf_virasoro] using h
  have hwinOf : UniformEstBuf fun rs _ C P c d => C14WindowOf virasoroUpperDatum rs C P c d :=
    uniformEstBuf_virasoro_transfer hwin fun _ _ _ _ _ _ _ hh0 hxsp h => by
      simpa only [C14WindowOf, C14Window, virasoroUpperDatum_toOuterTipDatum, hxsp, hh0,
        VkerOf_virasoro, FcOf_virasoro, hw] using h
  exact uniformEstBuf_virasoro_transfer
    (c14_vacuum_of_window_coreOf virasoroUpperDatum hG_vir h3Of h5Of h9Of hbandOf hwinOf)
    fun _ _ _ _ _ _ _ hh0 _ h => by
      simpa only [C14VacuumOf, C14Vacuum, hK1, hW, hGeq, srcOf_virasoro, hh0, FcOf_virasoro] using h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble.c14_vacuum_of_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum_of_windowOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble.c14_vacuum_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum_of_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble
