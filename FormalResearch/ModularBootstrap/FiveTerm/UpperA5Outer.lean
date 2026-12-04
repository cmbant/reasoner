module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Final
public import FormalResearch.ModularBootstrap.Upper.Membership.Vacuum

/-!
# C14: fixed-gap lobe, band transform, and integrability of the vacuum pairing
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer

open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership

/-- Transfer a `UniformEst` statement across the Virasoro `h0Of`/`xsplitOf` equalities, which hold
for all sufficiently large `c` once `P₀.ν0 ≤ k_tip / 10`. -/
theorem uniformEst_virasoro_transfer {S T : ℝ → ℝ → UpperParams → ℝ → ℝ → Prop}
    (h : UniformEst S)
    (hST : ∀ rs C P c d, 0 < c →
      h0Of virasoroUpperDatum P c d = h0Vir P c d →
      UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c →
      S rs C P c d → T rs C P c d) : UniformEst T := by
  obtain ⟨r₀, hr₀, h⟩ := h
  have hkt := kTip_pos
  refine ⟨r₀, hr₀, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hR,
    fun P₀ hP₀ => ?_⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_left _ _)
  have hP₀' : R.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), hP₀.2⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀'
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P₀ hν
  refine ⟨C, hC, fun P hPP hok Db hDb => ?_⟩
  subst hPP
  obtain ⟨c0, hc0⟩ := h P rfl ⟨hP₀', hok.2.1, hok.2.2⟩ Db hDb
  refine ⟨max (max c0 c1m) (max (2 / P.ν0 + 1) 1), fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcν : 2 / P.ν0 ≤ c := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hc; linarith
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    linarith [(UpperE1.nsplit_ge P.toCutoffParams hcν).1]
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE1.xsplitOf_virasoro P.toCutoffParams c (UpperE1.chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hh0 : h0Of virasoroUpperDatum P c d = h0Vir P c d := h0Of_virasoro P c d hsh hct
  exact hST rs C P c d hcpos hh0 hxsp (hc0 c hc_c0 d hd)

/-- Transfer a `UniformEstBuf` statement across the Virasoro `h0Of`/`xsplitOf` equalities, which hold
for all sufficiently large `c` once `P₀.ν0 ≤ k_tip / 10`. -/
theorem uniformEstBuf_virasoro_transfer {S T : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop}
    (h : UniformEstBuf S)
    (hST : ∀ rs C C' P c d, 0 < c →
      h0Of virasoroUpperDatum P c d = h0Vir P c d →
      UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c →
      S rs C C' P c d → T rs C C' P c d) : UniformEstBuf T := by
  obtain ⟨r₀, hr₀, h⟩ := h
  have hkt := kTip_pos
  refine ⟨r₀, hr₀, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hR,
    fun P₀ hP₀ => ?_⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_left _ _)
  have hP₀' : R.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), hP₀.2⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀'
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P₀ hν
  refine ⟨C, hC, fun P hPP hok => ?_⟩
  subst hPP
  obtain ⟨C', hC', h⟩ := h P rfl ⟨hP₀', hok.2.1, hok.2.2⟩
  refine ⟨C', hC', fun Db hDb => ?_⟩
  obtain ⟨c0, hc0⟩ := h Db hDb
  refine ⟨max (max c0 c1m) (max (2 / P.ν0 + 1) 1), fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcν : 2 / P.ν0 ≤ c := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hc; linarith
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    linarith [(UpperE1.nsplit_ge P.toCutoffParams hcν).1]
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE1.xsplitOf_virasoro P.toCutoffParams c (UpperE1.chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hh0 : h0Of virasoroUpperDatum P c d = h0Vir P c d := h0Of_virasoro P c d hsh hct
  exact hST rs C C' P c d hcpos hh0 hxsp (hc0 c hc_c0 d hd)

/-- The integrable majorant from E9 bounds the absolute value of the signed lobe integral. -/
theorem c14_lobe_bound {u h V : ℝ → ℝ} {a e : ℝ}
    (hint : IntegrableOn (fun t => (|u t| + |h t|) * |V t|) (Ioc 0 a))
    (hbound : ∫ t in Ioc 0 a, (|u t| + |h t|) * |V t| ≤ e) :
    |∫ t in Ioc 0 a, (u t - h t) * V t| ≤ e := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint ?_).trans hbound
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub (u t) (h t)) (abs_nonneg (V t))

/-- General-weight fixed-gap lobe bound (`cts:upper-vac`, `ctu:upper-transfer`):
`E9Of D` contributes an error of order `c'^{-4/3}` after division by `FcOf D`. -/
theorem c14_lobe_ofOf (D : UpperDatum) (h9 : UpperE9.E9Of D) : UniformEst fun rs C P c d =>
    1 ≤ c ∧
    |(∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2),
        (envProfile c (h0Of D P c d) t -
          hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t) * VkerOf D c t) / FcOf D c| ≤
      C * c ^ (-(4 / 3) : ℝ) := by
  obtain ⟨r₀, hr₀, h9⟩ := h9
  refine ⟨r₀, hr₀, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h9⟩ := h9 rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨K, hK, h9⟩ := h9 P₀ hP₀
  refine ⟨max 1 (6 * K ^ 4 / FcConstOf D), le_max_left _ _, fun P hP hPR Db hD => ?_⟩
  obtain ⟨c₀, h9⟩ := h9 P hP hPR Db hD
  refine ⟨max 1 c₀, fun c hc d hd => ?_⟩
  have hc₁ := (le_max_left 1 c₀).trans hc
  have hcpos : 0 < c := zero_lt_one.trans_le hc₁
  obtain ⟨hint, hbound⟩ := h9 c ((le_max_right 1 c₀).trans hc) d hd
  refine ⟨hc₁, ?_⟩
  rw [abs_div, abs_of_pos (FcOf_pos D hcpos)]
  exact ((div_le_div_of_nonneg_right (c14_lobe_bound hint hbound) (FcOf_pos D hcpos).le).trans
    (lobe_over_FcOf D hK hc₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hcpos.le _))

/-- The fixed-gap lobe contributes an error of order `c'^{-4/3}` after division by `FcVir`. -/
theorem c14_lobe_of (h9 : E9) : UniformEst fun rs C P c d =>
    1 ≤ c ∧
    |(∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2),
        (envProfile c (h0Vir P c d) t -
          hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c| ≤
      C * c ^ (-(4 / 3) : ℝ) := by
  have hw : virasoroUpperDatum.prob.w = srcVir.w := rfl
  have h9Of : UpperE9.E9Of virasoroUpperDatum :=
    uniformEst_virasoro_transfer h9 fun _ _ _ _ _ _ hh0 _ h => by
      simpa only [hh0, VkerOf_virasoro, hw] using h
  exact uniformEst_virasoro_transfer (c14_lobe_ofOf virasoroUpperDatum h9Of)
    fun _ _ _ _ _ _ hh0 _ h => by
      simpa only [hh0, VkerOf_virasoro, FcOf_virasoro, hw] using h

/-- General-weight signed band transform bound (`cts:upper-vac`, `ctu:upper-transfer`):
`E3Of D` gives the normalized Hankel contribution on the open ray. -/
theorem c14_band_transform_ofOf (D : UpperDatum) (h3 : UpperE3.E3Of D) : UniformEst fun _ C P c d =>
    1 ≤ c ∧
    |(∫ t in Ioi (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2),
        hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t) / FcOf D c| ≤
      C * c ^ (-(4 / 3) : ℝ) := by
  refine UniformEst.imp h3 ⟨1, fun _ C P c d hc h => ⟨hc, ?_⟩⟩
  have hFc := FcOf_pos D (zero_lt_one.trans_le hc)
  rw [abs_div, abs_of_pos hFc, div_le_iff₀ hFc, ← integral_Ici_eq_integral_Ioi]
  exact h.2.2

/-- E3's signed band integral gives the normalized Hankel contribution on the open ray. -/
theorem c14_band_transform_of (h3 : E3) : UniformEst fun _ C P c d =>
    1 ≤ c ∧
    |(∫ t in Ioi (c / 3 * xsplit P.toCutoffParams c ^ 2),
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) / FcVir c| ≤
      C * c ^ (-(4 / 3) : ℝ) := by
  have hw : virasoroUpperDatum.prob.w = srcVir.w := rfl
  have h3Of : UpperE3.E3Of virasoroUpperDatum :=
    uniformEst_virasoro_transfer h3 fun _ _ P c d _ hh0 hxsp h => by
      obtain ⟨⟨θ, e, h1⟩, h2, h3'⟩ := h
      refine ⟨⟨θ, e, fun x hx => ?_⟩, ?_, ?_⟩
      · have hx' : xsplit P.toCutoffParams c ≤ x := by
          rwa [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx
        obtain ⟨ha, hb, hc'⟩ := h1 x hx'
        refine ⟨ha, hb, ?_⟩
        have hhat : hhatProfOf virasoroUpperDatum P c d x = hhatProf P c d x := by
          unfold hhatProfOf hhatProf; rw [hh0]; rfl
        rw [hhat, hankelAmpOf_virasoro]
        exact hc'
      · simpa only [virasoroUpperDatum_toOuterTipDatum, hxsp, hh0, VkerOf_virasoro, hw] using h2
      · simpa only [virasoroUpperDatum_toOuterTipDatum, hxsp, hh0, VkerOf_virasoro, FcOf_virasoro, hw] using h3'
  exact uniformEst_virasoro_transfer (c14_band_transform_ofOf virasoroUpperDatum h3Of)
    fun _ _ _ _ _ _ hh0 hxsp h => by
      simpa only [virasoroUpperDatum_toOuterTipDatum, hxsp, hh0, VkerOf_virasoro, FcOf_virasoro, hw] using h

/-- General-weight integrability of both terms of the vacuum pairing (`cts:upper-vac`,
`ctu:upper-transfer`), from the continuity and decay clauses of `E5Of D`. -/
theorem c14_pair_integrableOf (D : UpperDatum) (h5 : E5Of D) : UniformEst fun _ _ P c d =>
    IntegrableOn (fun t => envProfile c (h0Of D P c d) t * VkerOf D c t) (Ioi 0) ∧
    IntegrableOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t) (Ioi 0) := by
  refine UniformEst.imp h5 ⟨max 1 (24 * D.prob.totalShift), fun _ _ P c d hc h => ?_⟩
  obtain ⟨C, -, -, hu, hh, hdu, hdh, -⟩ := h
  have hcpos : 0 < c := zero_lt_one.trans_le ((le_max_left _ _).trans hc)
  have hshift : D.prob.totalShift ≤ c / 12 := by
    have h24 : 24 * D.prob.totalShift ≤ c := (le_max_right _ _).trans hc
    linarith [D.prob.totalShift_nonneg]
  exact ⟨integrableOn_mul_cardyV hshift hu (kernelIntegrable_of_decay D.prob.hw hcpos hu hdu),
    integrableOn_mul_cardyV hshift hh (kernelIntegrable_of_decay D.prob.hw hcpos hh hdh)⟩

/-- Both terms of the vacuum pairing are integrable by the continuity and decay clauses of E5. -/
theorem c14_pair_integrable (h5 : E5) : UniformEst fun _ _ P c d =>
    IntegrableOn (fun t => envProfile c (h0Vir P c d) t * Vker c t) (Ioi 0) ∧
    IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) (Ioi 0) := by
  have hw : virasoroUpperDatum.prob.w = srcVir.w := rfl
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
  exact uniformEst_virasoro_transfer (c14_pair_integrableOf virasoroUpperDatum h5Of)
    fun _ _ _ _ _ _ hh0 _ h => by
      simpa only [hh0, VkerOf_virasoro, hw] using h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_lobe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_lobe_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_lobe_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_lobe_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_lobe_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_lobe_of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_band_transform_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_transform_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_band_transform_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_transform_of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_pair_integrableOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_pair_integrableOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer.c14_pair_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_pair_integrable

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Outer
