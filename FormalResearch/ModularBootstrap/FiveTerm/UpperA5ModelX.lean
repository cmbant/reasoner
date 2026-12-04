module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCov
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartReal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-! # A5 step (3.1): the model sum against the physical weight (`cts:upper-vac`,
`ctu:upper-transfer`)

`|Σ_{n=2}^N w^{(D,T)}(χ̃^{(D)}_n) Π_n^{(D)}(0) - ∫_{χ̃^{(D)}(T_1)}^{χ̃^{(D)}(N)} G_x^{(D)} dx| ≤
(C' + K C C') c^{-4/3} log c`, `G_x^{(D)} = cd^{(D)} · combAmp^{(D)} · Y^{(D)}`. Generalised over
`(D, T)` (`model_to_xOf`), with the Virasoro `model_to_x` re-derived from it. Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5ModelCut UpperA5ModelIntegrand
open UpperE1 UpperE8 UpperE10 FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped
open UpperA5ModelJac UpperA5JrawBound UpperA5ModelErr UpperA5ModelPt UpperA5ModelCov
open UpperA5AiryJacobian UpperA5WindowSiteModel UpperA5WindowCombQuad UpperA5ChartDeriv
open UpperA5ShiftBound UpperA5HatChart

theorem c_lam_large (X : ℝ) : ∃ c2 : ℝ, 1 ≤ c2 ∧ ∀ c : ℝ, c2 ≤ c → X ≤ c * lam c := by
  have hk := kTip_pos
  have ht : Tendsto (fun c : ℝ => kTip ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (Real.rpow_pos_of_pos hk _)
  obtain ⟨c2, hc2⟩ := eventually_atTop.1 (ht.eventually_ge_atTop X)
  refine ⟨max c2 1, le_max_right _ _, fun c hc => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have : c * lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) := by
    rw [lam_eq hc0]
    have : c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
    calc c * (kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ)) = kTip ^ (-(2 / 3) : ℝ) * (c ^ (1 : ℝ) * c ^ (-(2 / 3) : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hc0]; norm_num
  rw [this]; exact hc2 c ((le_max_left _ _).trans hc)

/-- Abstract strong measurability of `Jraw` along any continuous chart `chi` above `ξ_*`. -/
theorem jr_aesm_gen (c : ℝ) {T N : ℝ} {chi tauH : ℝ → ℝ} (hT : 1 ≤ T)
    (hxs : ∀ t ∈ Icc T N, xiStar < chi t) (hχc : ContinuousOn chi (Icc T N)) :
    AEStronglyMeasurable (fun t => Jraw c (langerTau (chi t)) (deriv langerTau (chi t))
      (deriv tauH (chi t)) (airySite t) (airySite1 t)) (volume.restrict (Icc T N)) := by
  have hτc : ContinuousOn (fun t => langerTau (chi t)) (Icc T N) :=
    ((contDiffOn_langerTau 1).continuousOn).comp hχc (fun t ht => lt_trans xiStar_pos (hxs t ht))
  have h1 : AEMeasurable (fun t => langerTau (chi t)) (volume.restrict (Icc T N)) :=
    hτc.aemeasurable measurableSet_Icc
  have hχm : AEMeasurable chi (volume.restrict (Icc T N)) := hχc.aemeasurable measurableSet_Icc
  have h2 : AEMeasurable (fun t => deriv langerTau (chi t)) (volume.restrict (Icc T N)) :=
    (measurable_deriv langerTau).comp_aemeasurable hχm
  have h3 : AEMeasurable (fun t => deriv tauH (chi t)) (volume.restrict (Icc T N)) :=
    (measurable_deriv tauH).comp_aemeasurable hχm
  have h4 : ContinuousOn airySite (Icc T N) := fun t ht =>
    (airySite_continuousAt (by linarith only [ht.1, hT])).continuousWithinAt
  have h5 : ContinuousOn airySite1 (Icc T N) := fun t ht =>
    ((airySite_chain (by linarith only [ht.1, hT] : 1 / 4 < t)).2.1.continuousAt).continuousWithinAt
  have h4' : AEMeasurable airySite (volume.restrict (Icc T N)) := h4.aemeasurable measurableSet_Icc
  have h5' : AEMeasurable airySite1 (volume.restrict (Icc T N)) := h5.aemeasurable measurableSet_Icc
  unfold Jraw
  exact (((h1.const_mul kappaComb).div_const (lam c)).pow_const (3 / 2 : ℝ) |>.mul h5' |>.mul h3 |>.div
    (((h2.const_mul π).mul h4'))) |>.aestronglyMeasurable

theorem jr_aesmOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {T N : ℝ} (hT : 1 ≤ T)
    (hxs : ∀ t ∈ Icc T N, xiStar < chiTildeOf D P c t) (hχc : ContinuousOn (chiTildeOf D P c) (Icc T N)) :
    AEStronglyMeasurable (fun t => Jraw c (langerTau (chiTildeOf D P c t)) (deriv langerTau (chiTildeOf D P c t))
      (deriv (tauHatOf D P c) (chiTildeOf D P c t)) (airySite t) (airySite1 t)) (volume.restrict (Icc T N)) :=
  jr_aesm_gen c hT hxs hχc

theorem jr_aesm (P : CutoffParams) (c : ℝ) {T N : ℝ} (hT : 1 ≤ T)
    (hxs : ∀ t ∈ Icc T N, xiStar < chiTilde P c t) (hχc : ContinuousOn (chiTilde P c) (Icc T N)) :
    AEStronglyMeasurable (fun t => Jraw c (langerTau (chiTilde P c t)) (deriv langerTau (chiTilde P c t))
      (deriv (tauHat P c) (chiTilde P c t)) (airySite t) (airySite1 t)) (volume.restrict (Icc T N)) :=
  jr_aesm_gen c hT hxs hχc

/-- **General-weight model sum against the physical-weight integral `∫ G_x^{(D)} dx`** over
`D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum`, with the cutoff `T₁ ≥ 2` uniform in
`P` (`cts:upper-vac`, `ctu:upper-transfer`). Produces the `T₁`, `xiStar < χ̃^{(D)}(T₁)`, `hGint`,
and `hSum` inputs required by `WindowHatSideOf D T τ0 T1` and `chi1_le_chiTildeOf`. -/
theorem model_to_xOf_unif (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    {τ0 : ℝ} (hτ0 : 0 < τ0) (a0 : ℝ) :
    ∃ T1 : ℝ, 2 ≤ T1 ∧ ∀ P : UpperParams, P.toCutoffParams.ν0 ≤ kTip / 10 →
      ∃ K c0 : ℝ, 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ rs C C' d : ℝ,
        SiteModelOutOf D T τ0 a0 rs C C' P c d →
        xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1 ∧
        T1 ≤ (Nsplit P.toCutoffParams c : ℝ) ∧
        IntervalIntegrable (GxOf D P.toCutoffParams c) volume
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) ∧
        |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
            windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
              (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
          ∫ x in chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1..chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
            GxOf D P.toCutoffParams c x| ≤ (C' + K * (C * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨Ca, hCa, hjac⟩ := airy_jacobian
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, T1 = max (max 2 (2 * a0)) (8 * Ca) := ⟨_, rfl⟩
  have hT12 : 2 ≤ T1 := by rw [hT1]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hT1a : 2 * a0 ≤ T1 := by rw [hT1]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hT1C : 8 * Ca ≤ T1 := by rw [hT1]; exact le_max_right _ _
  refine ⟨T1, hT12, fun P hν => ?_⟩
  obtain ⟨c1a, hc1a, hch⟩ := chart_derivOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨CΨ, M, c1s, hCΨ, hM, hc1s, hsh⟩ := shift_boundsOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1q, hc1q, hq⟩ := qsAmpOf_eq_qSubOf_real D P.toCutoffParams hν
  obtain ⟨c2, hc2, hcl⟩ := c_lam_large (200 * (CΨ + 1))
  have hk := kTip_pos
  have hν0 : 0 < P.toCutoffParams.ν0 := P.toCutoffParams.ν0_pos
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 6000 * CΨ * (kTip * √(50 * τ0)) + 2 * M * (kTip / 10) + Ca := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  refine ⟨T1 - 1 + 2 * K0, max (max (max c1a c1s) (max c1q c2)) (max (2 * T1 / P.toCutoffParams.ν0)
    (max (64 * (M + 1)) (2 / P.toCutoffParams.ν0))), by linarith only [hT12, hK00], fun c hc rs C C' d hout => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcs⟩, hcq, hc2'⟩, hcT, hcM, hcN⟩ := hc
  have hc1 : 1 ≤ c := hc1a.trans hca
  have hc0 : 0 < c := by linarith only [hc1]
  have hla := UpperE7.lam_pos' hc0
  have hD : 0 < c * lam c := by positivity
  set N : ℝ := (Nsplit P.toCutoffParams c : ℝ) with hNdef
  set ε : ℝ := c ^ (-(4 / 3) : ℝ) * Real.log c with hε
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hT1N : T1 ≤ N := by
    have : 2 * T1 ≤ c * P.toCutoffParams.ν0 := by rwa [div_le_iff₀ hν0] at hcT
    nlinarith only [hNge.2, this]
  have hNle : N ≤ P.toCutoffParams.ν0 * c := Nat.floor_le (by positivity)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- the cut
  obtain ⟨hcut, hflat, hGc⟩ := model_cutOf D T hout hT12 hT1a hT1N
  -- the clauses of `hout` that are used
  have hwin : ∀ t : ℝ, 2 ≤ t → t ≤ N →
      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) =
        airySite t := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hwin, -⟩ := hout
    exact fun t ht2 htN => (hwin t ht2 htN).2.2.1
  have hrad : |airyZero (Nsplit P.toCutoffParams c + 1)| < kappaComb * τ0 / (2 * lam c) := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, hR, -⟩ := hout
    exact hR
  have hcube : N ^ (1 / 3 : ℝ) ≤ kTip * √(50 * τ0) * (c * lam c) :=
    cube_root_bound hc0 hN0 (by positivity) (radius_to_N hc0 rfl hrad)
  -- chart derivatives and shifts
  obtain ⟨t1, ht1d, hmain⟩ := hch c hca
  have hder : ∀ x : ℝ, xiStar < x → deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) x = t1 x :=
    fun x hx => (ht1d x hx).deriv
  have hcl' : 200 * (CΨ + 1) ≤ c * lam c := hcl c (by linarith only [hc2', hc2])
  have hMc : 64 * (M + 1) ≤ c := hcM
  have hpt : ∀ t ∈ Icc T1 N, 0 < (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t) ∧
      GmodelOf D T P.toCutoffParams c t = GxOf D P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) *
        ((t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t)) *
        Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
          (deriv langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
          (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t)) (airySite t) (airySite1 t) ∧
      1 / 2 ≤ Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
          (deriv langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
          (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t)) (airySite t) (airySite1 t) ∧
      |Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
          (deriv langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
          (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t)) (airySite t) (airySite1 t) - 1| ≤
        errProf (2000 * CΨ / (c * lam c)) (2 * M / c) Ca t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith only [ht.1, hT12]
    obtain ⟨hx, h12, -⟩ := hmain t ht1 ht.2
    obtain ⟨hΨ, -, hψ⟩ := hsh c hcs (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) hx
    obtain ⟨ψ', hψ', hψe⟩ := hψ (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t)) (ht1d _ hx)
    exact jr_pointwiseOf D T P.toCutoffParams hc0 hCΨ hCa hx h12 hΨ ⟨ψ', hψ', hψe⟩
      (hwin t (by linarith only [ht.1, hT12]) ht.2) (hq c hcq t ht1 ht.2) (by linarith only [ht.1, hT12])
      (hjac t ht1) (hT1C.trans ht.1) hcl' hMc
  -- the abstract change of variables
  have hχc : ContinuousOn (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Icc T1 N) := fun t ht =>
    (hmain t (by linarith only [ht.1, hT12]) ht.2).2.2.continuousAt.continuousWithinAt
  have hxs : ∀ t ∈ Icc T1 N, xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c t := fun t ht =>
    (hmain t (by linarith only [ht.1, hT12]) ht.2).1
  have hA1 : 0 ≤ 2000 * CΨ / (c * lam c) := by positivity
  obtain ⟨heint, hEle⟩ := e_integral (A2 := 2 * M / c) hA1 hCa.le (by linarith only [hT12]) hT1N
  have hGint := cov_integrable hT1N (f := chiTildeOf D.toOuterTipDatum P.toCutoffParams c)
    (f' := fun t => (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t))
    (G := GxOf D P.toCutoffParams c) (m := GmodelOf D T P.toCutoffParams c)
    (J := fun t => Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
      (deriv langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
      (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
      (airySite t) (airySite1 t)) (B := C * (C' * ε))
    (fun t ht => (hmain t (by linarith only [ht.1, hT12]) ht.2).2.2)
    (fun t ht => (hpt t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => by
      have := (hpt t ht).2.1
      simp only [hder _ (hxs t ht)]; exact this)
    (fun t ht => by
      have := (hpt t ht).2.2.1
      simp only [hder _ (hxs t ht)]; exact this)
    hGc (jr_aesmOf D.toOuterTipDatum P.toCutoffParams c (by linarith only [hT12]) hxs hχc) hflat
  have hcov := cov_abstract hT1N (f := chiTildeOf D.toOuterTipDatum P.toCutoffParams c)
    (f' := fun t => (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t))
    (G := GxOf D P.toCutoffParams c) (m := GmodelOf D T P.toCutoffParams c)
    (J := fun t => Jraw c (langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
      (deriv langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
      (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t))
      (airySite t) (airySite1 t))
    (e := errProf (2000 * CΨ / (c * lam c)) (2 * M / c) Ca) (B := C * (C' * ε))
    (fun t ht => (hmain t (by linarith only [ht.1, hT12]) ht.2).2.2)
    (fun t ht => (hpt t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => by
      have := (hpt t ht).2.1
      simp only [hder _ (hxs t ht)]; exact this)
    (fun t ht => by
      have := (hpt t ht).2.2.1
      simp only [hder _ (hxs t ht)]; exact this)
    (fun t ht => by
      have := (hpt t ht).2.2.2
      simp only [hder _ (hxs t ht)]; exact this)
    heint hGc (jr_aesmOf D.toOuterTipDatum P.toCutoffParams c (by linarith only [hT12]) hxs hχc) hflat
  -- the size of the error integral
  have hA3 : ∫ t in T1..N, errProf (2000 * CΨ / (c * lam c)) (2 * M / c) Ca t ≤ K0 := by
    refine hEle.trans ?_
    have h1 : 3 * (2000 * CΨ / (c * lam c)) * N ^ (1 / 3 : ℝ) ≤ 6000 * CΨ * (kTip * √(50 * τ0)) := by
      calc 3 * (2000 * CΨ / (c * lam c)) * N ^ (1 / 3 : ℝ)
          ≤ 3 * (2000 * CΨ / (c * lam c)) * (kTip * √(50 * τ0) * (c * lam c)) :=
            mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = 6000 * CΨ * (kTip * √(50 * τ0)) := by field_simp; ring
    have h2 : 2 * M / c * (N - T1) ≤ 2 * M * (kTip / 10) := by
      have hN1 : N - T1 ≤ P.toCutoffParams.ν0 * c := by linarith only [hNle, hT12]
      calc 2 * M / c * (N - T1) ≤ 2 * M / c * (P.toCutoffParams.ν0 * c) :=
            mul_le_mul_of_nonneg_left hN1 (by positivity)
        _ = 2 * M * P.toCutoffParams.ν0 := by field_simp
        _ ≤ 2 * M * (kTip / 10) := mul_le_mul_of_nonneg_left hν (by positivity)
    have h3 : Ca / T1 ≤ Ca := by
      rw [div_le_iff₀ (by linarith only [hT12])]; nlinarith only [hCa, hT12]
    rw [hK0]; linarith only [h1, h2, h3]
  have hBnn : 0 ≤ C * (C' * ε) := (abs_nonneg _).trans (hflat T1 ⟨le_rfl, hT1N⟩)
  have hfin : 2 * (C * (C' * ε)) * ∫ t in T1..N, errProf (2000 * CΨ / (c * lam c)) (2 * M / c) Ca t ≤
      2 * (C * (C' * ε)) * K0 := mul_le_mul_of_nonneg_left hA3 (by positivity)
  have key := abs_sub_le (∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
          (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n)
    (∫ t in T1..N, GmodelOf D T P.toCutoffParams c t)
    (∫ x in chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1..chiTildeOf D.toOuterTipDatum P.toCutoffParams c N,
      GxOf D P.toCutoffParams c x)
  have e1 : (C' + (T1 - 1) * (C * C')) * ε + 2 * (C * (C' * ε)) * K0 = (C' + (T1 - 1 + 2 * K0) * (C * C')) * ε := by ring
  exact ⟨hxs T1 ⟨le_rfl, hT1N⟩, hT1N, hGint, by linarith only [key, hcut, hcov, hfin, e1]⟩

/-- **General-weight model sum against the physical-weight integral `∫ G_x^{(D)} dx`** at fixed `P`
(`cts:upper-vac`, `ctu:upper-transfer`). Corollary of `model_to_xOf_unif`. -/
theorem model_to_xOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    {τ0 : ℝ} (hτ0 : 0 < τ0) (a0 : ℝ) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ T1 K c0 : ℝ, 2 ≤ T1 ∧ 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ rs C C' d : ℝ,
      SiteModelOutOf D T τ0 a0 rs C C' P c d →
      IntervalIntegrable (GxOf D P.toCutoffParams c) volume
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1)
        (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) ∧
      |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
            (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n -
        ∫ x in chiTildeOf D.toOuterTipDatum P.toCutoffParams c T1..chiTildeOf D.toOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
          GxOf D P.toCutoffParams c x| ≤ (C' + K * (C * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨T1, hT12, hP⟩ := model_to_xOf_unif D T hτ0 a0
  obtain ⟨K, c0, hK, h⟩ := hP P hν
  exact ⟨T1, K, c0, hT12, hK, fun c hc rs C C' d hout =>
    let ⟨_, _, hGint, hSum⟩ := h c hc rs C C' d hout
    ⟨hGint, hSum⟩⟩

/-- Virasoro model sum against `∫ G_x dx` (re-derived from `model_to_xOf`). -/
theorem model_to_x {τ0 : ℝ} (hτ0 : 0 < τ0) (a0 : ℝ) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ T1 K c0 : ℝ, 2 ≤ T1 ∧ 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ rs C C' d : ℝ, SiteModelOut τ0 a0 rs C C' P c d →
      IntervalIntegrable (Gx P.toCutoffParams c) volume (chiTilde P.toCutoffParams c T1)
        (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) ∧
      |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n -
        ∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
          Gx P.toCutoffParams c x| ≤ (C' + K * (C * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨T1, K, c0, hT12, hK, hOf⟩ :=
    model_to_xOf virasoroUpperDatum virasoroTipThermalDatum hτ0 a0 P hν
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  obtain ⟨c1v, hc1v, hvir⟩ := wtipOf_virasoro_eventually P.toCutoffParams hν
  obtain ⟨c1m, hc1m, hmo⟩ := chiTildeOf_mono virasoroOuterTipDatum P.toCutoffParams hν
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨T1, K, max (max c0 (max c1v c1m)) (max 1 (2 * T1 / P.toCutoffParams.ν0)), hT12, hK,
    fun c hc rs C C' d hout => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc0, hcv, hcm⟩, hc1, hcT⟩ := hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  have hc2 : 2 / P.toCutoffParams.ν0 ≤ c := le_trans (div_le_div_of_nonneg_right (by linarith only [hT12]) hν0.le) hcT
  have hNge := nsplit_ge P.toCutoffParams hc2
  have hT1N : T1 ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have : 2 * T1 ≤ c * P.toCutoffParams.ν0 := by rwa [div_le_iff₀ hν0] at hcT
    nlinarith only [hNge.2, this]
  obtain ⟨-, -, -, hPi0, -, -⟩ := hvir c hcv
  obtain ⟨hmon, hxi⟩ := hmo c hcm
  have hfun : chiTildeOf virasoroOuterTipDatum P.toCutoffParams c = chiTilde P.toCutoffParams c :=
    UpperE6.chiTildeOf_virasoro_fun P.toCutoffParams hcpos
  have hxsp : xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hqfun : qsAmpOf virasoroUpperDatum P.toCutoffParams c = qsAmp P.toCutoffParams c :=
    qsAmpOf_virasoro_fun P.toCutoffParams hcpos
  set rs' : ℝ := min rs (ρ / 2) with hrs'def
  have hxeq : ∀ x : ℝ, xiStar - rs' ≤ x →
      sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x ∧
      windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x =
        windowCombWeight P.toCutoffParams c x := by
    intro x hx
    have hxρ : xiStar - ρ < x := by
      have : rs' ≤ ρ / 2 := min_le_right _ _
      linarith only [hx, this, hρ]
    obtain ⟨hτ, hF⟩ := hwin P.toCutoffParams c x hxρ
    refine ⟨?_, ?_⟩
    · unfold sigmaHatOf sigmaHat; rw [hτ]
    · unfold windowCombWeightOf windowCombWeight GgeoOf Ggeo; rw [hF]; rfl
  have houtOf : SiteModelOutOf virasoroUpperDatum virasoroTipThermalDatum τ0 a0 rs' C C' P c d := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, hMw0, hMwC, hKm, hKw, hRad, hchart, hA, hAb, hident, hg, hjet,
      hmtW, hWW, hmt, hW, hflat, hwin', hsum⟩ := hout
    refine ⟨A, g1, Mw, Km, Kw, mt, W, hMw0, hMwC, hKm, hKw, hRad, ?_, hA, hAb, ?_, hg, hjet,
      hmtW, hWW, hmt, ?_, hflat, ?_, ?_⟩
    · intro x hx1 hx2
      rw [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx2
      rw [virasoroUpperDatum_toOuterTipDatum, (hxeq x hx1).1]
      exact hchart x (by linarith only [hx1, min_le_left rs (ρ / 2)]) hx2
    · intro x hx1 hx2
      rw [virasoroUpperDatum_toOuterTipDatum, hxsp] at hx2
      change A ((-(kappaComb * sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ) =
        ((windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x : ℝ) : ℂ)
      rw [(hxeq x hx1).1, (hxeq x hx1).2]
      exact hident x (by linarith only [hx1, min_le_left rs (ρ / 2)]) hx2
    · intro a ha haN
      simpa only [virasoroUpperDatum_toOuterTipDatum, hfun, hqfun] using hW a ha haN
    · intro t ht2 htN
      obtain ⟨h1, h2, h3, h4⟩ := hwin' t ht2 htN
      have hxt : xiStar < chiTilde P.toCutoffParams c t := by
        have := hxi t (by linarith only [ht2])
        simpa only [hfun] using this
      have hlo' : xiStar - rs' ≤ chiTilde P.toCutoffParams c t := by
        rcases le_total rs (ρ / 2) with h | h
        · rw [hrs'def, min_eq_left h]; exact h1
        · rw [hrs'def, min_eq_right h]; linarith only [hxt, hρ]
      change xiStar - rs' ≤ chiTildeOf virasoroOuterTipDatum P.toCutoffParams c t ∧
        chiTildeOf virasoroOuterTipDatum P.toCutoffParams c t ≤ xsplitOf virasoroOuterTipDatum P.toCutoffParams c ∧
        sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c
          (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c t) = airySite t ∧
        (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re =
          windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
            (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c t)
      rw [hfun, hxsp, (hxeq _ hlo').1, (hxeq _ hlo').2]
      exact ⟨hlo', h2, h3, h4⟩
    · have hSeq : ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
            windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
              (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (n : ℝ)) * Pi0Of virasoroUpperDatum P c n =
          ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
            windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ)) * Pi0 P c n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hxt : xiStar < chiTilde P.toCutoffParams c (n : ℝ) := by
          have := hxi (n : ℝ) (by exact_mod_cast (by omega : 1 ≤ n))
          simpa only [hfun] using this
        rw [hfun, hPi0 P rfl n]
        unfold windowCombWeightOf windowCombWeight
        rw [GgeoOf_virasoro_ge P.toCutoffParams c hxt.le]
      change |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
            windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
              (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (n : ℝ)) * Pi0Of virasoroUpperDatum P c n -
          ∫ t in (1 : ℝ)..(Nsplit P.toCutoffParams c : ℝ),
            (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t)| ≤
        C' * (c ^ (-(4 / 3) : ℝ) * Real.log c)
      rwa [hSeq]
  obtain ⟨hGint, hSum⟩ := hOf c hc0 rs' C C' d houtOf
  change IntervalIntegrable (GxOf virasoroUpperDatum P.toCutoffParams c) volume
      (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c T1)
      (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) at hGint
  change |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
          (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (n : ℝ)) * Pi0Of virasoroUpperDatum P c n -
      ∫ x in chiTildeOf virasoroOuterTipDatum P.toCutoffParams c T1..chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
        GxOf virasoroUpperDatum P.toCutoffParams c x| ≤ (C' + K * (C * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) at hSum
  rw [hfun] at hGint hSum
  have hle : chiTilde P.toCutoffParams c T1 ≤ chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ) := by
    have := hmon (Set.mem_Ici.2 (by linarith only [hT12])) (Set.mem_Ici.2 (by linarith only [hT12, hT1N])) hT1N
    simpa only [hfun] using this
  have hξT1 : xiStar < chiTilde P.toCutoffParams c T1 := by
    have := hxi T1 (by linarith only [hT12])
    simpa only [hfun] using this
  have hGeq : ∀ x ∈ Icc (chiTilde P.toCutoffParams c T1) (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)),
      GxOf virasoroUpperDatum P.toCutoffParams c x = Gx P.toCutoffParams c x := fun x hx =>
    GxOf_virasoro P.toCutoffParams c (lt_of_lt_of_le hξT1 hx.1).le
  have hSeq : ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
          (chiTilde P.toCutoffParams c (n : ℝ)) * Pi0Of virasoroUpperDatum P c n =
      ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c (n : ℝ)) * Pi0 P c n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hxt : xiStar < chiTilde P.toCutoffParams c (n : ℝ) := by
      have := hxi (n : ℝ) (by exact_mod_cast (by omega : 1 ≤ n))
      simpa only [hfun] using this
    rw [hPi0 P rfl n]
    unfold windowCombWeightOf windowCombWeight
    rw [GgeoOf_virasoro_ge P.toCutoffParams c hxt.le]
  have hIeq : ∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
        GxOf virasoroUpperDatum P.toCutoffParams c x =
      ∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
        Gx P.toCutoffParams c x :=
    intervalIntegral.integral_congr fun x hx => hGeq x (uIcc_of_le hle ▸ hx)
  refine ⟨hGint.congr fun x hx => by rw [uIoc_of_le hle] at hx; exact hGeq x ⟨hx.1.le, hx.2⟩, ?_⟩
  rwa [hSeq, hIeq] at hSum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX.model_to_xOf_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_to_xOf_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX.model_to_xOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_to_xOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX.model_to_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_to_x

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX
