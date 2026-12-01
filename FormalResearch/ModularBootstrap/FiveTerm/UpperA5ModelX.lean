module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCov
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartReal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-! # A5 step (3.1): the model sum against the physical weight

`|Σ_{n=2}^N w(χ̃_n) Π_n(0) - ∫_{χ̃(T_1)}^{χ̃(N)} G_x dx| ≤ (C' + K C C') c^{-4/3} log c`, `G_x = cd · combAmp · Y`.  Cut at `T_1` (`model_cut`),
Jacobian `G_model = G_x χ̃' J` (`jr_pointwise`), `J = 1 + O(t^{-2/3}/(cλ) + 1/c + t^{-2})`, integrated against the flat bound `|G_model| ≤ C C' ε`
(`cov_abstract`, `e_integral`, `radius_to_N`).  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX

open UpperDesign UpperA5WindowDensity UpperA5ModelCut UpperA5ModelIntegrand UpperE1 UpperE8 FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Ramped UpperA5ModelJac UpperA5JrawBound UpperA5ModelErr UpperA5ModelPt
  UpperA5ModelCov UpperA5AiryJacobian UpperA5WindowSiteModel UpperA5WindowCombQuad UpperA5ChartDeriv UpperA5ShiftBound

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

theorem jr_aesm (P : CutoffParams) (c : ℝ) {T N : ℝ} (hT : 1 ≤ T)
    (hxs : ∀ t ∈ Icc T N, xiStar < chiTilde P c t) (hχc : ContinuousOn (chiTilde P c) (Icc T N)) :
    AEStronglyMeasurable (fun t => Jraw c (langerTau (chiTilde P c t)) (deriv langerTau (chiTilde P c t))
      (deriv (tauHat P c) (chiTilde P c t)) (airySite t) (airySite1 t)) (volume.restrict (Icc T N)) := by
  have hτc : ContinuousOn (fun t => langerTau (chiTilde P c t)) (Icc T N) :=
    ((contDiffOn_langerTau 1).continuousOn).comp hχc (fun t ht => lt_trans xiStar_pos (hxs t ht))
  have h1 : AEMeasurable (fun t => langerTau (chiTilde P c t)) (volume.restrict (Icc T N)) :=
    hτc.aemeasurable measurableSet_Icc
  have hχm : AEMeasurable (chiTilde P c) (volume.restrict (Icc T N)) := hχc.aemeasurable measurableSet_Icc
  have h2 : AEMeasurable (fun t => deriv langerTau (chiTilde P c t)) (volume.restrict (Icc T N)) :=
    (measurable_deriv langerTau).comp_aemeasurable hχm
  have h3 : AEMeasurable (fun t => deriv (tauHat P c) (chiTilde P c t)) (volume.restrict (Icc T N)) :=
    (measurable_deriv (tauHat P c)).comp_aemeasurable hχm
  have h4 : ContinuousOn airySite (Icc T N) := fun t ht =>
    (airySite_continuousAt (by linarith only [ht.1, hT])).continuousWithinAt
  have h5 : ContinuousOn airySite1 (Icc T N) := fun t ht =>
    ((airySite_chain (by linarith only [ht.1, hT] : 1 / 4 < t)).2.1.continuousAt).continuousWithinAt
  have h4' : AEMeasurable airySite (volume.restrict (Icc T N)) := h4.aemeasurable measurableSet_Icc
  have h5' : AEMeasurable airySite1 (volume.restrict (Icc T N)) := h5.aemeasurable measurableSet_Icc
  unfold Jraw
  exact (((h1.const_mul kappaComb).div_const (lam c)).pow_const (3 / 2 : ℝ) |>.mul h5' |>.mul h3 |>.div
    (((h2.const_mul π).mul h4'))) |>.aestronglyMeasurable

theorem model_to_x {τ0 : ℝ} (hτ0 : 0 < τ0) (a0 : ℝ) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ T1 K c0 : ℝ, 2 ≤ T1 ∧ 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ rs C C' d : ℝ, SiteModelOut τ0 a0 rs C C' P c d →
      IntervalIntegrable (Gx P.toCutoffParams c) volume (chiTilde P.toCutoffParams c T1)
        (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ)) ∧
      |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n -
        ∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c : ℝ),
          Gx P.toCutoffParams c x| ≤ (C' + K * (C * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨Ca, hCa, hjac⟩ := airy_jacobian
  obtain ⟨c1a, hc1a, hch⟩ := chart_deriv P.toCutoffParams hν
  obtain ⟨CΨ, M, c1s, hCΨ, hM, hc1s, hsh⟩ := shift_bounds P.toCutoffParams
  obtain ⟨c1q, hc1q, hq⟩ := qsAmp_eq_qSub_real P.toCutoffParams hν
  obtain ⟨c2, hc2, hcl⟩ := c_lam_large (200 * (CΨ + 1))
  have hk := kTip_pos
  have hν0 : 0 < P.toCutoffParams.ν0 := P.toCutoffParams.ν0_pos
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, T1 = max (max 2 (2 * a0)) (8 * Ca) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 6000 * CΨ * (kTip * √(50 * τ0)) + 2 * M * (kTip / 10) + Ca := ⟨_, rfl⟩
  have hT12 : 2 ≤ T1 := by rw [hT1]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hT1a : 2 * a0 ≤ T1 := by rw [hT1]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hT1C : 8 * Ca ≤ T1 := by rw [hT1]; exact le_max_right _ _
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  refine ⟨T1, T1 - 1 + 2 * K0, max (max (max c1a c1s) (max c1q c2)) (max (2 * T1 / P.toCutoffParams.ν0)
    (max (64 * (M + 1)) (2 / P.toCutoffParams.ν0))), hT12, by linarith only [hT12, hK00], fun c hc rs C C' d hout => ?_⟩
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
  obtain ⟨hcut, hflat, hGc⟩ := model_cut hout hT12 hT1a hT1N
  -- the clauses of `hout` that are used
  have hwin : ∀ t : ℝ, 2 ≤ t → t ≤ N → sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c t) = airySite t := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hwin, -⟩ := hout
    exact fun t ht2 htN => (hwin t ht2 htN).2.2.1
  have hrad : |airyZero (Nsplit P.toCutoffParams c + 1)| < kappaComb * τ0 / (2 * lam c) := by
    obtain ⟨A, g1, Mw, Km, Kw, mt, W, -, -, -, -, hR, -⟩ := hout
    exact hR
  have hcube : N ^ (1 / 3 : ℝ) ≤ kTip * √(50 * τ0) * (c * lam c) :=
    cube_root_bound hc0 hN0 (by positivity) (radius_to_N hc0 rfl hrad)
  -- chart derivatives and shifts
  obtain ⟨t1, ht1d, hmain⟩ := hch c hca
  have hder : ∀ x : ℝ, xiStar < x → deriv (tauHat P.toCutoffParams c) x = t1 x := fun x hx => (ht1d x hx).deriv
  have hcl' : 200 * (CΨ + 1) ≤ c * lam c := hcl c (by linarith only [hc2', hc2])
  have hMc : 64 * (M + 1) ≤ c := hcM
  have hpt : ∀ t ∈ Icc T1 N, 0 < (t1 (chiTilde P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t) ∧
      Gmodel P.toCutoffParams c t = Gx P.toCutoffParams c (chiTilde P.toCutoffParams c t) *
        ((t1 (chiTilde P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t)) *
        Jraw c (langerTau (chiTilde P.toCutoffParams c t)) (deriv langerTau (chiTilde P.toCutoffParams c t))
          (t1 (chiTilde P.toCutoffParams c t)) (airySite t) (airySite1 t) ∧
      1 / 2 ≤ Jraw c (langerTau (chiTilde P.toCutoffParams c t)) (deriv langerTau (chiTilde P.toCutoffParams c t))
          (t1 (chiTilde P.toCutoffParams c t)) (airySite t) (airySite1 t) ∧
      |Jraw c (langerTau (chiTilde P.toCutoffParams c t)) (deriv langerTau (chiTilde P.toCutoffParams c t))
          (t1 (chiTilde P.toCutoffParams c t)) (airySite t) (airySite1 t) - 1| ≤
        errProf (2000 * CΨ / (c * lam c)) (2 * M / c) Ca t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith only [ht.1, hT12]
    obtain ⟨hx, h12, -⟩ := hmain t ht1 ht.2
    obtain ⟨hΨ, -, hψ⟩ := hsh c hcs (chiTilde P.toCutoffParams c t) hx
    obtain ⟨ψ', hψ', hψe⟩ := hψ (t1 (chiTilde P.toCutoffParams c t)) (ht1d _ hx)
    exact jr_pointwise P.toCutoffParams hc0 hCΨ hCa hx h12 hΨ ⟨ψ', hψ', hψe⟩ (hwin t (by linarith only [ht.1, hT12]) ht.2)
      (hq c hcq t ht1 ht.2) (by linarith only [ht.1, hT12]) (hjac t ht1) (hT1C.trans ht.1) hcl' hMc
  -- the abstract change of variables
  have hχc : ContinuousOn (chiTilde P.toCutoffParams c) (Icc T1 N) := fun t ht =>
    (hmain t (by linarith only [ht.1, hT12]) ht.2).2.2.continuousAt.continuousWithinAt
  have hxs : ∀ t ∈ Icc T1 N, xiStar < chiTilde P.toCutoffParams c t := fun t ht =>
    (hmain t (by linarith only [ht.1, hT12]) ht.2).1
  have hA1 : 0 ≤ 2000 * CΨ / (c * lam c) := by positivity
  obtain ⟨heint, hEle⟩ := e_integral (A2 := 2 * M / c) hA1 hCa.le (by linarith only [hT12]) hT1N
  have hGint := cov_integrable hT1N (f := chiTilde P.toCutoffParams c)
    (f' := fun t => (t1 (chiTilde P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t))
    (G := Gx P.toCutoffParams c) (m := Gmodel P.toCutoffParams c)
    (J := fun t => Jraw c (langerTau (chiTilde P.toCutoffParams c t)) (deriv langerTau (chiTilde P.toCutoffParams c t))
      (deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c t)) (airySite t) (airySite1 t)) (B := C * (C' * ε))
    (fun t ht => (hmain t (by linarith only [ht.1, hT12]) ht.2).2.2)
    (fun t ht => (hpt t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => by
      have := (hpt t ht).2.1
      simp only [hder _ (hxs t ht)]; exact this)
    (fun t ht => by
      have := (hpt t ht).2.2.1
      simp only [hder _ (hxs t ht)]; exact this)
    hGc (jr_aesm P.toCutoffParams c (by linarith only [hT12]) hxs hχc) hflat
  have hcov := cov_abstract hT1N (f := chiTilde P.toCutoffParams c)
    (f' := fun t => (t1 (chiTilde P.toCutoffParams c t))⁻¹ * (lam c * airySite1 t))
    (G := Gx P.toCutoffParams c) (m := Gmodel P.toCutoffParams c)
    (J := fun t => Jraw c (langerTau (chiTilde P.toCutoffParams c t)) (deriv langerTau (chiTilde P.toCutoffParams c t))
      (deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c t)) (airySite t) (airySite1 t))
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
    heint hGc (jr_aesm P.toCutoffParams c (by linarith only [hT12]) hxs hχc) hflat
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
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n)
    (∫ t in T1..N, Gmodel P.toCutoffParams c t)
    (∫ x in chiTilde P.toCutoffParams c T1..chiTilde P.toCutoffParams c N, Gx P.toCutoffParams c x)
  have e1 : (C' + (T1 - 1) * (C * C')) * ε + 2 * (C * (C' * ε)) * K0 = (C' + (T1 - 1 + 2 * K0) * (C * C')) * ε := by ring
  exact ⟨hGint, by linarith only [key, hcut, hcov, hfin, e1]⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX.model_to_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_to_x

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelX
