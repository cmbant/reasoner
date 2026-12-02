module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelIntegrand

/-! # A5 step (3.1a): cutting the model integral at `T0 = max 2 (2 a_0)`

On `[1, T0]` the real formula of `W` is not available, but the integrand `Re A(-κ s_Ai) mt W` is bounded by `Mw * (C' ε)` there (E10 bound and the exported
flat bound; `mt, W > 0`).  So `|Σ - ∫_{T0}^N G| ≤ (C' + (T0 - 1) C C') ε` with `G = G_geo(χ̃_t) (κ s'² / (2π² s)) (R_δ Θ - q)`, the integrand of
`model_integrand_eq`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCut

open UpperDesign UpperA5WindowCombQuad UpperA5WindowSiteModel UpperA5WindowJets UpperA5ModelIntegrand UpperE1 UpperE8
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

/-- The point `-(κ s_Ai t)` lies in the ball of radius `R'` for `1 ≤ t ≤ N` once `|a_{N+1}| < R'`. -/
theorem neg_mem_ball {R : ℝ} {N : ℕ} (hR : |airyZero (N + 1)| < R) {t : ℝ} (ht : 1 ≤ t) (htN : t ≤ N) :
    ((-(kappaComb * airySite t) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
  have hk := kappaComb_pos
  have hs : 0 < airySite t := by have := airySite_gt ht; linarith only [this]
  have hmono : airySite t ≤ airySite ((N + 1 : ℕ) : ℝ) :=
    airySite_monotoneOn (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]))
      (by push_cast; linarith only [htN])
  have hnode := airySite_nodes (k := N + 1) (by omega)
  rw [hnode] at hmono
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have : kappaComb * airySite t ≤ kappaComb * (|airyZero (N + 1)| / kappaComb) := by gcongr
  rw [mul_div_cancel₀ _ hk.ne'] at this
  linarith only [this, hR]

theorem airySite_continuousAt {t : ℝ} (ht : 1 / 4 < t) : ContinuousAt airySite t :=
  (airySite_chain ht).1.continuousAt

/-- Continuity of the model integrand `Re A(-κ s_Ai) (mt W)` on `[1, N]`. -/
theorem integrand_continuousOn {A : ℂ → ℂ} {R N Km Kw : ℝ} {n : ℕ} (hN : N = n) {mt W : ℝ → ℝ}
    (hR : |airyZero (n + 1)| < R) (hA : DifferentiableOn ℂ A (Metric.ball (0 : ℂ) R))
    (hmt : WOn (3 * N) mt Km) (hW : WOn (3 * N) W Kw) :
    ContinuousOn (fun t => (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t)) (Icc 1 N) := by
  intro t ht
  have hN0 : (0 : ℝ) ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  have h1 : t ≤ 3 * N := by linarith only [ht.2, hN0]
  refine ContinuousAt.continuousWithinAt ?_
  have hs : ContinuousAt airySite t := airySite_continuousAt (by linarith only [ht.1])
  have hmem := neg_mem_ball hR ht.1 (hN ▸ ht.2)
  have hAc : ContinuousAt A ((-(kappaComb * airySite t) : ℝ) : ℂ) :=
    hA.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hmem)
  have h2 : ContinuousAt (fun t : ℝ => (((-(kappaComb * airySite t) : ℝ)) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.mul hs).neg)
  have h3 : ContinuousAt (fun t => (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re) t :=
    Complex.continuous_re.continuousAt.comp (hAc.comp_of_eq h2 rfl)
  obtain ⟨m1, m2, hm⟩ := hmt
  obtain ⟨w1, w2, hw⟩ := hW
  exact h3.mul ((hm.d0 t ht.1 h1).continuousAt.mul (hw.d0 t ht.1 h1).continuousAt)

/-- The model integrand in the chart variable: `G_geo(χ̃_t) (κ s'(t)² / (2π² s(t))) (R_δ Θ - q)`. -/
noncomputable def Gmodel (P : CutoffParams) (c t : ℝ) : ℝ :=
  Ggeo P c (chiTilde P c t) * (kappaComb * airySite1 t ^ 2 / (2 * π ^ 2) / airySite t) *
    (Rdel (delta P c) (chiTilde P c t) *
        (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c t)) * (kappaComb * airySite t)))) -
      qsAmp P c t)

theorem model_cut {τ0 a0 rs C C' : ℝ} {P : UpperParams} {c d : ℝ}
    (hout : SiteModelOut τ0 a0 rs C C' P c d) {T : ℝ} (hT2 : 2 ≤ T) (hTa : 2 * a0 ≤ T)
    (hN : T ≤ (Nsplit P.toCutoffParams c : ℝ)) :
    |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n -
      ∫ t in T..(Nsplit P.toCutoffParams c : ℝ), Gmodel P.toCutoffParams c t| ≤
    (C' + (T - 1) * (C * C')) * (c ^ (-(4 / 3) : ℝ) * Real.log c) ∧
    (∀ t ∈ Icc T (Nsplit P.toCutoffParams c : ℝ), |Gmodel P.toCutoffParams c t| ≤ C * (C' * (c ^ (-(4 / 3) : ℝ) * Real.log c)))  ∧
    ContinuousOn (Gmodel P.toCutoffParams c) (Icc T (Nsplit P.toCutoffParams c : ℝ)) := by
  obtain ⟨A, g1, Mw, Km, Kw, mt, W, hMw0, hMwC, -, -, hR1, -, hAd, hAb, -, -, -, hmtW, hWW, hmt, hW, hflat, hwin,
    hsum⟩ := hout
  set N : ℝ := (Nsplit P.toCutoffParams c : ℝ) with hNdef
  set ε : ℝ := c ^ (-(4 / 3) : ℝ) * Real.log c with hε
  have hN0 : 0 ≤ N := by linarith only [hT2, hN]
  set f : ℝ → ℝ := fun t => (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re * (mt t * W t) with hf
  have hcont : ContinuousOn f (Icc 1 N) := integrand_continuousOn (n := Nsplit P.toCutoffParams c) rfl hR1 hAd hmtW hWW
  have hI1 : IntervalIntegrable f MeasureTheory.volume 1 T :=
    (hcont.mono (by rw [uIcc_of_le (by linarith only [hT2])]; exact Icc_subset_Icc le_rfl hN)).intervalIntegrable
  have hI2 : IntervalIntegrable f MeasureTheory.volume T N :=
    (hcont.mono (by rw [uIcc_of_le hN]; exact Icc_subset_Icc (by linarith only [hT2]) le_rfl)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  -- the pointwise bound on [1, N]
  have hpt : ∀ t : ℝ, 1 ≤ t → t ≤ N → ‖f t‖ ≤ Mw * (C' * ε) := by
    intro t ht1 htN
    have h3 : t ≤ 3 * N := by linarith only [htN, hN0]
    have hmem := neg_mem_ball (N := Nsplit P.toCutoffParams c) hR1 ht1 htN
    have hAn := hAb _ hmem
    have hre : |(A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re| ≤ Mw :=
      (Complex.abs_re_le_norm _).trans hAn
    have hmw : 0 < mt t * W t := mul_pos (hmtW.pos ht1 h3) (hWW.pos ht1 h3)
    have hfl := hflat t ht1 htN
    simp only [hf, Real.norm_eq_abs, abs_mul, abs_of_pos hmw]
    exact mul_le_mul hre hfl hmw.le hMw0
  have hε0 : 0 ≤ C' * ε := by
    have := hpt 1 le_rfl (by linarith only [hT2, hN])
    have h1 : 0 < mt 1 * W 1 := by
      have h3 : (1 : ℝ) ≤ 3 * N := by linarith only [hT2, hN]
      exact mul_pos (hmtW.pos le_rfl h3) (hWW.pos le_rfl h3)
    exact h1.le.trans (hflat 1 le_rfl (by linarith only [hT2, hN]))
  -- the cut part
  have hcut : |∫ t in (1 : ℝ)..T, f t| ≤ Mw * (C' * ε) * (T - 1) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := T) (f := f)
      (C := Mw * (C' * ε)) (fun t ht => by
        rw [uIoc_of_le (by linarith only [hT2])] at ht
        exact hpt t ht.1.le (ht.2.trans hN))
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hT2] : (0 : ℝ) ≤ T - 1)] at this
  -- the real formula on [T, N]
  have hGpt : ∀ t ∈ Icc T N, f t = Gmodel P.toCutoffParams c t := by
    intro t ht
    have ht2 : 2 ≤ t := hT2.trans ht.1
    have hta : 2 * a0 ≤ t := hTa.trans ht.1
    simp only [hf, Gmodel]
    rw [(hwin t ht2 ht.2).2.2.2, hmt t hta, hW t hta ht.2]
    have hgt := airySite_gt_one ht2
    have hs : 0 < airySite t := by
      have := airySite_gt (a := 1) le_rfl
      linarith only [hgt, this]
    have hne : airySite t - airySite 1 ≠ 0 := by linarith only [hgt]
    unfold windowCombWeight
    exact alg_cancel _ _ _ _ _ _ _ hs.ne' hne
  have hG : ∫ t in T..N, f t = ∫ t in T..N, Gmodel P.toCutoffParams c t :=
    intervalIntegral.integral_congr (fun t ht => hGpt t (by rwa [uIcc_of_le hN] at ht))
  have hGc : ContinuousOn (Gmodel P.toCutoffParams c) (Icc T N) :=
    (hcont.mono (Icc_subset_Icc (by linarith only [hT2]) le_rfl)).congr (fun t ht => (hGpt t ht).symm)
  refine ⟨?_, fun t ht => ?_, hGc⟩
  swap
  · rw [← hGpt t ht]
    have := hpt t (by linarith only [hT2, ht.1]) ht.2
    have hMC : Mw * (C' * ε) ≤ C * (C' * ε) := mul_le_mul_of_nonneg_right hMwC hε0
    rw [Real.norm_eq_abs] at this
    exact this.trans hMC
  rw [← hG]
  have hE : ∫ t in T..N, f t = (∫ t in (1 : ℝ)..N, f t) - ∫ t in (1 : ℝ)..T, f t := by linarith only [hsplit]
  rw [hE]
  have h5 : |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), windowCombWeight P.toCutoffParams c
      (chiTilde P.toCutoffParams c n) * Pi0 P c n - ∫ t in (1 : ℝ)..N, f t| ≤ C' * ε := hsum
  have hMC : Mw * (C' * ε) ≤ C * (C' * ε) := mul_le_mul_of_nonneg_right hMwC hε0
  have hT1 : 0 ≤ T - 1 := by linarith only [hT2]
  have h6 : Mw * (C' * ε) * (T - 1) ≤ C * (C' * ε) * (T - 1) := mul_le_mul_of_nonneg_right hMC hT1
  have e : (∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), windowCombWeight P.toCutoffParams c
      (chiTilde P.toCutoffParams c n) * Pi0 P c n) - ((∫ t in (1 : ℝ)..N, f t) - ∫ t in (1 : ℝ)..T, f t) =
      ((∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), windowCombWeight P.toCutoffParams c
        (chiTilde P.toCutoffParams c n) * Pi0 P c n) - ∫ t in (1 : ℝ)..N, f t) + ∫ t in (1 : ℝ)..T, f t := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C' * ε + C * (C' * ε) * (T - 1) := add_le_add h5 (hcut.trans h6)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCut.model_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_cut

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCut
