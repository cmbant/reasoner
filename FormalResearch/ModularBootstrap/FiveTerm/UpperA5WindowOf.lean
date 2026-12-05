module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WinFP
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble

/-! # A5 step (5): `c14_window_of` and `c14_vacuum_of`, the Virasoro window assembly

`c14_window_of` merges, in the `UniformEstBuf` shell, the comb side (`window_comb_side_of`), the site model (`window_site_model_of`), the E4/ETauReg/E5 data and the total
estimate `window_total` (the comb side against the hat side), and closes with the finite-part statement `FinitePartWindow` (a hypothesis here,
discharged in `UpperA5FPFinal2`).  The datum form of this assembly is `UpperA5WindowGW.window_of_packages`; the Virasoro chain is kept because its hypotheses are the
Virasoro `E`-statements that `UpperFinalAssembly` consumes, and `joinR`, `d_small` are shared with the datum assembly.  Class: proved given `FinitePartWindow`. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowOf

open UpperDesign UpperA5WindowHatSide UpperA5WindowPhysical UpperA5HatAssembly UpperA5WindowSiteModel UpperA5WindowCombQuad
  UpperA5WindowCombSide UpperA5Reduce UpperA5Slit UpperA5WinFP UpperA5WindowShell UpperA5HatTotal UpperA5HatJets OuterStrip
  FormalResearch.Special
open FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.Upper.Ramped

/-- Join of two parameter ranges. -/
def joinR (R₁ R₂ : ParamRange) : ParamRange :=
  ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν), max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩

theorem joinR_ok0_l {R₁ R₂ : ParamRange} {P₀ : CutoffParams} (h : (joinR R₁ R₂).ok0 P₀) : R₁.ok0 P₀ :=
  ⟨h.1.trans (min_le_left _ _), (le_max_left _ _).trans h.2⟩

theorem joinR_ok0_r {R₁ R₂ : ParamRange} {P₀ : CutoffParams} (h : (joinR R₁ R₂).ok0 P₀) : R₂.ok0 P₀ :=
  ⟨h.1.trans (min_le_right _ _), (le_max_right _ _).trans h.2⟩

theorem joinR_ok_l {R₁ R₂ : ParamRange} {P : UpperParams} (h : (joinR R₁ R₂).ok P) : R₁.ok P :=
  ⟨joinR_ok0_l h.1, (add_le_add le_rfl (le_max_left _ _)).trans h.2.1, (le_max_left _ _).trans h.2.2⟩

theorem joinR_ok_r {R₁ R₂ : ParamRange} {P : UpperParams} (h : (joinR R₁ R₂).ok P) : R₂.ok P :=
  ⟨joinR_ok0_r h.1, (add_le_add le_rfl (le_max_right _ _)).trans h.2.1, (le_max_right _ _).trans h.2.2⟩

theorem d_small {D c : ℝ} (hD : 0 < D) (hc1 : 1 ≤ c) (hcD : 300 * D ≤ c) :
    D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 1 / 100 := by
  have hc0 : 0 < c := by linarith only [hc1]
  have hlog : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [div_div_eq_mul_div, div_one] at this
    linarith only [this]
  have h1 : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) : ℝ) + 1 / 3 = -1 by norm_num, Real.rpow_neg_one]
  have h2 : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  calc D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ D * c ^ (-(4 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 3 * D * c⁻¹ := by rw [← h1]; ring
    _ ≤ 1 / 100 := by
        rw [mul_inv_le_iff₀ hc0]; linarith only [hcD]

theorem c14_window_of (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe) (h4 : E4) (h5 : E5) (hτ : ETauReg) (hcs : ECsubReg)
    (h7 : E7) (h8 : E8) (h8vi : E8vi) (h10 : E10)
    (hfp : ∀ τ0 a0 : ℝ, 0 < τ0 → 1 ≤ a0 → FinitePartWindow τ0 a0) :
    UniformEstBuf fun rs _ C P c d => C14Window rs C P c d := by
  have hcomb := window_comb_side_of h7 h8 h8vi h10
  obtain ⟨τ0, hτ0, a0, ha0, hsite⟩ := window_site_model_of h10
  obtain ⟨rg4, ν1, hrg4, hν1, hfp'⟩ := hfp τ0 a0 hτ0 ha0
  obtain ⟨r0c, Cs, hr0c, hCs, hcsC2, hcsb⟩ := hcs
  obtain ⟨rt, Ka, K1, hrt, hKa, hK1, hamp⟩ := amp_jets
  obtain ⟨L, hL, hcpre⟩ := UpperA4Neg.cpre_upper
  obtain ⟨r4, hr4, h4s⟩ := h4
  obtain ⟨rτ, hrτ, hτs⟩ := hτ
  obtain ⟨r5, hr5, h5s⟩ := h5
  set r0 : ℝ := min (min r0c 1) (rt / 2) with hr0def
  have hr0 : 0 < r0 := lt_min (lt_min hr0c one_pos) (by positivity)
  have hr01 : r0 ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr0rt : r0 ≤ rt / 2 := min_le_right _ _
  have hr0c' : r0 ≤ r0c := (min_le_left _ _).trans (min_le_left _ _)
  have hcs' : ∀ x ∈ Icc (xiStar - r0) (xiStar + r0), |CsubUp x| ≤ Cs := fun x hx =>
    (hcsb x ⟨by linarith only [hx.1, hr0c'], by linarith only [hx.2, hr0c']⟩).1
  have hcsc' : ContinuousOn CsubUp (Icc (xiStar - r0) (xiStar + r0)) :=
    (hcsC2.continuousOn).mono (Icc_subset_Icc (by linarith only [hr0c']) (by linarith only [hr0c']))
  obtain ⟨rgW, hrgW, hW⟩ := window_total h h4b h4bL hr0 hr01 hr0rt hKa hK1 hamp hτ0 a0 hCs.le hcs' hcsc'
  have hall := UpperE8.UniformEstBuf.and (UniformEstBuf.plus hcomb) (UniformEstBuf.plus hsite) MonoSt.plus MonoSt.plus
  refine UniformEstBuf.bind' hall ?_
  have hk := kTip_pos
  refine ⟨min (min (min (min rgW rg4) (min r4 rτ)) r5) (xiStar / 2),
    lt_min (lt_min (lt_min (lt_min hrgW hrg4) (lt_min hr4 hrτ)) hr5) (by have := xiStar_pos; positivity), fun rs hrs hrsr => ?_⟩
  have hrsξ : rs ≤ xiStar / 2 := hrsr.trans (min_le_right _ _)
  have hrsr' := hrsr.trans (min_le_left _ _)
  have hrsW : rs ≤ rgW := hrsr'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrs4' : rs ≤ rg4 := hrsr'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrs4 : rs ≤ r4 := hrsr'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrsτ : rs ≤ rτ := hrsr'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrs5 : rs ≤ r5 := hrsr'.trans (min_le_right _ _)
  obtain ⟨R4, hR4, h4P⟩ := h4s rs hrs hrs4
  obtain ⟨Rτ, hRτ, hτP⟩ := hτs rs hrs hrsτ
  obtain ⟨R5, hR5, h5P⟩ := h5s rs hrs hrs5
  let Rx : ParamRange := ⟨min (min (kTip / 10) ν1) (r0 ^ 2 / 24), fun _ => 0, 0, 0⟩
  have hRx : 0 < Rx.ν0max := lt_min (lt_min (by positivity) hν1) (by positivity)
  refine ⟨joinR (joinR R4 Rτ) (joinR R5 Rx), lt_min (lt_min hR4 hRτ) (lt_min hR5 hRx), fun P₀ hP₀ C₁ hC₁ => ?_⟩
  have hP₀x : Rx.ok0 P₀ := joinR_ok0_r (joinR_ok0_r hP₀)
  have hP₀5 : R5.ok0 P₀ := joinR_ok0_l (joinR_ok0_r hP₀)
  have hP₀4 : R4.ok0 P₀ := joinR_ok0_l (joinR_ok0_l hP₀)
  have hP₀τ : Rτ.ok0 P₀ := joinR_ok0_r (joinR_ok0_l hP₀)
  obtain ⟨CE, hCE, h4P'⟩ := h4P P₀ hP₀4
  obtain ⟨Ct, hCt, hτP'⟩ := hτP P₀ hP₀τ
  obtain ⟨C5, hC5, h5P'⟩ := h5P P₀ hP₀5
  have hν₁ : P₀.ν0 ≤ kTip / 10 := hP₀x.1.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨rxs, hrxs, cg, hcg1, hgap⟩ := UpperE1.xsplit_ge P₀ hν₁
  obtain ⟨c1χ, hc1χ, hχ⟩ := UpperE1.chi1_spec P₀
  refine ⟨1, le_rfl, fun P hP hPR C₁' hC₁' => ?_⟩
  have hPx : Rx.ok P := joinR_ok_r (joinR_ok_r hPR)
  have hP5 : R5.ok P := joinR_ok_l (joinR_ok_r hPR)
  have hP4 : R4.ok P := joinR_ok_l (joinR_ok_l hPR)
  have hPτ : Rτ.ok P := joinR_ok_r (joinR_ok_l hPR)
  have hν0 : P.ν0 ≤ min (min (kTip / 10) ν1) (r0 ^ 2 / 24) := hP ▸ hP₀x.1
  have hνk : P.ν0 ≤ kTip / 10 := hν0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνν1 : P.ν0 ≤ ν1 := hν0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνr : P.ν0 ≤ r0 ^ 2 / 24 := hν0.trans (min_le_right _ _)
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hKC0 : 0 ≤ (1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) := by
    have := xiStar_pos
    have : 0 ≤ CE := zero_le_one.trans hCE
    positivity
  obtain ⟨K, Kx, c0t, hK, hKx, hWt⟩ := hW P hνk hνr rs hrs hrsW CE C₁ Ct
    ((1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L)) hCE hC₁0 (zero_lt_one.trans_le hCt) hKC0
  obtain ⟨K4, c04, hK4, hF4⟩ := hfp' P hνν1 rs hrs hrs4' CE C₁ ((1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L)) hCE hC₁0 hKC0
  refine ⟨C₁' + (K + C₁' + Kx * (C₁ * C₁')) + K4, by positivity, fun D hD => ?_⟩
  obtain ⟨c04', h4c⟩ := h4P' P hP hP4 D hD
  obtain ⟨c0τ, hτc⟩ := hτP' P hP hPτ D hD
  obtain ⟨c05, h5c⟩ := h5P' P hP hP5 D hD
  refine ⟨max (max (max (max c0t c04) (max c04' c0τ)) (max c05 cg)) (max (max c1χ (300 * D)) ((16 * P.Kδ) ^ 2 + 1)), fun c hc d hd hS => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hc0t, hc04⟩, ⟨hc04', hc0τ⟩⟩, ⟨hc05, hcg⟩⟩, ⟨hc1χ', hc300⟩, hcK⟩ := hc
  have hc1 : 1 ≤ c := by
    have : (16 * P.Kδ) ^ 2 + 1 ≤ c := hcK
    nlinarith only [this, sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith only [hc1]
  have hd1 : |d| ≤ 1 / 100 := hd.trans (d_small hD hc1 hc300)
  have hc1' : 1 < c := by
    have hK := P.Kδ_pos
    have : 0 < (16 * P.Kδ) ^ 2 := by positivity
    linarith only [hcK, this]
  have hδ0 := UpperE1.delta_pos P.toCutoffParams hc1'
  have hδ4 := UpperE1.delta_lt_quarter P.toCutoffParams hcK
  obtain ⟨⟨_, Cb', -, -, -, hCb'le, hcombS⟩, ⟨Cm0, Cm0', -, hCm0le, -, hCm0'le, hsiteS⟩⟩ := hS
  have hsiteS' := SiteModelOut_mono hc1 hCm0le hCm0'le hsiteS
  obtain ⟨Cpre, B1, hCp, hB1, hE4⟩ := h4c c hc04' d hd
  obtain ⟨hsd, hτC2, hτder⟩ := hτc c hc0τ d hd
  obtain ⟨C5', -, -, henv, hhank, -⟩ := h5c c hc05 d hd
  have hglim : xiStar + rxs ≤ xsplit P.toCutoffParams c := hP ▸ hgap c hcg
  have hξp := xiStar_pos
  have hlo0 : 0 < xiStar - rs := by linarith only [hrsξ, hξp]
  have hlh : xiStar - rs ≤ xsplit P.toCutoffParams c := by linarith only [hglim, hrxs, hrs]
  have hξwin : xiStar ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c) :=
    ⟨by linarith only [hrs], by linarith only [hglim, hrxs]⟩
  have hχ1 : xiStar < chi1 P.toCutoffParams c d := by rw [hP]; exact (hχ c hc1χ' d hd1).1
  have hpt : ∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c), _ := fun x hx => hE4 x hx.1 hx.2
  have hCpK : |Cpre xiStar| ≤ (1 + 2 * CE) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) := by
    have hpos0 := (hpt xiStar hξwin).1
    have hcp := hcpre Cpre CE (delta P.toCutoffParams c) c xiStar 0 hCp (by linarith only [hCE]) hδ0.le
      (by linarith only [hδ4]) hc1 le_rfl (by simp) (fun y hy => by
        have : y = xiStar := le_antisymm hy.2 hy.1
        subst this; exact (hpt _ hξwin).2.1) ((hpt xiStar hξwin).2.2.2.1 le_rfl)
    rw [abs_of_pos hpos0]
    linarith only [hcp]
  have hCB : ∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c), |deriv Cpre x| ≤ CE ∧
      |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ CE * c ^ (-(2 / 3) : ℝ) := fun x hx =>
    ⟨(hpt x hx).2.1, (hpt x hx).2.2.1⟩
  have hhat : ContinuousOn (hhatProf P c d) (Icc (xiStar - rs) (xsplit P.toCutoffParams c)) := by
    refine hhank.comp (by fun_prop : ContinuousOn (fun x : ℝ => c * x ^ 2 / 3) _) (fun x hx => ?_)
    show 0 ≤ c * x ^ 2 / 3
    have := hlo0.trans_le hx.1
    positivity
  have hE1 : ∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c), -1 < kappaComb * sigmaHat P.toCutoffParams c x →
      |windowEtilde P c d Cpre B1 x| ≤
        CE * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * sigmaHat P.toCutoffParams c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
          c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * sigmaHat P.toCutoffParams c x) 0) ^ (1 / 2 : ℝ) *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) *
              max (kappaComb * sigmaHat P.toCutoffParams c x) 0))) := by
    intro x hx hv
    obtain ⟨-, -, -, -, -, hl1, -⟩ := hpt x hx
    exact hl1 hv
  have hE2 : ∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c), kappaComb * sigmaHat P.toCutoffParams c x ≤ -1 →
      |windowEtilde P c d Cpre B1 x| ≤
        CE * (c ^ (-(2 / 3) : ℝ) *
            Real.exp (-(|kappaComb * sigmaHat P.toCutoffParams c x| ^ (3 / 2 : ℝ) / CE)) + c ^ (-(3 / 2) : ℝ)) := by
    intro x hx hv
    obtain ⟨-, -, -, -, -, -, hl2⟩ := hpt x hx
    exact hl2 hv
  have hband : ∀ x : ℝ, chi1 P.toCutoffParams c d ≤ x → x ≤ xsplit P.toCutoffParams c →
      |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
          (kappaComb * sigmaHat P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
        combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
      CE * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P.toCutoffParams c x)⁻¹) *
        (combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x) := fun x hx1 hx2 =>
    (hpt x ⟨by linarith only [hχ1, hx1, hrs], hx2⟩).2.2.2.2.1 hx1
  have hTot := hWt c hc0t C₁' d hd1 hsiteS' Cpre B1 hCp hB1 hCpK hCB hτC2
    (fun x hx => (hτder x hx).1) hsd hhat hE1 hE2 hband
  have hFP := hF4 c hc04 C₁' d hd1 hsiteS' Cpre hCp hCpK
    (fun x hx => ⟨(hpt x hx).1, (hpt x hx).2.1, (hpt x hx).2.2.2.1, (hpt x hx).2.2.2.2.1⟩)
  have hε : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.log_nonneg hc1)
  have hH1 := hcombS.trans (mul_le_mul_of_nonneg_right hCb'le hε)
  have hfin := window_of_parts P hc0 hlo0 hlh henv hhank hH1 hTot hFP
  unfold C14Window
  refine hfin.trans (le_of_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowOf.c14_window_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_window_of

/-- **`c14_vacuum`**, conditional on the finite-part statement `FinitePartWindow` (steps (4a), (4b)). -/
theorem c14_vacuum_of (h1 : E1) (h3 : E3) (h4 : E4) (h4b : E4b) (h4bL : E4bLobe) (h4cA : E4cAll) (h5 : E5)
    (h6 : E6) (h7 : E7) (h8 : E8) (h8vi : E8vi) (h9 : E9) (h10 : E10) (hτ : ETauReg) (hcs : ECsubReg)
    (hfp : ∀ τ0 a0 : ℝ, 0 < τ0 → 1 ≤ a0 → FinitePartWindow τ0 a0) :
    UniformEstBuf fun _ _ CV P c d => UpperA5Assemble.C14Vacuum CV P c d :=
  UpperA5Assemble.c14_vacuum_of_window h1 h3 h5 h6 h9
    (c14_window_of h4cA h4b h4bL h4 h5 hτ hcs h7 h8 h8vi h10 hfp)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowOf.c14_vacuum_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowOf
