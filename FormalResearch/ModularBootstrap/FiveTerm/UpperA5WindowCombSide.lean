module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSigned
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMultiplier
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowShell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Of
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10TipWin

/-! The physical comb integral in the window against the continuous Airy window (`cts:upper-vac`,
`ctu:upper-transfer`): the pointwise assembly of the freezing estimate with the signed, moment,
and comb-quadrature bounds, generalised over `(D, T)` (`C14CombSideOf`, `window_comb_side_ofOf`)
with the Virasoro `window_comb_side_of` re-derived from it. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide

open UpperDesign OuterStrip UpperE8 UpperE10 UpperA4Pref UpperA5WindowDensity
  UpperA5WindowCombQuad UpperA5WindowCombEstimate UpperA5WindowPhysComb
  UpperA5WindowPhysical UpperA5WindowMoments UpperA5WindowSigned UpperA5WindowMultiplier
  UpperA5WindowChart UpperA5HatChart UpperA5WindowShell UpperA5WindowFreeze
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

/-- `lam c = k_tip^(-2/3) * (c^(-1/3))^2`. -/
theorem lam_eq_cp {c : ℝ} (hc : 1 ≤ c) :
    lam c = kTip ^ (-(2 / 3) : ℝ) * (c ^ (-(1 / 3) : ℝ)) ^ 2 := by
  have hc0 : 0 < c := by linarith only [hc]
  obtain ⟨-, -, h23, -⟩ := cp_facts hc
  rw [← h23]
  exact Real.mul_rpow kTip_pos.le hc0.le

/-- `λ sqrt(1 + R') ≤ q c^(-1/3)` for `R' = κ τ0 / (2 λ)`. -/
theorem lam_sqrt_le {c τ0 : ℝ} (hc : 1 ≤ c) (hτ0 : 0 < τ0) :
    lam c * Real.sqrt (1 + kappaComb * τ0 / (2 * lam c)) ≤
      Real.sqrt (kTip ^ (-(2 / 3) : ℝ) * (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2)) *
        c ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith only [hc]
  obtain ⟨hcp0, hcp1, -⟩ := cp_facts hc
  have hk := kappaComb_pos
  have hl0 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  have hlam : 0 < lam c := UpperE8.lam_pos' hc0
  have hlamdef := lam_eq_cp hc
  set cp := c ^ (-(1 / 3) : ℝ)
  set l0 := kTip ^ (-(2 / 3) : ℝ)
  have hlR : lam c * (kappaComb * τ0 / (2 * lam c)) = kappaComb * τ0 / 2 := by field_simp
  have h1 : lam c * Real.sqrt (1 + kappaComb * τ0 / (2 * lam c)) =
      Real.sqrt (lam c ^ 2 * (1 + kappaComb * τ0 / (2 * lam c))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
  have h2 : Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2)) * cp =
      Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2) * cp ^ 2) := by
    rw [Real.sqrt_mul (show 0 ≤ l0 * (l0 + kappaComb * τ0 / 2) by positivity) (cp ^ 2),
      Real.sqrt_sq hcp0.le]
  rw [h1, h2]
  refine Real.sqrt_le_sqrt ?_
  have : lam c ^ 2 * (1 + kappaComb * τ0 / (2 * lam c)) = lam c ^ 2 + lam c * (kappaComb * τ0 / 2) := by
    rw [← hlR]; ring
  rw [this, hlamdef]
  have hq : cp ^ 4 ≤ cp ^ 2 := pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num)
  nlinarith only [hq, hl0, hk, hτ0, mul_pos hk hτ0, mul_nonneg (sq_nonneg l0) (sub_nonneg.mpr hq)]

/-- The first moment bound of the window is `O(c^(-1/3))`. -/
theorem first_moment_num {c τ0 C8 C0 : ℝ} (hc : 1 ≤ c) (hτ0 : 0 < τ0) (hC8 : 0 ≤ C8) (_hC0 : 0 ≤ C0) :
    C8 * ((4 * lam c / kappaComb) * (4 * (1 + kappaComb * τ0 / (2 * lam c)) ^ (1 / 2 : ℝ)) +
        (4 * lam c * (C0 / (c * lam c))) * 4) ≤
      C8 * ((16 / kappaComb * Real.sqrt (kTip ^ (-(2 / 3) : ℝ) *
        (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2))) * c ^ (-(1 / 3) : ℝ) +
          16 * C0 * (c ^ (-(1 / 3) : ℝ)) ^ 3) := by
  have hc0 : 0 < c := by linarith only [hc]
  obtain ⟨hcp0, hcp1, h23, h43, hinv, -⟩ := cp_facts hc
  have hk := kappaComb_pos
  have hlam : 0 < lam c := UpperE8.lam_pos' hc0
  have hsq := lam_sqrt_le hc hτ0
  refine mul_le_mul_of_nonneg_left ?_ hC8
  rw [← Real.sqrt_eq_rpow]
  have e1 : (4 * lam c / kappaComb) * (4 * Real.sqrt (1 + kappaComb * τ0 / (2 * lam c))) =
      16 / kappaComb * (lam c * Real.sqrt (1 + kappaComb * τ0 / (2 * lam c))) := by
    field_simp; ring
  have e2 : (4 * lam c * (C0 / (c * lam c))) * 4 = 16 * C0 * (c ^ (-(1 / 3) : ℝ)) ^ 3 := by
    rw [← hinv]; field_simp; ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 / kappaComb)
  linarith only [this]

/-- The constant of the comb-side estimate. -/
noncomputable def combSideB (K C0 τ0 Qc C7 C8 Mw Cs : ℝ) : ℝ :=
  Qc + (K + 2 * C7) * Cs +
    Mw * ((K + C7) * C8 * (16 / kappaComb * Real.sqrt (kTip ^ (-(2 / 3) : ℝ) *
        (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2)) + 16 * C0) + kappaComb * C7 +
      12 * (K + C7 * (1 + kTip ^ (-(2 / 3) : ℝ))) ^ 2 * C8)

theorem combSideB_mono {K C0 τ0 Qc C7 C8 Mw Cs Qc' C7' C8' Mw' Cs' : ℝ} (hK : 0 ≤ K) (hC0 : 0 ≤ C0)
    (hτ0 : 0 < τ0) (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8) (hM : 0 ≤ Mw) (hCs : 0 ≤ Cs)
    (h1 : Qc ≤ Qc') (h2 : C7 ≤ C7') (h3 : C8 ≤ C8') (h4 : Mw ≤ Mw') (h5 : Cs ≤ Cs') :
    combSideB K C0 τ0 Qc C7 C8 Mw Cs ≤ combSideB K C0 τ0 Qc' C7' C8' Mw' Cs' := by
  have hk := kappaComb_pos
  have hl0 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  unfold combSideB
  have hq : 0 ≤ Real.sqrt (kTip ^ (-(2 / 3) : ℝ) * (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2)) :=
    Real.sqrt_nonneg _
  have h7' : 0 ≤ C7' := hC7.trans h2
  have h8' : 0 ≤ C8' := hC8.trans h3
  have h9' : 0 ≤ Mw' := hM.trans h4
  have h10' : 0 ≤ Cs' := hCs.trans h5
  gcongr

/-- Generic pointwise assembly of the physical comb integral against the continuous Airy window
and the sample sum. -/
private theorem window_comb_side_core_gen {N : ℕ}
    {c d lo hi τ0 C7 C8 Mw Cs K C0 Qc : ℝ} {W : ℂ → ℂ}
    {σ wC pw H uP Esm Xi : ℝ → ℝ} {χ : ℕ → ℝ} {Pi : ℕ → ℝ}
    (hc : 3 ≤ c) (hτ0 : 0 < τ0) (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8) (hMw : 0 ≤ Mw) (hCs : 0 ≤ Cs)
    (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (_hQc : 0 ≤ Qc)
    (hlox : lo ≤ xiStar) (hxhi : xiStar ≤ hi) (hWc : Continuous W)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hσ' : ContinuousOn (deriv σ) (Icc lo hi))
    (hL : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv σ x)
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * σ x)| < kappaComb * τ0 / (2 * lam c))
    (hξ0 : |σ xiStar| ≤ C0 / (c * lam c))
    (hHdiff : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ H x)
    (hHb_pt : ∀ x ∈ Icc lo hi, |H x| ≤ K / c)
    (hHd_pt : ∀ x ∈ Icc lo hi, |deriv H x| ≤ K / c)
    (hEsm : ContDiff ℝ 1 Esm) (hXic : Continuous Xi)
    (hpt : ∀ x ∈ Icc lo hi, pw x * (uP x * Real.exp (c * Lfun x)) =
      wC x * (W ((-(kappaComb * σ x) : ℝ) : ℂ)).re * (kappaComb * deriv σ x) *
        ((1 + H x) * Real.exp (Esm x + Xi x)))
    (hb1 : ∀ x ∈ Icc lo hi, |Esm x| + |deriv Esm x| ≤ C7 / c)
    (hb3 : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤
      C7 * (c⁻¹ + lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ)))
    (hXi0 : |Xi xiStar| ≤ C7 / c)
    (hXint : IntervalIntegrable (fun x =>
      ‖W ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv σ x) volume lo hi)
    (hXI : ∫ x in lo..hi,
      ‖W ((-(kappaComb * σ x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| * deriv σ x ≤
      C7 * c ^ (-(4 / 3) : ℝ) * Real.log c)
    (h8 : ∀ z : ℂ, ‖W z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hwA : ContinuousOn wC (Icc lo hi))
    (hwb : ∀ x ∈ Icc lo hi, |wC x| ≤ Mw)
    (hs : |∫ x in lo..hi, wC x * (W ((-(kappaComb * σ x) : ℝ) : ℂ)).re * (kappaComb * deriv σ x)| ≤
      Cs * c ^ (-(1 / 3) : ℝ))
    (hd : |(∫ x in lo..hi, wC x *
        ((W ((-(kappaComb * σ x) : ℝ) : ℂ)).re - (fAiry ((-(kappaComb * σ x) : ℝ) : ℂ)).re) *
        (kappaComb * deriv σ x)) + d -
      ∑ n ∈ Finset.Icc 2 N, wC (χ n) * Pi n| ≤ Qc * (c ^ (-(4 / 3) : ℝ) * Real.log c))
    (hr1 : (K + C7 * (1 + kTip ^ (-(2 / 3) : ℝ))) * c ^ (-(2 / 3) : ℝ) ≤ 1) :
    |(∫ x in lo..hi, pw x * (uP x * Real.exp (c * Lfun x))) + d -
      ((∑ n ∈ Finset.Icc 2 N, wC (χ n) * Pi n) +
        ∫ x in lo..hi, wC x * (fAiry ((-(kappaComb * σ x) : ℝ) : ℂ)).re * (kappaComb * deriv σ x))| ≤
      combSideB K C0 τ0 Qc C7 C8 Mw Cs * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  classical
  have hc1 : (1 : ℝ) ≤ c := by linarith only [hc]
  have hc0 : 0 < c := by linarith only [hc]
  obtain ⟨hcp0, hcp1, h23, h43, hinv, -, -⟩ := cp_facts hc1
  have hlog1 := UpperE8.one_le_log_three hc
  have hk := kappaComb_pos
  have hlam : 0 < lam c := UpperE8.lam_pos' hc0
  have hl0 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  have hlamdef := lam_eq_cp hc1
  set cp := c ^ (-(1 / 3) : ℝ) with hcpdef
  set l0 := kTip ^ (-(2 / 3) : ℝ) with hl0def
  set R' := kappaComb * τ0 / (2 * lam c) with hR'def
  have hR' : 0 < R' := by positivity
  have hlh : lo ≤ hi := hlox.trans hxhi
  have hx0 : xiStar ∈ Icc lo hi := ⟨hlox, hxhi⟩
  set Wx : ℝ → ℝ := fun x => (W ((-(kappaComb * σ x) : ℝ) : ℂ)).re with hWdef
  set F : ℝ → ℝ := fun x => (fAiry ((-(kappaComb * σ x) : ℝ) : ℂ)).re with hFdef
  set J : ℝ → ℝ := fun x => kappaComb * deriv σ x with hJdef
  have hσc : ContinuousOn σ (Icc lo hi) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have huc : ContinuousOn (fun x => -(kappaComb * σ x)) (Icc lo hi) :=
    (continuousOn_const.mul hσc).neg
  have hWr : Continuous (fun u : ℝ => (W (u : ℂ)).re) :=
    Complex.continuous_re.comp (hWc.comp Complex.continuous_ofReal)
  have hFr : Continuous (fun u : ℝ => (fAiry (u : ℂ)).re) :=
    Complex.continuous_re.comp (UpperE8.fAiry_differentiable.continuous.comp Complex.continuous_ofReal)
  have hWcb : ∀ u : ℝ, |(W (u : ℂ)).re| ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ) := fun u => by
    have h := h8 (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    have hq : 0 ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ) := mul_nonneg hC8 (Real.rpow_nonneg (by positivity) _)
    calc |(W (u : ℂ)).re| ≤ ‖W (u : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := h
      _ ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ) * 1 := mul_le_mul_of_nonneg_left (airyEnv_real_le_one u) hq
      _ = _ := mul_one _
  have hWcont : ContinuousOn Wx (Icc lo hi) := hWr.comp_continuousOn huc
  have hFc : ContinuousOn F (Icc lo hi) := hFr.comp_continuousOn huc
  have hJc : ContinuousOn J (Icc lo hi) := continuousOn_const.mul hσ'
  have hJ0 : ∀ x ∈ Icc lo hi, 0 ≤ J x := fun x hx =>
    mul_nonneg hk.le ((by positivity : (0 : ℝ) ≤ 1 / (4 * lam c)).trans (hL x hx))
  have hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv σ x := fun x hx =>
    (by positivity : (0 : ℝ) ≤ 1 / (4 * lam c)).trans (hL x hx)
  have hHc : ContinuousOn H (Icc lo hi) := fun x hx => (hHdiff x hx).continuousAt.continuousWithinAt
  have hEsd : ∀ x, DifferentiableAt ℝ Esm x := fun x => (hEsm.differentiable (by norm_num)) x
  -- splitting of the Airy window
  have hI1 : IntervalIntegrable (fun x => wC x * Wx x * J x) volume lo hi :=
    ((hwA.mul hWcont).mul hJc).intervalIntegrable_of_Icc hlh
  have hI2 : IntervalIntegrable (fun x => wC x * F x * J x) volume lo hi :=
    ((hwA.mul hFc).mul hJc).intervalIntegrable_of_Icc hlh
  have hsplit : (∫ x in lo..hi, wC x * (Wx x - F x) * J x) =
      (∫ x in lo..hi, wC x * Wx x * J x) - ∫ x in lo..hi, wC x * F x * J x := by
    rw [← intervalIntegral.integral_sub hI1 hI2]
    exact intervalIntegral.integral_congr fun x _ => by ring
  -- moments
  have hα : -R' ≤ -(kappaComb * σ hi) := by
    have := hch hi ⟨hlh, le_rfl⟩
    rw [abs_lt] at this
    exact this.1.le
  have hβ : -(kappaComb * σ lo) ≤ R' := by
    have := hch lo ⟨le_rfl, hlh⟩
    rw [abs_lt] at this
    exact this.2.le
  have hT : (∫ x in lo..hi, |Wx x| * J x) ≤ 4 * C8 := by
    have := window_weighted_abs_bound (g := fun u => (W (u : ℂ)).re) (κ := kappaComb)
      (σ := σ) (σ' := deriv σ) (a := 0) (b := 1) (B := C8) (R := R') (lo := lo) (hi := hi)
      (w := fun _ => 1) hlh le_rfl zero_le_one hC8 hR'.le hk.le hWr hWcb hσ hσ' hσ0
      continuousOn_const (fun _ _ => ⟨zero_le_one, by simp⟩) hα hβ
    simp only [mul_one, zero_mul, one_mul, zero_add] at this
    exact this.trans (le_of_eq (by ring))
  have hVb : (∫ x in lo..hi, |Wx x| * J x * |x - xiStar|) ≤
      C8 * ((4 * lam c / kappaComb) * (4 * (1 + R') ^ (1 / 2 : ℝ)) +
        (4 * lam c * (C0 / (c * lam c))) * 4) := by
    refine window_weighted_abs_bound (g := fun u => (W (u : ℂ)).re) (κ := kappaComb)
      (σ := σ) (σ' := deriv σ) (a := 4 * lam c / kappaComb) (b := 4 * lam c * (C0 / (c * lam c)))
      (B := C8) (R := R') (lo := lo) (hi := hi) (w := fun x => |x - xiStar|)
      hlh (by positivity) (by positivity) hC8 hR'.le hk.le hWr hWcb hσ hσ' hσ0
      ((continuous_id.sub continuous_const).abs.continuousOn)
      (fun x hx => ⟨abs_nonneg _, ?_⟩) hα hβ
    have hexp := window_chart_expanding hσ hL hx0 hx
    have hl4 : 0 < 4 * lam c := by positivity
    have h1 : |x - xiStar| ≤ 4 * lam c * |σ x - σ xiStar| := by
      have := mul_le_mul_of_nonneg_left hexp hl4.le
      rw [← mul_assoc, show 4 * lam c * (1 / (4 * lam c)) = 1 by field_simp, one_mul] at this
      exact this
    have h2 : |σ x - σ xiStar| ≤ |σ x| + C0 / (c * lam c) :=
      (abs_sub _ _).trans (by linarith only [hξ0])
    have h3 : (4 * lam c / kappaComb) * |-(kappaComb * σ x)| = 4 * lam c * |σ x| := by
      rw [abs_neg, abs_mul, abs_of_pos hk]; field_simp
    rw [h3]
    nlinarith only [h1, h2, hl4]
  have hV : (∫ x in lo..hi, |Wx x| * J x * |x - xiStar|) ≤
      C8 * ((16 / kappaComb * Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2))) * cp + 16 * C0 * cp ^ 3) :=
    hVb.trans (first_moment_num hc1 hτ0 hC8 hC0)
  -- the oscillation integral
  have hXb : (∫ x in lo..hi, |Wx x| * J x * |Xi x - Xi xiStar|) ≤
      kappaComb * (C7 * c ^ (-(4 / 3) : ℝ) * Real.log c) := by
    have hcI : ContinuousOn (fun x => |Wx x| * J x * |Xi x - Xi xiStar|) (Icc lo hi) :=
      (hWcont.abs.mul hJc).mul ((hXic.continuousOn.sub continuousOn_const).abs)
    calc (∫ x in lo..hi, |Wx x| * J x * |Xi x - Xi xiStar|)
        ≤ ∫ x in lo..hi, kappaComb * (‖W ((-(kappaComb * σ x) : ℝ) : ℂ)‖ *
            |Xi x - Xi xiStar| * deriv σ x) := by
          refine intervalIntegral.integral_mono_on hlh (hcI.intervalIntegrable_of_Icc hlh)
            (hXint.const_mul kappaComb) fun x hx => ?_
          have h1 : |Wx x| ≤ ‖W ((-(kappaComb * σ x) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
          have h2 := hσ0 x hx
          simp only [hJdef]
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 h2) (abs_nonneg (Xi x - Xi xiStar))
          nlinarith only [this, hk]
      _ = kappaComb * ∫ x in lo..hi, ‖W ((-(kappaComb * σ x) : ℝ) : ℂ)‖ *
            |Xi x - Xi xiStar| * deriv σ x := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hXI hk.le
  -- the multiplier and error scale
  set r := (K + C7 * (1 + l0)) * cp ^ 2 with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1' : r ≤ 1 := by rw [hrdef, ← h23]; exact hr1
  have hcp32 : cp ^ 3 ≤ cp ^ 2 := pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num)
  have hKc : K / c = K * cp ^ 3 := by rw [div_eq_mul_inv, hinv]
  have hCc : C7 / c = C7 * cp ^ 3 := by rw [div_eq_mul_inv, hinv]
  have hHb : ∀ x ∈ Icc lo hi, |H x| ≤ r := fun x hx => by
    refine (hHb_pt x hx).trans ?_
    rw [hKc, hrdef]
    have : K * cp ^ 3 ≤ K * cp ^ 2 := mul_le_mul_of_nonneg_left hcp32 hK
    nlinarith only [this, mul_nonneg hC7 (add_nonneg zero_le_one hl0.le), sq_nonneg cp]
  have hEb : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤ r := fun x hx => by
    refine (hb3 x hx).trans ?_
    have hp : (1 + |σ x|) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [abs_nonneg (σ x)]) (by norm_num)
    have h1 : lam c * (1 + |σ x|) ^ (-(1 / 2) : ℝ) ≤ l0 * cp ^ 2 := by
      rw [hlamdef]
      exact mul_le_of_le_one_right (by positivity) hp
    have h2 : c⁻¹ ≤ cp ^ 2 := hinv ▸ hcp32
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hC7
    rw [hrdef]
    nlinarith only [h3, hK, sq_nonneg cp, mul_nonneg hK (sq_nonneg cp)]
  have hvar : ∀ x ∈ Icc lo hi, |H x + Esm x - (H xiStar + Esm xiStar)| ≤ (K / c + C7 / c) * |x - xiStar| :=
    fun x hx => window_variation_of_deriv hHdiff (fun y _ => hEsd y)
      (fun y hy => by
        have h1 := hHd_pt y hy
        have h2 := hb1 y hy
        have h3 := abs_nonneg (Esm y)
        linarith only [h1, h2, h3]) hx hx0
  have hfr_raw := freeze_signed_window (lo := lo) (hi := hi) (x₀ := xiStar)
    (r := r) (M := Mw) (S := Cs * cp) (T := 4 * C8)
    (V := C8 * ((16 / kappaComb * Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2))) * cp + 16 * C0 * cp ^ 3))
    (X := kappaComb * (C7 * c ^ (-(4 / 3) : ℝ) * Real.log c)) (ℓ := K / c + C7 / c)
    hlh hr0 hr1' hMw (by positivity) hwA hWcont hJc hHc hEsm.continuous.continuousOn
    hXic.continuousOn hJ0 hwb hHb hEb hvar hs hT hV hXb
  have hcong : (∫ x in lo..hi, pw x * (uP x * Real.exp (c * Lfun x))) =
      ∫ x in lo..hi, wC x * Wx x * J x * ((1 + H x) * Real.exp (Esm x + Xi x)) := by
    refine intervalIntegral.integral_congr fun x hx' => ?_
    rw [uIcc_of_le hlh] at hx'
    exact hpt x hx'
  have hfr : |(∫ x in lo..hi, pw x * (uP x * Real.exp (c * Lfun x))) -
      ∫ x in lo..hi, wC x * Wx x * J x| ≤
      |H xiStar + Esm xiStar + Xi xiStar| * (Cs * cp) +
        Mw * ((K / c + C7 / c) *
          (C8 * ((16 / kappaComb * Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2))) * cp + 16 * C0 * cp ^ 3)) +
          kappaComb * (C7 * c ^ (-(4 / 3) : ℝ) * Real.log c) + 3 * r ^ 2 * (4 * C8)) := by
    rwa [hcong]
  -- numerics
  have hcp4 : c ^ (-(4 / 3) : ℝ) = cp ^ 4 := h43
  set e := cp ^ 4 * Real.log c with hedef
  have he : cp ^ 4 ≤ e := by
    rw [hedef]; nlinarith only [pow_pos hcp0 4, hlog1]
  have he0 : 0 ≤ e := (pow_pos hcp0 4).le.trans he
  have hq0 : 0 ≤ Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2)) := Real.sqrt_nonneg _
  set q := Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2)) with hqdef
  have h0x : |H xiStar + Esm xiStar + Xi xiStar| ≤ (K + 2 * C7) * cp ^ 3 := by
    have h1 := hHb_pt xiStar hx0
    have h2 := hb1 xiStar hx0
    have h3 := abs_nonneg (deriv Esm xiStar)
    have h4 := abs_add_three (H xiStar) (Esm xiStar) (Xi xiStar)
    have h5 := hXi0
    rw [hKc] at h1
    rw [hCc] at h2 h5
    nlinarith only [h1, h2, h3, h4, h5]
  have t1 : |H xiStar + Esm xiStar + Xi xiStar| * (Cs * cp) ≤ (K + 2 * C7) * Cs * e := by
    have h1 := mul_le_mul h0x le_rfl (by positivity : 0 ≤ Cs * cp)
      (by positivity : 0 ≤ (K + 2 * C7) * cp ^ 3)
    have h4 : (K + 2 * C7) * cp ^ 3 * (Cs * cp) = (K + 2 * C7) * Cs * cp ^ 4 := by ring
    have h2 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (K + 2 * C7) * Cs)
    nlinarith only [h1, h2, h4]
  have t2 : (K / c + C7 / c) *
      (C8 * ((16 / kappaComb * q) * cp + 16 * C0 * cp ^ 3)) ≤
      (K + C7) * C8 * (16 / kappaComb * q + 16 * C0) * e := by
    rw [hKc, hCc]
    have hcp6 : cp ^ 6 ≤ cp ^ 4 := pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num)
    have h1 : (K * cp ^ 3 + C7 * cp ^ 3) * (C8 * ((16 / kappaComb * q) * cp + 16 * C0 * cp ^ 3)) =
        (K + C7) * C8 * ((16 / kappaComb * q) * cp ^ 4 + 16 * C0 * cp ^ 6) := by ring
    rw [h1]
    have hA : 0 ≤ (K + C7) * C8 := by positivity
    have h2 : (16 / kappaComb * q) * cp ^ 4 + 16 * C0 * cp ^ 6 ≤ (16 / kappaComb * q + 16 * C0) * e := by
      have := mul_le_mul_of_nonneg_left hcp6 (by positivity : 0 ≤ 16 * C0)
      have h3 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16 / kappaComb * q + 16 * C0)
      nlinarith only [this, h3, he, mul_nonneg (by positivity : 0 ≤ 16 / kappaComb * q) (sub_nonneg.mpr he)]
    calc _ ≤ (K + C7) * C8 * ((16 / kappaComb * q + 16 * C0) * e) := mul_le_mul_of_nonneg_left h2 hA
      _ = _ := by ring
  have t3 : kappaComb * (C7 * c ^ (-(4 / 3) : ℝ) * Real.log c) ≤ kappaComb * C7 * e := by
    rw [hcp4, hedef]; exact le_of_eq (by ring)
  have t4 : 3 * r ^ 2 * (4 * C8) ≤ 12 * (K + C7 * (1 + l0)) ^ 2 * C8 * e := by
    have : 3 * r ^ 2 * (4 * C8) = 12 * (K + C7 * (1 + l0)) ^ 2 * C8 * cp ^ 4 := by rw [hrdef]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have t5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t2 t3) t4) hMw
  have hd' : |(∫ x in lo..hi, wC x * (Wx x - F x) * J x) + d -
      ∑ n ∈ Finset.Icc 2 N, wC (χ n) * Pi n| ≤ Qc * e := by
    refine hd.trans (le_of_eq ?_)
    rw [hcp4]
  rw [hsplit] at hd'
  have hfinal : |(∫ x in lo..hi, pw x * (uP x * Real.exp (c * Lfun x))) + d -
      ((∑ n ∈ Finset.Icc 2 N, wC (χ n) * Pi n) + ∫ x in lo..hi, wC x * F x * J x)| ≤
      |(∫ x in lo..hi, pw x * (uP x * Real.exp (c * Lfun x))) -
        ∫ x in lo..hi, wC x * Wx x * J x| +
      |(∫ x in lo..hi, wC x * Wx x * J x) - (∫ x in lo..hi, wC x * F x * J x) + d -
        ∑ n ∈ Finset.Icc 2 N, wC (χ n) * Pi n| := by
    refine le_of_eq_of_le ?_ (abs_add_le _ _)
    congr 1
    ring
  refine hfinal.trans ?_
  rw [hcp4, ← hedef]
  unfold combSideB
  nlinarith only [hfr, hd', t1, t5, he0]

/-- **The physical comb integral against the continuous Airy window over `(D, T)`** (pointwise
assembly; `cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_comb_side_coreOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (hT : ThermalMatches D T) (P : UpperParams)
    {c d lo hi τ0 C7 C8 Mw Cs K C0 Qc : ℝ} {Esm Xi : ℝ → ℝ}
    (hc : 3 ≤ c) (hτ0 : 0 < τ0) (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8) (hMw : 0 ≤ Mw) (hCs : 0 ≤ Cs)
    (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (hQc : 0 ≤ Qc)
    (hlo0 : 0 < lo) (hlox : lo ≤ xiStar) (hxhi : xiStar ≤ hi)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)) (Icc lo hi))
    (hL : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)| <
      kappaComb * τ0 / (2 * lam c))
    (hξ0 : |UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar| ≤ C0 / (c * lam c))
    (hmult : ∀ x ∈ Icc lo hi,
      DifferentiableAt ℝ (windowPhysicalMultiplierOf D P.toCutoffParams c) x ∧
      |windowPhysicalMultiplierOf D P.toCutoffParams c x| ≤ K / c ∧
      |deriv (windowPhysicalMultiplierOf D P.toCutoffParams c) x| ≤ K / c ∧
      DifferentiableAt ℝ (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x) ∧
      DifferentiableAt ℝ langerTau x ∧
      1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c)) (langerTau x) ≠ 0)
    (hEsm : ContDiff ℝ 1 Esm) (hXic : Continuous Xi)
    (hid : ∀ x ∈ Icc lo hi, uProfOf D P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) *
        (4 * π * Real.sqrt kappaComb) * kappaComb *
        (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
        FexactOf D.toOuterTipDatum P.toCutoffParams c x *
        Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) +
          (Esm x + Xi x)))
    (hb1 : ∀ x ∈ Icc lo hi, |Esm x| + |deriv Esm x| ≤ C7 / c)
    (hb3 : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤
      C7 * (c⁻¹ + lam c * (1 + |UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)))
    (hXi0 : |Xi xiStar| ≤ C7 / c)
    (hXint : IntervalIntegrable (fun x =>
      ‖WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
        |Xi x - Xi xiStar| * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) volume lo hi)
    (hXI : ∫ x in lo..hi,
      ‖WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
        |Xi x - Xi xiStar| * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤
      C7 * c ^ (-(4 / 3) : ℝ) * Real.log c)
    (h8 : ∀ z : ℂ, ‖WtipOf D P c d z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hwA : ContinuousOn (windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c) (Icc lo hi))
    (hwb : ∀ x ∈ Icc lo hi, |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x| ≤ Mw)
    (hs : |∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
        (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)| ≤
      Cs * c ^ (-(1 / 3) : ℝ))
    (hd : |(∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
        ((WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re -
          (fAiry ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re) *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)) + d -
      ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
          (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n| ≤
      Qc * (c ^ (-(4 / 3) : ℝ) * Real.log c))
    (hr1 : (K + C7 * (1 + kTip ^ (-(2 / 3) : ℝ))) * c ^ (-(2 / 3) : ℝ) ≤ 1) :
    |(∫ x in lo..hi, windowPhysicalWeightOf D c x * (uProfOf D P c d x * Real.exp (c * Lfun x))) + d -
      ((∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c
            (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * Pi0Of D P c n) +
        ∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
          (fAiry ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
          (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x))| ≤
      combSideB K C0 τ0 Qc C7 C8 Mw Cs * (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  window_comb_side_core_gen (χ := fun n : ℕ => UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c n)
    hc hτ0 hC7 hC8 hMw hCs hK hC0 hQc hlox hxhi (UpperE7.continuous_WtipOf D P c d)
    hσ hσ' hL hch hξ0 (fun x hx => (hmult x hx).1) (fun x hx => (hmult x hx).2.1)
    (fun x hx => (hmult x hx).2.2.1) hEsm hXic
    (fun x hx => by
      have hE : uProfOf D P c d x * Real.exp (c * Lfun x) =
          windowPrefOf D.toOuterTipDatum P.toCutoffParams c x *
            (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
            Real.exp (Esm x + Xi x) := by
        rw [hid x hx, Real.exp_add]
        unfold windowPrefOf
        ring
      rw [window_e7_physical_pointwiseOf D T hT P (by linarith only [hc]) (hlo0.trans_le hx.1)
        (hmult x hx).2.2.2.1 (hmult x hx).2.2.2.2.2 (hmult x hx).2.2.2.2.1 hE]
      unfold windowPhysicalMultiplierOf
      ring)
    hb1 hb3 hXi0 hXint hXI h8 hwA hwb hs hd hr1

/-- **The physical comb integral against the continuous Airy window** (pointwise assembly). -/
theorem window_comb_side_core (P : UpperParams)
    {c d lo hi τ0 C7 C8 Mw Cs K C0 Qc : ℝ} {Esm Xi : ℝ → ℝ}
    (hc : 3 ≤ c) (hτ0 : 0 < τ0) (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8) (hMw : 0 ≤ Mw) (hCs : 0 ≤ Cs)
    (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (hQc : 0 ≤ Qc)
    (hlo0 : 0 < lo) (hlox : lo ≤ xiStar) (hxhi : xiStar ≤ hi)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P.toCutoffParams c)
      (deriv (sigmaHat P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc lo hi))
    (hL : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (sigmaHat P.toCutoffParams c) x)
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * sigmaHat P.toCutoffParams c x)| <
      kappaComb * τ0 / (2 * lam c))
    (hξ0 : |sigmaHat P.toCutoffParams c xiStar| ≤ C0 / (c * lam c))
    (hmult : ∀ x ∈ Icc lo hi,
      DifferentiableAt ℝ (windowPhysicalMultiplier P.toCutoffParams c) x ∧
      |windowPhysicalMultiplier P.toCutoffParams c x| ≤ K / c ∧
      |deriv (windowPhysicalMultiplier P.toCutoffParams c) x| ≤ K / c ∧
      DifferentiableAt ℝ (psiDelta (delta P.toCutoffParams c)) (langerTau x) ∧
      DifferentiableAt ℝ langerTau x ∧
      1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x) ≠ 0)
    (hEsm : ContDiff ℝ 1 Esm) (hXic : Continuous Xi)
    (hid : ∀ x ∈ Icc lo hi, uProf P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) *
        (4 * π * Real.sqrt kappaComb) * kappaComb *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        Fexact P.toCutoffParams c x *
        Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) +
          (Esm x + Xi x)))
    (hb1 : ∀ x ∈ Icc lo hi, |Esm x| + |deriv Esm x| ≤ C7 / c)
    (hb3 : ∀ x ∈ Icc lo hi, |Esm x + Xi x| ≤
      C7 * (c⁻¹ + lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ)))
    (hXi0 : |Xi xiStar| ≤ C7 / c)
    (hXint : IntervalIntegrable (fun x =>
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x) volume lo hi)
    (hXI : ∫ x in lo..hi,
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x ≤ C7 * c ^ (-(4 / 3) : ℝ) * Real.log c)
    (h8 : ∀ z : ℂ, ‖Wtip P c d z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hwA : ContinuousOn (windowCombWeight P.toCutoffParams c) (Icc lo hi))
    (hwb : ∀ x ∈ Icc lo hi, |windowCombWeight P.toCutoffParams c x| ≤ Mw)
    (hs : |∫ x in lo..hi, windowCombWeight P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)| ≤ Cs * c ^ (-(1 / 3) : ℝ))
    (hd : |(∫ x in lo..hi, windowCombWeight P.toCutoffParams c x *
        ((Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re -
          (fAiry ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re) *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) + d -
      ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n| ≤
      Qc * (c ^ (-(4 / 3) : ℝ) * Real.log c))
    (hr1 : (K + C7 * (1 + kTip ^ (-(2 / 3) : ℝ))) * c ^ (-(2 / 3) : ℝ) ≤ 1) :
    |(∫ x in lo..hi, windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x))) + d -
      ((∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
          windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n) +
        ∫ x in lo..hi, windowCombWeight P.toCutoffParams c x *
          (fAiry ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          (kappaComb * deriv (sigmaHat P.toCutoffParams c) x))| ≤
      combSideB K C0 τ0 Qc C7 C8 Mw Cs * (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  window_comb_side_core_gen (χ := fun n : ℕ => chiTilde P.toCutoffParams c n)
    hc hτ0 hC7 hC8 hMw hCs hK hC0 hQc hlox hxhi (UpperE7.continuous_Wtip P c d)
    hσ hσ' hL hch hξ0 (fun x hx => (hmult x hx).1) (fun x hx => (hmult x hx).2.1)
    (fun x hx => (hmult x hx).2.2.1) hEsm hXic
    (fun x hx => by
      have hE : uProf P c d x * Real.exp (c * Lfun x) = PrefA4 P.toCutoffParams c x *
          (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Real.exp (Esm x + Xi x) := by
        rw [hid x hx, Real.exp_add]
        unfold PrefA4 prefOf
        ring
      rw [window_e7_physical_pointwise P (by linarith only [hc]) (hlo0.trans_le hx.1)
        (hmult x hx).2.2.2.1 (hmult x hx).2.2.2.2.2 (hmult x hx).2.2.2.2.1 hE]
      unfold windowPhysicalMultiplier
      ring)
    hb1 hb3 hXi0 hXint hXI h8 hwA hwb hs hd hr1

/-- **General-weight comb side of the window** (`cts:upper-vac`, `ctu:upper-transfer`): the
physical comb integral plus the charge, against the sample sum and the continuous Airy window,
over `D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum` (the `H1` input of
`window_of_parts`). -/
def C14CombSideOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  |(∫ x in (xiStar - rs)..(UpperE1.xsplitOf D.toOuterTipDatum P0 c),
      windowPhysicalWeightOf D c x * (uProfOf D P c d x * Real.exp (c * Lfun x))) + d -
    ((∑ n ∈ Finset.Icc 2 (Nsplit P0 c),
        windowCombWeightOf D.toOuterTipDatum T P0 c
          (UpperE1.chiTildeOf D.toOuterTipDatum P0 c n) * Pi0Of D P c n) +
      ∫ x in (xiStar - rs)..(UpperE1.xsplitOf D.toOuterTipDatum P0 c),
        windowCombWeightOf D.toOuterTipDatum T P0 c x *
          (fAiry ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x) : ℝ) : ℂ)).re *
          (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P0 c) x))| ≤
    C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The comb side of the window: the physical comb integral plus the charge, against the sample sum
and the continuous Airy window. -/
def C14CombSide (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  |(∫ x in (xiStar - rs)..(xsplit P0 c),
      windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x))) + d -
    ((∑ n ∈ Finset.Icc 2 (Nsplit P0 c), windowCombWeight P0 c (chiTilde P0 c n) * Pi0 P c n) +
      ∫ x in (xiStar - rs)..(xsplit P0 c), windowCombWeight P0 c x *
        (fAiry ((-(kappaComb * sigmaHat P0 c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (sigmaHat P0 c) x))| ≤
    C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- `σ̂^{(D)}(ξ_*) = c⁻¹ Ψ_δ^{(D)}(0) / λ` over `D : OuterTipDatum` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem sigma_xiStar_boundOf (D : OuterTipDatum) (P : CutoffParams) {c C0 : ℝ} (hc : 0 < c)
    (hψ : |UpperE0.psiDeltaOf D (delta P c) 0| ≤ C0) :
    |UpperE1.sigmaHatOf D P c xiStar| ≤ C0 / (c * lam c) := by
  have hlam : 0 < lam c := UpperE8.lam_pos' hc
  unfold UpperE1.sigmaHatOf UpperE1.tauHatOf
  rw [langerTau_xiStar, zero_add, abs_div, abs_of_pos hlam, abs_mul, abs_inv, abs_of_pos hc,
    div_le_div_iff₀ hlam (by positivity)]
  have : c⁻¹ * |UpperE0.psiDeltaOf D (delta P c) 0| * (c * lam c) =
      |UpperE0.psiDeltaOf D (delta P c) 0| * lam c := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hψ hlam.le

/-- `σ̂(ξ_*) = c⁻¹ Ψ_δ(0) / λ`. -/
theorem sigma_xiStar_bound (P : CutoffParams) {c C0 : ℝ} (hc : 0 < c)
    (hψ : |psiDelta (delta P c) 0| ≤ C0) :
    |sigmaHat P c xiStar| ≤ C0 / (c * lam c) := by
  have hlam : 0 < lam c := UpperE8.lam_pos' hc
  unfold sigmaHat tauHat
  rw [langerTau_xiStar, zero_add, abs_div, abs_of_pos hlam, abs_mul, abs_inv, abs_of_pos hc,
    div_le_div_iff₀ hlam (by positivity)]
  have : c⁻¹ * |psiDelta (delta P c) 0| * (c * lam c) = |psiDelta (delta P c) 0| * lam c := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hψ hlam.le

/-- Monotonicity in both constants. -/
def MonoSt (S : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop) : Prop :=
  ∀ rs C C' D D' P c d, 1 ≤ c → 1 ≤ C → C ≤ D → 0 ≤ C' → C' ≤ D' → S rs C C' P c d → S rs D D' P c d

theorem MonoSt.plus {S : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} : MonoSt (Plus S) := Plus.mono

theorem MonoSt.and {S T : ℝ → ℝ → ℝ → UpperParams → ℝ → ℝ → Prop} (h₁ : MonoSt S) (h₂ : MonoSt T) :
    MonoSt fun rs C C' P c d => S rs C C' P c d ∧ T rs C C' P c d :=
  fun rs C C' D D' P c d hc hC hCD hC' hCD' h =>
    ⟨h₁ rs C C' D D' P c d hc hC hCD hC' hCD' h.1, h₂ rs C C' D D' P c d hc hC hCD hC' hCD' h.2⟩

/-- Reverse Virasoro bridge for `E7`: `E7 → UpperE7.E7Of virasoroUpperDatum`. -/
theorem e7Of_of_virasoro (h : E7) : UpperE7.E7Of virasoroUpperDatum := by
  obtain ⟨r0, hr0, hS⟩ := h
  have hkt := kTip_pos
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨min r0 (ρ / 2), lt_min hr0 (half_pos hρ), fun rs hrs hrs' => ?_⟩
  have hrs0 : rs ≤ r0 := hrs'.trans (min_le_left _ _)
  have hrsρ : rs < ρ := lt_of_le_of_lt (hrs'.trans (min_le_right _ _)) (half_lt_self hρ)
  obtain ⟨R, hRν, hRP⟩ := hS rs hrs hrs0
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, -, hm⟩ := UpperE1.mid_point P0 hν
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hok => ?_⟩
  subst hPP
  obtain ⟨C', hC', hD⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩
  refine ⟨C', hC', fun Db hDb => ?_⟩
  obtain ⟨c0, hc0⟩ := hD Db hDb
  have hν0 := P.toCutoffParams.ν0_pos
  refine ⟨max (max c0 c1m) (max cv (2 / P.toCutoffParams.ν0)), fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_cv : cv ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc_ν : 2 / P.toCutoffParams.ν0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by
    have : 0 < 2 / P.toCutoffParams.ν0 := by positivity
    linarith
  have hN2 : 2 ≤ Nsplit P.toCutoffParams c := by
    have h2 : 2 ≤ P.toCutoffParams.ν0 * c := by
      have := (div_le_iff₀ hν0).mp hc_ν
      linarith only [this]
    exact Nat.le_floor (by exact_mod_cast h2)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams (a := ((j + 2 : ℕ) : ℝ)) hcpos
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hu := OuterStrip.uProfOf_virasoro P c d hsh hct
  have hxs := UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hxsge : xiStar ≤ xsplit P.toCutoffParams c := hct _ hN2 le_rfl
  obtain ⟨-, -, hW, -, -, -⟩ := hvir c hc_cv
  have hW' := hW P rfl d
  have hxs' : UpperE1.xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c =
      xsplit P.toCutoffParams c := hxs
  have hσ : ∀ x : ℝ, xiStar - ρ < x →
      UpperE1.sigmaHatOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c x =
        sigmaHat P.toCutoffParams c x := fun x hx => by
    unfold UpperE1.sigmaHatOf sigmaHat
    exact congrArg (· / lam c) (hwin P.toCutoffParams c x hx).1
  have hσd : ∀ x : ℝ, xiStar - ρ < x →
      deriv (UpperE1.sigmaHatOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c) x =
        deriv (sigmaHat P.toCutoffParams c) x := fun x hx => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using hσ y hy
  have hF : ∀ x : ℝ, xiStar - ρ < x →
      FexactOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c x = Fexact P.toCutoffParams c x :=
    fun x hx => (hwin P.toCutoffParams c x hx).2
  obtain ⟨Esm, Xi, h1, h2, h3, h4, h5, h6, h7⟩ := hc0 c hc_c0 d hd
  have hlo : xiStar - ρ < xiStar - rs := by linarith
  have hmem : ∀ x : ℝ, x ∈ Set.uIcc (xiStar - rs) (xsplit P.toCutoffParams c) → xiStar - ρ < x := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx <;> linarith [hx.1]
  have heqfun : ∀ x ∈ Set.uIcc (xiStar - rs) (xsplit P.toCutoffParams c),
      ‖WtipOf virasoroUpperDatum P c d ((-(kappaComb * UpperE1.sigmaHatOf virasoroUpperDatum.toOuterTipDatum
          P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (UpperE1.sigmaHatOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c) x =
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * |Xi x - Xi xiStar| *
        deriv (sigmaHat P.toCutoffParams c) x := fun x hx => by
    rw [hσ x (hmem x hx), hσd x (hmem x hx), hW']
  dsimp only
  rw [hxs']
  refine ⟨Esm, Xi, h1, h2, ?_, ?_, ?_, h6, ?_⟩
  · exact (intervalIntegrable_congr (fun x hx => (heqfun x (Set.uIoc_subset_uIcc hx)).symm)).mp h3
  · intro x hx1 hx2
    have hx := hσ x (by linarith)
    rw [hu, hW', hx, hF x (by linarith)]
    exact h4 x hx1 hx2
  · intro x hx1 hx2
    rw [hσ x (by linarith)]
    exact h5 x hx1 hx2
  · rw [intervalIntegral.integral_congr heqfun]
    exact h7

open UpperE8 in
/-- **The comb side of the window over `(D, T)`** (`C14CombSideOf D T`, Lemma C14 `cts:upper-vac`,
`ctu:upper-transfer`): the physical comb integral against the continuous Airy window and the sample
sum, from `ThermalMatches D T`, `E7Of D`, `E8Of D`, `E8viOf D`, and `E10Of D.toOuterTipDatum T`. -/
theorem window_comb_side_ofOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (hT : ThermalMatches D T)
    (h7 : UpperE7.E7Of D) (h8 : E8Of D) (h8vi : E8viOf D) (h10 : E10Of D.toOuterTipDatum T) :
    UniformEstBuf fun rs _ C P c d => C14CombSideOf D T rs C P c d := by
  have hsig := window_signed_bound_ofOf D T h8 h10
  have hquad := window_comb_quadrature_ofOf D T h8 h8vi h10
  obtain ⟨τ0, hτ0, h10u⟩ := h10
  have A1 := UniformEstBuf.plus h7
  have A2 := UniformEstBuf.plus (UpperE8.e8cl1Of D)
  have A3 := UniformEstBuf.plus (UniformEst.toBuf h10u)
  have A4 := UniformEstBuf.plus hsig
  have A5 := UniformEstBuf.plus hquad
  have A45 := UniformEstBuf.and A4 A5 MonoSt.plus MonoSt.plus
  have A345 := UniformEstBuf.and A3 A45 MonoSt.plus (MonoSt.and MonoSt.plus MonoSt.plus)
  have A2345 := UniformEstBuf.and A2 A345 MonoSt.plus
    (MonoSt.and MonoSt.plus (MonoSt.and MonoSt.plus MonoSt.plus))
  have hall := UniformEstBuf.and A1 A2345 MonoSt.plus
    (MonoSt.and MonoSt.plus (MonoSt.and MonoSt.plus (MonoSt.and MonoSt.plus MonoSt.plus)))
  refine UniformEstBuf.bind' hall ?_
  obtain ⟨ρ, K, c₀m, hρ, hK, hc₀m, hmult⟩ := window_multiplier_boundsOf D
  obtain ⟨rg, hrg, hrgξ, hgeo⟩ := window_chart_boundsOf D.toOuterTipDatum
  obtain ⟨r1, hr1, hr1ξ, hxs⟩ := UpperE7.sigmaHat_window_unifOf D.toOuterTipDatum
  obtain ⟨C0, hC0, hψ0⟩ := UpperE10Disc.psiDeltaOf_zero_uniform D.toOuterTipDatum
  have hk := kappaComb_pos
  have hl0 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  refine ⟨min ρ rg, lt_min hρ hrg, fun rs hrs hrsr => ⟨⟨kTip / 10, fun _ => 0, 0, 0⟩,
    by have := kTip_pos; positivity, fun P₀ hP₀ C₁ hC₁ => ⟨1, le_rfl, fun P hP hPR C₁' hC₁' => ?_⟩⟩⟩
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hν : P.toCutoffParams.ν0 ≤ kTip / 10 := hP ▸ hP₀.1
  have hrsρ : rs ≤ ρ := hrsr.trans (min_le_left _ _)
  have hrsrg : rs ≤ rg := hrsr.trans (min_le_right _ _)
  have hB0 : 0 ≤ combSideB K C0 τ0 C₁' C₁' C₁ C₁ C₁' := by
    unfold combSideB; positivity
  refine ⟨combSideB K C0 τ0 C₁' C₁' C₁ C₁ C₁', hB0, fun Dv hD => ?_⟩
  obtain ⟨c1, hc1, hxs'⟩ := hxs P.toCutoffParams hν
  have hTend : Tendsto (fun c : ℝ => (K + C₁' * (1 + kTip ^ (-(2 / 3) : ℝ))) * c ^ (-(2 / 3) : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul
      (K + C₁' * (1 + kTip ^ (-(2 / 3) : ℝ)))
  have hev := (hgeo rs hrs hrsrg P.toCutoffParams hν).and
    ((eventually_ge_atTop c₀m).and ((eventually_ge_atTop c1).and ((eventually_ge_atTop (3 : ℝ)).and
      ((hTend.eventually (gt_mem_nhds zero_lt_one)).and
        (eventually_ge_atTop ((16 * P.toCutoffParams.Kδ) ^ 2 + 1))))))
  obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c₀, fun c hc d hd hS => ?_⟩
  obtain ⟨hG, hcm, hc1', hc3, hrr, hδ4⟩ := hc₀ c hc
  obtain ⟨⟨_, C7, -, -, hC7, hC7le, h7c⟩, ⟨C8, _, hC8, hC8le, -, -, h8c⟩,
    ⟨Mw, _, hMw, hMwle, -, -, h10c⟩, ⟨_, Cs, -, -, hCs, hCsle, hsc⟩,
    ⟨_, Qc, -, -, hQc, hQcle, hqc⟩⟩ := hS
  have hc0 : 0 < c := by linarith only [hc3]
  have hc1 : 1 < c := by linarith only [hc3]
  obtain ⟨hlo, hhi, hN, ⟨hNlo, hNhi⟩, hS', hL, hLlo, huhi, hderiv, hcont, hχ⟩ := hG
  obtain ⟨hx1, -⟩ := hxs' c hc1'
  have hδ0 := UpperE1.delta_pos P.toCutoffParams hc1
  have hδ1 := UpperE1.delta_lt_quarter P.toCutoffParams hδ4
  obtain ⟨hRad, hchart, A, g1, hA, hAb, hident, hg, hjet⟩ := h10c
  obtain ⟨Esm, Xi, hEsm, hXic, hXint, hid, hbd, hXi0, hXI⟩ := h7c
  have hch : ∀ x ∈ Icc (xiStar - rs) (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c),
      |-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)| <
        kappaComb * τ0 / (2 * lam c) := fun x hx => by
    rw [abs_neg]; exact hchart x hx.1 hx.2
  have hσc : ContinuousOn (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (Icc (xiStar - rs) (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)) :=
    fun x hx => (hderiv x hx).1.continuousAt.continuousWithinAt
  have huc : ContinuousOn (fun x => -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))
      (Icc (xiStar - rs) (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)) :=
    (continuousOn_const.mul hσc).neg
  have hwA : ContinuousOn (windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c)
      (Icc (xiStar - rs) (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)) := by
    have h1 : ContinuousOn (fun x =>
        (A (((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) : ℝ) : ℂ)).re)
        (Icc (xiStar - rs) (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)) :=
      Complex.continuous_re.comp_continuousOn (hA.continuousOn.comp
        (Complex.continuous_ofReal.comp_continuousOn huc) (fun x hx => by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hch x hx))
    refine h1.congr fun x hx => ?_
    show windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x =
      (A (((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) : ℝ) : ℂ)).re
    rw [hident x hx.1 hx.2]
    exact (Complex.ofReal_re _).symm
  have hwb : ∀ x ∈ Icc (xiStar - rs) (UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c),
      |windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x| ≤ Mw := fun x hx => by
    have h1 := hAb (((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) : ℝ) : ℂ) (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hch x hx)
    rw [hident x hx.1 hx.2] at h1
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hr1 : (K + C7 * (1 + kTip ^ (-(2 / 3) : ℝ))) * c ^ (-(2 / 3) : ℝ) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_right hC7le (by positivity)) K) (Real.rpow_nonneg hc0.le _)) hrr.le
  have hcore := window_comb_side_coreOf D T hT P (c := c) (d := d) (lo := xiStar - rs)
    (hi := UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c)
    (τ0 := τ0) (C7 := C7) (C8 := C8) (Mw := Mw) (Cs := Cs)
    (K := K) (C0 := C0) (Qc := Qc) (Esm := Esm) (Xi := Xi) hc3 hτ0 hC7 hC8 hMw hCs hK.le hC0.le hQc
    (by linarith only [hlo]) (by linarith only [hrs]) (by linarith only [hhi])
    (fun x hx => (hderiv x hx).1) hcont (fun x hx => (hderiv x hx).2) hch
    (sigma_xiStar_boundOf D.toOuterTipDatum P.toCutoffParams hc0 (hψ0 _ hδ0 hδ1))
    (fun x hx => hmult rs hrs hrsρ P.toCutoffParams c hcm hδ0 hδ1 x ⟨hx.1, hx.2.trans hx1⟩)
    hEsm hXic (fun x hx => hid x hx.1 hx.2) (fun x hx => (hbd x hx.1 hx.2).1)
    (fun x hx => (hbd x hx.1 hx.2).2.2) hXi0 hXint hXI
    (fun z => h8c z) hwA hwb hsc hqc hr1
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hc0.le _)
    (Real.log_nonneg hc1.le)))
  exact combSideB_mono hK.le hC0.le hτ0 hC7 hC8 hMw hCs hQcle hC7le hC8le hMwle hCsle

open UpperE8 in
/-- **The comb side of the window** (`C14CombSide`): the physical comb integral against the
continuous Airy window and the sample sum, from E7, E8, E8vi and E10 (Virasoro specialization,
re-derived from `window_comb_side_ofOf`). -/
theorem window_comb_side_of (h7 : E7) (h8 : E8) (h8vi : E8vi) (h10 : E10) :
    UniformEstBuf fun rs _ C P c d => C14CombSide rs C P c d := by
  obtain ⟨r0, hr0, hOf⟩ :=
    window_comb_side_ofOf virasoroUpperDatum virasoroTipThermalDatum thermalMatches_virasoro
      (e7Of_of_virasoro h7) (e8Of_of_virasoro h8) (e8viOf_of_virasoro h8vi) (e10Of_of_virasoro h10)
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  have hkt := kTip_pos
  refine ⟨min r0 (ρ / 2), lt_min hr0 (half_pos hρ), fun rs hrs hrsr => ?_⟩
  have hrsρ : rs ≤ ρ / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨R, hR, hP0⟩ := hOf rs hrs (hrsr.trans (min_le_left _ _))
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P₀ hP₀ => ?_⟩
  have hok0 : R.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hP0 P₀ hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P₀ hν
  obtain ⟨c1m, -, hm⟩ := UpperE1.mid_point P₀ hν
  obtain ⟨rxs, hrxs, cg, -, hgap⟩ := UpperE1.xsplit_ge P₀ hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dv hDv => ?_⟩
  obtain ⟨c0, hc0⟩ := hD Dv hDv
  refine ⟨max (max c0 cv) (max cg (max c1m 1)), fun c hc d hd => ?_⟩
  have hc0' : c0 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcv' : cv ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcg' : cg ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcm' : c1m ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc)))
  have hcomb := hc0 c hc0' d hd
  obtain ⟨-, -, -, hPi, -, -⟩ := hvir c hcv'
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hctfun : UpperE1.chiTildeOf virasoroOuterTipDatum P.toCutoffParams c = chiTilde P.toCutoffParams c :=
    UpperE6.chiTildeOf_virasoro_fun P.toCutoffParams hcpos
  have hhi_gt : xiStar - rs ≤ xsplit P.toCutoffParams c := by
    have := hPP ▸ hgap c hcg'; linarith only [this, hrxs, hrs]
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams (a := ((j + 2 : ℕ) : ℝ)) hcpos
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN => by
    have := (hm c hcm' k hk2 (hPP ▸ hkN)).1.le
    rwa [← hPP] at this
  have hu := OuterStrip.uProfOf_virasoro P c d hsh hct
  have hσ_eq : ∀ y : ℝ, xiStar - ρ < y →
      UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c y = sigmaHat P.toCutoffParams c y :=
    fun y hy => by unfold UpperE1.sigmaHatOf sigmaHat; rw [(hwin P.toCutoffParams c y hy).1]
  have hxeq : ∀ x : ℝ, xiStar - rs ≤ x →
      windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x =
        windowCombWeight P.toCutoffParams c x ∧
      UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x ∧
      deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c) x =
        deriv (sigmaHat P.toCutoffParams c) x := by
    intro x hx
    have hxρ : xiStar - ρ < x := by linarith only [hx, hrsρ, hρ]
    obtain ⟨hτ, hF⟩ := hwin P.toCutoffParams c x hxρ
    refine ⟨?_, hσ_eq x hxρ, ?_⟩
    · unfold windowCombWeightOf windowCombWeight GgeoOf Ggeo; rw [hF]; rfl
    · exact Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioi_mem_nhds hxρ) fun y hy => hσ_eq y hy)
  unfold C14CombSideOf at hcomb
  unfold C14CombSide
  dsimp only [virasoroUpperDatum_toOuterTipDatum] at hcomb ⊢
  rw [hxsp, windowPhysicalWeightOf_virasoro, hu] at hcomb
  have hint : (∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x *
          (fAiry ((-(kappaComb * UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
          (kappaComb * deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c) x)) =
      ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c x *
          (fAiry ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          (kappaComb * deriv (sigmaHat P.toCutoffParams c) x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hhi_gt] at hx
    obtain ⟨hw, hσx, hd'⟩ := hxeq x hx.1
    rw [hw, hσx, hd']
  have hsum : (∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
          (UpperE1.chiTildeOf virasoroOuterTipDatum P.toCutoffParams c n) *
          Pi0Of virasoroUpperDatum P c n) =
      ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hctfun, hPi P hPP n]
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    rw [(hxeq _ (by linarith only [hct n hn2 hnN, hrs])).1]
  rwa [hint, hsum] at hcomb

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide.window_comb_side_coreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_side_coreOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide.window_comb_side_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_side_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide.window_comb_side_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_side_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombSide
