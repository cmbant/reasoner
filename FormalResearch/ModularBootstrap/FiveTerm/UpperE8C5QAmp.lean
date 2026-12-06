module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Csub
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Eb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound

/-!
# FIVE-U package E8, part 59: the size of `q_sub` at real index (step C5.2d)

`gAmp P c a = c^{-1/3} (2^{2/3} κ s_Ai(a))^{1/2} φ_F(δ, χ̃_a)` (the positive part of `q_sub` without `C^up_sub` and without `e^{-A}`),
`eAmp P c a = e^{-A(a)}`, `A(a) = 2^{2/3} τ_reg(a(χ̃_a)) κ s_Ai(a)`.  `qSub P c (χ̃ k) = C^up_sub(χ̃ k) gAmp k eAmp k` for `2 ≤ k ≤ N` (`mid_point`).

`chi_upper`: `χ̃_a - ξ_* ≤ K λ a^{2/3}` for `1 ≤ a ≤ 3N` (`taper_zeroth`, `chiSh_sizes`).
`gAmp_bounds` (the real-index version of `mid_facts`, for ALL real `1 ≤ a ≤ 3N`): `0 < gAmp ≤ Q_0 g² R_δ(χ̃_a)`, `B_3 L g² ≤ A`, `g² = c^{-2/3}a^{2/3}`,
`L = K_δ log c`.  Only the window `χ̃_a - ξ_* < r_W` needs `ν_0` small; the constants `Q_0`, `c_1` depend on `P`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open OuterStrip UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The positive part of `q_sub` over `D : UpperDatum` (without `D.CsubUp`, `e^{-A}`). -/
noncomputable def gAmpOf (D : OuterStrip.UpperDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  c ^ (-(1 / 3) : ℝ) * (2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a)) ^ (1 / 2 : ℝ) *
    phiFOf D (delta P c) (chiTildeOf D.toOuterTipDatum P c a)

/-- The exponent `A^{(D)}(a)`. -/
noncomputable def ampAvOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D P c a)) * (kappaComb * airySite a)

/-- `e^{-A^{(D)}(a)}`. -/
noncomputable def eAmpOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (c a : ℝ) : ℝ :=
  Real.exp (-ampAvOf D P c a)

/-- The positive part of `q_sub` (without `C^up_sub`, `e^{-A}`). -/
noncomputable def gAmp (P : CutoffParams) (c a : ℝ) : ℝ :=
  c ^ (-(1 / 3) : ℝ) * (2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a)) ^ (1 / 2 : ℝ) * phiF (delta P c) (chiTilde P c a)

/-- The exponent `A(a)`. -/
noncomputable def ampAv (P : CutoffParams) (c a : ℝ) : ℝ :=
  2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c a)) * (kappaComb * airySite a)

/-- `e^{-A(a)}`. -/
noncomputable def eAmp (P : CutoffParams) (c a : ℝ) : ℝ := Real.exp (-ampAv P c a)

lemma gAmpOf_virasoro_fun (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    gAmpOf virasoroUpperDatum P c = gAmp P c := by
  funext a; unfold gAmpOf gAmp
  change c ^ (-(1 / 3) : ℝ) * (2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a)) ^ (1 / 2 : ℝ) *
      phiF (delta P c) (chiTildeOf virasoroOuterTipDatum P c a) = _
  rw [UpperE6.chiTildeOf_virasoro_fun P hc]

lemma ampAvOf_virasoro_fun (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    ampAvOf virasoroOuterTipDatum P c = ampAv P c := by
  funext a; unfold ampAvOf ampAv; rw [UpperE6.chiTildeOf_virasoro_fun P hc]

lemma eAmpOf_virasoro_fun (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    eAmpOf virasoroOuterTipDatum P c = eAmp P c := by
  funext a; unfold eAmpOf eAmp; rw [ampAvOf_virasoro_fun P hc]

/-- **Upper size of the taper over `D : OuterTipDatum`.** -/
theorem chi_upperOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) :
    ∃ K c1 : ℝ, 0 < K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) → chiTildeOf D P c a - xiStar ≤ K * epsA c a := by
  obtain ⟨C, hC, c1t, hc1t, ht⟩ := taperOf_zeroth D P (by linarith [kTip_pos])
  obtain ⟨K0, hK0, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨5 / 2 + 2 * C, max (max c1t c1x) (2 / P.ν0), by positivity,
    le_trans hc1t ((le_max_left _ _).trans (le_max_left _ _)), fun c hc a ha haN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hct, hcx⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1t]
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hac : a ≤ kTip / 4 * c := by nlinarith only [haN, hNle, hν, hc0, hk]
  obtain ⟨-, -, hup, -⟩ := hsz c hcx a ha hac
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hp1 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have hep : epsA c a = lam c * a ^ (2 / 3 : ℝ) := rfl
  by_cases h : a ≤ 2 * (Nsplit P c : ℝ)
  · have h1 := ht c hct a ha h
    have hr1 : a ^ (-(4 / 3) : ℝ) ≤ a ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
    have hr2 : c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ a ^ (2 / 3 : ℝ) := by
      have hc1 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hc1t]) (by norm_num)
      have ha2 : a ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      have := mul_le_mul hc1 ha2 (Real.rpow_nonneg (by linarith) _) zero_le_one
      linarith only [this, hp1]
    have h2 : |chiTildeOf D P c a - chiShOf D.toOuterStripDatum P c a| ≤ 2 * C * epsA c a := by
      refine h1.trans ?_
      rw [hep]
      have := mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) (mul_nonneg hC.le hlam0.le)
      nlinarith only [this]
    have h3 := (abs_le.mp h2).2
    unfold epsA at hup h3 ⊢
    nlinarith only [h3, hup]
  · have hca : chiTildeOf D P c a = chiShOf D.toOuterStripDatum P c a := by
      unfold chiTildeOf; rw [ite_eq_right h]
    rw [hca]
    have hep0 : 0 ≤ epsA c a := by rw [hep]; positivity
    have := mul_nonneg hC.le hep0
    nlinarith only [hup, this, hep0]

/-- **Upper size of the taper.** -/
theorem chi_upper (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) : ∃ K c1 : ℝ, 0 < K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) → chiTilde P c a - xiStar ≤ K * epsA c a := by
  obtain ⟨K, c1, hK, hc1, hc⟩ := chi_upperOf virasoroOuterTipDatum P hν
  refine ⟨K, c1, hK, hc1, fun c hcc a ha haN => ?_⟩
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using hc c hcc a ha haN

/-- **The real-index size of `q_sub` over `D : UpperDatum`.** -/
theorem gAmpOf_bounds (D : OuterStrip.UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ Q0 B3 c1 : ℝ, 0 < Q0 ∧ 0 < B3 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) →
      0 < gAmpOf D P c a ∧ gAmpOf D P c a ≤ Q0 * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) * Rdel (delta P c) (chiTildeOf D.toOuterTipDatum P c a) ∧
      B3 * (P.Kδ * Real.log c) * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) ≤ ampAvOf D.toOuterTipDatum P c a ∧ 0 ≤ ampAvOf D.toOuterTipDatum P c a ∧
      c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ) ≤ (3 * P.ν0) ^ (2 / 3 : ℝ) ∧
      chiTildeOf D.toOuterTipDatum P c a - xiStar < 1 := by
  obtain ⟨rW, δ₀, Cσ, Cs, hrW, hrW1, hδ₀, hCσ, hCs, hwin⟩ := window_constOf D
  obtain ⟨a0, ha0, hcomb⟩ := comb_lowerOf D
  obtain ⟨cs, hcs, hsl⟩ := airySite_lower
  have hk := kTip_pos
  have hκ : 0 < kappaComb := kappaComb_pos
  have hpi := Real.pi_pos
  have hC1 : 0 < C1c := Real.cosh_pos _
  have hS1 : 0 < S1c + 1 := by
    have : 0 < S1c := Real.sinh_pos_iff.mpr (by have := xiStar_pos; positivity)
    linarith
  set Cy : ℝ := C1c * π * (S1c + 1) / 8 with hCy
  have hCy0 : 0 < Cy := by positivity
  have hkp : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk _
  have hkq : 0 < kTip ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk _
  refine ⟨min (kTip / 16) (kTip / 3 * (rW / 5) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity), fun P hν => ?_⟩
  have hν16 : P.ν0 ≤ kTip / 16 := hν.trans (min_le_left _ _)
  have hν0 := P.ν0_pos
  have hK := P.Kδ_pos
  have hνr : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ rW / 2 := by
    have h1 : 3 * P.ν0 / kTip ≤ (rW / 5) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hk]
      have := hν.trans (min_le_right _ _)
      nlinarith only [this, hk]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    linarith only [h2]
  obtain ⟨c1w, hc1w, hw⟩ := chiTildeOf_window D.toOuterTipDatum P hν16
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono D.toOuterTipDatum P (by linarith)
  obtain ⟨Kl, c1l, hKl, hc1l, hlow⟩ := chiTildeOf_eps_lower D.toOuterTipDatum P (by linarith)
  obtain ⟨Ku, c1u, hKu, hc1u, hup⟩ := chi_upperOf D.toOuterTipDatum P hν16
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large (4 * P.Kδ ^ 2 * (Kl * (C1c + √2) / π))
  set c5 : ℝ := π / (Kl * (C1c + √2)) with hc5
  have hc50 : 0 < c5 := by positivity
  set B1 : ℝ := √(2 * kappaComb * 50001) with hB1d
  set B2 : ℝ := √(Cy * Ku * kTip ^ (-(2 / 3) : ℝ)) with hB2d
  have hB1 : 0 < B1 := Real.sqrt_pos.mpr (by positivity)
  have hB2 : 0 < B2 := Real.sqrt_pos.mpr (by positivity)
  refine ⟨B1 * B2 / a0, kappaComb * cs / Cσ, max (max (max c1w c1m) (max c1l c1u))
    (max (max cL ((2 * P.Kδ / δ₀) ^ 2 + 1)) (max ((8 * P.Kδ) ^ 2 + 1) (2 / P.ν0))), by positivity, by positivity,
    le_trans hc1w (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _)), fun c hc a ha haN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw, hcm⟩, hcl, hcu⟩, ⟨hcL', hcd⟩, hc8, hcN⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have ha0' : 0 < a := by linarith
  obtain ⟨hmono, hxi'⟩ := hm c hcm
  have hxi : xiStar < chiTildeOf D.toOuterTipDatum P c a := hxi' a ha
  have hxW : chiTildeOf D.toOuterTipDatum P c a - xiStar ≤ rW / 2 := (hw c hcw a ha haN).trans hνr
  set x := chiTildeOf D.toOuterTipDatum P c a with hxdef
  have hr1 : x - xiStar ≤ 1 := by linarith only [hxW, hrW1, hrW]
  obtain ⟨hσ, -, hy12⟩ := hwin x hxi (by linarith only [hxW, hrW])
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hδ0 := delta_pos P hc1'
  have hδle := delta_le P hc1'.le
  set δ := delta P c with hδdef
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc0
  have hδ4 : δ ≤ 1 / 4 := delta_le_quarter P hc8
  have hδ₀c : δ < δ₀ := by
    have h1 : 2 * P.Kδ / δ₀ < √c := Real.lt_sqrt_of_sq_lt (by linarith only [hcd])
    rw [div_lt_iff₀ hδ₀] at h1
    have h2 : 2 * P.Kδ / √c < δ₀ := by rw [div_lt_iff₀ hsc]; linarith only [h1]
    linarith only [hδle, h2]
  have hep : epsA c a = lam c * a ^ (2 / 3 : ℝ) := rfl
  have hp1 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have hac : a ≤ kTip / 4 * c := by
    have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [haN, hNle, hν16, hc0, hk]
  have hxl : epsA c a ≤ Kl * (x - xiStar) := hlow c hcl a ha hac
  have hxu : x - xiStar ≤ Ku * epsA c a := hup c hcu a ha haN
  obtain ⟨hy0, hy1⟩ := UpperE1.yOfX_mem hxi
  set y := yOfX x with hydef
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  set zk : ℝ := a ^ (1 / 3 : ℝ) with hzk
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc0 _
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos ha0' _
  have hzk2 : a ^ (2 / 3 : ℝ) = zk ^ 2 := rpow_third_sq ha0'.le
  have hzc2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_neg_third_sq hc0.le
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * zc ^ 2 := by rw [lam_eq hc0, hzc2]
  have hg2 : c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ) = (zc * zk) ^ 2 := by rw [hzc2, hzk2]; ring
  have hy_up : y ^ 2 ≤ (B2 * (zc * zk)) ^ 2 := by
    have h1 := yOfX_sq_le' hxi hr1
    rw [← hCy] at h1
    have h2 : Cy * (x - xiStar) ≤ Cy * (Ku * epsA c a) := mul_le_mul_of_nonneg_left hxu hCy0.le
    have h4 : (B2 * (zc * zk)) ^ 2 = Cy * Ku * kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 := by
      rw [mul_pow, hB2d, Real.sq_sqrt (by positivity)]
    have h5 : epsA c a = kTip ^ (-(2 / 3) : ℝ) * (zc * zk) ^ 2 := by rw [hep, hlam, hzk2]; ring
    rw [h4]
    rw [h5] at h2
    nlinarith only [h1, h2]
  have hy_B : y ≤ B2 * (zc * zk) :=
    (pow_le_pow_iff_left₀ hy0.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hy_up
  have hδy : δ ≤ y := by
    have h1 := yOfX_sq_ge hxi hr1
    have h2 : c5 * lam c ≤ y ^ 2 := by
      have h3 : c5 * epsA c a ≤ π * (x - xiStar) / (C1c + √2) := by
        rw [hc5, le_div_iff₀ (by positivity)]
        have : epsA c a ≤ Kl * (x - xiStar) := hxl
        field_simp
        nlinarith only [this, hpi, hC1, hKl]
      have h4 : c5 * lam c ≤ c5 * epsA c a := by
        rw [hep]; exact mul_le_mul_of_nonneg_left (by nlinarith only [hp1, hlam0]) hc50.le
      linarith only [h1, h3, h4]
    have hcl' : 4 * P.Kδ ^ 2 * (Kl * (C1c + √2) / π) ≤ c * lam c := hL c hcL'
    have h8 : (2 * P.Kδ / √c) ^ 2 ≤ y ^ 2 := by
      rw [div_pow, Real.sq_sqrt hc0.le, div_le_iff₀ hc0]
      have : 4 * P.Kδ ^ 2 ≤ c5 * (c * lam c) := by
        have e : c5 * (4 * P.Kδ ^ 2 * (Kl * (C1c + √2) / π)) = 4 * P.Kδ ^ 2 := by
          rw [hc5]; field_simp
        have := mul_le_mul_of_nonneg_left hcl' hc50.le
        linarith only [this, e]
      nlinarith only [this, h2, hc0]
    exact hδle.trans ((pow_le_pow_iff_left₀ (by positivity) hy0.le (by norm_num : (2 : ℕ) ≠ 0)).mp h8)
  obtain ⟨hR0, -, -⟩ := Rdel_facts hxi hδ0 hδ4
  set R := Rdel δ x with hRdef
  have hcb : a0 / y ≤ combAmpOf D.toOuterStripDatum δ x * R := hcomb δ x hδ0 hxi hδy hy12
  have hD0 : 0 < combAmpOf D.toOuterStripDatum δ x := by
    have h1 : 0 < a0 / y := by positivity
    exact pos_of_mul_pos_left (lt_of_lt_of_le h1 hcb) hR0.le
  have hphi : phiFOf D δ x = 1 / combAmpOf D.toOuterStripDatum δ x := rfl
  have hphi0 : 0 < phiFOf D δ x := by rw [hphi]; positivity
  have hphi_le : phiFOf D δ x ≤ y * R / a0 := by
    rw [hphi, div_le_iff₀ hD0]
    rw [div_le_iff₀ hy0] at hcb
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    nlinarith only [hcb, hy0]
  have hs34 : 3 / 4 ≤ airySite a := airySite_ge ha
  obtain ⟨hAi, -⟩ := airySite_close ha
  have hΦ : airySitePhi a ≤ a ^ (2 / 3 : ℝ) := by
    unfold airySitePhi
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hr43 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hsu : airySite a ≤ 50001 * a ^ (2 / 3 : ℝ) := by
    have h2 : airySite a - airySitePhi a ≤ 50000 * a ^ (-(4 / 3) : ℝ) := (le_abs_self _).trans hAi
    nlinarith only [h2, hr43, hΦ, hp1]
  have hsl' := hsl a ha
  have h2p : 1 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h2q : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hsq : (2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a)) ^ (1 / 2 : ℝ) ≤ B1 * zk := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : 2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a) ≤ (B1 * zk) ^ 2 := by
      rw [mul_pow, hB1d, Real.sq_sqrt (by positivity), ← hzk2]
      have := mul_le_mul h2q (mul_le_mul_of_nonneg_left hsu hκ.le) (by positivity) (by norm_num)
      nlinarith only [this]
    exact (Real.sqrt_le_left (by positivity)).mpr h1
  have hsq0 : 0 < (2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hg0 : 0 < gAmpOf D P c a := by
    unfold gAmpOf; rw [← hzc]; positivity
  have hgle : gAmpOf D P c a ≤ B1 * B2 / a0 * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) * R := by
    unfold gAmpOf
    rw [← hzc, hg2]
    have h1 : zc * (2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a)) ^ (1 / 2 : ℝ) ≤ zc * (B1 * zk) :=
      mul_le_mul_of_nonneg_left hsq hzc0.le
    have h2 : zc * (2 ^ (2 / 3 : ℝ) * (kappaComb * airySite a)) ^ (1 / 2 : ℝ) * phiFOf D δ x ≤
        zc * (B1 * zk) * (y * R / a0) :=
      mul_le_mul h1 hphi_le hphi0.le (by positivity)
    refine h2.trans ?_
    have h3 : y * R / a0 ≤ B2 * (zc * zk) * R / a0 := by gcongr
    calc zc * (B1 * zk) * (y * R / a0) ≤ zc * (B1 * zk) * (B2 * (zc * zk) * R / a0) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hcδ : c ^ (1 / 3 : ℝ) * δ = P.Kδ * Real.log c * c ^ (-(2 / 3) : ℝ) := by
    have : c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) = c ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [hδdef]; unfold delta
    calc c ^ (1 / 3 : ℝ) * (P.Kδ * c ^ (-1 : ℝ) * Real.log c)
        = P.Kδ * Real.log c * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) := by ring
      _ = _ := by rw [this]
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hLog : 0 < Real.log c := Real.log_pos hc1'
  obtain ⟨hσl, -⟩ := hσ δ hδ0 hδ₀c
  have hτl : P.Kδ * Real.log c * c ^ (-(2 / 3) : ℝ) / Cσ ≤ tauReg P c (aOfX x) := by
    unfold tauReg
    rw [← hδdef]
    have := mul_le_mul_of_nonneg_left hσl hc13.le
    rw [← hcδ]
    calc c ^ (1 / 3 : ℝ) * δ / Cσ = c ^ (1 / 3 : ℝ) * (δ / Cσ) := by ring
      _ ≤ _ := this
  have hτ0 : 0 < tauReg P c (aOfX x) := lt_of_lt_of_le (by positivity) hτl
  have hAlo : kappaComb * cs / Cσ * (P.Kδ * Real.log c) * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) ≤
      ampAvOf D.toOuterTipDatum P c a := by
    have e1 : kappaComb * cs / Cσ * (P.Kδ * Real.log c) * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) =
        (P.Kδ * Real.log c * c ^ (-(2 / 3) : ℝ) / Cσ) * (kappaComb * (cs * a ^ (2 / 3 : ℝ))) := by ring
    rw [e1]
    unfold ampAvOf
    have h2 : kappaComb * (cs * a ^ (2 / 3 : ℝ)) ≤ kappaComb * airySite a :=
      mul_le_mul_of_nonneg_left hsl' hκ.le
    have h3 : (P.Kδ * Real.log c * c ^ (-(2 / 3) : ℝ) / Cσ) * (kappaComb * (cs * a ^ (2 / 3 : ℝ))) ≤
        tauReg P c (aOfX x) * (kappaComb * airySite a) := mul_le_mul hτl h2 (by positivity) hτ0.le
    have h4 : tauReg P c (aOfX x) * (kappaComb * airySite a) ≤
        2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * airySite a) := by
      have : 0 ≤ tauReg P c (aOfX x) * (kappaComb * airySite a) := by positivity
      nlinarith only [h2p, this]
    linarith only [h3, h4]
  have hA0 : 0 ≤ ampAvOf D.toOuterTipDatum P c a := by unfold ampAvOf; positivity
  have hgν : c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ) ≤ (3 * P.ν0) ^ (2 / 3 : ℝ) := by
    have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    have h1 := lam_rpow_le hc0 (by positivity : 0 < 3 * P.ν0) ha0'.le (by nlinarith only [haN, hNle, hc0])
    have h2 : (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) = (3 * P.ν0) ^ (2 / 3 : ℝ) * kTip ^ (-(2 / 3) : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
    rw [h2, lam_eq hc0] at h1
    have e : kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ) =
        kTip ^ (-(2 / 3) : ℝ) * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) := by ring
    rw [e] at h1
    nlinarith only [h1, hkp]
  exact ⟨hg0, hgle, hAlo, hA0, hgν, by linarith only [hxW, hrW1, hrW]⟩

/-- **The real-index size of `q_sub`.** -/
theorem gAmp_bounds : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ Q0 B3 c1 : ℝ, 0 < Q0 ∧ 0 < B3 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) →
      0 < gAmp P c a ∧ gAmp P c a ≤ Q0 * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) * Rdel (delta P c) (chiTilde P c a) ∧
      B3 * (P.Kδ * Real.log c) * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) ≤ ampAv P c a ∧ 0 ≤ ampAv P c a ∧
      c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ) ≤ (3 * P.ν0) ^ (2 / 3 : ℝ) ∧
      chiTilde P c a - xiStar < 1 := by
  obtain ⟨νs, hνs, h⟩ := gAmpOf_bounds virasoroUpperDatum
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨Q0, B3, c1, hQ0, hB3, hc1, hc⟩ := h P hν
  refine ⟨Q0, B3, c1, hQ0, hB3, hc1, fun c hcc a ha haN => ?_⟩
  have hc0 : 0 < c := by linarith
  have h1 := hc c hcc a ha haN
  rw [gAmpOf_virasoro_fun P hc0] at h1
  change 0 < gAmp P c a ∧
      gAmp P c a ≤ Q0 * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) * Rdel (delta P c) (chiTildeOf virasoroOuterTipDatum P c a) ∧
      B3 * (P.Kδ * Real.log c) * (c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ)) ≤ ampAvOf virasoroOuterTipDatum P c a ∧
      0 ≤ ampAvOf virasoroOuterTipDatum P c a ∧
      c ^ (-(2 / 3) : ℝ) * a ^ (2 / 3 : ℝ) ≤ (3 * P.ν0) ^ (2 / 3 : ℝ) ∧
      chiTildeOf virasoroOuterTipDatum P c a - xiStar < 1 at h1
  simpa only [UpperE6.chiTildeOf_virasoro_fun P hc0, ampAvOf_virasoro_fun P hc0] using h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.chi_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi_upper

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.gAmp_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gAmp_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
