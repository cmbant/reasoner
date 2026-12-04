module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxCalc

/-! # A5 step (3.2a): the integral of `G_x - T` over the chart window

Pointwise (`UpperA5GxAlg.gx_sub_T`) `|G_x - T| <= a k Θ (ε₁ + ρ (1 + ε₁)) + a ρ |Q|` with `ε₁ = C_b (c^{-1} + c^{-1/3} v^{-1})`, `ρ = C_r/c`,
`Θ <= min 1 (2^{2/3} τ_max v)`, `|Q| <= C_s c^{-1/3} sqrt(2^{2/3}) sqrt v e^{-2^{2/3} τ_min v}`.  With the size input `a k <= C_k λ v^{-1/2} v'` (`v = κ σ̂`) and
`a <= A c^{-1/3}`, `v' >= κ/(4λ)`, the change of variables `v = κ σ̂(x)` gives `|∫ (G_x - T)| <= K c^{-4/3} log c` (`gx_T_integral`).
No weighted mass is needed: `Θ/v <= 2^{2/3} τ_max` absorbs the `c^{-1/3}/v` part of the band clause.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr

open UpperDesign OuterStrip UpperA5WindowDensity UpperA5ModelJac UpperA5WindowJ32 UpperA5WindowPhysical UpperA5WindowCardy
  UpperA5GxAlg UpperA5GxCalc FormalResearch.Special

/-- The scalar part of the pointwise dominator: `Θ (ε₁ + ρ (1 + ε₁)) <= Λ L³ ℓ` with `L = c^{-1/3}`, `ℓ = log c >= 1`. -/
theorem theta_factor {Θ v L ℓ Cb Cr Tm τ : ℝ} (hΘ1 : Θ ≤ 1) (hv : 0 < v) (hL : 0 ≤ L) (hℓ : 1 ≤ ℓ)
    (hCb : 0 ≤ Cb) (hCr : 0 ≤ Cr) (hτ : τ ≤ Tm * (L ^ 2 * ℓ)) (hΘτ : Θ ≤ 2 ^ (2 / 3 : ℝ) * τ * v)
    (hε : Cb * (L ^ 3 + L * v⁻¹) ≤ 1) :
    Θ * (Cb * (L ^ 3 + L * v⁻¹) + Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * v⁻¹))) ≤
      (Cb + Cb * (2 ^ (2 / 3 : ℝ) * Tm) + 2 * Cr) * (L ^ 3 * ℓ) := by
  set β : ℝ := 2 ^ (2 / 3 : ℝ) with hβ
  have hβ0 : 0 < β := by positivity
  have hvi : 0 < v⁻¹ := inv_pos.mpr hv
  have h1 : Θ * (L * v⁻¹) ≤ β * Tm * (L ^ 3 * ℓ) := by
    have : Θ * v⁻¹ ≤ β * τ := by
      calc Θ * v⁻¹ ≤ (β * τ * v) * v⁻¹ := mul_le_mul_of_nonneg_right hΘτ hvi.le
        _ = β * τ := by field_simp
    have h2 : β * τ ≤ β * (Tm * (L ^ 2 * ℓ)) := mul_le_mul_of_nonneg_left hτ hβ0.le
    calc Θ * (L * v⁻¹) = L * (Θ * v⁻¹) := by ring
      _ ≤ L * (β * (Tm * (L ^ 2 * ℓ))) := mul_le_mul_of_nonneg_left (this.trans h2) hL
      _ = β * Tm * (L ^ 3 * ℓ) := by ring
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have h3 : Θ * (L ^ 3) ≤ L ^ 3 * ℓ := by
    have := mul_le_mul hΘ1 hℓ zero_le_one zero_le_one
    nlinarith only [hΘ1, hL3, hℓ, this]
  have h4 : Θ * (Cb * (L ^ 3 + L * v⁻¹)) ≤ Cb * (L ^ 3 * ℓ + β * Tm * (L ^ 3 * ℓ)) := by
    have : Θ * (Cb * (L ^ 3 + L * v⁻¹)) = Cb * (Θ * L ^ 3 + Θ * (L * v⁻¹)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add h3 h1) hCb
  have h5 : Θ * (Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * v⁻¹))) ≤ 2 * Cr * (L ^ 3 * ℓ) := by
    have h6 : 1 + Cb * (L ^ 3 + L * v⁻¹) ≤ 2 := by linarith only [hε]
    have h7 : 0 ≤ Cr * L ^ 3 := by positivity
    have h8 : 0 ≤ 1 + Cb * (L ^ 3 + L * v⁻¹) := by positivity
    calc Θ * (Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * v⁻¹)))
        ≤ 1 * (Cr * L ^ 3 * 2) := by
          apply mul_le_mul hΘ1 (mul_le_mul_of_nonneg_left h6 h7) (by positivity) zero_le_one
      _ = 2 * Cr * L ^ 3 := by ring
      _ ≤ 2 * Cr * (L ^ 3 * ℓ) := by
          have : 0 ≤ 2 * Cr * L ^ 3 := by positivity
          nlinarith only [this, hℓ]
  calc Θ * (Cb * (L ^ 3 + L * v⁻¹) + Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * v⁻¹)))
      = Θ * (Cb * (L ^ 3 + L * v⁻¹)) + Θ * (Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * v⁻¹))) := by ring
    _ ≤ Cb * (L ^ 3 * ℓ + β * Tm * (L ^ 3 * ℓ)) + 2 * Cr * (L ^ 3 * ℓ) := add_le_add h4 h5
    _ = (Cb + Cb * (β * Tm) + 2 * Cr) * (L ^ 3 * ℓ) := by ring

/-- The final arithmetic: `α · 2 √(v_hi) + γ · 2/(b √b) <= K L⁴ ℓ`. -/
theorem arith_final {L ℓ k0 Λ Ck A Cr Cs0 β tm κ Vb vhi : ℝ} (hL : 0 < L) (hℓ : 1 ≤ ℓ) (hk0 : 0 < k0) (hΛ : 0 ≤ Λ)
    (hCk : 0 ≤ Ck) (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hCs0 : 0 ≤ Cs0) (hβ : 0 < β) (htm : 0 < tm) (hκ : 0 < κ)
    (hVb : 0 ≤ Vb) (hV : vhi ≤ Vb / (k0 * L ^ 2)) :
    Λ * (L ^ 3 * ℓ) * Ck * (k0 * L ^ 2) * (2 * Real.sqrt vhi) +
        A * Cr * Cs0 * Real.sqrt β * L ^ 5 / (κ / (4 * (k0 * L ^ 2))) *
          (2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))) ≤
      (2 * Λ * Ck * Real.sqrt (Vb * k0) + 8 * A * Cr * Cs0 * Real.sqrt β * k0 /
        (κ * (β * tm * Real.sqrt (β * tm)))) * (L ^ 4 * ℓ) := by
  have hlam : 0 < k0 * L ^ 2 := by positivity
  have hs : Real.sqrt (k0 * L ^ 2) = Real.sqrt k0 * L := by
    rw [Real.sqrt_mul hk0.le, Real.sqrt_sq hL.le]
  have h1 : (k0 * L ^ 2) * Real.sqrt vhi ≤ Real.sqrt (Vb * k0) * L := by
    have h2 : Real.sqrt vhi ≤ Real.sqrt (Vb / (k0 * L ^ 2)) := Real.sqrt_le_sqrt hV
    rw [Real.sqrt_div hVb, hs] at h2
    have h3 : (k0 * L ^ 2) * (Real.sqrt Vb / (Real.sqrt k0 * L)) = Real.sqrt Vb * Real.sqrt k0 * L := by
      have hk : 0 < Real.sqrt k0 := Real.sqrt_pos.mpr hk0
      have hk2 : Real.sqrt k0 ^ 2 = k0 := Real.sq_sqrt hk0.le
      have hkk : k0 * L ^ 2 = (Real.sqrt k0 * L) * (Real.sqrt k0 * L) := by nlinarith only [hk2]
      rw [hkk]
      field_simp
    calc (k0 * L ^ 2) * Real.sqrt vhi ≤ (k0 * L ^ 2) * (Real.sqrt Vb / (Real.sqrt k0 * L)) :=
          mul_le_mul_of_nonneg_left h2 hlam.le
      _ = Real.sqrt Vb * Real.sqrt k0 * L := h3
      _ = Real.sqrt (Vb * k0) * L := by rw [Real.sqrt_mul hVb]
  have hb : Real.sqrt (β * tm * (L ^ 2 * ℓ)) = Real.sqrt (β * tm) * (L * Real.sqrt ℓ) := by
    rw [Real.sqrt_mul (show 0 ≤ β * tm by positivity) (L ^ 2 * ℓ), Real.sqrt_mul (show 0 ≤ L ^ 2 by positivity) ℓ,
      Real.sqrt_sq hL.le]
  have hsℓ : 1 ≤ Real.sqrt ℓ := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hℓ
  have hsℓ0 : 0 < Real.sqrt ℓ := by linarith only [hsℓ]
  have hsb : 0 < Real.sqrt (β * tm) := Real.sqrt_pos.mpr (by positivity)
  have e1 : Λ * (L ^ 3 * ℓ) * Ck * (k0 * L ^ 2) * (2 * Real.sqrt vhi) =
      2 * Λ * Ck * (L ^ 3 * ℓ) * ((k0 * L ^ 2) * Real.sqrt vhi) := by ring
  have t1 : Λ * (L ^ 3 * ℓ) * Ck * (k0 * L ^ 2) * (2 * Real.sqrt vhi) ≤
      2 * Λ * Ck * Real.sqrt (Vb * k0) * (L ^ 4 * ℓ) := by
    rw [e1]
    have : 0 ≤ 2 * Λ * Ck * (L ^ 3 * ℓ) := by positivity
    calc 2 * Λ * Ck * (L ^ 3 * ℓ) * ((k0 * L ^ 2) * Real.sqrt vhi)
        ≤ 2 * Λ * Ck * (L ^ 3 * ℓ) * (Real.sqrt (Vb * k0) * L) := mul_le_mul_of_nonneg_left h1 this
      _ = 2 * Λ * Ck * Real.sqrt (Vb * k0) * (L ^ 4 * ℓ) := by ring
  have t2 : A * Cr * Cs0 * Real.sqrt β * L ^ 5 / (κ / (4 * (k0 * L ^ 2))) *
          (2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))) ≤
      8 * A * Cr * Cs0 * Real.sqrt β * k0 / (κ * (β * tm * Real.sqrt (β * tm))) * (L ^ 4 * ℓ) := by
    rw [hb]
    have e2 : A * Cr * Cs0 * Real.sqrt β * L ^ 5 / (κ / (4 * (k0 * L ^ 2))) *
          (2 / (β * tm * (L ^ 2 * ℓ) * (Real.sqrt (β * tm) * (L * Real.sqrt ℓ)))) =
        8 * A * Cr * Cs0 * Real.sqrt β * k0 / (κ * (β * tm * Real.sqrt (β * tm))) * (L ^ 4 / (ℓ * Real.sqrt ℓ)) := by
      field_simp
      ring
    rw [e2]
    have hcoef : 0 ≤ 8 * A * Cr * Cs0 * Real.sqrt β * k0 / (κ * (β * tm * Real.sqrt (β * tm))) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoef
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ ℓ * Real.sqrt ℓ := by nlinarith only [hℓ, hsℓ]
    have h6 : 1 ≤ ℓ * (ℓ * Real.sqrt ℓ) := by nlinarith only [hℓ, h5]
    have h4 : 0 ≤ L ^ 4 := by positivity
    calc L ^ 4 = L ^ 4 * 1 := by ring
      _ ≤ L ^ 4 * (ℓ * (ℓ * Real.sqrt ℓ)) := mul_le_mul_of_nonneg_left h6 h4
      _ = L ^ 4 * ℓ * (ℓ * Real.sqrt ℓ) := by ring
  calc _ ≤ 2 * Λ * Ck * Real.sqrt (Vb * k0) * (L ^ 4 * ℓ) +
        8 * A * Cr * Cs0 * Real.sqrt β * k0 / (κ * (β * tm * Real.sqrt (β * tm))) * (L ^ 4 * ℓ) := add_le_add t1 t2
    _ = _ := by ring

theorem log_ge_one {c : ℝ} (hc : 3 ≤ c) : 1 ≤ Real.log c := by
  rw [Real.le_log_iff_exp_le (by linarith only [hc])]
  have := Real.exp_one_lt_d9
  linarith only [this, hc]

theorem windowJ32Main_le {v τ b : ℝ} (hv : 0 < v) (hb : b ≤ 2 ^ (2 / 3 : ℝ) * τ) :
    |windowJ32Main v τ| ≤ Real.sqrt (2 ^ (2 / 3 : ℝ)) * (Real.sqrt v * Real.exp (-(b * v))) := by
  have hβ : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  unfold windowJ32Main
  simp only [hv, ite_true]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hβ.le, abs_of_nonneg (by positivity)]
  have : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ Real.exp (-(b * v)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hb, hv])
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem one_sub_exp_le {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) ≤ 1 ∧ 1 - Real.exp (-y) ≤ y := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hy])), ?_, ?_⟩
  · linarith only [Real.exp_pos (-y)]
  · have := Real.add_one_le_exp (-y)
    linarith only [this]

/-- **General-weight `∫ (G_x^{(D)} - T^{(D)})` over the chart window** (`cts:upper-vac`,
`ctu:upper-transfer`). `v = κ σ̂^{(D)}`; all pointwise inputs are hypotheses on `[x1, hi]`. -/
theorem gx_T_integralOf (D : UpperDatum) (P : CutoffParams) {c x1 hi : ℝ} (hc : 3 ≤ c) (Cpre : ℝ → ℝ)
    {Cb Cr A Ck Cs0 tm Tm Vb : ℝ} (hCb : 0 ≤ Cb) (hCr : 0 ≤ Cr) (hA : 0 ≤ A) (hCk : 0 ≤ Ck) (hCs0 : 0 ≤ Cs0)
    (htm : 0 < tm) (hTm : 0 ≤ Tm) (hVb : 0 ≤ Vb) (hx1 : xiStar < x1) (hxh : x1 ≤ hi)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c ≤ 1 / 4)
    (hσ : ∀ x ∈ Icc x1 hi, HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P c)
      (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c) x) x)
    (hσm : ∀ x ∈ Icc x1 hi, 1 / (4 * lam c) ≤ deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c) x)
    (hσc : ContinuousOn (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c)) (Icc x1 hi))
    (hv1 : ∀ x ∈ Icc x1 hi, 1 ≤ kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x)
    (hV : kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c hi ≤ Vb / lam c)
    (hεs : Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ)) ≤ 1)
    (hcd : ∀ x ∈ Icc x1 hi, windowCardyDensityOf D c x ≤ A * c ^ (-(1 / 3) : ℝ))
    (hτ : ∀ x ∈ Icc x1 hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ tauReg P c (aOfX x) ∧
      tauReg P c (aOfX x) ≤ Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c))
    (hband : ∀ x ∈ Icc x1 hi,
      |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
          (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x) ^ (-(1 / 2) : ℝ)) -
          combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x| ≤
        Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x)⁻¹) *
          (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x))
    (hr : ∀ x ∈ Icc x1 hi, |windowCardyRelativeOf D c x| ≤ Cr / c)
    (hcs : ∀ x ∈ Icc x1 hi, |D.CsubUp x| ≤ Cs0)
    (hak : ∀ x ∈ Icc x1 hi, windowCardyDensityOf D c x *
        (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x) ≤
      Ck * lam c * (Real.sqrt (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x))⁻¹ *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c) x)) :
    |∫ x in x1..hi, (GxOf D P c x - windowPhysicalWeightOf D c x *
        (Cpre x * c ^ (1 / 3 : ℝ) *
            Mker (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x) (tauReg P c (aOfX x)) -
          D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x) (tauReg P c (aOfX x))))| ≤
      (2 * (Cb + Cb * (2 ^ (2 / 3 : ℝ) * Tm) + 2 * Cr) * Ck * Real.sqrt (Vb * kTip ^ (-(2 / 3) : ℝ)) +
        8 * A * Cr * Cs0 * Real.sqrt (2 ^ (2 / 3 : ℝ)) * kTip ^ (-(2 / 3) : ℝ) /
          (kappaComb * (2 ^ (2 / 3 : ℝ) * tm * Real.sqrt (2 ^ (2 / 3 : ℝ) * tm)))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hℓ := log_ge_one hc
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc0
  have hk := kTip_pos
  set β : ℝ := 2 ^ (2 / 3 : ℝ) with hβdef
  have hβ : 0 < β := by positivity
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL3 : c⁻¹ = L ^ 3 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL4 : c ^ (-(4 / 3) : ℝ) = L ^ 4 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  set ℓ : ℝ := Real.log c with hℓdef
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0def
  have hk0 : 0 < k0 := Real.rpow_pos_of_pos hk _
  have hlam : lam c = k0 * L ^ 2 := by rw [UpperE1.lam_eq hc0, hL2]
  set Λ : ℝ := Cb + Cb * (β * Tm) + 2 * Cr with hΛdef
  have hΛ : 0 ≤ Λ := by positivity
  set m : ℝ := kappaComb / (4 * lam c) with hmdef
  have hm : 0 < m := by positivity
  set b : ℝ := β * tm * (L ^ 2 * ℓ) with hbdef
  have hb : 0 < b := by positivity
  set α : ℝ := Λ * (L ^ 3 * ℓ) * Ck * lam c with hαdef
  set γ : ℝ := A * Cr * Cs0 * Real.sqrt β * L ^ 5 / m with hγdef
  have hα : 0 ≤ α := by positivity
  have hγ : 0 ≤ γ := by positivity
  set v : ℝ → ℝ := fun x => kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x with hvdef
  set v' : ℝ → ℝ := fun x => kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P c) x with hv'def
  set G : ℝ → ℝ := fun w => α * invSqrtC w + γ * sqrtExpC b w with hGdef
  have hGc : Continuous G := (continuous_const.mul invSqrtC_continuous).add
    (continuous_const.mul (sqrtExpC_continuous b))
  have hvd : ∀ x ∈ uIcc x1 hi, HasDerivAt v (v' x) x := by
    intro x hx
    rw [uIcc_of_le hxh] at hx
    exact (hσ x hx).const_mul kappaComb
  have hv'c : ContinuousOn v' (uIcc x1 hi) := by
    rw [uIcc_of_le hxh]; exact continuousOn_const.mul hσc
  have hvm : ∀ x ∈ Icc x1 hi, m ≤ v' x := by
    intro x hx
    have e : m = kappaComb * (1 / (4 * lam c)) := by rw [hmdef]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hσm x hx) hκ.le
  have hpt : ∀ x ∈ Icc x1 hi, ‖GxOf D P c x - windowPhysicalWeightOf D c x *
        (Cpre x * c ^ (1 / 3 : ℝ) * Mker (v x) (tauReg P c (aOfX x)) -
          D.CsubUp x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (v x) (tauReg P c (aOfX x)))‖ ≤ G (v x) * v' x := by
    intro x hx
    have hxξ : xiStar < x := lt_of_lt_of_le hx1 hx.1
    have hvx : 1 ≤ v x := hv1 x hx
    have hv0 : 0 < v x := by linarith only [hvx]
    obtain ⟨hτl, hτu⟩ := hτ x hx
    have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ]
    have hτ0 : 0 ≤ tauReg P c (aOfX x) := by
      refine le_trans ?_ hτl
      rw [hL2]; positivity
    have hvi : (v x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hvx
    have hεx : Cb * (L ^ 3 + L * (v x)⁻¹) ≤ 1 := by
      have : L * (v x)⁻¹ ≤ L := by nlinarith only [hvi, hL]
      have h2 : Cb * (L ^ 3 + L * (v x)⁻¹) ≤ Cb * (c⁻¹ + L) := by
        rw [hL3]; exact mul_le_mul_of_nonneg_left (by linarith only [this]) hCb
      exact h2.trans hεs
    have hband' : |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
          (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x) ^ (-(1 / 2) : ℝ)) -
          combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x| ≤
        (Cb * (L ^ 3 + L * (v x)⁻¹)) * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x) := by
      have := hband x hx
      rwa [hL3] at this
    have hρ : 0 ≤ Cr * L ^ 3 := by positivity
    have hr' : |windowCardyRelativeOf D c x| ≤ Cr * L ^ 3 := by
      have := hr x hx
      rwa [div_eq_mul_inv, hL3] at this
    have h1 := gx_sub_TOf D P hc0 hxξ hv0 hδ0 hδ1 hτ0 Cpre hρ hband' hr'
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    set K0 : ℝ := windowCardyDensityOf D c x * (combAmpOf D.toOuterStripDatum (delta P c) x * Rdel (delta P c) x) with hK0
    set τx : ℝ := tauReg P c (aOfX x) with hτx
    have hK0n : 0 ≤ K0 := by
      have := cdOf_nonneg D hc0 (xiStar_pos.trans hxξ)
      have h2 := (combAmpOf_pos D hδ0 (by linarith only [hδ1]) hxξ).le
      have h3 := (UpperE1.Rdel_facts (δ := delta P c) hxξ hδ0 hδ1).1.le
      positivity
    obtain ⟨hΘ0, hΘ1, hΘy⟩ := one_sub_exp_le (y := β * τx * v x) (by positivity)
    have hθ := theta_factor (Θ := 1 - Real.exp (-(β * τx * v x))) hΘ1 hv0 hL.le hℓ hCb hCr
      (by rw [← hL2]; exact hτu) hΘy hεx
    have hp1 : K0 * (1 - Real.exp (-(β * τx * v x))) * (Cb * (L ^ 3 + L * (v x)⁻¹) +
        Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * (v x)⁻¹))) ≤ α * invSqrtC (v x) * v' x := by
      have e : K0 * (1 - Real.exp (-(β * τx * v x))) * (Cb * (L ^ 3 + L * (v x)⁻¹) +
          Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * (v x)⁻¹))) =
          K0 * ((1 - Real.exp (-(β * τx * v x))) * (Cb * (L ^ 3 + L * (v x)⁻¹) +
          Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * (v x)⁻¹)))) := by ring
      rw [e]
      have hak' := hak x hx
      have hinv : invSqrtC (v x) = (Real.sqrt (v x))⁻¹ := by
        unfold invSqrtC; rw [max_eq_left hvx]
      calc K0 * ((1 - Real.exp (-(β * τx * v x))) * (Cb * (L ^ 3 + L * (v x)⁻¹) +
            Cr * L ^ 3 * (1 + Cb * (L ^ 3 + L * (v x)⁻¹))))
          ≤ K0 * (Λ * (L ^ 3 * ℓ)) := mul_le_mul_of_nonneg_left hθ hK0n
        _ ≤ (Ck * lam c * (Real.sqrt (v x))⁻¹ * v' x) * (Λ * (L ^ 3 * ℓ)) :=
            mul_le_mul_of_nonneg_right hak' (by positivity)
        _ = α * invSqrtC (v x) * v' x := by rw [hinv, hαdef]; ring
    have hb' : b ≤ β * τx := by
      have h2 := hτl
      rw [hL2] at h2
      rw [hbdef]
      have : tm * (L ^ 2 * ℓ) ≤ τx := h2
      calc β * tm * (L ^ 2 * ℓ) = β * (tm * (L ^ 2 * ℓ)) := by ring
        _ ≤ β * τx := mul_le_mul_of_nonneg_left this hβ.le
    have hJ := windowJ32Main_le (v := v x) (τ := τx) hv0 hb'
    have hQ : |D.CsubUp x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (v x) τx| ≤
        Cs0 * L * (Real.sqrt β * (Real.sqrt (v x) * Real.exp (-(b * v x)))) := by
      rw [abs_mul, abs_mul, ← hLdef, abs_of_pos hL]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hcs x hx) hL.le) hJ (abs_nonneg _) (by positivity)
    have hcdx := hcd x hx
    have hcd0 := cdOf_nonneg D hc0 (xiStar_pos.trans hxξ)
    have hp2 : windowCardyDensityOf D c x * (Cr * L ^ 3) * |D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        windowJ32Main (v x) τx| ≤ γ * sqrtExpC b (v x) * v' x := by
      have h2 : windowCardyDensityOf D c x * (Cr * L ^ 3) * |D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
          windowJ32Main (v x) τx| ≤ (A * L) * (Cr * L ^ 3) *
            (Cs0 * L * (Real.sqrt β * (Real.sqrt (v x) * Real.exp (-(b * v x))))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hcdx hρ) hQ (abs_nonneg _) (by positivity)
      refine h2.trans ?_
      have hs : sqrtExpC b (v x) = Real.sqrt (v x) * Real.exp (-(b * v x)) := by
        unfold sqrtExpC; rw [max_eq_left hv0.le]
      rw [hs]
      have hq : 0 ≤ A * Cr * Cs0 * Real.sqrt β * L ^ 5 * (Real.sqrt (v x) * Real.exp (-(b * v x))) := by positivity
      have hmv : 1 ≤ v' x / m := by rw [le_div_iff₀ hm]; linarith only [hvm x hx]
      calc (A * L) * (Cr * L ^ 3) * (Cs0 * L * (Real.sqrt β * (Real.sqrt (v x) * Real.exp (-(b * v x)))))
          = A * Cr * Cs0 * Real.sqrt β * L ^ 5 * (Real.sqrt (v x) * Real.exp (-(b * v x))) * 1 := by ring
        _ ≤ A * Cr * Cs0 * Real.sqrt β * L ^ 5 * (Real.sqrt (v x) * Real.exp (-(b * v x))) * (v' x / m) :=
            mul_le_mul_of_nonneg_left hmv hq
        _ = γ * (Real.sqrt (v x) * Real.exp (-(b * v x))) * v' x := by rw [hγdef]; field_simp
    have hGv : G (v x) * v' x = α * invSqrtC (v x) * v' x + γ * sqrtExpC b (v x) * v' x := by
      simp only [hGdef]; ring
    rw [hGv]
    exact add_le_add hp1 hp2
  have hvcont : ContinuousOn v (Icc x1 hi) := fun x hx => (hvd x (by rw [uIcc_of_le hxh]; exact hx)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun x => G (v x) * v' x) volume x1 hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxh]
    refine ContinuousOn.mul (hGc.comp_continuousOn hvcont) ?_
    rw [uIcc_of_le hxh] at hv'c
    exact hv'c
  have hcov : ∫ x in x1..hi, G (v x) * v' x = ∫ w in v x1..v hi, G w :=
    intervalIntegral.integral_comp_mul_deriv' hvd hv'c hGc.continuousOn
  have hmono : v x1 ≤ v hi := by
    have hM : MonotoneOn v (Icc x1 hi) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v') (convex_Icc x1 hi) hvcont
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hvd x (by rw [uIcc_of_le hxh]; exact Ioo_subset_Icc_self hx)).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have := hvm x (Ioo_subset_Icc_self hx)
        linarith only [this, hm]
    exact hM ⟨le_rfl, hxh⟩ ⟨hxh, le_rfl⟩ hxh
  have h1x : 1 ≤ v x1 := hv1 x1 ⟨le_rfl, hxh⟩
  have hF1 := int_invSqrtC_le h1x hmono
  have hF2 := int_sqrtExpC_le hb (by linarith only [h1x]) hmono
  have hI1 : IntervalIntegrable invSqrtC volume (v x1) (v hi) := invSqrtC_continuous.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (sqrtExpC b) volume (v x1) (v hi) := (sqrtExpC_continuous b).intervalIntegrable _ _
  have hGint : ∫ w in v x1..v hi, G w = α * (∫ w in v x1..v hi, invSqrtC w) + γ * (∫ w in v x1..v hi, sqrtExpC b w) := by
    simp only [hGdef]
    rw [intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hvhi0 : 0 ≤ v hi := by linarith only [h1x, hmono]
  have hfin := arith_final (L := L) (ℓ := ℓ) (k0 := k0) (Λ := Λ) (Ck := Ck) (A := A) (Cr := Cr) (Cs0 := Cs0) (β := β)
    (tm := tm) (κ := kappaComb) (Vb := Vb) (vhi := v hi) hL hℓ hk0 hΛ hCk hA hCr hCs0 hβ htm hκ hVb
    (by rw [← hlam]; exact hV)
  calc |∫ x in x1..hi, (GxOf D P c x - windowPhysicalWeightOf D c x *
        (Cpre x * c ^ (1 / 3 : ℝ) * Mker (v x) (tauReg P c (aOfX x)) -
          D.CsubUp x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (v x) (tauReg P c (aOfX x))))|
      = ‖∫ x in x1..hi, (GxOf D P c x - windowPhysicalWeightOf D c x *
        (Cpre x * c ^ (1 / 3 : ℝ) * Mker (v x) (tauReg P c (aOfX x)) -
          D.CsubUp x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (v x) (tauReg P c (aOfX x))))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in x1..hi, G (v x) * v' x :=
        intervalIntegral.norm_integral_le_of_norm_le hxh
          (Filter.Eventually.of_forall fun t ht => hpt t ⟨ht.1.le, ht.2⟩) hint
    _ = ∫ w in v x1..v hi, G w := hcov
    _ = α * (∫ w in v x1..v hi, invSqrtC w) + γ * (∫ w in v x1..v hi, sqrtExpC b w) := hGint
    _ ≤ α * (2 * Real.sqrt (v hi)) + γ * (2 / (b * Real.sqrt b)) :=
        add_le_add (mul_le_mul_of_nonneg_left hF1 hα) (mul_le_mul_of_nonneg_left hF2 hγ)
    _ ≤ _ := by
        rw [hL4, hαdef, hγdef, hbdef, hmdef, hlam]
        exact hfin

/-- **`∫ (G_x - T)` over the chart window.**  `v = κ σ̂`; all pointwise inputs are hypotheses on `[x1, hi]` (supplied by the
E4 band clause, `ETauReg`, `ECsubReg`, `window_cardy_c1`, the Cardy density size and the size input `a k <= C_k λ v^{-1/2} v'`). -/
theorem gx_T_integral (P : CutoffParams) {c x1 hi : ℝ} (hc : 3 ≤ c) (Cpre : ℝ → ℝ)
    {Cb Cr A Ck Cs0 tm Tm Vb : ℝ} (hCb : 0 ≤ Cb) (hCr : 0 ≤ Cr) (hA : 0 ≤ A) (hCk : 0 ≤ Ck) (hCs0 : 0 ≤ Cs0)
    (htm : 0 < tm) (hTm : 0 ≤ Tm) (hVb : 0 ≤ Vb) (hx1 : xiStar < x1) (hxh : x1 ≤ hi)
    (hδ0 : 0 < delta P c) (hδ1 : delta P c ≤ 1 / 4)
    (hσ : ∀ x ∈ Icc x1 hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x)
    (hσm : ∀ x ∈ Icc x1 hi, 1 / (4 * lam c) ≤ deriv (sigmaHat P c) x)
    (hσc : ContinuousOn (deriv (sigmaHat P c)) (Icc x1 hi))
    (hv1 : ∀ x ∈ Icc x1 hi, 1 ≤ kappaComb * sigmaHat P c x)
    (hV : kappaComb * sigmaHat P c hi ≤ Vb / lam c)
    (hεs : Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ)) ≤ 1)
    (hcd : ∀ x ∈ Icc x1 hi, windowCardyDensity c x ≤ A * c ^ (-(1 / 3) : ℝ))
    (hτ : ∀ x ∈ Icc x1 hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ tauReg P c (aOfX x) ∧
      tauReg P c (aOfX x) ≤ Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c))
    (hband : ∀ x ∈ Icc x1 hi,
      |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
          (kappaComb * sigmaHat P c x) ^ (-(1 / 2) : ℝ)) - combAmp (delta P c) x * Rdel (delta P c) x| ≤
        Cb * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P c x)⁻¹) *
          (combAmp (delta P c) x * Rdel (delta P c) x))
    (hr : ∀ x ∈ Icc x1 hi, |windowCardyRelative c x| ≤ Cr / c)
    (hcs : ∀ x ∈ Icc x1 hi, |CsubUp x| ≤ Cs0)
    (hak : ∀ x ∈ Icc x1 hi, windowCardyDensity c x * (combAmp (delta P c) x * Rdel (delta P c) x) ≤
      Ck * lam c * (Real.sqrt (kappaComb * sigmaHat P c x))⁻¹ * (kappaComb * deriv (sigmaHat P c) x)) :
    |∫ x in x1..hi, (Gx P c x - windowPhysicalWeight c x *
        (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x)) -
          CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x))))| ≤
      (2 * (Cb + Cb * (2 ^ (2 / 3 : ℝ) * Tm) + 2 * Cr) * Ck * Real.sqrt (Vb * kTip ^ (-(2 / 3) : ℝ)) +
        8 * A * Cr * Cs0 * Real.sqrt (2 ^ (2 / 3 : ℝ)) * kTip ^ (-(2 / 3) : ℝ) /
          (kappaComb * (2 ^ (2 / 3 : ℝ) * tm * Real.sqrt (2 ^ (2 / 3 : ℝ) * tm)))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have heq : ∀ x ∈ Icc x1 hi,
      UpperE1.sigmaHatOf virasoroOuterTipDatum P c =ᶠ[nhds x] sigmaHat P c := fun x hx => by
    filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le hx1 hx.1)] with y hy
    exact UpperE1.sigmaHatOf_virasoro P c (le_of_lt hy)
  have hdeq : ∀ x ∈ Icc x1 hi,
      deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P c) x = deriv (sigmaHat P c) x := fun x hx =>
    (heq x hx).deriv_eq
  have hseq : ∀ x ∈ Icc x1 hi,
      UpperE1.sigmaHatOf virasoroOuterTipDatum P c x = sigmaHat P c x := fun x hx =>
    UpperE1.sigmaHatOf_virasoro P c (lt_of_lt_of_le hx1 hx.1).le
  have hres := gx_T_integralOf virasoroUpperDatum P hc Cpre hCb hCr hA hCk hCs0 htm hTm hVb hx1 hxh hδ0 hδ1
    (fun x hx => by rw [virasoroUpperDatum_toOuterTipDatum, hdeq x hx]; exact (hσ x hx).congr_of_eventuallyEq (heq x hx))
    (fun x hx => by rw [virasoroUpperDatum_toOuterTipDatum, hdeq x hx]; exact hσm x hx)
    (hσc.congr fun x hx => by rw [virasoroUpperDatum_toOuterTipDatum, hdeq x hx])
    (fun x hx => by rw [virasoroUpperDatum_toOuterTipDatum, hseq x hx]; exact hv1 x hx)
    (by rw [virasoroUpperDatum_toOuterTipDatum, hseq hi ⟨hxh, le_rfl⟩]; exact hV)
    hεs
    (fun x hx => by rw [windowCardyDensityOf_virasoro]; exact hcd x hx)
    hτ
    (fun x hx => by
      rw [virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
        virasoroUpperDatum_toOuterTipDatum, hseq x hx]
      exact hband x hx)
    (fun x hx => by rw [windowCardyRelativeOf_virasoro]; exact hr x hx)
    hcs
    (fun x hx => by
      rw [windowCardyDensityOf_virasoro, virasoroUpperDatum_toOuterStripDatum, combAmpOf_virasoro,
        virasoroUpperDatum_toOuterTipDatum, hseq x hx, hdeq x hx]
      exact hak x hx)
  have hint : ∫ x in x1..hi, (GxOf virasoroUpperDatum P c x - windowPhysicalWeightOf virasoroUpperDatum c x *
        (Cpre x * c ^ (1 / 3 : ℝ) *
            Mker (kappaComb * UpperE1.sigmaHatOf virasoroUpperDatum.toOuterTipDatum P c x) (tauReg P c (aOfX x)) -
          virasoroUpperDatum.CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * UpperE1.sigmaHatOf virasoroUpperDatum.toOuterTipDatum P c x) (tauReg P c (aOfX x)))) =
      ∫ x in x1..hi, (Gx P c x - windowPhysicalWeight c x *
        (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x)) -
          CsubUp x * c ^ (-(1 / 3) : ℝ) *
            windowJ32Main (kappaComb * sigmaHat P c x) (tauReg P c (aOfX x)))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hxh] at hx
    rw [GxOf_virasoro P c (lt_of_lt_of_le hx1 hx.1).le, windowPhysicalWeightOf_virasoro,
      virasoroUpperDatum_toOuterTipDatum, hseq x hx, virasoroUpperDatum_CsubUp]
  rwa [hint] at hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr.gx_T_integralOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_T_integralOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr.gx_T_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gx_T_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr
