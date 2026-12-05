module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMass
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8VacB

/-! The signed Airy-window integral `S = ∫ A W J` against the geometric weight (raw bound).

The weight is frozen at `u = 0` using the E10 jet; the frozen part is the mass `∫_{a_N}^{L} W`, which is
read off E8 (ii) and E8 (v); the variation is bounded by the E8 (i) weighted mass. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Metric
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSigned

open UpperDesign OuterStrip UpperE8 UpperE10 UpperA5WindowDensity UpperA5WindowCombQuad
open UpperA5WindowCombEstimate UpperA5WindowMoments FormalResearch.Special

/-- The mass of a real integrable profile on `[a, L]` from its total mass and the left tail
`∫_{Ioi σs} κ f(-κ s)`, with `κ σs = -a`, and a crude bound on the right tail. -/
theorem window_mass_split {f : ℝ → ℝ} {κ σs a L C8 : ℝ} (hκ : 0 < κ) (hσs : κ * σs = -a)
    (haL : a ≤ L) (hL : 0 < L) (hf : Integrable f)
    (hb : ∀ u, |f u| ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ)) (hC8 : 0 ≤ C8) :
    |(∫ u in a..L, f u) - ((∫ u, f u) - ∫ s in Ioi σs, κ * f (-(κ * s)))| ≤ 2 * C8 * L ^ (-(1 / 2) : ℝ) := by
  have hleft : ∫ s in Ioi σs, κ * f (-(κ * s)) = ∫ u in Iic a, f u := by
    have h1 := integral_comp_mul_left_Ioi (fun t => f (-t)) σs hκ
    rw [MeasureTheory.integral_const_mul]
    simp only [smul_eq_mul] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul, integral_comp_neg_Ioi, hσs, neg_neg]
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (hf.integrableOn) (hf.integrableOn) (b := a)
  have hI : ∫ u in Ioi a, f u = (∫ u in a..L, f u) + ∫ u in Ioi L, f u := by
    rw [intervalIntegral.integral_of_le haL, ← Ioc_union_Ioi_eq_Ioi haL,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have htail : |∫ u in Ioi L, f u| ≤ 2 * C8 * L ^ (-(1 / 2) : ℝ) := by
    have hint : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Ioi L) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hL
    have hle : ∀ u ∈ Ioi L, ‖f u‖ ≤ C8 * u ^ (-(3 / 2) : ℝ) := by
      intro u hu
      have hu0 : 0 < u := hL.trans hu
      rw [Real.norm_eq_abs]
      refine (hb u).trans (mul_le_mul_of_nonneg_left ?_ hC8)
      rw [abs_of_pos hu0]
      exact Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by norm_num)
    have hg : IntegrableOn (fun u => C8 * u ^ (-(3 / 2) : ℝ)) (Ioi L) := hint.const_mul C8
    have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi L)) hg
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hle))
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hL] at h
    rw [← Real.norm_eq_abs]
    refine h.trans (le_of_eq ?_)
    norm_num
    ring
  have hfin : (∫ u in a..L, f u) = (∫ u, f u) - (∫ u in Iic a, f u) - ∫ u in Ioi L, f u := by
    rw [← hsplit, hI]; ring
  rw [hleft, abs_sub_comm]
  rw [show ((∫ u, f u) - (∫ u in Iic a, f u)) - (∫ u in a..L, f u) = ∫ u in Ioi L, f u by
    rw [hfin]; ring]
  exact htail

/-- Generic raw bound on the signed window integral for any continuous envelope-bounded `W`,
chart `σ`, comb weight `wC`, and sample sequence `Pi`. -/
private theorem window_signed_raw_gen {N : ℕ} {c d lo hi R' C8 Cj G M3 Sm E2 E7 : ℝ}
    {A W : ℂ → ℂ} {σ wC : ℝ → ℝ} {Pi : ℕ → ℝ} {g1 : ℝ}
    (hlam : 0 < lam c) (hlo : lo ≤ hi) (hC8 : 0 ≤ C8) (hCj : 0 ≤ Cj)
    (hG : 0 ≤ G) (hR' : 0 < R') (hWc : Continuous W)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hσ' : ContinuousOn (deriv σ) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv σ x)
    (huhi : -(kappaComb * σ hi) = airyZero N)
    (hL : 0 < -(kappaComb * σ lo))
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * σ x)| < R')
    (h8 : ∀ z : ℂ, ‖W z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hint : Integrable (fun u : ℝ => (W (u : ℂ)).re))
    (hvac : |(∫ u : ℝ, (W (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi n| ≤ E2)
    (htail : |(∫ s in Ioi (σ hi), kappaComb * (W ((-(kappaComb * s) : ℝ) : ℂ)).re) -
      (1 / (π * Real.sqrt kappaComb) * (σ hi) ^ (-(1 / 2) : ℝ) +
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (σ hi) ^ (-(3 / 2) : ℝ) +
        ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi n)| ≤ E7)
    (hmass : |∑ n ∈ Finset.Icc 2 N, Pi n| ≤ Sm)
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R')) (hAb : ∀ z ∈ ball (0 : ℂ) R', ‖A z‖ ≤ M3)
    (hid : ∀ x ∈ Icc lo hi, A (((-(kappaComb * σ x) : ℝ) : ℂ)) = (wC x : ℂ))
    (hjet : ∀ z ∈ ball (0 : ℂ) R', ‖A z - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * z / (kappaComb : ℂ))‖ ≤
      Cj * (lam c ^ 2 * (1 + ‖z‖ ^ 2) + c⁻¹))
    (hg1 : |g1| ≤ G) (hc : 0 ≤ c⁻¹) (hN : 2 ≤ N) :
    |∫ x in lo..hi, wC x * (W ((-(kappaComb * σ x) : ℝ) : ℂ)).re * (kappaComb * deriv σ x)| ≤
      M3 * (|d| + Sm + E2 + E7 +
        (1 / (π * Real.sqrt kappaComb) * (σ hi) ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (σ hi) ^ (-(3 / 2) : ℝ)) +
        2 * C8 * (-(kappaComb * σ lo)) ^ (-(1 / 2) : ℝ)) +
      C8 * ((lam c * G / kappaComb + Cj * lam c ^ 2 * R') * (4 * (1 + R') ^ (1 / 2 : ℝ)) +
        4 * (2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹)) := by
  classical
  have hk := kappaComb_pos
  let f : ℝ → ℝ := fun u => (W (u : ℂ)).re
  have hfc : Continuous f := Complex.continuous_re.comp (hWc.comp Complex.continuous_ofReal)
  have hfb : ∀ u, |f u| ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ) := fun u => by
    have h := h8 (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    have hq : 0 ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ) := mul_nonneg hC8 (Real.rpow_nonneg (by positivity) _)
    calc |f u| ≤ ‖W (u : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := h
      _ ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ) * 1 := mul_le_mul_of_nonneg_left (airyEnv_real_le_one u) hq
      _ = _ := mul_one _
  let K0 : ℝ := (A 0).re
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) R' := mem_ball_self hR'
  have hK0 : |K0| ≤ M3 := (Complex.abs_re_le_norm _).trans (hAb 0 h0ball)
  have hM3 : 0 ≤ M3 := (abs_nonneg _).trans hK0
  have hσc : ContinuousOn σ (Icc lo hi) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have huc : ContinuousOn (fun x => -(kappaComb * σ x)) (Icc lo hi) :=
    (continuousOn_const.mul hσc).neg
  have hmaps : ∀ x ∈ Icc lo hi, ((-(kappaComb * σ x) : ℝ) : ℂ) ∈ ball (0 : ℂ) R' := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hch x hx
  have hwc : ContinuousOn wC (Icc lo hi) := by
    have h1 : ContinuousOn (fun x => (A (((-(kappaComb * σ x) : ℝ) : ℂ))).re) (Icc lo hi) :=
      Complex.continuous_re.comp_continuousOn
        (hA.continuousOn.comp (Complex.continuous_ofReal.comp_continuousOn huc) hmaps)
    refine h1.congr (fun x hx => ?_)
    dsimp only
    rw [hid x hx, Complex.ofReal_re]
  have hfu : ContinuousOn (fun x => f (-(kappaComb * σ x))) (Icc lo hi) := hfc.comp_continuousOn huc
  have hJc : ContinuousOn (fun x => kappaComb * deriv σ x) (Icc lo hi) :=
    continuousOn_const.mul hσ'
  have hI1 : IntervalIntegrable (fun x => f (-(kappaComb * σ x)) * (kappaComb * deriv σ x))
      volume lo hi := (hfu.mul hJc).intervalIntegrable_of_Icc hlo
  have hI2 : IntervalIntegrable (fun x => (wC x - K0) * f (-(kappaComb * σ x)) *
      (kappaComb * deriv σ x)) volume lo hi :=
    (((hwc.sub continuousOn_const).mul hfu).mul hJc).intervalIntegrable_of_Icc hlo
  have hsplit : ∫ x in lo..hi, wC x * f (-(kappaComb * σ x)) * (kappaComb * deriv σ x) =
      K0 * (∫ x in lo..hi, f (-(kappaComb * σ x)) * (kappaComb * deriv σ x)) +
      ∫ x in lo..hi, (wC x - K0) * f (-(kappaComb * σ x)) * (kappaComb * deriv σ x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hI1.const_mul K0) hI2]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hcv := window_change_of_variables (κ := kappaComb) (f := f) hlo hfc hσ hσ'
  -- the mass
  have hAneg : airyZero N < 0 := airyZero_neg N
  have hIW : |∫ u in (-(kappaComb * σ hi))..(-(kappaComb * σ lo)), f u| ≤
      |d| + Sm + E2 + E7 + (1 / (π * Real.sqrt kappaComb) * (σ hi) ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (σ hi) ^ (-(3 / 2) : ℝ)) +
        2 * C8 * (-(kappaComb * σ lo)) ^ (-(1 / 2) : ℝ) := by
    have hmass' := window_mass_split (f := f) (κ := kappaComb) (σs := σ hi)
      (a := -(kappaComb * σ hi)) (L := -(kappaComb * σ lo)) (C8 := C8) hk (by ring)
      (by rw [huhi]; linarith only [hAneg, hL]) hL hint hfb hC8
    have hσhi : 0 ≤ σ hi := by
      have : -(kappaComb * σ hi) < 0 := by rw [huhi]; exact hAneg
      nlinarith only [this, hk]
    have hm : 0 ≤ 1 / (π * Real.sqrt kappaComb) * (σ hi) ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (σ hi) ^ (-(3 / 2) : ℝ) := by
      have := Real.rpow_nonneg hσhi (-(1 / 2) : ℝ)
      have := Real.rpow_nonneg hσhi (-(3 / 2) : ℝ)
      positivity
    have hsum : ∑ n ∈ Finset.Icc 2 (2 * N), Pi n =
        ∑ n ∈ Finset.Icc 2 N, Pi n + ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi n := by
      rw [← Finset.sum_union]
      · congr 1
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      · rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
    rw [abs_le] at hvac htail hmass hmass' ⊢
    obtain ⟨hv1, hv2⟩ := hvac
    obtain ⟨ht1, ht2⟩ := htail
    obtain ⟨hs1, hs2⟩ := hmass
    obtain ⟨hm1, hm2⟩ := hmass'
    have hd1 := neg_abs_le d
    have hd2 := le_abs_self d
    rw [hsum] at hv1 hv2
    constructor <;> nlinarith only [hv1, hv2, ht1, ht2, hs1, hs2, hm1, hm2, hd1, hd2, hm]
  -- the variation of the weight
  have hw : ∀ x ∈ Icc lo hi, |wC x - K0| ≤
      (lam c * G / kappaComb + Cj * lam c ^ 2 * R') * |-(kappaComb * σ x)| +
        (2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹) := by
    intro x hx
    have hzb := hmaps x hx
    have hzR := hch x hx
    set z : ℝ := -(kappaComb * σ x) with hz
    have h1 := hjet (z : ℂ) hzb
    have h2 := hjet 0 h0ball
    have hre : wC x = (A (z : ℂ)).re := by rw [hz, hid x hx, Complex.ofReal_re]
    have hdiff : wC x - K0 = (A (z : ℂ) - A 0).re := by rw [Complex.sub_re, hre]
    have hid2 : A (z : ℂ) - A 0 =
        (A (z : ℂ) - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * (z : ℂ) / (kappaComb : ℂ))) -
        (A 0 - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * 0 / (kappaComb : ℂ))) -
        (lam c : ℂ) * (g1 : ℂ) * (z : ℂ) / (kappaComb : ℂ) := by ring
    have hlast : ‖(lam c : ℂ) * (g1 : ℂ) * (z : ℂ) / (kappaComb : ℂ)‖ = lam c * |g1| * |z| / kappaComb := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hlam, abs_of_pos hk]
    have hzn : ‖(z : ℂ)‖ = |z| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hzn] at h1
    have h0n : ‖(0 : ℂ)‖ = 0 := norm_zero
    rw [h0n] at h2
    have hnorm : ‖A (z : ℂ) - A 0‖ ≤ Cj * (lam c ^ 2 * (1 + |z| ^ 2) + c⁻¹) +
        Cj * (lam c ^ 2 * (1 + 0 ^ 2) + c⁻¹) + lam c * |g1| * |z| / kappaComb := by
      rw [hid2]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) hlast.le)
    have hzz : |z| ^ 2 ≤ R' * |z| := by
      have := abs_nonneg z
      nlinarith only [hzR, this]
    have hg1' : lam c * |g1| * |z| / kappaComb ≤ lam c * G * |z| / kappaComb := by
      refine div_le_div_of_nonneg_right ?_ hk.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg1 hlam.le) (abs_nonneg z)
    have hq : Cj * (lam c ^ 2 * |z| ^ 2) ≤ Cj * (lam c ^ 2 * (R' * |z|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzz (sq_nonneg _)) hCj
    have hGz : lam c * G * |z| / kappaComb = lam c * G / kappaComb * |z| := by ring
    rw [hdiff]
    refine (Complex.abs_re_le_norm _).trans (hnorm.trans ?_)
    nlinarith only [hq, hg1', hGz]
  have ha : 0 ≤ lam c * G / kappaComb + Cj * lam c ^ 2 * R' := by positivity
  have hb : 0 ≤ 2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹ := by positivity
  have hIΔ : |∫ x in lo..hi, (wC x - K0) * f (-(kappaComb * σ x)) * (kappaComb * deriv σ x)| ≤
      C8 * ((lam c * G / kappaComb + Cj * lam c ^ 2 * R') * (4 * (1 + R') ^ (1 / 2 : ℝ)) +
        4 * (2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹)) := by
    have hwi' := window_weighted_abs_bound (g := f) (κ := kappaComb) (σ := σ) (σ' := deriv σ)
      (a := lam c * G / kappaComb + Cj * lam c ^ 2 * R') (b := 2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹)
      (B := C8) (R := R') (lo := lo) (hi := hi) (w := fun x => |wC x - K0|)
      hlo ha hb hC8 hR'.le hk.le hfc hfb hσ hσ' hσ0
      (hwc.sub continuousOn_const).abs (fun x hx => ⟨abs_nonneg _, hw x hx⟩)
      (by have := hch hi ⟨hlo, le_rfl⟩; rw [abs_lt] at this; linarith only [this.1])
      (by have := hch lo ⟨le_rfl, hlo⟩; rw [abs_lt] at this; linarith only [this.2])
    have hcI : ContinuousOn (fun x => |f (-(kappaComb * σ x))| * (kappaComb * deriv σ x) *
        |wC x - K0|) (Icc lo hi) :=
      ((hfu.abs).mul hJc).mul (hwc.sub continuousOn_const).abs
    calc |∫ x in lo..hi, (wC x - K0) * f (-(kappaComb * σ x)) * (kappaComb * deriv σ x)|
        ≤ ∫ x in lo..hi, |(wC x - K0) * f (-(kappaComb * σ x)) * (kappaComb * deriv σ x)| :=
          abs_integral_le_integral_abs hlo
      _ ≤ ∫ x in lo..hi, |f (-(kappaComb * σ x))| * (kappaComb * deriv σ x) * |wC x - K0| := by
          refine intervalIntegral.integral_mono_on hlo hI2.abs
            (hcI.intervalIntegrable_of_Icc hlo) fun x hx => ?_
          have hJ0 : 0 ≤ kappaComb * deriv σ x := mul_nonneg hk.le (hσ0 x hx)
          rw [abs_mul, abs_mul, abs_of_nonneg hJ0]
          exact le_of_eq (by ring)
      _ ≤ _ := by
          refine hwi'.trans (le_of_eq ?_)
          ring
  rw [hsplit, hcv]
  refine (abs_add_le _ _).trans (add_le_add ?_ hIΔ)
  rw [abs_mul]
  exact mul_le_mul hK0 hIW (abs_nonneg _) hM3

/-- The raw bound on the signed window integral over `D : UpperDatum` and
`T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_signed_rawOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (P : UpperParams) {c d lo hi R' C8 Cj G M3 Sm E2 E7 : ℝ}
    {A : ℂ → ℂ} {g1 : ℝ} (hlam : 0 < lam c) (hlo : lo ≤ hi) (hC8 : 0 ≤ C8) (hCj : 0 ≤ Cj)
    (hG : 0 ≤ G) (hR' : 0 < R')
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)
    (huhi : -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) =
      airyZero (Nsplit P.toCutoffParams c))
    (hL : 0 < -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo))
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)| < R')
    (h8 : ∀ z : ℂ, ‖WtipOf D P c d z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hint : Integrable (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re))
    (hvac : |(∫ u : ℝ, (WtipOf D P c d (u : ℂ)).re) + d -
      ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0Of D P c n| ≤ E2)
    (htail : |(∫ s in Ioi (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi),
        kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
      (1 / (π * Real.sqrt kappaComb) * (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) ^ (-(1 / 2) : ℝ) +
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
          (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) ^ (-(3 / 2) : ℝ) +
        ∑ n ∈ Finset.Icc (Nsplit P.toCutoffParams c + 1) (2 * Nsplit P.toCutoffParams c), Pi0Of D P c n)| ≤ E7)
    (hmass : |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), Pi0Of D P c n| ≤ Sm)
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R')) (hAb : ∀ z ∈ ball (0 : ℂ) R', ‖A z‖ ≤ M3)
    (hid : ∀ x ∈ Icc lo hi, A (((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)) =
      (windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x : ℂ))
    (hjet : ∀ z ∈ ball (0 : ℂ) R', ‖A z - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * z / (kappaComb : ℂ))‖ ≤
      Cj * (lam c ^ 2 * (1 + ‖z‖ ^ 2) + c⁻¹))
    (hg1 : |g1| ≤ G) (hc : 0 ≤ c⁻¹) (hN : 2 ≤ Nsplit P.toCutoffParams c) :
    |∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
        (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)| ≤
      M3 * (|d| + Sm + E2 + E7 +
        (1 / (π * Real.sqrt kappaComb) * (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
            (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) ^ (-(3 / 2) : ℝ)) +
        2 * C8 * (-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo)) ^ (-(1 / 2) : ℝ)) +
      C8 * ((lam c * G / kappaComb + Cj * lam c ^ 2 * R') * (4 * (1 + R') ^ (1 / 2 : ℝ)) +
        4 * (2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹)) :=
  window_signed_raw_gen hlam hlo hC8 hCj hG hR' (UpperE7.continuous_WtipOf D P c d)
    hσ hσ' hσ0 huhi hL hch h8 hint hvac htail hmass hA hAb hid hjet hg1 hc hN

/-- The raw bound on the signed window integral. -/
theorem window_signed_raw (P : UpperParams) {c d lo hi R' C8 Cj G M3 Sm E2 E7 : ℝ}
    {A : ℂ → ℂ} {g1 : ℝ} (hlam : 0 < lam c) (hlo : lo ≤ hi) (hC8 : 0 ≤ C8) (hCj : 0 ≤ Cj)
    (hG : 0 ≤ G) (hR' : 0 < R')
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P.toCutoffParams c)
      (deriv (sigmaHat P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv (sigmaHat P.toCutoffParams c) x)
    (huhi : -(kappaComb * sigmaHat P.toCutoffParams c hi) = airyZero (Nsplit P.toCutoffParams c))
    (hL : 0 < -(kappaComb * sigmaHat P.toCutoffParams c lo))
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * sigmaHat P.toCutoffParams c x)| < R')
    (h8 : ∀ z : ℂ, ‖Wtip P c d z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hint : Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re))
    (hvac : |(∫ u : ℝ, (Wtip P c d (u : ℂ)).re) + d -
      ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0 P c n| ≤ E2)
    (htail : |(∫ s in Ioi (sigmaHat P.toCutoffParams c hi),
        kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
      (1 / (π * Real.sqrt kappaComb) * (sigmaHat P.toCutoffParams c hi) ^ (-(1 / 2) : ℝ) +
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
          (sigmaHat P.toCutoffParams c hi) ^ (-(3 / 2) : ℝ) +
        ∑ n ∈ Finset.Icc (Nsplit P.toCutoffParams c + 1) (2 * Nsplit P.toCutoffParams c), Pi0 P c n)| ≤ E7)
    (hmass : |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), Pi0 P c n| ≤ Sm)
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R')) (hAb : ∀ z ∈ ball (0 : ℂ) R', ‖A z‖ ≤ M3)
    (hid : ∀ x ∈ Icc lo hi, A (((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)) =
      (windowCombWeight P.toCutoffParams c x : ℂ))
    (hjet : ∀ z ∈ ball (0 : ℂ) R', ‖A z - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * z / (kappaComb : ℂ))‖ ≤
      Cj * (lam c ^ 2 * (1 + ‖z‖ ^ 2) + c⁻¹))
    (hg1 : |g1| ≤ G) (hc : 0 ≤ c⁻¹) (hN : 2 ≤ Nsplit P.toCutoffParams c) :
    |∫ x in lo..hi, windowCombWeight P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)| ≤
      M3 * (|d| + Sm + E2 + E7 +
        (1 / (π * Real.sqrt kappaComb) * (sigmaHat P.toCutoffParams c hi) ^ (-(1 / 2) : ℝ) +
          |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
            (sigmaHat P.toCutoffParams c hi) ^ (-(3 / 2) : ℝ)) +
        2 * C8 * (-(kappaComb * sigmaHat P.toCutoffParams c lo)) ^ (-(1 / 2) : ℝ)) +
      C8 * ((lam c * G / kappaComb + Cj * lam c ^ 2 * R') * (4 * (1 + R') ^ (1 / 2 : ℝ)) +
        4 * (2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹)) :=
  window_signed_raw_gen hlam hlo hC8 hCj hG hR' (UpperE7.continuous_Wtip P c d)
    hσ hσ' hσ0 huhi hL hch h8 hint hvac htail hmass hA hAb hid hjet hg1 hc hN
/-- Powers of `c ^ (-1/3)`. -/
theorem cp_facts {c : ℝ} (hc : 1 ≤ c) :
    let cp := c ^ (-(1 / 3) : ℝ)
    0 < cp ∧ cp ≤ 1 ∧ c ^ (-(2 / 3) : ℝ) = cp ^ 2 ∧ c ^ (-(4 / 3) : ℝ) = cp ^ 4 ∧
      c⁻¹ = cp ^ 3 ∧ c ^ (-(7 / 3) : ℝ) = cp ^ 7 ∧ c ^ (-(4 / 3) : ℝ) * Real.log c ≤ cp := by
  intro cp
  have hc0 : 0 < c := by linarith only [hc]
  have hpow : ∀ n : ℕ, ∀ r : ℝ, c ^ (r * n) = (c ^ r) ^ n := fun n r => by
    rw [Real.rpow_mul hc0.le, Real.rpow_natCast]
  refine ⟨Real.rpow_pos_of_pos hc0 _, Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hpow 2 (-(1 / 3))]; norm_num
  · rw [← hpow 4 (-(1 / 3))]; norm_num
  · rw [← hpow 3 (-(1 / 3))]; norm_num [Real.rpow_neg_one]
  · rw [← hpow 7 (-(1 / 3))]; norm_num
  · have h1 : Real.log c ≤ c := (Real.log_le_sub_one_of_pos hc0).trans (by linarith only)
    have h2 : c ^ (-(4 / 3) : ℝ) * c = cp := by
      have := Real.rpow_add hc0 (-(4 / 3) : ℝ) 1
      rw [Real.rpow_one] at this
      rw [← this]; norm_num [cp]
    calc c ^ (-(4 / 3) : ℝ) * Real.log c ≤ c ^ (-(4 / 3) : ℝ) * c :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc0.le _)
      _ = cp := h2

theorem scale_half {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    (K * c ^ (2 / 3 : ℝ)) ^ (-(1 / 2) : ℝ) = K ^ (-(1 / 2) : ℝ) * c ^ (-(1 / 3) : ℝ) := by
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le]
  norm_num

/-- Generic pointwise rate: every term of the raw bound is `O(c ^ (-1/3))`. -/
private theorem window_signed_rate_gen {N : ℕ} {ν0 c d lo hi τ0 rs C8 Cj G M3 Cm : ℝ}
    {A W : ℂ → ℂ} {σ wC : ℝ → ℝ} {Pi : ℕ → ℝ} {g1 : ℝ}
    (hν0 : 0 < ν0) (hc : 1 ≤ c) (hd : |d| ≤ c ^ (-(1 / 3) : ℝ)) (hτ0 : 0 < τ0) (hrs : 0 < rs)
    (hlo : lo ≤ hi) (hC8 : 0 ≤ C8) (hCj : 0 ≤ Cj) (hG : 0 ≤ G) (_hCm : 0 ≤ Cm) (hWc : Continuous W)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hσ' : ContinuousOn (deriv σ) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv σ x)
    (huhi : -(kappaComb * σ hi) = airyZero N)
    (hL : kappaComb * rs / (8 * lam c) ≤ -(kappaComb * σ lo))
    (hσs : (9 / 10 * (ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb) * c ^ (2 / 3 : ℝ) ≤ σ hi)
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * σ x)| < kappaComb * τ0 / (2 * lam c))
    (h8 : ∀ z : ℂ, ‖W z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hint : Integrable (fun u : ℝ => (W (u : ℂ)).re))
    (hvac : |(∫ u : ℝ, (W (u : ℂ)).re) + d - ∑ n ∈ Finset.Icc 2 (2 * N), Pi n| ≤
        C8 * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)))
    (htail : |(∫ s in Ioi (σ hi), kappaComb * (W ((-(kappaComb * s) : ℝ) : ℂ)).re) -
      (1 / (π * Real.sqrt kappaComb) * (σ hi) ^ (-(1 / 2) : ℝ) +
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (σ hi) ^ (-(3 / 2) : ℝ) +
        ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi n)| ≤ C8 * c ^ (-(4 / 3) : ℝ) * Real.log c)
    (hmass : |∑ n ∈ Finset.Icc 2 N, Pi n| ≤ Cm * c ^ (-(1 / 3) : ℝ))
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))))
    (hAb : ∀ z ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A z‖ ≤ M3)
    (hid : ∀ x ∈ Icc lo hi, A (((-(kappaComb * σ x) : ℝ) : ℂ)) = (wC x : ℂ))
    (hjet : ∀ z ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
      ‖A z - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * z / (kappaComb : ℂ))‖ ≤
        Cj * (lam c ^ 2 * (1 + ‖z‖ ^ 2) + c⁻¹))
    (hg1 : |g1| ≤ G) (hN : 2 ≤ N) :
    |∫ x in lo..hi, wC x * (W ((-(kappaComb * σ x) : ℝ) : ℂ)).re * (kappaComb * deriv σ x)| ≤
      (M3 * (1 + Cm + C8 * (kTip ^ (-(2 / 3) : ℝ) + 2) + C8 +
          (1 / (π * Real.sqrt kappaComb) *
              (((9 / 10 * (ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(1 / 2) : ℝ)) +
            |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
              (((9 / 10 * (ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(3 / 2) : ℝ))) +
          2 * C8 * ((kappaComb * rs / (8 * kTip ^ (-(2 / 3) : ℝ))) ^ (-(1 / 2) : ℝ))) +
        C8 * (4 * (G / kappaComb + Cj * kappaComb * τ0 / 2) *
            Real.sqrt (kTip ^ (-(2 / 3) : ℝ) * (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2)) +
          4 * (2 * Cj * (kTip ^ (-(2 / 3) : ℝ)) ^ 2 + 2 * Cj))) * c ^ (-(1 / 3) : ℝ) := by
  classical
  have hc0 : 0 < c := by linarith only [hc]
  obtain ⟨hcp0, hcp1, h23, h43, hinv, h73, hlog⟩ := cp_facts hc
  set cp := c ^ (-(1 / 3) : ℝ) with hcpdef
  have hk := kappaComb_pos
  have hl0 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  set l0 := kTip ^ (-(2 / 3) : ℝ) with hl0def
  have hlamdef : lam c = l0 * cp ^ 2 := by
    rw [← h23]; exact Real.mul_rpow kTip_pos.le hc0.le
  have hlam : 0 < lam c := UpperE8.lam_pos' hc0
  set R' := kappaComb * τ0 / (2 * lam c) with hR'def
  have hR' : 0 < R' := by positivity
  have hlogc : Real.log c ≤ c := (Real.log_le_sub_one_of_pos hc0).trans (by linarith only)
  have hcl : c⁻¹ * Real.log c ≤ 1 := by
    calc c⁻¹ * Real.log c ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hlogc (inv_nonneg.mpr hc0.le)
      _ = 1 := inv_mul_cancel₀ hc0.ne'
  have hcl0 : 0 ≤ c⁻¹ * Real.log c :=
    mul_nonneg (inv_nonneg.mpr hc0.le) (Real.log_nonneg hc)
  have hLpos : 0 < -(kappaComb * σ lo) := lt_of_lt_of_le (by positivity) hL
  have hraw := window_signed_raw_gen (N := N) (c := c) (d := d) (lo := lo) (hi := hi) (R' := R')
    (C8 := C8) (Cj := Cj) (G := G) (M3 := M3) (Sm := Cm * cp)
    (E2 := C8 * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)))
    (E7 := C8 * c ^ (-(4 / 3) : ℝ) * Real.log c) (A := A) (W := W) (σ := σ) (wC := wC) (Pi := Pi)
    (g1 := g1) hlam hlo hC8 hCj hG hR' hWc hσ hσ' hσ0 huhi hLpos hch h8 hint hvac htail hmass
    hA hAb hid hjet hg1 (inv_nonneg.mpr hc0.le) hN
  refine hraw.trans ?_
  have hM3 : 0 ≤ M3 := (norm_nonneg _).trans (hAb 0 (mem_ball_self hR'))
  have hdcp : |d| ≤ cp := hd
  have hE2 : C8 * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)) ≤ C8 * (l0 + 2) * cp := by
    have h1 : lam c ≤ l0 := by
      rw [hlamdef]
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ hcp0.le hcp1 (n := 2)) hl0.le
      linarith only [this]
    have h2 : |d| * (lam c + c⁻¹ * Real.log c) ≤ cp * (l0 + 1) :=
      mul_le_mul hdcp (by linarith only [h1, hcl]) (add_nonneg hlam.le hcl0) hcp0.le
    have h3 : c ^ (-(7 / 3) : ℝ) ≤ cp := by
      rw [h73]
      calc cp ^ 7 ≤ cp ^ 1 := pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num)
        _ = cp := pow_one cp
    have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC8
    nlinarith only [this]
  have hE7 : C8 * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ C8 * cp := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog hC8
  set s0 := 9 / 10 * (ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb with hs0def
  have hs0 : 0 < s0 := by positivity
  have hm1 : (σ hi) ^ (-(1 / 2) : ℝ) ≤ s0 ^ (-(1 / 2) : ℝ) * cp := by
    rw [← scale_half hs0 hc0]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hσs (by norm_num)
  have hm2 : (σ hi) ^ (-(3 / 2) : ℝ) ≤ s0 ^ (-(3 / 2) : ℝ) * cp := by
    have e : (s0 * c ^ (2 / 3 : ℝ)) ^ (-(3 / 2) : ℝ) = s0 ^ (-(3 / 2) : ℝ) * cp ^ 3 := by
      rw [Real.mul_rpow hs0.le (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le, ← hinv]
      rw [show (2 / 3 : ℝ) * (-(3 / 2)) = -1 by norm_num, Real.rpow_neg_one]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hσs (show -(3 / 2) ≤ (0 : ℝ) by norm_num)
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs0.le _))
    calc cp ^ 3 ≤ cp ^ 1 := pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num)
      _ = cp := pow_one cp
  have hLm : (-(kappaComb * σ lo)) ^ (-(1 / 2) : ℝ) ≤
      (kappaComb * rs / (8 * l0)) ^ (-(1 / 2) : ℝ) * cp := by
    have e : kappaComb * rs / (8 * lam c) = (kappaComb * rs / (8 * l0)) * c ^ (2 / 3 : ℝ) := by
      rw [hlamdef, ← h23, Real.rpow_neg hc0.le]
      field_simp
    rw [← scale_half (by positivity) hc0, ← e]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hL (by norm_num)
  have hvar1 : (lam c * G / kappaComb + Cj * lam c ^ 2 * R') * (4 * (1 + R') ^ (1 / 2 : ℝ)) ≤
      4 * (G / kappaComb + Cj * kappaComb * τ0 / 2) * Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2)) * cp := by
    have hlR : lam c * R' = kappaComb * τ0 / 2 := by
      rw [hR'def]; field_simp
    have hfac : lam c * G / kappaComb + Cj * lam c ^ 2 * R' =
        lam c * (G / kappaComb + Cj * kappaComb * τ0 / 2) := by
      have : Cj * lam c ^ 2 * R' = Cj * lam c * (lam c * R') := by ring
      rw [this, hlR]; ring
    have hsq : lam c * Real.sqrt (1 + R') ≤ Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2)) * cp := by
      have h1 : lam c * Real.sqrt (1 + R') = Real.sqrt (lam c ^ 2 * (1 + R')) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
      have h2 : Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2)) * cp =
          Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2) * cp ^ 2) := by
        rw [Real.sqrt_mul (show 0 ≤ l0 * (l0 + kappaComb * τ0 / 2) by positivity) (cp ^ 2),
          Real.sqrt_sq hcp0.le]
      rw [h1, h2]
      refine Real.sqrt_le_sqrt ?_
      have : lam c ^ 2 * (1 + R') = lam c ^ 2 + lam c * (kappaComb * τ0 / 2) := by
        rw [← hlR]; ring
      rw [this, hlamdef]
      have hq : cp ^ 4 ≤ cp ^ 2 := pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num)
      nlinarith only [hq, hl0, hk, hτ0, mul_pos hk hτ0, mul_nonneg (sq_nonneg l0) (sub_nonneg.mpr hq)]
    rw [hfac, ← Real.sqrt_eq_rpow]
    have ha0 : 0 ≤ G / kappaComb + Cj * kappaComb * τ0 / 2 := by positivity
    calc lam c * (G / kappaComb + Cj * kappaComb * τ0 / 2) * (4 * Real.sqrt (1 + R'))
        = 4 * (G / kappaComb + Cj * kappaComb * τ0 / 2) * (lam c * Real.sqrt (1 + R')) := by ring
      _ ≤ 4 * (G / kappaComb + Cj * kappaComb * τ0 / 2) *
          (Real.sqrt (l0 * (l0 + kappaComb * τ0 / 2)) * cp) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have hvar2 : 4 * (2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹) ≤ 4 * (2 * Cj * l0 ^ 2 + 2 * Cj) * cp := by
    have h1 : lam c ^ 2 ≤ l0 ^ 2 * cp := by
      rw [hlamdef]
      have : cp ^ 4 ≤ cp := (pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num : 1 ≤ 4)).trans_eq (pow_one cp)
      nlinarith only [this, sq_nonneg l0]
    have h2 : c⁻¹ ≤ cp := by
      rw [hinv]
      exact (pow_le_pow_of_le_one hcp0.le hcp1 (by norm_num : 1 ≤ 3)).trans_eq (pow_one cp)
    nlinarith only [h1, h2, hCj]
  have hB : |d| + Cm * cp + C8 * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)) +
      C8 * c ^ (-(4 / 3) : ℝ) * Real.log c +
      (1 / (π * Real.sqrt kappaComb) * (σ hi) ^ (-(1 / 2) : ℝ) +
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (σ hi) ^ (-(3 / 2) : ℝ)) +
      2 * C8 * (-(kappaComb * σ lo)) ^ (-(1 / 2) : ℝ) ≤
      (1 + Cm + C8 * (l0 + 2) + C8 +
          (1 / (π * Real.sqrt kappaComb) * (s0 ^ (-(1 / 2) : ℝ)) +
            |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (s0 ^ (-(3 / 2) : ℝ))) +
          2 * C8 * ((kappaComb * rs / (8 * l0)) ^ (-(1 / 2) : ℝ))) * cp := by
    have c1 : 1 / (π * Real.sqrt kappaComb) * (σ hi) ^ (-(1 / 2) : ℝ) ≤
        1 / (π * Real.sqrt kappaComb) * (s0 ^ (-(1 / 2) : ℝ) * cp) :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    have c2 : |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (σ hi) ^ (-(3 / 2) : ℝ) ≤
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) * (s0 ^ (-(3 / 2) : ℝ) * cp) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    have c3 := mul_le_mul_of_nonneg_left hLm (by positivity : (0 : ℝ) ≤ 2 * C8)
    nlinarith only [hdcp, hE2, hE7, c1, c2, c3]
  have hfin := add_le_add (mul_le_mul_of_nonneg_left hB hM3)
    (mul_le_mul_of_nonneg_left (add_le_add hvar1 hvar2) hC8)
  refine hfin.trans (le_of_eq ?_)
  ring

/-- The pointwise rate over `(D, T)`: every term of the raw bound is `O(c ^ (-1/3))`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_signed_rateOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (P : UpperParams) {c d lo hi τ0 rs C8 Cj G M3 Cm : ℝ} {A : ℂ → ℂ} {g1 : ℝ}
    (hc : 1 ≤ c) (hd : |d| ≤ c ^ (-(1 / 3) : ℝ)) (hτ0 : 0 < τ0) (hrs : 0 < rs) (hlo : lo ≤ hi)
    (hC8 : 0 ≤ C8) (hCj : 0 ≤ Cj) (hG : 0 ≤ G) (hCm : 0 ≤ Cm)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)
    (huhi : -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) =
      airyZero (Nsplit P.toCutoffParams c))
    (hL : kappaComb * rs / (8 * lam c) ≤ -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo))
    (hσs : (9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb) * c ^ (2 / 3 : ℝ) ≤
      UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi)
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)| <
      kappaComb * τ0 / (2 * lam c))
    (h8 : ∀ z : ℂ, ‖WtipOf D P c d z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hint : Integrable (fun u : ℝ => (WtipOf D P c d (u : ℂ)).re))
    (hvac : |(∫ u : ℝ, (WtipOf D P c d (u : ℂ)).re) + d -
      ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0Of D P c n| ≤
        C8 * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)))
    (htail : |(∫ s in Ioi (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi),
        kappaComb * (WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
      (1 / (π * Real.sqrt kappaComb) * (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) ^ (-(1 / 2) : ℝ) +
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
          (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi) ^ (-(3 / 2) : ℝ) +
        ∑ n ∈ Finset.Icc (Nsplit P.toCutoffParams c + 1) (2 * Nsplit P.toCutoffParams c), Pi0Of D P c n)| ≤
        C8 * c ^ (-(4 / 3) : ℝ) * Real.log c)
    (hmass : |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), Pi0Of D P c n| ≤ Cm * c ^ (-(1 / 3) : ℝ))
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))))
    (hAb : ∀ z ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A z‖ ≤ M3)
    (hid : ∀ x ∈ Icc lo hi, A (((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)) =
      (windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x : ℂ))
    (hjet : ∀ z ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
      ‖A z - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * z / (kappaComb : ℂ))‖ ≤
        Cj * (lam c ^ 2 * (1 + ‖z‖ ^ 2) + c⁻¹))
    (hg1 : |g1| ≤ G) (hN : 2 ≤ Nsplit P.toCutoffParams c) :
    |∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
        (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)| ≤
      (M3 * (1 + Cm + C8 * (kTip ^ (-(2 / 3) : ℝ) + 2) + C8 +
          (1 / (π * Real.sqrt kappaComb) *
              (((9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(1 / 2) : ℝ)) +
            |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
              (((9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(3 / 2) : ℝ))) +
          2 * C8 * ((kappaComb * rs / (8 * kTip ^ (-(2 / 3) : ℝ))) ^ (-(1 / 2) : ℝ))) +
        C8 * (4 * (G / kappaComb + Cj * kappaComb * τ0 / 2) *
            Real.sqrt (kTip ^ (-(2 / 3) : ℝ) * (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2)) +
          4 * (2 * Cj * (kTip ^ (-(2 / 3) : ℝ)) ^ 2 + 2 * Cj))) * c ^ (-(1 / 3) : ℝ) :=
  window_signed_rate_gen P.ν0_pos hc hd hτ0 hrs hlo hC8 hCj hG hCm
    (UpperE7.continuous_WtipOf D P c d) hσ hσ' hσ0 huhi hL hσs hch h8 hint hvac htail hmass
    hA hAb hid hjet hg1 hN

/-- The pointwise rate: every term of the raw bound is `O(c ^ (-1/3))`. -/
theorem window_signed_rate (P : UpperParams) {c d lo hi τ0 rs C8 Cj G M3 Cm : ℝ} {A : ℂ → ℂ} {g1 : ℝ}
    (hc : 1 ≤ c) (hd : |d| ≤ c ^ (-(1 / 3) : ℝ)) (hτ0 : 0 < τ0) (hrs : 0 < rs) (hlo : lo ≤ hi)
    (hC8 : 0 ≤ C8) (hCj : 0 ≤ Cj) (hG : 0 ≤ G) (hCm : 0 ≤ Cm)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P.toCutoffParams c)
      (deriv (sigmaHat P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv (sigmaHat P.toCutoffParams c) x)
    (huhi : -(kappaComb * sigmaHat P.toCutoffParams c hi) = airyZero (Nsplit P.toCutoffParams c))
    (hL : kappaComb * rs / (8 * lam c) ≤ -(kappaComb * sigmaHat P.toCutoffParams c lo))
    (hσs : (9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb) * c ^ (2 / 3 : ℝ) ≤
      sigmaHat P.toCutoffParams c hi)
    (hch : ∀ x ∈ Icc lo hi, |-(kappaComb * sigmaHat P.toCutoffParams c x)| <
      kappaComb * τ0 / (2 * lam c))
    (h8 : ∀ z : ℂ, ‖Wtip P c d z‖ ≤ C8 * (1 + ‖z‖) ^ (-(3 / 2) : ℝ) * airyEnv z)
    (hint : Integrable (fun u : ℝ => (Wtip P c d (u : ℂ)).re))
    (hvac : |(∫ u : ℝ, (Wtip P c d (u : ℂ)).re) + d -
      ∑ n ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c), Pi0 P c n| ≤
        C8 * (|d| * (lam c + c⁻¹ * Real.log c) + c ^ (-(7 / 3) : ℝ)))
    (htail : |(∫ s in Ioi (sigmaHat P.toCutoffParams c hi),
        kappaComb * (Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)).re) -
      (1 / (π * Real.sqrt kappaComb) * (sigmaHat P.toCutoffParams c hi) ^ (-(1 / 2) : ℝ) +
        |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
          (sigmaHat P.toCutoffParams c hi) ^ (-(3 / 2) : ℝ) +
        ∑ n ∈ Finset.Icc (Nsplit P.toCutoffParams c + 1) (2 * Nsplit P.toCutoffParams c), Pi0 P c n)| ≤
        C8 * c ^ (-(4 / 3) : ℝ) * Real.log c)
    (hmass : |∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), Pi0 P c n| ≤ Cm * c ^ (-(1 / 3) : ℝ))
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))))
    (hAb : ∀ z ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A z‖ ≤ M3)
    (hid : ∀ x ∈ Icc lo hi, A (((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)) =
      (windowCombWeight P.toCutoffParams c x : ℂ))
    (hjet : ∀ z ∈ ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
      ‖A z - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * z / (kappaComb : ℂ))‖ ≤
        Cj * (lam c ^ 2 * (1 + ‖z‖ ^ 2) + c⁻¹))
    (hg1 : |g1| ≤ G) (hN : 2 ≤ Nsplit P.toCutoffParams c) :
    |∫ x in lo..hi, windowCombWeight P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)| ≤
      (M3 * (1 + Cm + C8 * (kTip ^ (-(2 / 3) : ℝ) + 2) + C8 +
          (1 / (π * Real.sqrt kappaComb) *
              (((9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(1 / 2) : ℝ)) +
            |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
              (((9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(3 / 2) : ℝ))) +
          2 * C8 * ((kappaComb * rs / (8 * kTip ^ (-(2 / 3) : ℝ))) ^ (-(1 / 2) : ℝ))) +
        C8 * (4 * (G / kappaComb + Cj * kappaComb * τ0 / 2) *
            Real.sqrt (kTip ^ (-(2 / 3) : ℝ) * (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2)) +
          4 * (2 * Cj * (kTip ^ (-(2 / 3) : ℝ)) ^ 2 + 2 * Cj))) * c ^ (-(1 / 3) : ℝ) :=
  window_signed_rate_gen P.ν0_pos hc hd hτ0 hrs hlo hC8 hCj hG hCm
    (UpperE7.continuous_Wtip P c d) hσ hσ' hσ0 huhi hL hσs hch h8 hint hvac htail hmass
    hA hAb hid hjet hg1 hN

/-- Generic split-point lower bound: `-(κ s) = a_N` implies `s ≥ s₀ c^(2/3)`. -/
private theorem sigma_split_lower_gen (P : CutoffParams) {c s : ℝ} (hc : 0 < c) (hN : 2 ≤ Nsplit P c)
    (hNlo : P.ν0 * c / 2 ≤ (Nsplit P c : ℝ))
    (huhi : -(kappaComb * s) = airyZero (Nsplit P c)) :
    (9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb) * c ^ (2 / 3 : ℝ) ≤ s := by
  have hk := kappaComb_pos
  have hg := UpperE8.g_ge hN
  have h1 : airyZero 1 < 0 := airyZero_neg 1
  have hν := P.ν0_pos
  have h2 : (P.ν0 / 2) ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) ≤ (Nsplit P c : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hc.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [hNlo]) (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ hk]
  nlinarith only [hg, h1, h2, huhi]

/-- The split point sits at `σ̂^{(D)} ≥ s₀ c^(2/3)` over `D : OuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem sigma_split_lowerOf (D : OuterTipDatum) (P : CutoffParams) {c hi : ℝ} (hc : 0 < c)
    (hN : 2 ≤ Nsplit P c) (hNlo : P.ν0 * c / 2 ≤ (Nsplit P c : ℝ))
    (huhi : -(kappaComb * UpperE1.sigmaHatOf D P c hi) = airyZero (Nsplit P c)) :
    (9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb) * c ^ (2 / 3 : ℝ) ≤
      UpperE1.sigmaHatOf D P c hi :=
  sigma_split_lower_gen P hc hN hNlo huhi

/-- The split point sits at `σ̂ ≥ s₀ c^(2/3)`. -/
theorem sigma_split_lower (P : CutoffParams) {c hi : ℝ} (hc : 0 < c) (hN : 2 ≤ Nsplit P c)
    (hNlo : P.ν0 * c / 2 ≤ (Nsplit P c : ℝ))
    (huhi : -(kappaComb * sigmaHat P c hi) = airyZero (Nsplit P c)) :
    (9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb) * c ^ (2 / 3 : ℝ) ≤ sigmaHat P c hi :=
  sigma_split_lower_gen P hc hN hNlo huhi

/-- Smallness of the charge: `D log c ≤ c` gives `|d| ≤ c^(-1/3)`. -/
theorem d_small {c D d : ℝ} (hc : 1 ≤ c) (hD : D * Real.log c ≤ c)
    (hd : |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c) : |d| ≤ c ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith only [hc]
  have h2 : c ^ (-(4 / 3) : ℝ) * c = c ^ (-(1 / 3) : ℝ) := by
    have := Real.rpow_add hc0 (-(4 / 3) : ℝ) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  refine hd.trans ?_
  calc D * c ^ (-(4 / 3) : ℝ) * Real.log c = c ^ (-(4 / 3) : ℝ) * (D * Real.log c) := by ring
    _ ≤ c ^ (-(4 / 3) : ℝ) * c := mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hc0.le _)
    _ = _ := h2

open Filter Topology UpperA5WindowChart UpperA5HatChart in
/-- **The signed window integral over `(D, T)` is `O(c ^ (-1/3))`** (`cts:upper-vac`,
`ctu:upper-transfer`): the comb weight is frozen at `u = 0` (`E10Of` jet), the frozen mass is read
off `E8Of` (ii), (v) and the mass bound, and the variation against the `E8Of` (i) weighted mass. -/
theorem window_signed_bound_ofOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (h8 : E8Of D) (h10 : E10Of D.toOuterTipDatum T) :
    UniformEstBuf fun rs _ C P c d =>
      |∫ x in (xiStar - rs)..(UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
            (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
            (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)| ≤
        C * c ^ (-(1 / 3) : ℝ) := by
  obtain ⟨r8, hr8, h8⟩ := h8
  obtain ⟨τ0, hτ0, ra, hra, ha⟩ := h10
  obtain ⟨rm, hrm, hm⟩ := UpperA5WindowMass.window_samples_mass_boundOf D
  obtain ⟨rg, hrg, _, hgeo⟩ := window_chart_boundsOf D.toOuterTipDatum
  refine ⟨min r8 (min rm (min ra rg)), lt_min hr8 (lt_min hrm (lt_min hra hrg)), ?_⟩
  intro rs hrs hrgm
  obtain ⟨R8, hR8, h8⟩ := h8 rs hrs (hrgm.trans (min_le_left _ _))
  obtain ⟨Rm, hRm, hm⟩ := hm rs hrs (hrgm.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Ra, hRa, ha⟩ := ha rs hrs
    (hrgm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrsrg : rs ≤ rg :=
    hrgm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let R : ParamRange :=
    ⟨min (min R8.ν0max Rm.ν0max) (min Ra.ν0max (kTip / 10)),
      fun ν => max (max (R8.Kmin ν) (Rm.Kmin ν)) (Ra.Kmin ν),
      max (max R8.CIlin Rm.CIlin) Ra.CIlin, max (max R8.n0min Rm.n0min) Ra.n0min⟩
  refine ⟨R, lt_min (lt_min hR8 hRm) (lt_min hRa (by have := kTip_pos; positivity)), ?_⟩
  intro P0 hP0
  have hok8 : R8.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_left _ _)),
      ((le_max_left _ _).trans (le_max_left _ _)).trans hP0.2⟩
  have hokm : Rm.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_right _ _)),
      ((le_max_right _ _).trans (le_max_left _ _)).trans hP0.2⟩
  have hoka : Ra.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_right _ _).trans (min_le_left _ _)), (le_max_right _ _).trans hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, hC, h8⟩ := h8 P0 hok8
  obtain ⟨Cm, hCm, hm⟩ := hm P0 hokm
  obtain ⟨M, hM, ha⟩ := ha P0 hoka
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCm0 : 0 ≤ Cm := zero_le_one.trans hCm
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  refine ⟨1, le_rfl, ?_⟩
  intro P hP hPR
  have hp8 : R8.ok P := ⟨hP ▸ hok8,
    (add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _))).trans hPR.2.1,
    ((le_max_left _ _).trans (le_max_left _ _)).trans hPR.2.2⟩
  have hpm : Rm.ok P := ⟨hP ▸ hokm,
    (add_le_add le_rfl ((le_max_right _ _).trans (le_max_left _ _))).trans hPR.2.1,
    ((le_max_right _ _).trans (le_max_left _ _)).trans hPR.2.2⟩
  have hpa : Ra.ok P := ⟨hP ▸ hoka, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1,
    (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨C', _, h8⟩ := h8 P hP hp8
  let Q : ℝ := (M * (1 + Cm + C * (kTip ^ (-(2 / 3) : ℝ) + 2) + C +
          (1 / (π * Real.sqrt kappaComb) *
              (((9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(1 / 2) : ℝ)) +
            |airyZero 1| / (3 * π * kappaComb ^ (3 / 2 : ℝ)) *
              (((9 / 10 * (P.ν0 / 2) ^ (2 / 3 : ℝ) / kappaComb)) ^ (-(3 / 2) : ℝ))) +
          2 * C * ((kappaComb * rs / (8 * kTip ^ (-(2 / 3) : ℝ))) ^ (-(1 / 2) : ℝ))) +
        C * (4 * ((|g1GeoZero| + M) / kappaComb + M * kappaComb * τ0 / 2) *
            Real.sqrt (kTip ^ (-(2 / 3) : ℝ) * (kTip ^ (-(2 / 3) : ℝ) + kappaComb * τ0 / 2)) +
          4 * (2 * M * (kTip ^ (-(2 / 3) : ℝ)) ^ 2 + 2 * M)))
  refine ⟨|Q|, abs_nonneg _, fun Dv hD => ?_⟩
  obtain ⟨c8, h8ev⟩ := h8 Dv hD
  obtain ⟨cm, hmev⟩ := hm P hP hpm Dv hD
  obtain ⟨ca, haev⟩ := ha P hP hpa Dv hD
  have hlogD := Real.isLittleO_log_id_atTop.def (inv_pos.mpr hD)
  have hmax : ∀ᶠ c : ℝ in atTop, ∀ d : ℝ, |d| ≤ Dv * c ^ (-(4 / 3) : ℝ) * Real.log c →
      |∫ x in (xiStar - rs)..(UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c),
          windowCombWeightOf D.toOuterTipDatum T P.toCutoffParams c x *
            (WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
            (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)| ≤
        |Q| * c ^ (-(1 / 3) : ℝ) := by
    subst hP
    filter_upwards [eventually_ge_atTop c8, eventually_ge_atTop cm, eventually_ge_atTop ca,
      eventually_ge_atTop (1 : ℝ), hgeo rs hrs hrsrg P.toCutoffParams hν,
      eventually_ge_atTop ((16 * P.toCutoffParams.Kδ) ^ 2 + 1), hlogD] with c hc8 hcm hca hc1 hG hδ4 hlg d hd
    have hc : 0 < c := by linarith only [hc1]
    have hDl : Dv * Real.log c ≤ c := by
      have h1 : Real.log c ≤ Dv⁻¹ * c := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hc1), abs_of_pos hc] using hlg
      have h2 := mul_le_mul_of_nonneg_left h1 hD.le
      rwa [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at h2
    have hds := d_small hc1 hDl hd
    obtain ⟨henv, hvac, hsign, -, -, -, htail⟩ := h8ev c hc8 d hd
    obtain ⟨hRad, hchart, A, g1, hA, hAb, hident, hg, hjet⟩ := haev c hca d hd
    obtain ⟨hlo, hhi, hN, ⟨hNlo, hNhi⟩, hS, hL, hLlo, huhi, hderiv, hcont, hχ⟩ := hG
    have hδ := UpperE1.delta_lt_quarter P.toCutoffParams hδ4
    have hlam := UpperE8.lam_pos' hc
    have hg1 : |g1| ≤ |g1GeoZero| + M := by
      have h1 := (abs_sub_abs_le_abs_sub g1 g1GeoZero).trans hg
      have h2 : M * delta P.toCutoffParams c ≤ M := by
        nlinarith only [hM0, hδ]
      linarith only [h1, h2]
    have hsum0 : 0 ≤ ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), Pi0Of D P c n :=
      Finset.sum_nonneg fun n hn => hsign n (Finset.mem_Icc.mp hn).1
    have hq := window_signed_rateOf D T P (c := c) (d := d) (lo := xiStar - rs)
      (hi := UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c) (τ0 := τ0) (rs := rs)
      (C8 := C) (Cj := M) (G := |g1GeoZero| + M) (M3 := M) (Cm := Cm) (A := A) (g1 := g1)
      hc1 hds hτ0 hrs (by linarith only [hlo, hrs, hhi, xiStar_pos]) hC0 hM0 (by positivity) hCm0
      (fun x hx => (hderiv x hx).1) hcont
      (fun x hx => (by positivity : (0 : ℝ) < 1 / (4 * lam c)).le.trans (hderiv x hx).2)
      huhi hLlo (sigma_split_lowerOf D.toOuterTipDatum P.toCutoffParams hc hN hNlo huhi)
      (fun x hx => by rw [abs_neg]; exact hchart x hx.1 hx.2)
      henv hvac.1 hvac.2 htail.2 (by rw [abs_of_nonneg hsum0]; exact hmev c hcm d hd)
      hA hAb (fun x hx => hident x hx.1 hx.2) hjet hg1 hN
    exact hq.trans (mul_le_mul_of_nonneg_right (le_abs_self Q) (Real.rpow_nonneg hc.le _))
  exact Filter.eventually_atTop.mp hmax

open Filter Topology UpperA5WindowChart in
/-- **The signed window integral is `O(c ^ (-1/3))`** (Virasoro specialization, re-derived from
`window_signed_bound_ofOf`). -/
theorem window_signed_bound_of (h8 : E8) (h10 : E10) :
    UniformEstBuf fun rs _ C P c d =>
      |∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
          windowCombWeight P.toCutoffParams c x *
            (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
            (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)| ≤ C * c ^ (-(1 / 3) : ℝ) := by
  obtain ⟨r0, hr0, hOf⟩ :=
    window_signed_bound_ofOf virasoroUpperDatum virasoroTipThermalDatum
      (e8Of_of_virasoro h8) (e10Of_of_virasoro h10)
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
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dv hDv => ?_⟩
  obtain ⟨c0, hc0⟩ := hD Dv hDv
  obtain ⟨rxs, hrxs, cg, -, hgap⟩ := UpperE1.xsplit_ge P₀ hν
  refine ⟨max (max c0 cv) (max cg 1), fun c hc d hd => ?_⟩
  have hc0' : c0 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcv' : cv ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcg' : cg ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hsig := hc0 c hc0' d hd
  obtain ⟨-, -, hW, -, -, -⟩ := hvir c hcv'
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hhi_gt : xiStar - rs ≤ xsplit P.toCutoffParams c := by
    have := hPP ▸ hgap c hcg'; linarith only [this, hrxs, hrs]
  have hσ_eq : ∀ y : ℝ, xiStar - ρ < y →
      UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c y = sigmaHat P.toCutoffParams c y :=
    fun y hy => by unfold UpperE1.sigmaHatOf sigmaHat; rw [(hwin P.toCutoffParams c y hy).1]
  dsimp only [virasoroUpperDatum_toOuterTipDatum] at hsig
  rw [hxsp] at hsig
  have hint : (∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x *
          (WtipOf virasoroUpperDatum P c d
            ((-(kappaComb * UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
          (kappaComb * deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c) x)) =
      ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c x *
          (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          (kappaComb * deriv (sigmaHat P.toCutoffParams c) x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hhi_gt] at hx
    have hxρ : xiStar - ρ < x := by linarith only [hx.1, hrsρ, hρ]
    obtain ⟨hτ, hF⟩ := hwin P.toCutoffParams c x hxρ
    have hw : windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x =
        windowCombWeight P.toCutoffParams c x := by
      unfold windowCombWeightOf windowCombWeight GgeoOf Ggeo; rw [hF]; rfl
    have hσx : UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x :=
      hσ_eq x hxρ
    have hdx : deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c) x =
        deriv (sigmaHat P.toCutoffParams c) x :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioi_mem_nhds hxρ) fun y hy => hσ_eq y hy)
    rw [hw, hσx, hdx, hW P hPP d]
  rwa [hint] at hsig

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSigned.window_signed_bound_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_signed_bound_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSigned.window_signed_bound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_signed_bound_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSigned
