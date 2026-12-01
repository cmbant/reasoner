module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad

/-! The signed Airy-window integral `S = ∫ A W J` against the geometric weight (raw bound).

The weight is frozen at `u = 0` using the E10 jet; the frozen part is the mass `∫_{a_N}^{L} W`, which is
read off E8 (ii) and E8 (v); the variation is bounded by the E8 (i) weighted mass. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Metric
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSigned

open UpperDesign UpperA5WindowCombQuad UpperA5WindowMoments FormalResearch.Special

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

/-- The raw bound on the signed window integral. -/
theorem window_signed_raw (P : UpperParams) {c d lo hi R' C8 Cj G M3 Sm E2 E7 : ℝ}
    {A : ℂ → ℂ} {g1 : ℝ} (hlam : 0 < lam c) (hlo : lo ≤ hi) (hC8 : 0 ≤ C8) (hCj : 0 ≤ Cj)
    (hG : 0 ≤ G) (hR' : 0 < R') (hhi : hi = xsplit P.toCutoffParams c)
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
        4 * (2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹)) := by
  classical
  have hk := kappaComb_pos
  set P0 := P.toCutoffParams with hP0
  set σ := sigmaHat P0 c with hσdef
  set N := Nsplit P0 c with hNdef
  let f : ℝ → ℝ := fun u => (Wtip P c d (u : ℂ)).re
  have hfc : Continuous f :=
    Complex.continuous_re.comp (UpperE7.continuous_Wtip P c d |>.comp Complex.continuous_ofReal)
  have hfb : ∀ u, |f u| ≤ C8 * (1 + |u|) ^ (-(3 / 2) : ℝ) := wtip_re_abs_le hC8 h8
  let wC := windowCombWeight P0 c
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
    show windowCombWeight P0 c x = (A (((-(kappaComb * σ x) : ℝ) : ℂ))).re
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
    have hsum : ∑ n ∈ Finset.Icc 2 (2 * N), Pi0 P c n =
        ∑ n ∈ Finset.Icc 2 N, Pi0 P c n + ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi0 P c n := by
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
    have hre : wC x = (A (z : ℂ)).re := by
      show windowCombWeight P0 c x = _
      rw [hz, hid x hx, Complex.ofReal_re]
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
    have hwi' := window_wtip_weighted_bound P (c := c) (d := d) (C := C8)
      (a := lam c * G / kappaComb + Cj * lam c ^ 2 * R') (b := 2 * Cj * lam c ^ 2 + 2 * Cj * c⁻¹)
      (R := R') (lo := lo) (hi := hi) (w := fun x => |wC x - K0|) hlo hC8 ha hb hR'.le h8 hσ hσ' hσ0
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
end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSigned
