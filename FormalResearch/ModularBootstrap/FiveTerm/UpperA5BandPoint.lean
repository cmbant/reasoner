module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandMean
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3VRep

/-!
# C14: pointwise reduction of the comb band to its undetuned density
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandPoint

open UpperDesign UpperA5Slit UpperA5Density UpperA5Detuning UpperA5BandMean UpperE3 OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership

/-- The normalized physical band integrand in the (x) coordinate. -/
noncomputable def bandPhysicalDensity (P : UpperParams) (c d x : ℝ) : ℝ :=
  uProf P c d x * Vker c (c * x ^ 2 / 3) * (2 * c * x / 3) / FcVir c

private theorem band_bracket_error {U A S q cosφ L C Cbuf E : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 3) (hA : 0 ≤ A) (hS : 0 < S) (hS₁ : S ≤ 2)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hcos₀ : -1 ≤ cosφ) (hcos₁ : cosφ ≤ 1)
    (hL : 0 ≤ L) (hbuf : 0 ≤ Cbuf) (hE : |E| ≤ C * L) :
    |(U * S * (1 + (q * A / U) / S + Cbuf * (q * A / U) * L - cosφ + E)) -
      (S * (1 - cosφ) + q)| ≤ 4 * |U - 1| + |A - 1| + 2 * (Cbuf * A + 3 * C) * L := by
  have hkey :
      U * S * (1 + (q * A / U) / S + Cbuf * (q * A / U) * L - cosφ + E) -
        (S * (1 - cosφ) + q) =
      (U - 1) * (S * (1 - cosφ)) + q * (A - 1) + (Cbuf * S * q * A * L + U * S * E) := by
    field_simp
    ring
  have hcos : 0 ≤ 1 - cosφ := sub_nonneg.mpr hcos₁
  have hS_cos : S * (1 - cosφ) ≤ 4 := by
    have h := mul_le_mul hS₁ (show 1 - cosφ ≤ 2 by linarith only [hcos₀]) hcos (by norm_num)
    norm_num at h
    exact h
  have hfirst : |(U - 1) * (S * (1 - cosφ))| ≤ 4 * |U - 1| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hS.le hcos), mul_comm 4]
    exact mul_le_mul_of_nonneg_left hS_cos (abs_nonneg _)
  have hsecond : |q * (A - 1)| ≤ |A - 1| := by
    rw [abs_mul, abs_of_nonneg hq, ← one_mul |A - 1|]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq₁ (abs_nonneg (A - 1))
  have hthird : |Cbuf * S * q * A * L + U * S * E| ≤ 2 * (Cbuf * A + 3 * C) * L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ Cbuf * S * q * A * L), abs_mul, abs_of_nonneg (mul_nonneg hU.le hS.le)]
    have hSq : S * q ≤ 2 := by
      calc S * q ≤ 2 * 1 := mul_le_mul hS₁ hq₁ hq (by norm_num)
        _ = 2 := by ring
    have hUS : U * S ≤ 6 := by
      calc U * S ≤ 3 * 2 := mul_le_mul hU₁ hS₁ hS.le (by norm_num)
        _ = 6 := by ring
    have hh₁ := mul_le_mul_of_nonneg_left hSq (show 0 ≤ Cbuf * A * L by positivity)
    have hh₂ := mul_le_mul hUS hE (abs_nonneg E) (show (0 : ℝ) ≤ 6 by norm_num)
    linarith only [hh₁, hh₂]
  rw [hkey]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hfirst hsecond) hthird)

private theorem c14_cardy_ratio {c x : ℝ} (hc : 48 + 4 / xiStar ≤ c) (hx : xiStar < x) :
    ∃ r : ℝ, |r| ≤ ((96 + 60 / xiStar) / Qfun xiStar) / c ∧
      Vker c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x)) =
        Qfun x / √(2 * π * (c * Lfun x)) * (1 + r) := by
  have hξ := xiStar_pos
  have hcp : 0 < c := (by positivity : 0 < 48 + 4 / xiStar).trans_le hc
  have hQ : 0 < Qfun xiStar := by
    have := xiStar_pos
    unfold Qfun
    exact pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))) 2
  have hQx : Qfun xiStar ≤ Qfun x := by
    unfold Qfun
    have hmon : Real.exp (-(4 * π * x)) ≤ Real.exp (-(4 * π * xiStar)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.le (by positivity)))
    apply pow_le_pow_left₀ _ (sub_le_sub_left hmon 1)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨r, hr, h⟩ := V_rep xiStar_pos hx.le hc
  have hQxp := hQ.trans_le hQx
  refine ⟨r / Qfun x, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hQxp]
    calc |r| / Qfun x ≤ ((96 + 60 / xiStar) / c) / Qfun x := div_le_div_of_nonneg_right hr hQxp.le
      _ ≤ ((96 + 60 / xiStar) / c) / Qfun xiStar :=
        div_le_div_of_nonneg_left (by positivity) hQ hQx
      _ = _ := by ring
  · rw [h]
    field_simp [hQxp.ne']

/-- After the Cardy normalization, E6 differs from the undetuned mean minus
its cosine by an integrable error of order (c'^{-4/3}log c'). -/
theorem c14_band_pointwise {r : ℝ} (hr : 0 < r) (P : UpperParams) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c d x : ℝ, Real.exp 1 ≤ c → 48 + 4 / xiStar ≤ c →
      0 < delta P.toCutoffParams c → delta P.toCutoffParams c < 1 →
      xiStar + r ≤ x → epsTip c x ≤ 1 →
      |uProf P c d x * Real.exp (c * Lfun x) /
        (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) -
          (1 + coshm1II P c x - Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2))| ≤ C * c⁻¹ * Real.log c →
      |bandPhysicalDensity P c d x -
          slitBandScale c * (slitMeanDensity c x - slitOscDensity c x *
            Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2))| ≤
        K * slitBandScale c * slitBandDensity (yOfX x) * (c⁻¹ * Real.log c) := by
  obtain ⟨y₀, hy₀, hybound⟩ := UpperE8.yOfX_lower hr
  let M : ℝ := 4 + (y₀ ^ 2)⁻¹
  let A₀ : ℝ := 8 + M
  let A₁ : ℝ := 2 * (P.Cbuf * (1 + M) + 3 * C)
  let V₀ : ℝ := (96 + 60 / xiStar) / Qfun xiStar
  have hM : 0 ≤ M := by unfold M; positivity
  have hbuf : 0 ≤ P.Cbuf := zero_le_one.trans P.one_le_Cbuf
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hA₁ : 0 ≤ A₁ := by unfold A₁; positivity
  have hQ : 0 < Qfun xiStar := by
    have := xiStar_pos
    unfold Qfun
    exact pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))) 2
  have hV₀ : 0 ≤ V₀ := by unfold V₀; have := xiStar_pos; positivity
  refine ⟨A₀ * P.Kδ + A₁ + V₀ * (5 + A₀ + A₁), by have := P.Kδ_pos; positivity,
    fun c d x hc hcV hδ₀ hδ₁ hx hε hE => ?_⟩
  let δ := delta P.toCutoffParams c
  let y := yOfX x
  let U := ‖mEps δ (Complex.I * (y : ℂ))‖
  let A := ‖mEps δ (starRingEnd ℂ (wPt y))‖
  let S := 1 + epsTip c x
  let q := qSlit y
  let φ := Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2)
  let L := c⁻¹ * Real.log c
  let E := uProf P c d x * Real.exp (c * Lfun x) / (combAmp δ x * S) - (1 + coshm1II P c x - φ)
  let w := U * S * (1 + coshm1II P c x - φ + E)
  have hcp := (Real.exp_pos (1 : ℝ)).trans_le hc
  have hlog : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hcp).mpr hc
  have hL : 0 ≤ L := by unfold L; positivity
  have hL₁ : L ≤ 1 := by
    unfold L
    rw [← div_eq_inv_mul, div_le_one hcp]
    linarith only [Real.log_le_sub_one_of_pos hcp]
  have hδ : δ = P.Kδ * L := by unfold δ delta L; rw [Real.rpow_neg_one]; ring
  have hxt := (lt_add_of_pos_right xiStar hr).trans_le hx
  have hy : y ∈ Ioo (0 : ℝ) 1 := UpperE1.yOfX_mem hxt
  have hgap : 0 < 1 - y ^ 2 := by
    nlinarith only [mul_lt_mul_of_pos_left hy.2 hy.1, hy.2]
  have hW := Wslit_pos' hy
  have hU : 1 ≤ U := one_le_norm_mEps_slit hy.1 hy.2 hδ₀ hδ₁
  have hUpos := zero_lt_one.trans_le hU
  have hUs : |U - 1| ≤ 2 * δ := by
    refine (norm_mEps_slit_near_one hy hδ₀ hδ₁).trans ?_
    have : y ^ 2 ≤ 1 := by linarith only [hgap]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * δ)
  have hU₁ : U ≤ 3 := by linarith only [le_abs_self (U - 1), hUs, hδ₁]
  have hAs : |A - 1| ≤ M * δ := norm_mEps_arc_near_one hy₀ (hybound x hx) hδ₀ hδ₁
  have hA₁' : A ≤ 1 + M := by
    linarith only [le_abs_self (A - 1), hAs, mul_le_mul_of_nonneg_left hδ₁.le hM]
  have hS : 0 < S := by
    unfold S
    rw [← slitTipFactor_eq_epsTip]
    unfold slitTipFactor
    have hdipole : 0 ≤ 1 / y ^ 2 - y ^ 2 := by
      refine sub_nonneg.mpr ((le_div_iff₀ (pow_pos hy.1 2)).mpr ?_)
      have hp : y ^ 2 ≤ 1 := by linarith only [hgap]
      simpa only [one_mul] using mul_le_mul hp hp (sq_nonneg y) zero_le_one
    have := betaTip_pos
    positivity
  have hS₁ : S ≤ 2 := by unfold S; linarith only [hε]
  obtain ⟨hq', hq₁, -⟩ := qSlit_bounds hy.1 hy.2
  have hq := (sq_nonneg _).trans hq'
  have hcos₀ : -1 ≤ φ := Real.neg_one_le_cos _
  have hcos₁ : φ ≤ 1 := Real.cos_le_one _
  have hwidth := slit_modulus_product (δ := δ) hy
  have hcG : ‖fDelta Gout δ (Complex.I * (y : ℂ))‖ = (1 - y ^ 2) / Wslit y * U := by
    field_simp [hW.ne']
    nlinarith only [hwidth]
  have hR : Rdel δ x = q * A / U := rfl
  have hclose : |w - (S * (1 - φ) + q)| ≤ A₀ * δ + A₁ * L := by
    have h := band_bracket_error hUpos hU₁ (show 0 ≤ A from norm_nonneg (mEps δ (starRingEnd ℂ (wPt y)))) hS hS₁ hq hq₁ hcos₀ hcos₁ hL hbuf
      (show |E| ≤ C * L by
        rw [show C * L = (C * c⁻¹) * Real.log c by unfold L; ring]
        exact hE)
    have hw' : w = U * S * (1 + (q * A / U) / S + P.Cbuf * (q * A / U) * L - φ + E) := by
      unfold w coshm1II L
      rw [hR, Real.rpow_neg_one]
      unfold S
      ring
    rw [hw']
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA₁' hbuf) (show 0 ≤ 2 * L by positivity)
    unfold A₀ A₁
    linarith only [h, hUs, hAs, hterm]
  have hw : |w| ≤ 5 + A₀ + A₁ := by
    have hmain : |S * (1 - φ) + q| ≤ 5 := by
      have hφ := sub_nonneg.mpr hcos₁
      rw [abs_of_nonneg (add_nonneg (mul_nonneg hS.le hφ) hq)]
      have h := mul_le_mul hS₁ (show 1 - φ ≤ 2 by linarith only [hcos₀]) hφ (by norm_num)
      linarith only [h, hq₁]
    have h := abs_add_le (w - (S * (1 - φ) + q)) (S * (1 - φ) + q)
    rw [sub_add_cancel] at h
    have h₀ := mul_le_mul_of_nonneg_left hδ₁.le hA₀
    have h₁ := mul_le_mul_of_nonneg_left hL₁ hA₁
    linarith only [hmain, h, hclose, h₀, h₁]
  obtain ⟨v, hv, hV⟩ := c14_cardy_ratio hcV hxt
  have hvL : |v| ≤ V₀ * L := by
    refine hv.trans ?_
    calc V₀ / c = (V₀ * c⁻¹) * 1 := by ring
      _ ≤ (V₀ * c⁻¹) * Real.log c := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = V₀ * L := by unfold L; ring
  have hshape : 0 ≤ slitBandDensity y := by
    unfold slitBandDensity slitJacobian
    exact mul_nonneg (div_nonneg hgap.le (sq_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hgap.le) (Real.sqrt_nonneg _))
        (by have := hy.1; positivity))
  have hamp : combAmp δ x = 2 / y ^ 3 * ((1 - y ^ 2) / Wslit y * U) := by
    unfold combAmp
    rw [TXi_eq hxt, hcG, rpow_neg_three_half_eq_inv_sqrt_cube (pow_pos hy.1 2),
      Real.sqrt_sq hy.1.le]
    ring
  have hAmpPos : 0 < combAmp δ x := by rw [hamp]; have := hy.1; positivity
  have hu : uProf P c d x * Real.exp (c * Lfun x) =
      (combAmp δ x * S) * (1 + coshm1II P c x - φ + E) := by
    unfold E
    field_simp [(mul_pos hAmpPos hS).ne']
    ring
  have hrep : bandPhysicalDensity P c d x = slitBandScale c * slitBandDensity y * ((1 + v) * w) := by
    have hphys : uProf P c d x * Vker c (c * x ^ 2 / 3) =
        (uProf P c d x * Real.exp (c * Lfun x)) *
          (Vker c (c * x ^ 2 / 3) * Real.exp (-(c * Lfun x))) := by
      calc
        _ = (uProf P c d x * Vker c (c * x ^ 2 / 3)) *
            (Real.exp (c * Lfun x) * Real.exp (-(c * Lfun x))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = _ := by ring
    unfold bandPhysicalDensity
    rw [hphys, hu, hV, hamp]
    have hd := bandAmplitude_cardy hcp hxt
    change 2 / y ^ 3 * Qfun x / √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcVir c =
      slitBandScale c * (Wslit y / y ^ 2 * slitJacobian y) at hd
    calc
      _ = (2 / y ^ 3 * Qfun x / √(2 * π * (c * Lfun x)) * (2 * c * x / 3) / FcVir c) *
          ((1 - y ^ 2) / Wslit y) * ((1 + v) * w) := by unfold w; ring
      _ = _ := by rw [hd]; unfold slitBandDensity; field_simp [hW.ne']
  have hbase : slitBandScale c * (slitMeanDensity c x - slitOscDensity c x * φ) =
      slitBandScale c * slitBandDensity y * (S * (1 - φ) + q) := by
    unfold slitMeanDensity slitOscDensity y q S
    ring
  change |bandPhysicalDensity P c d x - slitBandScale c * (slitMeanDensity c x - slitOscDensity c x * φ)| ≤ _
  have hscale : 0 ≤ slitBandScale c := by
    unfold slitBandScale
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hcp.le _) cStar_pos.le) alphaC_pos.le
  rw [hrep, hbase, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hscale hshape)]
  have herr : |(1 + v) * w - (S * (1 - φ) + q)| ≤
      (A₀ * P.Kδ + A₁ + V₀ * (5 + A₀ + A₁)) * L := by
    rw [show (1 + v) * w - (S * (1 - φ) + q) = (w - (S * (1 - φ) + q)) + v * w by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hvw := mul_le_mul hvL hw (abs_nonneg _) (mul_nonneg hV₀ hL)
    rw [hδ] at hclose
    linarith only [hclose, hvw]
  calc
    _ ≤ (slitBandScale c * slitBandDensity y) *
        ((A₀ * P.Kδ + A₁ + V₀ * (5 + A₀ + A₁)) * L) :=
      mul_le_mul_of_nonneg_left herr (mul_nonneg hscale hshape)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandPoint.c14_band_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_band_pointwise

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandPoint
