module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuAmplitude
public import FormalResearch.ModularBootstrap.FiveTerm.OuterBridge
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroCoupling
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS4bPhi
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Ext

/-!
# The real-edge identity for the fixed smooth amplitude `ampFix` (`cts:coupling`)

C11 (2), `cts:regI-vdC`, line 966. On the real edge `b = v + i/2` (`v = vOf y`, `y ∈ (0,1)`) one has, exactly,
`ζ_D(b) = e^{-iψ}` (`ψ = 2 arctan y`) and

`ampFix(b) · b^{1/2} · (1 - ζ_D(b))^{-1/2} = 4(1-y²)/(1+y²)² · (x F'/y²)^{1/2} / W_slit(y) · e^{-iθ_out(y)}`

with `x = xOf y`, `F' = 2y/(1+y²)`.  The modulus and the phase are one identity, because `ampFix` is
`(1+ζ²)(1-ζ)^{1/2} ζ^{-3} / G_outer(ζ)` on the edge (`R4cStrip` cancels against the logarithm `logGhatRefl`,
and `e^{-(3/2) φ_{ξ_*}} = ζ_D^{-3}` since `-T_{ξ_*} = ζ_D²`), and `gout_coupling`, `gout_polar` evaluate `G_outer(ζ)`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-! ### 1. `-T_{ξ_*} = ζ_D²` and `e^{-(3/2) φ_{ξ_*}} = ζ_D^{-3}` -/

/-- `-T_{ξ_*}(b) = ζ_D(b)²` on the strip. -/
lemma neg_Tcx_xiStar_eq {b : ℂ} (hb : b ∈ imStrip) : -(Tcx xiStar b) = zetaD b ^ 2 := by
  obtain ⟨hden, _⟩ := zetaD_w_mem_slitPlane_imStrip hb
  set A : ℂ := (π : ℂ) * (b - (xiStar : ℝ)) / 2 with hA
  set B : ℂ := (π : ℂ) * (b + (xiStar : ℝ)) / 2 with hB
  have hAB : A + B = (π : ℂ) * b := by rw [hA, hB]; ring
  have hBA : A - B = -((π * xiStar : ℝ) : ℂ) := by rw [hA, hB]; push_cast; ring
  have hch : Complex.cosh (A - B) = ((√2 : ℝ) : ℂ) := by
    rw [hBA, Complex.cosh_neg, ← Complex.ofReal_cosh, cosh_pi_xiStar]
  have hc1 : Complex.cosh (A + B) = Complex.cosh A * Complex.cosh B + Complex.sinh A * Complex.sinh B :=
    Complex.cosh_add A B
  have hc2 : Complex.cosh (A - B) = Complex.cosh A * Complex.cosh B - Complex.sinh A * Complex.sinh B :=
    Complex.cosh_sub A B
  rw [hAB] at hc1
  have hprod : Complex.cosh A * Complex.cosh B = ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b)) / 2 := by
    rw [hch] at hc2
    linear_combination (-1 / 2 : ℂ) * hc1 + (-1 / 2 : ℂ) * hc2
  have hsprod : Complex.sinh A * Complex.sinh B = (Complex.cosh ((π : ℂ) * b) - (√2 : ℂ)) / 2 := by
    rw [hch] at hc2
    linear_combination (-1 / 2 : ℂ) * hc1 + (1 / 2 : ℂ) * hc2
  have hcA : Complex.cosh A ≠ 0 := fun h => by
    rw [h, zero_mul] at hprod
    exact hden (by linear_combination (-2 : ℂ) * hprod)
  have hcB : Complex.cosh B ≠ 0 := fun h => by
    rw [h, mul_zero] at hprod
    exact hden (by linear_combination (-2 : ℂ) * hprod)
  unfold Tcx
  rw [← hA, ← hB, Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh,
    div_mul_div_comm, hsprod, hprod, zetaD_sq_eq_imStrip hb]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  field_simp
  ring

/-- `e^{-(3/2) φ_{ξ_*}(b)} = ζ_D(b)^{-3}` when `Re ζ_D(b) > 0`. -/
lemma exp_neg_three_half_phiY_xiStar {b : ℂ} (hb : b ∈ imStrip) (hre : 0 < (zetaD b).re) :
    Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b)) = (zetaD b) ^ (-3 : ℤ) := by
  have hz0 : zetaD b ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hsq0 : zetaD b ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hhalf : Complex.exp (Complex.log (zetaD b ^ 2) * (1 / 2 : ℂ)) = zetaD b := by
    rw [← Complex.cpow_def_of_ne_zero hsq0]
    exact cpow_sq_half_of_re_pos hre
  rw [phiY_eq hb, neg_Tcx_xiStar_eq hb]
  have e : -((3 / 2 : ℂ) * Complex.log (zetaD b ^ 2)) = -((3 : ℕ) : ℂ) * (Complex.log (zetaD b ^ 2) * (1 / 2 : ℂ)) := by
    push_cast; ring
  rw [e, neg_mul, Complex.exp_neg, Complex.exp_nat_mul, hhalf]
  simp [zpow_neg]


/-! ### 2. The logarithm `logGhatRefl` on the edge (re-proved from `OuterS3Ext`, where it is private) -/

/-- `exp (logGhatLower b)` on the edge `b = vOf y + i/2` (copy of the private lemma of `OuterS3Ext`). -/
lemma exp_logGhatLower_edge_eq' {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Complex.exp (logGhatLower ((vOf y : ℂ) + Complex.I / 2)) =
      (1 - starRingEnd ℂ (wPt y)) ^ (-(1 / 2 : ℂ)) *
        ((1 + (starRingEnd ℂ (wPt y)) ^ 2) * Gout (starRingEnd ℂ (wPt y)) /
          R4cStrip ((vOf y : ℂ) + Complex.I / 2)) := by
  set b := (vOf y : ℂ) + Complex.I / 2
  have hb_strip : b ∈ imStrip := by simp [b, imStrip]; norm_num
  have hb_q : b ∈ bandUpper (1 / 4) := by
    change |b.im - 1 / 2| < 1 / 4; simp [b]
  have hzb : zetaD b = starRingEnd ℂ (wPt y) := zetaD_edge_eq_conj_wPt hy
  have hcl_diff : zetaD b ∈ closure halfDisc \ {Complex.I, -Complex.I} := zetaD_edge_mem_closure (vOf y)
  have hne1 : starRingEnd ℂ (wPt y) ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im, Complex.one_im, im_wPt] at him
    have hpos : 0 < 2 * y / (1 + y ^ 2) := div_pos (by linarith [hy.1]) (by positivity)
    linarith
  have hcl_sing : zetaD b ∈ closure halfDisc \ singPts := by
    refine ⟨hcl_diff.1, fun h => ?_⟩
    simp only [singPts, mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h
    · exact hcl_diff.2 (by simp [h])
    · exact hcl_diff.2 (by simp [h])
    · exact hne1 (hzb ▸ h)
  have h1sq_ne : 1 + zetaD b ^ 2 ≠ 0 := one_add_zetaD_sq_ne_zero_imStrip hb_strip
  have h1z_ne : 1 + zetaD b ≠ 0 := one_add_ne_zero' hcl_diff.1
  have hq_ne : qBd (zetaD b) ≠ 0 := qBd_ne_zero hcl_sing
  have hkap_ne : (kap : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr kap_pos.ne'
  have hr1_ne : (1 + 2 * zetaD b - zetaD b ^ 2) / (1 + zetaD b ^ 2) ≠ 0 :=
    Complex.slitPlane_ne_zero (r4c_alg_factor_mem_slitPlane hb_q)
  have hr2_ne : (π : ℂ) * b / Complex.sinh ((π : ℂ) * b) ≠ 0 :=
    Complex.slitPlane_ne_zero (pi_mul_div_sinh_mem_slitPlane hb_strip)
  have h1sub_ne : 1 - starRingEnd ℂ (wPt y) ≠ 0 := sub_ne_zero.mpr hne1.symm
  unfold logGhatLower
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_add]
  rw [Complex.exp_log h1sq_ne, Complex.exp_log hkap_ne]
  have he_1z : Complex.exp (2 * Complex.log (1 + zetaD b)) = (1 + zetaD b) ^ 2 := by
    rw [show (2 : ℂ) * Complex.log (1 + zetaD b) = Complex.log (1 + zetaD b) + Complex.log (1 + zetaD b) by ring,
      Complex.exp_add, Complex.exp_log h1z_ne, sq]
  have he_q : (Complex.exp ((1 / 4 : ℂ) * Complex.log (qBd (zetaD b))))⁻¹ = (qBd (zetaD b)) ^ (-(1 / 4 : ℂ)) := by
    rw [← Complex.exp_neg, Complex.cpow_def_of_ne_zero hq_ne]; congr 1; ring
  have he_r1 : Complex.exp ((1 / 2 : ℂ) * Complex.log ((1 + 2 * zetaD b - zetaD b ^ 2) / (1 + zetaD b ^ 2))) =
      ((1 + 2 * zetaD b - zetaD b ^ 2) / (1 + zetaD b ^ 2)) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hr1_ne]; congr 1; ring
  have he_r2 : Complex.exp ((1 / 2 : ℂ) * Complex.log ((π : ℂ) * b / Complex.sinh ((π : ℂ) * b))) =
      ((π : ℂ) * b / Complex.sinh ((π : ℂ) * b)) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hr2_ne]; congr 1; ring
  rw [he_1z, he_r1, he_r2]
  have hcancel : (1 - starRingEnd ℂ (wPt y)) ^ (-(1 / 2 : ℂ)) * (1 - starRingEnd ℂ (wPt y)) ^ (1 / 2 : ℂ) = 1 := by
    rw [Complex.cpow_def_of_ne_zero h1sub_ne, Complex.cpow_def_of_ne_zero h1sub_ne, ← Complex.exp_add]
    simp
  unfold Gout R4cStrip
  have hR1_ne : ((1 + 2 * zetaD b - zetaD b ^ 2) / (1 + zetaD b ^ 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hr1_ne]; exact Complex.exp_ne_zero _
  have hR2_ne : ((π : ℂ) * b / Complex.sinh ((π : ℂ) * b)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hr2_ne]; exact Complex.exp_ne_zero _
  have hq_exp_ne : Complex.exp ((1 / 4 : ℂ) * Complex.log (qBd (zetaD b))) ≠ 0 := Complex.exp_ne_zero _
  have h1z2_ne : (1 + zetaD b) ^ 2 ≠ 0 := pow_ne_zero 2 h1z_ne
  rw [← hzb] at hcancel ⊢
  rw [← he_q]
  have hprod : (1 - zetaD b) ^ (-(1 / 2 : ℂ)) *
      ((1 + zetaD b ^ 2) * (Complex.exp (hbarA aAmp (sInv (zetaD b))) * (1 - zetaD b) ^ (1 / 2 : ℂ) /
        (1 + zetaD b) ^ 2 * (Complex.exp ((1 / 4 : ℂ) * Complex.log (qBd (zetaD b))))⁻¹) /
        (((1 + 2 * zetaD b - zetaD b ^ 2) / (1 + zetaD b ^ 2)) ^ (1 / 2 : ℂ) *
          ((π : ℂ) * b / Complex.sinh ((π : ℂ) * b)) ^ (1 / 2 : ℂ) / (kap : ℂ))) =
      ((1 - zetaD b) ^ (-(1 / 2 : ℂ)) * (1 - zetaD b) ^ (1 / 2 : ℂ)) *
      (Complex.exp (hbarA aAmp (sInv (zetaD b))) * (1 + zetaD b ^ 2) / (1 + zetaD b) ^ 2 /
        Complex.exp ((1 / 4 : ℂ) * Complex.log (qBd (zetaD b))) /
        ((1 + 2 * zetaD b - zetaD b ^ 2) / (1 + zetaD b ^ 2)) ^ (1 / 2 : ℂ) /
        ((π : ℂ) * b / Complex.sinh ((π : ℂ) * b)) ^ (1 / 2 : ℂ) * (kap : ℂ)) := by
    field_simp
  rw [hprod, hcancel, one_mul]


/-! ### 3. The edge identity -/

lemma cpow_div_ofReal_pos (b : ℂ) {κ : ℝ} (hκ : 0 < κ) (r : ℂ) :
    (b / (κ : ℂ)) ^ r = b ^ r / (κ : ℂ) ^ r := by
  have h0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_cpow
    (by rw [Complex.arg_ofReal_of_nonneg (inv_nonneg.mpr hκ.le), add_zero]
        exact ⟨by linarith [Real.pi_pos, Complex.neg_pi_lt_arg b], Complex.arg_le_pi b⟩),
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hκ.le, div_eq_mul_inv]

lemma norm_ofReal_cpow_half_pos {κ : ℝ} (hκ : 0 < κ) :
    ((κ : ℂ) ^ (1 / 2 : ℂ)) = ((√κ : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hκ.le,
    ← Real.sqrt_eq_rpow]

/-- `ampFix` on the edge, in terms of `G_outer(ζ_D)`: `ampFix(b) = (1+ζ²)(1-ζ)^{1/2} ζ^{-3} / G_outer(ζ)`,
`ζ = ζ_D(b) = conj (wPt y)`. -/
lemma ampFix_edge_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hG : Gout (starRingEnd ℂ (wPt y)) ≠ 0) :
    ampFix ((vOf y : ℂ) + Complex.I / 2) =
      (1 + (starRingEnd ℂ (wPt y)) ^ 2) * (1 - starRingEnd ℂ (wPt y)) ^ (1 / 2 : ℂ) *
        (starRingEnd ℂ (wPt y)) ^ (-3 : ℤ) / Gout (starRingEnd ℂ (wPt y)) := by
  set b : ℂ := (vOf y : ℂ) + Complex.I / 2 with hbdef
  have hb_strip : b ∈ imStrip := by simp [hbdef, imStrip]; norm_num
  have hb_q : b ∈ bandUpper (1 / 4) := by
    change |b.im - 1 / 2| < 1 / 4; simp [hbdef]
  have hzb : zetaD b = starRingEnd ℂ (wPt y) := zetaD_edge_eq_conj_wPt hy
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hre : 0 < (zetaD b).re := by
    rw [hzb, Complex.conj_re, re_wPt]; exact div_pos hy1 hy2
  have h1sq_ne : 1 + zetaD b ^ 2 ≠ 0 := one_add_zetaD_sq_ne_zero_imStrip hb_strip
  have hR : R4cStrip b ≠ 0 := R4cStrip_ne_zero hb_q
  have hne1 : starRingEnd ℂ (wPt y) ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im, Complex.one_im, im_wPt] at him
    have hpos : 0 < 2 * y / (1 + y ^ 2) := div_pos (by linarith [hy.1]) hy2
    linarith
  have h1sub_ne : 1 - starRingEnd ℂ (wPt y) ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hre' : 0 < (starRingEnd ℂ (wPt y)).re := by rwa [hzb] at hre
  have hlg : Complex.exp (logGhatRefl b) =
      (1 - starRingEnd ℂ (wPt y)) ^ (-(1 / 2 : ℂ)) *
        ((1 + (starRingEnd ℂ (wPt y)) ^ 2) * Gout (starRingEnd ℂ (wPt y)) / R4cStrip b) := by
    rw [logGhatRefl_eq_lower (by simp [hbdef])]
    exact exp_logGhatLower_edge_eq' hy
  have hh : (1 - starRingEnd ℂ (wPt y)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1sub_ne]; exact Complex.exp_ne_zero _
  have h1sq' : 1 + (starRingEnd ℂ (wPt y)) ^ 2 ≠ 0 := by rwa [hzb] at h1sq_ne
  have hz0 : starRingEnd ℂ (wPt y) ≠ 0 := by
    intro h; rw [h] at hre'; simp at hre'
  unfold ampFix
  rw [hlg, exp_neg_three_half_phiY_xiStar hb_strip hre, hzb, Complex.cpow_neg]
  field_simp


lemma Wslit_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < Wslit y := by
  have hy0 := hy.1
  have hy1 := hy.2
  have hxOf_pos := xOf_pos hy
  have h1 : 0 < 1 - y ^ 2 := by nlinarith
  have h2 : 0 < 1 + 6 * y ^ 2 + y ^ 4 := by positivity
  have h3 : 0 < 1 - Real.exp (-(4 * π * xOf y)) := by
    rw [sub_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hxOf_pos])
  have h4 : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
    rw [sub_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, xiStar_pos])
  have hsq1 : 0 < √(xOf y / xiStar) := Real.sqrt_pos.mpr (div_pos hxOf_pos xiStar_pos)
  have hsq2 : 0 < ((1 - Real.exp (-(4 * π * xOf y))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2 :=
    sq_pos_of_pos (div_pos h3 h4)
  have hsq3 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr h2
  unfold Wslit
  exact div_pos (mul_pos hsq1 hsq2) (mul_pos h1 hsq3)

/-- **The real-edge identity** (`cts:coupling`, TeX line 966).  For `y ∈ (0,1)` and `b = v_x(y) + i/2`:
`ampFix(b) · b^{1/2} · (1 - ζ_D(b))^{-1/2} = 4(1-y²)/(1+y²)² · (x F'/y²)^{1/2} / W_slit(y) · e^{-iθ_out(y)}`,
`x = xOf y`, `F' = 2y/(1+y²)`.  Class: proved (exact, no approximation). -/
theorem ampFix_edge_identity {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ampFix ((vOf y : ℂ) + Complex.I / 2) * ((vOf y : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
        (1 - zetaD ((vOf y : ℂ) + Complex.I / 2)) ^ (-(1 / 2 : ℂ)) =
      ((4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(xOf y * (2 * y / (1 + y ^ 2))) / (y * Wslit y) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (thetaOut y : ℂ))) := by
  set b : ℂ := (vOf y : ℂ) + Complex.I / 2 with hbdef
  set w : ℂ := wPt y with hw
  set ζ : ℂ := starRingEnd ℂ w with hζ
  have hy0 := hy.1
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hx := xOf_pos hy
  have hW := Wslit_pos hy
  have hκ : 0 < xOf y * (2 * y / (1 + y ^ 2)) := by positivity
  have hzb : zetaD b = ζ := zetaD_edge_eq_conj_wPt hy
  have hzw : ζ * w = 1 := by rw [hζ, mul_comm]; exact wPt_mul_conj y
  have hw0 : w ≠ 0 := fun h => by rw [h, mul_zero] at hzw; exact zero_ne_one hzw
  have hz0 : ζ ≠ 0 := fun h => by rw [h, zero_mul] at hzw; exact zero_ne_one hzw
  have hb0 : b ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [hbdef] at this
  have hne1 : ζ ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp only [hζ, hw, Complex.conj_im, Complex.one_im, im_wPt] at him
    have hpos : 0 < 2 * y / (1 + y ^ 2) := div_pos (by linarith [hy.1]) hy2
    linarith
  have h1sub_ne : 1 - ζ ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hh : (1 - ζ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1sub_ne]; exact Complex.exp_ne_zero _
  have hcancel : (1 - ζ) ^ (1 / 2 : ℂ) * (1 - ζ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀ hh]
  -- G_outer(iy), the coupling and the kernel
  have hpolar := gout_polar hy
  have hcoup : Gout (Complex.I * (y : ℂ)) * Kedge y = Gout ζ * w * ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) :=
    gout_coupling hy
  set c : ℂ := ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set κ : ℝ := xOf y * (2 * y / (1 + y ^ 2)) with hκdef
  set t : ℂ := ((√κ : ℝ) : ℂ) with htdef
  have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hκ).ne'
  have hsqrt : (κ : ℂ) ^ (1 / 2 : ℂ) = t := norm_ofReal_cpow_half_pos hκ
  set s : ℂ := b ^ (1 / 2 : ℂ) with hsdef
  have hs0 : s ≠ 0 := by
    rw [hsdef, Complex.cpow_def_of_ne_zero hb0]; exact Complex.exp_ne_zero _
  have hKed : Kedge y = s / t * (y : ℂ) ^ 3 * w ^ 3 := by
    unfold Kedge
    rw [cpow_div_ofReal_pos b hκ, hsqrt]
  have hy0c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  set E : ℂ := Complex.exp (Complex.I * (thetaOut y : ℂ)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hW0 : (Wslit y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have hG : Gout ζ = (Wslit y : ℂ) * E * (s / t * (y : ℂ) ^ 3 * w ^ 3) / (w * c) := by
    rw [eq_div_iff (mul_ne_zero hw0 hc0), ← hKed, ← hpolar]
    linear_combination -hcoup
  have hG0 : Gout ζ ≠ 0 := by
    rw [hG]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hW0 hE0)
      (mul_ne_zero (mul_ne_zero (div_ne_zero hs0 ht0) (pow_ne_zero 3 hy0c)) (pow_ne_zero 3 hw0)))
      (mul_ne_zero hw0 hc0)
  have hζ3 : ζ ^ (-3 : ℤ) = w ^ 3 := by
    have : ζ = w⁻¹ := eq_inv_of_mul_eq_one_left hzw
    rw [this, zpow_neg, inv_zpow, inv_inv]; norm_cast
  have hkey : (1 + ζ ^ 2) * w = ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by
    have h1 : (1 + ζ ^ 2) * w = w + ζ := by linear_combination ζ * hzw
    have h2 : w + ζ = ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by
      rw [hζ, Complex.add_conj, hw, re_wPt]; push_cast; ring
    rw [h1, h2]
  have hA : ampFix b = (1 + ζ ^ 2) * (1 - ζ) ^ (1 / 2 : ℂ) * ζ ^ (-3 : ℤ) / Gout ζ :=
    ampFix_edge_eq hy hG0
  have hRc : ((4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(xOf y * (2 * y / (1 + y ^ 2))) / (y * Wslit y) : ℝ) : ℂ) =
      4 * (1 - (y : ℂ) ^ 2) / (1 + (y : ℂ) ^ 2) ^ 2 * t / ((y : ℂ) * (Wslit y : ℂ)) := by
    rw [← hκdef]; push_cast; rfl
  have hy2c : (1 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hy2.ne'
  have hc_eq : c = 2 * (y : ℂ) ^ 2 / (1 + (y : ℂ) ^ 2) := by rw [hc]; push_cast; ring
  have hkey' : (1 + ζ ^ 2) * w = 2 * (1 - (y : ℂ) ^ 2) / (1 + (y : ℂ) ^ 2) := by rw [hkey]; push_cast; ring
  rw [hA, hzb, hRc, Complex.exp_neg, ← hE, hζ3]
  have e1 : (1 + ζ ^ 2) * (1 - ζ) ^ (1 / 2 : ℂ) * w ^ 3 / Gout ζ * s * (1 - ζ) ^ (-(1 / 2 : ℂ)) =
      (1 + ζ ^ 2) * ((1 - ζ) ^ (1 / 2 : ℂ) * (1 - ζ) ^ (-(1 / 2 : ℂ))) * w ^ 3 * s / Gout ζ := by ring
  rw [e1, hcancel, mul_one, hG, hc_eq]
  clear_value b w ζ c κ t s E
  field_simp
  have hk2 : (1 + ζ ^ 2) * w * (1 + (y : ℂ) ^ 2) = 2 * (1 - (y : ℂ) ^ 2) := by
    rw [hkey']; field_simp
  linear_combination 2 * hk2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampFix_edge_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampFix_edge_identity

end FormalResearch.ModularBootstrap.FiveTerm
