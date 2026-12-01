module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeReal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeIdentity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandModulus

/-!
# The amplitude at the saddle: modulus and phase (`E3`, `cts:SDV-upper`)

At `b_x = v_x + i/2` (`y = y(x)`, `ζ = e^{-iψ} = conj (wPt y)`), exactly,
`A(b_x) = m_δ(ζ) · R · e^{-iθ_out(y)} · e^{F(b_x)} · (1 + ε_H(k b_x))`, `R = ‖f_*(ζ)‖ ‖b_x‖^{1/2} > 0`,
so that `‖A(b_x)‖ = ‖F_δ(ζ)‖ ‖b_x‖^{1/2} ‖1 + ε_H‖` (for `Re F = 0` on the edge) and the phase of `A(b_x)` is
`arg m_δ(ζ) - θ_out(y) + Im F + arg (1 + ε_H)` (mod `2π`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

/-- The edge chart at the saddle: `y(x) ∈ (0,1)`, `v_{y(x)} = v_x`, `F'(v_x) = 2y/(1+y²)`. -/
lemma edge_data {x : ℝ} (hx : xiStar < x) :
    yOfX x ∈ Ioo (0 : ℝ) 1 ∧ vOf (yOfX x) = edgeV x ∧ edgeF' (edgeV x) = 2 * yOfX x / (1 + yOfX x ^ 2) := by
  obtain ⟨h1, -, h3⟩ := edge_chart_real (edgeV_pos hx)
  rw [edgeF_edgeV hx] at h1 h3
  exact ⟨yOfX_mem hx, h1, h3⟩

lemma bx_eq_bX {x : ℝ} (hx : xiStar < x) : bx x = bX x := by
  unfold bx bX
  rw [(edge_data hx).2.1]

/-- `mEps δ z = (1-z)^{1/2} (1-(1-δ)z)^{-1/2}`. -/
lemma mEps_eq_cpow {δ : ℝ} {z : ℂ} (h1 : 1 - z ≠ 0) (h2 : 1 - ((1 - δ : ℝ) : ℂ) * z ≠ 0) :
    mEps δ z = (1 - z) ^ (1 / 2 : ℂ) * (1 - ((1 - δ : ℝ) : ℂ) * z) ^ (-(1 / 2 : ℂ)) := by
  unfold mEps
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.exp_add]
  congr 1; ring

lemma norm_wPt_eq_one (y : ℝ) : ‖wPt y‖ = 1 := by
  have hsq : ‖wPt y‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_wPt, im_wPt]
    have hden : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  nlinarith [norm_nonneg (wPt y)]

/-- `ζ = conj (wPt y)` lies in `closure halfDisc` off the singular points. -/
lemma conj_wPt_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    starRingEnd ℂ (wPt y) ∈ closure halfDisc \ singPts := by
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hzb := zetaD_edge_eq_conj_wPt hy
  have hz_ne_one : starRingEnd ℂ (wPt y) ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.conj_im, Complex.one_im, im_wPt] at this
    have hpos : 0 < 2 * y / (1 + y ^ 2) := div_pos (by linarith [hy.1]) hy2
    linarith
  have hcl := zetaD_edge_mem_closure (vOf y)
  rw [hzb] at hcl
  refine ⟨hcl.1, fun h => ?_⟩
  simp only [singPts, mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h
  · exact hcl.2 (by simp [h])
  · exact hcl.2 (by simp [h])
  · exact hz_ne_one h

lemma one_sub_conj_wPt_ne {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 1 - starRingEnd ℂ (wPt y) ≠ 0 := by
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, im_wPt, Complex.zero_im] at this
  have hpos : 0 < 2 * y / (1 + y ^ 2) := div_pos (by linarith [hy.1]) hy2
  linarith

lemma one_sub_mul_conj_wPt_ne {δ y : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1) :
    1 - ((1 - δ : ℝ) : ℂ) * starRingEnd ℂ (wPt y) ≠ 0 := by
  intro h
  have h1 : ‖((1 - δ : ℝ) : ℂ) * starRingEnd ℂ (wPt y)‖ = |1 - δ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, norm_wPt_eq_one, mul_one]
  have h2 : ((1 - δ : ℝ) : ℂ) * starRingEnd ℂ (wPt y) = 1 := (sub_eq_zero.mp h).symm
  rw [h2, norm_one, abs_of_pos (by linarith)] at h1
  linarith

lemma gout_conj_wPt_ne {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : Gout (starRingEnd ℂ (wPt y)) ≠ 0 := fun h => by
  have := fStar_ne_zero gout_outerDatum_g1Out (conj_wPt_mem hy)
  unfold fStar at this
  rw [h, div_zero] at this
  exact this rfl

/-- The norm of the edge bracket `ampFix(b) b^{1/2} (1-ζ)^{-1/2}` is `‖f_*(ζ)‖ ‖b‖^{1/2}`. -/
lemma bracket_norm {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖ampFix ((vOf y : ℂ) + Complex.I / 2) * ((vOf y : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
        (1 - starRingEnd ℂ (wPt y)) ^ (-(1 / 2 : ℂ))‖ =
      ‖fStar Gout (starRingEnd ℂ (wPt y))‖ * ‖(vOf y : ℂ) + Complex.I / 2‖ ^ (1 / 2 : ℝ) := by
  have hG0 := gout_conj_wPt_ne hy
  have hn : 0 < ‖1 - starRingEnd ℂ (wPt y)‖ := norm_pos_iff.mpr (one_sub_conj_wPt_ne hy)
  have hζ : ‖starRingEnd ℂ (wPt y)‖ = 1 := by rw [Complex.norm_conj, norm_wPt_eq_one]
  rw [ampFix_edge_eq hy hG0, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_zpow, hζ, one_zpow,
    norm_cpow_half, norm_cpow_half, norm_cpow_neg_half]
  unfold fStar
  rw [norm_div]
  have h : ‖1 - starRingEnd ℂ (wPt y)‖ ^ (1 / 2 : ℝ) * ‖1 - starRingEnd ℂ (wPt y)‖ ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hn]; norm_num
  have hGn : 0 < ‖Gout (starRingEnd ℂ (wPt y))‖ := norm_pos_iff.mpr hG0
  generalize ‖1 - starRingEnd ℂ (wPt y)‖ ^ (1 / 2 : ℝ) = p at h ⊢
  generalize ‖1 - starRingEnd ℂ (wPt y)‖ ^ (-(1 / 2) : ℝ) = q at h ⊢
  generalize ‖1 + starRingEnd ℂ (wPt y) ^ 2‖ = a
  generalize ‖(vOf y : ℂ) + Complex.I / 2‖ ^ (1 / 2 : ℝ) = bb
  generalize ‖Gout (starRingEnd ℂ (wPt y))‖ = g at hGn ⊢
  field_simp
  linear_combination (a * bb) * h

/-- **The amplitude at the saddle**: `A(b) = m_δ(ζ) · [ampFix(b) b^{1/2} (1-ζ)^{-1/2}] · e^{F(b)} (1 + ε_H(k b))`,
`b = v_y + i/2`, `ζ = conj (wPt y)`. -/
lemma Aamp_edge_eq {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Aamp δ F k ((vOf y : ℂ) + Complex.I / 2) =
      mEps δ (starRingEnd ℂ (wPt y)) *
        (ampFix ((vOf y : ℂ) + Complex.I / 2) * ((vOf y : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
          (1 - starRingEnd ℂ (wPt y)) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (F ((vOf y : ℂ) + Complex.I / 2)) *
        (1 + hankelEps ((k : ℂ) * ((vOf y : ℂ) + Complex.I / 2))) := by
  have h1 := one_sub_conj_wPt_ne hy
  have h2 := one_sub_mul_conj_wPt_ne hδ0 hδ1 (y := y)
  have hn : (1 - starRingEnd ℂ (wPt y)) ^ (1 / 2 : ℂ) * (1 - starRingEnd ℂ (wPt y)) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    rw [Complex.cpow_def_of_ne_zero h1]; exact Complex.exp_ne_zero _
  unfold Aamp gSlit smoothAmp
  rw [zetaD_edge_eq_conj_wPt hy, mEps_eq_cpow h1 h2]
  linear_combination (-((1 - ((1 - δ : ℝ) : ℂ) * starRingEnd ℂ (wPt y)) ^ (-(1 / 2 : ℂ)) *
    ampFix ((vOf y : ℂ) + Complex.I / 2) * Complex.exp (F ((vOf y : ℂ) + Complex.I / 2)) *
    ((vOf y : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * ((vOf y : ℂ) + Complex.I / 2))))) * hn

/-! ### Phase bookkeeping with unit vectors -/

lemma exp_arg_exp (w : ℂ) : Complex.exp ((Complex.arg (Complex.exp w) : ℝ) * Complex.I) =
    Complex.exp ((w.im : ℝ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp w)
  rw [Complex.norm_exp] at h
  have h2 : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  have hne : ((Real.exp w.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  apply mul_left_cancel₀ hne
  rw [← h2]
  exact_mod_cast h

lemma exp_arg_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Complex.exp ((Complex.arg (a * b) : ℝ) * Complex.I) =
      Complex.exp ((Complex.arg a : ℝ) * Complex.I) * Complex.exp ((Complex.arg b : ℝ) * Complex.I) := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (a * b)
  have h2 := Complex.norm_mul_exp_arg_mul_I a
  have h3 := Complex.norm_mul_exp_arg_mul_I b
  have hn : ((‖a * b‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr (mul_ne_zero ha hb)).ne'
  apply mul_left_cancel₀ hn
  rw [h1, norm_mul, Complex.ofReal_mul]
  calc a * b = (↑‖a‖ * Complex.exp (↑(Complex.arg a) * Complex.I)) * (↑‖b‖ * Complex.exp (↑(Complex.arg b) * Complex.I)) := by
        rw [h2, h3]
    _ = _ := by ring

lemma exp_arg_real_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Complex.exp ((Complex.arg ((r : ℂ) * z) : ℝ) * Complex.I) = Complex.exp ((Complex.arg z : ℝ) * Complex.I) := by
  rw [Complex.arg_real_mul z hr]

lemma arg_eq_arctan_of_re_pos' {z : ℂ} (hz : 0 < z.re) : z.arg = Real.arctan (z.im / z.re) := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have harg_lt : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hsin := Complex.sin_arg z
  have hcos := Complex.cos_arg hz_ne
  have htan : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
    have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    field_simp [hnorm]
  rw [← htan, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]

/-- The phase of the regulariser on the imaginary axis: `arg m_δ(iy) = ½(arctan((1-δ)y) - arctan y)`. -/
lemma exp_arg_mEps_iy (δ y : ℝ) (hδ : δ < 1) :
    Complex.exp ((Complex.arg (mEps δ (Complex.I * (y : ℂ))) : ℝ) * Complex.I) =
      Complex.exp (((1 / 2 : ℝ) * (Real.arctan ((1 - δ) * y) - Real.arctan y) : ℝ) * Complex.I) := by
  unfold mEps
  rw [exp_arg_exp]
  have h1 : (1 - Complex.I * (y : ℂ)).re = 1 := by simp
  have h2 : (1 - Complex.I * (y : ℂ)).im = -y := by simp
  have h3 : (1 - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ))).re = 1 := by simp
  have h4 : (1 - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ))).im = -((1 - δ) * y) := by simp
  have a1 : (1 - Complex.I * (y : ℂ)).arg = -Real.arctan y := by
    rw [arg_eq_arctan_of_re_pos' (by rw [h1]; norm_num), h1, h2, div_one, Real.arctan_neg]
  have a2 : (1 - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ))).arg = -Real.arctan ((1 - δ) * y) := by
    rw [arg_eq_arctan_of_re_pos' (by rw [h3]; norm_num), h3, h4, div_one, Real.arctan_neg]
  have key : ((1 / 2 : ℂ) * (Complex.log (1 - Complex.I * (y : ℂ)) -
      Complex.log (1 - ((1 - δ : ℝ) : ℂ) * (Complex.I * (y : ℂ))))).im =
      (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * y) - Real.arctan y) := by
    rw [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.log_im, Complex.log_im, a1, a2]
    simp
    ring
  rw [key]

/-- **The phase of the amplitude at the saddle** (mod `2π`): with `y = y(x)`,
`arg A(b_x) ≡ -θ_out(y) + ½(arctan((1-δ)y) - arctan y) + Δφ_δ(x) + Im F(b_x) + arg(1 + ε_H(k b_x))`. -/
lemma exp_arg_Aamp {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hk : 1 ≤ k) {x : ℝ}
    (hx : xiStar < x) :
    Complex.exp ((Complex.arg (Aamp δ F k (bX x)) : ℝ) * Complex.I) =
      Complex.exp (((-thetaOut (yOfX x) + (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x)) +
        DphiPh δ x + (F (bX x)).im + Complex.arg (1 + hankelEps ((k : ℂ) * bX x)) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨hy, hv, -⟩ := edge_data hx
  set y := yOfX x with hydef
  have hb : bX x = (vOf y : ℂ) + Complex.I / 2 := by simp [bX, hv]
  rw [hb, Aamp_edge_eq hδ0 hδ1 hy]
  have hid := ampFix_edge_identity hy
  rw [zetaD_edge_eq_conj_wPt hy] at hid
  rw [hid]
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hW := Wslit_pos hy
  have hxo := xOf_pos hy
  have hR : 0 < 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(xOf y * (2 * y / (1 + y ^ 2))) / (y * Wslit y) := by
    have : 0 < xOf y * (2 * y / (1 + y ^ 2)) := by have := hy.1; positivity
    have := Real.sqrt_pos.mpr this
    have := hy.1
    positivity
  have hεn : ‖hankelEps ((k : ℂ) * ((vOf y : ℂ) + Complex.I / 2))‖ < 1 := by
    have hk0 : 0 < k := by linarith
    have := (norm_hankelEps_edge_le hk0 (vOf y)).1
    have h2 : 1 / (2 * k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hO : 1 + hankelEps ((k : ℂ) * ((vOf y : ℂ) + Complex.I / 2)) ≠ 0 := by
    intro h
    have : hankelEps ((k : ℂ) * ((vOf y : ℂ) + Complex.I / 2)) = -1 := by linear_combination h
    rw [this] at hεn; simp at hεn
  have hm : mEps δ (starRingEnd ℂ (wPt y)) ≠ 0 := Complex.exp_ne_zero _
  have hmi : mEps δ (Complex.I * (y : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hBr : ((4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(xOf y * (2 * y / (1 + y ^ 2))) / (y * Wslit y) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (thetaOut y : ℂ))) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hR.ne') (Complex.exp_ne_zero _)
  have hE := Complex.exp_ne_zero (F ((vOf y : ℂ) + Complex.I / 2))
  rw [exp_arg_mul (mul_ne_zero (mul_ne_zero hm hBr) hE) hO, exp_arg_mul (mul_ne_zero hm hBr) hE, exp_arg_mul hm hBr,
    exp_arg_real_mul hR, exp_arg_exp, exp_arg_exp]
  have hm' : mEps δ (starRingEnd ℂ (wPt y)) =
      (mEps δ (starRingEnd ℂ (wPt y)) / mEps δ (Complex.I * (y : ℂ))) * mEps δ (Complex.I * (y : ℂ)) := by
    field_simp
  rw [hm', exp_arg_mul (div_ne_zero hm hmi) hmi, exp_arg_mEps_iy δ y hδ1]
  unfold DphiPh
  rw [← hydef]
  have hth : (-(Complex.I * (thetaOut y : ℂ))).im = -thetaOut y := by simp
  rw [hth, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
