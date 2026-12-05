module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZK1Slit
public import FormalResearch.ModularBootstrap.Spin.SpinZTipJet
public import FormalResearch.ModularBootstrap.Spin.SpinZTipPoisson
public import FormalResearch.ModularBootstrap.Spin.SpinZTipSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZTipMM

/-!
# SPIN-Z Part L (L6): the circle bound of Lemma L.3a for an abstract multiplier symbol

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a (`spinnotes:L3a`),
proof from "the shifted multiplied slice after subtraction" to "On the circle `|b - b_t| = r`".

The circle bound of `SpinZL6Circle` (for the `P_4` symbol) only uses the multiplier symbol through
nine facts about the subtracted rows `G_k = exp(-a Δ h) F^{(M,k)}`: holomorphy on `Ω_{b_t}`,
evenness, real symmetry, linear growth, boundary limits on the slit and strip edge, the `eq:K14`
edge bound, the `eq:K15` slit bound, and the tip inversion bound.  `BoxRows` packages exactly these
(`Sym` is the predicate on the boundary majorants `Em`, `Eh`, `Tm` that the symbol's `eq:K14`,
`eq:K15` consume), and this module proves, once, the chain

* `rowG_bound_gen` (`isl:eq-F29a` for the rows, `Bs^m Be^{1-m} ≤ max`),
* `circle_bound_gen` (inversion, `exponent_bound` = `eq:L29a` + `eq:L30`),
* `circle_hyps_gen`, `tip_average_gen`, `tip_average_scaled_gen` (`eq:L-tip-average`,
  `eq:L-scaled-tip` in norm form via `tip_mm_zetaB`, `tip_mm_scaled_zetaB`),

for any `BoxRows` instance.  `SpinZL6Circle` instantiates it for `P_4` (and re-derives its
`rowG_bound`, `circle_bound`, `circle_hyps`, `tip_average_p4`, `tip_average_scaled_p4`);
`SpinZL6CircleBox` instantiates it for the polynomial box family `P_{K,0}` of `SpinZK2`.
The symbol-independent exponent estimate (`exponent_bound`), the tip row `tipRow` and the constants
`circleSigma`, `circleD3`, `circleD2` live here.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: symbol-independent facts -/

lemma norm_exp_neg_mul (a Δ : ℝ) (h : ℂ) :
    ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * h))‖ = Real.exp (-(a * Δ * h.re)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

/-- Inverse strip-edge chart: `s(u) = sinh(π u) / √(A + cosh²(π u))`, `A = sinh²(π b_t)`. -/
noncomputable def edgeS (bt u : ℝ) : ℝ :=
  Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2)

lemma edgeS_edgeU {bt s : ℝ} (hbt : 0 < bt) (hs : s ∈ Ioo (0 : ℝ) 1) :
    edgeS bt (edgeU (aOfBt bt) s) = s := by
  have hA_pos : 0 < aOfBt bt := aOfBt_pos hbt
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsh : Real.sinh (π * edgeU (aOfBt bt) s) = s * Real.sqrt ((1 + aOfBt bt) / (1 - s ^ 2)) :=
    sinh_edgeU hA_pos.le hs.1 hs.2
  have hsh2 : Real.sinh (π * edgeU (aOfBt bt) s) ^ 2 = s ^ 2 * ((1 + aOfBt bt) / (1 - s ^ 2)) := by
    rw [hsh, mul_pow, Real.sq_sqrt (by positivity)]
  have hden : aOfBt bt + Real.cosh (π * edgeU (aOfBt bt) s) ^ 2 = (1 + aOfBt bt) / (1 - s ^ 2) := by
    rw [Real.cosh_sq, hsh2]; field_simp [h1ms2.ne']; ring
  unfold edgeS
  rw [hsh, hden]
  exact mul_div_cancel_right₀ s (Real.sqrt_pos.mpr (by positivity)).ne'

lemma mem_U_slit {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    -Complex.I * (v : ℂ) ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
  refine ⟨by simp, ?_⟩
  rintro (h | h)
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith

lemma mem_U_edge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    -Complex.I / (s : ℂ) ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
  refine ⟨show 0 ≤ (-Complex.I / (s : ℂ)).re by rw [Complex.div_ofReal_re]; simp, ?_⟩
  rintro (h | h)
  · have := congrArg Complex.im h
    rw [Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have : s = 1 := by field_simp [hs0.ne'] at this; linarith
    linarith
  · have := congrArg Complex.im h
    rw [Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have hneg : (-1 : ℝ) / s < 0 := div_neg_of_neg_of_pos (by norm_num) hs0
    linarith


lemma btOf_pos_of_sub_pos {κ Δ : ℝ} (hκ : 0 < κ - 2 * Δ) : 0 < btOf κ Δ := by
  unfold btOf
  rw [max_eq_right hκ.le]
  exact Real.sqrt_pos.mpr (by linarith)


lemma slitW0_div_eq_slitWeight {x : ℝ} (hx : 0 < x) :
    slitW0 x / (1 + x) ^ 8 = slitWeight 8 x := by
  unfold slitW0 slitWeight
  rw [abs_of_pos hx, div_div]
  congr 1
  rw [show (1 : ℝ) + 8 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring


lemma measurable_slitV (bt : ℝ) : Measurable (slitV bt) := by
  unfold slitV; fun_prop

lemma measurable_edgeS (bt : ℝ) : Measurable (edgeS bt) := by
  unfold edgeS; fun_prop

lemma log_two_add_ge_one {a : ℝ} (ha : 100 ≤ a) : 1 ≤ Real.log (2 + a) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith


lemma hasSum_two_thirds_one_add :
    HasSum (fun k : ℕ => (2 / 3 : ℝ) ^ k * (1 + (k : ℝ))) 9 := by
  have h1 : HasSum (fun k : ℕ => (2 / 3 : ℝ) ^ k) 3 := by
    have := hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have h2 : HasSum (fun k : ℕ => (k : ℝ) * (2 / 3 : ℝ) ^ k) 6 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (2 / 3 : ℝ))
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
    convert this using 1; norm_num
  convert h1.add h2 using 1
  · ext k; ring
  · norm_num


/-! ### Section 6: the exponent `12 Re L_Δ + V ≤ -σ Re ζ + D₃ |ζ|³ + D₂ |ζ|²` -/

lemma abs_twelve_spinL_le (Δ x : ℝ) (hΔ : 0 ≤ Δ) :
    |12 * spinL Δ x| ≤ (8 * π * (1 + Real.sqrt Δ)) * (1 + |x|) := by
  have h12 : 12 * spinL Δ x = 4 * π * (Real.sqrt (x ^ 2 + Δ) + |x|) := by
    unfold spinL; ring
  rw [h12]
  have hnn : 0 ≤ 4 * π * (Real.sqrt (x ^ 2 + Δ) + |x|) := by positivity
  rw [abs_of_nonneg hnn]
  have hsq : Real.sqrt (x ^ 2 + Δ) ≤ Real.sqrt Δ + |x| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hΔ, sq_abs]
    nlinarith [Real.sqrt_nonneg Δ, abs_nonneg x]
  have h1 : Real.sqrt (x ^ 2 + Δ) + |x| ≤ 2 * (1 + Real.sqrt Δ) * (1 + |x|) := by
    nlinarith [Real.sqrt_nonneg Δ, abs_nonneg x]
  nlinarith [Real.pi_pos]

/-- Splitting of the harmonic extension: `V = V₀ + P[S] + P[E]`. -/
lemma slitHarmonicExt_split {bt Δ KS : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hKS : 0 ≤ KS)
    {ζ : ℂ} (hζ : 0 < ζ.re) {S E : ℝ → ℝ} (hS : Measurable S)
    (hSb : ∀ x : ℝ, bt < x → |S x| ≤ KS * (1 + |x|)) :
    slitHarmonicExt (aOfBt bt) Δ S E ζ = slitHarmonicExt (aOfBt bt) Δ (fun _ => 0) (fun _ => 0) ζ +
      ((∫ v in Ioo (0 : ℝ) 1, S (slitX (aOfBt bt) v) * foldedSlitKernel ζ v) +
        ∫ s in Ioo (0 : ℝ) 1, E (edgeU (aOfBt bt) s) * foldedEdgeKernel ζ s) := by
  have hL : IntegrableOn (fun v : ℝ => (-12 * spinL Δ (slitX (aOfBt bt) v)) * foldedSlitKernel ζ v)
      (Ioo 0 1) := by
    have hmeas : Measurable (fun x : ℝ => -12 * spinL Δ x) := by unfold spinL; fun_prop
    refine integrableOn_of_linear_growth_slit (bt := bt) (KS := 8 * π * (1 + Real.sqrt Δ)) hbt.le
      (by positivity) hζ hmeas (fun x _ => ?_)
    have := abs_twelve_spinL_le Δ x hΔ
    rw [show -12 * spinL Δ x = -(12 * spinL Δ x) by ring, abs_neg]
    exact this
  have hSi := integrableOn_of_linear_growth_slit (bt := bt) hbt.le hKS hζ hS hSb
  unfold slitHarmonicExt
  simp only [add_zero, zero_mul, integral_zero]
  have e1 : (∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX (aOfBt bt) v) +
        S (slitX (aOfBt bt) v)) * foldedSlitKernel ζ v) =
      (∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX (aOfBt bt) v)) * foldedSlitKernel ζ v) +
        ∫ v in Ioo (0 : ℝ) 1, S (slitX (aOfBt bt) v) * foldedSlitKernel ζ v := by
    rw [← integral_add hL hSi]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    ring
  rw [e1]
  ring

/-- **The exponent bound of `spinnotes:L3a`** (`eq:L29a` + `eq:L30`): with
`S(x) = Tm(v(x))`, `E(u) = Eh(s(u))`, for `‖ζ‖ ≤ min(r/2, v₀/2)`,
`12 Re L_Δ(b) + V(b) ≤ 12 C₁^eff Re ζ + D₃ ‖ζ‖³ + D₂ ‖ζ‖²`,
`12 C₁^eff = 12 C₁^orig + (2/π)(∫ Eh + ∫ Tm/v²)`, `D₃ = ‖c₃‖ + C_b + ∫ |Eh|`,
`D₂ = (6/v₀²)(B₁ + ∫ |Tm|/v²)`. -/
theorem exponent_bound {bt Δ r M N v0 B1 KS : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (hH : TipHyp (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) r M N)
    (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hB1 : 0 ≤ B1) (hKS : 0 ≤ KS)
    {Tm Eh : ℝ → ℝ} (hTm : Measurable Tm)
    (hSint : IntegrableOn (fun v => Tm v / v ^ 2) (Ioo 0 1))
    (hEint : IntegrableOn Eh (Ioo 0 1))
    (hSB : ∀ v ∈ Ioc (0 : ℝ) v0, |Tm v| ≤ B1 * v ^ 2)
    (hS_cap : ∀ x : ℝ, bt < x → |Tm (slitV bt x)| ≤ KS * (1 + |x|))
    {b : ℂ} (hb : b ∈ slitStrip bt) (hre : 0 < b.re)
    (hn : ‖zetaB (aOfBt bt) b‖ ≤ min (r / 2) (v0 / 2)) :
    12 * (spinLC Δ b).re + slitHarmonicExt (aOfBt bt) Δ (fun x => Tm (slitV bt x))
        (fun u => Eh (edgeS bt u)) (zetaB (aOfBt bt) b) ≤
      (12 * szC1 bt Δ + 2 / π * ((∫ s in Ioo (0 : ℝ) 1, Eh s) + ∫ v in Ioo (0 : ℝ) 1, Tm v / v ^ 2)) *
          (zetaB (aOfBt bt) b).re +
        (‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r M N +
          ∫ s in Ioo (0 : ℝ) 1, |Eh s|) * ‖zetaB (aOfBt bt) b‖ ^ 3 +
        6 / v0 ^ 2 * (B1 + ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2) * ‖zetaB (aOfBt bt) b‖ ^ 2 := by
  set A : ℝ := aOfBt bt with hA
  set ζ : ℂ := zetaB A b with hζ
  have hζre : 0 < ζ.re := zetaB_re_pos hbt hb
  have hr1 := hH.r_lt
  have hrp := hH.r_pos
  have hnr : ‖ζ‖ ≤ r / 2 := hn.trans (min_le_left _ _)
  have hnv : 2 * ‖ζ‖ ≤ v0 := by linarith [hn.trans (min_le_right _ _)]
  have hn1 : ‖ζ‖ < 1 := by linarith
  -- the potential at zero data
  have hW := twelve_uOrig_add_re_spinLC hbt hΔ hb hre hn1
  have hV0 : 12 * uOrig bt Δ b = slitHarmonicExt A Δ (fun _ => 0) (fun _ => 0) ζ :=
    twelve_mul_uOrigHolo_re_eq_slitHarmonicExt hΔ hζre
  have hsplit := slitHarmonicExt_split (bt := bt) (Δ := Δ) (KS := KS) (S := fun x => Tm (slitV bt x))
    (E := fun u => Eh (edgeS bt u)) hbt hΔ hKS hζre (hTm.comp (measurable_slitV bt)) hS_cap
  -- identify the integrals in the `v`, `s` variables
  have hI1 : (∫ v in Ioo (0 : ℝ) 1, Tm (slitV bt (slitX A v)) * foldedSlitKernel ζ v) =
      ∫ v in Ioo (0 : ℝ) 1, Tm v * foldedSlitKernel ζ v :=
    setIntegral_congr_fun measurableSet_Ioo fun v hv => by
      show Tm (slitV bt (slitX (aOfBt bt) v)) * _ = _
      rw [slitV_slitX hbt hv]
  have hI2 : (∫ s in Ioo (0 : ℝ) 1, Eh (edgeS bt (edgeU A s)) * foldedEdgeKernel ζ s) =
      ∫ s in Ioo (0 : ℝ) 1, Eh s * foldedEdgeKernel ζ s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      show Eh (edgeS bt (edgeU (aOfBt bt) s)) * _ = _
      rw [edgeS_edgeU hbt hs]
  have hP := tip_poisson_expansion hv0 hv01 hB1 hEint hSint hSB hζre hnv
  -- Taylor expansion of `W`
  have hT := hH.tipW_taylor hnr
  have hc1 : tipC1 (tipG A Δ) (tipF A Δ) = ((12 * szC1 bt Δ : ℝ) : ℂ) := tipC1_eq hbt hΔ
  set q : ℝ := ‖ζ‖ with hq
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : q ≤ 1 := hn1.le
  have hReW : (tipW (tipG A Δ) (tipF A Δ) ζ).re ≤ 12 * szC1 bt Δ * ζ.re +
      (‖tipC3 (tipG A Δ) (tipF A Δ)‖ + tipCbound r M N) * q ^ 3 := by
    have h1 : (tipW (tipG A Δ) (tipF A Δ) ζ).re - 12 * szC1 bt Δ * ζ.re =
        (tipW (tipG A Δ) (tipF A Δ) ζ - tipC1 (tipG A Δ) (tipF A Δ) * ζ).re := by
      rw [hc1]; simp [Complex.sub_re, Complex.mul_re]
    have h2 : ‖tipW (tipG A Δ) (tipF A Δ) ζ - tipC1 (tipG A Δ) (tipF A Δ) * ζ‖ ≤
        ‖tipC3 (tipG A Δ) (tipF A Δ)‖ * q ^ 3 + tipCbound r M N * q ^ 5 := by
      have h3 := norm_add_le (tipW (tipG A Δ) (tipF A Δ) ζ - tipC1 (tipG A Δ) (tipF A Δ) * ζ -
        tipC3 (tipG A Δ) (tipF A Δ) * ζ ^ 3) (tipC3 (tipG A Δ) (tipF A Δ) * ζ ^ 3)
      rw [sub_add_cancel, norm_mul, norm_pow] at h3
      linarith
    have hCb : 0 ≤ tipCbound r M N := by
      have hM := hH.M_nonneg
      have hρ := hH.rho_pos
      have hN : 0 ≤ N := (integral_nonneg fun v => abs_nonneg _).trans hH.norm_le
      unfold tipCbound tipCJ tipCH tipMK
      positivity
    have h5 : q ^ 5 ≤ q ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
    have h6 := (Complex.re_le_norm _).trans h2
    nlinarith [mul_le_mul_of_nonneg_left h5 hCb]
  have hext : slitHarmonicExt A Δ (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ =
      slitHarmonicExt A Δ (fun _ => 0) (fun _ => 0) ζ +
        ((∫ v in Ioo (0 : ℝ) 1, Tm v * foldedSlitKernel ζ v) +
          ∫ s in Ioo (0 : ℝ) 1, Eh s * foldedEdgeKernel ζ s) := by
    beta_reduce at hsplit
    rw [hsplit, hI1, hI2]
  have hReW' : slitHarmonicExt A Δ (fun _ => 0) (fun _ => 0) ζ + 12 * (spinLC Δ b).re =
      (tipW (tipG A Δ) (tipF A Δ) ζ).re := by
    rw [← hV0]; linarith [hW]
  have hPabs := (abs_le.mp hP).2
  have key : (12 * szC1 bt Δ + 2 / π * ((∫ s in Ioo (0 : ℝ) 1, Eh s) +
      ∫ v in Ioo (0 : ℝ) 1, Tm v / v ^ 2)) * ζ.re =
      12 * szC1 bt Δ * ζ.re + 2 / π * ζ.re * ((∫ s in Ioo (0 : ℝ) 1, Eh s) +
        ∫ v in Ioo (0 : ℝ) 1, Tm v / v ^ 2) := by ring
  rw [hext, key]
  linarith [hReW, hReW', hPabs]



/-! ### Section 7: the circle bound -/

/-- The tip row of `spinnotes:L3a`: `H^{(8,N,μ)}_{Φ,j}(b) e^{12 a L_Δ(b)}`, `L_Δ = spinLC Δ`
the local branch of the slit Cardy exponent. -/
noncomputable def tipRow (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j : ℕ) (Δ : ℝ) (b : ℂ) : ℂ :=
  h8F a Φ N μ j b * Complex.exp (((12 * a : ℝ) : ℂ) * spinLC Δ b)

lemma norm_tipRow (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j : ℕ) (Δ : ℝ) (b : ℂ) :
    ‖tipRow a Φ N μ j Δ b‖ = ‖h8F a Φ N μ j b‖ * Real.exp (12 * a * (spinLC Δ b).re) := by
  unfold tipRow
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]

/-- `σ = -12 C₁^eff = -(12 C₁^orig + (2/π)(∫ E + ∫ S/v²))` (`spinnotes:L3a`). -/
noncomputable def circleSigma (bt Δ : ℝ) (Tm Eh : ℝ → ℝ) : ℝ :=
  -(12 * szC1 bt Δ + 2 / π * ((∫ s in Ioo (0 : ℝ) 1, Eh s) + ∫ v in Ioo (0 : ℝ) 1, Tm v / v ^ 2))

/-- `D₃ = ‖c₃‖ + C_b + ‖E‖₁`, the cubic constant (`C(1 + e)` of the paper). -/
noncomputable def circleD3 (r Mt Nt bt Δ : ℝ) (Eh : ℝ → ℝ) : ℝ :=
  ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt +
    ∫ s in Ioo (0 : ℝ) 1, |Eh s|

/-- `D₂ = (6/v₀²)(B₁ + ∫|S|/v²) + K' Δ`, the quadratic constant (`C(B_S + K)` of the paper,
`K = K' Δ` the inversion cost). -/
noncomputable def circleD2 (v0 B1 K' Δ : ℝ) (Tm : ℝ → ℝ) : ℝ :=
  6 / v0 ^ 2 * (B1 + ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2) + K' * Δ


lemma tipCbound_nonneg {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (hH : TipHyp G f r M N) :
    0 ≤ tipCbound r M N := by
  have hM := hH.M_nonneg
  have hρ := hH.rho_pos
  have hr := hH.r_pos
  have hN : 0 ≤ N := (integral_nonneg fun v => abs_nonneg _).trans hH.norm_le
  unfold tipCbound tipCJ tipCH tipMK
  positivity

lemma circle_disc_geometry {bt vc Mc ρ : ℝ} (hbt : 0 < bt) (_hvc : 0 < vc)
    (hv : vc ≤ 2 * π * Real.tanh (π * bt)) (hM : 24 * π * (1 + aOfBt bt) ≤ Mc) (hρ : 0 < ρ)
    (hρ0 : ρ ≤ vc / (64 * Mc)) (hρbt : 2 * ρ < bt) {b : ℂ} (hb : ‖b - bt‖ ≤ ρ) :
    |b.im| < 1 / 2 ∧ |b.im| < b.re := by
  have hpi := Real.pi_pos
  have hA : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
  have hMpos : 0 < Mc := by nlinarith
  have h64 : 64 * Mc * ρ ≤ vc := by
    rw [le_div_iff₀ (by positivity)] at hρ0; linarith
  have hv2pi : vc ≤ 2 * π := by
    have := Real.tanh_lt_one (π * bt)
    nlinarith
  have hρ8 : ρ < 1 / 8 := by nlinarith
  have him : |b.im| ≤ ρ := by
    have := Complex.abs_im_le_norm (b - bt)
    simpa using this.trans hb
  have hre : bt - ρ ≤ b.re := by
    have := Complex.abs_re_le_norm (b - bt)
    have h2 := (abs_le.mp (this.trans hb)).1
    simp at h2
    linarith
  exact ⟨by linarith, by linarith⟩



/-! ### Section 2: the symbol interface `BoxRows` and the symbol-independent instance data -/

/-- The symbol-independent part of the circle-bound data at the tip `b_t = b_t(κ, Δ)`,
`Δ = j/(2a)`: the test function `Φ ∈ SpinTestClass a`, measurable representatives `Tm`, `Eh` of the
slit and strip-edge majorants with linear caps `KS`, `KE`.  (The majorant predicates themselves
are the symbol-dependent `Sym` of `BoxRows`.) -/
structure CircleBase (κ a : ℝ) (N μ j : ℕ) (Φ : ℝ × ℝ → ℝ) (Eh Tm : ℝ → ℝ) (KS KE : ℝ) : Prop where
  ha : 100 ≤ a
  hN : 6 ∣ N
  hN1 : 1 ≤ N
  hμ : 1 ≤ μ
  hNμ : (N + μ : ℝ) ≤ a
  hΔ : (j : ℝ) / (2 * a) ≤ 2 / 25
  hκ : 0 < κ - 2 * ((j : ℝ) / (2 * a))
  hΦ : SpinTestClass a Φ
  hTm_meas : Measurable Tm
  hEh_meas : Measurable Eh
  hKS : 0 ≤ KS
  hKE : 0 ≤ KE
  hS_cap : ∀ x : ℝ, btOf κ ((j : ℝ) / (2 * a)) < x →
    |Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)| ≤ KS * (1 + |x|)
  hE_cap : ∀ u : ℝ, 0 < u → |Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u)| ≤ KE * (1 + |u|)

/-- **The symbol interface of the circle bound.**  `Grow bt a Φ N μ j k` is the subtracted row
`G_k = exp(-a Δ h) F^{(M,k)}_{Φ,j}` on `Ω_{b_t}` (`Δ = j/(2a)`), `Srow`, `Erow` its boundary
values on the slit (`x > b_t`) and on the strip edge (`u + i/2`), and `Sym κ Δ Em Eh Tm` the
hypotheses on the majorants (`IsEdgeMaj`/`IsSlitMajTrial` or `IsSlitMajCauchy` of the symbol
family, and `Eh` dominating the strip-edge exponent of the row).  The fields are the holomorphy,
symmetry, growth and boundary data of `G_k`, the `eq:K14` and `eq:K15` estimates, and the tip
inversion bound. -/
structure BoxRows
    (Sym : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (Grow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℂ → ℂ)
    (Srow Erow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ) : Prop where
  holo : ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a → ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      DifferentiableOn ℂ (Grow bt a Φ N μ j k) (slitStrip bt)
  neg : ∀ {bt a : ℝ}, 2 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {N : ℕ}, 1 ≤ N →
    ∀ (μ j k : ℕ) (b : ℂ), Grow bt a Φ N μ j k (-b) = Grow bt a Φ N μ j k b
  conj : ∀ {bt a : ℝ}, 0 < bt → ∀ (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) {b : ℂ}, b ∈ slitStrip bt →
    Grow bt a Φ N μ j k (starRingEnd ℂ b) = starRingEnd ℂ (Grow bt a Φ N μ j k b)
  growth : ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
    ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
      ‖Grow bt a Φ N μ j k b‖ ≤
        204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
          (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
        Real.exp (a * (((j : ℝ) / (2 * a)) + 1) * C * (1 + |b.re|))
  slit_lim : ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a → ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {x : ℝ}, bt < x →
      Tendsto (Grow bt a Φ N μ j k) (𝓝[quarterStrip] (x : ℂ)) (𝓝 (Srow bt a Φ N μ j k x))
  edge_lim : ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a → ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {u : ℝ}, 0 < u →
      Tendsto (Grow bt a Φ N μ j k) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
        (𝓝 (Erow bt a Φ N μ j k u))
  edge_bound : ∃ CE : ℝ, 0 < CE ∧ ∀ {κ a : ℝ}, 100 ≤ a →
    ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
    0 < κ - 2 * ((j : ℝ) / (2 * a)) →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Em Eh Tm : ℝ → ℝ},
    Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm → ∀ {u : ℝ}, 0 < u →
      ‖Erow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k u‖ ≤
        CE * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (1 + u) ^ 3 *
        Real.exp (a * Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u))
  slit_bound : ∀ {bt_lo : ℝ}, 0 < bt_lo → ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
    ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
    0 < κ - 2 * ((j : ℝ) / (2 * a)) → bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Em Eh Tm : ℝ → ℝ}, Measurable Tm →
    Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      IntegrableOn (fun x : ℝ => ‖Srow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)))) (Ioi (btOf κ ((j : ℝ) / (2 * a)))) ∧
      ∫ x in Ioi (btOf κ ((j : ℝ) / (2 * a))),
          ‖Srow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  inversion : ∃ δ K' : ℝ, 0 < δ ∧ 0 ≤ K' ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
    ∀ {N μ j : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
      ‖zetaB (aOfBt bt) b‖ ≤ δ → ∀ {R : ℝ},
      (∀ k : ℕ, ‖Grow bt a Φ N μ j k b‖ ≤ R * (1 + Real.sqrt ((k : ℝ) / a))) →
      ‖h8F a Φ N μ j b‖ ≤
        9 * R * Real.exp (a * (K' * ((j : ℝ) / (2 * a)) * ‖zetaB (aOfBt bt) b‖ ^ 2))

variable {Sym : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop}
  {Grow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℂ → ℂ}
  {Srow Erow : ℝ → ℝ → (ℝ × ℝ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ}

/-! ### Section 3: the circle bound for an abstract symbol -/



/-- **The row estimate of `spinnotes:L3a`** (`isl:eq-F29a` applied to `G_k` with the `eq:K14`,
`eq:K15` boundary data): for `b ∈ Ω_{b_t}` with `‖ζ‖ ≤ Z`,
`‖G_k(b)‖ ≤ C (1 + (Re ζ)⁻¹)^P (1 + √(k/a)) N² μ a² log(2+a) M[Φ] exp(a V(b))`,
where `V = slitHarmonicExt ... ζ` is the harmonic extension of `-12 L_Δ + Tm` on the slit and of
`Eh` on the strip edge. The constants depend only on `(bt_lo, B0, Z)`. -/
theorem rowG_bound_gen (BR : BoxRows Sym Grow Srow Erow) {bt_lo B0 Z : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0) (hZ : 0 < Z) :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
      ∀ {κ a : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE : ℝ},
      CircleBase κ a N μ j Φ Eh Tm KS KE →
      Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) → btOf κ ((j : ℝ) / (2 * a)) ≤ B0 →
      ∀ {b : ℂ}, b ∈ slitStrip (btOf κ ((j : ℝ) / (2 * a))) →
        ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ≤ Z →
        ‖Grow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k b‖ ≤
          C * (1 + (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b).re⁻¹) ^ P *
            ((1 + Real.sqrt ((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) *
            Real.exp (a * slitHarmonicExt (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a))
              (fun x => Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))
              (fun u => Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u))
              (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b)) := by
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := spinZ_eqF29a B0 Z 3 8 hB0 hZ (by norm_num) (by norm_num)
  obtain ⟨CE, hCE, hE⟩ := BR.edge_bound
  obtain ⟨CS, hCS, hS⟩ := BR.slit_bound hlo
  obtain ⟨Cg, hCg, hG⟩ := BR.growth
  have hCm : 0 < max CS CE := lt_max_of_lt_left hCS
  refine ⟨CF * max CS CE, PF, by positivity, hPF, ?_⟩
  intro κ a N μ j k Φ Em Eh Tm KS KE hD hsym hlo' hhi b hb hZb
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  set bt : ℝ := btOf κ Δ with hbtdef
  have ha0 : 0 < a := by linarith [hD.ha]
  have hΔ0 : 0 ≤ Δ := by positivity
  have hbt : 0 < bt := btOf_pos_of_sub_pos hD.hκ
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one hD.ha
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hD.hN1
  have hμ1' : (1 : ℝ) ≤ μ := by exact_mod_cast hD.hμ
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hfac : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1'
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (μ : ℝ) := by nlinarith
    nlinarith
  set Bs : ℝ := CS * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 * M with hBs
  set Be : ℝ := CE * T with hBe
  have hsq0 : 0 ≤ Real.sqrt ((k : ℝ) / a) := Real.sqrt_nonneg _
  have hBs0 : 0 ≤ Bs := by positivity
  have hBe0 : 0 ≤ Be := by positivity
  set Bmax : ℝ := max CS CE * ((1 + Real.sqrt ((k : ℝ) / a)) * T) with hBmax
  have hBmax0 : 0 ≤ Bmax := by positivity
  have hBs_le : Bs ≤ Bmax := by
    have h1 : CS * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 * M ≤
        CS * (1 + Real.sqrt ((k : ℝ) / a)) * (a ^ 2 * M * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a))) := by
      have : 0 ≤ CS * (1 + Real.sqrt ((k : ℝ) / a)) * (a ^ 2 * M) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hfac this]
    have h2 : CS ≤ max CS CE := le_max_left _ _
    calc Bs ≤ CS * (1 + Real.sqrt ((k : ℝ) / a)) * (a ^ 2 * M * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a))) := h1
      _ = CS * ((1 + Real.sqrt ((k : ℝ) / a)) * T) := by rw [hTdef]; ring
      _ ≤ Bmax := by
        rw [hBmax]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hBe_le : Be ≤ Bmax := by
    have h2 : CE ≤ max CS CE := le_max_right _ _
    have h3 : T ≤ (1 + Real.sqrt ((k : ℝ) / a)) * T := by nlinarith
    calc Be = CE * T := rfl
      _ ≤ max CS CE * ((1 + Real.sqrt ((k : ℝ) / a)) * T) :=
        mul_le_mul h2 h3 hT0 hCm.le
  -- hypotheses of `eq:F29a`
  have hΔ1 : Δ ≤ 1 := by linarith [hD.hΔ]
  have hgrowthK : ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ slitStrip bt, ‖Grow bt a Φ N μ j k w‖ ≤
      Real.exp (K * (1 + |w.re|)) := by
    set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * M with hB
    have hlog : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    refine ⟨Real.log (max 1 B) + a * (Δ + 1) * Cg, by positivity, fun w hw => ?_⟩
    have h1 := hG (j := j) (k := k) hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ hw
    have hB_le : B ≤ Real.exp (Real.log (max 1 B)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B))]
      exact le_max_right 1 B
    have hlog_le : Real.log (max 1 B) ≤ Real.log (max 1 B) * (1 + |w.re|) :=
      le_mul_of_one_le_right hlog (by linarith [abs_nonneg w.re])
    refine h1.trans ?_
    calc B * Real.exp (a * (Δ + 1) * Cg * (1 + |w.re|))
        ≤ Real.exp (Real.log (max 1 B)) * Real.exp (a * (Δ + 1) * Cg * (1 + |w.re|)) :=
          mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 B) + a * (Δ + 1) * Cg * (1 + |w.re|)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((Real.log (max 1 B) + a * (Δ + 1) * Cg) * (1 + |w.re|)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
  obtain ⟨K, hK0, hK⟩ := hgrowthK
  obtain ⟨hint, hle⟩ := hS (j := j) (k := k) hD.ha hD.hN hD.hN1 hD.hμ hD.hNμ hΔ1 hD.hκ hlo' hD.hΦ
    hD.hTm_meas hsym
  have hedge : ∀ u : ℝ, 0 < u → ‖Erow bt a Φ N μ j k u‖ ≤ Be * (1 + u) ^ (3 : ℝ) *
      Real.exp (a * Eh (edgeS bt u)) := by
    intro u hu
    have h1 := hE (j := j) (k := k) hD.ha hD.hN hD.hN1 hD.hμ hD.hΔ hD.hκ hD.hΦ hsym hu
    have h3 : (1 + u) ^ (3 : ℝ) = (1 + u) ^ 3 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h3]
    exact h1
  have hmain := hF hbt hhi (a := a) (Δ := Δ) (Bs := Bs) (Be := Be) (K := K) (KS := KS) (KE := KE)
    hΔ0 hBs0 hBe0 hK0 hD.hKS hD.hKE (S := fun x => Tm (slitV bt x)) (E := fun u => Eh (edgeS bt u))
    (hD.hTm_meas.comp (measurable_slitV bt)) (hD.hEh_meas.comp (measurable_edgeS bt))
    hD.hS_cap hD.hE_cap (h := Grow bt a Φ N μ j k) (h_slit := Srow bt a Φ N μ j k)
    (h_edge := Erow bt a Φ N μ j k)
    (BR.holo hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ)
    (fun b _ => BR.neg (by linarith [hD.ha]) hD.hΦ hD.hN1 μ j k b)
    (fun b hb => BR.conj hbt Φ N μ j k hb) hK
    (fun x hx => BR.slit_lim hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ hx)
    (fun u hu => BR.edge_lim hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ hu)
    hint hle hedge hb hZb
  dsimp only at hmain
  set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
  have hζ : 0 < ζ.re := zetaB_re_pos hbt hb
  set m : ℝ := slitHarmonicMass ζ with hm
  have hm0 : 0 < m := slitHarmonicMass_pos hζ
  have hm1 : m < 1 := slitHarmonicMass_lt_one hζ
  have hprod : Bs ^ m * Be ^ (1 - m) ≤ Bmax := by
    calc Bs ^ m * Be ^ (1 - m) ≤ Bmax ^ m * Bmax ^ (1 - m) :=
          mul_le_mul (Real.rpow_le_rpow hBs0 hBs_le hm0.le)
            (Real.rpow_le_rpow hBe0 hBe_le (by linarith)) (by positivity) (by positivity)
      _ = Bmax ^ (m + (1 - m)) := (Real.rpow_add' hBmax0 (by linarith)).symm
      _ = Bmax := by rw [add_sub_cancel, Real.rpow_one]
  have hX : 0 ≤ (1 + ζ.re⁻¹) ^ PF := Real.rpow_nonneg (by have := inv_pos.2 hζ; linarith) _
  have hexp := (Real.exp_pos (a * slitHarmonicExt (aOfBt bt) Δ (fun x => Tm (slitV bt x))
    (fun u => Eh (edgeS bt u)) ζ)).le
  calc ‖Grow bt a Φ N μ j k b‖
      ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bs ^ m * Be ^ (1 - m) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ) := hmain
    _ = CF * (1 + ζ.re⁻¹) ^ PF * (Bs ^ m * Be ^ (1 - m)) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ) := by ring
    _ ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bmax * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ) := by
        gcongr
    _ = _ := by rw [hBmax]; ring


/-- **The circle bound of Lemma L.3a** (`spinnotes:L3a`, the `hcirc` hypothesis of
`tip_mm_zetaB`) for an abstract multiplier symbol: constants `C, P, ζ₀, K'` depending only on
`(bt_lo, B0, r, v₀)` (and the tip data `r, M, N` through `ζ₀`) such that for every instance with
`CircleData`, `TipHyp` and `b ∈ Ω_{b_t}` with `‖ζ_{b_t}(b)‖ ≤ ζ₀`,
`‖H_j(b) e^{12 a L_Δ(b)}‖ ≤ C T (1 + (Re ζ)⁻¹)^P exp(a(-σ Re ζ + D₃ ‖ζ‖³ + D₂ ‖ζ‖²))`,
`T = N² μ a² log(2+a) M[Φ]`. -/
theorem circle_bound_gen (BR : BoxRows Sym Grow Srow Erow) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0)
    (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleBase κ a N μ j Φ Eh Tm KS KE →
      Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) → btOf κ ((j : ℝ) / (2 * a)) ≤ B0 →
      TipHyp (tipG (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a)))
        (tipF (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a))) r Mt Nt →
      0 ≤ B1 → IntegrableOn (fun v => Tm v / v ^ 2) (Ioo 0 1) → IntegrableOn Eh (Ioo 0 1) →
      (∀ v ∈ Ioc (0 : ℝ) v0, |Tm v| ≤ B1 * v ^ 2) →
      ∀ {b : ℂ}, b ∈ slitStrip (btOf κ ((j : ℝ) / (2 * a))) → 0 < b.re →
        ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ≤ ζ0 →
        ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) b‖ ≤
          C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            (1 + ((zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b).re)⁻¹) ^ P *
            Real.exp (a * (-circleSigma (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Tm Eh *
                (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b).re +
              circleD3 r Mt Nt (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Eh *
                ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ^ 3 +
              circleD2 v0 B1 K' ((j : ℝ) / (2 * a)) Tm *
                ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ^ 2)) := by
  obtain ⟨δinv, K', hδ, hK', hinv⟩ := BR.inversion
  set ζ0 : ℝ := min (min (r / 2) (v0 / 2)) δinv with hζ0
  have hζ0pos : 0 < ζ0 := lt_min (lt_min (by linarith) (by linarith)) hδ
  obtain ⟨C0, P, hC0, hP, hrow⟩ := rowG_bound_gen BR hlo hB0 hζ0pos
  refine ⟨9 * C0, P, ζ0, K', by positivity, hP, hζ0pos, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hsym hlo' hhi hH hB1 hSint hEint hSB b hb hre hn
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  set bt : ℝ := btOf κ Δ with hbtdef
  have ha0 : 0 < a := by linarith [hD.ha]
  have hΔ0 : 0 ≤ Δ := by positivity
  have hbt : 0 < bt := btOf_pos_of_sub_pos hD.hκ
  set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
  have hζre : 0 < ζ.re := zetaB_re_pos hbt hb
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one hD.ha
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  set V : ℝ := slitHarmonicExt (aOfBt bt) Δ (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ
    with hV
  set R : ℝ := C0 * (1 + ζ.re⁻¹) ^ P * T * Real.exp (a * V) with hR
  have hX : 0 ≤ (1 + ζ.re⁻¹) ^ P := Real.rpow_nonneg (by have := inv_pos.2 hζre; linarith) _
  have hrowk : ∀ k : ℕ, ‖Grow bt a Φ N μ j k b‖ ≤ R * (1 + Real.sqrt ((k : ℝ) / a)) := by
    intro k
    have h1 := hrow (k := k) hD hsym hlo' hhi hb hn
    refine h1.trans (le_of_eq ?_)
    rw [hR]; ring
  have hH8 := hinv hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ hb (hn.trans (min_le_right _ _)) hrowk
  have hexpo := exponent_bound hbt hΔ0 hH hv0 hv01 hB1 hD.hKS hD.hTm_meas hSint hEint hSB
    hD.hS_cap hb hre (hn.trans (min_le_left _ _))
  rw [norm_tipRow]
  have hexp1 : Real.exp (a * V) * (Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)) *
      Real.exp (12 * a * (spinLC Δ b).re)) ≤ Real.exp (a * (-circleSigma bt Δ Tm Eh * ζ.re +
        circleD3 r Mt Nt bt Δ Eh * ‖ζ‖ ^ 3 + circleD2 v0 B1 K' Δ Tm * ‖ζ‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    unfold circleSigma circleD3 circleD2
    rw [neg_neg]
    have := mul_le_mul_of_nonneg_left hexpo ha0.le
    nlinarith [this]
  calc ‖h8F a Φ N μ j b‖ * Real.exp (12 * a * (spinLC Δ b).re)
      ≤ (9 * R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) * Real.exp (12 * a * (spinLC Δ b).re) :=
        mul_le_mul_of_nonneg_right hH8 (Real.exp_pos _).le
    _ = 9 * C0 * T * (1 + ζ.re⁻¹) ^ P * (Real.exp (a * V) * (Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)) *
          Real.exp (12 * a * (spinLC Δ b).re))) := by rw [hR]; ring
    _ ≤ 9 * C0 * T * (1 + ζ.re⁻¹) ^ P * Real.exp (a * (-circleSigma bt Δ Tm Eh * ζ.re +
        circleD3 r Mt Nt bt Δ Eh * ‖ζ‖ ^ 3 + circleD2 v0 B1 K' Δ Tm * ‖ζ‖ ^ 2)) := by
        have : 0 ≤ 9 * C0 * T * (1 + ζ.re⁻¹) ^ P := by positivity
        exact mul_le_mul_of_nonneg_left hexp1 this


/-- **The hypotheses of `tip_mm_zetaB` / `tip_mm_scaled_zetaB` for an abstract-symbol tip row**
(`circle_bound_gen` on the circle `|b - b_t| = ρ` of the chart data `(vc, Mc, ρ)` of `zetaB_chart`,
`√Mc √ρ ≤ ζ₀`): holomorphy of `tipRow` on the closed disc, `D₃, D₂ ≥ 0`, and the norm-form circle
bound `hcirc` with `B = C T`. -/
theorem circle_hyps_gen (BR : BoxRows Sym Grow Srow Erow) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0)
    (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleBase κ a N μ j Φ Eh Tm KS KE →
      Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) → btOf κ ((j : ℝ) / (2 * a)) ≤ B0 →
      TipHyp (tipG (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a)))
        (tipF (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a))) r Mt Nt →
      0 ≤ B1 → IntegrableOn (fun v => Tm v / v ^ 2) (Ioo 0 1) → IntegrableOn Eh (Ioo 0 1) →
      (∀ v ∈ Ioc (0 : ℝ) v0, |Tm v| ≤ B1 * v ^ 2) →
      ∀ {vc Mc ρ : ℝ},
        0 < vc → vc ≤ 2 * π * Real.tanh (π * btOf κ ((j : ℝ) / (2 * a))) →
        24 * π * (1 + aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ≤ Mc → 0 < ρ →
        ρ ≤ vc / (64 * Mc) → 2 * ρ < btOf κ ((j : ℝ) / (2 * a)) → √Mc * √ρ ≤ ζ0 →
        DifferentiableOn ℂ (tipRow a Φ N μ j ((j : ℝ) / (2 * a)))
          (closedBall ((btOf κ ((j : ℝ) / (2 * a)) : ℝ) : ℂ) ρ) ∧
        0 ≤ circleD3 r Mt Nt (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Eh ∧
        0 ≤ circleD2 v0 B1 K' ((j : ℝ) / (2 * a)) Tm ∧
        ∀ b : ℂ, ‖b - btOf κ ((j : ℝ) / (2 * a))‖ = ρ →
          b ≠ ((btOf κ ((j : ℝ) / (2 * a)) : ℝ) : ℂ) + ρ →
          ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) b‖ ≤
            C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            (1 + ((zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b).re)⁻¹) ^ P *
            Real.exp (a * (-circleSigma (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Tm Eh *
                (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b).re +
              circleD3 r Mt Nt (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Eh *
                ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ^ 3 +
              circleD2 v0 B1 K' ((j : ℝ) / (2 * a)) Tm *
                ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ^ 2)) := by
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', hcirc⟩ := circle_bound_gen BR (bt_lo := bt_lo) (B0 := B0)
    (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  refine ⟨C, P, ζ0, K', hC, hP, hζ0, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hsym hlo' hhi hH hB1 hSint hEint hSB vc Mc ρ hvc hv hM hρ hρ0
    hρbt hρζ
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  set bt : ℝ := btOf κ Δ with hbtdef
  have ha0 : 0 < a := by linarith [hD.ha]
  have hΔ0 : 0 ≤ Δ := by positivity
  have hbt : 0 < bt := btOf_pos_of_sub_pos hD.hκ
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one hD.ha
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hD3 : 0 ≤ circleD3 r Mt Nt bt Δ Eh := by
    unfold circleD3
    have := tipCbound_nonneg hH
    have h2 : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, |Eh s| := integral_nonneg fun _ => abs_nonneg _
    positivity
  have hD2 : 0 ≤ circleD2 v0 B1 K' Δ Tm := by
    unfold circleD2
    have h2 : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2 :=
      integral_nonneg fun _ => by positivity
    positivity
  -- geometry of the closed disc
  have hgeo := fun (b : ℂ) (hb : ‖b - bt‖ ≤ ρ) => circle_disc_geometry hbt hvc hv hM hρ hρ0 hρbt hb
  have hΦdiff : DifferentiableOn ℂ (tipRow a Φ N μ j Δ) (closedBall (bt : ℂ) ρ) := by
    intro b hb
    have hb' : ‖b - bt‖ ≤ ρ := by simpa [dist_eq_norm] using hb
    obtain ⟨him, hre⟩ := hgeo b hb'
    have h1 : DifferentiableWithinAt ℂ (h8F a Φ N μ j) (closedBall (bt : ℂ) ρ) b :=
      ((spinZ_H8_strip (by linarith [hD.ha]) hD.hΦ hD.hN1 μ j).1.mono
        (fun x hx => by
          have hx' : ‖x - bt‖ ≤ ρ := by simpa [dist_eq_norm] using hx
          exact (hgeo x hx').1)) b hb
    have hmem : b ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have : (b ^ 2 + (Δ : ℂ)).re = b.re ^ 2 - b.im ^ 2 + Δ := by
        simp [sq, Complex.mul_re]
      rw [this]
      have h3 : b.im ^ 2 < b.re ^ 2 := by
        have := abs_lt.mp (show |b.im| < b.re from hre)
        nlinarith [this.1, this.2]
      linarith
    have h2 : DifferentiableAt ℂ (spinLC Δ) b := by
      unfold spinLC
      exact (differentiableAt_const _).mul
        ((csqrt_differentiableAt (f := fun b : ℂ => b ^ 2 + (Δ : ℂ)) (by fun_prop) hmem).add differentiableAt_id)
    have h3 : DifferentiableAt ℂ (fun b => Complex.exp (((12 * a : ℝ) : ℂ) * spinLC Δ b)) b :=
      ((differentiableAt_const _).mul h2).cexp
    exact h1.mul h3.differentiableWithinAt
  refine ⟨hΦdiff, hD3, hD2, fun b hb hne => ?_⟩
  obtain ⟨him, hre⟩ := hgeo b hb.le
  have hbmem : b ∈ slitStrip bt := by
    refine ⟨him, ?_⟩
    rintro ⟨h0, hle⟩
    have hbr : b = ((b.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h0)
    have hnorm : |b.re - bt| = ρ := by
      have : ‖b - bt‖ = |b.re - bt| := by
        rw [hbr]
        simp [← Complex.ofReal_sub, Complex.norm_real]
      rw [← this]; exact hb
    rcases abs_cases (b.re - bt) with ⟨h1, _⟩ | ⟨h1, _⟩
    · apply hne
      rw [hbr]
      have : b.re = bt + ρ := by linarith
      rw [this]; push_cast; rfl
    · rw [abs_of_pos (by linarith)] at hle
      linarith
  have hzn := (zetaB_chart hbt hvc hv hM hρ hρ0).2 b hb
  have h := hcirc hD hsym hlo' hhi hH hB1 hSint hEint hSB hbmem (lt_of_le_of_lt (abs_nonneg _) hre) (hzn.trans hρζ)
  refine h.trans (le_of_eq ?_)
  ring

/-- **`eq:L-tip-average` of Lemma L.3a for an abstract multiplier symbol, in norm form**
(`circle_hyps_gen` + `tip_mm_zetaB`): with the chart data `(vc, Mc, ρ)` of `zetaB_chart`
(`√Mc √ρ ≤ ζ₀`) and `σ ≥ 0`, for every `m ≥ max(1, P)` and `|b' - b_t| ≤ ρ/4`,
`‖H_j(b') e^{12 a L_Δ(b')}‖ ≤ C T ((2 + η⁻¹)/(3/4))^m
  exp(a(D₃ (√Mc √ρ)³ + D₂ (√Mc √ρ)²) - a σ η (3/4))`, `η = (√vc/2)(√ρ/2)`. -/
theorem tip_average_gen (BR : BoxRows Sym Grow Srow Erow) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0)
    (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleBase κ a N μ j Φ Eh Tm KS KE →
      Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) → btOf κ ((j : ℝ) / (2 * a)) ≤ B0 →
      TipHyp (tipG (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a)))
        (tipF (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a))) r Mt Nt →
      0 ≤ B1 → IntegrableOn (fun v => Tm v / v ^ 2) (Ioo 0 1) → IntegrableOn Eh (Ioo 0 1) →
      (∀ v ∈ Ioc (0 : ℝ) v0, |Tm v| ≤ B1 * v ^ 2) →
      ∀ {vc Mc ρ : ℝ} {m : ℕ},
        0 < vc → vc ≤ 2 * π * Real.tanh (π * btOf κ ((j : ℝ) / (2 * a))) →
        24 * π * (1 + aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ≤ Mc → 0 < ρ →
        ρ ≤ vc / (64 * Mc) → 2 * ρ < btOf κ ((j : ℝ) / (2 * a)) → √Mc * √ρ ≤ ζ0 →
        0 ≤ circleSigma (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Tm Eh →
        max 1 P ≤ (m : ℝ) →
        ∀ {b' : ℂ}, ‖b' - btOf κ ((j : ℝ) / (2 * a))‖ ≤ ρ / 4 →
          ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) b'‖ ≤
            C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((2 + (√vc / 2 * √ρ / 2)⁻¹) / (1 - 1 / 4)) ^ m *
            Real.exp (a * (circleD3 r Mt Nt (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Eh *
                (√Mc * √ρ) ^ 3 +
              circleD2 v0 B1 K' ((j : ℝ) / (2 * a)) Tm * (√Mc * √ρ) ^ 2) -
              a * circleSigma (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Tm Eh *
                (√vc / 2 * √ρ / 2) * (1 - 1 / 4)) := by
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', hh⟩ := circle_hyps_gen BR (bt_lo := bt_lo) (B0 := B0)
    (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  refine ⟨C, P, ζ0, K', hC, hP, hζ0, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hsym hlo' hhi hH hB1 hSint hEint hSB vc Mc ρ m hvc hv hM hρ hρ0
    hρbt hρζ hσ hm b' hb'
  obtain ⟨hΦd, hD3, hD2, hcirc⟩ := hh hD hsym hlo' hhi hH hB1 hSint hEint hSB hvc hv hM hρ hρ0 hρbt hρζ
  have ha0 : 0 < a := by linarith [hD.ha]
  have hbt : 0 < btOf κ ((j : ℝ) / (2 * a)) := btOf_pos_of_sub_pos hD.hκ
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one hD.ha
  have hB : 0 ≤ C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by positivity
  exact tip_mm_zetaB hbt hvc hv hM hρ hρ0 ha0.le hσ hD3 hD2 hB hm hΦd hcirc hb'

/-- **`eq:L-scaled-tip` of Lemma L.3a for an abstract multiplier symbol, in norm form**
(`circle_hyps_gen` + `tip_mm_scaled_zetaB`): radius `ρ = ε² d`, `σ ≥ c_s d`. -/
theorem tip_average_scaled_gen (BR : BoxRows Sym Grow Srow Erow) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo)
    (hB0 : 0 ≤ B0) (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleBase κ a N μ j Φ Eh Tm KS KE →
      Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) → btOf κ ((j : ℝ) / (2 * a)) ≤ B0 →
      TipHyp (tipG (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a)))
        (tipF (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a))) r Mt Nt →
      0 ≤ B1 → IntegrableOn (fun v => Tm v / v ^ 2) (Ioo 0 1) → IntegrableOn Eh (Ioo 0 1) →
      (∀ v ∈ Ioc (0 : ℝ) v0, |Tm v| ≤ B1 * v ^ 2) →
      ∀ {vc Mc d ε cs : ℝ} {m : ℕ},
        0 < vc → vc ≤ 2 * π * Real.tanh (π * btOf κ ((j : ℝ) / (2 * a))) →
        24 * π * (1 + aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ≤ Mc → 0 < d → 0 < ε →
        ε ^ 2 * d ≤ vc / (64 * Mc) → 2 * (ε ^ 2 * d) < btOf κ ((j : ℝ) / (2 * a)) →
        √Mc * √(ε ^ 2 * d) ≤ ζ0 → 0 ≤ cs →
        cs * d ≤ circleSigma (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Tm Eh →
        max 1 P ≤ (m : ℝ) →
        ∀ {b' : ℂ}, ‖b' - btOf κ ((j : ℝ) / (2 * a))‖ ≤ ε ^ 2 * d / 4 →
          ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) b'‖ ≤
            C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((2 + (√vc / 2 * (ε * √d) / 2)⁻¹) / (1 - 1 / 4)) ^ m *
            Real.exp (a * (circleD3 r Mt Nt (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a)) Eh *
                (√Mc * (ε * √d)) ^ 3 +
              circleD2 v0 B1 K' ((j : ℝ) / (2 * a)) Tm * (√Mc * (ε * √d)) ^ 2) -
              a * cs * d * (√vc / 2 * (ε * √d) / 2) * (1 - 1 / 4)) := by
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', hh⟩ := circle_hyps_gen BR (bt_lo := bt_lo) (B0 := B0)
    (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  refine ⟨C, P, ζ0, K', hC, hP, hζ0, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hsym hlo' hhi hH hB1 hSint hEint hSB vc Mc d ε cs m hvc hv hM hd hε
    hρ0 hρbt hρζ hcs hσ hm b' hb'
  have hρ : 0 < ε ^ 2 * d := mul_pos (pow_pos hε 2) hd
  obtain ⟨hΦd, hD3, hD2, hcirc⟩ := hh hD hsym hlo' hhi hH hB1 hSint hEint hSB hvc hv hM hρ hρ0 hρbt hρζ
  have ha0 : 0 < a := by linarith [hD.ha]
  have hbt : 0 < btOf κ ((j : ℝ) / (2 * a)) := btOf_pos_of_sub_pos hD.hκ
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one hD.ha
  have hB : 0 ≤ C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by positivity
  exact tip_mm_scaled_zetaB hbt hvc hv hM hρ0 hd hε ha0.le hcs hσ hD3 hD2 hB hm hΦd hcirc hb'

/-! ### Axiom guards -/


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rowG_bound_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rowG_bound_gen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.circle_bound_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.circle_bound_gen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.circle_hyps_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.circle_hyps_gen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_gen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_scaled_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_scaled_gen

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.exponent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.exponent_bound


end FormalResearch.ModularBootstrap.Spin.SpinZ
