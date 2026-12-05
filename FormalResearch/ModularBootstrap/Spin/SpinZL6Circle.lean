module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZK1Slit
public import FormalResearch.ModularBootstrap.Spin.SpinZTipJet
public import FormalResearch.ModularBootstrap.Spin.SpinZTipPoisson
public import FormalResearch.ModularBootstrap.Spin.SpinZTipSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZTipMM

/-!
# SPIN-Z Part L (L6): the circle bound of Lemma L.3a for the `P_4` symbol

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a (`spinnotes:L3a`),
proof from "the shifted multiplied slice after subtraction" to "On the circle `|b - b_t| = r`";
`spinning_integer_poincare.tex` (`isl:eq-F29a`), `spinning_integer_exact_slope.tex`
(`eq:K14`, `eq:K15`, `eq:K16`).

This module discharges the norm-form circle hypothesis `hcirc` of `tip_mm_zetaB` /
`tip_mm_scaled_zetaB` (`Spin/SpinZTipMM`) for the `P_4` multiplier: for `b` on `|b - b_t| = ρ`,
`b ≠ b_t + ρ`, with `ζ = ζ_{b_t}(b)`,
`‖H_j(b) e^{12 a L_Δ(b)}‖ ≤ B (1 + (Re ζ)⁻¹)^P exp(a(-σ Re ζ + D₃ ‖ζ‖³ + D₂ ‖ζ‖²))`.

Chain (paper line → Lean):
* subtracted row `G_k = e^{-aΔh_4} F^{(M_4,k)}` (`rowG`): holomorphy, evenness, real symmetry,
  linear growth, boundary limits on slit and edge (`rowG_differentiableOn`, `rowG_neg`, `rowG_conj`,
  `rowG_growth`, `rowG_tendsto_slit`, `rowG_tendsto_edge`);
* `eq:K14` on the edge and `eq:K15` on the slit for the subtracted row (`edgeRow_bound`,
  `slitRow_bound`, from `spinZ_eqK14_majorant` and `spinZ_eqK15_of_trial`);
* `isl:eq-F29a` applied to `G_k` with `S = Tm ∘ v`, `E = Eh ∘ s` (`rowG_bound`, from
  `spinZ_eqF29a`), `Bs^m Be^{1-m} ≤ max(Bs, Be)`;
* exact inversion and the tip Cauchy bound `(3/2)^{-k} exp(a K' Δ |ζ|²)`, `Σ (2/3)^k (1 + k) = 9`
  (`h8F_bound_of_rows`, from `p4MultSlice_inversion`, `p4_tip_jet`, `p4_tip_inversion_cost`);
* the exponent `12 Re L_Δ + V ≤ -σ Re ζ + D₃ |ζ|³ + D₂ |ζ|²` (`exponent_bound`, from
  `twelve_uOrig_add_re_spinLC`, `tipC1_eq`, `tipW_taylor` = `eq:L29a`, `tip_poisson_expansion`
  = `eq:L30`);
* assembly (`circle_bound`, `circle_hyps`) and the maximum-modulus step (`tip_average_p4`,
  `tip_average_scaled_p4`, from `tip_mm_zetaB`, `tip_mm_scaled_zetaB`);
* bridges to the small-spin inputs (`EhOf`, `edge_dom_EhOf`, `circleSigma_ge`,
  `circleD2_le_sqrt`).

Class: proved, conditional on the explicit hypothesis structure `CircleData` (the measurable
clamped representatives `Tm`, `Eh` of the `k1_slit`, `k1_edge` witnesses with their linear caps,
as in the K.4 clamping wrapper), on `TipHyp` at `(A, Δ)` (`exists_tipHyp`; uniform near `(1,0)` by
`tip_uniform`) and on `K1PosHyp` (`SpinZEnclosures.k1_pos`).  No named enclosure is used beyond
those carried by `CircleData` and `K1PosHyp`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the subtracted row `G_k = exp(-a Δ h_4) F_k` -/

lemma p4DataHat_h_continuousOn (hk : K1PosHyp) :
    ContinuousOn (fun ζ => (p4DataHat ζ).h)
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_continuousOn
  intro ζ hζ
  have hne : 1 - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 := by
    have h := (p4DataHat ζ).w_mul_qs_ne_one
      (norm_p4DataHat_w_lt_one_closed hk hζ.1 (fun h => hζ.2 (Or.inl h))
        (fun h => hζ.2 (Or.inr h))) (norm_p4DataHat_qs_le_one hζ.1)
    exact sub_ne_zero.mpr h.symm
  have h1 := (hg1 ζ hζ).mul (hqs ζ hζ)
  have hnum := (hw ζ hζ).mul (hqs ζ hζ)
  have hden := (continuousWithinAt_const (b := (1 : ℂ))).sub hnum
  have hA := (hA4 ζ hζ).mul ((hnum.div hden hne).sub (hnum.div (hden.pow 2) (pow_ne_zero 2 hne)))
  have h2 := (hg2 ζ hζ).mul (((hqs ζ hζ).pow 2).sub
    (((continuousWithinAt_const (b := (2 : ℂ))).mul (hqs ζ hζ)).mul (hqs ζ hζ)))
  have h3 := (hg3 ζ hζ).mul (((hqs ζ hζ).pow 3).sub
    (((continuousWithinAt_const (b := (3 : ℂ))).mul ((hqs ζ hζ).pow 2)).mul (hqs ζ hζ)))
  exact ((h1.add hA).add h2).add h3

lemma p4DataHat_h_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    (p4DataHat (starRingEnd ℂ ζ)).h = starRingEnd ℂ (p4DataHat ζ).h := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_conj_fields hζ
  unfold P4Data.h P4Data.P
  rw [hg1, hA4, hw, hg2, hg3, hqs]
  simp [map_add, map_mul, map_sub, map_div₀, map_pow, map_ofNat]


/-- The harmonically subtracted `P_4`-multiplied row `G_k = exp(-a Δ h_4) F^{(M_4, k)}_{Φ, j}` on
`Ω_{b_t}`, `Δ = j / (2a)` (`spinnotes:L3a`, "harmonic subtraction `Δ h`"). -/
noncomputable def rowG (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (b : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      (p4DataHat (zetaB (aOfBt bt) b)).h)) * p4MultSlice bt a Φ N μ j k b

lemma norm_exp_neg_mul (a Δ : ℝ) (h : ℂ) :
    ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * h))‖ = Real.exp (-(a * Δ * h.re)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

lemma rowG_differentiableOn (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    DifferentiableOn ℂ (rowG bt a Φ N μ j k) (slitStrip bt) := by
  intro b hb
  have hζ := zetaB_re_pos hbt hb
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : DifferentiableAt ℂ (fun b => (p4DataHat (zetaB (aOfBt bt) b)).h) b :=
    ((h4Hat_differentiableOn hk).differentiableAt (hopen.mem_nhds hζ)).comp b
      (zetaB_differentiableAt_slit hbt hb)
  have h2 : DifferentiableAt ℂ (fun b => Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      (p4DataHat (zetaB (aOfBt bt) b)).h))) b :=
    (((differentiableAt_const _).mul h1).const_mul _).cexp
  exact h2.differentiableWithinAt.mul (p4MultSlice_differentiableOn hk hbt ha hN hN1 hμ hΦ b hb)

lemma rowG_neg {bt a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ}
    (hN : 1 ≤ N) (μ j k : ℕ) (b : ℂ) :
    rowG bt a Φ N μ j k (-b) = rowG bt a Φ N μ j k b := by
  unfold rowG
  rw [zetaB_neg, p4MultSlice_neg ha hΦ hN]

lemma rowG_conj (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ)
    {b : ℂ} (hb : b ∈ slitStrip bt) :
    rowG bt a Φ N μ j k (starRingEnd ℂ b) = starRingEnd ℂ (rowG bt a Φ N μ j k b) := by
  have hζ := zetaB_re_pos hbt hb
  unfold rowG
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), p4DataHat_h_conj hζ.le,
    p4MultSlice_conj hk hbt Φ N μ j k hb, map_mul, ← Complex.exp_conj]
  generalize (j : ℝ) / (2 * a) = Δ
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal]

lemma norm_rowG (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (b : ℂ) :
    ‖rowG bt a Φ N μ j k b‖ = Real.exp (-(a * ((j : ℝ) / (2 * a)) *
      (p4DataHat (zetaB (aOfBt bt) b)).h.re)) * ‖p4MultSlice bt a Φ N μ j k b‖ := by
  unfold rowG
  rw [norm_mul, norm_exp_neg_mul]

lemma rowG_growth (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖rowG bt a Φ N μ j k b‖ ≤
          204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (a * ((j : ℝ) / (2 * a)) * C * (1 + |b.re|)) := by
  obtain ⟨CW, hCW, hW⟩ := norm_p4MultSlice_le hk
  obtain ⟨Ch, hCh, hh⟩ := norm_h4Hat_zetaB_le hk
  refine ⟨CW + Ch, by positivity, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hb => ?_⟩
  have ha0 : 0 < a := by linarith
  have hΔ : 0 ≤ (j : ℝ) / (2 * a) := by positivity
  have h1 := hW (j := j) (k := k) hbt ha hN hN1 hμ hΦ hb
  have h2 := hh hbt hb
  have h3 : -(a * ((j : ℝ) / (2 * a)) * (p4DataHat (zetaB (aOfBt bt) b)).h.re) ≤
      a * ((j : ℝ) / (2 * a)) * (Ch * (1 + |b.re|)) := by
    have := (Complex.abs_re_le_norm (p4DataHat (zetaB (aOfBt bt) b)).h)
    have h4 := (abs_le.mp (this.trans h2)).1
    have hn : 0 ≤ a * ((j : ℝ) / (2 * a)) := by positivity
    nlinarith
  rw [norm_rowG]
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))
  calc Real.exp (-(a * ((j : ℝ) / (2 * a)) * (p4DataHat (zetaB (aOfBt bt) b)).h.re)) *
        ‖p4MultSlice bt a Φ N μ j k b‖
      ≤ Real.exp (a * ((j : ℝ) / (2 * a)) * (Ch * (1 + |b.re|))) *
        (B * Real.exp (a * ((j : ℝ) / (2 * a)) * CW * (1 + |b.re|))) :=
        mul_le_mul (Real.exp_le_exp.2 h3) h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = B * Real.exp (a * ((j : ℝ) / (2 * a)) * (CW + Ch) * (1 + |b.re|)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring


/-! ### Section 2: boundary values of the subtracted row -/

/-- Inverse strip-edge chart: `s(u) = sinh(π u) / √(A + cosh²(π u))`, `A = sinh²(π b_t)`. -/
noncomputable def edgeS (bt u : ℝ) : ℝ :=
  Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2)

/-- The slit boundary value of `G_k`: `exp(-a Δ h_4(-i v(x))) F^{(M_4,k)}(x + i0)`. -/
noncomputable def slitRow (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) * (p4Slit (slitV bt x)).h)) *
    p4SlitSlice bt a Φ N μ j k x

/-- The strip-edge boundary value of `G_k` at `u + i/2`. -/
noncomputable def edgeRow (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) * (p4Edge (edgeS bt u)).h)) *
    multSlice a Φ N μ j k (multCoeff (a * ((j : ℝ) / (2 * a))) (p4Edge (edgeS bt u)).P)
      ((u : ℂ) + Complex.I / 2)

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

/-- Boundary limit of `G_k` on the slit: the data of `eq:K15`. -/
lemma rowG_tendsto_slit (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {x : ℝ} (hx : bt < x) :
    Tendsto (rowG bt a Φ N μ j k) (𝓝[quarterStrip] (x : ℂ)) (𝓝 (slitRow bt a Φ N μ j k x)) := by
  obtain ⟨hv0, hv1, -, hζ_lim⟩ := zetaB_tendsto_slit_quarter hbt hx
  have hζ₀ := mem_U_slit hv0 hv1
  have h1 := p4MultSlice_tendsto_of_zetaB (j := j) (k := k) hk hbt ha hN hN1 hμ hΦ
    (b₀ := (x : ℂ)) (by simp) hζ₀ hζ_lim
  have hζ_within : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] (x : ℂ))
      (𝓝[{ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}] (-Complex.I * ((Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have h2 := ((p4DataHat_h_continuousOn hk) _ hζ₀).tendsto.comp hζ_within
  have h3 : Tendsto (fun b : ℂ => Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      (p4DataHat (zetaB (aOfBt bt) b)).h))) (𝓝[quarterStrip] (x : ℂ))
      (𝓝 (Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
        (p4DataHat (-Complex.I * ((Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) : ℝ) : ℂ))).h)))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul h2))
  have h4 := h3.mul h1
  rw [p4DataHat_slit hv0.le hv1] at h4
  exact h4

/-- Boundary limit of `G_k` on the strip edge. -/
lemma rowG_tendsto_edge (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {u : ℝ} (hu : 0 < u) :
    Tendsto (rowG bt a Φ N μ j k) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝 (edgeRow bt a Φ N μ j k u)) := by
  obtain ⟨hs0, hs1, -, hζ_lim⟩ := zetaB_tendsto_edge_quarter hbt hu
  have hζ₀ := mem_U_edge hs0 hs1
  have h1 := p4MultSlice_tendsto_of_zetaB (j := j) (k := k) hk hbt ha hN hN1 hμ hΦ
    (b₀ := (u : ℂ) + Complex.I / 2)
    (by simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
        zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact le_rfl) hζ₀ hζ_lim
  have hζ_within : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝[{ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}]
        (-Complex.I / ((Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2) : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have h2 := ((p4DataHat_h_continuousOn hk) _ hζ₀).tendsto.comp hζ_within
  have h3 : Tendsto (fun b : ℂ => Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      (p4DataHat (zetaB (aOfBt bt) b)).h))) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝 (Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
        (p4DataHat (-Complex.I / ((Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2) : ℝ) : ℂ))).h)))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul h2))
  have h4 := h3.mul h1
  rw [p4DataHat_edge hs0 hs1] at h4
  exact h4


/-! ### Section 3: the boundary estimates `eq:K14`, `eq:K15` for the subtracted row -/

lemma btOf_pos_of_sub_pos {κ Δ : ℝ} (hκ : 0 < κ - 2 * Δ) : 0 < btOf κ Δ := by
  unfold btOf
  rw [max_eq_right hκ.le]
  exact Real.sqrt_pos.mpr (by linarith)

/-- **`eq:K14` for the subtracted row on the strip edge** (`spinnotes:K1`(2) with the harmonic
subtraction of `spinnotes:L3a`): for an edge majorant `Em` (`IsEdgeMaj`) and any `Eh` dominating
`max(Em, ΔW - γ) - Δ Re h_4` on `(0, 1)`,
`‖G_k(u + i/2)‖ ≤ C_E N² μ a² log(2+a) M[Φ] (1+u)³ exp(a Eh(s(u)))`. -/
lemma edgeRow_bound (hk : K1PosHyp) :
    ∃ CE : ℝ, 0 < CE ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Em Eh : ℝ → ℝ},
      IsEdgeMaj (p4Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Em →
      (∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) (((j : ℝ) / (2 * a)) * (p4Edge s).W - gammaK) -
        ((j : ℝ) / (2 * a)) * (p4Edge s).h.re ≤ Eh s) →
      ∀ {u : ℝ}, 0 < u →
        ‖edgeRow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k u‖ ≤
          CE * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (1 + u) ^ 3 *
          Real.exp (a * Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u)) := by
  obtain ⟨CW, hCW, hW⟩ := p4Edge_W_le_edgeU hk
  refine ⟨2000000 * π ^ 2 * (1 + CW), by positivity, ?_⟩
  intro κ a ha N μ j k hN hN1 hμ hΔ2 hκ Φ hΦ Em Eh hEm hEh u hu
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ ≤ 1 := by linarith
  have hbt : 0 < btOf κ Δ := btOf_pos_of_sub_pos hκ
  have hA : aOfBt (btOf κ Δ) = AOf κ Δ := rfl
  obtain ⟨hs0, hs1, hsu⟩ : 0 < edgeS (btOf κ Δ) u ∧ edgeS (btOf κ Δ) u < 1 ∧
      edgeU (aOfBt (btOf κ Δ)) (edgeS (btOf κ Δ) u) = u := by
    obtain ⟨h1, h2, h3, -⟩ := zetaB_tendsto_edge_quarter hbt hu
    exact ⟨h1, h2, h3⟩
  set s : ℝ := edgeS (btOf κ Δ) u with hs_def
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hsu' : edgeU (AOf κ Δ) s = u := by rw [← hA]; exact hsu
  have hU := mem_U_edge hs0 hs1
  have hw : ‖(p4Edge s).w‖ < 1 := by
    rw [← p4DataHat_edge hs0 hs1]
    exact norm_p4DataHat_w_lt_one_closed hk hU.1 (fun h => hU.2 (Or.inl h)) (fun h => hU.2 (Or.inr h))
  have hqs : ‖(p4Edge s).qs‖ ≤ 1 := by
    rw [← p4DataHat_edge hs0 hs1]
    exact norm_p4DataHat_qs_le_one hU.1
  have hK14 := spinZ_eqK14_majorant (k := k) (p4Edge s) hw hqs (u := u) (Emaj := Em s) ha hu.le hN hN1 hμ
    hΔ2 hΦ (fun r hr θ hθ => by
      have h1 := hEm s hs r hr θ hθ
      rw [hsu'] at h1
      dsimp only [p4Fam] at h1
      exact h1)
  have hWle : (p4Edge s).W ≤ CW * (1 + u) := by
    have := hW (A := AOf κ Δ) (by rw [← hA]; exact aOfBt_nonneg _) s hs
    rwa [hsu'] at this
  have hWnn : 0 ≤ (p4Edge s).W := (tsum_nonneg fun _ => norm_nonneg _).trans
    ((p4Edge s).tsum_norm_taylorCoeff_le_W hw hqs)
  have h1u : 1 ≤ 1 + u := by linarith
  have hpre : 1 + Δ * (p4Edge s).W ≤ (1 + CW) * (1 + u) := by
    have h2 : Δ * (p4Edge s).W ≤ 1 * (CW * (1 + u)) := mul_le_mul hΔ1 hWle hWnn zero_le_one
    nlinarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hrest : 0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) * M := by positivity
  have hmain : ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (a * max (Em s) (Δ * (p4Edge s).W - gammaK)) := by
    refine hK14.trans ?_
    have hexp : 0 ≤ Real.exp (a * max (Em s) (Δ * (p4Edge s).W - gammaK)) := (Real.exp_pos _).le
    calc 2000000 * π ^ 2 * (1 + Δ * (p4Edge s).W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * max (Em s) (Δ * (p4Edge s).W - gammaK)) * M
        = (1 + Δ * (p4Edge s).W) * (2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (1 + u) ^ 2 * Real.log (2 + a) * M) * Real.exp (a * max (Em s) (Δ * (p4Edge s).W - gammaK))) := by ring
      _ ≤ ((1 + CW) * (1 + u)) * (2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (1 + u) ^ 2 * Real.log (2 + a) * M) * Real.exp (a * max (Em s) (Δ * (p4Edge s).W - gammaK))) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = _ := by ring
  unfold edgeRow
  rw [← hs_def, norm_mul, norm_exp_neg_mul]
  have hsub : -(a * Δ * (p4Edge s).h.re) + a * max (Em s) (Δ * (p4Edge s).W - gammaK) ≤ a * Eh s := by
    have := hEh s hs
    nlinarith
  calc Real.exp (-(a * Δ * (p4Edge s).h.re)) *
        ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((u : ℂ) + Complex.I / 2)‖
      ≤ Real.exp (-(a * Δ * (p4Edge s).h.re)) *
        (2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (a * max (Em s) (Δ * (p4Edge s).W - gammaK))) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = 2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (-(a * Δ * (p4Edge s).h.re) +
          a * max (Em s) (Δ * (p4Edge s).W - gammaK)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by
        gcongr


lemma slitW0_div_eq_slitWeight {x : ℝ} (hx : 0 < x) :
    slitW0 x / (1 + x) ^ 8 = slitWeight 8 x := by
  unfold slitW0 slitWeight
  rw [abs_of_pos hx, div_div]
  congr 1
  rw [show (1 : ℝ) + 8 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- **`eq:K15` for the subtracted row on the slit**, in the weighted form `eq:F29a` consumes:
`∫_{b_t}^∞ ‖G_k(x + i0)‖ w_8(x) exp(a (12 L_Δ(x) - Tm(v(x)))) dx ≤ C_S (1 + √(k/a)) a² M[Φ]`. -/
lemma slitRow_bound (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) → bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Tm : ℝ → ℝ}, Measurable Tm →
      IsSlitMajTrial (p4Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Tm →
      IntegrableOn (fun x : ℝ => ‖slitRow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)))) (Ioi (btOf κ ((j : ℝ) / (2 * a)))) ∧
      ∫ x in Ioi (btOf κ ((j : ℝ) / (2 * a))), ‖slitRow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC, hK15⟩ := spinZ_eqK15_of_trial hk hlo
  refine ⟨C, hC, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hκ hbt {Φ} hΦ {Tm} hTm htrial => ?_⟩
  obtain ⟨hint, hle⟩ := hK15 ha hN hN1 hμ hNμ hΔ hκ hbt hΦ hTm htrial
  have heq : ∀ x ∈ Ioi (btOf κ ((j : ℝ) / (2 * a))),
      ‖Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
          (p4Slit (slitV (btOf κ ((j : ℝ) / (2 * a))) x)).h)) *
        p4SlitSlice (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) x) / (1 + x) ^ 8) *
        Real.exp (-a * Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)) =
      ‖slitRow (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) := by
    intro x hx
    have hbt0 : 0 < btOf κ ((j : ℝ) / (2 * a)) := btOf_pos_of_sub_pos hκ
    have hx0 : 0 < x := hbt0.trans hx
    rw [← slitW0_div_eq_slitWeight hx0]
    unfold slitRow
    have : Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x - Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) =
        Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) x) *
          Real.exp (-a * Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    ring
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq]
  exact hle


/-! ### Section 4: the weighted Poisson--Jensen bound for the row (`eq:F29a`) -/

/-- The data of the circle bound for the `P_4` symbol at the tip `b_t = b_t(κ, Δ)`, `Δ = j/(2a)`:
the test function `Φ ∈ SpinTestClass a`, an edge majorant `Em` (`IsEdgeMaj`, as supplied by
`SpinZEnclosures.k1_edge`), a trial-radius slit majorant `Tm` (`IsSlitMajTrial`, as supplied by
`k1_slit`), measurable representatives `Tm`, `Eh` with the linear caps of the clamped witnesses
(`KS`, `KE`), and `Eh` dominating the strip-edge exponent of the subtracted row. -/
structure CircleData (κ a : ℝ) (N μ j : ℕ) (Φ : ℝ × ℝ → ℝ) (Em Eh Tm : ℝ → ℝ) (KS KE : ℝ) : Prop where
  ha : 100 ≤ a
  hN : 6 ∣ N
  hN1 : 1 ≤ N
  hμ : 1 ≤ μ
  hNμ : (N + μ : ℝ) ≤ a
  hΔ : (j : ℝ) / (2 * a) ≤ 2 / 25
  hκ : 0 < κ - 2 * ((j : ℝ) / (2 * a))
  hΦ : SpinTestClass a Φ
  hEm : IsEdgeMaj (p4Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Em
  hTm : IsSlitMajTrial (p4Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Tm
  hTm_meas : Measurable Tm
  hEh_meas : Measurable Eh
  hEh_dom : ∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) (((j : ℝ) / (2 * a)) * (p4Edge s).W - gammaK) -
    ((j : ℝ) / (2 * a)) * (p4Edge s).h.re ≤ Eh s
  hKS : 0 ≤ KS
  hKE : 0 ≤ KE
  hS_cap : ∀ x : ℝ, btOf κ ((j : ℝ) / (2 * a)) < x →
    |Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)| ≤ KS * (1 + |x|)
  hE_cap : ∀ u : ℝ, 0 < u → |Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u)| ≤ KE * (1 + |u|)

lemma measurable_slitV (bt : ℝ) : Measurable (slitV bt) := by
  unfold slitV; fun_prop

lemma measurable_edgeS (bt : ℝ) : Measurable (edgeS bt) := by
  unfold edgeS; fun_prop

lemma log_two_add_ge_one {a : ℝ} (ha : 100 ≤ a) : 1 ≤ Real.log (2 + a) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith


/-- **The row estimate of `spinnotes:L3a`** (`isl:eq-F29a` applied to `G_k` with the `eq:K14`,
`eq:K15` boundary data): for `b ∈ Ω_{b_t}` with `‖ζ‖ ≤ Z`,
`‖G_k(b)‖ ≤ C (1 + (Re ζ)⁻¹)^P (1 + √(k/a)) N² μ a² log(2+a) M[Φ] exp(a V(b))`,
where `V = slitHarmonicExt ... ζ` is the harmonic extension of `-12 L_Δ + Tm` on the slit and of
`Eh` on the strip edge. The constants depend only on `(bt_lo, B0, Z)`. -/
theorem rowG_bound (hk : K1PosHyp) {bt_lo B0 Z : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0) (hZ : 0 < Z) :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
      ∀ {κ a : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE : ℝ},
      CircleData κ a N μ j Φ Em Eh Tm KS KE →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) → btOf κ ((j : ℝ) / (2 * a)) ≤ B0 →
      ∀ {b : ℂ}, b ∈ slitStrip (btOf κ ((j : ℝ) / (2 * a))) →
        ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ≤ Z →
        ‖rowG (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k b‖ ≤
          C * (1 + (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b).re⁻¹) ^ P *
            ((1 + Real.sqrt ((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) *
            Real.exp (a * slitHarmonicExt (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a))
              (fun x => Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))
              (fun u => Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u))
              (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b)) := by
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := spinZ_eqF29a B0 Z 3 8 hB0 hZ (by norm_num) (by norm_num)
  obtain ⟨CE, hCE, hE⟩ := edgeRow_bound hk
  obtain ⟨CS, hCS, hS⟩ := slitRow_bound hk hlo
  obtain ⟨Cg, hCg, hG⟩ := rowG_growth hk
  have hCm : 0 < max CS CE := lt_max_of_lt_left hCS
  refine ⟨CF * max CS CE, PF, by positivity, hPF, ?_⟩
  intro κ a N μ j k Φ Em Eh Tm KS KE hD hlo' hhi b hb hZb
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
  have hgrowthK : ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ slitStrip bt, ‖rowG bt a Φ N μ j k w‖ ≤
      Real.exp (K * (1 + |w.re|)) := by
    set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * M with hB
    have hlog : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left 1 B)
    refine ⟨Real.log (max 1 B) + a * Δ * Cg, by positivity, fun w hw => ?_⟩
    have h1 := hG (j := j) (k := k) hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ hw
    have hB_le : B ≤ Real.exp (Real.log (max 1 B)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B))]
      exact le_max_right 1 B
    have hlog_le : Real.log (max 1 B) ≤ Real.log (max 1 B) * (1 + |w.re|) :=
      le_mul_of_one_le_right hlog (by linarith [abs_nonneg w.re])
    refine h1.trans ?_
    calc B * Real.exp (a * Δ * Cg * (1 + |w.re|))
        ≤ Real.exp (Real.log (max 1 B)) * Real.exp (a * Δ * Cg * (1 + |w.re|)) :=
          mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 B) + a * Δ * Cg * (1 + |w.re|)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((Real.log (max 1 B) + a * Δ * Cg) * (1 + |w.re|)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
  obtain ⟨K, hK0, hK⟩ := hgrowthK
  obtain ⟨hint, hle⟩ := hS (j := j) (k := k) hD.ha hD.hN hD.hN1 hD.hμ hD.hNμ hΔ1 hD.hκ hlo' hD.hΦ
    hD.hTm_meas hD.hTm
  have hedge : ∀ u : ℝ, 0 < u → ‖edgeRow bt a Φ N μ j k u‖ ≤ Be * (1 + u) ^ (3 : ℝ) *
      Real.exp (a * Eh (edgeS bt u)) := by
    intro u hu
    have h1 := hE (j := j) (k := k) hD.ha hD.hN hD.hN1 hD.hμ hD.hΔ hD.hκ hD.hΦ hD.hEm
      hD.hEh_dom hu
    have h3 : (1 + u) ^ (3 : ℝ) = (1 + u) ^ 3 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h3]
    exact h1
  have hmain := hF hbt hhi (a := a) (Δ := Δ) (Bs := Bs) (Be := Be) (K := K) (KS := KS) (KE := KE)
    hΔ0 hBs0 hBe0 hK0 hD.hKS hD.hKE (S := fun x => Tm (slitV bt x)) (E := fun u => Eh (edgeS bt u))
    (hD.hTm_meas.comp (measurable_slitV bt)) (hD.hEh_meas.comp (measurable_edgeS bt))
    hD.hS_cap hD.hE_cap (h := rowG bt a Φ N μ j k) (h_slit := slitRow bt a Φ N μ j k)
    (h_edge := edgeRow bt a Φ N μ j k)
    (rowG_differentiableOn hk hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ)
    (fun b _ => rowG_neg (by linarith [hD.ha]) hD.hΦ hD.hN1 μ j k b)
    (fun b hb => rowG_conj hk hbt Φ N μ j k hb) hK
    (fun x hx => rowG_tendsto_slit hk hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ hx)
    (fun u hu => rowG_tendsto_edge hk hbt hD.ha hD.hN hD.hN1 hD.hμ hD.hΦ hu)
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
  calc ‖rowG bt a Φ N μ j k b‖
      ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bs ^ m * Be ^ (1 - m) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ) := hmain
    _ = CF * (1 + ζ.re⁻¹) ^ PF * (Bs ^ m * Be ^ (1 - m)) * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ) := by ring
    _ ≤ CF * (1 + ζ.re⁻¹) ^ PF * Bmax * Real.exp (a * slitHarmonicExt (aOfBt bt) Δ
          (fun x => Tm (slitV bt x)) (fun u => Eh (edgeS bt u)) ζ) := by
        gcongr
    _ = _ := by rw [hBmax]; ring


/-! ### Section 5: inversion with the Cauchy bound `(3/2)^{-k} exp(a K |ζ|²)` -/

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

/-- **Inversion of `M_4` with the tip Cauchy bound** (`spinnotes:L3a`: "the inverse coefficients
after reinstating the harmonic factor are bounded by `(3/2)^{-k} exp(a K |ζ|²)`", and summing
`(1 + √(k/a)) (3/2)^{-k}`): there are `δ > 0`, `K' ≥ 0` such that for `b ∈ Ω_{b_t}` with
`‖ζ_{b_t}(b)‖ ≤ δ`, if `‖G_k(b)‖ ≤ R (1 + √(k/a))` for all `k`, then
`‖H^{(8,N,μ)}_{Φ,j}(b)‖ ≤ 9 R exp(a K' Δ ‖ζ‖²)`. -/
theorem h8F_bound_of_rows (hk : K1PosHyp) :
    ∃ δ K' : ℝ, 0 < δ ∧ 0 ≤ K' ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖zetaB (aOfBt bt) b‖ ≤ δ → ∀ {R : ℝ},
        (∀ k : ℕ, ‖rowG bt a Φ N μ j k b‖ ≤ R * (1 + Real.sqrt ((k : ℝ) / a))) →
        ‖h8F a Φ N μ j b‖ ≤
          9 * R * Real.exp (a * (K' * ((j : ℝ) / (2 * a)) * ‖zetaB (aOfBt bt) b‖ ^ 2)) := by
  obtain ⟨δ1, C1, hδ1, hC1, hjet⟩ := p4_tip_jet
  obtain ⟨δ2, K', hδ2, hK', hinv⟩ := p4_tip_inversion_cost
  refine ⟨min δ1 δ2, K', lt_min hδ1 hδ2, hK', ?_⟩
  intro bt a hbt ha N μ j hN hN1 hμ Φ hΦ b hb hζδ R hR
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
  have hζre : 0 < ζ.re := zetaB_re_pos hbt hb
  have hζ1 : ‖ζ‖ ≤ δ1 := hζδ.trans (min_le_left _ _)
  have hζ2 : ‖ζ‖ ≤ δ2 := hζδ.trans (min_le_right _ _)
  have hw : ‖(p4DataHat ζ).w‖ ≤ 1 / 2 := (hjet ζ hζre.le hζ1).1
  have hρw : (3 / 2 : ℝ) * ‖(p4DataHat ζ).w‖ < 1 := by linarith
  have hcoef : ∀ k : ℕ, ‖multCoeff (-(a * Δ)) (p4DataHat ζ).P k‖ ≤
      (3 / 2 : ℝ)⁻¹ ^ k * Real.exp (a * (-(Δ * (p4DataHat ζ).h.re) + K' * Δ * ‖ζ‖ ^ 2)) := by
    intro k
    have hM : ∀ θ : ℝ, (((-Δ : ℝ) : ℂ) * (p4DataHat ζ).P (((3 / 2 : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I))).re ≤ -(Δ * (p4DataHat ζ).h.re) + K' * Δ * ‖ζ‖ ^ 2 := by
      intro θ
      have hq : ‖((3 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 3 / 2 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]; norm_num
      have h1 := hinv ζ hζre.le hζ2 _ hq Δ hΔ0
      have h2 : -(((Δ : ℂ) * ((p4DataHat ζ).P (((3 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          (p4DataHat ζ).h)).re) ≤ K' * Δ * ‖ζ‖ ^ 2 :=
        (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h1)
      have h3 : (((-Δ : ℝ) : ℂ) * (p4DataHat ζ).P (((3 / 2 : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I))).re =
          -(Δ * (p4DataHat ζ).h.re) - ((Δ : ℂ) * ((p4DataHat ζ).P (((3 / 2 : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I)) - (p4DataHat ζ).h)).re := by
        simp only [Complex.ofReal_neg, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
        ring
      rw [h3]
      linarith
    have := (p4DataHat ζ).norm_multCoeff_mul_cauchy_disc (a := a) (Δ := -Δ) (ρ := 3 / 2)
      (M := -(Δ * (p4DataHat ζ).h.re) + K' * Δ * ‖ζ‖ ^ 2) ha0.le (by norm_num) hρw hM k
    rwa [mul_neg] at this
  have hterm : ∀ k : ℕ, ‖multCoeff (-(a * Δ)) (p4DataHat ζ).P k * p4MultSlice bt a Φ N μ j k b‖ ≤
      (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := by
    intro k
    have hG := norm_rowG bt a Φ N μ j k b
    have hF : ‖p4MultSlice bt a Φ N μ j k b‖ =
        Real.exp (a * Δ * (p4DataHat ζ).h.re) * ‖rowG bt a Φ N μ j k b‖ := by
      rw [hG, ← mul_assoc, ← Real.exp_add, show a * Δ * (p4DataHat ζ).h.re +
        -(a * Δ * (p4DataHat ζ).h.re) = 0 by ring, Real.exp_zero, one_mul]
    have hsq : Real.sqrt ((k : ℝ) / a) ≤ (k : ℝ) := by
      rcases Nat.eq_zero_or_pos k with h0 | hk0
      · simp [h0]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        rw [Real.sqrt_le_left (by positivity)]
        rw [div_le_iff₀ ha0]
        nlinarith
    have hRk : ‖rowG bt a Φ N μ j k b‖ ≤ R * (1 + (k : ℝ)) := by
      refine (hR k).trans ?_
      have hR0 : 0 ≤ R := by
        have h0 := (norm_nonneg _).trans (hR 0)
        simpa using h0
      nlinarith
    rw [norm_mul, hF]
    have hc := hcoef k
    rw [inv_pow] at hc
    calc ‖multCoeff (-(a * Δ)) (p4DataHat ζ).P k‖ *
          (Real.exp (a * Δ * (p4DataHat ζ).h.re) * ‖rowG bt a Φ N μ j k b‖)
        ≤ ((3 / 2 : ℝ) ^ k)⁻¹ * Real.exp (a * (-(Δ * (p4DataHat ζ).h.re) + K' * Δ * ‖ζ‖ ^ 2)) *
          (Real.exp (a * Δ * (p4DataHat ζ).h.re) * (R * (1 + (k : ℝ)))) := by
          refine mul_le_mul hc (mul_le_mul_of_nonneg_left hRk (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := by
          rw [← inv_pow, show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num]
          have : Real.exp (a * (-(Δ * (p4DataHat ζ).h.re) + K' * Δ * ‖ζ‖ ^ 2)) *
              Real.exp (a * Δ * (p4DataHat ζ).h.re) = Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (2 / 3 : ℝ) ^ k * Real.exp (a * (-(Δ * (p4DataHat ζ).h.re) + K' * Δ * ‖ζ‖ ^ 2)) *
              (Real.exp (a * Δ * (p4DataHat ζ).h.re) * (R * (1 + (k : ℝ))))
              = (2 / 3 : ℝ) ^ k * (Real.exp (a * (-(Δ * (p4DataHat ζ).h.re) + K' * Δ * ‖ζ‖ ^ 2)) *
                Real.exp (a * Δ * (p4DataHat ζ).h.re)) * (R * (1 + (k : ℝ))) := by ring
            _ = _ := by rw [this]; ring
  have hsum : HasSum (fun k : ℕ => (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) *
      (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)))) (9 * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)))) :=
    hasSum_two_thirds_one_add.mul_right _
  have hinvsum := p4MultSlice_inversion hk hbt ha hN hN1 hμ (j := j) hΦ hb
  have := tsum_of_norm_bounded hsum hterm
  rw [← hinvsum]
  calc _ ≤ 9 * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := this
    _ = _ := by ring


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

/-- **The circle bound of Lemma L.3a** (`spinnotes:L3a`, the `hcirc` hypothesis of
`tip_mm_zetaB`) for the `P_4` symbol: constants `C, P, ζ₀, K'` depending only on
`(bt_lo, B0, r, v₀)` (and the tip data `r, M, N` through `ζ₀`) such that for every instance with
`CircleData`, `TipHyp` and `b ∈ Ω_{b_t}` with `‖ζ_{b_t}(b)‖ ≤ ζ₀`,
`‖H_j(b) e^{12 a L_Δ(b)}‖ ≤ C T (1 + (Re ζ)⁻¹)^P exp(a(-σ Re ζ + D₃ ‖ζ‖³ + D₂ ‖ζ‖²))`,
`T = N² μ a² log(2+a) M[Φ]`. -/
theorem circle_bound (hk : K1PosHyp) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0)
    (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleData κ a N μ j Φ Em Eh Tm KS KE →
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
  obtain ⟨δinv, K', hδ, hK', hinv⟩ := h8F_bound_of_rows hk
  set ζ0 : ℝ := min (min (r / 2) (v0 / 2)) δinv with hζ0
  have hζ0pos : 0 < ζ0 := lt_min (lt_min (by linarith) (by linarith)) hδ
  obtain ⟨C0, P, hC0, hP, hrow⟩ := rowG_bound hk hlo hB0 hζ0pos
  refine ⟨9 * C0, P, ζ0, K', by positivity, hP, hζ0pos, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hlo' hhi hH hB1 hSint hEint hSB b hb hre hn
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
  have hrowk : ∀ k : ℕ, ‖rowG bt a Φ N μ j k b‖ ≤ R * (1 + Real.sqrt ((k : ℝ) / a)) := by
    intro k
    have h1 := hrow (k := k) hD hlo' hhi hb hn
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


/-! ### Section 8: composition with the maximum-modulus step (`tip_mm_zetaB`) -/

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

/-- **The hypotheses of `tip_mm_zetaB` / `tip_mm_scaled_zetaB` for the `P_4` tip row**
(`circle_bound` on the circle `|b - b_t| = ρ` of the chart data `(vc, Mc, ρ)` of `zetaB_chart`,
`√Mc √ρ ≤ ζ₀`): holomorphy of `tipRow` on the closed disc, `D₃, D₂ ≥ 0`, and the norm-form circle
bound `hcirc` with `B = C T`. -/
theorem circle_hyps (hk : K1PosHyp) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0)
    (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleData κ a N μ j Φ Em Eh Tm KS KE →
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
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', hcirc⟩ := circle_bound hk (bt_lo := bt_lo) (B0 := B0)
    (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  refine ⟨C, P, ζ0, K', hC, hP, hζ0, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hlo' hhi hH hB1 hSint hEint hSB vc Mc ρ hvc hv hM hρ hρ0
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
  have h := hcirc hD hlo' hhi hH hB1 hSint hEint hSB hbmem (lt_of_le_of_lt (abs_nonneg _) hre) (hzn.trans hρζ)
  refine h.trans (le_of_eq ?_)
  ring


/-- **`eq:L-tip-average` of Lemma L.3a for the `P_4` symbol, in norm form**
(`circle_hyps` + `tip_mm_zetaB`): with the chart data `(vc, Mc, ρ)` of `zetaB_chart`
(`√Mc √ρ ≤ ζ₀`) and `σ ≥ 0`, for every `m ≥ max(1, P)` and `|b' - b_t| ≤ ρ/4`,
`‖H_j(b') e^{12 a L_Δ(b')}‖ ≤ C T ((2 + η⁻¹)/(3/4))^m
  exp(a(D₃ (√Mc √ρ)³ + D₂ (√Mc √ρ)²) - a σ η (3/4))`, `η = (√vc/2)(√ρ/2)`. -/
theorem tip_average_p4 (hk : K1PosHyp) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo) (hB0 : 0 ≤ B0)
    (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleData κ a N μ j Φ Em Eh Tm KS KE →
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
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', hh⟩ := circle_hyps hk (bt_lo := bt_lo) (B0 := B0)
    (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  refine ⟨C, P, ζ0, K', hC, hP, hζ0, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hlo' hhi hH hB1 hSint hEint hSB vc Mc ρ m hvc hv hM hρ hρ0
    hρbt hρζ hσ hm b' hb'
  obtain ⟨hΦd, hD3, hD2, hcirc⟩ := hh hD hlo' hhi hH hB1 hSint hEint hSB hvc hv hM hρ hρ0 hρbt hρζ
  have ha0 : 0 < a := by linarith [hD.ha]
  have hbt : 0 < btOf κ ((j : ℝ) / (2 * a)) := btOf_pos_of_sub_pos hD.hκ
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one hD.ha
  have hB : 0 ≤ C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by positivity
  exact tip_mm_zetaB hbt hvc hv hM hρ hρ0 ha0.le hσ hD3 hD2 hB hm hΦd hcirc hb'

/-- **`eq:L-scaled-tip` of Lemma L.3a for the `P_4` symbol, in norm form**
(`circle_hyps` + `tip_mm_scaled_zetaB`): radius `ρ = ε² d`, `σ ≥ c_s d`. -/
theorem tip_average_scaled_p4 (hk : K1PosHyp) {bt_lo B0 r Mt Nt v0 : ℝ} (hlo : 0 < bt_lo)
    (hB0 : 0 ≤ B0) (hr : 0 < r) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) :
    ∃ C P ζ0 K' : ℝ, 0 < C ∧ 0 ≤ P ∧ 0 < ζ0 ∧ 0 ≤ K' ∧
      ∀ {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE B1 : ℝ},
      CircleData κ a N μ j Φ Em Eh Tm KS KE →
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
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', hh⟩ := circle_hyps hk (bt_lo := bt_lo) (B0 := B0)
    (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  refine ⟨C, P, ζ0, K', hC, hP, hζ0, hK', ?_⟩
  intro κ a N μ j Φ Em Eh Tm KS KE B1 hD hlo' hhi hH hB1 hSint hEint hSB vc Mc d ε cs m hvc hv hM hd hε
    hρ0 hρbt hρζ hcs hσ hm b' hb'
  have hρ : 0 < ε ^ 2 * d := mul_pos (pow_pos hε 2) hd
  obtain ⟨hΦd, hD3, hD2, hcirc⟩ := hh hD hlo' hhi hH hB1 hSint hEint hSB hvc hv hM hρ hρ0 hρbt hρζ
  have ha0 : 0 < a := by linarith [hD.ha]
  have hbt : 0 < btOf κ ((j : ℝ) / (2 * a)) := btOf_pos_of_sub_pos hD.hκ
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one hD.ha
  have hB : 0 ≤ C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by positivity
  exact tip_mm_scaled_zetaB hbt hvc hv hM hρ0 hd hε ha0.le hcs hσ hD3 hD2 hB hm hΦd hcirc hb'


/-! ### Section 9: bridges to the small-spin inputs (`SpinZSmallSpinInputs`) -/

/-- The strip-edge exponent excess of `SpinZEnclosures.k1_edge`: `(E_eff - Δ Re h_4 + Δ r_*)_+ - Δ r_*`
for the edge majorant `Em`. -/
noncomputable def EhOf (Δ : ℝ) (Em : ℝ → ℝ) (s : ℝ) : ℝ :=
  max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s)

/-- `EhOf` dominates the strip-edge exponent of the subtracted row (the field `hEh_dom` of
`CircleData`). -/
lemma edge_dom_EhOf (Δ : ℝ) (Em : ℝ → ℝ) (s : ℝ) :
    max (Em s) (Δ * (p4Edge s).W - gammaK) - Δ * (p4Edge s).h.re ≤ EhOf Δ Em s := by
  unfold EhOf edgeG
  have h1 : ((p4Fam Δ).edgeH s).re = Δ * (p4Edge s).h.re := by
    simp [p4Fam, Complex.mul_re]
  have h2 : (p4Fam Δ).edgeW s = Δ * (p4Edge s).W := rfl
  rw [h1, h2]
  have := le_max_right 0 (max (Em s) (Δ * (p4Edge s).W - gammaK) - Δ * (p4Edge s).h.re +
    Δ * rStar (edgeU0 s))
  linarith

/-- The small-spin margin `12 C₁^eff ≤ -c` of `SpinZEnclosures` (`k1_edge`, `k1_slit` with
`k4a_quad`, as assembled in `smallSpin_L6iii_inputs`) is `σ ≥ c` for `circleSigma`. -/
lemma circleSigma_ge {κ Δ c : ℝ} {Em Tm : ℝ → ℝ}
    (h : szF12 κ Δ + 2 / π * (∫ s in (0 : ℝ)..1,
        (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s))) +
      2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ -c) :
    c ≤ circleSigma (btOf κ Δ) Δ Tm (EhOf Δ Em) := by
  unfold circleSigma
  have e1 : (∫ s in Ioo (0 : ℝ) 1, EhOf Δ Em s) =
      ∫ s in (0 : ℝ)..1, (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) -
        Δ * rStar (edgeU0 s)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rfl
  have e2 : (∫ v in Ioo (0 : ℝ) 1, Tm v / v ^ 2) = ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [e1, e2]
  have h12 : szF12 κ Δ = 12 * szC1 (btOf κ Δ) Δ := rfl
  rw [h12] at h
  linarith

/-- The small-spin reduction of `D₂ = O(√d)` (`smallSpin_D2_le`) for `circleD2`:
if `B_S := B₁ + ∫ Tm/v² ≤ c₁ Δ²`, `Tm ≥ 0`, `0 ≤ Δ ≤ 1`, then
`D₂ ≤ max(6/v₀², 1) (c₁ + K') √(δ + Δ²)`. -/
lemma circleD2_le_sqrt {v0 B1 K' Δ δ c1 : ℝ} {Tm : ℝ → ℝ} (hv0 : 0 < v0) (hK' : 0 ≤ K')
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hδ : 0 ≤ δ) (hc1 : 0 ≤ c1)
    (hTm0 : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm v) (hB1 : 0 ≤ B1)
    (hBS : B1 + ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ c1 * Δ ^ 2) :
    circleD2 v0 B1 K' Δ Tm ≤ max (6 / v0 ^ 2) 1 * (c1 + K') * √(δ + Δ ^ 2) := by
  have e : (∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2) = ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [abs_of_nonneg (hTm0 v hv)]
  have hM1 : 1 ≤ max (6 / v0 ^ 2) 1 := le_max_right _ _
  have hM6 : 6 / v0 ^ 2 ≤ max (6 / v0 ^ 2) 1 := le_max_left _ _
  have hI : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2 :=
    integral_nonneg fun v => by positivity
  have hBS' : B1 + ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2 ≤ c1 * Δ ^ 2 := by rw [e]; exact hBS
  have hsq : Δ ≤ √(δ + Δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hΔ2 : Δ ^ 2 ≤ Δ := by nlinarith
  have hBnn : 0 ≤ B1 + ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2 := by positivity
  unfold circleD2
  have h1 : 6 / v0 ^ 2 * (B1 + ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2) ≤
      max (6 / v0 ^ 2) 1 * (c1 * Δ ^ 2) :=
    (mul_le_mul_of_nonneg_right hM6 hBnn).trans (mul_le_mul_of_nonneg_left hBS' (by linarith))
  have h2 : max (6 / v0 ^ 2) 1 * (c1 * Δ ^ 2) ≤ max (6 / v0 ^ 2) 1 * (c1 * Δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ2 hc1) (by linarith)
  have h3 : K' * Δ ≤ max (6 / v0 ^ 2) 1 * (K' * Δ) := by nlinarith [mul_nonneg hK' hΔ0]
  calc _ ≤ max (6 / v0 ^ 2) 1 * (c1 * Δ) + max (6 / v0 ^ 2) 1 * (K' * Δ) := by linarith
    _ = max (6 / v0 ^ 2) 1 * (c1 + K') * Δ := by ring
    _ ≤ max (6 / v0 ^ 2) 1 * (c1 + K') * √(δ + Δ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rowG_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowG_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h8F_bound_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h8F_bound_of_rows

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.exponent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exponent_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circle_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.circle_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circle_hyps

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_p4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average_p4

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_average_scaled_p4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_average_scaled_p4

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.circleSigma_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleSigma_ge

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.circleD2_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circleD2_le_sqrt

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edge_dom_EhOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_dom_EhOf

end FormalResearch.ModularBootstrap.Spin.SpinZ
