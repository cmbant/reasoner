module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZK1Slit
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen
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

The symbol-independent part of the chain (`BoxRows`, `rowG_bound_gen`, `circle_bound_gen`,
`circle_hyps_gen`, `tip_average_gen`, `tip_average_scaled_gen`, `exponent_bound`, `tipRow`,
`circleSigma`, `circleD3`, `circleD2`) lives in `SpinZL6CircleGen`; this module proves that the `P_4`
symbol is an instance (`p4BoxRows`, from `p4Sym`, `CircleData.toBase`, `CircleData.toSym`) and
re-derives the `P_4` statements `rowG_bound`, `circle_bound`, `circle_hyps`, `tip_average_p4`,
`tip_average_scaled_p4` from it.  The polynomial box symbol `P_{K,0}` is `SpinZL6CircleBox`.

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

/-- The slit boundary value of `G_k`: `exp(-a Δ h_4(-i v(x))) F^{(M_4,k)}(x + i0)`. -/
noncomputable def slitRow (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) * (p4Slit (slitV bt x)).h)) *
    p4SlitSlice bt a Φ N μ j k x

/-- The strip-edge boundary value of `G_k` at `u + i/2`. -/
noncomputable def edgeRow (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) * (p4Edge (edgeS bt u)).h)) *
    multSlice a Φ N μ j k (multCoeff (a * ((j : ℝ) / (2 * a))) (p4Edge (edgeS bt u)).P)
      ((u : ℂ) + Complex.I / 2)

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

/-! ### Section 4a: the `P_4` instance of the symbol interface `BoxRows` -/

/-- The majorant hypotheses of the `P_4` circle bound (`SpinZEnclosures.k1_edge`, `k1_slit`):
`Em` an edge majorant, `Eh` dominating the strip-edge exponent of the subtracted row, `Tm` a
trial-radius slit majorant. -/
def p4Sym (κ Δ : ℝ) (Em Eh Tm : ℝ → ℝ) : Prop :=
  IsEdgeMaj (p4Fam Δ) κ Δ Em ∧
  (∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) (Δ * (p4Edge s).W - gammaK) - Δ * (p4Edge s).h.re ≤ Eh s) ∧
  IsSlitMajTrial (p4Fam Δ) κ Δ Tm

lemma CircleData.toBase {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE : ℝ}
    (h : CircleData κ a N μ j Φ Em Eh Tm KS KE) : CircleBase κ a N μ j Φ Eh Tm KS KE :=
  ⟨h.ha, h.hN, h.hN1, h.hμ, h.hNμ, h.hΔ, h.hκ, h.hΦ, h.hTm_meas, h.hEh_meas, h.hKS, h.hKE,
    h.hS_cap, h.hE_cap⟩

lemma CircleData.toSym {κ a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS KE : ℝ}
    (h : CircleData κ a N μ j Φ Em Eh Tm KS KE) : p4Sym κ ((j : ℝ) / (2 * a)) Em Eh Tm :=
  ⟨h.hEm, h.hEh_dom, h.hTm⟩

/-! ### Section 5: inversion with the Cauchy bound `(3/2)^{-k} exp(a K |ζ|²)` -/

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



/-- The `P_4` symbol is an instance of `BoxRows` (`hk : K1PosHyp`). -/
theorem p4BoxRows (hk : K1PosHyp) : BoxRows p4Sym rowG slitRow edgeRow := by
  refine ⟨fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ => rowG_differentiableOn hk hbt ha hN hN1 hμ hΦ,
    fun {bt a} ha {Φ} hΦ {N} hN1 μ j k b => rowG_neg ha hΦ hN1 μ j k b,
    fun {bt a} hbt Φ N μ j k {b} hb => rowG_conj hk hbt Φ N μ j k hb, ?_,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {x} hx =>
      rowG_tendsto_slit hk hbt ha hN hN1 hμ hΦ hx,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {u} hu =>
      rowG_tendsto_edge hk hbt ha hN hN1 hμ hΦ hu, ?_, ?_, h8F_bound_of_rows hk⟩
  · obtain ⟨Cg, hCg, hG⟩ := rowG_growth hk
    refine ⟨Cg, hCg, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hb => (hG hbt ha hN hN1 hμ hΦ hb).trans ?_⟩
    have ha0 : 0 < a := by linarith
    have h0 : 0 ≤ a * Cg * (1 + |b.re|) := by positivity
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [h0])) (by positivity)
  · obtain ⟨CE, hCE, hE⟩ := edgeRow_bound hk
    exact ⟨CE, hCE, fun {κ a} ha {N μ j k} hN hN1 hμ hΔ hκ {Φ} hΦ {Em Eh Tm} hs {u} hu =>
      hE ha hN hN1 hμ hΔ hκ hΦ hs.1 hs.2.1 hu⟩
  · intro bt_lo hlo
    obtain ⟨C, hC, hS⟩ := slitRow_bound hk hlo
    exact ⟨C, hC, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hκ hbt {Φ} hΦ {Em Eh Tm} hTm hs =>
      hS ha hN hN1 hμ hNμ hΔ hκ hbt hΦ hTm hs.2.2⟩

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
  obtain ⟨C, P, hC, hP, h⟩ := rowG_bound_gen (p4BoxRows hk) hlo hB0 hZ
  exact ⟨C, P, hC, hP, fun {κ a N μ j k Φ Em Eh Tm KS KE} hD => h hD.toBase hD.toSym⟩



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
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', h⟩ := circle_bound_gen (p4BoxRows hk) (bt_lo := bt_lo)
    (B0 := B0) (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  exact ⟨C, P, ζ0, K', hC, hP, hζ0, hK', fun {κ a N μ j Φ Em Eh Tm KS KE B1} hD =>
    h hD.toBase hD.toSym⟩


/-! ### Section 8: composition with the maximum-modulus step (`tip_mm_zetaB`) -/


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
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', h⟩ := circle_hyps_gen (p4BoxRows hk) (bt_lo := bt_lo)
    (B0 := B0) (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  exact ⟨C, P, ζ0, K', hC, hP, hζ0, hK', fun {κ a N μ j Φ Em Eh Tm KS KE B1} hD =>
    h hD.toBase hD.toSym⟩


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
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', h⟩ := tip_average_gen (p4BoxRows hk) (bt_lo := bt_lo)
    (B0 := B0) (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  exact ⟨C, P, ζ0, K', hC, hP, hζ0, hK', fun {κ a N μ j Φ Em Eh Tm KS KE B1} hD =>
    h hD.toBase hD.toSym⟩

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
  obtain ⟨C, P, ζ0, K', hC, hP, hζ0, hK', h⟩ := tip_average_scaled_gen (p4BoxRows hk)
    (bt_lo := bt_lo) (B0 := B0) (r := r) (Mt := Mt) (Nt := Nt) (v0 := v0) hlo hB0 hr hv0 hv01
  exact ⟨C, P, ζ0, K', hC, hP, hζ0, hK', fun {κ a N μ j Φ Em Eh Tm KS KE B1} hD =>
    h hD.toBase hD.toSym⟩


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
