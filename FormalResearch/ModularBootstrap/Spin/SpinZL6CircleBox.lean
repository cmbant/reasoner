module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZK2
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen
public import FormalResearch.ModularBootstrap.Spin.SpinZTipUnifF

/-!
# SPIN-Z Part L (L6): the circle bound of Lemma L.3a for the polynomial box symbol `P_{K,0}`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
case (b), `κ' ∈ (0.24, κ)`: "place the tip at `b_tip = b'` and apply `spinnotes:L3a` with the
polynomial box symbol `M(q; ζ) = exp(a Q(q; ζ))` of `spinnotes:K4`(2)-(3)", and
`spinning_integer_exact_slope.tex`, Lemma K.2 (`eq:K18`, `P_{K,0}`).

This module instantiates the abstract circle bound `SpinZL6CircleGen` (`BoxRows`) for the
zero-slack polynomial family `P_{K,0}` of `SpinZK2` (`pk0P K d coef`, equal to the `K.4`(2) symbol
`P_{4,0}` for `K = 4`, `d = 2`, `p40Coef`), for every `K ≥ 1`, degree `d` and real coefficients:

* the subtracted row `G_k = exp(-a Δ h_{K,0}) F^{(M_{K,0},k)}` (`pk0Row`) with its slit and edge
  boundary values (`pk0SlitRow`, `pk0EdgeRow`);
* `pk0BoxRows`: the nine row facts (holomorphy, evenness, real symmetry, growth, boundary limits,
  `eq:K14` on the strip edge from `pk0Edge_eqK14_majorant`, `eq:K15` on the slit from
  `pk0_eqK15_of_cauchy`, and the tip inversion bound from `pk0_tip_inversion_and_reinstatement_cost`);
* `circle_bound_box`, `circle_hyps_box`, `tip_average_box`, `tip_average_scaled_box`: the circle
  bound, the hypotheses of `tip_mm_zetaB` and the averaged tip bounds (`eq:L-tip-average`,
  `eq:L-scaled-tip`) for the box symbol, from `CircleBase` and `pk0Sym`.

Class: proved, no `K1PosHyp`/`k1_pos` input (the `P_{K,0}` family carries none); conditional on the
majorant hypotheses `pk0Sym` (`IsEdgeMaj`, `IsSlitMajCauchy` of `pk0Fam`, `Eh` dominating the
edge exponent), on `TipHyp` at `(A, Δ)` and on the caps in `CircleBase`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the subtracted row `G_k = exp(-a Δ h_{K,0}) F_k` and its boundary values -/

/-- The harmonically subtracted `P_{K,0}`-multiplied row `G_k = exp(-a Δ h_{K,0}) F^{(M_{K,0},k)}_{Φ,j}`
on `Ω_{b_t}`, `Δ = j/(2a)`. -/
noncomputable def pk0Row (K d : ℕ) (coef : ℕ → ℕ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) (b : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      pk0H K d coef (zetaB (aOfBt bt) b))) * pk0MultSlice K d coef bt a Φ N μ j k b

/-- The slit boundary value of `G_k`. -/
noncomputable def pk0SlitRow (K d : ℕ) (coef : ℕ → ℕ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      pk0H K d coef (-Complex.I * (slitV bt x : ℂ)))) * pk0SlitSlice K d coef bt a Φ N μ j k x

/-- The strip-edge boundary value of `G_k` at `u + i/2`. -/
noncomputable def pk0EdgeRow (K d : ℕ) (coef : ℕ → ℕ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      pk0H K d coef (-Complex.I / (edgeS bt u : ℂ)))) *
    multSlice a Φ N μ j k (multCoeff (a * ((j : ℝ) / (2 * a)))
      (pk0P K d coef (-Complex.I / (edgeS bt u : ℂ)))) ((u : ℂ) + Complex.I / 2)

/-- The majorant hypotheses of the box circle bound: `Em` an edge majorant of `Δ P_{K,0}`
(`IsEdgeMaj`, `SpinZEnclosures.k2_edge`), `Eh` dominating the strip-edge exponent of the subtracted
row, `Tm` a Cauchy-radius slit majorant (`IsSlitMajCauchy`, `SpinZEnclosures.k2_slit`). -/
def pk0Sym (K d : ℕ) (coef : ℕ → ℕ → ℝ) (κ Δ : ℝ) (Em Eh Tm : ℝ → ℝ) : Prop :=
  IsEdgeMaj (pk0Fam K d coef Δ) κ Δ Em ∧
  (∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK) -
    Δ * (pk0H K d coef (-Complex.I / (s : ℂ))).re ≤ Eh s) ∧
  IsSlitMajCauchy (pk0Fam K d coef Δ) κ Δ Tm

lemma norm_pk0Row {K : ℕ} (d : ℕ) (coef : ℕ → ℕ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ)
    (b : ℂ) :
    ‖pk0Row K d coef bt a Φ N μ j k b‖ = Real.exp (-(a * ((j : ℝ) / (2 * a)) *
      (pk0H K d coef (zetaB (aOfBt bt) b)).re)) * ‖pk0MultSlice K d coef bt a Φ N μ j k b‖ := by
  unfold pk0Row
  rw [norm_mul, norm_exp_neg_mul]

lemma pk0Row_differentiableOn {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ}
    (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    DifferentiableOn ℂ (pk0Row K d coef bt a Φ N μ j k) (slitStrip bt) := by
  intro b hb
  have hζ := zetaB_re_pos hbt hb
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : DifferentiableAt ℂ (fun b => pk0H K d coef (zetaB (aOfBt bt) b)) b :=
    ((pk0H_differentiableOn hK d coef).differentiableAt (hopen.mem_nhds hζ)).comp b
      (zetaB_differentiableAt_slit hbt hb)
  have h2 : DifferentiableAt ℂ (fun b => Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      pk0H K d coef (zetaB (aOfBt bt) b)))) b :=
    (((differentiableAt_const _).mul h1).const_mul _).cexp
  exact h2.differentiableWithinAt.mul
    (pk0MultSlice_differentiableOn hK d coef hbt ha hN hN1 hμ hΦ b hb)

lemma pk0Row_neg {K : ℕ} (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ} (hN : 1 ≤ N) (μ j k : ℕ) (b : ℂ) :
    pk0Row K d coef bt a Φ N μ j k (-b) = pk0Row K d coef bt a Φ N μ j k b := by
  unfold pk0Row
  rw [zetaB_neg, pk0MultSlice_neg d coef ha hΦ hN]

lemma pk0Row_conj {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (hbt : 0 < bt)
    (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) {b : ℂ} (hb : b ∈ slitStrip bt) :
    pk0Row K d coef bt a Φ N μ j k (starRingEnd ℂ b) =
      starRingEnd ℂ (pk0Row K d coef bt a Φ N μ j k b) := by
  have hζ := zetaB_re_pos hbt hb
  unfold pk0Row
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), pk0H_conj hK d coef hζ.le,
    pk0MultSlice_conj hK d coef hbt Φ N μ j k hb, map_mul, ← Complex.exp_conj]
  generalize (j : ℝ) / (2 * a) = Δ
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal]

lemma pk0Row_growth {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖pk0Row K d coef bt a Φ N μ j k b‖ ≤
          204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (a * ((j : ℝ) / (2 * a)) * C * (1 + |b.re|)) := by
  obtain ⟨CW, hCW, hW⟩ := norm_pk0MultSlice_le hK d coef
  obtain ⟨Ch, hCh, hh⟩ := norm_pk0H_zetaB_le hK d coef
  refine ⟨CW + Ch, by positivity, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hb => ?_⟩
  have ha0 : 0 < a := by linarith
  have hΔ : 0 ≤ (j : ℝ) / (2 * a) := by positivity
  have h1 := hW (j := j) (k := k) hbt ha hN hN1 hμ hΦ hb
  have h2 := hh hbt hb
  have h3 : -(a * ((j : ℝ) / (2 * a)) * (pk0H K d coef (zetaB (aOfBt bt) b)).re) ≤
      a * ((j : ℝ) / (2 * a)) * (Ch * (1 + |b.re|)) := by
    have := (Complex.abs_re_le_norm (pk0H K d coef (zetaB (aOfBt bt) b)))
    have h4 := (abs_le.mp (this.trans h2)).1
    have hn : 0 ≤ a * ((j : ℝ) / (2 * a)) := by positivity
    nlinarith
  rw [norm_pk0Row]
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))
  calc Real.exp (-(a * ((j : ℝ) / (2 * a)) * (pk0H K d coef (zetaB (aOfBt bt) b)).re)) *
        ‖pk0MultSlice K d coef bt a Φ N μ j k b‖
      ≤ Real.exp (a * ((j : ℝ) / (2 * a)) * (Ch * (1 + |b.re|))) *
        (B * Real.exp (a * ((j : ℝ) / (2 * a)) * CW * (1 + |b.re|))) :=
        mul_le_mul (Real.exp_le_exp.2 h3) h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = B * Real.exp (a * ((j : ℝ) / (2 * a)) * (CW + Ch) * (1 + |b.re|)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-! ### Section 2: boundary limits -/

/-- Boundary limit of `G_k` on the slit: the data of `eq:K15`. -/
lemma pk0Row_tendsto_slit {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {x : ℝ} (hx : bt < x) :
    Tendsto (pk0Row K d coef bt a Φ N μ j k) (𝓝[quarterStrip] (x : ℂ)) (𝓝 (pk0SlitRow K d coef bt a Φ N μ j k x)) := by
  obtain ⟨hv0, hv1, -, hζ_lim⟩ := zetaB_tendsto_slit_quarter hbt hx
  have hζ₀ := mem_U_slit hv0 hv1
  have h1 := pk0MultSlice_tendsto_of_zetaB hK d coef (j := j) (k := k) hbt ha hN hN1 hμ hΦ
    (b₀ := (x : ℂ)) (by simp) hζ₀ hζ_lim
  have hζ_within : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] (x : ℂ))
      (𝓝[{ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}] (-Complex.I * ((Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have h2 := ((pk0H_continuousOn hK d coef) _ hζ₀).tendsto.comp hζ_within
  have h3 : Tendsto (fun b : ℂ => Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      pk0H K d coef (zetaB (aOfBt bt) b)))) (𝓝[quarterStrip] (x : ℂ))
      (𝓝 (Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
        pk0H K d coef (-Complex.I * ((Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) : ℝ) : ℂ)))))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul h2))
  have h4 := h3.mul h1
  exact h4


/-- Boundary limit of `G_k` on the strip edge. -/
lemma pk0Row_tendsto_edge {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {u : ℝ} (hu : 0 < u) :
    Tendsto (pk0Row K d coef bt a Φ N μ j k) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝 (pk0EdgeRow K d coef bt a Φ N μ j k u)) := by
  obtain ⟨hs0, hs1, -, hζ_lim⟩ := zetaB_tendsto_edge_quarter hbt hu
  have hζ₀ := mem_U_edge hs0 hs1
  have h1 := pk0MultSlice_tendsto_of_zetaB hK d coef (j := j) (k := k) hbt ha hN hN1 hμ hΦ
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
  have h2 := ((pk0H_continuousOn hK d coef) _ hζ₀).tendsto.comp hζ_within
  have h3 : Tendsto (fun b : ℂ => Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
      pk0H K d coef (zetaB (aOfBt bt) b)))) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝 (Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
        pk0H K d coef (-Complex.I / ((Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2) : ℝ) : ℂ)))))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul h2))
  have h4 := h3.mul h1
  exact h4

/-! ### Section 3: the boundary estimates `eq:K14`, `eq:K15` -/

/-- **`eq:K14` for the subtracted box row on the strip edge**: for an edge majorant `Em`
(`IsEdgeMaj` of `Δ P_{K,0}`) and any `Eh` dominating `max(Em, ΔW - γ) - Δ Re h_{K,0}` on `(0, 1)`,
`‖G_k(u + i/2)‖ ≤ C_E N² μ a² log(2+a) M[Φ] (1+u)³ exp(a Eh(s(u)))`. -/
lemma pk0EdgeRow_bound {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ CE : ℝ, 0 < CE ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Em Eh Tm : ℝ → ℝ},
      pk0Sym K d coef κ ((j : ℝ) / (2 * a)) Em Eh Tm → ∀ {u : ℝ}, 0 < u →
        ‖pk0EdgeRow K d coef (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k u‖ ≤
          CE * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (1 + u) ^ 3 *
          Real.exp (a * Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u)) := by
  obtain ⟨CW, hCW, hW⟩ := pk0W_edge_le_edgeU K d coef
  refine ⟨2000000 * π ^ 2 * (1 + CW), by positivity, ?_⟩
  intro κ a ha N μ j k hN hN1 hμ hΔ2 hκ Φ hΦ Em Eh Tm hsym u hu
  obtain ⟨hEm, hEh, -⟩ := hsym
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
  have hK14 := pk0Edge_eqK14_majorant hK d coef (k := k) (s := s) (u := u) (Emaj := Em s) ha hu.le hN
    hN1 hμ hΔ2 hΦ (fun r hr θ hθ => by
      have h1 := hEm s hs r hr θ hθ
      rw [hsu'] at h1
      dsimp only [pk0Fam] at h1
      exact h1)
  have hWle : pk0W K d coef (-Complex.I / (s : ℂ)) ≤ CW * (1 + u) := by
    have := hW (A := AOf κ Δ) (by rw [← hA]; exact aOfBt_nonneg _) s hs
    rwa [hsu'] at this
  have hWnn : 0 ≤ pk0W K d coef (-Complex.I / (s : ℂ)) := pk0W_nonneg K d coef _
  have h1u : 1 ≤ 1 + u := by linarith
  have hpre : 1 + Δ * pk0W K d coef (-Complex.I / (s : ℂ)) ≤ (1 + CW) * (1 + u) := by
    have h2 : Δ * pk0W K d coef (-Complex.I / (s : ℂ)) ≤ 1 * (CW * (1 + u)) := mul_le_mul hΔ1 hWle hWnn zero_le_one
    nlinarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hrest : 0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) * M := by positivity
  have hmain : ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I / (s : ℂ)))) ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK)) := by
    refine hK14.trans ?_
    have hexp : 0 ≤ Real.exp (a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK)) := (Real.exp_pos _).le
    calc 2000000 * π ^ 2 * (1 + Δ * pk0W K d coef (-Complex.I / (s : ℂ))) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK)) * M
        = (1 + Δ * pk0W K d coef (-Complex.I / (s : ℂ))) * (2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (1 + u) ^ 2 * Real.log (2 + a) * M) * Real.exp (a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK))) := by ring
      _ ≤ ((1 + CW) * (1 + u)) * (2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (1 + u) ^ 2 * Real.log (2 + a) * M) * Real.exp (a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK))) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = _ := by ring
  unfold pk0EdgeRow
  rw [← hs_def, norm_mul, norm_exp_neg_mul]
  have hsub : -(a * Δ * (pk0H K d coef (-Complex.I / (s : ℂ))).re) + a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK) ≤ a * Eh s := by
    have := hEh s hs
    nlinarith
  calc Real.exp (-(a * Δ * (pk0H K d coef (-Complex.I / (s : ℂ))).re)) *
        ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P K d coef (-Complex.I / (s : ℂ)))) ((u : ℂ) + Complex.I / 2)‖
      ≤ Real.exp (-(a * Δ * (pk0H K d coef (-Complex.I / (s : ℂ))).re)) *
        (2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK))) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = 2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (-(a * Δ * (pk0H K d coef (-Complex.I / (s : ℂ))).re) +
          a * max (Em s) (Δ * pk0W K d coef (-Complex.I / (s : ℂ)) - gammaK)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by
        gcongr


/-- **`eq:K15` for the subtracted box row on the slit**, in the weighted form `eq:F29a` consumes:
`∫_{b_t}^∞ ‖G_k(x + i0)‖ w_8(x) exp(a (12 L_Δ(x) - Tm(v(x)))) dx ≤ C_S (1 + √(k/a)) a² M[Φ]`,
from `pk0_eqK15_of_cauchy` (the Cauchy-radius majorant `Tm` of `Δ P_{K,0}`). -/
lemma pk0SlitRow_bound {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt_lo : ℝ}
    (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) → bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Em Eh Tm : ℝ → ℝ}, Measurable Tm →
      pk0Sym K d coef κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      IntegrableOn (fun x : ℝ => ‖pk0SlitRow K d coef (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)))) (Ioi (btOf κ ((j : ℝ) / (2 * a)))) ∧
      ∫ x in Ioi (btOf κ ((j : ℝ) / (2 * a))),
          ‖pk0SlitRow K d coef (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC, hK15⟩ := pk0_eqK15_of_cauchy hK d coef hlo
  refine ⟨C, hC, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hκ hbt {Φ} hΦ {Em Eh Tm} hTm hsym => ?_⟩
  obtain ⟨hint, hle⟩ := hK15 ha hN hN1 hμ hNμ hΔ hbt hΦ hTm hsym.2.2
  have heq : ∀ x ∈ Ioi (btOf κ ((j : ℝ) / (2 * a))),
      ‖Complex.exp (-(a : ℂ) * ((((j : ℝ) / (2 * a) : ℝ) : ℂ) *
          pk0H K d coef (-Complex.I * (slitV (btOf κ ((j : ℝ) / (2 * a))) x : ℂ)))) *
        pk0SlitSlice K d coef (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) x) / (1 + x) ^ 8) *
        Real.exp (-a * Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)) =
      ‖pk0SlitRow K d coef (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) := by
    intro x hx
    have hbt0 : 0 < btOf κ ((j : ℝ) / (2 * a)) := btOf_pos_of_sub_pos hκ
    have hx0 : 0 < x := hbt0.trans hx
    rw [← slitW0_div_eq_slitWeight hx0]
    unfold pk0SlitRow
    have : Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x - Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) =
        Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) x) *
          Real.exp (-a * Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    ring
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq]
  exact hle


/-! ### Section 4: tip inversion -/

/-- **Inversion of `M_{K,0}` with the tip Cauchy bound** (`spinnotes:L3a`, "the inverse coefficients
after reinstating the harmonic factor are bounded by `(3/2)^{-k} exp(a K |ζ|²)`", and summing
`(1 + √(k/a)) (2/3)^k`): for `b ∈ Ω_{b_t}` with `‖ζ_{b_t}(b)‖ ≤ 1/2`, if
`‖G_k(b)‖ ≤ R (1 + √(k/a))` for all `k`, then `‖H^{(8,N,μ)}_{Φ,j}(b)‖ ≤ 9 R exp(a K' Δ ‖ζ‖²)`.
The inverse-coefficient bound and the cost of reinstating `h` come from
`pk0_tip_inversion_and_reinstatement_cost` (the tip vanishing to order two of the `P_{K,0}`
coefficients). -/
lemma pk0_inversion_bound {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ δ K' : ℝ, 0 < δ ∧ 0 ≤ K' ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖zetaB (aOfBt bt) b‖ ≤ δ → ∀ {R : ℝ},
        (∀ k : ℕ, ‖pk0Row K d coef bt a Φ N μ j k b‖ ≤ R * (1 + Real.sqrt ((k : ℝ) / a))) →
        ‖h8F a Φ N μ j b‖ ≤
          9 * R * Real.exp (a * (K' * ((j : ℝ) / (2 * a)) * ‖zetaB (aOfBt bt) b‖ ^ 2)) := by
  obtain ⟨C, hC, hcost⟩ := pk0_tip_inversion_and_reinstatement_cost hK d coef
    (r₀ := 1 / 2) (by norm_num)
  set K' : ℝ := (3 / 2 : ℝ) ^ K * C + C with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨1 / 2, K', by norm_num, hK'0, ?_⟩
  intro bt a hbt ha N μ j hN hN1 hμ Φ hΦ b hb hζδ R hR
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
  have hζre : 0 < ζ.re := zetaB_re_pos hbt hb
  obtain ⟨-, hhcost, hinvcost⟩ := hcost hζre.le hζδ
  have hR0 : 0 ≤ R := by
    have h0 := (norm_nonneg _).trans (hR 0)
    simpa using h0
  have hterm : ∀ k : ℕ, ‖multCoeff (-(a * Δ)) (pk0P K d coef ζ) k *
      pk0MultSlice K d coef bt a Φ N μ j k b‖ ≤
      (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := by
    intro k
    have hG := norm_pk0Row (K := K) d coef bt a Φ N μ j k b
    have hF : ‖pk0MultSlice K d coef bt a Φ N μ j k b‖ =
        Real.exp (a * Δ * (pk0H K d coef ζ).re) * ‖pk0Row K d coef bt a Φ N μ j k b‖ := by
      rw [hG, ← mul_assoc, ← Real.exp_add, show a * Δ * (pk0H K d coef ζ).re +
        -(a * Δ * (pk0H K d coef ζ).re) = 0 by ring, Real.exp_zero, one_mul]
    have hsq : Real.sqrt ((k : ℝ) / a) ≤ (k : ℝ) := by
      rcases Nat.eq_zero_or_pos k with h0 | hk0
      · simp [h0]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        rw [Real.sqrt_le_left (by positivity)]
        rw [div_le_iff₀ ha0]
        nlinarith
    have hRk : ‖pk0Row K d coef bt a Φ N μ j k b‖ ≤ R * (1 + (k : ℝ)) := by
      refine (hR k).trans ?_
      nlinarith
    have hhre : Δ * (pk0H K d coef ζ).re ≤ C * Δ * ‖ζ‖ ^ 2 := by
      have h1 := hhcost hΔ0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ0] at h1
      have h2 : (pk0H K d coef ζ).re ≤ ‖pk0H K d coef ζ‖ := Complex.re_le_norm _
      nlinarith [mul_le_mul_of_nonneg_left h2 hΔ0]
    have hexp1 : Real.exp (a * Δ * (pk0H K d coef ζ).re) ≤ Real.exp (a * (C * Δ * ‖ζ‖ ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hc := hinvcost ha0.le hΔ0 k
    rw [norm_mul, hF]
    have hexp2 : Real.exp (a * Δ * ((3 / 2 : ℝ) ^ K * C) * ‖ζ‖ ^ 2) *
        Real.exp (a * (C * Δ * ‖ζ‖ ^ 2)) = Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; rw [hK']; ring
    calc ‖multCoeff (-(a * Δ)) (pk0P K d coef ζ) k‖ *
          (Real.exp (a * Δ * (pk0H K d coef ζ).re) * ‖pk0Row K d coef bt a Φ N μ j k b‖)
        ≤ ((2 / 3 : ℝ) ^ k * Real.exp (a * Δ * ((3 / 2 : ℝ) ^ K * C) * ‖ζ‖ ^ 2)) *
          (Real.exp (a * (C * Δ * ‖ζ‖ ^ 2)) * (R * (1 + (k : ℝ)))) := by
          refine mul_le_mul hc (mul_le_mul hexp1 hRk (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * (Real.exp (a * Δ * ((3 / 2 : ℝ) ^ K * C) * ‖ζ‖ ^ 2) *
            Real.exp (a * (C * Δ * ‖ζ‖ ^ 2)))) := by ring
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := by
          rw [hexp2]
  have hsum : HasSum (fun k : ℕ => (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) *
      (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)))) (9 * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)))) :=
    hasSum_two_thirds_one_add.mul_right _
  have hinvsum := pk0MultSlice_inversion hK d coef (bt := bt) ha hN hN1 hμ (j := j) hΦ hb.1.le
  have := tsum_of_norm_bounded hsum hterm
  rw [← hinvsum]
  calc _ ≤ 9 * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := this
    _ = _ := by ring


/-! ### Section 5: the box symbol as an instance of `BoxRows` -/

/-- **The polynomial box symbol `P_{K,0}` is an instance of the circle-bound interface
`BoxRows`** (any `K ≥ 1`, degree `d`, real coefficients; no `K1PosHyp`).  Consequently
`circle_bound_gen`, `circle_hyps_gen`, `tip_average_gen` and `tip_average_scaled_gen`
(`SpinZL6CircleGen`), applied to `pk0BoxRows hK d coef`, are the circle bound of
`spinnotes:L3a`, and its averaged tip bounds `eq:L-tip-average`, `eq:L-scaled-tip` in norm form,
for the box symbol `M(q; ζ) = exp(a Δ P_{K,0}(q; ζ))` of `spinnotes:K4`(2). -/
theorem pk0BoxRows {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    BoxRows (pk0Sym K d coef) (pk0Row K d coef) (pk0SlitRow K d coef) (pk0EdgeRow K d coef) := by
  refine ⟨fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ =>
      pk0Row_differentiableOn hK d coef hbt ha hN hN1 hμ hΦ,
    fun {bt a} ha {Φ} hΦ {N} hN1 μ j k b => pk0Row_neg d coef ha hΦ hN1 μ j k b,
    fun {bt a} hbt Φ N μ j k {b} hb => pk0Row_conj hK d coef hbt Φ N μ j k hb,
    ?_,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {x} hx =>
      pk0Row_tendsto_slit hK d coef hbt ha hN hN1 hμ hΦ hx,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {u} hu =>
      pk0Row_tendsto_edge hK d coef hbt ha hN hN1 hμ hΦ hu,
    pk0EdgeRow_bound hK d coef, fun {bt_lo} hlo => pk0SlitRow_bound hK d coef hlo,
    pk0_inversion_bound hK d coef⟩
  obtain ⟨Cg, hCg, hG⟩ := pk0Row_growth hK d coef
  refine ⟨Cg, hCg, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hb => (hG hbt ha hN hN1 hμ hΦ hb).trans ?_⟩
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ a * Cg * (1 + |b.re|) := by positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [h0])) (by positivity)

/-! ### Section 6: monotone transport of the slit majorant in `κ` (`spinnotes:L4` (b)(ii)) -/

lemma btOf_mono_of_kappa_le {κ κ' : ℝ} (Δ : ℝ) (h : κ' ≤ κ) : btOf κ' Δ ≤ btOf κ Δ := by
  unfold btOf
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (max_le_max le_rfl (by linarith))
    (by norm_num))

lemma AOf_mono_kappa {κ κ' : ℝ} (Δ : ℝ) (h : κ' ≤ κ) : AOf κ' Δ ≤ AOf κ Δ := by
  unfold AOf
  have hb : 0 ≤ btOf κ' Δ := Real.sqrt_nonneg _
  have h1 : Real.sinh (π * btOf κ' Δ) ≤ Real.sinh (π * btOf κ Δ) :=
    Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left (btOf_mono_of_kappa_le Δ h) Real.pi_pos.le)
  have h0 : 0 ≤ Real.sinh (π * btOf κ' Δ) := Real.sinh_nonneg_iff.2 (by positivity)
  exact pow_le_pow_left₀ h0 h1 2

/-- `y ↦ √(y + c) - √y` is nonincreasing on `y ≥ 0` for `c ≥ 0`. -/
lemma sqrt_add_sub_sqrt_anti {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hpq : p ≤ q) :
    √(q + c) - √q ≤ √(p + c) - √p := by
  rcases hc.eq_or_lt with rfl | hc0
  · simp
  have hq : 0 ≤ q := hp.trans hpq
  have key : ∀ y : ℝ, 0 ≤ y → √(y + c) - √y = c / (√(y + c) + √y) := by
    intro y hy
    have h1 : 0 < √(y + c) + √y := by
      have : 0 < √(y + c) := Real.sqrt_pos.2 (by linarith)
      linarith [Real.sqrt_nonneg y]
    rw [eq_div_iff h1.ne']
    have e1 := Real.sq_sqrt (show 0 ≤ y + c by linarith)
    have e2 := Real.sq_sqrt hy
    nlinarith
  rw [key p hp, key q hq]
  have hpos : 0 < √(p + c) + √p := by
    have : 0 < √(p + c) := Real.sqrt_pos.2 (by linarith)
    linarith [Real.sqrt_nonneg p]
  refine div_le_div_of_nonneg_left hc0.le hpos ?_
  have := Real.sqrt_le_sqrt (show p + c ≤ q + c by linarith)
  have := Real.sqrt_le_sqrt hpq
  linarith

/-- **Monotone transport of a Cauchy-radius slit majorant in `κ`** (`spinnotes:L4` (b)(ii)): for
`κ' ≤ κ` and `Δ ≥ 0`, a majorant `Sm` of the family at `κ` is a majorant at `κ'` with the same
integral.  Reason: `x(v; A)` increases with `κ` while `f_x(u) = 4π(√(x²+Δ+u/2) - √(x²+Δ))`
decreases with `x`, so the penalty at `κ'` is at least the penalty at `κ`. -/
theorem isSlitMajCauchy_mono (F : Fam) {κ κ' Δ : ℝ} {Sm : ℝ → ℝ} (hΔ : 0 ≤ Δ) (hκ : κ' ≤ κ)
    (h : IsSlitMajCauchy F κ Δ Sm) : IsSlitMajCauchy F κ' Δ Sm := by
  intro v hv
  obtain ⟨h0, hu⟩ := h v hv
  refine ⟨h0, fun u hu0 => ?_⟩
  obtain ⟨ρ, hρ, hθ⟩ := hu u hu0
  refine ⟨ρ, hρ, fun θ => ?_⟩
  have h1 := hθ θ
  have hxx : slitX (AOf κ' Δ) v ≤ slitX (AOf κ Δ) v :=
    tipUnif_slitX_mono_A (by unfold AOf; positivity) (AOf_mono_kappa Δ hκ) hv.2 hv.1.le
  have hx0 : 0 ≤ slitX (AOf κ' Δ) v := slitX_nonneg_of_mem
  have hsq : slitX (AOf κ' Δ) v ^ 2 + Δ ≤ slitX (AOf κ Δ) v ^ 2 + Δ := by
    nlinarith
  have hanti := sqrt_add_sub_sqrt_anti (c := u / 2) (by linarith) (by positivity) hsq
  have hπ := Real.pi_pos
  have h3 : 4 * π * (√(slitX (AOf κ Δ) v ^ 2 + Δ + u / 2) - √(slitX (AOf κ Δ) v ^ 2 + Δ)) ≤
      4 * π * (√(slitX (AOf κ' Δ) v ^ 2 + Δ + u / 2) - √(slitX (AOf κ' Δ) v ^ 2 + Δ)) :=
    mul_le_mul_of_nonneg_left hanti (by positivity)
  linarith

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0BoxRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0BoxRows

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isSlitMajCauchy_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isSlitMajCauchy_mono

end FormalResearch.ModularBootstrap.Spin.SpinZ
