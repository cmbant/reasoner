module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZCoefMult
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen

/-!
# SPIN-Z Part L (L6): the circle-bound interface `BoxRows` for an abstract coefficient family

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
case (b): "apply `spinnotes:L3a` with the polynomial box symbol `M(q; ζ) = exp(a c P(q; ζ))` of
`spinnotes:K4`(2)-(3)", and `spinning_integer_exact_slope.tex`, Lemmas K.2 (`eq:K18`) and K.4(3).

`SpinZL6CircleGen` proves the circle bound once for any `BoxRows` instance.  This module proves
that every coefficient family of `SpinZCoefMult` (`CoefSym K P gt W`, scale `cs`, harmonic part
`Hh`) with the growth, tip and slit-majorant data of `CoefBox` is an instance
(`coefBoxRows`): the subtracted row `G_k = exp(-a c(Δ) h) F^{(M,k)}` (`coefRow`) with its slit and
edge boundary values (`coefSlitRow`, `coefEdgeRow`); holomorphy, evenness, real symmetry, growth,
boundary limits; `eq:K14` on the strip edge from `coefEdge_eqK14_majorant`; `eq:K15` on the slit
from `coef_eqK15_of_cauchy`; and the tip inversion bound from `coefSlice_inversion` and
`coef_inversion_cost`.  The majorant predicate is `coefSymPred` (`IsEdgeMaj`, `IsSlitMajCauchy` of
the family `Fm Δ`, and `Eh` dominating the edge exponent).

`SpinZL6CircleBox` instantiates `CoefBox` for `P_{K,0}` (`pk0BoxRows`) and `SpinZL6CirclePoly` for
the polynomial family of `spinnotes:K4`(3).  Class: proved, no `K1PosHyp`; conditional on the
majorant hypotheses `coefSymPred`, on `TipHyp` and on the caps in `CircleBase`, as in
`SpinZL6CircleGen`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

variable {K : ℕ} {P : ℂ → ℂ → ℂ} {gt : ℕ → ℂ → ℂ} {W : ℂ → ℝ} {Hh : ℂ → ℂ} {cs : ℝ → ℝ}
  {Fm : ℝ → Fam}

/-! ### Section 1: the hypotheses -/

/-- The data of the circle bound for a coefficient family `P = ∑ gt r q^r` with scale `cs`
(`c = cs Δ`: `c = Δ` for the `Δ`-scaled symbols, `c = 1` for the unscaled ones) and harmonic part
`Hh` (`h = P(q_*)`, or `0`): the coefficient family `CoefSym`; the scale (`0 ≤ cs`, `cs ≤ 1` for
`Δ ≤ 1`, `cs ≤ Δ + 1`, `cs ≤ Cc Δ`); `Hh` holomorphic on `{Re ζ > 0}`, continuous on
`{Re ζ ≥ 0} \ {±i}`, real, `‖Hh‖ ≤ W`; the Wiener-norm growth of `W` (on the caps of `Ω_{b_t}`,
on the strip edge, on the slit); the tip bounds `W, ‖Hh‖ = O(‖ζ‖²)`; and the relation of the
boundary family `Fm Δ` (`Fam` of `SpinZEnclosures`) to `c P`, `c Hh`. -/
structure CoefBox (K : ℕ) (P : ℂ → ℂ → ℂ) (gt : ℕ → ℂ → ℂ) (W : ℂ → ℝ) (Hh : ℂ → ℂ)
    (cs : ℝ → ℝ) (Fm : ℝ → Fam) : Prop where
  sym : CoefSym K P gt W
  cs_nonneg : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ cs Δ
  cs_le_one : ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 → cs Δ ≤ 1
  cs_le_succ : ∀ Δ : ℝ, 0 ≤ Δ → cs Δ ≤ Δ + 1
  cs_le_mul : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ Δ : ℝ, 0 ≤ Δ → cs Δ ≤ Cc * Δ
  H_diff : DifferentiableOn ℂ Hh {ζ : ℂ | 0 < ζ.re}
  H_cont : ContinuousOn Hh ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I})
  H_conj : ∀ {ζ : ℂ}, 0 ≤ ζ.re → Hh (starRingEnd ℂ ζ) = starRingEnd ℂ (Hh ζ)
  H_le_W : ∀ {ζ : ℂ}, 0 ≤ ζ.re → ‖Hh ζ‖ ≤ W ζ
  W_zetaB : ∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
    W (zetaB (aOfBt bt) b) ≤ C * (1 + |b.re|)
  W_edge : ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ s ∈ Ioo (0 : ℝ) 1,
    W (-Complex.I / (s : ℂ)) ≤ C * (1 + edgeU A s)
  W_slit : ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ico (0 : ℝ) 1, W (-Complex.I * (v : ℂ)) ≤ C * (1 + slitX 1 v)
  W_tip : ∃ C : ℝ, 0 < C ∧ ∀ {ζ : ℂ}, 0 ≤ ζ.re → ‖ζ‖ ≤ 1 / 2 → W ζ ≤ C * ‖ζ‖ ^ 2
  H_tip : ∃ C : ℝ, 0 < C ∧ ∀ {ζ : ℂ}, 0 ≤ ζ.re → ‖ζ‖ ≤ 1 / 2 → ‖Hh ζ‖ ≤ C * ‖ζ‖ ^ 2
  fam_edgeP : ∀ Δ : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ,
    (Fm Δ).edgeP s q = ((cs Δ : ℝ) : ℂ) * P (-Complex.I / (s : ℂ)) q
  fam_slitP : ∀ Δ : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ,
    (Fm Δ).slitP v q = ((cs Δ : ℝ) : ℂ) * P (-Complex.I * (v : ℂ)) q
  fam_slitH : ∀ Δ : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1,
    (Fm Δ).slitH v = ((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (v : ℂ))

/-- The majorant hypotheses of the circle bound: `Em` an edge majorant of the family
(`IsEdgeMaj`), `Eh` dominating the strip-edge exponent of the subtracted row, `Tm` a
Cauchy-radius slit majorant (`IsSlitMajCauchy`). -/
def coefSymPred (Fm : ℝ → Fam) (W : ℂ → ℝ) (Hh : ℂ → ℂ) (cs : ℝ → ℝ) (κ Δ : ℝ)
    (Em Eh Tm : ℝ → ℝ) : Prop :=
  IsEdgeMaj (Fm Δ) κ Δ Em ∧
  (∀ s ∈ Ioo (0 : ℝ) 1, max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK) -
    cs Δ * (Hh (-Complex.I / (s : ℂ))).re ≤ Eh s) ∧
  IsSlitMajCauchy (Fm Δ) κ Δ Tm

/-! ### Section 2: the subtracted row `G_k = exp(-a c h) F_k` and its boundary values -/

/-- The harmonically subtracted multiplied row `G_k = exp(-a c(Δ) h) F^{(M,k)}_{Φ,j}` on
`Ω_{b_t}`, `Δ = j/(2a)`. -/
noncomputable def coefRow (P : ℂ → ℂ → ℂ) (Hh : ℂ → ℂ) (cs : ℝ → ℝ) (bt a : ℝ)
    (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (b : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
      Hh (zetaB (aOfBt bt) b))) * coefSlice P cs bt a Φ N μ j k b

/-- The slit boundary value of `G_k`. -/
noncomputable def coefSlitRow (P : ℂ → ℂ → ℂ) (Hh : ℂ → ℂ) (cs : ℝ → ℝ) (bt a : ℝ)
    (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
      Hh (-Complex.I * (slitV bt x : ℂ)))) * coefSlitSlice P cs bt a Φ N μ j k x

/-- The strip-edge boundary value of `G_k` at `u + i/2`. -/
noncomputable def coefEdgeRow (P : ℂ → ℂ → ℂ) (Hh : ℂ → ℂ) (cs : ℝ → ℝ) (bt a : ℝ)
    (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
      Hh (-Complex.I / (edgeS bt u : ℂ)))) *
    multSlice a Φ N μ j k (multCoeff (a * cs ((j : ℝ) / (2 * a)))
      (P (-Complex.I / (edgeS bt u : ℂ)))) ((u : ℂ) + Complex.I / 2)

lemma norm_coefRow (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (b : ℂ) :
    ‖coefRow P Hh cs bt a Φ N μ j k b‖ = Real.exp (-(a * cs ((j : ℝ) / (2 * a)) *
      (Hh (zetaB (aOfBt bt) b)).re)) * ‖coefSlice P cs bt a Φ N μ j k b‖ := by
  unfold coefRow
  rw [norm_mul, norm_exp_neg_mul]

lemma coefRow_differentiableOn (hb : CoefBox K P gt W Hh cs Fm) {bt a : ℝ}
    (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    DifferentiableOn ℂ (coefRow P Hh cs bt a Φ N μ j k) (slitStrip bt) := by
  intro b hbm
  have hζ := zetaB_re_pos hbt hbm
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : DifferentiableAt ℂ (fun b => Hh (zetaB (aOfBt bt) b)) b :=
    (hb.H_diff.differentiableAt (hopen.mem_nhds hζ)).comp b
      (zetaB_differentiableAt_slit hbt hbm)
  have h2 : DifferentiableAt ℂ (fun b => Complex.exp (-(a : ℂ) *
      (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * Hh (zetaB (aOfBt bt) b)))) b :=
    (((differentiableAt_const _).mul h1).const_mul _).cexp
  exact h2.differentiableWithinAt.mul
    (coefSlice_differentiableOn (cs := cs) hb.sym hbt ha hN hN1 hμ hΦ b hbm)

lemma coefRow_neg {bt a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ} (hN : 1 ≤ N) (μ j k : ℕ) (b : ℂ) :
    coefRow P Hh cs bt a Φ N μ j k (-b) = coefRow P Hh cs bt a Φ N μ j k b := by
  unfold coefRow
  rw [zetaB_neg, coefSlice_neg ha hΦ hN]

lemma coefRow_conj (hb : CoefBox K P gt W Hh cs Fm) {bt a : ℝ} (hbt : 0 < bt)
    (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) {b : ℂ} (hbm : b ∈ slitStrip bt) :
    coefRow P Hh cs bt a Φ N μ j k (starRingEnd ℂ b) =
      starRingEnd ℂ (coefRow P Hh cs bt a Φ N μ j k b) := by
  have hζ := zetaB_re_pos hbt hbm
  unfold coefRow
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hbm), hb.H_conj hζ.le,
    coefSlice_conj hb.sym hbt Φ N μ j k hbm, map_mul, ← Complex.exp_conj]
  generalize cs ((j : ℝ) / (2 * a)) = Δ
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal]

lemma coefRow_growth (hb : CoefBox K P gt W Hh cs Fm) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖coefRow P Hh cs bt a Φ N μ j k b‖ ≤
          204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (a * cs ((j : ℝ) / (2 * a)) * C * (1 + |b.re|)) := by
  obtain ⟨CW, hCW, hW⟩ := norm_coefSlice_le (cs := cs) hb.sym hb.cs_nonneg hb.W_zetaB
  obtain ⟨CWz, hCWz, hWz⟩ := hb.W_zetaB
  refine ⟨CW + CWz, by positivity, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hbm => ?_⟩
  have ha0 : 0 < a := by linarith
  have hσ : 0 ≤ cs ((j : ℝ) / (2 * a)) := hb.cs_nonneg _ (by positivity)
  have h1 := hW (j := j) (k := k) hbt ha hN hN1 hμ hΦ hbm
  have h2 : ‖Hh (zetaB (aOfBt bt) b)‖ ≤ CWz * (1 + |b.re|) :=
    (hb.H_le_W (zetaB_re_pos hbt hbm).le).trans (hWz hbt hbm)
  have h3 : -(a * cs ((j : ℝ) / (2 * a)) * (Hh (zetaB (aOfBt bt) b)).re) ≤
      a * cs ((j : ℝ) / (2 * a)) * (CWz * (1 + |b.re|)) := by
    have := (Complex.abs_re_le_norm (Hh (zetaB (aOfBt bt) b)))
    have h4 := (abs_le.mp (this.trans h2)).1
    have hn : 0 ≤ a * cs ((j : ℝ) / (2 * a)) := by positivity
    nlinarith
  rw [norm_coefRow]
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))
  calc Real.exp (-(a * cs ((j : ℝ) / (2 * a)) * (Hh (zetaB (aOfBt bt) b)).re)) *
        ‖coefSlice P cs bt a Φ N μ j k b‖
      ≤ Real.exp (a * cs ((j : ℝ) / (2 * a)) * (CWz * (1 + |b.re|))) *
        (B * Real.exp (a * cs ((j : ℝ) / (2 * a)) * CW * (1 + |b.re|))) :=
        mul_le_mul (Real.exp_le_exp.2 h3) h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = B * Real.exp (a * cs ((j : ℝ) / (2 * a)) * (CW + CWz) * (1 + |b.re|)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-! ### Section 3: boundary limits -/

/-- Boundary limit of `G_k` on the slit: the data of `eq:K15`. -/
lemma coefRow_tendsto_slit (hb : CoefBox K P gt W Hh cs Fm) {bt a : ℝ} (hbt : 0 < bt)
    (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {x : ℝ} (hx : bt < x) :
    Tendsto (coefRow P Hh cs bt a Φ N μ j k) (𝓝[quarterStrip] (x : ℂ))
      (𝓝 (coefSlitRow P Hh cs bt a Φ N μ j k x)) := by
  obtain ⟨hv0, hv1, -, hζ_lim⟩ := zetaB_tendsto_slit_quarter hbt hx
  have hζ₀ := mem_U_slit hv0 hv1
  have h1 := coefSlice_tendsto_of_zetaB (cs := cs) hb.sym (j := j) (k := k) hbt ha hN hN1 hμ hΦ
    (b₀ := (x : ℂ)) (by simp) hζ₀ hζ_lim
  have hζ_within : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] (x : ℂ))
      (𝓝[{ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}]
        (-Complex.I * ((Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hbm
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hbm)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have h2 := (hb.H_cont _ hζ₀).tendsto.comp hζ_within
  have h3 : Tendsto (fun b : ℂ => Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
      Hh (zetaB (aOfBt bt) b)))) (𝓝[quarterStrip] (x : ℂ))
      (𝓝 (Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
        Hh (-Complex.I * ((Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) : ℝ) : ℂ)))))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul h2))
  exact h3.mul h1

/-- Boundary limit of `G_k` on the strip edge. -/
lemma coefRow_tendsto_edge (hb : CoefBox K P gt W Hh cs Fm) {bt a : ℝ} (hbt : 0 < bt)
    (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {u : ℝ} (hu : 0 < u) :
    Tendsto (coefRow P Hh cs bt a Φ N μ j k) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝 (coefEdgeRow P Hh cs bt a Φ N μ j k u)) := by
  obtain ⟨hs0, hs1, -, hζ_lim⟩ := zetaB_tendsto_edge_quarter hbt hu
  have hζ₀ := mem_U_edge hs0 hs1
  have h1 := coefSlice_tendsto_of_zetaB (cs := cs) hb.sym (j := j) (k := k) hbt ha hN hN1 hμ hΦ
    (b₀ := (u : ℂ) + Complex.I / 2)
    (by simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
        zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact le_rfl) hζ₀ hζ_lim
  have hζ_within : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝[{ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}]
        (-Complex.I / ((Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2) : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hbm
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hbm)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have h2 := (hb.H_cont _ hζ₀).tendsto.comp hζ_within
  have h3 : Tendsto (fun b : ℂ => Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
      Hh (zetaB (aOfBt bt) b)))) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝 (Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
        Hh (-Complex.I / ((Real.sinh (π * u) / Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2) : ℝ) : ℂ)))))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul h2))
  exact h3.mul h1

/-! ### Section 4: the boundary estimates `eq:K14`, `eq:K15` -/

/-- **`eq:K14` for the subtracted row on the strip edge**: for an edge majorant `Em`
(`IsEdgeMaj` of the family) and any `Eh` dominating `max(Em, cW - γ) - c Re h` on `(0, 1)`,
`‖G_k(u + i/2)‖ ≤ C_E N² μ a² log(2+a) M[Φ] (1+u)³ exp(a Eh(s(u)))`. -/
lemma coefEdgeRow_bound (hb : CoefBox K P gt W Hh cs Fm) :
    ∃ CE : ℝ, 0 < CE ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Em Eh Tm : ℝ → ℝ},
      coefSymPred Fm W Hh cs κ ((j : ℝ) / (2 * a)) Em Eh Tm → ∀ {u : ℝ}, 0 < u →
        ‖coefEdgeRow P Hh cs (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k u‖ ≤
          CE * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (1 + u) ^ 3 *
          Real.exp (a * Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u)) := by
  obtain ⟨CW, hCW, hW⟩ := hb.W_edge
  refine ⟨2000000 * π ^ 2 * (1 + CW), by positivity, ?_⟩
  intro κ a ha N μ j k hN hN1 hμ hΔ2 hκ Φ hΦ Em Eh Tm hsym u hu
  obtain ⟨hEm, hEh, -⟩ := hsym
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ ≤ 1 := by linarith
  have hσ0 : 0 ≤ cs Δ := hb.cs_nonneg _ hΔ0
  have hσ1 : cs Δ ≤ 1 := hb.cs_le_one _ hΔ0 hΔ1
  have hbt : 0 < btOf κ Δ := btOf_pos_of_sub_pos hκ
  have hA : aOfBt (btOf κ Δ) = AOf κ Δ := rfl
  obtain ⟨hs0, hs1, hsu⟩ : 0 < edgeS (btOf κ Δ) u ∧ edgeS (btOf κ Δ) u < 1 ∧
      edgeU (aOfBt (btOf κ Δ)) (edgeS (btOf κ Δ) u) = u := by
    obtain ⟨h1, h2, h3, -⟩ := zetaB_tendsto_edge_quarter hbt hu
    exact ⟨h1, h2, h3⟩
  set s : ℝ := edgeS (btOf κ Δ) u with hs_def
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hsu' : edgeU (AOf κ Δ) s = u := by rw [← hA]; exact hsu
  have hK14 := coefEdge_eqK14_majorant (cs := cs) hb.sym hb.cs_nonneg (k := k) (s := s) (u := u)
    (Emaj := Em s) ha hu.le hN hN1 hμ hΔ2 hΦ (fun r hr θ hθ => by
      have h1 := hEm s hs r hr θ hθ
      rw [hsu', hb.fam_edgeP Δ s hs] at h1
      exact h1)
  have hWle : W (-Complex.I / (s : ℂ)) ≤ CW * (1 + u) := by
    have := hW (A := AOf κ Δ) (by rw [← hA]; exact aOfBt_nonneg _) s hs
    rwa [hsu'] at this
  have hWnn : 0 ≤ W (-Complex.I / (s : ℂ)) := hb.sym.W_nonneg _
  have h1u : 1 ≤ 1 + u := by linarith
  have hpre : 1 + cs Δ * W (-Complex.I / (s : ℂ)) ≤ (1 + CW) * (1 + u) := by
    have h2 : cs Δ * W (-Complex.I / (s : ℂ)) ≤ 1 * (CW * (1 + u)) :=
      mul_le_mul hσ1 hWle hWnn zero_le_one
    nlinarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hrest : 0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) * M := by positivity
  have hmain : ‖multSlice a Φ N μ j k (multCoeff (a * cs Δ) (P (-Complex.I / (s : ℂ))))
      ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK)) := by
    refine hK14.trans ?_
    have hexp : 0 ≤ Real.exp (a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK)) :=
      (Real.exp_pos _).le
    calc 2000000 * π ^ 2 * (1 + cs Δ * W (-Complex.I / (s : ℂ))) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
          (1 + u) ^ 2 * Real.log (2 + a) *
          Real.exp (a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK)) * M
        = (1 + cs Δ * W (-Complex.I / (s : ℂ))) * (2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (1 + u) ^ 2 * Real.log (2 + a) * M) *
            Real.exp (a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK))) := by ring
      _ ≤ ((1 + CW) * (1 + u)) * (2000000 * π ^ 2 * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (1 + u) ^ 2 * Real.log (2 + a) * M) *
            Real.exp (a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK))) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = _ := by ring
  unfold coefEdgeRow
  rw [← hs_def, norm_mul, norm_exp_neg_mul]
  have hsub : -(a * cs Δ * (Hh (-Complex.I / (s : ℂ))).re) +
      a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK) ≤ a * Eh s := by
    have := hEh s hs
    nlinarith
  calc Real.exp (-(a * cs Δ * (Hh (-Complex.I / (s : ℂ))).re)) *
        ‖multSlice a Φ N μ j k (multCoeff (a * cs Δ) (P (-Complex.I / (s : ℂ))))
          ((u : ℂ) + Complex.I / 2)‖
      ≤ Real.exp (-(a * cs Δ * (Hh (-Complex.I / (s : ℂ))).re)) *
        (2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK))) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = 2000000 * π ^ 2 * (1 + CW) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
        (1 + u) ^ 3 * Real.exp (-(a * cs Δ * (Hh (-Complex.I / (s : ℂ))).re) +
          a * max (Em s) (cs Δ * W (-Complex.I / (s : ℂ)) - gammaK)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by
        gcongr

/-- **`eq:K15` for the subtracted row on the slit**, in the weighted form `eq:F29a` consumes:
`∫_{b_t}^∞ ‖G_k(x + i0)‖ w_8(x) exp(a (12 L_Δ(x) - Tm(v(x)))) dx ≤ C_S (1 + √(k/a)) a² M[Φ]`,
from `coef_eqK15_of_cauchy` (the Cauchy-radius majorant `Tm` of the family). -/
lemma coefSlitRow_bound (hb : CoefBox K P gt W Hh cs Fm) {bt_lo : ℝ}
    (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) → bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {Em Eh Tm : ℝ → ℝ}, Measurable Tm →
      coefSymPred Fm W Hh cs κ ((j : ℝ) / (2 * a)) Em Eh Tm →
      IntegrableOn (fun x : ℝ => ‖coefSlitRow P Hh cs (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)))) (Ioi (btOf κ ((j : ℝ) / (2 * a)))) ∧
      ∫ x in Ioi (btOf κ ((j : ℝ) / (2 * a))),
          ‖coefSlitRow P Hh cs (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC, hK15⟩ := coef_eqK15_of_cauchy (cs := cs) hb.sym hb.cs_nonneg hb.cs_le_one
    hb.W_slit Hh hb.H_cont hlo
  refine ⟨C, hC, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hκ hbt {Φ} hΦ {Em Eh Tm} hTm hsym => ?_⟩
  obtain ⟨hint, hle⟩ := hK15 ha hN hN1 hμ hNμ hΔ hbt hΦ hTm
    (fun v hv q => hb.fam_slitP _ v hv q) (fun v hv => hb.fam_slitH _ v hv) hsym.2.2
  have heq : ∀ x ∈ Ioi (btOf κ ((j : ℝ) / (2 * a))),
      ‖Complex.exp (-(a : ℂ) * (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
          Hh (-Complex.I * (slitV (btOf κ ((j : ℝ) / (2 * a))) x : ℂ)))) *
        coefSlitSlice P cs (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) x) / (1 + x) ^ 8) *
        Real.exp (-a * Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)) =
      ‖coefSlitRow P Hh cs (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k x‖ *
          slitWeight 8 x * Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x -
            Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) := by
    intro x hx
    have hbt0 : 0 < btOf κ ((j : ℝ) / (2 * a)) := btOf_pos_of_sub_pos hκ
    have hx0 : 0 < x := hbt0.trans hx
    rw [← slitW0_div_eq_slitWeight hx0]
    unfold coefSlitRow
    have : Real.exp (a * (12 * spinL ((j : ℝ) / (2 * a)) x - Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))) =
        Real.exp (12 * a * spinL ((j : ℝ) / (2 * a)) x) *
          Real.exp (-a * Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    ring
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq]
  exact hle

/-! ### Section 5: tip inversion -/

/-- **Inversion of the multiplier with the tip Cauchy bound** (`spinnotes:L3a`, "the inverse
coefficients after reinstating the harmonic factor are bounded by `(3/2)^{-k} exp(a K |ζ|²)`",
and summing `(1 + √(k/a)) (2/3)^k`): for `b ∈ Ω_{b_t}` with `‖ζ_{b_t}(b)‖ ≤ 1/2`, if
`‖G_k(b)‖ ≤ R (1 + √(k/a))` for all `k`, then `‖H^{(8,N,μ)}_{Φ,j}(b)‖ ≤ 9 R exp(a K' Δ ‖ζ‖²)`.
The inverse-coefficient bound and the cost of reinstating `h` come from `coef_inversion_cost`
and the tip bounds `W_tip`, `H_tip`; `K' = Cc ((3/2)^K C_W + C_H)`, `cs ≤ Cc Δ`. -/
lemma coef_inversion_bound (hb : CoefBox K P gt W Hh cs Fm) :
    ∃ δ K' : ℝ, 0 < δ ∧ 0 ≤ K' ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖zetaB (aOfBt bt) b‖ ≤ δ → ∀ {R : ℝ},
        (∀ k : ℕ, ‖coefRow P Hh cs bt a Φ N μ j k b‖ ≤ R * (1 + Real.sqrt ((k : ℝ) / a))) →
        ‖h8F a Φ N μ j b‖ ≤
          9 * R * Real.exp (a * (K' * ((j : ℝ) / (2 * a)) * ‖zetaB (aOfBt bt) b‖ ^ 2)) := by
  obtain ⟨CW, hCW, hWt⟩ := hb.W_tip
  obtain ⟨CH, hCH, hHt⟩ := hb.H_tip
  obtain ⟨Cc, hCc, hcsle⟩ := hb.cs_le_mul
  set K0 : ℝ := (3 / 2 : ℝ) ^ K * CW + CH with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K' : ℝ := Cc * K0 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨1 / 2, K', by norm_num, hK'0, ?_⟩
  intro bt a hbt ha N μ j hN hN1 hμ Φ hΦ b hbm hζδ R hR
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  have hσ0 : 0 ≤ cs Δ := hb.cs_nonneg _ hΔ0
  have hσle : cs Δ ≤ Cc * Δ := hcsle _ hΔ0
  set ζ : ℂ := zetaB (aOfBt bt) b with hζdef
  have hζre : 0 < ζ.re := zetaB_re_pos hbt hbm
  have hR0 : 0 ≤ R := by
    have h0 := (norm_nonneg _).trans (hR 0)
    simpa using h0
  have hWζ : W ζ ≤ CW * ‖ζ‖ ^ 2 := hWt hζre.le hζδ
  have hHζ : ‖Hh ζ‖ ≤ CH * ‖ζ‖ ^ 2 := hHt hζre.le hζδ
  have hexpK : Real.exp (a * cs Δ * K0 * ‖ζ‖ ^ 2) ≤ Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : cs Δ * K0 ≤ Cc * Δ * K0 := mul_le_mul_of_nonneg_right hσle hK00
    have h2 : a * (cs Δ * K0) * ‖ζ‖ ^ 2 ≤ a * (Cc * Δ * K0) * ‖ζ‖ ^ 2 := by
      gcongr
    calc a * cs Δ * K0 * ‖ζ‖ ^ 2 = a * (cs Δ * K0) * ‖ζ‖ ^ 2 := by ring
      _ ≤ a * (Cc * Δ * K0) * ‖ζ‖ ^ 2 := h2
      _ = a * (K' * Δ * ‖ζ‖ ^ 2) := by rw [hK']; ring
  have hterm : ∀ k : ℕ, ‖multCoeff (-(a * cs Δ)) (P ζ) k *
      coefSlice P cs bt a Φ N μ j k b‖ ≤
      (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := by
    intro k
    have hG := norm_coefRow (P := P) (Hh := Hh) (cs := cs) bt a Φ N μ j k b
    have hF : ‖coefSlice P cs bt a Φ N μ j k b‖ =
        Real.exp (a * cs Δ * (Hh ζ).re) * ‖coefRow P Hh cs bt a Φ N μ j k b‖ := by
      rw [hG, ← mul_assoc, ← Real.exp_add, show a * cs Δ * (Hh ζ).re +
        -(a * cs Δ * (Hh ζ).re) = 0 by ring, Real.exp_zero, one_mul]
    have hsq : Real.sqrt ((k : ℝ) / a) ≤ (k : ℝ) := by
      rcases Nat.eq_zero_or_pos k with h0 | hk0
      · simp [h0]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        rw [Real.sqrt_le_left (by positivity)]
        rw [div_le_iff₀ ha0]
        nlinarith
    have hRk : ‖coefRow P Hh cs bt a Φ N μ j k b‖ ≤ R * (1 + (k : ℝ)) := by
      refine (hR k).trans ?_
      nlinarith
    have hhre : cs Δ * (Hh ζ).re ≤ cs Δ * (CH * ‖ζ‖ ^ 2) := by
      have h2 : (Hh ζ).re ≤ ‖Hh ζ‖ := Complex.re_le_norm _
      exact mul_le_mul_of_nonneg_left (h2.trans hHζ) hσ0
    have hexp1 : Real.exp (a * cs Δ * (Hh ζ).re) ≤ Real.exp (a * cs Δ * (CH * ‖ζ‖ ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hc := coef_inversion_cost hb.sym hWζ ha0.le hσ0 k
    rw [norm_mul, hF]
    have hexp2 : Real.exp (a * cs Δ * ((3 / 2 : ℝ) ^ K * CW) * ‖ζ‖ ^ 2) *
        Real.exp (a * cs Δ * (CH * ‖ζ‖ ^ 2)) = Real.exp (a * cs Δ * K0 * ‖ζ‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; rw [hK0]; ring
    calc ‖multCoeff (-(a * cs Δ)) (P ζ) k‖ *
          (Real.exp (a * cs Δ * (Hh ζ).re) * ‖coefRow P Hh cs bt a Φ N μ j k b‖)
        ≤ ((2 / 3 : ℝ) ^ k * Real.exp (a * cs Δ * ((3 / 2 : ℝ) ^ K * CW) * ‖ζ‖ ^ 2)) *
          (Real.exp (a * cs Δ * (CH * ‖ζ‖ ^ 2)) * (R * (1 + (k : ℝ)))) := by
          refine mul_le_mul hc (mul_le_mul hexp1 hRk (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * (Real.exp (a * cs Δ * ((3 / 2 : ℝ) ^ K * CW) * ‖ζ‖ ^ 2) *
            Real.exp (a * cs Δ * (CH * ‖ζ‖ ^ 2)))) := by ring
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * Real.exp (a * cs Δ * K0 * ‖ζ‖ ^ 2)) := by
          rw [hexp2]
      _ ≤ (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := by
          gcongr
  have hsum : HasSum (fun k : ℕ => (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) *
      (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)))) (9 * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2)))) :=
    hasSum_two_thirds_one_add.mul_right _
  have hinvsum := coefSlice_inversion (cs := cs) hb.sym (bt := bt) ha hN hN1 hμ (j := j) hΦ hbm.1.le
  have := tsum_of_norm_bounded hsum hterm
  rw [← hinvsum]
  calc _ ≤ 9 * (R * Real.exp (a * (K' * Δ * ‖ζ‖ ^ 2))) := this
    _ = _ := by ring

/-! ### Section 6: a coefficient family as an instance of `BoxRows` -/

/-- **A coefficient family with the data `CoefBox` is an instance of the circle-bound interface
`BoxRows`.**  Consequently `circle_bound_gen`, `circle_hyps_gen`, `tip_average_gen` and
`tip_average_scaled_gen` (`SpinZL6CircleGen`), applied to `coefBoxRows hb`, are the circle bound
of `spinnotes:L3a` and its averaged tip bounds `eq:L-tip-average`, `eq:L-scaled-tip` in norm form,
for the multiplier `M(q; ζ) = exp(a c(Δ) P(q; ζ))`.  The scale enters the `growth` field through
`cs ≤ Δ + 1`. -/
theorem coefBoxRows (hb : CoefBox K P gt W Hh cs Fm) :
    BoxRows (coefSymPred Fm W Hh cs) (coefRow P Hh cs) (coefSlitRow P Hh cs)
      (coefEdgeRow P Hh cs) := by
  refine ⟨fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ =>
      coefRow_differentiableOn hb hbt ha hN hN1 hμ hΦ,
    fun {bt a} ha {Φ} hΦ {N} hN1 μ j k b => coefRow_neg (cs := cs) ha hΦ hN1 μ j k b,
    fun {bt a} hbt Φ N μ j k {b} hbm => coefRow_conj hb hbt Φ N μ j k hbm,
    ?_,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {x} hx =>
      coefRow_tendsto_slit hb hbt ha hN hN1 hμ hΦ hx,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {u} hu =>
      coefRow_tendsto_edge hb hbt ha hN hN1 hμ hΦ hu,
    coefEdgeRow_bound hb, fun {bt_lo} hlo => coefSlitRow_bound hb hlo,
    coef_inversion_bound hb⟩
  obtain ⟨Cg, hCg, hG⟩ := coefRow_growth hb
  refine ⟨Cg, hCg, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hbm =>
    (hG hbt ha hN hN1 hμ hΦ hbm).trans ?_⟩
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ (j : ℝ) / (2 * a) := by positivity
  have h0 : 0 ≤ a * Cg * (1 + |b.re|) := by positivity
  have hle := hb.cs_le_succ _ hΔ0
  have hexp : a * cs ((j : ℝ) / (2 * a)) * Cg * (1 + |b.re|) ≤
      a * (((j : ℝ) / (2 * a)) + 1) * Cg * (1 + |b.re|) := by
    have : a * cs ((j : ℝ) / (2 * a)) ≤ a * (((j : ℝ) / (2 * a)) + 1) :=
      mul_le_mul_of_nonneg_left hle ha0.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hCg.le) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coefBoxRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coefBoxRows

end FormalResearch.ModularBootstrap.Spin.SpinZ
