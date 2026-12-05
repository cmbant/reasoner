module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZK2
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleCoef
public import FormalResearch.ModularBootstrap.Spin.SpinZTipUnifF

/-!
# SPIN-Z Part L (L6): the circle bound of Lemma L.3a for the polynomial box symbol `P_{K,0}`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
case (b), `κ' ∈ (0.24, κ)`: "place the tip at `b_tip = b'` and apply `spinnotes:L3a` with the
polynomial box symbol `M(q; ζ) = exp(a Q(q; ζ))` of `spinnotes:K4`(2)-(3)", and
`spinning_integer_exact_slope.tex`, Lemma K.2 (`eq:K18`, `P_{K,0}`).

This module instantiates the abstract circle bound `SpinZL6CircleGen` (`BoxRows`), through the
general coefficient-family instance `coefBoxRows` (`SpinZL6CircleCoef`, hypotheses `CoefBox`,
verified for `P_{K,0}` in `pk0CoefBox`), for the zero-slack polynomial family `P_{K,0}` of `SpinZK2` (`pk0P K d coef`, equal to the `K.4`(2) symbol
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

/-- **`P_{K,0}` satisfies the hypotheses `CoefBox` of the abstract circle bound**
(`SpinZL6CircleCoef`): `P = pk0P`, `gt = pk0TildeG`, `W = pk0W`, `Hh = pk0H`, scale `cs = id`,
boundary family `pk0Fam`; the tip bounds are `pk0_tip_inversion_and_reinstatement_cost`. -/
theorem pk0CoefBox {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    CoefBox K (pk0P K d coef) (pk0TildeG K d coef) (pk0W K d coef) (pk0H K d coef)
      (fun Δ => Δ) (pk0Fam K d coef) := by
  obtain ⟨C, hC, hcost⟩ := pk0_tip_inversion_and_reinstatement_cost hK d coef (r₀ := 1 / 2)
    (by norm_num)
  exact ⟨pk0CoefSym hK d coef, fun _ h => h, fun _ _ h => h, fun Δ _ => by linarith,
    ⟨1, zero_le_one, fun Δ _ => by linarith⟩, pk0H_differentiableOn hK d coef,
    pk0H_continuousOn hK d coef, fun hζ => pk0H_conj hK d coef hζ,
    fun hζ => norm_pk0H_le_pk0W hK d coef hζ, pk0W_zetaB_le K d coef,
    pk0W_edge_le_edgeU K d coef, pk0W_slit_le_slitX_one K d coef,
    ⟨C, hC, fun hζ hn => (hcost hζ hn).1⟩,
    ⟨C, hC, fun hζ hn => by
      have := (hcost hζ hn).2.1 (Δ := 1) zero_le_one
      simpa using this⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma norm_pk0Row {K : ℕ} (d : ℕ) (coef : ℕ → ℕ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ)
    (b : ℂ) :
    ‖pk0Row K d coef bt a Φ N μ j k b‖ = Real.exp (-(a * ((j : ℝ) / (2 * a)) *
      (pk0H K d coef (zetaB (aOfBt bt) b)).re)) * ‖pk0MultSlice K d coef bt a Φ N μ j k b‖ :=
  norm_coefRow (cs := fun Δ => Δ) bt a Φ N μ j k b

lemma pk0Row_differentiableOn {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ}
    (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    DifferentiableOn ℂ (pk0Row K d coef bt a Φ N μ j k) (slitStrip bt) :=
  coefRow_differentiableOn (pk0CoefBox hK d coef) hbt ha hN hN1 hμ hΦ

lemma pk0Row_neg {K : ℕ} (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ} (hN : 1 ≤ N) (μ j k : ℕ) (b : ℂ) :
    pk0Row K d coef bt a Φ N μ j k (-b) = pk0Row K d coef bt a Φ N μ j k b :=
  coefRow_neg (P := pk0P K d coef) (Hh := pk0H K d coef) (cs := fun Δ => Δ) ha hΦ hN μ j k b

lemma pk0Row_conj {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (hbt : 0 < bt)
    (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) {b : ℂ} (hb : b ∈ slitStrip bt) :
    pk0Row K d coef bt a Φ N μ j k (starRingEnd ℂ b) =
      starRingEnd ℂ (pk0Row K d coef bt a Φ N μ j k b) :=
  coefRow_conj (pk0CoefBox hK d coef) hbt Φ N μ j k hb

lemma pk0Row_growth {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖pk0Row K d coef bt a Φ N μ j k b‖ ≤
          204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (a * ((j : ℝ) / (2 * a)) * C * (1 + |b.re|)) :=
  coefRow_growth (pk0CoefBox hK d coef)

/-! ### Section 2: boundary limits -/

/-- Boundary limit of `G_k` on the slit: the data of `eq:K15`. -/
lemma pk0Row_tendsto_slit {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {x : ℝ} (hx : bt < x) :
    Tendsto (pk0Row K d coef bt a Φ N μ j k) (𝓝[quarterStrip] (x : ℂ)) (𝓝 (pk0SlitRow K d coef bt a Φ N μ j k x)) :=
  coefRow_tendsto_slit (pk0CoefBox hK d coef) hbt ha hN hN1 hμ hΦ hx

/-- Boundary limit of `G_k` on the strip edge. -/
lemma pk0Row_tendsto_edge {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {u : ℝ} (hu : 0 < u) :
    Tendsto (pk0Row K d coef bt a Φ N μ j k) (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
      (𝓝 (pk0EdgeRow K d coef bt a Φ N μ j k u)) :=
  coefRow_tendsto_edge (pk0CoefBox hK d coef) hbt ha hN hN1 hμ hΦ hu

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
          Real.exp (a * Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) u)) :=
  coefEdgeRow_bound (pk0CoefBox hK d coef)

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
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
  coefSlitRow_bound (pk0CoefBox hK d coef) hlo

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
          9 * R * Real.exp (a * (K' * ((j : ℝ) / (2 * a)) * ‖zetaB (aOfBt bt) b‖ ^ 2)) :=
  coef_inversion_bound (pk0CoefBox hK d coef)

/-! ### Section 5: the box symbol as an instance of `BoxRows` -/

/-- **The polynomial box symbol `P_{K,0}` is an instance of the circle-bound interface
`BoxRows`** (any `K ≥ 1`, degree `d`, real coefficients; no `K1PosHyp`), from the general
`coefBoxRows` (`SpinZL6CircleCoef`) with `cs = id`.  Consequently
`circle_bound_gen`, `circle_hyps_gen`, `tip_average_gen` and `tip_average_scaled_gen`
(`SpinZL6CircleGen`), applied to `pk0BoxRows hK d coef`, are the circle bound of
`spinnotes:L3a`, and its averaged tip bounds `eq:L-tip-average`, `eq:L-scaled-tip` in norm form,
for the box symbol `M(q; ζ) = exp(a Δ P_{K,0}(q; ζ))` of `spinnotes:K4`(2). -/
theorem pk0BoxRows {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    BoxRows (pk0Sym K d coef) (pk0Row K d coef) (pk0SlitRow K d coef) (pk0EdgeRow K d coef) :=
  coefBoxRows (pk0CoefBox hK d coef)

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

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0CoefBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0CoefBox

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.pk0BoxRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.pk0BoxRows

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isSlitMajCauchy_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isSlitMajCauchy_mono

end FormalResearch.ModularBootstrap.Spin.SpinZ
