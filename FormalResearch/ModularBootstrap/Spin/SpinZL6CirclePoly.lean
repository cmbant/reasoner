module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleCoef
public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierFamily
public import FormalResearch.ModularBootstrap.Spin.SpinZK4Clamp

/-!
# SPIN-Z Part L (L6): the circle bound of Lemma L.3a for the polynomial family `polyFam`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
case (b), `Δ' ∈ [0.0038, 0.072]`: "apply `spinnotes:L3a` with the polynomial box symbol
`M(q; ζ) = exp(a Q(q; ζ))` of `spinnotes:K4`(3)", and `spinning_integer_exact_slope.tex`,
Lemma K.4(3) (the cover of `[0.0038, 0.072]` by boxes with symbols
`P(q; ζ) = ∑_{r=1}^K g_r(ζ) q^r`, `g_r = σ φ_3(ζ) p_r(τ(ζ))`, `h ≡ 0`, `σ = Δ` or `σ = 1`).

This module instantiates `BoxRows` (`SpinZL6CircleGen`) for this family through the general
`coefBoxRows` (`SpinZL6CircleCoef`): the multiplier is `exp(a c(Δ) P_1(q; ζ))` with
`P_1 = multSymbol K d coef 1` (`g_r` at `σ = 1`), `h = 0`, and the scale `c = polyScale`:
`c = Δ` for the `Δ`-scaled symbols (`isDelta = true`) and `c = 1` for the unscaled ones.

**Deviation (unscaled symbols).**  The `inversion` field of `BoxRows` carries the cost
`exp(a K' Δ ‖ζ‖²)`, linear in `Δ`, so a scale `c ≡ 1` (cost `a K ‖ζ‖²·1`) is admissible only on
`Δ ≥ Δ₀ > 0` (as in the paper, where the unscaled boxes lie in `[0.0038, 0.072]`).  For
`isDelta = false` the instance is therefore parametrised by `Δ₀ > 0`: the scale and boundary
family are `polyScale`, `polyFamD`, equal to the unscaled symbol `polyFam K d coef false Δ`
exactly when `Δ₀ ≤ Δ`, and to the `Δ`-scaled symbol `polyFam K d coef true Δ` when `Δ < Δ₀`
(a range the application does not use).  `polySym_of_polyFam` turns the hypotheses on
`polyFam K d coef isDelta Δ` (`Δ₀ ≤ Δ` or `isDelta`) into the majorant predicate of the instance.
For `isDelta = true` no `Δ₀` is needed in effect (any `Δ₀ > 0` gives the same rows and majorants).

Class: proved, no `K1PosHyp`; conditional on the majorant hypotheses `polySym` (the majorants
`k3_cover` provides: `IsEdgeMaj`, `IsSlitMajCauchy`, `Eh` dominating `edgeG`), on `TipHyp` at
`(A, Δ)` and on the caps in `CircleBase`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Finset Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the scale and the family at scale `1` -/

/-- Whether the `Δ`-scaled symbol is used at spin `Δ`: always if `isDelta`, and for the unscaled
family below the threshold `Δ₀`. -/
noncomputable def polyUseDelta (isDelta : Bool) (Δ₀ Δ : ℝ) : Bool :=
  isDelta || !decide (Δ₀ ≤ Δ)

/-- The scale `c(Δ)` of the multiplier `exp(a c(Δ) P_1)`. -/
noncomputable def polyScale (isDelta : Bool) (Δ₀ Δ : ℝ) : ℝ :=
  if polyUseDelta isDelta Δ₀ Δ then Δ else 1

/-- The boundary family of the instance: `polyFam K d coef isDelta Δ` when `isDelta` or `Δ₀ ≤ Δ`. -/
noncomputable def polyFamD (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ₀ Δ : ℝ) : Fam :=
  polyFam K d coef (polyUseDelta isDelta Δ₀ Δ) Δ

/-- The Wiener norm `W(ζ) = ∑_{r=1}^K ‖g_r(ζ)‖` of the family at `σ = 1`. -/
noncomputable def polyW (K d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 K, ‖polyG d coef 1 ζ r‖

lemma polyG_smul (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (ζ : ℂ) (r : ℕ) :
    polyG d coef σ ζ r = (σ : ℂ) * polyG d coef 1 ζ r := by
  unfold polyG; push_cast; ring

lemma phi3_conj (ζ : ℂ) : phi3 (starRingEnd ℂ ζ) = starRingEnd ℂ (phi3 ζ) := by
  unfold phi3
  simp [map_div₀, map_pow, map_ofNat]

lemma polyG_conj (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (ζ : ℂ) (r : ℕ) :
    polyG d coef σ (starRingEnd ℂ ζ) r = starRingEnd ℂ (polyG d coef σ ζ r) := by
  unfold polyG
  simp [map_mul, map_sum, map_pow, phi3_conj, tauC_conj, Complex.conj_ofReal]

lemma polyW_nonneg (K d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ) : 0 ≤ polyW K d coef ζ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The uniform bound `W ≤ ∑_r ∑_k |coef_{r,k}|` on `Re ζ ≥ 0`. -/
noncomputable def polyWmax (K d : ℕ) (coef : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 K, ∑ k ∈ Finset.range (d + 1), |coef r k|

lemma polyWmax_nonneg (K d : ℕ) (coef : ℕ → ℕ → ℝ) : 0 ≤ polyWmax K d coef :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma polyW_le_max (K d : ℕ) (coef : ℕ → ℕ → ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    polyW K d coef ζ ≤ polyWmax K d coef := by
  unfold polyW polyWmax
  refine Finset.sum_le_sum fun r _ => ?_
  simpa using norm_polyG_le d coef 1 r hζ

/-- Tip bound: `W(ζ) ≤ C ‖ζ‖²` on `Re ζ ≥ 0`, `‖ζ‖ ≤ 1/2` (`φ_3` vanishes to order `3`). -/
lemma polyW_le_tip (K d : ℕ) (coef : ℕ → ℕ → ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) (hn : ‖ζ‖ ≤ 1 / 2) :
    polyW K d coef ζ ≤ (polyWmax K d coef * ((1 / 2) / (15 / 100) ^ 3) + 1) * ‖ζ‖ ^ 2 := by
  have hn0 := norm_nonneg ζ
  have hτ := norm_tauC_le_one hζ
  have hφ := norm_phi3_le hζ
  have h1 : ∀ r : ℕ, ‖polyG d coef 1 ζ r‖ ≤
      (∑ k ∈ Finset.range (d + 1), |coef r k|) * (((1 / 2) / (15 / 100) ^ 3) * ‖ζ‖ ^ 2) := by
    intro r
    unfold polyG
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_one, one_mul]
    have h2 := norm_aeval_le_sum (d := d) (c := coef r) hτ
    have h3 : ‖phi3 ζ‖ ≤ ((1 / 2) / (15 / 100) ^ 3) * ‖ζ‖ ^ 2 := by
      refine hφ.trans ?_
      rw [div_pow]
      have : ‖ζ‖ ^ 3 ≤ (1 / 2) * ‖ζ‖ ^ 2 := by
        calc ‖ζ‖ ^ 3 = ‖ζ‖ * ‖ζ‖ ^ 2 := by ring
          _ ≤ (1 / 2) * ‖ζ‖ ^ 2 := mul_le_mul_of_nonneg_right hn (by positivity)
      calc ‖ζ‖ ^ 3 / (15 / 100) ^ 3 ≤ (1 / 2) * ‖ζ‖ ^ 2 / (15 / 100) ^ 3 :=
            div_le_div_of_nonneg_right this (by positivity)
        _ = ((1 / 2) / (15 / 100) ^ 3) * ‖ζ‖ ^ 2 := by ring
    calc ‖phi3 ζ‖ * ‖∑ k ∈ Finset.range (d + 1), (coef r k : ℂ) * tauC ζ ^ k‖
        ≤ (((1 / 2) / (15 / 100) ^ 3) * ‖ζ‖ ^ 2) * (∑ k ∈ Finset.range (d + 1), |coef r k|) :=
          mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h4 : polyW K d coef ζ ≤ polyWmax K d coef * (((1 / 2) / (15 / 100) ^ 3) * ‖ζ‖ ^ 2) := by
    unfold polyW polyWmax
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => h1 r
  nlinarith [sq_nonneg ‖ζ‖, polyWmax_nonneg K d coef]

/-! ### Section 2: the coefficient family and `CoefBox` -/

theorem polyCoefSym {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) :
    CoefSym K (multSymbol K d coef 1) (fun r ζ => polyG d coef 1 ζ r) (polyW K d coef) :=
  ⟨hK, fun _ => rfl,
    fun r _ hζ => (polyG_differentiableAt d coef 1 r (le_of_lt hζ)).differentiableWithinAt,
    fun r _ hζ => (polyG_differentiableAt d coef 1 r hζ.1).continuousAt.continuousWithinAt,
    fun r _ _ => polyG_conj d coef 1 _ r, fun _ => rfl⟩

lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.range K, f (r + 1) = ∑ r ∈ Finset.Icc 1 K, f r := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 K 1, zero_add, Finset.Ico_add_one_right_eq_Icc]

lemma polyFamD_symbol (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ₀ Δ : ℝ) (ζ q : ℂ) :
    ∑ r ∈ Finset.range K, polyG d coef (if polyUseDelta isDelta Δ₀ Δ then Δ else 1) ζ (r + 1) *
        q ^ (r + 1) =
      ((polyScale isDelta Δ₀ Δ : ℝ) : ℂ) * multSymbol K d coef 1 ζ q := by
  unfold multSymbol symbolP polyScale
  refine (sum_Icc_one_eq_sum_range K (fun r => polyG d coef
    (if polyUseDelta isDelta Δ₀ Δ then Δ else 1) ζ r * q ^ r)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [polyG_smul]
  ring

/-- **The polynomial family satisfies the hypotheses `CoefBox`** of the abstract circle bound
(`SpinZL6CircleCoef`): `P = multSymbol K d coef 1`, `gt r = g_r` at `σ = 1`, `W = polyW`, `h = 0`,
scale `polyScale` (`cs ≤ Cc Δ` with `Cc = max 1 Δ₀⁻¹`, the `inversion` field), boundary family
`polyFamD`; the tip bounds come from `φ_3 = O(ζ³)` (`norm_phi3_le`). -/
theorem polyCoefBox {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    CoefBox K (multSymbol K d coef 1) (fun r ζ => polyG d coef 1 ζ r) (polyW K d coef)
      (fun _ => 0) (polyScale isDelta Δ₀) (polyFamD K d coef isDelta Δ₀) := by
  have hnn : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ polyScale isDelta Δ₀ Δ := fun Δ hΔ => by
    unfold polyScale; split_ifs <;> linarith
  refine ⟨polyCoefSym hK d coef, hnn, fun Δ hΔ h1 => ?_, fun Δ hΔ => ?_,
    ⟨max 1 Δ₀⁻¹, le_max_of_le_left zero_le_one, fun Δ hΔ => ?_⟩,
    differentiableOn_const _, continuousOn_const, fun _ => by simp,
    fun {ζ} _ => by simpa using polyW_nonneg K d coef ζ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold polyScale; split_ifs <;> linarith
  · unfold polyScale; split_ifs <;> linarith
  · unfold polyScale
    have hC : 1 ≤ max 1 Δ₀⁻¹ := le_max_left _ _
    split_ifs with h
    · nlinarith
    · -- unscaled branch: `Δ₀ ≤ Δ`
      have hle : Δ₀ ≤ Δ := by
        by_contra hlt
        apply h
        simp [polyUseDelta, hlt]
      have : 1 ≤ Δ₀⁻¹ * Δ := by
        rw [← div_eq_inv_mul, le_div_iff₀ hΔ₀]; linarith
      nlinarith [le_max_right 1 Δ₀⁻¹]
  · refine ⟨polyWmax K d coef + 1, by linarith [polyWmax_nonneg K d coef], ?_⟩
    intro bt hbt b hb
    have h1 := polyW_le_max K d coef (zetaB_re_pos hbt hb).le
    nlinarith [polyWmax_nonneg K d coef, abs_nonneg b.re]
  · refine ⟨polyWmax K d coef + 1, by linarith [polyWmax_nonneg K d coef], ?_⟩
    intro A hA s hs
    have h1 := polyW_le_max K d coef (ζ := -Complex.I / (s : ℂ)) (by simp)
    have h2 := edgeU_nonneg_of_mem_Ioo hA hs
    nlinarith [polyWmax_nonneg K d coef]
  · refine ⟨polyWmax K d coef + 1, by linarith [polyWmax_nonneg K d coef], ?_⟩
    intro v hv
    have h1 := polyW_le_max K d coef (ζ := -Complex.I * (v : ℂ)) (by simp)
    have h2 : 0 ≤ slitX 1 v := slitX_nonneg_of_mem
    nlinarith [polyWmax_nonneg K d coef]
  · exact ⟨polyWmax K d coef * ((1 / 2) / (15 / 100) ^ 3) + 1, by
      have := polyWmax_nonneg K d coef; positivity, fun hζ hn => polyW_le_tip K d coef hζ hn⟩
  · exact ⟨1, one_pos, fun {ζ} _ _ => by simp⟩
  · intro Δ s hs q
    unfold polyFamD polyFam
    exact polyFamD_symbol K d coef isDelta Δ₀ Δ _ q
  · intro Δ v hv q
    unfold polyFamD polyFam
    exact polyFamD_symbol K d coef isDelta Δ₀ Δ _ q
  · intro Δ v hv
    unfold polyFamD polyFam
    simp

/-! ### Section 3: the majorant predicate and the instance of `BoxRows` -/

/-- The majorant hypotheses of the polynomial box circle bound (`coefSymPred` for `polyFamD`). -/
def polySym (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ₀ κ Δ : ℝ)
    (Em Eh Tm : ℝ → ℝ) : Prop :=
  coefSymPred (polyFamD K d coef isDelta Δ₀) (polyW K d coef) (fun _ => 0)
    (polyScale isDelta Δ₀) κ Δ Em Eh Tm

lemma polyUseDelta_eq {isDelta : Bool} {Δ₀ Δ : ℝ} (h : isDelta = true ∨ Δ₀ ≤ Δ) :
    polyUseDelta isDelta Δ₀ Δ = isDelta := by
  rcases h with h | h
  · simp [polyUseDelta, h]
  · simp [polyUseDelta, h]

lemma polyFamD_eq {K d : ℕ} {coef : ℕ → ℕ → ℝ} {isDelta : Bool} {Δ₀ Δ : ℝ}
    (h : isDelta = true ∨ Δ₀ ≤ Δ) :
    polyFamD K d coef isDelta Δ₀ Δ = polyFam K d coef isDelta Δ := by
  unfold polyFamD; rw [polyUseDelta_eq h]

lemma polyScale_eq {isDelta : Bool} {Δ₀ Δ : ℝ} (h : isDelta = true ∨ Δ₀ ≤ Δ) :
    polyScale isDelta Δ₀ Δ = if isDelta then Δ else 1 := by
  unfold polyScale; rw [polyUseDelta_eq h]

/-- **The hypotheses of `polySym` from the majorants of `polyFam`** (`SpinZEnclosures.k3_cover`):
for `isDelta` or `Δ₀ ≤ Δ`, an edge majorant `Em` and a Cauchy-radius slit majorant `Tm` of
`polyFam K d coef isDelta Δ` and any `Eh` dominating `max(Em, W_edge - γ)` (that is,
`edgeG (polyFam ..) Em (fun _ => 0) ≤ Eh`, `h = 0`) satisfy `polySym`. -/
theorem polySym_of_polyFam {K d : ℕ} {coef : ℕ → ℕ → ℝ} {isDelta : Bool} {Δ₀ κ Δ : ℝ}
    {Em Eh Tm : ℝ → ℝ} (hΔ : 0 ≤ Δ) (h : isDelta = true ∨ Δ₀ ≤ Δ)
    (hEm : IsEdgeMaj (polyFam K d coef isDelta Δ) κ Δ Em)
    (hEh : ∀ s ∈ Ioo (0 : ℝ) 1,
      max (Em s) ((polyFam K d coef isDelta Δ).edgeW s - gammaK) ≤ Eh s)
    (hTm : IsSlitMajCauchy (polyFam K d coef isDelta Δ) κ Δ Tm) :
    polySym K d coef isDelta Δ₀ κ Δ Em Eh Tm := by
  unfold polySym coefSymPred
  rw [polyFamD_eq h]
  refine ⟨hEm, fun s hs => ?_, hTm⟩
  have h1 := hEh s hs
  have h2 : (polyFam K d coef isDelta Δ).edgeW s =
      polyScale isDelta Δ₀ Δ * polyW K d coef (-Complex.I / (s : ℂ)) := by
    have hσ : polyScale isDelta Δ₀ Δ = if isDelta then Δ else 1 := polyScale_eq h
    have hσ0 : 0 ≤ polyScale isDelta Δ₀ Δ := by
      rw [hσ]; split_ifs <;> linarith
    dsimp only [polyFam]
    rw [← hσ]
    refine (sum_Icc_one_eq_sum_range K (fun r =>
      ‖polyG d coef (polyScale isDelta Δ₀ Δ) (-Complex.I / (s : ℂ)) r‖)).trans ?_
    rw [polyW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [polyG_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0]
  rw [← h2]
  simpa using h1

/-- **The polynomial family `polyFam` is an instance of the circle-bound interface `BoxRows`**
(any `K ≥ 1`, degree `d`, real coefficients, `isDelta`; for `isDelta = false` the threshold
`Δ₀ > 0`, see the module docstring; no `K1PosHyp`).  Consequently `circle_bound_gen`,
`circle_hyps_gen`, `tip_average_gen`, `tip_average_scaled_gen` applied to `polyBoxRows` are the
circle bound of `spinnotes:L3a` and its averaged tip bounds for the symbols of `spinnotes:K4`(3),
used by `spinnotes:L4` case (b). -/
theorem polyBoxRows {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    BoxRows (polySym K d coef isDelta Δ₀)
      (coefRow (multSymbol K d coef 1) (fun _ => 0) (polyScale isDelta Δ₀))
      (coefSlitRow (multSymbol K d coef 1) (fun _ => 0) (polyScale isDelta Δ₀))
      (coefEdgeRow (multSymbol K d coef 1) (fun _ => 0) (polyScale isDelta Δ₀)) :=
  coefBoxRows (polyCoefBox hK d coef isDelta hΔ₀)

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.polyCoefBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.polyCoefBox

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.polySym_of_polyFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.polySym_of_polyFam

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.polyBoxRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.polyBoxRows

end FormalResearch.ModularBootstrap.Spin.SpinZ
