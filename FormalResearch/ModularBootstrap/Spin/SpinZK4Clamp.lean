module

public import FormalResearch.ModularBootstrap.Spin.SpinZK2

/-!
# SPIN-Z: measurable clamping wrapper for the K.4 certificate witnesses (`spinnotes:K4`)

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.4
(`spinnotes:K4`) — specifically the clamped edge envelope
`Ẽ₀ = (E_eff - Δ Re h_4 + Δ r_*)_+ - Δ r_*` and the slit trial/Cauchy witnesses — together with
`SPINZ_PARTL_PLAN.md` §8–§9 ("Measurable clamping wrapper").

The enclosure fields of `SpinZEnclosures` (`k1_edge`, `k1_slit`, `k2_slit`, `k2_edge`, `k3_cover`)
supply pointwise majorants (`Em`, `Tm`, `Sm`) together with `IntervalIntegrable` on `(0, 1)` for
the weighted/clamped images (`Tm / v²`, `Sm / v²`, `max 0 (edgeG ...)`, `edgeG ...`), but do NOT
supply `Measurable` witnesses or pointwise linear-growth bounds (`O(1 + x)` / `O(1 + u)`).
Downstream consumers (`spinZ_eqK15_of_trial`, `p40Fam_eqK15_of_cauchy`, `spinZ_eqF29a`, `eq:K14`)
require measurable witnesses with controlled growth.

This module leaves `SpinZEnclosures` untouched and constructs, from every enclosure field,
measurable clamped witnesses satisfying the same predicate, valid pointwise analytic caps, and the
same (or sharper) integral budget:

1. **Cap validity from the definitions:**
   * `edgeQuad_nonpos`, `norm_qEdge_le_one`, `isEdgeMaj_edgeW`, `neg_edgeW_le_of_isEdgeMaj`:
     for `u ≥ 0`, `0 ≤ Δ < 1/4`, `r ≥ 0`, `θ ∈ (-π/2, π/2)`, `edgeQuad u Δ r θ ≤ 0` and
     `‖qEdge u Δ r θ‖ ≤ 1`, while `(r, θ) = (0, 0)` gives `edgeQuad = 0`, `qEdge = 1`.
     Hence `E_raw ∈ [-W, W]`, so `W` is a valid raw `IsEdgeMaj` cap (while the *corrected* edge
     envelope `E = E_eff - Re h` lies in `[max (-γ) (-2W), W - Re h] ⊆ [-2W, 2W]`, NOT `[-W, W]`).
   * `P4Data.norm_P_le_W`, `P4Data.norm_h_le_W`, `pk0P_norm_le_pk0W`,
     `polyFam_edgeP_norm_le_edgeW`, `polyFam_slitP_norm_le_polySlitW`:
     exact unit-disc norm bounds `‖P(q)‖ ≤ W` and `‖h‖ ≤ W` on the slit and strip edge.
   * `isSlitMajTrial_p4SlitCap`, `isP4SlitMajCauchy_p4SlitCap`, `isSlitMajCauchy_pk0SlitCap`,
     `isSlitMajCauchy_p40SlitCap`, `isSlitMajCauchy_polySlitCap`:
     `2 Δ W_slit` (and `W_slit` when `h = 0`) are valid measurable slit majorants (`ρ = 1` for
     Cauchy, `‖q‖ = exp(-π/(y+t)) < 1` and `-2π t²/(y+t) ≤ 0` for trial).

2. **Abstract measurable clamping lemmas (null-set overwrite + cap):**
   * `clamp_isSlitMajTrial`, `clamp_isSlitMajCauchy`, `clamp_isP4SlitMajCauchy`:
     take a measurable representative `q_rep` of `Tm / v²` (or `Sm / v²`), overwrite on a
     measurable null superset `N` of the disagreement set by any measurable valid cap `cap`, and
     clamp to `min (q_rep v * v²) (cap v)` outside `N`.
   * `clamp_isEdgeMaj_nonneg` (`k1_edge` form, with `max 0`) and `clamp_isEdgeMaj` (`k2_edge` and
     `k3_cover` forms, without `max 0`):
     take a measurable representative of `max 0 (edgeG F Em shift)` (resp. `edgeG F Em shift`),
     clamp and overwrite on the null disagreement set by the tight valid cap
     `cap = W - Re h + shift` (which is `≤ 2 W + shift` and `≥ shift`), and recover the raw
     `IsEdgeMaj` witness `Em' = e' + Re h - shift`. Because `Em' ≥ W - γ` everywhere on `(0, 1)`,
     `edgeG F Em' shift = e'` identically on `(0, 1)`, `|Em'| ≤ W`, and `e' - shift` is the
     measurable clamped corrected envelope (`Ẽ₀` for `k1_edge`).

3. **Concrete clamped wrappers for every `SpinZEnclosures` witness field:**
   * `k1_edge_clamped`, `k1_slit_clamped`, `k2_slit_clamped`, `k2_edge_clamped`, `k3_cover_clamped`.

4. **Instantiated `eq:K15`, `eq:K14`, and tip-slope consequences with no measurability hypothesis:**
   * `p4Fam_eqK14_majorant`, `k1_slit_eqK15`, `k2_slit_eqK15`, `k1_edge_eqK14`, `k2_edge_eqK14`,
     `k1_slit_linear_growth`, `k2_slit_linear_growth`, `k1_edge_eqK14_uniform`,
     `k2_edge_eqK14_uniform`, `k1_boundary_budget_clamped`,
     `smallSpin_sigma_ge_seven_clamped_of_quad`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Finset Metric
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Elementary cap validity and continuity helpers -/

/-- `edgeQuad u Δ r θ ≤ 0` for `u ≥ 0`, `0 ≤ Δ < 1/4`, `r ≥ 0`, `θ ∈ (-π/2, π/2)`. -/
lemma edgeQuad_nonpos {u Δ r θ : ℝ} (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1 / 4) (hr : 0 ≤ r) :
    edgeQuad u Δ r θ ≤ 0 := by
  have hv : 0 < (bL u Δ).im := bL_im_pos hu hΔ1
  have h1 : 0 ≤ 8 * (bL u Δ).im ^ 2 * (u ^ 2 + 1 / 4) * Δ /
      ((1 + 2 * (bL u Δ).im) * (u ^ 2 + (bL u Δ).im ^ 2)) := by positivity
  have h2 : 0 ≤ 2 * (u ^ 2 + 1 / 4) * ((bL u Δ).re ^ 2 + (bL u Δ).im ^ 2) / (bL u Δ).im *
      Real.sin (θ - Real.arctan (-(bL u Δ).re / (bL u Δ).im)) ^ 2 := by positivity
  unfold edgeQuad
  dsimp only
  have hmul : 0 ≤ r * (8 * (bL u Δ).im ^ 2 * (u ^ 2 + 1 / 4) * Δ /
      ((1 + 2 * (bL u Δ).im) * (u ^ 2 + (bL u Δ).im ^ 2)) +
      2 * (u ^ 2 + 1 / 4) * ((bL u Δ).re ^ 2 + (bL u Δ).im ^ 2) / (bL u Δ).im *
        Real.sin (θ - Real.arctan (-(bL u Δ).re / (bL u Δ).im)) ^ 2) :=
    mul_nonneg hr (add_nonneg h1 h2)
  linarith

/-- `‖qEdge u Δ r θ‖ ≤ 1` for `u ≥ 0`, `Δ < 1/4`, `r ≥ 0`, `θ ∈ (-π/2, π/2)`. -/
lemma norm_qEdge_le_one {u Δ r θ : ℝ} (hu : 0 ≤ u) (hΔ1 : Δ < 1 / 4) (hr : 0 ≤ r)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    ‖qEdge u Δ r θ‖ ≤ 1 := by
  rw [qEdge_eq_qRT]
  exact norm_qRT_le_one (bL_im_pos hu hΔ1) hr hθ.1 hθ.2

lemma edgeU_nonneg_of_mem_Ioo {A s : ℝ} (_hA : 0 ≤ A) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ edgeU A s := by
  unfold edgeU
  have hsh0 : 0 ≤ Real.sinh (π * edgeU0 s) := by
    unfold edgeU0
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _)
  exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hsh0)) Real.pi_pos.le

lemma slitX_pos_of_mem_Ioo {A v : ℝ} (hA : 0 ≤ A) (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < slitX A v := by
  unfold slitX
  have hnum : 0 < A + v ^ 2 := by nlinarith [hv.1]
  have hden : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  exact div_pos (Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (div_pos hnum hden))) Real.pi_pos

lemma AOf_nonneg (κ Δ : ℝ) : 0 ≤ AOf κ Δ := by
  unfold AOf; positivity

/-- If `Re(F.edgeP s q) ≤ F.edgeW s` on the closed unit disc `‖q‖ ≤ 1` for every `s ∈ (0, 1)`,
then `F.edgeW` is a valid raw `IsEdgeMaj` majorant whenever `0 ≤ Δ < 1/4`. -/
lemma isEdgeMaj_edgeW {F : Fam} {κ Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1 / 4)
    (hP : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → (F.edgeP s q).re ≤ F.edgeW s) :
    IsEdgeMaj F κ Δ F.edgeW := by
  intro s hs r hr θ hθ
  have hu : 0 ≤ edgeU (AOf κ Δ) s := edgeU_nonneg_of_mem_Ioo (AOf_nonneg κ Δ) hs
  have hquad : edgeQuad (edgeU (AOf κ Δ) s) Δ r θ ≤ 0 := edgeQuad_nonpos hu hΔ0 hΔ1 hr
  have hq : ‖qEdge (edgeU (AOf κ Δ) s) Δ r θ‖ ≤ 1 := norm_qEdge_le_one hu hΔ1 hr hθ
  linarith [hP s hs _ hq]

/-- Evaluating `IsEdgeMaj` at `(r, θ) = (0, 0)` (where `edgeQuad = 0` and `qEdge = 1`) yields
`-F.edgeW s ≤ Em s` whenever `‖F.edgeP s 1‖ ≤ F.edgeW s`. -/
lemma neg_edgeW_le_of_isEdgeMaj {F : Fam} {κ Δ : ℝ} {Em : ℝ → ℝ}
    (hEm : IsEdgeMaj F κ Δ Em) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hP1 : ‖F.edgeP s 1‖ ≤ F.edgeW s) :
    -F.edgeW s ≤ Em s := by
  have h0 := hEm s hs 0 le_rfl 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hq0 : qEdge (edgeU (AOf κ Δ) s) Δ 0 0 = 1 := by simp [qEdge]
  have heq0 : edgeQuad (edgeU (AOf κ Δ) s) Δ 0 0 = 0 := by simp [edgeQuad]
  rw [hq0, heq0, zero_add] at h0
  have hre : -(F.edgeP s 1).re ≤ ‖F.edgeP s 1‖ := by
    have := Complex.abs_re_le_norm (F.edgeP s 1)
    linarith [neg_abs_le (F.edgeP s 1).re]
  linarith

/-- Direct unit-disc norm bound for `P4Data`: if `‖S.w‖ < 1`, `‖S.qs‖ ≤ 1`, and `‖q‖ ≤ 1`,
then `‖S.P q‖ ≤ S.W` (`eq:K12`). -/
theorem P4Data.norm_P_le_W (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1)
    {q : ℂ} (hq : ‖q‖ ≤ 1) : ‖S.P q‖ ≤ S.W := by
  have h1w : 0 < 1 - ‖S.w‖ := by linarith
  have hwq_le : ‖S.w * q‖ ≤ ‖S.w‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hq
  have hden_ge : 1 - ‖S.w‖ ≤ ‖1 - S.w * q‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖S.w * q‖ ≤ ‖(1 : ℂ) - S.w * q‖ := norm_sub_norm_le 1 (S.w * q)
    simp only [norm_one] at h1
    linarith
  have ht1 : ‖S.g1 * q‖ ≤ ‖S.g1‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hq
  have ht2a : ‖S.w * q / (1 - S.w * q)‖ ≤ ‖S.w‖ / (1 - ‖S.w‖) := by
    rw [norm_div]
    calc ‖S.w * q‖ / ‖1 - S.w * q‖
        ≤ ‖S.w‖ / ‖1 - S.w * q‖ :=
          div_le_div_of_nonneg_right hwq_le (norm_nonneg _)
      _ ≤ ‖S.w‖ / (1 - ‖S.w‖) :=
          div_le_div_of_nonneg_left (norm_nonneg _) h1w hden_ge
  have ht2b : ‖S.w * q / (1 - S.w * S.qs) ^ 2‖ ≤ ‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2 := by
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_right hwq_le (sq_nonneg _)
  have ht2 : ‖S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2)‖ ≤
      ‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖) + ‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2) := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add ht2a ht2b)
  have ht3 : ‖S.g2 * (q ^ 2 - 2 * S.qs * q)‖ ≤ 3 * ‖S.g2‖ := by
    rw [norm_mul]
    have hq2 : ‖q ^ 2 - 2 * S.qs * q‖ ≤ 3 := by
      calc ‖q ^ 2 - 2 * S.qs * q‖
          ≤ ‖q ^ 2‖ + ‖2 * S.qs * q‖ := norm_sub_le _ _
        _ = ‖q‖ ^ 2 + 2 * ‖S.qs‖ * ‖q‖ := by
            rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat]
        _ ≤ 1 ^ 2 + 2 * 1 * 1 := by
            have hq2' : ‖q‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
            have hqsq : ‖S.qs‖ * ‖q‖ ≤ 1 * 1 :=
              mul_le_mul hqs hq (norm_nonneg _) zero_le_one
            linarith
        _ = 3 := by norm_num
    nlinarith [norm_nonneg S.g2]
  have ht4 : ‖S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)‖ ≤ 4 * ‖S.g3‖ := by
    rw [norm_mul]
    have hq3 : ‖q ^ 3 - 3 * S.qs ^ 2 * q‖ ≤ 4 := by
      calc ‖q ^ 3 - 3 * S.qs ^ 2 * q‖
          ≤ ‖q ^ 3‖ + ‖3 * S.qs ^ 2 * q‖ := norm_sub_le _ _
        _ = ‖q‖ ^ 3 + 3 * ‖S.qs‖ ^ 2 * ‖q‖ := by
            rw [norm_pow, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        _ ≤ 1 ^ 3 + 3 * 1 ^ 2 * 1 := by
            have hq3' : ‖q‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hq 3
            have hqs2 : ‖S.qs‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqs 2
            have hprod : ‖S.qs‖ ^ 2 * ‖q‖ ≤ 1 ^ 2 * 1 :=
              mul_le_mul hqs2 hq (norm_nonneg _) (by positivity)
            linarith
        _ = 4 := by norm_num
    nlinarith [norm_nonneg S.g3]
  unfold P4Data.P P4Data.W
  calc ‖S.g1 * q + S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2) +
          S.g2 * (q ^ 2 - 2 * S.qs * q) + S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)‖
      ≤ ‖S.g1 * q + S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2) +
          S.g2 * (q ^ 2 - 2 * S.qs * q)‖ + ‖S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)‖ := norm_add_le _ _
    _ ≤ (‖S.g1 * q + S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2)‖ +
          ‖S.g2 * (q ^ 2 - 2 * S.qs * q)‖) + ‖S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((‖S.g1 * q‖ + ‖S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2)‖) +
          ‖S.g2 * (q ^ 2 - 2 * S.qs * q)‖) + ‖S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

lemma P4Data.W_nonneg (S : P4Data) (hw : ‖S.w‖ < 1) : 0 ≤ S.W := by
  unfold P4Data.W
  have h1w : 0 < 1 - ‖S.w‖ := by linarith
  positivity

/-- Unit-disc norm bound for `pk0P K d coef`: `‖P_{K, 0}(q; ζ)‖ ≤ W_{K, 0}(ζ)` for `‖q‖ ≤ 1`. -/
lemma pk0P_norm_le_pk0W {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ) (ζ : ℂ)
    {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖pk0P K d coef ζ q‖ ≤ pk0W K d coef ζ := by
  rw [pk0P_eq_symbolP hK]
  unfold symbolP pk0W
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)

/-- Slit Wiener amplitude for `polyFam K d coef isDelta Δ`. -/
noncomputable def polySlitW (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ v : ℝ) : ℝ :=
  ∑ r ∈ Finset.range K,
    ‖polyG d coef (if isDelta then Δ else 1) (-Complex.I * (v : ℂ)) (r + 1)‖

lemma polySlitW_nonneg (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ v : ℝ) :
    0 ≤ polySlitW K d coef isDelta Δ v :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma polyFam_edgeP_norm_le_edgeW (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ s : ℝ)
    {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖(polyFam K d coef isDelta Δ).edgeP s q‖ ≤ (polyFam K d coef isDelta Δ).edgeW s := by
  dsimp only [polyFam]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)

lemma polyFam_slitP_norm_le_polySlitW (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ v : ℝ)
    {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖(polyFam K d coef isDelta Δ).slitP v q‖ ≤ polySlitW K d coef isDelta Δ v := by
  dsimp only [polyFam, polySlitW]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)

/-! #### Measurability of `Ioo 0 1`-masked continuous functions and symbol fields -/

/-- Any function continuous on `(0, 1)` becomes globally `Measurable` when zeroed outside `(0, 1)`. -/
lemma measurable_indicator_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo (0 : ℝ) 1)) :
    Measurable (fun x : ℝ => if x ∈ Ioo (0 : ℝ) 1 then f x else 0) := by
  refine measurable_of_isOpen fun U hU => ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (fun x : ℝ => if x ∈ Ioo (0 : ℝ) 1 then f x else 0) ⁻¹' U =
        (Ioo (0 : ℝ) 1 ∩ f ⁻¹' U) ∪ (Ioo (0 : ℝ) 1)ᶜ := by
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          hx, ↓reduceIte, true_and, not_true_eq_false, or_false]
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          hx, ↓reduceIte, false_and, not_false_eq_true, or_true, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage isOpen_Ioo hU).measurableSet.union measurableSet_Ioo.compl
  · have hpre : (fun x : ℝ => if x ∈ Ioo (0 : ℝ) 1 then f x else 0) ⁻¹' U =
        Ioo (0 : ℝ) 1 ∩ f ⁻¹' U := by
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · simp only [Set.mem_preimage, Set.mem_inter_iff, hx, ↓reduceIte, true_and]
      · simp only [Set.mem_preimage, Set.mem_inter_iff, hx, ↓reduceIte, false_and, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage isOpen_Ioo hU).measurableSet

lemma neg_I_mul_mem_rhp_sdiff {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    -Complex.I * (v : ℂ) ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} := by
  refine ⟨by simp, ?_⟩
  rintro (h | h) <;> (have := congrArg Complex.im h; simp at this; linarith [hv.1, hv.2])

lemma neg_I_div_mem_rhp_sdiff {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    -Complex.I / (s : ℂ) ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} := by
  refine ⟨show 0 ≤ (-Complex.I / (s : ℂ)).re by rw [Complex.div_ofReal_re]; simp, ?_⟩
  rintro (h | h)
  · have := congrArg Complex.im h
    rw [Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have : s = 1 := by field_simp [hs.1.ne'] at this; linarith
    linarith [hs.2]
  · have := congrArg Complex.im h
    rw [Complex.div_ofReal_im] at this
    simp only [Complex.neg_im, Complex.I_im] at this
    have hneg : (-1 : ℝ) / s < 0 := div_neg_of_neg_of_pos (by norm_num) hs.1
    linarith

lemma p4DataHat_W_continuousOn (hk : K1PosHyp) :
    ContinuousOn (fun ζ => (p4DataHat ζ).W) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_continuousOn
  unfold P4Data.W
  have h1 : ContinuousOn (fun ζ => ‖(p4DataHat ζ).w‖ / (1 - ‖(p4DataHat ζ).w‖))
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
    refine hw.norm.div (continuousOn_const.sub hw.norm) fun ζ hζ => ?_
    have hlt := norm_p4DataHat_w_lt_one_closed hk hζ.1
      (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
    linarith
  have h2 : ContinuousOn (fun ζ => ‖(p4DataHat ζ).w‖ / ‖1 - (p4DataHat ζ).w * (p4DataHat ζ).qs‖ ^ 2)
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
    refine hw.norm.div (((continuousOn_const.sub (hw.mul hqs)).norm).pow 2) fun ζ hζ => ?_
    have hlt := norm_p4DataHat_w_lt_one_closed hk hζ.1
      (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
    have hqle := norm_p4DataHat_qs_le_one hζ.1
    have hmul : ‖(p4DataHat ζ).w * (p4DataHat ζ).qs‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hqle).trans_lt hlt
    have hne : (1 : ℂ) - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 := by
      intro heq
      have h1' : (p4DataHat ζ).w * (p4DataHat ζ).qs = 1 := sub_eq_zero.mp heq |>.symm
      rw [h1', norm_one] at hmul
      exact lt_irrefl 1 hmul
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  exact ((hg1.norm.add (hA4.norm.mul (h1.add h2))).add (continuousOn_const.mul hg2.norm)).add
    (continuousOn_const.mul hg3.norm)

lemma p4DataHat_h_continuousOn (hk : K1PosHyp) :
    ContinuousOn (fun ζ => (p4DataHat ζ).h) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_continuousOn
  unfold P4Data.h P4Data.P
  have hden : ∀ ζ ∈ ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}),
      1 - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 := by
    intro ζ hζ heq
    have hlt := norm_p4DataHat_w_lt_one_closed hk hζ.1
      (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
    have hqle := norm_p4DataHat_qs_le_one hζ.1
    have hmul : ‖(p4DataHat ζ).w * (p4DataHat ζ).qs‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hqle).trans_lt hlt
    have h1' : (p4DataHat ζ).w * (p4DataHat ζ).qs = 1 := (sub_eq_zero.mp heq).symm
    rw [h1', norm_one] at hmul
    exact lt_irrefl 1 hmul
  have hq1 : ContinuousOn (fun ζ => (p4DataHat ζ).w * (p4DataHat ζ).qs /
      (1 - (p4DataHat ζ).w * (p4DataHat ζ).qs)) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) :=
    (hw.mul hqs).div (continuousOn_const.sub (hw.mul hqs)) hden
  have hq2 : ContinuousOn (fun ζ => (p4DataHat ζ).w * (p4DataHat ζ).qs /
      (1 - (p4DataHat ζ).w * (p4DataHat ζ).qs) ^ 2) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) :=
    (hw.mul hqs).div ((continuousOn_const.sub (hw.mul hqs)).pow 2)
      (fun ζ hζ => pow_ne_zero 2 (hden ζ hζ))
  exact (((hg1.mul hqs).add (hA4.mul (hq1.sub hq2))).add
    (hg2.mul ((hqs.pow 2).sub ((continuousOn_const.mul hqs).mul hqs)))).add
    (hg3.mul ((hqs.pow 3).sub ((continuousOn_const.mul (hqs.pow 2)).mul hqs)))

private lemma continuousOn_finset_sum_local {α β γ : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {s : Set α} (t : Finset γ) {f : γ → α → β}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma pk0W_continuousOn (K d : ℕ) (coef : ℕ → ℕ → ℝ) :
    ContinuousOn (pk0W K d coef) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  unfold pk0W
  exact continuousOn_finset_sum_local _ fun r _ => (pk0TildeG_continuousOn K d coef r).norm

lemma rStar_edgeU0_continuousOn : ContinuousOn (fun s => rStar (edgeU0 s)) (Ioo (0 : ℝ) 1) := by
  have hu0 : ContinuousOn edgeU0 (Ioo (0 : ℝ) 1) := by
    unfold edgeU0
    refine (Real.continuous_arsinh.comp_continuousOn ?_).div_const π
    refine (continuousOn_const.mul continuousOn_id).div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_id.pow 2))) ?_
    intro s hs
    exact (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne'
  unfold rStar
  refine ((continuousOn_const.mul (Real.continuous_arsinh.comp_continuousOn
    (Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul hu0)))).div
    ((hu0.pow 2).add continuousOn_const)) fun s _ =>
      (by have : 0 ≤ edgeU0 s ^ 2 := sq_nonneg _; positivity : (0 : ℝ) < edgeU0 s ^ 2 + 1 / 4).ne'

lemma measurable_rStar_edgeU0_Ioo (Δ : ℝ) :
    Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then Δ * rStar (edgeU0 s) else 0) :=
  measurable_indicator_Ioo_of_continuousOn (continuousOn_const.mul rStar_edgeU0_continuousOn)

lemma rStar_edgeU0_nonneg {s : ℝ} (_hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ rStar (edgeU0 s) := by
  unfold rStar
  have h1 : 0 ≤ Real.arsinh (Real.cosh (π * edgeU0 s)) :=
    Real.arsinh_nonneg_iff.mpr (Real.cosh_pos _).le
  positivity

/-- Direct elementary bound `0 ≤ rStar u ≤ 32` for `u ≥ 0` (used to establish
`IntervalIntegrable (rStar ∘ edgeU0)` without importing `SpinZD0Identity`). -/
private lemma rStar_le_thirty_two {u : ℝ} (hu : 0 ≤ u) : rStar u ≤ 32 := by
  unfold rStar
  have hden : 0 < u ^ 2 + 1 / 4 := by positivity
  rw [div_le_iff₀ hden]
  have hch_pos : 1 ≤ Real.cosh (π * u) := Real.one_le_cosh _
  have hch_le : Real.cosh (π * u) ≤ Real.exp (π * u) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(π * u)) ≤ Real.exp (π * u) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hars_le : Real.arsinh (Real.cosh (π * u)) ≤ 2 + π * u := by
    change Real.log (Real.cosh (π * u) + Real.sqrt (1 + Real.cosh (π * u) ^ 2)) ≤ 2 + π * u
    rw [Real.log_le_iff_le_exp (by positivity)]
    have hsq : Real.sqrt (1 + Real.cosh (π * u) ^ 2) ≤ 2 * Real.cosh (π * u) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.cosh (π * u) + Real.sqrt (1 + Real.cosh (π * u) ^ 2)
        ≤ 3 * Real.cosh (π * u) := by linarith
      _ ≤ Real.exp 2 * Real.exp (π * u) :=
          mul_le_mul h3 hch_le (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 + π * u) := (Real.exp_add _ _).symm
  have hpi : π < 4 := Real.pi_lt_four
  nlinarith [sq_nonneg (4 * u - 1)]

private lemma rStar_edgeU0_intervalIntegrable_local :
    IntervalIntegrable (fun s : ℝ => rStar (edgeU0 s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrableOn_const (C := (32 : ℝ)) (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
    (rStar_edgeU0_continuousOn.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hu0 : 0 ≤ edgeU0 s := by
    unfold edgeU0
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _))) Real.pi_pos.le
  rw [Real.norm_of_nonneg (rStar_edgeU0_nonneg hs)]
  exact rStar_le_thirty_two hu0

lemma measurable_p4Edge_W_Ioo (hk : K1PosHyp) (Δ : ℝ) :
    Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (p4Fam Δ).edgeW s else 0) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  have hcont : ContinuousOn (fun s : ℝ => Δ * (p4DataHat (-Complex.I / (s : ℂ))).W) (Ioo (0 : ℝ) 1) := by
    refine continuousOn_const.mul ((p4DataHat_W_continuousOn hk).comp ?_ fun s hs =>
      neg_I_div_mem_rhp_sdiff hs)
    exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
      (fun s hs => Complex.ofReal_ne_zero.mpr hs.1.ne')
  exact hcont.congr fun s hs => by
    dsimp only [p4Fam]; rw [p4DataHat_edge hs.1 hs.2]

lemma measurable_p4Edge_h_re_Ioo (hk : K1PosHyp) (Δ : ℝ) :
    Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then ((p4Fam Δ).edgeH s).re else 0) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  have hcont : ContinuousOn (fun s : ℝ => ((Δ : ℂ) * (p4DataHat (-Complex.I / (s : ℂ))).h).re)
      (Ioo (0 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
      ((p4DataHat_h_continuousOn hk).comp ?_ fun s hs => neg_I_div_mem_rhp_sdiff hs))
    exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
      (fun s hs => Complex.ofReal_ne_zero.mpr hs.1.ne')
  exact hcont.congr fun s hs => by
    dsimp only [p4Fam]; rw [p4DataHat_edge hs.1 hs.2]

lemma measurable_p40Edge_W_Ioo (Δ : ℝ) :
    Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (p40Fam Δ).edgeW s else 0) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  have hcont : ContinuousOn (fun s : ℝ => Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ))) (Ioo (0 : ℝ) 1) := by
    refine continuousOn_const.mul ((pk0W_continuousOn 4 2 p40Coef).comp ?_ fun s hs =>
      neg_I_div_mem_rhp_sdiff hs)
    exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
      (fun s hs => Complex.ofReal_ne_zero.mpr hs.1.ne')
  exact hcont.congr fun s hs => by
    dsimp only [p40Fam]; rw [pk0W_p40_edge hs.1 hs.2]

lemma measurable_p40Edge_h_re_Ioo (Δ : ℝ) :
    Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then ((p40Fam Δ).edgeH s).re else 0) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  have hcont : ContinuousOn (fun s : ℝ => ((Δ : ℂ) * pk0H 4 2 p40Coef (-Complex.I / (s : ℂ))).re)
      (Ioo (0 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
      ((pk0H_continuousOn (by norm_num) 2 p40Coef).comp ?_ fun s hs => neg_I_div_mem_rhp_sdiff hs))
    exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
      (fun s hs => Complex.ofReal_ne_zero.mpr hs.1.ne')
  exact hcont.congr fun s hs => by
    dsimp only [p40Fam]; rw [pk0H_p40_edge hs.1 hs.2]

lemma polyG_continuousOn_rhp (d : ℕ) (coef : ℕ → ℕ → ℝ) (σ : ℝ) (r : ℕ) :
    ContinuousOn (fun ζ : ℂ => polyG d coef σ ζ r) {ζ : ℂ | 0 ≤ ζ.re} := by
  unfold polyG phi3 tauC
  have hphi : ContinuousOn (fun ζ : ℂ => (ζ / (ζ + 15 / 100)) ^ 3) {ζ : ℂ | 0 ≤ ζ.re} := by
    refine (continuousOn_id.div (continuousOn_id.add continuousOn_const) fun ζ hζ h0 => ?_).pow 3
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    have hζ0 : 0 ≤ ζ.re := hζ
    norm_num at hre; linarith
  have htau : ContinuousOn (fun ζ : ℂ => (ζ - 1) / (ζ + 1)) {ζ : ℂ | 0 ≤ ζ.re} := by
    refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const)
      fun ζ hζ h0 => ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    have hζ0 : 0 ≤ ζ.re := hζ
    linarith
  exact (continuousOn_const.mul hphi).mul
    (continuousOn_finset_sum_local _ fun k _ => continuousOn_const.mul (htau.pow k))

lemma measurable_polyFam_edgeW_Ioo (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ : ℝ) :
    Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (polyFam K d coef isDelta Δ).edgeW s else 0) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  dsimp only [polyFam]
  refine continuousOn_finset_sum_local _ fun r _ => ?_
  have hmap : MapsTo (fun s : ℝ => -Complex.I / (s : ℂ)) (Ioo (0 : ℝ) 1) {ζ : ℂ | 0 ≤ ζ.re} :=
    fun s hs => (neg_I_div_mem_rhp_sdiff hs).1
  have hdiv : ContinuousOn (fun s : ℝ => -Complex.I / (s : ℂ)) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.div Complex.continuous_ofReal.continuousOn
      (fun s hs => Complex.ofReal_ne_zero.mpr hs.1.ne')
  exact ((polyG_continuousOn_rhp d coef _ (r + 1)).comp hdiv hmap).norm

/-! ### Section 2: Abstract measurable clamping lemmas (null-set overwrite + cap) -/

/-- Helper: extract a measurable representative `g` and measurable null superset `N` of the
disagreement set `{x ∈ (0, 1) | g x ≠ f x}` from `IntervalIntegrable f volume 0 1`. -/
lemma exists_measurable_rep_Ioo {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∃ (g : ℝ → ℝ) (N : Set ℝ), Measurable g ∧ MeasurableSet N ∧ volume N = 0 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ N → g x = f x := by
  have hf_Ioo : IntegrableOn f (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf
  have hasm := hf_Ioo.aestronglyMeasurable
  let g := hasm.mk f
  have hg_meas : Measurable g := hasm.stronglyMeasurable_mk.measurable
  have hae : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := hasm.ae_eq_mk
  have hnull : volume ({x : ℝ | f x ≠ g x} ∩ Ioo (0 : ℝ) 1) = 0 := by
    have h0 : volume.restrict (Ioo (0 : ℝ) 1) {x : ℝ | f x ≠ g x} = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply' measurableSet_Ioo] at h0
  obtain ⟨N, hsub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hnull
  refine ⟨g, N, hg_meas, hN_meas, hN_null, fun x hx hxN => ?_⟩
  by_contra hne
  exact hxN (hsub ⟨Ne.symm hne, hx⟩)

/-- **Abstract measurable clamping for trial-radius slit majorants (`IsSlitMajTrial`):**
given any `Tm` satisfying `IsSlitMajTrial F κ Δ Tm` with `IntervalIntegrable (Tm / v²)`, and any
measurable valid cap `cap` satisfying `IsSlitMajTrial F κ Δ cap`, produces a `Measurable` witness
`Tm'` satisfying `IsSlitMajTrial F κ Δ Tm'`, `0 ≤ Tm' v ≤ cap v` on `(0, 1)`, `Tm' = 0` outside
`(0, 1)`, `IntervalIntegrable (Tm' / v²)`, and `∫₀¹ Tm'/v² ≤ ∫₀¹ Tm/v²`. -/
theorem clamp_isSlitMajTrial {F : Fam} {κ Δ : ℝ} {Tm cap : ℝ → ℝ}
    (hTm : IsSlitMajTrial F κ Δ Tm) (hcap_meas : Measurable cap)
    (hcap : IsSlitMajTrial F κ Δ cap)
    (hInt : IntervalIntegrable (fun v : ℝ => Tm v / v ^ 2) volume 0 1) :
    ∃ Tm' : ℝ → ℝ,
      Measurable Tm' ∧
      IsSlitMajTrial F κ Δ Tm' ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v ∧ Tm' v ≤ cap v) ∧
      (∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → Tm' v = 0) ∧
      IntervalIntegrable (fun v : ℝ => Tm' v / v ^ 2) volume 0 1 ∧
      ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 := by
  classical
  obtain ⟨q_rep, N, hq_meas, hN_meas, hN_null, hq_eq⟩ := exists_measurable_rep_Ioo hInt
  let Tm' : ℝ → ℝ := fun v =>
    if v ∈ Ioo (0 : ℝ) 1 then
      if v ∈ N then cap v else min (q_rep v * v ^ 2) (cap v)
    else 0
  have hTm'_meas : Measurable Tm' :=
    Measurable.ite measurableSet_Ioo
      (Measurable.ite hN_meas hcap_meas ((hq_meas.mul (measurable_id.pow_const 2)).min hcap_meas))
      measurable_const
  have hTm'_eq : ∀ v ∈ Ioo (0 : ℝ) 1, v ∉ N → Tm' v = min (Tm v) (cap v) := by
    intro v hv hvN
    simp only [Tm', hv, hvN, ↓reduceIte]
    rw [hq_eq v hv hvN, div_mul_cancel₀ _ (pow_ne_zero 2 hv.1.ne')]
  have hTm'_maj : IsSlitMajTrial F κ Δ Tm' := by
    intro v hv
    by_cases hvN : v ∈ N
    · simp only [Tm', hv, hvN, ↓reduceIte]
      exact hcap v hv
    · rw [hTm'_eq v hv hvN]
      refine ⟨le_min (hTm v hv).1 (hcap v hv).1, fun t ht θ =>
        le_min ((hTm v hv).2 t ht θ) ((hcap v hv).2 t ht θ)⟩
  have hTm'_cap : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v ∧ Tm' v ≤ cap v := by
    intro v hv
    refine ⟨(hTm'_maj v hv).1, ?_⟩
    by_cases hvN : v ∈ N
    · simp only [Tm', hv, hvN, ↓reduceIte]; exact le_rfl
    · rw [hTm'_eq v hv hvN]; exact min_le_right _ _
  have hTm'_out : ∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → Tm' v = 0 := fun v hv => by
    simp only [Tm', hv, ↓reduceIte]
  have hae_notN : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), v ∉ N := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hN_null.le) bot_le
  have hae_le : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ Tm' v / v ^ 2 ∧ Tm' v / v ^ 2 ≤ Tm v / v ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_notN] with v hv hvN
    rw [hTm'_eq v hv hvN]
    refine ⟨div_nonneg (le_min (hTm v hv).1 (hcap v hv).1) (sq_nonneg v),
      div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg v)⟩
  have hInt_Ioo : IntegrableOn (fun v : ℝ => Tm v / v ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt
  have hInt'_Ioo : IntegrableOn (fun v : ℝ => Tm' v / v ^ 2) (Ioo (0 : ℝ) 1) volume := by
    refine hInt_Ioo.mono' (hTm'_meas.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hae_le] with v ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have hInt' : IntervalIntegrable (fun v : ℝ => Tm' v / v ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hInt'_Ioo
  have hint_le : ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_mono_ae hInt'_Ioo hInt_Ioo (hae_le.mono fun _ h => h.2)
  exact ⟨Tm', hTm'_meas, hTm'_maj, hTm'_cap, hTm'_out, hInt', hint_le⟩

/-- **Abstract measurable clamping for Cauchy-radius slit majorants (`IsSlitMajCauchy`):**
given any `Sm` satisfying `IsSlitMajCauchy F κ Δ Sm` with `IntervalIntegrable (Sm / v²)`, and any
measurable valid cap `cap` satisfying `IsSlitMajCauchy F κ Δ cap`, produces a `Measurable` witness
`Sm'` satisfying `IsSlitMajCauchy F κ Δ Sm'`, `0 ≤ Sm' v ≤ cap v` on `(0, 1)`, `Sm' = 0` outside
`(0, 1)`, `IntervalIntegrable (Sm' / v²)`, and `∫₀¹ Sm'/v² ≤ ∫₀¹ Sm/v²`. -/
theorem clamp_isSlitMajCauchy {F : Fam} {κ Δ : ℝ} {Sm cap : ℝ → ℝ}
    (hSm : IsSlitMajCauchy F κ Δ Sm) (hcap_meas : Measurable cap)
    (hcap : IsSlitMajCauchy F κ Δ cap)
    (hInt : IntervalIntegrable (fun v : ℝ => Sm v / v ^ 2) volume 0 1) :
    ∃ Sm' : ℝ → ℝ,
      Measurable Sm' ∧
      IsSlitMajCauchy F κ Δ Sm' ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ cap v) ∧
      (∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → Sm' v = 0) ∧
      IntervalIntegrable (fun v : ℝ => Sm' v / v ^ 2) volume 0 1 ∧
      ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 := by
  classical
  obtain ⟨q_rep, N, hq_meas, hN_meas, hN_null, hq_eq⟩ := exists_measurable_rep_Ioo hInt
  let Sm' : ℝ → ℝ := fun v =>
    if v ∈ Ioo (0 : ℝ) 1 then
      if v ∈ N then cap v else min (q_rep v * v ^ 2) (cap v)
    else 0
  have hSm'_meas : Measurable Sm' :=
    Measurable.ite measurableSet_Ioo
      (Measurable.ite hN_meas hcap_meas ((hq_meas.mul (measurable_id.pow_const 2)).min hcap_meas))
      measurable_const
  have hSm'_eq : ∀ v ∈ Ioo (0 : ℝ) 1, v ∉ N → Sm' v = min (Sm v) (cap v) := by
    intro v hv hvN
    simp only [Sm', hv, hvN, ↓reduceIte]
    rw [hq_eq v hv hvN, div_mul_cancel₀ _ (pow_ne_zero 2 hv.1.ne')]
  have hSm'_maj : IsSlitMajCauchy F κ Δ Sm' := by
    intro v hv
    by_cases hvN : v ∈ N
    · simp only [Sm', hv, hvN, ↓reduceIte]
      exact hcap v hv
    · rw [hSm'_eq v hv hvN]
      refine ⟨le_min (hSm v hv).1 (hcap v hv).1, fun u hu => ?_⟩
      rcases le_total (Sm v) (cap v) with hle | hle
      · rw [min_eq_left hle]; exact (hSm v hv).2 u hu
      · rw [min_eq_right hle]; exact (hcap v hv).2 u hu
  have hSm'_cap : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ cap v := by
    intro v hv
    refine ⟨(hSm'_maj v hv).1, ?_⟩
    by_cases hvN : v ∈ N
    · simp only [Sm', hv, hvN, ↓reduceIte]; exact le_rfl
    · rw [hSm'_eq v hv hvN]; exact min_le_right _ _
  have hSm'_out : ∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → Sm' v = 0 := fun v hv => by
    simp only [Sm', hv, ↓reduceIte]
  have hae_notN : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), v ∉ N := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hN_null.le) bot_le
  have hae_le : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ Sm' v / v ^ 2 ∧ Sm' v / v ^ 2 ≤ Sm v / v ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_notN] with v hv hvN
    rw [hSm'_eq v hv hvN]
    refine ⟨div_nonneg (le_min (hSm v hv).1 (hcap v hv).1) (sq_nonneg v),
      div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg v)⟩
  have hInt_Ioo : IntegrableOn (fun v : ℝ => Sm v / v ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt
  have hInt'_Ioo : IntegrableOn (fun v : ℝ => Sm' v / v ^ 2) (Ioo (0 : ℝ) 1) volume := by
    refine hInt_Ioo.mono' (hSm'_meas.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hae_le] with v ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have hInt' : IntervalIntegrable (fun v : ℝ => Sm' v / v ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hInt'_Ioo
  have hint_le : ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_mono_ae hInt'_Ioo hInt_Ioo (hae_le.mono fun _ h => h.2)
  exact ⟨Sm', hSm'_meas, hSm'_maj, hSm'_cap, hSm'_out, hInt', hint_le⟩

/-- **Abstract measurable clamping for admissible `P_4` Cauchy slit majorants (`IsP4SlitMajCauchy`):**
identical to `clamp_isSlitMajCauchy`, preserving the pole-disc admissibility `ρ * ‖(p4Slit v).w‖ < 1`. -/
theorem clamp_isP4SlitMajCauchy {κ Δ : ℝ} {Sm cap : ℝ → ℝ}
    (hSm : IsP4SlitMajCauchy κ Δ Sm) (hcap_meas : Measurable cap)
    (hcap : IsP4SlitMajCauchy κ Δ cap)
    (hInt : IntervalIntegrable (fun v : ℝ => Sm v / v ^ 2) volume 0 1) :
    ∃ Sm' : ℝ → ℝ,
      Measurable Sm' ∧
      IsP4SlitMajCauchy κ Δ Sm' ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ cap v) ∧
      (∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → Sm' v = 0) ∧
      IntervalIntegrable (fun v : ℝ => Sm' v / v ^ 2) volume 0 1 ∧
      ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 := by
  classical
  obtain ⟨q_rep, N, hq_meas, hN_meas, hN_null, hq_eq⟩ := exists_measurable_rep_Ioo hInt
  let Sm' : ℝ → ℝ := fun v =>
    if v ∈ Ioo (0 : ℝ) 1 then
      if v ∈ N then cap v else min (q_rep v * v ^ 2) (cap v)
    else 0
  have hSm'_meas : Measurable Sm' :=
    Measurable.ite measurableSet_Ioo
      (Measurable.ite hN_meas hcap_meas ((hq_meas.mul (measurable_id.pow_const 2)).min hcap_meas))
      measurable_const
  have hSm'_eq : ∀ v ∈ Ioo (0 : ℝ) 1, v ∉ N → Sm' v = min (Sm v) (cap v) := by
    intro v hv hvN
    simp only [Sm', hv, hvN, ↓reduceIte]
    rw [hq_eq v hv hvN, div_mul_cancel₀ _ (pow_ne_zero 2 hv.1.ne')]
  have hSm'_maj : IsP4SlitMajCauchy κ Δ Sm' := by
    intro v hv
    by_cases hvN : v ∈ N
    · simp only [Sm', hv, hvN, ↓reduceIte]
      exact hcap v hv
    · rw [hSm'_eq v hv hvN]
      refine ⟨le_min (hSm v hv).1 (hcap v hv).1, fun u hu => ?_⟩
      rcases le_total (Sm v) (cap v) with hle | hle
      · rw [min_eq_left hle]; exact (hSm v hv).2 u hu
      · rw [min_eq_right hle]; exact (hcap v hv).2 u hu
  have hSm'_cap : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ cap v := by
    intro v hv
    refine ⟨(hSm'_maj v hv).1, ?_⟩
    by_cases hvN : v ∈ N
    · simp only [Sm', hv, hvN, ↓reduceIte]; exact le_rfl
    · rw [hSm'_eq v hv hvN]; exact min_le_right _ _
  have hSm'_out : ∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → Sm' v = 0 := fun v hv => by
    simp only [Sm', hv, ↓reduceIte]
  have hae_notN : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), v ∉ N := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hN_null.le) bot_le
  have hae_le : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ Sm' v / v ^ 2 ∧ Sm' v / v ^ 2 ≤ Sm v / v ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_notN] with v hv hvN
    rw [hSm'_eq v hv hvN]
    refine ⟨div_nonneg (le_min (hSm v hv).1 (hcap v hv).1) (sq_nonneg v),
      div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg v)⟩
  have hInt_Ioo : IntegrableOn (fun v : ℝ => Sm v / v ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt
  have hInt'_Ioo : IntegrableOn (fun v : ℝ => Sm' v / v ^ 2) (Ioo (0 : ℝ) 1) volume := by
    refine hInt_Ioo.mono' (hSm'_meas.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hae_le] with v ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have hInt' : IntervalIntegrable (fun v : ℝ => Sm' v / v ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hInt'_Ioo
  have hint_le : ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_mono_ae hInt'_Ioo hInt_Ioo (hae_le.mono fun _ h => h.2)
  exact ⟨Sm', hSm'_meas, hSm'_maj, hSm'_cap, hSm'_out, hInt', hint_le⟩

/-- **Abstract measurable clamping for the nonnegative clamped edge envelope (`k1_edge` form,
`spinnotes:K4`(1)):** given `IsEdgeMaj F κ Δ Em` with `IntervalIntegrable (max 0 (edgeG F Em shift))`
and `shift ≥ 0`, clamps a measurable representative of `max 0 (edgeG F Em shift)` by the tight valid
cap `W - Re h + shift` (`≤ 2 W + shift`), overwrites the null disagreement set by this cap, and
recovers the measurable raw majorant `Em' = e' + Re h - shift`.

Every recovered point `s ∈ (0, 1)` satisfies `|Em' s| ≤ F.edgeW s`, `F.edgeW s - gammaK ≤ Em' s`,
`edgeG F Em' shift s = e' s`, `max 0 (edgeG F Em' shift s) = e' s`, and
`0 ≤ e' s ≤ F.edgeW s - (F.edgeH s).re + shift s ≤ 2 * F.edgeW s + shift s`, with the same or
smaller integral on `(0, 1)`. -/
theorem clamp_isEdgeMaj_nonneg {F : Fam} {κ Δ : ℝ} {Em shift : ℝ → ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1 / 4)
    (hP_le : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → ‖F.edgeP s q‖ ≤ F.edgeW s)
    (hH_le : ∀ s ∈ Ioo (0 : ℝ) 1, ‖F.edgeH s‖ ≤ F.edgeW s)
    (hshift_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ shift s)
    (hW_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then F.edgeW s else 0))
    (hH_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (F.edgeH s).re else 0))
    (hshift_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then shift s else 0))
    (hEm : IsEdgeMaj F κ Δ Em)
    (hInt : IntervalIntegrable (fun s : ℝ => max 0 (edgeG F Em shift s)) volume 0 1) :
    ∃ Em' e' : ℝ → ℝ,
      Measurable Em' ∧
      Measurable e' ∧
      IsEdgeMaj F κ Δ Em' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, edgeG F Em' shift s = e' s ∧ max 0 (edgeG F Em' shift s) = e' s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ e' s ∧ e' s ≤ F.edgeW s - (F.edgeH s).re + shift s ∧
        e' s ≤ 2 * F.edgeW s + shift s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, |Em' s| ≤ F.edgeW s ∧ F.edgeW s - gammaK ≤ Em' s) ∧
      (∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → Em' s = 0 ∧ e' s = 0) ∧
      IntervalIntegrable (fun s : ℝ => max 0 (edgeG F Em' shift s)) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, max 0 (edgeG F Em' shift s) ≤
        ∫ s in (0 : ℝ)..1, max 0 (edgeG F Em shift s) := by
  classical
  obtain ⟨e_rep, N, he_meas, hN_meas, hN_null, he_eq⟩ := exists_measurable_rep_Ioo hInt
  let W0 : ℝ → ℝ := fun s => if s ∈ Ioo (0 : ℝ) 1 then F.edgeW s else 0
  let H0 : ℝ → ℝ := fun s => if s ∈ Ioo (0 : ℝ) 1 then (F.edgeH s).re else 0
  let S0 : ℝ → ℝ := fun s => if s ∈ Ioo (0 : ℝ) 1 then shift s else 0
  let cap : ℝ → ℝ := fun s => W0 s - H0 s + S0 s
  let e' : ℝ → ℝ := fun s =>
    if s ∈ Ioo (0 : ℝ) 1 then
      if s ∈ N then cap s else min (e_rep s) (cap s)
    else 0
  let Em' : ℝ → ℝ := fun s => e' s + H0 s - S0 s
  have hcap_meas : Measurable cap := (hW_meas.sub hH_meas).add hshift_meas
  have he'_meas : Measurable e' :=
    Measurable.ite measurableSet_Ioo
      (Measurable.ite hN_meas hcap_meas (he_meas.min hcap_meas))
      measurable_const
  have hEm'_meas : Measurable Em' := (he'_meas.add hH_meas).sub hshift_meas
  have hH_abs : ∀ s ∈ Ioo (0 : ℝ) 1, |(F.edgeH s).re| ≤ F.edgeW s := fun s hs =>
    (Complex.abs_re_le_norm _).trans (hH_le s hs)
  have hcap_eq : ∀ s ∈ Ioo (0 : ℝ) 1, cap s = F.edgeW s - (F.edgeH s).re + shift s := fun s hs => by
    simp only [cap, W0, H0, S0, hs, ↓reduceIte]
  have hcap_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ cap s := fun s hs => by
    rw [hcap_eq s hs]
    have h1 := (abs_le.mp (hH_abs s hs)).2
    linarith [hshift_nn s hs]
  have hEm'_eq : ∀ s ∈ Ioo (0 : ℝ) 1, Em' s = e' s + (F.edgeH s).re - shift s := fun s hs => by
    simp only [Em', H0, S0, hs, ↓reduceIte]
  have hEm'_W : IsEdgeMaj F κ Δ F.edgeW :=
    isEdgeMaj_edgeW hΔ0 hΔ1 fun s hs q hq =>
      (Complex.re_le_norm _).trans (hP_le s hs q hq)
  have hEm'_ge_raw_and_c2 : ∀ s ∈ Ioo (0 : ℝ) 1,
      min (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s) ≤ Em' s ∧ Em' s ≤ F.edgeW s := by
    intro s hs
    rw [hEm'_eq s hs]
    by_cases hsN : s ∈ N
    · have he : e' s = F.edgeW s - (F.edgeH s).re + shift s := by
        simp only [e', hs, hsN, ↓reduceIte, hcap_eq s hs]
      rw [he]
      exact ⟨by linarith [min_le_right (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s)], by linarith⟩
    · have he : e' s = min (max 0 (edgeG F Em shift s)) (F.edgeW s - (F.edgeH s).re + shift s) := by
        simp only [e', hs, hsN, ↓reduceIte, he_eq s hs hsN, hcap_eq s hs]
      rw [he]
      have hge1 : max (Em s) (F.edgeW s - gammaK) ≤
          max 0 (edgeG F Em shift s) + (F.edgeH s).re - shift s := by
        have h0 : edgeG F Em shift s ≤ max 0 (edgeG F Em shift s) := le_max_right _ _
        unfold edgeG at h0 ⊢
        linarith
      constructor
      · rcases le_total (max 0 (edgeG F Em shift s)) (F.edgeW s - (F.edgeH s).re + shift s) with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans hge1
        · rw [min_eq_right h]; linarith [min_le_right (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s)]
      · have hle := min_le_right (max 0 (edgeG F Em shift s))
          (F.edgeW s - (F.edgeH s).re + shift s)
        linarith
  have hEm'_maj : IsEdgeMaj F κ Δ Em' := by
    intro s hs r hr θ hθ
    have h1 := hEm s hs r hr θ hθ
    have h2 := hEm'_W s hs r hr θ hθ
    have h3 := (hEm'_ge_raw_and_c2 s hs).1
    have h4 : edgeQuad (edgeU (AOf κ Δ) s) Δ r θ +
        (F.edgeP s (qEdge (edgeU (AOf κ Δ) s) Δ r θ)).re ≤
        min (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s) :=
      le_min (h1.trans (le_max_left _ _)) h2
    linarith
  have hEm'_bounds : ∀ s ∈ Ioo (0 : ℝ) 1, |Em' s| ≤ F.edgeW s ∧ F.edgeW s - gammaK ≤ Em' s := by
    intro s hs
    have hP1 : ‖F.edgeP s 1‖ ≤ F.edgeW s := hP_le s hs 1 (by simp)
    have hneg : -F.edgeW s ≤ Em' s := neg_edgeW_le_of_isEdgeMaj hEm'_maj hs hP1
    have hup : Em' s ≤ F.edgeW s := (hEm'_ge_raw_and_c2 s hs).2
    have hge_c2 : F.edgeW s - gammaK ≤ Em' s := by
      have hgm := gammaK_pos
      have hmin : F.edgeW s - gammaK ≤ min (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s) :=
        le_min (le_max_right _ _) (by linarith)
      exact hmin.trans (hEm'_ge_raw_and_c2 s hs).1
    exact ⟨abs_le.mpr ⟨hneg, hup⟩, hge_c2⟩
  have he'_bounds : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ e' s ∧
      e' s ≤ F.edgeW s - (F.edgeH s).re + shift s ∧ e' s ≤ 2 * F.edgeW s + shift s := by
    intro s hs
    have hHlo := (abs_le.mp (hH_abs s hs)).1
    by_cases hsN : s ∈ N
    · have he : e' s = F.edgeW s - (F.edgeH s).re + shift s := by
        simp only [e', hs, hsN, ↓reduceIte, hcap_eq s hs]
      rw [he]
      exact ⟨by rw [← hcap_eq s hs]; exact hcap_nn s hs, le_rfl, by linarith⟩
    · have he : e' s = min (max 0 (edgeG F Em shift s)) (F.edgeW s - (F.edgeH s).re + shift s) := by
        simp only [e', hs, hsN, ↓reduceIte, he_eq s hs hsN, hcap_eq s hs]
      rw [he]
      refine ⟨le_min (le_max_left _ _) (by rw [← hcap_eq s hs]; exact hcap_nn s hs),
        min_le_right _ _, ?_⟩
      linarith [min_le_right (max 0 (edgeG F Em shift s)) (F.edgeW s - (F.edgeH s).re + shift s)]
  have hedgeG_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      edgeG F Em' shift s = e' s ∧ max 0 (edgeG F Em' shift s) = e' s := by
    intro s hs
    have hmax : max (Em' s) (F.edgeW s - gammaK) = Em' s :=
      max_eq_left (hEm'_bounds s hs).2
    have hg : edgeG F Em' shift s = e' s := by
      unfold edgeG
      rw [hmax, hEm'_eq s hs]
      ring
    exact ⟨hg, by rw [hg, max_eq_right (he'_bounds s hs).1]⟩
  have hout : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → Em' s = 0 ∧ e' s = 0 := fun s hs => by
    simp only [Em', e', H0, S0, hs, ↓reduceIte, add_zero, sub_zero, and_self]
  have hae_notN : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), s ∉ N := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hN_null.le) bot_le
  have hae_le : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ e' s ∧ e' s ≤ max 0 (edgeG F Em shift s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_notN] with s hs hsN
    refine ⟨(he'_bounds s hs).1, ?_⟩
    simp only [e', hs, hsN, ↓reduceIte, he_eq s hs hsN]
    exact min_le_left _ _
  have hInt_Ioo : IntegrableOn (fun s : ℝ => max 0 (edgeG F Em shift s)) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt
  have hInt_e'_Ioo : IntegrableOn e' (Ioo (0 : ℝ) 1) volume := by
    refine hInt_Ioo.mono' he'_meas.aestronglyMeasurable ?_
    filter_upwards [hae_le] with s ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have hInt'_Ioo : IntegrableOn (fun s : ℝ => max 0 (edgeG F Em' shift s)) (Ioo (0 : ℝ) 1) volume :=
    hInt_e'_Ioo.congr_fun (fun s hs => (hedgeG_eq s hs).2.symm) measurableSet_Ioo
  have hInt' : IntervalIntegrable (fun s : ℝ => max 0 (edgeG F Em' shift s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hInt'_Ioo
  have hint_le : ∫ s in (0 : ℝ)..1, max 0 (edgeG F Em' shift s) ≤
      ∫ s in (0 : ℝ)..1, max 0 (edgeG F Em shift s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Ioo (0 : ℝ) 1, max 0 (edgeG F Em' shift s) = ∫ s in Ioo (0 : ℝ) 1, e' s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => (hedgeG_eq s hs).2
    rw [hcongr]
    exact integral_mono_ae hInt_e'_Ioo hInt_Ioo (hae_le.mono fun _ h => h.2)
  exact ⟨Em', e', hEm'_meas, he'_meas, hEm'_maj, hedgeG_eq, he'_bounds, hEm'_bounds, hout,
    hInt', hint_le⟩

/-- **Abstract measurable clamping for the signed corrected edge envelope (`k2_edge` and `k3_cover`
forms, no `max 0`):** given `IsEdgeMaj F κ Δ Em` with `IntervalIntegrable (edgeG F Em shift)` and
`IntervalIntegrable shift`, clamps a measurable representative of `edgeG F Em shift` from above by
`W - Re h + shift`, overwrites the null disagreement set by this cap, and recovers the measurable
raw majorant `Em' = g' + Re h - shift`.

Every point `s ∈ (0, 1)` satisfies `|Em' s| ≤ F.edgeW s`, `F.edgeW s - gammaK ≤ Em' s`,
`edgeG F Em' shift s = g' s`, and `|Em' s - (F.edgeH s).re| ≤ 2 * F.edgeW s`, with the same or
smaller integral on `(0, 1)`. -/
theorem clamp_isEdgeMaj {F : Fam} {κ Δ : ℝ} {Em shift : ℝ → ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1 / 4)
    (hP_le : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → ‖F.edgeP s q‖ ≤ F.edgeW s)
    (hH_le : ∀ s ∈ Ioo (0 : ℝ) 1, ‖F.edgeH s‖ ≤ F.edgeW s)
    (hW_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then F.edgeW s else 0))
    (hH_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (F.edgeH s).re else 0))
    (hshift_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then shift s else 0))
    (hshift_int : IntervalIntegrable shift volume 0 1)
    (hEm : IsEdgeMaj F κ Δ Em)
    (hInt : IntervalIntegrable (edgeG F Em shift) volume 0 1) :
    ∃ Em' g' : ℝ → ℝ,
      Measurable Em' ∧
      Measurable g' ∧
      IsEdgeMaj F κ Δ Em' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, edgeG F Em' shift s = g' s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, |Em' s| ≤ F.edgeW s ∧ F.edgeW s - gammaK ≤ Em' s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, |Em' s - (F.edgeH s).re| ≤ 2 * F.edgeW s ∧
        -gammaK ≤ Em' s - (F.edgeH s).re) ∧
      (∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → Em' s = 0 ∧ g' s = 0) ∧
      IntervalIntegrable (edgeG F Em' shift) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, edgeG F Em' shift s ≤ ∫ s in (0 : ℝ)..1, edgeG F Em shift s := by
  classical
  obtain ⟨g_rep, N, hg_meas, hN_meas, hN_null, hg_eq⟩ := exists_measurable_rep_Ioo hInt
  let W0 : ℝ → ℝ := fun s => if s ∈ Ioo (0 : ℝ) 1 then F.edgeW s else 0
  let H0 : ℝ → ℝ := fun s => if s ∈ Ioo (0 : ℝ) 1 then (F.edgeH s).re else 0
  let S0 : ℝ → ℝ := fun s => if s ∈ Ioo (0 : ℝ) 1 then shift s else 0
  let cap : ℝ → ℝ := fun s => W0 s - H0 s + S0 s
  let g' : ℝ → ℝ := fun s =>
    if s ∈ Ioo (0 : ℝ) 1 then
      if s ∈ N then cap s else min (g_rep s) (cap s)
    else 0
  let Em' : ℝ → ℝ := fun s => g' s + H0 s - S0 s
  have hcap_meas : Measurable cap := (hW_meas.sub hH_meas).add hshift_meas
  have hg'_meas : Measurable g' :=
    Measurable.ite measurableSet_Ioo
      (Measurable.ite hN_meas hcap_meas (hg_meas.min hcap_meas))
      measurable_const
  have hEm'_meas : Measurable Em' := (hg'_meas.add hH_meas).sub hshift_meas
  have hH_abs : ∀ s ∈ Ioo (0 : ℝ) 1, |(F.edgeH s).re| ≤ F.edgeW s := fun s hs =>
    (Complex.abs_re_le_norm _).trans (hH_le s hs)
  have hcap_eq : ∀ s ∈ Ioo (0 : ℝ) 1, cap s = F.edgeW s - (F.edgeH s).re + shift s := fun s hs => by
    simp only [cap, W0, H0, S0, hs, ↓reduceIte]
  have hEm'_eq : ∀ s ∈ Ioo (0 : ℝ) 1, Em' s = g' s + (F.edgeH s).re - shift s := fun s hs => by
    simp only [Em', H0, S0, hs, ↓reduceIte]
  have hEm'_W : IsEdgeMaj F κ Δ F.edgeW :=
    isEdgeMaj_edgeW hΔ0 hΔ1 fun s hs q hq =>
      (Complex.re_le_norm _).trans (hP_le s hs q hq)
  have hEm'_ge_raw_and_c2 : ∀ s ∈ Ioo (0 : ℝ) 1,
      min (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s) ≤ Em' s ∧ Em' s ≤ F.edgeW s := by
    intro s hs
    rw [hEm'_eq s hs]
    by_cases hsN : s ∈ N
    · have hg : g' s = F.edgeW s - (F.edgeH s).re + shift s := by
        simp only [g', hs, hsN, ↓reduceIte, hcap_eq s hs]
      rw [hg]
      exact ⟨by linarith [min_le_right (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s)], by linarith⟩
    · have hg : g' s = min (edgeG F Em shift s) (F.edgeW s - (F.edgeH s).re + shift s) := by
        simp only [g', hs, hsN, ↓reduceIte, hg_eq s hs hsN, hcap_eq s hs]
      rw [hg]
      have hEq : edgeG F Em shift s + (F.edgeH s).re - shift s =
          max (Em s) (F.edgeW s - gammaK) := by
        unfold edgeG; ring
      constructor
      · rcases le_total (edgeG F Em shift s) (F.edgeW s - (F.edgeH s).re + shift s) with h | h
        · rw [min_eq_left h, hEq]; exact min_le_left _ _
        · rw [min_eq_right h]; linarith [min_le_right (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s)]
      · have hle := min_le_right (edgeG F Em shift s) (F.edgeW s - (F.edgeH s).re + shift s)
        linarith
  have hEm'_maj : IsEdgeMaj F κ Δ Em' := by
    intro s hs r hr θ hθ
    have h1 := hEm s hs r hr θ hθ
    have h2 := hEm'_W s hs r hr θ hθ
    have h3 := (hEm'_ge_raw_and_c2 s hs).1
    have h4 : edgeQuad (edgeU (AOf κ Δ) s) Δ r θ +
        (F.edgeP s (qEdge (edgeU (AOf κ Δ) s) Δ r θ)).re ≤
        min (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s) :=
      le_min (h1.trans (le_max_left _ _)) h2
    linarith
  have hEm'_bounds : ∀ s ∈ Ioo (0 : ℝ) 1, |Em' s| ≤ F.edgeW s ∧ F.edgeW s - gammaK ≤ Em' s := by
    intro s hs
    have hP1 : ‖F.edgeP s 1‖ ≤ F.edgeW s := hP_le s hs 1 (by simp)
    have hneg : -F.edgeW s ≤ Em' s := neg_edgeW_le_of_isEdgeMaj hEm'_maj hs hP1
    have hup : Em' s ≤ F.edgeW s := (hEm'_ge_raw_and_c2 s hs).2
    have hge_c2 : F.edgeW s - gammaK ≤ Em' s := by
      have hgm := gammaK_pos
      have hmin : F.edgeW s - gammaK ≤ min (max (Em s) (F.edgeW s - gammaK)) (F.edgeW s) :=
        le_min (le_max_right _ _) (by linarith)
      exact hmin.trans (hEm'_ge_raw_and_c2 s hs).1
    exact ⟨abs_le.mpr ⟨hneg, hup⟩, hge_c2⟩
  have hcorr_bounds : ∀ s ∈ Ioo (0 : ℝ) 1,
      |Em' s - (F.edgeH s).re| ≤ 2 * F.edgeW s ∧ -gammaK ≤ Em' s - (F.edgeH s).re := by
    intro s hs
    have h1 := abs_le.mp (hEm'_bounds s hs).1
    have h2 := abs_le.mp (hH_abs s hs)
    have h3 := (hEm'_bounds s hs).2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  have hedgeG_eq : ∀ s ∈ Ioo (0 : ℝ) 1, edgeG F Em' shift s = g' s := by
    intro s hs
    unfold edgeG
    rw [max_eq_left (hEm'_bounds s hs).2, hEm'_eq s hs]
    ring
  have hout : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → Em' s = 0 ∧ g' s = 0 := fun s hs => by
    simp only [Em', g', H0, S0, hs, ↓reduceIte, add_zero, sub_zero, and_self]
  have hae_notN : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), s ∉ N := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hN_null.le) bot_le
  have hae_sandwich : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      -gammaK + shift s ≤ g' s ∧ g' s ≤ edgeG F Em shift s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_notN] with s hs hsN
    have hlo : -gammaK + shift s ≤ g' s := by
      have h1 := (hcorr_bounds s hs).2
      rw [hEm'_eq s hs] at h1
      linarith
    have hhi : g' s ≤ edgeG F Em shift s := by
      simp only [g', hs, hsN, ↓reduceIte, hg_eq s hs hsN]
      exact min_le_left _ _
    exact ⟨hlo, hhi⟩
  have hInt_Ioo : IntegrableOn (edgeG F Em shift) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt
  have hShift_Ioo : IntegrableOn shift (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hshift_int
  have hLo_Ioo : IntegrableOn (fun s : ℝ => -gammaK + shift s) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).add hShift_Ioo
  have hDom_Ioo : IntegrableOn (fun s : ℝ => ‖-gammaK + shift s‖ + ‖edgeG F Em shift s‖)
      (Ioo (0 : ℝ) 1) volume := hLo_Ioo.norm.add hInt_Ioo.norm
  have hInt_g'_Ioo : IntegrableOn g' (Ioo (0 : ℝ) 1) volume := by
    refine hDom_Ioo.mono' hg'_meas.aestronglyMeasurable ?_
    filter_upwards [hae_sandwich] with s ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (-gammaK + shift s), abs_nonneg (edgeG F Em shift s)],
      by linarith [le_abs_self (edgeG F Em shift s), abs_nonneg (-gammaK + shift s)]⟩
  have hInt'_Ioo : IntegrableOn (edgeG F Em' shift) (Ioo (0 : ℝ) 1) volume :=
    hInt_g'_Ioo.congr_fun (fun s hs => (hedgeG_eq s hs).symm) measurableSet_Ioo
  have hInt' : IntervalIntegrable (edgeG F Em' shift) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hInt'_Ioo
  have hint_le : ∫ s in (0 : ℝ)..1, edgeG F Em' shift s ≤ ∫ s in (0 : ℝ)..1, edgeG F Em shift s := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Ioo (0 : ℝ) 1, edgeG F Em' shift s = ∫ s in Ioo (0 : ℝ) 1, g' s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => hedgeG_eq s hs
    rw [hcongr]
    exact integral_mono_ae hInt_g'_Ioo hInt_Ioo (hae_sandwich.mono fun _ h => h.2)
  exact ⟨Em', g', hEm'_meas, hg'_meas, hEm'_maj, hedgeG_eq, hEm'_bounds, hcorr_bounds, hout,
    hInt', hint_le⟩

/-! ### Section 3: Concrete valid measurable slit caps (`P_4`, `P_{K, 0}` / `P_{4, 0}`, `polyFam`) -/

/-- Valid measurable slit cap `2 Δ W_4(-i v)` (zero outside `(0, 1)`) for `p4Fam Δ`. -/
noncomputable def p4SlitCap (Δ v : ℝ) : ℝ :=
  if v ∈ Ioo (0 : ℝ) 1 then 2 * Δ * (p4Slit v).W else 0

lemma measurable_p4SlitCap (hk : K1PosHyp) (Δ : ℝ) : Measurable (p4SlitCap Δ) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  have hcont : ContinuousOn (fun v : ℝ => 2 * Δ * (p4DataHat (-Complex.I * (v : ℂ))).W) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.mul ((p4DataHat_W_continuousOn hk).comp
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
      fun v hv => neg_I_mul_mem_rhp_sdiff hv)
  exact hcont.congr fun v hv => by dsimp only; rw [p4DataHat_slit hv.1.le hv.2]

/-- `p4SlitCap Δ` satisfies `IsSlitMajTrial (p4Fam Δ) κ Δ` for every `Δ ≥ 0` and every `κ`. -/
theorem isSlitMajTrial_p4SlitCap (hk : K1PosHyp) {κ Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsSlitMajTrial (p4Fam Δ) κ Δ (p4SlitCap Δ) := by
  intro v hv
  have hζ := neg_I_mul_mem_rhp_sdiff hv
  have hw : ‖(p4Slit v).w‖ < 1 := by
    rw [← p4DataHat_slit hv.1.le hv.2]
    exact norm_p4DataHat_w_lt_one_closed hk hζ.1
      (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
  have hqs : ‖(p4Slit v).qs‖ ≤ 1 := by
    rw [← p4DataHat_slit hv.1.le hv.2]
    exact norm_p4DataHat_qs_le_one hζ.1
  have hW_nn : 0 ≤ (p4Slit v).W := (p4Slit v).W_nonneg hw
  simp only [p4SlitCap, hv, ↓reduceIte]
  refine ⟨by positivity, fun t ht θ => ?_⟩
  have hx_pos : 0 < slitX (AOf κ Δ) v := slitX_pos_of_mem_Ioo (AOf_nonneg κ Δ) hv
  have hy_pos : 0 < Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ) := Real.sqrt_pos.mpr (by positivity)
  have hyt_pos : 0 < Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ) + t := by linarith
  set q : ℂ := Complex.exp (-(π : ℂ) / ((Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ) + t : ℝ) : ℂ)) *
    Complex.exp ((θ : ℂ) * Complex.I)
  have hq_norm : ‖q‖ ≤ 1 := by
    dsimp only [q]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
    have hre : (-(π : ℂ) / ((Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ) + t : ℝ) : ℂ)).re =
        -π / (Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ) + t) := by
      rw [Complex.div_ofReal_re]; simp
    rw [hre, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hyt_pos.le
  have hP : ‖(p4Slit v).P q‖ ≤ (p4Slit v).W := (p4Slit v).norm_P_le_W hw hqs hq_norm
  have hH : ‖(p4Slit v).h‖ ≤ (p4Slit v).W := (p4Slit v).norm_h_le_W hw hqs
  have hpen : 0 ≤ 2 * π * t ^ 2 / (Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ) + t) := by positivity
  dsimp only [p4Fam]
  have hre_sub : ((Δ : ℂ) * (p4Slit v).P q - (Δ : ℂ) * (p4Slit v).h).re ≤ 2 * Δ * (p4Slit v).W := by
    calc ((Δ : ℂ) * (p4Slit v).P q - (Δ : ℂ) * (p4Slit v).h).re
        ≤ ‖(Δ : ℂ) * (p4Slit v).P q - (Δ : ℂ) * (p4Slit v).h‖ := Complex.re_le_norm _
      _ ≤ ‖(Δ : ℂ) * (p4Slit v).P q‖ + ‖(Δ : ℂ) * (p4Slit v).h‖ := norm_sub_le _ _
      _ = Δ * ‖(p4Slit v).P q‖ + Δ * ‖(p4Slit v).h‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ]
      _ ≤ Δ * (p4Slit v).W + Δ * (p4Slit v).W := by nlinarith
      _ = 2 * Δ * (p4Slit v).W := by ring
  linarith

/-- `p4SlitCap Δ` satisfies `IsP4SlitMajCauchy κ Δ` (taking admissible radius `ρ = 1`, where
`1 * ‖w‖ = ‖w‖ < 1`). -/
theorem isP4SlitMajCauchy_p4SlitCap (hk : K1PosHyp) {κ Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsP4SlitMajCauchy κ Δ (p4SlitCap Δ) := by
  intro v hv
  have hζ := neg_I_mul_mem_rhp_sdiff hv
  have hw : ‖(p4Slit v).w‖ < 1 := by
    rw [← p4DataHat_slit hv.1.le hv.2]
    exact norm_p4DataHat_w_lt_one_closed hk hζ.1
      (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
  have hqs : ‖(p4Slit v).qs‖ ≤ 1 := by
    rw [← p4DataHat_slit hv.1.le hv.2]
    exact norm_p4DataHat_qs_le_one hζ.1
  have hW_nn : 0 ≤ (p4Slit v).W := (p4Slit v).W_nonneg hw
  simp only [p4SlitCap, hv, ↓reduceIte]
  refine ⟨by positivity, fun u hu => ⟨1, zero_lt_one, by simpa using hw, fun θ => ?_⟩⟩
  have hfx : 0 ≤ 4 * π * (Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ + u / 2) -
      Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
  have hq_norm : ‖((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
  have hP : ‖(p4Slit v).P (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ (p4Slit v).W :=
    (p4Slit v).norm_P_le_W hw hqs hq_norm
  have hH : ‖(p4Slit v).h‖ ≤ (p4Slit v).W := (p4Slit v).norm_h_le_W hw hqs
  dsimp only [p4Fam]
  rw [Real.log_one, mul_zero, zero_add]
  have hreP : ((Δ : ℂ) * (p4Slit v).P (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤
      Δ * (p4Slit v).W := by
    calc _ ≤ ‖(Δ : ℂ) * (p4Slit v).P (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
          Complex.re_le_norm _
      _ = Δ * ‖(p4Slit v).P (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ]
      _ ≤ Δ * (p4Slit v).W := mul_le_mul_of_nonneg_left hP hΔ
  have hreH : -((Δ : ℂ) * (p4Slit v).h).re ≤ Δ * (p4Slit v).W := by
    have h1 : |((Δ : ℂ) * (p4Slit v).h).re| ≤ ‖(Δ : ℂ) * (p4Slit v).h‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ] at h1
    linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left hH hΔ]
  linarith

/-- Valid measurable slit cap `2 Δ W_{K, 0}(-i v)` (zero outside `(0, 1)`) for `pk0Fam K d coef Δ`. -/
noncomputable def pk0SlitCap (K d : ℕ) (coef : ℕ → ℕ → ℝ) (Δ v : ℝ) : ℝ :=
  if v ∈ Ioo (0 : ℝ) 1 then 2 * Δ * pk0W K d coef (-Complex.I * (v : ℂ)) else 0

lemma measurable_pk0SlitCap (K d : ℕ) (coef : ℕ → ℕ → ℝ) (Δ : ℝ) :
    Measurable (pk0SlitCap K d coef Δ) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  exact continuousOn_const.mul ((pk0W_continuousOn K d coef).comp
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
    fun v hv => neg_I_mul_mem_rhp_sdiff hv)

/-- `pk0SlitCap K d coef Δ` satisfies `IsSlitMajCauchy (pk0Fam K d coef Δ) κ Δ` (at `ρ = 1`). -/
theorem isSlitMajCauchy_pk0SlitCap {K : ℕ} (hK : 1 ≤ K) (d : ℕ) (coef : ℕ → ℕ → ℝ)
    {κ Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsSlitMajCauchy (pk0Fam K d coef Δ) κ Δ (pk0SlitCap K d coef Δ) := by
  intro v hv
  have hW_nn : 0 ≤ pk0W K d coef (-Complex.I * (v : ℂ)) := pk0W_nonneg K d coef _
  simp only [pk0SlitCap, hv, ↓reduceIte]
  refine ⟨by positivity, fun u hu => ⟨1, zero_lt_one, fun θ => ?_⟩⟩
  have hfx : 0 ≤ 4 * π * (Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ + u / 2) -
      Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
  have hq_norm : ‖((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
  have hP := pk0P_norm_le_pk0W hK d coef (-Complex.I * (v : ℂ)) hq_norm
  have hH := norm_pk0H_le_pk0W hK d coef (ζ := -Complex.I * (v : ℂ)) (by simp)
  dsimp only [pk0Fam]
  rw [Real.log_one, mul_zero, zero_add]
  have hreP : ((Δ : ℂ) * pk0P K d coef (-Complex.I * (v : ℂ))
      (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤
      Δ * pk0W K d coef (-Complex.I * (v : ℂ)) := by
    calc _ ≤ ‖(Δ : ℂ) * pk0P K d coef (-Complex.I * (v : ℂ))
            (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := Complex.re_le_norm _
      _ = Δ * ‖pk0P K d coef (-Complex.I * (v : ℂ))
            (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ]
      _ ≤ Δ * pk0W K d coef (-Complex.I * (v : ℂ)) := mul_le_mul_of_nonneg_left hP hΔ
  have hreH : -((Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ))).re ≤
      Δ * pk0W K d coef (-Complex.I * (v : ℂ)) := by
    have h1 := Complex.abs_re_le_norm ((Δ : ℂ) * pk0H K d coef (-Complex.I * (v : ℂ)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ] at h1
    linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left hH hΔ]
  linarith

/-- `pk0SlitCap 4 2 p40Coef Δ` satisfies `IsSlitMajCauchy (p40Fam Δ) κ Δ`. -/
theorem isSlitMajCauchy_p40SlitCap {κ Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsSlitMajCauchy (p40Fam Δ) κ Δ (pk0SlitCap 4 2 p40Coef Δ) := by
  have h0 := isSlitMajCauchy_pk0SlitCap (K := 4) (by norm_num) 2 p40Coef (κ := κ) hΔ
  intro v hv
  refine ⟨(h0 v hv).1, fun u hu => ?_⟩
  obtain ⟨ρ, hρ_pos, hρ_bd⟩ := (h0 v hv).2 u hu
  refine ⟨ρ, hρ_pos, fun θ => ?_⟩
  have h1 := hρ_bd θ
  dsimp only [pk0Fam, p40Fam] at h1 ⊢
  rwa [pk0P_p40_slit hv.1.le hv.2, pk0H_p40_slit hv.1.le hv.2] at h1

/-- Valid measurable slit cap `polySlitW K d coef isDelta Δ v` (zero outside `(0, 1)`) for
`polyFam K d coef isDelta Δ` (where `slitH = 0`, so `1 * W` suffices). -/
noncomputable def polySlitCap (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ v : ℝ) : ℝ :=
  if v ∈ Ioo (0 : ℝ) 1 then polySlitW K d coef isDelta Δ v else 0

lemma measurable_polySlitCap (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (Δ : ℝ) :
    Measurable (polySlitCap K d coef isDelta Δ) := by
  refine measurable_indicator_Ioo_of_continuousOn ?_
  unfold polySlitW
  refine continuousOn_finset_sum_local _ fun r _ => ?_
  have hmap : MapsTo (fun v : ℝ => -Complex.I * (v : ℂ)) (Ioo (0 : ℝ) 1) {ζ : ℂ | 0 ≤ ζ.re} :=
    fun v hv => (neg_I_mul_mem_rhp_sdiff hv).1
  exact ((polyG_continuousOn_rhp d coef _ (r + 1)).comp
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) hmap).norm

/-- `polySlitCap K d coef isDelta Δ` satisfies `IsSlitMajCauchy (polyFam K d coef isDelta Δ) κ Δ`. -/
theorem isSlitMajCauchy_polySlitCap (K d : ℕ) (coef : ℕ → ℕ → ℝ) (isDelta : Bool) (κ Δ : ℝ) :
    IsSlitMajCauchy (polyFam K d coef isDelta Δ) κ Δ (polySlitCap K d coef isDelta Δ) := by
  intro v hv
  simp only [polySlitCap, hv, ↓reduceIte]
  refine ⟨polySlitW_nonneg K d coef isDelta Δ v, fun u hu => ⟨1, zero_lt_one, fun θ => ?_⟩⟩
  have hfx : 0 ≤ 4 * π * (Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ + u / 2) -
      Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
  have hq_norm : ‖((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
  have hP := (Complex.re_le_norm _).trans
    (polyFam_slitP_norm_le_polySlitW K d coef isDelta Δ v hq_norm)
  have hH0 : ((polyFam K d coef isDelta Δ).slitH v).re = 0 := by simp [polyFam]
  rw [Real.log_one, mul_zero, zero_add, hH0, sub_zero]
  linarith

/-! ### Section 4: Clamped measurable witnesses for every `SpinZEnclosures` field (`spinnotes:K4`) -/

/-- **Clamped measurable wrapper for `SpinZEnclosures.k1_edge` (`spinnotes:K4`(1)):**
produces a measurable raw edge majorant `Em'`, measurable nonnegative clamped excess `e'`, and
measurable clamped corrected envelope `Etilde0 = e' - Δ r_*(u₀)` (`Ẽ₀` of Lemma K.4) with
`IsEdgeMaj (p4Fam Δ) κ Δ Em'`, `|Em'| ≤ W`, `0 ≤ e' ≤ W - Re h + Δ r_* ≤ 2 W + Δ r_*`,
`|Etilde0| ≤ max (2 W) (Δ r_*)`, `max 0 (edgeG ...) = edgeG ... = e'` on `(0, 1)`, and the same
certified budget `2 / π * ∫₀¹ max 0 (edgeG ...) ≤ 373 / 100 * Δ²`. -/
theorem k1_edge_clamped (E : SpinZEnclosures) {κ Δ : ℝ}
    (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar) (hΔ0 : 0 < Δ)
    (hδΔ : kappaStar - κ ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    ∃ Em' e' Etilde0 : ℝ → ℝ,
      Measurable Em' ∧
      Measurable e' ∧
      Measurable Etilde0 ∧
      IsEdgeMaj (p4Fam Δ) κ Δ Em' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s = e' s ∧
        max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) = e' s ∧
        Etilde0 s = e' s - Δ * rStar (edgeU0 s) ∧
        max (Em' s) ((p4Fam Δ).edgeW s - gammaK) - ((p4Fam Δ).edgeH s).re = Etilde0 s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        0 ≤ e' s ∧ e' s ≤ (p4Fam Δ).edgeW s - ((p4Fam Δ).edgeH s).re + Δ * rStar (edgeU0 s) ∧
        e' s ≤ 2 * (p4Fam Δ).edgeW s + Δ * rStar (edgeU0 s)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        |Em' s| ≤ (p4Fam Δ).edgeW s ∧ (p4Fam Δ).edgeW s - gammaK ≤ Em' s ∧
        |Etilde0 s| ≤ max (2 * (p4Fam Δ).edgeW s) (Δ * rStar (edgeU0 s))) ∧
      IntervalIntegrable (fun s => max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s))
        volume 0 1 ∧
      2 / π * ∫ s in (0 : ℝ)..1,
          max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) ≤ 373 / 100 * Δ ^ 2 := by
  obtain ⟨Em, hEm, hInt, hBud⟩ := E.k1_edge κ hκ Δ hΔ0 hδΔ hΔ1
  have hk : K1PosHyp := E.k1_pos
  have hP_le : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → ‖(p4Fam Δ).edgeP s q‖ ≤ (p4Fam Δ).edgeW s := by
    intro s hs q hq
    have hζ := neg_I_div_mem_rhp_sdiff hs
    have hw : ‖(p4Edge s).w‖ < 1 := by
      rw [← p4DataHat_edge hs.1 hs.2]
      exact norm_p4DataHat_w_lt_one_closed hk hζ.1
        (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
    have hqs : ‖(p4Edge s).qs‖ ≤ 1 := by
      rw [← p4DataHat_edge hs.1 hs.2]
      exact norm_p4DataHat_qs_le_one hζ.1
    dsimp only [p4Fam]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ0.le]
    exact mul_le_mul_of_nonneg_left ((p4Edge s).norm_P_le_W hw hqs hq) hΔ0.le
  have hH_le : ∀ s ∈ Ioo (0 : ℝ) 1, ‖(p4Fam Δ).edgeH s‖ ≤ (p4Fam Δ).edgeW s := by
    intro s hs
    have hζ := neg_I_div_mem_rhp_sdiff hs
    have hqs : ‖(p4Edge s).qs‖ ≤ 1 := by
      rw [← p4DataHat_edge hs.1 hs.2]
      exact norm_p4DataHat_qs_le_one hζ.1
    exact hP_le s hs (p4Edge s).qs hqs
  obtain ⟨Em', e', hEm'_meas, he'_meas, hEm'_maj, hedgeG_eq, he'_bd, hEm'_bd, _, hInt', hint_le⟩ :=
    clamp_isEdgeMaj_nonneg (F := p4Fam Δ) (κ := κ) (shift := fun s => Δ * rStar (edgeU0 s))
      hΔ0.le (by linarith) hP_le hH_le
      (fun s hs => mul_nonneg hΔ0.le (rStar_edgeU0_nonneg hs))
      (measurable_p4Edge_W_Ioo hk Δ) (measurable_p4Edge_h_re_Ioo hk Δ)
      (measurable_rStar_edgeU0_Ioo Δ) hEm hInt
  let Etilde0 : ℝ → ℝ := fun s => e' s - (if s ∈ Ioo (0 : ℝ) 1 then Δ * rStar (edgeU0 s) else 0)
  have hEt_meas : Measurable Etilde0 := he'_meas.sub (measurable_rStar_edgeU0_Ioo Δ)
  refine ⟨Em', e', Etilde0, hEm'_meas, he'_meas, hEt_meas, hEm'_maj, ?_, he'_bd, ?_, hInt', ?_⟩
  · intro s hs
    have hEt : Etilde0 s = e' s - Δ * rStar (edgeU0 s) := by simp only [Etilde0, hs, ↓reduceIte]
    have hEq := (hedgeG_eq s hs).1
    unfold edgeG at hEq
    exact ⟨(hedgeG_eq s hs).1, (hedgeG_eq s hs).2, hEt, by linarith⟩
  · intro s hs
    have hEt : Etilde0 s = e' s - Δ * rStar (edgeU0 s) := by simp only [Etilde0, hs, ↓reduceIte]
    have h1 := he'_bd s hs
    have hsh : 0 ≤ Δ * rStar (edgeU0 s) := mul_nonneg hΔ0.le (rStar_edgeU0_nonneg hs)
    have hWnn : 0 ≤ (p4Fam Δ).edgeW s := (abs_nonneg _).trans (hEm'_bd s hs).1
    refine ⟨(hEm'_bd s hs).1, (hEm'_bd s hs).2, ?_⟩
    rw [hEt]
    exact abs_le.mpr ⟨by linarith [le_max_right (2 * (p4Fam Δ).edgeW s) (Δ * rStar (edgeU0 s))],
      by linarith [le_max_left (2 * (p4Fam Δ).edgeW s) (Δ * rStar (edgeU0 s))]⟩
  · exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans hBud

/-- **Clamped measurable wrapper for `SpinZEnclosures.k1_slit` (`spinnotes:K4`(1)):**
produces a measurable `Tm'` satisfying `IsSlitMajTrial (p4Fam Δ) κ Δ Tm'`,
`0 ≤ Tm' v ≤ 2 Δ (p4Slit v).W` on `(0, 1)`, `IntervalIntegrable (Tm' / v²)`, and
`2 / π * ∫₀¹ Tm' / v² ≤ 1094 / 100 * Δ²`. -/
theorem k1_slit_clamped (E : SpinZEnclosures) {κ Δ : ℝ}
    (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar) (hΔ0 : 0 < Δ)
    (hδΔ : kappaStar - κ ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    ∃ Tm' : ℝ → ℝ,
      Measurable Tm' ∧
      IsSlitMajTrial (p4Fam Δ) κ Δ Tm' ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v ∧ Tm' v ≤ 2 * Δ * (p4Slit v).W) ∧
      IntervalIntegrable (fun v : ℝ => Tm' v / v ^ 2) volume 0 1 ∧
      2 / π * ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ 1094 / 100 * Δ ^ 2 := by
  obtain ⟨Tm, hTm, hInt, hBud⟩ := E.k1_slit κ hκ Δ hΔ0 hδΔ hΔ1
  obtain ⟨Tm', hmeas, hmaj, hcap, _, hInt', hint_le⟩ :=
    clamp_isSlitMajTrial hTm (measurable_p4SlitCap E.k1_pos Δ)
      (isSlitMajTrial_p4SlitCap E.k1_pos hΔ0.le) hInt
  refine ⟨Tm', hmeas, hmaj, fun v hv => ?_, hInt',
    (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans hBud⟩
  simpa [p4SlitCap, hv] using hcap v hv

/-- **Clamped measurable wrapper for `SpinZEnclosures.k2_slit` (`spinnotes:K4`(2)):**
produces a measurable `Sm'` (unconditionally, without `k1_pos`) satisfying
`IsSlitMajCauchy (p40Fam Δ) kappaStar Δ Sm'`, `0 ≤ Sm' v ≤ 2 Δ pk0W 4 2 p40Coef (-i v)` on `(0, 1)`,
`IntervalIntegrable (Sm' / v²)`, and `2 / π * ∫₀¹ Sm' / v² < 132 / 10 * Δ²`. -/
theorem k2_slit_clamped (E : SpinZEnclosures) {Δ : ℝ}
    (hΔ0 : 1 / 20000 ≤ Δ) (hΔ1 : Δ ≤ 38 / 10000) :
    ∃ Sm' : ℝ → ℝ,
      Measurable Sm' ∧
      IsSlitMajCauchy (p40Fam Δ) kappaStar Δ Sm' ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ 2 * Δ * pk0W 4 2 p40Coef (-Complex.I * (v : ℂ))) ∧
      IntervalIntegrable (fun v : ℝ => Sm' v / v ^ 2) volume 0 1 ∧
      2 / π * ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 < 132 / 10 * Δ ^ 2 := by
  obtain ⟨Sm, hSm, hInt, hBud⟩ := E.k2_slit Δ hΔ0 hΔ1
  obtain ⟨Sm', hmeas, hmaj, hcap, _, hInt', hint_le⟩ :=
    clamp_isSlitMajCauchy hSm (measurable_pk0SlitCap 4 2 p40Coef Δ)
      (isSlitMajCauchy_p40SlitCap (by linarith)) hInt
  refine ⟨Sm', hmeas, hmaj, fun v hv => ?_, hInt',
    (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_lt hBud⟩
  simpa [pk0SlitCap, hv] using hcap v hv

/-- **Clamped measurable wrapper for `SpinZEnclosures.k2_edge` (`spinnotes:K4`(2)):**
produces a measurable raw majorant `Em'` and measurable corrected edge envelope `Ecorr'`
(unconditionally, without `k1_pos`) satisfying `IsEdgeMaj (p40Fam Δ) kappaStar Δ Em'`,
`|Em'| ≤ W`, `W - γ ≤ Em'`, `Ecorr' = max Em' (W - γ) - Re h` with `|Ecorr'| ≤ 2 W` on `(0, 1)`,
and the strict certified budget `2 / π * ∫₀¹ edgeG ... < 84 / 10 * Δ² + 165 / 100000 * Δ`. -/
theorem k2_edge_clamped (E : SpinZEnclosures) {Δ : ℝ}
    (hΔ0 : 1 / 20000 ≤ Δ) (hΔ1 : Δ ≤ 38 / 10000) :
    ∃ Em' Ecorr' : ℝ → ℝ,
      Measurable Em' ∧
      Measurable Ecorr' ∧
      IsEdgeMaj (p40Fam Δ) kappaStar Δ Em' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        |Em' s| ≤ (p40Fam Δ).edgeW s ∧ (p40Fam Δ).edgeW s - gammaK ≤ Em' s ∧
        max (Em' s) ((p40Fam Δ).edgeW s - gammaK) - ((p40Fam Δ).edgeH s).re = Ecorr' s ∧
        |Ecorr' s| ≤ 2 * (p40Fam Δ).edgeW s ∧ -gammaK ≤ Ecorr' s) ∧
      IntervalIntegrable (edgeG (p40Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s))) volume 0 1 ∧
      2 / π * ∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s <
        84 / 10 * Δ ^ 2 + 165 / 100000 * Δ := by
  obtain ⟨Em, hEm, hInt, hBud⟩ := E.k2_edge Δ hΔ0 hΔ1
  have hΔnn : 0 ≤ Δ := by linarith
  have hP_le : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 →
      ‖(p40Fam Δ).edgeP s q‖ ≤ (p40Fam Δ).edgeW s := by
    intro s hs q hq
    dsimp only [p40Fam]
    rw [← pk0P_p40_edge hs.1 hs.2, ← pk0W_p40_edge hs.1 hs.2,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔnn]
    exact mul_le_mul_of_nonneg_left (pk0P_norm_le_pk0W (by norm_num) 2 p40Coef _ hq) hΔnn
  have hH_le : ∀ s ∈ Ioo (0 : ℝ) 1, ‖(p40Fam Δ).edgeH s‖ ≤ (p40Fam Δ).edgeW s := by
    intro s hs
    dsimp only [p40Fam]
    rw [← pk0H_p40_edge hs.1 hs.2, ← pk0W_p40_edge hs.1 hs.2,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔnn]
    exact mul_le_mul_of_nonneg_left
      (norm_pk0H_le_pk0W (by norm_num) 2 p40Coef (neg_I_div_mem_rhp_sdiff hs).1) hΔnn
  obtain ⟨Em', g', hEm'_meas, hg'_meas, hEm'_maj, hedgeG_eq, hEm'_bd, hcorr_bd, _, hInt', hint_le⟩ :=
    clamp_isEdgeMaj (F := p40Fam Δ) (κ := kappaStar) (shift := fun s => Δ * rStar (edgeU0 s))
      hΔnn (by linarith) hP_le hH_le
      (measurable_p40Edge_W_Ioo Δ) (measurable_p40Edge_h_re_Ioo Δ)
      (measurable_rStar_edgeU0_Ioo Δ) (rStar_edgeU0_intervalIntegrable_local.const_mul Δ) hEm hInt
  let Ecorr' : ℝ → ℝ := fun s => g' s - (if s ∈ Ioo (0 : ℝ) 1 then Δ * rStar (edgeU0 s) else 0)
  have hEc_meas : Measurable Ecorr' := hg'_meas.sub (measurable_rStar_edgeU0_Ioo Δ)
  refine ⟨Em', Ecorr', hEm'_meas, hEc_meas, hEm'_maj, ?_, hInt',
    (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_lt hBud⟩
  intro s hs
  have hEc_eq : Ecorr' s = Em' s - ((p40Fam Δ).edgeH s).re := by
    have hg := hedgeG_eq s hs
    unfold edgeG at hg
    rw [max_eq_left (hEm'_bd s hs).2] at hg
    simp only [Ecorr', hs, ↓reduceIte]
    linarith
  refine ⟨(hEm'_bd s hs).1, (hEm'_bd s hs).2, ?_, ?_, ?_⟩
  · rw [max_eq_left (hEm'_bd s hs).2, hEc_eq]
  · rw [hEc_eq]; exact (hcorr_bd s hs).1
  · rw [hEc_eq]; exact (hcorr_bd s hs).2

/-- **Clamped measurable wrapper for `SpinZEnclosures.k3_cover` (`spinnotes:K4`(3)):**
upgrades every box witness pair `(Em, Sm)` of `k3_cover` to measurable clamped witnesses
`(Em', Sm')` satisfying `IsEdgeMaj`, `IsSlitMajCauchy`, `|Em'| ≤ edgeW`, `edgeW - γ ≤ Em'`,
`0 ≤ Sm' ≤ polySlitW`, the same strict tip margin `≤ -cbox`, and the same `edgeW` bounds. -/
theorem k3_cover_clamped (E : SpinZEnclosures) :
    ∃ (n : ℕ) (lo hi : Fin n → ℝ) (K d : ℕ) (coef : Fin n → ℕ → ℕ → ℝ) (isDelta : Fin n → Bool)
      (cbox : ℝ), 83 / 10000000 ≤ cbox ∧
      (∀ Δ ∈ Icc (38 / 10000 : ℝ) (72 / 1000), ∃ i, lo i ≤ Δ ∧ Δ ≤ hi i) ∧
      ∀ i, ∀ Δ ∈ Icc (lo i) (hi i), Δ ∈ Icc (38 / 10000 : ℝ) (72 / 1000) →
        ∃ Em' Sm' : ℝ → ℝ,
          Measurable Em' ∧
          Measurable Sm' ∧
          IsEdgeMaj (polyFam K d (coef i) (isDelta i) Δ) kappaStar Δ Em' ∧
          IsSlitMajCauchy (polyFam K d (coef i) (isDelta i) Δ) kappaStar Δ Sm' ∧
          (∀ s ∈ Ioo (0 : ℝ) 1,
            |Em' s| ≤ (polyFam K d (coef i) (isDelta i) Δ).edgeW s ∧
            (polyFam K d (coef i) (isDelta i) Δ).edgeW s - gammaK ≤ Em' s ∧
            edgeG (polyFam K d (coef i) (isDelta i) Δ) Em' (fun _ => 0) s = Em' s) ∧
          (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ polySlitW K d (coef i) (isDelta i) Δ v) ∧
          IntervalIntegrable (edgeG (polyFam K d (coef i) (isDelta i) Δ) Em' (fun _ => 0))
            volume 0 1 ∧
          IntervalIntegrable (fun v => Sm' v / v ^ 2) volume 0 1 ∧
          szF12 kappaStar Δ +
              2 / π * ∫ s in (0 : ℝ)..1,
                edgeG (polyFam K d (coef i) (isDelta i) Δ) Em' (fun _ => 0) s +
              2 / π * ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 ≤ -cbox ∧
          (∀ s ∈ Ioo (0 : ℝ) 1,
            (polyFam K d (coef i) (isDelta i) Δ).edgeW s ≤
                (if Δ ≤ 125 / 10000 then 925 / 1000 else 76 / 100) ∧
            (polyFam K d (coef i) (isDelta i) Δ).edgeW s ≤
                (if Δ ≤ 125 / 10000 then 925 / 100 else 58 / 10) * √Δ) := by
  obtain ⟨n, lo, hi, K, d, coef, isDelta, cbox, hcbox, hcov, hbox⟩ := E.k3_cover
  refine ⟨n, lo, hi, K, d, coef, isDelta, cbox, hcbox, hcov, fun i Δ hΔi hΔr => ?_⟩
  obtain ⟨Em, Sm, hEm, hSm, hIntE, hIntS, hMargin, hWbd⟩ := hbox i Δ hΔi hΔr
  set F := polyFam K d (coef i) (isDelta i) Δ
  have hP_le : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → ‖F.edgeP s q‖ ≤ F.edgeW s :=
    fun s _ _ hq => polyFam_edgeP_norm_le_edgeW K d (coef i) (isDelta i) Δ s hq
  have hH_le : ∀ s ∈ Ioo (0 : ℝ) 1, ‖F.edgeH s‖ ≤ F.edgeW s := fun s _ => by
    have h0 : F.edgeH s = 0 := rfl
    rw [h0, norm_zero]
    dsimp only [F, polyFam]
    exact Finset.sum_nonneg fun r _ =>
      norm_nonneg (polyG d (coef i) (if isDelta i then Δ else 1) (-Complex.I / (s : ℂ)) (r + 1))
  have hH_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (F.edgeH s).re else 0) := by
    have heq : (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (F.edgeH s).re else 0) = fun _ => 0 := by
      ext s; simp [F, polyFam]
    rw [heq]; exact measurable_const
  have hS_meas : Measurable (fun s : ℝ => if s ∈ Ioo (0 : ℝ) 1 then (0 : ℝ) else 0) := by
    simp only [ite_self]; exact measurable_const
  obtain ⟨Em', _, hEm'_meas, _, hEm'_maj, _, hEm'_bd, _, _, hIntE', hintE_le⟩ :=
    clamp_isEdgeMaj (F := F) (κ := kappaStar) (shift := fun _ => 0)
      (by linarith [hΔr.1]) (by linarith [hΔr.2]) hP_le hH_le
      (measurable_polyFam_edgeW_Ioo K d (coef i) (isDelta i) Δ) hH_meas hS_meas
      intervalIntegrable_const hEm hIntE
  obtain ⟨Sm', hSm'_meas, hSm'_maj, hSm'_cap, _, hIntS', hintS_le⟩ :=
    clamp_isSlitMajCauchy hSm (measurable_polySlitCap K d (coef i) (isDelta i) Δ)
      (isSlitMajCauchy_polySlitCap K d (coef i) (isDelta i) kappaStar Δ) hIntS
  refine ⟨Em', Sm', hEm'_meas, hSm'_meas, hEm'_maj, hSm'_maj, ?_, ?_, hIntE', hIntS', ?_, hWbd⟩
  · intro s hs
    refine ⟨(hEm'_bd s hs).1, (hEm'_bd s hs).2, ?_⟩
    unfold edgeG
    rw [max_eq_left (hEm'_bd s hs).2]
    simp [F, polyFam]
  · intro v hv
    simpa [polySlitCap, hv] using hSm'_cap v hv
  · -- Note: `SpinZEnclosures.k3_cover` omits parentheses around the first integral, so Lean parses
    -- the sum as `szF12 + 2/π * ∫ s, (edgeG ... s + 2/π * ∫ v, Sm v / v²)`. We preserve that exact
    -- inequality by splitting via `intervalIntegral.integral_add`.
    have hsplit_old :
        ∫ s in (0 : ℝ)..1, (edgeG F Em (fun _ => 0) s + 2 / π * ∫ v in (0 : ℝ)..1, Sm v / v ^ 2) =
        (∫ s in (0 : ℝ)..1, edgeG F Em (fun _ => 0) s) +
          2 / π * ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 := by
      rw [intervalIntegral.integral_add hIntE intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    have hsplit_new :
        ∫ s in (0 : ℝ)..1, (edgeG F Em' (fun _ => 0) s + 2 / π * ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2) =
        (∫ s in (0 : ℝ)..1, edgeG F Em' (fun _ => 0) s) +
          2 / π * ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 := by
      rw [intervalIntegral.integral_add hIntE' intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    change szF12 kappaStar Δ +
        2 / π * ∫ s in (0 : ℝ)..1, (edgeG F Em' (fun _ => 0) s +
          2 / π * ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2) ≤ -cbox
    rw [hsplit_old] at hMargin
    rw [hsplit_new]
    have hpi : 0 ≤ 2 / π := by positivity
    have h1 := mul_le_mul_of_nonneg_left hintS_le hpi
    have h2 : (∫ s in (0 : ℝ)..1, edgeG F Em' (fun _ => 0) s) +
          2 / π * ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 ≤
        (∫ s in (0 : ℝ)..1, edgeG F Em (fun _ => 0) s) +
          2 / π * ∫ v in (0 : ℝ)..1, Sm v / v ^ 2 := add_le_add hintE_le h1
    have h3 := mul_le_mul_of_nonneg_left h2 hpi
    linarith

/-! ### Section 5: Instantiated `eq:K14`, `eq:K15`, and tip-slope consequences -/

/-- **`eq:K14` directly instantiated for `SpinZEnclosures.p4Fam Δ`** from `IsEdgeMaj (p4Fam Δ) κ Δ Em`
(matching `p40Fam_eqK14_majorant` of `SpinZK2`). -/
theorem p4Fam_eqK14_majorant (hk : K1PosHyp) {κ a : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {Em : ℝ → ℝ} (hEm : IsEdgeMaj (p4Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Em)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    let u : ℝ := edgeU (AOf κ Δ) s
    let W : ℝ := (p4Fam Δ).edgeW s
    ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * max (Em s) (W - gammaK)) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  intro Δ u W
  have hu_nn : 0 ≤ u := edgeU_nonneg_of_mem_Ioo (AOf_nonneg κ Δ) hs
  have hζ := neg_I_div_mem_rhp_sdiff hs
  have hw : ‖(p4Edge s).w‖ < 1 := by
    rw [← p4DataHat_edge hs.1 hs.2]
    exact norm_p4DataHat_w_lt_one_closed hk hζ.1
      (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
  have hqs : ‖(p4Edge s).qs‖ ≤ 1 := by
    rw [← p4DataHat_edge hs.1 hs.2]
    exact norm_p4DataHat_qs_le_one hζ.1
  exact spinZ_eqK14_majorant (p4Edge s) hw hqs ha hu_nn hN hN1 hμ hΔ1 hΦ
    (fun r hr θ hθ => hEm s hs r hr θ hθ)

private lemma one_sixteenth_lt_kappaStar_local : (1 / 16 : ℝ) < kappaStar := by
  have hpi : π / 8 < 1 / 2 := by linarith [Real.pi_lt_four]
  have hexp_lt : Real.exp (π / 8) < 1 + Real.sqrt 2 := by
    have h1 : Real.exp (π / 8) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr hpi
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < (1 + Real.sqrt 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
    have h3 : Real.exp (1 / 2 : ℝ) < 1 + Real.sqrt 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.sqrt_nonneg 2]
    linarith
  have hars : π / 8 < Real.arsinh 1 := by
    change π / 8 < Real.log (1 + Real.sqrt (1 + 1 ^ 2))
    rw [show (1 + 1 ^ 2 : ℝ) = 2 by norm_num]
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    exact hexp_lt
  have hxi : 1 / 8 < xiStar := by
    unfold xiStar
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  unfold kappaStar
  nlinarith [xiStar_pos]

lemma btOf_ge_one_ninth_k1 {κ Δ : ℝ} (hκ1 : kappaStar - 1 / 10000 ≤ κ) (_hκ2 : κ ≤ kappaStar)
    (_hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    0 < κ - 2 * Δ ∧ 1 / 9 ≤ btOf κ Δ := by
  have hk := one_sixteenth_lt_kappaStar_local
  have hpos : 0 < κ - 2 * Δ := by linarith
  refine ⟨hpos, ?_⟩
  have hb : btOf κ Δ = Real.sqrt ((κ - 2 * Δ) / 4) := by
    unfold btOf; rw [max_eq_right hpos.le]
  rw [hb]
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma btOf_ge_one_ninth_k2 {Δ : ℝ} (hΔ1 : Δ ≤ 38 / 10000) :
    1 / 9 ≤ btOf kappaStar Δ := by
  have hk := one_sixteenth_lt_kappaStar_local
  have hpos : 0 ≤ kappaStar - 2 * Δ := by linarith
  have hb : btOf kappaStar Δ = Real.sqrt ((kappaStar - 2 * Δ) / 4) := by
    unfold btOf; rw [max_eq_right hpos]
  rw [hb]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **`eq:K15` directly from `SpinZEnclosures` (`k1_slit`, `spinnotes:K4`(1)) with NO measurability
hypothesis left:** a single universal `C > 0` works across the entire small-`Δ` box; the clamped
measurable witness `Tm'` depends only on `(κ, Δ)`, satisfies `0 ≤ Tm' v ≤ 2 Δ (p4Slit v).W` and
`2 / π * ∫₀¹ Tm'/v² ≤ 1094 / 100 * Δ²`, and discharges `eq:K15` for every `Φ ∈ SpinTestClass a`. -/
theorem k1_slit_eqK15 (E : SpinZEnclosures) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ Δ : ℝ}, κ ∈ Icc (kappaStar - 1 / 10000) kappaStar → 0 < Δ →
        kappaStar - κ ≤ Δ → Δ ≤ 1 / 20000 →
      ∃ Tm' : ℝ → ℝ,
        Measurable Tm' ∧
        IsSlitMajTrial (p4Fam Δ) κ Δ Tm' ∧
        (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v ∧ Tm' v ≤ 2 * Δ * (p4Slit v).W) ∧
        IntervalIntegrable (fun v : ℝ => Tm' v / v ^ 2) volume 0 1 ∧
        2 / π * ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ 1094 / 100 * Δ ^ 2 ∧
        ∀ {a : ℝ} {N μ j k : ℕ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
          (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) = Δ →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          let bt : ℝ := btOf κ Δ
          let f : ℝ → ℝ := fun x =>
            ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4Slit (slitV bt x)).h)) *
                p4SlitSlice bt a Φ N μ j k x‖ *
              (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
              Real.exp (-a * Tm' (slitV bt x))
          IntegrableOn f (Ioi bt) ∧
          ∫ x in Ioi bt, f x ≤
            C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := spinZ_eqK15_of_trial E.k1_pos (bt_lo := 1 / 9) (by norm_num)
  refine ⟨C, hC_pos, fun {κ Δ} hκ hΔ0 hδΔ hΔ1 => ?_⟩
  obtain ⟨Tm', hmeas, hmaj, hcap, hInt, hBud⟩ := k1_slit_clamped E hκ hΔ0 hδΔ hΔ1
  obtain ⟨hκ2Δ, hbt⟩ := btOf_ge_one_ninth_k1 hκ.1 hκ.2 hΔ0.le hΔ1
  refine ⟨Tm', hmeas, hmaj, hcap, hInt, hBud, fun {a N μ j k} ha hN hN1 hμ hNμ hj {Φ} hΦ => ?_⟩
  subst hj
  exact hK15 ha hN hN1 hμ hNμ (by linarith) hκ2Δ hbt hΦ hmeas hmaj

/-- **`eq:K15` directly from `SpinZEnclosures` (`k2_slit`, `spinnotes:K4`(2)) with NO measurability
hypothesis left (and no `k1_pos`):** a single universal `C > 0` works across
`1/20000 ≤ Δ ≤ 38/10000`; the clamped measurable witness `Sm'` depends only on `Δ`, satisfies
`0 ≤ Sm' v ≤ 2 Δ pk0W 4 2 p40Coef (-i v)` and `2 / π * ∫₀¹ Sm'/v² < 132 / 10 * Δ²`, and
discharges `eq:K15` for every `Φ ∈ SpinTestClass a`. -/
theorem k2_slit_eqK15 (E : SpinZEnclosures) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Δ : ℝ}, 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 →
      ∃ Sm' : ℝ → ℝ,
        Measurable Sm' ∧
        IsSlitMajCauchy (p40Fam Δ) kappaStar Δ Sm' ∧
        (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ 2 * Δ * pk0W 4 2 p40Coef (-Complex.I * (v : ℂ))) ∧
        IntervalIntegrable (fun v : ℝ => Sm' v / v ^ 2) volume 0 1 ∧
        2 / π * ∫ v in (0 : ℝ)..1, Sm' v / v ^ 2 < 132 / 10 * Δ ^ 2 ∧
        ∀ {a : ℝ} {N μ j k : ℕ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
          (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) = Δ →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          let bt : ℝ := btOf kappaStar Δ
          let f : ℝ → ℝ := fun x =>
            ‖Complex.exp (-(a : ℂ) * (p40Fam Δ).slitH (slitV bt x)) *
                pk0SlitSlice 4 2 p40Coef bt a Φ N μ j k x‖ *
              (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
              Real.exp (-a * Sm' (slitV bt x))
          IntegrableOn f (Ioi bt) ∧
          ∫ x in Ioi bt, f x ≤
            C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := p40Fam_eqK15_of_cauchy (bt_lo := 1 / 9) (by norm_num)
  refine ⟨C, hC_pos, fun {Δ} hΔ0 hΔ1 => ?_⟩
  obtain ⟨Sm', hmeas, hmaj, hcap, hInt, hBud⟩ := k2_slit_clamped E hΔ0 hΔ1
  have hbt : 1 / 9 ≤ btOf kappaStar Δ := btOf_ge_one_ninth_k2 hΔ1
  refine ⟨Sm', hmeas, hmaj, hcap, hInt, hBud, fun {a N μ j k} ha hN hN1 hμ hNμ hj {Φ} hΦ => ?_⟩
  subst hj
  exact hK15 ha hN hN1 hμ hNμ (by linarith) hbt hΦ hmeas hmaj

/-- **`eq:K14` directly from `SpinZEnclosures` (`k1_edge`, `spinnotes:K4`(1)) in harmonically
subtracted form with measurable clamped envelope `Etilde0` (`Ẽ₀`):**
for `s ∈ (0, 1)`, `u = edgeU (AOf κ Δ) s`,
`‖exp(-a Δ h_4(-i/s)) F^{(M_4, k)}_{Φ, j}(u + i/2)‖ ≤ 2000000 π² (1 + W) N² μ a² (1 + u)² log(2 + a) exp(a Etilde0 s) M[Φ]`. -/
theorem k1_edge_eqK14 (E : SpinZEnclosures) {κ Δ : ℝ}
    (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar) (hΔ0 : 0 < Δ)
    (hδΔ : kappaStar - κ ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    ∃ Em' e' Etilde0 : ℝ → ℝ,
      Measurable Em' ∧
      Measurable e' ∧
      Measurable Etilde0 ∧
      IsEdgeMaj (p4Fam Δ) κ Δ Em' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        Etilde0 s = e' s - Δ * rStar (edgeU0 s) ∧
        0 ≤ e' s ∧ e' s ≤ 2 * (p4Fam Δ).edgeW s + Δ * rStar (edgeU0 s) ∧
        |Etilde0 s| ≤ max (2 * (p4Fam Δ).edgeW s) (Δ * rStar (edgeU0 s))) ∧
      IntervalIntegrable (fun s => max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s))
        volume 0 1 ∧
      2 / π * ∫ s in (0 : ℝ)..1,
          max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) ≤ 373 / 100 * Δ ^ 2 ∧
      ∀ {a : ℝ} {N μ j k : ℕ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) = Δ →
        ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        let u : ℝ := edgeU (AOf κ Δ) s
        let W : ℝ := (p4Fam Δ).edgeW s
        ‖Complex.exp (-(a : ℂ) * (p4Fam Δ).edgeH s) *
            multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((u : ℂ) + Complex.I / 2)‖ ≤
          2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
            Real.log (2 + a) * Real.exp (a * Etilde0 s) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨Em', e', Etilde0, hEm'_meas, he'_meas, hEt_meas, hEm'_maj, hEqs, he'_bd, hEm'_bd,
    hInt, hBud⟩ := k1_edge_clamped E hκ hΔ0 hδΔ hΔ1
  refine ⟨Em', e', Etilde0, hEm'_meas, he'_meas, hEt_meas, hEm'_maj,
    fun s hs => ⟨(hEqs s hs).2.2.1, (he'_bd s hs).1, (he'_bd s hs).2.2, (hEm'_bd s hs).2.2⟩,
    hInt, hBud, fun {a N μ j k} ha hN hN1 hμ hj {Φ} hΦ {s} hs => ?_⟩
  subst hj
  intro u W
  have hK14 := p4Fam_eqK14_majorant E.k1_pos (k := k) ha hN hN1 hμ (by linarith) hΦ hEm'_maj hs
  have hexp : ‖Complex.exp (-(a : ℂ) * (p4Fam ((j : ℝ) / (2 * a))).edgeH s)‖ =
      Real.exp (-a * ((p4Fam ((j : ℝ) / (2 * a))).edgeH s).re) := by
    rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  rw [norm_mul, hexp]
  have hmul := mul_le_mul_of_nonneg_left hK14
    (Real.exp_nonneg (-a * ((p4Fam ((j : ℝ) / (2 * a))).edgeH s).re))
  refine hmul.trans_eq ?_
  have hcomb : Real.exp (-a * ((p4Fam ((j : ℝ) / (2 * a))).edgeH s).re) *
      Real.exp (a * max (Em' s) (W - gammaK)) = Real.exp (a * Etilde0 s) := by
    rw [← Real.exp_add, ← (hEqs s hs).2.2.2]
    congr 1; ring
  calc Real.exp (-a * ((p4Fam ((j : ℝ) / (2 * a))).edgeH s).re) *
        (2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * max (Em' s) (W - gammaK)) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))
      = 2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) *
          (Real.exp (-a * ((p4Fam ((j : ℝ) / (2 * a))).edgeH s).re) *
            Real.exp (a * max (Em' s) (W - gammaK))) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by ring
    _ = _ := by rw [hcomb]

/-- **`eq:K14` directly from `SpinZEnclosures` (`k2_edge`, `spinnotes:K4`(2)) in harmonically
subtracted form with measurable clamped envelope `Ecorr'`:**
for `s ∈ (0, 1)`, `u = edgeU (AOf kappaStar Δ) s`,
`‖exp(-a Δ h_{4,0}(-i/s)) F^{(M_{4,0}, k)}_{Φ, j}(u + i/2)‖ ≤ 2000000 π² (1 + W) N² μ a² (1 + u)² log(2 + a) exp(a Ecorr' s) M[Φ]`. -/
theorem k2_edge_eqK14 (E : SpinZEnclosures) {Δ : ℝ}
    (hΔ0 : 1 / 20000 ≤ Δ) (hΔ1 : Δ ≤ 38 / 10000) :
    ∃ Em' Ecorr' : ℝ → ℝ,
      Measurable Em' ∧
      Measurable Ecorr' ∧
      IsEdgeMaj (p40Fam Δ) kappaStar Δ Em' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, |Ecorr' s| ≤ 2 * (p40Fam Δ).edgeW s ∧ -gammaK ≤ Ecorr' s) ∧
      IntervalIntegrable (edgeG (p40Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s))) volume 0 1 ∧
      2 / π * ∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s <
        84 / 10 * Δ ^ 2 + 165 / 100000 * Δ ∧
      ∀ {a : ℝ} {N μ j k : ℕ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) = Δ →
        ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        let u : ℝ := edgeU (AOf kappaStar Δ) s
        let W : ℝ := (p40Fam Δ).edgeW s
        ‖Complex.exp (-(a : ℂ) * (p40Fam Δ).edgeH s) *
            multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P 4 2 p40Coef (-Complex.I / (s : ℂ))))
              ((u : ℂ) + Complex.I / 2)‖ ≤
          2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
            Real.log (2 + a) * Real.exp (a * Ecorr' s) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨Em', Ecorr', hEm'_meas, hEc_meas, hEm'_maj, hbd, hInt, hBud⟩ :=
    k2_edge_clamped E hΔ0 hΔ1
  refine ⟨Em', Ecorr', hEm'_meas, hEc_meas, hEm'_maj,
    fun s hs => ⟨(hbd s hs).2.2.2.1, (hbd s hs).2.2.2.2⟩,
    hInt, hBud, fun {a N μ j k} ha hN hN1 hμ hj {Φ} hΦ {s} hs => ?_⟩
  subst hj
  intro u W
  have hK14 := p40Fam_eqK14_majorant (k := k) ha hN hN1 hμ (by linarith) hΦ hEm'_maj hs
  have hexp : ‖Complex.exp (-(a : ℂ) * (p40Fam ((j : ℝ) / (2 * a))).edgeH s)‖ =
      Real.exp (-a * ((p40Fam ((j : ℝ) / (2 * a))).edgeH s).re) := by
    rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  rw [norm_mul, hexp]
  have hmul := mul_le_mul_of_nonneg_left hK14
    (Real.exp_nonneg (-a * ((p40Fam ((j : ℝ) / (2 * a))).edgeH s).re))
  refine hmul.trans_eq ?_
  have hcomb : Real.exp (-a * ((p40Fam ((j : ℝ) / (2 * a))).edgeH s).re) *
      Real.exp (a * max (Em' s) (W - gammaK)) = Real.exp (a * Ecorr' s) := by
    rw [← Real.exp_add, ← (hbd s hs).2.2.1]
    congr 1; ring
  calc Real.exp (-a * ((p40Fam ((j : ℝ) / (2 * a))).edgeH s).re) *
        (2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * max (Em' s) (W - gammaK)) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))
      = 2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) *
          (Real.exp (-a * ((p40Fam ((j : ℝ) / (2 * a))).edgeH s).re) *
            Real.exp (a * max (Em' s) (W - gammaK))) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by ring
    _ = _ := by rw [hcomb]

/-- **Combined clamped measurable boundary budget (`spinnotes:K4`(1), `D_tot < 14.67 < 16.46`):**
for `κ ∈ [κ_* - 10⁻⁴, κ_*]`, `0 < Δ ≤ 5 × 10⁻⁵`, `κ_* - κ ≤ Δ`, produces measurable clamped
witnesses `(Em', Etilde0, Tm')` satisfying `IsEdgeMaj`, `IsSlitMajTrial`, pointwise Wiener caps,
and the Lemma K.4(1) combined boundary integral bound
`2 / π * ∫₀¹ Etilde0 + 2 / π * ∫₀¹ Tm' / v² ≤ -Δ * szD0 + (1467 / 100) * Δ²`. -/
theorem k1_boundary_budget_clamped (E : SpinZEnclosures) {κ Δ : ℝ}
    (hκ : κ ∈ Icc (kappaStar - 1 / 10000) kappaStar) (hΔ0 : 0 < Δ)
    (hδΔ : kappaStar - κ ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    ∃ Em' Etilde0 Tm' : ℝ → ℝ,
      Measurable Em' ∧
      Measurable Etilde0 ∧
      Measurable Tm' ∧
      IsEdgeMaj (p4Fam Δ) κ Δ Em' ∧
      IsSlitMajTrial (p4Fam Δ) κ Δ Tm' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        Etilde0 s = max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) -
          Δ * rStar (edgeU0 s) ∧
        |Etilde0 s| ≤ max (2 * (p4Fam Δ).edgeW s) (Δ * rStar (edgeU0 s))) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v ∧ Tm' v ≤ 2 * Δ * (p4Slit v).W) ∧
      IntervalIntegrable Etilde0 volume 0 1 ∧
      IntervalIntegrable (fun v => Tm' v / v ^ 2) volume 0 1 ∧
      2 / π * (∫ s in (0 : ℝ)..1, Etilde0 s) +
          2 / π * (∫ v in (0 : ℝ)..1, Tm' v / v ^ 2) ≤ -Δ * szD0 + 1467 / 100 * Δ ^ 2 := by
  obtain ⟨Em', e', Etilde0, hEm'_m, _, hEt_m, hEm'_maj, hEqs, _, hEm'_bd, hEi, hEb⟩ :=
    k1_edge_clamped E hκ hΔ0 hδΔ hΔ1
  obtain ⟨Tm', hTm'_m, hTm'_maj, hTm'_cap, hTi, hTb⟩ :=
    k1_slit_clamped E hκ hΔ0 hδΔ hΔ1
  have hEt_ae : EqOn Etilde0
      (fun s => max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) -
        Δ * rStar (edgeU0 s)) (Ioo (0 : ℝ) 1) := fun s hs => by
    rw [(hEqs s hs).2.2.1, ← (hEqs s hs).2.1]
  have hSub_int : IntervalIntegrable
      (fun s => max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) -
        Δ * rStar (edgeU0 s)) volume 0 1 :=
    hEi.sub (rStar_edgeU0_intervalIntegrable_local.const_mul Δ)
  have hEt_int : IntervalIntegrable Etilde0 volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hSub_int).congr_fun
        hEt_ae.symm measurableSet_Ioo)
  have hEt_eq_int : ∫ s in (0 : ℝ)..1, Etilde0 s =
      (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s)) -
        ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hEt_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub hEi (rStar_edgeU0_intervalIntegrable_local.const_mul Δ)]
  have hr : 2 / π * ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) = Δ * szD0 := by
    rw [intervalIntegral.integral_const_mul]; unfold szD0; ring
  refine ⟨Em', Etilde0, Tm', hEm'_m, hEt_m, hTm'_m, hEm'_maj, hTm'_maj,
    fun s hs => ⟨hEt_ae hs, (hEm'_bd s hs).2.2⟩, hTm'_cap, hEt_int, hTi, ?_⟩
  rw [hEt_eq_int, mul_sub]
  rw [hr]
  linarith

/-- **Measurable clamped small-spin effective tip slope (`spinnotes:K4`(1), `spinnotes:L3a`,
`SPINZ_PARTL_PLAN.md` §9):** given the quadratic plain tip bound
`szF12 (kappaStar - δ) Δ ≤ szD0 * Δ - 588 / 10 * Δ² - 7 * δ` (supplied by `szF12_small_spin`),
upgrades `smallSpin_sigma_ge_seven` to measurable clamped witnesses `(Em', Etilde0, Tm')`, giving
`12 C₁^eff ≤ -7 (δ + Δ²)` for `0 ≤ δ ≤ Δ ≤ 1/20000` (and at `δ = 0`, `≤ -40 Δ²`). -/
theorem smallSpin_sigma_ge_seven_clamped_of_quad (E : SpinZEnclosures) {δ Δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδΔ : δ ≤ Δ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20000)
    (hquad : szF12 (kappaStar - δ) Δ ≤ szD0 * Δ - 588 / 10 * Δ ^ 2 - 7 * δ) :
    ∃ Em' Etilde0 Tm' : ℝ → ℝ,
      Measurable Em' ∧
      Measurable Etilde0 ∧
      Measurable Tm' ∧
      IsEdgeMaj (p4Fam Δ) (kappaStar - δ) Δ Em' ∧
      IsSlitMajTrial (p4Fam Δ) (kappaStar - δ) Δ Tm' ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        Etilde0 s = max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) -
          Δ * rStar (edgeU0 s) ∧
        |Etilde0 s| ≤ max (2 * (p4Fam Δ).edgeW s) (Δ * rStar (edgeU0 s))) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v ∧ Tm' v ≤ 2 * Δ * (p4Slit v).W) ∧
      IntervalIntegrable Etilde0 volume 0 1 ∧
      IntervalIntegrable (fun v => Tm' v / v ^ 2) volume 0 1 ∧
      szF12 (kappaStar - δ) Δ +
          2 / π * (∫ s in (0 : ℝ)..1, Etilde0 s) +
          2 / π * (∫ v in (0 : ℝ)..1, Tm' v / v ^ 2) ≤ -7 * δ - 40 * Δ ^ 2 := by
  have hκ : kappaStar - δ ∈ Icc (kappaStar - 1 / 10000) kappaStar := ⟨by linarith, by linarith⟩
  obtain ⟨Em', Etilde0, Tm', hEm'_m, hEt_m, hTm'_m, hEm'_maj, hTm'_maj, hEt_bd, hTm'_cap,
    hEt_int, hTi, hBud⟩ := k1_boundary_budget_clamped E hκ hΔ0 (by linarith) hΔ1
  refine ⟨Em', Etilde0, Tm', hEm'_m, hEt_m, hTm'_m, hEm'_maj, hTm'_maj, hEt_bd, hTm'_cap,
    hEt_int, hTi, ?_⟩
  nlinarith [sq_nonneg Δ]

/-- **Linear slit growth `|Tm'(v(x))| ≤ K_S Δ (1 + |x|)` for `spinZ_eqF29a` (`spinnotes:K1`,
`spinnotes:K4`(1)):** converts the pointwise `2 Δ (p4Slit v).W` cap into the global linear-growth
hypothesis required by `spinZ_eqF29a`, uniformly for `btOf κ Δ ≥ 1/9`. -/
theorem k1_slit_linear_growth (hk : K1PosHyp) :
    ∃ KS : ℝ, 0 < KS ∧
      ∀ {κ Δ : ℝ}, 0 ≤ Δ → 1 / 9 ≤ btOf κ Δ →
      ∀ {Tm' : ℝ → ℝ}, (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v ∧ Tm' v ≤ 2 * Δ * (p4Slit v).W) →
      ∀ x : ℝ, btOf κ Δ < x →
        |Tm' (slitV (btOf κ Δ) x)| ≤ KS * Δ * (1 + |x|) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := p4Slit_W_le_slitX_one hk
  obtain ⟨Cc, hCc_ge1, hCc⟩ := one_add_slitX_one_le (bt_lo := 1 / 9) (by norm_num)
  refine ⟨2 * CW * Cc, by positivity, fun {κ Δ} hΔ hbt {Tm'} hcap x hx => ?_⟩
  have hbt_pos : 0 < btOf κ Δ := by linarith
  have hx_pos : 0 < x := lt_trans hbt_pos hx
  have hv : slitV (btOf κ Δ) x ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt_pos hx
  have h0 := (hcap _ hv).1
  have h1 := (hcap _ hv).2
  have hW : (p4Slit (slitV (btOf κ Δ) x)).W ≤ CW * (1 + slitX 1 (slitV (btOf κ Δ) x)) :=
    hCW _ ⟨hv.1.le, hv.2⟩
  have hX : 1 + slitX 1 (slitV (btOf κ Δ) x) ≤ Cc * (1 + x) := by
    have hcomp := hCc hbt _ hv
    rwa [slitX_slitV hbt_pos hx] at hcomp
  rw [abs_of_nonneg h0, abs_of_pos hx_pos]
  calc Tm' (slitV (btOf κ Δ) x)
      ≤ 2 * Δ * (p4Slit (slitV (btOf κ Δ) x)).W := h1
    _ ≤ 2 * Δ * (CW * (1 + slitX 1 (slitV (btOf κ Δ) x))) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ ≤ 2 * Δ * (CW * (Cc * (1 + x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hCW_pos.le) (by positivity)
    _ = 2 * CW * Cc * Δ * (1 + x) := by ring

/-- **Linear slit growth `|Sm'(v(x))| ≤ K_S Δ (1 + |x|)` for `P_{4,0}` (`spinnotes:K2`,
`spinnotes:K4`(2)):** unconditional (no `k1_pos`), uniformly for `btOf κ Δ ≥ 1/9`. -/
theorem k2_slit_linear_growth :
    ∃ KS : ℝ, 0 < KS ∧
      ∀ {κ Δ : ℝ}, 0 ≤ Δ → 1 / 9 ≤ btOf κ Δ →
      ∀ {Sm' : ℝ → ℝ},
        (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm' v ∧ Sm' v ≤ 2 * Δ * pk0W 4 2 p40Coef (-Complex.I * (v : ℂ))) →
      ∀ x : ℝ, btOf κ Δ < x →
        |Sm' (slitV (btOf κ Δ) x)| ≤ KS * Δ * (1 + |x|) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := pk0W_slit_le_slitX_one 4 2 p40Coef
  obtain ⟨Cc, hCc_ge1, hCc⟩ := one_add_slitX_one_le (bt_lo := 1 / 9) (by norm_num)
  refine ⟨2 * CW * Cc, by positivity, fun {κ Δ} hΔ hbt {Sm'} hcap x hx => ?_⟩
  have hbt_pos : 0 < btOf κ Δ := by linarith
  have hx_pos : 0 < x := lt_trans hbt_pos hx
  have hv : slitV (btOf κ Δ) x ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt_pos hx
  have h0 := (hcap _ hv).1
  have h1 := (hcap _ hv).2
  have hW : pk0W 4 2 p40Coef (-Complex.I * (slitV (btOf κ Δ) x : ℂ)) ≤
      CW * (1 + slitX 1 (slitV (btOf κ Δ) x)) := hCW _ ⟨hv.1.le, hv.2⟩
  have hX : 1 + slitX 1 (slitV (btOf κ Δ) x) ≤ Cc * (1 + x) := by
    have hcomp := hCc hbt _ hv
    rwa [slitX_slitV hbt_pos hx] at hcomp
  rw [abs_of_nonneg h0, abs_of_pos hx_pos]
  calc Sm' (slitV (btOf κ Δ) x)
      ≤ 2 * Δ * pk0W 4 2 p40Coef (-Complex.I * (slitV (btOf κ Δ) x : ℂ)) := h1
    _ ≤ 2 * Δ * (CW * (1 + slitX 1 (slitV (btOf κ Δ) x))) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ ≤ 2 * Δ * (CW * (Cc * (1 + x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hCW_pos.le) (by positivity)
    _ = 2 * CW * Cc * Δ * (1 + x) := by ring

/-- **Uniform `W`-free `eq:K14` and linear edge growth from `SpinZEnclosures.k1_edge`
(`spinnotes:K1`(2), `spinnotes:K4`(1)):** eliminates the `s`-dependent `(1 + W)` factor via
`p4Edge_W_le_edgeU` to produce universal constants `C₄, K_E > 0` with `|Etilde0 s| ≤ K_E Δ (1 + u)`
and `‖exp(-a Δ h_4) F(u + i/2)‖ ≤ C₄ N² μ a² (1 + u)³ log(2 + a) exp(a Etilde0 s) M[Φ]`,
ready for `spinZ_eqF29a`. -/
theorem k1_edge_eqK14_uniform (E : SpinZEnclosures) :
    ∃ C4 KE : ℝ, 0 < C4 ∧ 0 < KE ∧
      ∀ {κ Δ : ℝ}, κ ∈ Icc (kappaStar - 1 / 10000) kappaStar → 0 < Δ →
        kappaStar - κ ≤ Δ → Δ ≤ 1 / 20000 →
      ∃ Em' e' Etilde0 : ℝ → ℝ,
        Measurable Em' ∧
        Measurable e' ∧
        Measurable Etilde0 ∧
        IsEdgeMaj (p4Fam Δ) κ Δ Em' ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          Etilde0 s = e' s - Δ * rStar (edgeU0 s) ∧
          |Etilde0 s| ≤ KE * Δ * (1 + edgeU (AOf κ Δ) s)) ∧
        IntervalIntegrable (fun s => max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s))
          volume 0 1 ∧
        2 / π * ∫ s in (0 : ℝ)..1,
            max 0 (edgeG (p4Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s) ≤ 373 / 100 * Δ ^ 2 ∧
        ∀ {a : ℝ} {N μ j k : ℕ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) = Δ →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
          let u : ℝ := edgeU (AOf κ Δ) s
          ‖Complex.exp (-(a : ℂ) * (p4Fam Δ).edgeH s) *
              multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((u : ℂ) + Complex.I / 2)‖ ≤
            C4 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 3 * Real.log (2 + a) *
              Real.exp (a * Etilde0 s) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := p4Edge_W_le_edgeU E.k1_pos
  refine ⟨2000000 * π ^ 2 * (1 + CW), max (2 * CW) 32, by positivity, by positivity,
    fun {κ Δ} hκ hΔ0 hδΔ hΔ1 => ?_⟩
  obtain ⟨Em', e', Etilde0, hEm'_m, he'_m, hEt_m, hEm'_maj, hbd, hInt, hBud, hK14⟩ :=
    k1_edge_eqK14 E hκ hΔ0 hδΔ hΔ1
  refine ⟨Em', e', Etilde0, hEm'_m, he'_m, hEt_m, hEm'_maj, fun s hs => ?_, hInt, hBud,
    fun {a N μ j k} ha hN hN1 hμ hj {Φ} hΦ {s} hs => ?_⟩
  · have hu_nn : 0 ≤ edgeU (AOf κ Δ) s := edgeU_nonneg_of_mem_Ioo (AOf_nonneg κ Δ) hs
    have hW : (p4Edge s).W ≤ CW * (1 + edgeU (AOf κ Δ) s) := hCW (AOf_nonneg κ Δ) s hs
    have hu0 : 0 ≤ edgeU0 s := by
      unfold edgeU0
      exact div_nonneg (Real.arsinh_nonneg_iff.mpr
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.1.le) (Real.sqrt_nonneg _))) Real.pi_pos.le
    have hr : rStar (edgeU0 s) ≤ 32 := rStar_le_thirty_two hu0
    have h1 : 2 * (p4Fam Δ).edgeW s ≤ max (2 * CW) 32 * Δ * (1 + edgeU (AOf κ Δ) s) := by
      dsimp only [p4Fam]
      calc 2 * (Δ * (p4Edge s).W)
          ≤ 2 * (Δ * (CW * (1 + edgeU (AOf κ Δ) s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hΔ0.le) (by norm_num)
        _ = (2 * CW) * (Δ * (1 + edgeU (AOf κ Δ) s)) := by ring
        _ ≤ max (2 * CW) 32 * (Δ * (1 + edgeU (AOf κ Δ) s)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = max (2 * CW) 32 * Δ * (1 + edgeU (AOf κ Δ) s) := by ring
    have h2 : Δ * rStar (edgeU0 s) ≤ max (2 * CW) 32 * Δ * (1 + edgeU (AOf κ Δ) s) := by
      calc Δ * rStar (edgeU0 s)
          ≤ Δ * 32 := mul_le_mul_of_nonneg_left hr hΔ0.le
        _ ≤ Δ * (32 * (1 + edgeU (AOf κ Δ) s)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hΔ0.le
        _ = 32 * (Δ * (1 + edgeU (AOf κ Δ) s)) := by ring
        _ ≤ max (2 * CW) 32 * (Δ * (1 + edgeU (AOf κ Δ) s)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = max (2 * CW) 32 * Δ * (1 + edgeU (AOf κ Δ) s) := by ring
    exact ⟨(hbd s hs).1, (hbd s hs).2.2.2.trans (max_le h1 h2)⟩
  · intro u
    have h1 := hK14 (k := k) ha hN hN1 hμ hj hΦ hs
    have hu_nn : 0 ≤ u := edgeU_nonneg_of_mem_Ioo (AOf_nonneg κ Δ) hs
    have hW : (p4Edge s).W ≤ CW * (1 + u) := hCW (AOf_nonneg κ Δ) s hs
    have h1W : 1 + (p4Fam Δ).edgeW s ≤ (1 + CW) * (1 + u) := by
      dsimp only [p4Fam]
      have hΔle1 : Δ ≤ 1 := by linarith
      have hW_nn : 0 ≤ (p4Edge s).W := by
        have hζ := neg_I_div_mem_rhp_sdiff hs
        have hw : ‖(p4Edge s).w‖ < 1 := by
          rw [← p4DataHat_edge hs.1 hs.2]
          exact norm_p4DataHat_w_lt_one_closed E.k1_pos hζ.1
            (fun h => hζ.2 (Or.inl h)) (fun h => hζ.2 (Or.inr h))
        exact (p4Edge s).W_nonneg hw
      have h2 : Δ * (p4Edge s).W ≤ 1 * (CW * (1 + u)) :=
        mul_le_mul hΔle1 hW hW_nn zero_le_one
      nlinarith
    have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      integral_nonneg fun _ => abs_nonneg _
    have hL_nn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
    have hrest : 0 ≤ 2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * Etilde0 s) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by positivity
    refine h1.trans ?_
    calc 2000000 * π ^ 2 * (1 + (p4Fam Δ).edgeW s) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * Etilde0 s) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
        = (1 + (p4Fam Δ).edgeW s) *
            (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
              Real.log (2 + a) * Real.exp (a * Etilde0 s) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by ring
      _ ≤ ((1 + CW) * (1 + u)) *
            (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
              Real.log (2 + a) * Real.exp (a * Etilde0 s) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
          mul_le_mul_of_nonneg_right h1W hrest
      _ = _ := by ring

/-- **Uniform `W`-free `eq:K14` and linear edge growth from `SpinZEnclosures.k2_edge`
(`spinnotes:K2`(1), `spinnotes:K4`(2)):** unconditional (no `k1_pos`), giving universal constants
`C₄, K_E > 0` with `|Ecorr' s| ≤ K_E Δ (1 + u)` and
`‖exp(-a Δ h_{4,0}) F(u + i/2)‖ ≤ C₄ N² μ a² (1 + u)³ log(2 + a) exp(a Ecorr' s) M[Φ]`. -/
theorem k2_edge_eqK14_uniform (E : SpinZEnclosures) :
    ∃ C4 KE : ℝ, 0 < C4 ∧ 0 < KE ∧
      ∀ {Δ : ℝ}, 1 / 20000 ≤ Δ → Δ ≤ 38 / 10000 →
      ∃ Em' Ecorr' : ℝ → ℝ,
        Measurable Em' ∧
        Measurable Ecorr' ∧
        IsEdgeMaj (p40Fam Δ) kappaStar Δ Em' ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, |Ecorr' s| ≤ KE * Δ * (1 + edgeU (AOf kappaStar Δ) s)) ∧
        IntervalIntegrable (edgeG (p40Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s))) volume 0 1 ∧
        2 / π * ∫ s in (0 : ℝ)..1, edgeG (p40Fam Δ) Em' (fun s => Δ * rStar (edgeU0 s)) s <
          84 / 10 * Δ ^ 2 + 165 / 100000 * Δ ∧
        ∀ {a : ℝ} {N μ j k : ℕ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) = Δ →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
          let u : ℝ := edgeU (AOf kappaStar Δ) s
          ‖Complex.exp (-(a : ℂ) * (p40Fam Δ).edgeH s) *
              multSlice a Φ N μ j k (multCoeff (a * Δ) (pk0P 4 2 p40Coef (-Complex.I / (s : ℂ))))
                ((u : ℂ) + Complex.I / 2)‖ ≤
            C4 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 3 * Real.log (2 + a) *
              Real.exp (a * Ecorr' s) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := pk0W_edge_le_edgeU 4 2 p40Coef
  refine ⟨2000000 * π ^ 2 * (1 + CW), 2 * CW, by positivity, by positivity,
    fun {Δ} hΔ0 hΔ1 => ?_⟩
  obtain ⟨Em', Ecorr', hEm'_m, hEc_m, hEm'_maj, hbd, hInt, hBud, hK14⟩ :=
    k2_edge_eqK14 E hΔ0 hΔ1
  refine ⟨Em', Ecorr', hEm'_m, hEc_m, hEm'_maj, fun s hs => ?_, hInt, hBud,
    fun {a N μ j k} ha hN hN1 hμ hj {Φ} hΦ {s} hs => ?_⟩
  · have hW : pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) ≤ CW * (1 + edgeU (AOf kappaStar Δ) s) :=
      hCW (AOf_nonneg kappaStar Δ) s hs
    have hWeq : (p40Fam Δ).edgeW s = Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) := by
      dsimp only [p40Fam]; rw [pk0W_p40_edge hs.1 hs.2]
    calc |Ecorr' s| ≤ 2 * (p40Fam Δ).edgeW s := (hbd s hs).1
      _ = 2 * (Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ))) := by rw [hWeq]
      _ ≤ 2 * (Δ * (CW * (1 + edgeU (AOf kappaStar Δ) s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by linarith)) (by norm_num)
      _ = 2 * CW * Δ * (1 + edgeU (AOf kappaStar Δ) s) := by ring
  · intro u
    have h1 := hK14 (k := k) ha hN hN1 hμ hj hΦ hs
    have hu_nn : 0 ≤ u := edgeU_nonneg_of_mem_Ioo (AOf_nonneg kappaStar Δ) hs
    have hW : pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) ≤ CW * (1 + u) :=
      hCW (AOf_nonneg kappaStar Δ) s hs
    have hWeq : (p40Fam Δ).edgeW s = Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) := by
      dsimp only [p40Fam]; rw [pk0W_p40_edge hs.1 hs.2]
    have h1W : 1 + (p40Fam Δ).edgeW s ≤ (1 + CW) * (1 + u) := by
      rw [hWeq]
      have hΔle1 : Δ ≤ 1 := by linarith
      have h2 : Δ * pk0W 4 2 p40Coef (-Complex.I / (s : ℂ)) ≤ 1 * (CW * (1 + u)) :=
        mul_le_mul hΔle1 hW (pk0W_nonneg 4 2 p40Coef _) zero_le_one
      nlinarith
    have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      integral_nonneg fun _ => abs_nonneg _
    have hL_nn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
    have hrest : 0 ≤ 2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * Ecorr' s) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by positivity
    refine h1.trans ?_
    calc 2000000 * π ^ 2 * (1 + (p40Fam Δ).edgeW s) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * Ecorr' s) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
        = (1 + (p40Fam Δ).edgeW s) *
            (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
              Real.log (2 + a) * Real.exp (a * Ecorr' s) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by ring
      _ ≤ ((1 + CW) * (1 + u)) *
            (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
              Real.log (2 + a) * Real.exp (a * Ecorr' s) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
          mul_le_mul_of_nonneg_right h1W hrest
      _ = _ := by ring

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isSlitMajTrial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isSlitMajTrial

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isSlitMajCauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isSlitMajCauchy

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isEdgeMaj_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isEdgeMaj_nonneg

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isEdgeMaj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.clamp_isEdgeMaj

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k1_edge_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k1_edge_clamped

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k1_slit_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k1_slit_clamped

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k2_slit_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k2_slit_clamped

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k2_edge_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k2_edge_clamped

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k3_cover_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k3_cover_clamped

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k1_slit_eqK15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k1_slit_eqK15

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k2_slit_eqK15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k2_slit_eqK15

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k1_edge_eqK14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k1_edge_eqK14

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k2_edge_eqK14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k2_edge_eqK14

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k1_boundary_budget_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k1_boundary_budget_clamped

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.smallSpin_sigma_ge_seven_clamped_of_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.smallSpin_sigma_ge_seven_clamped_of_quad

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k1_slit_linear_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k1_slit_linear_growth

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k2_slit_linear_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k2_slit_linear_growth

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k1_edge_eqK14_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k1_edge_eqK14_uniform

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.k2_edge_eqK14_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.k2_edge_eqK14_uniform

end FormalResearch.ModularBootstrap.Spin.SpinZ
