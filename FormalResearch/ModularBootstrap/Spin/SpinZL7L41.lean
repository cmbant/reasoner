module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Chart
public import FormalResearch.ModularBootstrap.Spin.SpinZL7PotJet
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Circle
public import FormalResearch.ModularBootstrap.Spin.SpinZK4Clamp
public import FormalResearch.ModularBootstrap.Spin.SpinZNearTipSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZChartSqrtW
public import FormalResearch.ModularBootstrap.Spin.SpinZMaxMod
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitPJ

/-!
# SPIN-Z Part L (L9, second module): unfolded Poisson bound `eq:L41` and coarse circle bound `eq:L-polynomial-circle`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.7 (`spinnotes:L7`),
the proof paragraphs "Unfolded Poisson bound" (`eq:L41`) and "Polynomial bounds for inversion tails"
(`eq:airypoly`, `eq:airy-shifted-test`, `eq:L-polynomial-circle`).

Contents:
1. Airy-normalized rows (`eq:L32`, `eq:airy-shifted-test`): `airyCV`, `airyPrefactor`,
   `airyHShifted`, `airyFTilde`, `airyFHat`, and slit-face boundary value `airyFHatSlit`.
2. Combined critical-slit witnesses (`critical_slit_circle_witnesses`): from `SpinZEnclosures`
   alone (`k1_edge_clamped`, `k1_slit_clamped`, `k1_edge_eqK14_uniform`, `k1_slit_linear_growth`,
   `slit_trial_cap`, `szF12_k29`), constructs measurable `(Em, E, S)` at `κ = κ_*` for every
   `0 ≤ Δ ≤ 1/20000` (including `Δ = 0`) satisfying simultaneously `CriticalSlitWitness` (`eq:L34`)
   and `CircleData` (`rowG_bound`, `edgeRow_bound`, `slitRow_bound`).
3. Unfolded square-root chart (`unfoldedG`, `airyCj`, `unfoldedW`, `unfoldedVMap`): bridges
   `SpinZChartSqrtW` to `b_j(-z²)` with divided-difference bound `unfoldedW_divided_difference`,
   real-part bound `unfoldedW_re_sub_le`, and near-slit density comparison on `(-√L_n, √L_n)`.
4. **Unfolded Poisson bound `spinZ_L7_eqL41` (`eq:L41`)**: applies `slitStrip_damped_poissonJensen`
   to `φ(b) · rowG(b)` with `φ(b) = ζ_j(b) / (c_j (1 + ζ_j(b)))`, subtracts the harmonic potential
   `U(b)`, bounds the far slit and edge without dividing by `1 - m`, and applies augmented Jensen on
   the near slit `(-√L_n, √L_n)`.
5. **Polynomial row bound `spinZ_L7_eqAirypoly` (`eq:airypoly`)**, exact shifted inversion
   `airyHShifted_inversion`, exact circle identity `csqrt_re_eq_circle_identity`
   (`y = (√S/2) |1 + u/S|` on `|u| = S`), and **coarse circle bound `spinZ_L7_polynomial_circle`
   (`eq:L-polynomial-circle`)** via `max_modulus_bound_disc` (`eq:L-MM`).
-/

@[expose] public section

open Real Complex Filter Topology Set Metric MeasureTheory Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Airy-normalized rows (`eq:L32`, `eq:airy-shifted-test`) -/

/-- Virasoro Airy normalization constant `C_V = (1 - e^{-4 π ξ_*})² / ξ_*` (`spinnotes:L7`). -/
noncomputable def airyCV : ℝ :=
  (1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar

/-- Normalization prefactor `C_V / (β (12 a)^{2/3})` of `eq:L32`. -/
noncomputable def airyPrefactor (a : ℝ) : ℝ :=
  airyCV / (betaTip * (12 * a) ^ (2 / 3 : ℝ))

/-- Airy-normalized shifted row `\widetilde H_{r, ℓ}(ũ)` (`eq:airy-shifted-test`). -/
noncomputable def airyHShifted (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ r ℓ : ℕ) (u : ℂ) : ℂ :=
  let Δ := (r : ℝ) / (2 * a)
  (airyPrefactor a : ℂ) * Complex.exp (((12 * a : ℝ) : ℂ) * spinLC Δ (airyB a Δ u)) *
    h8F a Φ N μ (r + ℓ) (airyB a Δ u)

/-- Airy-normalized harmonically subtracted multiplied row `\widetilde{\mathcal F}^{(k)}_{n, r}(ũ)`
(`eq:L32`). -/
noncomputable def airyFTilde (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ r k : ℕ) (u : ℂ) : ℂ :=
  let Δ := (r : ℝ) / (2 * a)
  let bt := btOf kappaStar Δ
  (airyPrefactor a : ℂ) * Complex.exp (((12 * a : ℝ) : ℂ) * spinLC Δ (airyB a Δ u)) *
    rowG bt a Φ N μ r k (airyB a Δ u)

/-- Rescaled Airy-normalized multiplied row
`\widehat{\mathcal F}^{(k)}_{n, r}(ũ) = q_0^{-k} \widetilde{\mathcal F}^{(k)}_{n, r}(ũ)`
(`eq:L32`). -/
noncomputable def airyFHat (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ r k : ℕ) (u : ℂ) : ℂ :=
  ((q0 : ℂ)⁻¹ ^ k) * airyFTilde a Φ N μ r k u

/-- Slit-face boundary value of `\widehat{\mathcal F}^{(k)}_{n, j}` at `ũ = -t²` (`t ∈ ℝ`),
evaluated at `x = √(b_{t,j}² + (s_a / (4a)) t²) ≥ b_{t,j}`. By conjugate symmetry
(`rowG_conj`), both slit faces have the same modulus `‖airyFHatSlit a Φ N μ j k t‖`. -/
noncomputable def airyFHatSlit (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (t : ℝ) : ℂ :=
  let Δ := (j : ℝ) / (2 * a)
  let bt := btOf kappaStar Δ
  let x := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
  ((q0 : ℂ)⁻¹ ^ k) * (airyPrefactor a : ℂ) *
    Complex.exp (((12 * a * spinL Δ x : ℝ) : ℂ)) * slitRow bt a Φ N μ j k x

lemma airyCV_pos : 0 < airyCV := by
  unfold airyCV
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hexp : Real.exp (-4 * π * xiStar) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1 : 0 < 1 - Real.exp (-4 * π * xiStar) := by linarith
  positivity

lemma airyPrefactor_pos {a : ℝ} (ha : 0 < a) : 0 < airyPrefactor a := by
  unfold airyPrefactor
  have hCV := airyCV_pos
  have hβ := betaTip_pos
  positivity

lemma airyPrefactor_le {a : ℝ} (ha : 1 ≤ a) : airyPrefactor a ≤ airyCV / betaTip := by
  unfold airyPrefactor
  have hCV := airyCV_pos
  have hβ := betaTip_pos
  have h12 : (1 : ℝ) ≤ (12 * a) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hden : betaTip ≤ betaTip * (12 * a) ^ (2 / 3 : ℝ) := by nlinarith
  exact div_le_div_of_nonneg_left hCV.le hβ hden

lemma norm_airyFTilde {a : ℝ} (ha : 0 < a) (Φ : ℝ × ℝ → ℝ) (N μ r k : ℕ) (u : ℂ) :
    ‖airyFTilde a Φ N μ r k u‖ =
      airyPrefactor a * Real.exp (12 * a * (spinLC ((r : ℝ) / (2 * a)) (airyB a ((r : ℝ) / (2 * a)) u)).re) *
        ‖rowG (btOf kappaStar ((r : ℝ) / (2 * a))) a Φ N μ r k (airyB a ((r : ℝ) / (2 * a)) u)‖ := by
  unfold airyFTilde
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (airyPrefactor_pos ha).le,
    Complex.norm_exp, Complex.re_ofReal_mul]

lemma norm_airyFHat (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ r k : ℕ) (u : ℂ) :
    ‖airyFHat a Φ N μ r k u‖ = q0⁻¹ ^ k * ‖airyFTilde a Φ N μ r k u‖ := by
  unfold airyFHat
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg q0_pos.le]

lemma norm_airyFHatSlit {a : ℝ} (ha : 0 < a) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (t : ℝ) :
    ‖airyFHatSlit a Φ N μ j k t‖ =
      q0⁻¹ ^ k * airyPrefactor a *
        Real.exp (12 * a * spinL ((j : ℝ) / (2 * a))
          (√(btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 + (airyScale a / (4 * a)) * t ^ 2))) *
        ‖slitRow (btOf kappaStar ((j : ℝ) / (2 * a))) a Φ N μ j k
          (√(btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 + (airyScale a / (4 * a)) * t ^ 2))‖ := by
  unfold airyFHatSlit
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg q0_pos.le, Real.norm_of_nonneg (airyPrefactor_pos ha).le,
    Complex.norm_exp, Complex.ofReal_re]

lemma norm_airyFHatSlit_neg (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (t : ℝ) :
    ‖airyFHatSlit a Φ N μ j k (-t)‖ = ‖airyFHatSlit a Φ N μ j k t‖ := by
  unfold airyFHatSlit; simp

/-! ### Section 2: Combined critical-slit witnesses (`CriticalSlitCircleWitness`) -/

/-- Combined measurable critical-slit witnesses `(Em, E, S)` at `κ = κ_*` satisfying BOTH
`CriticalSlitWitness` (for `eq:L34` and `airyPotV`) AND all boundary/growth fields of `CircleData`
(for `rowG_bound`, `edgeRow_bound`, `slitRow_bound`), plus `0 ≤ S v` on `(0, 1)`. -/
structure CriticalSlitCircleWitness (Δ v₁ Ccap KS KE : ℝ) (Em E S : ℝ → ℝ) : Prop where
  crit : CriticalSlitWitness Δ v₁ Ccap E S
  Em_maj : IsEdgeMaj (p4Fam Δ) kappaStar Δ Em
  S_maj : IsSlitMajTrial (p4Fam Δ) kappaStar Δ S
  S_meas : Measurable S
  E_meas : Measurable E
  E_dom : ∀ s ∈ Ioo (0 : ℝ) 1,
    max (Em s) (Δ * (p4Edge s).W - gammaK) - Δ * (p4Edge s).h.re ≤ E s
  S_lin : ∀ x : ℝ, btOf kappaStar Δ < x → |S (slitV (btOf kappaStar Δ) x)| ≤ KS * (1 + |x|)
  E_lin : ∀ u : ℝ, 0 < u → |E (edgeS (btOf kappaStar Δ) u)| ≤ KE * (1 + |u|)

lemma CriticalSlitCircleWitness.toCircleData {a Δ v₁ Ccap KS KE : ℝ} {N μ j : ℕ}
    {Φ : ℝ × ℝ → ℝ} {Em E S : ℝ → ℝ}
    (hW : CriticalSlitCircleWitness Δ v₁ Ccap KS KE Em E S)
    (hΔeq : (j : ℝ) / (2 * a) = Δ) (ha : 100 ≤ a) (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    (hNμ : (N + μ : ℝ) ≤ a) (hΔ2 : Δ ≤ 2 / 25) (hκ : 0 < kappaStar - 2 * Δ)
    (hΦ : SpinTestClass a Φ) (hKS : 0 ≤ KS) (hKE : 0 ≤ KE) :
    CircleData kappaStar a N μ j Φ Em E S KS KE where
  ha := ha
  hN := hN
  hN1 := hN1
  hμ := hμ
  hNμ := hNμ
  hΔ := hΔeq.symm ▸ hΔ2
  hκ := hΔeq.symm ▸ hκ
  hΦ := hΦ
  hEm := hΔeq.symm ▸ hW.Em_maj
  hTm := hΔeq.symm ▸ hW.S_maj
  hTm_meas := hW.S_meas
  hEh_meas := hW.E_meas
  hEh_dom := hΔeq.symm ▸ hW.E_dom
  hKS := hKS
  hKE := hKE
  hS_cap := hΔeq.symm ▸ hW.S_lin
  hE_cap := hΔeq.symm ▸ hW.E_lin

private lemma isEdgeMaj_zero_kappaStar : IsEdgeMaj (p4Fam 0) kappaStar 0 (fun _ => 0) := by
  intro s hs r hr θ _
  have hp : ((p4Fam 0).edgeP s (qEdge (edgeU (AOf kappaStar 0) s) 0 r θ)).re = 0 := by
    simp [p4Fam]
  rw [hp, add_zero]
  unfold edgeQuad
  have hvL_pos : 0 < (bL (edgeU (AOf kappaStar 0) s) 0).im :=
    bL_im_pos (edgeU_pos_of_nonneg (AOf_nonneg kappaStar 0) hs.1 hs.2).le (by norm_num)
  have hterm2 : 0 ≤ 2 * (edgeU (AOf kappaStar 0) s ^ 2 + 1 / 4) *
      ((bL (edgeU (AOf kappaStar 0) s) 0).re ^ 2 + (bL (edgeU (AOf kappaStar 0) s) 0).im ^ 2) /
      (bL (edgeU (AOf kappaStar 0) s) 0).im *
      Real.sin (θ - Real.arctan (-(bL (edgeU (AOf kappaStar 0) s) 0).re /
        (bL (edgeU (AOf kappaStar 0) s) 0).im)) ^ 2 := by positivity
  simp only [mul_zero, zero_div, zero_add]
  nlinarith

private lemma isSlitMajTrial_zero_kappaStar : IsSlitMajTrial (p4Fam 0) kappaStar 0 (fun _ => 0) := by
  intro v _
  refine ⟨le_rfl, fun t ht θ => ?_⟩
  simp only [p4Fam, Complex.ofReal_zero, zero_mul, sub_self, Complex.zero_re, zero_sub]
  have hq : 0 ≤ 2 * π * t ^ 2 / (√(slitX (AOf kappaStar 0) v ^ 2 + 0) + t) := by positivity
  linarith

private lemma btOf_kappaStar_pos {Δ : ℝ} (hΔ : Δ ≤ xiStar ^ 2 / 2) : 0 < btOf kappaStar Δ :=
  btOf_pos_of_sub_pos (by unfold kappaStar; nlinarith [xiStar_pos])

private lemma rStar_le_thirty_two_local {u : ℝ} (hu : 0 ≤ u) : rStar u ≤ 32 := by
  unfold rStar
  have hpi := Real.pi_pos
  have hpi4 : π < 4 := Real.pi_lt_four
  have hch_pos : 0 < Real.cosh (π * u) := Real.cosh_pos _
  have hch_ge1 : 1 ≤ Real.cosh (π * u) := Real.one_le_cosh _
  have hch_le : Real.cosh (π * u) ≤ Real.exp (π * u) := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(π * u)) ≤ Real.exp (π * u) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hsq : √(Real.cosh (π * u) ^ 2 + 1) ≤ 2 * Real.exp (π * u) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith
  have hars : Real.arsinh (Real.cosh (π * u)) ≤ Real.log 3 + π * u := by
    unfold Real.arsinh
    have h1 : Real.cosh (π * u) + √(1 + Real.cosh (π * u) ^ 2) ≤ 3 * Real.exp (π * u) := by
      rw [add_comm 1]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    exact h2
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hden : 0 < u ^ 2 + 1 / 4 := by positivity
  rw [div_le_iff₀ hden]
  have hquad : 0 ≤ (u - 1 / 2) ^ 2 := sq_nonneg _
  nlinarith

private lemma btOf_kappaStar_ge_one_ninth {Δ : ℝ} (hΔ : Δ ≤ 1 / 20000) :
    1 / 9 ≤ btOf kappaStar Δ := by
  have hξ := xiStar_gt_028
  have hsub : 4 * (1 / 9 : ℝ) ^ 2 ≤ kappaStar - 2 * Δ := by
    unfold kappaStar; nlinarith
  unfold btOf
  rw [max_eq_right (by linarith : 0 ≤ kappaStar - 2 * Δ)]
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- **Combined critical-slit witnesses at `κ = κ_*`** (`spinnotes:K4`(1), `spinnotes:L7`):
from `SpinZEnclosures` alone, there exist universal `v₁ ∈ (0, 1/2]`, `Ccap ≥ 0`, `KS > 0`, `KE > 0`
such that every `0 ≤ Δ ≤ 1/20000` (including `Δ = 0`) admits measurable `(Em, E, S)` satisfying
`CriticalSlitCircleWitness Δ v₁ Ccap KS KE Em E S`. -/
theorem critical_slit_circle_witnesses (E_enc : SpinZEnclosures) :
    ∃ v₁ Ccap KS KE : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧ 0 < KS ∧ 0 < KE ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 20000 →
        ∃ Em E S : ℝ → ℝ, CriticalSlitCircleWitness Δ v₁ Ccap KS KE Em E S := by
  obtain ⟨v₁, Ccap, hv₁, hv₁h, hCcap, hcap⟩ := slit_trial_cap
  obtain ⟨KS, hKS, hSlin⟩ := k1_slit_linear_growth E_enc.k1_pos
  obtain ⟨CW_e, hCWe, hW_edge⟩ := p4Edge_W_le_edgeU E_enc.k1_pos
  set KE : ℝ := max (2 * CW_e) 32 with hKE_def
  have hKE_pos : 0 < KE := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨v₁, Ccap, KS, KE, hv₁, hv₁h, hCcap, hKS, hKE_pos, fun Δ hΔ0 hΔ1 => ?_⟩
  rcases hΔ0.eq_or_lt with rfl | hΔpos
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, isEdgeMaj_zero_kappaStar,
      isSlitMajTrial_zero_kappaStar, measurable_const, measurable_const, ?_, ?_, ?_⟩
    · refine ⟨integrableOn_zero, by simp, fun v _ => by simp, by simp, by simp,
        by simp [szF12_kappaStar_zero]⟩
    · intro s _
      have hg : 0 < gammaK := by
        unfold gammaK; exact div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 1728)) (by norm_num)
      simp only [zero_mul, zero_sub, sub_zero, max_le_iff]
      exact ⟨le_rfl, by linarith⟩
    · intro x _; rw [abs_zero]; positivity
    · intro u _; rw [abs_zero]; positivity
  · have hκ : kappaStar ∈ Icc (kappaStar - 1 / 10000) kappaStar := ⟨by linarith, le_rfl⟩
    obtain ⟨Em, e', Etilde0, hEm_m, he'_m, hEt_m, hEm_maj, hEt_eq, he'_bd, hEm_bd, hEi, hEb⟩ :=
      k1_edge_clamped E_enc hκ hΔpos (by linarith) hΔ1
    obtain ⟨Tm0, hTm0_m, hTm0_maj, hTm0_cap, hTi, hTb⟩ :=
      k1_slit_clamped E_enc hκ hΔpos (by linarith) hΔ1
    -- Clamp `Tm0` on `Iic v₁` by `Ccap Δ² v²` while preserving measurability!
    let S : ℝ → ℝ := Set.piecewise (Set.Iic v₁) (fun v => min (Tm0 v) (Ccap * Δ ^ 2 * v ^ 2)) Tm0
    have hS_meas : Measurable S :=
      Measurable.piecewise measurableSet_Iic
        (hTm0_m.min (measurable_const.mul (measurable_id.pow_const 2))) hTm0_m
    have hS_le : ∀ v, S v ≤ Tm0 v := fun v => by
      by_cases hv : v ≤ v₁
      · simp [S, Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 hv)]
      · have hv' : v ∉ Set.Iic v₁ := fun hm => hv (Set.mem_Iic.1 hm)
        simp [S, Set.piecewise_eq_of_notMem _ _ _ hv']
    have hS_cap_v : ∀ v : ℝ, 0 < v → v ≤ v₁ → S v ≤ Ccap * Δ ^ 2 * v ^ 2 := fun v _ hv => by
      simp [S, Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 hv)]
    have hS_maj : IsSlitMajTrial (p4Fam Δ) kappaStar Δ S := by
      intro v hv
      obtain ⟨h0, hT⟩ := hTm0_maj v hv
      refine ⟨?_, fun t ht θ => ?_⟩
      · by_cases h : v ≤ v₁
        · simp only [S, Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 h)]
          exact le_min h0 (by have := hv.1; positivity)
        · have h' : v ∉ Set.Iic v₁ := fun hm => h (Set.mem_Iic.1 hm)
          simp only [S, Set.piecewise_eq_of_notMem _ _ _ h']; exact h0
      · by_cases h : v ≤ v₁
        · simp only [S, Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 h)]
          exact le_min (hT t ht θ) (hcap kappaStar Δ le_rfl hΔpos (by linarith) v hv.1 h t ht θ)
        · have h' : v ∉ Set.Iic v₁ := fun hm => h (Set.mem_Iic.1 hm)
          simp only [S, Set.piecewise_eq_of_notMem _ _ _ h']; exact hT t ht θ
    have hS_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ S v := fun v hv => (hS_maj v hv).1
    have hS_cap_W : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ S v ∧ S v ≤ 2 * Δ * (p4Slit v).W := fun v hv =>
      ⟨hS_nn v hv, (hS_le v).trans (hTm0_cap v hv).2⟩
    have hS_tip : ∀ v ∈ Ioc (0 : ℝ) v₁, |S v| ≤ Ccap * Δ ^ 2 * v ^ 2 := fun v hv => by
      rw [abs_of_nonneg (hS_nn v ⟨hv.1, lt_of_le_of_lt hv.2 (by linarith)⟩)]
      exact hS_cap_v v hv.1 hv.2
    have hTi_ioo : IntegrableOn (fun v => Tm0 v / v ^ 2) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hTi
    have hS_int : IntegrableOn (fun v => S v / v ^ 2) (Ioo 0 1) := by
      refine hTi_ioo.mono' ((hS_meas.div (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have h0 : 0 ≤ S v / v ^ 2 := div_nonneg (hS_nn v hv) (sq_nonneg v)
      rw [Real.norm_of_nonneg h0]
      exact div_le_div_of_nonneg_right (hS_le v) (sq_nonneg v)
    have hS_int_le : ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Tm0 v / v ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on hS_int hTi_ioo measurableSet_Ioo fun v hv =>
        div_le_div_of_nonneg_right (hS_le v) (sq_nonneg v)
    have hS_abs_le : ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 ≤ 547 / 100 * π * Δ ^ 2 := by
      have hcongr : ∫ v in Ioo (0 : ℝ) 1, |S v| / v ^ 2 = ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [abs_of_nonneg (hS_nn v hv)]
      rw [hcongr]
      have h1 : 2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) ≤ 1094 / 100 * Δ ^ 2 :=
        (mul_le_mul_of_nonneg_left hS_int_le (by positivity)).trans hTb
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ π / 2)
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      have he : 2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) * (π / 2) =
          ∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2 := by field_simp
      rw [he] at h2; linarith
    -- Edge properties from `Etilde0`
    have hEi_ioo : IntegrableOn (fun s => max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s))
        (Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hEi
    have hr_ioo : IntegrableOn (fun s => Δ * rStar (edgeU0 s)) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (rStar_edgeU0_intervalIntegrable.const_mul Δ)
    have hEt_congr : ∀ s ∈ Ioo (0 : ℝ) 1,
        Etilde0 s = max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) -
          Δ * rStar (edgeU0 s) := fun s hs => by
      rw [(hEt_eq s hs).2.2.1, (hEt_eq s hs).2.1]
    have hEt_int : IntegrableOn Etilde0 (Ioo 0 1) :=
      (hEi_ioo.sub hr_ioo).congr_fun (fun s hs => (hEt_congr s hs).symm) measurableSet_Ioo
    have hr_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ rStar (edgeU0 s) := fun s hs => by
      unfold rStar
      have hars : 0 ≤ Real.arsinh (Real.cosh (π * edgeU0 s)) := by
        rw [← Real.sinh_nonneg_iff, Real.sinh_arsinh]; exact (Real.cosh_pos _).le
      positivity
    have hE_norm1 : ∫ s in Ioo (0 : ℝ) 1, |Etilde0 s| ≤ 3 * π * Δ := by
      have hdom : ∫ s in Ioo (0 : ℝ) 1, |Etilde0 s| ≤
          ∫ s in Ioo (0 : ℝ) 1,
            (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) +
              Δ * rStar (edgeU0 s)) := by
        refine setIntegral_mono_on hEt_int.abs (hEi_ioo.add hr_ioo) measurableSet_Ioo fun s hs => ?_
        rw [hEt_congr s hs]
        have h1 : 0 ≤ max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) :=
          le_max_left _ _
        have h2 : 0 ≤ Δ * rStar (edgeU0 s) := mul_nonneg hΔpos.le (hr_nn s hs)
        rw [abs_le]; constructor <;> linarith
      rw [integral_add hEi_ioo hr_ioo] at hdom
      have hI1 : ∫ s in Ioo (0 : ℝ) 1,
            max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) ≤
          373 / 200 * π * Δ ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        have h1 := mul_le_mul_of_nonneg_right hEb (by positivity : 0 ≤ π / 2)
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        have he : 2 / π * (∫ s in (0 : ℝ)..1,
              max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s)) * (π / 2) =
            ∫ s in (0 : ℝ)..1,
              max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) := by field_simp
        rw [he] at h1; linarith
      have hI2 : ∫ s in Ioo (0 : ℝ) 1, Δ * rStar (edgeU0 s) ≤ 5 / 2 * π * Δ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        have hr := rStar_edgeU0_integral_eq Δ
        have hd0 : szD0 ≤ 5 := szD0_le_five
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        have he : ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) = π / 2 * (Δ * szD0) := by
          rw [← hr]; field_simp
        rw [he]
        have hpos : 0 ≤ π / 2 * Δ := by positivity
        linarith [mul_le_mul_of_nonneg_left hd0 hpos]
      have h3 : 373 / 200 * π * Δ ^ 2 ≤ 1 / 2 * π * Δ := by
        have hpos : 0 ≤ π * Δ := by positivity
        linarith [mul_le_mul_of_nonneg_right (show 373 / 200 * Δ ≤ 1 / 2 by linarith) hpos]
      linarith
    have hslope : szF12 kappaStar Δ + 2 / π * (∫ s in Ioo (0 : ℝ) 1, Etilde0 s) +
        2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) ≤ -40 * Δ ^ 2 := by
      have hquad := szF12_k29 E_enc Δ ⟨hΔpos.le, by linarith⟩
      have hE_eq : ∫ s in Ioo (0 : ℝ) 1, Etilde0 s =
          (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s)) -
            ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) := by
        rw [setIntegral_congr_fun measurableSet_Ioo hEt_congr, integral_sub hEi_ioo hr_ioo,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hE_bud : 2 / π * (∫ s in Ioo (0 : ℝ) 1, Etilde0 s) ≤ -Δ * szD0 + 373 / 100 * Δ ^ 2 := by
        rw [hE_eq, mul_sub, rStar_edgeU0_integral_eq Δ]; linarith
      have hS_bud : 2 / π * (∫ v in Ioo (0 : ℝ) 1, S v / v ^ 2) ≤ 1094 / 100 * Δ ^ 2 :=
        (mul_le_mul_of_nonneg_left hS_int_le (by positivity)).trans hTb
      nlinarith [sq_nonneg Δ]
    -- Linear growth caps `S_lin` and `E_lin`
    have hbt_ge : 1 / 9 ≤ btOf kappaStar Δ := btOf_kappaStar_ge_one_ninth hΔ1
    have hbt_pos : 0 < btOf kappaStar Δ := by linarith
    have hS_lin_bd : ∀ x : ℝ, btOf kappaStar Δ < x →
        |S (slitV (btOf kappaStar Δ) x)| ≤ KS * (1 + |x|) := by
      intro x hx
      have h1 := hSlin hΔpos.le hbt_ge hS_cap_W x hx
      have h2 : KS * Δ * (1 + |x|) ≤ KS * (1 + |x|) := by
        have hnn : 0 ≤ KS * (1 + |x|) := by positivity
        nlinarith
      exact h1.trans h2
    have hE_lin_bd : ∀ u : ℝ, 0 < u → |Etilde0 (edgeS (btOf kappaStar Δ) u)| ≤ KE * (1 + |u|) := by
      intro u hu
      obtain ⟨hs0, hs1, hsu, -⟩ := zetaB_tendsto_edge_quarter hbt_pos hu
      set s := edgeS (btOf kappaStar Δ) u
      have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
      have h1 := (hEm_bd s hs).2.2
      have hW_le : (p4Edge s).W ≤ CW_e * (1 + u) := by
        have h2 := hW_edge (aOfBt_nonneg (btOf kappaStar Δ)) s hs
        rw [show edgeU (aOfBt (btOf kappaStar Δ)) s = u from hsu] at h2; exact h2
      have hfamW : (p4Fam Δ).edgeW s = Δ * (p4Edge s).W := rfl
      have hr_le : rStar (edgeU0 s) ≤ 32 := rStar_le_thirty_two_local (edgeU0_nonneg hs0.le)
      have h1u : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
      have hu_eq : 1 + u = 1 + |u| := by rw [abs_of_pos hu]
      refine h1.trans (max_le ?_ ?_)
      · rw [hfamW]
        have hWnn : 0 ≤ (p4Edge s).W := by
          have hb := (hEm_bd s hs).1
          rw [hfamW] at hb
          exact (mul_nonneg_iff_of_pos_left hΔpos).mp ((abs_nonneg _).trans hb)
        calc 2 * (Δ * (p4Edge s).W) ≤ 2 * (1 * (CW_e * (1 + u))) := by nlinarith
          _ = 2 * CW_e * (1 + |u|) := by rw [hu_eq]; ring
          _ ≤ KE * (1 + |u|) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · calc Δ * rStar (edgeU0 s) ≤ 1 * 32 := by have := hr_nn s hs; nlinarith
          _ ≤ 32 * (1 + |u|) := by nlinarith
          _ ≤ KE * (1 + |u|) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hE_dom : ∀ s ∈ Ioo (0 : ℝ) 1,
        max (Em s) (Δ * (p4Edge s).W - gammaK) - Δ * (p4Edge s).h.re ≤ Etilde0 s := by
      intro s hs
      have heq := (hEt_eq s hs).2.2.2
      have h1 : (p4Fam Δ).edgeW s = Δ * (p4Edge s).W := rfl
      have h2 : ((p4Fam Δ).edgeH s).re = Δ * (p4Edge s).h.re := by simp [p4Fam, Complex.mul_re]
      rw [h1, h2] at heq; exact heq.le
    exact ⟨Em, Etilde0, S, ⟨hEt_int, hS_int, hS_tip, hE_norm1, hS_abs_le, hslope⟩,
      hEm_maj, hS_maj, hS_meas, hEt_m, hE_dom, hS_lin_bd, hE_lin_bd⟩

/-- Exact identification of `airyPotV` with `a * (slitHarmonicExt + 12 Re L_Δ)` at `b = airyB`. -/
lemma airyPotV_eq_slitHarmonicExt {a Δ KS : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ xiStar ^ 2 / 2) (hKS : 0 ≤ KS) {E S : ℝ → ℝ} (hS_meas : Measurable S)
    (hS_cap : ∀ x : ℝ, btOf kappaStar Δ < x → |S (slitV (btOf kappaStar Δ) x)| ≤ KS * (1 + |x|))
    {u : ℂ} (hslit : u ∈ Complex.slitPlane) (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0) :
    let bt := btOf kappaStar Δ
    let b := airyB a Δ u
    let ζ := airyZeta a Δ u
    airyPotV a Δ E S u =
      a * (slitHarmonicExt (aOfBt bt) Δ (fun x => S (slitV bt x)) (fun t => E (edgeS bt t)) ζ +
        12 * (spinLC Δ b).re) := by
  intro bt b ζ
  have hbt : 0 < bt := btOf_kappaStar_pos hΔ
  have hb_mem : b ∈ slitStrip bt := airyB_mem_slitStrip ha hΔ0 hΔ hu hslit
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb_mem
  have hV0 : 12 * uOrig bt Δ b = slitHarmonicExt (aOfBt bt) Δ (fun _ => 0) (fun _ => 0) ζ :=
    twelve_mul_uOrigHolo_re_eq_slitHarmonicExt hΔ0 hζ_re
  have hsplit := slitHarmonicExt_split (bt := bt) (Δ := Δ) (KS := KS)
    (S := fun x => S (slitV bt x)) (E := fun t => E (edgeS bt t))
    hbt hΔ0 hKS hζ_re (hS_meas.comp (measurable_slitV bt)) hS_cap
  have hI1 : (∫ v in Ioo (0 : ℝ) 1, S (slitV bt (slitX (aOfBt bt) v)) * foldedSlitKernel ζ v) =
      ∫ v in Ioo (0 : ℝ) 1, S v * foldedSlitKernel ζ v :=
    setIntegral_congr_fun measurableSet_Ioo fun v hv => by
      show S (slitV bt (slitX (aOfBt bt) v)) * _ = _; rw [slitV_slitX hbt hv]
  have hI2 : (∫ s in Ioo (0 : ℝ) 1, E (edgeS bt (edgeU (aOfBt bt) s)) * foldedEdgeKernel ζ s) =
      ∫ s in Ioo (0 : ℝ) 1, E s * foldedEdgeKernel ζ s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      show E (edgeS bt (edgeU (aOfBt bt) s)) * _ = _; rw [edgeS_edgeU hbt hs]
  unfold airyPotV
  beta_reduce at hsplit
  rw [hsplit, hI1, hI2, ← hV0]
  ring

/-! ### Section 3: Unfolded square-root chart (`SpinZChartSqrtW` bridge for `eq:L41`) -/

/-- The `a`-independent unfolded factor
`g̃(b_t, q) = csqrt(1 / (b_t + csqrt(b_t² + q))) · chiH b_t (-q / (b_t + csqrt(b_t² + q)))`,
satisfying `((-i z) √τ g̃(b_t, τ z²))² = chartSq b_t (b_t - √(b_t² + τ z²))`. -/
noncomputable def unfoldedG (bt : ℝ) (q : ℂ) : ℂ :=
  csqrt (1 / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q))) *
    chiH bt (-q / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)))

/-- Linear chart scale `c_j = √(s_a / (4a)) · √(π tanh(π b_{t,j}) / b_{t,j}) ≍ a^{-1/3}`
(`spinnotes:L7`, `eq:L41`). -/
noncomputable def airyCj (a Δ : ℝ) : ℝ :=
  √(airyScale a / (4 * a)) * √(π * Real.tanh (π * btOf kappaStar Δ) / btOf kappaStar Δ)

/-- Unfolded conformal coordinate `w_j(z) = (-i z) √(s_a/(4a)) g̃(b_{t,j}, (s_a/(4a)) z²)`. -/
noncomputable def unfoldedW (a Δ : ℝ) (z : ℂ) : ℂ :=
  (-Complex.I * z) * ((√(airyScale a / (4 * a)) : ℝ) : ℂ) *
    unfoldedG (btOf kappaStar Δ) (((airyScale a / (4 * a) : ℝ) : ℂ) * z ^ 2)

/-- Real-axis slit-coordinate map `t ↦ v(t) = t √(s_a/(4a)) Re(g̃(b_{t,j}, (s_a/(4a)) t²))`
matching `slitV b_{t,j} (√(b_{t,j}² + (s_a/(4a)) t²))` on `t ≥ 0`. -/
noncomputable def unfoldedVMap (a Δ t : ℝ) : ℝ :=
  t * √(airyScale a / (4 * a)) *
    (unfoldedG (btOf kappaStar Δ) (((airyScale a / (4 * a) * t ^ 2 : ℝ) : ℂ))).re

/-- Uniform chart parameter `v₀` for `unfoldedW` (`Δ ≤ ξ_*²/2`). -/
noncomputable def unfoldedV0 : ℝ := 2 * π * Real.tanh (π * (xiStar / 2))
/-- Uniform chart parameter `M` for `unfoldedW` (`Δ ≤ ξ_*²/2`). -/
noncomputable def unfoldedM : ℝ := 24 * π * (1 + aOfBt xiStar)
/-- Domain radius `r_q` for `unfoldedG` (`‖q‖ ≤ unfoldedRq`). -/
noncomputable def unfoldedRq : ℝ :=
  min (xiStar ^ 2 / 8) (xiStar / 2 * (unfoldedV0 / (64 * unfoldedM)))

private lemma tanh_pos_of_pos_local {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

lemma unfoldedV0_pos : 0 < unfoldedV0 := by
  unfold unfoldedV0
  have hξ := xiStar_pos; have hπ := Real.pi_pos
  have : 0 < Real.tanh (π * (xiStar / 2)) := tanh_pos_of_pos_local (by positivity)
  positivity

lemma unfoldedM_pos : 0 < unfoldedM := by
  unfold unfoldedM; have := Real.pi_pos; have : 0 ≤ aOfBt xiStar := aOfBt_nonneg _; positivity

lemma unfoldedRq_pos : 0 < unfoldedRq := by
  unfold unfoldedRq
  have hξ := xiStar_pos; have hv := unfoldedV0_pos; have hM := unfoldedM_pos
  positivity

private lemma btOf_kappaStar_bounds {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2) :
    xiStar / 2 ≤ btOf kappaStar Δ ∧ btOf kappaStar Δ ≤ xiStar := by
  have hξ := xiStar_pos
  refine ⟨?_, btOf_le_xiStar le_rfl hΔ0⟩
  unfold btOf kappaStar
  rw [max_eq_right (by nlinarith : 0 ≤ 4 * xiStar ^ 2 - 2 * Δ)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

private lemma unfolded_params_ok {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2) :
    unfoldedV0 ≤ 2 * π * Real.tanh (π * btOf kappaStar Δ) ∧
    24 * π * (1 + aOfBt (btOf kappaStar Δ)) ≤ unfoldedM := by
  obtain ⟨hlo, hhi⟩ := btOf_kappaStar_bounds hΔ0 hΔ
  have hξ := xiStar_pos; have hπ := Real.pi_pos
  constructor
  · unfold unfoldedV0
    have hmono : Real.tanh (π * (xiStar / 2)) ≤ Real.tanh (π * btOf kappaStar Δ) := by
      have h1 : ∀ x y : ℝ, x ≤ y → Real.tanh x ≤ Real.tanh y := fun x y hxy => by
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
        have : Real.sinh x * Real.cosh y - Real.sinh y * Real.cosh x = -Real.sinh (y - x) := by
          rw [Real.sinh_sub]; ring
        have hnn : 0 ≤ Real.sinh (y - x) := Real.sinh_nonneg_iff.2 (by linarith)
        linarith
      exact h1 _ _ (by nlinarith)
    nlinarith
  · unfold unfoldedM aOfBt
    have hsh : Real.sinh (π * btOf kappaStar Δ) ≤ Real.sinh (π * xiStar) :=
      Real.sinh_le_sinh.2 (by nlinarith)
    have hnn : 0 ≤ Real.sinh (π * btOf kappaStar Δ) :=
      Real.sinh_nonneg_iff.2 (by nlinarith)
    have hsq : Real.sinh (π * btOf kappaStar Δ) ^ 2 ≤ Real.sinh (π * xiStar) ^ 2 :=
      pow_le_pow_left₀ hnn hsh 2
    nlinarith

lemma airyCj_bounds : ∃ clo chi : ℝ, 0 < clo ∧ 0 < chi ∧
    ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
      clo * a ^ (-(1 / 3 : ℝ)) ≤ airyCj a Δ ∧ airyCj a Δ ≤ chi * a ^ (-(1 / 3 : ℝ)) := by
  have hξ := xiStar_pos; have hπ := Real.pi_pos
  have hαC := airyScaleConst_pos
  have hv0 := unfoldedV0_pos
  refine ⟨√airyScaleConst * √(unfoldedV0 / (2 * xiStar)),
    √airyScaleConst * √(2 * π / xiStar), by positivity, by positivity, ?_⟩
  intro a Δ ha hΔ0 hΔ
  obtain ⟨hlo, hhi⟩ := btOf_kappaStar_bounds hΔ0 hΔ
  obtain ⟨hv, -⟩ := unfolded_params_ok hΔ0 hΔ
  have hsc : √(airyScale a / (4 * a)) = √airyScaleConst * a ^ (-(1 / 3 : ℝ)) := by
    rw [airyScale_div_four_a_eq_const ha, Real.sqrt_mul hαC.le,
      Real.sqrt_eq_rpow (a ^ (-(2 / 3 : ℝ))), ← Real.rpow_mul ha.le]; norm_num
  have hbt_pos : 0 < btOf kappaStar Δ := by linarith
  have hlow : unfoldedV0 / (2 * xiStar) ≤ π * Real.tanh (π * btOf kappaStar Δ) / btOf kappaStar Δ := by
    rw [div_le_div_iff₀ (by positivity) hbt_pos]
    nlinarith
  have hup : π * Real.tanh (π * btOf kappaStar Δ) / btOf kappaStar Δ ≤ 2 * π / xiStar := by
    have ht1 : Real.tanh (π * btOf kappaStar Δ) ≤ 1 := (Real.tanh_lt_one _).le
    rw [div_le_div_iff₀ hbt_pos hξ]
    nlinarith [mul_le_mul_of_nonneg_left ht1 hπ.le]
  unfold airyCj
  rw [hsc]
  have h1 := Real.sqrt_le_sqrt hlow
  have h2 := Real.sqrt_le_sqrt hup
  have hnn : 0 ≤ √airyScaleConst * a ^ (-(1 / 3 : ℝ)) := by positivity
  constructor
  · calc √airyScaleConst * √(unfoldedV0 / (2 * xiStar)) * a ^ (-(1 / 3 : ℝ))
        = (√airyScaleConst * a ^ (-(1 / 3 : ℝ))) * √(unfoldedV0 / (2 * xiStar)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hnn
  · calc (√airyScaleConst * a ^ (-(1 / 3 : ℝ))) * √(π * Real.tanh (π * btOf kappaStar Δ) / btOf kappaStar Δ)
        ≤ (√airyScaleConst * a ^ (-(1 / 3 : ℝ))) * √(2 * π / xiStar) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ = _ := by ring

lemma airyCj_pos {a Δ : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2) :
    0 < airyCj a Δ := by
  obtain ⟨clo, _, hclo, _, hb⟩ := airyCj_bounds
  have := (hb ha hΔ0 hΔ).1
  have : 0 < clo * a ^ (-(1 / 3 : ℝ)) := by positivity
  linarith

private lemma unfoldedG_zero {bt : ℝ} (hbt : 0 < bt) :
    unfoldedG bt 0 = ((√(π * Real.tanh (π * bt) / bt) : ℝ) : ℂ) := by
  unfold unfoldedG
  have h2bt : 0 < 2 * bt := by linarith
  have hth : 0 ≤ 2 * π * Real.tanh (π * bt) := by
    have := tanh_pos_of_pos_local (mul_pos Real.pi_pos hbt); positivity
  have hsq : csqrt ((bt : ℂ) ^ 2 + 0) = (bt : ℂ) := by
    rw [add_zero, ← Complex.ofReal_pow, csqrt_ofReal (sq_nonneg bt), Real.sqrt_sq hbt.le]
  rw [hsq, neg_zero, zero_div, chiH_zero bt hth]
  have hsum : (bt : ℂ) + (bt : ℂ) = ((2 * bt : ℝ) : ℂ) := by push_cast; ring
  rw [hsum, show (1 : ℂ) / ((2 * bt : ℝ) : ℂ) = ((1 / (2 * bt) : ℝ) : ℂ) by push_cast; rfl,
    csqrt_ofReal (by positivity)]
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 2; field_simp

private lemma unfolded_inner_bounds {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {q : ℂ} (hq : ‖q‖ ≤ unfoldedRq) :
    let bt := btOf kappaStar Δ
    xiStar ^ 2 / 8 ≤ ((bt : ℂ) ^ 2 + q).re ∧
    xiStar / 2 ≤ ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)).re ∧
    ‖(bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)‖ ≤ 3 * xiStar ∧
    1 / (18 * xiStar) ≤ (1 / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q))).re ∧
    ‖-q / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q))‖ ≤ unfoldedV0 / (64 * unfoldedM) := by
  intro bt
  obtain ⟨hlo, hhi⟩ := btOf_kappaStar_bounds hΔ0 hΔ
  have hξ := xiStar_pos
  have hq1 : ‖q‖ ≤ xiStar ^ 2 / 8 := hq.trans (min_le_left _ _)
  have hq2 : ‖q‖ ≤ xiStar / 2 * (unfoldedV0 / (64 * unfoldedM)) := hq.trans (min_le_right _ _)
  have hre1 : xiStar ^ 2 / 8 ≤ ((bt : ℂ) ^ 2 + q).re := by
    have hrq : -‖q‖ ≤ q.re := (abs_le.1 (Complex.abs_re_le_norm q)).1
    have hbt2 : xiStar ^ 2 / 4 ≤ bt ^ 2 := by nlinarith
    have hre : ((bt : ℂ) ^ 2 + q).re = bt ^ 2 + q.re := by simp [sq]
    linarith
  have hre2 : xiStar / 2 ≤ ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)).re := by
    have hcs : 0 ≤ (csqrt ((bt : ℂ) ^ 2 + q)).re := csqrt_re_nonneg _
    have : ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)).re = bt + (csqrt ((bt : ℂ) ^ 2 + q)).re := by simp
    linarith
  have hnorm_sum : ‖(bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)‖ ≤ 3 * xiStar := by
    have h1 : ‖(bt : ℂ) ^ 2 + q‖ ≤ 4 * xiStar ^ 2 := by
      calc ‖(bt : ℂ) ^ 2 + q‖ ≤ ‖(bt : ℂ) ^ 2‖ + ‖q‖ := norm_add_le _ _
        _ = bt ^ 2 + ‖q‖ := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        _ ≤ xiStar ^ 2 + xiStar ^ 2 / 8 := by nlinarith
        _ ≤ 4 * xiStar ^ 2 := by nlinarith
    have h2 : ‖csqrt ((bt : ℂ) ^ 2 + q)‖ ≤ 2 * xiStar := by
      have hsq : ‖csqrt ((bt : ℂ) ^ 2 + q)‖ ^ 2 ≤ (2 * xiStar) ^ 2 := by
        rw [norm_csqrt_sq]; nlinarith
      nlinarith [norm_nonneg (csqrt ((bt : ℂ) ^ 2 + q))]
    calc ‖(bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)‖
        ≤ ‖(bt : ℂ)‖ + ‖csqrt ((bt : ℂ) ^ 2 + q)‖ := norm_add_le _ _
      _ = bt + ‖csqrt ((bt : ℂ) ^ 2 + q)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ 3 * xiStar := by linarith
  have hre_inv : 1 / (18 * xiStar) ≤ (1 / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q))).re := by
    set d := (bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)
    have hd_ge : xiStar / 2 ≤ ‖d‖ := hre2.trans (Complex.re_le_norm d)
    have hd_pos : 0 < Complex.normSq d := by
      rw [Complex.normSq_eq_norm_sq]
      have : 0 < ‖d‖ := by linarith
      positivity
    have hnsq_le : Complex.normSq d ≤ 9 * xiStar ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg d]
    rw [one_div d, Complex.inv_re, div_le_div_iff₀ (by positivity) hd_pos]
    nlinarith
  have harg_le : ‖-q / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q))‖ ≤ unfoldedV0 / (64 * unfoldedM) := by
    set d := (bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)
    have hd_ge : xiStar / 2 ≤ ‖d‖ := hre2.trans (Complex.re_le_norm d)
    have hd_pos : 0 < ‖d‖ := by linarith
    have hMpos := unfoldedM_pos
    rw [norm_div, norm_neg, div_le_iff₀ hd_pos]
    calc ‖q‖ ≤ (unfoldedV0 / (64 * unfoldedM)) * (xiStar / 2) := by linarith
      _ ≤ (unfoldedV0 / (64 * unfoldedM)) * ‖d‖ :=
          mul_le_mul_of_nonneg_left hd_ge (div_nonneg unfoldedV0_pos.le (by positivity))
  exact ⟨hre1, hre2, hnorm_sum, hre_inv, harg_le⟩

private lemma unfoldedG_conj {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {q : ℂ} (hq : ‖q‖ ≤ unfoldedRq) :
    unfoldedG (btOf kappaStar Δ) (starRingEnd ℂ q) =
      starRingEnd ℂ (unfoldedG (btOf kappaStar Δ) q) := by
  obtain ⟨hre1, hre2, _, hre_inv, harg_le⟩ := unfolded_inner_bounds hΔ0 hΔ hq
  obtain ⟨hv, hM⟩ := unfolded_params_ok hΔ0 hΔ
  have hξ := xiStar_pos
  have hsl1 : (btOf kappaStar Δ : ℂ) ^ 2 + q ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by positivity) hre1))
  have hsl2 : (1 : ℂ) / ((btOf kappaStar Δ : ℂ) + csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + q)) ∈
      Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by positivity) hre_inv))
  unfold unfoldedG
  have hsq_conj : csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + starRingEnd ℂ q) =
      starRingEnd ℂ (csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + q)) := by
    rw [← csqrt_conj hsl1]; congr 1; simp [map_add, map_pow, Complex.conj_ofReal]
  have hden_conj : (btOf kappaStar Δ : ℂ) + csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + starRingEnd ℂ q) =
      starRingEnd ℂ ((btOf kappaStar Δ : ℂ) + csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + q)) := by
    rw [hsq_conj]; simp [map_add, Complex.conj_ofReal]
  have h1_conj : csqrt (1 / ((btOf kappaStar Δ : ℂ) + csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + starRingEnd ℂ q))) =
      starRingEnd ℂ (csqrt (1 / ((btOf kappaStar Δ : ℂ) + csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + q)))) := by
    rw [hden_conj, ← csqrt_conj hsl2]; congr 1; simp
  have h2_conj : chiH (btOf kappaStar Δ)
      (-starRingEnd ℂ q / ((btOf kappaStar Δ : ℂ) + csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + starRingEnd ℂ q))) =
      starRingEnd ℂ (chiH (btOf kappaStar Δ)
        (-q / ((btOf kappaStar Δ : ℂ) + csqrt ((btOf kappaStar Δ : ℂ) ^ 2 + q)))) := by
    rw [hden_conj, ← chiH_conj unfoldedV0_pos hv hM harg_le]; congr 1; simp [map_div₀, map_neg]
  rw [h1_conj, h2_conj, map_mul]

private lemma unfoldedG_lipschitz : ∃ Lg : ℝ, 0 < Lg ∧
    ∀ {Δ : ℝ}, 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
    ∀ {q₁ q₂ : ℂ}, ‖q₁‖ ≤ unfoldedRq → ‖q₂‖ ≤ unfoldedRq →
      ‖unfoldedG (btOf kappaStar Δ) q₁ - unfoldedG (btOf kappaStar Δ) q₂‖ ≤ Lg * ‖q₁ - q₂‖ := by
  have hξ := xiStar_pos; have hπ := Real.pi_pos
  have hv0 := unfoldedV0_pos; have hM := unfoldedM_pos; have hRq := unfoldedRq_pos
  set L1 : ℝ := 1 / (2 * √(xiStar ^ 2 / 8))
  set Ld : ℝ := L1 / (xiStar / 2) ^ 2
  set Lf1 : ℝ := Ld / (2 * √(1 / (18 * xiStar)))
  set Larg : ℝ := 1 / (xiStar / 2) + unfoldedRq * Ld
  set Lf2 : ℝ := chiLip unfoldedV0 unfoldedM * Larg
  set M1 : ℝ := √(2 / xiStar)
  set M2 : ℝ := √(2 * π) + chiLip unfoldedV0 unfoldedM * (unfoldedV0 / (64 * unfoldedM))
  set Lg : ℝ := Lf1 * M2 + M1 * Lf2
  have hL_chi : 0 ≤ chiLip unfoldedV0 unfoldedM := chiLip_nonneg hM
  have hLg_pos : 0 < Lg := by
    have h1 : 0 < Lf1 := by positivity
    have h2 : 0 < M2 := by positivity
    have h3 : 0 ≤ M1 * Lf2 := by positivity
    nlinarith
  refine ⟨Lg, hLg_pos, fun {Δ} hΔ0 hΔ {q₁ q₂} hq₁ hq₂ => ?_⟩
  set bt := btOf kappaStar Δ
  obtain ⟨hlo, hhi⟩ := btOf_kappaStar_bounds hΔ0 hΔ
  obtain ⟨hv, hMb⟩ := unfolded_params_ok hΔ0 hΔ
  obtain ⟨hre1₁, hre2₁, _, hre_inv₁, harg₁⟩ := unfolded_inner_bounds hΔ0 hΔ hq₁
  obtain ⟨hre1₂, hre2₂, _, hre_inv₂, harg₂⟩ := unfolded_inner_bounds hΔ0 hΔ hq₂
  set d₁ := (bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q₁)
  set d₂ := (bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q₂)
  have hd₁_ge : xiStar / 2 ≤ ‖d₁‖ := hre2₁.trans (Complex.re_le_norm d₁)
  have hd₂_ge : xiStar / 2 ≤ ‖d₂‖ := hre2₂.trans (Complex.re_le_norm d₂)
  have hd₁_ne : d₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd₂_ne : d₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd_diff : ‖d₁ - d₂‖ ≤ L1 * ‖q₁ - q₂‖ := by
    have h1 : d₁ - d₂ = csqrt ((bt : ℂ) ^ 2 + q₁) - csqrt ((bt : ℂ) ^ 2 + q₂) := by
      dsimp only [d₁, d₂]; ring
    rw [h1]
    have h2 := norm_csqrt_sub_le (by positivity : 0 < xiStar ^ 2 / 8) hre1₁ hre1₂
    rw [show ((bt : ℂ) ^ 2 + q₁) - ((bt : ℂ) ^ 2 + q₂) = q₁ - q₂ by ring] at h2
    calc _ ≤ ‖q₁ - q₂‖ / (2 * √(xiStar ^ 2 / 8)) := h2
      _ = L1 * ‖q₁ - q₂‖ := by dsimp only [L1]; ring
  have hinv_diff : ‖(1 : ℂ) / d₁ - 1 / d₂‖ ≤ Ld * ‖q₁ - q₂‖ := by
    have h1 : (1 : ℂ) / d₁ - 1 / d₂ = (d₂ - d₁) / (d₁ * d₂) := by field_simp [hd₁_ne, hd₂_ne]
    rw [h1, norm_div, norm_mul, norm_sub_rev]
    have hden : (xiStar / 2) ^ 2 ≤ ‖d₁‖ * ‖d₂‖ := by nlinarith
    calc ‖d₁ - d₂‖ / (‖d₁‖ * ‖d₂‖)
        ≤ (L1 * ‖q₁ - q₂‖) / (xiStar / 2) ^ 2 :=
          div_le_div₀ (by positivity) hd_diff (by positivity) hden
      _ = Ld * ‖q₁ - q₂‖ := by dsimp only [Ld]; ring
  have hf1_diff : ‖csqrt (1 / d₁) - csqrt (1 / d₂)‖ ≤ Lf1 * ‖q₁ - q₂‖ := by
    have h1 := norm_csqrt_sub_le (by positivity : 0 < 1 / (18 * xiStar)) hre_inv₁ hre_inv₂
    calc _ ≤ ‖(1 : ℂ) / d₁ - 1 / d₂‖ / (2 * √(1 / (18 * xiStar))) := h1
      _ ≤ (Ld * ‖q₁ - q₂‖) / (2 * √(1 / (18 * xiStar))) :=
          div_le_div_of_nonneg_right hinv_diff (by positivity)
      _ = Lf1 * ‖q₁ - q₂‖ := by dsimp only [Lf1]; ring
  have harg_diff : ‖-q₁ / d₁ - (-q₂ / d₂)‖ ≤ Larg * ‖q₁ - q₂‖ := by
    have h1 : -q₁ / d₁ - (-q₂ / d₂) = -(q₁ - q₂) / d₁ - q₂ * (1 / d₁ - 1 / d₂) := by
      field_simp [hd₁_ne, hd₂_ne]; ring
    rw [h1]
    calc ‖-(q₁ - q₂) / d₁ - q₂ * (1 / d₁ - 1 / d₂)‖
        ≤ ‖-(q₁ - q₂) / d₁‖ + ‖q₂ * (1 / d₁ - 1 / d₂)‖ := norm_sub_le _ _
      _ = ‖q₁ - q₂‖ / ‖d₁‖ + ‖q₂‖ * ‖(1 : ℂ) / d₁ - 1 / d₂‖ := by
          rw [norm_div, norm_neg, norm_mul]
      _ ≤ ‖q₁ - q₂‖ / (xiStar / 2) + unfoldedRq * (Ld * ‖q₁ - q₂‖) :=
          add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hd₁_ge)
            (mul_le_mul hq₂ hinv_diff (norm_nonneg _) hRq.le)
      _ = Larg * ‖q₁ - q₂‖ := by dsimp only [Larg]; ring
  have hf2_diff : ‖chiH bt (-q₁ / d₁) - chiH bt (-q₂ / d₂)‖ ≤ Lf2 * ‖q₁ - q₂‖ := by
    have h1 := chiH_lipschitz unfoldedV0_pos hv hMb harg₁ harg₂
    calc _ ≤ chiLip unfoldedV0 unfoldedM * ‖-q₁ / d₁ - (-q₂ / d₂)‖ := h1
      _ ≤ chiLip unfoldedV0 unfoldedM * (Larg * ‖q₁ - q₂‖) :=
          mul_le_mul_of_nonneg_left harg_diff hL_chi
      _ = Lf2 * ‖q₁ - q₂‖ := by dsimp only [Lf2]; ring
  have hf1_bd : ‖csqrt (1 / d₁)‖ ≤ M1 := by
    have hsq : ‖csqrt (1 / d₁)‖ ^ 2 ≤ M1 ^ 2 := by
      rw [norm_csqrt_sq, norm_div, norm_one, Real.sq_sqrt (by positivity)]
      calc 1 / ‖d₁‖ ≤ 1 / (xiStar / 2) := one_div_le_one_div_of_le (by positivity) hd₁_ge
        _ = 2 / xiStar := by ring
    nlinarith [norm_nonneg (csqrt (1 / d₁)), Real.sqrt_nonneg (2 / xiStar)]
  have hf2_bd : ‖chiH bt (-q₂ / d₂)‖ ≤ M2 := by
    have h0n : ‖(0 : ℂ)‖ ≤ unfoldedV0 / (64 * unfoldedM) := by rw [norm_zero]; positivity
    have hlip := chiH_lipschitz unfoldedV0_pos hv hMb harg₂ h0n
    rw [sub_zero] at hlip
    have hth : 0 ≤ 2 * π * Real.tanh (π * bt) := le_trans unfoldedV0_pos.le hv
    have h0_bd : ‖chiH bt 0‖ ≤ √(2 * π) := by
      rw [chiH_zero bt hth, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.tanh_lt_one (π * bt)])
    calc ‖chiH bt (-q₂ / d₂)‖
        ≤ ‖chiH bt 0‖ + ‖chiH bt (-q₂ / d₂) - chiH bt 0‖ := by
          have := norm_add_le (chiH bt 0) (chiH bt (-q₂ / d₂) - chiH bt 0)
          rwa [add_sub_cancel] at this
      _ ≤ √(2 * π) + chiLip unfoldedV0 unfoldedM * ‖-q₂ / d₂‖ := add_le_add h0_bd hlip
      _ ≤ √(2 * π) + chiLip unfoldedV0 unfoldedM * (unfoldedV0 / (64 * unfoldedM)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left harg₂ hL_chi) _
  have hsplit : unfoldedG bt q₁ - unfoldedG bt q₂ =
      (csqrt (1 / d₁) - csqrt (1 / d₂)) * chiH bt (-q₂ / d₂) +
      csqrt (1 / d₁) * (chiH bt (-q₁ / d₁) - chiH bt (-q₂ / d₂)) := by
    unfold unfoldedG; dsimp only [d₁, d₂]; ring
  rw [hsplit]
  calc ‖(csqrt (1 / d₁) - csqrt (1 / d₂)) * chiH bt (-q₂ / d₂) +
        csqrt (1 / d₁) * (chiH bt (-q₁ / d₁) - chiH bt (-q₂ / d₂))‖
      ≤ ‖csqrt (1 / d₁) - csqrt (1 / d₂)‖ * ‖chiH bt (-q₂ / d₂)‖ +
        ‖csqrt (1 / d₁)‖ * ‖chiH bt (-q₁ / d₁) - chiH bt (-q₂ / d₂)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (Lf1 * ‖q₁ - q₂‖) * M2 + M1 * (Lf2 * ‖q₁ - q₂‖) := by gcongr
    _ = Lg * ‖q₁ - q₂‖ := by dsimp only [Lg]; ring

private lemma unfoldedG_differentiableAt {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {q : ℂ} (hq : ‖q‖ ≤ unfoldedRq) :
    DifferentiableAt ℂ (unfoldedG (btOf kappaStar Δ)) q := by
  set bt := btOf kappaStar Δ
  obtain ⟨hv, hMb⟩ := unfolded_params_ok hΔ0 hΔ
  obtain ⟨hre1, hre2, _, hre_inv, harg⟩ := unfolded_inner_bounds hΔ0 hΔ hq
  have hξ := xiStar_pos
  have hsl1 : (bt : ℂ) ^ 2 + q ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by positivity) hre1))
  have hd_ne : (bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q) ≠ 0 := by
    intro h; rw [h] at hre2; simp at hre2; linarith
  have hsl2 : (1 : ℂ) / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + q)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by positivity) hre_inv))
  have h1 : DifferentiableAt ℂ (fun s : ℂ => csqrt ((bt : ℂ) ^ 2 + s)) q :=
    csqrt_differentiableAt (by fun_prop) hsl1
  have hden : DifferentiableAt ℂ (fun s : ℂ => (bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + s)) q :=
    (differentiableAt_const _).add h1
  have hinv : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + s))) q :=
    (differentiableAt_const _).div hden hd_ne
  have hf1 : DifferentiableAt ℂ (fun s : ℂ =>
      csqrt (1 / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + s)))) q :=
    csqrt_differentiableAt hinv hsl2
  have hquot : DifferentiableAt ℂ (fun s : ℂ => -s / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + s))) q :=
    differentiableAt_id.neg.div hden hd_ne
  have hf2 : DifferentiableAt ℂ (fun s : ℂ =>
      chiH bt (-s / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + s)))) q :=
    DifferentiableAt.comp (g := chiH bt)
      (f := fun s : ℂ => -s / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + s))) q
      (chiH_differentiableAt unfoldedV0_pos hv hMb harg) hquot
  unfold unfoldedG
  exact hf1.mul hf2

/-- **Unfolded chart divided-difference bound** (`spinnotes:L7`, `eq:L41`):
uniformly for `0 ≤ Δ ≤ ξ_*²/2`, `a > 0`, and `|z|, |t| ≤ μ` with `(s_a/(4a)) μ² ≤ unfoldedRq`,
`‖(w_j(z) - w_j(t)) / (-i c_j (z - t)) - 1‖ ≤ C_w a^{-2/3} μ²`. -/
theorem unfoldedW_divided_difference : ∃ Cw : ℝ, 0 < Cw ∧
    ∀ {a Δ μ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
    (airyScale a / (4 * a)) * μ ^ 2 ≤ unfoldedRq →
    ∀ {z t : ℂ}, ‖z‖ ≤ μ → ‖t‖ ≤ μ → z ≠ t →
      ‖(unfoldedW a Δ z - unfoldedW a Δ t) / (-Complex.I * (airyCj a Δ : ℂ) * (z - t)) - 1‖ ≤
        Cw * a ^ (-(2 / 3 : ℝ)) * μ ^ 2 := by
  obtain ⟨Lg, hLg, hLip⟩ := unfoldedG_lipschitz
  have hξ := xiStar_pos; have hv0 := unfoldedV0_pos; have hαC := airyScaleConst_pos
  set cg0 : ℝ := √(unfoldedV0 / (2 * xiStar))
  have hcg0 : 0 < cg0 := by positivity
  refine ⟨3 * Lg * airyScaleConst / cg0, by positivity, ?_⟩
  intro a Δ μ ha hΔ0 hΔ hμ z t hz ht hzt
  set τ : ℝ := airyScale a / (4 * a) with hτ
  have hτ_pos : 0 < τ := div_pos (airyScale_pos ha) (by positivity)
  have hτ_eq : τ = airyScaleConst * a ^ (-(2 / 3 : ℝ)) := airyScale_div_four_a_eq_const ha
  set bt := btOf kappaStar Δ
  obtain ⟨hlo, hhi⟩ := btOf_kappaStar_bounds hΔ0 hΔ
  obtain ⟨hv, _⟩ := unfolded_params_ok hΔ0 hΔ
  have hbt_pos : 0 < bt := by linarith
  have hμ0 : 0 ≤ μ := (norm_nonneg z).trans hz
  have hqz : ‖(τ : ℂ) * z ^ 2‖ ≤ unfoldedRq := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hτ_pos.le).trans hμ
  have hqt : ‖(τ : ℂ) * t ^ 2‖ ≤ unfoldedRq := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht 2) hτ_pos.le).trans hμ
  have hq0 : ‖(0 : ℂ)‖ ≤ unfoldedRq := by rw [norm_zero]; exact unfoldedRq_pos.le
  set g0 : ℝ := √(π * Real.tanh (π * bt) / bt)
  have hg0_ge : cg0 ≤ g0 := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hbt_pos]; nlinarith
  have hg0_pos : 0 < g0 := lt_of_lt_of_le hcg0 hg0_ge
  have hcj_eq : airyCj a Δ = √τ * g0 := rfl
  have hcj_ne : (airyCj a Δ : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (Real.sqrt_pos.2 hτ_pos) hg0_pos).ne'
  have hzt' : z - t ≠ 0 := sub_ne_zero.2 hzt
  have hden_ne : -Complex.I * (airyCj a Δ : ℂ) * (z - t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hcj_ne) hzt'
  have hsplit : (unfoldedW a Δ z - unfoldedW a Δ t) / (-Complex.I * (airyCj a Δ : ℂ) * (z - t)) - 1 =
      ((unfoldedG bt ((τ : ℂ) * z ^ 2) - unfoldedG bt 0) +
        t * ((unfoldedG bt ((τ : ℂ) * z ^ 2) - unfoldedG bt ((τ : ℂ) * t ^ 2)) / (z - t))) / (g0 : ℂ) := by
    unfold unfoldedW
    rw [← hτ, hcj_eq, unfoldedG_zero hbt_pos]
    have hsq_ne : ((√τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ_pos).ne'
    have hg0_ne : (g0 : ℂ) ≠ 0 := by exact_mod_cast hg0_pos.ne'
    push_cast
    field_simp [hzt', Complex.I_ne_zero, hsq_ne, hg0_ne]
    ring
  rw [hsplit, norm_div, Complex.norm_real, Real.norm_of_nonneg hg0_pos.le]
  have hb1 : ‖unfoldedG bt ((τ : ℂ) * z ^ 2) - unfoldedG bt 0‖ ≤ Lg * τ * μ ^ 2 := by
    have h1 := hLip hΔ0 hΔ hqz hq0
    rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, norm_pow] at h1
    calc _ ≤ Lg * (τ * ‖z‖ ^ 2) := h1
      _ ≤ Lg * (τ * μ ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hτ_pos.le) hLg.le
      _ = Lg * τ * μ ^ 2 := by ring
  have hb2 : ‖t * ((unfoldedG bt ((τ : ℂ) * z ^ 2) - unfoldedG bt ((τ : ℂ) * t ^ 2)) / (z - t))‖ ≤
      2 * Lg * τ * μ ^ 2 := by
    have h1 := hLip hΔ0 hΔ hqz hqt
    have hdiff : (τ : ℂ) * z ^ 2 - (τ : ℂ) * t ^ 2 = (τ : ℂ) * (z - t) * (z + t) := by ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le] at h1
    have hsum : ‖z + t‖ ≤ 2 * μ := (norm_add_le z t).trans (by linarith)
    rw [norm_mul, norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.2 hzt')]
    calc ‖t‖ * ‖unfoldedG bt ((τ : ℂ) * z ^ 2) - unfoldedG bt ((τ : ℂ) * t ^ 2)‖
        ≤ μ * (Lg * (τ * ‖z - t‖ * (2 * μ))) := by
          refine mul_le_mul ht (h1.trans ?_) (norm_nonneg _) hμ0
          gcongr
      _ = 2 * Lg * τ * μ ^ 2 * ‖z - t‖ := by ring
  have hnum : ‖(unfoldedG bt ((τ : ℂ) * z ^ 2) - unfoldedG bt 0) +
      t * ((unfoldedG bt ((τ : ℂ) * z ^ 2) - unfoldedG bt ((τ : ℂ) * t ^ 2)) / (z - t))‖ ≤
      3 * Lg * τ * μ ^ 2 := (norm_add_le _ _).trans (by linarith)
  calc _ ≤ (3 * Lg * τ * μ ^ 2) / g0 := div_le_div_of_nonneg_right hnum hg0_pos.le
    _ ≤ (3 * Lg * τ * μ ^ 2) / cg0 := div_le_div_of_nonneg_left (by positivity) hcg0 hg0_ge
    _ = 3 * Lg * airyScaleConst / cg0 * a ^ (-(2 / 3 : ℝ)) * μ ^ 2 := by rw [hτ_eq]; ring

/-- **Unfolded chart real-part bound** (`spinnotes:L7`, `eq:L41`):
uniformly for `0 ≤ Δ ≤ ξ_*²/2`, `a > 0`, and `(s_a/(4a)) ‖z‖² ≤ unfoldedRq`,
`|Re(w_j(z)) - c_j Im z| ≤ C_w a^{-2/3} ‖z‖² c_j |Im z|`. -/
theorem unfoldedW_re_sub_le : ∃ Cw : ℝ, 0 < Cw ∧
    ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
    ∀ {z : ℂ}, (airyScale a / (4 * a)) * ‖z‖ ^ 2 ≤ unfoldedRq →
      |(unfoldedW a Δ z).re - airyCj a Δ * z.im| ≤
        Cw * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 * airyCj a Δ * |z.im| := by
  obtain ⟨Lg, hLg, hLip⟩ := unfoldedG_lipschitz
  have hξ := xiStar_pos; have hv0 := unfoldedV0_pos; have hαC := airyScaleConst_pos
  set cg0 : ℝ := √(unfoldedV0 / (2 * xiStar))
  have hcg0 : 0 < cg0 := by positivity
  refine ⟨3 * Lg * airyScaleConst / cg0, by positivity, ?_⟩
  intro a Δ ha hΔ0 hΔ z hz
  set τ : ℝ := airyScale a / (4 * a) with hτ
  have hτ_pos : 0 < τ := div_pos (airyScale_pos ha) (by positivity)
  have hτ_eq : τ = airyScaleConst * a ^ (-(2 / 3 : ℝ)) := airyScale_div_four_a_eq_const ha
  set bt := btOf kappaStar Δ
  obtain ⟨hlo, hhi⟩ := btOf_kappaStar_bounds hΔ0 hΔ
  obtain ⟨hv, _⟩ := unfolded_params_ok hΔ0 hΔ
  have hbt_pos : 0 < bt := by linarith
  have hqz : ‖(τ : ℂ) * z ^ 2‖ ≤ unfoldedRq := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, norm_pow]; exact hz
  have hqzb : ‖starRingEnd ℂ ((τ : ℂ) * z ^ 2)‖ ≤ unfoldedRq := by simpa using hqz
  have hq0 : ‖(0 : ℂ)‖ ≤ unfoldedRq := by rw [norm_zero]; exact unfoldedRq_pos.le
  set g := unfoldedG bt ((τ : ℂ) * z ^ 2)
  set g0 : ℝ := √(π * Real.tanh (π * bt) / bt)
  have hg0_ge : cg0 ≤ g0 := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hbt_pos]; nlinarith
  have hg0_pos : 0 < g0 := lt_of_lt_of_le hcg0 hg0_ge
  have hre : |g.re - g0| ≤ Lg * τ * ‖z‖ ^ 2 := by
    have h1 := hLip hΔ0 hΔ hqz hq0
    rw [sub_zero, unfoldedG_zero hbt_pos, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hτ_pos.le, norm_pow] at h1
    have h2 : |g.re - g0| ≤ ‖g - (g0 : ℂ)‖ := by simpa using Complex.abs_re_le_norm (g - (g0 : ℂ))
    exact h2.trans (by linarith)
  have him : |g.im| ≤ Lg * τ * (2 * |z.re| * |z.im|) := by
    have h1 := hLip hΔ0 hΔ hqz hqzb
    rw [unfoldedG_conj hΔ0 hΔ hqz] at h1
    have e1 : g - starRingEnd ℂ g = ((2 * g.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj g
    have e2 : (τ : ℂ) * z ^ 2 - starRingEnd ℂ ((τ : ℂ) * z ^ 2) =
        ((2 * ((τ : ℂ) * z ^ 2).im : ℝ) : ℂ) * Complex.I := Complex.sub_conj _
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have him2 : ((τ : ℂ) * z ^ 2).im = τ * (2 * z.re * z.im) := by
      rw [Complex.im_ofReal_mul, sq_im]
    rw [him2, abs_mul, abs_of_pos hτ_pos, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have heq : (unfoldedW a Δ z).re - airyCj a Δ * z.im =
      √τ * (z.im * (g.re - g0) + z.re * g.im) := by
    unfold unfoldedW airyCj
    rw [← hτ]
    have : (-Complex.I * z) * ((√τ : ℝ) : ℂ) * g =
        ((√τ : ℝ) : ℂ) * ((-Complex.I * z) * g) := by ring
    rw [this, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.mul_im]
    ring
  rw [heq, abs_mul, abs_of_pos (Real.sqrt_pos.2 hτ_pos)]
  have hx_le : |z.re| ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  have ht1 : |z.im * (g.re - g0)| ≤ Lg * τ * ‖z‖ ^ 2 * |z.im| := by
    rw [abs_mul]; calc _ ≤ |z.im| * (Lg * τ * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
      _ = _ := by ring
  have ht2 : |z.re * g.im| ≤ 2 * Lg * τ * ‖z‖ ^ 2 * |z.im| := by
    rw [abs_mul]
    calc |z.re| * |g.im| ≤ |z.re| * (Lg * τ * (2 * |z.re| * |z.im|)) :=
          mul_le_mul_of_nonneg_left him (abs_nonneg _)
      _ = 2 * Lg * τ * |z.re| ^ 2 * |z.im| := by ring
      _ ≤ 2 * Lg * τ * ‖z‖ ^ 2 * |z.im| := by gcongr
  have hsum : |z.im * (g.re - g0) + z.re * g.im| ≤ 3 * Lg * τ * ‖z‖ ^ 2 * |z.im| :=
    (abs_add_le _ _).trans (by linarith)
  have hcj_eq : airyCj a Δ = √τ * g0 := rfl
  rw [hcj_eq]
  have hdiv : 3 * Lg * τ ≤ (3 * Lg * airyScaleConst / cg0) * a ^ (-(2 / 3 : ℝ)) * g0 := by
    rw [hτ_eq]
    have h1 : g0 / cg0 ≥ 1 := (one_le_div hcg0).2 hg0_ge
    have h2 : 0 ≤ 3 * Lg * airyScaleConst * a ^ (-(2 / 3 : ℝ)) := by positivity
    calc 3 * Lg * (airyScaleConst * a ^ (-(2 / 3 : ℝ)))
        = 3 * Lg * airyScaleConst * a ^ (-(2 / 3 : ℝ)) * 1 := by ring
      _ ≤ 3 * Lg * airyScaleConst * a ^ (-(2 / 3 : ℝ)) * (g0 / cg0) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  calc √τ * |z.im * (g.re - g0) + z.re * g.im|
      ≤ √τ * (3 * Lg * τ * ‖z‖ ^ 2 * |z.im|) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = (3 * Lg * τ) * (√τ * ‖z‖ ^ 2 * |z.im|) := by ring
    _ ≤ ((3 * Lg * airyScaleConst / cg0) * a ^ (-(2 / 3 : ℝ)) * g0) * (√τ * ‖z‖ ^ 2 * |z.im|) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = _ := by ring

lemma neg_sq_mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : -z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hx : z.re = 0
  · left
    have : (-z ^ 2).re = z.im ^ 2 - z.re ^ 2 := by simp [sq, Complex.mul_re]
    rw [this, hx]; nlinarith [sq_pos_of_pos hz]
  · right
    have : (-z ^ 2).im = -(2 * z.re * z.im) := by simp [sq, Complex.mul_im]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hx) hz.ne')

lemma unfoldedW_sq_eq {a Δ : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {z : ℂ} (hz : (airyScale a / (4 * a)) * ‖z‖ ^ 2 ≤ unfoldedRq) :
    unfoldedW a Δ z ^ 2 =
      chartSq (btOf kappaStar Δ) ((btOf kappaStar Δ : ℂ) - airyB a Δ (-z ^ 2)) := by
  set τ : ℝ := airyScale a / (4 * a) with hτ
  have hτ_pos : 0 < τ := div_pos (airyScale_pos ha) (by positivity)
  set bt := btOf kappaStar Δ
  have hqz : ‖(τ : ℂ) * z ^ 2‖ ≤ unfoldedRq := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, norm_pow]; exact hz
  obtain ⟨_, hre2, _, _, _⟩ := unfolded_inner_bounds hΔ0 hΔ hqz
  have hξ := xiStar_pos
  have hd_ne : (bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + (τ : ℂ) * z ^ 2) ≠ 0 := by
    intro h; rw [h] at hre2; simp at hre2; linarith
  have hb_eq : airyB a Δ (-z ^ 2) = csqrt ((bt : ℂ) ^ 2 + (τ : ℂ) * z ^ 2) := by
    unfold airyB; rw [← hτ]; congr 1; ring
  have hsub : (bt : ℂ) - airyB a Δ (-z ^ 2) =
      -((τ : ℂ) * z ^ 2) / ((bt : ℂ) + csqrt ((bt : ℂ) ^ 2 + (τ : ℂ) * z ^ 2)) := by
    rw [hb_eq, eq_div_iff hd_ne]
    linear_combination -csqrt_sq ((bt : ℂ) ^ 2 + (τ : ℂ) * z ^ 2)
  unfold unfoldedW unfoldedG chiH
  rw [← hτ, mul_pow, mul_pow, mul_pow, mul_pow, csqrt_sq, csqrt_sq,
    ← Complex.ofReal_pow, Real.sq_sqrt hτ_pos.le]
  have hi2 : (-Complex.I) ^ 2 = -1 := by simp [Complex.I_sq]
  rw [hi2, hsub, ← chartV_mul]
  dsimp only [bt]
  field_simp [hd_ne]

/-- Identification `unfoldedW a Δ z = airyZeta a Δ (-z²)` for `z ∈ ℍ` when `a^{-2/3} ‖z‖²` is small. -/
theorem unfoldedW_eq_airyZeta : ∃ ρw : ℝ, 0 < ρw ∧ ρw ≤ airyChartRho0 ∧
    ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
    ∀ {z : ℂ}, 0 < z.im → a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ ρw →
      unfoldedW a Δ z = airyZeta a Δ (-z ^ 2) := by
  obtain ⟨Cw, hCw, hre⟩ := unfoldedW_re_sub_le
  have hαC := airyScaleConst_pos
  set ρw : ℝ := min (min airyChartRho0 (unfoldedRq / airyScaleConst)) (1 / (2 * Cw))
  have hρw_pos : 0 < ρw := lt_min (lt_min airyChartRho0_pos (div_pos unfoldedRq_pos hαC)) (by positivity)
  refine ⟨ρw, hρw_pos, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro a Δ ha hΔ0 hΔ z hzim hz
  have hz_rho0 : a ^ (-(2 / 3 : ℝ)) * ‖-z ^ 2‖ ≤ airyChartRho0 := by
    rw [norm_neg, norm_pow]; exact hz.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hz_rq : (airyScale a / (4 * a)) * ‖z‖ ^ 2 ≤ unfoldedRq := by
    rw [airyScale_div_four_a_eq_const ha, mul_assoc]
    have h1 := hz.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h1 hαC.le).trans (by rw [mul_div_cancel₀ _ hαC.ne'])
  have hz_cw : Cw * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ 1 / 2 := by
    have h1 := hz.trans (min_le_right _ _)
    calc Cw * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 = Cw * (a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2) := by ring
      _ ≤ Cw * (1 / (2 * Cw)) := mul_le_mul_of_nonneg_left h1 hCw.le
      _ = 1 / 2 := by field_simp [hCw.ne']
  have hre_pos_w : 0 < (unfoldedW a Δ z).re := by
    have h1 := (abs_le.1 (hre ha hΔ0 hΔ hz_rq)).1
    rw [abs_of_pos hzim] at h1
    have hcj := airyCj_pos ha hΔ0 hΔ
    nlinarith [mul_pos hcj hzim]
  have hbt_pos : 0 < btOf kappaStar Δ := btOf_kappaStar_pos hΔ
  have hb_mem : airyB a Δ (-z ^ 2) ∈ slitStrip (btOf kappaStar Δ) :=
    airyB_mem_slitStrip ha hΔ0 hΔ hz_rho0 (neg_sq_mem_slitPlane_of_im_pos hzim)
  have hre_pos_z : 0 < (airyZeta a Δ (-z ^ 2)).re := zetaB_re_pos hbt_pos hb_mem
  refine eq_of_sq_eq_of_re_pos hre_pos_w hre_pos_z ?_
  rw [unfoldedW_sq_eq ha hΔ0 hΔ hz_rq]
  unfold airyZeta
  rw [zetaB_sq_eq]

private lemma unfoldedVMap_real_facts : ∃ ρv Cv : ℝ, 0 < ρv ∧ 0 < Cv ∧
    ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
    ∀ {t : ℝ}, 0 < t → a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv →
      let bt := btOf kappaStar Δ
      let x := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
      0 < unfoldedVMap a Δ t ∧
      unfoldedVMap a Δ t = slitV bt x ∧
      unfoldedW a Δ (t : ℂ) = -Complex.I * ((unfoldedVMap a Δ t : ℝ) : ℂ) ∧
      unfoldedW a Δ ((-t : ℝ) : ℂ) = Complex.I * ((unfoldedVMap a Δ t : ℝ) : ℂ) ∧
      |unfoldedVMap a Δ t / (airyCj a Δ * t) - 1| ≤ Cv * a ^ (-(2 / 3 : ℝ)) * t ^ 2 ∧
      ∃ v' : ℝ, HasDerivAt (unfoldedVMap a Δ) v' t ∧
        |v' / airyCj a Δ - 1| ≤ Cv * a ^ (-(2 / 3 : ℝ)) * t ^ 2 := by
  obtain ⟨Cw, hCw, hdiv⟩ := unfoldedW_divided_difference
  have hαC := airyScaleConst_pos
  set ρv : ℝ := min (unfoldedRq / (2 * airyScaleConst)) (1 / (4 * Cw))
  have hρv_pos : 0 < ρv := lt_min (div_pos unfoldedRq_pos (by positivity)) (by positivity)
  refine ⟨ρv, Cw, hρv_pos, hCw, ?_⟩
  intro a Δ ha hΔ0 hΔ t ht htr bt x
  set τ : ℝ := airyScale a / (4 * a) with hτ
  have hτ_pos : 0 < τ := div_pos (airyScale_pos ha) (by positivity)
  have hτ_eq : τ = airyScaleConst * a ^ (-(2 / 3 : ℝ)) := airyScale_div_four_a_eq_const ha
  have hτt2 : τ * t ^ 2 ≤ unfoldedRq / 2 := by
    rw [hτ_eq, mul_assoc]
    have h1 := htr.trans (min_le_left _ _)
    calc airyScaleConst * (a ^ (-(2 / 3 : ℝ)) * t ^ 2)
        ≤ airyScaleConst * (unfoldedRq / (2 * airyScaleConst)) :=
          mul_le_mul_of_nonneg_left h1 hαC.le
      _ = unfoldedRq / 2 := by field_simp [hαC.ne']
  have hτt2_le : τ * t ^ 2 ≤ unfoldedRq := by linarith [unfoldedRq_pos]
  have hqt : ‖((τ * t ^ 2 : ℝ) : ℂ)‖ ≤ unfoldedRq := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hτt2_le
  -- `unfoldedG bt (τ t²)` is real (by `unfoldedG_conj`)
  have hg_real : (unfoldedG bt ((τ * t ^ 2 : ℝ) : ℂ)).im = 0 := by
    have hconj := unfoldedG_conj hΔ0 hΔ hqt
    rw [Complex.conj_ofReal] at hconj
    have him := congrArg Complex.im hconj
    rw [Complex.conj_im] at him; linarith
  have hg_eq : unfoldedG bt ((τ * t ^ 2 : ℝ) : ℂ) =
      (((unfoldedG bt ((τ * t ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, hg_real])
  have hw_t : unfoldedW a Δ (t : ℂ) = -Complex.I * ((unfoldedVMap a Δ t : ℝ) : ℂ) := by
    unfold unfoldedW unfoldedVMap
    rw [← hτ, show (τ : ℂ) * (t : ℂ) ^ 2 = ((τ * t ^ 2 : ℝ) : ℂ) by push_cast; ring]
    dsimp only [bt] at hg_eq
    conv_lhs => rw [hg_eq]
    push_cast; ring
  have hw_nt : unfoldedW a Δ ((-t : ℝ) : ℂ) = Complex.I * ((unfoldedVMap a Δ t : ℝ) : ℂ) := by
    unfold unfoldedW unfoldedVMap
    rw [← hτ, show (τ : ℂ) * ((-t : ℝ) : ℂ) ^ 2 = ((τ * t ^ 2 : ℝ) : ℂ) by push_cast; ring]
    dsimp only [bt] at hg_eq
    conv_lhs => rw [hg_eq]
    push_cast; ring
  have hcj_pos : 0 < airyCj a Δ := airyCj_pos ha hΔ0 hΔ
  have h0_zero : unfoldedW a Δ 0 = 0 := by unfold unfoldedW; simp
  have hdiv0 := hdiv ha hΔ0 hΔ (μ := t) hτt2_le (z := (t : ℂ)) (t := 0)
    (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le])
    (by rw [norm_zero]; exact ht.le)
    (by exact_mod_cast ht.ne')
  rw [h0_zero, sub_zero, sub_zero, hw_t] at hdiv0
  have hratio_eq : (-Complex.I * ((unfoldedVMap a Δ t : ℝ) : ℂ)) /
      (-Complex.I * (airyCj a Δ : ℂ) * (t : ℂ)) - 1 =
      (((unfoldedVMap a Δ t / (airyCj a Δ * t) - 1 : ℝ) : ℂ)) := by
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hcjne : (airyCj a Δ : ℂ) ≠ 0 := by exact_mod_cast hcj_pos.ne'
    push_cast; field_simp [Complex.I_ne_zero, htne, hcjne]
  rw [hratio_eq, Complex.norm_real, Real.norm_eq_abs] at hdiv0
  have hcw_le : Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ 1 / 4 := by
    have h1 := htr.trans (min_le_right _ _)
    calc Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 = Cw * (a ^ (-(2 / 3 : ℝ)) * t ^ 2) := by ring
      _ ≤ Cw * (1 / (4 * Cw)) := mul_le_mul_of_nonneg_left h1 hCw.le
      _ = 1 / 4 := by field_simp [hCw.ne']
  have hv_pos : 0 < unfoldedVMap a Δ t := by
    have h1 := (abs_le.1 hdiv0).1
    have h2 : 3 / 4 ≤ unfoldedVMap a Δ t / (airyCj a Δ * t) := by linarith
    have h3 := (le_div_iff₀ (mul_pos hcj_pos ht)).1 h2
    linarith [mul_pos hcj_pos ht]
  -- Identify `unfoldedVMap a Δ t = slitV bt x` via squares
  have hv_eq_slit : unfoldedVMap a Δ t = slitV bt x := by
    have hbt_pos : 0 < bt := btOf_kappaStar_pos hΔ
    have hx_gt : bt < x := by
      have : bt ^ 2 < bt ^ 2 + τ * t ^ 2 := by nlinarith [mul_pos hτ_pos (sq_pos_of_pos ht)]
      rw [← Real.sqrt_sq hbt_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg bt) this
    have hslit_pos : 0 < slitV bt x := (slitV_mem_Ioo hbt_pos hx_gt).1
    have hsq_eq : unfoldedW a Δ (t : ℂ) ^ 2 = chartSq bt ((bt : ℂ) - airyB a Δ (-(t : ℂ) ^ 2)) :=
      unfoldedW_sq_eq ha hΔ0 hΔ (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact hτt2_le)
    have hb_real : airyB a Δ (-(t : ℂ) ^ 2) = (x : ℂ) := by
      have h1 := (airyZeta_realBand_slitFace ha (Δ := Δ) (u := -t ^ 2) (by nlinarith)).2.2.2.1
      have hu_eq : ((-t ^ 2 : ℝ) : ℂ) = -(t : ℂ) ^ 2 := by push_cast; ring
      rw [hu_eq] at h1
      simpa [bt, x, hτ] using h1
    have hch_eq : chartSq bt ((bt : ℂ) - (x : ℂ)) = -((slitV bt x : ℝ) : ℂ) ^ 2 := by
      have h1 := (airyZeta_realBand_slitFace ha (Δ := Δ) (u := -t ^ 2) (by nlinarith)).2.2.2.2.2.1.2
      have hu_eq : ((-t ^ 2 : ℝ) : ℂ) = -(t : ℂ) ^ 2 := by push_cast; ring
      rw [hu_eq, hb_real] at h1
      have hv_id : √(Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) = slitV bt x := rfl
      have h1' : (Complex.I * ((slitV bt x : ℝ) : ℂ)) ^ 2 = chartSq bt ((bt : ℂ) - (x : ℂ)) := by
        simpa [bt, x, hτ, hv_id] using h1
      rw [← h1']; ring_nf; simp [Complex.I_sq]
    rw [hw_t, hb_real, hch_eq] at hsq_eq
    have hl : (-Complex.I * ((unfoldedVMap a Δ t : ℝ) : ℂ)) ^ 2 = -((unfoldedVMap a Δ t : ℝ) : ℂ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]
    rw [hl] at hsq_eq
    have hsq_r : unfoldedVMap a Δ t ^ 2 = slitV bt x ^ 2 := by
      have := congrArg Complex.re hsq_eq
      simp only [Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re] at this
      linarith
    nlinarith
  -- Derivative `HasDerivAt (unfoldedVMap a Δ) v' t` and `|v' / airyCj - 1| ≤ Cw a^{-2/3} t²`
  have hW_diff : DifferentiableAt ℂ (unfoldedW a Δ) (t : ℂ) := by
    unfold unfoldedW
    have hg_diff : DifferentiableAt ℂ (fun s : ℂ =>
        unfoldedG bt (((airyScale a / (4 * a) : ℝ) : ℂ) * s ^ 2)) (t : ℂ) := by
      refine (unfoldedG_differentiableAt hΔ0 hΔ ?_).comp (t : ℂ) (by fun_prop)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht.le]; exact hτt2_le
    exact (((differentiableAt_const _).mul differentiableAt_id).mul (differentiableAt_const _)).mul hg_diff
  have hreal_eq : ∀ᶠ s : ℝ in 𝓝 t,
      unfoldedVMap a Δ s = (Complex.I * unfoldedW a Δ (s : ℂ)).re := by
    have hopen : IsOpen {s : ℝ | 0 < s ∧ τ * s ^ 2 < unfoldedRq} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt (continuous_const.mul (continuous_pow 2)) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨ht, by linarith [unfoldedRq_pos]⟩] with s hs
    have hqs : ‖((τ * s ^ 2 : ℝ) : ℂ)‖ ≤ unfoldedRq := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hs.2.le
    have hgs : (unfoldedG bt ((τ * s ^ 2 : ℝ) : ℂ)).im = 0 := by
      have hc := unfoldedG_conj hΔ0 hΔ hqs
      rw [Complex.conj_ofReal] at hc
      have him := congrArg Complex.im hc
      rw [Complex.conj_im] at him; linarith
    have hgeq : unfoldedG bt ((τ * s ^ 2 : ℝ) : ℂ) =
        (((unfoldedG bt ((τ * s ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im, hgs])
    unfold unfoldedW unfoldedVMap
    rw [← hτ, show (τ : ℂ) * (s : ℂ) ^ 2 = ((τ * s ^ 2 : ℝ) : ℂ) by push_cast; ring]
    dsimp only [bt] at hgeq
    conv_rhs => rw [hgeq]
    have hmul : Complex.I * (-Complex.I * (s : ℂ) * ((√τ : ℝ) : ℂ) *
        (((unfoldedG (btOf kappaStar Δ) ((τ * s ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ)) =
        (((s * √τ * (unfoldedG (btOf kappaStar Δ) ((τ * s ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ)) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hmul, Complex.ofReal_re]
  have hcomp_deriv : HasDerivAt (fun s : ℝ => (Complex.I * unfoldedW a Δ (s : ℂ)).re)
      (Complex.I * deriv (unfoldedW a Δ) (t : ℂ)).re t := by
    have h1 : HasDerivAt (fun s : ℝ => unfoldedW a Δ (s : ℂ)) (deriv (unfoldedW a Δ) (t : ℂ)) t := by
      simpa using hW_diff.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * unfoldedW a Δ (s : ℂ))
        (Complex.I * deriv (unfoldedW a Δ) (t : ℂ)) t := h1.const_mul Complex.I
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
  have hv_deriv : HasDerivAt (unfoldedVMap a Δ) (Complex.I * deriv (unfoldedW a Δ) (t : ℂ)).re t :=
    hcomp_deriv.congr_of_eventuallyEq hreal_eq
  set v' : ℝ := (Complex.I * deriv (unfoldedW a Δ) (t : ℂ)).re
  -- Bound `|v' / airyCj - 1| ≤ Cw a^{-2/3} t²` by taking `s → t` in `unfoldedW_divided_difference`!
  have hv'_bd : |v' / airyCj a Δ - 1| ≤ Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 := by
    have htend : Tendsto (fun s : ℝ =>
        ‖(unfoldedW a Δ (s : ℂ) - unfoldedW a Δ (t : ℂ)) /
          (-Complex.I * (airyCj a Δ : ℂ) * ((s : ℂ) - (t : ℂ))) - 1‖)
        (𝓝[≠] t)
        (𝓝 ‖deriv (unfoldedW a Δ) (t : ℂ) / (-Complex.I * (airyCj a Δ : ℂ)) - 1‖) := by
      have hslope : Tendsto (fun s : ℝ => (unfoldedW a Δ (s : ℂ) - unfoldedW a Δ (t : ℂ)) /
          ((s : ℂ) - (t : ℂ))) (𝓝[≠] t) (𝓝 (deriv (unfoldedW a Δ) (t : ℂ))) := by
        have h1 : HasDerivAt (fun s : ℝ => unfoldedW a Δ (s : ℂ))
            (deriv (unfoldedW a Δ) (t : ℂ)) t := by simpa using hW_diff.hasDerivAt.comp_ofReal
        have h2 := hasDerivAt_iff_tendsto_slope.1 h1
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
          div_eq_inv_mul]
      have h3 := (hslope.div_const (-Complex.I * (airyCj a Δ : ℂ))).sub_const (1 : ℂ)
      refine h3.norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      congr 2; rw [div_div, mul_comm ((s : ℂ) - (t : ℂ))]
    have hev : ∀ᶠ s : ℝ in 𝓝[≠] t,
        ‖(unfoldedW a Δ (s : ℂ) - unfoldedW a Δ (t : ℂ)) /
          (-Complex.I * (airyCj a Δ : ℂ) * ((s : ℂ) - (t : ℂ))) - 1‖ ≤
        Cw * a ^ (-(2 / 3 : ℝ)) * (max t s) ^ 2 := by
      have hopen : IsOpen {s : ℝ | 0 < s ∧ τ * s ^ 2 < unfoldedRq} :=
        (isOpen_lt continuous_const continuous_id).inter
          (isOpen_lt (continuous_const.mul (continuous_pow 2)) continuous_const)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨ht, by linarith [unfoldedRq_pos]⟩),
        self_mem_nhdsWithin] with s hs hne
      have hmax_sq : τ * (max t s) ^ 2 ≤ unfoldedRq := by
        rcases le_total t s with hts | hst
        · rw [max_eq_right hts]; exact hs.2.le
        · rw [max_eq_left hst]; exact hτt2_le
      exact hdiv ha hΔ0 hΔ hmax_sq (z := (s : ℂ)) (t := (t : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact le_max_right _ _)
        (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact le_max_left _ _)
        (by exact_mod_cast hne)
    have hrhs_tend : Tendsto (fun s : ℝ => Cw * a ^ (-(2 / 3 : ℝ)) * (max t s) ^ 2)
        (𝓝[≠] t) (𝓝 (Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2)) := by
      have hc : Continuous (fun s : ℝ => Cw * a ^ (-(2 / 3 : ℝ)) * (max t s) ^ 2) := by fun_prop
      have h1 := hc.tendsto t
      rw [max_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hlim := le_of_tendsto_of_tendsto htend hrhs_tend hev
    have hre_eq : (deriv (unfoldedW a Δ) (t : ℂ) / (-Complex.I * (airyCj a Δ : ℂ)) - 1).re =
        v' / airyCj a Δ - 1 := by
      have h1 : deriv (unfoldedW a Δ) (t : ℂ) / (-Complex.I * (airyCj a Δ : ℂ)) =
          (Complex.I * deriv (unfoldedW a Δ) (t : ℂ)) / (airyCj a Δ : ℂ) := by
        have hcjne : (airyCj a Δ : ℂ) ≠ 0 := by exact_mod_cast hcj_pos.ne'
        field_simp [Complex.I_ne_zero, hcjne]
        ring_nf; simp [Complex.I_sq]
      rw [h1, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
    rw [← hre_eq]
    exact (Complex.abs_re_le_norm _).trans hlim
  exact ⟨hv_pos, hv_eq_slit, hw_t, hw_nt, hdiv0, v', hv_deriv, hv'_bd⟩

/-! ### Section 4: Unfolded Poisson bound (`eq:L41`) -/

private lemma foldedSlitKernel_le_far {ζ : ℂ} {v₀ v : ℝ} (hζ : 0 < ζ.re) (hv₀ : 0 < v₀)
    (hζv : ‖ζ‖ ≤ v₀ / 2) (hv : v₀ ≤ v) :
    foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v ^ 2) := by
  have hpi := Real.pi_pos
  have hv_pos : 0 < v := lt_of_lt_of_le hv₀ hv
  have him : |ζ.im| ≤ v / 2 := (Complex.abs_im_le_norm ζ).trans (hζv.trans (by linarith))
  have hterm : ∀ σ : ℝ, |σ| = 1 →
      poissonKernel (-ζ.im) ζ.re (σ * v) ≤ 4 * ζ.re / (π * v ^ 2) := by
    intro σ hσ
    unfold poissonKernel
    have htri : v / 2 ≤ |σ * v - -ζ.im| := by
      have h1 := abs_sub_abs_le_abs_add (σ * v) ζ.im
      rw [abs_mul, hσ, one_mul, abs_of_pos hv_pos] at h1
      rw [sub_neg_eq_add]; linarith
    have hsq : v ^ 2 / 4 ≤ (σ * v - -ζ.im) ^ 2 + ζ.re ^ 2 := by
      have h1 : (v / 2) ^ 2 ≤ |σ * v - -ζ.im| ^ 2 := pow_le_pow_left₀ (by positivity) htri 2
      rw [sq_abs] at h1
      nlinarith [sq_nonneg ζ.re]
    calc ζ.re / (π * ((σ * v - -ζ.im) ^ 2 + ζ.re ^ 2))
        ≤ ζ.re / (π * (v ^ 2 / 4)) := by gcongr
      _ = 4 * ζ.re / (π * v ^ 2) := by field_simp [hpi.ne', hv_pos.ne']
  unfold foldedSlitKernel
  have h1 := hterm 1 (by norm_num)
  have h2 := hterm (-1) (by norm_num)
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  calc poissonKernel (-ζ.im) ζ.re v + poissonKernel (-ζ.im) ζ.re (-v)
      ≤ 4 * ζ.re / (π * v ^ 2) + 4 * ζ.re / (π * v ^ 2) := add_le_add h1 h2
    _ = 8 * ζ.re / (π * v ^ 2) := by ring

private lemma foldedEdgeKernel_le_small {ζ : ℂ} (hζ : 0 < ζ.re) (hζh : ‖ζ‖ ≤ 1 / 2)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    foldedEdgeKernel ζ s ≤ 8 * ζ.re / π := by
  have hpi := Real.pi_pos
  have him : |ζ.im| ≤ 1 / 2 := (Complex.abs_im_le_norm ζ).trans hζh
  have hterm : ∀ σ : ℝ, |σ| = 1 →
      s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (σ * s⁻¹) ≤ 4 * ζ.re / π := by
    intro σ hσ
    have heq : s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (σ * s⁻¹) =
        ζ.re / (π * ((σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2)) := by
      unfold poissonKernel
      have hden : s ^ 2 * ((σ * s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2) =
          (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by field_simp [hs0.ne']; ring
      have hpos2 : 0 < (σ * s⁻¹ - -ζ.im) ^ 2 + ζ.re ^ 2 := by positivity
      rw [← hden]; field_simp [hs0.ne', hpi.ne', hpos2.ne']
    rw [heq]
    have hYs : |ζ.im * s| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hs0]
      calc |ζ.im| * s ≤ (1 / 2) * 1 := mul_le_mul him hs1.le hs0.le (by norm_num)
        _ = 1 / 2 := mul_one _
    have h12 : 1 / 2 ≤ |σ + ζ.im * s| := by
      have htri := abs_sub_abs_le_abs_add σ (ζ.im * s)
      rw [hσ] at htri; linarith
    have hden : 1 / 4 ≤ (σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2 := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ |σ + ζ.im * s| ^ 2 := pow_le_pow_left₀ (by norm_num) h12 2
      rw [sq_abs] at hsq; nlinarith [sq_nonneg (ζ.re * s)]
    calc ζ.re / (π * ((σ + ζ.im * s) ^ 2 + (ζ.re * s) ^ 2))
        ≤ ζ.re / (π * (1 / 4)) := by gcongr
      _ = 4 * ζ.re / π := by ring
  unfold foldedEdgeKernel
  have h1 := hterm 1 (by norm_num)
  have h2 := hterm (-1) (by norm_num)
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  rw [mul_add]
  calc s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re s⁻¹ + s⁻¹ ^ 2 * poissonKernel (-ζ.im) ζ.re (-s⁻¹)
      ≤ 4 * ζ.re / π + 4 * ζ.re / π := add_le_add h1 h2
    _ = 8 * ζ.re / π := by ring

private lemma integral_one_div_sq_Ioo_le {v₀ : ℝ} (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) :
    IntegrableOn (fun v : ℝ => 1 / v ^ 2) (Ioo v₀ 1) ∧
    ∫ v in Ioo v₀ 1, (1 / v ^ 2) ≤ 1 / v₀ := by
  have hcont : ContinuousOn (fun v : ℝ => 1 / v ^ 2) (Icc v₀ 1) := by
    refine continuousOn_const.div (by fun_prop) fun v hv => ?_
    have : 0 < v := lt_of_lt_of_le hv₀ hv.1
    positivity
  have hint_ii : IntervalIntegrable (fun v : ℝ => 1 / v ^ 2) volume v₀ 1 :=
    hcont.intervalIntegrable_of_Icc hv₀1
  have hint : IntegrableOn (fun v : ℝ => 1 / v ^ 2) (Ioo v₀ 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀1).1 hint_ii
  refine ⟨hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv₀1]
  have hderiv : ∀ v ∈ uIcc v₀ 1, HasDerivAt (fun x : ℝ => -x⁻¹) (1 / v ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le hv₀1] at hv
    have hvne : v ≠ 0 := (lt_of_lt_of_le hv₀ hv.1).ne'
    have h1 := (hasDerivAt_inv hvne).neg
    convert h1 using 1; field_simp [hvne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ii]
  have : 0 ≤ (1 : ℝ) := zero_le_one
  rw [inv_one, one_div]; linarith

private lemma far_harmonic_mass_le {ζ : ℂ} {v₀ : ℝ} (hζ : 0 < ζ.re) (hv₀ : 0 < v₀)
    (hv₀h : v₀ ≤ 1 / 2) (hζv : ‖ζ‖ ≤ v₀ / 2) :
    (∫ v in Ioo v₀ 1, foldedSlitKernel ζ v) + (∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s) ≤
      16 * ζ.re / (π * v₀) := by
  have hpi := Real.pi_pos
  have hv₀1 : v₀ ≤ 1 := by linarith
  have hζh : ‖ζ‖ ≤ 1 / 2 := hζv.trans (by linarith)
  obtain ⟨hinv_int, hinv_le⟩ := integral_one_div_sq_Ioo_le hv₀ hv₀1
  have hks_int : IntegrableOn (foldedSlitKernel ζ) (Ioo v₀ 1) :=
    ((continuous_foldedSlitKernel hζ).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hslit_le : ∫ v in Ioo v₀ 1, foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v₀) := by
    have h1 : ∫ v in Ioo v₀ 1, foldedSlitKernel ζ v ≤
        ∫ v in Ioo v₀ 1, (8 * ζ.re / π) * (1 / v ^ 2) := by
      refine setIntegral_mono_on hks_int (hinv_int.const_mul _) measurableSet_Ioo fun v hv => ?_
      have := foldedSlitKernel_le_far hζ hv₀ hζv hv.1.le
      calc foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v ^ 2) := this
        _ = (8 * ζ.re / π) * (1 / v ^ 2) := by ring
    rw [integral_const_mul] at h1
    calc _ ≤ (8 * ζ.re / π) * (1 / v₀) := h1.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
      _ = 8 * ζ.re / (π * v₀) := by ring
  have hke_int : IntegrableOn (foldedEdgeKernel ζ) (Ioo 0 1) := by
    have hmeas : AEStronglyMeasurable (foldedEdgeKernel ζ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (continuousOn_foldedEdgeKernel hζ).aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := 8 * ζ.re / π) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (foldedEdgeKernel_nonneg hζ.le s)]
    exact foldedEdgeKernel_le_small hζ hζh hs.1 hs.2
  have hedge_le : ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s ≤ 8 * ζ.re / (π * v₀) := by
    have h1 : ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s ≤ ∫ _ in Ioo (0 : ℝ) 1, (8 * ζ.re / π) :=
      setIntegral_mono_on hke_int (integrableOn_const (by simp)) measurableSet_Ioo fun s hs =>
        foldedEdgeKernel_le_small hζ hζh hs.1 hs.2
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo] at h1
    simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul] at h1
    have h2 : 8 * ζ.re / π ≤ 8 * ζ.re / (π * v₀) := by
      rw [div_le_div_iff₀ hpi (by positivity)]
      nlinarith [mul_pos hζ hpi, hv₀1]
    exact h1.trans h2
  calc (∫ v in Ioo v₀ 1, foldedSlitKernel ζ v) + (∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s)
      ≤ 8 * ζ.re / (π * v₀) + 8 * ζ.re / (π * v₀) := add_le_add hslit_le hedge_le
    _ = 16 * ζ.re / (π * v₀) := by ring

/-- Augmented Jensen inequality on the near slit `(0, v₀)` (`spinnotes:L7` lines 963–970):
using only `log u ≤ log α + u/α - 1` (plus `0 ≤ log α + 1/α - 1` weighted by `1 - m_near`),
`∫_{Ioo 0 v₀} log(g v) K_slit(ζ, v) dv ≤ log(∫_{Ioo 0 v₀} g v K_slit(ζ, v) dv + (1 - m_near))`. -/
private lemma augmented_jensen_near {ζ : ℂ} {v₀ : ℝ} (hζ : 0 < ζ.re) (_hv₀ : 0 < v₀) (hv₀1 : v₀ < 1)
    {g : ℝ → ℝ} (hg_nn : ∀ v ∈ Ioo (0 : ℝ) v₀, 0 ≤ g v)
    (hg_ae : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) v₀)), 0 < g v)
    (hg_int : IntegrableOn (fun v => g v * foldedSlitKernel ζ v) (Ioo 0 v₀))
    (hlog_int : IntegrableOn (fun v => Real.log (g v) * foldedSlitKernel ζ v) (Ioo 0 v₀)) :
    ∫ v in Ioo (0 : ℝ) v₀, Real.log (g v) * foldedSlitKernel ζ v ≤
      Real.log ((∫ v in Ioo (0 : ℝ) v₀, g v * foldedSlitKernel ζ v) +
        (1 - ∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v)) := by
  set m : ℝ := ∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v
  set J : ℝ := ∫ v in Ioo (0 : ℝ) v₀, g v * foldedSlitKernel ζ v
  have hks_int1 : IntegrableOn (foldedSlitKernel ζ) (Ioo 0 1) :=
    ((continuous_foldedSlitKernel hζ).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hks_int : IntegrableOn (foldedSlitKernel ζ) (Ioo 0 v₀) :=
    hks_int1.mono_set (Ioo_subset_Ioo le_rfl hv₀1.le)
  have hm_le : m ≤ slitHarmonicMass ζ := by
    unfold slitHarmonicMass
    exact setIntegral_mono_set hks_int1
      (Eventually.of_forall fun v => foldedSlitKernel_nonneg hζ.le v)
      (Eventually.of_forall (Ioo_subset_Ioo le_rfl hv₀1.le))
  have hm_lt1 : m < 1 := lt_of_le_of_lt hm_le (slitHarmonicMass_lt_one hζ)
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioo fun v hv =>
    mul_nonneg (hg_nn v hv) (foldedSlitKernel_nonneg hζ.le v)
  set α : ℝ := J + (1 - m)
  have hα_pos : 0 < α := by linarith
  have hpt : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) v₀)),
      Real.log (g v) * foldedSlitKernel ζ v ≤
        (Real.log α - 1) * foldedSlitKernel ζ v + α⁻¹ * (g v * foldedSlitKernel ζ v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_ae] with v _ hgv
    have h1 := Real.log_le_sub_one_of_pos (div_pos hgv hα_pos)
    rw [Real.log_div hgv.ne' hα_pos.ne'] at h1
    have hks_nn := foldedSlitKernel_nonneg hζ.le v
    have h2 := mul_le_mul_of_nonneg_right (show Real.log (g v) ≤ Real.log α - 1 + g v / α by linarith) hks_nn
    refine h2.trans (le_of_eq ?_); ring
  have hrhs_int : IntegrableOn
      (fun v => (Real.log α - 1) * foldedSlitKernel ζ v + α⁻¹ * (g v * foldedSlitKernel ζ v)) (Ioo 0 v₀) :=
    (hks_int.const_mul _).add (hg_int.const_mul _)
  have hle := integral_mono_ae hlog_int hrhs_int hpt
  rw [integral_add (hks_int.const_mul _) (hg_int.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  -- Add `0 ≤ (1 - m) * (log α - 1 + α⁻¹)` from `log(1/α) ≤ 1/α - 1`
  have h1α : 0 ≤ Real.log α - 1 + α⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hα_pos)
    rw [Real.log_inv] at h; linarith
  have hdummy : 0 ≤ (1 - m) * (Real.log α - 1 + α⁻¹) := mul_nonneg (by linarith) h1α
  have hcancel : (Real.log α - 1) * m + α⁻¹ * J + (1 - m) * (Real.log α - 1 + α⁻¹) = Real.log α := by
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hsum : α⁻¹ * J + (1 - m) * α⁻¹ = 1 := by
      calc α⁻¹ * J + (1 - m) * α⁻¹ = α⁻¹ * (J + (1 - m)) := by ring
        _ = α⁻¹ * α := rfl
        _ = 1 := inv_mul_cancel₀ hα_ne
    linarith
  linarith

/-- Damped slit-strip Poisson--Jensen applied to `φ(b) · rowG(b)` (`φ(b) = ζ / (c_j (1 + ζ))`,
`spinnotes:L7` lines 935–947). -/
private lemma damped_pj_phi_rowG (hk : K1PosHyp) {bt a cj : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    (hcj : 0 < cj) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {b : ℂ} (hb : b ∈ slitStrip bt) (hrow_ne : rowG bt a Φ N μ j k b ≠ 0) :
    let A := aOfBt bt
    let ζ := zetaB A b
    let φs : ℝ → ℝ := fun v => v / (cj * √(1 + v ^ 2))
    let φe : ℝ → ℝ := fun s => 1 / (cj * √(1 + s ^ 2))
    IntegrableOn (fun v : ℝ => Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A v)‖) *
        foldedSlitKernel ζ v) (Ioo 0 1) ∧
    IntegrableOn (fun s : ℝ => Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A s)‖) *
        foldedEdgeKernel ζ s) (Ioo 0 1) ∧
    (∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), slitRow bt a Φ N μ j k (slitX A v) ≠ 0) ∧
    (∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), edgeRow bt a Φ N μ j k (edgeU A s) ≠ 0) ∧
    Real.log (‖ζ / ((cj : ℂ) * (1 + ζ))‖ * ‖rowG bt a Φ N μ j k b‖) ≤
      (∫ v in Ioo (0 : ℝ) 1,
        Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A v)‖) * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1,
        Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A s)‖) * foldedEdgeKernel ζ s) := by
  intro A ζ φs φe
  have hζ_re : 0 < ζ.re := zetaB_re_pos hbt hb
  have hcj_ne : (cj : ℂ) ≠ 0 := by exact_mod_cast hcj.ne'
  let φ : ℂ → ℂ := fun w => zetaB A w / ((cj : ℂ) * (1 + zetaB A w))
  let h : ℂ → ℂ := fun w => φ w * rowG bt a Φ N μ j k w
  let h_slit : ℝ → ℂ := fun x =>
    ((-Complex.I * (slitV bt x : ℂ)) / ((cj : ℂ) * (1 + (-Complex.I * (slitV bt x : ℂ))))) *
      slitRow bt a Φ N μ j k x
  let h_edge : ℝ → ℂ := fun u =>
    ((-Complex.I / (edgeS bt u : ℂ)) / ((cj : ℂ) * (1 + (-Complex.I / (edgeS bt u : ℂ))))) *
      edgeRow bt a Φ N μ j k u
  have h1z_ne : ∀ z : ℂ, 0 ≤ z.re → 1 + z ≠ 0 := fun z hz h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hφ_le : ∀ z : ℂ, 0 ≤ z.re → ‖z / ((cj : ℂ) * (1 + z))‖ ≤ 1 / cj := by
    intro z hz
    have hden : ‖z‖ ≤ ‖1 + z‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖1 + z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
        nlinarith
      nlinarith [norm_nonneg z, norm_nonneg (1 + z)]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcj.le,
      div_le_div_iff₀ (mul_pos hcj (norm_pos_iff.2 (h1z_ne z hz))) hcj]
    nlinarith
  have hh_diff : DifferentiableOn ℂ h (slitStrip bt) := by
    refine DifferentiableOn.mul ?_ (rowG_differentiableOn hk hbt ha hN hN1 hμ hΦ)
    intro w hw
    have hd := zetaB_differentiableAt_slit hbt hw
    have hre := zetaB_re_pos hbt hw
    have hden_ne : (cj : ℂ) * (1 + zetaB A w) ≠ 0 := mul_ne_zero hcj_ne (h1z_ne _ hre.le)
    exact (hd.div ((differentiableAt_const _).mul ((differentiableAt_const _).add hd)) hden_ne).differentiableWithinAt
  have hh_even : ∀ w ∈ slitStrip bt, h (-w) = h w := fun w _ => by
    dsimp only [h, φ]; rw [zetaB_neg, rowG_neg (by linarith) hΦ hN1]
  have hh_symm : ∀ w ∈ slitStrip bt, h (starRingEnd ℂ w) = starRingEnd ℂ (h w) := fun w hw => by
    dsimp only [h, φ, A]
    rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hw), rowG_conj hk hbt Φ N μ j k hw]
    simp [map_mul, map_div₀, map_add, Complex.conj_ofReal]
  obtain ⟨Cg, hCg, hG⟩ := rowG_growth hk
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  set B0 : ℝ := 1 / cj * (204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * MΦ)
  have hB0_nn : 0 ≤ B0 := by
    have : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _; positivity
  set K : ℝ := Real.log (max 1 B0) + a * ((j : ℝ) / (2 * a)) * Cg
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (max 1 B0) := Real.log_nonneg (le_max_left 1 B0)
    have h2 : 0 ≤ a * ((j : ℝ) / (2 * a)) * Cg := by positivity
    linarith
  have hh_growth : ∀ w ∈ slitStrip bt, ‖h w‖ ≤ Real.exp (K * (1 + |w.re|)) := by
    intro w hw
    have hre := zetaB_re_pos hbt hw
    have h1 := hφ_le _ hre.le
    have h2 := hG (j := j) (k := k) hbt ha hN hN1 hμ hΦ hw
    have hB_le : B0 ≤ Real.exp (Real.log (max 1 B0)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B0))]; exact le_max_right 1 B0
    have hlog_le : Real.log (max 1 B0) ≤ Real.log (max 1 B0) * (1 + |w.re|) :=
      le_mul_of_one_le_right (Real.log_nonneg (le_max_left 1 B0)) (by linarith [abs_nonneg w.re])
    dsimp only [h, φ]
    rw [norm_mul]
    calc ‖zetaB A w / ((cj : ℂ) * (1 + zetaB A w))‖ * ‖rowG bt a Φ N μ j k w‖
        ≤ (1 / cj) * (204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * MΦ *
            Real.exp (a * ((j : ℝ) / (2 * a)) * Cg * (1 + |w.re|))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = B0 * Real.exp (a * ((j : ℝ) / (2 * a)) * Cg * (1 + |w.re|)) := by dsimp only [B0]; ring
      _ ≤ Real.exp (Real.log (max 1 B0)) * Real.exp (a * ((j : ℝ) / (2 * a)) * Cg * (1 + |w.re|)) :=
          mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 B0) + a * ((j : ℝ) / (2 * a)) * Cg * (1 + |w.re|)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (K * (1 + |w.re|)) := Real.exp_le_exp.2 (by dsimp only [K]; nlinarith)
  have hh_slit : ∀ x : ℝ, bt < x → Tendsto h (𝓝[quarterStrip] (x : ℂ)) (𝓝 (h_slit x)) := by
    intro x hx
    obtain ⟨hv0, _, _, hζ_lim⟩ := zetaB_tendsto_slit_quarter hbt hx
    have hden_ne : (cj : ℂ) * (1 + (-Complex.I * (slitV bt x : ℂ))) ≠ 0 :=
      mul_ne_zero hcj_ne (h1z_ne _ (by simp))
    have hφ_lim : Tendsto φ (𝓝[quarterStrip] (x : ℂ))
        (𝓝 ((-Complex.I * (slitV bt x : ℂ)) / ((cj : ℂ) * (1 + (-Complex.I * (slitV bt x : ℂ)))))) :=
      hζ_lim.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hζ_lim)) hden_ne
    exact hφ_lim.mul (rowG_tendsto_slit hk hbt ha hN hN1 hμ hΦ hx)
  have hh_edge : ∀ u : ℝ, 0 < u → Tendsto h (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (h_edge u)) := by
    intro u hu
    obtain ⟨hs0, _, _, hζ_lim⟩ := zetaB_tendsto_edge_quarter hbt hu
    have hden_ne : (cj : ℂ) * (1 + (-Complex.I / (edgeS bt u : ℂ))) ≠ 0 :=
      mul_ne_zero hcj_ne (h1z_ne _ (by rw [Complex.div_ofReal_re]; simp))
    have hφ_lim : Tendsto φ (𝓝[quarterStrip] ((u : ℂ) + Complex.I / 2))
        (𝓝 ((-Complex.I / (edgeS bt u : ℂ)) / ((cj : ℂ) * (1 + (-Complex.I / (edgeS bt u : ℂ)))))) :=
      hζ_lim.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hζ_lim)) hden_ne
    exact hφ_lim.mul (rowG_tendsto_edge hk hbt ha hN hN1 hμ hΦ hu)
  have hhb_ne : h b ≠ 0 := by
    refine mul_ne_zero (div_ne_zero ?_ (mul_ne_zero hcj_ne (h1z_ne _ hζ_re.le))) hrow_ne
    intro h0; dsimp only [ζ] at hζ_re; rw [h0] at hζ_re; simp at hζ_re
  obtain ⟨hInt_s, hInt_e, hae_s, hae_e, hPJ⟩ :=
    slitStrip_damped_poissonJensen hbt hK0 hh_diff hh_even hh_symm hh_growth hh_slit hh_edge hb hhb_ne
  -- Identify `‖h_slit (slitX A v)‖ = φs v * ‖slitRow ... (slitX A v)‖` and `‖h_edge (edgeU A s)‖ = φe s * ‖edgeRow ...‖`
  have hnorm_s : ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖h_slit (slitX A v)‖ = φs v * ‖slitRow bt a Φ N μ j k (slitX A v)‖ := by
    intro v hv
    dsimp only [h_slit, φs]
    rw [slitV_slitX hbt hv, norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hv.1.le, Real.norm_of_nonneg hcj.le]
    congr 2
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  have hnorm_e : ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖h_edge (edgeU A s)‖ = φe s * ‖edgeRow bt a Φ N μ j k (edgeU A s)‖ := by
    intro s hs
    dsimp only [h_edge, φe]
    rw [edgeS_edgeU hbt hs, norm_mul, norm_div, norm_mul, norm_div, norm_neg, Complex.norm_I,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.1.le, Real.norm_of_nonneg hcj.le]
    congr 1
    have hden : ‖(1 : ℂ) + -Complex.I / (s : ℂ)‖ = √(1 + s ^ 2) / s := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.neg_re, Complex.I_re,
        neg_zero, zero_div, add_zero, Complex.add_im, Complex.one_im, Complex.div_ofReal_im,
        Complex.neg_im, Complex.I_im, zero_add]
      have heq : 1 * 1 + -1 / s * (-1 / s) = (1 + s ^ 2) / s ^ 2 := by field_simp [hs.1.ne']; ring
      rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hs.1.le]
    rw [hden]; field_simp [hs.1.ne', hcj.ne']
  have hInt_s' : IntegrableOn (fun v => Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A v)‖) *
      foldedSlitKernel ζ v) (Ioo 0 1) :=
    hInt_s.congr_fun (fun v hv => by show Real.log ‖h_slit (slitX A v)‖ * _ = _; rw [hnorm_s v hv]) measurableSet_Ioo
  have hInt_e' : IntegrableOn (fun s => Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A s)‖) *
      foldedEdgeKernel ζ s) (Ioo 0 1) :=
    hInt_e.congr_fun (fun s hs => by show Real.log ‖h_edge (edgeU A s)‖ * _ = _; rw [hnorm_e s hs]) measurableSet_Ioo
  have hae_s' : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), slitRow bt a Φ N μ j k (slitX A v) ≠ 0 := by
    filter_upwards [hae_s] with v hv h0
    refine hv ?_
    change (-Complex.I * (slitV bt (slitX A v) : ℂ)) / _ * slitRow bt a Φ N μ j k (slitX A v) = 0
    rw [h0, mul_zero]
  have hae_e' : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), edgeRow bt a Φ N μ j k (edgeU A s) ≠ 0 := by
    filter_upwards [hae_e] with s hs h0
    refine hs ?_
    change (-Complex.I / (edgeS bt (edgeU A s) : ℂ)) / _ * edgeRow bt a Φ N μ j k (edgeU A s) = 0
    rw [h0, mul_zero]
  refine ⟨hInt_s', hInt_e', hae_s', hae_e', ?_⟩
  have hIs_eq : ∫ v in Ioo (0 : ℝ) 1, Real.log ‖h_slit (slitX A v)‖ * foldedSlitKernel ζ v =
      ∫ v in Ioo (0 : ℝ) 1, Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A v)‖) * foldedSlitKernel ζ v :=
    setIntegral_congr_fun measurableSet_Ioo fun v hv => by rw [hnorm_s v hv]
  have hIe_eq : ∫ s in Ioo (0 : ℝ) 1, Real.log ‖h_edge (edgeU A s)‖ * foldedEdgeKernel ζ s =
      ∫ s in Ioo (0 : ℝ) 1, Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A s)‖) * foldedEdgeKernel ζ s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [hnorm_e s hs]
  rw [hIs_eq, hIe_eq] at hPJ
  simpa only [h, φ, norm_mul] using hPJ

/-- Bound `∫_{v₀}^1 (-log (1 - v)) K_slit(ζ, v) dv ≤ 40 ζ.re / (π v₀)` by splitting at `1 / 2`. -/
private lemma integral_neg_log_one_sub_foldedSlitKernel_le {v₀ : ℝ} {ζ : ℂ}
    (hv₀ : 0 < v₀) (hv₀h : v₀ ≤ 1 / 2) (hζ : 0 < ζ.re) (hζv : ‖ζ‖ ≤ v₀ / 2)
    (hks_int : IntegrableOn (foldedSlitKernel ζ) (Ioo v₀ 1))
    (hmass_le : ∫ v in Ioo v₀ 1, foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v₀))
    (hlog1v_int01 : IntegrableOn (fun v : ℝ => -Real.log (1 - v)) (Ioo 0 1))
    (hlog1v_int : IntegrableOn (fun v : ℝ => (-Real.log (1 - v)) * foldedSlitKernel ζ v) (Ioo v₀ 1)) :
    ∫ v in Ioo v₀ 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v ≤ 40 * ζ.re / (π * v₀) := by
  have hπ := Real.pi_pos
  have hv₀1 : v₀ ≤ 1 := by linarith only [hv₀h]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
  have hright_bound : ∫ v in Ioo (1 / 2) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v ≤
      32 * ζ.re / (π * v₀) := by
    have h1 : ∫ v in Ioo (1 / 2) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v ≤
        ∫ v in Ioo (1 / 2) 1, (-Real.log (1 - v)) * (32 * ζ.re / π) := by
      refine setIntegral_mono_on (hlog1v_int.mono_set (Ioo_subset_Ioo hv₀h le_rfl))
        ((hlog1v_int01.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl)).mul_const _)
        measurableSet_Ioo fun v hv => ?_
      have hnn : 0 ≤ -Real.log (1 - v) := by
        linarith only [Real.log_neg (show 0 < 1 - v by linarith only [hv.2]) (show 1 - v < 1 by linarith only [hv.1])]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      have hk := foldedSlitKernel_le_far hζ hv₀ hζv (le_trans hv₀h hv.1.le)
      have hv2 : (1 / 4 : ℝ) ≤ v ^ 2 := by nlinarith only [hv.1]
      calc foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v ^ 2) := hk
        _ ≤ 8 * ζ.re / (π * (1 / 4)) := by gcongr
        _ = 32 * ζ.re / π := by ring
    rw [integral_mul_const] at h1
    have hI1 : ∫ v in Ioo (1 / 2) 1, (-Real.log (1 - v)) ≤ 1 := by
      have hsub : ∫ v in Ioo (1 / 2) 1, (-Real.log (1 - v)) ≤ ∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) :=
        setIntegral_mono_set hlog1v_int01
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
              show 0 ≤ -Real.log (1 - v)
              linarith only [Real.log_neg (show 0 < 1 - v by linarith only [hv.2]) (show 1 - v < 1 by linarith only [hv.1])])
          (Eventually.of_forall (Ioo_subset_Ioo (by norm_num) le_rfl))
      have heq1 : ∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) = 1 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        have hsub_ii := intervalIntegral.integral_comp_sub_left (fun t => -Real.log t) (1 : ℝ) (a := 0) (b := 1)
        simp only [sub_self, sub_zero] at hsub_ii
        rw [hsub_ii, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          (integral_neg_log_Ioo zero_lt_one).2, Real.log_one]; norm_num
      linarith only [hsub, heq1]
    have h2 : (32 * ζ.re / π) ≤ 32 * ζ.re / (π * v₀) := by
      rw [div_le_div_iff₀ hπ (by positivity)]; nlinarith only [mul_pos hζ hπ, hv₀1]
    have h3 : (∫ v in Ioo (1 / 2 : ℝ) 1, (-Real.log (1 - v))) * (32 * ζ.re / π) ≤ 1 * (32 * ζ.re / π) :=
      mul_le_mul_of_nonneg_right hI1 (by positivity)
    linarith only [h1, h3, h2]
  rcases hv₀h.eq_or_lt with rfl | hv₀_lt
  · have hpos : 0 ≤ ζ.re / (π * (1 / 2 : ℝ)) := by positivity
    calc ∫ v in Ioo (1 / 2 : ℝ) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v
        ≤ 32 * ζ.re / (π * (1 / 2)) := hright_bound
      _ ≤ 40 * ζ.re / (π * (1 / 2)) := by
          have h32 : 32 * ζ.re / (π * (1 / 2)) = 32 * (ζ.re / (π * (1 / 2))) := by ring
          have h40 : 40 * ζ.re / (π * (1 / 2)) = 40 * (ζ.re / (π * (1 / 2))) := by ring
          linarith only [hpos, h32, h40]
  · have hsplit : ∫ v in Ioo v₀ 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v =
        (∫ v in Ioo v₀ (1 / 2), (-Real.log (1 - v)) * foldedSlitKernel ζ v) +
        (∫ v in Ioo (1 / 2) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v) := by
      have h1 : Ioo v₀ 1 = Ioo v₀ (1 / 2) ∪ Ico (1 / 2) 1 := by
        ext v; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; by_cases h : v < 1 / 2
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨not_lt.1 h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith only [h1, hv₀_lt], by linarith only [h2]⟩
      rw [h1, setIntegral_union (by rw [Set.disjoint_left]; intro x hx1 hx2; linarith only [hx1.2, hx2.1])
        measurableSet_Ico (hlog1v_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num)))
        (hlog1v_int.mono_set fun x hx => ⟨lt_of_lt_of_le hv₀_lt hx.1, hx.2⟩),
        integral_Ico_eq_integral_Ioo]
    have hleft : ∫ v in Ioo v₀ (1 / 2), (-Real.log (1 - v)) * foldedSlitKernel ζ v ≤
        Real.log 2 * (8 * ζ.re / (π * v₀)) := by
      have h1 : ∫ v in Ioo v₀ (1 / 2), (-Real.log (1 - v)) * foldedSlitKernel ζ v ≤
          ∫ v in Ioo v₀ (1 / 2), Real.log 2 * foldedSlitKernel ζ v := by
        refine setIntegral_mono_on (hlog1v_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num)))
          ((hks_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))).const_mul _) measurableSet_Ioo
          fun v hv => mul_le_mul_of_nonneg_right ?_ (foldedSlitKernel_nonneg hζ.le v)
        have hge : (1 / 2 : ℝ) ≤ 1 - v := by linarith only [hv.2]
        have hl := Real.log_le_log (by norm_num) hge
        rw [one_div, Real.log_inv] at hl; linarith only [hl]
      rw [integral_const_mul] at h1
      have hm1 : ∫ v in Ioo v₀ (1 / 2), foldedSlitKernel ζ v ≤ ∫ v in Ioo v₀ 1, foldedSlitKernel ζ v :=
        setIntegral_mono_set hks_int (Eventually.of_forall fun v => foldedSlitKernel_nonneg hζ.le v)
          (Eventually.of_forall (Ioo_subset_Ioo le_rfl (by norm_num)))
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left (hm1.trans hmass_le) hlog2_nn)
    rw [hsplit]
    have h1 : Real.log 2 * (8 * ζ.re / (π * v₀)) ≤ 8 * ζ.re / (π * v₀) := by
      have hpos : 0 ≤ 8 * ζ.re / (π * v₀) := by positivity
      nlinarith only [hlog2_le, hpos]
    calc (∫ v in Ioo v₀ (1 / 2), (-Real.log (1 - v)) * foldedSlitKernel ζ v) +
          (∫ v in Ioo (1 / 2) 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v)
        ≤ 8 * ζ.re / (π * v₀) + 32 * ζ.re / (π * v₀) := add_le_add (hleft.trans h1) hright_bound
      _ = 40 * ζ.re / (π * v₀) := by ring

/-- Pointwise bound on `Ioo v₀ 1` for `far_slit_log_bound`. -/
private lemma far_slit_log_pointwise {bt a Δ v₀ cj A_sc α : ℝ} {ζ : ℂ} {S : ℝ → ℝ} {h_slit : ℝ → ℂ}
    (hbt_lo : xiStar / 2 ≤ bt) (hbt_hi : bt ≤ xiStar)
    (hv₀ : 0 < v₀) (hζ : 0 < ζ.re) (hζv : ‖ζ‖ ≤ v₀ / 2)
    (hcj : 0 < cj) (hA_sc : 0 < A_sc) (hα_pos : 0 < α)
    {v : ℝ} (hv : v ∈ Ioo v₀ 1) (hne : h_slit (slitX (aOfBt bt) v) ≠ 0) :
    let A := aOfBt bt
    let f : ℝ → ℝ := fun x => ‖h_slit x‖ * slitWeight 8 x * Real.exp (a * (12 * spinL Δ x - S (slitV bt x)))
    let g_slit : ℝ → ℝ := fun v =>
      v / (cj * √(1 + v ^ 2)) * ‖h_slit (slitX A v)‖ *
        Real.exp (a * (12 * spinL Δ (slitX A v) - S v)) / A_sc
    let C0 : ℝ := Real.log (2 * √(1 + aOfBt xiStar)) / π
    let c_w : ℝ := min 1 ((xiStar / 2) ^ 2)
    let c_const : ℝ := Real.log α + Real.log (max 1 cj⁻¹) + Real.log π + Real.log (max 1 v₀⁻¹) +
        9 * C0 - Real.log c_w
    Real.log (g_slit v) * foldedSlitKernel ζ v ≤
      c_const * foldedSlitKernel ζ v +
      (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * (f (slitX A v) * slitXDeriv A v) +
      (9 / (2 * π)) * ((-Real.log (1 - v)) * foldedSlitKernel ζ v) := by
  intro A f g_slit C0 c_w c_const
  have hξ := xiStar_pos; have hπ := Real.pi_pos
  have hbt : 0 < bt := by linarith only [hbt_lo, hξ]
  have hA : 0 ≤ A := aOfBt_nonneg bt
  have hcw_pos : 0 < c_w := lt_min zero_lt_one (by positivity)
  have hA_le_xi : A ≤ aOfBt xiStar := by
    unfold A aOfBt
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by positivity))
      (Real.sinh_le_sinh.2 (by nlinarith only [hbt_hi, hπ])) 2
  have hC0_ge : Real.log (2 * √(1 + A)) / π ≤ C0 := by
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hπ.le
    have := Real.sqrt_le_sqrt (show 1 + A ≤ 1 + aOfBt xiStar by linarith only [hA_le_xi])
    linarith only [this]
  have hv0' : 0 < v := lt_trans hv₀ hv.1
  have hv_ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0', hv.2⟩
  have hx_gt : bt < slitX A v := by
    have h1 := slitX_image_Ioo_of_nonneg hbt.le
    have h2 : slitX A v ∈ slitX A '' Ioo 0 1 := ⟨v, hv_ioo, rfl⟩
    rw [h1] at h2; exact h2
  have hx_pos : 0 < slitX A v := lt_trans hbt hx_gt
  have hw_pos : 0 < slitWeight 8 (slitX A v) := slitWeight_pos hx_pos
  have hxd_pos : 0 < slitXDeriv A v := slitXDeriv_pos_of_nonneg hA hv0' hv.2
  have hhn_pos : 0 < ‖h_slit (slitX A v)‖ := norm_pos_iff.2 hne
  have hf_pos : 0 < f (slitX A v) := mul_pos (mul_pos hhn_pos hw_pos) (Real.exp_pos _)
  have hks_nn := foldedSlitKernel_nonneg hζ.le v
  have hφ_le_cj : v / (cj * √(1 + v ^ 2)) ≤ cj⁻¹ := by
    have hsq : 1 ≤ √(1 + v ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg v])
    rw [← one_div, div_le_div_iff₀ (by positivity) hcj]
    nlinarith only [hv.2, hcj, hsq]
  have hlog_φ : Real.log (v / (cj * √(1 + v ^ 2))) ≤ Real.log (max 1 cj⁻¹) :=
    Real.log_le_log (by positivity) (hφ_le_cj.trans (le_max_right _ _))
  have hdecomp : Real.log (g_slit v) = Real.log (v / (cj * √(1 + v ^ 2))) +
      Real.log (f (slitX A v) * slitXDeriv A v / A_sc) - Real.log (slitXDeriv A v) -
      Real.log (slitWeight 8 (slitX A v)) := by
    dsimp only [g_slit, f, A]
    rw [slitV_slitX hbt hv_ioo, Real.log_div (by positivity) hA_sc.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) hhn_pos.ne',
      Real.log_div (by positivity) hA_sc.ne',
      Real.log_mul (mul_pos (mul_pos hhn_pos hw_pos) (Real.exp_pos _)).ne' hxd_pos.ne',
      Real.log_mul (mul_pos hhn_pos hw_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hhn_pos.ne' hw_pos.ne']
    ring
  have hlog_f : Real.log (f (slitX A v) * slitXDeriv A v / A_sc) * foldedSlitKernel ζ v ≤
      Real.log α * foldedSlitKernel ζ v +
      (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * (f (slitX A v) * slitXDeriv A v) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos (mul_pos hf_pos hxd_pos) hA_sc) hα_pos)
    rw [Real.log_div (div_pos (mul_pos hf_pos hxd_pos) hA_sc).ne' hα_pos.ne'] at h1
    have h2 : Real.log (f (slitX A v) * slitXDeriv A v / A_sc) ≤
        Real.log α + f (slitX A v) * slitXDeriv A v / (A_sc * α) := by
      rw [div_div] at h1; linarith only [h1]
    have hk_le : foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v₀ ^ 2) :=
      (foldedSlitKernel_le_far hζ hv₀ hζv hv.1.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀.le hv.1.le 2) hπ.le))
    have h3 : (f (slitX A v) * slitXDeriv A v / (A_sc * α)) * foldedSlitKernel ζ v ≤
        (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * (f (slitX A v) * slitXDeriv A v) := by
      have hmul := mul_le_mul_of_nonneg_left hk_le (show 0 ≤ f (slitX A v) * slitXDeriv A v / (A_sc * α) by positivity)
      refine hmul.trans (le_of_eq ?_); ring
    have h4 := mul_le_mul_of_nonneg_right h2 hks_nn
    linarith only [h4, h3]
  have hlog_xd : -Real.log (slitXDeriv A v) ≤ Real.log π + Real.log (max 1 v₀⁻¹) := by
    have h1 : v₀ / π ≤ slitXDeriv A v :=
      (div_le_div_of_nonneg_right hv.1.le hπ.le).trans (slitXDeriv_ge_of_nonneg hA hv0' hv.2)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hv₀.ne' hπ.ne'] at h2
    have h3 : -Real.log v₀ ≤ Real.log (max 1 v₀⁻¹) := by
      rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.2 hv₀) (le_max_right _ _)
    linarith only [h2, h3]
  have hlog_w8 : -Real.log (slitWeight 8 (slitX A v)) ≤
      9 * C0 + (9 / (2 * π)) * (-Real.log (1 - v)) - Real.log c_w := by
    unfold slitWeight
    have hmin_ge : c_w ≤ min 1 (slitX A v ^ 2) := by
      refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hbt_lo, hx_gt] : xiStar / 2 ≤ slitX A v) 2
    have hmin_pos : 0 < min 1 (slitX A v ^ 2) := lt_of_lt_of_le hcw_pos hmin_ge
    rw [Real.log_div hmin_pos.ne' (Real.rpow_pos_of_pos (by linarith only [hx_pos]) _).ne',
      Real.log_rpow (by linarith only [hx_pos]), show (1 + 8 : ℝ) = 9 by norm_num]
    have h1 : Real.log (1 + slitX A v) ≤ C0 + (-Real.log (1 - v)) / (2 * π) := by
      have hlu : Real.log (1 + slitX A v) ≤ slitX A v := by
        have := Real.log_le_sub_one_of_pos (by linarith only [hx_pos] : 0 < 1 + slitX A v); linarith only [this]
      exact hlu.trans ((slitX_le_log_of_nonneg hA hv0'.le hv.2).trans (by linarith only [hC0_ge]))
    have h1' : 9 * Real.log (1 + slitX A v) ≤ 9 * C0 + (9 / (2 * π)) * (-Real.log (1 - v)) := by
      have hm := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 9)
      have heq : 9 * (C0 + (-Real.log (1 - v)) / (2 * π)) = 9 * C0 + (9 / (2 * π)) * (-Real.log (1 - v)) := by ring
      linarith only [hm, heq]
    have h2 : Real.log c_w ≤ Real.log (min 1 (slitX A v ^ 2)) := Real.log_le_log hcw_pos hmin_ge
    linarith only [h1', h2]
  rw [hdecomp]
  have hsum_nonf := mul_le_mul_of_nonneg_right (show Real.log (v / (cj * √(1 + v ^ 2))) -
      Real.log (slitXDeriv A v) - Real.log (slitWeight 8 (slitX A v)) ≤
      Real.log (max 1 cj⁻¹) + Real.log π + Real.log (max 1 v₀⁻¹) + 9 * C0 - Real.log c_w +
      (9 / (2 * π)) * (-Real.log (1 - v)) by linarith only [hlog_φ, hlog_xd, hlog_w8]) hks_nn
  dsimp only [c_const]
  linarith only [hlog_f, hsum_nonf]

/-- Far-slit logarithmic integral bound on `Ioo v₀ 1` (`spinnotes:L7` lines 948–956),
using `log u ≤ log α + u/α - 1` directly without dividing by `1 - m`. -/
private lemma far_slit_log_bound {bt a Δ v₀ cj A_sc Bs KS : ℝ} {ζ : ℂ}
    (hbt_lo : xiStar / 2 ≤ bt) (hbt_hi : bt ≤ xiStar) (hΔ0 : 0 ≤ Δ)
    (hv₀ : 0 < v₀) (hv₀h : v₀ ≤ 1 / 2) (hζ : 0 < ζ.re) (hζv : ‖ζ‖ ≤ v₀ / 2)
    (hcj : 0 < cj) (hA_sc : 0 < A_sc) (hBs : 0 < Bs) (hKS : 0 ≤ KS)
    {S : ℝ → ℝ} (hS_meas : Measurable S)
    (hS_lin : ∀ x : ℝ, bt < x → |S (slitV bt x)| ≤ KS * (1 + |x|))
    {h_slit : ℝ → ℂ}
    (hInt_log : IntegrableOn (fun v : ℝ => Real.log (v / (cj * √(1 + v ^ 2)) *
        ‖h_slit (slitX (aOfBt bt) v)‖) * foldedSlitKernel ζ v) (Ioo v₀ 1))
    (hae_ne : ∀ᵐ v ∂(volume.restrict (Ioo v₀ 1)), h_slit (slitX (aOfBt bt) v) ≠ 0)
    (hf_int : IntegrableOn (fun x : ℝ => ‖h_slit x‖ * slitWeight 8 x *
        Real.exp (a * (12 * spinL Δ x - S (slitV bt x)))) (Ioi bt))
    (hf_le : ∫ x in Ioi bt, ‖h_slit x‖ * slitWeight 8 x *
        Real.exp (a * (12 * spinL Δ x - S (slitV bt x))) ≤ Bs) :
    let A := aOfBt bt
    let g_slit : ℝ → ℝ := fun v =>
      v / (cj * √(1 + v ^ 2)) * ‖h_slit (slitX A v)‖ *
        Real.exp (a * (12 * spinL Δ (slitX A v) - S v)) / A_sc
    IntegrableOn (fun v => Real.log (g_slit v) * foldedSlitKernel ζ v) (Ioo v₀ 1) ∧
    ∫ v in Ioo v₀ 1, Real.log (g_slit v) * foldedSlitKernel ζ v ≤
      (ζ.re / v₀) * (3 * (Real.log (max 1 (Bs / A_sc)) + Real.log (max 1 cj⁻¹) +
        3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * (Real.log (2 * √(1 + aOfBt xiStar)) / π) -
          Real.log (min 1 ((xiStar / 2) ^ 2))))) := by
  intro A g_slit
  have hξ := xiStar_pos; have hπ := Real.pi_pos
  have hbt : 0 < bt := by linarith
  have hA : 0 ≤ A := aOfBt_nonneg bt
  have hv₀1 : v₀ ≤ 1 := by linarith
  have hks_int : IntegrableOn (foldedSlitKernel ζ) (Ioo v₀ 1) :=
    ((continuous_foldedSlitKernel hζ).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  -- Integrability of the subtracted potential term on `Ioo v₀ 1`
  have hL_int : IntegrableOn (fun v => (12 * spinL Δ (slitX A v)) * foldedSlitKernel ζ v) (Ioo 0 1) := by
    have hmeas : Measurable (fun x => 12 * spinL Δ x) := by unfold spinL; fun_prop
    exact integrableOn_of_linear_growth_slit hbt.le (by positivity) hζ hmeas
      (fun x _ => abs_twelve_spinL_le Δ x hΔ0)
  have hS_int : IntegrableOn (fun v => S (slitV bt (slitX A v)) * foldedSlitKernel ζ v) (Ioo 0 1) :=
    integrableOn_of_linear_growth_slit hbt.le hKS hζ (hS_meas.comp (measurable_slitV bt)) hS_lin
  have hPot_int : IntegrableOn (fun v => (a * (12 * spinL Δ (slitX A v) - S v) - Real.log A_sc) *
      foldedSlitKernel ζ v) (Ioo v₀ 1) := by
    have h1 : IntegrableOn (fun v => (a * (12 * spinL Δ (slitX A v) - S (slitV bt (slitX A v)))) *
        foldedSlitKernel ζ v) (Ioo 0 1) := by
      have heq : (fun v => (a * (12 * spinL Δ (slitX A v) - S (slitV bt (slitX A v)))) *
          foldedSlitKernel ζ v) = fun v => a * ((12 * spinL Δ (slitX A v)) * foldedSlitKernel ζ v -
            S (slitV bt (slitX A v)) * foldedSlitKernel ζ v) := by ext v; ring
      rw [heq]; exact (hL_int.sub hS_int).const_mul a
    have h2 : IntegrableOn (fun v => (a * (12 * spinL Δ (slitX A v) - S v)) *
        foldedSlitKernel ζ v) (Ioo v₀ 1) :=
      (h1.mono_set (Ioo_subset_Ioo hv₀.le le_rfl)).congr_fun
        (fun v hv => by dsimp only [A]; rw [slitV_slitX hbt ⟨lt_trans hv₀ hv.1, hv.2⟩]) measurableSet_Ioo
    have h3 : (fun v => (a * (12 * spinL Δ (slitX A v) - S v) - Real.log A_sc) *
        foldedSlitKernel ζ v) = fun v => (a * (12 * spinL Δ (slitX A v) - S v)) *
          foldedSlitKernel ζ v - (Real.log A_sc) * foldedSlitKernel ζ v := by ext v; ring
    rw [h3]; exact h2.sub (hks_int.const_mul _)
  have hg_int : IntegrableOn (fun v => Real.log (g_slit v) * foldedSlitKernel ζ v) (Ioo v₀ 1) := by
    refine (hInt_log.add hPot_int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with v hv hne
    have hv_pos : 0 < v := lt_trans hv₀ hv.1
    have hφ_pos : 0 < v / (cj * √(1 + v ^ 2)) := by positivity
    have hhn_pos : 0 < ‖h_slit (slitX A v)‖ := norm_pos_iff.2 hne
    change Real.log (v / (cj * √(1 + v ^ 2)) * ‖h_slit (slitX A v)‖) * foldedSlitKernel ζ v +
      (a * (12 * spinL Δ (slitX A v) - S v) - Real.log A_sc) * foldedSlitKernel ζ v =
      Real.log (g_slit v) * foldedSlitKernel ζ v
    dsimp only [g_slit]
    rw [Real.log_div (by positivity) hA_sc.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  refine ⟨hg_int, ?_⟩
  -- Change of variables for `f(x) = ‖h_slit x‖ * slitWeight 8 x * exp(...)`
  let f : ℝ → ℝ := fun x => ‖h_slit x‖ * slitWeight 8 x * Real.exp (a * (12 * spinL Δ x - S (slitV bt x)))
  obtain ⟨hfx_int1, hfx_eq⟩ := slitX_change_of_vars hbt.le hf_int
  have hfx_int : IntegrableOn (fun v => f (slitX A v) * slitXDeriv A v) (Ioo v₀ 1) :=
    hfx_int1.mono_set (Ioo_subset_Ioo hv₀.le le_rfl)
  have hfx_le : ∫ v in Ioo v₀ 1, f (slitX A v) * slitXDeriv A v ≤ Bs := by
    have h1 : ∫ v in Ioo v₀ 1, f (slitX A v) * slitXDeriv A v ≤
        ∫ v in Ioo (0 : ℝ) 1, f (slitX A v) * slitXDeriv A v :=
      setIntegral_mono_set hfx_int1
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          have hx_pos : 0 < slitX A v := lt_of_lt_of_le (div_pos hv.1 (by positivity))
            (slitX_ge_div_two_pi hA hv.1.le hv.2)
          exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (slitWeight_pos hx_pos).le)
            (Real.exp_pos _).le) (slitXDeriv_pos_of_nonneg hA hv.1 hv.2).le)
        (Eventually.of_forall (Ioo_subset_Ioo hv₀.le le_rfl))
    linarith [h1, hfx_eq, hf_le]
  -- Choose `α = max 1 (Bs / A_sc) * (8 / (π v₀²))`
  set M_B : ℝ := max 1 (Bs / A_sc)
  have hMB_ge1 : 1 ≤ M_B := le_max_left _ _
  have hMB_ge : Bs / A_sc ≤ M_B := le_max_right _ _
  set α : ℝ := M_B * (8 / (π * v₀ ^ 2))
  have hα_pos : 0 < α := by positivity
  set C0 : ℝ := Real.log (2 * √(1 + aOfBt xiStar)) / π
  have hA_le_xi : A ≤ aOfBt xiStar := by
    unfold A aOfBt
    have h1 : Real.sinh (π * bt) ≤ Real.sinh (π * xiStar) := Real.sinh_le_sinh.2 (by nlinarith)
    have h2 : 0 ≤ Real.sinh (π * bt) := Real.sinh_nonneg_iff.2 (by positivity)
    exact pow_le_pow_left₀ h2 h1 2
  have hC0_ge : Real.log (2 * √(1 + A)) / π ≤ C0 := by
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hπ.le
    have := Real.sqrt_le_sqrt (show 1 + A ≤ 1 + aOfBt xiStar by linarith); linarith
  set c_w : ℝ := min 1 ((xiStar / 2) ^ 2)
  have hcw_pos : 0 < c_w := lt_min zero_lt_one (by positivity)
  set c_const : ℝ := Real.log α + Real.log (max 1 cj⁻¹) + Real.log π + Real.log (max 1 v₀⁻¹) +
      9 * C0 - Real.log c_w
  -- Integrability of `(-log (1 - v)) * foldedSlitKernel ζ v` on `Ioo v₀ 1`
  have hlog1v_int01 : IntegrableOn (fun v : ℝ => -Real.log (1 - v)) (Ioo 0 1) := by
    obtain ⟨hint, _⟩ := integral_neg_log_Ioo zero_lt_one
    have hii : IntervalIntegrable (fun t : ℝ => -Real.log t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint
    have hcomp := hii.comp_sub_left (1 : ℝ)
    simp only [sub_self, sub_zero] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hcomp.symm
  have hlog1v_int : IntegrableOn (fun v : ℝ => (-Real.log (1 - v)) * foldedSlitKernel ζ v) (Ioo v₀ 1) := by
    have hmeas : AEStronglyMeasurable (fun v : ℝ => (-Real.log (1 - v)) * foldedSlitKernel ζ v)
        (volume.restrict (Ioo v₀ 1)) :=
      ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.mul
        (continuous_foldedSlitKernel hζ).measurable).aestronglyMeasurable
    refine ((hlog1v_int01.mono_set (Ioo_subset_Ioo hv₀.le le_rfl)).const_mul (8 * ζ.re / (π * v₀ ^ 2))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have h1v : 0 < 1 - v := by linarith [hv.2]
    have h1v1 : 1 - v < 1 := by linarith [hv.1]
    have hnn : 0 ≤ -Real.log (1 - v) := by linarith [Real.log_neg h1v h1v1]
    rw [Real.norm_of_nonneg (mul_nonneg hnn (foldedSlitKernel_nonneg hζ.le v))]
    have hk := (foldedSlitKernel_le_far hζ hv₀ hζv hv.1.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀.le hv.1.le 2) hπ.le))
    nlinarith [mul_le_mul_of_nonneg_left hk hnn]
  -- Pointwise domination on `Ioo v₀ 1` via `far_slit_log_pointwise`
  have hpt : ∀ᵐ v ∂(volume.restrict (Ioo v₀ 1)),
      Real.log (g_slit v) * foldedSlitKernel ζ v ≤
        c_const * foldedSlitKernel ζ v +
        (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * (f (slitX A v) * slitXDeriv A v) +
        (9 / (2 * π)) * ((-Real.log (1 - v)) * foldedSlitKernel ζ v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with v hv hne
    exact far_slit_log_pointwise hbt_lo hbt_hi hv₀ hζ hζv hcj hA_sc hα_pos hv hne
  have hdom12 : IntegrableOn (fun v => c_const * foldedSlitKernel ζ v +
      (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * (f (slitX A v) * slitXDeriv A v)) (Ioo v₀ 1) :=
    (hks_int.const_mul c_const).add (hfx_int.const_mul _)
  have hdom_int : IntegrableOn (fun v => c_const * foldedSlitKernel ζ v +
      (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * (f (slitX A v) * slitXDeriv A v) +
      (9 / (2 * π)) * ((-Real.log (1 - v)) * foldedSlitKernel ζ v)) (Ioo v₀ 1) :=
    hdom12.add (hlog1v_int.const_mul _)
  have hle_int := integral_mono_ae hg_int hdom_int hpt
  rw [integral_add hdom12 (hlog1v_int.const_mul _),
    integral_add (hks_int.const_mul c_const) (hfx_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hle_int
  -- Bound each of the three integrals
  have hmass_le : ∫ v in Ioo v₀ 1, foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v₀) := by
    obtain ⟨hinv_int, hinv_le⟩ := integral_one_div_sq_Ioo_le hv₀ hv₀1
    have h1 : ∫ v in Ioo v₀ 1, foldedSlitKernel ζ v ≤ ∫ v in Ioo v₀ 1, (8 * ζ.re / π) * (1 / v ^ 2) :=
      setIntegral_mono_on hks_int (hinv_int.const_mul _) measurableSet_Ioo fun v hv => by
        calc foldedSlitKernel ζ v ≤ 8 * ζ.re / (π * v ^ 2) := foldedSlitKernel_le_far hζ hv₀ hζv hv.1.le
          _ = (8 * ζ.re / π) * (1 / v ^ 2) := by ring
    rw [integral_const_mul] at h1
    calc _ ≤ (8 * ζ.re / π) * (1 / v₀) := h1.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
      _ = 8 * ζ.re / (π * v₀) := by ring
  have hc_const_nn : 0 ≤ c_const := by
    have h1 : 1 ≤ α := by
      have h8 : 1 ≤ 8 / (π * v₀ ^ 2) := by
        rw [one_le_div (by positivity)]
        have hpi4 : π < 4 := Real.pi_lt_four
        nlinarith [sq_nonneg v₀]
      dsimp only [α]; nlinarith
    have h2 : 0 ≤ Real.log α := Real.log_nonneg h1
    have h3 : 0 ≤ Real.log (max 1 cj⁻¹) := Real.log_nonneg (le_max_left _ _)
    have h4 : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have h5 : 0 ≤ Real.log (max 1 v₀⁻¹) := Real.log_nonneg (le_max_left _ _)
    have h6 : 0 ≤ C0 := div_nonneg (Real.log_nonneg (by
      have : 1 ≤ √(1 + aOfBt xiStar) := Real.one_le_sqrt.2 (by linarith [aOfBt_nonneg xiStar])
      linarith)) hπ.le
    have h7 : Real.log c_w ≤ 0 := Real.log_nonpos hcw_pos.le (min_le_left _ _)
    dsimp only [c_const]; linarith
  have h8pi : 8 / π ≤ 3 := by
    rw [div_le_iff₀ hπ]; linarith [Real.pi_gt_three]
  have hterm1 : c_const * (∫ v in Ioo v₀ 1, foldedSlitKernel ζ v) ≤ (ζ.re / v₀) * (3 * c_const) := by
    calc c_const * (∫ v in Ioo v₀ 1, foldedSlitKernel ζ v)
        ≤ c_const * (8 * ζ.re / (π * v₀)) := mul_le_mul_of_nonneg_left hmass_le hc_const_nn
      _ = (8 / π) * (ζ.re / v₀) * c_const := by ring
      _ ≤ 3 * (ζ.re / v₀) * c_const := by gcongr
      _ = (ζ.re / v₀) * (3 * c_const) := by ring
  have hterm2 : (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * (∫ v in Ioo v₀ 1, f (slitX A v) * slitXDeriv A v) ≤
      ζ.re / v₀ := by
    have h1 := mul_le_mul_of_nonneg_left hfx_le (by positivity : 0 ≤ 8 * ζ.re / (π * v₀ ^ 2 * A_sc * α))
    have h2 : (8 * ζ.re / (π * v₀ ^ 2 * A_sc * α)) * Bs = ζ.re * ((Bs / A_sc) / M_B) := by
      dsimp only [α]; field_simp [hπ.ne', hv₀.ne', hA_sc.ne', (show M_B ≠ 0 by linarith)]
    rw [h2] at h1
    have h3 : (Bs / A_sc) / M_B ≤ 1 := (div_le_one (by linarith only [hMB_ge1])).2 hMB_ge
    have h4 : ζ.re ≤ ζ.re / v₀ := (le_div_iff₀ hv₀).2 (by nlinarith only [hζ, hv₀1])
    have h5 : ζ.re * ((Bs / A_sc) / M_B) ≤ ζ.re := by nlinarith only [hζ, h3]
    exact h1.trans (h5.trans h4)
  -- Bound `∫_{v₀}^1 (-log (1 - v)) * K_slit(ζ, v) dv` via `integral_neg_log_one_sub_foldedSlitKernel_le`
  have hterm3 : (9 / (2 * π)) * (∫ v in Ioo v₀ 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v) ≤
      (ζ.re / v₀) * 20 := by
    have htot := integral_neg_log_one_sub_foldedSlitKernel_le hv₀ hv₀h hζ hζv hks_int hmass_le hlog1v_int01 hlog1v_int
    have hpi2 : 9 ≤ π ^ 2 := by nlinarith only [Real.pi_gt_three]
    have hcoeff : (9 / (2 * π)) * (40 / π) ≤ 20 := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      nlinarith only [hpi2]
    calc (9 / (2 * π)) * (∫ v in Ioo v₀ 1, (-Real.log (1 - v)) * foldedSlitKernel ζ v)
        ≤ (9 / (2 * π)) * (40 * ζ.re / (π * v₀)) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (ζ.re / v₀) * ((9 / (2 * π)) * (40 / π)) := by ring
      _ ≤ (ζ.re / v₀) * 20 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
  -- Expand `log α = log M_B + log(8/π) + 2 log(v₀⁻¹)` and assemble!
  have hlogα : Real.log α ≤ Real.log M_B + 2 + 2 * Real.log (max 1 v₀⁻¹) := by
    dsimp only [α]
    rw [Real.log_mul (by linarith only [hMB_ge1]) (by positivity), Real.log_div (by norm_num) (by positivity),
      Real.log_mul hπ.ne' (pow_ne_zero 2 hv₀.ne'), Real.log_pow]
    have h8pi_l : Real.log 8 - Real.log π ≤ 2 := by
      have h1 : Real.log 8 - Real.log π = Real.log (8 / π) := (Real.log_div (by norm_num) hπ.ne').symm
      rw [h1]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [h8pi])
    have hneg_v : -Real.log v₀ ≤ Real.log (max 1 v₀⁻¹) := by
      rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.2 hv₀) (le_max_right _ _)
    push_cast; linarith only [h8pi_l, hneg_v]
  have hlogpi_le : Real.log π ≤ 3 := by
    have := Real.log_le_sub_one_of_pos hπ; linarith only [this, Real.pi_lt_four]
  have hc_le : c_const ≤ Real.log M_B + Real.log (max 1 cj⁻¹) + 3 * Real.log (max 1 v₀⁻¹) +
      5 + 9 * C0 - Real.log c_w := by
    dsimp only [c_const]; linarith only [hlogα, hlogpi_le]
  have hfin : (ζ.re / v₀) * (3 * c_const) + ζ.re / v₀ + (ζ.re / v₀) * 20 ≤
      (ζ.re / v₀) * (3 * (Real.log M_B + Real.log (max 1 cj⁻¹) +
        3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0 - Real.log c_w))) := by
    have hpos : 0 ≤ ζ.re / v₀ := by positivity
    have h1 : 3 * c_const + 1 + 20 ≤ 3 * (Real.log M_B + Real.log (max 1 cj⁻¹) +
        3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0 - Real.log c_w)) := by linarith only [hc_le]
    have h2 := mul_le_mul_of_nonneg_left h1 hpos
    linarith only [h2]
  linarith only [hle_int, hterm1, hterm2, hterm3, hfin]

/-- Edge logarithmic integral bound on `Ioo 0 1` (`spinnotes:L7` lines 956–959). -/
private lemma edge_log_bound {bt a cj A_sc Be : ℝ} {ζ : ℂ}
    (hbt_hi : bt ≤ xiStar) (hbt_pos : 0 < bt)
    (hζ : 0 < ζ.re) (hζh : ‖ζ‖ ≤ 1 / 2) (hcj : 0 < cj) (hA_sc : 0 < A_sc) (_hBe : 0 < Be)
    {E : ℝ → ℝ} (hE_meas : Measurable E) (hKE : 0 ≤ KE)
    (hE_lin : ∀ u : ℝ, 0 < u → |E (edgeS bt u)| ≤ KE * (1 + |u|))
    {h_edge : ℝ → ℂ}
    (hInt_log : IntegrableOn (fun s : ℝ => Real.log (1 / (cj * √(1 + s ^ 2)) *
        ‖h_edge (edgeU (aOfBt bt) s)‖) * foldedEdgeKernel ζ s) (Ioo 0 1))
    (hae_ne : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), h_edge (edgeU (aOfBt bt) s) ≠ 0)
    (hedge_le : ∀ u : ℝ, 0 < u → ‖h_edge u‖ ≤ Be * (1 + u) ^ 3 * Real.exp (a * E (edgeS bt u))) :
    let A := aOfBt bt
    let g_edge : ℝ → ℝ := fun s =>
      1 / (cj * √(1 + s ^ 2)) * ‖h_edge (edgeU A s)‖ * Real.exp (-a * E s) / A_sc
    IntegrableOn (fun s => Real.log (g_edge s) * foldedEdgeKernel ζ s) (Ioo 0 1) ∧
    ∫ s in Ioo (0 : ℝ) 1, Real.log (g_edge s) * foldedEdgeKernel ζ s ≤
      ζ.re * (3 * (Real.log (max 1 (Be / A_sc)) + Real.log (max 1 cj⁻¹) +
        3 * (Real.log (2 * √(1 + aOfBt xiStar)) / π + 1))) := by
  intro A g_edge
  have hπ := Real.pi_pos
  have hA : 0 ≤ A := aOfBt_nonneg bt
  have hke_int : IntegrableOn (foldedEdgeKernel ζ) (Ioo 0 1) := by
    have hmeas : AEStronglyMeasurable (foldedEdgeKernel ζ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (continuousOn_foldedEdgeKernel hζ).aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := 8 * ζ.re / π) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (foldedEdgeKernel_nonneg hζ.le s)]
    exact foldedEdgeKernel_le_small hζ hζh hs.1 hs.2
  have hE_int : IntegrableOn (fun s => (-a * E s - Real.log A_sc) * foldedEdgeKernel ζ s) (Ioo 0 1) := by
    have h1 := integrableOn_of_linear_growth_edge (bt := bt) (KE := KE) (Z := 1 / 2)
      hbt_pos.le hKE hζ hζh (hE_meas.comp (measurable_edgeS bt)) hE_lin
    have h2 : IntegrableOn (fun s => (-a * E s) * foldedEdgeKernel ζ s) (Ioo 0 1) := by
      have h3 : IntegrableOn (fun s => (-a) * (E (edgeS bt (edgeU A s)) * foldedEdgeKernel ζ s)) (Ioo 0 1) :=
        h1.const_mul (-a)
      exact h3.congr_fun (fun s hs => by dsimp only [A]; rw [edgeS_edgeU hbt_pos hs]; ring) measurableSet_Ioo
    have heq : (fun s => (-a * E s - Real.log A_sc) * foldedEdgeKernel ζ s) =
        fun s => (-a * E s) * foldedEdgeKernel ζ s - (Real.log A_sc) * foldedEdgeKernel ζ s := by ext s; ring
    rw [heq]; exact h2.sub (hke_int.const_mul _)
  have hg_int : IntegrableOn (fun s => Real.log (g_edge s) * foldedEdgeKernel ζ s) (Ioo 0 1) := by
    refine (hInt_log.add hE_int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with s hs hne
    have hφ_pos : 0 < 1 / (cj * √(1 + s ^ 2)) := by positivity
    have hhn_pos : 0 < ‖h_edge (edgeU A s)‖ := norm_pos_iff.2 hne
    change Real.log (1 / (cj * √(1 + s ^ 2)) * ‖h_edge (edgeU A s)‖) * foldedEdgeKernel ζ s +
      (-a * E s - Real.log A_sc) * foldedEdgeKernel ζ s =
      Real.log (g_edge s) * foldedEdgeKernel ζ s
    dsimp only [g_edge]
    rw [Real.log_div (by positivity) hA_sc.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  refine ⟨hg_int, ?_⟩
  set C0 : ℝ := Real.log (2 * √(1 + aOfBt xiStar)) / π
  have hA_le_xi : A ≤ aOfBt xiStar := by
    unfold A aOfBt
    have h1 : Real.sinh (π * bt) ≤ Real.sinh (π * xiStar) := Real.sinh_le_sinh.2 (by nlinarith)
    have h2 : 0 ≤ Real.sinh (π * bt) := Real.sinh_nonneg_iff.2 (by positivity)
    exact pow_le_pow_left₀ h2 h1 2
  have hC0_ge : Real.log (2 * √(1 + A)) / π ≤ C0 := by
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hπ.le
    have := Real.sqrt_le_sqrt (show 1 + A ≤ 1 + aOfBt xiStar by linarith); linarith
  have hlog1s_int : IntegrableOn (fun s : ℝ => -Real.log (1 - s)) (Ioo 0 1) := by
    obtain ⟨hint, _⟩ := integral_neg_log_Ioo zero_lt_one
    have hii : IntervalIntegrable (fun t : ℝ => -Real.log t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint
    have hcomp := hii.comp_sub_left (1 : ℝ)
    simp only [sub_self, sub_zero] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hcomp.symm
  have hlog1s_eq : ∫ s in Ioo (0 : ℝ) 1, (-Real.log (1 - s)) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub_ii := intervalIntegral.integral_comp_sub_left (fun t => -Real.log t) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hsub_ii
    rw [hsub_ii, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      (integral_neg_log_Ioo zero_lt_one).2, Real.log_one]; norm_num
  set c_e : ℝ := Real.log (max 1 (Be / A_sc)) + Real.log (max 1 cj⁻¹) + 3 * C0
  have hce_nn : 0 ≤ c_e := by
    have h1 : 0 ≤ Real.log (max 1 (Be / A_sc)) := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ Real.log (max 1 cj⁻¹) := Real.log_nonneg (le_max_left _ _)
    have h3 : 0 ≤ C0 := div_nonneg (Real.log_nonneg (by
      have : 1 ≤ √(1 + aOfBt xiStar) := Real.one_le_sqrt.2 (by linarith [aOfBt_nonneg xiStar])
      linarith)) hπ.le
    dsimp only [c_e]; linarith
  have hpt : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Real.log (g_edge s) * foldedEdgeKernel ζ s ≤
        (c_e + (3 / (2 * π)) * (-Real.log (1 - s))) * (8 * ζ.re / π) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with s hs hne
    have hu_pos : 0 < edgeU A s := edgeU_pos_of_nonneg hA hs.1 hs.2
    have h1 := hedge_le (edgeU A s) hu_pos
    rw [edgeS_edgeU hbt_pos hs] at h1
    have hφ_le : 1 / (cj * √(1 + s ^ 2)) ≤ cj⁻¹ := by
      have hsq : 1 ≤ √(1 + s ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg s])
      rw [← one_div, div_le_div_iff₀ (by positivity) hcj]; nlinarith
    have hg_le : g_edge s ≤ max 1 cj⁻¹ * max 1 (Be / A_sc) * (1 + edgeU A s) ^ 3 := by
      dsimp only [g_edge]
      have hprod : ‖h_edge (edgeU A s)‖ * Real.exp (-a * E s) ≤ Be * (1 + edgeU A s) ^ 3 := by
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-a * E s)).le
        have hcan : Real.exp (a * E s) * Real.exp (-a * E s) = 1 := by
          rw [← Real.exp_add, show a * E s + -a * E s = 0 by ring, Real.exp_zero]
        linarith [show Be * (1 + edgeU A s) ^ 3 * Real.exp (a * E s) * Real.exp (-a * E s) =
          Be * (1 + edgeU A s) ^ 3 by rw [mul_assoc, hcan, mul_one]]
      have hφ_le' : 1 / (cj * √(1 + s ^ 2)) ≤ max 1 cj⁻¹ := hφ_le.trans (le_max_right _ _)
      have hBA_le : Be / A_sc ≤ max 1 (Be / A_sc) := le_max_right _ _
      calc 1 / (cj * √(1 + s ^ 2)) * ‖h_edge (edgeU A s)‖ * Real.exp (-a * E s) / A_sc
          = 1 / (cj * √(1 + s ^ 2)) * (‖h_edge (edgeU A s)‖ * Real.exp (-a * E s)) / A_sc := by ring
        _ ≤ max 1 cj⁻¹ * (Be * (1 + edgeU A s) ^ 3) / A_sc := by
            gcongr
        _ = max 1 cj⁻¹ * (Be / A_sc) * (1 + edgeU A s) ^ 3 := by ring
        _ ≤ max 1 cj⁻¹ * max 1 (Be / A_sc) * (1 + edgeU A s) ^ 3 := by
            have h1c : 0 ≤ max 1 cj⁻¹ := le_trans zero_le_one (le_max_left _ _)
            gcongr
    have hg_pos : 0 < g_edge s := by
      dsimp only [g_edge]; have := norm_pos_iff.2 hne; positivity
    have hlog_g : Real.log (g_edge s) ≤ c_e + (3 / (2 * π)) * (-Real.log (1 - s)) := by
      have h2 := Real.log_le_log hg_pos hg_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow] at h2
      have hlog_u : Real.log (1 + edgeU A s) ≤ C0 + (-Real.log (1 - s)) / (2 * π) := by
        have hlu : Real.log (1 + edgeU A s) ≤ edgeU A s := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + edgeU A s); linarith
        exact hlu.trans ((edgeU_le_log_of_nonneg hA hs.1 hs.2).trans (by linarith [hC0_ge]))
      have hlog_u' : 3 * Real.log (1 + edgeU A s) ≤ 3 * C0 + (3 / (2 * π)) * (-Real.log (1 - s)) := by
        have hm := mul_le_mul_of_nonneg_left hlog_u (by norm_num : (0 : ℝ) ≤ 3)
        have heq : 3 * (C0 + (-Real.log (1 - s)) / (2 * π)) = 3 * C0 + (3 / (2 * π)) * (-Real.log (1 - s)) := by ring
        linarith
      push_cast at h2; dsimp only [c_e]; linarith
    have h1s_nn : 0 ≤ -Real.log (1 - s) := by
      linarith [Real.log_neg (show 0 < 1 - s by linarith [hs.2]) (show 1 - s < 1 by linarith [hs.1])]
    have hrhs_nn : 0 ≤ c_e + (3 / (2 * π)) * (-Real.log (1 - s)) := by positivity
    calc Real.log (g_edge s) * foldedEdgeKernel ζ s
        ≤ (c_e + (3 / (2 * π)) * (-Real.log (1 - s))) * foldedEdgeKernel ζ s :=
          mul_le_mul_of_nonneg_right hlog_g (foldedEdgeKernel_nonneg hζ.le s)
      _ ≤ (c_e + (3 / (2 * π)) * (-Real.log (1 - s))) * (8 * ζ.re / π) :=
          mul_le_mul_of_nonneg_left (foldedEdgeKernel_le_small hζ hζh hs.1 hs.2) hrhs_nn
  have hdom_int : IntegrableOn (fun s => (c_e + (3 / (2 * π)) * (-Real.log (1 - s))) * (8 * ζ.re / π))
      (Ioo 0 1) :=
    ((integrableOn_const (by simp)).add (hlog1s_int.const_mul _)).mul_const _
  have hle := integral_mono_ae hg_int hdom_int hpt
  rw [integral_mul_const, integral_add (integrableOn_const (by simp)) (hlog1s_int.const_mul _),
    integral_const_mul, setIntegral_const, Measure.real_def, Real.volume_Ioo, hlog1s_eq] at hle
  simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul, mul_one] at hle
  have h8pi : 8 / π ≤ 3 := by rw [div_le_iff₀ hπ]; linarith [Real.pi_gt_three]
  have h32pi : 3 / (2 * π) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
  calc ∫ s in Ioo (0 : ℝ) 1, Real.log (g_edge s) * foldedEdgeKernel ζ s
      ≤ (c_e + 3 / (2 * π)) * (8 * ζ.re / π) := hle
    _ = ζ.re * ((8 / π) * (c_e + 3 / (2 * π))) := by ring
    _ ≤ ζ.re * (3 * (c_e + 3)) := by gcongr
    _ = ζ.re * (3 * (Real.log (max 1 (Be / A_sc)) + Real.log (max 1 cj⁻¹) + 3 * (C0 + 1))) := by
        dsimp only [c_e]; ring

private lemma integrableOn_singleton_real (f : ℝ → ℝ) (c : ℝ) :
    IntegrableOn f {c} volume := by
  rw [IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
  exact integrable_zero_measure

private lemma integrableOn_Ioo_comp_neg {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : IntegrableOn f (Ioo 0 L)) :
    IntegrableOn (fun t : ℝ => f (-t)) (Ioo (-L) 0) := by
  have hii : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 hf
  have h1 := hii.comp_sub_left (0 : ℝ)
  simp only [zero_sub, sub_zero] at h1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 h1.symm

private lemma integrableOn_Ioo_neg_comp_neg {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : IntegrableOn f (Ioo (-L) 0)) :
    IntegrableOn (fun t : ℝ => f (-t)) (Ioo 0 L) := by
  have hii : IntervalIntegrable f volume (-L) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 hf
  have h1 := hii.comp_sub_left (0 : ℝ)
  simp only [zero_sub, sub_zero, neg_neg] at h1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).1 h1.symm

/-- Near-slit integrability helper for `spinZ_L7_eqL41`: extracts the base slit integrability
on `Ioo 0 v₀`, the pulled-back integrability on `Ioo 0 Lsqrt`, and the Poisson-weighted
integrability on `Ioo (-Lsqrt) Lsqrt` in a lean context. -/
private lemma eqL41_near_slit_integrable
    {a Δ Lsqrt v₀ Cw KS ρv : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {S : ℝ → ℝ} {z : ℂ}
    (ha_pos : 0 < a) (hΔ_eq : Δ = (j : ℝ) / (2 * a)) (hΔ0 : 0 ≤ Δ) (hΔx : Δ ≤ xiStar ^ 2 / 2)
    (hsqrtL_pos : 0 < Lsqrt) (hLn_eq : Lsqrt ^ 2 = airyLn a)
    (_hv₀_pos : 0 < v₀) (hv₀_le_half : v₀ ≤ 1 / 2) (hv₀_lt1 : v₀ < 1)
    (hCw : 0 < Cw) (hCw_half : Cw * a ^ (-(1 / 2 : ℝ)) ≤ 1 / 8)
    (haLsqrt_ρv : a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2 ≤ ρv)
    (hKS : 0 < KS) (hS_meas : Measurable S)
    (hS_lin : ∀ x : ℝ, btOf kappaStar Δ < x → |S (slitV (btOf kappaStar Δ) x)| ≤ KS * (1 + |x|))
    (hzim : 0 < z.im)
    (hV_cont : ContinuousOn (unfoldedVMap a Δ) (Icc 0 Lsqrt))
    (hV_mono : StrictMonoOn (unfoldedVMap a Δ) (Icc 0 Lsqrt))
    (hV_img : unfoldedVMap a Δ '' Ioo 0 Lsqrt = Ioo 0 v₀)
    (hderiv_within : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      HasDerivWithinAt (unfoldedVMap a Δ) (deriv (unfoldedVMap a Δ) t) (Ioo 0 Lsqrt) t)
    (hderiv_pos_on : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      (3 / 4) * airyCj a Δ ≤ deriv (unfoldedVMap a Δ) t ∧
      deriv (unfoldedVMap a Δ) t ≤ (1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ)
    (hV_facts : ∀ {t : ℝ}, 0 < t → a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv →
      let bt := btOf kappaStar Δ
      let x := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
      0 < unfoldedVMap a Δ t ∧
      unfoldedVMap a Δ t = slitV bt x ∧
      |unfoldedVMap a Δ t / (airyCj a Δ * t) - 1| ≤ Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2)
    (hf_int_v : IntegrableOn (fun v : ℝ =>
      ‖slitRow (btOf kappaStar Δ) a Φ N μ j k (slitX (aOfBt (btOf kappaStar Δ)) v)‖ *
        slitWeight 8 (slitX (aOfBt (btOf kappaStar Δ)) v) *
        Real.exp (a * (12 * spinL Δ (slitX (aOfBt (btOf kappaStar Δ)) v) -
          S (slitV (btOf kappaStar Δ) (slitX (aOfBt (btOf kappaStar Δ)) v)))) *
        slitXDeriv (aOfBt (btOf kappaStar Δ)) v) (Ioo 0 1)) :
    let bt := btOf kappaStar Δ
    let A_base := aOfBt bt
    IntegrableOn (fun v : ℝ =>
      v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
        Real.exp (12 * a * spinL Δ (slitX A_base v))) (Ioo 0 v₀) ∧
    IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo 0 Lsqrt) ∧
    IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-Lsqrt) 0) ∧
    IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-Lsqrt) Lsqrt) := by
  intro bt A_base
  have hπ := Real.pi_pos; have hξ := xiStar_pos
  have hbt_bds := btOf_kappaStar_bounds hΔ0 hΔx
  have hbt_pos : 0 < bt := by linarith only [hbt_bds.1, hξ]
  have hcj_pos : 0 < airyCj a Δ := airyCj_pos ha_pos hΔ0 hΔx
  have haL_eq : a ^ (-(2 / 3 : ℝ)) * airyLn a = a ^ (-(1 / 2 : ℝ)) := by
    unfold airyLn; rw [← Real.rpow_add ha_pos]; norm_num
  have hnear_base_int : IntegrableOn (fun v : ℝ =>
      v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
        Real.exp (12 * a * spinL Δ (slitX A_base v))) (Ioo 0 v₀) := by
    set Xmax : ℝ := slitX (aOfBt xiStar) (1 / 2)
    have hXmax_pos : 0 < Xmax := lt_of_lt_of_le (by positivity)
      (slitX_ge_div_two_pi (aOfBt_nonneg xiStar) (by norm_num) (by norm_num))
    set Cdom : ℝ := (π * (1 + Xmax) ^ (9 : ℝ) / min 1 ((xiStar / 2) ^ 2)) *
        Real.exp (a * KS * (1 + Xmax))
    have hmeas : AEStronglyMeasurable (fun v : ℝ =>
        v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
          Real.exp (12 * a * spinL Δ (slitX A_base v))) (volume.restrict (Ioo 0 v₀)) := by
      have hm1 := (hf_int_v.mono_set (Ioo_subset_Ioo le_rfl hv₀_lt1.le)).aestronglyMeasurable
      have hfactor : AEStronglyMeasurable (fun v : ℝ =>
          v / (slitWeight 8 (slitX A_base v) * slitXDeriv A_base v) * Real.exp (a * S v))
          (volume.restrict (Ioo 0 v₀)) := by
        have hm_x : Measurable (slitX A_base) := by
          unfold slitX
          exact (Real.continuous_arsinh.measurable.comp
            (Real.continuous_sqrt.measurable.comp
              ((measurable_const.add (measurable_id.pow_const 2)).div
                (measurable_const.sub (measurable_id.pow_const 2))))).div_const π
        have hm_w : Measurable (fun v => slitWeight 8 (slitX A_base v)) := by
          unfold slitWeight; exact (measurable_const.min (hm_x.pow_const 2)).div
            ((measurable_const.add hm_x).pow_const _)
        have hm_d : Measurable (slitXDeriv A_base) := by unfold slitXDeriv; fun_prop
        exact ((measurable_id.div (hm_w.mul hm_d)).mul
          (Real.measurable_exp.comp (measurable_const.mul hS_meas))).aestronglyMeasurable
      refine (hm1.mul hfactor).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hv1 : v < 1 := lt_trans hv.2 hv₀_lt1
      have hx_pos : 0 < slitX A_base v := lt_of_lt_of_le (div_pos hv.1 (by positivity))
        (slitX_ge_div_two_pi (aOfBt_nonneg bt) hv.1.le hv1)
      have hw_ne : slitWeight 8 (slitX A_base v) ≠ 0 := (slitWeight_pos hx_pos).ne'
      have hd_ne : slitXDeriv A_base v ≠ 0 := (slitXDeriv_pos_of_nonneg (aOfBt_nonneg bt) hv.1 hv1).ne'
      have hexp : Real.exp (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
          Real.exp (a * S v) = Real.exp (12 * a * spinL Δ (slitX A_base v)) := by
        rw [slitV_slitX hbt_pos ⟨hv.1, hv1⟩, ← Real.exp_add]; congr 1; ring
      show ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ * slitWeight 8 (slitX A_base v) *
              Real.exp (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
              slitXDeriv A_base v *
            (v / (slitWeight 8 (slitX A_base v) * slitXDeriv A_base v) * Real.exp (a * S v)) =
          v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
            Real.exp (12 * a * spinL Δ (slitX A_base v))
      calc ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ * slitWeight 8 (slitX A_base v) *
              Real.exp (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
              slitXDeriv A_base v *
            (v / (slitWeight 8 (slitX A_base v) * slitXDeriv A_base v) * Real.exp (a * S v))
          = v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
              (Real.exp (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
                Real.exp (a * S v)) *
              ((slitWeight 8 (slitX A_base v) * slitXDeriv A_base v) /
                (slitWeight 8 (slitX A_base v) * slitXDeriv A_base v)) := by ring
        _ = v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
              Real.exp (12 * a * spinL Δ (slitX A_base v)) := by
            rw [hexp, div_self (mul_ne_zero hw_ne hd_ne), mul_one]
    refine ((hf_int_v.mono_set (Ioo_subset_Ioo le_rfl hv₀_lt1.le)).const_mul Cdom).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv1 : v < 1 := lt_trans hv.2 hv₀_lt1
    have hvh : v ≤ 1 / 2 := hv.2.le.trans hv₀_le_half
    have hx_gt : bt < slitX A_base v := by
      have h1 := slitX_image_Ioo_of_nonneg hbt_pos.le
      have h2 : slitX A_base v ∈ slitX A_base '' Ioo 0 1 := ⟨v, ⟨hv.1, hv1⟩, rfl⟩
      rw [h1] at h2; exact h2
    have hx_pos : 0 < slitX A_base v := lt_trans hbt_pos hx_gt
    have hx_le : slitX A_base v ≤ Xmax := by
      have hA_le : A_base ≤ aOfBt xiStar := by
        unfold A_base aOfBt
        exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by positivity))
          (Real.sinh_le_sinh.2 (by nlinarith only [hbt_bds.2, hπ])) 2
      have h1 : slitX A_base v ≤ slitX (aOfBt xiStar) v := slitX_mono_A hv.1.le hv1 hA_le
      have h2 : slitX (aOfBt xiStar) v ≤ slitX (aOfBt xiStar) (1 / 2) := by
        rcases hvh.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (strictMonoOn_slitX_of_nonneg (aOfBt_nonneg xiStar) ⟨hv.1, hv1⟩ ⟨by norm_num, by norm_num⟩ hlt).le
      exact h1.trans h2
    have hS_bd : S v ≤ KS * (1 + Xmax) := by
      have h1 := hS_lin (slitX A_base v) hx_gt
      rw [slitV_slitX hbt_pos ⟨hv.1, hv1⟩, abs_of_pos hx_pos] at h1
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hx_le]) hKS.le))
    have hw_ge : min 1 ((xiStar / 2) ^ 2) / (1 + Xmax) ^ (9 : ℝ) ≤ slitWeight 8 (slitX A_base v) := by
      unfold slitWeight
      have hnum : min 1 ((xiStar / 2) ^ 2) ≤ min 1 (slitX A_base v ^ 2) :=
        le_min (min_le_left _ _) ((min_le_right _ _).trans
          (pow_le_pow_left₀ (by positivity) (by linarith only [hbt_bds.1, hx_gt]) 2))
      have hden : (1 + slitX A_base v) ^ (1 + 8 : ℝ) ≤ (1 + Xmax) ^ (9 : ℝ) := by
        rw [show (1 + 8 : ℝ) = 9 by norm_num]
        exact Real.rpow_le_rpow (by positivity) (by linarith only [hx_le]) (by norm_num)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hxd_ge : v / π ≤ slitXDeriv A_base v := slitXDeriv_ge_of_nonneg (aOfBt_nonneg bt) hv.1 hv1
    have hv_pos : 0 < v := hv.1
    have hw_pos : 0 < slitWeight 8 (slitX A_base v) := slitWeight_pos hx_pos
    have hxd_pos : 0 < slitXDeriv A_base v := slitXDeriv_pos_of_nonneg (aOfBt_nonneg bt) hv.1 hv1
    have hc_pos : 0 < min 1 ((xiStar / 2) ^ 2) := lt_min zero_lt_one (by positivity)
    have hnn_lhs : 0 ≤ v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
        Real.exp (12 * a * spinL Δ (slitX A_base v)) := by positivity
    rw [Real.norm_of_nonneg hnn_lhs]
    have hexp_fac : Real.exp (12 * a * spinL Δ (slitX A_base v)) ≤
        Real.exp (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
          Real.exp (a * KS * (1 + Xmax)) := by
      rw [slitV_slitX hbt_pos ⟨hv.1, hv1⟩, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hS_bd ha_pos.le
      linarith only [h1]
    have hprod_ge : v ≤ (π * (1 + Xmax) ^ (9 : ℝ) / min 1 ((xiStar / 2) ^ 2)) *
        (slitWeight 8 (slitX A_base v) * slitXDeriv A_base v) := by
      have h1 : (min 1 ((xiStar / 2) ^ 2) / (1 + Xmax) ^ (9 : ℝ)) * (v / π) ≤
          slitWeight 8 (slitX A_base v) * slitXDeriv A_base v :=
        mul_le_mul hw_ge hxd_ge (by positivity) hw_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ π * (1 + Xmax) ^ (9 : ℝ) / min 1 ((xiStar / 2) ^ 2) by positivity)
      have hcancel : (π * (1 + Xmax) ^ (9 : ℝ) / min 1 ((xiStar / 2) ^ 2)) *
          ((min 1 ((xiStar / 2) ^ 2) / (1 + Xmax) ^ (9 : ℝ)) * (v / π)) = v := by
        field_simp [hπ.ne', hc_pos.ne', (show (1 + Xmax) ^ (9 : ℝ) ≠ 0 by positivity)]
      linarith only [h2, hcancel]
    have hcoeff_nn : 0 ≤ π * (1 + Xmax) ^ (9 : ℝ) / min 1 ((xiStar / 2) ^ 2) *
        (slitWeight 8 (slitX A_base v) * slitXDeriv A_base v) *
        ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ := by positivity
    calc v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ * Real.exp (12 * a * spinL Δ (slitX A_base v))
        ≤ ((π * (1 + Xmax) ^ (9 : ℝ) / min 1 ((xiStar / 2) ^ 2)) *
            (slitWeight 8 (slitX A_base v) * slitXDeriv A_base v)) *
          ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
          (Real.exp (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
            Real.exp (a * KS * (1 + Xmax))) := by
          gcongr
      _ = Cdom * (‖slitRow bt a Φ N μ j k (slitX A_base v)‖ * slitWeight 8 (slitX A_base v) *
            Real.exp (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
            slitXDeriv A_base v) := by dsimp only [Cdom]; ring
  have hcov_base := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hderiv_within (hV_mono.injOn.mono Ioo_subset_Icc_self)
    (fun v : ℝ => v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
      Real.exp (12 * a * spinL Δ (slitX A_base v)))).1 (by rwa [hV_img])
  have hRHS_pos_int : IntegrableOn (fun t : ℝ => t * ‖airyFHatSlit a Φ N μ j k t‖) (Ioo 0 Lsqrt) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => t * ‖airyFHatSlit a Φ N μ j k t‖)
        (volume.restrict (Ioo 0 Lsqrt)) := by
      have hm_slit : AEStronglyMeasurable (fun t : ℝ =>
          |deriv (unfoldedVMap a Δ) t| * (unfoldedVMap a Δ t *
            ‖slitRow bt a Φ N μ j k (slitX A_base (unfoldedVMap a Δ t))‖ *
            Real.exp (12 * a * spinL Δ (slitX A_base (unfoldedVMap a Δ t)))))
          (volume.restrict (Ioo 0 Lsqrt)) := by
        simpa [smul_eq_mul] using hcov_base.aestronglyMeasurable
      have hm_fac : AEStronglyMeasurable (fun t : ℝ =>
          q0⁻¹ ^ k * airyPrefactor a * t * (|deriv (unfoldedVMap a Δ) t| * unfoldedVMap a Δ t)⁻¹)
          (volume.restrict (Ioo 0 Lsqrt)) := by
        have hm_v : AEStronglyMeasurable (unfoldedVMap a Δ) (volume.restrict (Ioo 0 Lsqrt)) :=
          (hV_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
        have hm_dv : AEStronglyMeasurable (fun t => |deriv (unfoldedVMap a Δ) t|)
            (volume.restrict (Ioo 0 Lsqrt)) :=
          (measurable_deriv (unfoldedVMap a Δ)).abs.aestronglyMeasurable
        exact ((measurable_const.mul measurable_id).aestronglyMeasurable).mul
          ((measurable_inv.comp_aemeasurable (hm_dv.mul hm_v).aemeasurable).aestronglyMeasurable)
      refine (hm_slit.mul hm_fac).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htr : a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) (by positivity)).trans haLsqrt_ρv
      obtain ⟨hvt_pos, hvt_slit, _⟩ := hV_facts ht.1 htr
      have hd_pos : 0 < deriv (unfoldedVMap a Δ) t := lt_of_lt_of_le (by positivity) (hderiv_pos_on t ht).1
      set xt : ℝ := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
      have hxt_gt : bt < xt := by
        rw [← Real.sqrt_sq hbt_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg bt)
          (by nlinarith only [div_pos (airyScale_pos ha_pos) (by positivity : (0 : ℝ) < 4 * a), sq_pos_of_pos ht.1])
      have hslit_eq : slitX A_base (unfoldedVMap a Δ t) = xt := by
        rw [hvt_slit]; exact slitX_slitV hbt_pos hxt_gt
      have hnorm_t : ‖airyFHatSlit a Φ N μ j k t‖ =
          q0⁻¹ ^ k * airyPrefactor a * Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖ := by
        rw [norm_airyFHatSlit ha_pos, ← hΔ_eq]
      change (|deriv (unfoldedVMap a Δ) t| *
            (unfoldedVMap a Δ t * ‖slitRow bt a Φ N μ j k (slitX A_base (unfoldedVMap a Δ t))‖ *
              Real.exp (12 * a * spinL Δ (slitX A_base (unfoldedVMap a Δ t))))) *
          (q0⁻¹ ^ k * airyPrefactor a * t * (|deriv (unfoldedVMap a Δ) t| * unfoldedVMap a Δ t)⁻¹) =
        t * ‖airyFHatSlit a Φ N μ j k t‖
      rw [hslit_eq, abs_of_pos hd_pos, hnorm_t]
      have hden_ne : deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t ≠ 0 := mul_ne_zero hd_pos.ne' hvt_pos.ne'
      set X1 : ℝ := ‖slitRow bt a Φ N μ j k xt‖ * Real.exp (12 * a * spinL Δ xt)
      set Y1 : ℝ := q0⁻¹ ^ k * airyPrefactor a * t
      have hcan : (deriv (unfoldedVMap a Δ) t * (unfoldedVMap a Δ t * X1)) *
          (Y1 * (deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t)⁻¹) = X1 * Y1 := by
        calc (deriv (unfoldedVMap a Δ) t * (unfoldedVMap a Δ t * X1)) *
              (Y1 * (deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t)⁻¹)
            = ((deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t) *
                (deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t)⁻¹) * (X1 * Y1) := by ring
          _ = X1 * Y1 := by rw [mul_inv_cancel₀ hden_ne, one_mul]
      calc (deriv (unfoldedVMap a Δ) t * (unfoldedVMap a Δ t *
              ‖slitRow bt a Φ N μ j k xt‖ * Real.exp (12 * a * spinL Δ xt))) *
            (q0⁻¹ ^ k * airyPrefactor a * t * (deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t)⁻¹)
          = (deriv (unfoldedVMap a Δ) t * (unfoldedVMap a Δ t * X1)) *
              (Y1 * (deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t)⁻¹) := by dsimp only [X1, Y1]; ring
        _ = X1 * Y1 := hcan
        _ = t * (q0⁻¹ ^ k * airyPrefactor a * Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖) := by
            dsimp only [X1, Y1]; ring
    set Cscale : ℝ := q0⁻¹ ^ k * airyPrefactor a / ((3 / 4) * airyCj a Δ * ((3 / 4) * airyCj a Δ))
    refine (hcov_base.const_mul Cscale).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htr : a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) (by positivity)).trans haLsqrt_ρv
    obtain ⟨hvt_pos, hvt_slit, hvt_rat⟩ := hV_facts ht.1 htr
    have hd_ge := (hderiv_pos_on t ht).1
    have hvt_ge : (3 / 4) * airyCj a Δ * t ≤ unfoldedVMap a Δ t := by
      have h1 := (abs_le.1 hvt_rat).1
      have hcw_t : Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ 1 / 8 := by
        calc Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2
            ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2) := by
              have hsq : t ^ 2 ≤ Lsqrt ^ 2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
              calc Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 = Cw * (a ^ (-(2 / 3 : ℝ)) * t ^ 2) := by ring
                _ ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hCw.le
          _ = Cw * a ^ (-(1 / 2 : ℝ)) := by rw [hLn_eq, haL_eq]
          _ ≤ 1 / 8 := hCw_half
      have hlo : 3 / 4 ≤ unfoldedVMap a Δ t / (airyCj a Δ * t) := by linarith only [h1, hcw_t]
      have := (le_div_iff₀ (mul_pos hcj_pos ht.1)).1 hlo
      linarith only [this]
    set xt : ℝ := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
    have hxt_gt : bt < xt := by
      rw [← Real.sqrt_sq hbt_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg bt)
        (by nlinarith only [div_pos (airyScale_pos ha_pos) (by positivity : (0 : ℝ) < 4 * a), sq_pos_of_pos ht.1])
    have hslit_eq : slitX A_base (unfoldedVMap a Δ t) = xt := by
      rw [hvt_slit]; exact slitX_slitV hbt_pos hxt_gt
    have hnorm_t : ‖airyFHatSlit a Φ N μ j k t‖ =
        q0⁻¹ ^ k * airyPrefactor a * Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖ := by
      rw [norm_airyFHatSlit ha_pos, ← hΔ_eq]
    rw [Real.norm_of_nonneg (mul_nonneg ht.1.le (norm_nonneg _)), hnorm_t,
      smul_eq_mul, hslit_eq, abs_of_pos (lt_of_lt_of_le (by positivity) hd_ge)]
    have hprod_ge : (3 / 4) * airyCj a Δ * ((3 / 4) * airyCj a Δ) * t ≤
        deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t := by
      have ht0 : 0 < t := ht.1
      have h1 := mul_le_mul hd_ge hvt_ge (by positivity) (lt_of_lt_of_le (by positivity) hd_ge).le
      linarith only [h1]
    have hq0p := q0_pos
    have hpre_nn : 0 ≤ q0⁻¹ ^ k * airyPrefactor a := mul_nonneg (by positivity) (airyPrefactor_pos ha_pos).le
    have hrest_nn : 0 ≤ Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖ := by positivity
    have hCscale_eq : Cscale * ((3 / 4) * airyCj a Δ * ((3 / 4) * airyCj a Δ) * t) =
        t * (q0⁻¹ ^ k * airyPrefactor a) := by
      dsimp only [Cscale]; field_simp [hcj_pos.ne']
    calc t * (q0⁻¹ ^ k * airyPrefactor a * Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖)
        = (t * (q0⁻¹ ^ k * airyPrefactor a)) * (Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖) := by ring
      _ = Cscale * ((3 / 4) * airyCj a Δ * ((3 / 4) * airyCj a Δ) * t) *
            (Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖) := by rw [← hCscale_eq]
      _ ≤ Cscale * (deriv (unfoldedVMap a Δ) t * unfoldedVMap a Δ t) *
            (Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖) := by
          have hC_nn : 0 ≤ Cscale := by dsimp only [Cscale]; positivity
          gcongr
      _ = Cscale * (deriv (unfoldedVMap a Δ) t *
            (unfoldedVMap a Δ t * ‖slitRow bt a Φ N μ j k xt‖ * Real.exp (12 * a * spinL Δ xt))) := by ring
  have hRHS_int_pos : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo 0 Lsqrt) := by
    have hpk_le : ∀ t : ℝ, poissonKernel z.re z.im t ≤ 1 / (π * z.im) := fun t => by
      unfold poissonKernel
      have hden : z.im ^ 2 ≤ (t - z.re) ^ 2 + z.im ^ 2 := by nlinarith only [sq_nonneg (t - z.re)]
      calc z.im / (π * ((t - z.re) ^ 2 + z.im ^ 2)) ≤ z.im / (π * z.im ^ 2) := by gcongr
        _ = 1 / (π * z.im) := by field_simp [hπ.ne', hzim.ne']
    have hmeas : AEStronglyMeasurable (fun t : ℝ => poissonKernel z.re z.im t * |t| *
        ‖airyFHatSlit a Φ N μ j k t‖) (volume.restrict (Ioo 0 Lsqrt)) := by
      have hm1 := ((continuous_poissonKernel z.re hzim).measurable.aestronglyMeasurable).mul
        hRHS_pos_int.aestronglyMeasurable
      refine hm1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change poissonKernel z.re z.im t * (t * ‖airyFHatSlit a Φ N μ j k t‖) =
        poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖
      rw [abs_of_pos ht.1]; ring
    refine (hRHS_pos_int.const_mul (1 / (π * z.im))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [abs_of_pos ht.1, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (poissonKernel_nonneg hzim.le t) ht.1.le) (norm_nonneg _))]
    calc poissonKernel z.re z.im t * t * ‖airyFHatSlit a Φ N μ j k t‖
        = poissonKernel z.re z.im t * (t * ‖airyFHatSlit a Φ N μ j k t‖) := by ring
      _ ≤ (1 / (π * z.im)) * (t * ‖airyFHatSlit a Φ N μ j k t‖) :=
          mul_le_mul_of_nonneg_right (hpk_le t) (mul_nonneg ht.1.le (norm_nonneg _))
  have hRHS_int_neg : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-Lsqrt) 0) := by
    have hneg_int : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im (-t) * |t| *
        ‖airyFHatSlit a Φ N μ j k t‖) (Ioo 0 Lsqrt) := by
      have hpk_le : ∀ t : ℝ, poissonKernel z.re z.im (-t) ≤ 1 / (π * z.im) := fun t => by
        unfold poissonKernel
        have hden : z.im ^ 2 ≤ (-t - z.re) ^ 2 + z.im ^ 2 := by nlinarith only [sq_nonneg (-t - z.re)]
        calc z.im / (π * ((-t - z.re) ^ 2 + z.im ^ 2)) ≤ z.im / (π * z.im ^ 2) := by gcongr
          _ = 1 / (π * z.im) := by field_simp [hπ.ne', hzim.ne']
      have hmeas : AEStronglyMeasurable (fun t : ℝ => poissonKernel z.re z.im (-t) * |t| *
          ‖airyFHatSlit a Φ N μ j k t‖) (volume.restrict (Ioo 0 Lsqrt)) := by
        have hm1 := (((continuous_poissonKernel z.re hzim).comp continuous_neg).measurable.aestronglyMeasurable).mul
          hRHS_pos_int.aestronglyMeasurable
        refine hm1.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        change poissonKernel z.re z.im (-t) * (t * ‖airyFHatSlit a Φ N μ j k t‖) =
          poissonKernel z.re z.im (-t) * |t| * ‖airyFHatSlit a Φ N μ j k t‖
        rw [abs_of_pos ht.1]; ring
      refine (hRHS_pos_int.const_mul (1 / (π * z.im))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [abs_of_pos ht.1, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (poissonKernel_nonneg hzim.le _) ht.1.le) (norm_nonneg _))]
      calc poissonKernel z.re z.im (-t) * t * ‖airyFHatSlit a Φ N μ j k t‖
          = poissonKernel z.re z.im (-t) * (t * ‖airyFHatSlit a Φ N μ j k t‖) := by ring
        _ ≤ (1 / (π * z.im)) * (t * ‖airyFHatSlit a Φ N μ j k t‖) :=
            mul_le_mul_of_nonneg_right (hpk_le t) (mul_nonneg ht.1.le (norm_nonneg _))
    have hcomp := integrableOn_Ioo_comp_neg hsqrtL_pos hneg_int
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Ioo
    show poissonKernel z.re z.im (- -t) * |-t| * ‖airyFHatSlit a Φ N μ j k (-t)‖ =
      poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖
    rw [neg_neg, abs_neg, norm_airyFHatSlit_neg]
  have hRHS_int : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-Lsqrt) Lsqrt) := by
    have hunion : Ioo (-Lsqrt) Lsqrt = Ioo (-Lsqrt) 0 ∪ ({0} ∪ Ioo 0 Lsqrt) := by
      ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩; rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hgt, h2⟩)
      · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hsqrtL_pos⟩
        · exact ⟨by linarith only [hsqrtL_pos], hsqrtL_pos⟩
        · exact ⟨by linarith only [h1, hsqrtL_pos], h2⟩
    rw [hunion]
    exact hRHS_int_neg.union ((integrableOn_singleton_real _ 0).union hRHS_int_pos)
  exact ⟨hnear_base_int, hRHS_int_pos, hRHS_int_neg, hRHS_int⟩

/-- Near-slit change-of-variables and Poisson-kernel distortion bound for `spinZ_L7_eqL41`:
bounds `J_near = ∫_{Ioo 0 v₀} g_slit(v) K_slit(ζ, v) dv` by
`(1 + 12 Cw a^{-1/2}) / (a^{-2} MΦ) * ∫_{-Lsqrt}^{Lsqrt} P_y(x - t) |t| ‖F̂(-t²)‖ dt`. -/
private lemma eqL41_near_slit_J_bound
    {a Δ Lsqrt v₀ Cw ρv MΦ A_sc : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {S : ℝ → ℝ} {z ζ : ℂ}
    (ha_pos : 0 < a) (hΔ_eq : Δ = (j : ℝ) / (2 * a)) (hΔ0 : 0 ≤ Δ) (hΔx : Δ ≤ xiStar ^ 2 / 2)
    (hsqrtL_pos : 0 < Lsqrt) (hLn_eq : Lsqrt ^ 2 = airyLn a)
    (hCw : 0 < Cw) (hCw_half : Cw * a ^ (-(1 / 2 : ℝ)) ≤ 1 / 8)
    (haLsqrt_ρv : a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2 ≤ ρv)
    (hMΦ_pos : 0 < MΦ) (hA_sc_pos : 0 < A_sc)
    (hA_sc_eq : A_sc = a ^ (-(2 : ℝ)) * MΦ / (q0⁻¹ ^ k * airyPrefactor a))
    (hzim : 0 < z.im) (hζ_re_pos : 0 < ζ.re)
    (hS_nn_on : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ S v)
    (hre_up : ζ.re ≤ (1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ * z.im)
    (hdist_lo : ∀ s : ℝ, |s| ≤ Lsqrt →
      (1 - Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ * ‖z - (s : ℂ)‖ ≤ ‖ζ - unfoldedW a Δ (s : ℂ)‖)
    (hV_mono : StrictMonoOn (unfoldedVMap a Δ) (Icc 0 Lsqrt))
    (hV_img : unfoldedVMap a Δ '' Ioo 0 Lsqrt = Ioo 0 v₀)
    (hderiv_within : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      HasDerivWithinAt (unfoldedVMap a Δ) (deriv (unfoldedVMap a Δ) t) (Ioo 0 Lsqrt) t)
    (hderiv_pos_on : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      (3 / 4) * airyCj a Δ ≤ deriv (unfoldedVMap a Δ) t ∧
      deriv (unfoldedVMap a Δ) t ≤ (1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ)
    (hV_facts : ∀ {t : ℝ}, 0 < t → a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv →
      let bt := btOf kappaStar Δ
      let x := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
      0 < unfoldedVMap a Δ t ∧
      unfoldedVMap a Δ t = slitV bt x ∧
      unfoldedW a Δ (t : ℂ) = -Complex.I * (unfoldedVMap a Δ t : ℂ) ∧
      unfoldedW a Δ ((-t : ℝ) : ℂ) = Complex.I * (unfoldedVMap a Δ t : ℂ) ∧
      |unfoldedVMap a Δ t / (airyCj a Δ * t) - 1| ≤ Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2)
    (hnear_g_int : IntegrableOn (fun v : ℝ =>
      (v / (airyCj a Δ * √(1 + v ^ 2))) *
        ‖slitRow (btOf kappaStar Δ) a Φ N μ j k (slitX (aOfBt (btOf kappaStar Δ)) v)‖ *
        Real.exp (a * (12 * spinL Δ (slitX (aOfBt (btOf kappaStar Δ)) v) - S v)) / A_sc *
        foldedSlitKernel ζ v) (Ioo 0 v₀))
    (hRHS_int_pos : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo 0 Lsqrt))
    (hRHS_int_neg : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-Lsqrt) 0)) :
    let bt := btOf kappaStar Δ
    let A_base := aOfBt bt
    let g_slit : ℝ → ℝ := fun v =>
      (v / (airyCj a Δ * √(1 + v ^ 2))) * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
        Real.exp (a * (12 * spinL Δ (slitX A_base v) - S v)) / A_sc
    ∫ v in Ioo (0 : ℝ) v₀, g_slit v * foldedSlitKernel ζ v ≤
      (1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ) *
        (∫ t in Ioo (-Lsqrt) Lsqrt, poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) := by
  intro bt A_base g_slit
  have hπ := Real.pi_pos; have hξ := xiStar_pos
  have hbt_bds := btOf_kappaStar_bounds hΔ0 hΔx
  have hbt_pos : 0 < bt := by linarith only [hbt_bds.1, hξ]
  have hcj_pos : 0 < airyCj a Δ := airyCj_pos ha_pos hΔ0 hΔx
  have haL_eq : a ^ (-(2 / 3 : ℝ)) * airyLn a = a ^ (-(1 / 2 : ℝ)) := by
    unfold airyLn; rw [← Real.rpow_add ha_pos]; norm_num
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_within
    (hV_mono.injOn.mono Ioo_subset_Icc_self) (fun v => g_slit v * foldedSlitKernel ζ v)
  rw [hV_img] at hcov
  have hcov_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv_within
    (hV_mono.injOn.mono Ioo_subset_Icc_self) (fun v => g_slit v * foldedSlitKernel ζ v)).1
    (by rwa [hV_img])
  have hpt_cov : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      |deriv (unfoldedVMap a Δ) t| • (g_slit (unfoldedVMap a Δ t) * foldedSlitKernel ζ (unfoldedVMap a Δ t)) ≤
      ((1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ)) *
        ((poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) * t *
          ‖airyFHatSlit a Φ N μ j k t‖) := by
    intro t ht
    have htr : a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) (by positivity)).trans haLsqrt_ρv
    obtain ⟨hvt_pos, hvt_slit, hwt, hwnt, hvt_rat⟩ := hV_facts ht.1 htr
    have hd_bds := hderiv_pos_on t ht
    have hd_pos : 0 < deriv (unfoldedVMap a Δ) t := lt_of_lt_of_le (by positivity) hd_bds.1
    set xt : ℝ := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
    have hxt_gt : bt < xt := by
      rw [← Real.sqrt_sq hbt_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg bt)
        (by nlinarith only [div_pos (airyScale_pos ha_pos) (by positivity : (0 : ℝ) < 4 * a), sq_pos_of_pos ht.1])
    have hslit_eq : slitX A_base (unfoldedVMap a Δ t) = xt := by
      rw [hvt_slit]; exact slitX_slitV hbt_pos hxt_gt
    have hvt_lt1 : unfoldedVMap a Δ t < 1 := hvt_slit ▸ (slitV_mem_Ioo hbt_pos hxt_gt).2
    have hφ_t : unfoldedVMap a Δ t / (airyCj a Δ * √(1 + unfoldedVMap a Δ t ^ 2)) ≤
        (1 + Cw * a ^ (-(1 / 2 : ℝ))) * t := by
      have hsq1 : 1 ≤ √(1 + unfoldedVMap a Δ t ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg (unfoldedVMap a Δ t)])
      have h1 : unfoldedVMap a Δ t / (airyCj a Δ * √(1 + unfoldedVMap a Δ t ^ 2)) ≤
          unfoldedVMap a Δ t / airyCj a Δ := by
        rw [div_le_div_iff₀ (by positivity) hcj_pos]
        have hp := mul_pos hvt_pos hcj_pos; nlinarith only [hp, hsq1]
      have h2 : unfoldedVMap a Δ t / (airyCj a Δ * t) ≤ 1 + Cw * a ^ (-(1 / 2 : ℝ)) := by
        have hcw_t : Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by
          calc Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2
              ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2) := by
                have hsq : t ^ 2 ≤ Lsqrt ^ 2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
                calc Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 = Cw * (a ^ (-(2 / 3 : ℝ)) * t ^ 2) := by ring
                  _ ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hCw.le
            _ = Cw * a ^ (-(1 / 2 : ℝ)) := by rw [hLn_eq, haL_eq]
        linarith only [(abs_le.1 hvt_rat).2, hcw_t]
      have h3 := (div_le_iff₀ (mul_pos hcj_pos ht.1)).1 h2
      have h4 : unfoldedVMap a Δ t / airyCj a Δ ≤ (1 + Cw * a ^ (-(1 / 2 : ℝ))) * t := by
        rw [div_le_iff₀ hcj_pos]; linarith only [h3]
      exact h1.trans h4
    have hK_comp : foldedSlitKernel ζ (unfoldedVMap a Δ t) * deriv (unfoldedVMap a Δ) t ≤
        (1 + 9 * Cw * a ^ (-(1 / 2 : ℝ))) * (poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) := by
      have hε_nn : 0 ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by positivity
      have hp_term : ∀ σ : ℝ, |σ| = 1 →
          poissonKernel (-ζ.im) ζ.re (σ * unfoldedVMap a Δ t) * deriv (unfoldedVMap a Δ) t ≤
            ((1 + Cw * a ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - Cw * a ^ (-(1 / 2 : ℝ))) ^ 2) *
              poissonKernel z.re z.im (σ * t) := by
        intro σ hσ
        have hs_le : |σ * t| ≤ Lsqrt := by rw [abs_mul, hσ, one_mul, abs_of_pos ht.1]; exact ht.2.le
        have hden_eq : (σ * unfoldedVMap a Δ t - -ζ.im) ^ 2 + ζ.re ^ 2 =
            ‖ζ - unfoldedW a Δ ((σ * t : ℝ) : ℂ)‖ ^ 2 := by
          have hwσ : unfoldedW a Δ ((σ * t : ℝ) : ℂ) = -Complex.I * ((σ * unfoldedVMap a Δ t : ℝ) : ℂ) := by
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hσ with rfl | rfl
            · rw [one_mul, one_mul, hwt]
            · rw [neg_one_mul, neg_one_mul, hwnt]; push_cast; ring
          rw [hwσ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
            Complex.neg_im, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
          ring
        have hzn_eq : (σ * t - z.re) ^ 2 + z.im ^ 2 = ‖z - ((σ * t : ℝ) : ℂ)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
          ring
        have hdist := hdist_lo (σ * t) hs_le
        have h1m : 0 < 1 - Cw * a ^ (-(1 / 2 : ℝ)) := by linarith only [hCw_half]
        have hdist_sq : ((1 - Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ * ‖z - ((σ * t : ℝ) : ℂ)‖) ^ 2 ≤
            ‖ζ - unfoldedW a Δ ((σ * t : ℝ) : ℂ)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdist 2
        have hzn_pos : 0 < ‖z - ((σ * t : ℝ) : ℂ)‖ ^ 2 := by rw [← hzn_eq]; positivity
        have hzn1_pos : 0 < ‖z - ((σ * t : ℝ) : ℂ)‖ := by
          nlinarith only [hzn_pos, norm_nonneg (z - ((σ * t : ℝ) : ℂ))]
        unfold poissonKernel
        rw [hden_eq, hzn_eq]
        calc ζ.re / (π * ‖ζ - unfoldedW a Δ ((σ * t : ℝ) : ℂ)‖ ^ 2) * deriv (unfoldedVMap a Δ) t
            ≤ ((1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ * z.im) /
                (π * ((1 - Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ * ‖z - ((σ * t : ℝ) : ℂ)‖) ^ 2) *
                ((1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ) := by
              refine mul_le_mul (div_le_div₀ (by positivity) hre_up (by positivity)
                (mul_le_mul_of_nonneg_left hdist_sq hπ.le)) hd_bds.2 hd_pos.le (by positivity)
          _ = ((1 + Cw * a ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - Cw * a ^ (-(1 / 2 : ℝ))) ^ 2) *
                (z.im / (π * ‖z - ((σ * t : ℝ) : ℂ)‖ ^ 2)) := by
              field_simp [hπ.ne', hcj_pos.ne', h1m.ne', hzn1_pos.ne']
      have hrat : (1 + Cw * a ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - Cw * a ^ (-(1 / 2 : ℝ))) ^ 2 ≤
          1 + 9 * Cw * a ^ (-(1 / 2 : ℝ)) := by
        set ε := Cw * a ^ (-(1 / 2 : ℝ))
        have hε_le : ε ≤ 1 / 8 := hCw_half
        have h1m : 0 < (1 - ε) ^ 2 := by nlinarith only [hε_le]
        rw [div_le_iff₀ h1m]
        have hdiff : (1 + 9 * ε) * (1 - ε) ^ 2 - (1 + ε) ^ 2 = ε * (5 - 18 * ε + 9 * ε ^ 2) := by ring
        have h5 : 0 ≤ 5 - 18 * ε + 9 * ε ^ 2 := by nlinarith only [hε_le, sq_nonneg ε]
        nlinarith only [hdiff, mul_nonneg hε_nn h5]
      have h1 := hp_term 1 (by norm_num)
      have h2 := hp_term (-1) (by norm_num)
      rw [one_mul, one_mul] at h1
      rw [neg_one_mul, neg_one_mul] at h2
      unfold foldedSlitKernel
      rw [add_mul]
      calc poissonKernel (-ζ.im) ζ.re (unfoldedVMap a Δ t) * deriv (unfoldedVMap a Δ) t +
            poissonKernel (-ζ.im) ζ.re (-unfoldedVMap a Δ t) * deriv (unfoldedVMap a Δ) t
          ≤ ((1 + Cw * a ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - Cw * a ^ (-(1 / 2 : ℝ))) ^ 2) *
              (poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) := by linarith only [h1, h2]
        _ ≤ (1 + 9 * Cw * a ^ (-(1 / 2 : ℝ))) *
              (poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) :=
            mul_le_mul_of_nonneg_right hrat (add_nonneg (poissonKernel_nonneg hzim.le _) (poissonKernel_nonneg hzim.le _))
    have hS_nn : 0 ≤ S (unfoldedVMap a Δ t) := hS_nn_on _ ⟨hvt_pos, hvt_lt1⟩
    have hexp_le : Real.exp (a * (12 * spinL Δ xt - S (unfoldedVMap a Δ t))) ≤
        Real.exp (12 * a * spinL Δ xt) := Real.exp_le_exp.2 (by nlinarith only [ha_pos, hS_nn])
    have hprod_eps : (1 + Cw * a ^ (-(1 / 2 : ℝ))) * (1 + 9 * Cw * a ^ (-(1 / 2 : ℝ))) ≤
        1 + 12 * Cw * a ^ (-(1 / 2 : ℝ)) := by
      set ε := Cw * a ^ (-(1 / 2 : ℝ))
      nlinarith only [hCw_half, show 0 ≤ ε by positivity]
    rw [smul_eq_mul, abs_of_pos hd_pos]
    have hnorm_t : ‖airyFHatSlit a Φ N μ j k t‖ =
        q0⁻¹ ^ k * airyPrefactor a * Real.exp (12 * a * spinL Δ xt) * ‖slitRow bt a Φ N μ j k xt‖ := by
      rw [norm_airyFHatSlit ha_pos, ← hΔ_eq]
    have hFH_eq : ‖slitRow bt a Φ N μ j k xt‖ * Real.exp (12 * a * spinL Δ xt) / A_sc =
        ‖airyFHatSlit a Φ N μ j k t‖ / (a ^ (-(2 : ℝ)) * MΦ) := by
      rw [hnorm_t, hA_sc_eq]
      have hq0p := q0_pos
      have hq_ne : q0⁻¹ ^ k * airyPrefactor a ≠ 0 := (mul_pos (by positivity) (airyPrefactor_pos ha_pos)).ne'
      have hM_ne : a ^ (-(2 : ℝ)) * MΦ ≠ 0 := by positivity
      set X2 : ℝ := ‖slitRow bt a Φ N μ j k xt‖ * Real.exp (12 * a * spinL Δ xt)
      set P2 : ℝ := q0⁻¹ ^ k * airyPrefactor a
      calc X2 / (a ^ (-(2 : ℝ)) * MΦ / P2)
          = P2 * X2 / (a ^ (-(2 : ℝ)) * MΦ) := by field_simp [hq_ne, hM_ne]
        _ = q0⁻¹ ^ k * airyPrefactor a * Real.exp (12 * a * spinL Δ xt) *
              ‖slitRow bt a Φ N μ j k xt‖ / (a ^ (-(2 : ℝ)) * MΦ) := by dsimp only [X2, P2]; ring
    have ht0 : 0 < t := ht.1
    have hpk_nn : 0 ≤ poissonKernel z.re z.im t + poissonKernel z.re z.im (-t) :=
      add_nonneg (poissonKernel_nonneg hzim.le _) (poissonKernel_nonneg hzim.le _)
    have hφ_nn : 0 ≤ unfoldedVMap a Δ t / (airyCj a Δ * √(1 + unfoldedVMap a Δ t ^ 2)) := by positivity
    have hK_nn : 0 ≤ foldedSlitKernel ζ (unfoldedVMap a Δ t) * deriv (unfoldedVMap a Δ) t :=
      mul_nonneg (foldedSlitKernel_nonneg hζ_re_pos.le _) hd_pos.le
    dsimp only [g_slit]
    rw [hslit_eq]
    calc deriv (unfoldedVMap a Δ) t *
          ((unfoldedVMap a Δ t / (airyCj a Δ * √(1 + unfoldedVMap a Δ t ^ 2))) *
            ‖slitRow bt a Φ N μ j k xt‖ *
            Real.exp (a * (12 * spinL Δ xt - S (unfoldedVMap a Δ t))) / A_sc *
            foldedSlitKernel ζ (unfoldedVMap a Δ t))
        = (unfoldedVMap a Δ t / (airyCj a Δ * √(1 + unfoldedVMap a Δ t ^ 2))) *
            (‖slitRow bt a Φ N μ j k xt‖ * Real.exp (a * (12 * spinL Δ xt - S (unfoldedVMap a Δ t))) / A_sc) *
            (foldedSlitKernel ζ (unfoldedVMap a Δ t) * deriv (unfoldedVMap a Δ) t) := by ring
      _ ≤ ((1 + Cw * a ^ (-(1 / 2 : ℝ))) * t) *
            (‖slitRow bt a Φ N μ j k xt‖ * Real.exp (12 * a * spinL Δ xt) / A_sc) *
            ((1 + 9 * Cw * a ^ (-(1 / 2 : ℝ))) *
              (poissonKernel z.re z.im t + poissonKernel z.re z.im (-t))) := by
          gcongr
      _ = ((1 + Cw * a ^ (-(1 / 2 : ℝ))) * (1 + 9 * Cw * a ^ (-(1 / 2 : ℝ)))) / (a ^ (-(2 : ℝ)) * MΦ) *
            ((poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) * t *
              ‖airyFHatSlit a Φ N μ j k t‖) := by rw [hFH_eq]; ring
      _ ≤ ((1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ)) *
            ((poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) * t *
              ‖airyFHatSlit a Φ N μ j k t‖) := by
          gcongr
  have h1_int : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * t *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo 0 Lsqrt) :=
    hRHS_int_pos.congr_fun (fun t ht => by
      show poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ = _
      rw [abs_of_pos ht.1]) measurableSet_Ioo
  have h2_int : IntegrableOn (fun t : ℝ => poissonKernel z.re z.im (-t) * t *
      ‖airyFHatSlit a Φ N μ j k t‖) (Ioo 0 Lsqrt) :=
    (integrableOn_Ioo_neg_comp_neg hsqrtL_pos hRHS_int_neg).congr_fun
      (fun t ht => by
        show poissonKernel z.re z.im (-t) * |-t| * ‖airyFHatSlit a Φ N μ j k (-t)‖ = _
        rw [abs_neg, abs_of_pos ht.1, norm_airyFHatSlit_neg]) measurableSet_Ioo
  have hfold : ∫ t in Ioo (0 : ℝ) Lsqrt,
      (poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) * t *
        ‖airyFHatSlit a Φ N μ j k t‖ =
      ∫ t in Ioo (-Lsqrt) Lsqrt, poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ := by
    have hneg_eq : ∫ t in Ioo (-Lsqrt) 0, poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ =
        ∫ t in Ioo (0 : ℝ) Lsqrt, poissonKernel z.re z.im (-t) * t * ‖airyFHatSlit a Φ N μ j k t‖ := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith only [hsqrtL_pos])]
      have hcn := intervalIntegral.integral_comp_neg
        (fun t : ℝ => poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖)
        (a := 0) (b := Lsqrt)
      simp only [neg_zero] at hcn
      rw [← hcn, intervalIntegral.integral_of_le hsqrtL_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [abs_neg, abs_of_pos ht.1, norm_airyFHatSlit_neg]
    have hpos_eq : ∫ t in Ioo (0 : ℝ) Lsqrt, poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ =
        ∫ t in Ioo (0 : ℝ) Lsqrt, poissonKernel z.re z.im t * t * ‖airyFHatSlit a Φ N μ j k t‖ :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [abs_of_pos ht.1]
    have hsplit_I : Ioo (-Lsqrt) Lsqrt = Ioo (-Lsqrt) 0 ∪ Ico 0 Lsqrt := by
      ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩; by_cases h : t < 0
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨not_lt.1 h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith only [h1, hsqrtL_pos], by linarith only [h2, hsqrtL_pos]⟩
    rw [hsplit_I, setIntegral_union (by rw [Set.disjoint_left]; intro x hx1 hx2; linarith only [hx1.2, hx2.1])
      measurableSet_Ico hRHS_int_neg (by rw [integrableOn_Ico_iff_integrableOn_Ioo]; exact hRHS_int_pos),
      integral_Ico_eq_integral_Ioo, hneg_eq, hpos_eq, add_comm, ← integral_add h1_int h2_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
  have hsum_int : IntegrableOn (fun t : ℝ =>
      ((1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ)) *
        ((poissonKernel z.re z.im t + poissonKernel z.re z.im (-t)) * t *
          ‖airyFHatSlit a Φ N μ j k t‖)) (Ioo 0 Lsqrt) := by
    have hadd : IntegrableOn (fun t : ℝ =>
        ((1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ)) *
          (poissonKernel z.re z.im t * t * ‖airyFHatSlit a Φ N μ j k t‖ +
            poissonKernel z.re z.im (-t) * t * ‖airyFHatSlit a Φ N μ j k t‖)) (Ioo 0 Lsqrt) :=
      (h1_int.add h2_int).const_mul ((1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ))
    exact hadd.congr_fun (fun t _ => by ring) measurableSet_Ioo
  rw [hcov]
  have hmono := setIntegral_mono_on hcov_int hsum_int measurableSet_Ioo hpt_cov
  rw [integral_const_mul, hfold] at hmono
  exact hmono

/-- Harmonic-potential subtraction and near/far slit split for `spinZ_L7_eqL41`:
extracts `hnear_g_int`, `hnear_log_int`, and `hPJ_sub` in a lean context. -/
private lemma eqL41_pj_subtract
    {a Δ v₀ A_sc KS KE : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {E S : ℝ → ℝ} {b ζ : ℂ}
    (ha_pos : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔx : Δ ≤ xiStar ^ 2 / 2)
    (hv₀_pos : 0 < v₀) (hv₀_le_half : v₀ ≤ 1 / 2) (hv₀_lt1 : v₀ < 1)
    (hA_sc_pos : 0 < A_sc) (hKS : 0 < KS) (hKE : 0 < KE)
    (hζ_re_pos : 0 < ζ.re) (hζ_le_v0_half : ‖ζ‖ ≤ v₀ / 2)
    (hS_meas : Measurable S) (hE_meas : Measurable E)
    (hS_nn_on : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ S v)
    (hS_lin : ∀ x : ℝ, btOf kappaStar Δ < x → |S (slitV (btOf kappaStar Δ) x)| ≤ KS * (1 + |x|))
    (hE_lin : ∀ u : ℝ, 0 < u → |E (edgeS (btOf kappaStar Δ) u)| ≤ KE * (1 + |u|))
    (hrow0 : rowG (btOf kappaStar Δ) a Φ N μ j k b ≠ 0)
    (hnear_base_int : IntegrableOn (fun v : ℝ =>
      v * ‖slitRow (btOf kappaStar Δ) a Φ N μ j k (slitX (aOfBt (btOf kappaStar Δ)) v)‖ *
        Real.exp (12 * a * spinL Δ (slitX (aOfBt (btOf kappaStar Δ)) v))) (Ioo 0 v₀))
    (hInt_s : IntegrableOn (fun v : ℝ => Real.log ((v / (airyCj a Δ * √(1 + v ^ 2))) *
      ‖slitRow (btOf kappaStar Δ) a Φ N μ j k (slitX (aOfBt (btOf kappaStar Δ)) v)‖) *
      foldedSlitKernel ζ v) (Ioo 0 1))
    (hInt_e : IntegrableOn (fun s : ℝ => Real.log ((1 / (airyCj a Δ * √(1 + s ^ 2))) *
      ‖edgeRow (btOf kappaStar Δ) a Φ N μ j k (edgeU (aOfBt (btOf kappaStar Δ)) s)‖) *
      foldedEdgeKernel ζ s) (Ioo 0 1))
    (hae_s : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      slitRow (btOf kappaStar Δ) a Φ N μ j k (slitX (aOfBt (btOf kappaStar Δ)) v) ≠ 0)
    (hae_e : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      edgeRow (btOf kappaStar Δ) a Φ N μ j k (edgeU (aOfBt (btOf kappaStar Δ)) s) ≠ 0)
    (hfar_s_int : IntegrableOn (fun v : ℝ => Real.log ((v / (airyCj a Δ * √(1 + v ^ 2))) *
      ‖slitRow (btOf kappaStar Δ) a Φ N μ j k (slitX (aOfBt (btOf kappaStar Δ)) v)‖ *
      Real.exp (a * (12 * spinL Δ (slitX (aOfBt (btOf kappaStar Δ)) v) - S v)) / A_sc) *
      foldedSlitKernel ζ v) (Ioo v₀ 1))
    (hPJ : Real.log (‖ζ / ((airyCj a Δ : ℂ) * (1 + ζ))‖ * ‖rowG (btOf kappaStar Δ) a Φ N μ j k b‖) ≤
      (∫ v in Ioo (0 : ℝ) 1, Real.log ((v / (airyCj a Δ * √(1 + v ^ 2))) *
        ‖slitRow (btOf kappaStar Δ) a Φ N μ j k (slitX (aOfBt (btOf kappaStar Δ)) v)‖) * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log ((1 / (airyCj a Δ * √(1 + s ^ 2))) *
        ‖edgeRow (btOf kappaStar Δ) a Φ N μ j k (edgeU (aOfBt (btOf kappaStar Δ)) s)‖) * foldedEdgeKernel ζ s)) :
    let bt := btOf kappaStar Δ
    let A_base := aOfBt bt
    let g_slit : ℝ → ℝ := fun v =>
      (v / (airyCj a Δ * √(1 + v ^ 2))) * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
        Real.exp (a * (12 * spinL Δ (slitX A_base v) - S v)) / A_sc
    let g_edge : ℝ → ℝ := fun s =>
      (1 / (airyCj a Δ * √(1 + s ^ 2))) * ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖ *
        Real.exp (-a * E s) / A_sc
    IntegrableOn (fun v => g_slit v * foldedSlitKernel ζ v) (Ioo 0 v₀) ∧
    IntegrableOn (fun v => Real.log (g_slit v) * foldedSlitKernel ζ v) (Ioo 0 v₀) ∧
    Real.log (‖ζ / ((airyCj a Δ : ℂ) * (1 + ζ))‖ * ‖rowG bt a Φ N μ j k b‖ / A_sc) -
      a * slitHarmonicExt A_base Δ (fun x => S (slitV bt x)) (fun t => E (edgeS bt t)) ζ ≤
      (∫ v in Ioo (0 : ℝ) v₀, Real.log (g_slit v) * foldedSlitKernel ζ v) +
      (∫ v in Ioo v₀ 1, Real.log (g_slit v) * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log (g_edge s) * foldedEdgeKernel ζ s) := by
  intro bt A_base g_slit g_edge
  have hπ := Real.pi_pos; have hξ := xiStar_pos
  have hbt_bds := btOf_kappaStar_bounds hΔ0 hΔx
  have hbt_pos : 0 < bt := by linarith only [hbt_bds.1, hξ]
  have hcj_pos : 0 < airyCj a Δ := airyCj_pos ha_pos hΔ0 hΔx
  set φs : ℝ → ℝ := fun v => v / (airyCj a Δ * √(1 + v ^ 2))
  set φe : ℝ → ℝ := fun s => 1 / (airyCj a Δ * √(1 + s ^ 2))
  have hnear_g_int : IntegrableOn (fun v => g_slit v * foldedSlitKernel ζ v) (Ioo 0 v₀) := by
    have hmeas : AEStronglyMeasurable (fun v => g_slit v * foldedSlitKernel ζ v)
        (volume.restrict (Ioo 0 v₀)) := by
      have hm1 := hnear_base_int.aestronglyMeasurable
      have hm_fac : AEStronglyMeasurable (fun v =>
          (1 / (airyCj a Δ * √(1 + v ^ 2)) * Real.exp (-a * S v) / A_sc) * foldedSlitKernel ζ v)
          (volume.restrict (Ioo 0 v₀)) :=
        (((measurable_const.div (measurable_const.mul (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2))))).mul
          (Real.measurable_exp.comp (measurable_const.mul hS_meas))).div_const A_sc).mul
          (continuous_foldedSlitKernel hζ_re_pos).measurable |>.aestronglyMeasurable
      refine (hm1.mul hm_fac).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v _
      change (v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ * Real.exp (12 * a * spinL Δ (slitX A_base v))) *
          ((1 / (airyCj a Δ * √(1 + v ^ 2)) * Real.exp (-a * S v) / A_sc) * foldedSlitKernel ζ v) =
        g_slit v * foldedSlitKernel ζ v
      dsimp only [g_slit]
      rw [show a * (12 * spinL Δ (slitX A_base v) - S v) =
        12 * a * spinL Δ (slitX A_base v) + -a * S v by ring, Real.exp_add]; ring
    refine (hnear_base_int.const_mul (2 / (π * ζ.re * airyCj a Δ * A_sc))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv0 : 0 < v := hv.1
    have hv1 : v < 1 := lt_trans hv.2 hv₀_lt1
    have hSnn : 0 ≤ S v := hS_nn_on v ⟨hv.1, hv1⟩
    have hexp_le : Real.exp (a * (12 * spinL Δ (slitX A_base v) - S v)) ≤
        Real.exp (12 * a * spinL Δ (slitX A_base v)) :=
      Real.exp_le_exp.2 (by nlinarith only [ha_pos, hSnn])
    have hsq1 : 1 ≤ √(1 + v ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg v])
    have hφ_le : φs v ≤ v / airyCj a Δ := by
      dsimp only [φs]; rw [div_le_div_iff₀ (by positivity) hcj_pos]
      have hp := mul_pos hv0 hcj_pos; nlinarith only [hp, hsq1]
    have hk_le : foldedSlitKernel ζ v ≤ 2 / (π * ζ.re) := foldedSlitKernel_le hζ_re_pos v
    have hg_nn : 0 ≤ g_slit v := by dsimp only [g_slit]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hg_nn (foldedSlitKernel_nonneg hζ_re_pos.le v))]
    have hg_le : g_slit v ≤ (v / airyCj a Δ) * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
        Real.exp (12 * a * spinL Δ (slitX A_base v)) / A_sc := by
      dsimp only [g_slit]
      refine div_le_div_of_nonneg_right ?_ hA_sc_pos.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right hφ_le (norm_nonneg _)) hexp_le
        (Real.exp_pos _).le (mul_nonneg (div_nonneg hv0.le hcj_pos.le) (norm_nonneg _))
    calc g_slit v * foldedSlitKernel ζ v
        ≤ ((v / airyCj a Δ) * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
            Real.exp (12 * a * spinL Δ (slitX A_base v)) / A_sc) * (2 / (π * ζ.re)) :=
          mul_le_mul hg_le hk_le (foldedSlitKernel_nonneg hζ_re_pos.le v) (by positivity)
      _ = (2 / (π * ζ.re * airyCj a Δ * A_sc)) *
            (v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
              Real.exp (12 * a * spinL Δ (slitX A_base v))) := by ring
  have hks_int1 : IntegrableOn (foldedSlitKernel ζ) (Ioo 0 1) :=
    ((continuous_foldedSlitKernel hζ_re_pos).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hL_int : IntegrableOn (fun v => (12 * spinL Δ (slitX A_base v)) * foldedSlitKernel ζ v) (Ioo 0 1) :=
    integrableOn_of_linear_growth_slit hbt_pos.le (by positivity) hζ_re_pos
      (by unfold spinL; fun_prop) (fun x _ => abs_twelve_spinL_le Δ x hΔ0)
  have hS_int : IntegrableOn (fun v => S (slitV bt (slitX A_base v)) * foldedSlitKernel ζ v) (Ioo 0 1) :=
    integrableOn_of_linear_growth_slit hbt_pos.le hKS.le hζ_re_pos (hS_meas.comp (measurable_slitV bt)) hS_lin
  have hnear_log_int : IntegrableOn (fun v => Real.log (g_slit v) * foldedSlitKernel ζ v) (Ioo 0 v₀) := by
    have hks_int : IntegrableOn (foldedSlitKernel ζ) (Ioo 0 v₀) :=
      hks_int1.mono_set (Ioo_subset_Ioo le_rfl hv₀_lt1.le)
    have hPot_int : IntegrableOn (fun v => (a * (12 * spinL Δ (slitX A_base v) - S v) - Real.log A_sc) *
        foldedSlitKernel ζ v) (Ioo 0 v₀) := by
      have h1 : IntegrableOn (fun v => (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
          foldedSlitKernel ζ v) (Ioo 0 1) := by
        have heq : (fun v => (a * (12 * spinL Δ (slitX A_base v) - S (slitV bt (slitX A_base v)))) *
            foldedSlitKernel ζ v) = fun v => a * ((12 * spinL Δ (slitX A_base v)) * foldedSlitKernel ζ v -
              S (slitV bt (slitX A_base v)) * foldedSlitKernel ζ v) := by ext v; ring
        rw [heq]; exact (hL_int.sub hS_int).const_mul a
      have h2 : IntegrableOn (fun v => (a * (12 * spinL Δ (slitX A_base v) - S v)) *
          foldedSlitKernel ζ v) (Ioo 0 v₀) :=
        (h1.mono_set (Ioo_subset_Ioo le_rfl hv₀_lt1.le)).congr_fun
          (fun v hv => by dsimp only [A_base]; rw [slitV_slitX hbt_pos ⟨hv.1, lt_trans hv.2 hv₀_lt1⟩]) measurableSet_Ioo
      have h3 : (fun v => (a * (12 * spinL Δ (slitX A_base v) - S v) - Real.log A_sc) *
          foldedSlitKernel ζ v) = fun v => (a * (12 * spinL Δ (slitX A_base v) - S v)) *
            foldedSlitKernel ζ v - (Real.log A_sc) * foldedSlitKernel ζ v := by ext v; ring
      rw [h3]; exact h2.sub (hks_int.const_mul _)
    refine ((hInt_s.mono_set (Ioo_subset_Ioo le_rfl hv₀_lt1.le)).add hPot_int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hv₀_lt1.le) hae_s] with v hv hne
    have hφ_pos : 0 < φs v := by dsimp only [φs]; have := hv.1; positivity
    have hhn_pos : 0 < ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ := norm_pos_iff.2 hne
    change Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖) * foldedSlitKernel ζ v +
      (a * (12 * spinL Δ (slitX A_base v) - S v) - Real.log A_sc) * foldedSlitKernel ζ v =
      Real.log (g_slit v) * foldedSlitKernel ζ v
    dsimp only [g_slit, φs]
    rw [Real.log_div (by positivity) hA_sc_pos.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  refine ⟨hnear_g_int, hnear_log_int, ?_⟩
  have hke_int1 : IntegrableOn (foldedEdgeKernel ζ) (Ioo 0 1) := by
    have hmeas : AEStronglyMeasurable (foldedEdgeKernel ζ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (continuousOn_foldedEdgeKernel hζ_re_pos).aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := 8 * ζ.re / π) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (foldedEdgeKernel_nonneg hζ_re_pos.le s)]
    exact foldedEdgeKernel_le_small hζ_re_pos (hζ_le_v0_half.trans (by linarith only [hv₀_le_half])) hs.1 hs.2
  have hE_int : IntegrableOn (fun s => E (edgeS bt (edgeU A_base s)) * foldedEdgeKernel ζ s) (Ioo 0 1) :=
    integrableOn_of_linear_growth_edge (bt := bt) (KE := KE) (Z := 1 / 2)
      hbt_pos.le hKE.le hζ_re_pos (hζ_le_v0_half.trans (by linarith only [hv₀_le_half]))
      (hE_meas.comp (measurable_edgeS bt)) hE_lin
  have hU_slit_int : IntegrableOn (fun v => (-12 * spinL Δ (slitX A_base v) +
      S (slitV bt (slitX A_base v))) * foldedSlitKernel ζ v) (Ioo 0 1) := by
    have heq : (fun v => (-12 * spinL Δ (slitX A_base v) + S (slitV bt (slitX A_base v))) *
        foldedSlitKernel ζ v) = fun v => -((12 * spinL Δ (slitX A_base v)) * foldedSlitKernel ζ v) +
          S (slitV bt (slitX A_base v)) * foldedSlitKernel ζ v := by ext v; ring
    rw [heq]; exact hL_int.neg.add hS_int
  have hslit_split : ∫ v in Ioo (0 : ℝ) 1, Real.log (g_slit v) * foldedSlitKernel ζ v =
      (∫ v in Ioo (0 : ℝ) v₀, Real.log (g_slit v) * foldedSlitKernel ζ v) +
      (∫ v in Ioo v₀ 1, Real.log (g_slit v) * foldedSlitKernel ζ v) := by
    have h1 : Ioo (0 : ℝ) 1 = Ioo 0 v₀ ∪ Ico v₀ 1 := by
      ext v; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩; by_cases h : v < v₀
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨not_lt.1 h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith only [h1, hv₀_pos], by linarith only [h2, hv₀_lt1]⟩
    rw [h1, setIntegral_union (by rw [Set.disjoint_left]; intro x hx1 hx2; linarith only [hx1.2, hx2.1])
      measurableSet_Ico hnear_log_int
      (by rw [integrableOn_Ico_iff_integrableOn_Ioo]; exact hfar_s_int),
      integral_Ico_eq_integral_Ioo]
  have hInt_s' : IntegrableOn (fun v => Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖) *
      foldedSlitKernel ζ v) (Ioo 0 1) := hInt_s
  have hInt_e' : IntegrableOn (fun s => Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖) *
      foldedEdgeKernel ζ s) (Ioo 0 1) := hInt_e
  have hInt_s1 : IntegrableOn (fun v =>
      Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖) * foldedSlitKernel ζ v -
        a * ((-12 * spinL Δ (slitX A_base v) + S (slitV bt (slitX A_base v))) * foldedSlitKernel ζ v)) (Ioo 0 1) :=
    hInt_s'.sub (hU_slit_int.const_mul a)
  have hInt_e1 : IntegrableOn (fun s =>
      Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖) * foldedEdgeKernel ζ s -
        a * (E (edgeS bt (edgeU A_base s)) * foldedEdgeKernel ζ s)) (Ioo 0 1) :=
    hInt_e'.sub (hE_int.const_mul a)
  have hslit_id : ∫ v in Ioo (0 : ℝ) 1, Real.log (g_slit v) * foldedSlitKernel ζ v =
      (∫ v in Ioo (0 : ℝ) 1, Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖) * foldedSlitKernel ζ v) -
      a * (∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX A_base v) + S (slitV bt (slitX A_base v))) * foldedSlitKernel ζ v) -
      Real.log A_sc * (∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hInt_s' (hU_slit_int.const_mul a),
      ← integral_sub hInt_s1 (hks_int1.const_mul (Real.log A_sc))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_s] with v hv hne
    have hφ_pos : 0 < φs v := by dsimp only [φs]; have := hv.1; positivity
    have hhn_pos : 0 < ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ := norm_pos_iff.2 hne
    change Real.log (g_slit v) * foldedSlitKernel ζ v =
      Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖) * foldedSlitKernel ζ v -
        a * ((-12 * spinL Δ (slitX A_base v) + S (slitV bt (slitX A_base v))) * foldedSlitKernel ζ v) -
        Real.log A_sc * foldedSlitKernel ζ v
    dsimp only [g_slit, φs, A_base]
    rw [slitV_slitX hbt_pos hv, Real.log_div (by positivity) hA_sc_pos.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hedge_id : ∫ s in Ioo (0 : ℝ) 1, Real.log (g_edge s) * foldedEdgeKernel ζ s =
      (∫ s in Ioo (0 : ℝ) 1, Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖) * foldedEdgeKernel ζ s) -
      a * (∫ s in Ioo (0 : ℝ) 1, E (edgeS bt (edgeU A_base s)) * foldedEdgeKernel ζ s) -
      Real.log A_sc * (∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hInt_e' (hE_int.const_mul a),
      ← integral_sub hInt_e1 (hke_int1.const_mul (Real.log A_sc))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_e] with s hs hne
    have hφ_pos : 0 < φe s := by dsimp only [φe]; positivity
    have hhn_pos : 0 < ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖ := norm_pos_iff.2 hne
    change Real.log (g_edge s) * foldedEdgeKernel ζ s =
      Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖) * foldedEdgeKernel ζ s -
        a * (E (edgeS bt (edgeU A_base s)) * foldedEdgeKernel ζ s) -
        Real.log A_sc * foldedEdgeKernel ζ s
    dsimp only [g_edge, φe, A_base]
    rw [edgeS_edgeU hbt_pos hs, Real.log_div (by positivity) hA_sc_pos.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hmass1 : (∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s) = 1 := by
    have hm := (slitHarmonicMass_add_edge hζ_re_pos).2.2
    unfold slitHarmonicMass at hm; exact hm
  have hlog_div : Real.log (‖ζ / ((airyCj a Δ : ℂ) * (1 + ζ))‖ * ‖rowG bt a Φ N μ j k b‖ / A_sc) =
      Real.log (‖ζ / ((airyCj a Δ : ℂ) * (1 + ζ))‖ * ‖rowG bt a Φ N μ j k b‖) - Real.log A_sc := by
    have h1 : 0 < ‖ζ / ((airyCj a Δ : ℂ) * (1 + ζ))‖ := by
      refine norm_pos_iff.2 (div_ne_zero (fun h0 => by rw [h0] at hζ_re_pos; simp at hζ_re_pos)
        (mul_ne_zero (by exact_mod_cast hcj_pos.ne') (fun h0 => by
          have := congrArg Complex.re h0; simp at this; linarith only [this, hζ_re_pos])))
    exact Real.log_div (mul_pos h1 (norm_pos_iff.2 hrow0)).ne' hA_sc_pos.ne'
  have hU_def : slitHarmonicExt A_base Δ (fun x => S (slitV bt x)) (fun t => E (edgeS bt t)) ζ =
      (∫ v in Ioo (0 : ℝ) 1, (-12 * spinL Δ (slitX A_base v) + S (slitV bt (slitX A_base v))) * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, E (edgeS bt (edgeU A_base s)) * foldedEdgeKernel ζ s) := rfl
  have hPJ' : Real.log (‖ζ / ((airyCj a Δ : ℂ) * (1 + ζ))‖ * ‖rowG bt a Φ N μ j k b‖) ≤
      (∫ v in Ioo (0 : ℝ) 1, Real.log (φs v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖) * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log (φe s * ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖) * foldedEdgeKernel ζ s) := hPJ
  rw [hlog_div, hU_def, ← hslit_split, hslit_id, hedge_id]
  have hcomb : Real.log A_sc * (∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v) +
      Real.log A_sc * (∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s) = Real.log A_sc := by
    rw [← mul_add, hmass1, mul_one]
  linarith only [hPJ', hcomb]

/-- Pure scalar log-growth assembly for the far-slit and edge contributions in `spinZ_L7_eqL41`. -/
private lemma eqL41_far_log_bound
    {a Cstar CS CE clo MΦ A_sc v₀ cj ζ_re : ℝ} {N μ k : ℕ}
    (ha100 : 100 ≤ a) (hlog1 : 1 ≤ Real.log a)
    (hCstar : 0 < Cstar) (hCS : 0 < CS) (hCE : 0 < CE) (hclo : 0 < clo)
    (hMΦ_pos : 0 < MΦ) (hA_sc_eq : A_sc = a ^ (-(2 : ℝ)) * MΦ / (q0⁻¹ ^ k * airyPrefactor a))
    (hv₀_pos : 0 < v₀) (hv₀_lt1 : v₀ < 1) (hv₀_lo : (clo / 4) * a ^ (-(1 / 4 : ℝ)) ≤ v₀)
    (hcj_lo : clo * a ^ (-(1 / 3 : ℝ)) ≤ cj) (hζ_re_pos : 0 < ζ_re)
    (hNμ : (N + μ : ℝ) ≤ a) (hk_le : k ≤ airyKn Cstar a) :
    let Cq : ℝ := (Cstar + 1) * (π / xiStar)
    let C0_xi : ℝ := Real.log (2 * √(1 + aOfBt xiStar)) / π
    let c_w8 : ℝ := min 1 ((xiStar / 2) ^ 2)
    let Clog_s : ℝ := Real.log (max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS))) + (Cq + 4) +
        Real.log (max 1 clo⁻¹) + 1 / 3 + 3 * (Real.log (max 1 (4 / clo)) + 1 / 4) +
        (120 + 9 * C0_xi - Real.log c_w8)
    let Clog_e : ℝ := Real.log (max 1 (airyCV / betaTip * CE)) + (Cq + 9) +
        Real.log (max 1 clo⁻¹) + 1 / 3 + 3 * (C0_xi + 1)
    let Cfar_raw : ℝ := 3 * max 1 Clog_s + 3 * max 1 Clog_e
    let Bs : ℝ := CS * (1 + √((k : ℝ) / a)) * a ^ 2 * MΦ
    let Be : ℝ := CE * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * MΦ)
    (ζ_re / v₀) * (3 * (Real.log (max 1 (Bs / A_sc)) + Real.log (max 1 cj⁻¹) +
        3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0_xi - Real.log c_w8))) +
      ζ_re * (3 * (Real.log (max 1 (Be / A_sc)) + Real.log (max 1 cj⁻¹) + 3 * (C0_xi + 1))) ≤
      Cfar_raw * (ζ_re / v₀) * Real.log a := by
  intro Cq C0_xi c_w8 Clog_s Clog_e Cfar_raw Bs Be
  have hπ := Real.pi_pos; have hξ := xiStar_pos; have hq0_pos := q0_pos
  have ha_ge1 : 1 ≤ a := by linarith only [ha100]
  have ha_pos : 0 < a := by linarith only [ha100]
  have hlog0 : 0 ≤ Real.log a := by linarith only [hlog1]
  have hCq_pos : 0 < Cq := by positivity
  have hcw8_pos : 0 < c_w8 := lt_min zero_lt_one (by positivity)
  have hk_r : (k : ℝ) ≤ (Cstar + 1) * Real.log a := by
    have h1 : (k : ℝ) ≤ (airyKn Cstar a : ℝ) := by exact_mod_cast hk_le
    have h2 : (airyKn Cstar a : ℝ) < Cstar * Real.log a + 1 := by
      unfold airyKn; exact Nat.ceil_lt_add_one (by positivity)
    nlinarith only [h1, h2, hlog1]
  have hq0_k : q0⁻¹ ^ k ≤ a ^ Cq := by
    have hq0_eq : q0⁻¹ = Real.exp (π / xiStar) := by unfold q0; rw [← Real.exp_neg, neg_neg]
    rw [hq0_eq, ← Real.exp_nat_mul, Real.rpow_def_of_pos ha_pos]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hk_r (by positivity : 0 ≤ π / xiStar)
    dsimp only [Cq]; linarith only [h1]
  have ha4 : a ^ (2 : ℕ) / a ^ (-(2 : ℝ)) = a ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha_pos]; norm_num
  have hne1 : a ^ (-(2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  have hne2 : MΦ ≠ 0 := hMΦ_pos.ne'
  have hne3 : q0⁻¹ ^ k * airyPrefactor a ≠ 0 := (mul_pos (by positivity) (airyPrefactor_pos ha_pos)).ne'
  have hlog_Bs : Real.log (max 1 (Bs / A_sc)) ≤
      Real.log (max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS))) + (Cq + 4) * Real.log a := by
    have hlog_a : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha_pos).trans (by linarith only [ha_ge1])
    have hka_le : (k : ℝ) / a ≤ Cstar + 1 := by
      rw [div_le_iff₀ ha_pos]; nlinarith only [hk_r, hlog_a, hCstar]
    have hsqrt_k : 1 + √((k : ℝ) / a) ≤ 1 + √(Cstar + 1) := by
      linarith only [Real.sqrt_le_sqrt hka_le]
    have hBs_div : Bs / A_sc = airyPrefactor a * q0⁻¹ ^ k * (CS * (1 + √((k : ℝ) / a))) * a ^ (4 : ℝ) := by
      rw [hA_sc_eq]; dsimp only [Bs]
      set Xk : ℝ := CS * (1 + √((k : ℝ) / a))
      calc Xk * a ^ 2 * MΦ / (a ^ (-(2 : ℝ)) * MΦ / (q0⁻¹ ^ k * airyPrefactor a))
          = airyPrefactor a * q0⁻¹ ^ k * Xk * (a ^ (2 : ℕ) / a ^ (-(2 : ℝ))) := by
            field_simp [hne1, hne2, hne3]
        _ = _ := by rw [ha4]
    have hBs_le : Bs / A_sc ≤ (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS)) * a ^ (Cq + 4) := by
      rw [hBs_div, Real.rpow_add ha_pos]
      have hpref := airyPrefactor_le ha_ge1
      have h1 : airyPrefactor a * q0⁻¹ ^ k * (CS * (1 + √((k : ℝ) / a))) * a ^ (4 : ℝ) ≤
          (airyCV / betaTip) * a ^ Cq * (CS * (1 + √(Cstar + 1))) * a ^ (4 : ℝ) := by
        have hCV := airyCV_pos; have hβ := betaTip_pos
        gcongr
      linarith only [h1]
    have ha_ge_pow : 1 ≤ a ^ (Cq + 4) := Real.one_le_rpow ha_ge1 (by positivity)
    have hmax_le : max 1 (Bs / A_sc) ≤
        max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS)) * a ^ (Cq + 4) := by
      refine max_le ?_ (hBs_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS)) * a ^ (Cq + 4) :=
            mul_le_mul (le_max_left _ _) ha_ge_pow zero_le_one (le_trans zero_le_one (le_max_left _ _))
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (Real.rpow_pos_of_pos ha_pos _).ne',
      Real.log_rpow ha_pos] at hlog
    exact hlog
  have hlog_Be : Real.log (max 1 (Be / A_sc)) ≤
      Real.log (max 1 (airyCV / betaTip * CE)) + (Cq + 9) * Real.log a := by
    have hBe_div : Be / A_sc =
        airyPrefactor a * q0⁻¹ ^ k * CE * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a)) * a ^ (4 : ℝ) := by
      rw [hA_sc_eq]; dsimp only [Be]
      set Xn : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a)
      calc CE * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * MΦ) /
              (a ^ (-(2 : ℝ)) * MΦ / (q0⁻¹ ^ k * airyPrefactor a))
          = airyPrefactor a * q0⁻¹ ^ k * CE * Xn * (a ^ (2 : ℕ) / a ^ (-(2 : ℝ))) := by
            dsimp only [Xn]; field_simp [hne1, hne2, hne3]
        _ = _ := by rw [ha4]
    have hN_le : (N : ℝ) ≤ a := by linarith only [hNμ, (show (0 : ℝ) ≤ μ by positivity)]
    have hμ_le : (μ : ℝ) ≤ a := by linarith only [hNμ, (show (0 : ℝ) ≤ N by positivity)]
    have hlog2a_le : Real.log (2 + a) ≤ a ^ (2 : ℕ) := by
      have h1 : Real.log (2 + a) ≤ 2 + a - 1 := Real.log_le_sub_one_of_pos (by linarith only [ha100])
      nlinarith only [h1, ha100]
    have hpoly_le : (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) ≤ a ^ (5 : ℝ) := by
      have h1 : (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) ≤ a ^ (2 : ℕ) * a * a ^ (2 : ℕ) := by
        have hlog2a_nn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith only [ha100])
        gcongr
      have h2 : a ^ (2 : ℕ) * a * a ^ (2 : ℕ) = a ^ (5 : ℝ) := by
        rw [show a ^ (2 : ℕ) * a * a ^ (2 : ℕ) = a ^ (5 : ℕ) by ring, ← Real.rpow_natCast a 5]
        norm_num
      exact h1.trans_eq h2
    have hBe_le : Be / A_sc ≤ (airyCV / betaTip * CE) * a ^ (Cq + 9) := by
      rw [hBe_div]
      have hpref := airyPrefactor_le ha_ge1
      have h1 : airyPrefactor a * q0⁻¹ ^ k * CE * ((N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a)) * a ^ (4 : ℝ) ≤
          (airyCV / betaTip) * a ^ Cq * CE * a ^ (5 : ℝ) * a ^ (4 : ℝ) := by
        have hCV := airyCV_pos; have hβ := betaTip_pos
        have hlog2a_nn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith only [ha100])
        gcongr
      have hp : a ^ Cq * a ^ (5 : ℝ) * a ^ (4 : ℝ) = a ^ (Cq + 9) := by
        rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]; congr 1; ring
      have h2 : (airyCV / betaTip) * a ^ Cq * CE * a ^ (5 : ℝ) * a ^ (4 : ℝ) =
          (airyCV / betaTip * CE) * a ^ (Cq + 9) := by rw [← hp]; ring
      exact h1.trans_eq h2
    have ha_ge_pow : 1 ≤ a ^ (Cq + 9) := Real.one_le_rpow ha_ge1 (by positivity)
    have hmax_le : max 1 (Be / A_sc) ≤ max 1 (airyCV / betaTip * CE) * a ^ (Cq + 9) := by
      refine max_le ?_ (hBe_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 (airyCV / betaTip * CE) * a ^ (Cq + 9) :=
            mul_le_mul (le_max_left _ _) ha_ge_pow zero_le_one (le_trans zero_le_one (le_max_left _ _))
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (Real.rpow_pos_of_pos ha_pos _).ne',
      Real.log_rpow ha_pos] at hlog
    exact hlog
  have hlog_cj : Real.log (max 1 cj⁻¹) ≤ Real.log (max 1 clo⁻¹) + (1 / 3 : ℝ) * Real.log a := by
    have hinv : cj⁻¹ ≤ clo⁻¹ * a ^ (1 / 3 : ℝ) := by
      have h1 := inv_anti₀ (mul_pos hclo (Real.rpow_pos_of_pos ha_pos _)) hcj_lo
      rw [mul_inv, ← Real.rpow_neg ha_pos.le, neg_neg] at h1; exact h1
    have ha13 : 1 ≤ a ^ (1 / 3 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
    have hmax_le : max 1 cj⁻¹ ≤ max 1 clo⁻¹ * a ^ (1 / 3 : ℝ) := by
      refine max_le ?_ (hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 clo⁻¹ * a ^ (1 / 3 : ℝ) :=
            mul_le_mul (le_max_left _ _) ha13 zero_le_one (le_trans zero_le_one (le_max_left _ _))
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (Real.rpow_pos_of_pos ha_pos _).ne',
      Real.log_rpow ha_pos] at hlog
    exact hlog
  have hlog_v0 : Real.log (max 1 v₀⁻¹) ≤ Real.log (max 1 (4 / clo)) + (1 / 4 : ℝ) * Real.log a := by
    have hinv : v₀⁻¹ ≤ (4 / clo) * a ^ (1 / 4 : ℝ) := by
      have h1 := inv_anti₀ (mul_pos (div_pos hclo (by norm_num)) (Real.rpow_pos_of_pos ha_pos _)) hv₀_lo
      rw [mul_inv, inv_div, ← Real.rpow_neg ha_pos.le, neg_neg] at h1; exact h1
    have ha14 : 1 ≤ a ^ (1 / 4 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
    have hmax_le : max 1 v₀⁻¹ ≤ max 1 (4 / clo) * a ^ (1 / 4 : ℝ) := by
      refine max_le ?_ (hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 (4 / clo) * a ^ (1 / 4 : ℝ) :=
            mul_le_mul (le_max_left _ _) ha14 zero_le_one (le_trans zero_le_one (le_max_left _ _))
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (Real.rpow_pos_of_pos ha_pos _).ne',
      Real.log_rpow ha_pos] at hlog
    exact hlog
  have hC0_nn : 0 ≤ C0_xi := div_nonneg (Real.log_nonneg (by
    have : 1 ≤ √(1 + aOfBt xiStar) := Real.one_le_sqrt.2 (by linarith only [aOfBt_nonneg xiStar])
    linarith only [this])) hπ.le
  have hlog_cw_np : Real.log c_w8 ≤ 0 := Real.log_nonpos hcw8_pos.le (min_le_left _ _)
  have hs_const_nn : 0 ≤ Real.log (max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS))) +
      Real.log (max 1 clo⁻¹) + 3 * Real.log (max 1 (4 / clo)) + (120 + 9 * C0_xi - Real.log c_w8) := by
    have h1 : 0 ≤ Real.log (max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS))) := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ Real.log (max 1 clo⁻¹) := Real.log_nonneg (le_max_left _ _)
    have h3 : 0 ≤ Real.log (max 1 (4 / clo)) := Real.log_nonneg (le_max_left _ _)
    linarith only [h1, h2, h3, hC0_nn, hlog_cw_np]
  have hs_inner : Real.log (max 1 (Bs / A_sc)) + Real.log (max 1 cj⁻¹) +
      3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0_xi - Real.log c_w8) ≤
      max 1 Clog_s * Real.log a := by
    have hle1 : Real.log (max 1 (Bs / A_sc)) + Real.log (max 1 cj⁻¹) +
        3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0_xi - Real.log c_w8) ≤
        (Real.log (max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS))) +
          Real.log (max 1 clo⁻¹) + 3 * Real.log (max 1 (4 / clo)) +
          (120 + 9 * C0_xi - Real.log c_w8)) * Real.log a +
        ((Cq + 4) + 1 / 3 + 3 * (1 / 4)) * Real.log a := by
      nlinarith only [hlog_Bs, hlog_cj, hlog_v0, hs_const_nn, hlog1]
    have hle2 : (Real.log (max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS))) +
          Real.log (max 1 clo⁻¹) + 3 * Real.log (max 1 (4 / clo)) +
          (120 + 9 * C0_xi - Real.log c_w8)) * Real.log a +
        ((Cq + 4) + 1 / 3 + 3 * (1 / 4)) * Real.log a = Clog_s * Real.log a := by
      dsimp only [Clog_s]; ring
    rw [hle2] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Clog_s) hlog0)
  have he_const_nn : 0 ≤ Real.log (max 1 (airyCV / betaTip * CE)) +
      Real.log (max 1 clo⁻¹) + 3 * (C0_xi + 1) := by
    have h1 : 0 ≤ Real.log (max 1 (airyCV / betaTip * CE)) := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ Real.log (max 1 clo⁻¹) := Real.log_nonneg (le_max_left _ _)
    linarith only [h1, h2, hC0_nn]
  have he_inner : Real.log (max 1 (Be / A_sc)) + Real.log (max 1 cj⁻¹) +
      3 * (C0_xi + 1) ≤ max 1 Clog_e * Real.log a := by
    have hle1 : Real.log (max 1 (Be / A_sc)) + Real.log (max 1 cj⁻¹) +
        3 * (C0_xi + 1) ≤
        (Real.log (max 1 (airyCV / betaTip * CE)) + Real.log (max 1 clo⁻¹) + 3 * (C0_xi + 1)) * Real.log a +
        ((Cq + 9) + 1 / 3) * Real.log a := by
      nlinarith only [hlog_Be, hlog_cj, he_const_nn, hlog1]
    have hle2 : (Real.log (max 1 (airyCV / betaTip * CE)) + Real.log (max 1 clo⁻¹) + 3 * (C0_xi + 1)) * Real.log a +
        ((Cq + 9) + 1 / 3) * Real.log a = Clog_e * Real.log a := by
      dsimp only [Clog_e]; ring
    rw [hle2] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Clog_e) hlog0)
  have hζ_le_div : ζ_re ≤ ζ_re / v₀ := (le_div_iff₀ hv₀_pos).2 (by nlinarith only [hζ_re_pos, hv₀_lt1])
  have hs_bd : (ζ_re / v₀) * (3 * (Real.log (max 1 (Bs / A_sc)) + Real.log (max 1 cj⁻¹) +
      3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0_xi - Real.log c_w8))) ≤
      (ζ_re / v₀) * (3 * (max 1 Clog_s * Real.log a)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_inner (by norm_num : (0 : ℝ) ≤ 3))
      (div_nonneg hζ_re_pos.le hv₀_pos.le)
  have he_bd : ζ_re * (3 * (Real.log (max 1 (Be / A_sc)) + Real.log (max 1 cj⁻¹) +
      3 * (C0_xi + 1))) ≤ (ζ_re / v₀) * (3 * (max 1 Clog_e * Real.log a)) :=
    mul_le_mul hζ_le_div (mul_le_mul_of_nonneg_left he_inner (by norm_num : (0 : ℝ) ≤ 3))
      (by have hl1 := Real.log_nonneg (le_max_left 1 (Be / A_sc))
          have hl2 := Real.log_nonneg (le_max_left 1 cj⁻¹)
          linarith only [hl1, hl2, hC0_nn])
      (div_nonneg hζ_re_pos.le hv₀_pos.le)
  dsimp only [Cfar_raw]
  linarith only [hs_bd, he_bd]

/-- Final exponentiation and error-factor assembly for `spinZ_L7_eqL41` (`eq:L41`). -/
private lemma eqL41_final_assemble
    {a K2 clo chi Cw Cfar_raw Cdist Lsqrt v₀ MΦ A_sc cj : ℝ} {z ζ : ℂ}
    {R_row U_harm L_re V_pot F_hat J_near I_RHS Pq : ℝ}
    (ha_pos : 0 < a) (ha_ge1 : 1 ≤ a) (hlog0 : 0 ≤ Real.log a) (hlog1 : 1 ≤ Real.log a)
    (hK2 : 0 < K2) (hclo : 0 < clo) (hchi : 0 < chi) (hCw : 0 < Cw)
    (hCw_half : Cw * a ^ (-(1 / 2 : ℝ)) ≤ 1 / 2)
    (hCfar_pos : 0 < Cfar_raw)
    (hCdist_eq : Cdist = (Cfar_raw * (2 * chi / clo) * √K2) * (208 : ℝ) ^ (4 / 3 : ℝ) +
        12 * Cw + 4 * chi * √K2 + 1)
    (h4Cdist13 : (4 * Cdist) ^ 13 ≤ a)
    (hsqrtL_pos : 0 < Lsqrt) (hLsqrt_rpow : Lsqrt = a ^ (1 / 12 : ℝ))
    (hv₀_lt1 : v₀ < 1) (hv₀_le_half : v₀ ≤ 1 / 2)
    (hMΦ_pos : 0 < MΦ) (hPq_pos : 0 < Pq)
    (hA_sc_pos : 0 < A_sc) (hA_sc_eq : A_sc = a ^ (-(2 : ℝ)) * MΦ / Pq)
    (hcj_pos : 0 < cj) (hcj_hi : cj ≤ chi * a ^ (-(1 / 3 : ℝ)))
    (hzim : 0 < z.im) (hz_norm_log : ‖z‖ ≤ √K2 * (Real.log a) ^ (1 / 3 : ℝ))
    (h8_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 24 : ℝ))
    (hζ_re_pos : 0 < ζ.re) (hζ_le_v0_half : ‖ζ‖ ≤ v₀ / 2)
    (hζ_norm_le : ‖ζ‖ ≤ 2 * cj * ‖z‖)
    (hζ_norm_rat : |‖ζ‖ / (cj * ‖z‖) - 1| ≤ Cw * a ^ (-(1 / 2 : ℝ)))
    (hζ_re_v0_le : ζ.re / v₀ ≤ (2 * chi / clo) * (z.im / Lsqrt))
    (hR_pos : 0 < R_row)
    (hF_hat_eq : F_hat = Pq * Real.exp (12 * a * L_re) * R_row)
    (hpot_eq : 12 * a * L_re + a * U_harm = V_pot)
    (hJ_nn : 0 ≤ J_near) (hI_RHS_nn : 0 ≤ I_RHS)
    (hlog_main : Real.log (‖ζ / ((cj : ℂ) * (1 + ζ))‖ * R_row / A_sc) - a * U_harm ≤
        Real.log (J_near + (1 - ∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v)) +
          Cfar_raw * (ζ.re / v₀) * Real.log a)
    (hJ_near_le : J_near ≤ (1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ) * I_RHS)
    (h1m_le : 1 - (∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v) ≤
        (16 / π) * (2 * chi / clo) * (z.im / Lsqrt)) :
    ‖z‖ * F_hat ≤ (1 + (20 * Cdist) * a ^ (-(1 / 13 : ℝ))) * Real.exp V_pot *
      (I_RHS + (64 / π * (2 * chi / clo)) * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt)) := by
  have hπ := Real.pi_pos
  have hCdist_pos : 0 < Cdist := by rw [hCdist_eq]; positivity
  set E_far : ℝ := Cfar_raw * (ζ.re / v₀) * Real.log a
  set δ : ℝ := a ^ (-(1 / 13 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos ha_pos _
  have hCdist_δ : Cdist * δ ≤ 1 / 4 := by
    have h3 : 4 * Cdist ≤ a ^ (1 / 13 : ℝ) := by
      calc 4 * Cdist = ((4 * Cdist) ^ 13) ^ (1 / 13 : ℝ) := by
            rw [← Real.rpow_natCast _ 13, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 13 : ℝ) := Real.rpow_le_rpow (by positivity) h4Cdist13 (by norm_num)
    dsimp only [δ]
    rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
    linarith only [h3]
  have hE_far_le : E_far ≤ Cdist * δ := by
    have hlog208 : Real.log a ≤ 208 * a ^ (1 / 208 : ℝ) := by
      have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 208); linarith only [this]
    have hlog43 : (Real.log a) ^ (4 / 3 : ℝ) ≤ (208 : ℝ) ^ (4 / 3 : ℝ) * a ^ (1 / 156 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog208 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1; exact h1
    have hlog_prod : (Real.log a) ^ (1 / 3 : ℝ) * Real.log a = (Real.log a) ^ (4 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log a)]
      rw [← Real.rpow_add (by linarith only [hlog1])]; norm_num
    have ha_exp : a ^ (1 / 156 : ℝ) / Lsqrt = δ := by
      rw [hLsqrt_rpow, ← Real.rpow_sub ha_pos]; dsimp only [δ]; norm_num
    have hzim_le : z.im ≤ √K2 * (Real.log a) ^ (1 / 3 : ℝ) :=
      (Complex.im_le_norm z).trans hz_norm_log
    have h1 : (z.im / Lsqrt) * Real.log a ≤ √K2 * (208 : ℝ) ^ (4 / 3 : ℝ) * δ := by
      calc (z.im / Lsqrt) * Real.log a
          ≤ ((√K2 * (Real.log a) ^ (1 / 3 : ℝ)) / Lsqrt) * Real.log a := by gcongr
        _ = √K2 * ((Real.log a) ^ (1 / 3 : ℝ) * Real.log a) / Lsqrt := by ring
        _ = √K2 * (Real.log a) ^ (4 / 3 : ℝ) / Lsqrt := by rw [hlog_prod]
        _ ≤ √K2 * ((208 : ℝ) ^ (4 / 3 : ℝ) * a ^ (1 / 156 : ℝ)) / Lsqrt := by gcongr
        _ = √K2 * (208 : ℝ) ^ (4 / 3 : ℝ) * (a ^ (1 / 156 : ℝ) / Lsqrt) := by ring
        _ = √K2 * (208 : ℝ) ^ (4 / 3 : ℝ) * δ := by rw [ha_exp]
    have hCdist_ge : Cfar_raw * (2 * chi / clo) * √K2 * (208 : ℝ) ^ (4 / 3 : ℝ) ≤ Cdist := by
      rw [hCdist_eq]
      have h4chi_nn : 0 ≤ 4 * chi * √K2 := by positivity
      linarith only [hCw, h4chi_nn]
    calc E_far = Cfar_raw * (ζ.re / v₀) * Real.log a := rfl
      _ ≤ Cfar_raw * ((2 * chi / clo) * (z.im / Lsqrt)) * Real.log a := by gcongr
      _ = Cfar_raw * (2 * chi / clo) * ((z.im / Lsqrt) * Real.log a) := by ring
      _ ≤ Cfar_raw * (2 * chi / clo) * (√K2 * (208 : ℝ) ^ (4 / 3 : ℝ) * δ) := by gcongr
      _ = (Cfar_raw * (2 * chi / clo) * √K2 * (208 : ℝ) ^ (4 / 3 : ℝ)) * δ := by ring
      _ ≤ Cdist * δ := mul_le_mul_of_nonneg_right hCdist_ge hδ_pos.le
  set m_near : ℝ := ∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v
  have hm_lt1 : m_near < 1 := by
    have hfar_pos : 0 < ∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s := by
      have hke_int1 : IntegrableOn (foldedEdgeKernel ζ) (Ioo 0 1) := by
        have hmeas : AEStronglyMeasurable (foldedEdgeKernel ζ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (continuousOn_foldedEdgeKernel hζ_re_pos).aestronglyMeasurable measurableSet_Ioo
        refine (integrableOn_const (C := 8 * ζ.re / π) (by simp)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (foldedEdgeKernel_nonneg hζ_re_pos.le s)]
        exact foldedEdgeKernel_le_small hζ_re_pos (hζ_le_v0_half.trans (by linarith only [hv₀_le_half])) hs.1 hs.2
      exact setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun s => foldedEdgeKernel_nonneg hζ_re_pos.le s) hke_int1 |>.2 (by
          have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (foldedEdgeKernel ζ) ∩ Ioo 0 1 := by
            intro s hs
            refine ⟨ne_of_gt ?_, hs⟩
            unfold foldedEdgeKernel poissonKernel
            have hs0 : 0 < s := hs.1
            positivity
          calc (0 : ENNReal) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
            _ ≤ volume (Function.support (foldedEdgeKernel ζ) ∩ Ioo 0 1) := measure_mono hsub)
    have hks_int1 : IntegrableOn (foldedSlitKernel ζ) (Ioo 0 1) :=
      ((continuous_foldedSlitKernel hζ_re_pos).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hm_le_all : m_near ≤ ∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v :=
      setIntegral_mono_set hks_int1 (Eventually.of_forall fun v => foldedSlitKernel_nonneg hζ_re_pos.le v)
        (Eventually.of_forall (Ioo_subset_Ioo le_rfl hv₀_lt1.le))
    have hmass1 := (slitHarmonicMass_add_edge hζ_re_pos).2.2
    unfold slitHarmonicMass at hmass1
    linarith only [hm_le_all, hmass1, hfar_pos]
  have hJm_pos : 0 < J_near + (1 - m_near) := by linarith only [hJ_nn, hm_lt1]
  have hφb_pos : 0 < ‖ζ / ((cj : ℂ) * (1 + ζ))‖ :=
    norm_pos_iff.2 (div_ne_zero (fun h0 => by rw [h0] at hζ_re_pos; simp at hζ_re_pos)
      (mul_ne_zero (by exact_mod_cast hcj_pos.ne') (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith only [this, hζ_re_pos])))
  have hexp_main : ‖ζ / ((cj : ℂ) * (1 + ζ))‖ * R_row / A_sc ≤
      Real.exp (a * U_harm) * Real.exp E_far * (J_near + (1 - m_near)) := by
    have h1 := Real.exp_le_exp.2 hlog_main
    rw [Real.exp_sub, Real.exp_add,
      Real.exp_log (div_pos (mul_pos hφb_pos hR_pos) hA_sc_pos),
      Real.exp_log hJm_pos] at h1
    have h2 := (div_le_iff₀ (Real.exp_pos _)).1 h1
    linarith only [h2]
  have ha_half_le_δ : a ^ (-(1 / 2 : ℝ)) ≤ δ :=
    Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
  have ha_724_le_δ : a ^ (-(7 / 24 : ℝ)) ≤ δ :=
    Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
  have hratio_φ : ‖z‖ / ‖ζ / ((cj : ℂ) * (1 + ζ))‖ ≤ (1 + Cdist * δ) * (1 + Cdist * δ) := by
    have hζ_ne : ‖ζ‖ ≠ 0 := (norm_pos_iff.2 (fun h0 => by rw [h0] at hζ_re_pos; simp at hζ_re_pos)).ne'
    have h1z_ne : ‖(1 : ℂ) + ζ‖ ≠ 0 := (norm_pos_iff.2 (fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith only [this, hζ_re_pos])).ne'
    have heq : ‖z‖ / ‖ζ / ((cj : ℂ) * (1 + ζ))‖ = (cj * ‖z‖ / ‖ζ‖) * ‖(1 : ℂ) + ζ‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcj_pos.le]
      field_simp [hζ_ne, hcj_pos.ne', h1z_ne]
    rw [heq]
    have hpart1 : cj * ‖z‖ / ‖ζ‖ ≤ 1 + Cdist * δ := by
      have hlo : 1 - Cw * a ^ (-(1 / 2 : ℝ)) ≤ ‖ζ‖ / (cj * ‖z‖) := by
        linarith only [(abs_le.1 hζ_norm_rat).1]
      have h1m_pos : 0 < 1 - Cw * a ^ (-(1 / 2 : ℝ)) := by linarith only [hCw_half]
      have hinv := inv_anti₀ h1m_pos hlo
      rw [inv_div] at hinv
      have hinv_le : (1 - Cw * a ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 1 + 2 * Cw * a ^ (-(1 / 2 : ℝ)) := by
        rw [inv_le_iff_one_le_mul₀' h1m_pos]
        have hε_nn : 0 ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by positivity
        nlinarith only [hCw_half, hε_nn]
      have h2Cw : 2 * Cw ≤ Cdist := by
        rw [hCdist_eq]
        have ht1 : 0 ≤ (Cfar_raw * (2 * chi / clo) * √K2) * (208 : ℝ) ^ (4 / 3 : ℝ) := by positivity
        have ht2 : 0 ≤ 4 * chi * √K2 := by positivity
        linarith only [ht1, ht2, hCw]
      calc cj * ‖z‖ / ‖ζ‖ ≤ 1 + 2 * Cw * a ^ (-(1 / 2 : ℝ)) := hinv.trans hinv_le
        _ ≤ 1 + Cdist * δ := by nlinarith only [h2Cw, ha_half_le_δ, hCw, hδ_pos]
    have hpart2 : ‖(1 : ℂ) + ζ‖ ≤ 1 + Cdist * δ := by
      have htri : ‖(1 : ℂ) + ζ‖ ≤ 1 + ‖ζ‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) ζ
      have hp724 : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 24 : ℝ) = a ^ (-(7 / 24 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hζ_sm : ‖ζ‖ ≤ 4 * chi * √K2 * δ := by
        calc ‖ζ‖ ≤ 2 * cj * ‖z‖ := hζ_norm_le
          _ ≤ 2 * (chi * a ^ (-(1 / 3 : ℝ))) * (√K2 * (2 * a ^ (1 / 24 : ℝ))) := by
              gcongr
              exact hz_norm_log.trans (mul_le_mul_of_nonneg_left h8_13 (by positivity))
          _ = 4 * chi * √K2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 24 : ℝ)) := by ring
          _ = 4 * chi * √K2 * a ^ (-(7 / 24 : ℝ)) := by rw [hp724]
          _ ≤ 4 * chi * √K2 * δ := by gcongr
      have h4chi : 4 * chi * √K2 ≤ Cdist := by
        rw [hCdist_eq]
        have ht1 : 0 ≤ (Cfar_raw * (2 * chi / clo) * √K2) * (208 : ℝ) ^ (4 / 3 : ℝ) := by positivity
        linarith only [ht1, hCw]
      linarith only [htri, hζ_sm, mul_le_mul_of_nonneg_right h4chi hδ_pos.le]
    exact mul_le_mul hpart1 hpart2 (norm_nonneg _) (by positivity)
  have hexp_Efar : Real.exp E_far ≤ 1 + 2 * (Cdist * δ) := by
    have h1 : Real.exp E_far ≤ Real.exp (Cdist * δ) := Real.exp_le_exp.2 hE_far_le
    have ht_nn : 0 ≤ Cdist * δ := by positivity
    have h2 : 1 - Cdist * δ ≤ Real.exp (-(Cdist * δ)) := by
      have := Real.add_one_le_exp (-(Cdist * δ)); linarith only [this]
    rw [Real.exp_neg] at h2
    have h3 : Real.exp (Cdist * δ) ≤ (1 - Cdist * δ)⁻¹ := by
      rw [← inv_inv (Real.exp (Cdist * δ))]
      exact inv_anti₀ (by linarith only [hCdist_δ]) h2
    have h4 : (1 - Cdist * δ)⁻¹ ≤ 1 + 2 * (Cdist * δ) := by
      rw [inv_le_iff_one_le_mul₀' (by linarith only [hCdist_δ])]
      nlinarith only [hCdist_δ, ht_nn]
    exact h1.trans (h3.trans h4)
  have h12Cw : 1 + 12 * Cw * a ^ (-(1 / 2 : ℝ)) ≤ 1 + Cdist * δ := by
    have hle : 12 * Cw ≤ Cdist := by
      rw [hCdist_eq]
      have ht1 : 0 ≤ (Cfar_raw * (2 * chi / clo) * √K2) * (208 : ℝ) ^ (4 / 3 : ℝ) := by positivity
      have ht2 : 0 ≤ 4 * chi * √K2 := by positivity
      linarith only [ht1, ht2]
    nlinarith only [hle, ha_half_le_δ, hCw, hδ_pos]
  set C₂ : ℝ := 64 / π * (2 * chi / clo)
  have hbracket : a ^ (-(2 : ℝ)) * MΦ * (J_near + (1 - m_near)) ≤
      (1 + Cdist * δ) * (I_RHS + C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt)) := by
    have hJ1 : a ^ (-(2 : ℝ)) * MΦ * J_near ≤ (1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) * I_RHS := by
      have h1 := mul_le_mul_of_nonneg_left hJ_near_le (show 0 ≤ a ^ (-(2 : ℝ)) * MΦ by positivity)
      have hcan : a ^ (-(2 : ℝ)) * MΦ * ((1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ) * I_RHS) =
          (1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) * I_RHS := by
        field_simp [(show a ^ (-(2 : ℝ)) * MΦ ≠ 0 by positivity)]
      linarith only [h1, hcan]
    have hM1 : a ^ (-(2 : ℝ)) * MΦ * (1 - m_near) ≤ C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt) := by
      have h1 := mul_le_mul_of_nonneg_left h1m_le (show 0 ≤ a ^ (-(2 : ℝ)) * MΦ by positivity)
      have h16_64 : (16 / π) * (2 * chi / clo) ≤ C₂ := by
        dsimp only [C₂]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hπ.le) (by positivity)
      calc a ^ (-(2 : ℝ)) * MΦ * (1 - m_near)
          ≤ a ^ (-(2 : ℝ)) * MΦ * ((16 / π) * (2 * chi / clo) * (z.im / Lsqrt)) := h1
        _ ≤ a ^ (-(2 : ℝ)) * MΦ * (C₂ * (z.im / Lsqrt)) := by gcongr
        _ = C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt) := by ring
    have hJ2 : a ^ (-(2 : ℝ)) * MΦ * J_near ≤ (1 + Cdist * δ) * I_RHS :=
      hJ1.trans (mul_le_mul_of_nonneg_right h12Cw hI_RHS_nn)
    have hM2 : a ^ (-(2 : ℝ)) * MΦ * (1 - m_near) ≤
        (1 + Cdist * δ) * (C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt)) := by
      have hnn : 0 ≤ C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt) := by positivity
      have h1le : 1 ≤ 1 + Cdist * δ := by linarith only [hCdist_pos, hδ_pos, mul_pos hCdist_pos hδ_pos]
      exact hM1.trans (le_mul_of_one_le_left hnn h1le)
    linarith only [hJ2, hM2]
  have hprod_C1 : (1 + Cdist * δ) * (1 + Cdist * δ) * (1 + 2 * (Cdist * δ)) * (1 + Cdist * δ) ≤
      1 + (20 * Cdist) * δ := by
    set t := Cdist * δ
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 4 := hCdist_δ
    have h1 : (1 + t) * (1 + t) * (1 + 2 * t) * (1 + t) =
        1 + 5 * t + 9 * t ^ 2 + 7 * t ^ 3 + 2 * t ^ 4 := by ring
    have ht2 : t ^ 2 ≤ t / 4 := by nlinarith only [ht0, ht1]
    have ht3 : t ^ 3 ≤ t / 4 := by nlinarith only [ht0, ht1, ht2]
    have ht4 : t ^ 4 ≤ t / 4 := by nlinarith only [ht0, ht1, ht3]
    nlinarith only [h1, ht0, ht2, ht3, ht4]
  have hpot_exp : Real.exp (12 * a * L_re) * Real.exp (a * U_harm) = Real.exp V_pot := by
    rw [← Real.exp_add, hpot_eq]
  have hlhs_eq : ‖z‖ * F_hat =
      (‖z‖ / ‖ζ / ((cj : ℂ) * (1 + ζ))‖) * (a ^ (-(2 : ℝ)) * MΦ) *
        Real.exp (12 * a * L_re) * (‖ζ / ((cj : ℂ) * (1 + ζ))‖ * R_row / A_sc) := by
    rw [hF_hat_eq, hA_sc_eq]
    set Φn : ℝ := ‖ζ / ((cj : ℂ) * (1 + ζ))‖
    set AM : ℝ := a ^ (-(2 : ℝ)) * MΦ
    have hne1 : Φn ≠ 0 := hφb_pos.ne'
    have hne2 : AM ≠ 0 := by dsimp only [AM]; positivity
    have hne3 : Pq ≠ 0 := hPq_pos.ne'
    field_simp [hne1, hne2, hne3]
  rw [hlhs_eq]
  calc (‖z‖ / ‖ζ / ((cj : ℂ) * (1 + ζ))‖) * (a ^ (-(2 : ℝ)) * MΦ) *
        Real.exp (12 * a * L_re) * (‖ζ / ((cj : ℂ) * (1 + ζ))‖ * R_row / A_sc)
      ≤ (‖z‖ / ‖ζ / ((cj : ℂ) * (1 + ζ))‖) * (a ^ (-(2 : ℝ)) * MΦ) *
        Real.exp (12 * a * L_re) * (Real.exp (a * U_harm) * Real.exp E_far * (J_near + (1 - m_near))) := by
        gcongr
    _ = ((‖z‖ / ‖ζ / ((cj : ℂ) * (1 + ζ))‖) * Real.exp E_far) *
        (Real.exp (12 * a * L_re) * Real.exp (a * U_harm)) *
        (a ^ (-(2 : ℝ)) * MΦ * (J_near + (1 - m_near))) := by ring
    _ = ((‖z‖ / ‖ζ / ((cj : ℂ) * (1 + ζ))‖) * Real.exp E_far) * Real.exp V_pot *
        (a ^ (-(2 : ℝ)) * MΦ * (J_near + (1 - m_near))) := by rw [hpot_exp]
    _ ≤ (((1 + Cdist * δ) * (1 + Cdist * δ)) * (1 + 2 * (Cdist * δ))) * Real.exp V_pot *
        ((1 + Cdist * δ) * (I_RHS + C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt))) := by gcongr
    _ = ((1 + Cdist * δ) * (1 + Cdist * δ) * (1 + 2 * (Cdist * δ)) * (1 + Cdist * δ)) *
        Real.exp V_pot * (I_RHS + C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt)) := by ring
    _ ≤ (1 + (20 * Cdist) * δ) * Real.exp V_pot *
        (I_RHS + C₂ * a ^ (-(2 : ℝ)) * MΦ * (z.im / Lsqrt)) := by gcongr

/-- **Unfolded Poisson bound (`eq:L41`, `spinnotes:L7` lines 887–976):**
uniformly for `a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`,
`j ≤ J_2(a)`, `k ≤ K_n(a)`, and `z ∈ ℍ` (`0 < z.im`) with `‖z‖² ≤ K₂ (log a)^{2/3}`,
there exist critical-slit witnesses `(Em, E, S)` (depending only on `(a, j)`, satisfying both
`CriticalSlitWitness` for `eq:L34` and `CircleData`) such that the near-slit integrand is
integrable on `(-√L_n, √L_n)` and
`‖z‖ · ‖\widehat{\mathcal F}^{(k)}_{n,j}(-z²)‖ ≤ (1 + C₁ a^{-1/13}) e^{V_j(-z²)} [∫_{-√L_n}^{√L_n} P_y(x - t) |t| ‖\widehat{\mathcal F}^{(k)}_{n,j}(-t²)‖ dt + C₂ a^{-2} M[Φ] y / √L_n]`. -/
theorem spinZ_L7_eqL41 (E_enc : SpinZEnclosures) {K2 C1 Cstar : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C₁ C₂ v₁ Ccap KS KE : ℝ,
      100 ≤ a₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧ 0 < KS ∧ 0 < KE ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ}, j ≤ airyJ2 C1 Cstar a →
        let Δ := (j : ℝ) / (2 * a)
        ∃ Em E S : ℝ → ℝ, CriticalSlitCircleWitness Δ v₁ Ccap KS KE Em E S ∧
          ∀ {N μ k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → k ≤ airyKn Cstar a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {z : ℂ}, 0 < z.im → ‖z‖ ^ 2 ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
            IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
              ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-√(airyLn a)) (√(airyLn a))) ∧
            ‖z‖ * ‖airyFHat a Φ N μ j k (-z ^ 2)‖ ≤
              (1 + C₁ * a ^ (-(1 / 13 : ℝ))) * Real.exp (airyPotV a Δ E S (-z ^ 2)) *
                ((∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
                    poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) +
                  C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                    (z.im / √(airyLn a))) := by
  obtain ⟨v₁, Ccap, KS, KE, hv₁, hv₁h, hCcap, hKS, hKE, hWit⟩ :=
    critical_slit_circle_witnesses E_enc
  obtain ⟨CE, hCE, hEdge_bd⟩ := edgeRow_bound E_enc.k1_pos
  obtain ⟨CS, hCS, hSlit_bd⟩ := slitRow_bound E_enc.k1_pos (bt_lo := xiStar / 2) (by linarith [xiStar_pos])
  obtain ⟨a₁, CJ, ha₁2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  obtain ⟨Cw_div, hCw_div, hW_div⟩ := unfoldedW_divided_difference
  obtain ⟨Cw_re, hCw_re, hW_re⟩ := unfoldedW_re_sub_le
  obtain ⟨ρw, hρw, hρw_le, hW_eq⟩ := unfoldedW_eq_airyZeta
  obtain ⟨ρv, Cv, hρv, hCv, hV_facts⟩ := unfoldedVMap_real_facts
  obtain ⟨clo, chi, hclo, hchi, hcj_bds⟩ := airyCj_bounds
  have hαC := airyScaleConst_pos; have hξ := xiStar_pos; have hπ := Real.pi_pos
  set Cw : ℝ := max (max Cw_div Cw_re) Cv
  have hCw : 0 < Cw := lt_of_lt_of_le hCw_div ((le_max_left _ _).trans (le_max_left _ _))
  set δm : ℝ := min (xiStar ^ 2 / 2) (1 / 20000)
  have hδm_pos : 0 < δm := lt_min (by positivity) (by norm_num)
  set ρm : ℝ := min (min ρw ρv) (min (unfoldedRq / airyScaleConst) (1 / (8 * Cw)))
  have hρm_pos : 0 < ρm := lt_min (lt_min hρw hρv) (lt_min (div_pos unfoldedRq_pos hαC) (by positivity))
  -- Polynomial exponent for `q_0^{-k} ≤ a^{C_q}` when `k ≤ ⌈C_* log a⌉`
  set Cq : ℝ := (Cstar + 1) * (π / xiStar)
  have hCq_pos : 0 < Cq := by positivity
  -- Constant for `far_slit_log_bound + edge_log_bound`
  set C0_xi : ℝ := Real.log (2 * √(1 + aOfBt xiStar)) / π
  set c_w8 : ℝ := min 1 ((xiStar / 2) ^ 2)
  have hcw8_pos : 0 < c_w8 := lt_min zero_lt_one (by positivity)
  set Clog_s : ℝ := Real.log (max 1 (airyCV / betaTip * ((1 + √(Cstar + 1)) * CS))) + (Cq + 4) +
      Real.log (max 1 clo⁻¹) + 1 / 3 + 3 * (Real.log (max 1 (4 / clo)) + 1 / 4) +
      (120 + 9 * C0_xi - Real.log c_w8)
  set Clog_e : ℝ := Real.log (max 1 (airyCV / betaTip * CE)) + (Cq + 9) +
      Real.log (max 1 clo⁻¹) + 1 / 3 + 3 * (C0_xi + 1)
  set Cfar_raw : ℝ := 3 * max 1 Clog_s + 3 * max 1 Clog_e
  have hCfar_pos : 0 < Cfar_raw := by positivity
  -- Distortion coefficient for `y log a / √L_n ≤ C_dist a^{-1/13}`
  set Cdist : ℝ := (Cfar_raw * (2 * chi / clo) * √K2) * (208 : ℝ) ^ (4 / 3 : ℝ) +
      12 * Cw + 4 * chi * √K2 + 1
  have hCdist_pos : 0 < Cdist := by positivity
  set C₁ : ℝ := 20 * Cdist
  set C₂ : ℝ := 64 / π * (2 * chi / clo)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  -- Choose `a₀` large enough for all asymptotic smallness conditions
  set a₀ : ℝ := max (max (max (max a₁ 100) (Real.exp 1))
      (max ((2 * CJ / δm) ^ 6) ((1 / ρm) ^ 2)))
    (max (max ((16 * K2) ^ 8) ((4 * chi) ^ 4))
      (max ((32 * chi * √K2 / clo) ^ 24) ((4 * Cdist) ^ 13)))
  have ha₀100 : 100 ≤ a₀ :=
    (le_max_right a₁ 100).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨a₀, C₁, C₂, v₁, Ccap, KS, KE, ha₀100, hC₁_pos, hC₂_pos, hv₁, hv₁h, hCcap, hKS, hKE, ?_⟩
  intro a ha j hj Δ
  have ha1 : a₁ ≤ a :=
    ((le_max_left a₁ 100).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have hae : Real.exp 1 ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have ha_ge1 : 1 ≤ a := by linarith only [ha100]
  have ha_pos : 0 < a := by linarith only [ha100]
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith only [hlog1]
  have hΔ0 : 0 ≤ Δ := by positivity
  -- `Δ ≤ δm`
  have hΔ_bd := hJ2 ha1 hj
  have hΔ_le_δm : Δ ≤ δm := by
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith only [this]
    have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have h2 : (2 * CJ / δm) ^ 6 ≤ a := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
    have h3 : 2 * CJ / δm ≤ a ^ (1 / 6 : ℝ) := by
      calc 2 * CJ / δm = ((2 * CJ / δm) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hδm_pos] at h3; linarith only [h3]
    calc Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h4
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ_le_δm.trans (min_le_left _ _)
  have hΔ20k : Δ ≤ 1 / 20000 := hΔ_le_δm.trans (min_le_right _ _)
  obtain ⟨Em, E, S, hW⟩ := hWit Δ hΔ0 hΔ20k
  refine ⟨Em, E, S, hW, ?_⟩
  intro N μ k hN hN1 hμ hNμ hk_le Φ hΦ z hzim hz_bd
  set bt := btOf kappaStar Δ
  have hbt_bds := btOf_kappaStar_bounds hΔ0 hΔx
  have hbt_pos : 0 < bt := by linarith only [hbt_bds.1, hξ]
  have hLn_pos : 0 < airyLn a := by unfold airyLn; positivity
  have hsqrtL_pos : 0 < √(airyLn a) := Real.sqrt_pos.2 hLn_pos
  -- Smallness of `a^{-1/2} = a^{-2/3} L_n ≤ ρm`, `K2 (log a)^{2/3} ≤ L_n`, `v₀ ≍ a^{-1/4}`, `‖w(z)‖ ≤ v₀/2`
  have ha_half_ρm : a ^ (-(1 / 2 : ℝ)) ≤ ρm := by
    have h2 : (1 / ρm) ^ 2 ≤ a := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
    have h3 : 1 / ρm ≤ a ^ (1 / 2 : ℝ) := by
      calc 1 / ρm = ((1 / ρm) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [Real.rpow_neg ha_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos ha_pos _) hρm_pos]
    simpa [one_div] using h3
  have haL_eq : a ^ (-(2 / 3 : ℝ)) * airyLn a = a ^ (-(1 / 2 : ℝ)) := by
    unfold airyLn; rw [← Real.rpow_add ha_pos]; norm_num
  have hK2_le_Ln : K2 * (Real.log a) ^ (2 / 3 : ℝ) ≤ airyLn a := by
    have h16 : Real.log a ≤ 16 * a ^ (1 / 16 : ℝ) := by
      have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 16); linarith only [this]
    have h16_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 16 * a ^ (1 / 24 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 h16 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h16_le : (16 : ℝ) ^ (2 / 3 : ℝ) ≤ 16 := by
        calc (16 : ℝ) ^ (2 / 3 : ℝ) ≤ (16 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 16 := Real.rpow_one 16
      exact h1.trans (mul_le_mul_of_nonneg_right h16_le (by positivity))
    have h2 : (16 * K2) ^ 8 ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ha
    have h3 : 16 * K2 ≤ a ^ (1 / 8 : ℝ) := by
      calc 16 * K2 = ((16 * K2) ^ 8) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    unfold airyLn
    have hp : a ^ (1 / 8 : ℝ) * a ^ (1 / 24 : ℝ) = a ^ (1 / 6 : ℝ) := by rw [← Real.rpow_add ha_pos]; norm_num
    calc K2 * (Real.log a) ^ (2 / 3 : ℝ) ≤ K2 * (16 * a ^ (1 / 24 : ℝ)) :=
          mul_le_mul_of_nonneg_left h16_23 hK2.le
      _ = (16 * K2) * a ^ (1 / 24 : ℝ) := by ring
      _ ≤ a ^ (1 / 8 : ℝ) * a ^ (1 / 24 : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = a ^ (1 / 6 : ℝ) := hp
  have hz_le_Ln : ‖z‖ ^ 2 ≤ airyLn a := hz_bd.trans hK2_le_Ln
  have hz_le_sqrtL : ‖z‖ ≤ √(airyLn a) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]; exact Real.sqrt_le_sqrt hz_le_Ln
  -- Smallness helpers for `a^{-1/2}`
  have hCw_half : Cw * a ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 := by
    have h1 := ha_half_ρm.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc Cw * a ^ (-(1 / 2 : ℝ)) ≤ Cw * (1 / (8 * Cw)) := mul_le_mul_of_nonneg_left h1 hCw.le
      _ = 1 / 8 := by field_simp [hCw.ne']
  have hcj_pos : 0 < airyCj a Δ := airyCj_pos ha_pos hΔ0 hΔx
  have hcj_bd := hcj_bds ha_pos hΔ0 hΔx
  -- Properties of `v₀ = unfoldedVMap a Δ (√L_n)`
  set Lsqrt : ℝ := √(airyLn a) with hLsqrt_def
  set v₀ : ℝ := unfoldedVMap a Δ Lsqrt with hv₀_def
  have haLsqrt_ρv : a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2 ≤ ρv := by
    rw [hLsqrt_def, Real.sq_sqrt hLn_pos.le, haL_eq]
    exact ha_half_ρm.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hv₀_pos, hv₀_slit, hw_L, _, hv₀_rat, _, _, _⟩ := hV_facts ha_pos hΔ0 hΔx hsqrtL_pos haLsqrt_ρv
  have hv₀_bounds : (3 / 4) * airyCj a Δ * Lsqrt ≤ v₀ ∧ v₀ ≤ (5 / 4) * airyCj a Δ * Lsqrt := by
    have h1 := abs_le.1 hv₀_rat
    have hCv_le : Cv * a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2 ≤ 1 / 8 := by
      rw [hLsqrt_def, Real.sq_sqrt hLn_pos.le, mul_assoc, haL_eq]
      have hCvCw : Cv ≤ Cw := le_max_right _ _
      exact (mul_le_mul_of_nonneg_right hCvCw (by positivity)).trans hCw_half
    have hprod : 0 < airyCj a Δ * Lsqrt := mul_pos hcj_pos hsqrtL_pos
    rw [div_sub_one hprod.ne'] at h1
    constructor
    · have := (le_div_iff₀ hprod).1 (show -(1 / 8 : ℝ) ≤ (v₀ - airyCj a Δ * Lsqrt) / (airyCj a Δ * Lsqrt) by
        linarith only [h1.1, hCv_le])
      linarith only [this, hprod]
    · have := (div_le_iff₀ hprod).1 (show (v₀ - airyCj a Δ * Lsqrt) / (airyCj a Δ * Lsqrt) ≤ 1 / 8 by
        linarith only [h1.2, hCv_le])
      linarith only [this, hprod]
  have hLsqrt_rpow : Lsqrt = a ^ (1 / 12 : ℝ) := by
    rw [hLsqrt_def]; unfold airyLn
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha_pos.le]; norm_num
  have hv₀_a_bds : (clo / 4) * a ^ (-(1 / 4 : ℝ)) ≤ v₀ ∧ v₀ ≤ (2 * chi) * a ^ (-(1 / 4 : ℝ)) := by
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 12 : ℝ) = a ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    constructor
    · calc clo / 4 * a ^ (-(1 / 4 : ℝ)) ≤ (3 / 4) * (clo * a ^ (-(1 / 3 : ℝ))) * a ^ (1 / 12 : ℝ) := by
            rw [show (3 / 4) * (clo * a ^ (-(1 / 3 : ℝ))) * a ^ (1 / 12 : ℝ) =
              (3 / 4 * clo) * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 12 : ℝ)) by ring, hp]
            have : 0 ≤ clo * a ^ (-(1 / 4 : ℝ)) := by positivity
            linarith only [this]
        _ ≤ (3 / 4) * airyCj a Δ * Lsqrt := by rw [hLsqrt_rpow]; gcongr; exact hcj_bd.1
        _ ≤ v₀ := hv₀_bounds.1
    · calc v₀ ≤ (5 / 4) * airyCj a Δ * Lsqrt := hv₀_bounds.2
        _ ≤ (5 / 4) * (chi * a ^ (-(1 / 3 : ℝ))) * a ^ (1 / 12 : ℝ) := by rw [hLsqrt_rpow]; gcongr; exact hcj_bd.2
        _ = (5 / 4 * chi) * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 12 : ℝ)) := by ring
        _ = (5 / 4 * chi) * a ^ (-(1 / 4 : ℝ)) := by rw [hp]
        _ ≤ 2 * chi * a ^ (-(1 / 4 : ℝ)) := by
            have : 0 ≤ chi * a ^ (-(1 / 4 : ℝ)) := by positivity
            linarith only [this]
  have hv₀_le_half : v₀ ≤ 1 / 2 := by
    have h2 : (4 * chi) ^ 4 ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ha
    have h3 : 4 * chi ≤ a ^ (1 / 4 : ℝ) := by
      calc 4 * chi = ((4 * chi) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 2 * chi * a ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith only [h3]
    exact hv₀_a_bds.2.trans h4
  have hv₀_lt1 : v₀ < 1 := by linarith only [hv₀_le_half]
  -- Unfolded coordinate `ζ = airyZeta a Δ (-z²) = unfoldedW a Δ z`
  set b : ℂ := airyB a Δ (-z ^ 2) with hb_def
  set ζ : ℂ := airyZeta a Δ (-z ^ 2) with hζ_def
  have hz_ρw : a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ ρw := by
    calc a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ a ^ (-(2 / 3 : ℝ)) * airyLn a :=
          mul_le_mul_of_nonneg_left hz_le_Ln (by positivity)
      _ = a ^ (-(1 / 2 : ℝ)) := haL_eq
      _ ≤ ρm := ha_half_ρm
      _ ≤ ρw := (min_le_left _ _).trans (min_le_left _ _)
  have hz_rho0 : a ^ (-(2 / 3 : ℝ)) * ‖-z ^ 2‖ ≤ airyChartRho0 := by
    rw [norm_neg, norm_pow]; exact hz_ρw.trans hρw_le
  have hb_mem : b ∈ slitStrip bt :=
    airyB_mem_slitStrip ha_pos hΔ0 hΔx hz_rho0 (neg_sq_mem_slitPlane_of_im_pos hzim)
  have hζ_re_pos : 0 < ζ.re := zetaB_re_pos hbt_pos hb_mem
  have hζ_eq_W : unfoldedW a Δ z = ζ := hW_eq ha_pos hΔ0 hΔx hzim hz_ρw
  -- Bounds on `‖ζ‖`, `ζ.re / (airyCj * z.im)`, and `‖ζ‖ ≤ v₀ / 2`
  have hz_rq : (airyScale a / (4 * a)) * ‖z‖ ^ 2 ≤ unfoldedRq := by
    rw [airyScale_div_four_a_eq_const ha_pos, mul_assoc]
    have h1 : a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ unfoldedRq / airyScaleConst := by
      calc a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ a ^ (-(2 / 3 : ℝ)) * airyLn a :=
            mul_le_mul_of_nonneg_left hz_le_Ln (by positivity)
        _ = a ^ (-(1 / 2 : ℝ)) := haL_eq
        _ ≤ ρm := ha_half_ρm
        _ ≤ unfoldedRq / airyScaleConst := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left h1 hαC.le).trans (by rw [mul_div_cancel₀ _ hαC.ne'])
  have hL_rq : (airyScale a / (4 * a)) * Lsqrt ^ 2 ≤ unfoldedRq := by
    rw [airyScale_div_four_a_eq_const ha_pos, mul_assoc, hLsqrt_def, Real.sq_sqrt hLn_pos.le, haL_eq]
    have h1 := ha_half_ρm.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left h1 hαC.le).trans (by rw [mul_div_cancel₀ _ hαC.ne'])
  have hζ_norm_rat : |‖ζ‖ / (airyCj a Δ * ‖z‖) - 1| ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by
    have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hzim; simp at hzim
    have h1 := hW_div ha_pos hΔ0 hΔx hL_rq hz_le_sqrtL (by rw [norm_zero]; exact hsqrtL_pos.le) hz_ne
    have h0 : unfoldedW a Δ 0 = 0 := by unfold unfoldedW; simp
    rw [h0, sub_zero, sub_zero, hζ_eq_W] at h1
    have htri := abs_norm_sub_norm_le (ζ / (-Complex.I * (airyCj a Δ : ℂ) * z)) (1 : ℂ)
    rw [norm_one, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hcj_pos.le] at htri
    have hCw_eq : Cw_div * a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2 ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by
      rw [hLsqrt_def, Real.sq_sqrt hLn_pos.le, mul_assoc, haL_eq]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
    exact htri.trans (h1.trans hCw_eq)
  have hζ_norm_le : ‖ζ‖ ≤ 2 * airyCj a Δ * ‖z‖ := by
    have h1 := (abs_le.1 hζ_norm_rat).2
    have hzn : 0 < airyCj a Δ * ‖z‖ := mul_pos hcj_pos (lt_of_lt_of_le hzim (Complex.im_le_norm z))
    have h2 : ‖ζ‖ / (airyCj a Δ * ‖z‖) ≤ 2 := by linarith only [h1, hCw_half]
    have h3 := (div_le_iff₀ hzn).1 h2
    linarith only [h3]
  have hz_norm_log : ‖z‖ ≤ √K2 * (Real.log a) ^ (1 / 3 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hz_bd
    rw [Real.sqrt_sq (norm_nonneg z), Real.sqrt_mul hK2.le, Real.sqrt_eq_rpow ((Real.log a) ^ _),
      ← Real.rpow_mul hlog0] at h1
    norm_num at h1; exact h1
  have h8 : Real.log a ≤ 8 * a ^ (1 / 8 : ℝ) := by
    have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 8); linarith only [this]
  have h8_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 24 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 h8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    exact h1
  have hζ_le_v0_half : ‖ζ‖ ≤ v₀ / 2 := by
    have h2 : (32 * chi * √K2 / clo) ^ 24 ≤ a :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
    have h3 : 32 * chi * √K2 / clo ≤ a ^ (1 / 24 : ℝ) := by
      calc 32 * chi * √K2 / clo = ((32 * chi * √K2 / clo) ^ 24) ^ (1 / 24 : ℝ) := by
            rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 4 * chi * √K2 * a ^ (-(1 / 24 : ℝ)) ≤ clo / 8 := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hclo] at h3; nlinarith only [h3, hclo]
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 24 : ℝ) = a ^ (-(1 / 4 : ℝ)) * a ^ (-(1 / 24 : ℝ)) := by
      rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]; norm_num
    calc ‖ζ‖ ≤ 2 * airyCj a Δ * ‖z‖ := hζ_norm_le
      _ ≤ 2 * (chi * a ^ (-(1 / 3 : ℝ))) * (√K2 * (2 * a ^ (1 / 24 : ℝ))) := by
          gcongr
          · exact hcj_bd.2
          · exact hz_norm_log.trans (mul_le_mul_of_nonneg_left h8_13 (by positivity))
      _ = 4 * chi * √K2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 24 : ℝ)) := by ring
      _ = (4 * chi * √K2 * a ^ (-(1 / 24 : ℝ))) * a ^ (-(1 / 4 : ℝ)) := by rw [hp]; ring
      _ ≤ (clo / 8) * a ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = ((clo / 4) * a ^ (-(1 / 4 : ℝ))) / 2 := by ring
      _ ≤ v₀ / 2 := div_le_div_of_nonneg_right hv₀_a_bds.1 (by norm_num)
  have hζ_re_le : ζ.re ≤ (5 / 4) * airyCj a Δ * z.im := by
    have h1 := (abs_le.1 (hW_re ha_pos hΔ0 hΔx hz_rq)).2
    rw [hζ_eq_W, abs_of_pos hzim] at h1
    have hcw : Cw_re * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ 1 / 8 := by
      calc Cw_re * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2
          ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * airyLn a) := by
            have hle : Cw_re ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
            calc Cw_re * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2
                = Cw_re * (a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2) := by ring
              _ ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * airyLn a) :=
                  mul_le_mul hle (mul_le_mul_of_nonneg_left hz_le_Ln (by positivity)) (by positivity) hCw.le
        _ = Cw * a ^ (-(1 / 2 : ℝ)) := by rw [haL_eq]
        _ ≤ 1 / 8 := hCw_half
    nlinarith only [h1, hcw, mul_pos hcj_pos hzim]
  have hζ_re_v0_le : ζ.re / v₀ ≤ (2 * chi / clo) * (z.im / Lsqrt) := by
    have h1 : ζ.re / v₀ ≤ ((5 / 4) * airyCj a Δ * z.im) / ((3 / 4) * airyCj a Δ * Lsqrt) :=
      div_le_div₀ (by positivity) hζ_re_le (by positivity) hv₀_bounds.1
    have h2 : ((5 / 4) * airyCj a Δ * z.im) / ((3 / 4) * airyCj a Δ * Lsqrt) =
        (5 / 3) * (z.im / Lsqrt) := by field_simp [hcj_pos.ne', hsqrtL_pos.ne']
    have h3 : (5 / 3 : ℝ) ≤ 2 * chi / clo := by
      have hle : clo ≤ chi := by
        have h := hcj_bd.1.trans hcj_bd.2
        exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos ha_pos _)
      rw [le_div_iff₀ hclo]; linarith only [hle, hclo]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  -- Change of variables on the near slit `v_map : Ioo 0 Lsqrt → Ioo 0 v₀`
  have hV_deriv_pos : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      ∃ v' : ℝ, HasDerivAt (unfoldedVMap a Δ) v' t ∧
        (3 / 4) * airyCj a Δ ≤ v' ∧ v' ≤ (1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ := by
    intro t ht
    have htr : a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) (by positivity)).trans haLsqrt_ρv
    obtain ⟨_, _, _, _, _, v', hv'_d, hv'_bd⟩ := hV_facts ha_pos hΔ0 hΔx ht.1 htr
    have h1 := abs_le.1 hv'_bd
    have hcv : Cv * a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by
      calc Cv * a ^ (-(2 / 3 : ℝ)) * t ^ 2
          ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2) := by
            have hle : Cv ≤ Cw := le_max_right _ _
            have hsq : t ^ 2 ≤ Lsqrt ^ 2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
            calc Cv * a ^ (-(2 / 3 : ℝ)) * t ^ 2 = Cv * (a ^ (-(2 / 3 : ℝ)) * t ^ 2) := by ring
              _ ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2) :=
                  mul_le_mul hle (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity) hCw.le
        _ = Cw * a ^ (-(1 / 2 : ℝ)) := by rw [hLsqrt_def, Real.sq_sqrt hLn_pos.le, haL_eq]
    refine ⟨v', hv'_d, ?_, ?_⟩
    · have hlo : 3 / 4 ≤ v' / airyCj a Δ := by linarith only [h1.1, hcv, hCw_half]
      exact (le_div_iff₀ hcj_pos).1 hlo
    · have hhi : v' / airyCj a Δ ≤ 1 + Cw * a ^ (-(1 / 2 : ℝ)) := by linarith only [h1.2, hcv]
      exact (div_le_iff₀ hcj_pos).1 hhi
  have hV_cont : ContinuousOn (unfoldedVMap a Δ) (Icc 0 Lsqrt) := by
    intro t ht
    have hq_le : ‖(((airyScale a / (4 * a) * t ^ 2 : ℝ) : ℂ))‖ ≤ unfoldedRq := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (div_nonneg (airyScale_pos ha_pos).le (by positivity)) (sq_nonneg t))]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2)
        (div_nonneg (airyScale_pos ha_pos).le (by positivity))).trans hL_rq
    have hgd : DifferentiableAt ℂ (unfoldedG bt) (((airyScale a / (4 * a) * t ^ 2 : ℝ) : ℂ)) :=
      unfoldedG_differentiableAt hΔ0 hΔx hq_le
    have hq_cont : ContinuousAt (fun s : ℝ => (((airyScale a / (4 * a) * s ^ 2 : ℝ) : ℂ))) t :=
      Complex.continuous_ofReal.continuousAt.comp
        (f := fun s : ℝ => airyScale a / (4 * a) * s ^ 2)
        (continuousAt_const.mul (continuousAt_id.pow 2))
    have hcomp : ContinuousAt (fun s : ℝ =>
        (unfoldedG bt (((airyScale a / (4 * a) * s ^ 2 : ℝ) : ℂ))).re) t :=
      Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := unfoldedG bt)
          (f := fun s : ℝ => (((airyScale a / (4 * a) * s ^ 2 : ℝ) : ℂ))) hgd.continuousAt hq_cont)
    unfold unfoldedVMap
    exact ((continuousAt_id.mul continuousAt_const).mul hcomp).continuousWithinAt
  have hV_mono : StrictMonoOn (unfoldedVMap a Δ) (Icc 0 Lsqrt) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Lsqrt) hV_cont fun t ht => ?_
    rw [interior_Icc] at ht
    obtain ⟨v', hv'_d, hv'_lo, _⟩ := hV_deriv_pos t ht
    rw [hv'_d.deriv]; linarith only [hv'_lo, hcj_pos]
  have hV_img : unfoldedVMap a Δ '' Ioo 0 Lsqrt = Ioo 0 v₀ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      have h0 : unfoldedVMap a Δ 0 = 0 := by unfold unfoldedVMap; simp
      exact ⟨h0 ▸ hV_mono ⟨le_rfl, hsqrtL_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
        hV_mono ⟨ht.1.le, ht.2.le⟩ ⟨hsqrtL_pos.le, le_rfl⟩ ht.2⟩
    · intro v hv
      have h0 : unfoldedVMap a Δ 0 = 0 := by unfold unfoldedVMap; simp
      have hmem : v ∈ Ioo (unfoldedVMap a Δ 0) (unfoldedVMap a Δ Lsqrt) := by rw [h0]; exact hv
      exact intermediate_value_Ioo hsqrtL_pos.le hV_cont hmem
  -- Integrability of the near-slit RHS integrand and near-slit density comparison
  have hκ_sub : 0 < kappaStar - 2 * Δ := by unfold kappaStar; nlinarith only [hξ, hΔx]
  have hS_slit := hSlit_bd (j := j) (k := k) ha100 hN hN1 hμ hNμ (by linarith only [hΔ20k]) hκ_sub
    hbt_bds.1 hΦ hW.S_meas hW.S_maj
  obtain ⟨hf_int_v, hf_eq_v⟩ := slitX_change_of_vars hbt_pos.le hS_slit.1
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMΦ_def
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  set A_base : ℝ := aOfBt bt
  have hderiv_within : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      HasDerivWithinAt (unfoldedVMap a Δ) (deriv (unfoldedVMap a Δ) t) (Ioo 0 Lsqrt) t := fun t ht => by
    obtain ⟨v', hv'_d, _, _⟩ := hV_deriv_pos t ht
    rw [hv'_d.deriv]; exact hv'_d.hasDerivWithinAt
  have hderiv_pos_on : ∀ t ∈ Ioo (0 : ℝ) Lsqrt,
      (3 / 4) * airyCj a Δ ≤ deriv (unfoldedVMap a Δ) t ∧
      deriv (unfoldedVMap a Δ) t ≤ (1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ := fun t ht => by
    obtain ⟨v', hv'_d, h1, h2⟩ := hV_deriv_pos t ht
    rw [hv'_d.deriv]; exact ⟨h1, h2⟩
  have hV_facts_Cw : ∀ {t : ℝ}, 0 < t → a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv →
      let x := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
      0 < unfoldedVMap a Δ t ∧ unfoldedVMap a Δ t = slitV bt x ∧
      |unfoldedVMap a Δ t / (airyCj a Δ * t) - 1| ≤ Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 := by
    intro t ht htr
    obtain ⟨h1, h2, _, _, h5, _, _, _⟩ := hV_facts ha_pos hΔ0 hΔx ht htr
    refine ⟨h1, h2, h5.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg t)
  obtain ⟨hnear_base_int, hRHS_int_pos, hRHS_int_neg, hRHS_int⟩ :=
    eqL41_near_slit_integrable ha_pos rfl hΔ0 hΔx hsqrtL_pos (Real.sq_sqrt hLn_pos.le)
      hv₀_pos hv₀_le_half hv₀_lt1 hCw hCw_half haLsqrt_ρv hKS hW.S_meas hW.S_lin hzim
      hV_cont hV_mono hV_img hderiv_within hderiv_pos_on hV_facts_Cw hf_int_v
  refine ⟨hRHS_int, ?_⟩
  -- Handle `rowG = 0` trivially; otherwise `MΦ > 0` and apply damped PJ + augmented Jensen!
  by_cases hrow0 : rowG bt a Φ N μ j k b = 0
  · have hFH0 : airyFHat a Φ N μ j k (-z ^ 2) = 0 := by
      unfold airyFHat airyFTilde; simp [b, bt, Δ, hrow0]
    rw [hFH0, norm_zero, mul_zero]
    have hI_nn : 0 ≤ ∫ t in Ioo (-Lsqrt) Lsqrt, poissonKernel z.re z.im t * |t| *
        ‖airyFHatSlit a Φ N μ j k t‖ :=
      setIntegral_nonneg measurableSet_Ioo fun t _ =>
        mul_nonneg (mul_nonneg (poissonKernel_nonneg hzim.le t) (abs_nonneg t)) (norm_nonneg _)
    positivity
  -- Now `rowG ≠ 0`, hence `MΦ > 0` (by `rowG_growth`)!
  have hMΦ_pos : 0 < MΦ := by
    rcases hMΦ0.eq_or_lt with h0 | hpos
    · exfalso
      obtain ⟨Cg, _, hG⟩ := rowG_growth E_enc.k1_pos
      have h1 := hG (j := j) (k := k) hbt_pos ha100 hN hN1 hμ hΦ hb_mem
      rw [← hMΦ_def, ← h0] at h1
      simp only [mul_zero, zero_mul] at h1
      exact hrow0 (norm_le_zero_iff.1 h1)
    · exact hpos
  set A_sc : ℝ := a ^ (-(2 : ℝ)) * MΦ / (q0⁻¹ ^ k * airyPrefactor a)
  have hA_sc_pos : 0 < A_sc := by have := airyPrefactor_pos ha_pos; have := q0_pos; positivity
  -- Apply `damped_pj_phi_rowG` at `b = airyB a Δ (-z²)`
  obtain ⟨hInt_s, hInt_e, hae_s, hae_e, hPJ⟩ :=
    damped_pj_phi_rowG E_enc.k1_pos hbt_pos ha100 hcj_pos hN hN1 hμ hΦ hb_mem hrow0
  -- Subtract `a * slitHarmonicExt + log A_sc` from `hPJ`!
  have hpot_eq := airyPotV_eq_slitHarmonicExt (E := E) ha_pos hΔ0 hΔx hKS.le hW.S_meas hW.S_lin
    (neg_sq_mem_slitPlane_of_im_pos hzim) hz_rho0
  set φs : ℝ → ℝ := fun v => v / (airyCj a Δ * √(1 + v ^ 2))
  set φe : ℝ → ℝ := fun s => 1 / (airyCj a Δ * √(1 + s ^ 2))
  set g_slit : ℝ → ℝ := fun v =>
    φs v * ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ *
      Real.exp (a * (12 * spinL Δ (slitX A_base v) - S v)) / A_sc
  set g_edge : ℝ → ℝ := fun s =>
    φe s * ‖edgeRow bt a Φ N μ j k (edgeU A_base s)‖ * Real.exp (-a * E s) / A_sc
  -- Bound `Bs` and `Be` for `far_slit_log_bound` and `edge_log_bound`
  set Bs : ℝ := CS * (1 + √((k : ℝ) / a)) * a ^ 2 * MΦ
  have hBs_pos : 0 < Bs := by positivity
  set Be : ℝ := CE * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * MΦ)
  have hBe_pos : 0 < Be := by
    have hlog2a : 0 < Real.log (2 + a) := Real.log_pos (by linarith only [ha100])
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hμpos : (0 : ℝ) < μ := by exact_mod_cast hμ
    positivity
  have hfar_s := far_slit_log_bound hbt_bds.1 hbt_bds.2 hΔ0 hv₀_pos hv₀_le_half hζ_re_pos
    hζ_le_v0_half hcj_pos hA_sc_pos hBs_pos hKS.le hW.S_meas hW.S_lin
    (hInt_s.mono_set (Ioo_subset_Ioo hv₀_pos.le le_rfl))
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hv₀_pos.le le_rfl) hae_s)
    hS_slit.1 hS_slit.2
  have hedge_le_fn : ∀ u : ℝ, 0 < u →
      ‖edgeRow bt a Φ N μ j k u‖ ≤ Be * (1 + u) ^ 3 * Real.exp (a * E (edgeS bt u)) :=
    fun u hu => hEdge_bd (j := j) (k := k) ha100 hN hN1 hμ (by linarith only [hΔ20k]) hκ_sub hΦ
      hW.Em_maj hW.E_dom hu
  have hfar_e := edge_log_bound (KE := KE) hbt_bds.2 hbt_pos hζ_re_pos
    (hζ_le_v0_half.trans (by linarith only [hv₀_le_half])) hcj_pos hA_sc_pos hBe_pos hW.E_meas
    hKE.le hW.E_lin hInt_e hae_e hedge_le_fn
  -- Integrability of `g_slit * K_slit`, `log g_slit * K_slit`, and subtracted PJ via `eqL41_pj_subtract`
  obtain ⟨hnear_g_int, hnear_log_int, hPJ_sub⟩ :=
    eqL41_pj_subtract ha_pos hΔ0 hΔx hv₀_pos hv₀_le_half hv₀_lt1 hA_sc_pos hKS hKE hζ_re_pos
      hζ_le_v0_half hW.S_meas hW.E_meas (fun v hv => (hW.S_maj v hv).1) hW.S_lin hW.E_lin
      hrow0 hnear_base_int hInt_s hInt_e hae_s hae_e hfar_s.1 hPJ
  -- Augmented Jensen on `Ioo 0 v₀`
  have hnear_ae : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) v₀)), 0 < g_slit v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hv₀_lt1.le) hae_s] with v hv hne
    have hφ_pos : 0 < φs v := by dsimp only [φs]; have := hv.1; positivity
    have hhn_pos : 0 < ‖slitRow bt a Φ N μ j k (slitX A_base v)‖ := norm_pos_iff.2 hne
    dsimp only [g_slit]; positivity
  have hnear_jensen := augmented_jensen_near hζ_re_pos hv₀_pos hv₀_lt1
    (fun v hv => by dsimp only [g_slit, φs]; have := hv.1; positivity)
    hnear_ae hnear_g_int hnear_log_int
  -- Bound `J_near = ∫_{Ioo 0 v₀} g_slit v * foldedSlitKernel ζ v` via `eqL41_near_slit_J_bound`!
  set J_near : ℝ := ∫ v in Ioo (0 : ℝ) v₀, g_slit v * foldedSlitKernel ζ v
  have hJ_near_le : J_near ≤
      (1 + 12 * Cw * a ^ (-(1 / 2 : ℝ))) / (a ^ (-(2 : ℝ)) * MΦ) *
        (∫ t in Ioo (-Lsqrt) Lsqrt, poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) := by
    have hre_up : ζ.re ≤ (1 + Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ * z.im := by
      have h1 := (abs_le.1 (hW_re ha_pos hΔ0 hΔx hz_rq)).2
      rw [hζ_eq_W, abs_of_pos hzim] at h1
      have hcw : Cw_re * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by
        calc Cw_re * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2
            ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * airyLn a) := by
              have hle : Cw_re ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
              calc Cw_re * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 = Cw_re * (a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2) := by ring
                _ ≤ Cw * (a ^ (-(2 / 3 : ℝ)) * airyLn a) :=
                    mul_le_mul hle (mul_le_mul_of_nonneg_left hz_le_Ln (by positivity)) (by positivity) hCw.le
          _ = Cw * a ^ (-(1 / 2 : ℝ)) := by rw [haL_eq]
      nlinarith only [h1, hcw, mul_pos hcj_pos hzim]
    have hdist_lo : ∀ s : ℝ, |s| ≤ Lsqrt →
        (1 - Cw * a ^ (-(1 / 2 : ℝ))) * airyCj a Δ * ‖z - (s : ℂ)‖ ≤
          ‖ζ - unfoldedW a Δ (s : ℂ)‖ := by
      intro s hs
      have hne : z ≠ (s : ℂ) := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith only [this, hzim]
      have h1 := hW_div ha_pos hΔ0 hΔx hL_rq hz_le_sqrtL
        (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hs) hne
      rw [hζ_eq_W] at h1
      have htri := (abs_le.1 (abs_norm_sub_norm_le ((ζ - unfoldedW a Δ (s : ℂ)) /
        (-Complex.I * (airyCj a Δ : ℂ) * (z - (s : ℂ)))) 1)).1
      rw [norm_one, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hcj_pos.le] at htri
      have hcw : Cw_div * a ^ (-(2 / 3 : ℝ)) * Lsqrt ^ 2 ≤ Cw * a ^ (-(1 / 2 : ℝ)) := by
        rw [hLsqrt_def, Real.sq_sqrt hLn_pos.le, mul_assoc, haL_eq]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
      have hlo : 1 - Cw * a ^ (-(1 / 2 : ℝ)) ≤
          ‖ζ - unfoldedW a Δ (s : ℂ)‖ / (airyCj a Δ * ‖z - (s : ℂ)‖) := by
        linarith only [htri, h1, hcw]
      rw [mul_assoc]
      exact (le_div_iff₀ (mul_pos hcj_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))).1 hlo
    have hV_facts_full : ∀ {t : ℝ}, 0 < t → a ^ (-(2 / 3 : ℝ)) * t ^ 2 ≤ ρv →
        let x := √(bt ^ 2 + (airyScale a / (4 * a)) * t ^ 2)
        0 < unfoldedVMap a Δ t ∧ unfoldedVMap a Δ t = slitV bt x ∧
        unfoldedW a Δ (t : ℂ) = -Complex.I * (unfoldedVMap a Δ t : ℂ) ∧
        unfoldedW a Δ ((-t : ℝ) : ℂ) = Complex.I * (unfoldedVMap a Δ t : ℂ) ∧
        |unfoldedVMap a Δ t / (airyCj a Δ * t) - 1| ≤ Cw * a ^ (-(2 / 3 : ℝ)) * t ^ 2 := by
      intro t ht htr
      obtain ⟨h1, h2, h3, h4, h5, _, _, _⟩ := hV_facts ha_pos hΔ0 hΔx ht htr
      refine ⟨h1, h2, h3, h4, h5.trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg t)
    exact eqL41_near_slit_J_bound ha_pos rfl hΔ0 hΔx hsqrtL_pos (Real.sq_sqrt hLn_pos.le)
      hCw hCw_half haLsqrt_ρv hMΦ_pos hA_sc_pos rfl hzim hζ_re_pos
      (fun v hv => (hW.S_maj v hv).1) hre_up hdist_lo hV_mono hV_img hderiv_within hderiv_pos_on
      hV_facts_full hnear_g_int hRHS_int_pos hRHS_int_neg
  -- Bound the complement mass `1 - m_near ≤ (16 / π) (ζ.re / v₀) ≤ (C₂ / 2) * (z.im / Lsqrt)`
  have h1m_le : 1 - (∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v) ≤
      (16 / π) * (2 * chi / clo) * (z.im / Lsqrt) := by
    have hks_int1 : IntegrableOn (foldedSlitKernel ζ) (Ioo 0 1) :=
      ((continuous_foldedSlitKernel hζ_re_pos).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hsplit_ks : ∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel ζ v =
        (∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v) + (∫ v in Ioo v₀ 1, foldedSlitKernel ζ v) := by
      have h1 : Ioo (0 : ℝ) 1 = Ioo 0 v₀ ∪ Ico v₀ 1 := by
        ext v; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; by_cases h : v < v₀
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨not_lt.1 h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith only [h1, hv₀_pos], by linarith only [h2, hv₀_lt1]⟩
      rw [h1, setIntegral_union (by rw [Set.disjoint_left]; intro x hx1 hx2; linarith only [hx1.2, hx2.1])
        measurableSet_Ico (hks_int1.mono_set (Ioo_subset_Ioo le_rfl hv₀_lt1.le))
        (hks_int1.mono_set (Ico_subset_Ioo_left hv₀_pos)), integral_Ico_eq_integral_Ioo]
    have hmass1 := (slitHarmonicMass_add_edge hζ_re_pos).2.2
    unfold slitHarmonicMass at hmass1
    have hfar := far_harmonic_mass_le hζ_re_pos hv₀_pos hv₀_le_half hζ_le_v0_half
    have h1m_eq : 1 - (∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v) =
        (∫ v in Ioo v₀ 1, foldedSlitKernel ζ v) + (∫ s in Ioo (0 : ℝ) 1, foldedEdgeKernel ζ s) := by
      linarith only [hmass1, hsplit_ks]
    rw [h1m_eq]
    calc _ ≤ 16 * ζ.re / (π * v₀) := hfar
      _ = (16 / π) * (ζ.re / v₀) := by ring
      _ ≤ (16 / π) * ((2 * chi / clo) * (z.im / Lsqrt)) :=
          mul_le_mul_of_nonneg_left hζ_re_v0_le (by positivity)
      _ = (16 / π) * (2 * chi / clo) * (z.im / Lsqrt) := by ring
  -- Bound the far log contribution `far_s + far_e ≤ Cfar_raw * (ζ.re / v₀) * log a`
  set E_far : ℝ := Cfar_raw * (ζ.re / v₀) * Real.log a
  have hfar_sum : (∫ v in Ioo v₀ 1, Real.log (g_slit v) * foldedSlitKernel ζ v) +
      (∫ s in Ioo (0 : ℝ) 1, Real.log (g_edge s) * foldedEdgeKernel ζ s) ≤ E_far := by
    have hscalar := eqL41_far_log_bound ha100 hlog1 hCstar hCS hCE hclo hMΦ_pos rfl
      hv₀_pos hv₀_lt1 hv₀_a_bds.1 hcj_bd.1 hζ_re_pos hNμ hk_le
    dsimp only at hscalar
    have hs2 : ∫ v in Ioo v₀ 1, Real.log (g_slit v) * foldedSlitKernel ζ v ≤
        (ζ.re / v₀) * (3 * (Real.log (max 1 (Bs / A_sc)) + Real.log (max 1 (airyCj a Δ)⁻¹) +
          3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0_xi - Real.log c_w8))) := hfar_s.2
    have he2 : ∫ s in Ioo (0 : ℝ) 1, Real.log (g_edge s) * foldedEdgeKernel ζ s ≤
        ζ.re * (3 * (Real.log (max 1 (Be / A_sc)) + Real.log (max 1 (airyCj a Δ)⁻¹) +
          3 * (C0_xi + 1))) := hfar_e.2
    have hsc2 : (ζ.re / v₀) * (3 * (Real.log (max 1 (Bs / A_sc)) + Real.log (max 1 (airyCj a Δ)⁻¹) +
          3 * Real.log (max 1 v₀⁻¹) + (120 + 9 * C0_xi - Real.log c_w8))) +
        ζ.re * (3 * (Real.log (max 1 (Be / A_sc)) + Real.log (max 1 (airyCj a Δ)⁻¹) +
          3 * (C0_xi + 1))) ≤ E_far := hscalar
    linarith only [hs2, he2, hsc2]
  have hJ_nn : 0 ≤ J_near :=
    setIntegral_nonneg measurableSet_Ioo fun v hv =>
      mul_nonneg (by dsimp only [g_slit, φs]; have := hv.1; positivity) (foldedSlitKernel_nonneg hζ_re_pos.le v)
  have hI_RHS_nn : 0 ≤ ∫ t in Ioo (-Lsqrt) Lsqrt,
      poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ :=
    setIntegral_nonneg measurableSet_Ioo fun t _ =>
      mul_nonneg (mul_nonneg (poissonKernel_nonneg hzim.le t) (abs_nonneg t)) (norm_nonneg _)
  have hlog_main : Real.log (‖ζ / ((airyCj a Δ : ℂ) * (1 + ζ))‖ * ‖rowG bt a Φ N μ j k b‖ / A_sc) -
      a * slitHarmonicExt A_base Δ (fun x => S (slitV bt x)) (fun t => E (edgeS bt t)) ζ ≤
      Real.log (J_near + (1 - ∫ v in Ioo (0 : ℝ) v₀, foldedSlitKernel ζ v)) + E_far := by
    linarith only [hPJ_sub, hnear_jensen, hfar_sum]
  have hfn : ‖airyFHat a Φ N μ j k (-z ^ 2)‖ =
      (q0⁻¹ ^ k * airyPrefactor a) * Real.exp (12 * a * (spinLC Δ b).re) * ‖rowG bt a Φ N μ j k b‖ := by
    rw [norm_airyFHat, norm_airyFTilde ha_pos]; ring
  have h4Cdist13 : (4 * Cdist) ^ 13 ≤ a :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  exact eqL41_final_assemble ha_pos ha_ge1 hlog0 hlog1 hK2 hclo hchi hCw (hCw_half.trans (by norm_num))
    hCfar_pos rfl h4Cdist13 hsqrtL_pos hLsqrt_rpow hv₀_lt1 hv₀_le_half hMΦ_pos
    (mul_pos (pow_pos (inv_pos.2 q0_pos) k) (airyPrefactor_pos ha_pos)) hA_sc_pos rfl
    hcj_pos hcj_bd.2 hzim hz_norm_log h8_13 hζ_re_pos hζ_le_v0_half hζ_norm_le hζ_norm_rat
    hζ_re_v0_le (norm_pos_iff.2 hrow0) hfn (by rw [hpot_eq]; ring) hJ_nn hI_RHS_nn hlog_main hJ_near_le h1m_le

/-! ### Section 5: Polynomial row bound `eq:airypoly` and coarse circle bound `eq:L-polynomial-circle` -/

/-- Exact circle identity of `spinnotes:L7` (lines 1021–1023): on `‖u‖ = S` (`S > 0`),
with `y = Im √(-u) = Re(csqrt u)`, we have `y = (√S / 2) ‖1 - (-1) · (u / S)‖`. -/
theorem csqrt_re_eq_circle_identity {S : ℝ} (hS : 0 < S) {u : ℂ} (hu : ‖u‖ = S) :
    (csqrt u).re = (√S / 2) * ‖(1 : ℂ) - (-1 : ℂ) * (u / (S : ℂ))‖ := by
  have h1 : 2 * (csqrt u).re ^ 2 = S + u.re := by
    have h := two_mul_re_sq (csqrt u)
    rw [csqrt_sq, norm_csqrt_sq, hu] at h
    exact h
  have h2 : ‖u + (S : ℂ)‖ ^ 2 = 2 * S * (S + u.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hnsq : u.re ^ 2 + u.im ^ 2 = S ^ 2 := by
      have := Complex.normSq_eq_norm_sq u
      rw [Complex.normSq_apply, hu] at this
      linarith
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith
  have h3 : ‖(1 : ℂ) - (-1 : ℂ) * (u / (S : ℂ))‖ = ‖u + (S : ℂ)‖ / S := by
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    have heq : (1 : ℂ) - (-1 : ℂ) * (u / (S : ℂ)) = (u + (S : ℂ)) / (S : ℂ) := by
      field_simp [hSc]; ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le]
  rw [h3]
  have hrhs_nn : 0 ≤ √S / 2 * (‖u + (S : ℂ)‖ / S) := by positivity
  have hlhs_nn : 0 ≤ (csqrt u).re := csqrt_re_nonneg u
  have hsq_eq : (csqrt u).re ^ 2 = (√S / 2 * (‖u + (S : ℂ)‖ / S)) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hS.le, h2]
    field_simp [hS.ne']
    nlinarith
  nlinarith

/-- Lower bound `Re(airyZeta a Δ u) ≥ c_lo a^{-1/3} Re(csqrt u)` on `u ∈ slitPlane` when
`a^{-2/3} ‖u‖ ≤ ρ_w`. -/
lemma airyZeta_re_ge_csqrt_re : ∃ ρw clo : ℝ, 0 < ρw ∧ 0 < clo ∧ ρw ≤ airyChartRho0 ∧
    ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
    ∀ {u : ℂ}, u ∈ Complex.slitPlane → a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρw →
      clo * a ^ (-(1 / 3 : ℝ)) * (csqrt u).re ≤ (airyZeta a Δ u).re := by
  obtain ⟨ρw0, hρw0, hρw0_le, hWeq⟩ := unfoldedW_eq_airyZeta
  obtain ⟨Cw, hCw, hWre⟩ := unfoldedW_re_sub_le
  obtain ⟨clo0, _, hclo0, _, hcj⟩ := airyCj_bounds
  have hαC := airyScaleConst_pos
  set ρw : ℝ := min (min ρw0 (unfoldedRq / airyScaleConst)) (1 / (2 * Cw))
  have hρw_pos : 0 < ρw := lt_min (lt_min hρw0 (div_pos unfoldedRq_pos hαC)) (by positivity)
  refine ⟨ρw, clo0 / 2, hρw_pos, by positivity,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hρw0_le, ?_⟩
  intro a Δ ha hΔ0 hΔ u hslit hu
  set z : ℂ := Complex.I * csqrt u with hz_def
  have hcs_re : 0 < (csqrt u).re := csqrt_re_pos_of_mem_slitPlane hslit
  have hzim : z.im = (csqrt u).re := by simp [hz_def]
  have hzim_pos : 0 < z.im := by rw [hzim]; exact hcs_re
  have hneg_sq : -z ^ 2 = u := by
    rw [hz_def, mul_pow, Complex.I_sq, csqrt_sq]; ring
  have hz_norm_sq : ‖z‖ ^ 2 = ‖u‖ := by
    rw [hz_def, norm_mul, Complex.norm_I, one_mul, norm_csqrt_sq]
  have hz_ρw0 : a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ ρw0 := by
    rw [hz_norm_sq]; exact hu.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hweq : unfoldedW a Δ z = airyZeta a Δ u := by
    rw [← hneg_sq]; exact hWeq ha hΔ0 hΔ hzim_pos hz_ρw0
  have hz_rq : (airyScale a / (4 * a)) * ‖z‖ ^ 2 ≤ unfoldedRq := by
    rw [airyScale_div_four_a_eq_const ha, hz_norm_sq, mul_assoc]
    have h1 := hu.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h1 hαC.le).trans (by rw [mul_div_cancel₀ _ hαC.ne'])
  have hcw_le : Cw * a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ 1 / 2 := by
    rw [hz_norm_sq]
    have h1 := hu.trans (min_le_right _ _)
    calc Cw * a ^ (-(2 / 3 : ℝ)) * ‖u‖ = Cw * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by ring
      _ ≤ Cw * (1 / (2 * Cw)) := mul_le_mul_of_nonneg_left h1 hCw.le
      _ = 1 / 2 := by field_simp [hCw.ne']
  have hre_bd := (abs_le.1 (hWre ha hΔ0 hΔ hz_rq)).1
  rw [hweq, abs_of_pos hzim_pos, hzim] at hre_bd
  have hcj_ge : clo0 * a ^ (-(1 / 3 : ℝ)) ≤ airyCj a Δ := (hcj ha hΔ0 hΔ).1
  have hcj_pos : 0 < airyCj a Δ := airyCj_pos ha hΔ0 hΔ
  have h1 : (1 / 2) * airyCj a Δ * (csqrt u).re ≤ (airyZeta a Δ u).re := by
    nlinarith [mul_le_mul_of_nonneg_right hcw_le (mul_pos hcj_pos hcs_re).le]
  calc clo0 / 2 * a ^ (-(1 / 3 : ℝ)) * (csqrt u).re
      = (1 / 2) * (clo0 * a ^ (-(1 / 3 : ℝ))) * (csqrt u).re := by ring
    _ ≤ (1 / 2) * airyCj a Δ * (csqrt u).re := by
        gcongr
    _ ≤ (airyZeta a Δ u).re := h1

/-- **Exact shifted inversion on `slitStrip`** (`spinnotes:L7`, lines 996–1006):
for any `r, ℓ : ℕ`, `u ∈ slitPlane` with `a^{-2/3} ‖u‖ ≤ airyChartRho0`,
`∑' k, (e^{a Δ_r h_4(ζ_r)} m_k^{(-1)}(ζ_r)) · \widetilde{\mathcal F}^{(ℓ + k)}_{n, r}(u) = \widetilde H_{r, ℓ}(u)`. -/
theorem airyHShifted_inversion (hk : K1PosHyp) {a : ℝ} (ha : 100 ≤ a) {N μ r ℓ : ℕ}
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    (hΔ : (r : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {u : ℂ} (hslit : u ∈ Complex.slitPlane) (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0) :
    let Δ := (r : ℝ) / (2 * a)
    let ζ := airyZeta a Δ u
    ∑' k : ℕ,
      (Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (-(a * Δ)) (p4DataHat ζ).P k) *
        airyFTilde a Φ N μ r (ℓ + k) u =
      airyHShifted a Φ N μ r ℓ u := by
  intro Δ ζ
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  set bt := btOf kappaStar Δ
  have hbt : 0 < bt := btOf_kappaStar_pos hΔ
  have hb_mem : airyB a Δ u ∈ slitStrip bt := airyB_mem_slitStrip ha0 hΔ0 hΔ hu hslit
  have hζ_pos : 0 < ζ.re := zetaB_re_pos hbt hb_mem
  have hw : ‖(p4DataHat ζ).w‖ < 1 := norm_p4DataHat_w_lt_one hk hζ_pos
  have hbd : ∀ n : ℕ, ‖h8F a Φ N μ (r + ℓ + n) (airyB a Δ u)‖ ≤
      204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    fun n => norm_h8F_le_muPlus ha hN hN1 hμ (r + ℓ + n) hb_mem.1.le hΦ
  have hinv := (p4DataHat ζ).multiplier_inversion_P hw (a * Δ) hbd
  have hbase : ∑' k : ℕ, multCoeff (-(a * Δ)) (p4DataHat ζ).P k *
      p4MultSlice bt a Φ N μ r (ℓ + k) (airyB a Δ u) =
      h8F a Φ N μ (r + ℓ) (airyB a Δ u) := by
    simpa [p4MultSlice, multSlice, add_assoc, bt, ζ, airyZeta, Δ] using hinv
  -- Multiply by `airyPrefactor a * exp(12 a L_Δ)` and cancel `exp(a Δ h_4) * exp(-a Δ h_4) = 1`.
  set pre : ℂ := (airyPrefactor a : ℂ) * Complex.exp (((12 * a : ℝ) : ℂ) * spinLC Δ (airyB a Δ u))
  have hterm : ∀ k : ℕ,
      (Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (-(a * Δ)) (p4DataHat ζ).P k) *
        airyFTilde a Φ N μ r (ℓ + k) u =
      pre * (multCoeff (-(a * Δ)) (p4DataHat ζ).P k *
        p4MultSlice bt a Φ N μ r (ℓ + k) (airyB a Δ u)) := by
    intro k
    unfold airyFTilde rowG
    have hexp_cancel : Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
        Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4DataHat ζ).h)) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast; ring
    change (Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
        multCoeff (-(a * Δ)) (p4DataHat ζ).P k) *
      (pre * (Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4DataHat ζ).h)) *
        p4MultSlice bt a Φ N μ r (ℓ + k) (airyB a Δ u))) = _
    calc (Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (-(a * Δ)) (p4DataHat ζ).P k) *
          (pre * (Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4DataHat ζ).h)) *
            p4MultSlice bt a Φ N μ r (ℓ + k) (airyB a Δ u)))
        = pre * (Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4DataHat ζ).h))) *
          (multCoeff (-(a * Δ)) (p4DataHat ζ).P k *
            p4MultSlice bt a Φ N μ r (ℓ + k) (airyB a Δ u)) := by ring
      _ = pre * (multCoeff (-(a * Δ)) (p4DataHat ζ).P k *
            p4MultSlice bt a Φ N μ r (ℓ + k) (airyB a Δ u)) := by rw [hexp_cancel, mul_one]
  simp_rw [hterm]
  rw [tsum_mul_left, hbase]
  rfl

/-- Holomorphy of `\widetilde H_{r, ℓ}(u)` on the closed disc `‖u‖ ≤ S` when
`a^{-2/3} S ≤ airyChartRho0`. -/
lemma airyHShifted_differentiableOn_closedBall {a S : ℝ} (ha : 2 ≤ a)
    {N μ r ℓ : ℕ} (hN1 : 1 ≤ N) (hΔ : (r : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hS : a ^ (-(2 / 3 : ℝ)) * S ≤ airyChartRho0) :
    DifferentiableOn ℂ (airyHShifted a Φ N μ r ℓ) (closedBall 0 S) := by
  have ha0 : 0 < a := by linarith
  set Δ := (r : ℝ) / (2 * a)
  have hΔ0 : 0 ≤ Δ := by positivity
  set bt := btOf kappaStar Δ
  have hbt_pos : 0 < bt := btOf_kappaStar_pos hΔ
  intro u hu
  rw [mem_closedBall_zero_iff] at hu
  have hu_rho : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans hS
  obtain ⟨harg_re, hb_re, _, _, _, _, hs16⟩ := airyB_facts ha0 hΔ0 hΔ hu_rho
  have harg_slit : (bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by have := xiStar_pos; positivity) harg_re))
  have hb_diff : DifferentiableAt ℂ (airyB a Δ) u := by
    unfold airyB
    exact csqrt_differentiableAt (by fun_prop) harg_slit
  have hb_im : |(airyB a Δ u).im| < 1 / 2 := by
    have h1 : |(airyB a Δ u).im| ≤ ‖(bt : ℂ) - airyB a Δ u‖ := by
      have := Complex.abs_im_le_norm ((bt : ℂ) - airyB a Δ u)
      simpa using this
    linarith
  have hH_diff : DifferentiableAt ℂ (h8F a Φ N μ (r + ℓ)) (airyB a Δ u) :=
    (spinZ_H8_strip ha hΦ hN1 μ (r + ℓ)).1.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hb_im)
  have hL_slit : airyB a Δ u ^ 2 + (Δ : ℂ) ∈ Complex.slitPlane := by
    have hsq : airyB a Δ u ^ 2 = (bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u := by
      unfold airyB; exact csqrt_sq _
    rw [hsq, Complex.mem_slitPlane_iff]
    left
    simp only [Complex.add_re, Complex.ofReal_re]
    have hξ := xiStar_pos
    nlinarith [harg_re, hΔ0]
  have hL_diff : DifferentiableAt ℂ (spinLC Δ) (airyB a Δ u) := by
    unfold spinLC
    exact (differentiableAt_const _).mul
      ((csqrt_differentiableAt (f := fun w : ℂ => w ^ 2 + (Δ : ℂ)) (by fun_prop) hL_slit).add
        differentiableAt_id)
  have hcomp_H : DifferentiableAt ℂ (fun w => h8F a Φ N μ (r + ℓ) (airyB a Δ w)) u :=
    hH_diff.comp u hb_diff
  have hcomp_exp : DifferentiableAt ℂ
      (fun w => Complex.exp (((12 * a : ℝ) : ℂ) * spinLC Δ (airyB a Δ w))) u :=
    (((differentiableAt_const _).mul (hL_diff.comp u hb_diff)).cexp)
  unfold airyHShifted
  exact (((differentiableAt_const _).mul hcomp_exp).mul hcomp_H).differentiableWithinAt

/-- **Polynomial row bound (`eq:airypoly`, `spinnotes:L7` lines 978–987):**
uniformly for `a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`,
`r ≤ J_2(a)`, ANY `k : ℕ`, and `u ∈ slitPlane` with `‖u‖ ≤ K₂ (log a)^{2/3}`,
`‖\widetilde{\mathcal F}^{(k)}_{n, r}(u)‖ ≤ C a^P (1 + k / a) (1 + (Re ζ_r)⁻¹)^P M[Φ] exp(V_r(u))`,
with the same critical-slit witnesses `(Em, E, S)` from `critical_slit_circle_witnesses`. -/
theorem spinZ_L7_eqAirypoly (E_enc : SpinZEnclosures) {K2 C1 Cstar : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C P v₁ Ccap KS KE : ℝ,
      100 ≤ a₀ ∧ 0 < C ∧ 1 ≤ P ∧ 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧ 0 < KS ∧ 0 < KE ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {r : ℕ}, r ≤ airyJ2 C1 Cstar a →
        let Δ := (r : ℝ) / (2 * a)
        ∃ Em E S : ℝ → ℝ, CriticalSlitCircleWitness Δ v₁ Ccap KS KE Em E S ∧
          ∀ {N μ k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {u : ℂ}, u ∈ Complex.slitPlane → ‖u‖ ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
            ‖airyFTilde a Φ N μ r k u‖ ≤
              C * a ^ P * (1 + (k : ℝ) / a) * (1 + ((airyZeta a Δ u).re)⁻¹) ^ P *
                (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                Real.exp (airyPotV a Δ E S u) := by
  obtain ⟨v₁, Ccap, KS, KE, hv₁, hv₁h, hCcap, hKS, hKE, hWit⟩ :=
    critical_slit_circle_witnesses E_enc
  obtain ⟨Crow, Prow, hCrow, hProw, hRow⟩ :=
    rowG_bound E_enc.k1_pos (bt_lo := xiStar / 2) (B0 := xiStar) (Z := 1)
      (by linarith [xiStar_pos]) xiStar_pos.le zero_lt_one
  obtain ⟨a₁, CJ, ha₁2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  have hαC := airyAlphaConst_pos
  set δm : ℝ := min (min (xiStar ^ 2 / 2) (1 / 20000)) (1 / (4 * Cη))
  have hδm_pos : 0 < δm := lt_min (lt_min (by have := xiStar_pos; positivity) (by norm_num)) (by positivity)
  set ρm : ℝ := min (min airyChartRho0 (1 / (4 * Cη))) (1 / (2 * airyAlphaConst))
  have hρm_pos : 0 < ρm := lt_min (lt_min airyChartRho0_pos (by positivity)) (by positivity)
  set a₀ : ℝ := max (max (max a₁ 100) (Real.exp 1))
    (max ((2 * CJ / δm) ^ 6) ((4 * K2 / ρm) ^ 3))
  have ha₀100 : 100 ≤ a₀ := (le_max_right a₁ 100).trans ((le_max_left _ _).trans (le_max_left _ _))
  set P : ℝ := max Prow 6
  have hP1 : 1 ≤ P := le_trans (by norm_num) (le_max_right Prow 6)
  set C : ℝ := 2 * (airyCV / betaTip) * Crow
  have hC_pos : 0 < C := by have := airyCV_pos; have := betaTip_pos; positivity
  refine ⟨a₀, C, P, v₁, Ccap, KS, KE, ha₀100, hC_pos, hP1, hv₁, hv₁h, hCcap, hKS, hKE, ?_⟩
  intro a ha r hr Δ
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha1 : a₁ ≤ a := ((le_max_left a₁ 100).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ_bd := hJ2 ha1 hr
  have hΔ_le_δm : Δ ≤ δm := by
    have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have h2 : (2 * CJ / δm) ^ 6 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have h3 : 2 * CJ / δm ≤ a ^ (1 / 6 : ℝ) := by
      calc 2 * CJ / δm = ((2 * CJ / δm) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hδm_pos] at h3; linarith
    calc Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h4
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ20k : Δ ≤ 1 / 20000 := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔη : Δ ≤ 1 / (4 * Cη) := hΔ_le_δm.trans (min_le_right _ _)
  obtain ⟨Em, E, S, hW⟩ := hWit Δ hΔ0 hΔ20k
  refine ⟨Em, E, S, hW, ?_⟩
  intro N μ k hN hN1 hμ hNμ Φ hΦ u hslit hu
  have hu_ρm : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρm := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * ‖u‖
          ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 hK2.le) (by positivity)
        _ = 4 * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have h2 : (4 * K2 / ρm) ^ 3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have h3 : 4 * K2 / ρm ≤ a ^ (1 / 3 : ℝ) := by
      calc 4 * K2 / ρm = ((4 * K2 / ρm) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 4 * K2 * a ^ (-(1 / 3 : ℝ)) ≤ ρm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hρm_pos] at h3; linarith
    exact h1.trans h4
  have hu_rho0 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 :=
    hu_ρm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu_η : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (4 * Cη) :=
    hu_ρm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu_α : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (2 * airyAlphaConst) :=
    hu_ρm.trans (min_le_right _ _)
  have hbt_bds := btOf_kappaStar_bounds hΔ0 hΔx
  have hκ_sub : 0 < kappaStar - 2 * Δ := by unfold kappaStar; nlinarith [xiStar_pos]
  have hCD := hW.toCircleData rfl ha100 hN hN1 hμ hNμ (by linarith) hκ_sub hΦ hKS.le hKE.le
  have hb_mem : airyB a Δ u ∈ slitStrip (btOf kappaStar Δ) :=
    airyB_mem_slitStrip ha_pos hΔ0 hΔx hu_rho0 hslit
  -- Bound `‖airyZeta a Δ u‖ ≤ 1`
  have hζ_le1 : ‖airyZeta a Δ u‖ ≤ 1 := by
    have hη_le : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := by
      calc ‖airyChartEta a Δ u‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) :=
            hEta ha_pos hΔ0 hΔx hu_rho0
        _ ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) := mul_le_mul_of_nonneg_left (by linarith) hCη.le
        _ = 1 / 2 := by field_simp [hCη.ne']; ring
    have hsq := airyZeta_norm_sq_le_of_sq (ζ := airyZeta a Δ u) ha_pos hΔ0 hΔx hu_rho0 hη_le
      (by unfold airyZeta; rw [zetaB_sq_eq])
    have hα_eq : airyAlpha a = airyAlphaConst * a ^ (-(2 / 3 : ℝ)) := airyAlpha_eq_const ha_pos
    have hsq1 : ‖airyZeta a Δ u‖ ^ 2 ≤ 1 := by
      calc ‖airyZeta a Δ u‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ := hsq.1
        _ = 3 / 2 * airyAlphaConst * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by rw [hα_eq]; ring
        _ ≤ 3 / 2 * airyAlphaConst * (1 / (2 * airyAlphaConst)) :=
            mul_le_mul_of_nonneg_left hu_α (by positivity)
        _ = 3 / 4 := by field_simp [hαC.ne']; ring
        _ ≤ 1 := by norm_num
    nlinarith only [hsq1, norm_nonneg (airyZeta a Δ u)]
  have hrow_bd := hRow (k := k) hCD hbt_bds.1 hbt_bds.2 hb_mem hζ_le1
  have hpot := airyPotV_eq_slitHarmonicExt (E := E) ha_pos hΔ0 hΔx hKS.le hW.S_meas hW.S_lin hslit hu_rho0
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  have hζ_re : 0 < (airyZeta a Δ u).re := zetaB_re_pos (btOf_kappaStar_pos hΔx) hb_mem
  have hX1 : 1 ≤ 1 + ((airyZeta a Δ u).re)⁻¹ := by have := inv_pos.2 hζ_re; linarith
  have hXP : (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow ≤ (1 + ((airyZeta a Δ u).re)⁻¹) ^ P :=
    Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left Prow 6)
  have hsqrt_k : 1 + √((k : ℝ) / a) ≤ 2 * (1 + (k : ℝ) / a) := by
    have hk0 : 0 ≤ (k : ℝ) / a := by positivity
    have h1 : √((k : ℝ) / a) ≤ 1 + (k : ℝ) / a := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith only [sq_nonneg ((k : ℝ) / a), hk0]
    linarith only [h1, hk0]
  have hNμ_bd : (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) ≤ a ^ P := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := by positivity
    have hNa : (N : ℝ) ≤ a := by linarith only [hNμ, hμ0]
    have hμa : (μ : ℝ) ≤ a := by linarith only [hNμ, hN0]
    have hlog2a : Real.log (2 + a) ≤ a := by
      have hx : 0 < √(2 + a) := Real.sqrt_pos.2 (by linarith only [ha100])
      have hsq : Real.log (2 + a) = 2 * Real.log (√(2 + a)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith only [ha100])]
      have hl : Real.log (√(2 + a)) ≤ √(2 + a) - 1 := Real.log_le_sub_one_of_pos hx
      have hsqrt_le : 2 * √(2 + a) ≤ a := by
        have hsq2 : (2 * √(2 + a)) ^ 2 ≤ a ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith only [ha100])]; nlinarith only [ha100]
        nlinarith only [hsq2, Real.sqrt_nonneg (2 + a), ha100]
      linarith only [hsq, hl, hsqrt_le]
    have h6 : (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) ≤ a ^ 6 := by
      have hN2 : (N : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hNa 2
      have hN2μ : (N : ℝ) ^ 2 * (μ : ℝ) ≤ a ^ 3 := by
        calc (N : ℝ) ^ 2 * (μ : ℝ) ≤ a ^ 2 * a := mul_le_mul hN2 hμa (by positivity) (by positivity)
          _ = a ^ 3 := by ring
      calc (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a)
          ≤ a ^ 3 * a ^ 2 * a := by
            gcongr
            exact Real.log_nonneg (by linarith)
        _ = a ^ 6 := by ring
    have ha6 : a ^ 6 ≤ a ^ P := by
      rw [← Real.rpow_natCast a 6]
      exact Real.rpow_le_rpow_of_exponent_le ha_ge1 (le_max_right Prow 6)
    exact h6.trans ha6
  have hpre_le : airyPrefactor a ≤ airyCV / betaTip := airyPrefactor_le ha_ge1
  rw [norm_airyFTilde ha_pos]
  have hexp_eq : Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
      Real.exp (a * slitHarmonicExt (aOfBt (btOf kappaStar Δ)) Δ
        (fun x => S (slitV (btOf kappaStar Δ) x)) (fun t => E (edgeS (btOf kappaStar Δ) t))
        (airyZeta a Δ u)) = Real.exp (airyPotV a Δ E S u) := by
    rw [← Real.exp_add, hpot]; congr 1; ring
  calc airyPrefactor a * Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
        ‖rowG (btOf kappaStar Δ) a Φ N μ r k (airyB a Δ u)‖
      ≤ (airyCV / betaTip) * Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
          (Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow *
            ((1 + √((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * MΦ)) *
            Real.exp (a * slitHarmonicExt (aOfBt (btOf kappaStar Δ)) Δ
              (fun x => S (slitV (btOf kappaStar Δ) x)) (fun t => E (edgeS (btOf kappaStar Δ) t))
              (airyZeta a Δ u))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hpre_le (Real.exp_pos _).le) hrow_bd
          (norm_nonneg _) (by have := airyCV_pos; have := betaTip_pos; positivity)
    _ = (airyCV / betaTip) * Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow *
          (1 + √((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a)) * MΦ *
          (Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
            Real.exp (a * slitHarmonicExt (aOfBt (btOf kappaStar Δ)) Δ
              (fun x => S (slitV (btOf kappaStar Δ) x)) (fun t => E (edgeS (btOf kappaStar Δ) t))
              (airyZeta a Δ u))) := by ring
    _ = (airyCV / betaTip) * Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow *
          (1 + √((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a)) * MΦ *
          Real.exp (airyPotV a Δ E S u) := by rw [hexp_eq]
    _ ≤ (airyCV / betaTip) * Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ P *
          (2 * (1 + (k : ℝ) / a)) * a ^ P * MΦ * Real.exp (airyPotV a Δ E S u) := by
        have hCV := airyCV_pos; have hβ := betaTip_pos
        have hlognn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
        gcongr
    _ = C * a ^ P * (1 + (k : ℝ) / a) * (1 + ((airyZeta a Δ u).re)⁻¹) ^ P * MΦ *
          Real.exp (airyPotV a Δ E S u) := by dsimp only [C]; ring

/-- **Coarse circle bound (`eq:L-polynomial-circle`, `spinnotes:L7` lines 1008–1031):**
uniformly for `a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`,
`r ≤ J_2(a)`, ANY shift `ℓ : ℕ`, and every `ũ ∈ ℂ` with `‖ũ‖ ≤ (K₂ / 2) (log a)^{2/3}`,
`‖\widetilde H_{r, ℓ}(ũ)‖ ≤ C a^{P'} (1 + ℓ / a) M[Φ]`.
Proved via `eq:airypoly`, `airyHShifted_inversion`, `spinZ_L7_part2_cauchy_three_halves`,
`eq:L34`, `csqrt_re_eq_circle_identity`, and `max_modulus_bound_disc` (`eq:L-MM`). -/
theorem spinZ_L7_polynomial_circle (E_enc : SpinZEnclosures) {K2 C1 Cstar : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C P' : ℝ, 100 ≤ a₀ ∧ 0 < C ∧ 1 ≤ P' ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ r ℓ : ℕ},
        6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → r ≤ airyJ2 C1 Cstar a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {u : ℂ}, ‖u‖ ≤ (K2 / 2) * (Real.log a) ^ (2 / 3 : ℝ) →
        ‖airyHShifted a Φ N μ r ℓ u‖ ≤
          C * a ^ P' * (1 + (ℓ : ℝ) / a) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
  obtain ⟨a₁, Cpoly, Ppoly, v₁, Ccap, KS, KE, ha₁100, hCpoly, hPpoly1, hv₁, hv₁h, hCcap,
    hKS, hKE, hPoly⟩ := spinZ_L7_eqAirypoly E_enc hK2 hC1 hCstar
  obtain ⟨δ_pot, ρ_pot, Cerr, hδ_pot, hρ_pot, hCerr, hPot⟩ :=
    airyPotV_le_of_witness hv₁ hv₁h hCcap
  obtain ⟨δ_c, ρ_c, Cjet, hδ_c, hρ_c, hCjet, hCauchy⟩ := spinZ_L7_part2_cauchy_three_halves
  obtain ⟨ρw, clo, hρw, hclo, hρw_le, hZeta_re⟩ := airyZeta_re_ge_csqrt_re
  obtain ⟨a₂, CJ, ha₂2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  have hcg := cg_pos; have hαC := airyAlphaConst_pos
  set δm : ℝ := min (min (xiStar ^ 2 / 2) δ_pot) δ_c
  have hδm_pos : 0 < δm := lt_min (lt_min (by have := xiStar_pos; positivity) hδ_pot) hδ_c
  set ρm : ℝ := min (min ρw ρ_pot) ρ_c
  have hρm_pos : 0 < ρm := lt_min (lt_min hρw hρ_pot) hρ_c
  set S_need : ℝ := Real.exp ((1 / K2) ^ (3 / 2 : ℝ))
  set a₀ : ℝ := max (max (max a₁ a₂) (max (Real.exp 1) S_need))
    (max ((2 * CJ / δm) ^ 6) ((4 * K2 / ρm) ^ 3))
  have ha₀100 : 100 ≤ a₀ :=
    ha₁100.trans ((le_max_left a₁ a₂).trans ((le_max_left _ _).trans (le_max_left _ _)))
  set m_mm : ℕ := Nat.ceil (max 1 Ppoly)
  set CL : ℝ := cg * airyAlphaConst * CJ
  set Pexp : ℝ := 4 / 3 * K2 ^ (3 / 2 : ℝ) + Cjet * CL * K2
  set Cpot_err : ℝ := 7 * Cerr * (CJ ^ 2 * K2 + CJ * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ))
  set Czeta : ℝ := max 1 clo⁻¹
  set P' : ℝ := Ppoly + Ppoly / 3 + Pexp
  set C : ℝ := 9 * Cpoly * Czeta ^ Ppoly * Real.exp Cpot_err * (8 : ℝ) ^ m_mm
  have hP'1 : 1 ≤ P' := by
    dsimp only [P']
    have h1 : 0 ≤ Ppoly / 3 := by linarith only [hPpoly1]
    have h2 : 0 ≤ Pexp := by positivity
    linarith only [hPpoly1, h1, h2]
  have hC_pos : 0 < C := by
    have hCz : 0 < Czeta := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨a₀, C, P', ha₀100, hC_pos, hP'1, ?_⟩
  intro a ha N μ r ℓ hN hN1 hμ hNμ hr Φ hΦ u hu
  have ha1 : a₁ ≤ a := ((le_max_left a₁ a₂).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have ha2 : a₂ ≤ a := ((le_max_right a₁ a₂).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha
  have haS : S_need ≤ a := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  set S : ℝ := K2 * (Real.log a) ^ (2 / 3 : ℝ) with hS_def
  have hS_ge1 : 1 ≤ S := by
    have h1 : (1 / K2) ^ (3 / 2 : ℝ) ≤ Real.log a := by
      calc (1 / K2) ^ (3 / 2 : ℝ) = Real.log S_need := (Real.log_exp _).symm
        _ ≤ Real.log a := Real.log_le_log (Real.exp_pos _) haS
    have h2 : 1 / K2 ≤ (Real.log a) ^ (2 / 3 : ℝ) := by
      calc 1 / K2 = ((1 / K2) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (Real.log a) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 hK2.le
    rw [mul_one_div_cancel hK2.ne'] at h3
    exact h3
  have hS_pos : 0 < S := by linarith
  -- Parameter smallness `Δ ≤ δm`, `a^{-2/3} S ≤ ρm`
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  set Δ : ℝ := (r : ℝ) / (2 * a) with hΔ_def
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ_bd := hJ2 ha2 hr
  have hΔ_le_δm : Δ ≤ δm := by
    have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have h2 : (2 * CJ / δm) ^ 6 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have h3 : 2 * CJ / δm ≤ a ^ (1 / 6 : ℝ) := by
      calc 2 * CJ / δm = ((2 * CJ / δm) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hδm_pos] at h3; linarith
    calc Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h4
  have hS_ρm : a ^ (-(2 / 3 : ℝ)) * S ≤ ρm := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * S ≤ 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * S
          ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 hK2.le) (by positivity)
        _ = 4 * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have h2 : (4 * K2 / ρm) ^ 3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have h3 : 4 * K2 / ρm ≤ a ^ (1 / 3 : ℝ) := by
      calc 4 * K2 / ρm = ((4 * K2 / ρm) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : 4 * K2 * a ^ (-(1 / 3 : ℝ)) ≤ ρm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hρm_pos] at h3; linarith
    exact h1.trans h4
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ_pot : Δ ≤ δ_pot := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔ_c : Δ ≤ δ_c := hΔ_le_δm.trans (min_le_right _ _)
  have hS_ρw : a ^ (-(2 / 3 : ℝ)) * S ≤ ρw := hS_ρm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hS_ρpot : a ^ (-(2 / 3 : ℝ)) * S ≤ ρ_pot := hS_ρm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hS_ρc : a ^ (-(2 / 3 : ℝ)) * S ≤ ρ_c := hS_ρm.trans (min_le_right _ _)
  have hS_rho0 : a ^ (-(2 / 3 : ℝ)) * S ≤ airyChartRho0 := hS_ρw.trans hρw_le
  -- Get witnesses `(Em, E, S_w)` from `spinZ_L7_eqAirypoly`
  obtain ⟨Em, E, Sw, hW, hFT_bd⟩ := hPoly ha1 hr
  -- Bound `λ_r * S ≤ CL * K2 * log a`
  have hlam_S : airyLambda a r * S ≤ CL * K2 * Real.log a := by
    have h1 := airyDelta_eq_lambda ha_pos r
    have hlam_eq : airyLambda a r = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ := by
      have hp : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add ha_pos]; norm_num
      have hne : cg * airyAlphaConst ≠ 0 := (mul_pos hcg hαC).ne'
      calc airyLambda a r
          = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
              ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a r) := by
              rw [show cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
                ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a r) =
                (cg * airyAlphaConst * (cg * airyAlphaConst)⁻¹) *
                (a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) * airyLambda a r by ring,
                mul_inv_cancel₀ hne, hp, one_mul, one_mul]
        _ = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ := by rw [← h1]
    have hlam_bd : airyLambda a r ≤ CL * (Real.log a) ^ (1 / 3 : ℝ) := by
      have hp : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add ha_pos]; norm_num
      rw [hlam_eq]
      calc cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ
          ≤ cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
              (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hΔ_bd (by positivity)
        _ = CL * (a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) * (Real.log a) ^ (1 / 3 : ℝ) := by
            dsimp only [CL]; ring
        _ = CL * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hp, mul_one]
    have hlog_add : (Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) = Real.log a := by
      rw [← Real.rpow_add (by linarith : 0 < Real.log a)]; norm_num
    calc airyLambda a r * S
        ≤ (CL * (Real.log a) ^ (1 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlam_bd hS_pos.le
      _ = CL * K2 * ((Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ)) := by ring
      _ = CL * K2 * Real.log a := by rw [hlog_add]
  -- Circle bound on `‖w‖ = S`, `w ≠ -S`
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  set Bcirc : ℝ := 9 * Cpoly * Czeta ^ Ppoly * Real.exp Cpot_err * a ^ P' * (1 + (ℓ : ℝ) / a) * MΦ
  have hBcirc0 : 0 ≤ Bcirc := by
    have hCz : 0 < Czeta := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hcirc_bd : ∀ w : ℂ, ‖w - 0‖ = S → (-1 : ℂ) * ((w - 0) / (S : ℂ)) ≠ 1 →
      (√S / 2) * ‖(1 : ℂ) - (-1 : ℂ) * ((w - 0) / (S : ℂ))‖ ≤ (csqrt w).re ∧
      ‖airyHShifted a Φ N μ r ℓ w‖ ≤
        Bcirc * (1 + ((csqrt w).re)⁻¹) ^ Ppoly * Real.exp (0 - 0 * (csqrt w).re) := by
    intro w hw hne
    rw [sub_zero] at hw hne ⊢
    have hS_ne : (S : ℂ) ≠ 0 := by exact_mod_cast hS_pos.ne'
    have hw_ne_negS : w ≠ -(S : ℂ) := by
      intro h; apply hne; rw [h, neg_div, div_self hS_ne]; ring
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hcon
      push Not at hcon
      obtain ⟨hre, him⟩ := hcon
      have hw_real : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
      have habs : -w.re = S := by
        have h1 : ‖w‖ = |w.re| := by
          conv_lhs => rw [hw_real]
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonpos hre] at h1; linarith only [h1, hw]
      apply hw_ne_negS
      rw [hw_real]; exact_mod_cast (by linarith only [habs] : w.re = -S)
    refine ⟨(csqrt_re_eq_circle_identity hS_pos hw).symm.le, ?_⟩
    rw [zero_mul, sub_zero, Real.exp_zero, mul_one]
    -- Bound `V_r(w) ≤ (4/3) K2^{3/2} log a + Cpot_err`
    have hV_bd : airyPotV a Δ E Sw w ≤ 4 / 3 * K2 ^ (3 / 2 : ℝ) * Real.log a + Cpot_err := by
      have hV1 := hPot ha_pos hΔ0 hΔ_pot hW.crit hw_slit (by rw [hw]; exact hS_ρpot)
      have hζ_re : 0 < (airyZeta a Δ w).re :=
        zetaB_re_pos (btOf_kappaStar_pos hΔx) (airyB_mem_slitStrip ha_pos hΔ0 hΔx (by rw [hw]; exact hS_rho0) hw_slit)
      have hpen : -40 * a * Δ ^ 2 * (airyZeta a Δ w).re ≤ 0 := by nlinarith only [mul_pos ha_pos hζ_re, sq_nonneg Δ]
      have hcub : -(4 / 3 : ℝ) * (csqrt w ^ 3).re ≤ 4 / 3 * K2 ^ (3 / 2 : ℝ) * Real.log a := by
        have h1 : -(csqrt w ^ 3).re ≤ ‖csqrt w ^ 3‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        have h2 : ‖csqrt w ^ 3‖ = S ^ (3 / 2 : ℝ) := by
          rw [norm_pow, show ‖csqrt w‖ = √S by
            have := norm_csqrt_sq w; rw [hw] at this
            nlinarith only [this, norm_nonneg (csqrt w), Real.sqrt_nonneg S, Real.sq_sqrt hS_pos.le],
            Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hS_pos.le]; norm_num
        have h3 : S ^ (3 / 2 : ℝ) = K2 ^ (3 / 2 : ℝ) * Real.log a := by
          rw [hS_def, Real.mul_rpow hK2.le (by positivity), ← Real.rpow_mul hlog0]; norm_num
        linarith only [h1, h2, h3]
      -- Bound the three `Cerr` error terms by `7 * Cerr * (...) = Cpot_err`
      have ha13_log43 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ) ≤ 7 := by
        have h4 : Real.log a ≤ 4 * a ^ (1 / 4 : ℝ) := by
          have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 4); linarith only [this]
        have h43 : (Real.log a) ^ (4 / 3 : ℝ) ≤ 7 * a ^ (1 / 3 : ℝ) := by
          have h1 := Real.rpow_le_rpow hlog0 h4 (by norm_num : (0 : ℝ) ≤ 4 / 3)
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
          norm_num at h1
          have h443 : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ 7 := by
            have h3 : ((4 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 ≤ (7 : ℝ) ^ 3 := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
            exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
          exact h1.trans (mul_le_mul_of_nonneg_right h443 (by positivity))
        have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add ha_pos]; norm_num
        calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)
            ≤ a ^ (-(1 / 3 : ℝ)) * (7 * a ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left h43 (by positivity)
          _ = 7 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
          _ = 7 := by rw [hp, mul_one]
      have he1 : a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖w‖ ≤
          CJ ^ 2 * K2 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
        have hΔ2 : Δ ^ 2 ≤ CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by
          have h1 := pow_le_pow_left₀ hΔ0 hΔ_bd 2
          have hp1 : (a ^ (-(1 / 3 : ℝ))) ^ 2 = a ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le]; norm_num
          have hp2 : ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 = (Real.log a) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
          calc Δ ^ 2 ≤ (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := h1
            _ = CJ ^ 2 * (a ^ (-(1 / 3 : ℝ))) ^ 2 * ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by ring
            _ = CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by rw [hp1, hp2]
        have hp_a : a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ)) = a ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        have hp_l : (Real.log a) ^ (2 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) =
            (Real.log a) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_add (by linarith only [hlog1] : 0 < Real.log a)]; norm_num
        rw [hw, hS_def]
        calc a ^ (1 / 3 : ℝ) * Δ ^ 2 * (K2 * (Real.log a) ^ (2 / 3 : ℝ))
            ≤ a ^ (1 / 3 : ℝ) * (CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)) *
                (K2 * (Real.log a) ^ (2 / 3 : ℝ)) := by gcongr
          _ = CJ ^ 2 * K2 * ((a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ))) *
                ((Real.log a) ^ (2 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ))) := by ring
          _ = CJ ^ 2 * K2 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_a, hp_l]
      have he2 : Δ * ‖w‖ ^ (3 / 2 : ℝ) ≤
          CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
        have hw32 : ‖w‖ ^ (3 / 2 : ℝ) = K2 ^ (3 / 2 : ℝ) * Real.log a := by
          rw [hw, hS_def, Real.mul_rpow hK2.le (by positivity), ← Real.rpow_mul hlog0]; norm_num
        have hp_l : (Real.log a) ^ (1 / 3 : ℝ) * Real.log a = (Real.log a) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_add_one (by linarith only [hlog1] : Real.log a ≠ 0)]; norm_num
        rw [hw32]
        calc Δ * (K2 ^ (3 / 2 : ℝ) * Real.log a)
            ≤ (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) *
                (K2 ^ (3 / 2 : ℝ) * Real.log a) := by gcongr
          _ = CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * ((Real.log a) ^ (1 / 3 : ℝ) * Real.log a)) := by ring
          _ = CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_l]
      have he3 : a ^ (-(2 / 3 : ℝ)) * ‖w‖ ^ (5 / 2 : ℝ) ≤
          K2 ^ (5 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
        have hw52 : ‖w‖ ^ (5 / 2 : ℝ) = K2 ^ (5 / 2 : ℝ) * (Real.log a) ^ (5 / 3 : ℝ) := by
          rw [hw, hS_def, Real.mul_rpow hK2.le (by positivity), ← Real.rpow_mul hlog0]; norm_num
        have hlog_le_a : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha_pos).trans (by linarith only [ha_ge1])
        have hlog13_a13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hlog0 hlog_le_a (by norm_num)
        have hp_a : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        have hp_l : (Real.log a) ^ (5 / 3 : ℝ) =
            (Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_add (by linarith only [hlog1] : 0 < Real.log a)]; norm_num
        rw [hw52]
        calc a ^ (-(2 / 3 : ℝ)) * (K2 ^ (5 / 2 : ℝ) * (Real.log a) ^ (5 / 3 : ℝ))
            = K2 ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) *
                (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_l]; ring
          _ ≤ K2 ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) *
                (Real.log a) ^ (4 / 3 : ℝ)) := by gcongr
          _ = K2 ^ (5 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_a]
      have herr_le : Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖w‖ + Δ * ‖w‖ ^ (3 / 2 : ℝ) +
          a ^ (-(2 / 3 : ℝ)) * ‖w‖ ^ (5 / 2 : ℝ)) ≤ Cpot_err := by
        have h1 : a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖w‖ + Δ * ‖w‖ ^ (3 / 2 : ℝ) +
              a ^ (-(2 / 3 : ℝ)) * ‖w‖ ^ (5 / 2 : ℝ) ≤
            (CJ ^ 2 * K2 + CJ * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ)) *
              (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by linarith only [he1, he2, he3]
        have h2 : Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖w‖ + Δ * ‖w‖ ^ (3 / 2 : ℝ) +
              a ^ (-(2 / 3 : ℝ)) * ‖w‖ ^ (5 / 2 : ℝ)) ≤
            Cerr * ((CJ ^ 2 * K2 + CJ * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ)) * 7) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hCerr.le
          exact mul_le_mul_of_nonneg_left ha13_log43 (by positivity)
        dsimp only [Cpot_err]; linarith only [h2]
      linarith only [hV1, hpen, hcub, herr_le]
    -- Compare `(1 + (Re ζ_r)⁻¹)^Ppoly ≤ Czeta^Ppoly * a^(Ppoly/3) * (1 + y⁻¹)^Ppoly`
    set y : ℝ := (csqrt w).re
    have hy_pos : 0 < y := csqrt_re_pos_of_mem_slitPlane hw_slit
    have hζ_re_ge : clo * a ^ (-(1 / 3 : ℝ)) * y ≤ (airyZeta a Δ w).re :=
      hZeta_re ha_pos hΔ0 hΔx hw_slit (by rw [hw]; exact hS_ρw)
    have hζ_re_pos : 0 < (airyZeta a Δ w).re := lt_of_lt_of_le (by positivity) hζ_re_ge
    have hX_le : (1 + ((airyZeta a Δ w).re)⁻¹) ^ Ppoly ≤
        Czeta ^ Ppoly * a ^ (Ppoly / 3) * (1 + y⁻¹) ^ Ppoly := by
      have hinv : ((airyZeta a Δ w).re)⁻¹ ≤ clo⁻¹ * a ^ (1 / 3 : ℝ) * y⁻¹ := by
        have h1 := inv_anti₀ (by positivity : 0 < clo * a ^ (-(1 / 3 : ℝ)) * y) hζ_re_ge
        rw [mul_inv, mul_inv, ← Real.rpow_neg ha_pos.le, neg_neg] at h1
        exact h1
      have hCz1 : 1 ≤ Czeta := le_max_left _ _
      have hCz2 : clo⁻¹ ≤ Czeta := le_max_right _ _
      have ha13_ge1 : 1 ≤ a ^ (1 / 3 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
      have hbase : 1 + ((airyZeta a Δ w).re)⁻¹ ≤ Czeta * a ^ (1 / 3 : ℝ) * (1 + y⁻¹) := by
        have h1 : 1 ≤ Czeta * a ^ (1 / 3 : ℝ) := by nlinarith only [hCz1, ha13_ge1]
        have h2 : ((airyZeta a Δ w).re)⁻¹ ≤ Czeta * a ^ (1 / 3 : ℝ) * y⁻¹ := by
          refine hinv.trans ?_
          have : 0 ≤ a ^ (1 / 3 : ℝ) * y⁻¹ := by positivity
          calc clo⁻¹ * a ^ (1 / 3 : ℝ) * y⁻¹ = clo⁻¹ * (a ^ (1 / 3 : ℝ) * y⁻¹) := by ring
            _ ≤ Czeta * (a ^ (1 / 3 : ℝ) * y⁻¹) := mul_le_mul_of_nonneg_right hCz2 this
            _ = Czeta * a ^ (1 / 3 : ℝ) * y⁻¹ := by ring
        linarith only [h1, h2]
      have hpow := Real.rpow_le_rpow (by positivity) hbase (by linarith only [hPpoly1] : 0 ≤ Ppoly)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha_pos.le] at hpow
      have hdiv : (1 / 3 : ℝ) * Ppoly = Ppoly / 3 := by ring
      rwa [hdiv] at hpow
    -- Bound the inverse convolution series `∑' k, (e^{a Δ h_4} m_k^{(-1)}) * \widetilde{\mathcal F}^{(ℓ + k)}`
    have hinv_eq := airyHShifted_inversion (ℓ := ℓ) E_enc.k1_pos ha100 hN hN1 hμ hΔx hΦ hw_slit
      (by rw [hw]; exact hS_rho0)
    have hζ_sq_eq : airyZeta a Δ w ^ 2 = chartSq (btOf kappaStar Δ)
        ((btOf kappaStar Δ : ℂ) - airyB a Δ w) := by
      unfold airyZeta; rw [zetaB_sq_eq]
    have hterm_bd : ∀ k : ℕ,
        ‖(Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat (airyZeta a Δ w)).h) *
            multCoeff (-(a * Δ)) (p4DataHat (airyZeta a Δ w)).P k) *
          airyFTilde a Φ N μ r (ℓ + k) w‖ ≤
        (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) *
          (Cpoly * Czeta ^ Ppoly * Real.exp Cpot_err * a ^ P' * (1 + (ℓ : ℝ) / a) * MΦ *
            (1 + y⁻¹) ^ Ppoly) := by
      intro k
      have hC := (hCauchy ha_pos hΔ_c (u := w) (by rw [hw]; exact hS_ρc) hζ_re_pos.le hζ_sq_eq k).2
      have hF := hFT_bd (k := ℓ + k) hN hN1 hμ hNμ hΦ hw_slit (by rw [hw])
      have hlk : 1 + ((ℓ + k : ℕ) : ℝ) / a ≤ (1 + (ℓ : ℝ) / a) * (1 + (k : ℝ)) := by
        push_cast
        have hk0 : 0 ≤ (k : ℝ) := by positivity
        have hka : (k : ℝ) / a ≤ (k : ℝ) := div_le_self hk0 ha_ge1
        have hℓ0 : 0 ≤ (ℓ : ℝ) / a := by positivity
        have hdiv : ((ℓ : ℝ) + (k : ℝ)) / a = (ℓ : ℝ) / a + (k : ℝ) / a := add_div _ _ _
        nlinarith only [hdiv, hka, mul_nonneg hℓ0 hk0]
      have hexp_a : Real.exp (Cjet * airyLambda a r * ‖w‖) * Real.exp (airyPotV a Δ E Sw w) ≤
          Real.exp Cpot_err * a ^ Pexp := by
        rw [← Real.exp_add]
        have h1 : Cjet * airyLambda a r * ‖w‖ + airyPotV a Δ E Sw w ≤
            Cpot_err + Pexp * Real.log a := by
          rw [hw]
          have hlam' : Cjet * airyLambda a r * S ≤ Cjet * CL * K2 * Real.log a := by
            calc Cjet * airyLambda a r * S = Cjet * (airyLambda a r * S) := by ring
              _ ≤ Cjet * (CL * K2 * Real.log a) := mul_le_mul_of_nonneg_left hlam_S hCjet.le
              _ = Cjet * CL * K2 * Real.log a := by ring
          dsimp only [Pexp]; linarith only [hlam', hV_bd]
        calc Real.exp (Cjet * airyLambda a r * ‖w‖ + airyPotV a Δ E Sw w)
            ≤ Real.exp (Cpot_err + Pexp * Real.log a) := Real.exp_le_exp.2 h1
          _ = Real.exp Cpot_err * Real.exp (Real.log a * Pexp) := by rw [Real.exp_add, mul_comm Pexp]
          _ = Real.exp Cpot_err * a ^ Pexp := by rw [Real.rpow_def_of_pos ha_pos]
      have haP_eq : a ^ Ppoly * a ^ (Ppoly / 3) * a ^ Pexp = a ^ P' := by
        rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
      have h23 : ((3 / 2 : ℝ)⁻¹) ^ k = (2 / 3 : ℝ) ^ k := by norm_num
      rw [norm_mul]
      calc ‖Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat (airyZeta a Δ w)).h) *
              multCoeff (-(a * Δ)) (p4DataHat (airyZeta a Δ w)).P k‖ *
            ‖airyFTilde a Φ N μ r (ℓ + k) w‖
          ≤ ((3 / 2 : ℝ)⁻¹ ^ k * Real.exp (Cjet * airyLambda a r * ‖w‖)) *
              (Cpoly * a ^ Ppoly * (1 + ((ℓ + k : ℕ) : ℝ) / a) *
                (1 + ((airyZeta a Δ w).re)⁻¹) ^ Ppoly * MΦ * Real.exp (airyPotV a Δ E Sw w)) :=
            mul_le_mul hC hF (norm_nonneg _) (by positivity)
        _ = (2 / 3 : ℝ) ^ k * (1 + ((ℓ + k : ℕ) : ℝ) / a) * Cpoly * a ^ Ppoly *
              (1 + ((airyZeta a Δ w).re)⁻¹) ^ Ppoly * MΦ *
              (Real.exp (Cjet * airyLambda a r * ‖w‖) * Real.exp (airyPotV a Δ E Sw w)) := by
            rw [h23]; ring
        _ ≤ (2 / 3 : ℝ) ^ k * ((1 + (ℓ : ℝ) / a) * (1 + (k : ℝ))) * Cpoly * a ^ Ppoly *
              (Czeta ^ Ppoly * a ^ (Ppoly / 3) * (1 + y⁻¹) ^ Ppoly) * MΦ *
              (Real.exp Cpot_err * a ^ Pexp) := by
            gcongr
        _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) *
              (Cpoly * Czeta ^ Ppoly * Real.exp Cpot_err *
                (a ^ Ppoly * a ^ (Ppoly / 3) * a ^ Pexp) * (1 + (ℓ : ℝ) / a) * MΦ *
                (1 + y⁻¹) ^ Ppoly) := by ring
        _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ)) *
              (Cpoly * Czeta ^ Ppoly * Real.exp Cpot_err * a ^ P' * (1 + (ℓ : ℝ) / a) * MΦ *
                (1 + y⁻¹) ^ Ppoly) := by rw [haP_eq]
    have hsum := hasSum_two_thirds_one_add.mul_right
      (Cpoly * Czeta ^ Ppoly * Real.exp Cpot_err * a ^ P' * (1 + (ℓ : ℝ) / a) * MΦ *
        (1 + y⁻¹) ^ Ppoly)
    rw [← hinv_eq]
    refine (tsum_of_norm_bounded hsum hterm_bd).trans (le_of_eq ?_)
    dsimp only [Bcirc]; ring
  -- Apply `max_modulus_bound_disc` (`eq:L-MM`) on `closedBall 0 S` with `e = -1`, `θ = 1/2`!
  have hH_diff : DifferentiableOn ℂ (airyHShifted a Φ N μ r ℓ) (closedBall 0 S) :=
    airyHShifted_differentiableOn_closedBall (by linarith only [ha100]) hN1 hΔx hΦ hS_rho0
  have hη_pos : 0 < √S / 2 := by positivity
  have hη_ge : (1 / 2 : ℝ) ≤ √S / 2 := by
    have : 1 ≤ √S := Real.one_le_sqrt.2 hS_ge1; linarith only [this]
  have hfac_le : (2 + (√S / 2)⁻¹) / (1 - 1 / 2 : ℝ) ≤ 8 := by
    have hinv_le : (√S / 2)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hη_ge
      norm_num at this
      rw [inv_div]; exact this
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    linarith only [hinv_le]
  have hm_ge : max 1 Ppoly ≤ (m_mm : ℝ) := Nat.le_ceil _
  have hmm := max_modulus_bound_disc (f := airyHShifted a Φ N μ r ℓ) (c := 0) (e := -1)
    (R := S) (B := Bcirc) (D := 0) (P := Ppoly) (η := √S / 2) (U := 0)
    (y := fun w => (csqrt w).re) (m := m_mm) hS_pos (by simp) hH_diff hBcirc0 le_rfl hη_pos
    hm_ge hcirc_bd (θ := 1 / 2) (by norm_num) (by norm_num) u
    (by rw [sub_zero]; dsimp only [S]; linarith only [hu])
  simp only [zero_mul, sub_zero, Real.exp_zero, mul_one] at hmm
  have hpow_le : ((2 + (√S / 2)⁻¹) / (1 - 1 / 2 : ℝ)) ^ m_mm ≤ (8 : ℝ) ^ m_mm :=
    pow_le_pow_left₀ (by positivity) hfac_le m_mm
  calc ‖airyHShifted a Φ N μ r ℓ u‖
      ≤ Bcirc * ((2 + (√S / 2)⁻¹) / (1 - 1 / 2 : ℝ)) ^ m_mm := hmm
    _ ≤ Bcirc * (8 : ℝ) ^ m_mm := mul_le_mul_of_nonneg_left hpow_le hBcirc0
    _ = C * a ^ P' * (1 + (ℓ : ℝ) / a) * MΦ := by dsimp only [Bcirc, C]; ring

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.critical_slit_circle_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_slit_circle_witnesses

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.unfoldedW_divided_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedW_divided_difference

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.unfoldedW_re_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedW_re_sub_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.unfoldedW_eq_airyZeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedW_eq_airyZeta

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_eqL41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_eqL41

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.csqrt_re_eq_circle_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csqrt_re_eq_circle_identity

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyHShifted_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyHShifted_inversion

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_eqAirypoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_eqAirypoly

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_polynomial_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_polynomial_circle

end FormalResearch.ModularBootstrap.Spin.SpinZ
