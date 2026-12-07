module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.Design
public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroBump
public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroRegionTwo

/-!
# Products of `r` real strip factors `P_r(b) = ∏_{j=1}^r T_{χ(p_j)}(b)` (`upper_transfer.tex`, `ut:IIF`, `ut:I`, `ut:III`, `ut:Vac`)

For `p : Fin r → ℝ`, define the real-factor product `P_r(b) = ∏_{j : Fin r} T_{χ(p_j)}(b)` (`realFactorProd`)
and its real-axis value `tFacProd c p x = ∏_{j : Fin r} T_{χ(p_j)}(x)`.

By induction on `r` from the single-factor lemmas `InnerCombHyp.mul_blaschkeT`, `CombPhaseData.mul_blaschkeT`, and
`PhaseComb.mul_blaschkeT`, this module establishes:
* `innerCombHyp_mul_realFactorProd`, `combPhaseData_mul_realFactorProd`, `phaseComb_mul_realFactorProd`:
  all `K7`, `SD_V` and `FW-SD` hypotheses are stable under multiplication by `P_r` (`r` arbitrary);
* `tFacProd_ratio_le_eps`: `0 < P_r(x)` and `T_{ξ_*}(x)^r ≤ (1 + ε) P_r(x)` uniformly on Region II `x ≥ ξ_* + c^{-2/5}`;
* `tFacProd_ge_beyond`, `tFacProd_ge_window`, `tFacProd_window_bound`, `abs_tFacProd_le_band`, `abs_tFacProd_le_lobe`:
  the Region I, window, band, and lobe estimates for `P_r`;
* `finiteRealComb_transform`: Lemma `Φ` (`SD_V`) for general finite modifications times `P_r`;
* `bumpComb_k7W`, `bumpComb_globalP`, `bumpComb_transformP`: Lemma `K7` at every weight (`fw:FWM`), `SD_G` at order `p`,
  and Lemma `Φ` at order `p` for bumped general `(f, r)` designs.

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Bump FormalResearch.ModularBootstrap.Upper.Positivity
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Window.Cardy
open FormalResearch.ModularBootstrap.TwoLevel

/-! ### 1. Definitions and basic properties of `P_r` -/

/-- Product of `r` real strip factors `P_r(b) = ∏_{j : Fin r} T_{χ(p_j)}(b)` (`ut:IIF`). -/
noncomputable def realFactorProd {r : ℕ} (c : ℝ) (p : Fin r → ℝ) (b : ℂ) : ℂ :=
  ∏ j : Fin r, blaschkeT ((chiOfAiry c (p j) : ℝ) : ℂ) b

/-- Real-axis value `P_r(x) = ∏_{j : Fin r} T_{χ(p_j)}(x)` of the real factor product. -/
noncomputable def tFacProd {r : ℕ} (c : ℝ) (p : Fin r → ℝ) (x : ℝ) : ℝ :=
  ∏ j : Fin r, tFac (chiOfAiry c (p j)) x

/-- Sum of phases `∑_{j : Fin r} (iπ + φ_{χ(p_j)}(b))` of `P_r(b)` on `𝒩`. -/
noncomputable def realFactorPhase {r : ℕ} (c : ℝ) (p : Fin r → ℝ) (b : ℂ) : ℂ :=
  ∑ j : Fin r, tPhase ((chiOfAiry c (p j) : ℝ) : ℂ) b

lemma tFacProd_eq {r : ℕ} (c : ℝ) (p : Fin r → ℝ) (x : ℝ) :
    realFactorProd c p (x : ℂ) = ((tFacProd c p x : ℝ) : ℂ) := by
  unfold realFactorProd tFacProd
  simp_rw [tFac_eq]
  push_cast; rfl

lemma abs_tFac_le_one_fr (χ x : ℝ) : |tFac χ x| ≤ 1 := by
  unfold tFac
  rw [abs_mul]
  calc |Real.tanh (π * (x - χ) / 2)| * |Real.tanh (π * (x + χ) / 2)|
      ≤ 1 * 1 := mul_le_mul (Real.abs_tanh_lt_one _).le (Real.abs_tanh_lt_one _).le (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma abs_tFacProd_le_one {r : ℕ} (c : ℝ) (p : Fin r → ℝ) (x : ℝ) :
    |tFacProd c p x| ≤ 1 := by
  unfold tFacProd
  rw [Finset.abs_prod]
  calc ∏ j : Fin r, |tFac (chiOfAiry c (p j)) x|
      ≤ ∏ _j : Fin r, (1 : ℝ) := by
        gcongr with j _
        exact abs_tFac_le_one_fr _ _
    _ = 1 := by simp

lemma norm_realFactorProd_ofReal {r : ℕ} (c : ℝ) (p : Fin r → ℝ) (x : ℝ) :
    ‖realFactorProd c p (x : ℂ)‖ = |tFacProd c p x| := by
  rw [tFacProd_eq, Complex.norm_real, Real.norm_eq_abs]

lemma tFacProd_pos {r : ℕ} {c x : ℝ} {p : Fin r → ℝ}
    (hχ0 : ∀ j, 0 ≤ chiOfAiry c (p j)) (hχx : ∀ j, chiOfAiry c (p j) < x) :
    0 < tFacProd c p x :=
  Finset.prod_pos fun j _ => tFac_pos (hχ0 j) (hχx j)

/-! ### 2. Stability of `InnerCombHyp`, `CombPhaseData`, `PhaseComb` by induction on `r` -/

/-- Hypotheses (i), (iii) of Lemma `K7` are stable under multiplication by `P_r` for any `r : ℕ`. -/
theorem innerCombHyp_mul_realFactorProd {r : ℕ} {c' : ℝ} (p : Fin r → ℝ) {B : ℂ → ℂ}
    (h : InnerCombHyp c' B) :
    InnerCombHyp c' (fun b => realFactorProd c' p b * B b) := by
  induction r with
  | zero =>
    have e : (fun b => realFactorProd c' p b * B b) = B := by
      funext b; simp [realFactorProd]
    rwa [e]
  | succ r ih =>
    have e : (fun b => realFactorProd c' p b * B b) =
        fun b => blaschkeT ((chiOfAiry c' (p 0) : ℝ) : ℂ) b *
          (realFactorProd c' (fun j : Fin r => p j.succ) b * B b) := by
      funext b
      unfold realFactorProd
      rw [Fin.prod_univ_succ, mul_assoc]
    rw [e]
    exact (ih (fun j => p j.succ)).mul_blaschkeT (chiOfAiry c' (p 0))

/-- Hypothesis (ii) of Lemma `K7` (`CombPhaseData`) is stable under multiplication by `P_r`, with
`M ↦ M + r (π + C_φ)` and `Φ₁ ↦ Φ₁ + ∑_j (iπ + φ_{χ(p_j)})`. -/
theorem combPhaseData_mul_realFactorProd :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ {r : ℕ} {c' M : ℝ} {p : Fin r → ℝ} {B Φ₁ : ℂ → ℂ},
      CombPhaseData c' M B Φ₁ → (∀ j : Fin r, 0 ≤ chiOfAiry c' (p j)) →
      CombPhaseData c' (M + (r : ℝ) * (π + Cφ))
        (fun b => realFactorProd c' p b * B b)
        (fun b => Φ₁ b + realFactorPhase c' p b) := by
  obtain ⟨Cφ, hCφ, hmul⟩ := CombPhaseData.mul_blaschkeT
  refine ⟨Cφ, hCφ, ?_⟩
  intro r
  induction r with
  | zero =>
    intro c' M p B Φ₁ h _
    have e1 : (fun b => realFactorProd c' p b * B b) = B := by funext b; simp [realFactorProd]
    have e2 : (fun b => Φ₁ b + realFactorPhase c' p b) = Φ₁ := by funext b; simp [realFactorPhase]
    have e3 : M + ((0 : ℕ) : ℝ) * (π + Cφ) = M := by simp
    rw [e1, e2, e3]; exact h
  | succ r ih =>
    intro c' M p B Φ₁ h hχ
    have hstep := hmul (ih h (fun j => hχ j.succ)) (hχ 0)
    have e1 : (fun b => blaschkeT ((chiOfAiry c' (p 0) : ℝ) : ℂ) b *
        (realFactorProd c' (fun j : Fin r => p j.succ) b * B b)) =
        fun b => realFactorProd c' p b * B b := by
      funext b; unfold realFactorProd; rw [Fin.prod_univ_succ, mul_assoc]
    have e2 : (fun b => (Φ₁ b + realFactorPhase c' (fun j : Fin r => p j.succ) b) +
        tPhase ((chiOfAiry c' (p 0) : ℝ) : ℂ) b) =
        fun b => Φ₁ b + realFactorPhase c' p b := by
      funext b; unfold realFactorPhase; rw [Fin.sum_univ_succ]; ring
    have e3 : M + (r : ℝ) * (π + Cφ) + (π + Cφ) = M + ((r + 1 : ℕ) : ℝ) * (π + Cφ) := by
      push_cast; ring
    rw [e1, e2, e3] at hstep
    exact hstep

/-- The abstract `PhaseComb` (input of `SD_V`, `FW-SD`, `Φ`) is stable under multiplication by `P_r`,
with `M ↦ M + r (π + C_φ)`. -/
theorem phaseComb_mul_realFactorProd :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ {r : ℕ} {c' M : ℝ} {p : Fin r → ℝ} {B Φ₁ : ℂ → ℂ},
      PhaseComb c' M B Φ₁ → (∀ j : Fin r, 0 ≤ chiOfAiry c' (p j)) →
      PhaseComb c' (M + (r : ℝ) * (π + Cφ))
        (fun b => realFactorProd c' p b * B b)
        (fun b => Φ₁ b + realFactorPhase c' p b) := by
  obtain ⟨Cφ, hCφ, hmul⟩ := PhaseComb.mul_blaschkeT
  refine ⟨Cφ, hCφ, ?_⟩
  intro r
  induction r with
  | zero =>
    intro c' M p B Φ₁ h _
    have e1 : (fun b => realFactorProd c' p b * B b) = B := by funext b; simp [realFactorProd]
    have e2 : (fun b => Φ₁ b + realFactorPhase c' p b) = Φ₁ := by funext b; simp [realFactorPhase]
    have e3 : M + ((0 : ℕ) : ℝ) * (π + Cφ) = M := by simp
    rw [e1, e2, e3]; exact h
  | succ r ih =>
    intro c' M p B Φ₁ h hχ
    have hstep := hmul (ih h (fun j => hχ j.succ)) (hχ 0)
    have e1 : (fun b => blaschkeT ((chiOfAiry c' (p 0) : ℝ) : ℂ) b *
        (realFactorProd c' (fun j : Fin r => p j.succ) b * B b)) =
        fun b => realFactorProd c' p b * B b := by
      funext b; unfold realFactorProd; rw [Fin.prod_univ_succ, mul_assoc]
    have e2 : (fun b => (Φ₁ b + realFactorPhase c' (fun j : Fin r => p j.succ) b) +
        tPhase ((chiOfAiry c' (p 0) : ℝ) : ℂ) b) =
        fun b => Φ₁ b + realFactorPhase c' p b := by
      funext b; unfold realFactorPhase; rw [Fin.sum_univ_succ]; ring
    have e3 : M + (r : ℝ) * (π + Cφ) + (π + Cφ) = M + ((r + 1 : ℕ) : ℝ) * (π + Cφ) := by
      push_cast; ring
    rw [e1, e2, e3] at hstep
    exact hstep

/-! ### 3. Real-axis estimates for `P_r(x)` in Regions I, II, window, band and lobe -/

/-- Single factor ratio on Region II with arbitrary accuracy `ε > 0`:
for `c'` large, `|p| ≤ P_M` and `x ≥ ξ_* + c'^{-2/5}`, `0 < T_{χ(p)}(x)` and
`T_{ξ_*}(x) ≤ (1 + ε) T_{χ(p)}(x)`. -/
theorem tFac_ratio_le_eps (P_M : ℝ) (hP : 0 ≤ P_M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c' : ℝ in atTop, ∀ p : ℝ, |p| ≤ P_M → ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
      0 < tFac (chiOfAiry c' p) x ∧ tFac xiStar x ≤ (1 + ε) * tFac (chiOfAiry c' p) x := by
  obtain ⟨c₁, hc₁, hlow⟩ := tFac_ge_of_window
  have hκ := kappaAiry_pos
  have hξ := xiStar_pos
  set S : ℝ := P_M / kappaAiry with hSdef
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have e1 := eventually_mul_lambda_le (2 * S) 1 one_pos
  have e2 := eventually_mul_lambda_le (π * S) (c₁ * ε) (by positivity)
  filter_upwards [TwoZeroDesign.eventually_lambda_small S, e1, e2, eventually_ge_atTop (1 : ℝ)]
    with c' ⟨hl, hlS⟩ he1 he2 hc1 p hp x hx
  set u : ℝ := c' ^ (-(2 / 5 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hc1) _
  have hu1 : u ≤ 1 := rpow_neg_two_fifths_le_one hc1
  have hσle : |sigmaOfAiry p| ≤ S := by
    unfold sigmaOfAiry
    rw [abs_div, abs_neg, abs_of_pos hκ, hSdef]
    exact div_le_div_of_nonneg_right hp hκ.le
  have hχge : xiStar / 2 ≤ chiOfAiry c' p := by
    unfold chiOfAiry
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hσle) hl.le
    linarith only [this, hlS]
  have hdiff : |chiOfAiry c' p - xiStar| ≤ lambdaComb c' * S := by
    have : chiOfAiry c' p - xiStar = lambdaComb c' * sigmaOfAiry p := by unfold chiOfAiry; ring
    rw [this, abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left hσle hl.le
  have hlSu : 2 * lambdaComb c' * S ≤ u := by nlinarith only [he1, hu0]
  have hχx : chiOfAiry c' p ≤ x := by
    have := (abs_le.mp hdiff).2
    have h1 : 0 ≤ lambdaComb c' * S := mul_nonneg hl.le hS0
    linarith only [this, hlSu, hx, h1]
  have hlowx : c₁ * u ≤ tFac (chiOfAiry c' p) x := by
    set x₁ : ℝ := min x (xiStar + 1)
    have hx₁u : xiStar + u ≤ x₁ := le_min hx (by linarith only [hu1])
    have hx₁le : x₁ ≤ x := min_le_left _ _
    have h1 : c₁ * (x₁ - xiStar) ≤ tFac (chiOfAiry c' p) x₁ :=
      hlow hl hσle hlS (by linarith only [hx₁u, hlSu]) (min_le_right _ _)
    have h2 : tFac (chiOfAiry c' p) x₁ ≤ tFac (chiOfAiry c' p) x :=
      tFac_mono (by linarith only [hχge, hξ]) (by
        have := (abs_le.mp hdiff).2
        have h3 : 0 ≤ lambdaComb c' * S := mul_nonneg hl.le hS0
        linarith only [this, hlSu, hx₁u, h3]) hx₁le
    have h3 : c₁ * u ≤ c₁ * (x₁ - xiStar) := mul_le_mul_of_nonneg_left (by linarith only [hx₁u]) hc₁.le
    linarith only [h1, h2, h3]
  have hTpos : 0 < tFac (chiOfAiry c' p) x := lt_of_lt_of_le (by positivity) hlowx
  refine ⟨hTpos, ?_⟩
  have hLip := tFac_sub_le (χ := chiOfAiry c' p) (ξ := xiStar) (x := x)
    (by linarith only [hχge, hξ]) hξ.le hχx (by linarith only [hx, hu0])
  have hsmall : π * |chiOfAiry c' p - xiStar| ≤ c₁ * ε * u :=
    le_trans (mul_le_mul_of_nonneg_left hdiff Real.pi_pos.le) (by nlinarith only [he2])
  have h1 := (abs_le.mp hLip).1
  have h4 : c₁ * ε * u ≤ ε * tFac (chiOfAiry c' p) x := by
    have := mul_le_mul_of_nonneg_left hlowx hε.le
    linarith only [this]
  linarith only [h1, hsmall, h4]

/-- Product ratio on Region II (`ut:IIF`): for any `r : ℕ`, `P_M ≥ 0`, `ε > 0`, eventually for all
`p : Fin r → ℝ` with `|p_j| ≤ P_M` and all `x ≥ ξ_* + c'^{-2/5}`,
`0 < P_r(x)` and `T_{ξ_*}(x)^r ≤ (1 + ε) P_r(x)`. -/
theorem tFacProd_ratio_le_eps (r : ℕ) (P_M : ℝ) (hP : 0 ≤ P_M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c' : ℝ in atTop, ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) →
      ∀ x : ℝ, xiStar + c' ^ (-(2 / 5 : ℝ)) ≤ x →
        0 < tFacProd c' p x ∧ tFac xiStar x ^ r ≤ (1 + ε) * tFacProd c' p x := by
  have hcont : ContinuousAt (fun δ : ℝ => (1 + δ) ^ r) 0 := by fun_prop
  have hnhds : Iio (1 + ε) ∈ 𝓝 ((1 + (0 : ℝ)) ^ r) := by
    rw [add_zero, one_pow]; exact Iio_mem_nhds (by linarith only [hε])
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hnhds)
  have hδ2 : (1 + δ / 2) ^ r ≤ 1 + ε := by
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
      linarith only [hδpos]
    exact (hδ hmem).le
  filter_upwards [tFac_ratio_le_eps P_M hP (half_pos hδpos), eventually_gt_atTop (0 : ℝ)]
    with c' hfac hc' p hp x hx
  have hxi : xiStar < x := by
    have : 0 < c' ^ (-(2 / 5 : ℝ)) := Real.rpow_pos_of_pos hc' _
    linarith only [hx, this]
  have hTξ : 0 ≤ tFac xiStar x := (tFac_pos xiStar_pos.le hxi).le
  have hpos : 0 < tFacProd c' p x := Finset.prod_pos fun j _ => (hfac (p j) (hp j) x hx).1
  refine ⟨hpos, ?_⟩
  have hprod : tFac xiStar x ^ r ≤ (1 + δ / 2) ^ r * tFacProd c' p x := by
    calc tFac xiStar x ^ r
        = ∏ _j : Fin r, tFac xiStar x := by simp
      _ ≤ ∏ j : Fin r, ((1 + δ / 2) * tFac (chiOfAiry c' (p j)) x) := by
          gcongr with j _
          exact (hfac (p j) (hp j) x hx).2
      _ = (1 + δ / 2) ^ r * tFacProd c' p x := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  exact hprod.trans (mul_le_mul_of_nonneg_right hδ2 hpos.le)

/-- `P_r(x) ≥ c₁ (x - ξ_*)^r` beyond the window, `ξ_* + λ Σ₁ ≤ x ≤ ξ_* + 1` (`ut:I` Region I(b)). -/
theorem tFacProd_ge_beyond (r : ℕ) (P_M : ℝ) (hP : 0 ≤ P_M) :
    ∃ c₁ Sg1 : ℝ, 0 < c₁ ∧ 0 < Sg1 ∧ ∀ᶠ c' : ℝ in atTop, ∀ p : Fin r → ℝ,
      (∀ j, |p j| ≤ P_M) → ∀ x : ℝ, xiStar + lambdaComb c' * Sg1 ≤ x → x ≤ xiStar + 1 →
        c₁ * (x - xiStar) ^ r ≤ tFacProd c' p x := by
  obtain ⟨c₀, hc₀, hlow⟩ := tFac_ge_of_window
  have hκ := kappaAiry_pos
  set S : ℝ := P_M / kappaAiry with hSdef
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  refine ⟨c₀ ^ r, 2 * S + 1, by positivity, by positivity, ?_⟩
  filter_upwards [TwoZeroDesign.eventually_lambda_small S] with c' ⟨hl, hlS⟩ p hp x hx1 hx2
  have hσle : ∀ j, |sigmaOfAiry (p j)| ≤ S := fun j => by
    unfold sigmaOfAiry
    rw [abs_div, abs_neg, abs_of_pos hκ, hSdef]
    exact div_le_div_of_nonneg_right (hp j) hκ.le
  have h2S : xiStar + 2 * lambdaComb c' * S ≤ x := by nlinarith only [hx1, hl]
  have hxξ : 0 ≤ x - xiStar := by nlinarith only [h2S, hl, hS0]
  calc c₀ ^ r * (x - xiStar) ^ r
      = ∏ _j : Fin r, (c₀ * (x - xiStar)) := by rw [← mul_pow]; simp
    _ ≤ ∏ j : Fin r, tFac (chiOfAiry c' (p j)) x := by
        gcongr with j _
        exact hlow hl (hσle j) hlS h2S hx2
    _ = tFacProd c' p x := rfl

/-- `P_r(ξ_* + λσ) ≥ c₂ λ^r` on the compact window `σ_f(d) ≤ σ ≤ Σ₀`, uniformly on a compact family of
admissible designs (`ut:I` Region I(a)). -/
theorem tFacProd_ge_window {f r n : ℕ} {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : FiniteRealDesign.IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) (Sg0 : ℝ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ c' : ℝ in atTop, ∀ d ∈ 𝒦, ∀ σ : ℝ, d.sigmaF ≤ σ → σ ≤ Sg0 →
      c₂ * lambdaComb c' ^ r ≤ tFacProd c' d.p (xiStar + lambdaComb c' * σ) := by
  obtain ⟨c₀, hc₀, hmarg⟩ := hK.exists_margins hA
  obtain ⟨R, hR0, hRb⟩ := hK.exists_bound
  have hκ := kappaAiry_pos
  have hπ := Real.pi_pos
  set S : ℝ := max (R / kappaAiry) |Sg0| + 1 with hSdef
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  obtain ⟨CT, hCT0, hTev⟩ := twoZeroT_window_bound S hS0
  set δ₀ : ℝ := c₀ / kappaAiry with hδ₀
  have hδ₀pos : 0 < δ₀ := by rw [hδ₀]; positivity
  set c_one : ℝ := π * δ₀ / (4 * √2) with hcone
  have hc_one : 0 < c_one := by rw [hcone]; positivity
  refine ⟨c_one ^ r, by positivity, ?_⟩
  have hlam_small : ∀ᶠ c' : ℝ in atTop, CT * lambdaComb c' ≤ π / (4 * √2) := by
    have h := tendsto_lambdaComb_atTop.const_mul CT
    rw [mul_zero] at h
    exact h.eventually_le_const (by positivity)
  filter_upwards [hTev, hlam_small, eventually_gt_atTop (0 : ℝ)] with c' hTc hls hc' d hd σ hσ1 hσ2
  have hl := lambdaComb_pos' hc'
  have hσF : |d.sigmaF| ≤ R / kappaAiry := by
    show |-d.q / kappaAiry| ≤ R / kappaAiry
    rw [abs_div, abs_neg, abs_of_pos hκ]
    exact div_le_div_of_nonneg_right (hRb d hd).2.1 hκ.le
  have hσS : |σ| ≤ S := by
    rw [abs_le]
    have h1 := (abs_le.mp hσF).1
    have h2 : Sg0 ≤ |Sg0| := le_abs_self _
    have h3 : R / kappaAiry ≤ max (R / kappaAiry) |Sg0| := le_max_left _ _
    have h4 : |Sg0| ≤ max (R / kappaAiry) |Sg0| := le_max_right _ _
    constructor <;> linarith only [hσ1, hσ2, h1, h2, h3, h4, hSdef]
  calc c_one ^ r * lambdaComb c' ^ r
      = ∏ _j : Fin r, (c_one * lambdaComb c') := by rw [← mul_pow]; simp
    _ ≤ ∏ j : Fin r, tFac (chiOfAiry c' (d.p j)) (xiStar + lambdaComb c' * σ) := by
        gcongr with j _
        have hpS : |d.p j / kappaAiry| ≤ S := by
          rw [abs_div, abs_of_pos hκ]
          have h1 := div_le_div_of_nonneg_right ((hRb d hd).1 j) hκ.le
          have h2 : R / kappaAiry ≤ max (R / kappaAiry) |Sg0| := le_max_left _ _
          linarith only [h1, h2, hSdef]
        have hgap : δ₀ ≤ σ - sigmaOfAiry (d.p j) := by
          have hm := (hmarg d hd).1 j
          have h1 : d.sigmaF - sigmaOfAiry (d.p j) = (d.p j - d.q) / kappaAiry := by
            unfold FiniteRealDesign.sigmaF sigmaOfAiry; ring
          have h2 : δ₀ ≤ (d.p j - d.q) / kappaAiry := by
            rw [hδ₀]; exact div_le_div_of_nonneg_right hm hκ.le
          linarith only [hσ1, h1, h2]
        have hdiff := hTc σ (d.p j) hσS hpS
        have e1 : ((xiStar + lambdaComb c' * (-d.p j / kappaAiry) : ℝ) : ℂ) =
            ((chiOfAiry c' (d.p j) : ℝ) : ℂ) := rfl
        rw [e1, tFac_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff
        have hpos_g : 0 < σ - sigmaOfAiry (d.p j) := lt_of_lt_of_le hδ₀pos hgap
        have e2 : -d.p j / kappaAiry = sigmaOfAiry (d.p j) := rfl
        rw [e2, abs_of_pos hpos_g] at hdiff
        have hlo := (abs_le.mp hdiff).1
        have hCT' : CT * lambdaComb c' ^ 2 ≤ π * lambdaComb c' / (4 * √2) := by
          calc CT * lambdaComb c' ^ 2 = (CT * lambdaComb c') * lambdaComb c' := by ring
            _ ≤ (π / (4 * √2)) * lambdaComb c' := mul_le_mul_of_nonneg_right hls hl.le
            _ = π * lambdaComb c' / (4 * √2) := by ring
        have h3 : π * lambdaComb c' / (4 * √2) * (σ - sigmaOfAiry (d.p j)) ≤
            tFac (chiOfAiry c' (d.p j)) (xiStar + lambdaComb c' * σ) := by
          have h4 : CT * lambdaComb c' ^ 2 * (σ - sigmaOfAiry (d.p j)) ≤
              π * lambdaComb c' / (4 * √2) * (σ - sigmaOfAiry (d.p j)) :=
            mul_le_mul_of_nonneg_right hCT' hpos_g.le
          have e3 : π * lambdaComb c' / (2 * √2) * (σ - sigmaOfAiry (d.p j)) -
              π * lambdaComb c' / (4 * √2) * (σ - sigmaOfAiry (d.p j)) =
              π * lambdaComb c' / (4 * √2) * (σ - sigmaOfAiry (d.p j)) := by ring
          linarith only [hlo, h4, e3]
        have h5 : c_one * lambdaComb c' ≤ π * lambdaComb c' / (4 * √2) * (σ - sigmaOfAiry (d.p j)) := by
          rw [hcone]
          have : π * δ₀ / (4 * √2) * lambdaComb c' = π * lambdaComb c' / (4 * √2) * δ₀ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hgap (by positivity)
        exact h5.trans h3
    _ = tFacProd c' d.p (xiStar + lambdaComb c' * σ) := rfl

/-- Telescoping bound for finite products: if `|a_j - b_j| ≤ δ`, `|a_j| ≤ M`, `|b_j| ≤ M`, then
`|∏ a_j - ∏ b_j| ≤ r * M^{r-1} * δ`. -/
lemma abs_prod_sub_prod_le {r : ℕ} {a b : Fin r → ℝ} {M δ : ℝ} (hM : 0 ≤ M)
    (ha : ∀ j, |a j| ≤ M) (hb : ∀ j, |b j| ≤ M) (hab : ∀ j, |a j - b j| ≤ δ) :
    |∏ j : Fin r, a j - ∏ j : Fin r, b j| ≤ (r : ℝ) * M ^ (r - 1) * δ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * (∏ i : Fin r, a i.succ) - b 0 * (∏ i : Fin r, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin r, a i.succ) +
          b 0 * ((∏ i : Fin r, a i.succ) - (∏ i : Fin r, b i.succ)) := by ring
    rw [hsplit]
    have hprod_a : |∏ i : Fin r, a i.succ| ≤ M ^ r := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin r, |a i.succ| ≤ ∏ _i : Fin r, M := by gcongr with i _; exact ha i.succ
        _ = M ^ r := by simp
    have h1 : |(a 0 - b 0) * ∏ i : Fin r, a i.succ| ≤ M ^ r * δ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul hprod_a (hab 0) (abs_nonneg _) (pow_nonneg hM r)
    have hih := ih (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hab i.succ)
    have h2 : |b 0 * ((∏ i : Fin r, a i.succ) - (∏ i : Fin r, b i.succ))| ≤
        (r : ℝ) * M ^ r * δ := by
      rw [abs_mul]
      cases r with
      | zero => simp
      | succ k =>
        calc |b 0| * |(∏ i : Fin (k + 1), a i.succ) - (∏ i : Fin (k + 1), b i.succ)|
            ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * δ) :=
              mul_le_mul (hb 0) hih (abs_nonneg _) hM
          _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * δ := by rw [pow_succ]; ring
    have hsum : |(a 0 - b 0) * (∏ i : Fin r, a i.succ) +
        b 0 * ((∏ i : Fin r, a i.succ) - (∏ i : Fin r, b i.succ))| ≤
        M ^ r * δ + (r : ℝ) * M ^ r * δ := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hr1 : (r + 1 : ℕ) - 1 = r := Nat.add_sub_cancel r 1
    rw [hr1]
    push_cast
    linarith only [hsum]

/-- **Window approximation for `P_r(ξ_* + λσ)`** (`ut:Vac` proof): for `|σ|, |σ(p_j)| ≤ S`,
`|P_r(ξ_* + λσ) - (πλ/(2√2))^r ∏_j (σ - σ(p_j))| ≤ C λ^{r+1}`. -/
theorem tFacProd_window_bound (r : ℕ) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c' : ℝ in atTop, ∀ σ : ℝ, |σ| ≤ S → ∀ p : Fin r → ℝ,
      (∀ j, |sigmaOfAiry (p j)| ≤ S) →
      |tFacProd c' p (xiStar + lambdaComb c' * σ) -
          (π * lambdaComb c' / (2 * √2)) ^ r * ∏ j : Fin r, (σ - sigmaOfAiry (p j))| ≤
        C * lambdaComb c' ^ (r + 1) := by
  obtain ⟨CT, hCT0, hTev⟩ := twoZeroT_window_bound S hS
  have hκ := kappaAiry_pos
  have hπ := Real.pi_pos
  set M₀ : ℝ := (π / (2 * √2) + CT) * (2 * S) with hM₀
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  refine ⟨(r : ℝ) * M₀ ^ (r - 1) * (CT * (2 * S)), by positivity, ?_⟩
  filter_upwards [hTev, tendsto_lambdaComb_atTop.eventually_le_const (zero_lt_one : (0 : ℝ) < 1),
    eventually_gt_atTop (0 : ℝ)] with c' hTc hl1 hc' σ hσ p hp
  have hl := lambdaComb_pos' hc'
  set a : Fin r → ℝ := fun j => tFac (chiOfAiry c' (p j)) (xiStar + lambdaComb c' * σ) / lambdaComb c'
  set b : Fin r → ℝ := fun j => (π / (2 * √2)) * (σ - sigmaOfAiry (p j))
  have hab : ∀ j : Fin r, |a j - b j| ≤ CT * (2 * S) * lambdaComb c' := by
    intro j
    have hp' : |p j / kappaAiry| ≤ S := by
      have h := hp j
      unfold sigmaOfAiry at h
      rwa [neg_div, abs_neg] at h
    have hdiff := hTc σ (p j) hσ hp'
    have e1 : ((xiStar + lambdaComb c' * (-p j / kappaAiry) : ℝ) : ℂ) =
        ((chiOfAiry c' (p j) : ℝ) : ℂ) := rfl
    rw [e1, tFac_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff
    have e2 : -p j / kappaAiry = sigmaOfAiry (p j) := rfl
    rw [e2] at hdiff
    have hsub : |σ - sigmaOfAiry (p j)| ≤ 2 * S :=
      (abs_sub _ _).trans (by linarith only [hσ, hp j])
    have heq : a j - b j = (tFac (chiOfAiry c' (p j)) (xiStar + lambdaComb c' * σ) -
        π * lambdaComb c' / (2 * √2) * (σ - sigmaOfAiry (p j))) / lambdaComb c' := by
      dsimp only [a, b]; field_simp
    rw [heq, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    calc |tFac (chiOfAiry c' (p j)) (xiStar + lambdaComb c' * σ) -
            π * lambdaComb c' / (2 * √2) * (σ - sigmaOfAiry (p j))|
        ≤ CT * lambdaComb c' ^ 2 * |σ - sigmaOfAiry (p j)| := hdiff
      _ ≤ CT * lambdaComb c' ^ 2 * (2 * S) := by gcongr
      _ = CT * (2 * S) * lambdaComb c' * lambdaComb c' := by ring
  have hbM : ∀ j : Fin r, |b j| ≤ M₀ := fun j => by
    dsimp only [b]
    rw [abs_mul, abs_of_pos (show 0 < π / (2 * √2) by positivity)]
    have hsub : |σ - sigmaOfAiry (p j)| ≤ 2 * S :=
      (abs_sub _ _).trans (by linarith only [hσ, hp j])
    calc π / (2 * √2) * |σ - sigmaOfAiry (p j)|
        ≤ π / (2 * √2) * (2 * S) := by gcongr
      _ ≤ M₀ := by rw [hM₀]; nlinarith only [hCT0, hS]
  have haM : ∀ j : Fin r, |a j| ≤ M₀ := fun j => by
    have h1 : |a j| ≤ |b j| + |a j - b j| := by
      calc |a j| = |b j + (a j - b j)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : |b j| ≤ (π / (2 * √2)) * (2 * S) := by
      dsimp only [b]
      rw [abs_mul, abs_of_pos (show 0 < π / (2 * √2) by positivity)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hσ, hp j])) (by positivity)
    have h3 : |a j - b j| ≤ CT * (2 * S) := by
      have hCT2S : 0 ≤ CT * (2 * S) := by positivity
      exact (hab j).trans (by nlinarith only [hl1, hCT2S])
    rw [hM₀]; linarith only [h1, h2, h3]
  have hprod := abs_prod_sub_prod_le hM₀0 haM hbM hab
  have ha_eq : ∏ j : Fin r, a j = tFacProd c' p (xiStar + lambdaComb c' * σ) / lambdaComb c' ^ r := by
    dsimp only [a]; unfold tFacProd
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb_eq : ∏ j : Fin r, b j =
      (π / (2 * √2)) ^ r * ∏ j : Fin r, (σ - sigmaOfAiry (p j)) := by
    dsimp only [b]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfact : tFacProd c' p (xiStar + lambdaComb c' * σ) -
      (π * lambdaComb c' / (2 * √2)) ^ r * ∏ j : Fin r, (σ - sigmaOfAiry (p j)) =
      lambdaComb c' ^ r * (∏ j : Fin r, a j - ∏ j : Fin r, b j) := by
    rw [ha_eq, hb_eq]
    have hlne : lambdaComb c' ^ r ≠ 0 := (pow_pos hl r).ne'
    have hpow : (π * lambdaComb c' / (2 * √2)) ^ r = lambdaComb c' ^ r * (π / (2 * √2)) ^ r := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow, mul_sub, mul_div_cancel₀ _ hlne]
    ring
  rw [hfact, abs_mul, abs_of_pos (pow_pos hl r)]
  calc lambdaComb c' ^ r * |∏ j : Fin r, a j - ∏ j : Fin r, b j|
      ≤ lambdaComb c' ^ r * ((r : ℝ) * M₀ ^ (r - 1) * (CT * (2 * S) * lambdaComb c')) :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg hl.le r)
    _ = (r : ℝ) * M₀ ^ (r - 1) * (CT * (2 * S)) * lambdaComb c' ^ (r + 1) := by
        rw [pow_succ]; ring

/-- On the band `x ≥ ξ_* + 4 s λ`: `|P_r(x)| ≤ 2^r (x - ξ_*)^r` when `|σ(p_j)| ≤ s`. -/
lemma abs_tFacProd_le_band {r : ℕ} {c x s : ℝ} {p : Fin r → ℝ} (hl : 0 < lambdaComb c)
    (hp : ∀ j, |sigmaOfAiry (p j)| ≤ s) (hx : xiStar + 4 * s * lambdaComb c ≤ x) :
    |tFacProd c p x| ≤ 2 ^ r * (x - xiStar) ^ r := by
  unfold tFacProd
  rw [Finset.abs_prod, ← mul_pow]
  calc ∏ j : Fin r, |tFac (chiOfAiry c (p j)) x|
      ≤ ∏ _j : Fin r, (2 * (x - xiStar)) := by
        gcongr with j _
        have hs0 : 0 ≤ s := (abs_nonneg _).trans (hp j)
        have hxξ0 : 0 ≤ x - xiStar := by nlinarith only [hx, hl, hs0]
        refine (abs_tFac_le _ _).trans ?_
        have hx1 : x - chiOfAiry c (p j) = (x - xiStar) - lambdaComb c * sigmaOfAiry (p j) := by
          unfold chiOfAiry; ring
        have h1 : |x - chiOfAiry c (p j)| ≤ (x - xiStar) + lambdaComb c * s := by
          rw [hx1]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg hxξ0, abs_mul, abs_of_pos hl]
          have := mul_le_mul_of_nonneg_left (hp j) hl.le
          linarith only [this]
        have h2 : lambdaComb c * s ≤ (x - xiStar) / 4 := by nlinarith only [hx]
        have hpi : π < 3.15 := Real.pi_lt_d2
        have h5 : |x - chiOfAiry c (p j)| ≤ 5 / 4 * (x - xiStar) := by linarith only [h1, h2]
        calc π * |x - chiOfAiry c (p j)| / 2 ≤ π * (5 / 4 * (x - xiStar)) / 2 := by gcongr
          _ ≤ 2 * (x - xiStar) := by nlinarith only [hpi, hxξ0]
    _ = (2 * (x - xiStar)) ^ r := by simp

/-- On the lobe `0 ≤ x < ξ_*` with `λ S₁ ≤ ξ_* - x`: `|P_r(x)| ≤ π^r (ξ_* - x)^r` when `|σ(p_j)| ≤ S₁`. -/
lemma abs_tFacProd_le_lobe {r : ℕ} {c x S₁ : ℝ} {p : Fin r → ℝ} (hl : 0 < lambdaComb c)
    (hp : ∀ j, |sigmaOfAiry (p j)| ≤ S₁) (hxξ : x < xiStar)
    (hdx : lambdaComb c * S₁ ≤ xiStar - x) :
    |tFacProd c p x| ≤ π ^ r * (xiStar - x) ^ r := by
  unfold tFacProd
  rw [Finset.abs_prod, ← mul_pow]
  calc ∏ j : Fin r, |tFac (chiOfAiry c (p j)) x|
      ≤ ∏ _j : Fin r, (π * (xiStar - x)) := by
        gcongr with j _
        refine (abs_tFac_le _ _).trans ?_
        have h1 : |x - chiOfAiry c (p j)| ≤ 2 * (xiStar - x) := by
          have e : x - chiOfAiry c (p j) = -(xiStar - x) - lambdaComb c * sigmaOfAiry (p j) := by
            unfold chiOfAiry; ring
          rw [e]
          calc |-(xiStar - x) - lambdaComb c * sigmaOfAiry (p j)|
              ≤ |-(xiStar - x)| + |lambdaComb c * sigmaOfAiry (p j)| := abs_sub _ _
            _ = (xiStar - x) + lambdaComb c * |sigmaOfAiry (p j)| := by
                rw [abs_neg, abs_of_pos (by linarith only [hxξ]), abs_mul, abs_of_pos hl]
            _ ≤ (xiStar - x) + lambdaComb c * S₁ := by gcongr; exact hp j
            _ ≤ 2 * (xiStar - x) := by linarith only [hdx]
        have hπ := Real.pi_pos
        linarith only [mul_le_mul_of_nonneg_left h1 hπ.le]
    _ = (π * (xiStar - x)) ^ r := by simp

/-! ### 4. General finite modification + `P_r`: `PhaseComb`, `InnerCombHyp`, `SD_V` (for `ut:IIF`) -/

/-- General finite modification `B_D^{(f)}` multiplied by `P_r(b)` (`ut:IIF`). -/
noncomputable def finiteRealComb {r : ℕ} (c' : ℝ) (f N : ℕ) (η₀ : ℝ) (σ ε : ℕ → ℝ)
    (p : Fin r → ℝ) (b : ℂ) : ℂ :=
  realFactorProd c' p b * designComb c' f N η₀ σ ε b

/-- `InnerCombHyp` for `P_r · B_D^{(f)}`, uniformly over compact families of `(σ, ε, p)`. -/
theorem finiteRealComb_innerCombHyp (f N r : ℕ) (hf : 1 ≤ f) (hfN : f ≤ N) (M E : ℝ) :
    ∀ᶠ c' in atTop, ∀ σ ε : ℕ → ℝ, (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε k ∧ ε k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, InnerCombHyp c' (finiteRealComb c' f N (1 / 4) σ ε p) := by
  filter_upwards [phaseHyp_compact f N hf hfN M E (η₀ := 1 / 4) (by norm_num) le_rfl,
    designComb_innerCombHyp_of_admissible f hf (η₀ := 1 / 4) (by norm_num) le_rfl]
    with c' hph hin σ ε hσ hε p
  obtain ⟨hfN', hAd, -⟩ := hph σ ε hσ hε
  exact innerCombHyp_mul_realFactorProd p (hin N σ ε hfN' hAd)

/-- `PhaseComb` for `P_r · B_D^{(f)}`, uniformly over compact families of `(σ, ε, p)`. -/
theorem finiteRealComb_phaseComb (f N r : ℕ) (hf : 1 ≤ f) (hfN : f ≤ N) (M E P_M : ℝ) (_hP : 0 ≤ P_M) :
    ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ᶠ c' in atTop, ∀ σ ε : ℕ → ℝ,
      (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε k ∧ ε k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) →
      PhaseComb c' Mφ (finiteRealComb c' f N (1 / 4) σ ε p)
        (fun b => designPhi1 c' f N (1 / 4) σ ε b + realFactorPhase c' p b) := by
  obtain ⟨K, hKpos, hdec⟩ := designPhiDecomp_of_pairChange
  obtain ⟨A, hA0, hPC⟩ := designComb_phaseComb_of_decomp f hf (η₀ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨Cφ, hCφ, hmul⟩ := phaseComb_mul_realFactorProd
  have hκ := kappaAiry_pos
  set S : ℝ := P_M / kappaAiry with hSdef
  refine ⟨(A + K * 1) + (r : ℝ) * (π + Cφ), by positivity, ?_⟩
  filter_upwards [phaseHyp_compact f N hf hfN M E (η₀ := 1 / 4) (by norm_num) le_rfl,
    hdec f hf (η₀ := 1 / 4) (by norm_num) le_rfl, hPC,
    TwoZeroDesign.eventually_lambda_small S] with c' hph hdc hpc ⟨hl, hlS⟩ σ ε hσ hε p hp
  obtain ⟨hfN', hAd, hpch⟩ := hph σ ε hσ hε
  have hDec := hdc N σ ε 1 hfN' hAd hpch
  have hPc := hpc N σ ε (K * 1) hAd hDec
  have hχ : ∀ j : Fin r, 0 ≤ chiOfAiry c' (p j) := fun j => by
    have hσj : |sigmaOfAiry (p j)| ≤ S := by
      unfold sigmaOfAiry; rw [abs_div, abs_neg, abs_of_pos hκ, hSdef]
      exact div_le_div_of_nonneg_right (hp j) hκ.le
    unfold chiOfAiry
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hσj) hl.le
    linarith only [this, hlS, xiStar_pos]
  exact hmul hPc hχ

/-- **Lemma `Φ` (`SD_V`) for `P_r · B_D^{(f)}`** (`ut:IIF`): for `0 < θ < 2/3` there is `C ≥ 0` such that
eventually `‖ĥ(c' x²/3)‖ ≤ 𝒜_x (1 + C c'^{-1 + 3θ/2})` uniformly on the compact family and `x ≥ ξ_* + c'^{-θ}`. -/
theorem finiteRealComb_transform (f N r : ℕ) (hf : 1 ≤ f) (hfN : f ≤ N) (M E P_M : ℝ) (hP : 0 ≤ P_M)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 / 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c' in atTop, ∀ σ ε : ℕ → ℝ,
      (∀ k, f ≤ k → k ≤ N → |σ k| ≤ M) →
      (∀ k, f < k → k ≤ N → 0 ≤ ε k ∧ ε k ≤ E * lambdaComb c') →
      ∀ p : Fin r → ℝ, (∀ j, |p j| ≤ P_M) →
      ∀ x : ℝ, xiStar + c' ^ (-θ) ≤ x →
        ‖edgeHankel c' (fun b => sechSqProfile b * finiteRealComb c' f N (1 / 4) σ ε p b)
            (c' * x ^ 2 / 3)‖ ≤
          combAmplitude c' x * (1 + C * c' ^ (-1 + 3 * θ / 2)) := by
  obtain ⟨Mφ, hMφ, hP'⟩ := finiteRealComb_phaseComb f N r hf hfN M E P_M hP
  obtain ⟨C, hC, hT⟩ := lemma_Phi_transform_of_phase hMφ hθ0 hθ1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP', hT, finiteRealComb_innerCombHyp f N r hf hfN M E]
    with c' hPc hTc hIc σ ε hσ hε p hp x hx
  exact hTc _ _ (hPc σ ε hσ hε p hp) (hIc σ ε hσ hε p).edgeHankelHyp x hx

/-! ### 5. The bumped general `(f, r)` design comb: `K7` at every weight, `SD_G` and `Φ` at order `p` -/

namespace FiniteRealDesign

variable {f r n : ℕ}

/-- The unbumped full comb `P_r · B_D^{(f)}` of a design `d`. -/
noncomputable def fullComb (d : FiniteRealDesign f r n) (c : ℝ) (b : ℂ) : ℂ :=
  realFactorProd c d.p b * d.comb c b

/-- The bumped base comb `B_D^{(f),(p)}` with base cut `f + n` and cut `N'`. -/
noncomputable def bumpedBase (bd : BumpData) (d : FiniteRealDesign f r n) (c : ℝ) (N' : ℕ) : ℂ → ℂ :=
  bumpedComb bd c f (f + n) N' (1 / 4) d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k)

/-- The bumped full comb `P_r · B_D^{(f),(p)}` (`ut:III`, `ut:Vac`). -/
noncomputable def bumpComb (bd : BumpData) (d : FiniteRealDesign f r n) (c : ℝ) (N' : ℕ) : ℂ → ℂ :=
  fun b => realFactorProd c d.p b * d.bumpedBase bd c N' b

end FiniteRealDesign

open FiniteRealDesign

theorem bumpComb_phaseHyp (hf : 1 ≤ f) (bd : BumpData) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      PhaseHyp c f N' (1 / 4) (bumpSigma c (f + n) d.sigmaSeq)
        (bumpEps bd c (f + n) (1 / 4) (fun k => lambdaComb c * d.epsHatSite k)) 2 := by
  obtain ⟨M, E, _, _, hb⟩ := hK.exists_comb_bounds hA
  filter_upwards [phaseHyp_compact f (f + n) hf (Nat.le_add_right f n) M E (η₀ := 1 / 4) (by norm_num) le_rfl,
    bumped_phaseHyp bd f hf (η₀ := 1 / 4) (by norm_num) le_rfl,
    eventually_gt_atTop (0 : ℝ)] with c hc hb' hc0 d hd N' hN'
  have hl := Upper.Window.Cardy.lambdaComb_pos' hc0
  have hfb := comb_family_bounds hl (hb d hd)
  have h1 := hc d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) hfb.1 hfb.2
  have h2 := hb' (f + n) N' d.sigmaSeq (fun k => lambdaComb c * d.epsHatSite k) 1 h1 hN'
  norm_num at h2
  exact h2

theorem bumpComb_innerCombHyp (hf : 1 ≤ f) (bd : BumpData) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → InnerCombHyp c (d.bumpComb bd c N') := by
  filter_upwards [bumpComb_phaseHyp hf bd hK hA,
    designComb_innerCombHyp_of_admissible f hf (η₀ := 1 / 4) (by norm_num) le_rfl]
    with c hph hin d hd N' hN'
  obtain ⟨hfN, hAd, -⟩ := hph d hd N' hN'
  exact innerCombHyp_mul_realFactorProd d.p (hin N' _ _ hfN hAd)

theorem bumpComb_phaseComb (hf : 1 ≤ f) (bd : BumpData) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      PhaseComb c Mφ (d.bumpComb bd c N')
        (fun b => designPhi1 c f N' (1 / 4) (bumpSigma c (f + n) d.sigmaSeq)
          (bumpEps bd c (f + n) (1 / 4) (fun k => lambdaComb c * d.epsHatSite k)) b +
            realFactorPhase c d.p b) := by
  obtain ⟨S, hS0, hS⟩ := hK.exists_sigmaP_bound
  obtain ⟨K, hKpos, hdec⟩ := designPhiDecomp_of_pairChange
  obtain ⟨A, hA0, hPC⟩ := designComb_phaseComb_of_decomp f hf (η₀ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨Cφ, hCφ, hmul⟩ := phaseComb_mul_realFactorProd
  refine ⟨(A + K * 2) + (r : ℝ) * (π + Cφ), by positivity, ?_⟩
  filter_upwards [bumpComb_phaseHyp hf bd hK hA, hdec f hf (η₀ := 1 / 4) (by norm_num) le_rfl,
    hPC, TwoZeroDesign.eventually_lambda_small S] with c hph hdc hpc ⟨hl, hlS⟩ d hd N' hN'
  obtain ⟨hfN, hAd, hpch⟩ := hph d hd N' hN'
  have hDec := hdc N' _ _ 2 hfN hAd hpch
  have hP := hpc N' _ _ (K * 2) hAd hDec
  have hχ : ∀ j : Fin r, 0 ≤ chiOfAiry c (d.p j) := fun j => by
    unfold chiOfAiry
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hS d hd j)) hl.le
    linarith only [this, hlS, xiStar_pos]
  exact hmul hP hχ

/-- **Lemma `K7` at every weight (`fw:FWM`) for the bumped general `(f, r)` comb**:
membership `g_w ∈ Ā_w`, decay `C e^{-c'L - πx}`, vacuum identity and `|½ h_vac| ≤ 2^m`,
uniformly on compact families and in the cut `N' ≥ f + n`. -/
theorem bumpComb_k7W (hf : 1 ≤ f) (prob : FixedWeightProblem) (bd : BumpData)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → K7ConclusionW prob c (d.bumpComb bd c N') := by
  obtain ⟨S, _, hS⟩ := hK.exists_sigmaP_bound
  obtain ⟨K, hKpos, hdec⟩ := designPhiDecomp_of_pairChange
  obtain ⟨A, hA0, hPC⟩ := designComb_phaseComb_of_decomp f hf (η₀ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨A', hA'0, hPh⟩ := designComb_combPhaseData_of_decomp f hf (η₀ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨Cφ, hCφ, hmulP⟩ := phaseComb_mul_realFactorProd
  obtain ⟨Cφ', hCφ', hmulD⟩ := combPhaseData_mul_realFactorProd
  obtain ⟨Cε, c₁, hCε, _, hF⟩ := fwsdAmplitudeInput_of_phase (prob.w - 1)
  have _ := cosC_pos
  have hM₁ : 0 ≤ ampM0 + ((A + K * 2) + (r : ℝ) * (π + Cφ)) := by unfold ampM0; positivity
  have hM₂ : 0 ≤ ampM0' + ((A + K * 2) + (r : ℝ) * (π + Cφ)) := by unfold ampM0'; positivity
  obtain ⟨c₀, _, hK7⟩ := k7_membership_vacuum_of_fwsd (prob := prob) hM₁ hM₂ hCε
  filter_upwards [bumpComb_phaseHyp hf bd hK hA, hdec f hf (η₀ := 1 / 4) (by norm_num) le_rfl,
    hPC, hPh, bumpComb_innerCombHyp hf bd hK hA, eventually_ge_atTop c₀, eventually_ge_atTop c₁,
    eventually_ge_atTop (12 * prob.totalShift), TwoZeroDesign.eventually_lambda_small S]
    with c hph hdc hpc hphd hin hc hc₁' hsh ⟨hl, hlS⟩ d hd N' hN'
  obtain ⟨hfN, hAd, hpch⟩ := hph d hd N' hN'
  have hDec := hdc N' _ _ 2 hfN hAd hpch
  have hP := hpc N' _ _ (K * 2) hAd hDec
  have hχ : ∀ j : Fin r, 0 ≤ chiOfAiry c (d.p j) := fun j => by
    unfold chiOfAiry
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hS d hd j)) hl.le
    linarith only [this, hlS, xiStar_pos]
  have hPT := hmulP hP hχ
  have hD := hmulD (hphd N' _ _ (K * 2) hAd hDec) hχ
  exact hK7 hc (by linarith only [hsh]) (hin d hd N' hN') hD (hF hc₁' hPT)

/-- **`SD_G` at order `p` (`fw:e1.3`)** for the bumped general `(f, r)` comb. -/
theorem bumpComb_globalP (hf : 1 ≤ f) (bd : BumpData) (p : ℕ) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ x : ℝ, 0 < x →
      1 ≤ 4 * π * c * x / 3 →
      Real.exp (c * edgeL x) *
        ‖edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)‖ ≤
          K * √(c / x) * (1 / x) ^ p := by
  obtain ⟨K, hK0, hKe⟩ := edge_global_bound_P p
  refine ⟨K, hK0, ?_⟩
  filter_upwards [bumpComb_innerCombHyp hf bd hK hA, eventually_gt_atTop (0 : ℝ)]
    with c hI hc d hd N' hN' x hx hk
  have h := hKe (combH0 (d.bumpComb bd c N')) π 8 1 Real.pi_pos (hI d hd N' hN').edgeHankelHyp zero_le_one
    (hI d hd N' hN').edgeSechBound c x hc hx hk
  rw [mul_one] at h
  exact h

/-- **Lemma `Φ` at order `p` (`fw:e1.4`)** for the bumped general `(f, r)` comb. -/
theorem bumpComb_transformP (hf : 1 ≤ f) (bd : BumpData) (p : ℕ) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 / 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' → ∀ x : ℝ, xiStar + c ^ (-θ) ≤ x →
      ‖edgeHankelP p c (fun b => sechSqProfile b * d.bumpComb bd c N' b) (c * x ^ 2 / 3)‖ ≤
        combAmplitude c x * fwsdRatio p x * (1 + C * c ^ (-1 + 3 * θ / 2)) := by
  obtain ⟨Mφ, hMφ, hP⟩ := bumpComb_phaseComb hf bd hK hA
  obtain ⟨C, hC, hT⟩ := lemma_Phi_transform_of_phase_P p hMφ hθ0 hθ1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP, hT, bumpComb_innerCombHyp hf bd hK hA] with c hP' hT' hI d hd N' hN' x hx
  exact hT' _ _ (hP' d hd N' hN') (hI d hd N' hN').edgeHankelHyp x hx

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.innerCombHyp_mul_realFactorProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms innerCombHyp_mul_realFactorProd

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.combPhaseData_mul_realFactorProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combPhaseData_mul_realFactorProd

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.phaseComb_mul_realFactorProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseComb_mul_realFactorProd

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.tFacProd_ratio_le_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tFacProd_ratio_le_eps

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.bumpComb_k7W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bumpComb_k7W

end FormalResearch.ModularBootstrap.Upper.FiniteReal
