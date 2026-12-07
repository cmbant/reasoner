module

public import FormalResearch.ModularBootstrap.Duality.Primal.StripAnalytic
public import FormalResearch.ModularBootstrap.Mixtures.CommonSource
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# General dominated sources `(H_{w, λ})` (`dual_spectrum.tex`, `ds:source-floor`)

Formalizes the standing fixed-charge source class `(H_{w, λ})` of `dual_spectrum.tex`
(lines 18–47) for an **arbitrary** finite real signed Borel measure `λ` on `[0, S_λ]`, without
restricting to finitely atomic shift measures:

* `DominatedSource`: integer weight `w ≥ 1`, compact shift bound `S ≥ 0`, finite real signed
  Borel measure `λ : SignedMeasure ℝ` supported on `[0, S]` (`λ.totalVariation (Icc 0 S)ᶜ = 0`),
  comparison product `Q₀ : FixedWeightProblem` of weight `w`, floor constant `d > 0`, and charge
  `a > 0` with `S ≤ a`, `Q₀.totalShift ≤ a`, and `d * Q₀.cardyV a t ≤ V(t)` for all `t > 0`,
  where `V(t) = ∫ r, K^{(w)}_{a - r}(t) dλ(r)`.
* Continuity of `V(t) / t^{w-1}` and `V(t)` on `ℝ` (`continuous_cardyVReduced`,
  `continuous_cardyV`), sandwich `d V_{w,Q₀} ≤ V ≤ ‖λ‖_TV K_a`, Laplace identity
  `2π ∫₀^∞ V(t) e^{-2πβt} dt = β^{-w} v(1/β)` (`cardyV_laplace`), small-temperature vacuum sign
  `g_vac(Ξ_β) < 0` (`exists_small_beta_gVac_neg`), Cartesian weight bounds (`rhoDensity_le_cardyWeight`,
  `rhoDensity_ge_cardyWeight_large`), test-class transfer to `Q₀` (`testClass_toQ₀`), fixed-charge
  strip bound (`dsl_strip_fixed_a_dom`), and tail decay `t^{w-1} ≤ ε V(t)` (`tail_of_dom`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform ENNReal

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.WeightAxioms

/-! ### Joint continuity of `kernelKReduced` and `kernelK` -/

/-- Joint continuity of `(α, t) ↦ kernelKReduced w α t` on `ℝ × ℝ`. -/
lemma continuous_kernelKReduced_prod (w : ℕ) :
    Continuous (fun p : ℝ × ℝ => kernelKReduced w p.1 p.2) := by
  unfold kernelKReduced
  refine continuous_const.mul ?_
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  let R : ℝ := max |p₀.1| |p₀.2| + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max |p₀.1| |p₀.2| := le_trans (abs_nonneg _) (le_max_left _ _)
    linarith only [this]
  let M : ℕ → ℝ := fun k => (4 * π ^ 2 * R * R) ^ k / (k.factorial : ℝ)
  have hM : Summable M := Real.summable_pow_div_factorial _
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hcont_unif : ContinuousOn (fun p : ℝ × ℝ => ∑' k : ℕ, kernelKTerm w p.1 p.2 k) K := by
    refine continuousOn_tsum (fun k => (by unfold kernelKTerm; fun_prop :
        Continuous (fun p : ℝ × ℝ => kernelKTerm w p.1 p.2 k)).continuousOn) hM ?_
    intro k p hp
    unfold kernelKTerm
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hfac2_pos : (0 : ℝ) < ((k + w - 1).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos hfac_pos hfac2_pos)]
    have hfac : (1 : ℝ) ≤ ((k + w - 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hp1 : |p.1| ≤ R := abs_le.mpr hp.1
    have hp2 : |p.2| ≤ R := abs_le.mpr hp.2
    have h1 : |4 * π ^ 2 * p.1 * p.2| ≤ 4 * π ^ 2 * R * R := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ)),
        abs_of_pos (sq_pos_of_pos Real.pi_pos)]
      have hmul : |p.1| * |p.2| ≤ R * R :=
        mul_le_mul hp1 hp2 (abs_nonneg _) hR_pos.le
      nlinarith only [hmul, sq_nonneg π]
    calc |4 * π ^ 2 * p.1 * p.2| ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ))
        ≤ (4 * π ^ 2 * R * R) ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ)) := by
          gcongr
      _ ≤ (4 * π ^ 2 * R * R) ^ k / (k.factorial : ℝ) := by
          refine div_le_div_of_nonneg_left (pow_nonneg (by positivity) k) hfac_pos ?_
          nlinarith only [hfac, hfac_pos]
  have hmem1 : p₀.1 ∈ Ioo (-R) R :=
    ⟨by have := neg_abs_le p₀.1; have := le_max_left |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹- |p₀.1| ≤ p₀.1›],
     by have := le_abs_self p₀.1; have := le_max_left |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹p₀.1 ≤ |p₀.1|›]⟩
  have hmem2 : p₀.2 ∈ Ioo (-R) R :=
    ⟨by have := neg_abs_le p₀.2; have := le_max_right |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹- |p₀.2| ≤ p₀.2›],
     by have := le_abs_self p₀.2; have := le_max_right |p₀.1| |p₀.2|; dsimp [R]; linarith only [this, ‹p₀.2 ≤ |p₀.2|›]⟩
  have hnhds : K ∈ 𝓝 p₀ :=
    mem_of_superset (prod_mem_nhds (Ioo_mem_nhds hmem1.1 hmem1.2) (Ioo_mem_nhds hmem2.1 hmem2.2))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact hcont_unif.continuousAt hnhds

/-- Joint continuity of `(α, t) ↦ kernelK w α t` on `ℝ × ℝ`. -/
lemma continuous_kernelK_prod (w : ℕ) :
    Continuous (fun p : ℝ × ℝ => kernelK w p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => kernelK w p.1 p.2) =
      fun p => p.2 ^ (w - 1) * kernelKReduced w p.1 p.2 := by
    ext p; exact kernelK_eq_pow_mul_reduced w p.1 p.2
  rw [heq]
  exact (continuous_snd.pow _).mul (continuous_kernelKReduced_prod w)

/-! ### The general dominated source class `(H_{w, λ})` -/

/-- A general dominated source `(H_{w, λ})` at fixed charge `n = 12 a` (`dual_spectrum.tex`,
`ds:source-floor`): integer weight `w ≥ 1`, finite real signed Borel measure `λ` supported on
`[0, S]`, fixed comparison product `Q₀` of weight `w`, floor constant `d > 0`, and charge `a > 0`
with `a ≥ max S Q₀.totalShift` and `d * V_{w,Q₀}(a, t) ≤ V(t)` for all `t > 0`. -/
structure DominatedSource where
  w : ℕ
  hw : 1 ≤ w
  S : ℝ
  hS : 0 ≤ S
  lam : SignedMeasure ℝ
  hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0
  Q₀ : FixedWeightProblem
  hQ₀_w : Q₀.w = w
  d : ℝ
  hd : 0 < d
  a : ℝ
  ha_pos : 0 < a
  hS_le : S ≤ a
  hQ₀_le : Q₀.totalShift ≤ a
  hfloor : ∀ t : ℝ, 0 < t →
    d * Q₀.cardyV a t ≤
      (∫ r, kernelK w (a - r) t ∂lam.toJordanDecomposition.posPart) -
      (∫ r, kernelK w (a - r) t ∂lam.toJordanDecomposition.negPart)

namespace DominatedSource

variable (D : DominatedSource)

/-- Positive part `λ⁺` of the Jordan decomposition of `λ`. -/
noncomputable def posPart : Measure ℝ := D.lam.toJordanDecomposition.posPart

/-- Negative part `λ⁻` of the Jordan decomposition of `λ`. -/
noncomputable def negPart : Measure ℝ := D.lam.toJordanDecomposition.negPart

instance : IsFiniteMeasure D.posPart := by
  unfold posPart; infer_instance

instance : IsFiniteMeasure D.negPart := by
  unfold negPart; infer_instance

lemma posPart_compl_Icc : D.posPart (Icc 0 D.S)ᶜ = 0 := by
  have h := D.hsupp
  rw [SignedMeasure.totalVariation, add_apply] at h
  exact (add_eq_zero.mp h).1

lemma negPart_compl_Icc : D.negPart (Icc 0 D.S)ᶜ = 0 := by
  have h := D.hsupp
  rw [SignedMeasure.totalVariation, add_apply] at h
  exact (add_eq_zero.mp h).2

lemma ae_mem_Icc_posPart : ∀ᵐ r ∂D.posPart, r ∈ Icc 0 D.S := by
  have h := measure_eq_zero_iff_ae_notMem.1 D.posPart_compl_Icc
  exact h.mono fun r hr => Set.notMem_compl_iff.1 hr

lemma ae_mem_Icc_negPart : ∀ᵐ r ∂D.negPart, r ∈ Icc 0 D.S := by
  have h := measure_eq_zero_iff_ae_notMem.1 D.negPart_compl_Icc
  exact h.mono fun r hr => Set.notMem_compl_iff.1 hr

/-- Integral of a real function against the finite signed Borel measure `λ = λ⁺ - λ⁻`. -/
noncomputable def signedInt (f : ℝ → ℝ) : ℝ :=
  (∫ r, f r ∂D.posPart) - (∫ r, f r ∂D.negPart)

/-- Total variation `‖λ‖_TV = |λ|(ℝ) = λ⁺(ℝ) + λ⁻(ℝ)`. -/
noncomputable def tv : ℝ := (D.lam.totalVariation univ).toReal

lemma tv_eq : D.tv = D.posPart.real univ + D.negPart.real univ := by
  unfold tv posPart negPart Measure.real
  rw [SignedMeasure.totalVariation, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma tv_nonneg : 0 ≤ D.tv := ENNReal.toReal_nonneg

lemma integrable_of_continuous_posPart {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f D.posPart := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := D.S)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_Icc_posPart] with r hr using hB r hr

lemma integrable_of_continuous_negPart {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f D.negPart := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := D.S)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_Icc_negPart] with r hr using hB r hr

lemma abs_signedInt_le {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (_hM : 0 ≤ M)
    (hbd : ∀ r ∈ Icc 0 D.S, |f r| ≤ M) :
    |D.signedInt f| ≤ D.tv * M := by
  unfold signedInt
  have h1 : |∫ r, f r ∂D.posPart| ≤ D.posPart.real univ * M := by
    calc |∫ r, f r ∂D.posPart|
        ≤ ∫ r, |f r| ∂D.posPart := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _r, M ∂D.posPart := by
          refine integral_mono_ae (D.integrable_of_continuous_posPart hf).abs (integrable_const M) ?_
          filter_upwards [D.ae_mem_Icc_posPart] with r hr using hbd r hr
      _ = D.posPart.real univ * M := by rw [integral_const, smul_eq_mul]
  have h2 : |∫ r, f r ∂D.negPart| ≤ D.negPart.real univ * M := by
    calc |∫ r, f r ∂D.negPart|
        ≤ ∫ r, |f r| ∂D.negPart := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _r, M ∂D.negPart := by
          refine integral_mono_ae (D.integrable_of_continuous_negPart hf).abs (integrable_const M) ?_
          filter_upwards [D.ae_mem_Icc_negPart] with r hr using hbd r hr
      _ = D.negPart.real univ * M := by rw [integral_const, smul_eq_mul]
  rw [D.tv_eq]
  have habs := abs_sub (∫ r, f r ∂D.posPart) (∫ r, f r ∂D.negPart)
  nlinarith only [habs, h1, h2]

/-- The central charge parameter `c̃ = 12 a`. -/
noncomputable def cTilde : ℝ := 12 * D.a

lemma cTilde_pos : 0 < D.cTilde := by unfold cTilde; linarith only [D.ha_pos]

lemma cTilde_div_12 : D.cTilde / 12 = D.a := by unfold cTilde; ring

/-- Cardy weight `V(t) = ∫_{[0, S]} K^{(w)}_{a - r}(t) dλ(r)`. -/
noncomputable def cardyV (t : ℝ) : ℝ :=
  D.signedInt fun r => kernelK D.w (D.a - r) t

/-- Reduced Cardy weight `V(t) / t^{w - 1}` extended continuously to `ℝ`. -/
noncomputable def cardyVReduced (t : ℝ) : ℝ :=
  D.signedInt fun r => kernelKReduced D.w (D.a - r) t

/-- Cardy density `ρ_C(t) = 2π V(t)`. -/
noncomputable def cardyDensity (t : ℝ) : ℝ := 2 * π * D.cardyV t

/-- Cartesian Cardy density `((w - 1)! / (2π)^w) * (2π V_red(t))`. -/
noncomputable def rhoDensity (t : ℝ) : ℝ :=
  ((D.w - 1).factorial : ℝ) / (2 * π) ^ D.w * (2 * π * D.cardyVReduced t)

/-- Source function `v(b) = e^{2π a b} ∫_{[0, S]} e^{-2π r b} dλ(r)`. -/
noncomputable def srcFun (b : ℝ) : ℝ :=
  Real.exp (2 * π * D.a * b) * D.signedInt fun r => Real.exp (-2 * π * r * b)

lemma cardyV_eq_pow_mul_reduced (t : ℝ) :
    D.cardyV t = t ^ (D.w - 1) * D.cardyVReduced t := by
  unfold cardyV cardyVReduced signedInt
  have hfun : (fun r => kernelK D.w (D.a - r) t) =
      fun r => t ^ (D.w - 1) * kernelKReduced D.w (D.a - r) t := by
    ext r; exact kernelK_eq_pow_mul_reduced D.w (D.a - r) t
  rw [hfun, integral_const_mul, integral_const_mul]
  ring

private lemma continuous_integral_kernelKReduced (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 D.S) :
    Continuous fun t : ℝ => ∫ r, kernelKReduced D.w (D.a - r) t ∂μ := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  let K : Set (ℝ × ℝ) := Icc (D.a - D.S) D.a ×ˢ Icc (t₀ - 1) (t₀ + 1)
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
    (continuous_kernelKReduced_prod D.w).continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · refine Eventually.of_forall fun t => ?_
    exact ((continuous_kernelKReduced_prod D.w).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith only : t₀ - 1 < t₀)
      (by linarith only : t₀ < t₀ + 1)] with t ht
    filter_upwards [hsupp] with r hr
    exact hB (D.a - r, t) ⟨⟨by linarith only [hr.2], by linarith only [hr.1]⟩, ht⟩
  · filter_upwards [hsupp] with r _
    exact ((continuous_kernelKReduced_prod D.w).comp
      (continuous_const.prodMk continuous_id)).continuousAt

lemma continuous_cardyVReduced : Continuous D.cardyVReduced := by
  unfold cardyVReduced signedInt
  exact (D.continuous_integral_kernelKReduced D.posPart D.ae_mem_Icc_posPart).sub
    (D.continuous_integral_kernelKReduced D.negPart D.ae_mem_Icc_negPart)

lemma continuous_cardyV : Continuous D.cardyV := by
  have heq : D.cardyV = fun t => t ^ (D.w - 1) * D.cardyVReduced t :=
    funext D.cardyV_eq_pow_mul_reduced
  rw [heq]
  exact (continuous_id.pow _).mul D.continuous_cardyVReduced

lemma continuous_rhoDensity : Continuous D.rhoDensity := by
  unfold rhoDensity
  exact continuous_const.mul (continuous_const.mul D.continuous_cardyVReduced)

/-- Upper bound `|V(t)| ≤ ‖λ‖_TV K_a^{(w)}(t)` for `t ≥ 0`. -/
lemma abs_cardyV_le {t : ℝ} (ht : 0 ≤ t) :
    |D.cardyV t| ≤ D.tv * kernelK D.w D.a t := by
  refine D.abs_signedInt_le ?_ (kernelK_nonneg D.ha_pos.le ht) fun r hr => ?_
  · exact (continuous_kernelK_prod D.w).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)
  · have h0 : 0 ≤ D.a - r := by linarith only [hr.2, D.hS_le]
    rw [abs_of_nonneg (kernelK_nonneg h0 ht)]
    exact kernelK_mono_alpha h0 (by linarith only [hr.1]) ht

lemma cardyV_le {t : ℝ} (ht : 0 ≤ t) : D.cardyV t ≤ D.tv * kernelK D.w D.a t :=
  (le_abs_self _).trans (D.abs_cardyV_le ht)

lemma cardyV_floor {t : ℝ} (ht : 0 < t) : D.d * D.Q₀.cardyV D.a t ≤ D.cardyV t :=
  D.hfloor t ht

lemma cardyV_pos {t : ℝ} (ht : 0 < t) : 0 < D.cardyV t :=
  lt_of_lt_of_le (mul_pos D.hd (D.Q₀.cardyV_pos D.hQ₀_le ht)) (D.cardyV_floor ht)

lemma cardyV_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.cardyV t := by
  rcases ht.eq_or_lt with rfl | htp
  · have htend : Tendsto D.cardyV (𝓝[>] 0) (𝓝 (D.cardyV 0)) :=
      D.continuous_cardyV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => (D.cardyV_pos hu).le)
  · exact (D.cardyV_pos htp).le

lemma tv_pos : 0 < D.tv := by
  have h1 := D.cardyV_pos zero_lt_one
  have h2 := D.cardyV_le zero_le_one
  have hK : 0 ≤ kernelK D.w D.a 1 := kernelK_nonneg D.ha_pos.le zero_le_one
  by_contra hcon
  have h0 : D.tv = 0 := le_antisymm (not_lt.1 hcon) D.tv_nonneg
  rw [h0, zero_mul] at h2
  linarith only [h1, h2]

lemma abs_srcFun_le {b : ℝ} (hb : 0 ≤ b) :
    |D.srcFun b| ≤ D.tv * Real.exp (2 * π * D.a * b) := by
  unfold srcFun
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (D.tv)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 := D.abs_signedInt_le (f := fun r => Real.exp (-2 * π * r * b)) (M := 1)
    (by fun_prop) zero_le_one fun r hr => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hrb : 0 ≤ r * b := mul_nonneg hr.1 hb
      nlinarith only [Real.pi_pos, hrb]
  simpa only [mul_one] using h1

lemma srcFun_le {b : ℝ} (hb : 0 ≤ b) : D.srcFun b ≤ D.tv * Real.exp (2 * π * D.a * b) :=
  (le_abs_self _).trans (D.abs_srcFun_le hb)

/-! ### Laplace identity via Fubini -/

private lemma laplace_swap (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 D.S) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t => (∫ r, kernelK D.w (D.a - r) t ∂μ) * Real.exp (-2 * π * β * t)) (Ioi 0) ∧
    2 * π * ∫ t in Ioi (0 : ℝ), (∫ r, kernelK D.w (D.a - r) t ∂μ) * Real.exp (-2 * π * β * t) =
      β ^ (-(D.w : ℝ)) * (Real.exp (2 * π * D.a * β⁻¹) * ∫ r, Real.exp (-2 * π * r * β⁻¹) ∂μ) := by
  let f : ℝ → ℝ → ℝ := fun t r => kernelK D.w (D.a - r) t * Real.exp (-2 * π * β * t)
  have hK_int : IntegrableOn (fun t => kernelK D.w D.a t * Real.exp (-2 * π * β * t)) (Ioi 0) :=
    (kernelK_laplace D.hw D.a hβ).1
  have hdom : Integrable (fun p : ℝ × ℝ => (kernelK D.w D.a p.1 * Real.exp (-2 * π * β * p.1)) * (1 : ℝ))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    hK_int.mul_prod (integrable_const (1 : ℝ))
  have hf_cont : Continuous (Function.uncurry f) := by
    have heq : Function.uncurry f = fun p : ℝ × ℝ =>
        kernelK D.w (D.a - p.2) p.1 * Real.exp (-2 * π * β * p.1) := rfl
    rw [heq]
    exact ((continuous_kernelK_prod D.w).comp
      ((continuous_const.sub continuous_snd).prodMk continuous_fst)).mul (by fun_prop)
  have hf_int : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hdom.mono' hf_cont.aestronglyMeasurable ?_
    have hae1 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.1 ∈ Ioi (0 : ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).2
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
          Eventually.of_forall fun _ => ht)
    have hae2 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.2 ∈ Icc 0 D.S :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => hsupp)
    filter_upwards [hae1, hae2] with p ht hr
    have h0 : 0 ≤ D.a - p.2 := by linarith only [hr.2, D.hS_le]
    have hnn : 0 ≤ kernelK D.w (D.a - p.2) p.1 := kernelK_nonneg h0 (le_of_lt ht)
    rw [Real.norm_eq_abs]
    change |kernelK D.w (D.a - p.2) p.1 * Real.exp (-2 * π * β * p.1)| ≤ _
    rw [abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le), mul_one]
    exact mul_le_mul_of_nonneg_right
      (kernelK_mono_alpha h0 (by linarith only [hr.1]) (le_of_lt ht)) (Real.exp_pos _).le
  have hpull : (fun t => (∫ r, kernelK D.w (D.a - r) t ∂μ) * Real.exp (-2 * π * β * t)) =
      fun t => ∫ r, f t r ∂μ := by
    ext t; exact (integral_mul_const _ _).symm
  refine ⟨?_, ?_⟩
  · rw [hpull]; exact hf_int.integral_prod_left
  · rw [hpull, MeasureTheory.integral_integral_swap hf_int, ← integral_const_mul]
    have hinner : ∀ r, 2 * π * ∫ t in Ioi (0 : ℝ), f t r =
        β ^ (-(D.w : ℝ)) * (Real.exp (2 * π * D.a * β⁻¹) * Real.exp (-2 * π * r * β⁻¹)) := fun r => by
      have hlap := (kernelK_laplace D.hw (D.a - r) hβ).2
      change 2 * π * ∫ t in Ioi (0 : ℝ), kernelK D.w (D.a - r) t * Real.exp (-2 * π * β * t) = _
      rw [hlap]
      have hexp : Real.exp (2 * π * (D.a - r) / β) =
          Real.exp (2 * π * D.a * β⁻¹) * Real.exp (-2 * π * r * β⁻¹) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
    simp_rw [hinner]
    rw [integral_const_mul, integral_const_mul]

/-- **Laplace identity** (`dual_spectrum.tex`, line 32):
`2π ∫₀^∞ V(t) e^{-2πβt} dt = β^{-w} v(1/β)` for every `β > 0`. -/
theorem cardyV_laplace {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t => D.cardyV t * Real.exp (-2 * π * β * t)) (Ioi 0) ∧
    2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) =
      β ^ (-(D.w : ℝ)) * D.srcFun β⁻¹ := by
  obtain ⟨hp_int, hp_eq⟩ := D.laplace_swap D.posPart D.ae_mem_Icc_posPart hβ
  obtain ⟨hn_int, hn_eq⟩ := D.laplace_swap D.negPart D.ae_mem_Icc_negPart hβ
  have hsub : (fun t => D.cardyV t * Real.exp (-2 * π * β * t)) =
      fun t => (∫ r, kernelK D.w (D.a - r) t ∂D.posPart) * Real.exp (-2 * π * β * t) -
        (∫ r, kernelK D.w (D.a - r) t ∂D.negPart) * Real.exp (-2 * π * β * t) := by
    ext t; unfold cardyV signedInt; ring
  refine ⟨by rw [hsub]; exact hp_int.sub hn_int, ?_⟩
  rw [hsub, integral_sub hp_int hn_int, mul_sub, hp_eq, hn_eq]
  unfold srcFun signedInt
  ring

/-! ### Test class, functionals, thresholds, and crossing measures -/

/-- The Hankel-odd test class `\overline{\mathcal A}_w(V)` for a general dominated source `D`. -/
structure TestClass (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Ici 0)
  int_lift : Integrable (radialLift D.w g)
  fourier_odd : 𝓕 (radialLift D.w g) = -(radialLift D.w g)
  int_cardy : IntegrableOn (fun t => |g t| * D.cardyV t) (Ioi 0)

/-- Cardy norm `M[g] = ∫₀^∞ |g(t)| V(t) dt`. -/
noncomputable def cardyNorm (g : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), |g t| * D.cardyV t

/-- Vacuum pairing `g_vac = -2π ∫₀^∞ g(t) V(t) dt`. -/
noncomputable def gVac (g : ℝ → ℝ) : ℝ :=
  -2 * π * ∫ t in Ioi (0 : ℝ), g t * D.cardyV t

/-- Strict feasibility on a set `X`: `g ∈ Ā_w(V)`, `g_vac > 0`, and `g ≥ 0` on `X`. -/
def IsFeasibleOn (X : Set ℝ) (g : ℝ → ℝ) : Prop :=
  D.TestClass g ∧ 0 < D.gVac g ∧ ∀ t ∈ X, 0 ≤ g t

/-- Strict feasibility at gap `T`: `g ∈ Ā_w(V)`, `g_vac > 0`, and `g ≥ 0` on `[T, ∞)`. -/
def IsFeasible (T : ℝ) (g : ℝ → ℝ) : Prop :=
  D.TestClass g ∧ 0 < D.gVac g ∧ ∀ t ≥ T, 0 ≤ g t

/-- Unconstrained strict threshold `T_V`. -/
noncomputable def T_V : ℝ :=
  sInf {T : ℝ | 0 < T ∧ ∃ g, D.IsFeasible T g}

/-- Constrained feasible gaps on `F ∪ [τ, ∞)`. -/
def constrainedGaps (F : Set ℝ) : Set ℝ :=
  {τ : ℝ | 0 < τ ∧ ∃ g, D.IsFeasibleOn (F ∪ Ici τ) g}

/-- Constrained threshold `T_F = inf {τ > 0 : ∃ g ∈ Ā_w(V), g_vac > 0, g ≥ 0 on F ∪ [τ, ∞)}`. -/
noncomputable def constrainedThreshold (F : Set ℝ) : ℝ :=
  sInf (D.constrainedGaps F)

/-- Positive crossing measure for a general dominated source `D` (`(Z1)` + `(Z2)`). -/
structure CrossingMeasure where
  ν : Measure ℝ
  supp_nonneg : ν (Iio 0) = 0
  finite_laplace : ∀ {β : ℝ}, 0 < β → IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) ν
  crossing : ∀ {β : ℝ}, 0 < β →
    ∫ t in Ici (0 : ℝ), thermalDiff D.w β t ∂ν =
      ∫ t in Ioi (0 : ℝ), thermalDiff D.w β t * D.cardyDensity t

lemma testClass_zero : D.TestClass (fun _ => 0) where
  cont := continuousOn_const
  int_lift := by
    have hz : radialLift D.w (fun _ : ℝ => (0 : ℝ)) = 0 := by ext x; simp [radialLift]
    rw [hz]; exact integrable_zero _ _ _
  fourier_odd := by
    have hz : radialLift D.w (fun _ : ℝ => (0 : ℝ)) = 0 := by ext x; simp [radialLift]
    rw [hz]; ext x; rw [Real.fourier_eq]; simp
  int_cardy := by
    have hz : (fun t => |(0 : ℝ)| * D.cardyV t) = 0 := by ext t; simp
    rw [hz]; exact integrableOn_zero

lemma testClass_add {g₁ g₂ : ℝ → ℝ} (h₁ : D.TestClass g₁) (h₂ : D.TestClass g₂) :
    D.TestClass (fun t => g₁ t + g₂ t) where
  cont := h₁.cont.add h₂.cont
  int_lift := by
    have heq : radialLift D.w (fun t => g₁ t + g₂ t) =
        fun x => radialLift D.w g₁ x + radialLift D.w g₂ x := by
      ext x; simp [radialLift]
    rw [heq]; exact h₁.int_lift.add h₂.int_lift
  fourier_odd := by
    have heq : radialLift D.w (fun t => g₁ t + g₂ t) =
        fun x => radialLift D.w g₁ x - ((-1 : ℂ) • radialLift D.w g₂) x := by
      ext x; simp [radialLift]
    rw [heq]
    have hsub := FormalResearch.ModularBootstrap.Upper.Membership.fourier_sub_fn h₁.int_lift
      (h₂.int_lift.smul (-1 : ℂ))
    rw [hsub, show (-1 : ℂ) • radialLift D.w g₂ = fun x => (-1 : ℂ) • radialLift D.w g₂ x from rfl,
      FormalResearch.ModularBootstrap.Upper.Membership.fourier_smul_fn',
      h₁.fourier_odd, h₂.fourier_odd]
    ext x; simp; ring
  int_cardy := by
    have hV_m : AEStronglyMeasurable (fun t => |g₁ t + g₂ t| * D.cardyV t)
        (volume.restrict (Ioi 0)) :=
      (((h₁.cont.add h₂.cont).abs.mono Ioi_subset_Ici_self).mul
        D.continuous_cardyV.continuousOn).aestronglyMeasurable measurableSet_Ioi
    refine (h₁.int_cardy.norm.add h₂.int_cardy.norm).mono' hV_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    calc |g₁ t + g₂ t| * |D.cardyV t| ≤ (|g₁ t| + |g₂ t|) * |D.cardyV t| :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
      _ = |g₁ t| * |D.cardyV t| + |g₂ t| * |D.cardyV t| := by ring

lemma testClass_smul (c : ℝ) {g : ℝ → ℝ} (hg : D.TestClass g) :
    D.TestClass (fun t => c * g t) where
  cont := continuousOn_const.mul hg.cont
  int_lift := by
    have heq : radialLift D.w (fun t => c * g t) = fun x => (c : ℂ) • radialLift D.w g x := by
      ext x; simp [radialLift, smul_eq_mul]
    rw [heq]; exact hg.int_lift.smul (c : ℂ)
  fourier_odd := by
    have heq : radialLift D.w (fun t => c * g t) = fun x => (c : ℂ) • radialLift D.w g x := by
      ext x; simp [radialLift, smul_eq_mul]
    rw [heq, FormalResearch.ModularBootstrap.Upper.Membership.fourier_smul_fn', hg.fourier_odd]
    ext x; simp
  int_cardy := by
    have heq : (fun t => |c * g t| * D.cardyV t) = fun t => |c| * (|g t| * D.cardyV t) := by
      ext t; rw [abs_mul]; ring
    rw [heq]; exact hg.int_cardy.const_mul _

lemma testClass_sub {g₁ g₂ : ℝ → ℝ} (h₁ : D.TestClass g₁) (h₂ : D.TestClass g₂) :
    D.TestClass (fun t => g₁ t - g₂ t) := by
  have heq : (fun t => g₁ t - g₂ t) = fun t => g₁ t + (-1 : ℝ) * g₂ t := by ext t; ring
  rw [heq]; exact D.testClass_add h₁ (D.testClass_smul (-1) h₂)

lemma testClass_sum {ι : Type*} (s : Finset ι) (l : ι → ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, D.TestClass (g i)) :
    D.TestClass (fun t => ∑ i ∈ s, l i * g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.testClass_zero
  | @insert a s ha ih =>
    have hsum : (fun t => ∑ i ∈ insert a s, l i * g i t) =
        fun t => l a * g a t + ∑ i ∈ s, l i * g i t := by
      ext t; rw [Finset.sum_insert ha]
    rw [hsum]
    exact D.testClass_add (D.testClass_smul _ (hg a (Finset.mem_insert_self a s)))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma gVac_smul (c : ℝ) (g : ℝ → ℝ) : D.gVac (fun t => c * g t) = c * D.gVac g := by
  unfold gVac
  have heq : (fun t => c * g t * D.cardyV t) = fun t => c * (g t * D.cardyV t) := by ext t; ring
  rw [heq, integral_const_mul]; ring

lemma gVac_add {g₁ g₂ : ℝ → ℝ} (h₁ : D.TestClass g₁) (h₂ : D.TestClass g₂) :
    D.gVac (fun t => g₁ t + g₂ t) = D.gVac g₁ + D.gVac g₂ := by
  have hint : ∀ {g : ℝ → ℝ}, D.TestClass g → IntegrableOn (fun t => g t * D.cardyV t) (Ioi 0) :=
    fun {g} hg => hg.int_cardy.mono'
      (((hg.cont.mono Ioi_subset_Ici_self).mul D.continuous_cardyV.continuousOn).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.cardyV_nonneg (le_of_lt ht))]))
  unfold gVac
  have heq : (fun t => (g₁ t + g₂ t) * D.cardyV t) =
      fun t => g₁ t * D.cardyV t + g₂ t * D.cardyV t := by ext t; ring
  rw [heq, integral_add (hint h₁) (hint h₂)]; ring

lemma cardyNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (g : ℝ → ℝ) :
    D.cardyNorm (fun t => c * g t) = c * D.cardyNorm g := by
  unfold cardyNorm
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [abs_mul, abs_of_nonneg hc]; ring

lemma gVac_thermalDiff {β : ℝ} (hβ : 0 < β) :
    D.gVac (thermalDiff D.w β) = D.srcFun β - β ^ (-(D.w : ℝ)) * D.srcFun β⁻¹ := by
  obtain ⟨h1, h1eq⟩ := D.cardyV_laplace hβ
  obtain ⟨h2, h2eq⟩ := D.cardyV_laplace (inv_pos.mpr hβ)
  have hfun : (fun t => thermalDiff D.w β t * D.cardyV t) =
      fun t => D.cardyV t * Real.exp (-2 * π * β * t) -
        β ^ (-(D.w : ℝ)) * (D.cardyV t * Real.exp (-2 * π * β⁻¹ * t)) := by
    ext t; unfold thermalDiff
    have e : -2 * π * t / β = -2 * π * β⁻¹ * t := by ring
    rw [e]; ring
  unfold gVac
  rw [hfun, integral_sub h1 (h2.const_mul _), integral_const_mul]
  have h2eq' : 2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β⁻¹ * t) =
      β ^ (D.w : ℝ) * D.srcFun β := by
    rw [h2eq, inv_inv, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le, inv_inv]
  have hpow : β ^ (-(D.w : ℝ)) * β ^ (D.w : ℝ) = 1 := by
    rw [← Real.rpow_add hβ, neg_add_cancel, Real.rpow_zero]
  calc -2 * π * ((∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t)) -
          β ^ (-(D.w : ℝ)) * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β⁻¹ * t))
      = -(2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t)) +
          β ^ (-(D.w : ℝ)) * (2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β⁻¹ * t)) := by
        ring
    _ = -(β ^ (-(D.w : ℝ)) * D.srcFun β⁻¹) + β ^ (-(D.w : ℝ)) * (β ^ (D.w : ℝ) * D.srcFun β) := by
        rw [h1eq, h2eq']
    _ = D.srcFun β - β ^ (-(D.w : ℝ)) * D.srcFun β⁻¹ := by
        rw [← mul_assoc, hpow, one_mul]; ring

/-- Small-temperature vacuum sign: `g_vac(Ξ_β) < 0` for all sufficiently small `β > 0`. -/
theorem exists_small_beta_gVac_neg :
    ∃ β₁ : ℝ, 0 < β₁ ∧ β₁ ≤ 1 / 2 ∧
      ∀ {β : ℝ}, 0 < β → β ≤ β₁ → D.gVac (thermalDiff D.w β) < 0 := by
  have hnull_tend : Tendsto (fun γ : ℝ => D.Q₀.nullPoly (Real.exp (-2 * π / γ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun γ : ℝ => Real.exp (-2 * π / γ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hdiv : Tendsto (fun γ : ℝ => -2 * π / γ) (𝓝[>] (0 : ℝ)) atBot := by
        have h1 : Tendsto (fun γ : ℝ => (γ : ℝ)⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
        have h2 : Tendsto (fun γ : ℝ => (-2 * π) * γ⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith only [Real.pi_pos]) h1
        exact h2.congr fun γ => by ring
      exact Real.tendsto_exp_atBot.comp hdiv
    have hval : (∏ l : Fin D.Q₀.m, (1 - (0 : ℝ) ^ D.Q₀.μ l)) = 1 :=
      Finset.prod_eq_one fun l _ => by rw [Real.zero_rpow (D.Q₀.hμ l).ne', sub_zero]
    unfold FixedWeightProblem.nullPoly
    have hprod_tend : ∀ s : Finset (Fin D.Q₀.m),
        Tendsto (fun γ : ℝ => ∏ l ∈ s, (1 - Real.exp (-2 * π / γ) ^ D.Q₀.μ l))
          (𝓝[>] (0 : ℝ)) (𝓝 (∏ l ∈ s, (1 - (0 : ℝ) ^ D.Q₀.μ l))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        have hf : Tendsto (fun γ : ℝ => 1 - Real.exp (-2 * π / γ) ^ D.Q₀.μ a)
            (𝓝[>] (0 : ℝ)) (𝓝 (1 - (0 : ℝ) ^ D.Q₀.μ a)) :=
          tendsto_const_nhds.sub
            (((continuous_id.rpow_const fun _ => Or.inr (D.Q₀.hμ a).le).continuousAt.tendsto).comp h0)
        exact hf.mul ih
    have hfin := hprod_tend Finset.univ
    rw [hval] at hfin
    exact hfin
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1
      (hnull_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  set c_low : ℝ := D.d / 2 with hc_low
  have hcl_pos : 0 < c_low := by positivity [D.hd]
  set L : ℝ := max 0 (Real.log ((D.tv + 1) / c_low)) + 1 with hL
  have hL_pos : 0 < L := by
    have : 0 ≤ max 0 (Real.log ((D.tv + 1) / c_low)) := le_max_left _ _
    linarith only [this]
  set β₁ : ℝ := min (min (1 / 2) (δ / 2)) (2 * π * D.a / (2 * π * D.a + L)) with hβ₁
  have hβ₁_pos : 0 < β₁ := lt_min (lt_min (by norm_num) (half_pos hδ))
    (div_pos (by positivity [Real.pi_pos, D.ha_pos]) (by positivity [Real.pi_pos, D.ha_pos, hL_pos]))
  have hβ₁_half : β₁ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨β₁, hβ₁_pos, hβ₁_half, fun {β} hβ hβle => ?_⟩
  rw [D.gVac_thermalDiff hβ]
  have hβ_lt1 : β < 1 := by linarith only [hβle, hβ₁_half]
  have hβ_ltδ : β < δ := lt_of_le_of_lt (hβle.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (half_lt_self hδ)
  have hnull_ge : (1 / 2 : ℝ) < D.Q₀.nullPoly (Real.exp (-2 * π / β)) :=
    hδ_le (by rw [Real.dist_eq, sub_zero, abs_of_pos hβ]; exact hβ_ltδ) hβ
  have hfl_int : D.d * (2 * π * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t)) ≤
      2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) := by
    have hQ0_int : IntegrableOn (fun t => D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t)) (Ioi 0) :=
      (D.Q₀.cardyV_laplace D.a hβ).1
    have hD_int := (D.cardyV_laplace hβ).1
    have hle : ∫ t in Ioi (0 : ℝ), (D.d * D.Q₀.cardyV D.a t) * Real.exp (-2 * π * β * t) ≤
        ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) :=
      setIntegral_mono_on
        ((hQ0_int.const_mul D.d).congr (Eventually.of_forall fun t => by ring))
        hD_int measurableSet_Ioi fun t ht =>
          mul_le_mul_of_nonneg_right (D.cardyV_floor ht) (Real.exp_pos _).le
    have hpull : ∫ t in Ioi (0 : ℝ), (D.d * D.Q₀.cardyV D.a t) * Real.exp (-2 * π * β * t) =
        D.d * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hpull] at hle
    nlinarith only [hle, Real.pi_pos]
  have hQ0_lap := (D.Q₀.cardyV_laplace D.a hβ).2
  have hD_lap := (D.cardyV_laplace hβ).2
  rw [D.hQ₀_w] at hQ0_lap
  have hlow : c_low * Real.exp (2 * π * D.a / β) ≤ β ^ (-(D.w : ℝ)) * D.srcFun β⁻¹ := by
    have hpow1 : (1 : ℝ) ≤ β ^ (-(D.w : ℝ)) := by
      rw [Real.rpow_neg hβ.le, Real.rpow_natCast]
      exact one_le_inv₀ (pow_pos hβ _) |>.2 (pow_le_one₀ hβ.le hβ_lt1.le)
    have h1 : c_low * Real.exp (2 * π * D.a / β) ≤
        D.d * (β ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / β) *
          D.Q₀.nullPoly (Real.exp (-2 * π / β))) := by
      have h2 : c_low ≤ D.d * D.Q₀.nullPoly (Real.exp (-2 * π / β)) := by
        dsimp [c_low]; nlinarith only [hnull_ge, D.hd]
      have h3 : D.d * D.Q₀.nullPoly (Real.exp (-2 * π / β)) * Real.exp (2 * π * D.a / β) ≤
          D.d * (β ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / β) *
            D.Q₀.nullPoly (Real.exp (-2 * π / β))) := by
        have hpos_rhs : 0 ≤ D.d * D.Q₀.nullPoly (Real.exp (-2 * π / β)) *
            Real.exp (2 * π * D.a / β) := by positivity [D.hd, hnull_ge]
        nlinarith only [hpow1, hpos_rhs]
      nlinarith only [h2, h3, Real.exp_pos (2 * π * D.a / β)]
    calc c_low * Real.exp (2 * π * D.a / β)
        ≤ D.d * (β ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / β) *
            D.Q₀.nullPoly (Real.exp (-2 * π / β))) := h1
      _ = D.d * (2 * π * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t)) := by
          rw [hQ0_lap]
      _ ≤ 2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) := hfl_int
      _ = β ^ (-(D.w : ℝ)) * D.srcFun β⁻¹ := hD_lap
  have hup : D.srcFun β ≤ D.tv * Real.exp (2 * π * D.a) := by
    calc D.srcFun β ≤ D.tv * Real.exp (2 * π * D.a * β) := D.srcFun_le hβ.le
      _ ≤ D.tv * Real.exp (2 * π * D.a) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) D.tv_nonneg
          have hpa : 0 < 2 * π * D.a := by positivity [Real.pi_pos, D.ha_pos]
          nlinarith only [hpa, hβ_lt1]
  have hβ_rat : β ≤ 2 * π * D.a / (2 * π * D.a + L) := hβle.trans (min_le_right _ _)
  have hdiv_ge : 2 * π * D.a + L ≤ 2 * π * D.a / β := by
    have hden_pos : 0 < 2 * π * D.a + L := by positivity [Real.pi_pos, D.ha_pos, hL_pos]
    rw [le_div_iff₀ hβ]
    have hmul := (le_div_iff₀ hden_pos).1 hβ_rat
    linarith only [hmul]
  have hexp_gt : Real.exp (2 * π * D.a) * ((D.tv + 1) / c_low) < Real.exp (2 * π * D.a / β) := by
    have hlog : Real.log ((D.tv + 1) / c_low) < L := by
      have := le_max_right 0 (Real.log ((D.tv + 1) / c_low))
      dsimp [L]; linarith only [this]
    have hEL : (D.tv + 1) / c_low < Real.exp L := by
      calc (D.tv + 1) / c_low = Real.exp (Real.log ((D.tv + 1) / c_low)) :=
            (Real.exp_log (div_pos (by linarith only [D.tv_nonneg]) hcl_pos)).symm
        _ < Real.exp L := Real.exp_lt_exp.2 hlog
    calc Real.exp (2 * π * D.a) * ((D.tv + 1) / c_low)
        < Real.exp (2 * π * D.a) * Real.exp L := mul_lt_mul_of_pos_left hEL (Real.exp_pos _)
      _ = Real.exp (2 * π * D.a + L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * π * D.a / β) := Real.exp_le_exp.2 hdiv_ge
  have hstrict : D.tv * Real.exp (2 * π * D.a) < c_low * Real.exp (2 * π * D.a / β) := by
    have h1 : D.tv * Real.exp (2 * π * D.a) < (D.tv + 1) * Real.exp (2 * π * D.a) := by
      nlinarith only [Real.exp_pos (2 * π * D.a)]
    have h2 : (D.tv + 1) * Real.exp (2 * π * D.a) =
        c_low * (Real.exp (2 * π * D.a) * ((D.tv + 1) / c_low)) := by
      field_simp [hcl_pos.ne']
    rw [h2] at h1
    exact lt_trans h1 (mul_lt_mul_of_pos_left hexp_gt hcl_pos)
  linarith only [hup, hstrict, hlow]

/-! ### Transfer to `Q₀`, Cartesian weight bounds, and `dsl:strip-fixed`(a) -/

/-- Under `(H_{w, λ})`, every test `g ∈ Ā_w(V)` lies in `TestClass D.Q₀ D.a`, with
`d * M_{Q₀}[g] ≤ M[g]`. -/
lemma testClass_toQ₀ {g : ℝ → ℝ} (hg : D.TestClass g) :
    Crossing.TestClass D.Q₀ D.a g ∧ D.d * D.Q₀.cardyNorm D.a g ≤ D.cardyNorm g := by
  have hint : IntegrableOn (fun t => |g t| * D.Q₀.cardyV D.a t) (Ioi 0) := by
    have hm : AEStronglyMeasurable (fun t => |g t| * D.Q₀.cardyV D.a t)
        (volume.restrict (Ioi 0)) :=
      ((hg.cont.abs.mono Ioi_subset_Ici_self).mul
        (Crossing.continuous_cardyV D.Q₀ D.a).continuousOn).aestronglyMeasurable measurableSet_Ioi
    refine (hg.int_cardy.const_mul D.d⁻¹).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hK0 : 0 ≤ D.Q₀.cardyV D.a t := D.Q₀.cardyV_nonneg D.hQ₀_le (le_of_lt ht)
    have hfl := D.cardyV_floor ht
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hK0]
    have hd_pos : 0 < D.d := D.hd
    calc |g t| * D.Q₀.cardyV D.a t
        = D.d⁻¹ * (|g t| * (D.d * D.Q₀.cardyV D.a t)) := by field_simp [hd_pos.ne']
      _ ≤ D.d⁻¹ * (|g t| * D.cardyV t) := by gcongr
  refine ⟨⟨hg.cont, ?_, ?_, hint⟩, ?_⟩
  · rw [D.hQ₀_w]; exact hg.int_lift
  · rw [D.hQ₀_w]; exact hg.fourier_odd
  · unfold FixedWeightProblem.cardyNorm cardyNorm
    have heq : D.d * ∫ t in Ioi (0 : ℝ), |g t| * D.Q₀.cardyV D.a t =
        ∫ t in Ioi (0 : ℝ), |g t| * (D.d * D.Q₀.cardyV D.a t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [heq]
    have hint_l : IntegrableOn (fun t => |g t| * (D.d * D.Q₀.cardyV D.a t)) (Ioi 0) :=
      (hint.const_mul D.d).congr (Eventually.of_forall fun t => by ring)
    refine setIntegral_mono_on hint_l hg.int_cardy measurableSet_Ioi fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (D.cardyV_floor ht) (abs_nonneg _)

/-- Upper Cartesian weight bound for `(H_{w, λ})`. -/
lemma rhoDensity_le_cardyWeight :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      D.rhoDensity t ≤
        C * cardyWeight (-((D.w - 1 : ℝ) / 2 + 1 / 4)) (2 * Real.sqrt 2 * π * Real.sqrt D.a) t := by
  let prob1 : FixedWeightProblem :=
    { w := D.w, hw := D.hw, m := 0, μ := Fin.elim0, hμ := fun i => i.elim0 }
  have hsh1 : prob1.totalShift ≤ D.a := by
    change (∑ i : Fin 0, (Fin.elim0 i : ℝ)) ≤ D.a; simp [D.ha_pos.le]
  obtain ⟨C₁, hC₁, hbd1⟩ := prob1.rhoDensity_le_cardyWeight hsh1 D.ha_pos
  refine ⟨D.tv * C₁, mul_pos D.tv_pos hC₁, fun t ht => ?_⟩
  have hV_le : ∀ u : ℝ, 0 < u → D.rhoDensity u ≤ D.tv * prob1.rhoDensity D.a u := fun u hu => by
    have hV1 : prob1.cardyV D.a u = kernelK D.w D.a u := by
      unfold FixedWeightProblem.cardyV
      have h1 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext s; simp [Finset.eq_empty_of_isEmpty]
      rw [h1, Finset.sum_singleton]
      simp [FixedWeightProblem.shiftSum, prob1]
    have hred : D.cardyVReduced u ≤ D.tv * prob1.cardyVReduced D.a u := by
      have hpow : 0 < u ^ (D.w - 1) := pow_pos hu _
      have h1 : u ^ (D.w - 1) * D.cardyVReduced u ≤
          u ^ (D.w - 1) * (D.tv * prob1.cardyVReduced D.a u) := by
        rw [← D.cardyV_eq_pow_mul_reduced, ← mul_assoc, mul_comm (u ^ (D.w - 1)), mul_assoc,
          ← prob1.cardyV_eq_pow_mul_reduced, hV1]
        exact D.cardyV_le hu.le
      exact le_of_mul_le_mul_left h1 hpow
    unfold rhoDensity FixedWeightProblem.rhoDensity
    have hcpos : 0 ≤ ((D.w - 1).factorial : ℝ) / (2 * π) ^ D.w * (2 * π) := by positivity
    change ((D.w - 1).factorial : ℝ) / (2 * π) ^ D.w * (2 * π * D.cardyVReduced u) ≤
      D.tv * (((D.w - 1).factorial : ℝ) / (2 * π) ^ D.w * (2 * π * prob1.cardyVReduced D.a u))
    nlinarith only [hred, hcpos]
  have hrho_le : D.rhoDensity t ≤ D.tv * prob1.rhoDensity D.a t := by
    rcases ht.eq_or_lt with rfl | htp
    · have htend1 : Tendsto D.rhoDensity (𝓝[>] 0) (𝓝 (D.rhoDensity 0)) :=
        D.continuous_rhoDensity.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have htend2 : Tendsto (fun u => D.tv * prob1.rhoDensity D.a u) (𝓝[>] 0)
          (𝓝 (D.tv * prob1.rhoDensity D.a 0)) :=
        ((continuous_const.mul (Crossing.continuous_rhoDensity prob1 D.a)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto htend1 htend2 (eventually_nhdsWithin_of_forall hV_le)
    · exact hV_le t htp
  calc D.rhoDensity t ≤ D.tv * prob1.rhoDensity D.a t := hrho_le
    _ ≤ D.tv * (C₁ * cardyWeight (-((D.w - 1 : ℝ) / 2 + 1 / 4))
          (2 * Real.sqrt 2 * π * Real.sqrt D.a) t) :=
        mul_le_mul_of_nonneg_left (hbd1 t ht) D.tv_nonneg
    _ = D.tv * C₁ * cardyWeight (-((D.w - 1 : ℝ) / 2 + 1 / 4))
          (2 * Real.sqrt 2 * π * Real.sqrt D.a) t := by ring

/-- Lower Cartesian weight bound for `(H_{w, λ})` at large `t`. -/
lemma rhoDensity_ge_cardyWeight_large :
    ∃ c T₀ : ℝ, 0 < c ∧ 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      c * cardyWeight (-((D.w - 1 : ℝ) / 2 + 1 / 4)) (2 * Real.sqrt 2 * π * Real.sqrt D.a) t ≤
        D.rhoDensity t := by
  obtain ⟨c₀, T₀, hc₀, hT₀, hbd0⟩ := D.Q₀.rhoDensity_ge_cardyWeight_large D.hQ₀_le D.ha_pos
  rw [D.hQ₀_w] at hbd0
  refine ⟨D.d * c₀, T₀, mul_pos D.hd hc₀, hT₀, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith only [hT₀, ht]
  have hred : D.d * D.Q₀.cardyVReduced D.a t ≤ D.cardyVReduced t := by
    have hpow : 0 < t ^ (D.w - 1) := pow_pos ht_pos _
    have h1 : t ^ (D.w - 1) * (D.d * D.Q₀.cardyVReduced D.a t) ≤
        t ^ (D.w - 1) * D.cardyVReduced t := by
      rw [← D.cardyV_eq_pow_mul_reduced, ← mul_assoc, mul_comm (t ^ (D.w - 1)), mul_assoc,
        ← D.hQ₀_w, ← D.Q₀.cardyV_eq_pow_mul_reduced]
      exact D.cardyV_floor ht_pos
    exact le_of_mul_le_mul_left h1 hpow
  have hrho_ge : D.d * D.Q₀.rhoDensity D.a t ≤ D.rhoDensity t := by
    unfold rhoDensity FixedWeightProblem.rhoDensity
    rw [D.hQ₀_w]
    have hcpos : 0 ≤ ((D.w - 1).factorial : ℝ) / (2 * π) ^ D.w * (2 * π) := by positivity
    nlinarith only [hred, hcpos]
  calc D.d * c₀ * cardyWeight (-((D.w - 1 : ℝ) / 2 + 1 / 4))
          (2 * Real.sqrt 2 * π * Real.sqrt D.a) t
      = D.d * (c₀ * cardyWeight (-((D.w - 1 : ℝ) / 2 + 1 / 4))
          (2 * Real.sqrt 2 * π * Real.sqrt D.a) t) := by ring
    _ ≤ D.d * D.Q₀.rhoDensity D.a t := mul_le_mul_of_nonneg_left (hbd0 t ht) D.hd.le
    _ ≤ D.rhoDensity t := hrho_ge

lemma rhoDensity_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.rhoDensity t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have htend : Tendsto D.rhoDensity (𝓝[>] 0) (𝓝 (D.rhoDensity 0)) :=
      D.continuous_rhoDensity.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => ?_)
    have hV : 0 ≤ D.cardyV u := D.cardyV_nonneg hu.le
    rw [D.cardyV_eq_pow_mul_reduced] at hV
    have hred : 0 ≤ D.cardyVReduced u := nonneg_of_mul_nonneg_right hV (pow_pos hu _)
    unfold rhoDensity; positivity
  · have hV : 0 ≤ D.cardyV t := D.cardyV_nonneg ht
    rw [D.cardyV_eq_pow_mul_reduced] at hV
    have hred : 0 ≤ D.cardyVReduced t := nonneg_of_mul_nonneg_right hV (pow_pos ht_pos _)
    unfold rhoDensity; positivity

/-- **`dsl:strip-fixed`(a)** for any general dominated source `D : DominatedSource`. -/
theorem dsl_strip_fixed_a_dom :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : ℝ → ℝ}, D.TestClass g →
      (∫ t in Ioi (0 : ℝ), |g t| * kernelK D.w D.a t ≤ C * D.cardyNorm g) ∧
      ContinuousOn (hankelContinuationW D.w D.cTilde g) {b : ℂ | |b.im| ≤ 1 / 2} ∧
      DifferentiableOn ℂ (hankelContinuationW D.w D.cTilde g) openStrip ∧
      (∀ {b : ℂ}, |b.im| ≤ 1 / 2 →
        ‖hankelContinuationW D.w D.cTilde g b‖ ≤ 2 * π * C * D.cardyNorm g) := by
  have hsh : 12 * D.Q₀.totalShift ≤ D.cTilde := by
    unfold cTilde; linarith only [D.hQ₀_le]
  obtain ⟨_, hstrip⟩ := dsl_strip_fixed_a D.Q₀
  obtain ⟨C, hC_pos, hC⟩ := hstrip D.cTilde_pos hsh
  refine ⟨C / D.d, div_pos hC_pos D.hd, fun {g} hg => ?_⟩
  obtain ⟨hg_Q₀, hnorm⟩ := D.testClass_toQ₀ hg
  rw [← D.cTilde_div_12] at hg_Q₀ hnorm
  obtain ⟨hKint, hcont, hdiff, hbd⟩ := hC hg_Q₀
  rw [D.hQ₀_w] at hKint hcont hdiff hbd
  rw [D.cTilde_div_12] at hKint hbd
  have hM_le : D.Q₀.cardyNorm D.a g ≤ D.cardyNorm g / D.d := by
    rw [D.cTilde_div_12] at hnorm
    exact (le_div_iff₀ D.hd).2 (by linarith only [hnorm])
  refine ⟨?_, hcont, hdiff, fun {b} hb => ?_⟩
  · calc ∫ t in Ioi (0 : ℝ), |g t| * kernelK D.w D.a t
        ≤ C * D.Q₀.cardyNorm D.a g := hKint
      _ ≤ C * (D.cardyNorm g / D.d) := mul_le_mul_of_nonneg_left hM_le hC_pos.le
      _ = C / D.d * D.cardyNorm g := by ring
  · calc ‖hankelContinuationW D.w D.cTilde g b‖
        ≤ 2 * π * C * D.Q₀.cardyNorm D.a g := hbd hb
      _ ≤ 2 * π * C * (D.cardyNorm g / D.d) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = 2 * π * (C / D.d) * D.cardyNorm g := by ring

/-- Tail bound `t^{w - 1} ≤ ε V(t)` for large `t` for any `DominatedSource`. -/
lemma tail_of_dom :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ≥ R, t ^ (D.w - 1) ≤ ε * D.cardyV t := by
  have hsh : 12 * D.Q₀.totalShift ≤ D.cTilde := by
    unfold cTilde; linarith only [D.hQ₀_le]
  intro ε hε
  obtain ⟨R, hR⟩ := tail_of_fixed D.Q₀ D.cTilde_pos hsh (ε * D.d) (mul_pos hε D.hd)
  rw [D.hQ₀_w, D.cTilde_div_12] at hR
  refine ⟨max R 1, fun t ht => ?_⟩
  have htR : R ≤ t := (le_max_left _ _).trans ht
  have htp : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
  calc t ^ (D.w - 1) ≤ (ε * D.d) * D.Q₀.cardyV D.a t := hR t htR
    _ = ε * (D.d * D.Q₀.cardyV D.a t) := by ring
    _ ≤ ε * D.cardyV t := mul_le_mul_of_nonneg_left (D.cardyV_floor htp) hε.le

end DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.cardyV_laplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.cardyV_laplace

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_small_beta_gVac_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_small_beta_gVac_neg

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.dsl_strip_fixed_a_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.dsl_strip_fixed_a_dom

end FormalResearch.ModularBootstrap.Duality
