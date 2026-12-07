module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.Tails
public import FormalResearch.ModularBootstrap.TwoLevel.TwoZeroBumpVacuum

/-!
# Cardy tail assembly and fixed-design transfer (`upper_transfer.tex`, Lemma T `ut:T`, Proposition V `ut:Vac`)

Source: `CFT/modular_bootstrap/paper/upper_transfer.tex`, Lemma T (`ut:T`, lines 457--475) and
Proposition V (`ut:Vac`, lines 477--505).

For any `FixedWeightProblem`, any `f ≥ 1, r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2` (`r + 2 ≤ 2 f`), and any compact
family `𝒦` of admissible `FiniteRealDesign f r n`:

* `lemma_T_FR`: the combined outside-window Cardy tail (`ut:T`, eq. `ut:tail-factors`),
  `∫_{|x - ξ_*| > S λ} |h_r^{(p)}| V dt ≤ F_{f,r} (C S^{1-γ} + ε)`;
* `vacuum_core_FR`: two-sided convergence of `F_{f,r}^{-1} ∫_0^∞ h_r^{(p)} V dt` to `2 C_{f,r} ∫ W_{f,r} du`;
* `vacuum_integral_limit_FR`: two-sided convergence `|F_{f,r}^{-1} ∫ Ψ_{g_w} du - C_{f,r} ∫ W_{f,r} du| ≤ ε`
  (second display of `ut:fixed-transfer`);
* `proposition_V` (`ut:Vac`): complete fixed-design transfer with finitely many real factors (membership in `Ā_w`,
  exponential decay, positivity for `t ≥ t_f + C_t c^{5/6 - 2γ/3}` and `t ≥ t_f + 1`, integrability of `Ψ_{g_w}`,
  locally uniform window limit, two-sided integral limit, and uniform vacuum lower bound `g_{w,vac} ≳ F_{f,r}`);
* `proposition_V_r0_vac`: the `r = 0` corollary `g_{w,vac} ≥ (π/4) C_*^{(f)} FK_c^{(f)} |∫ W^{(f)}|` for each fixed
  design with negative integral.

All results are proved unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.Upper.Assembly
open FormalResearch.ModularBootstrap.Upper.Window.Cardy FormalResearch.ModularBootstrap.Upper.Bump
open FormalResearch.ModularBootstrap.TwoLevel
open FiniteRealDesign

/-! ### 1. Two-sided splitting, window comparison, and uniform tail of `W_{f,r}` -/

lemma setIntegral_union_le_add {f : ℝ → ℝ} {s t : Set ℝ} (hs : IntegrableOn f s)
    (ht : IntegrableOn f t) (hms : MeasurableSet s) (hmt : MeasurableSet t)
    (hnn : 0 ≤ᵐ[volume.restrict t] f) :
    ∫ x in s ∪ t, f x ≤ (∫ x in s, f x) + ∫ x in t, f x := by
  have h1 : s ∪ t = s ∪ (t \ s) := Set.union_sdiff_self.symm
  rw [h1, setIntegral_union disjoint_sdiff_self_right (hmt.diff hms) hs (ht.mono_set Set.sdiff_subset)]
  exact add_le_add le_rfl (setIntegral_mono_set ht hnn Set.sdiff_subset.eventuallySubset)

lemma split_integral_abs_sub_le {g : ℝ → ℝ} {tS tΦ tN tR : ℝ} (h0 : 0 ≤ tS) (hN : 0 < tN)
    (hSΦ : tS ≤ tΦ) (hNΦ : tN ≤ tΦ) (hΦR : tΦ ≤ tR) (hint : IntegrableOn g (Ioi 0)) :
    |(∫ t in Ioi 0, g t) - ∫ t in tS..tΦ, g t| ≤
      (∫ t in Ioc 0 tS, |g t|) + (∫ t in Icc tN tR, |g t|) + ∫ t in Ici tR, |g t| := by
  have hup := split_integral_le_gen h0 hN hSΦ hNΦ hΦR hint
  have hlo := split_integral_le_gen h0 hN hSΦ hNΦ hΦR hint.neg
  simp only [Pi.neg_apply, abs_neg, integral_neg, intervalIntegral.integral_neg] at hlo
  rw [abs_le]
  constructor <;> linarith only [hup, hlo]

lemma window_piece_abs {c F e1 m Φ : ℝ} (hc : 0 ≤ c) (hF : 0 < F) {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hw : Continuous w) (hSΦ : -m ≤ Φ)
    (h : ∀ σ ∈ Icc (-m) Φ, |F⁻¹ * (g (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
      ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) - w σ| ≤ e1) :
    |(∫ t in (c * (xiStar + lambdaComb c * (-m)) ^ 2 / 3)..(c * (xiStar + lambdaComb c * Φ) ^ 2 / 3), g t) -
      F * ∫ σ in (-m)..Φ, w σ| ≤ F * (e1 * (Φ + m)) := by
  have hup := window_piece hc hF hg hw hSΦ h
  have hneg : ∀ σ ∈ Icc (-m) Φ, |F⁻¹ * ((-g) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
      ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) - (-w) σ| ≤ e1 := fun σ hσ => by
    have : F⁻¹ * ((-g) (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
        ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) - (-w) σ =
        -(F⁻¹ * (g (c * (xiStar + lambdaComb c * σ) ^ 2 / 3) *
          ((2 * c * (xiStar + lambdaComb c * σ) / 3) * lambdaComb c)) - w σ) := by
      simp only [Pi.neg_apply]; ring
    rw [this, abs_neg]; exact h σ hσ
  have hlo := window_piece hc hF hg.neg hw.neg hSΦ hneg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hlo
  rw [abs_le]
  constructor <;> linarith only [hup, hlo]

lemma window_Wr_change_of_var {f r n : ℕ} (d : FiniteRealDesign f r n) (S Φ : ℝ) :
    ∫ σ in (-S)..Φ, CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ) =
      2 * normC f r * ∫ u in (-(kappaAiry * Φ))..(kappaAiry * S), d.Wr u := by
  have hκ := kappaAiry_pos
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => d.Wr u) (by linarith only [hκ] : -kappaAiry ≠ 0),
    smul_eq_mul]
  have e1 : -kappaAiry * Φ = -(kappaAiry * Φ) := by ring
  have e2 : -kappaAiry * (-S) = kappaAiry * S := by ring
  rw [e1, e2, intervalIntegral.integral_symm, inv_neg]
  unfold normC; field_simp

/-- Uniform tail decay of `∫_{|u| ∉ [-A, B]} |W_{f,r}(u)| du` on any compact family when `γ ≥ 3/2`. -/
lemma Wr_tail_bound_unif {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) {𝒦 : Set (FiniteRealDesign f r n)}
    (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ d ∈ 𝒦, ∀ {A B : ℝ}, 0 < A → 0 < B →
      |(∫ u in (-A)..B, d.Wr u) - ∫ u, d.Wr u| ≤
        C_W * (A ^ (1 - gammaFR f r) + B ^ (1 - gammaFR f r)) := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  have hγ1 : 0 < gammaFR f r - 1 := by linarith only [hγ]
  obtain ⟨C, hC0, hCb⟩ := hK.W_bound_unif hf hA
  refine ⟨C / (gammaFR f r - 1), by positivity, fun d hd {A B} hA0 hB0 => ?_⟩
  have hint := d.integrable_Wr hfr
  have hpt : ∀ u : ℝ, |d.Wr u| ≤ C * (1 + |u|) ^ (-gammaFR f r) := fun u => by
    have h1 := hCb d hd (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : |d.Wr u| ≤ ‖d.W (u : ℂ)‖ := Complex.abs_re_le_norm _
    have h3 : airyEnv (u : ℂ) ≤ 1 := airyEnv_ofReal_le_one u
    have h4 : 0 ≤ C * (1 + |u|) ^ (-gammaFR f r) := by positivity
    calc |d.Wr u| ≤ ‖d.W (u : ℂ)‖ := h2
      _ ≤ C * (1 + |u|) ^ (-gammaFR f r) * airyEnv (u : ℂ) := h1
      _ ≤ C * (1 + |u|) ^ (-gammaFR f r) := by nlinarith only [h3, h4]
  have hcompl : (∫ u in (-A)..B, d.Wr u) - ∫ u, d.Wr u = -(∫ u in (Icc (-A) B)ᶜ, d.Wr u) := by
    have h1 := integral_add_compl (measurableSet_Icc (a := -A) (b := B)) hint
    rw [intervalIntegral.integral_of_le (by linarith only [hA0, hB0]), ← integral_Icc_eq_integral_Ioc]
    linarith only [h1]
  have hset : (Icc (-A) B)ᶜ = Iio (-A) ∪ Ioi B := by
    ext u; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
    constructor
    · intro h; by_cases h1 : u < -A
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 => h ⟨not_lt.mp h1, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith only [h, h1, h2]
  have hdisj : Disjoint (Iio (-A)) (Ioi B) := Set.disjoint_left.2 fun u h1 h2 => by
    have : u < -A := h1; have : B < u := h2; linarith only [hA0, hB0, ‹u < -A›, ‹B < u›]
  have hsplit : ∫ u in (Icc (-A) B)ᶜ, d.Wr u =
      (∫ u in Iio (-A), d.Wr u) + ∫ u in Ioi B, d.Wr u := by
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hR_int : ∀ {X : ℝ}, 0 < X → IntegrableOn (fun u : ℝ => C * u ^ (-gammaFR f r)) (Ioi X) :=
    fun hX => (integrableOn_Ioi_rpow_of_lt (by linarith only [hγ]) hX).const_mul C
  have hR_val : ∀ {X : ℝ}, 0 < X →
      ∫ u in Ioi X, C * u ^ (-gammaFR f r) = C / (gammaFR f r - 1) * X ^ (1 - gammaFR f r) := fun {X} hX => by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [hγ]) hX]
    have e1 : -gammaFR f r + 1 = -(gammaFR f r - 1) := by ring
    have e2 : -gammaFR f r + 1 = 1 - gammaFR f r := by ring
    rw [e2]
    have hne : gammaFR f r - 1 ≠ 0 := hγ1.ne'
    have hne' : 1 - gammaFR f r ≠ 0 := by linarith only [hγ1]
    field_simp; ring
  have hright : ∫ u in Ioi B, |d.Wr u| ≤ C / (gammaFR f r - 1) * B ^ (1 - gammaFR f r) := by
    rw [← hR_val hB0]
    refine setIntegral_mono_on hint.norm.integrableOn (hR_int hB0) measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := lt_trans hB0 hu
    have h1 : (1 + |u|) ^ (-gammaFR f r) ≤ u ^ (-gammaFR f r) := by
      rw [abs_of_pos hu0]
      exact Real.rpow_le_rpow_of_nonpos hu0 (by linarith only [hu0]) (by linarith only [hγ])
    exact (hpt u).trans (mul_le_mul_of_nonneg_left h1 hC0.le)
  have hleft : ∫ u in Iio (-A), |d.Wr u| ≤ C / (gammaFR f r - 1) * A ^ (1 - gammaFR f r) := by
    have heq : ∫ u in Iio (-A), |d.Wr u| = ∫ v in Ioi A, |d.Wr (-v)| := by
      have h1 := integral_comp_neg_Ioi (c := A) (f := fun u : ℝ => |d.Wr u|)
      rw [← integral_Iic_eq_integral_Iio]
      simpa using h1.symm
    rw [heq, ← hR_val hA0]
    have hint' : IntegrableOn (fun v : ℝ => |d.Wr (-v)|) (Ioi A) :=
      (hint.norm.comp_neg).integrableOn
    refine setIntegral_mono_on hint' (hR_int hA0) measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := lt_trans hA0 hv
    have h1 : (1 + |-v|) ^ (-gammaFR f r) ≤ v ^ (-gammaFR f r) := by
      rw [abs_neg, abs_of_pos hv0]
      exact Real.rpow_le_rpow_of_nonpos hv0 (by linarith only [hv0]) (by linarith only [hγ])
    exact (hpt (-v)).trans (mul_le_mul_of_nonneg_left h1 hC0.le)
  rw [hcompl, abs_neg, hsplit]
  have ha1 : |∫ u in Iio (-A), d.Wr u| ≤ ∫ u in Iio (-A), |d.Wr u| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := d.Wr) (μ := volume.restrict (Iio (-A)))
  have ha2 : |∫ u in Ioi B, d.Wr u| ≤ ∫ u in Ioi B, |d.Wr u| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := d.Wr) (μ := volume.restrict (Ioi B))
  calc |(∫ u in Iio (-A), d.Wr u) + ∫ u in Ioi B, d.Wr u|
      ≤ |∫ u in Iio (-A), d.Wr u| + |∫ u in Ioi B, d.Wr u| := abs_add_le _ _
    _ ≤ (∫ u in Iio (-A), |d.Wr u|) + ∫ u in Ioi B, |d.Wr u| := add_le_add ha1 ha2
    _ ≤ C / (gammaFR f r - 1) * A ^ (1 - gammaFR f r) +
          C / (gammaFR f r - 1) * B ^ (1 - gammaFR f r) := add_le_add hleft hright
    _ = C / (gammaFR f r - 1) * (A ^ (1 - gammaFR f r) + B ^ (1 - gammaFR f r)) := by ring

/-! ### 2. Combined Cardy tails (`ut:T`, eq. `ut:tail-factors`) -/

/-- Integrability and continuity of `h_r^{(p)} V` on `[0, ∞)` and `(0, ∞)` (`K7`). -/
theorem integrand_props_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hf : 1 ≤ f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      ContinuousOn (fun t => combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) (Ici 0) ∧
      IntegrableOn (fun t => combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) (Ioi 0) := by
  filter_upwards [bumpComb_innerCombHyp hf bd hK hA, bumpComb_k7W hf prob bd hK hA,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * prob.totalShift)]
    with c hI hK7 hc hcS d hd N' hN'
  obtain ⟨C, _, hdec, -⟩ := hK7 d hd N' hN'
  have hcont := (hI d hd N' hN').continuousOn_combProfile hc
  have hk := kernelIntegrable_of_decay (w := prob.w) prob.hw hc hcont hdec
  exact ⟨hcont.mul (Crossing.continuous_cardyV prob (c / 12)).continuousOn,
    integrableOn_mul_cardyV (prob := prob) (by linarith only [hcS]) hcont hk⟩

/-- **Vacuum identity of `K7` for general `(f, r)` at every fixed weight**:
`|g_vac + π ∫_0^∞ h_r^{(p)} V dt| ≤ 2^m`. -/
theorem gVac_bounds_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hf : 1 ≤ f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      |prob.gVac (c / 12) (frBumpGN prob bd d c N') + π * (∫ t in Ioi 0,
        combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t)| ≤ 2 ^ prob.m := by
  filter_upwards [bumpComb_k7W hf prob bd hK hA] with c hK7 d hd N' hN'
  obtain ⟨C, _, -, -, -, hvac, hn⟩ := hK7 d hd N' hN'
  have hre := congrArg Complex.re hvac
  rw [Complex.ofReal_re, Complex.sub_re] at hre
  have h2 : ((π : ℂ) * ((∫ t in Ioi (0 : ℝ),
      combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t : ℝ) : ℂ)).re =
      π * (∫ t in Ioi (0 : ℝ), combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h2] at hre
  have h3 := (Complex.abs_re_le_norm _).trans hn
  unfold frBumpGN
  have : prob.gVac (c / 12) (pairOdd (combProfile c (d.bumpComb bd c N'))
      (hankelTransform prob.w (combProfile c (d.bumpComb bd c N')))) + π * (∫ t in Ioi (0 : ℝ),
      combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) =
      ((1 / 2 : ℂ) * ∑ s : Finset (Fin prob.m), (-1 : ℂ) ^ s.card *
          combH0 (d.bumpComb bd c N') (bAlpha c (c / 12 - prob.shiftSum s))).re := by
    linarith only [hre]
  rw [this]; exact h3

lemma far_small_FR (prob : FixedWeightProblem) {f r : ℕ} (hfr : r + 2 ≤ 2 * f) {C_far ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ c in atTop, C_far * √c ≤ ε * normF prob f r c := by
  have hγ := three_halves_le_gammaFR hfr
  have hFc := normFConst_pos prob f r
  have hexp : (0 : ℝ) < 2 * gammaFR f r / 3 - 2 / 3 := by linarith only [hγ]
  have h1 := (tendsto_rpow_atTop hexp).eventually_ge_atTop (max C_far 0 / (ε * normFConst prob f r))
  filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with c hc hc0
  rw [normF_eq_const_mul prob f r hc0]
  have hpow : √c * c ^ (2 * gammaFR f r / 3 - 2 / 3) = c ^ (2 * gammaFR f r / 3 - 1 / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc0]; congr 1; ring
  have h2 : max C_far 0 ≤ ε * normFConst prob f r * c ^ (2 * gammaFR f r / 3 - 2 / 3) := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hc
  have h3 := mul_le_mul_of_nonneg_right ((le_max_left C_far 0).trans h2) (Real.sqrt_nonneg c)
  calc C_far * √c ≤ ε * normFConst prob f r * c ^ (2 * gammaFR f r / 3 - 2 / 3) * √c := h3
    _ = ε * (normFConst prob f r * (√c * c ^ (2 * gammaFR f r / 3 - 2 / 3))) := by ring
    _ = ε * (normFConst prob f r * c ^ (2 * gammaFR f r / 3 - 1 / 6)) := by rw [hpow]

/-- **Lemma T (`ut:T`, eq. `ut:tail-factors`)**: for any `f ≥ 1, r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2`,
compact admissible family `𝒦`, and `S ≥ S₀`, the absolute vacuum mass outside `|x - ξ_*| ≤ S λ` satisfies
`∫_{|x - ξ_*| > S λ} |h_r^{(p)}| V dt ≤ F_{f,r} (C_T S^{1 - γ} + ε)` uniformly on `𝒦` and in `N' ≥ f + n`. -/
theorem lemma_T_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    ∃ C_T S₀ : ℝ, 0 ≤ C_T ∧ 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
        (∫ t in {t : ℝ | 0 < t ∧ S * lambdaComb c < |xOf c t - xiStar|},
            |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) ≤
          normF prob f r c * (C_T * S ^ (1 - gammaFR f r) + ε) := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  have hξ := xiStar_pos
  obtain ⟨C_L, S_L, hCL, hSL, hlobe⟩ := lobe_bound_FR prob bd hfr hK hA
  obtain ⟨N₂, C_B, hCB, hband⟩ := band_bound_FR prob bd (r₀ := 3 / 10) (by norm_num) hfr hK hA
  obtain ⟨C_far, hCfar, hfar⟩ := far_bound_FR prob bd (r₀ := 3 / 10) (by norm_num) hf hK hA
  set S₀ : ℝ := max (max S_L 4) (((N₂ : ℝ) + 2) ^ (2 / 3 : ℝ)) with hS₀_def
  have hS₀ : 0 < S₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) ((le_max_right _ _).trans (le_max_left _ _))
  set C_T : ℝ := C_L + C_B * (2 : ℝ) ^ ((2 / 3 : ℝ) * (gammaFR f r - 1)) with hCT_def
  refine ⟨C_T, S₀, by rw [hCT_def]; positivity, hS₀, fun S hS ε hε => ?_⟩
  have hS_SL : S_L ≤ S := ((le_max_left _ _).trans (le_max_left _ _)).trans hS
  have hS4 : (4 : ℝ) ≤ S := ((le_max_right _ _).trans (le_max_left _ _)).trans hS
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS4
  have hSN2 : (N₂ : ℝ) + 2 ≤ S ^ (3 / 2 : ℝ) := by
    have h1 : ((N₂ : ℝ) + 2) ^ (2 / 3 : ℝ) ≤ S := (le_max_right _ _).trans hS
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (by positivity)] at h2
    simpa using h2
  set N₁ : ℕ := Nat.floor (S ^ (3 / 2 : ℝ)) - 1 with hN₁_def
  have hN₁_ge : N₂ ≤ N₁ := by
    have h1 : N₂ + 2 ≤ Nat.floor (S ^ (3 / 2 : ℝ)) := by
      rw [Nat.le_floor_iff (by positivity)]; push_cast; linarith only [hSN2]
    omega
  have hN₁_le : ((N₁ + 1 : ℕ) : ℝ) ≤ S ^ (3 / 2 : ℝ) := by
    have hfl1 : 1 ≤ Nat.floor (S ^ (3 / 2 : ℝ)) := by
      have : (4 : ℝ) ≤ S ^ (3 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by norm_num) hS4 (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have h2 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h1, h2]
      have : 4 ≤ Nat.floor (S ^ (3 / 2 : ℝ)) := by rw [Nat.le_floor_iff (by positivity)]; norm_num; exact this
      omega
    have hEq : N₁ + 1 = Nat.floor (S ^ (3 / 2 : ℝ)) := Nat.sub_add_cancel hfl1
    rw [hEq]; exact Nat.floor_le (by positivity)
  have hN₁_half : S ^ (3 / 2 : ℝ) / 2 ≤ (N₁ : ℝ) := by
    have hS32 : (8 : ℝ) ≤ S ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hS4 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h1, h2]
    have hfl : S ^ (3 / 2 : ℝ) - 1 < (Nat.floor (S ^ (3 / 2 : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
    have hfl1 : 1 ≤ Nat.floor (S ^ (3 / 2 : ℝ)) := by
      rw [Nat.le_floor_iff (by positivity)]; norm_num; linarith only [hS32]
    have hcast : (N₁ : ℝ) = (Nat.floor (S ^ (3 / 2 : ℝ)) : ℝ) - 1 := by
      rw [hN₁_def, Nat.cast_sub hfl1]; norm_num
    linarith only [hfl, hcast, hS32]
  have hPhi_le : phiQuantile ((N₁ + 1 : ℕ) : ℝ) ≤ S := by
    unfold phiQuantile
    have h1 : ((N₁ + 1 : ℕ) : ℝ) - 1 / 4 ≤ S ^ (3 / 2 : ℝ) := by linarith only [hN₁_le]
    have h2 : (0 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) - 1 / 4 := by
      have : (1 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N₁
      linarith only [this]
    calc (((N₁ + 1 : ℕ) : ℝ) - 1 / 4) ^ (2 / 3 : ℝ)
        ≤ (S ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow h2 h1 (by norm_num)
      _ = S := by rw [← Real.rpow_mul hS0.le]; norm_num
  have hN1_pow : (N₁ : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r)) ≤
      (2 : ℝ) ^ ((2 / 3 : ℝ) * (gammaFR f r - 1)) * S ^ (1 - gammaFR f r) := by
    have hneg : (2 / 3 : ℝ) * (1 - gammaFR f r) ≤ 0 := by linarith only [hγ]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hN₁_half hneg
    refine h1.trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hS0.le,
      show (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (1 - gammaFR f r)) = 1 - gammaFR f r by ring,
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    congr 2; ring
  filter_upwards [hlobe S hS_SL (ε / 2) (half_pos hε), hband N₁ hN₁_ge, hfar,
    far_small_FR prob hfr (C_far := C_far) (half_pos hε),
    integrand_props_FR prob bd hf hK hA,
    lambda_mul_le S (half_pos hξ), lambda_mul_le S (by norm_num : (0 : ℝ) < 3 / 10),
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * prob.totalShift)]
    with c hLb hBb hFr hFs hprops hlS hlSr hc hcS d hd N' hN'
  have hlam := lambdaComb_pos' hc
  have hFpos := normF_pos prob f r hc
  have hχ : chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ≤ xiStar + lambdaComb c * S := by
    have h14 : (1 / 4 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N₁
      linarith only [this]
    have hsr := (siteRadius_bounds hc h14).2
    unfold siteRadius at hsr
    have hmul := mul_le_mul_of_nonneg_left hPhi_le hlam.le
    linarith only [hsr, hmul]
  set E := {t : ℝ | 0 < t ∧ S * lambdaComb c < |xOf c t - xiStar|}
  set tL := c * (xiStar + lambdaComb c * (-S)) ^ 2 / 3
  set tB := c * chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 / 3
  set tR := c * (xiStar + 3 / 10) ^ 2 / 3
  have hsub : E ⊆ Ioc 0 tL ∪ Icc tB tR ∪ Ici tR := by
    intro t ht
    obtain ⟨ht0, hxt⟩ := ht
    have hx0 := xOf_nonneg c t
    have hsq : c * xOf c t ^ 2 / 3 = t := by rw [sq_xOf hc ht0.le]; field_simp
    rcases lt_or_ge (xOf c t) xiStar with hlt | hge
    · left; left
      refine ⟨ht0, ?_⟩
      have hxle : xOf c t ≤ xiStar + lambdaComb c * (-S) := by
        rw [abs_of_neg (by linarith only [hlt])] at hxt; linarith only [hxt]
      rw [← hsq]; dsimp only [tL]
      have : xOf c t ^ 2 ≤ (xiStar + lambdaComb c * (-S)) ^ 2 :=
        pow_le_pow_left₀ hx0 hxle 2
      nlinarith only [hc, this]
    · have hxge : xiStar + lambdaComb c * S ≤ xOf c t := by
        rw [abs_of_nonneg (by linarith only [hge])] at hxt; linarith only [hxt]
      have hχ0 : 0 ≤ chiQuantile c ((N₁ + 1 : ℕ) : ℝ) := by
        have h14 : (1 / 4 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N₁
          linarith only [this]
        linarith only [(chiQuantile_spec hc h14).1, hξ]
      rcases le_or_gt (xOf c t) (xiStar + 3 / 10) with hle | hgt
      · left; right
        rw [← hsq]; dsimp only [tB, tR]
        have h1 : chiQuantile c ((N₁ + 1 : ℕ) : ℝ) ^ 2 ≤ xOf c t ^ 2 :=
          pow_le_pow_left₀ hχ0 (hχ.trans hxge) 2
        have h2 : xOf c t ^ 2 ≤ (xiStar + 3 / 10) ^ 2 := pow_le_pow_left₀ hx0 hle 2
        exact ⟨by nlinarith only [hc, h1], by nlinarith only [hc, h2]⟩
      · right
        rw [← hsq]
        show tR ≤ c * xOf c t ^ 2 / 3
        dsimp only [tR]
        have h2 : (xiStar + 3 / 10) ^ 2 ≤ xOf c t ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hξ]) hgt.le 2
        nlinarith only [hc, h2]
  have hint_abs : IntegrableOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)
      (Ioi 0) := by
    have h1 : IntegrableOn (fun t => ‖combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t‖) (Ioi 0) :=
      (hprops d hd N' hN').2.norm
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.norm_eq_abs, abs_profile_mul prob hcS _ (le_of_lt ht)]
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t :=
    fun t ht => mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg (by linarith only [hcS]) (le_of_lt ht))
  have htB0 : 0 < tB := by
    have h14 : (1 / 4 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N₁
      linarith only [this]
    have hχpos : 0 < chiQuantile c ((N₁ + 1 : ℕ) : ℝ) := lt_of_lt_of_le hξ (chiQuantile_spec hc h14).1
    positivity
  have htR0 : 0 < tR := by positivity
  have hU_sub : Ioc 0 tL ∪ Icc tB tR ∪ Ici tR ⊆ Ioi 0 := fun t ht => by
    rcases ht with (h1 | h2) | h3
    · exact h1.1
    · exact lt_of_lt_of_le htB0 h2.1
    · exact lt_of_lt_of_le htR0 h3
  have hintU : IntegrableOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)
      (Ioc 0 tL ∪ Icc tB tR ∪ Ici tR) := hint_abs.mono_set hU_sub
  have hint1 : IntegrableOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)
      (Ioc 0 tL) := hint_abs.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)
      (Icc tB tR) := hint_abs.mono_set fun t ht => lt_of_lt_of_le htB0 ht.1
  have hint3 : IntegrableOn (fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t)
      (Ici tR) := hint_abs.mono_set fun t ht => lt_of_lt_of_le htR0 ht
  have hmono1 : ∫ t in E, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t ≤
      ∫ t in Ioc 0 tL ∪ Icc tB tR ∪ Ici tR, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t :=
    setIntegral_mono_set hintU
      ((ae_restrict_iff' ((measurableSet_Ioc.union measurableSet_Icc).union measurableSet_Ici)).mpr
        (Eventually.of_forall fun t ht => hnn t (hU_sub ht))) hsub.eventuallySubset
  have hmono2 : ∫ t in Ioc 0 tL ∪ Icc tB tR ∪ Ici tR,
        |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t ≤
      (∫ t in Ioc 0 tL, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) +
      (∫ t in Icc tB tR, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) +
      ∫ t in Ici tR, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t := by
    have hnn_all : ∀ s, s ⊆ Ioi (0 : ℝ) → MeasurableSet s →
        0 ≤ᵐ[volume.restrict s] fun t => |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t :=
      fun s hs hm => (ae_restrict_iff' hm).mpr (Eventually.of_forall fun t ht => hnn t (hs ht))
    have h1 := setIntegral_union_le_add (hint1.union hint2) hint3
      (measurableSet_Ioc.union measurableSet_Icc) measurableSet_Ici
      (hnn_all _ (fun t ht => lt_of_lt_of_le htR0 ht) measurableSet_Ici)
    have h2 := setIntegral_union_le_add hint1 hint2 measurableSet_Ioc measurableSet_Icc
      (hnn_all _ (fun t ht => lt_of_lt_of_le htB0 ht.1) measurableSet_Icc)
    linarith only [h1, h2]
  have hB' : ∫ t in Icc tB tR, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t ≤
      normF prob f r c * (C_B * (2 : ℝ) ^ ((2 / 3 : ℝ) * (gammaFR f r - 1)) * S ^ (1 - gammaFR f r)) := by
    refine (hBb d hd N' hN').trans ?_
    have := mul_le_mul_of_nonneg_left hN1_pow (mul_nonneg hFpos.le hCB)
    linarith only [this]
  calc ∫ t in E, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t
      ≤ (∫ t in Ioc 0 tL, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) +
        (∫ t in Icc tB tR, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t) +
        ∫ t in Ici tR, |combProfile c (d.bumpComb bd c N') t| * prob.cardyV (c / 12) t :=
        hmono1.trans hmono2
    _ ≤ normF prob f r c * (C_L * S ^ (1 - gammaFR f r) + ε / 2) +
        normF prob f r c * (C_B * (2 : ℝ) ^ ((2 / 3 : ℝ) * (gammaFR f r - 1)) * S ^ (1 - gammaFR f r)) +
        ε / 2 * normF prob f r c :=
        add_le_add (add_le_add (hLb d hd N' hN') hB') ((hFr d hd N' hN').trans hFs)
    _ = normF prob f r c * (C_T * S ^ (1 - gammaFR f r) + ε) := by rw [hCT_def]; ring

/-! ### 3. Two-sided integral limit (`ut:Vac`, second display of `ut:fixed-transfer`) -/

/-- **Two-sided convergence of `∫_0^∞ h_r^{(p)} V dt`** for general `(f, r)` at every fixed weight:
`|(normF prob f r c)⁻¹ * ∫_0^∞ h_r^{(p)} V dt - 2 C_{f,r} ∫ W_{f,r} du| ≤ ε`, uniformly on `𝒦` and in `N' ≥ f + n`. -/
theorem vacuum_core_FR (prob : FixedWeightProblem) (bd : BumpData) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ N' : ℕ, f + n ≤ N' →
      |(normF prob f r c)⁻¹ * (∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
        2 * normC f r * ∫ u, d.Wr u| ≤ ε := by
  have hf := one_le_f_of_cond hfr
  have hγ := three_halves_le_gammaFR hfr
  have hξ := xiStar_pos
  have hκ := kappaAiry_pos
  have hCpos := normC_pos f r
  obtain ⟨C_L, S₀, hCL, hS₀, hlobe⟩ := lobe_bound_FR prob bd hfr hK hA
  obtain ⟨N₂, C_B, hCB, hband⟩ := band_bound_FR prob bd (r₀ := 3 / 10) (by norm_num) hfr hK hA
  obtain ⟨C_far, hCfar, hfar⟩ := far_bound_FR prob bd (r₀ := 3 / 10) (by norm_num) hf hK hA
  obtain ⟨C_W, hCW, hWtail⟩ := Wr_tail_bound_unif hfr hK hA
  -- Pick `m : ℕ` large so lobe, band, and limit-window tails are each `≤ ε / 8`.
  have hγ1 : (0 : ℝ) < gammaFR f r - 1 := by linarith only [hγ]
  have h1 : ∀ᶠ m : ℕ in atTop, N₂ ≤ m ∧ 1 ≤ m ∧ S₀ ≤ (m : ℝ) :=
    (eventually_ge_atTop N₂).and ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop S₀))
  have h2 : ∀ᶠ m : ℕ in atTop, C_L * (m : ℝ) ^ (1 - gammaFR f r) ≤ ε / 8 := by
    have h := ((tendsto_rpow_neg_atTop hγ1).comp tendsto_natCast_atTop_atTop).const_mul C_L
    rw [mul_zero] at h
    exact (h.eventually_le_const (by positivity : (0 : ℝ) < ε / 8)).mono fun m hm => by
      simpa [show -(gammaFR f r - 1) = 1 - gammaFR f r by ring] using hm
  have h3 : ∀ᶠ m : ℕ in atTop, C_B * (m : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r)) ≤ ε / 8 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 * (gammaFR f r - 1) by positivity)).comp
      tendsto_natCast_atTop_atTop).const_mul C_B
    rw [mul_zero] at h
    exact (h.eventually_le_const (by positivity : (0 : ℝ) < ε / 8)).mono fun m hm => by
      simpa [show -(2 / 3 * (gammaFR f r - 1)) = (2 / 3 : ℝ) * (1 - gammaFR f r) by ring] using hm
  have h4 : ∀ᶠ m : ℕ in atTop,
      2 * normC f r * C_W * ((kappaAiry * phiWKB (m + 1)) ^ (1 - gammaFR f r) +
        (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r)) ≤ ε / 4 := by
    have ha : Tendsto (fun m : ℕ => (kappaAiry * phiWKB (m + 1)) ^ (1 - gammaFR f r)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hγ1).comp (phiWKB_succ_tendsto.const_mul_atTop hκ)
      exact h.congr fun m => by simp [show -(gammaFR f r - 1) = 1 - gammaFR f r by ring]
    have hb : Tendsto (fun m : ℕ => (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hγ1).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)
      exact h.congr fun m => by simp [show -(gammaFR f r - 1) = 1 - gammaFR f r by ring]
    have h := (ha.add hb).const_mul (2 * normC f r * C_W)
    rw [add_zero, mul_zero] at h
    exact h.eventually_le_const (by positivity)
  obtain ⟨m, ⟨⟨⟨hmN, hm1, hmS⟩, hmL⟩, hmB⟩, hmW⟩ := (h1.and h2 |>.and h3 |>.and h4).exists
  set Φ : ℝ := phiWKB (m + 1) with hΦdef
  have hΦpos : 0 < Φ := by
    rw [hΦdef, phiWKB_eq_phiQuantile (m + 1)]
    have : (1 / 2 : ℝ) ≤ phiQuantile ((m + 1 : ℕ) : ℝ) := half_le_phiQuantile (by omega)
    linarith only [this]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set e1 : ℝ := ε / 8 / (Φ + m + 1) with he1
  have he1pos : 0 < e1 := by rw [he1]; positivity
  have he1le : e1 * (Φ + m) ≤ ε / 8 := by
    rw [he1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hε, hΦpos, hmpos]
  filter_upwards [hlobe (m : ℝ) hmS (ε / 8) (by positivity), hband m hmN, hfar,
    far_small_FR prob hfr (C_far := C_far) (by positivity : (0 : ℝ) < ε / 8),
    window_comb_FR prob bd hf hK hA hmpos.le m he1pos,
    integrand_props_FR prob bd hf hK hA,
    lambda_mul_le (m : ℝ) (half_pos hξ), lambda_mul_le Φ (by norm_num : (0 : ℝ) < 3 / 10),
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * prob.totalShift)]
    with c hLb hBb hFr hFs hWc hprops hlm hlΦ hc hcS d hd N' hN'
  obtain ⟨hcont, hint⟩ := hprops d hd N' hN'
  have hlam := lambdaComb_pos' hc
  have hFpos := normF_pos prob f r hc
  have ha : (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith only [this]
  have hχ1 : xiStar ≤ chiQuantile c ((m + 1 : ℕ) : ℝ) := (chiQuantile_spec hc ha).1
  have hχ2 : chiQuantile c ((m + 1 : ℕ) : ℝ) ≤ xiStar + lambdaComb c * Φ := by
    have h := (siteRadius_bounds hc ha).2
    unfold siteRadius at h
    rw [hΦdef, phiWKB_eq_phiQuantile (m + 1)]
    linarith only [h]
  obtain ⟨hSΦ, hNΦ, hΦR⟩ := core_geom hc hlam hξ hχ1 hχ2 hlm hlΦ hΦpos.le hmpos.le
  set tS := c * (xiStar + lambdaComb c * (-(m : ℝ))) ^ 2 / 3
  set tΦ := c * (xiStar + lambdaComb c * Φ) ^ 2 / 3
  set tN := c * chiQuantile c ((m + 1 : ℕ) : ℝ) ^ 2 / 3
  set tR := c * (xiStar + 3 / 10) ^ 2 / 3
  have htNpos : 0 < tN := by
    have : 0 < chiQuantile c ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hξ hχ1
    positivity
  have hsp := split_integral_abs_sub_le (by positivity : 0 ≤ tS) htNpos hSΦ hNΦ hΦR hint
  have hlobe' : ∫ t in Ioc 0 tS, |combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t| ≤
      normF prob f r c * (ε / 4) := by
    rw [setIntegral_abs_profile prob hcS _ measurableSet_Ioc fun t ht => ht.1.le]
    exact (hLb d hd N' hN').trans (mul_le_mul_of_nonneg_left (by linarith only [hmL]) hFpos.le)
  have hband' : ∫ t in Icc tN tR, |combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t| ≤
      normF prob f r c * (ε / 8) := by
    rw [setIntegral_abs_profile prob hcS _ measurableSet_Icc fun t ht => htNpos.le.trans ht.1]
    refine (hBb d hd N' hN').trans ?_
    calc normF prob f r c * C_B * (m : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r))
        = normF prob f r c * (C_B * (m : ℝ) ^ ((2 / 3 : ℝ) * (1 - gammaFR f r))) := by ring
      _ ≤ normF prob f r c * (ε / 8) := mul_le_mul_of_nonneg_left hmB hFpos.le
  have hfar' : ∫ t in Ici tR, |combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t| ≤
      normF prob f r c * (ε / 8) := by
    rw [setIntegral_abs_profile prob hcS _ measurableSet_Ici fun t ht => (by positivity : 0 ≤ tR).trans ht]
    refine ((hFr d hd N' hN').trans hFs).trans (le_of_eq (by ring))
  have hwcont : Continuous fun σ : ℝ => CStarF f * kappaAiry / kappaAiry ^ r * d.Wr (-kappaAiry * σ) :=
    continuous_const.mul ((d.continuous_Wr hf).comp (by fun_prop))
  have hwin := window_piece_abs hc.le hFpos hcont hwcont (by linarith only [hΦpos, hmpos])
    (fun σ hσ => hWc d hd N' hN' σ ⟨hσ.1, hσ.2.trans hΦdef.le⟩)
  rw [window_Wr_change_of_var d (m : ℝ) Φ] at hwin
  have hWdiff : |2 * normC f r * (∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) -
      2 * normC f r * ∫ u, d.Wr u| ≤ ε / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * normC f r)]
    have ht := hWtail d hd (mul_pos hκ hΦpos) (mul_pos hκ hmpos)
    calc 2 * normC f r * |(∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) - ∫ u, d.Wr u|
        ≤ 2 * normC f r * (C_W * ((kappaAiry * Φ) ^ (1 - gammaFR f r) + (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r))) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 2 * normC f r * C_W * ((kappaAiry * Φ) ^ (1 - gammaFR f r) + (kappaAiry * (m : ℝ)) ^ (1 - gammaFR f r)) := by ring
      _ ≤ ε / 4 := hmW
  have hI_diff : |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
      normF prob f r c * (2 * normC f r * ∫ u, d.Wr u)| ≤ normF prob f r c * ε := by
    have htr : |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
        normF prob f r c * (2 * normC f r * ∫ u, d.Wr u)| ≤
        |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
          ∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t| +
        |(∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
          normF prob f r c * (2 * normC f r * ∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u)| +
        |normF prob f r c * (2 * normC f r * (∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) -
          2 * normC f r * ∫ u, d.Wr u)| := by
      calc |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
              normF prob f r c * (2 * normC f r * ∫ u, d.Wr u)|
          = |((∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
                ∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) +
              ((∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
                normF prob f r c * (2 * normC f r * ∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u)) +
              normF prob f r c * (2 * normC f r * (∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) -
                2 * normC f r * ∫ u, d.Wr u)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul, abs_of_pos hFpos] at htr
    have hwin' : |(∫ t in tS..tΦ, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
        normF prob f r c * (2 * normC f r * ∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u)| ≤
        normF prob f r c * (ε / 8) :=
      hwin.trans (mul_le_mul_of_nonneg_left he1le hFpos.le)
    have hW' : normF prob f r c * |2 * normC f r * (∫ u in (-(kappaAiry * Φ))..(kappaAiry * (m : ℝ)), d.Wr u) -
        2 * normC f r * ∫ u, d.Wr u| ≤ normF prob f r c * (ε / 4) :=
      mul_le_mul_of_nonneg_left hWdiff hFpos.le
    linarith only [htr, hsp, hlobe', hband', hfar', hwin', hW', mul_pos hFpos hε]
  have hrw : (normF prob f r c)⁻¹ * (∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
      2 * normC f r * ∫ u, d.Wr u =
      (normF prob f r c)⁻¹ * ((∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
        normF prob f r c * (2 * normC f r * ∫ u, d.Wr u)) := by
    have := hFpos.ne'; field_simp
  rw [hrw, abs_mul, abs_of_pos (inv_pos.2 hFpos)]
  calc (normF prob f r c)⁻¹ * |(∫ t in Ioi 0, combProfile c (d.bumpComb bd c N') t * prob.cardyV (c / 12) t) -
          normF prob f r c * (2 * normC f r * ∫ u, d.Wr u)|
      ≤ (normF prob f r c)⁻¹ * (normF prob f r c * ε) := mul_le_mul_of_nonneg_left hI_diff (inv_pos.2 hFpos).le
    _ = ε := inv_mul_cancel_left₀ hFpos.ne' ε

/-- **Two-sided integral limit (`ut:Vac`, second display of `ut:fixed-transfer`)**:
`|(normF prob f r c)⁻¹ * ∫ Ψ_{g_w} du - C_{f,r} ∫ W_{f,r} du| ≤ ε`, uniformly on compact admissible families. -/
theorem vacuum_integral_limit_FR (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      |(normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob d c) u) - normC f r * ∫ u, d.Wr u| ≤ ε := by
  have hf := one_le_f_of_cond hfr
  have hπ := Real.pi_pos
  filter_upwards [vacuum_core_FR prob (probBump prob) hfr hK hA hε,
    gVac_bounds_FR prob (probBump prob) hf hK hA,
    eventually_gt_atTop (0 : ℝ),
    normF_eventually_ge prob hfr (2 ^ prob.m / (π * ε))] with c hV hg hc hFbig d hd
  have hFpos := normF_pos prob f r hc
  have hN := le_bumpCut (probBump prob) (f + n) c
  have hV' := hV d hd _ hN
  have hg' := hg d hd _ hN
  have hge : frBumpG prob d c = frBumpGN prob (probBump prob) d c (bumpCut (probBump prob) (f + n) c) := rfl
  rw [integral_psiAiry_eq_neg_gVac prob hc, hge]
  set I := ∫ t in Ioi 0, combProfile c (d.bumpComb (probBump prob) c (bumpCut (probBump prob) (f + n) c)) t *
    prob.cardyV (c / 12) t
  set gv := prob.gVac (c / 12) (frBumpGN prob (probBump prob) d c (bumpCut (probBump prob) (f + n) c))
  have hsplit : (normF prob f r c)⁻¹ * (-gv / (2 * π)) - normC f r * ∫ u, d.Wr u =
      ((normF prob f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2 -
      (gv + π * I) / (2 * π * normF prob f r c) := by
    have := hFpos.ne'; field_simp; ring
  rw [hsplit]
  have h1 : |(gv + π * I) / (2 * π * normF prob f r c)| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π * normF prob f r c), div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hFbig
    linarith only [hg', hFbig]
  have hdiv : |((normF prob f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2| =
      |(normF prob f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u| / 2 := by
    rw [abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
  calc |((normF prob f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2 -
          (gv + π * I) / (2 * π * normF prob f r c)|
      ≤ |((normF prob f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u) / 2| +
        |(gv + π * I) / (2 * π * normF prob f r c)| := abs_sub _ _
    _ = |(normF prob f r c)⁻¹ * I - 2 * normC f r * ∫ u, d.Wr u| / 2 +
        |(gv + π * I) / (2 * π * normF prob f r c)| := by rw [hdiv]
    _ ≤ ε / 2 + ε / 2 := add_le_add (by linarith only [hV']) h1
    _ = ε := by ring

/-! ### 4. Proposition V (`ut:Vac`) and its `r = 0` corollary -/

/-- **Proposition V (`ut:Vac`, fixed-design transfer with finitely many real factors)**:
for any `FixedWeightProblem`, any `f ≥ 1, r ≥ 0` with `γ = 2f - 1/2 - r ≥ 3/2` (`r + 2 ≤ 2 f`), and any compact
family `𝒦` of admissible `FiniteRealDesign f r n`, the odd test function `g_w = frBumpG prob d c` satisfies:
1. `g_w ∈ Ā_w` (`TestClass`) with exponential decay `|g_w(t)| ≤ C exp(-4π√(ct/12) - π√(3t/c))`;
2. positivity `g_w(t) > 0` for `t ≥ t_f + C_t c^{5/6 - 2γ/3}` and for `t ≥ t_f + 1`;
3. `Ψ_{g_w} ∈ L¹(du)`;
4. locally uniform window limit `F_{f,r}^{-1} Ψ_{g_w} → C_{f,r} W_{f,r}` on every `[-R, R]`;
5. two-sided integral limit `F_{f,r}^{-1} ∫ Ψ_{g_w} du → C_{f,r} ∫ W_{f,r} du`;
6. if `∫ W_{f,r} ≤ -δ < 0` uniformly on `𝒦`, then eventually `g_{w,vac} ≥ (π/2) (2 C_{f,r}) δ F_{f,r}`. -/
theorem proposition_V (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : IsCompactFamily 𝒦) (hA : ∀ d ∈ 𝒦, d.Adm) :
    (∃ C_t : ℝ, 0 < C_t ∧ ∀ᶠ c : ℝ in atTop, 0 < c ∧ ∀ d ∈ 𝒦,
      TestClass prob (c / 12) (frBumpG prob d c) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
        |frBumpG prob d c t| ≤
          C * Real.exp (-4 * π * Real.sqrt (c / 12 * t) - π * Real.sqrt (3 * t / c))) ∧
      (∀ t : ℝ, tAiry c d.q + C_t * c ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ t → 0 < frBumpG prob d c t) ∧
      (∀ t : ℝ, tAiry c d.q + 1 ≤ t → 0 < frBumpG prob d c t) ∧
      Integrable (psiAiry prob c (frBumpG prob d c))) ∧
    (∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ u ∈ Icc (-R) R,
      |(normF prob f r c)⁻¹ * psiAiry prob c (frBumpG prob d c) u - normC f r * d.Wr u| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      |(normF prob f r c)⁻¹ * (∫ u, psiAiry prob c (frBumpG prob d c) u) - normC f r * ∫ u, d.Wr u| ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → (∀ d ∈ 𝒦, ∫ u, d.Wr u ≤ -δ) →
      ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
        π * normC f r * δ * normF prob f r c ≤ prob.gVac (c / 12) (frBumpG prob d c)) := by
  have hf := one_le_f_of_cond hfr
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C_t, hCt, hIII1, hIII2⟩ := proposition_III prob hfr hK hA
    refine ⟨C_t, hCt, ?_⟩
    filter_upwards [hIII1, hIII2, bumpComb_k7W hf prob (probBump prob) hK hA,
      eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * prob.totalShift)] with c hpos1 hpos2 hK7 hc hcS
    refine ⟨hc, fun d hd => ?_⟩
    obtain ⟨C, hC0, hd1, hd2, hT, -⟩ := hK7 d hd _ (le_bumpCut (probBump prob) (f + n) c)
    refine ⟨hT, ⟨C, hC0, fun t ht => ?_⟩, hpos1 d hd, hpos2 d hd,
      integrable_psiAiry_of_testClass prob hc (by linarith only [hcS]) hT⟩
    have := (hd1.pairOdd hd2) t ht
    unfold decayEnv at this
    rw [decay_exponent_eq hc ht] at this
    have e : -(4 * π * √(c / 12 * t)) - π * xOf c t = -4 * π * √(c / 12 * t) - π * √(3 * t / c) := by
      unfold xOf; ring
    rw [e] at this; exact this
  · intro R hR ε hε
    filter_upwards [window_limit_FR prob (probBump prob) hfr hK hA hR hε] with c hc d hd u hu
    exact hc d hd _ (le_bumpCut (probBump prob) (f + n) c) u hu
  · intro ε hε
    exact vacuum_integral_limit_FR prob hfr hK hA hε
  · intro δ hδ hW
    have hCpos := normC_pos f r
    have hπ := Real.pi_pos
    filter_upwards [vacuum_integral_limit_FR prob hfr hK hA (ε := normC f r * δ / 2) (by positivity),
      eventually_gt_atTop (0 : ℝ)] with c hlim hc d hd
    have hFpos := normF_pos prob f r hc
    have h1 := (abs_le.mp (hlim d hd)).2
    rw [integral_psiAiry_eq_neg_gVac prob hc] at h1
    have h2 : (normF prob f r c)⁻¹ * (-prob.gVac (c / 12) (frBumpG prob d c) / (2 * π)) ≤
        -(normC f r * δ / 2) := by
      have : normC f r * ∫ u, d.Wr u ≤ -(normC f r * δ) := by
        have := mul_le_mul_of_nonneg_left (hW d hd) hCpos.le
        linarith only [this]
      linarith only [h1, this]
    have h3 : -prob.gVac (c / 12) (frBumpG prob d c) / (2 * π) ≤ -(normC f r * δ / 2) * normF prob f r c := by
      have := mul_le_mul_of_nonneg_left h2 hFpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hFpos.ne', one_mul] at this
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * π by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h4
    linarith only [h4]

/-- **The `r = 0` vacuum bound corollary of Proposition V (`ut:Vac`)**:
for any fixed admissible design `d` at `r = 0` (`f ≥ 1`) with `∫ W^{(f)} < 0`, eventually
`g_{w,vac} ≥ (π / 4) C_*^{(f)} FK_c^{(f)} |∫ W^{(f)}|`. -/
theorem proposition_V_r0_vac (prob : FixedWeightProblem) {f n : ℕ} (hf : 1 ≤ f)
    (d : FiniteRealDesign f 0 n) (hd : d.Adm) (hneg : ∫ u, d.Wr u < 0) :
    ∀ᶠ c in atTop,
      (π / 4) * CStarF f * FKc (qProb prob) f c * |∫ u, d.Wr u| ≤
        prob.gVac (c / 12) (frBumpG prob d c) := by
  have hfr : 0 + 2 ≤ 2 * f := by omega
  have hK : IsCompactFamily ({d} : Set (FiniteRealDesign f 0 n)) := by
    unfold IsCompactFamily; rw [Set.image_singleton]; exact isCompact_singleton
  have hA : ∀ d' ∈ ({d} : Set (FiniteRealDesign f 0 n)), d'.Adm := fun d' h => by
    rw [Set.mem_singleton_iff] at h; exact h ▸ hd
  have hδ : 0 < -(∫ u, d.Wr u) := by linarith only [hneg]
  have hV := (proposition_V prob hfr hK hA).2.2.2 (-(∫ u, d.Wr u)) hδ
    (fun d' h => by rw [Set.mem_singleton_iff] at h; rw [h]; linarith only)
  filter_upwards [hV, eventually_gt_atTop (0 : ℝ)] with c hc hc0
  have h1 := hc d (Set.mem_singleton d)
  have hF0 : normF prob f 0 c = FKc (qProb prob) f c := by unfold normF; simp
  have hC0 : normC f 0 = CStarF f / 2 := by unfold normC; simp
  rw [hF0, hC0] at h1
  rw [abs_of_neg hneg]
  have hFpos : 0 < FKc (qProb prob) f c := by
    rw [← hF0]; exact normF_pos prob f 0 hc0
  have hCs := CStarF_pos f
  have hπ := Real.pi_pos
  have hpos : 0 < π * CStarF f * FKc (qProb prob) f c * (-(∫ u, d.Wr u)) := by positivity
  linarith only [h1, hpos]

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.lemma_T_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma_T_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.vacuum_core_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vacuum_core_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.vacuum_integral_limit_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vacuum_integral_limit_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.proposition_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proposition_V

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.proposition_V_r0_vac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proposition_V_r0_vac

end FormalResearch.ModularBootstrap.Upper.FiniteReal
