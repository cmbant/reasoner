module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterS4b
public import FormalResearch.ModularBootstrap.Mixtures.PmixJets

/-!
# General-weight `OuterStripDatum` for any `FixedWeightProblem` (`ctu:strip`, `ctu:piece4`, `ctu:piece4-decay`)

Instantiates `OuterStripDatum` for any fixed-weight problem `prob : FixedWeightProblem`
(`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`) with:

* `Gout := GoutWA prob.w (nullAmp prob)` and `Wslit := WslitWA prob.w (nullAmp prob)`;
* continuous odd slit phase `thetaOutTWA prob.w (nullAmp prob)` normalised at `0` and matching
  `GoutWA prob.w (nullAmp prob) (I * y) = WslitWA prob.w (nullAmp prob) y * exp (I * θ(y))`;
* physical decay rate `gwDecayRateX prob := min(π, 4 π μ_min) / 2` (defaulting to `π / 2` when
  `m = 0`) and strip decay rate `gwDecayRateTau prob := gwDecayRateX prob / 2` (which always has
  strict slack `< π / 2 < π` against both the `sinh(π s)` kernel and the `arctan`/`cosh` terms,
  handling every `μ_l < 1/4` and avoiding any resonance at `μ_l = 1/2`).

Exercised concretely at:
* `probW2Q1` (`w = 2`, `Q ≡ 1`, decay rate `π / 2`), and
* `probFracMu` (`w = 1`, `m = 1`, `μ = 1 / 8 < 1 / 4`, decay rate `π / 4`),
discharging `OuterS2Of`, `OuterS4aOf`, and `OuterS4bOf` for both.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### 1. Generalised decay bound for `bdryF` at any rate `0 < α < π` -/

private noncomputable def majDRate (α s : ℝ) : ℝ :=
  Real.exp α / π * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s +
    4 * (|s| * Real.exp (-(π - α) * |s|))

private lemma integrable_majDRate {α : ℝ} (hαπ : α < π) : Integrable (majDRate α) := by
  have h1 : Integrable fun s : ℝ =>
      Real.exp α / π * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s :=
    (((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))).const_mul _)
  exact h1.add ((integrable_abs_exp (sub_pos.mpr hαπ)).const_mul _)

private lemma majDRate_nonneg (α s : ℝ) : 0 ≤ majDRate α s := by
  unfold majDRate
  have : 0 ≤ (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s :=
    indicator_nonneg (fun _ _ => zero_le_one) s
  have := Real.pi_pos
  positivity

private lemma phi_le_majDRate {α : ℝ} (hα0 : 0 < α) (s : ℝ) :
    |s| * Real.exp (α * |s|) / |Real.sinh (π * s)| ≤ majDRate α s := by
  by_cases hs : |s| ≤ 1
  · have hmem : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp hs
    unfold majDRate
    rw [indicator_of_mem hmem]
    by_cases h0 : s = 0
    · subst h0; simp; positivity
    have h2 := abs_div_sinh_le_near h0
    have he : Real.exp (α * |s|) ≤ Real.exp α := Real.exp_le_exp.mpr (by nlinarith)
    have hpos : 0 < |Real.sinh (π * s)| := by
      rw [abs_sinh_pi]; exact Real.sinh_pos_iff.mpr (by have := abs_pos.mpr h0; positivity)
    calc |s| * Real.exp (α * |s|) / |Real.sinh (π * s)|
        = (|s| / |Real.sinh (π * s)|) * Real.exp (α * |s|) := by ring
      _ ≤ (1 / π) * Real.exp α := mul_le_mul h2 he (by positivity) (by positivity)
      _ ≤ Real.exp α / π * 1 + 4 * (|s| * Real.exp (-(π - α) * |s|)) := by
          have : 0 ≤ 4 * (|s| * Real.exp (-(π - α) * |s|)) := by positivity
          have e : 1 / π * Real.exp α = Real.exp α / π * 1 := by ring
          linarith
  · have hfar := abs_inv_sinh_le_far (not_le.mp hs).le
    have hmem : s ∉ Icc (-1 : ℝ) 1 := fun h => hs (abs_le.mpr ⟨h.1, h.2⟩)
    unfold majDRate
    rw [indicator_of_notMem hmem, mul_zero, zero_add]
    calc |s| * Real.exp (α * |s|) / |Real.sinh (π * s)|
        = (|s| * Real.exp (α * |s|)) * (1 / |Real.sinh (π * s)|) := by ring
      _ ≤ (|s| * Real.exp (α * |s|)) * (4 * Real.exp (-π * |s|)) :=
          mul_le_mul_of_nonneg_left hfar (by positivity)
      _ = 4 * (|s| * Real.exp (-(π - α) * |s|)) := by
          have : Real.exp (α * |s|) * Real.exp (-π * |s|) = Real.exp (-(π - α) * |s|) := by
            rw [← Real.exp_add]; ring_nf
          calc (|s| * Real.exp (α * |s|)) * (4 * Real.exp (-π * |s|))
              = 4 * (|s| * (Real.exp (α * |s|) * Real.exp (-π * |s|))) := by ring
            _ = _ := by rw [this]

/-- Generalised decay of `bdryF g` for any rate `0 < α < π`: if `|g'(t)| ≤ A e^{-α |t|}` and
`|g(t)| ≤ B`, then `|bdryF g τ| ≤ C (A + B) e^{-α τ}` for `τ ≥ 0`, with `C` depending only on `α`. -/
theorem abs_bdryF_decay_of_rate {α : ℝ} (hα0 : 0 < α) (hαπ : α < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g g' : ℝ → ℝ} {A B : ℝ}, (∀ t, HasDerivAt g (g' t) t) →
      (∀ t, |g' t| ≤ A * Real.exp (-α * |t|)) → (∀ t, |g t| ≤ B) → ∀ τ : ℝ, 0 ≤ τ →
      |bdryF g τ| ≤ C * (A + B) * Real.exp (-α * τ) := by
  set cDr : ℝ := ∫ s : ℝ, majDRate α s with hcDr
  set I0 : ℝ := ∫ s : ℝ, Real.exp (-(π - α) * |s|) with hI0def
  have hcDr_nn : 0 ≤ cDr := integral_nonneg (majDRate_nonneg α)
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun s => (Real.exp_pos _).le
  have hcL := StripBdry.cL_nonneg
  refine ⟨StripBdry.cL * Real.exp α + cDr + 8 * I0 + 1,
    by have := mul_nonneg hcL (Real.exp_pos α).le; linarith, ?_⟩
  intro g g' A B hd hg' hg τ hτ
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg (g' 0)).trans (hg' 0)
    simpa using this
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hg 0)
  have hEpos : 0 ≤ Real.exp (-α * τ) := (Real.exp_pos _).le
  by_cases hτ1 : τ < 1
  · have h := StripBdry.abs_bdryF_le_lin hd (B := A) (fun t => (hg' t).trans (by
      have : Real.exp (-α * |t|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
      nlinarith)) τ
    have he : Real.exp α * Real.exp (-α * τ) ≥ 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h1 : StripBdry.cL * A ≤ StripBdry.cL * Real.exp α * (A * Real.exp (-α * τ)) := by
      calc StripBdry.cL * A ≤ StripBdry.cL * (A * (Real.exp α * Real.exp (-α * τ))) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hcL
        _ = _ := by ring
    have h2 : StripBdry.cL * Real.exp α * (A * Real.exp (-α * τ)) ≤
        (StripBdry.cL * Real.exp α + cDr + 8 * I0 + 1) * (A + B) * Real.exp (-α * τ) := by
      have : 0 ≤ (cDr + 8 * I0 + 1) * (A + B) * Real.exp (-α * τ) := by positivity
      nlinarith [mul_nonneg hB0 (mul_nonneg hcL (Real.exp_pos α).le),
        mul_nonneg (mul_nonneg hB0 hcL) (mul_nonneg (Real.exp_pos α).le hEpos)]
    linarith
  · push Not at hτ1
    rw [bdryF_eq_shift]
    set M : ℝ → ℝ := fun s =>
      A * Real.exp (-α * τ) * majDRate α s + 8 * B * Real.exp (-α * τ) * Real.exp (-(π - α) * |s|)
      with hM
    have hMint : Integrable M :=
      ((integrable_majDRate hαπ).const_mul _).add
        ((integrable_exp_neg_abs' (sub_pos.mpr hαπ)).const_mul _)
    have hpt : ∀ s : ℝ, |(g (τ + s) - g τ) / Real.sinh (π * s)| ≤ M s := by
      intro s
      rw [abs_div]
      by_cases hs : |s| ≤ τ
      · have hdiff : |g (τ + s) - g τ| ≤ (A * Real.exp (-α * τ) * Real.exp (α * |s|)) * |s| := by
          have hd' : ∀ x : ℝ, HasDerivAt (fun x : ℝ => g (τ + x)) (g' (τ + x)) x := fun x =>
            ((hd (τ + x)).comp x ((hasDerivAt_id x).const_add τ)).congr_deriv (by simp)
          have := abs_sub_le_of_deriv hd' (r := |s|)
            (K := A * Real.exp (-α * τ) * Real.exp (α * |s|)) (x := s) (fun y hy => by
              have hy' : |y| ≤ |s| := abs_le.mpr ⟨hy.1, hy.2⟩
              refine (hg' (τ + y)).trans ?_
              have hτy : τ - |s| ≤ |τ + y| := by
                have h1 : τ - |y| ≤ τ + y := by linarith [neg_abs_le y]
                have h2 : τ + y ≤ |τ + y| := le_abs_self _
                linarith
              calc A * Real.exp (-α * |τ + y|) ≤ A * Real.exp (-α * (τ - |s|)) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA0
                _ = A * Real.exp (-α * τ) * Real.exp (α * |s|) := by
                    rw [mul_assoc, ← Real.exp_add]; ring_nf) le_rfl
          simpa using this
        by_cases h0 : s = 0
        · subst h0; simp; unfold M; have := majDRate_nonneg α 0; positivity
        have hpos : 0 < |Real.sinh (π * s)| := by
          rw [abs_sinh_pi]; exact Real.sinh_pos_iff.mpr (by have := abs_pos.mpr h0; positivity)
        calc |g (τ + s) - g τ| / |Real.sinh (π * s)|
            ≤ ((A * Real.exp (-α * τ) * Real.exp (α * |s|)) * |s|) / |Real.sinh (π * s)| :=
              div_le_div_of_nonneg_right hdiff hpos.le
          _ = A * Real.exp (-α * τ) * (|s| * Real.exp (α * |s|) / |Real.sinh (π * s)|) := by ring
          _ ≤ A * Real.exp (-α * τ) * majDRate α s :=
              mul_le_mul_of_nonneg_left (phi_le_majDRate hα0 s) (by positivity)
          _ ≤ M s := by
              unfold M; have : 0 ≤ 8 * B * Real.exp (-α * τ) * Real.exp (-(π - α) * |s|) := by positivity
              linarith
      · have hs' : τ < |s| := not_le.mp hs
        have hs1 : 1 ≤ |s| := hτ1.trans hs'.le
        have hfar := abs_inv_sinh_le_far hs1
        have hnum : |g (τ + s) - g τ| ≤ 2 * B := by
          calc _ ≤ |g (τ + s)| + |g τ| := abs_sub _ _
            _ ≤ B + B := add_le_add (hg _) (hg _)
            _ = 2 * B := by ring
        have hexp : Real.exp (-π * |s|) ≤ Real.exp (-α * τ) * Real.exp (-(π - α) * |s|) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc |g (τ + s) - g τ| / |Real.sinh (π * s)| = |g (τ + s) - g τ| * (1 / |Real.sinh (π * s)|) := by ring
          _ ≤ (2 * B) * (4 * Real.exp (-π * |s|)) := mul_le_mul hnum hfar (by positivity) (by positivity)
          _ ≤ (2 * B) * (4 * (Real.exp (-α * τ) * Real.exp (-(π - α) * |s|))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 8 * B * Real.exp (-α * τ) * Real.exp (-(π - α) * |s|) := by ring
          _ ≤ M s := by
              unfold M; have := majDRate_nonneg α s; linarith [mul_nonneg (mul_nonneg hA0 hEpos) this]
    have h := norm_integral_le_of_norm_le hMint (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]; exact hpt s) (f := fun s : ℝ => (g (τ + s) - g τ) / Real.sinh (π * s))
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hI : ∫ s, M s = A * Real.exp (-α * τ) * cDr + 8 * B * Real.exp (-α * τ) * I0 := by
      unfold M
      rw [integral_add ((integrable_majDRate hαπ).const_mul _)
        ((integrable_exp_neg_abs' (sub_pos.mpr hαπ)).const_mul _),
        integral_const_mul, integral_const_mul, ← hcDr, ← hI0def]
    rw [hI]
    set E := Real.exp (-α * τ) with hE
    have key : (StripBdry.cL * Real.exp α + cDr + 8 * I0 + 1) * (A + B) * E -
        (A * E * cDr + 8 * B * E * I0) =
        E * ((StripBdry.cL * Real.exp α + 1) * (A + B) + cDr * B + 8 * I0 * A) := by ring
    have : 0 ≤ E * ((StripBdry.cL * Real.exp α + 1) * (A + B) + cDr * B + 8 * I0 * A) := by positivity
    linarith

/-! ### 2. Linearity of `hbarA` on `closedStrip` and `Amp` closure helpers -/

private lemma amp_add' {a b : ℝ → ℝ} (ha : Amp a) (hb : Amp b) :
    Amp (fun t => a t + b t) := by
  refine ⟨ha.cont.add hb.cont, fun t => by simp [ha.even t, hb.even t], ?_, fun y₀ => ?_⟩
  · obtain ⟨Ca, hCa⟩ := ha.bdd
    obtain ⟨Cb, hCb⟩ := hb.bdd
    refine ⟨max Ca 0 + max Cb 0, fun t => ?_⟩
    calc |a t + b t| ≤ |a t| + |b t| := abs_add_le _ _
      _ ≤ Ca * Real.exp |t| + Cb * Real.exp |t| := add_le_add (hCa t) (hCb t)
      _ ≤ (max Ca 0 + max Cb 0) * Real.exp |t| := by
          have := (Real.exp_pos |t|).le
          nlinarith [le_max_left Ca 0, le_max_left Cb 0]
  · obtain ⟨Ra, hRa, va, hva, hva_eq⟩ := ha.loc y₀
    obtain ⟨Rb, hRb, vb, hvb, hvb_eq⟩ := hb.loc y₀
    refine ⟨min Ra Rb, lt_min hRa hRb, fun ζ => va ζ + vb ζ, ?_, fun t ht => ?_⟩
    · exact (hva.mono (Metric.ball_subset_ball (min_le_left _ _))).add
        (hvb.mono (Metric.ball_subset_ball (min_le_right _ _)))
    · dsimp only
      rw [hva_eq t (lt_of_lt_of_le ht (min_le_left _ _)),
        hvb_eq t (lt_of_lt_of_le ht (min_le_right _ _))]
      push_cast; rfl

private lemma amp_smul' (c : ℝ) {a : ℝ → ℝ} (ha : Amp a) :
    Amp (fun t => c * a t) := by
  refine ⟨continuous_const.mul ha.cont, fun t => by simp [ha.even t], ?_, fun y₀ => ?_⟩
  · obtain ⟨C, hC⟩ := ha.bdd
    refine ⟨|c| * max C 0, fun t => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hC t).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.exp_pos _).le)) (abs_nonneg c)
  · obtain ⟨R, hR, v, hv, hv_eq⟩ := ha.loc y₀
    refine ⟨R, hR, fun ζ => (c : ℂ) * v ζ, ?_, fun t ht => ?_⟩
    · exact (differentiableOn_const _).mul hv
    · dsimp only; rw [hv_eq t ht]; push_cast; rfl

private lemma amp_zero' : Amp (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨continuous_const, fun _ => rfl, ⟨0, fun t => by simp⟩,
    fun y₀ => ⟨1, one_pos, fun _ => 0, differentiableOn_const 0, fun _ _ => by simp⟩⟩

private lemma hbarA_zero' {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    hbarA (fun _ : ℝ => (0 : ℝ)) ζ = 0 := by
  have := neBot_nhdsWithin_strip hζ
  have h1 := hbarA_tendsto amp_zero' hζ
  have heq : (fun w => genH (fun _ : ℝ => (0 : ℝ)) w) =ᶠ[𝓝[strip] ζ] fun _ => (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with w _
    unfold genH; simp
  exact tendsto_nhds_unique (h1.congr' heq) tendsto_const_nhds

private lemma hbarA_add' {a b : ℝ → ℝ} (ha : Amp a) (hb : Amp b)
    {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    hbarA (fun t => a t + b t) ζ = hbarA a ζ + hbarA b ζ := by
  have := neBot_nhdsWithin_strip hζ
  have h1 := hbarA_tendsto (amp_add' ha hb) hζ
  have h2 := (hbarA_tendsto ha hζ).add (hbarA_tendsto hb hζ)
  have heq : (fun w => genH (fun t => a t + b t) w) =ᶠ[𝓝[strip] ζ] fun w => genH a w + genH b w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    unfold genH
    rw [← integral_add (integrable_genH_integrand ha hw) (integrable_genH_integrand hb hw)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    push_cast; ring
  exact tendsto_nhds_unique (h1.congr' heq) h2

private lemma hbarA_smul' (c : ℝ) {a : ℝ → ℝ} (ha : Amp a)
    {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    hbarA (fun t => c * a t) ζ = (c : ℂ) * hbarA a ζ := by
  have := neBot_nhdsWithin_strip hζ
  have h1 := hbarA_tendsto (amp_smul' c ha) hζ
  have h2 := (hbarA_tendsto ha hζ).const_mul (c : ℂ)
  have heq : (fun w => genH (fun t => c * a t) w) =ᶠ[𝓝[strip] ζ] fun w => (c : ℂ) * genH a w := by
    filter_upwards [self_mem_nhdsWithin] with w _
    unfold genH
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    push_cast; ring
  exact tendsto_nhds_unique (h1.congr' heq) h2

private lemma amp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Amp (f i)) : Amp (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using amp_zero'
  | insert a s ha ih =>
      have h1 : Amp (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Amp (fun t => ∑ i ∈ s, f i t) := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
        ext t; exact Finset.sum_insert ha
      rw [heq]
      exact amp_add' h1 h2

private lemma hbarA_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Amp (f i)) {ζ : ℂ} (hζ : ζ ∈ closedStrip) :
    hbarA (fun t => ∑ i ∈ s, f i t) ζ = ∑ i ∈ s, hbarA (f i) ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hbarA_zero' hζ
  | insert a s ha ih =>
      have h1 : Amp (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Amp (fun t => ∑ i ∈ s, f i t) :=
        amp_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
        ext t; exact Finset.sum_insert ha
      rw [heq, hbarA_add' h1 h2 hζ, Finset.sum_insert ha,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### 3. Continuous odd slit phase `thetaOutTWA` and polar bridge for `GoutWA` -/

/-- Continuous odd slit phase of `GoutWA w A` in the strip variable `τ` (`y = tanh(π τ / 4)`). -/
noncomputable def thetaOutTWA (w : ℕ) (A : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (hbarA (aWA w A) ((τ : ℂ) * Complex.I)).im - (5 / 2) * Real.arctan (Real.tanh (π * τ / 4)) +
    ((2 * ((w - 1 : ℕ) : ℝ) + 1) / 4) * Real.arctan (2 * vT τ)

lemma thetaOutTWA_zero (w : ℕ) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    thetaOutTWA w A 0 = 0 := by
  have h := hbarA_conj (amp_aWA w hA) (ζ := (0 : ℂ)) ⟨by simp, by simp⟩
  rw [map_zero] at h
  have him : (hbarA (aWA w A) 0).im = 0 := by
    have := congrArg Complex.im h; simp at this; linarith
  unfold thetaOutTWA
  simp only [Complex.ofReal_zero, zero_mul]
  rw [him, vT_zero]; simp

lemma thetaOutTWA_neg (w : ℕ) {A : ℝ → ℝ} (hA : JetAmplitude A) (τ : ℝ) :
    thetaOutTWA w A (-τ) = -thetaOutTWA w A τ := by
  unfold thetaOutTWA
  have h := hbarA_conj (amp_aWA w hA) (ζ := (τ : ℂ) * Complex.I) ⟨by simp, by simp⟩
  have hz : starRingEnd ℂ ((τ : ℂ) * Complex.I) = ((-τ : ℝ) : ℂ) * Complex.I := by simp
  rw [hz] at h
  have him : (hbarA (aWA w A) (((-τ : ℝ) : ℂ) * Complex.I)).im =
      -(hbarA (aWA w A) ((τ : ℂ) * Complex.I)).im := by
    rw [h]; simp
  rw [him, vT_odd, show π * -τ / 4 = -(π * τ / 4) by ring, Real.tanh_neg]
  simp only [mul_neg, Real.arctan_neg]
  ring

/-- Polar representation `GoutWA w A (i y) = WslitWA w A y * exp (i θ_out^{(w,A)}(y))` on
`y ∈ (0, 1)` (`ctu:jets`, `OuterBridge.gout_polar` at general `(w, A)`). -/
theorem goutWA_polar (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    GoutWA w A (Complex.I * (y : ℂ)) =
      (WslitWA w A y : ℂ) * Complex.exp (Complex.I * (thetaOutTWA w A (slitTau y) : ℂ)) := by
  obtain ⟨hy0, hy1⟩ := hy
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
  set τ : ℝ := slitTau y with hτ
  have hτ0 : 0 ≤ τ := slitTau_nonneg hy0.le
  have htanh : Real.tanh (π * τ / 4) = y := tanh_slitTau hy'
  have hv : vT τ = vOf y := by rw [← htanh, vOf_tanh hτ0]
  have hsI : sInv (Complex.I * (y : ℂ)) = (τ : ℂ) * Complex.I := sInv_slit hy'
  set N : ℂ := hbarA (aWA w A) ((τ : ℂ) * Complex.I) with hN
  set p : ℝ := (2 * ((w - 1 : ℕ) : ℝ) + 1) / 4 with hpdef
  have hth : thetaOutTWA w A τ = N.im - (5 / 2) * Real.arctan y + p * Real.arctan (2 * vOf y) := by
    unfold thetaOutTWA
    rw [htanh, hv]
  have hpi := Real.pi_pos
  have h1y : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hs1 : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr h1y
  have hB : (1 : ℂ) - Complex.I * (y : ℂ) =
      ((√(1 + y ^ 2) : ℝ) : ℂ) * Complex.exp (((-Real.arctan y : ℝ) : ℂ) * Complex.I) := by
    have := polar_re_pos (a := 1) one_pos (-y)
    rw [div_one, Real.arctan_neg] at this
    simp only [sq] at this ⊢
    rw [show (1 : ℂ) - Complex.I * (y : ℂ) = ((1 : ℝ) : ℂ) + (((-y : ℝ)) : ℂ) * Complex.I by
      push_cast; ring]
    convert this using 3; ring_nf
  have hC : (1 : ℂ) + Complex.I * (y : ℂ) =
      ((√(1 + y ^ 2) : ℝ) : ℂ) * Complex.exp (((Real.arctan y : ℝ) : ℂ) * Complex.I) := by
    have := polar_re_pos (a := 1) one_pos y
    rw [div_one] at this
    rw [show (1 : ℂ) + Complex.I * (y : ℂ) = ((1 : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    convert this using 3; simp [sq]
  set A0 : ℝ := Real.arsinh (√(uSlit y - 1)) with hA0
  set B0 : ℝ := Real.arsinh (√(uSlit y)) with hB0
  have hBpos : 0 < B0 := by
    have := uSlit_gt_one hy0 hy1
    exact Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (by linarith))
  have hvA : vOf y = A0 / π := rfl
  have hsl : slitVal y = ((√((π / 2) ^ 2 + (-A0) ^ 2) / B0 : ℝ) : ℂ) *
      Complex.exp (((-Real.arctan (2 * vOf y) : ℝ) : ℂ) * Complex.I) := by
    have h := polar_re_pos (a := π / 2) (by positivity) (-A0)
    have hat : Real.arctan (-A0 / (π / 2)) = -Real.arctan (2 * vOf y) := by
      rw [← Real.arctan_neg]; congr 1; rw [hvA]; field_simp
    rw [hat] at h
    unfold slitVal
    rw [← hA0, ← hB0]
    have hnum : ((π : ℂ) / 2 - Complex.I * (A0 : ℂ)) =
        (((π / 2 : ℝ) : ℂ) + ((-A0 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hnum, h]
    push_cast; field_simp
  set ρ : ℝ := √((π / 2) ^ 2 + (-A0) ^ 2) / B0 with hρ
  have hρpos : 0 < ρ := div_pos (Real.sqrt_pos.mpr (by positivity)) hBpos
  have harc : |Real.arctan (2 * vOf y)| < π / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have harc' : |Real.arctan y| < π / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hacy := abs_lt.mp harc'
  have hacv := abs_lt.mp harc
  have e1 : ((1 : ℂ) - Complex.I * (y : ℂ)) ^ (1 / 2 : ℂ) =
      (((√(1 + y ^ 2)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp ((((-Real.arctan y) * (1 / 2) : ℝ) : ℂ) * Complex.I) := by
    have := cpow_polar hs1 (φ := -Real.arctan y) (by linarith) (by linarith) (1 / 2)
    rw [hB]; simpa using this
  have e3 : (qBd (Complex.I * (y : ℂ))) ^ (-((p : ℝ) : ℂ)) =
      ((ρ ^ (-p) : ℝ) : ℂ) *
        Complex.exp ((((-Real.arctan (2 * vOf y)) * (-p) : ℝ) : ℂ) * Complex.I) := by
    have := cpow_polar hρpos (φ := -Real.arctan (2 * vOf y)) (by linarith) (by linarith) (-p)
    rw [qBd_slit hy', hsl]
    simpa [Complex.ofReal_neg] using this
  have e2 : ((1 : ℂ) + Complex.I * (y : ℂ)) ^ 2 =
      (((√(1 + y ^ 2)) ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.arctan y : ℝ) : ℂ) * Complex.I) := by
    rw [hC, mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  have hexpN : Complex.exp N = ((Real.exp N.re : ℝ) : ℂ) * Complex.exp ((N.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im N, Complex.exp_add]
    rw [Complex.ofReal_exp]
  set P : ℝ := Real.exp N.re * (√(1 + y ^ 2)) ^ (1 / 2 : ℝ) / (√(1 + y ^ 2)) ^ 2 * ρ ^ (-p) with hP
  have hG : GoutWA w A (Complex.I * (y : ℂ)) =
      (P : ℂ) * Complex.exp (Complex.I * (thetaOutTWA w A τ : ℂ)) := by
    unfold GoutWA
    rw [hsI, ← hN, ← hpdef, e1, e2, e3, hexpN]
    have hexpθ : Complex.exp (Complex.I * (thetaOutTWA w A τ : ℂ)) =
        Complex.exp ((N.im : ℂ) * Complex.I) *
          Complex.exp ((((-Real.arctan y) * (1 / 2) : ℝ) : ℂ) * Complex.I) /
          Complex.exp (((2 * Real.arctan y : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((-Real.arctan (2 * vOf y)) * (-p) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add]
      congr 1; rw [hth]; push_cast; ring
    have hnz : (((√(1 + y ^ 2)) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos hs1 2).ne'
    rw [hexpθ, hP]; push_cast; field_simp
  rw [hG]
  have hnorm : ‖GoutWA w A (Complex.I * (y : ℂ))‖ = WslitWA w A y := goutWA_modulus w hw hA hy'
  have hPnn : 0 ≤ P := by rw [hP]; have := Real.exp_pos N.re; positivity
  have : P = WslitWA w A y := by
    rw [← hnorm, hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hPnn]
    have : ‖Complex.exp (Complex.I * (thetaOutTWA w A τ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
  rw [this]

/-! ### 4. Single-shift descendant factor `logLamMu μ` and its four derivatives -/

private noncomputable def EtMu (μ t : ℝ) : ℝ := Real.exp (-(4 * π * μ * xT t))
private noncomputable def WtMu (μ t : ℝ) : ℝ := EtMu μ t / (1 - EtMu μ t)
private noncomputable def EstarMu (μ : ℝ) : ℝ := Real.exp (-(4 * π * μ * xiStar))

/-- Single-shift relative log-amplitude `log((1 - e^{-4πμ x_T(t)})/(1 - e^{-4πμ ξ_*}))`. -/
noncomputable def logLamMu (μ t : ℝ) : ℝ :=
  aRel (fun x => 1 - Real.exp (-4 * π * μ * x)) t

private lemma EtMu_pos (μ t : ℝ) : 0 < EtMu μ t := Real.exp_pos _

private lemma EstarMu_lt_one {μ : ℝ} (hμ : 0 < μ) : EstarMu μ < 1 := by
  unfold EstarMu; rw [← Real.exp_zero]; apply Real.exp_lt_exp.mpr
  have := xiStar_pos; have := Real.pi_pos; nlinarith [mul_pos hμ Real.pi_pos]

private lemma EtMu_le_EstarMu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : EtMu μ t ≤ EstarMu μ := by
  unfold EtMu EstarMu; apply Real.exp_le_exp.mpr
  have := xiStar_le_xT t; have := Real.pi_pos; nlinarith [mul_pos hμ Real.pi_pos]

private lemma EtMu_lt_one {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : EtMu μ t < 1 :=
  (EtMu_le_EstarMu hμ t).trans_lt (EstarMu_lt_one hμ)

private lemma EtMu_le_exp {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    EtMu μ t ≤ Real.exp (-(2 * π * μ * |t|)) := by
  unfold EtMu; apply Real.exp_le_exp.mpr
  have := xT_ge_half_abs t; have := Real.pi_pos; nlinarith [mul_pos hμ Real.pi_pos]

private lemma WtMu_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : 0 < WtMu μ t :=
  div_pos (EtMu_pos μ t) (by linarith [EtMu_lt_one hμ t])

private lemma WtMu_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    WtMu μ t ≤ (1 / (1 - EstarMu μ)) * Real.exp (-(2 * π * μ * |t|)) := by
  unfold WtMu
  have h1 : 0 < 1 - EstarMu μ := by linarith [EstarMu_lt_one hμ]
  have h2 : 1 - EstarMu μ ≤ 1 - EtMu μ t := by linarith [EtMu_le_EstarMu hμ t]
  calc EtMu μ t / (1 - EtMu μ t) ≤ EtMu μ t / (1 - EstarMu μ) :=
        div_le_div_of_nonneg_left (EtMu_pos μ t).le h1 h2
    _ ≤ Real.exp (-(2 * π * μ * |t|)) / (1 - EstarMu μ) :=
        div_le_div_of_nonneg_right (EtMu_le_exp hμ t) h1.le
    _ = (1 / (1 - EstarMu μ)) * Real.exp (-(2 * π * μ * |t|)) := by ring

private lemma WtMu_le_W0 {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    WtMu μ t ≤ 1 / (1 - EstarMu μ) := by
  have h1 : 0 < 1 - EstarMu μ := by linarith [EstarMu_lt_one hμ]
  have h2 : Real.exp (-(2 * π * μ * |t|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t, mul_pos Real.pi_pos hμ])
  calc WtMu μ t ≤ (1 / (1 - EstarMu μ)) * Real.exp (-(2 * π * μ * |t|)) := WtMu_le hμ t
    _ ≤ (1 / (1 - EstarMu μ)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 / (1 - EstarMu μ) := mul_one _

private lemma hasDerivAt_EtMu (μ t : ℝ) :
    HasDerivAt (EtMu μ) (-(2 * π * μ) * Tt t * EtMu μ t) t := by
  have h1 := ((hasDerivAt_xT t).const_mul (4 * π * μ)).neg
  have h2 := h1.exp
  unfold EtMu
  refine h2.congr_deriv ?_
  rw [xD_eq_half_tanh]; simp only [Pi.neg_apply]; ring

private noncomputable def WpMu (μ t : ℝ) : ℝ := -(2 * π * μ) * Tt t * WtMu μ t * (1 + WtMu μ t)

private lemma hasDerivAt_WtMu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (WtMu μ) (WpMu μ t) t := by
  have hE := hasDerivAt_EtMu μ t
  have h1 : 1 - EtMu μ t ≠ 0 := by linarith [EtMu_lt_one hμ t]
  have h := hE.div (hE.const_sub 1) h1
  unfold WpMu
  unfold WtMu
  refine h.congr_deriv ?_
  field_simp; ring

private noncomputable def WppMu (μ t : ℝ) : ℝ :=
  -(2 * π * μ) * (Tp t * WtMu μ t * (1 + WtMu μ t) +
    Tt t * WpMu μ t * (1 + WtMu μ t) + Tt t * WtMu μ t * WpMu μ t)

private lemma hasDerivAt_WpMu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (WpMu μ) (WppMu μ t) t := by
  have hT := hasDerivAt_Tt t
  have hW := hasDerivAt_WtMu hμ t
  have h := ((hT.const_mul (-(2 * π * μ))).mul hW).mul (hW.const_add 1)
  unfold WpMu WppMu
  refine h.congr_deriv ?_
  have hTp : π * (1 - Tt t ^ 2) * vD t = Tp t := rfl
  simp only [Pi.mul_apply]
  rw [hTp]; ring

private noncomputable def WpppMu (μ t : ℝ) : ℝ :=
  -(2 * π * μ) * ((Tpp t * WtMu μ t * (1 + WtMu μ t) + Tp t * WpMu μ t * (1 + WtMu μ t) +
      Tp t * WtMu μ t * WpMu μ t) +
    (Tp t * WpMu μ t * (1 + WtMu μ t) + Tt t * WppMu μ t * (1 + WtMu μ t) +
      Tt t * WpMu μ t * WpMu μ t) +
    (Tp t * WtMu μ t * WpMu μ t + Tt t * WpMu μ t * WpMu μ t +
      Tt t * WtMu μ t * WppMu μ t))

private lemma hasDerivAt_WppMu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (WppMu μ) (WpppMu μ t) t := by
  have hT := hasDerivAt_Tt t
  have hTp := hasDerivAt_Tp t
  have hW := hasDerivAt_WtMu hμ t
  have hWp := hasDerivAt_WpMu hμ t
  have hA := (hTp.mul hW).mul (hW.const_add 1)
  have hB := (hT.mul hWp).mul (hW.const_add 1)
  have hC := (hT.mul hW).mul hWp
  have h := ((hA.add hB).add hC).const_mul (-(2 * π * μ))
  unfold WppMu WpppMu
  refine h.congr_deriv ?_
  have hTpdef : π * (1 - Tt t ^ 2) * vD t = Tp t := rfl
  simp only [Pi.mul_apply]
  rw [hTpdef]; ring

private noncomputable def m1Mu (μ t : ℝ) : ℝ := 2 * π * μ * (Tt t * WtMu μ t)
private noncomputable def m2Mu (μ t : ℝ) : ℝ := 2 * π * μ * (Tp t * WtMu μ t + Tt t * WpMu μ t)
private noncomputable def m3Mu (μ t : ℝ) : ℝ :=
  2 * π * μ * (Tpp t * WtMu μ t + Tp t * WpMu μ t + (Tp t * WpMu μ t + Tt t * WppMu μ t))
private noncomputable def m4Mu (μ t : ℝ) : ℝ :=
  2 * π * μ * (Tppp t * WtMu μ t + 3 * (Tpp t * WpMu μ t) +
    3 * (Tp t * WppMu μ t) + Tt t * WpppMu μ t)

private lemma hasDerivAt_logLamMu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (logLamMu μ) (m1Mu μ t) t := by
  have h1 : 0 < 1 - EtMu μ t := by linarith [EtMu_lt_one hμ t]
  have h2 : 0 < 1 - EstarMu μ := by linarith [EstarMu_lt_one hμ]
  have hE := hasDerivAt_EtMu μ t
  have hd : HasDerivAt (fun s => (1 - EtMu μ s) / (1 - EstarMu μ))
      (-(-(2 * π * μ) * Tt t * EtMu μ t) / (1 - EstarMu μ)) t :=
    (hE.const_sub 1).div_const _
  have hlog := hd.log (div_pos h1 h2).ne'
  have heq : logLamMu μ = fun s => Real.log ((1 - EtMu μ s) / (1 - EstarMu μ)) := by
    ext s; unfold logLamMu aRel EtMu EstarMu; dsimp only
    rw [show -4 * π * μ * xT s = -(4 * π * μ * xT s) by ring,
      show -4 * π * μ * xiStar = -(4 * π * μ * xiStar) by ring]
  rw [heq]
  refine hlog.congr_deriv ?_
  unfold m1Mu WtMu
  have h1ne : 1 - EtMu μ t ≠ 0 := h1.ne'
  have h2ne : 1 - EstarMu μ ≠ 0 := h2.ne'
  field_simp

private lemma hasDerivAt_m1Mu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (m1Mu μ) (m2Mu μ t) t := by
  have h := ((hasDerivAt_Tt t).mul (hasDerivAt_WtMu hμ t)).const_mul (2 * π * μ)
  unfold m1Mu m2Mu
  refine h.congr_deriv ?_
  have hTp : π * (1 - Tt t ^ 2) * vD t = Tp t := rfl
  rw [hTp]

private lemma hasDerivAt_m2Mu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (m2Mu μ) (m3Mu μ t) t := by
  have h := (((hasDerivAt_Tp t).mul (hasDerivAt_WtMu hμ t)).add
    ((hasDerivAt_Tt t).mul (hasDerivAt_WpMu hμ t))).const_mul (2 * π * μ)
  unfold m2Mu m3Mu
  refine h.congr_deriv ?_
  have hTp : π * (1 - Tt t ^ 2) * vD t = Tp t := rfl
  rw [hTp]

private lemma hasDerivAt_m3Mu {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (m3Mu μ) (m4Mu μ t) t := by
  have hT := hasDerivAt_Tt t
  have hTp := hasDerivAt_Tp t
  have hTpp := hasDerivAt_Tpp t
  have hW := hasDerivAt_WtMu hμ t
  have hWp := hasDerivAt_WpMu hμ t
  have hWpp := hasDerivAt_WppMu hμ t
  have h := (((hTpp.mul hW).add (hTp.mul hWp)).add
    ((hTp.mul hWp).add (hT.mul hWpp))).const_mul (2 * π * μ)
  unfold m3Mu m4Mu
  refine h.congr_deriv ?_
  have hTpdef : π * (1 - Tt t ^ 2) * vD t = Tp t := rfl
  rw [hTpdef]; ring

private lemma logLamMu_deriv_bounds {μ : ℝ} (hμ : 0 < μ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      |m1Mu μ t| ≤ A * Real.exp (-(2 * π * μ * |t|)) ∧
      |m2Mu μ t| ≤ A * Real.exp (-(2 * π * μ * |t|)) ∧
      |m3Mu μ t| ≤ A * Real.exp (-(2 * π * μ * |t|)) ∧
      |m4Mu μ t| ≤ A * Real.exp (-(2 * π * μ * |t|)) := by
  have hpi := Real.pi_pos
  have h1e : 0 < 1 - EstarMu μ := by linarith [EstarMu_lt_one hμ]
  set W0 : ℝ := 1 / (1 - EstarMu μ) with hW0
  have hW0_pos : 0 < W0 := by positivity
  set Bw : ℝ := 1 + W0 with hBw
  have hBw_pos : 0 < Bw := by positivity
  set K1 : ℝ := 2 * π * μ * Bw with hK1
  have hK1_pos : 0 < K1 := by positivity
  set K2 : ℝ := 2 * π * μ * (π * Bw + K1 * Bw + K1 * W0) with hK2
  have hK2_pos : 0 < K2 := by positivity
  set K3 : ℝ := 2 * π * μ * (3 * π ^ 2 * Bw + π * K1 * Bw + π * K1 * W0 +
    π * K1 * Bw + K2 * Bw + K1 ^ 2 * W0 + π * K1 * W0 + K1 ^ 2 * W0 + K2 * W0) with hK3
  have hK3_pos : 0 < K3 := by positivity
  have hWp : ∀ t, |WpMu μ t| ≤ K1 * WtMu μ t := fun t => by
    have hw := WtMu_pos hμ t
    have hB : |1 + WtMu μ t| ≤ Bw := by
      rw [abs_of_pos (by linarith)]; linarith [WtMu_le_W0 hμ t]
    unfold WpMu
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * μ),
      abs_of_pos hw]
    have h1 : |Tt t| * WtMu μ t ≤ 1 * WtMu μ t := mul_le_mul_of_nonneg_right (abs_Tt_le t) hw.le
    have h2 : |Tt t| * WtMu μ t * |1 + WtMu μ t| ≤ WtMu μ t * Bw := by
      have := mul_le_mul h1 hB (abs_nonneg _) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * π * μ)
    linarith [show 2 * π * μ * (WtMu μ t * Bw) = K1 * WtMu μ t by rw [hK1]; ring]
  have hWpp : ∀ t, |WppMu μ t| ≤ K2 * WtMu μ t := fun t => by
    have hw := WtMu_pos hμ t
    have hWabs : |WtMu μ t| ≤ WtMu μ t := (abs_of_pos hw).le
    have hB : |1 + WtMu μ t| ≤ Bw := by
      rw [abs_of_pos (by linarith)]; linarith [WtMu_le_W0 hμ t]
    have hW2 : WtMu μ t * WtMu μ t ≤ W0 * WtMu μ t :=
      mul_le_mul_of_nonneg_right (WtMu_le_W0 hμ t) hw.le
    have t1 := prod_le3 (abs_Tp_le t) hWabs hB
    have t2 := prod_le3 (abs_Tt_le t) (hWp t) hB
    have t3 := prod_le3 (abs_Tt_le t) hWabs (hWp t)
    have m3 : K1 * (WtMu μ t * WtMu μ t) ≤ K1 * (W0 * WtMu μ t) :=
      mul_le_mul_of_nonneg_left hW2 hK1_pos.le
    have hsum := abs_add_three (Tp t * WtMu μ t * (1 + WtMu μ t))
      (Tt t * WpMu μ t * (1 + WtMu μ t)) (Tt t * WtMu μ t * WpMu μ t)
    unfold WppMu
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * μ)]
    have hfin : |Tp t * WtMu μ t * (1 + WtMu μ t) + Tt t * WpMu μ t * (1 + WtMu μ t) +
        Tt t * WtMu μ t * WpMu μ t| ≤ (π * Bw + K1 * Bw + K1 * W0) * WtMu μ t := by
      nlinarith only [hsum, t1, t2, t3, m3]
    exact (mul_le_mul_of_nonneg_left hfin (by positivity)).trans (le_of_eq (by rw [hK2]; ring))
  have hWppp : ∀ t, |WpppMu μ t| ≤ K3 * WtMu μ t := fun t => by
    have hw := WtMu_pos hμ t
    have hWabs : |WtMu μ t| ≤ WtMu μ t := (abs_of_pos hw).le
    have hB : |1 + WtMu μ t| ≤ Bw := by
      rw [abs_of_pos (by linarith)]; linarith [WtMu_le_W0 hμ t]
    have hW2 : WtMu μ t * WtMu μ t ≤ W0 * WtMu μ t :=
      mul_le_mul_of_nonneg_right (WtMu_le_W0 hμ t) hw.le
    have t1 := prod_le3 (abs_Tpp_le t) hWabs hB
    have t2 := prod_le3 (abs_Tp_le t) (hWp t) hB
    have t3 := prod_le3 (abs_Tp_le t) hWabs (hWp t)
    have t4 := prod_le3 (abs_Tt_le t) (hWpp t) hB
    have t5 := prod_le3 (abs_Tt_le t) (hWp t) (hWp t)
    have t6 := prod_le3 (abs_Tt_le t) hWabs (hWpp t)
    have m3' : π * K1 * (WtMu μ t * WtMu μ t) ≤ π * K1 * (W0 * WtMu μ t) :=
      mul_le_mul_of_nonneg_left hW2 (by positivity)
    have m5 : K1 ^ 2 * (WtMu μ t * WtMu μ t) ≤ K1 ^ 2 * (W0 * WtMu μ t) :=
      mul_le_mul_of_nonneg_left hW2 (by positivity)
    have m6 : K2 * (WtMu μ t * WtMu μ t) ≤ K2 * (W0 * WtMu μ t) :=
      mul_le_mul_of_nonneg_left hW2 hK2_pos.le
    have hsum := abs_add_three
      (Tpp t * WtMu μ t * (1 + WtMu μ t) + Tp t * WpMu μ t * (1 + WtMu μ t) + Tp t * WtMu μ t * WpMu μ t)
      (Tp t * WpMu μ t * (1 + WtMu μ t) + Tt t * WppMu μ t * (1 + WtMu μ t) + Tt t * WpMu μ t * WpMu μ t)
      (Tp t * WtMu μ t * WpMu μ t + Tt t * WpMu μ t * WpMu μ t + Tt t * WtMu μ t * WppMu μ t)
    have g1 := abs_add_three (Tpp t * WtMu μ t * (1 + WtMu μ t))
      (Tp t * WpMu μ t * (1 + WtMu μ t)) (Tp t * WtMu μ t * WpMu μ t)
    have g2 := abs_add_three (Tp t * WpMu μ t * (1 + WtMu μ t))
      (Tt t * WppMu μ t * (1 + WtMu μ t)) (Tt t * WpMu μ t * WpMu μ t)
    have g3 := abs_add_three (Tp t * WtMu μ t * WpMu μ t)
      (Tt t * WpMu μ t * WpMu μ t) (Tt t * WtMu μ t * WppMu μ t)
    unfold WpppMu
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * μ)]
    have hfin : |(Tpp t * WtMu μ t * (1 + WtMu μ t) + Tp t * WpMu μ t * (1 + WtMu μ t) +
          Tp t * WtMu μ t * WpMu μ t) +
        (Tp t * WpMu μ t * (1 + WtMu μ t) + Tt t * WppMu μ t * (1 + WtMu μ t) +
          Tt t * WpMu μ t * WpMu μ t) +
        (Tp t * WtMu μ t * WpMu μ t + Tt t * WpMu μ t * WpMu μ t +
          Tt t * WtMu μ t * WppMu μ t)| ≤
        (3 * π ^ 2 * Bw + π * K1 * Bw + π * K1 * W0 + π * K1 * Bw + K2 * Bw +
          K1 ^ 2 * W0 + π * K1 * W0 + K1 ^ 2 * W0 + K2 * W0) * WtMu μ t := by
      nlinarith only [hsum, g1, g2, g3, t1, t2, t3, t4, t5, t6, m3', m5, m6]
    exact (mul_le_mul_of_nonneg_left hfin (by positivity)).trans (le_of_eq (by rw [hK3]; ring))
  set M1 : ℝ := 2 * π * μ with hM1
  set M2 : ℝ := 2 * π * μ * (π + K1) with hM2
  set M3 : ℝ := 2 * π * μ * (3 * π ^ 2 + 2 * (π * K1) + K2) with hM3
  set M4 : ℝ := 2 * π * μ * (13 * π ^ 3 + 3 * (3 * π ^ 2 * K1) + 3 * (π * K2) + K3) with hM4
  refine ⟨(M1 + M2 + M3 + M4) * W0, by positivity, fun t => ?_⟩
  have hw := WtMu_pos hμ t
  have hWe := WtMu_le hμ t
  have hWabs : |WtMu μ t| ≤ WtMu μ t := (abs_of_pos hw).le
  have hE := (Real.exp_pos (-(2 * π * μ * |t|))).le
  have hm1 : |m1Mu μ t| ≤ M1 * WtMu μ t := by
    unfold m1Mu
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * μ)]
    have := abs_mul_le' (abs_Tt_le t) hWabs
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * π * μ)
    linarith [show 2 * π * μ * (1 * WtMu μ t) = M1 * WtMu μ t by rw [hM1]; ring]
  have hm2 : |m2Mu μ t| ≤ M2 * WtMu μ t := by
    unfold m2Mu
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * μ)]
    have a1 := abs_mul_le' (abs_Tp_le t) hWabs
    have a2 := abs_mul_le' (abs_Tt_le t) (hWp t)
    have hsum := (abs_add_le _ _).trans (add_le_add a1 a2)
    have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * π * μ)
    linarith [show 2 * π * μ * (π * WtMu μ t + 1 * (K1 * WtMu μ t)) = M2 * WtMu μ t by rw [hM2]; ring]
  have hm3 : |m3Mu μ t| ≤ M3 * WtMu μ t := by
    unfold m3Mu
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * μ)]
    have a1 := abs_mul_le' (abs_Tpp_le t) hWabs
    have a2 := abs_mul_le' (abs_Tp_le t) (hWp t)
    have a3 := abs_mul_le' (abs_Tt_le t) (hWpp t)
    have s1 := abs_add_le (Tpp t * WtMu μ t + Tp t * WpMu μ t) (Tp t * WpMu μ t + Tt t * WppMu μ t)
    have s2 := abs_add_le (Tpp t * WtMu μ t) (Tp t * WpMu μ t)
    have s3 := abs_add_le (Tp t * WpMu μ t) (Tt t * WppMu μ t)
    have hsum : |Tpp t * WtMu μ t + Tp t * WpMu μ t + (Tp t * WpMu μ t + Tt t * WppMu μ t)| ≤
        (3 * π ^ 2 + 2 * (π * K1) + K2) * WtMu μ t := by nlinarith only [s1, s2, s3, a1, a2, a3]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq (by rw [hM3]; ring))
  have hm4 : |m4Mu μ t| ≤ M4 * WtMu μ t := by
    unfold m4Mu
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * μ)]
    have a1 := abs_mul_le' (abs_Tppp_le t) hWabs
    have a2 : |3 * (Tpp t * WpMu μ t)| ≤ 3 * (3 * π ^ 2 * (K1 * WtMu μ t)) := by
      rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      exact mul_le_mul_of_nonneg_left (abs_mul_le' (abs_Tpp_le t) (hWp t)) (by norm_num)
    have a3 : |3 * (Tp t * WppMu μ t)| ≤ 3 * (π * (K2 * WtMu μ t)) := by
      rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      exact mul_le_mul_of_nonneg_left (abs_mul_le' (abs_Tp_le t) (hWpp t)) (by norm_num)
    have a4 := abs_mul_le' (abs_Tt_le t) (hWppp t)
    have hsum : |Tppp t * WtMu μ t + 3 * (Tpp t * WpMu μ t) + 3 * (Tp t * WppMu μ t) +
        Tt t * WpppMu μ t| ≤
        (13 * π ^ 3 + 3 * (3 * π ^ 2 * K1) + 3 * (π * K2) + K3) * WtMu μ t := by
      have s1 := abs_add_le (Tppp t * WtMu μ t + 3 * (Tpp t * WpMu μ t) + 3 * (Tp t * WppMu μ t))
        (Tt t * WpppMu μ t)
      have s2 := abs_add_le (Tppp t * WtMu μ t + 3 * (Tpp t * WpMu μ t)) (3 * (Tp t * WppMu μ t))
      have s3 := abs_add_le (Tppp t * WtMu μ t) (3 * (Tpp t * WpMu μ t))
      nlinarith only [s1, s2, s3, a1, a2, a3, a4]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq (by rw [hM4]; ring))
  have hM1p : 0 ≤ M1 := by positivity
  have hM2p : 0 ≤ M2 := by positivity
  have hM3p : 0 ≤ M3 := by positivity
  have hM4p : 0 ≤ M4 := by positivity
  have hWle : WtMu μ t ≤ W0 * Real.exp (-(2 * π * μ * |t|)) := hWe
  have hWE_nn : 0 ≤ W0 * Real.exp (-(2 * π * μ * |t|)) := mul_nonneg hW0_pos.le hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |m1Mu μ t| ≤ M1 * WtMu μ t := hm1
      _ ≤ M1 * (W0 * Real.exp (-(2 * π * μ * |t|))) := mul_le_mul_of_nonneg_left hWle hM1p
      _ ≤ (M1 + M2 + M3 + M4) * (W0 * Real.exp (-(2 * π * μ * |t|))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM2p, hM3p, hM4p]) hWE_nn
      _ = (M1 + M2 + M3 + M4) * W0 * Real.exp (-(2 * π * μ * |t|)) := by ring
  · calc |m2Mu μ t| ≤ M2 * WtMu μ t := hm2
      _ ≤ M2 * (W0 * Real.exp (-(2 * π * μ * |t|))) := mul_le_mul_of_nonneg_left hWle hM2p
      _ ≤ (M1 + M2 + M3 + M4) * (W0 * Real.exp (-(2 * π * μ * |t|))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM1p, hM3p, hM4p]) hWE_nn
      _ = (M1 + M2 + M3 + M4) * W0 * Real.exp (-(2 * π * μ * |t|)) := by ring
  · calc |m3Mu μ t| ≤ M3 * WtMu μ t := hm3
      _ ≤ M3 * (W0 * Real.exp (-(2 * π * μ * |t|))) := mul_le_mul_of_nonneg_left hWle hM3p
      _ ≤ (M1 + M2 + M3 + M4) * (W0 * Real.exp (-(2 * π * μ * |t|))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM1p, hM2p, hM4p]) hWE_nn
      _ = (M1 + M2 + M3 + M4) * W0 * Real.exp (-(2 * π * μ * |t|)) := by ring
  · calc |m4Mu μ t| ≤ M4 * WtMu μ t := hm4
      _ ≤ M4 * (W0 * Real.exp (-(2 * π * μ * |t|))) := mul_le_mul_of_nonneg_left hWle hM4p
      _ ≤ (M1 + M2 + M3 + M4) * (W0 * Real.exp (-(2 * π * μ * |t|))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM1p, hM2p, hM3p]) hWE_nn
      _ = (M1 + M2 + M3 + M4) * W0 * Real.exp (-(2 * π * μ * |t|)) := by ring

private lemma bdryF_logLamMu_deriv3 {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hαπ : α < π)
    (hαμ : α ≤ 2 * π * μ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ τ, HasDerivAt (bdryF (logLamMu μ)) (bdryF (m1Mu μ) τ) τ) ∧
      (∀ τ, HasDerivAt (bdryF (m1Mu μ)) (bdryF (m2Mu μ) τ) τ) ∧
      (∀ τ, HasDerivAt (bdryF (m2Mu μ)) (bdryF (m3Mu μ) τ) τ) ∧
      ∀ τ : ℝ, 0 ≤ τ →
        |bdryF (m1Mu μ) τ| ≤ C * Real.exp (-(α * τ)) ∧
        |bdryF (m2Mu μ) τ| ≤ C * Real.exp (-(α * τ)) ∧
        |bdryF (m3Mu μ) τ| ≤ C * Real.exp (-(α * τ)) := by
  obtain ⟨A, hApos, hA⟩ := logLamMu_deriv_bounds hμ
  obtain ⟨C0, hC0pos, hC0⟩ := abs_bdryF_decay_of_rate hα0 hαπ
  have hexp_le : ∀ t : ℝ, Real.exp (-(2 * π * μ * |t|)) ≤ Real.exp (-α * |t|) := fun t =>
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t])
  have hexp_one : ∀ t : ℝ, Real.exp (-(2 * π * μ * |t|)) ≤ 1 := fun t =>
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t, mul_pos Real.pi_pos hμ])
  have hm1_b : ∀ t, |m1Mu μ t| ≤ A := fun t => (hA t).1.trans (by nlinarith [hexp_one t])
  have hm2_b : ∀ t, |m2Mu μ t| ≤ A := fun t => (hA t).2.1.trans (by nlinarith [hexp_one t])
  have hm3_b : ∀ t, |m3Mu μ t| ≤ A := fun t => (hA t).2.2.1.trans (by nlinarith [hexp_one t])
  have hm4_b : ∀ t, |m4Mu μ t| ≤ A := fun t => (hA t).2.2.2.trans (by nlinarith [hexp_one t])
  have hm2_e : ∀ t, |m2Mu μ t| ≤ A * Real.exp (-α * |t|) := fun t =>
    (hA t).2.1.trans (mul_le_mul_of_nonneg_left (hexp_le t) hApos.le)
  have hm3_e : ∀ t, |m3Mu μ t| ≤ A * Real.exp (-α * |t|) := fun t =>
    (hA t).2.2.1.trans (mul_le_mul_of_nonneg_left (hexp_le t) hApos.le)
  have hm4_e : ∀ t, |m4Mu μ t| ≤ A * Real.exp (-α * |t|) := fun t =>
    (hA t).2.2.2.trans (mul_le_mul_of_nonneg_left (hexp_le t) hApos.le)
  refine ⟨C0 * (A + A), by positivity,
    fun τ => StripBdry.hasDerivAt_bdryF_lin (hasDerivAt_logLamMu hμ) (hasDerivAt_m1Mu hμ) hm1_b hm2_b τ,
    fun τ => StripBdry.hasDerivAt_bdryF_lin (hasDerivAt_m1Mu hμ) (hasDerivAt_m2Mu hμ) hm2_b hm3_b τ,
    fun τ => StripBdry.hasDerivAt_bdryF_lin (hasDerivAt_m2Mu hμ) (hasDerivAt_m3Mu hμ) hm3_b hm4_b τ,
    fun τ hτ => ⟨?_, ?_, ?_⟩⟩
  · simpa [neg_mul] using hC0 (hasDerivAt_m1Mu hμ) hm2_e hm1_b τ hτ
  · simpa [neg_mul] using hC0 (hasDerivAt_m2Mu hμ) hm3_e hm2_b τ hτ
  · simpa [neg_mul] using hC0 (hasDerivAt_m3Mu hμ) hm4_e hm3_b τ hτ

/-! ### 5. The `aCosh` piece and master decomposition of `thetaOutTWA` -/

/-- Pure hyperbolic-cosine part of `aRest`: `aRest t - 2 log (lamT t)`. -/
noncomputable def aCosh (t : ℝ) : ℝ :=
  (5 / 2) * Real.log (Real.cosh (π * t / 4)) +
    (3 / 4) * Real.log (Real.cosh (π * t / 2)) - (1 / 2) * Real.log (Real.cosh (π * t))

private lemma aCosh_eq_sub (t : ℝ) : aCosh t = aRest t + (-2) * Real.log (lamT t) := by
  unfold aCosh aRest; ring

private lemma amp_aCosh : Amp aCosh := by
  have heq : aCosh = fun t => aRest t + (-2) * Real.log (lamT t) := funext aCosh_eq_sub
  rw [heq]
  exact amp_add' amp_aRest (amp_smul' (-2) amp_lamLog)

private lemma hasDerivAt_aCosh (t : ℝ) : HasDerivAt aCosh (ac1 t) t := by
  have h4 := (hasDerivAt_logcosh 4 t).const_mul (5 / 2)
  have h2 := (hasDerivAt_logcosh 2 t).const_mul (3 / 4)
  have h1 := (hasDerivAt_logcosh 1 t).const_mul (1 / 2)
  have heq : aCosh = fun s =>
      (5 / 2) * Real.log (Real.cosh (π * s / 4)) + (3 / 4) * Real.log (Real.cosh (π * s / 2)) -
        (1 / 2) * Real.log (Real.cosh (π * s / 1)) := by
    ext s; unfold aCosh; rw [div_one]
  rw [heq]
  exact ((h4.add h2).sub h1).congr_deriv (by unfold ac1 lc1; ring)

private lemma im_hbarA_aCosh (τ : ℝ) :
    (hbarA aCosh ((τ : ℂ) * Complex.I)).im = bdryF aCosh τ := by
  have hge : ∀ t, -((13 / 4) * Real.log 2) - 2 * Real.log (1 / (1 - Real.exp (-(4 * π * xiStar)))) ≤ aCosh t := by
    intro t
    rw [aCosh_eq_sub]
    have h1 := aRest_ge t
    have h2 := (lamLog_bounds t).2
    linarith
  have hle : ∀ t, aCosh t ≤ (π / 2) * |t| +
      ((1 / 2) * Real.log 2 - 2 * Real.log (1 - Real.exp (-(4 * π * xiStar)))) := by
    intro t
    rw [aCosh_eq_sub]
    have h1 := aRest_le t
    have h2 := (lamLog_bounds t).1
    linarith
  obtain ⟨M, hM⟩ := abs_le_wlog_of_bounds (by positivity : (0 : ℝ) ≤ π / 2) hge hle
  have hc : Continuous ac1 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_ac1 t).continuousAt
  rw [mul_comm]
  exact im_hbarA_eq_bdryF amp_aCosh hM (fun t => localLip_of_deriv hasDerivAt_aCosh hc t) τ

private lemma im_hbarA_logLamMu {μ : ℝ} (hμ : 0 < μ) (τ : ℝ) :
    (hbarA (logLamMu μ) ((τ : ℂ) * Complex.I)).im = bdryF (logLamMu μ) τ := by
  have hamp : Amp (logLamMu μ) := amp_aRel (jetAmplitude_one_sub_exp hμ)
  have hge : ∀ t, 0 ≤ logLamMu μ t := fun t => by
    unfold logLamMu aRel; dsimp only
    have h1 : 0 < 1 - Real.exp (-4 * π * μ * xiStar) := by
      have := EstarMu_lt_one hμ; unfold EstarMu at this
      rw [show -4 * π * μ * xiStar = -(4 * π * μ * xiStar) by ring]; linarith
    have h2 : 1 - Real.exp (-4 * π * μ * xiStar) ≤ 1 - Real.exp (-4 * π * μ * xT t) := by
      have := EtMu_le_EstarMu hμ t; unfold EtMu EstarMu at this
      have e1 : -4 * π * μ * xT t = -(4 * π * μ * xT t) := by ring
      have e2 : -4 * π * μ * xiStar = -(4 * π * μ * xiStar) := by ring
      rw [e1, e2]; linarith
    exact Real.log_nonneg ((one_le_div h1).mpr h2)
  have hle : ∀ t, logLamMu μ t ≤ 0 * |t| + Real.log (1 / (1 - EstarMu μ)) := fun t => by
    rw [zero_mul, zero_add]
    unfold logLamMu aRel; dsimp only
    have h1 : 0 < 1 - EstarMu μ := by linarith [EstarMu_lt_one hμ]
    have h2 : 0 < 1 - Real.exp (-4 * π * μ * xT t) := by
      have := EtMu_lt_one hμ t; unfold EtMu at this
      rw [show -4 * π * μ * xT t = -(4 * π * μ * xT t) by ring]; linarith
    have e2 : 1 - Real.exp (-4 * π * μ * xiStar) = 1 - EstarMu μ := by
      unfold EstarMu; congr 2; ring
    rw [e2]
    refine Real.log_le_log (div_pos h2 h1) ?_
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-4 * π * μ * xT t)]) h1.le
  obtain ⟨M, hM⟩ := abs_le_wlog_of_bounds le_rfl hge hle
  have hc : Continuous (m1Mu μ) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_m1Mu hμ t).continuousAt
  rw [mul_comm]
  exact im_hbarA_eq_bdryF hamp hM (fun t => localLip_of_deriv (hasDerivAt_logLamMu hμ) hc t) τ

private lemma im_hbarA_aXb (τ : ℝ) :
    (hbarA aXb ((τ : ℂ) * Complex.I)).im = thetaXb τ / 4 := by
  have hmem : (τ : ℂ) * Complex.I ∈ closedStrip := ⟨by simp, by simp⟩
  have haXb_eq : aXb = fun t => (1 / 4 : ℝ) * aW t := by
    ext t; unfold aXb aW
    rw [Real.log_div (xT_pos t).ne' xiStar_pos.ne', Real.log_div (bT_pos t).ne' xiStar_pos.ne']; ring
  have hamp_aXb : Amp aXb := by rw [haXb_eq]; exact amp_smul' (1 / 4) amp_aW
  have hsum : aAmp = fun t => aXb t + aRest t := funext aAmp_eq_aXb_add_aRest
  have hbar_sum : hbarA aAmp ((τ : ℂ) * Complex.I) =
      hbarA aXb ((τ : ℂ) * Complex.I) + hbarA aRest ((τ : ℂ) * Complex.I) := by
    conv_lhs => rw [hsum]
    exact hbarA_add' hamp_aXb amp_aRest hmem
  have hHxb : hbarA aXb ((τ : ℂ) * Complex.I) = Hxb ((τ : ℂ) * Complex.I) := by
    unfold Hxb; linear_combination -hbar_sum
  rw [hHxb, im_Hxb_left_edge]

private lemma aRel_nullAmp_eq_sum (prob : FixedWeightProblem) (t : ℝ) :
    aRel (nullAmp prob) t = ∑ l : Fin prob.m, logLamMu (prob.μ l) t := by
  unfold aRel logLamMu
  rw [nullAmp_eq_prod, nullAmp_eq_prod, ← Finset.prod_div_distrib]
  refine Real.log_prod fun l _ => ?_
  have h1 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xT t) := by
    have := EtMu_lt_one (prob.hμ l) t; unfold EtMu at this
    rw [show -4 * π * prob.μ l * xT t = -(4 * π * prob.μ l * xT t) by ring]; linarith
  have h2 : 0 < 1 - Real.exp (-4 * π * prob.μ l * xiStar) := by
    have := EstarMu_lt_one (prob.hμ l); unfold EstarMu at this
    rw [show -4 * π * prob.μ l * xiStar = -(4 * π * prob.μ l * xiStar) by ring]; linarith
  exact (div_pos h1 h2).ne'

/-- Master formula for `thetaOutTWA prob.w (nullAmp prob)` in the strip variable `τ` (`ctu:jets`,
`ctu:piece4-decay`). -/
theorem thetaOutTWA_nullAmp_eq (prob : FixedWeightProblem) (τ : ℝ) :
    thetaOutTWA prob.w (nullAmp prob) τ =
      ((2 * ((prob.w - 1 : ℕ) : ℝ) + 1) / 4) * Real.arctan (Real.sinh (π * τ)) -
        (5 / 2) * Real.arctan (Real.tanh (π * τ / 4)) +
        bdryF aCosh τ + ∑ l : Fin prob.m, bdryF (logLamMu (prob.μ l)) τ := by
  have hmem : (τ : ℂ) * Complex.I ∈ closedStrip := ⟨by simp, by simp⟩
  have haXb_eq : aXb = fun t => (1 / 4 : ℝ) * aW t := by
    ext t; unfold aXb aW
    rw [Real.log_div (xT_pos t).ne' xiStar_pos.ne', Real.log_div (bT_pos t).ne' xiStar_pos.ne']; ring
  have hamp_aXb : Amp aXb := by rw [haXb_eq]; exact amp_smul' (1 / 4) amp_aW
  set k : ℝ := 2 * ((prob.w - 1 : ℕ) : ℝ) + 1 with hk
  have haWA_eq : aWA prob.w (nullAmp prob) =
      fun t => (k * aXb t + aCosh t) + ∑ l : Fin prob.m, logLamMu (prob.μ l) t := by
    ext t
    rw [← aRel_nullAmp_eq_sum prob t]
    unfold aWA aCosh
    have h1 := aAmp_eq_aXb_add_aRest t
    have h2 : aW t = 4 * aXb t := by
      have := congrFun haXb_eq t; linarith
    unfold aRest at h1
    rw [h1, h2, hk]; ring
  have hamp_sum : ∀ l ∈ (Finset.univ : Finset (Fin prob.m)), Amp (logLamMu (prob.μ l)) :=
    fun l _ => amp_aRel (jetAmplitude_one_sub_exp (prob.hμ l))
  have hbar_eq : hbarA (aWA prob.w (nullAmp prob)) ((τ : ℂ) * Complex.I) =
      ((k : ℂ) * hbarA aXb ((τ : ℂ) * Complex.I) + hbarA aCosh ((τ : ℂ) * Complex.I)) +
        ∑ l : Fin prob.m, hbarA (logLamMu (prob.μ l)) ((τ : ℂ) * Complex.I) := by
    rw [haWA_eq,
      hbarA_add' (amp_add' (amp_smul' k hamp_aXb) amp_aCosh) (amp_finset_sum _ _ hamp_sum) hmem,
      hbarA_add' (amp_smul' k hamp_aXb) amp_aCosh hmem,
      hbarA_smul' k hamp_aXb hmem,
      hbarA_finset_sum Finset.univ (fun l => logLamMu (prob.μ l)) hamp_sum hmem]
  have him : (hbarA (aWA prob.w (nullAmp prob)) ((τ : ℂ) * Complex.I)).im =
      k * (thetaXb τ / 4) + bdryF aCosh τ + ∑ l : Fin prob.m, bdryF (logLamMu (prob.μ l)) τ := by
    rw [hbar_eq, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, im_hbarA_aXb, im_hbarA_aCosh,
      Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => im_hbarA_logLamMu (prob.hμ l) τ
  unfold thetaOutTWA
  rw [him]
  unfold thetaXb
  rw [hk]; ring

/-! ### 6. Three derivatives of `thetaOutTWA` with decay rate `gwDecayRateTau prob` -/

private lemma bdryF_aCosh_deriv3 {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ π / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ τ, HasDerivAt (bdryF aCosh) (bdryF ac1 τ) τ) ∧
      (∀ τ, HasDerivAt (bdryF ac1) (bdryF ac2 τ) τ) ∧
      (∀ τ, HasDerivAt (bdryF ac2) (bdryF ac3 τ) τ) ∧
      ∀ τ : ℝ, 0 ≤ τ →
        |bdryF ac1 τ| ≤ C * Real.exp (-(α * τ)) ∧
        |bdryF ac2 τ| ≤ C * Real.exp (-(α * τ)) ∧
        |bdryF ac3 τ| ≤ C * Real.exp (-(α * τ)) := by
  have hpi := Real.pi_pos
  have hαπ : α < π := by linarith
  obtain ⟨C0, hC0pos, hC0⟩ := abs_bdryF_decay_of_rate hα0 hαπ
  obtain ⟨A, hA0, hA⟩ := abs_ac23_le
  set B1 : ℝ := (5 / 2) * (π / 4) + (3 / 4) * (π / 2) + (1 / 2) * (π / 1) with hB1
  set A4 : ℝ := 5 / 2 * (2 * (π / 4) ^ 4 * (4 * 2)) + 3 / 4 * (2 * (π / 2) ^ 4 * (4 * 2)) +
    1 / 2 * (2 * (π / 1) ^ 4 * (4 * 2)) with hA4
  have hB1p : 0 ≤ B1 := by positivity
  have hA4p : 0 ≤ A4 := by positivity
  have hexp_le : ∀ t : ℝ, Real.exp (-((π / 2) * |t|)) ≤ Real.exp (-α * |t|) := fun t =>
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t])
  have hexp_one : ∀ t : ℝ, Real.exp (-((π / 2) * |t|)) ≤ 1 := fun t =>
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
  have hac1_b : ∀ t, |ac1 t| ≤ B1 := abs_ac1_le
  have hac2_b : ∀ t, |ac2 t| ≤ A := fun t => (hA t).1.trans (by nlinarith [hexp_one t])
  have hac3_b : ∀ t, |ac3 t| ≤ A := fun t => (hA t).2.trans (by nlinarith [hexp_one t])
  have hac4_b : ∀ t, |ac4 t| ≤ A4 := fun t => (abs_ac4_le t).trans (by nlinarith [hexp_one t])
  have hac2_e : ∀ t, |ac2 t| ≤ A * Real.exp (-α * |t|) := fun t =>
    (hA t).1.trans (mul_le_mul_of_nonneg_left (hexp_le t) hA0)
  have hac3_e : ∀ t, |ac3 t| ≤ A * Real.exp (-α * |t|) := fun t =>
    (hA t).2.trans (mul_le_mul_of_nonneg_left (hexp_le t) hA0)
  have hac4_e : ∀ t, |ac4 t| ≤ A4 * Real.exp (-α * |t|) := fun t =>
    (abs_ac4_le t).trans (mul_le_mul_of_nonneg_left (hexp_le t) hA4p)
  set K : ℝ := C0 * (A + B1) + C0 * (A + A) + C0 * (A4 + A) + 1 with hK
  refine ⟨K, by positivity,
    fun τ => StripBdry.hasDerivAt_bdryF_lin hasDerivAt_aCosh hasDerivAt_ac1 hac1_b hac2_b τ,
    fun τ => StripBdry.hasDerivAt_bdryF_lin hasDerivAt_ac1 hasDerivAt_ac2 hac2_b hac3_b τ,
    fun τ => StripBdry.hasDerivAt_bdryF_lin hasDerivAt_ac2 hasDerivAt_ac3 hac3_b hac4_b τ,
    fun τ hτ => ?_⟩
  have b1 : |bdryF ac1 τ| ≤ C0 * (A + B1) * Real.exp (-(α * τ)) := by
    simpa [neg_mul] using hC0 hasDerivAt_ac1 hac2_e hac1_b τ hτ
  have b2 : |bdryF ac2 τ| ≤ C0 * (A + A) * Real.exp (-(α * τ)) := by
    simpa [neg_mul] using hC0 hasDerivAt_ac2 hac3_e hac2_b τ hτ
  have b3 : |bdryF ac3 τ| ≤ C0 * (A4 + A) * Real.exp (-(α * τ)) := by
    simpa [neg_mul] using hC0 hasDerivAt_ac3 hac4_e hac3_b τ hτ
  have hE := (Real.exp_pos (-(α * τ))).le
  refine ⟨?_, ?_, ?_⟩
  · exact b1.trans (mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [mul_nonneg hC0pos.le (add_nonneg hA0 hA0), mul_nonneg hC0pos.le (add_nonneg hA4p hA0)]) hE)
  · exact b2.trans (mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [mul_nonneg hC0pos.le (add_nonneg hA0 hB1p), mul_nonneg hC0pos.le (add_nonneg hA4p hA0)]) hE)
  · exact b3.trans (mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [mul_nonneg hC0pos.le (add_nonneg hA0 hB1p), mul_nonneg hC0pos.le (add_nonneg hA0 hA0)]) hE)

private lemma elem_arctan_deriv3 (k : ℝ) {α : ℝ} (hα2 : α ≤ π / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ f1 f2 f3 : ℝ → ℝ,
      (∀ τ, HasDerivAt (fun τ => k * Real.arctan (Real.sinh (π * τ)) -
          (5 / 2) * Real.arctan (Real.tanh (π * τ / 4))) (f1 τ) τ) ∧
      (∀ τ, HasDerivAt f1 (f2 τ) τ) ∧
      (∀ τ, HasDerivAt f2 (f3 τ) τ) ∧
      ∀ τ : ℝ, 0 ≤ τ →
        |f1 τ| ≤ C * Real.exp (-(α * τ)) ∧
        |f2 τ| ≤ C * Real.exp (-(α * τ)) ∧
        |f3 τ| ≤ C * Real.exp (-(α * τ)) := by
  have hpi := Real.pi_pos
  let f1 : ℝ → ℝ := fun τ =>
    (k * π) * (Real.cosh (π * τ / 1))⁻¹ - (5 * π / 8) * (Real.cosh (π * τ / 2))⁻¹
  let f2 : ℝ → ℝ := fun τ =>
    (k * π) * (-(Real.sinh (π * τ / 1) * (π / 1)) / Real.cosh (π * τ / 1) ^ 2) -
      (5 * π / 8) * (-(Real.sinh (π * τ / 2) * (π / 2)) / Real.cosh (π * τ / 2) ^ 2)
  let f3 : ℝ → ℝ := fun τ => (k * π) * spd 1 τ - (5 * π / 8) * spd 2 τ
  have hd1 : ∀ τ, HasDerivAt (fun τ => k * Real.arctan (Real.sinh (π * τ)) -
      (5 / 2) * Real.arctan (Real.tanh (π * τ / 4))) (f1 τ) τ := fun τ => by
    have hs : HasDerivAt (fun τ : ℝ => Real.sinh (π * τ)) (Real.cosh (π * τ) * π) τ := by
      simpa using hasDerivAt_sinh_arg 1 τ
    have h := (hs.arctan.const_mul k).sub ((hasDerivAt_tanh_arg 4 τ).arctan.const_mul (5 / 2))
    refine h.congr_deriv ?_
    dsimp only [f1]
    have hc1 : 0 < Real.cosh (π * τ) := Real.cosh_pos _
    have hc2 : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
    have hc4 : 0 < Real.cosh (π * τ / 4) := Real.cosh_pos _
    have e1' : 1 + Real.sinh (π * τ) ^ 2 = Real.cosh (π * τ) ^ 2 := by nlinarith [Real.cosh_sq (π * τ)]
    have e2' : Real.cosh (π * τ / 2) = Real.cosh (π * τ / 4) ^ 2 + Real.sinh (π * τ / 4) ^ 2 := by
      rw [show π * τ / 2 = 2 * (π * τ / 4) by ring, Real.cosh_two_mul]
    rw [e1', Real.tanh_eq_sinh_div_cosh, e2', div_one]
    field_simp
    nlinarith [Real.cosh_sq (π * τ / 4)]
  have hd2 : ∀ τ, HasDerivAt f1 (f2 τ) τ := fun τ =>
    ((hasDerivAt_sech 1 τ).const_mul (k * π)).sub ((hasDerivAt_sech 2 τ).const_mul (5 * π / 8))
  have hd3 : ∀ τ, HasDerivAt f2 (f3 τ) τ := fun τ =>
    ((hasDerivAt_sp (by norm_num : (1 : ℝ) ≠ 0) τ).const_mul (k * π)).sub
      ((hasDerivAt_sp (by norm_num : (2 : ℝ) ≠ 0) τ).const_mul (5 * π / 8))
  set C1 : ℝ := |k| * π * 2 + 5 * π / 4 with hC1
  set C2 : ℝ := |k| * π ^ 2 * 2 + 5 * π ^ 2 / 8 with hC2
  set C3 : ℝ := |k| * π ^ 3 * 2 + (5 * π / 8) * ((π / 2) * (π / 2) * 2) with hC3
  refine ⟨C1 + C2 + C3 + 1, by positivity, f1, f2, f3, hd1, hd2, hd3, fun τ hτ => ?_⟩
  have hE : Real.exp (-((π / 2) * τ)) ≤ Real.exp (-(α * τ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hE1 : Real.exp (-(π * τ)) ≤ Real.exp (-(α * τ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hEpos := (Real.exp_pos (-(α * τ))).le
  have s1 : (Real.cosh (π * τ))⁻¹ ≤ 2 * Real.exp (-(α * τ)) := by
    have := sech_le π τ hpi
    rw [abs_of_nonneg hτ, one_div] at this
    exact this.trans (mul_le_mul_of_nonneg_left hE1 (by norm_num))
  have s2 : (Real.cosh (π / 2 * τ))⁻¹ ≤ 2 * Real.exp (-(α * τ)) := by
    have := sech_le (π / 2) τ (by positivity)
    rw [abs_of_nonneg hτ, one_div] at this
    exact this.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  have t1 : |Real.sinh (π * τ) / Real.cosh (π * τ) ^ 2| ≤ 2 * Real.exp (-(α * τ)) := by
    have := abs_sinh_div_cosh_sq_le π τ hpi
    rw [abs_of_nonneg hτ] at this
    exact this.trans (mul_le_mul_of_nonneg_left hE1 (by norm_num))
  have t2 : |Real.sinh (π / 2 * τ) / Real.cosh (π / 2 * τ) ^ 2| ≤ 2 * Real.exp (-(α * τ)) := by
    have := abs_sinh_div_cosh_sq_le (π / 2) τ (by positivity)
    rw [abs_of_nonneg hτ] at this
    exact this.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  have sp1 : |spd 1 τ| ≤ π ^ 2 * (2 * Real.exp (-(α * τ))) := by
    have := abs_spd_le (k := 1) one_pos (by norm_num) τ
    rw [abs_of_nonneg hτ, div_one] at this
    refine this.trans ?_
    have : π * π * (2 * Real.exp (-((π / 2) * τ))) ≤ π ^ 2 * (2 * Real.exp (-(α * τ))) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (by positivity)
    exact this
  have sp2 : |spd 2 τ| ≤ (π / 2) * (π / 2) * (2 * Real.exp (-(α * τ))) := by
    have := abs_spd_le (k := 2) (by norm_num) le_rfl τ
    rw [abs_of_nonneg hτ] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (by positivity))
  have h1 : |f1 τ| ≤ C1 * Real.exp (-(α * τ)) := by
    dsimp only [f1]
    rw [div_one, show π * τ / 2 = π / 2 * τ by ring]
    have a1 : |(k * π) * (Real.cosh (π * τ))⁻¹| ≤ |k| * π * (2 * Real.exp (-(α * τ))) := by
      rw [abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      exact mul_le_mul_of_nonneg_left s1 (by positivity)
    have a2 : |(5 * π / 8) * (Real.cosh (π / 2 * τ))⁻¹| ≤ (5 * π / 8) * (2 * Real.exp (-(α * τ))) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 5 * π / 8), abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      exact mul_le_mul_of_nonneg_left s2 (by positivity)
    have hsub := abs_sub ((k * π) * (Real.cosh (π * τ))⁻¹) ((5 * π / 8) * (Real.cosh (π / 2 * τ))⁻¹)
    rw [hC1]; linarith only [hsub, a1, a2]
  have h2 : |f2 τ| ≤ C2 * Real.exp (-(α * τ)) := by
    dsimp only [f2]
    rw [div_one, div_one, show π * τ / 2 = π / 2 * τ by ring]
    have a1 : |(k * π) * (-(Real.sinh (π * τ) * π) / Real.cosh (π * τ) ^ 2)| ≤
        |k| * π * (π * (2 * Real.exp (-(α * τ)))) := by
      rw [abs_mul, abs_mul, abs_of_pos hpi,
        show -(Real.sinh (π * τ) * π) / Real.cosh (π * τ) ^ 2 =
          -(π * (Real.sinh (π * τ) / Real.cosh (π * τ) ^ 2)) by ring,
        abs_neg, abs_mul, abs_of_pos hpi]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 hpi.le) (by positivity)
    have a2 : |(5 * π / 8) * (-(Real.sinh (π / 2 * τ) * (π / 2)) / Real.cosh (π / 2 * τ) ^ 2)| ≤
        (5 * π / 8) * (π / 2 * (2 * Real.exp (-(α * τ)))) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 5 * π / 8),
        show -(Real.sinh (π / 2 * τ) * (π / 2)) / Real.cosh (π / 2 * τ) ^ 2 =
          -(π / 2 * (Real.sinh (π / 2 * τ) / Real.cosh (π / 2 * τ) ^ 2)) by ring,
        abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t2 (by positivity)) (by positivity)
    have hsub := abs_sub ((k * π) * (-(Real.sinh (π * τ) * π) / Real.cosh (π * τ) ^ 2))
      ((5 * π / 8) * (-(Real.sinh (π / 2 * τ) * (π / 2)) / Real.cosh (π / 2 * τ) ^ 2))
    have e2' : |k| * π * (π * (2 * Real.exp (-(α * τ)))) +
        (5 * π / 8) * (π / 2 * (2 * Real.exp (-(α * τ)))) = C2 * Real.exp (-(α * τ)) := by
      rw [hC2]; ring
    linarith only [hsub, a1, a2, e2']
  have h3 : |f3 τ| ≤ C3 * Real.exp (-(α * τ)) := by
    dsimp only [f3]
    have a1 : |(k * π) * spd 1 τ| ≤ |k| * π * (π ^ 2 * (2 * Real.exp (-(α * τ)))) := by
      rw [abs_mul, abs_mul, abs_of_pos hpi]
      exact mul_le_mul_of_nonneg_left sp1 (by positivity)
    have a2 : |(5 * π / 8) * spd 2 τ| ≤ (5 * π / 8) * ((π / 2) * (π / 2) * (2 * Real.exp (-(α * τ)))) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 5 * π / 8)]
      exact mul_le_mul_of_nonneg_left sp2 (by positivity)
    have hsub := abs_sub ((k * π) * spd 1 τ) ((5 * π / 8) * spd 2 τ)
    have e3' : |k| * π * (π ^ 2 * (2 * Real.exp (-(α * τ)))) +
        (5 * π / 8) * ((π / 2) * (π / 2) * (2 * Real.exp (-(α * τ)))) = C3 * Real.exp (-(α * τ)) := by
      rw [hC3]; ring
    linarith only [hsub, a1, a2, e3']
  have hC1nn : 0 ≤ C1 := by rw [hC1]; positivity
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  have hC3nn : 0 ≤ C3 := by rw [hC3]; positivity
  refine ⟨?_, ?_, ?_⟩
  · exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hC2nn, hC3nn]) hEpos)
  · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1nn, hC3nn]) hEpos)
  · exact h3.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1nn, hC2nn]) hEpos)

/-! ### 7. Decay rates `min(π, 4 π μ_min) / 2` and `gwOuterStripDatum` -/

/-- Physical-coordinate decay rate `min(π, 4 π μ_min) / 2` (`π / 2` when `prob.m = 0`)
(`ctu:piece4-decay`). -/
noncomputable def gwDecayRateX (prob : FixedWeightProblem) : ℝ :=
  (Finset.univ.fold min π fun l : Fin prob.m => 4 * π * prob.μ l) / 2

/-- Strip-coordinate decay rate `min(π, 4 π μ_min) / 4 = gwDecayRateX prob / 2`. -/
noncomputable def gwDecayRateTau (prob : FixedWeightProblem) : ℝ :=
  gwDecayRateX prob / 2

private lemma fold_min_pos {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℝ)
    (ha : 0 < a) (hf : ∀ i ∈ s, 0 < f i) : 0 < s.fold min a f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | insert x s hx ih =>
      rw [Finset.fold_insert hx]
      exact lt_min (hf x (Finset.mem_insert_self x s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fold_min_le_init {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℝ) :
    s.fold min a f ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.fold_insert hx]
      exact (min_le_right _ _).trans ih

private lemma fold_min_le_mem {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : s.fold min a f ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | insert x s hx ih =>
      rw [Finset.fold_insert hx]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih his)

lemma gwDecayRateX_pos (prob : FixedWeightProblem) : 0 < gwDecayRateX prob := by
  unfold gwDecayRateX
  have h := fold_min_pos Finset.univ π (fun l : Fin prob.m => 4 * π * prob.μ l) Real.pi_pos
    fun l _ => by have := Real.pi_pos; have := prob.hμ l; positivity
  positivity

lemma gwDecayRateX_le_pi_div_two (prob : FixedWeightProblem) : gwDecayRateX prob ≤ π / 2 := by
  unfold gwDecayRateX
  have h := fold_min_le_init Finset.univ π (fun l : Fin prob.m => 4 * π * prob.μ l)
  linarith

lemma gwDecayRateX_le_shift (prob : FixedWeightProblem) (l : Fin prob.m) :
    gwDecayRateX prob ≤ 2 * π * prob.μ l := by
  unfold gwDecayRateX
  have h := fold_min_le_mem Finset.univ π (fun j : Fin prob.m => 4 * π * prob.μ j) (Finset.mem_univ l)
  linarith

lemma gwDecayRateTau_pos (prob : FixedWeightProblem) : 0 < gwDecayRateTau prob := by
  unfold gwDecayRateTau; have := gwDecayRateX_pos prob; positivity

lemma gwDecayRateTau_le_pi_div_two (prob : FixedWeightProblem) : gwDecayRateTau prob ≤ π / 2 := by
  unfold gwDecayRateTau; have := gwDecayRateX_le_pi_div_two prob; linarith [Real.pi_pos]

lemma gwDecayRateTau_le_shift (prob : FixedWeightProblem) (l : Fin prob.m) :
    gwDecayRateTau prob ≤ 2 * π * prob.μ l := by
  unfold gwDecayRateTau
  have h1 := gwDecayRateX_le_shift prob l
  have h2 : 0 ≤ 2 * π * prob.μ l := by have := Real.pi_pos; have := prob.hμ l; positivity
  linarith

/-- General-weight `OuterStripDatum` for any `prob : FixedWeightProblem` (`ctu:strip`,
`ctu:piece4`, `ctu:piece4-decay`), with physical decay rate `min(π, 4 π μ_min) / 2` and strip
decay rate `min(π, 4 π μ_min) / 4`. -/
noncomputable def gwOuterStripDatum (prob : FixedWeightProblem) : OuterStripDatum where
  Gout := GoutWA prob.w (nullAmp prob)
  Wslit := WslitWA prob.w (nullAmp prob)
  thetaOutT := thetaOutTWA prob.w (nullAmp prob)
  decayRateTau := gwDecayRateTau prob
  decayRateX := gwDecayRateX prob
  hDecayRateTau_pos := gwDecayRateTau_pos prob
  hDecayRateTau_le := gwDecayRateTau_le_pi_div_two prob
  hDecayRateX_pos := gwDecayRateX_pos prob
  hDecayRateX_le := by unfold gwDecayRateTau; linarith
  thetaOutT_zero := thetaOutTWA_zero prob.w (jetAmplitude_nullAmp prob)
  thetaOutT_neg := thetaOutTWA_neg prob.w (jetAmplitude_nullAmp prob)
  gout_polar := fun _ hy => goutWA_polar prob.w prob.hw (jetAmplitude_nullAmp prob) hy
  hThetaDeriv := by
    have hα0 := gwDecayRateTau_pos prob
    have hα2 := gwDecayRateTau_le_pi_div_two prob
    have hαπ : gwDecayRateTau prob < π := by linarith [Real.pi_pos]
    set k : ℝ := (2 * ((prob.w - 1 : ℕ) : ℝ) + 1) / 4 with hk
    obtain ⟨Ce, hCe, e1w, e2w, e3w, he1, he2, he3, heb⟩ := elem_arctan_deriv3 k hα2
    obtain ⟨Cc, hCc, hc1, hc2, hc3, hcb⟩ := bdryF_aCosh_deriv3 hα0 hα2
    have hterm : ∀ l : Fin prob.m,
        ∃ Cl : ℝ, 0 < Cl ∧
          (∀ τ, HasDerivAt (bdryF (logLamMu (prob.μ l))) (bdryF (m1Mu (prob.μ l)) τ) τ) ∧
          (∀ τ, HasDerivAt (bdryF (m1Mu (prob.μ l))) (bdryF (m2Mu (prob.μ l)) τ) τ) ∧
          (∀ τ, HasDerivAt (bdryF (m2Mu (prob.μ l))) (bdryF (m3Mu (prob.μ l)) τ) τ) ∧
          ∀ τ : ℝ, 0 ≤ τ →
            |bdryF (m1Mu (prob.μ l)) τ| ≤ Cl * Real.exp (-(gwDecayRateTau prob * τ)) ∧
            |bdryF (m2Mu (prob.μ l)) τ| ≤ Cl * Real.exp (-(gwDecayRateTau prob * τ)) ∧
            |bdryF (m3Mu (prob.μ l)) τ| ≤ Cl * Real.exp (-(gwDecayRateTau prob * τ)) := fun l =>
      bdryF_logLamMu_deriv3 (prob.hμ l) hα0 hαπ (gwDecayRateTau_le_shift prob l)
    choose Cl hClpos hld1 hld2 hld3 hlb using hterm
    have hsumC_nn : 0 ≤ ∑ l : Fin prob.m, Cl l := Finset.sum_nonneg fun l _ => (hClpos l).le
    refine ⟨Ce + Cc + ∑ l : Fin prob.m, Cl l, by positivity,
      fun τ => e1w τ + bdryF ac1 τ + ∑ l : Fin prob.m, bdryF (m1Mu (prob.μ l)) τ,
      fun τ => e2w τ + bdryF ac2 τ + ∑ l : Fin prob.m, bdryF (m2Mu (prob.μ l)) τ,
      fun τ => e3w τ + bdryF ac3 τ + ∑ l : Fin prob.m, bdryF (m3Mu (prob.μ l)) τ,
      ?_, ?_, ?_, ?_⟩
    · intro τ
      have hfun : thetaOutTWA prob.w (nullAmp prob) =
          fun t => (k * Real.arctan (Real.sinh (π * t)) - (5 / 2) * Real.arctan (Real.tanh (π * t / 4))) +
            bdryF aCosh t + ∑ l : Fin prob.m, bdryF (logLamMu (prob.μ l)) t := by
        ext t; exact thetaOutTWA_nullAmp_eq prob t
      rw [hfun]
      exact ((he1 τ).add (hc1 τ)).add (HasDerivAt.fun_sum fun l _ => hld1 l τ)
    · intro τ
      exact ((he2 τ).add (hc2 τ)).add (HasDerivAt.fun_sum fun l _ => hld2 l τ)
    · intro τ
      exact ((he3 τ).add (hc3 τ)).add (HasDerivAt.fun_sum fun l _ => hld3 l τ)
    · intro τ hτ
      have hE := (Real.exp_pos (-(gwDecayRateTau prob * τ))).le
      have hs1 : |∑ l : Fin prob.m, bdryF (m1Mu (prob.μ l)) τ| ≤
          (∑ l : Fin prob.m, Cl l) * Real.exp (-(gwDecayRateTau prob * τ)) := by
        calc |∑ l : Fin prob.m, bdryF (m1Mu (prob.μ l)) τ|
            ≤ ∑ l : Fin prob.m, |bdryF (m1Mu (prob.μ l)) τ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l : Fin prob.m, Cl l * Real.exp (-(gwDecayRateTau prob * τ)) :=
              Finset.sum_le_sum fun l _ => (hlb l τ hτ).1
          _ = (∑ l : Fin prob.m, Cl l) * Real.exp (-(gwDecayRateTau prob * τ)) :=
              (Finset.sum_mul _ _ _).symm
      have hs2 : |∑ l : Fin prob.m, bdryF (m2Mu (prob.μ l)) τ| ≤
          (∑ l : Fin prob.m, Cl l) * Real.exp (-(gwDecayRateTau prob * τ)) := by
        calc |∑ l : Fin prob.m, bdryF (m2Mu (prob.μ l)) τ|
            ≤ ∑ l : Fin prob.m, |bdryF (m2Mu (prob.μ l)) τ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l : Fin prob.m, Cl l * Real.exp (-(gwDecayRateTau prob * τ)) :=
              Finset.sum_le_sum fun l _ => (hlb l τ hτ).2.1
          _ = (∑ l : Fin prob.m, Cl l) * Real.exp (-(gwDecayRateTau prob * τ)) :=
              (Finset.sum_mul _ _ _).symm
      have hs3 : |∑ l : Fin prob.m, bdryF (m3Mu (prob.μ l)) τ| ≤
          (∑ l : Fin prob.m, Cl l) * Real.exp (-(gwDecayRateTau prob * τ)) := by
        calc |∑ l : Fin prob.m, bdryF (m3Mu (prob.μ l)) τ|
            ≤ ∑ l : Fin prob.m, |bdryF (m3Mu (prob.μ l)) τ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l : Fin prob.m, Cl l * Real.exp (-(gwDecayRateTau prob * τ)) :=
              Finset.sum_le_sum fun l _ => (hlb l τ hτ).2.2
          _ = (∑ l : Fin prob.m, Cl l) * Real.exp (-(gwDecayRateTau prob * τ)) :=
              (Finset.sum_mul _ _ _).symm
      refine ⟨?_, ?_, ?_⟩
      · have s := abs_add_three (e1w τ) (bdryF ac1 τ) (∑ l : Fin prob.m, bdryF (m1Mu (prob.μ l)) τ)
        have h1e := (heb τ hτ).1
        have h1c := (hcb τ hτ).1
        linarith only [s, h1e, h1c, hs1]
      · have s := abs_add_three (e2w τ) (bdryF ac2 τ) (∑ l : Fin prob.m, bdryF (m2Mu (prob.μ l)) τ)
        have h2e := (heb τ hτ).2.1
        have h2c := (hcb τ hτ).2.1
        linarith only [s, h2e, h2c, hs2]
      · have s := abs_add_three (e3w τ) (bdryF ac3 τ) (∑ l : Fin prob.m, bdryF (m3Mu (prob.μ l)) τ)
        have h3e := (heb τ hτ).2.2
        have h3c := (hcb τ hτ).2.2
        linarith only [s, h3e, h3c, hs3]

/-- General-weight `OuterS2`, `OuterS4a`, and `OuterS4b` for any `prob : FixedWeightProblem`
with physical decay rate `gwDecayRateX prob = min(π, 4 π μ_min) / 2`. -/
theorem gw_outer_strip_contracts (prob : FixedWeightProblem) :
    OuterS2Of (gwOuterStripDatum prob) ∧
    OuterS4aOf (gwOuterStripDatum prob) ∧
    OuterS4bOf (gwOuterStripDatum prob) :=
  ⟨outerS2Of (gwOuterStripDatum prob),
   outerS4aOf (gwOuterStripDatum prob),
   outerS4bOf (gwOuterStripDatum prob)⟩

/-! ### 8. Worked exercises: `w = 2, Q = 1` and fractional shift `μ = 1 / 8 < 1 / 4` -/

/-- Test problem `w = 2, Q ≡ 1` (`m = 0`, positive `c₀^*`). -/
def probW2Q1 : FixedWeightProblem where
  w := 2
  hw := by omega
  m := 0
  μ := Fin.elim0
  hμ := fun l => Fin.elim0 l

/-- Test problem with a fractional shift `μ = 1 / 8 < 1 / 4` (where `4 π μ = π / 2 < π`, so the
Virasoro rate `e^{-π x}` fails). -/
noncomputable def probFracMu : FixedWeightProblem where
  w := 1
  hw := le_rfl
  m := 1
  μ := fun _ => (1 : ℝ) / 8
  hμ := fun _ => by norm_num

lemma gwDecayRateX_probW2Q1 : gwDecayRateX probW2Q1 = π / 2 := by
  unfold gwDecayRateX probW2Q1
  simp

lemma gwDecayRateX_probFracMu : gwDecayRateX probFracMu = π / 4 := by
  unfold gwDecayRateX probFracMu
  have hpi := Real.pi_pos
  have hfold : (Finset.univ : Finset (Fin 1)).fold min π (fun _ => 4 * π * ((1 : ℝ) / 8)) =
      min (4 * π * ((1 : ℝ) / 8)) π := by
    simp [Finset.univ_unique]
  rw [hfold, min_eq_left (by linarith)]
  ring

theorem probW2Q1_outer_strip :
    OuterS2Of (gwOuterStripDatum probW2Q1) ∧
    OuterS4aOf (gwOuterStripDatum probW2Q1) ∧
    OuterS4bOf (gwOuterStripDatum probW2Q1) :=
  gw_outer_strip_contracts probW2Q1

theorem probFracMu_outer_strip :
    OuterS2Of (gwOuterStripDatum probFracMu) ∧
    OuterS4aOf (gwOuterStripDatum probFracMu) ∧
    OuterS4bOf (gwOuterStripDatum probFracMu) :=
  gw_outer_strip_contracts probFracMu

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gwOuterStripDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gwOuterStripDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_outer_strip_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_outer_strip_contracts

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_outer_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_outer_strip

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probFracMu_outer_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_outer_strip

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
