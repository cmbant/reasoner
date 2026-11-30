module

public import FormalResearch.ModularBootstrap.Upper.Saddle.SDVprime

/-!
# Local Gaussian expansion at a saddle for an amplitude analytic only on a convex set

Source: `edge_transform_sd.tex`, Lemma `esd:lemmap` (`SD_V'`), `(SD.7)+(SD.9)`; used by `E3`
(`cts:SDV-upper`, C11 (2)).  The local piece of the Paper I proof uses the amplitude `A` only through its
analyticity, zero-freeness and the two logarithmic-derivative bounds on the diagonal segment
`b_x + r e^{-i pi/4}`.  Here these are required on a convex set `S` (a disc around `b_x`) instead of the whole
strip `edgeStrip delta`, because the amplitude of `E3` has a branch point inside the strip.
Statements and proofs are those of `SDVprime.localPosIntegral_asymp` with the hypotheses localised.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle

/-- Local amplitude hypotheses on a set `S`: analytic, zero-free, `|(log A)'| <= M`, `|(log A)''| <= M'`. -/
structure LocalAmp (S : Set ℂ) (M M' : ℝ) (A : ℂ → ℂ) : Prop where
  holo : AnalyticOnNhd ℂ A S
  nonzero : ∀ b ∈ S, A b ≠ 0
  logDeriv_bound : ∀ b ∈ S, ‖deriv A b / A b‖ ≤ M
  logDeriv2_bound : ∀ b ∈ S, ‖deriv (fun z => deriv A z / A z) b‖ ≤ M'

private lemma segment_mem_S {S : Set ℂ} (hS : Convex ℝ S) {b₀ b₁ : ℂ} (hb₀ : b₀ ∈ S)
    (hb₁ : b₁ ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    b₀ + (t : ℂ) * (b₁ - b₀) ∈ S := by
  have h1 : (1 - t) • b₀ + t • b₁ ∈ S :=
    hS hb₀ hb₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have heq : (1 - t) • b₀ + t • b₁ = b₀ + (t : ℂ) * (b₁ - b₀) := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rwa [← heq]

/-- Branch-free logarithmic FTC: for any `b₀, b₁ ∈ S`,
`A b₁ = A b₀ * exp(∫ t in 0..1, (A'(γ t) / A(γ t)) * (b₁ - b₀))`. -/
lemma amplitude_eq_mul_exp_logDeriv_integral_S {S : Set ℂ} (hSc : Convex ℝ S) {M M' : ℝ} {A : ℂ → ℂ}
    (hA : LocalAmp S M M' A) {b₀ b₁ : ℂ}
    (hb₀ : b₀ ∈ S) (hb₁ : b₁ ∈ S) :
    A b₁ = A b₀ * Complex.exp (∫ t in (0 : ℝ)..1,
      (deriv A (b₀ + (t : ℂ) * (b₁ - b₀)) / A (b₀ + (t : ℂ) * (b₁ - b₀))) * (b₁ - b₀)) := by
  let L : ℂ → ℂ := fun z => deriv A z / A z
  let γ : ℝ → ℂ := fun t => b₀ + (t : ℂ) * (b₁ - b₀)
  let γ₀ : ℝ → ℂ := fun t => b₀ + ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ) * (b₁ - b₀)
  have hL_an : AnalyticOnNhd ℂ L (S) :=
    hA.holo.deriv.div hA.holo hA.nonzero
  have hγ₀_mem : ∀ t : ℝ, γ₀ t ∈ S := fun t =>
    segment_mem_S hSc hb₀ hb₁ (Set.projIcc 0 1 zero_le_one t).2
  have hγ₀_cont : Continuous γ₀ :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)))).mul
        continuous_const)
  have hL_cont_all : Continuous (fun t : ℝ => L (γ₀ t) * (b₁ - b₀)) :=
    (hL_an.continuousOn.comp_continuous hγ₀_cont hγ₀_mem).mul continuous_const
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (b₁ - b₀) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (b₁ - b₀)) (b₁ - b₀) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).mul_const (b₁ - b₀)
    exact h1.const_add b₀
  let G : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, L (γ₀ s) * (b₁ - b₀)
  have hG_deriv_all : ∀ t : ℝ, HasDerivAt G (L (γ₀ t) * (b₁ - b₀)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hL_cont_all.intervalIntegrable _ _)
      hL_cont_all.aestronglyMeasurable.stronglyMeasurableAtFilter hL_cont_all.continuousAt
  have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (L (γ t) * (b₁ - b₀)) t := fun t ht => by
    have h := hG_deriv_all t
    have hγ_eq : γ₀ t = γ t := by dsimp [γ₀, γ]; rw [Set.projIcc_of_mem zero_le_one ht]
    rwa [hγ_eq] at h
  let Φ : ℝ → ℂ := fun t => A (γ₀ t) * Complex.exp (-G t)
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ 0 t := fun t ht => by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hev : (fun s : ℝ => A (γ₀ s)) =ᶠ[𝓝 t] (fun s : ℝ => A (γ s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      dsimp [γ₀, γ]
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    have hA_d : HasDerivAt (fun s : ℝ => A (γ₀ s)) (deriv A (γ t) * (b₁ - b₀)) t := by
      have hc := (hA.holo _ (segment_mem_S hSc hb₀ hb₁ ht_icc)).differentiableAt.hasDerivAt
      exact (hc.comp t (hγ_deriv t)).congr_of_eventuallyEq hev
    have hE_d : HasDerivAt (fun s : ℝ => Complex.exp (-G s))
        (Complex.exp (-G t) * (-(L (γ t) * (b₁ - b₀)))) t :=
      (hG_deriv t ht_icc).neg.cexp
    have hmul := hA_d.mul hE_d
    refine hmul.congr_deriv ?_
    have hAne : A (γ t) ≠ 0 := hA.nonzero _ (segment_mem_S hSc hb₀ hb₁ ht_icc)
    have hγ_eq : γ₀ t = γ t := by dsimp [γ₀, γ]; rw [Set.projIcc_of_mem zero_le_one ht_icc]
    rw [hγ_eq]
    dsimp [L]
    field_simp [hAne]
    ring
  have hΦ_cont : Continuous Φ :=
    (hA.holo.continuousOn.comp_continuous hγ₀_cont hγ₀_mem).mul
      (continuous_iff_continuousAt.mpr fun t => (hG_deriv_all t).continuousAt).neg.cexp
  have hΦ_const : Φ 1 = Φ 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont.continuousOn
      hΦ_deriv (by simp : IntervalIntegrable (fun _ => (0 : ℂ)) volume 0 1)
    simp only [intervalIntegral.integral_zero] at h
    exact sub_eq_zero.mp h.symm
  have hγ₀1 : γ₀ 1 = b₁ := by
    dsimp [γ₀]
    rw [Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]
    simp
  have hγ₀0 : γ₀ 0 = b₀ := by
    dsimp [γ₀]
    rw [Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    simp
  have hG1 : G 1 = ∫ s in (0 : ℝ)..1, L (γ s) * (b₁ - b₀) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    dsimp [γ₀, γ]
    rw [Set.projIcc_of_mem zero_le_one hs]
  dsimp [Φ] at hΦ_const
  rw [hγ₀1, hγ₀0] at hΦ_const
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hG0, neg_zero, Complex.exp_zero, mul_one, hG1] at hΦ_const
  calc A b₁ = (A b₁ * Complex.exp (-(∫ s in (0 : ℝ)..1, L (γ s) * (b₁ - b₀)))) *
        Complex.exp (∫ s in (0 : ℝ)..1, L (γ s) * (b₁ - b₀)) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = A b₀ * Complex.exp (∫ s in (0 : ℝ)..1, L (γ s) * (b₁ - b₀)) := by
          rw [hΦ_const]

/-- Global amplitude growth bound from `(i)`:
`‖A b‖ ≤ ‖A b₀‖ * exp(M * ‖b - b₀‖)` for any `b₀, b ∈ S`. -/
lemma amplitude_growth_le_S {S : Set ℂ} (hSc : Convex ℝ S) {M M' : ℝ} {A : ℂ → ℂ}
    (hA : LocalAmp S M M' A) {b₀ b : ℂ}
    (hb₀ : b₀ ∈ S) (hb : b ∈ S) :
    ‖A b‖ ≤ ‖A b₀‖ * Real.exp (M * ‖b - b₀‖) := by
  have heq := amplitude_eq_mul_exp_logDeriv_integral_S hSc hA hb₀ hb
  rw [heq, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  let I : ℂ := ∫ t in (0 : ℝ)..1,
    (deriv A (b₀ + (t : ℂ) * (b - b₀)) / A (b₀ + (t : ℂ) * (b - b₀))) * (b - b₀)
  calc I.re ≤ ‖I‖ := Complex.re_le_norm I
    _ ≤ ∫ t in (0 : ℝ)..1,
        ‖(deriv A (b₀ + (t : ℂ) * (b - b₀)) / A (b₀ + (t : ℂ) * (b - b₀))) * (b - b₀)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, M * ‖b - b₀‖ := by
        have hL_an : AnalyticOnNhd ℂ (fun z => deriv A z / A z) (S) :=
          hA.holo.deriv.div hA.holo hA.nonzero
        have hcont : ContinuousOn (fun t : ℝ =>
            ‖(deriv A (b₀ + (t : ℂ) * (b - b₀)) / A (b₀ + (t : ℂ) * (b - b₀))) * (b - b₀)‖)
            (Icc 0 1) := by
          refine ContinuousOn.norm (ContinuousOn.mul ?_ continuousOn_const)
          exact hL_an.continuousOn.comp (by fun_prop : Continuous fun t : ℝ =>
            b₀ + (t : ℂ) * (b - b₀)).continuousOn fun t ht => segment_mem_S hSc hb₀ hb ht
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
          intervalIntegrable_const fun t ht => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hA.logDeriv_bound _ (segment_mem_S hSc hb₀ hb ht)) (norm_nonneg _)
    _ = M * ‖b - b₀‖ := by simp

private lemma complex_exp_sub_one_sub_id_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ Real.exp ‖w‖ * ‖w‖ ^ 2 / 2 := by
  let g₁ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w) - 1
  let g₀ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w) - 1 - (t : ℂ) * w
  have hg₁_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g₁ (w * Complex.exp ((t : ℂ) * w)) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).mul_const w
    exact (hlin.cexp.sub_const 1).congr_deriv (by ring)
  have hg₀_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g₀ (w * g₁ t) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).mul_const w
    have he := hlin.cexp
    exact ((he.sub_const 1).sub hlin).congr_deriv (by dsimp [g₁]; ring)
  have hb1 : ∀ t ∈ uIcc (0 : ℝ) 1, ‖g₁ t‖ ≤ ‖w‖ * Real.exp ‖w‖ * |t| := fun t ht => by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hftc : g₁ t = ∫ s in (0 : ℝ)..t, w * Complex.exp ((s : ℂ) * w) := by
      have hsub : uIcc 0 t ⊆ uIcc 0 1 := uIcc_subset_uIcc left_mem_uIcc
        ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ ht)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hg₁_d s (hsub hs))
        ((by fun_prop : Continuous fun s : ℝ => w * Complex.exp ((s : ℂ) * w)).intervalIntegrable 0 t)
      simpa [g₁] using h.symm
    rw [hftc]
    have hn := intervalIntegral.norm_integral_le_integral_norm
      (f := fun s : ℝ => w * Complex.exp ((s : ℂ) * w)) (μ := volume) ht.1
    have hm : ∫ s in (0 : ℝ)..t, ‖w * Complex.exp ((s : ℂ) * w)‖ ≤
        ∫ _s in (0 : ℝ)..t, ‖w‖ * Real.exp ‖w‖ := by
      refine intervalIntegral.integral_mono_on ht.1
        ((by fun_prop : Continuous fun s : ℝ => ‖w * Complex.exp ((s : ℂ) * w)‖).intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : ((s : ℂ) * w).re = s * w.re := by simp
      rw [hre]
      have hle : s * w.re ≤ ‖w‖ := by
        calc s * w.re ≤ s * |w.re| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.1
          _ ≤ 1 * ‖w‖ := mul_le_mul (hs.2.trans ht.2) (Complex.abs_re_le_norm w) (abs_nonneg _) zero_le_one
          _ = ‖w‖ := one_mul _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _)
    have hc : ∫ _s in (0 : ℝ)..t, ‖w‖ * Real.exp ‖w‖ = ‖w‖ * Real.exp ‖w‖ * t := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [abs_of_nonneg ht.1]
    exact hn.trans (hm.trans_eq hc)
  have hftc0 : g₀ 1 = ∫ t in (0 : ℝ)..1, w * g₁ t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg₀_d t ht)
      ((by fun_prop : Continuous fun t : ℝ => w * g₁ t).intervalIntegrable 0 1)
    simpa [g₀] using h.symm
  have hn0 : ‖g₀ 1‖ ≤ ∫ t in (0 : ℝ)..1, ‖w * g₁ t‖ := by
    rw [hftc0]
    exact intervalIntegral.norm_integral_le_integral_norm (zero_le_one : (0 : ℝ) ≤ 1)
  have hm0 : ∫ t in (0 : ℝ)..1, ‖w * g₁ t‖ ≤ ∫ t in (0 : ℝ)..1, (‖w‖ ^ 2 * Real.exp ‖w‖) * t := by
    refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      ((by fun_prop : Continuous fun t : ℝ => ‖w * g₁ t‖).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ => (‖w‖ ^ 2 * Real.exp ‖w‖) * t).intervalIntegrable 0 1)
      fun t ht => ?_
    rw [norm_mul]
    have ht1 := hb1 t ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ ht)
    rw [abs_of_nonneg ht.1] at ht1
    calc ‖w‖ * ‖g₁ t‖ ≤ ‖w‖ * (‖w‖ * Real.exp ‖w‖ * t) := mul_le_mul_of_nonneg_left ht1 (norm_nonneg _)
      _ = (‖w‖ ^ 2 * Real.exp ‖w‖) * t := by ring
  have hlin : ∫ t in (0 : ℝ)..1, (‖w‖ ^ 2 * Real.exp ‖w‖) * t = Real.exp ‖w‖ * ‖w‖ ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simpa [g₀] using hn0.trans (hm0.trans_eq hlin)

/-- Order-1 local Taylor expansion of `A(b_x + r dir) / A(b_x)` along a unit-norm direction
`dir` inside `S`, with `|a₁| ≤ M` and remainder `≤ (2 M² + M' / 2) r²` for `M |r| ≤ 1`. -/
lemma amplitude_taylor_order1_S {S : Set ℂ} (hSc : Convex ℝ S) {x M M' : ℝ} {A : ℂ → ℂ}
    (hA : LocalAmp S M M' A) (hbS : bX x ∈ S) {dir : ℂ} (hdir : ‖dir‖ = 1)
    {r : ℝ} (hmem : ∀ t ∈ uIcc 0 r, bX x + (t : ℂ) * dir ∈ S)
    (hMr : M * |r| ≤ 1) :
    let a₁ : ℂ := deriv A (bX x) / A (bX x)
    ‖a₁‖ ≤ M ∧
    ‖A (bX x + (r : ℂ) * dir) / A (bX x) - 1 - a₁ * dir * (r : ℂ)‖ ≤
      (2 * M ^ 2 + M' / 2) * r ^ 2 := by
  let a₁ : ℂ := deriv A (bX x) / A (bX x)
  have ha₁ : ‖a₁‖ ≤ M := hA.logDeriv_bound (bX x) (hbS)
  refine ⟨ha₁, ?_⟩
  let b₁ : ℂ := bX x + (r : ℂ) * dir
  have hb₀ : bX x ∈ S := hbS
  have hb₁ : b₁ ∈ S := hmem r right_mem_uIcc
  let L : ℂ → ℂ := fun z => deriv A z / A z
  have hL_an : AnalyticOnNhd ℂ L (S) := hA.holo.deriv.div hA.holo hA.nonzero
  have hA_eq := amplitude_eq_mul_exp_logDeriv_integral_S hSc hA hb₀ hb₁
  have hAx_ne : A (bX x) ≠ 0 := hA.nonzero (bX x) hb₀
  let I₁ : ℂ := ∫ s in (0 : ℝ)..1, L (bX x + (s : ℂ) * (b₁ - bX x)) * (b₁ - bX x)
  have hdiv : A b₁ / A (bX x) = Complex.exp I₁ := by
    rw [hA_eq, mul_div_cancel_left₀ _ hAx_ne]
  have hI₁_eq : I₁ = ∫ t in (0 : ℝ)..r, L (bX x + (t : ℂ) * dir) * dir := by
    dsimp [I₁, b₁]
    have hsub : bX x + (r : ℂ) * dir - bX x = (r : ℂ) * dir := by ring
    simp_rw [hsub]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hconv : ∫ s in (0 : ℝ)..1, L (bX x + ((r * s : ℝ) : ℂ) * dir) * ((r : ℂ) * dir) =
          r • ∫ s in (0 : ℝ)..1, L (bX x + ((r * s : ℝ) : ℂ) * dir) * dir := by
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [Complex.real_smul]
        ring
      have hcov : ∫ s in (0 : ℝ)..1, L (bX x + ((r * s : ℝ) : ℂ) * dir) * dir =
          r⁻¹ • ∫ t in (0 : ℝ)..r, L (bX x + (t : ℂ) * dir) * dir := by
        simpa [mul_zero, mul_one] using intervalIntegral.integral_comp_mul_left
          (fun t : ℝ => L (bX x + (t : ℂ) * dir) * dir) hr0 (a := 0) (b := 1)
      calc ∫ s in (0 : ℝ)..1, L (bX x + (s : ℂ) * ((r : ℂ) * dir)) * ((r : ℂ) * dir)
          = ∫ s in (0 : ℝ)..1, L (bX x + ((r * s : ℝ) : ℂ) * dir) * ((r : ℂ) * dir) := by
              refine intervalIntegral.integral_congr fun s _ => ?_
              push_cast
              ring_nf
        _ = r • (r⁻¹ • ∫ t in (0 : ℝ)..r, L (bX x + (t : ℂ) * dir) * dir) := by
              rw [hconv, hcov]
        _ = ∫ t in (0 : ℝ)..r, L (bX x + (t : ℂ) * dir) * dir := smul_inv_smul₀ hr0 _
  have hI₁_norm : ‖I₁‖ ≤ M * |r| := by
    rw [hI₁_eq]
    have hn := intervalIntegral.norm_integral_le_abs_integral_norm
      (f := fun t => L (bX x + (t : ℂ) * dir) * dir) (μ := volume) (a := 0) (b := r)
    have h_abs_int : |∫ t in (0 : ℝ)..r, ‖L (bX x + (t : ℂ) * dir) * dir‖| ≤ M * |r| := by
      have hle : ∀ t ∈ uIcc 0 r, ‖L (bX x + (t : ℂ) * dir) * dir‖ ≤ M := fun t ht => by
        rw [norm_mul, hdir, mul_one]
        exact hA.logDeriv_bound _ (hmem t ht)
      have hcont : ContinuousOn (fun t : ℝ => ‖L (bX x + (t : ℂ) * dir) * dir‖) (uIcc 0 r) := by
        refine ContinuousOn.norm (ContinuousOn.mul ?_ continuousOn_const)
        exact hL_an.continuousOn.comp (by fun_prop : Continuous fun t : ℝ =>
          bX x + (t : ℂ) * dir).continuousOn fun t ht => hmem t ht
      rcases le_total 0 r with hr0 | hr0
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hr0 fun _ _ => norm_nonneg _),
          abs_of_nonneg hr0]
        have hi := intervalIntegral.integral_mono_on hr0 hcont.intervalIntegrable
          (intervalIntegrable_const (μ := volume)) fun t ht => hle t ((Set.uIcc_of_le hr0).symm ▸ ht)
        simpa [smul_eq_mul, mul_comm] using hi
      · rw [intervalIntegral.integral_symm r 0, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hr0 fun _ _ => norm_nonneg _),
          abs_of_nonpos hr0]
        have hi := intervalIntegral.integral_mono_on hr0 (hcont.mono (by rw [uIcc_comm])).intervalIntegrable
          (intervalIntegrable_const (μ := volume)) fun t ht => hle t ((Set.uIcc_of_ge hr0).symm ▸ ht)
        simpa [smul_eq_mul, mul_comm, sub_eq_add_neg] using hi
    exact hn.trans h_abs_int
  have hI₁_lin : ‖I₁ - a₁ * dir * (r : ℂ)‖ ≤ M' * r ^ 2 / 2 := by
    rw [hI₁_eq]
    have h_diff_eq : (∫ t in (0 : ℝ)..r, L (bX x + (t : ℂ) * dir) * dir) - a₁ * dir * (r : ℂ) =
        ∫ t in (0 : ℝ)..r, (L (bX x + (t : ℂ) * dir) - L (bX x)) * dir := by
      have hconst : ∫ _t in (0 : ℝ)..r, a₁ * dir = a₁ * dir * (r : ℂ) := by
        simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        ring
      have hint1 : IntervalIntegrable (fun t : ℝ => L (bX x + (t : ℂ) * dir) * dir) volume 0 r := by
        refine (ContinuousOn.mul (hL_an.continuousOn.comp (by fun_prop : Continuous fun t : ℝ =>
          bX x + (t : ℂ) * dir).continuousOn fun t ht => hmem t ht)
          continuousOn_const).intervalIntegrable
      have hint2 : IntervalIntegrable (fun _ : ℝ => a₁ * dir) volume 0 r := intervalIntegrable_const
      rw [← hconst, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [L, a₁]
      ring
    rw [h_diff_eq]
    have hL_diff : ∀ t ∈ uIcc 0 r, ‖L (bX x + (t : ℂ) * dir) - L (bX x)‖ ≤ M' * |t| := fun t ht => by
      have hsub : uIcc 0 t ⊆ uIcc 0 r := uIcc_subset_uIcc left_mem_uIcc ht
      have hftc : L (bX x + (t : ℂ) * dir) - L (bX x) =
          ∫ s in (0 : ℝ)..t, deriv L (bX x + (s : ℂ) * dir) * dir := by
        have hd : ∀ s ∈ uIcc 0 t,
            HasDerivAt (fun u : ℝ => L (bX x + (u : ℂ) * dir))
              (deriv L (bX x + (s : ℂ) * dir) * dir) s := fun s hs => by
          have hc := (hL_an _ (hmem s (hsub hs))).differentiableAt.hasDerivAt
          have hl : HasDerivAt (fun u : ℝ => bX x + (u : ℂ) * dir) dir s := by
            have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const dir).const_add (bX x)
            simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h1
            exact h1
          exact hc.comp s hl
        have hcont_d : ContinuousOn (fun s : ℝ => deriv L (bX x + (s : ℂ) * dir) * dir) (uIcc 0 t) := by
          refine ContinuousOn.mul ?_ continuousOn_const
          exact hL_an.deriv.continuousOn.comp (by fun_prop : Continuous fun s : ℝ =>
            bX x + (s : ℂ) * dir).continuousOn fun s hs => hmem s (hsub hs)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_d.intervalIntegrable
        simpa using h.symm
      rw [hftc]
      have hle : ∀ s ∈ uIcc 0 t, ‖deriv L (bX x + (s : ℂ) * dir) * dir‖ ≤ M' := fun s hs => by
        rw [norm_mul, hdir, mul_one]
        exact hA.logDeriv2_bound _ (hmem s (hsub hs))
      have hcont_n : ContinuousOn (fun s : ℝ => ‖deriv L (bX x + (s : ℂ) * dir) * dir‖) (uIcc 0 t) := by
        refine ContinuousOn.norm (ContinuousOn.mul ?_ continuousOn_const)
        exact hL_an.deriv.continuousOn.comp (by fun_prop : Continuous fun s : ℝ =>
          bX x + (s : ℂ) * dir).continuousOn fun s hs => hmem s (hsub hs)
      rcases le_total 0 t with ht0 | ht0
      · have hn := intervalIntegral.norm_integral_le_integral_norm
          (f := fun s : ℝ => deriv L (bX x + (s : ℂ) * dir) * dir) (μ := volume) ht0
        rw [abs_of_nonneg ht0]
        have hi := intervalIntegral.integral_mono_on ht0 hcont_n.intervalIntegrable
          (intervalIntegrable_const (μ := volume)) fun s hs => hle s ((Set.uIcc_of_le ht0).symm ▸ hs)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
        exact hn.trans (hi.trans_eq (mul_comm _ _))
      · have hsym : ∫ s in (0 : ℝ)..t, deriv L (bX x + (s : ℂ) * dir) * dir =
            -∫ s in t..(0 : ℝ), deriv L (bX x + (s : ℂ) * dir) * dir :=
          intervalIntegral.integral_symm t 0
        rw [hsym, norm_neg, abs_of_nonpos ht0]
        have hn := intervalIntegral.norm_integral_le_integral_norm
          (f := fun s : ℝ => deriv L (bX x + (s : ℂ) * dir) * dir) (μ := volume) ht0
        have hi := intervalIntegral.integral_mono_on ht0 (hcont_n.mono (by rw [uIcc_comm])).intervalIntegrable
          (intervalIntegrable_const (μ := volume)) fun s hs => hle s ((Set.uIcc_of_ge ht0).symm ▸ hs)
        simp only [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hi
        exact hn.trans (hi.trans_eq (mul_comm _ _))
    have hcont : ContinuousOn (fun t : ℝ => ‖(L (bX x + (t : ℂ) * dir) - L (bX x)) * dir‖)
        (uIcc 0 r) := by
      refine ContinuousOn.norm (ContinuousOn.mul ((ContinuousOn.sub ?_ continuousOn_const)) continuousOn_const)
      exact hL_an.continuousOn.comp (by fun_prop : Continuous fun t : ℝ =>
        bX x + (t : ℂ) * dir).continuousOn fun t ht => hmem t ht
    rcases le_total 0 r with hr0 | hr0
    · have hn := intervalIntegral.norm_integral_le_integral_norm
        (f := fun t => (L (bX x + (t : ℂ) * dir) - L (bX x)) * dir) (μ := volume) hr0
      have hi := intervalIntegral.integral_mono_on hr0 hcont.intervalIntegrable
        ((by fun_prop : Continuous fun t : ℝ => M' * t).intervalIntegrable (μ := volume) 0 r) fun t ht => by
          rw [norm_mul, hdir, mul_one]
          have h1 := hL_diff t ((Set.uIcc_of_le hr0).symm ▸ ht)
          rwa [abs_of_nonneg ht.1] at h1
      have hl : ∫ t in (0 : ℝ)..r, M' * t = M' * r ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      exact hn.trans (hi.trans_eq hl)
    · have hsym : ∫ t in (0 : ℝ)..r, (L (bX x + (t : ℂ) * dir) - L (bX x)) * dir =
          -∫ t in r..(0 : ℝ), (L (bX x + (t : ℂ) * dir) - L (bX x)) * dir :=
        intervalIntegral.integral_symm r 0
      rw [hsym, norm_neg]
      have hn := intervalIntegral.norm_integral_le_integral_norm
        (f := fun t => (L (bX x + (t : ℂ) * dir) - L (bX x)) * dir) (μ := volume) hr0
      have hi := intervalIntegral.integral_mono_on hr0 (hcont.mono (by rw [uIcc_comm])).intervalIntegrable
        ((by fun_prop : Continuous fun t : ℝ => M' * (-t)).intervalIntegrable (μ := volume) r 0) fun t ht => by
          rw [norm_mul, hdir, mul_one]
          have h1 := hL_diff t ((Set.uIcc_of_ge hr0).symm ▸ ht)
          rwa [abs_of_nonpos ht.2] at h1
      have hl : ∫ t in r..0, M' * (-t) = M' * r ^ 2 / 2 := by
        have hc := intervalIntegral.integral_comp_neg (a := r) (b := 0) (fun t : ℝ => M' * t)
        simp only [neg_zero] at hc
        rw [hc, intervalIntegral.integral_const_mul, integral_id]
        ring
      exact hn.trans (hi.trans_eq hl)
  have hexp_bd : ‖Complex.exp I₁ - 1 - I₁‖ ≤ 2 * M ^ 2 * r ^ 2 := by
    have h1 := complex_exp_sub_one_sub_id_le I₁
    have h_e : Real.exp ‖I₁‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr (hI₁_norm.trans hMr)
    have h_e4 : Real.exp 1 / 2 ≤ 2 := by
      have := Real.exp_one_lt_d9
      linarith
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hA.logDeriv_bound (bX x) hbS)
    have hsq : ‖I₁‖ ^ 2 ≤ (M * |r|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hI₁_norm 2
    have hsq_eq : (M * |r|) ^ 2 = M ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
    rw [hsq_eq] at hsq
    calc ‖Complex.exp I₁ - 1 - I₁‖
        ≤ Real.exp ‖I₁‖ * ‖I₁‖ ^ 2 / 2 := h1
      _ = (Real.exp ‖I₁‖ / 2) * ‖I₁‖ ^ 2 := by ring
      _ ≤ (Real.exp 1 / 2) * (M ^ 2 * r ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right h_e (by norm_num)) hsq (by positivity) (by positivity)
      _ ≤ 2 * (M ^ 2 * r ^ 2) :=
          mul_le_mul_of_nonneg_right h_e4 (by positivity)
      _ = 2 * M ^ 2 * r ^ 2 := by ring
  rw [hdiv]
  calc ‖Complex.exp I₁ - 1 - a₁ * dir * (r : ℂ)‖
      = ‖(Complex.exp I₁ - 1 - I₁) + (I₁ - a₁ * dir * (r : ℂ))‖ := by congr 1; ring
    _ ≤ ‖Complex.exp I₁ - 1 - I₁‖ + ‖I₁ - a₁ * dir * (r : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 * M ^ 2 * r ^ 2 + M' * r ^ 2 / 2 := add_le_add hexp_bd hI₁_lin
    _ = (2 * M ^ 2 + M' / 2) * r ^ 2 := by ring

private lemma complex_exp_sub_one_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ Real.exp (max 0 w.re) * ‖w‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w)
  have hg_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (w * Complex.exp ((t : ℂ) * w)) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
      exact h
    exact (hlin.cexp).congr_deriv (by ring)
  have hftc : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_d
      ((by fun_prop : Continuous fun t : ℝ => w * Complex.exp ((t : ℂ) * w)).intervalIntegrable
        (μ := volume) 0 1)
    simpa [g] using h.symm
  rw [hftc]
  have hn := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t : ℝ => w * Complex.exp ((t : ℂ) * w)) (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
  have hm : ∫ t in (0 : ℝ)..1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤
      ∫ _t in (0 : ℝ)..1, Real.exp (max 0 w.re) * ‖w‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ => ‖w * Complex.exp ((t : ℂ) * w)‖).intervalIntegrable
        (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume)) fun t ht => ?_
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    have hle : t * w.re ≤ max 0 w.re := by
      calc t * w.re ≤ t * max 0 w.re := mul_le_mul_of_nonneg_left (le_max_right 0 w.re) ht.1
        _ ≤ 1 * max 0 w.re := mul_le_mul_of_nonneg_right ht.2 (le_max_left 0 w.re)
        _ = max 0 w.re := one_mul _
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg w)).trans_eq (mul_comm _ _)
  have hc : ∫ _t in (0 : ℝ)..1, Real.exp (max 0 w.re) * ‖w‖ = Real.exp (max 0 w.re) * ‖w‖ := by
    simp
  exact hn.trans (hm.trans_eq hc)

private lemma complex_exp_sub_one_sub_id_le' (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ Real.exp (max 0 w.re) * ‖w‖ ^ 2 / 2 := by
  let g₁ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w) - 1
  let g₀ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w) - 1 - (t : ℂ) * w
  have hg₀_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g₀ (w * g₁ t) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
      exact h
    exact ((hlin.cexp.sub_const 1).sub hlin).congr_deriv (by dsimp [g₁]; ring)
  have hftc : Complex.exp w - 1 - w = ∫ t in (0 : ℝ)..1, w * g₁ t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg₀_d
      ((by fun_prop : Continuous fun t : ℝ => w * g₁ t).intervalIntegrable (μ := volume) 0 1)
    simpa [g₀] using h.symm
  rw [hftc]
  have hn := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t : ℝ => w * g₁ t) (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
  have hm : ∫ t in (0 : ℝ)..1, ‖w * g₁ t‖ ≤
      ∫ t in (0 : ℝ)..1, (Real.exp (max 0 w.re) * ‖w‖ ^ 2) * t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ => ‖w * g₁ t‖).intervalIntegrable (μ := volume) 0 1)
      ((by fun_prop : Continuous fun t : ℝ => (Real.exp (max 0 w.re) * ‖w‖ ^ 2) * t).intervalIntegrable
        (μ := volume) 0 1)
      fun t ht => ?_
    rw [norm_mul]
    have hg1 : ‖g₁ t‖ ≤ Real.exp (max 0 w.re) * (t * ‖w‖) := by
      have h1 := complex_exp_sub_one_le ((t : ℂ) * w)
      have hmax : max 0 ((t : ℂ) * w).re ≤ max 0 w.re := by
        rw [Complex.re_ofReal_mul]
        apply max_le (le_max_left 0 w.re)
        calc t * w.re ≤ t * max 0 w.re := mul_le_mul_of_nonneg_left (le_max_right 0 w.re) ht.1
          _ ≤ 1 * max 0 w.re := mul_le_mul_of_nonneg_right ht.2 (le_max_left 0 w.re)
          _ = max 0 w.re := one_mul _
      calc ‖g₁ t‖ ≤ Real.exp (max 0 ((t : ℂ) * w).re) * ‖(t : ℂ) * w‖ := h1
        _ ≤ Real.exp (max 0 w.re) * (t * ‖w‖) := by
            refine mul_le_mul (Real.exp_le_exp.mpr hmax) ?_ (norm_nonneg _) (Real.exp_pos _).le
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc ‖w‖ * ‖g₁ t‖ ≤ ‖w‖ * (Real.exp (max 0 w.re) * (t * ‖w‖)) :=
        mul_le_mul_of_nonneg_left hg1 (norm_nonneg w)
      _ = (Real.exp (max 0 w.re) * ‖w‖ ^ 2) * t := by ring
  have hl : ∫ t in (0 : ℝ)..1, (Real.exp (max 0 w.re) * ‖w‖ ^ 2) * t =
      Real.exp (max 0 w.re) * ‖w‖ ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hn.trans (hm.trans_eq hl)


/-- `(SD.7) + (SD.9)`: Asymptotic evaluation of `localPosIntegral` relative to
`‖A(b_x)‖ √(2π / (n α_x))`. -/
lemma localPosIntegral_asymp_S {δ C₃ C₄ M M' : ℝ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    ∃ N_loc C_loc : ℝ, 1 ≤ N_loc ∧ 0 ≤ C_loc ∧
      ∀ {S : Set ℂ} {Φ₀ : ℂ → ℂ} {x n : ℝ} {A : ℂ → ℂ},
        xiStar < x → 0 < n → N_loc ≤ n * mX x ^ 3 →
        EdgePhaseData δ C₃ C₄ Φ₀ →
        Convex ℝ S → bX x ∈ S →
        (∀ r : ℝ, |r| ≤ saddleLength δ C₃ M M' x →
          bX x + (r : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) ∈ S) →
        LocalAmp S M M' A →
        let dir := Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))
        let S₀ := Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * A (bX x) *
          Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x)) * dir
        ‖localPosIntegral Φ₀ x n δ C₃ M M' A -
          S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ)‖ ≤
          ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (C_loc / (n * mX x ^ 3)) := by
  obtain ⟨c_core, hc_core_pos, h_core_exp⟩ := core_exponent_lower (M := M) (M' := M') hδ hC₃
  obtain ⟨C_tail, hC_tail_nn, hC_tail_bd⟩ :=
    exp_neg_rpow_mul_pow_le_inv (c := c_core / 6) (p := 1 / 3) (by positivity) (by norm_num) 0
  let C_rem : ℝ := √(3 / 2) *
    (3 * (4 * M ^ 2 + M') / 2 +
      27 * (Real.exp 1 * C₄ / 24 + M * C₃ / 6) / 4 +
      405 * (Real.exp 2 * C₃ ^ 2 / 72) / 8)
  let C_loc : ℝ := (2 * Real.exp 1 * √3 + √2) * C_tail + C_rem
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  have hC_loc_nn : 0 ≤ C_loc := by positivity
  refine ⟨1, C_loc, le_rfl, hC_loc_nn, fun {S Φ₀ x n A} hx hn hnm hΦ hSc hbS hdiagS hA => ?_⟩
  let dir : ℂ := Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))
  let S₀ : ℂ := Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * A (bX x) *
    Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x)) * dir
  let ℓ : ℝ := saddleLength δ C₃ M M' x
  let r₁ : ℝ := coreThreshold δ C₃ M M' n x
  have hℓ_le : ℓ ≤ √2 * δ := saddleLength_le_sqrt2_mul_delta hδ hx
  have hr₁_nn : 0 ≤ r₁ := coreThreshold_nonneg hδ hx hn hC₃
  have hr₁_le : r₁ ≤ ℓ := coreThreshold_le_saddleLength
  have hℓ_nn : 0 ≤ ℓ := hr₁_nn.trans hr₁_le
  have ha_pos : 0 < alphaX x := alphaX_pos hx
  have hm_pos : 0 < mX x := mX_pos hx
  have hm_le_one : mX x ≤ 1 := mX_le_one x
  have hm_le_alpha : mX x ≤ alphaX x := mX_le_alphaX x
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp [dir]
    rw [show -Complex.I * (Real.pi / 4 : ℂ) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hS₀_norm : ‖S₀‖ = ‖A (bX x)‖ := by
    dsimp [S₀]
    have hn1 : ‖Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))‖ = 1 := hdir_norm
    have hn2 : ‖Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((n : ℂ) * phiX Φ₀ x (bX x)).re = 0 := by
        simp [bX, phiX_re_edge hΦ x (edgeV x)]
      rw [hre, Real.exp_zero]
    rw [norm_mul, norm_mul, norm_mul, hn1, one_mul, hn2, mul_one, mul_one]
  let g : ℝ → ℂ := fun r => saddleIntegrand Φ₀ x n A (bX x + (r : ℂ) * dir) * dir
  have hmem_loc : ∀ r ∈ Icc (-ℓ) ℓ, bX x + (r : ℂ) * dir ∈ edgeStrip δ := fun r hr => by
    change |(bX x + (r : ℂ) * dir).im - 1 / 2| ≤ δ
    have hdir_im : dir.im = -(√2 / 2) := by
      dsimp [dir]
      rw [show -Complex.I * (Real.pi / 4 : ℂ) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re]
      simp [neg_div, Real.sin_neg, Real.sin_pi_div_four]
    have him : (bX x + (r : ℂ) * dir).im - 1 / 2 = -(r * (√2 / 2)) := by
      dsimp [bX]
      simp [hdir_im]
    rw [him, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √2 / 2)]
    have h1 : |r| ≤ ℓ := abs_le.mpr hr
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc |r| * (√2 / 2) ≤ ℓ * (√2 / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (√2 * δ) * (√2 / 2) := mul_le_mul_of_nonneg_right hℓ_le (by positivity)
      _ = δ := by field_simp [hs]; rw [hsq]
  have hmemS : ∀ r ∈ Icc (-ℓ) ℓ, bX x + (r : ℂ) * dir ∈ S := fun r hr => hdiagS r (abs_le.mpr hr)
  have hg_cont : ContinuousOn g (Icc (-ℓ) ℓ) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    dsimp [saddleIntegrand]
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (hA.holo.continuousOn.comp (by fun_prop) hmemS)) ?_
    exact Complex.continuous_exp.continuousOn.comp
      (continuousOn_const.mul ((phiX_analyticOnNhd hΦ x).continuousOn.comp (by fun_prop) hmem_loc))
      fun _ _ => mem_univ _
  have hint_all : IntervalIntegrable g volume (-ℓ) ℓ :=
    (hg_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hint_neg : IntervalIntegrable g volume (-ℓ) (-r₁) :=
    hint_all.mono_set (by
      simpa [Set.uIcc_of_le (by linarith : -ℓ ≤ -r₁), Set.uIcc_of_le (by linarith : -ℓ ≤ ℓ)]
        using Icc_subset_Icc le_rfl (by linarith))
  have hint_core : IntervalIntegrable g volume (-r₁) r₁ :=
    hint_all.mono_set (by
      simpa [Set.uIcc_of_le (by linarith : -r₁ ≤ r₁), Set.uIcc_of_le (by linarith : -ℓ ≤ ℓ)]
        using Icc_subset_Icc (by linarith : -ℓ ≤ -r₁) hr₁_le)
  have hint_pos : IntervalIntegrable g volume r₁ ℓ :=
    hint_all.mono_set (by
      simpa [Set.uIcc_of_le hr₁_le, Set.uIcc_of_le (by linarith : -ℓ ≤ ℓ)]
        using Icc_subset_Icc (by linarith : -ℓ ≤ r₁) le_rfl)
  have hsplit : localPosIntegral Φ₀ x n δ C₃ M M' A =
      (∫ r in (-ℓ)..(-r₁), g r) + (∫ r in (-r₁)..r₁, g r) + (∫ r in r₁..ℓ, g r) := by
    change (∫ r in (-ℓ)..ℓ, g r) = _
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_neg hint_core
    have hint_left : IntervalIntegrable g volume (-ℓ) r₁ := hint_neg.trans hint_core
    have h2 := intervalIntegral.integral_add_adjacent_intervals hint_left hint_pos
    rw [← h2, ← h1]
  have h_ann_bd : ∀ r ∈ Icc (-ℓ) ℓ,
      ‖g r‖ ≤ Real.exp 1 * ‖A (bX x)‖ * Real.exp (-(n * alphaX x / 3) * r ^ 2) := fun r hr => by
    have hMℓ : M * |r| ≤ 1 := by
      have hdM : M * saddleScaleD δ C₃ M M' ≤ 1 := saddleScaleD_mul_M_le_one hM
      calc M * |r| ≤ M * ℓ := mul_le_mul_of_nonneg_left (abs_le.mpr hr) hM
        _ = (M * saddleScaleD δ C₃ M M') * mX x := by dsimp [ℓ, saddleLength]; ring
        _ ≤ 1 * 1 := mul_le_mul hdM hm_le_one hm_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hC₃r : C₃ * |r| ≤ alphaX x := by
      have hdC : C₃ * saddleScaleD δ C₃ M M' ≤ 1 := saddleScaleD_mul_C3_le_one hC₃
      calc C₃ * |r| ≤ C₃ * ℓ := mul_le_mul_of_nonneg_left (abs_le.mpr hr) hC₃
        _ = (C₃ * saddleScaleD δ C₃ M M') * mX x := by dsimp [ℓ, saddleLength]; ring
        _ ≤ 1 * alphaX x := mul_le_mul hdC hm_le_alpha hm_pos.le zero_le_one
        _ = alphaX x := one_mul _
    have hA_bd := amplitude_growth_le_S hSc hA hbS (hmemS r hr)
    have hnorm_diff : ‖bX x + (r : ℂ) * dir - bX x‖ = |r| := by
      rw [add_sub_cancel_left, norm_mul, hdir_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hphi_re := phiX_local_re_le hΦ hδ.le hx
      ((abs_le.mpr hr).trans hℓ_le) hC₃r
    have hnorm_g : ‖g r‖ = ‖A (bX x + (r : ℂ) * dir)‖ *
        Real.exp (n * (phiX Φ₀ x (bX x + (r : ℂ) * dir)).re) := by
      dsimp [g, saddleIntegrand]
      rw [norm_mul, norm_mul, norm_mul, hdir_norm, one_mul, mul_one, Complex.norm_exp]
      simp
    have hphi_sub : (phiX Φ₀ x (bX x + (r : ℂ) * dir)).re =
        (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x)).re := by
      rw [Complex.sub_re]
      dsimp [bX]
      rw [phiX_re_edge hΦ x (edgeV x), sub_zero]
    rw [hnorm_diff] at hA_bd
    rw [hnorm_g]
    calc ‖A (bX x + (r : ℂ) * dir)‖ * Real.exp (n * (phiX Φ₀ x (bX x + (r : ℂ) * dir)).re)
        ≤ (‖A (bX x)‖ * Real.exp (M * |r|)) *
            Real.exp (n * (-alphaX x * r ^ 2 / 3)) := by
          refine mul_le_mul hA_bd ?_ (Real.exp_pos _).le (by positivity)
          rw [hphi_sub]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hphi_re hn.le)
      _ ≤ (‖A (bX x)‖ * Real.exp 1) * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hMℓ) (norm_nonneg _))
            (le_of_eq (congrArg Real.exp (by ring))) (Real.exp_pos _).le (by positivity)
      _ = Real.exp 1 * ‖A (bX x)‖ * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by ring
  have h_ann_pos : ‖∫ r in r₁..ℓ, g r‖ ≤
      ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) *
        (Real.exp 1 * √3 * C_tail / (n * mX x ^ 3)) := by
    have hn_le := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) hr₁_le
    have hm_le : ∫ r in r₁..ℓ, ‖g r‖ ≤
        ∫ r in r₁..ℓ, (Real.exp 1 * ‖A (bX x)‖) * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      refine intervalIntegral.integral_mono_on hr₁_le
        (hint_pos.norm)
        ((by fun_prop : Continuous fun r : ℝ =>
          (Real.exp 1 * ‖A (bX x)‖) * Real.exp (-(n * alphaX x / 3) * r ^ 2)).intervalIntegrable
          (μ := volume) r₁ ℓ)
        fun r hr => ?_
      exact h_ann_bd r ⟨(by linarith : -ℓ ≤ r₁).trans hr.1, hr.2⟩
    rw [intervalIntegral.integral_const_mul] at hm_le
    have hg_ann := gauss_annulus_integral_le (a := n * alphaX x / 3)
      (by positivity) hr₁_nn hr₁_le
    have h_exp_c : Real.exp (-(n * alphaX x / 3) * r₁ ^ 2 / 2) ≤
        Real.exp (-(c_core / 6) * (n * mX x ^ 3) ^ (1 / 3 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := h_core_exp hx hn hnm
      linarith
    have h_tail_inv : Real.exp (-(c_core / 6) * (n * mX x ^ 3) ^ (1 / 3 : ℝ)) ≤
        C_tail / (n * mX x ^ 3) := by
      simpa using hC_tail_bd (n * mX x ^ 3) hnm
    have h_sqrt3 : √(2 * Real.pi / (n * alphaX x / 3)) =
        √3 * √(2 * Real.pi / (n * alphaX x)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    calc ‖∫ r in r₁..ℓ, g r‖
        ≤ (Real.exp 1 * ‖A (bX x)‖) * ∫ r in r₁..ℓ, Real.exp (-(n * alphaX x / 3) * r ^ 2) :=
          hn_le.trans hm_le
      _ ≤ (Real.exp 1 * ‖A (bX x)‖) *
            (Real.exp (-(n * alphaX x / 3) * r₁ ^ 2 / 2) *
              √(2 * Real.pi / (n * alphaX x / 3))) := by
          gcongr
      _ ≤ (Real.exp 1 * ‖A (bX x)‖) *
            ((C_tail / (n * mX x ^ 3)) * (√3 * √(2 * Real.pi / (n * alphaX x)))) := by
          rw [h_sqrt3]
          gcongr
          exact h_exp_c.trans h_tail_inv
      _ = ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) *
            (Real.exp 1 * √3 * C_tail / (n * mX x ^ 3)) := by ring
  have h_ann_neg : ‖∫ r in (-ℓ)..(-r₁), g r‖ ≤
      ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) *
        (Real.exp 1 * √3 * C_tail / (n * mX x ^ 3)) := by
    have hn_le := intervalIntegral.norm_integral_le_integral_norm
      (f := g) (μ := volume) (by linarith : -ℓ ≤ -r₁)
    have hm_le : ∫ r in (-ℓ)..(-r₁), ‖g r‖ ≤
        ∫ r in (-ℓ)..(-r₁), (Real.exp 1 * ‖A (bX x)‖) * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith : -ℓ ≤ -r₁)
        (hint_neg.norm)
        ((by fun_prop : Continuous fun r : ℝ =>
          (Real.exp 1 * ‖A (bX x)‖) * Real.exp (-(n * alphaX x / 3) * r ^ 2)).intervalIntegrable
          (μ := volume) (-ℓ) (-r₁))
        fun r hr => ?_
      exact h_ann_bd r ⟨hr.1, hr.2.trans (by linarith : -r₁ ≤ ℓ)⟩
    rw [intervalIntegral.integral_const_mul] at hm_le
    have hg_ann := gauss_annulus_integral_neg_le (a := n * alphaX x / 3)
      (by positivity) hr₁_nn hr₁_le
    have h_exp_c : Real.exp (-(n * alphaX x / 3) * r₁ ^ 2 / 2) ≤
        Real.exp (-(c_core / 6) * (n * mX x ^ 3) ^ (1 / 3 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := h_core_exp hx hn hnm
      linarith
    have h_tail_inv : Real.exp (-(c_core / 6) * (n * mX x ^ 3) ^ (1 / 3 : ℝ)) ≤
        C_tail / (n * mX x ^ 3) := by
      simpa using hC_tail_bd (n * mX x ^ 3) hnm
    have h_sqrt3 : √(2 * Real.pi / (n * alphaX x / 3)) =
        √3 * √(2 * Real.pi / (n * alphaX x)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    calc ‖∫ r in (-ℓ)..(-r₁), g r‖
        ≤ (Real.exp 1 * ‖A (bX x)‖) * ∫ r in (-ℓ)..(-r₁), Real.exp (-(n * alphaX x / 3) * r ^ 2) :=
          hn_le.trans hm_le
      _ ≤ (Real.exp 1 * ‖A (bX x)‖) *
            (Real.exp (-(n * alphaX x / 3) * r₁ ^ 2 / 2) *
              √(2 * Real.pi / (n * alphaX x / 3))) := by
          gcongr
      _ ≤ (Real.exp 1 * ‖A (bX x)‖) *
            ((C_tail / (n * mX x ^ 3)) * (√3 * √(2 * Real.pi / (n * alphaX x)))) := by
          rw [h_sqrt3]
          gcongr
          exact h_exp_c.trans h_tail_inv
      _ = ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) *
            (Real.exp 1 * √3 * C_tail / (n * mX x ^ 3)) := by ring
  -- Core integral `∫_{-r₁}^{r₁} g(r) dr`
  let a₁ : ℂ := deriv A (bX x) / A (bX x)
  let c₁ : ℂ := a₁ * dir
  let c₃ : ℂ := (n : ℂ) * ((1 / 6 : ℂ) * iteratedDeriv 3 Φ₀ (bX x) * dir ^ 3)
  let gaussReal : ℝ → ℝ := fun r => Real.exp (-(n * alphaX x / 2) * r ^ 2)
  let E : ℝ → ℂ := fun r =>
    g r - S₀ * (1 + c₁ * (r : ℂ) + c₃ * (r : ℂ) ^ 3) * (gaussReal r : ℂ)
  have hE_int : IntervalIntegrable E volume (-r₁) r₁ := by
    refine hint_core.sub ?_
    exact (by fun_prop : Continuous fun r : ℝ =>
      S₀ * (1 + c₁ * (r : ℂ) + c₃ * (r : ℂ) ^ 3) * (gaussReal r : ℂ)).intervalIntegrable
      (μ := volume) (-r₁) r₁
  have hc₁_bd : ‖c₁‖ ≤ M := by
    dsimp [c₁, a₁]
    rw [norm_mul, hdir_norm, mul_one]
    exact hA.logDeriv_bound (bX x) hbS
  have hc₃_bd : ‖c₃‖ ≤ n * C₃ / 6 := by
    dsimp [c₃]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hdir_norm, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hn.le]
    have h16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
    have hd3 := hΦ.deriv3_bound (bX x) (bX_mem_edgeStrip hδ.le x)
    rw [h16]
    calc n * (1 / 6 * ‖iteratedDeriv 3 Φ₀ (bX x)‖)
        ≤ n * (1 / 6 * C₃) := by gcongr
      _ = n * C₃ / 6 := by ring
  let K₂ : ℝ := ‖A (bX x)‖ * (4 * M ^ 2 + M')
  let K₄ : ℝ := ‖A (bX x)‖ * (Real.exp 1 * n * C₄ / 24 + M * n * C₃ / 6)
  let K₆ : ℝ := ‖A (bX x)‖ * (Real.exp 2 * n ^ 2 * C₃ ^ 2 / 72)
  have h_core_pt : ∀ r ∈ Icc (-r₁) r₁,
      ‖E r‖ ≤ (K₂ * r ^ 2 + K₄ * r ^ 4 + K₆ * r ^ 6) *
        Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
    intro r hr
    have hr_ℓ : r ∈ Icc (-ℓ) ℓ := ⟨(by linarith : -ℓ ≤ -r₁).trans hr.1, hr.2.trans hr₁_le⟩
    have hr_abs : |r| ≤ r₁ := abs_le.mpr hr
    have hr_le_d : |r| ≤ √2 * δ := (hr_abs.trans hr₁_le).trans hℓ_le
    have hMℓ : M * |r| ≤ 1 := by
      have hdM : M * saddleScaleD δ C₃ M M' ≤ 1 := saddleScaleD_mul_M_le_one hM
      calc M * |r| ≤ M * ℓ := mul_le_mul_of_nonneg_left (abs_le.mpr hr_ℓ) hM
        _ = (M * saddleScaleD δ C₃ M M') * mX x := by dsimp [ℓ, saddleLength]; ring
        _ ≤ 1 * 1 := mul_le_mul hdM hm_le_one hm_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hC₃r : C₃ * |r| ≤ alphaX x := by
      have hdC : C₃ * saddleScaleD δ C₃ M M' ≤ 1 := saddleScaleD_mul_C3_le_one hC₃
      calc C₃ * |r| ≤ C₃ * ℓ := mul_le_mul_of_nonneg_left (abs_le.mpr hr_ℓ) hC₃
        _ = (C₃ * saddleScaleD δ C₃ M M') * mX x := by dsimp [ℓ, saddleLength]; ring
        _ ≤ 1 * alphaX x := mul_le_mul hdC hm_le_alpha hm_pos.le zero_le_one
        _ = alphaX x := one_mul _
    have hmem_seg : ∀ t ∈ uIcc 0 r, bX x + (t : ℂ) * dir ∈ S := fun t ht => by
      have ht_bd : |t| ≤ |r| := by
        rcases le_total 0 r with hr0 | hr0
        · rw [Set.uIcc_of_le hr0] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg hr0]
          exact ht.2
        · rw [Set.uIcc_of_ge hr0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hr0]
          linarith [ht.1]
      have ht_icc : t ∈ Icc (-ℓ) ℓ :=
        abs_le.mp (ht_bd.trans (abs_le.mpr hr_ℓ))
      exact hmemS t ht_icc
    have hA_tay := amplitude_taylor_order1_S hSc hA hbS hdir_norm hmem_seg hMℓ
    have hA_growth := amplitude_growth_le_S hSc hA hbS (hmemS r hr_ℓ)
    have hnorm_diff : ‖bX x + (r : ℂ) * dir - bX x‖ = |r| := by
      rw [add_sub_cancel_left, norm_mul, hdir_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hAx_ne : A (bX x) ≠ 0 := hA.nonzero (bX x) hbS
    have hA_ratio_bd : ‖A (bX x + (r : ℂ) * dir) / A (bX x)‖ ≤ Real.exp 1 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hAx_ne)]
      rw [hnorm_diff] at hA_growth
      calc ‖A (bX x + (r : ℂ) * dir)‖ ≤ ‖A (bX x)‖ * Real.exp (M * |r|) := hA_growth
        _ ≤ ‖A (bX x)‖ * Real.exp 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hMℓ) (norm_nonneg _)
        _ = Real.exp 1 * ‖A (bX x)‖ := mul_comm _ _
    let ω₃ : ℂ := c₃ * (r : ℂ) ^ 3
    let q : ℂ := ((-(n * alphaX x / 2) * r ^ 2 : ℝ) : ℂ)
    let ω₄ : ℂ := (n : ℂ) * (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x)) - q - ω₃
    have hω₃_bd : ‖ω₃‖ ≤ (n * C₃ / 6) * |r| ^ 3 := by
      dsimp [ω₃]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hc₃_bd (pow_nonneg (abs_nonneg r) 3)
    have hω₃_le_one : ‖ω₃‖ ≤ 1 := by
      have hrcub : |r| ^ 3 ≤ r₁ ^ 3 := pow_le_pow_left₀ (abs_nonneg r) hr_abs 3
      calc ‖ω₃‖ ≤ (n * C₃ / 6) * |r| ^ 3 := hω₃_bd
        _ ≤ (n * C₃ / 6) * r₁ ^ 3 := mul_le_mul_of_nonneg_left hrcub (by positivity)
        _ = (n / 6) * (C₃ * r₁ ^ 3) := by ring
        _ ≤ (n / 6) * (6 / n) :=
            mul_le_mul_of_nonneg_left (C₃_mul_coreThreshold_cubed_le hδ hx hn hC₃) (by positivity)
        _ = 1 := by field_simp [hn.ne']
    have hω₃_re_le : ω₃.re ≤ (n * alphaX x / 6) * r ^ 2 := by
      have h1 : |r| ^ 3 = r ^ 2 * |r| := by
        rw [pow_succ, sq_abs]
      calc ω₃.re ≤ ‖ω₃‖ := Complex.re_le_norm ω₃
        _ ≤ (n * C₃ / 6) * |r| ^ 3 := hω₃_bd
        _ = (n / 6) * (C₃ * |r|) * r ^ 2 := by rw [h1]; ring
        _ ≤ (n / 6) * alphaX x * r ^ 2 := by gcongr
        _ = (n * alphaX x / 6) * r ^ 2 := by ring
    have hω₄_bd : ‖ω₄‖ ≤ (n * C₄ / 24) * r ^ 4 := by
      have hcub := phiX_local_cubic_bound hΦ hδ.le hx hr_le_d
      have hω₄_eq : ω₄ = (n : ℂ) * (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x) +
          (1 / 2 : ℂ) * (alphaX x : ℂ) * (r : ℂ) ^ 2 -
          (1 / 6 : ℂ) * iteratedDeriv 3 Φ₀ (bX x) * dir ^ 3 * (r : ℂ) ^ 3) := by
        dsimp [ω₄, q, c₃, ω₃, dir]
        push_cast
        ring
      rw [hω₄_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le]
      calc n * ‖phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x) +
              (1 / 2 : ℂ) * (alphaX x : ℂ) * (r : ℂ) ^ 2 -
              (1 / 6 : ℂ) * iteratedDeriv 3 Φ₀ (bX x) * dir ^ 3 * (r : ℂ) ^ 3‖
          ≤ n * (C₄ * r ^ 4 / 24) := mul_le_mul_of_nonneg_left hcub hn.le
        _ = (n * C₄ / 24) * r ^ 4 := by ring
    have h_sum_re : (ω₃ + ω₄).re ≤ (n * alphaX x / 6) * r ^ 2 := by
      have hre := phiX_local_re_le hΦ hδ.le hx hr_le_d hC₃r
      have h_id : ω₃ + ω₄ = (n : ℂ) * (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x)) - q := by
        dsimp [ω₄]; ring
      rw [h_id, Complex.sub_re]
      have hq_re : q.re = -(n * alphaX x / 2) * r ^ 2 := rfl
      have hphi_n : ((n : ℂ) * (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x))).re =
          n * (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x)).re := by
        simp
      rw [hq_re, hphi_n]
      have h1 : n * (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x)).re ≤
          -(n * alphaX x / 3) * r ^ 2 := by
        calc n * (phiX Φ₀ x (bX x + (r : ℂ) * dir) - phiX Φ₀ x (bX x)).re
            ≤ n * (-alphaX x * r ^ 2 / 3) := mul_le_mul_of_nonneg_left hre hn.le
          _ = -(n * alphaX x / 3) * r ^ 2 := by ring
      linarith
    have h_rem_re : ω₃.re + max 0 ω₄.re ≤ (n * alphaX x / 6) * r ^ 2 := by
      rcases le_total ω₄.re 0 with h4 | h4
      · rw [max_eq_left h4, add_zero]
        exact hω₃_re_le
      · rw [max_eq_right h4, ← Complex.add_re]
        exact h_sum_re
    let R_Phi : ℂ := Complex.exp (ω₃ + ω₄) - 1 - ω₃
    let R_A : ℂ := A (bX x + (r : ℂ) * dir) / A (bX x) - 1 - c₁ * (r : ℂ)
    have hR_Phi_eq : R_Phi = (Complex.exp ω₃ - 1 - ω₃) +
        Complex.exp ω₃ * (Complex.exp ω₄ - 1) := by
      dsimp [R_Phi]
      rw [Complex.exp_add]
      ring
    have h_exp3_re : max 0 ω₃.re ≤ 1 := max_le zero_le_one ((Complex.re_le_norm ω₃).trans hω₃_le_one)
    have h_part1 : ‖(Complex.exp ω₃ - 1 - ω₃) * Complex.exp q‖ ≤
        (Real.exp 1 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      have h_id := complex_exp_sub_one_sub_id_le' ω₃
      have h_sq_6 : ‖ω₃‖ ^ 2 ≤ (n ^ 2 * C₃ ^ 2 / 36) * r ^ 6 := by
        have hp : ‖ω₃‖ ^ 2 ≤ ((n * C₃ / 6) * |r| ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω₃_bd 2
        have heq : ((n * C₃ / 6) * |r| ^ 3) ^ 2 = (n ^ 2 * C₃ ^ 2 / 36) * r ^ 6 := by
          rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, sq_abs, ← pow_mul]
          ring
        exact hp.trans_eq heq
      have h_q_le : Real.exp (-(n * alphaX x / 2) * r ^ 2) ≤ Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 ≤ n * alphaX x * r ^ 2 := by positivity
        linarith
      rw [norm_mul, Complex.norm_exp]
      have hq_re : q.re = -(n * alphaX x / 2) * r ^ 2 := rfl
      rw [hq_re]
      calc ‖Complex.exp ω₃ - 1 - ω₃‖ * Real.exp (-(n * alphaX x / 2) * r ^ 2)
          ≤ (Real.exp (max 0 ω₃.re) * ‖ω₃‖ ^ 2 / 2) * Real.exp (-(n * alphaX x / 3) * r ^ 2) :=
            mul_le_mul h_id h_q_le (Real.exp_pos _).le (by positivity)
        _ ≤ (Real.exp 1 * ((n ^ 2 * C₃ ^ 2 / 36) * r ^ 6) / 2) *
              Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact div_le_div_of_nonneg_right
              (mul_le_mul (Real.exp_le_exp.mpr h_exp3_re) h_sq_6 (sq_nonneg _) (Real.exp_pos _).le)
              (by norm_num)
        _ = (Real.exp 1 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
            ring
    have h_part2 : ‖Complex.exp ω₃ * (Complex.exp ω₄ - 1) * Complex.exp q‖ ≤
        (n * C₄ / 24) * r ^ 4 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      have h1 := complex_exp_sub_one_le ω₄
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hq_re : q.re = -(n * alphaX x / 2) * r ^ 2 := rfl
      rw [hq_re]
      have hexp_comb : Real.exp ω₃.re * Real.exp (max 0 ω₄.re) * Real.exp (-(n * alphaX x / 2) * r ^ 2) ≤
          Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp ω₃.re * ‖Complex.exp ω₄ - 1‖ * Real.exp (-(n * alphaX x / 2) * r ^ 2)
          ≤ Real.exp ω₃.re * (Real.exp (max 0 ω₄.re) * ‖ω₄‖) *
              Real.exp (-(n * alphaX x / 2) * r ^ 2) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = (Real.exp ω₃.re * Real.exp (max 0 ω₄.re) * Real.exp (-(n * alphaX x / 2) * r ^ 2)) * ‖ω₄‖ := by
            ring
        _ ≤ Real.exp (-(n * alphaX x / 3) * r ^ 2) * ((n * C₄ / 24) * r ^ 4) :=
            mul_le_mul hexp_comb hω₄_bd (norm_nonneg _) (Real.exp_pos _).le
        _ = (n * C₄ / 24) * r ^ 4 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by ring
    have hR_Phi_gauss : ‖R_Phi * Complex.exp q‖ ≤
        ((n * C₄ / 24) * r ^ 4 + (Real.exp 1 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
          Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      rw [hR_Phi_eq, add_mul]
      calc ‖(Complex.exp ω₃ - 1 - ω₃) * Complex.exp q +
              Complex.exp ω₃ * (Complex.exp ω₄ - 1) * Complex.exp q‖
          ≤ ‖(Complex.exp ω₃ - 1 - ω₃) * Complex.exp q‖ +
              ‖Complex.exp ω₃ * (Complex.exp ω₄ - 1) * Complex.exp q‖ := norm_add_le _ _
        _ ≤ (Real.exp 1 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6 * Real.exp (-(n * alphaX x / 3) * r ^ 2) +
              (n * C₄ / 24) * r ^ 4 * Real.exp (-(n * alphaX x / 3) * r ^ 2) :=
            add_le_add h_part1 h_part2
        _ = ((n * C₄ / 24) * r ^ 4 + (Real.exp 1 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
              Real.exp (-(n * alphaX x / 3) * r ^ 2) := by ring
    have h_E_eq : E r = S₀ * ((A (bX x + (r : ℂ) * dir) / A (bX x)) * (R_Phi * Complex.exp q) +
        R_A * (1 + ω₃) * Complex.exp q + (c₁ * (r : ℂ)) * ω₃ * Complex.exp q) := by
      have hg_eq : g r = S₀ * (A (bX x + (r : ℂ) * dir) / A (bX x)) *
          Complex.exp (q + ω₃ + ω₄) := by
        have h_add : (n : ℂ) * phiX Φ₀ x (bX x + (r : ℂ) * dir) =
            (n : ℂ) * phiX Φ₀ x (bX x) + (q + ω₃ + ω₄) := by
          dsimp [ω₄]; ring
        dsimp [g, saddleIntegrand, S₀]
        rw [h_add, Complex.exp_add]
        have h_A_div : A (bX x) * (A (bX x + (r : ℂ) * dir) / A (bX x)) = A (bX x + (r : ℂ) * dir) :=
          mul_div_cancel₀ _ hAx_ne
        calc Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * A (bX x + (r : ℂ) * dir) *
              (Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x)) * Complex.exp (q + ω₃ + ω₄)) * dir
            = Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) *
                (A (bX x) * (A (bX x + (r : ℂ) * dir) / A (bX x))) *
                (Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x)) * Complex.exp (q + ω₃ + ω₄)) * dir := by
              rw [h_A_div]
          _ = Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * A (bX x) *
                Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x)) * dir *
                (A (bX x + (r : ℂ) * dir) / A (bX x)) * Complex.exp (q + ω₃ + ω₄) := by ring
      have hexpq : Complex.exp q = (gaussReal r : ℂ) := by
        dsimp [q, gaussReal]
        rw [← Complex.ofReal_exp]
      have hexp_sum : Complex.exp (q + ω₃ + ω₄) = Complex.exp q * Complex.exp (ω₃ + ω₄) := by
        rw [add_assoc, Complex.exp_add]
      dsimp [E]
      rw [hg_eq, hexp_sum, ← hexpq]
      dsimp [R_Phi, R_A, ω₃]
      ring
    have h_q_le : ‖Complex.exp q‖ ≤ Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      rw [Complex.norm_exp]
      have hq_re : q.re = -(n * alphaX x / 2) * r ^ 2 := rfl
      rw [hq_re]
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ n * alphaX x * r ^ 2 := by positivity
      linarith
    have h_termA : ‖(A (bX x + (r : ℂ) * dir) / A (bX x)) * (R_Phi * Complex.exp q)‖ ≤
        ((Real.exp 1 * n * C₄ / 24) * r ^ 4 + (Real.exp 2 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
          Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      rw [norm_mul]
      have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      calc ‖A (bX x + (r : ℂ) * dir) / A (bX x)‖ * ‖R_Phi * Complex.exp q‖
          ≤ Real.exp 1 * (((n * C₄ / 24) * r ^ 4 + (Real.exp 1 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
              Real.exp (-(n * alphaX x / 3) * r ^ 2)) :=
            mul_le_mul hA_ratio_bd hR_Phi_gauss (norm_nonneg _) (Real.exp_pos _).le
        _ = ((Real.exp 1 * n * C₄ / 24) * r ^ 4 + ((Real.exp 1 * Real.exp 1) * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
              Real.exp (-(n * alphaX x / 3) * r ^ 2) := by ring
        _ = ((Real.exp 1 * n * C₄ / 24) * r ^ 4 + (Real.exp 2 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
              Real.exp (-(n * alphaX x / 3) * r ^ 2) := by rw [he2]
    have h_termB : ‖R_A * (1 + ω₃) * Complex.exp q‖ ≤
        (4 * M ^ 2 + M') * r ^ 2 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      have hRA_bd : ‖R_A‖ ≤ (2 * M ^ 2 + M' / 2) * r ^ 2 := by
        dsimp [R_A, c₁, a₁]
        exact hA_tay.2
      have h13 : ‖1 + ω₃‖ ≤ 2 := by
        calc ‖1 + ω₃‖ ≤ ‖(1 : ℂ)‖ + ‖ω₃‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by simp [hω₃_le_one]
          _ = 2 := by norm_num
      rw [norm_mul, norm_mul]
      calc ‖R_A‖ * ‖1 + ω₃‖ * ‖Complex.exp q‖
          ≤ ((2 * M ^ 2 + M' / 2) * r ^ 2) * 2 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
            refine mul_le_mul (mul_le_mul hRA_bd h13 (norm_nonneg _) (by positivity))
              h_q_le (norm_nonneg _) (by positivity)
        _ = (4 * M ^ 2 + M') * r ^ 2 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by ring
    have h_termC : ‖c₁ * (r : ℂ) * ω₃ * Complex.exp q‖ ≤
        (M * n * C₃ / 6) * r ^ 4 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hr4 : |r| * |r| ^ 3 = r ^ 4 := by
        rw [← pow_succ', show (3 + 1 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      calc ‖c₁‖ * |r| * ‖ω₃‖ * ‖Complex.exp q‖
          ≤ M * |r| * ((n * C₃ / 6) * |r| ^ 3) * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc₁_bd (abs_nonneg r))
              hω₃_bd (norm_nonneg _) (by positivity)) h_q_le (norm_nonneg _) (by positivity)
        _ = (M * n * C₃ / 6) * (|r| * |r| ^ 3) * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by ring
        _ = (M * n * C₃ / 6) * r ^ 4 * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by rw [hr4]
    rw [h_E_eq, norm_mul, hS₀_norm]
    have h_tri : ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q) +
          R_A * (1 + ω₃) * Complex.exp q + c₁ * (r : ℂ) * ω₃ * Complex.exp q‖ ≤
        ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q)‖ +
          ‖R_A * (1 + ω₃) * Complex.exp q‖ + ‖c₁ * (r : ℂ) * ω₃ * Complex.exp q‖ :=
      calc ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q) +
              R_A * (1 + ω₃) * Complex.exp q + c₁ * (r : ℂ) * ω₃ * Complex.exp q‖
          ≤ ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q) +
                R_A * (1 + ω₃) * Complex.exp q‖ + ‖c₁ * (r : ℂ) * ω₃ * Complex.exp q‖ :=
            norm_add_le _ _
        _ ≤ ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q)‖ +
              ‖R_A * (1 + ω₃) * Complex.exp q‖ + ‖c₁ * (r : ℂ) * ω₃ * Complex.exp q‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    have h_sum_bd : ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q)‖ +
          ‖R_A * (1 + ω₃) * Complex.exp q‖ + ‖c₁ * (r : ℂ) * ω₃ * Complex.exp q‖ ≤
        ((4 * M ^ 2 + M') * r ^ 2 + (Real.exp 1 * n * C₄ / 24 + M * n * C₃ / 6) * r ^ 4 +
          (Real.exp 2 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
          Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
      calc ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q)‖ +
            ‖R_A * (1 + ω₃) * Complex.exp q‖ + ‖c₁ * (r : ℂ) * ω₃ * Complex.exp q‖
          ≤ ((Real.exp 1 * n * C₄ / 24) * r ^ 4 + (Real.exp 2 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
                Real.exp (-(n * alphaX x / 3) * r ^ 2) +
              (4 * M ^ 2 + M') * r ^ 2 * Real.exp (-(n * alphaX x / 3) * r ^ 2) +
              (M * n * C₃ / 6) * r ^ 4 * Real.exp (-(n * alphaX x / 3) * r ^ 2) :=
            add_le_add (add_le_add h_termA h_termB) h_termC
        _ = ((4 * M ^ 2 + M') * r ^ 2 + (Real.exp 1 * n * C₄ / 24 + M * n * C₃ / 6) * r ^ 4 +
              (Real.exp 2 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
              Real.exp (-(n * alphaX x / 3) * r ^ 2) := by ring
    calc ‖A (bX x)‖ * ‖A (bX x + (r : ℂ) * dir) / A (bX x) * (R_Phi * Complex.exp q) +
            R_A * (1 + ω₃) * Complex.exp q + c₁ * (r : ℂ) * ω₃ * Complex.exp q‖
        ≤ ‖A (bX x)‖ * (((4 * M ^ 2 + M') * r ^ 2 +
            (Real.exp 1 * n * C₄ / 24 + M * n * C₃ / 6) * r ^ 4 +
            (Real.exp 2 * n ^ 2 * C₃ ^ 2 / 72) * r ^ 6) *
            Real.exp (-(n * alphaX x / 3) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left (h_tri.trans h_sum_bd) (norm_nonneg _)
      _ = (K₂ * r ^ 2 + K₄ * r ^ 4 + K₆ * r ^ 6) * Real.exp (-(n * alphaX x / 3) * r ^ 2) := by
          dsimp [K₂, K₄, K₆]; ring
  have h_core_rem_raw := gauss_core_remainder_le hn ha_pos hr₁_nn
    (by dsimp [K₂]; positivity) (by dsimp [K₄]; positivity) (by dsimp [K₆]; positivity)
    hE_int h_core_pt
  have h_core_rem : ‖∫ r in (-r₁)..r₁, E r‖ ≤
      ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (C_rem / (n * mX x ^ 3)) := by
    have hm3_a1 : mX x ^ 3 ≤ alphaX x := by
      calc mX x ^ 3 = mX x * mX x ^ 2 := by ring
        _ ≤ mX x * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hm_le_one 2) hm_pos.le
        _ = mX x := by ring
        _ ≤ alphaX x := hm_le_alpha
    have hm3_a2 : mX x ^ 3 ≤ alphaX x ^ 2 := by
      have hm_sq : mX x ^ 2 ≤ alphaX x ^ 2 := pow_le_pow_left₀ hm_pos.le hm_le_alpha 2
      calc mX x ^ 3 = mX x ^ 2 * mX x := by ring
        _ ≤ mX x ^ 2 * 1 := mul_le_mul_of_nonneg_left hm_le_one (sq_nonneg _)
        _ = mX x ^ 2 := mul_one _
        _ ≤ alphaX x ^ 2 := hm_sq
    have hm3_a3 : mX x ^ 3 ≤ alphaX x ^ 3 := pow_le_pow_left₀ hm_pos.le hm_le_alpha 3
    have hT1 : 3 * K₂ / (2 * n * alphaX x) ≤
        ‖A (bX x)‖ * (3 * (4 * M ^ 2 + M') / 2) / (n * mX x ^ 3) := by
      rw [show 3 * K₂ / (2 * n * alphaX x) =
        ‖A (bX x)‖ * (3 * (4 * M ^ 2 + M') / 2) / (n * alphaX x) by dsimp [K₂]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hm3_a1 hn.le)
    have hT2 : 27 * K₄ / (4 * (n * alphaX x) ^ 2) ≤
        ‖A (bX x)‖ * (27 * (Real.exp 1 * C₄ / 24 + M * C₃ / 6) / 4) / (n * mX x ^ 3) := by
      rw [show 27 * K₄ / (4 * (n * alphaX x) ^ 2) =
        ‖A (bX x)‖ * (27 * (Real.exp 1 * C₄ / 24 + M * C₃ / 6) / 4) / (n * alphaX x ^ 2) by
          dsimp [K₄]; field_simp [hn.ne'] ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hm3_a2 hn.le)
    have hT3 : 405 * K₆ / (8 * (n * alphaX x) ^ 3) ≤
        ‖A (bX x)‖ * (405 * (Real.exp 2 * C₃ ^ 2 / 72) / 8) / (n * mX x ^ 3) := by
      rw [show 405 * K₆ / (8 * (n * alphaX x) ^ 3) =
        ‖A (bX x)‖ * (405 * (Real.exp 2 * C₃ ^ 2 / 72) / 8) / (n * alphaX x ^ 3) by
          dsimp [K₆]; field_simp [hn.ne'] ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hm3_a3 hn.le)
    calc ‖∫ r in (-r₁)..r₁, E r‖
        ≤ √(2 * Real.pi / (n * alphaX x)) * √(3 / 2) *
            (3 * K₂ / (2 * n * alphaX x) + 27 * K₄ / (4 * (n * alphaX x) ^ 2) +
              405 * K₆ / (8 * (n * alphaX x) ^ 3)) := h_core_rem_raw
      _ ≤ √(2 * Real.pi / (n * alphaX x)) * √(3 / 2) *
            (‖A (bX x)‖ * (3 * (4 * M ^ 2 + M') / 2) / (n * mX x ^ 3) +
              ‖A (bX x)‖ * (27 * (Real.exp 1 * C₄ / 24 + M * C₃ / 6) / 4) / (n * mX x ^ 3) +
              ‖A (bX x)‖ * (405 * (Real.exp 2 * C₃ ^ 2 / 72) / 8) / (n * mX x ^ 3)) := by
          gcongr
      _ = ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (C_rem / (n * mX x ^ 3)) := by
          dsimp [C_rem]; ring
  have h_lead_eq : ∫ r in (-r₁)..r₁,
        S₀ * (1 + c₁ * (r : ℂ) + c₃ * (r : ℂ) ^ 3) * (gaussReal r : ℂ) =
      S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) := by
    have h_split_fn : (fun r : ℝ =>
          S₀ * (1 + c₁ * (r : ℂ) + c₃ * (r : ℂ) ^ 3) * (gaussReal r : ℂ)) =
        (fun r : ℝ => S₀ * (gaussReal r : ℂ) +
          (S₀ * c₁ * ((r : ℂ) * (gaussReal r : ℂ)) +
            S₀ * c₃ * ((r : ℂ) ^ 3 * (gaussReal r : ℂ)))) := by
      ext r; ring
    rw [h_split_fn]
    have hi0 : IntervalIntegrable (fun r : ℝ => S₀ * (gaussReal r : ℂ)) volume (-r₁) r₁ :=
      (by fun_prop : Continuous fun r : ℝ => S₀ * (gaussReal r : ℂ)).intervalIntegrable
        (μ := volume) (-r₁) r₁
    have hi1 : IntervalIntegrable (fun r : ℝ => S₀ * c₁ * ((r : ℂ) * (gaussReal r : ℂ)))
        volume (-r₁) r₁ :=
      (by fun_prop : Continuous fun r : ℝ => S₀ * c₁ * ((r : ℂ) * (gaussReal r : ℂ))).intervalIntegrable
        (μ := volume) (-r₁) r₁
    have hi3 : IntervalIntegrable (fun r : ℝ => S₀ * c₃ * ((r : ℂ) ^ 3 * (gaussReal r : ℂ)))
        volume (-r₁) r₁ :=
      (by fun_prop : Continuous fun r : ℝ => S₀ * c₃ * ((r : ℂ) ^ 3 * (gaussReal r : ℂ))).intervalIntegrable
        (μ := volume) (-r₁) r₁
    rw [intervalIntegral.integral_add hi0 (hi1.add hi3), intervalIntegral.integral_add hi1 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hodd1 : ∫ r in (-r₁)..r₁, (r : ℂ) * (gaussReal r : ℂ) = 0 := by
      simpa [gaussReal] using intervalIntegral_odd_mul_exp_neg_sq (r₁ := r₁)
        (a := n * alphaX x / 2) (n := 1) (by decide)
    have hodd3 : ∫ r in (-r₁)..r₁, (r : ℂ) ^ 3 * (gaussReal r : ℂ) = 0 := by
      simpa [gaussReal] using intervalIntegral_odd_mul_exp_neg_sq (r₁ := r₁)
        (a := n * alphaX x / 2) (n := 3) (by decide)
    rw [hodd1, hodd3, mul_zero, mul_zero, add_zero, add_zero]
    congr 1
    exact intervalIntegral.integral_ofReal
  have h_core_sub : (∫ r in (-r₁)..r₁, g r) - S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) =
      ∫ r in (-r₁)..r₁, E r := by
    have hg_lead : IntervalIntegrable
        (fun r : ℝ => S₀ * (1 + c₁ * (r : ℂ) + c₃ * (r : ℂ) ^ 3) * (gaussReal r : ℂ))
        volume (-r₁) r₁ :=
      (by fun_prop : Continuous fun r : ℝ =>
        S₀ * (1 + c₁ * (r : ℂ) + c₃ * (r : ℂ) ^ 3) * (gaussReal r : ℂ)).intervalIntegrable
        (μ := volume) (-r₁) r₁
    rw [← h_lead_eq, ← intervalIntegral.integral_sub hint_core hg_lead]
  have h_gauss_tail : ‖S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
      S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ)‖ ≤
      ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (√2 * C_tail / (n * mX x ^ 3)) := by
    have ht := gauss_tail_complement_le (a := n * alphaX x / 2) (by positivity) hr₁_nn
    have h_pi_eq : √(Real.pi / (n * alphaX x / 2)) = √(2 * Real.pi / (n * alphaX x)) := by
      congr 1; ring
    have h_pi_rhs : √(2 * Real.pi / (n * alphaX x / 2)) = √2 * √(2 * Real.pi / (n * alphaX x)) := by
      rw [← Real.sqrt_mul zero_le_two]
      congr 1; ring
    have h_exp_le : Real.exp (-(n * alphaX x / 2) * r₁ ^ 2 / 2) ≤
        Real.exp (-(c_core / 6) * (n * mX x ^ 3) ^ (1 / 3 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := h_core_exp hx hn hnm
      have hpos : 0 ≤ n * alphaX x * r₁ ^ 2 := by positivity
      linarith
    have h_tail_inv : Real.exp (-(c_core / 6) * (n * mX x ^ 3) ^ (1 / 3 : ℝ)) ≤
        C_tail / (n * mX x ^ 3) := by
      simpa using hC_tail_bd (n * mX x ^ 3) hnm
    have h_sub_eq : S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
          S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ) =
        S₀ * (((∫ r in (-r₁)..r₁, gaussReal r) - √(2 * Real.pi / (n * alphaX x)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h_sub_eq, norm_mul, hS₀_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [h_pi_eq, h_pi_rhs] at ht
    calc ‖A (bX x)‖ * |(∫ r in (-r₁)..r₁, gaussReal r) - √(2 * Real.pi / (n * alphaX x))|
        ≤ ‖A (bX x)‖ * (Real.exp (-(n * alphaX x / 2) * r₁ ^ 2 / 2) *
            (√2 * √(2 * Real.pi / (n * alphaX x)))) :=
          mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ ≤ ‖A (bX x)‖ * ((C_tail / (n * mX x ^ 3)) * (√2 * √(2 * Real.pi / (n * alphaX x)))) := by
          gcongr
          exact h_exp_le.trans h_tail_inv
      _ = ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (√2 * C_tail / (n * mX x ^ 3)) := by ring
  have h_decomp : localPosIntegral Φ₀ x n δ C₃ M M' A -
        S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ) =
      (∫ r in (-ℓ)..(-r₁), g r) + (∫ r in r₁..ℓ, g r) +
        (∫ r in (-r₁)..r₁, E r) +
        (S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
          S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ)) := by
    rw [hsplit, ← h_core_sub]
    ring
  intro dir S₀
  rw [h_decomp]
  have htri : ‖(∫ r in (-ℓ)..(-r₁), g r) + (∫ r in r₁..ℓ, g r) +
        (∫ r in (-r₁)..r₁, E r) +
        (S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
          S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ))‖ ≤
      ‖∫ r in (-ℓ)..(-r₁), g r‖ + ‖∫ r in r₁..ℓ, g r‖ +
        ‖∫ r in (-r₁)..r₁, E r‖ +
        ‖S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
          S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ)‖ :=
    calc ‖(∫ r in (-ℓ)..(-r₁), g r) + (∫ r in r₁..ℓ, g r) +
            (∫ r in (-r₁)..r₁, E r) +
            (S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
              S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ))‖
        ≤ ‖(∫ r in (-ℓ)..(-r₁), g r) + (∫ r in r₁..ℓ, g r) +
              (∫ r in (-r₁)..r₁, E r)‖ +
            ‖S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
              S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖(∫ r in (-ℓ)..(-r₁), g r) + (∫ r in r₁..ℓ, g r)‖ + ‖∫ r in (-r₁)..r₁, E r‖) +
            ‖S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
              S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖∫ r in (-ℓ)..(-r₁), g r‖ + ‖∫ r in r₁..ℓ, g r‖ +
            ‖∫ r in (-r₁)..r₁, E r‖ +
            ‖S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
              S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ)‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  calc ‖(∫ r in (-ℓ)..(-r₁), g r) + (∫ r in r₁..ℓ, g r) +
          (∫ r in (-r₁)..r₁, E r) +
          (S₀ * ((∫ r in (-r₁)..r₁, gaussReal r : ℝ) : ℂ) -
            S₀ * (√(2 * Real.pi / (n * alphaX x)) : ℂ))‖
      ≤ ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (Real.exp 1 * √3 * C_tail / (n * mX x ^ 3)) +
          ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (Real.exp 1 * √3 * C_tail / (n * mX x ^ 3)) +
          ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (C_rem / (n * mX x ^ 3)) +
          ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (√2 * C_tail / (n * mX x ^ 3)) :=
        htri.trans (add_le_add (add_le_add (add_le_add h_ann_neg h_ann_pos) h_core_rem) h_gauss_tail)
    _ = ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (C_loc / (n * mX x ^ 3)) := by
        dsimp [C_loc]; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.localPosIntegral_asymp_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localPosIntegral_asymp_S

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
