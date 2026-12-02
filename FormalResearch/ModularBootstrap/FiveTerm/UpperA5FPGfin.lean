module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly

/-! # A5 step R1 (abstract): shift lemma for the pure `v^{-1/2}` kernel

Let `v(w) = w + e(w)` be an increasing `C¹` chart (`|e| ≤ e0`, `|v' - 1| ≤ d1`) and `Φ ∈ C¹` (`|Φ| ≤ P0`, `|Φ'| ≤ P1`).  Then
`∫ Φ(w) κ_k(v(w)) dw` over `[-1/2, W]` (kernel `κ_k(v) = k v^{-1/2}` for `v > 0`, else `0`) differs from the model `∫_0^W Φ(w) k w^{-1/2} dw` by
`k (3 (2 P0 d1 + P1 e0) √W + 2 P0 e0/√W)`.
Proof: change of variables `y = v(w)` (injective on `(w0, W]`, `v(w0) = 0`, no inverse derivative needed: the density `Φ/v'` is evaluated
at the preimage `w`, and `|w - y| = |e(w)| ≤ e0`), then a pointwise comparison of densities and the tail `[W, v(W)]`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfin

open UpperA5HatAssembly
open scoped Real

/-- The kernel `k v^{-1/2}` on `v > 0`, `0` otherwise. -/
noncomputable def kern (k v : ℝ) : ℝ := if 0 < v then k * v ^ (-(1 / 2) : ℝ) else 0

theorem kern_of_pos {k v : ℝ} (hv : 0 < v) : kern k v = k * v ^ (-(1 / 2) : ℝ) := by simp [kern, hv]
theorem kern_of_nonpos {k v : ℝ} (hv : v ≤ 0) : kern k v = 0 := by simp [kern, not_lt.mpr hv]

section Setup

variable {Φ v : ℝ → ℝ} {W P0 P1 e0 d1 k : ℝ}

/-- Strict monotonicity and a lower derivative bound for the chart. -/
theorem chart_deriv_ge (hd : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |deriv v w - 1| ≤ d1) (hd1 : d1 ≤ 1 / 4)
    {w : ℝ} (hw : w ∈ Icc (-(1 / 2) : ℝ) (W + 1)) : 3 / 4 ≤ deriv v w ∧ deriv v w ≤ 5 / 4 := by
  have := abs_le.mp (hd w hw)
  constructor <;> linarith [this.1, this.2]

/-- Change of variables `y = v(w)` on `(w0, W]`: the integral becomes `∫_0^V G` for a density `G` that is within `C y^{-1/2}`
(`C = k (4/3 P0 d1 + P1 e0)`) of `kern k y * Φ y`. -/
theorem cov_lemma (hΦ : ContDiff ℝ 1 Φ) (hv : ContDiff ℝ 1 v)
    (hP0 : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |Φ w| ≤ P0) (hP1 : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |deriv Φ w| ≤ P1)
    (he : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |v w - w| ≤ e0) (hd : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |deriv v w - 1| ≤ d1)
    (he0 : 0 ≤ e0) (he1 : e0 ≤ 1 / 4) (hd0 : 0 ≤ d1) (hd1 : d1 ≤ 1 / 4) (hW : 1 ≤ W) (hk : 0 ≤ k) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume 0 (v W) ∧
      (∫ w in (-(1 / 2) : ℝ)..W, Φ w * kern k (v w)) = ∫ y in (0 : ℝ)..(v W), G y ∧
      ∀ y ∈ Ioc (0 : ℝ) (v W), |G y - kern k y * Φ y| ≤ k * (4 / 3 * P0 * d1 + P1 * e0) * y ^ (-(1 / 2) : ℝ) := by
  set I : Set ℝ := Icc (-(1 / 2) : ℝ) (W + 1) with hI
  have hP0' : 0 ≤ P0 := (abs_nonneg _).trans (hP0 0 ⟨by norm_num, by linarith⟩)
  have hP1' : 0 ≤ P1 := (abs_nonneg _).trans (hP1 0 ⟨by norm_num, by linarith⟩)
  have hvd : ∀ w, HasDerivAt v (deriv v w) w := fun w => (hv.differentiable (by norm_num) w).hasDerivAt
  have hmono : StrictMonoOn v I := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hv.continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    linarith [(chart_deriv_ge hd hd1 (Ioo_subset_Icc_self hx)).1]
  have hW0 : (-(1 / 2) : ℝ) ≤ W := by linarith
  have hcross : ∃ w0 ∈ Icc (-e0) e0, v w0 = 0 := by
    have hcont : ContinuousOn v (Icc (-e0) e0) := hv.continuous.continuousOn
    have hm : ∀ w ∈ Icc (-e0) e0, w ∈ I := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have h1 := (abs_le.mp (he (-e0) (hm _ ⟨le_rfl, by linarith⟩))).2
    have h2 := (abs_le.mp (he e0 (hm _ ⟨by linarith, le_rfl⟩))).1
    have := intermediate_value_Icc (show -e0 ≤ e0 by linarith) hcont
    exact this ⟨by linarith, by linarith⟩
  obtain ⟨w0, hw0, hvw0⟩ := hcross
  have hw0I : w0 ∈ I := ⟨by linarith [hw0.1], by linarith [hw0.2]⟩
  have hWI : W ∈ I := ⟨hW0, by linarith⟩
  have hw0W : w0 < W := by linarith [hw0.2]
  set s : Set ℝ := Ioc w0 W with hs
  have hsI : s ⊆ I := fun w hw => ⟨by linarith [hw.1, hw0I.1], by linarith [hw.2]⟩
  have hinj : InjOn v s := hmono.injOn.mono hsI
  have hvpos : ∀ w ∈ s, 0 < v w := fun w hw => by
    have := hmono hw0I (hsI hw) hw.1; rwa [hvw0] at this
  have hder : ∀ w ∈ s, HasDerivWithinAt v (deriv v w) s w := fun w _ => (hvd w).hasDerivWithinAt
  have hV0 : 0 < v W := hvpos W ⟨hw0W, le_rfl⟩
  have himage : v '' s = Ioc 0 (v W) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hvpos w hw, hmono.monotoneOn (hsI hw) hWI hw.2⟩
    · rintro ⟨hy0, hyV⟩
      have hcont : ContinuousOn v (Icc w0 W) := hv.continuous.continuousOn
      obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc hw0W.le hcont ⟨by rw [hvw0]; exact hy0.le, hyV⟩
      refine ⟨w, ⟨lt_of_le_of_ne hw.1 ?_, hw.2⟩, hwy⟩
      rintro rfl
      rw [hvw0] at hwy; linarith
  let ψ : ℝ → ℝ := fun w => Φ w / deriv v w
  let G : ℝ → ℝ := fun y => kern k y * ψ (Function.invFunOn v s y)
  have hGv : ∀ w ∈ s, G (v w) = kern k (v w) * ψ w := fun w hw => by
    simp only [G]; rw [hinj.leftInvOn_invFunOn hw]
  have hdpos : ∀ w ∈ s, 0 < deriv v w := fun w hw => by
    linarith [(chart_deriv_ge hd hd1 (hsI hw)).1]
  have hFG : ∀ w ∈ s, |deriv v w| • G (v w) = Φ w * kern k (v w) := fun w hw => by
    rw [hGv w hw, abs_of_pos (hdpos w hw), smul_eq_mul]
    simp only [ψ]
    field_simp [(hdpos w hw).ne']
  -- integrability of the w-side
  have hlow : ∀ w ∈ s, 3 / 4 * (w - w0) ≤ v w := by
    have hmu : MonotoneOn (fun w => v w - 3 / 4 * w) (Icc w0 W) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hv.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun x _ => (((hvd x).sub ((hasDerivAt_id' x).const_mul (3 / 4))).differentiableAt).differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hd2 : HasDerivAt (fun w => v w - 3 / 4 * w) (deriv v x - 3 / 4 * 1) x :=
        (hvd x).sub ((hasDerivAt_id' x).const_mul (3 / 4))
      rw [hd2.deriv]
      have := (chart_deriv_ge hd hd1 (hsI ⟨hx.1, hx.2.le⟩)).1
      linarith
    intro w hw
    have := hmu ⟨le_rfl, hw0W.le⟩ ⟨hw.1.le, hw.2⟩ hw.1.le
    simp only [hvw0] at this
    linarith
  have hFint : IntegrableOn (fun w => Φ w * kern k (v w)) s := by
    have hcont : ContinuousOn (fun w => Φ w * kern k (v w)) s := by
      have h1 : ContinuousOn (fun w => Φ w * (k * (v w) ^ (-(1 / 2) : ℝ))) s :=
        hΦ.continuous.continuousOn.mul (continuousOn_const.mul
          (hv.continuous.continuousOn.rpow_const (fun w hw => Or.inl (hvpos w hw).ne')))
      exact h1.congr (fun w hw => by rw [kern_of_pos (hvpos w hw)])
    have hint : IntegrableOn (fun w : ℝ => (w - w0) ^ (-(1 / 2) : ℝ)) s := by
      have := (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (a := 0) (b := W - w0)
        (by norm_num)).comp_sub_right w0
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : w0 ≤ W)).1
        (by simpa using this)
      simpa [one_div] using h2
    refine Integrable.mono' ((hint.const_mul (P0 * k * (3 / 4 : ℝ) ^ (-(1 / 2) : ℝ)))) (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hpos := hvpos w hw
    have hwp : 0 < w - w0 := sub_pos.2 hw.1
    rw [Real.norm_eq_abs, abs_mul, kern_of_pos hpos, abs_of_nonneg (mul_nonneg hk (Real.rpow_nonneg hpos.le _))]
    have h3 : (v w) ^ (-(1 / 2) : ℝ) ≤ (3 / 4 * (w - w0)) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (hlow w hw) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hwp.le] at h3
    have h4 := hP0 w (hsI hw)
    have h5 : 0 ≤ (3 / 4 : ℝ) ^ (-(1 / 2) : ℝ) * (w - w0) ^ (-(1 / 2) : ℝ) := by positivity
    calc |Φ w| * (k * (v w) ^ (-(1 / 2) : ℝ)) ≤ P0 * (k * ((3 / 4 : ℝ) ^ (-(1 / 2) : ℝ) * (w - w0) ^ (-(1 / 2) : ℝ))) :=
          mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 hk) (mul_nonneg hk (Real.rpow_nonneg hpos.le _)) hP0'
      _ = _ := by ring
  have hGint : IntegrableOn G (Ioc 0 (v W)) := by
    rw [← himage]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hder hinj G).2
      (hFint.congr_fun (fun w hw => (hFG w hw).symm) measurableSet_Ioc)
  refine ⟨G, (intervalIntegrable_iff_integrableOn_Ioc_of_le hV0.le).2 hGint, ?_, ?_⟩
  · have hw0' : (-(1 / 2) : ℝ) ≤ w0 := by linarith [hw0.1]
    have hF1 : ∀ w ∈ Icc (-(1 / 2) : ℝ) w0, Φ w * kern k (v w) = 0 := fun w hw => by
      have h1 : v w ≤ v w0 :=
        hmono.monotoneOn ⟨hw.1, by linarith [hw.2, hw0I.2]⟩ hw0I hw.2
      rw [kern_of_nonpos (by rw [hvw0] at h1; exact h1), mul_zero]
    have hz : (∫ w in (-(1 / 2) : ℝ)..w0, Φ w * kern k (v w)) = 0 := by
      rw [intervalIntegral.integral_of_le hw0',
        setIntegral_congr_fun measurableSet_Ioc (fun w hw => hF1 w ⟨hw.1.le, hw.2⟩)]
      simp
    have hint1 : IntervalIntegrable (fun w => Φ w * kern k (v w)) volume (-(1 / 2)) w0 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hw0').2
        (integrableOn_zero.congr_fun (fun w hw => (hF1 w ⟨hw.1.le, hw.2⟩).symm) measurableSet_Ioc)
    have hint2 : IntervalIntegrable (fun w => Φ w * kern k (v w)) volume w0 W :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hw0W.le).2 hFint
    rw [← integral_add_adjacent_intervals hint1 hint2, hz, zero_add,
      intervalIntegral.integral_of_le hw0W.le, intervalIntegral.integral_of_le hV0.le]
    calc ∫ w in s, Φ w * kern k (v w) = ∫ w in s, |deriv v w| • G (v w) :=
          setIntegral_congr_fun measurableSet_Ioc (fun w hw => (hFG w hw).symm)
      _ = ∫ y in v '' s, G y := (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hder hinj G).symm
      _ = _ := by rw [himage]
  · intro y hy
    rw [← himage] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hvW : v W ≤ W + 1 := by linarith [(abs_le.mp (he W hWI)).2]
    have hvwI : v w ∈ I := ⟨by linarith [hvpos w hw], (hmono.monotoneOn (hsI hw) hWI hw.2).trans hvW⟩
    have hwI := hsI hw
    have hvd1 := chart_deriv_ge hd hd1 hwI
    rw [hGv w hw]
    have hk1 : kern k (v w) * ψ w - kern k (v w) * Φ (v w) = kern k (v w) * (ψ w - Φ (v w)) := by ring
    rw [hk1, abs_mul, kern_of_pos (hvpos w hw), abs_of_nonneg (mul_nonneg hk (Real.rpow_nonneg (hvpos w hw).le _))]
    have hmvt : |Φ w - Φ (v w)| ≤ P1 * e0 := by
      have := (convex_Icc (-(1 / 2) : ℝ) (W + 1)).norm_image_sub_le_of_norm_deriv_le
        (f := Φ) (C := P1) (fun x _ => hΦ.differentiable (by norm_num) x)
        (fun x hx => by rw [Real.norm_eq_abs]; exact hP1 x hx) hvwI hwI
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      have h2 := he w hwI
      calc |Φ w - Φ (v w)| ≤ P1 * |w - v w| := this
        _ ≤ P1 * e0 := mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact h2) hP1'
    have hpsi : |ψ w - Φ w| ≤ 4 / 3 * P0 * d1 := by
      have hdp : 0 < deriv v w := by linarith [hvd1.1]
      have : ψ w - Φ w = Φ w * (1 - deriv v w) / deriv v w := by simp only [ψ]; field_simp
      rw [this, abs_div, abs_mul, abs_of_pos hdp, div_le_iff₀ hdp]
      have h3 : |1 - deriv v w| ≤ d1 := by rw [abs_sub_comm]; exact hd w hwI
      calc |Φ w| * |1 - deriv v w| ≤ P0 * d1 := mul_le_mul (hP0 w hwI) h3 (abs_nonneg _) hP0'
        _ ≤ 4 / 3 * P0 * d1 * deriv v w := by nlinarith only [hvd1.1, mul_nonneg hP0' hd0]
    have hsum : |ψ w - Φ (v w)| ≤ 4 / 3 * P0 * d1 + P1 * e0 := by
      calc |ψ w - Φ (v w)| = |(ψ w - Φ w) + (Φ w - Φ (v w))| := by ring_nf
        _ ≤ |ψ w - Φ w| + |Φ w - Φ (v w)| := abs_add_le _ _
        _ ≤ _ := by linarith only [hpsi, hmvt]
    have hp := Real.rpow_nonneg (hvpos w hw).le (-(1 / 2) : ℝ)
    calc k * (v w) ^ (-(1 / 2) : ℝ) * |ψ w - Φ (v w)| ≤ k * (v w) ^ (-(1 / 2) : ℝ) * (4 / 3 * P0 * d1 + P1 * e0) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hk hp)
      _ = _ := by ring

/-- **Shift lemma for the `v^{-1/2}` kernel.** -/
theorem gfin_shift (hΦ : ContDiff ℝ 1 Φ) (hv : ContDiff ℝ 1 v)
    (hP0 : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |Φ w| ≤ P0) (hP1 : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |deriv Φ w| ≤ P1)
    (he : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |v w - w| ≤ e0) (hd : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |deriv v w - 1| ≤ d1)
    (he0 : 0 ≤ e0) (he1 : e0 ≤ 1 / 4) (hd0 : 0 ≤ d1) (hd1 : d1 ≤ 1 / 4) (hW : 1 ≤ W) (hk : 0 ≤ k) :
    |(∫ w in (-(1 / 2) : ℝ)..W, Φ w * kern k (v w)) - ∫ w in (0 : ℝ)..W, Φ w * (k * w ^ (-(1 / 2) : ℝ))| ≤
      k * (3 * (2 * P0 * d1 + P1 * e0) * √W + 2 * P0 * e0 / √W) := by
  obtain ⟨G, hGi, hGeq, hGb⟩ := cov_lemma hΦ hv hP0 hP1 he hd he0 he1 hd0 hd1 hW hk
  have hP0' : 0 ≤ P0 := (abs_nonneg _).trans (hP0 0 ⟨by norm_num, by linarith⟩)
  have hP1' : 0 ≤ P1 := (abs_nonneg _).trans (hP1 0 ⟨by norm_num, by linarith⟩)
  have hWI : W ∈ Icc (-(1 / 2) : ℝ) (W + 1) := ⟨by linarith, by linarith⟩
  have hvW := abs_le.mp (he W hWI)
  set V := v W with hV
  have hW0 : 0 < W := by linarith
  have hV0 : 0 < V := by linarith [hvW.1]
  have hsW : 0 < √W := Real.sqrt_pos.2 hW0
  set N : ℝ → ℝ := fun y => Φ y * (k * y ^ (-(1 / 2) : ℝ)) with hN
  have hr : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) volume 0 V :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hNi : ∀ b : ℝ, IntervalIntegrable N volume 0 b := fun b =>
    ((intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (a := 0) (b := b)
      (by norm_num)).const_mul k).continuousOn_mul hΦ.continuous.continuousOn
  have hNk : ∀ y, kern k y * Φ y = if 0 < y then N y else 0 := fun y => by
    by_cases hy : 0 < y
    · simp only [hy, ite_true, kern_of_pos hy, hN]; ring
    · simp [kern_of_nonpos (not_lt.mp hy), hy]
  -- split
  have hsplit : (∫ y in (0 : ℝ)..V, G y) - ∫ y in (0 : ℝ)..W, N y =
      (∫ y in (0 : ℝ)..V, (G y - N y)) + ∫ y in W..V, N y := by
    rw [intervalIntegral.integral_sub hGi (hNi V), ← intervalIntegral.integral_interval_sub_left (hNi V) (hNi W)]
    ring
  rw [hGeq, hsplit]
  -- bound 1
  have hb1 : |∫ y in (0 : ℝ)..V, (G y - N y)| ≤
      k * (4 / 3 * P0 * d1 + P1 * e0) * (2 * V ^ (1 / 2 : ℝ)) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hV0.le
      (f := fun y => G y - N y) (g := fun y => k * (4 / 3 * P0 * d1 + P1 * e0) * y ^ (-(1 / 2) : ℝ))
      (Filter.Eventually.of_forall (fun y hy => by
        rw [Real.norm_eq_abs]
        have := hGb y hy
        rwa [show G y - N y = G y - kern k y * Φ y by rw [hNk y]; simp [hy.1]] ))
      (hr.const_mul _)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))] at hle
    rw [Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    have : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
    rw [this, Real.zero_rpow (by norm_num)]
    ring
  -- bound 2
  have hsq : ∀ y : ℝ, 3 / 4 * W ≤ y → √W / 2 ≤ √y := fun y hy => by
    exact Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt hW0.le]; linarith)
  have hb2 : |∫ y in W..V, N y| ≤ 2 * k * P0 * e0 / √W := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := W) (b := V) (f := N)
      (C := 2 * k * P0 / √W) (fun y hy => by
        have hy' := uIoc_subset_uIcc hy
        have hyl : 3 / 4 * W ≤ y := by
          rcases Set.mem_uIcc.mp hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hvW.1, hvW.2]
        have hyu : y ≤ W + 1 := by
          rcases Set.mem_uIcc.mp hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hvW.1, hvW.2]
        have hy0 : 0 < y := by linarith
        have hs1 := hsq y hyl
        have h4 := hP0 y ⟨by linarith, hyu⟩
        rw [Real.norm_eq_abs, hN]
        show |Φ y * (k * y ^ (-(1 / 2) : ℝ))| ≤ 2 * k * P0 / √W
        rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
        have hsy : 0 < √y := Real.sqrt_pos.2 hy0
        have h5 : y ^ (-(1 / 2) : ℝ) ≤ 2 / √W := by
          rw [Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_div_iff₀ hsy hsW]
          linarith
        calc |Φ y| * (k * y ^ (-(1 / 2) : ℝ)) ≤ P0 * (k * (2 / √W)) :=
              mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 hk) (mul_nonneg hk (Real.rpow_nonneg hy0.le _)) hP0'
          _ = 2 * k * P0 / √W := by ring)
    rw [Real.norm_eq_abs] at hle
    have hC : 0 ≤ 2 * k * P0 / √W := by positivity
    have hVW : |V - W| ≤ e0 := by
      have := he W hWI; rwa [← hV] at this
    calc |∫ y in W..V, N y| ≤ 2 * k * P0 / √W * |V - W| := hle
      _ ≤ 2 * k * P0 / √W * e0 := mul_le_mul_of_nonneg_left hVW hC
      _ = _ := by ring
  -- combine
  have hVle : V ≤ 5 / 4 * W := by linarith [hvW.2]
  have hsV : V ^ (1 / 2 : ℝ) ≤ 3 / 2 * √W := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hW0.le]; nlinarith only [hVle, hW0]
  have hcoef : 0 ≤ k * (4 / 3 * P0 * d1 + P1 * e0) := by positivity
  calc |(∫ y in (0 : ℝ)..V, (G y - N y)) + ∫ y in W..V, N y|
      ≤ |∫ y in (0 : ℝ)..V, (G y - N y)| + |∫ y in W..V, N y| := abs_add_le _ _
    _ ≤ k * (4 / 3 * P0 * d1 + P1 * e0) * (2 * V ^ (1 / 2 : ℝ)) + 2 * k * P0 * e0 / √W := add_le_add hb1 hb2
    _ ≤ k * (4 / 3 * P0 * d1 + P1 * e0) * (3 * √W) + 2 * k * P0 * e0 / √W := by
        have := mul_le_mul_of_nonneg_left (show 2 * V ^ (1 / 2 : ℝ) ≤ 3 * √W by linarith only [hsV]) hcoef
        linarith only [this]
    _ ≤ _ := by
        have h1 : k * (4 / 3 * P0 * d1 + P1 * e0) * (3 * √W) ≤ k * (3 * (2 * P0 * d1 + P1 * e0) * √W) := by
          have : 0 ≤ k * (P0 * d1) * √W := by positivity
          nlinarith only [this]
        have h2 : 2 * k * P0 * e0 / √W = k * (2 * P0 * e0 / √W) := by ring
        rw [h2] at *
        linarith only [h1]

end Setup

/-- The constant of the finite-part kernel `gfin`. -/
noncomputable def kGfin : ℝ := √π * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (-(1 / 2) : ℝ)

theorem kGfin_nonneg : 0 ≤ kGfin := by unfold kGfin; positivity

theorem gfin_eq_kern (v : ℝ) : gfin v = kern kGfin v := by
  by_cases hv : 0 < v
  · rw [kern_of_pos hv]
    unfold gfin kGfin
    simp only [hv, ite_true]
    rw [Real.mul_rpow (by positivity) hv.le]; ring
  · unfold gfin
    simp only [hv, ite_false]
    rw [kern_of_nonpos (not_lt.mp hv)]

/-- **Shift lemma for `gfin`.** -/
theorem gfin_shift' {Φ v : ℝ → ℝ} {W P0 P1 e0 d1 : ℝ} (hΦ : ContDiff ℝ 1 Φ) (hv : ContDiff ℝ 1 v)
    (hP0 : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |Φ w| ≤ P0) (hP1 : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |deriv Φ w| ≤ P1)
    (he : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |v w - w| ≤ e0) (hd : ∀ w ∈ Icc (-(1 / 2) : ℝ) (W + 1), |deriv v w - 1| ≤ d1)
    (he0 : 0 ≤ e0) (he1 : e0 ≤ 1 / 4) (hd0 : 0 ≤ d1) (hd1 : d1 ≤ 1 / 4) (hW : 1 ≤ W) :
    |(∫ w in (-(1 / 2) : ℝ)..W, Φ w * gfin (v w)) - ∫ w in (0 : ℝ)..W, Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))| ≤
      kGfin * (3 * (2 * P0 * d1 + P1 * e0) * √W + 2 * P0 * e0 / √W) := by
  simpa only [gfin_eq_kern] using gfin_shift hΦ hv hP0 hP1 he hd he0 he1 hd0 hd1 hW kGfin_nonneg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfin.gfin_shift'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gfin_shift'

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfin

