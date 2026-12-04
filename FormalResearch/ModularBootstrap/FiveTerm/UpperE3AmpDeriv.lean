module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst

/-!
# The continued amplitude and its derivative on the edge ray (`E3`, third clause)

For `v ≥ r`: `‖A₀(v + i/2)‖ ≤ W₀ e^{-2πv}` and `‖A₀'(v + i/2)‖ ≤ W₁ e^{-2πv}` with `A₀ = upperAmpOut δ F k`, uniformly in
`δ ∈ (0, 1/40)`, `k > 0` and the comb remainder `F` (`‖F‖ ≤ M`): sup bound `norm_upperAmpOut_le` and a Cauchy estimate.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

theorem upperAmpOut_edge_bounds {r M : ℝ} (hr : 0 < r) :
    ∃ W₀ W₁ : ℝ, 0 ≤ W₀ ∧ 0 ≤ W₁ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), 0 < k →
      DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ v : ℝ, r ≤ v →
        ‖upperAmpOut δ F k ((v : ℂ) + Complex.I / 2)‖ ≤ W₀ * Real.exp (-(2 * π * v)) ∧
        ‖deriv (upperAmpOut δ F k) ((v : ℂ) + Complex.I / 2)‖ ≤ W₁ * Real.exp (-(2 * π * v)) := by
  have hpi := Real.pi_pos
  set ρ₀ : ℝ := r / 2 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  obtain ⟨W, hW, hWb⟩ := norm_upperAmpOut_le (ρ₀ := ρ₀) (M := M) hρ₀0
  set R : ℝ := min (1 / 32) (r / 4) with hR
  have hR0 : 0 < R := lt_min (by norm_num) (by positivity)
  have hR1 : R ≤ 1 / 32 := min_le_left _ _
  have hR2 : R ≤ r / 4 := min_le_right _ _
  refine ⟨W * Real.exp M, W * Real.exp M * Real.exp (2 * π * R) / R, by positivity, by positivity, ?_⟩
  intro δ hδ0 hδ1 F k hk hFd hFb v hv
  have hbS : ((v : ℂ) + Complex.I / 2) ∈ outerStrip ρ₀ := by
    refine ⟨?_, ?_⟩
    · simp
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re, zero_div, add_zero]
      rw [abs_of_pos (by linarith)]; linarith
  refine ⟨?_, ?_⟩
  · have := hWb δ hδ0 hδ1 F k hk hFb _ hbS
    simpa [abs_of_pos (by linarith : 0 < v)] using this
  · have hhol := differentiableOn_upperAmpOut hρ₀0 hδ0 hδ1 hFd hk
    have hsub : closedBall ((v : ℂ) + Complex.I / 2) R ⊆ outerStrip ρ₀ := by
      intro w hw
      rw [mem_closedBall, Complex.dist_eq] at hw
      have h1 : |(w - ((v : ℂ) + Complex.I / 2)).im| ≤ R := (Complex.abs_im_le_norm _).trans hw
      have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ R := (Complex.abs_re_le_norm _).trans hw
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
        zero_add, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
        zero_div, add_zero] at h1 h2
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      refine ⟨?_, ?_⟩
      · change |w.im - 1 / 2| < 1 / 16
        rw [abs_lt]; constructor <;> linarith [h1'.1, h1'.2]
      · exact lt_of_lt_of_le (by linarith [h2'.1]) (le_abs_self _)
    have hdc : DiffContOnCl ℂ (upperAmpOut δ F k) (ball ((v : ℂ) + Complex.I / 2) R) :=
      (hhol.mono (by rw [closure_ball _ hR0.ne']; exact hsub)).diffContOnCl
    have hsph : ∀ w ∈ sphere ((v : ℂ) + Complex.I / 2) R,
        ‖upperAmpOut δ F k w‖ ≤ W * Real.exp M * Real.exp (2 * π * R) * Real.exp (-(2 * π * v)) := by
      intro w hw
      have hw' : w ∈ outerStrip ρ₀ := hsub (sphere_subset_closedBall hw)
      have := hWb δ hδ0 hδ1 F k hk hFb w hw'
      refine this.trans ?_
      have hre : v - R ≤ |w.re| := by
        rw [mem_sphere, Complex.dist_eq] at hw
        have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ R := (Complex.abs_re_le_norm _).trans (le_of_eq hw)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
          zero_div, add_zero] at h2
        have := (abs_le.mp h2).1
        have := le_abs_self w.re
        linarith
      have h3 : Real.exp (-(2 * π * |w.re|)) ≤ Real.exp (2 * π * R) * Real.exp (-(2 * π * v)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc W * Real.exp M * Real.exp (-(2 * π * |w.re|)) ≤
          W * Real.exp M * (Real.exp (2 * π * R) * Real.exp (-(2 * π * v))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc hsph
    calc _ ≤ _ := this
      _ = _ := by ring

/-! ### General-weight continued amplitude and edge derivative bounds (`D : UpperDatum`) -/

open FormalResearch.ModularBootstrap.Upper.Hankel

/-- General-weight continued amplitude on the outer half strips (`ctu:strip`, `ctu:smooth-env`). -/
noncomputable abbrev upperAmpOutOf (D : UpperDatum) (δ : ℝ) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  AampOf D δ F k b

/-- Holomorphy of `upperAmpOutOf D` on `outerStrip ρ₀`. -/
lemma differentiableOn_upperAmpOutOf (D : UpperDatum) {ρ₀ δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hδ0 : 0 < δ) (hδ40 : δ < 1 / 40) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (bandUpper (1 / 8)))
    {k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℂ (upperAmpOutOf D δ F k) (outerStrip ρ₀) := by
  obtain ⟨c, hc, hreg⟩ := upperIbp_reg_lower hρ₀
  intro b hb
  obtain ⟨hbim, hbre⟩ := hb
  have hbim0 : 0 < b.im := by linarith [(abs_lt.mp hbim).1]
  have hb16 : b ∈ bandUpper (1 / 16) := hbim
  have hb8 : b ∈ bandUpper (1 / 8) := by change |b.im - 1 / 2| < 1 / 8; linarith
  have hopen8 : IsOpen (bandUpper (1 / 8)) := isOpen_bandUpper (1 / 8)
  have hstrip : b ∈ imStrip := by
    have h := abs_lt.mp hbim; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hζ : DifferentiableAt ℂ zetaD b :=
    differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hstrip)
  have hslit : (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr ((hreg δ hδ0 hδ40 b hb16 hbre.le).1))
  have hreg_d : DifferentiableAt ℂ (gSlit (1 - δ)) b :=
    (((differentiableAt_const _).sub ((differentiableAt_const _).mul hζ)).cpow (differentiableAt_const _) hslit)
  have h1 : DifferentiableAt ℂ D.ampFix b := D.hampFix_diff.differentiableAt (hopen8.mem_nhds hb8)
  have h2 : DifferentiableAt ℂ F b := hF.differentiableAt (hopen8.mem_nhds hb8)
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (-Complex.I * w) ^ (D.prob.w - 1)) b := by fun_prop
  have h3 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr hbim0.ne'))
  have h4 : DifferentiableAt ℂ (ampF4Ord (D.prob.w - 1) k) b := by
    have h5 : DifferentiableAt ℂ (fun w : ℂ => hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * w)) b := by
      refine ((differentiableOn_hankelEpsOrd (D.prob.w - 1)).differentiableAt ?_).comp b (by fun_prop)
      refine (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ?_
      show 0 < ((k : ℂ) * b).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hk hbim0
    exact (differentiableAt_const 1).add h5
  unfold upperAmpOutOf AampOf smoothAmpOf
  exact (hreg_d.mul ((((h1.mul h2.cexp).mul hpow).mul h3).mul h4)).differentiableWithinAt

/-- Sup bound of `upperAmpOutOf D` on `outerStrip ρ₀` for `k ≥ k₀(w)`. -/
lemma norm_upperAmpOutOf_le (D : UpperDatum) {ρ₀ M : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ k₀ W : ℝ, 8 ≤ k₀ ∧ 0 ≤ W ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ (F : ℂ → ℂ) (k : ℝ), k₀ ≤ k →
      (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
      ∀ b ∈ outerStrip ρ₀, ‖upperAmpOutOf D δ F k b‖ ≤ W * Real.exp M * Real.exp (-(2 * π * |b.re|)) := by
  obtain ⟨c, hc, hreg⟩ := upperIbp_reg_lower hρ₀
  obtain ⟨Cf, hCf, hfix⟩ := D.hampFix_bound
  set p : ℕ := D.prob.w - 1 with hp
  obtain ⟨k₀, hk₀, hF4⟩ := ampF4Ord_norm_bounds p
  refine ⟨k₀, (3 / 2) * c ^ (-(1 : ℝ) / 2) * Cf, hk₀, by positivity, fun δ hδ0 hδ40 F k hk hFb b hb => ?_⟩
  obtain ⟨hbim, hbre⟩ := hb
  have hb16 : b ∈ bandUpper (1 / 16) := hbim
  obtain ⟨_, hwlow⟩ := hreg δ hδ0 hδ40 b hb16 hbre.le
  set w : ℂ := 1 - ((1 - δ : ℝ) : ℂ) * zetaD b with hw
  have e1 : ‖gSlit (1 - δ) b‖ ≤ c ^ (-(1 : ℝ) / 2) := by
    unfold gSlit
    have : (-(1 / 2 : ℂ)) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hc hwlow (by norm_num)
  have e2 : ‖D.ampFix b‖ ≤ Cf * (1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * Real.exp (-(2 * π * |b.re|)) :=
    hfix b hb16
  have e3 : ‖Complex.exp (F b)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hFb b hbim))
  have hb1 : ‖b‖ ≤ 1 + |b.re| := by
    have h1 : ‖b‖ ≤ |b.re| + |b.im| := Complex.norm_le_abs_re_add_abs_im b
    have h2 : |b.im| ≤ 1 := by
      have h := abs_lt.mp hbim
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    linarith
  have e4p : ‖(-Complex.I * b) ^ p‖ ≤ (1 + |b.re|) ^ (p : ℝ) := by
    rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) hb1 p
  have e4 : ‖b ^ (1 / 2 : ℂ)‖ ≤ (1 + |b.re|) ^ (1 / 2 : ℝ) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) hb1 (by norm_num)
  have e5 : ‖ampF4Ord p k b‖ ≤ 3 / 2 := (hF4 hk b hb16).2
  have hx : 0 < 1 + |b.re| := by positivity
  have hpow : (1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * (1 + |b.re|) ^ (p : ℝ) * (1 + |b.re|) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    have : (-(p : ℝ) - 1 / 2) + (p : ℝ) + 1 / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  unfold upperAmpOutOf AampOf smoothAmpOf
  simp only [norm_mul]
  calc ‖gSlit (1 - δ) b‖ * (‖D.ampFix b‖ * ‖Complex.exp (F b)‖ * ‖(-Complex.I * b) ^ p‖ *
          ‖b ^ (1 / 2 : ℂ)‖ * ‖ampF4Ord p k b‖)
      ≤ c ^ (-(1 : ℝ) / 2) * ((Cf * (1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * Real.exp (-(2 * π * |b.re|))) *
          Real.exp M * (1 + |b.re|) ^ (p : ℝ) * (1 + |b.re|) ^ (1 / 2 : ℝ) * (3 / 2)) := by gcongr
    _ = ((3 / 2) * c ^ (-(1 : ℝ) / 2) * Cf) * Real.exp M * Real.exp (-(2 * π * |b.re|)) *
          ((1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * (1 + |b.re|) ^ (p : ℝ) * (1 + |b.re|) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hpow, mul_one]

/-- **General-weight continued amplitude and derivative bounds on the edge ray `v ≥ r`**
(`cts:SDV-upper`, `ctu:upper-transfer`). -/
theorem upperAmpOutOf_edge_bounds (D : UpperDatum) {r M : ℝ} (hr : 0 < r) :
    ∃ k₀ W₀ W₁ : ℝ, 8 ≤ k₀ ∧ 0 ≤ W₀ ∧ 0 ≤ W₁ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 →
      ∀ (F : ℂ → ℂ) (k : ℝ), k₀ ≤ k →
        DifferentiableOn ℂ F (bandUpper (1 / 8)) → (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
        ∀ v : ℝ, r ≤ v →
          ‖upperAmpOutOf D δ F k ((v : ℂ) + Complex.I / 2)‖ ≤ W₀ * Real.exp (-(2 * π * v)) ∧
          ‖deriv (upperAmpOutOf D δ F k) ((v : ℂ) + Complex.I / 2)‖ ≤ W₁ * Real.exp (-(2 * π * v)) := by
  have hpi := Real.pi_pos
  set ρ₀ : ℝ := r / 2 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  obtain ⟨k₀, W, hk₀, hW, hWb⟩ := norm_upperAmpOutOf_le D (ρ₀ := ρ₀) (M := M) hρ₀0
  set R : ℝ := min (1 / 32) (r / 4) with hR
  have hR0 : 0 < R := lt_min (by norm_num) (by positivity)
  have hR1 : R ≤ 1 / 32 := min_le_left _ _
  have hR2 : R ≤ r / 4 := min_le_right _ _
  refine ⟨k₀, W * Real.exp M, W * Real.exp M * Real.exp (2 * π * R) / R, hk₀, by positivity, by positivity, ?_⟩
  intro δ hδ0 hδ1 F k hk hFd hFb v hv
  have hkpos : 0 < k := by linarith
  have hbS : ((v : ℂ) + Complex.I / 2) ∈ outerStrip ρ₀ := by
    refine ⟨by simp, ?_⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re, zero_div, add_zero]
    rw [abs_of_pos (by linarith)]; linarith
  refine ⟨?_, ?_⟩
  · have := hWb δ hδ0 hδ1 F k hk hFb _ hbS
    simpa [abs_of_pos (by linarith : 0 < v)] using this
  · have hhol := differentiableOn_upperAmpOutOf D hρ₀0 hδ0 hδ1 hFd hkpos
    have hsub : closedBall ((v : ℂ) + Complex.I / 2) R ⊆ outerStrip ρ₀ := by
      intro w hw
      rw [mem_closedBall, Complex.dist_eq] at hw
      have h1 : |(w - ((v : ℂ) + Complex.I / 2)).im| ≤ R := (Complex.abs_im_le_norm _).trans hw
      have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ R := (Complex.abs_re_le_norm _).trans hw
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im,
        zero_add, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
        zero_div, add_zero] at h1 h2
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      refine ⟨?_, ?_⟩
      · change |w.im - 1 / 2| < 1 / 16
        rw [abs_lt]; constructor <;> linarith [h1'.1, h1'.2]
      · exact lt_of_lt_of_le (by linarith [h2'.1]) (le_abs_self _)
    have hdc : DiffContOnCl ℂ (upperAmpOutOf D δ F k) (ball ((v : ℂ) + Complex.I / 2) R) :=
      (hhol.mono (by rw [closure_ball _ hR0.ne']; exact hsub)).diffContOnCl
    have hsph : ∀ w ∈ sphere ((v : ℂ) + Complex.I / 2) R,
        ‖upperAmpOutOf D δ F k w‖ ≤ W * Real.exp M * Real.exp (2 * π * R) * Real.exp (-(2 * π * v)) := by
      intro w hw
      have hw' : w ∈ outerStrip ρ₀ := hsub (sphere_subset_closedBall hw)
      have := hWb δ hδ0 hδ1 F k hk hFb w hw'
      refine this.trans ?_
      have hre : v - R ≤ |w.re| := by
        rw [mem_sphere, Complex.dist_eq] at hw
        have h2 : |(w - ((v : ℂ) + Complex.I / 2)).re| ≤ R := (Complex.abs_re_le_norm _).trans (le_of_eq hw)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re,
          zero_div, add_zero] at h2
        have := (abs_le.mp h2).1
        have := le_abs_self w.re
        linarith
      have h3 : Real.exp (-(2 * π * |w.re|)) ≤ Real.exp (2 * π * R) * Real.exp (-(2 * π * v)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      calc W * Real.exp M * Real.exp (-(2 * π * |w.re|))
          ≤ W * Real.exp M * (Real.exp (2 * π * R) * Real.exp (-(2 * π * v))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc hsph
    calc _ ≤ _ := this
      _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
