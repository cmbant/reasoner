module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the patched function `b coth(pi b)` (`spinnotes:K1`, `spinnotes:K2`)

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.1
(`spinnotes:K1`, `eq:K8`) and Lemma K.2 (`spinnotes:K2`, `eq:K18`), and `SPINZ_PARTL_PLAN.md` §7
("Removable value"):

`cothC` in `SpinZEnclosures` is totalised at `0`, so `b * cothC b` has a removable singularity at
`b = 0`.  This module defines the patched function

`bCoth b := if b = 0 then 1 / π else b * cothC b`

and proves:
* `bCoth_zero`, `bCoth_of_ne_zero`: values at and away from `0`;
* `bCoth_neg`: `bCoth (-b) = bCoth b` (evenness);
* `bCoth_conj`, `bCoth_im_ofReal`: real symmetry and real-valuedness on `ℝ`;
* `bCoth_differentiableOn`: holomorphy on `{b : ℂ | |b.im| < 1}`, proved by writing
  `bCoth b = cosh (π b) / dslope (fun z => sinh (π z)) 0 b`;
* `bCoth_linear_bound`: `∃ C > 0, ∀ b, |b.im| ≤ 1/2 → ‖bCoth b‖ ≤ C * (1 + |b.re|)`.
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The patched function `b coth(π b)` with removable value `1 / π` at `b = 0`
(`spinnotes:K1`, `eq:K8`). -/
noncomputable def bCoth (b : ℂ) : ℂ :=
  if b = 0 then 1 / (π : ℂ) else b * cothC b

lemma bCoth_zero : bCoth 0 = 1 / (π : ℂ) := by
  simp [bCoth]

lemma bCoth_of_ne_zero {b : ℂ} (hb : b ≠ 0) : bCoth b = b * cothC b := by
  simp [bCoth, hb]

/-- Evenness of `bCoth`: `bCoth (-b) = bCoth b`. -/
theorem bCoth_neg (b : ℂ) : bCoth (-b) = bCoth b := by
  by_cases hb : b = 0
  · subst hb; simp [bCoth]
  · rw [bCoth_of_ne_zero (neg_ne_zero.mpr hb), bCoth_of_ne_zero hb]
    unfold cothC
    rw [mul_neg, Complex.cosh_neg, Complex.sinh_neg]
    ring

/-- Real symmetry of `bCoth`: `bCoth (conj b) = conj (bCoth b)`. -/
theorem bCoth_conj (b : ℂ) : bCoth (starRingEnd ℂ b) = starRingEnd ℂ (bCoth b) := by
  by_cases hb : b = 0
  · subst hb; simp [bCoth]
  · have hcb : starRingEnd ℂ b ≠ 0 := by simpa using hb
    rw [bCoth_of_ne_zero hcb, bCoth_of_ne_zero hb]
    unfold cothC
    have hpi : (π : ℂ) * starRingEnd ℂ b = starRingEnd ℂ ((π : ℂ) * b) := by simp
    rw [hpi, Complex.cosh_conj, Complex.sinh_conj]
    simp

/-- `bCoth` is real-valued on the real axis. -/
theorem bCoth_im_ofReal (x : ℝ) : (bCoth (x : ℂ)).im = 0 := by
  have h := bCoth_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-! ### Holomorphy on `{b : ℂ | |b.im| < 1}` via `dslope` -/

lemma hasDerivAt_sinh_pi_zero : HasDerivAt (fun z : ℂ => Complex.sinh (π * z)) (π : ℂ) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => (π : ℂ) * z) (π : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have h2 := h1.csinh
  simpa using h2

lemma bCoth_eq_div_dslope (b : ℂ) :
    bCoth b = Complex.cosh (π * b) / dslope (fun z : ℂ => Complex.sinh (π * z)) 0 b := by
  by_cases hb : b = 0
  · subst hb
    rw [bCoth_zero, dslope_same, hasDerivAt_sinh_pi_zero.deriv]
    simp
  · rw [bCoth_of_ne_zero hb, dslope_of_ne _ hb, slope_def_field]
    simp only [mul_zero, Complex.sinh_zero, sub_zero]
    unfold cothC
    rw [div_div_eq_mul_div]
    ring

lemma sinh_pi_ne_zero_of_abs_im_lt_one {b : ℂ} (hb0 : b ≠ 0) (him : |b.im| < 1) :
    Complex.sinh (π * b) ≠ 0 := by
  intro h0
  have hexp_eq : Complex.exp (π * b) = Complex.exp (-(π * b)) := by
    rw [Complex.sinh] at h0
    have hsub : Complex.exp (π * b) - Complex.exp (-(π * b)) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right two_ne_zero
    exact sub_eq_zero.mp hsub
  have hexp2 : Complex.exp (2 * (π * b)) = 1 := by
    calc Complex.exp (2 * (π * b))
        = Complex.exp (π * b) * Complex.exp (π * b) := by rw [two_mul, Complex.exp_add]
      _ = Complex.exp (π * b) * Complex.exp (-(π * b)) := by nth_rw 2 [hexp_eq]
      _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.exp_eq_one_iff] at hexp2
  obtain ⟨n, hn⟩ := hexp2
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb_eq : b = (n : ℂ) * Complex.I := by
    have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
    apply mul_left_cancel₀ h2pi
    calc 2 * (π : ℂ) * b = 2 * ((π : ℂ) * b) := by ring
      _ = (n : ℂ) * (2 * (π : ℂ) * Complex.I) := hn
      _ = 2 * (π : ℂ) * ((n : ℂ) * Complex.I) := by ring
  have hbim : b.im = (n : ℝ) := by rw [hb_eq]; simp
  rw [hbim] at him
  have hn0 : n = 0 := by
    have habs : |(n : ℤ)| < 1 := by exact_mod_cast him
    exact Int.abs_lt_one_iff.mp habs
  apply hb0
  rw [hb_eq, hn0]
  simp

lemma dslope_sinh_pi_ne_zero {b : ℂ} (him : |b.im| < 1) :
    dslope (fun z : ℂ => Complex.sinh (π * z)) 0 b ≠ 0 := by
  by_cases hb : b = 0
  · subst hb
    rw [dslope_same, hasDerivAt_sinh_pi_zero.deriv]
    exact_mod_cast Real.pi_ne_zero
  · rw [dslope_of_ne _ hb, slope_def_field]
    simp only [mul_zero, Complex.sinh_zero, sub_zero]
    exact div_ne_zero (sinh_pi_ne_zero_of_abs_im_lt_one hb him) hb

/-- **Holomorphy of `bCoth` on `{b : ℂ | |b.im| < 1}`** (`spinnotes:K1`, `spinnotes:K2`). -/
theorem bCoth_differentiableOn : DifferentiableOn ℂ bCoth {b : ℂ | |b.im| < 1} := by
  have hfun : bCoth = fun b =>
      Complex.cosh (π * b) / dslope (fun z : ℂ => Complex.sinh (π * z)) 0 b :=
    funext bCoth_eq_div_dslope
  rw [hfun]
  have hsinh : DifferentiableOn ℂ (fun z : ℂ => Complex.sinh (π * z)) Set.univ := by
    intro z _; exact (DifferentiableAt.csinh (differentiableAt_id.const_mul (π : ℂ))).differentiableWithinAt
  have hdslope : DifferentiableOn ℂ (dslope (fun z : ℂ => Complex.sinh (π * z)) 0) Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hsinh
  have hcosh : DifferentiableOn ℂ (fun b : ℂ => Complex.cosh (π * b)) {b : ℂ | |b.im| < 1} := by
    intro b _; exact (DifferentiableAt.ccosh (differentiableAt_id.const_mul (π : ℂ))).differentiableWithinAt
  exact hcosh.div (hdslope.mono (Set.subset_univ _)) (fun b hb => dslope_sinh_pi_ne_zero hb)

/-! ### Linear growth bound on `{b : ℂ | |b.im| ≤ 1/2}` -/

lemma bCoth_norm_cosh_le_cosh_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ‖Complex.exp z + Complex.exp (-z)‖
      ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := norm_add_le _ _
    _ = Real.exp z.re + Real.exp (-z.re) := by rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]

lemma abs_sinh_re_le_norm_sinh (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.sinh z‖ := by
  rw [Complex.sinh, Real.sinh_eq, norm_div, Complex.norm_ofNat, abs_div,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have h := abs_norm_sub_norm_le (Complex.exp z) (Complex.exp (-z))
  rwa [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h

lemma cosh_le_two_mul_sinh {x : ℝ} (hx : 1 ≤ x) : Real.cosh x ≤ 2 * Real.sinh x := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : 3 ≤ Real.exp (2 * x) := by
    have h := Real.add_one_le_exp (2 * x)
    linarith
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul : 3 * Real.exp (-x) ≤ Real.exp x := by
    have h2 : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-x)]
  linarith

lemma norm_bCoth_le_two_of_abs_re_ge {b : ℂ} (hre : 1 / 2 ≤ |b.re|) (him : |b.im| ≤ 1 / 2) :
    ‖bCoth b‖ ≤ 2 * (1 + |b.re|) := by
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  have hpx : 1 ≤ π * |b.re| := by
    have hpi : 3 < π := Real.pi_gt_three
    nlinarith
  have hsh_pos : 0 < Real.sinh (π * |b.re|) := Real.sinh_pos_iff.mpr (by linarith)
  have hre_eq : |((π : ℂ) * b).re| = π * |b.re| := by
    simp [Complex.mul_re, abs_mul, abs_of_pos Real.pi_pos]
  have hcosh : ‖Complex.cosh ((π : ℂ) * b)‖ ≤ Real.cosh (π * |b.re|) := by
    have h := bCoth_norm_cosh_le_cosh_re ((π : ℂ) * b)
    rwa [← Real.cosh_abs, hre_eq] at h
  have hsinh : Real.sinh (π * |b.re|) ≤ ‖Complex.sinh ((π : ℂ) * b)‖ := by
    have h := abs_sinh_re_le_norm_sinh ((π : ℂ) * b)
    have habs : |Real.sinh ((π : ℂ) * b).re| = Real.sinh |((π : ℂ) * b).re| := by
      rcases le_total 0 ((π : ℂ) * b).re with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0)]
      · rw [abs_of_nonpos h0, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h0)]
    rwa [habs, hre_eq] at h
  have hcoth : ‖cothC b‖ ≤ 2 := by
    unfold cothC
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hsh_pos hsinh)]
    exact hcosh.trans ((cosh_le_two_mul_sinh hpx).trans (by linarith))
  have hbnorm : ‖b‖ ≤ 1 + |b.re| := by
    have h := Complex.norm_le_abs_re_add_abs_im b
    linarith
  rw [bCoth_of_ne_zero hb0, norm_mul]
  calc ‖b‖ * ‖cothC b‖ ≤ (1 + |b.re|) * 2 :=
        mul_le_mul hbnorm hcoth (norm_nonneg _) (by positivity)
    _ = 2 * (1 + |b.re|) := by ring

/-- **Linear growth bound for `bCoth` on `|Im b| ≤ 1/2`**:
`‖bCoth b‖ ≤ C (1 + |Re b|)` (`spinnotes:K1`(2), `spinnotes:K2`(1)). -/
theorem bCoth_linear_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖bCoth b‖ ≤ C * (1 + |b.re|) := by
  set K : Set ℂ := {b : ℂ | |b.re| ≤ 1 / 2 ∧ |b.im| ≤ 1 / 2}
  have hK_closed : IsClosed K :=
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hK_sub_ball : K ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro b hb
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im b, hb.1, hb.2]
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hK_closed hK_sub_ball
  have hK_sub_open : K ⊆ {b : ℂ | |b.im| < 1} := fun b hb => by
    show |b.im| < 1; linarith [hb.2]
  obtain ⟨C₀, hC₀⟩ := hK_compact.exists_bound_of_continuousOn
    (bCoth_differentiableOn.continuousOn.mono hK_sub_open)
  refine ⟨max 2 C₀, lt_of_lt_of_le two_pos (le_max_left _ _), fun b him => ?_⟩
  by_cases hre : 1 / 2 ≤ |b.re|
  · exact (norm_bCoth_le_two_of_abs_re_ge hre him).trans
      (mul_le_mul_of_nonneg_right (le_max_left 2 C₀) (by positivity))
  · have hbK : b ∈ K := ⟨le_of_not_ge hre, him⟩
    calc ‖bCoth b‖ ≤ C₀ := hC₀ b hbK
      _ ≤ max 2 C₀ := le_max_right 2 C₀
      _ = max 2 C₀ * 1 := (mul_one _).symm
      _ ≤ max 2 C₀ * (1 + |b.re|) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg b.re])
          (le_trans zero_le_two (le_max_left _ _))

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bCoth_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bCoth_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bCoth_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bCoth_linear_bound

end FormalResearch.ModularBootstrap.Spin.SpinZ
