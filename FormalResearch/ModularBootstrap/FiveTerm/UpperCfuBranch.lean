module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
public import Mathlib.Analysis.Calculus.DSlope

/-!
# The upper branch point in the exact CFU chart

C11 (2), `cts:regI-vdC`: the branch height in `UpperDesign.sigmaDelta` is
attained in the local CFU chart and is comparable to the original height.
The proof uses the actual derivative and reflection laws of `virV`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

private noncomputable def branchHeight (a t : ℝ) : ℝ :=
  -(virV (-(t * I)) (a : ℂ)).im

private lemma branchHeight_zero (a : ℝ) : branchHeight a 0 = 0 := by
  simp [branchHeight, virV_eq_mul_virU]

private lemma hasDerivAt_branchHeight (a t : ℝ)
    (hd : DifferentiableAt ℂ (fun z => virV z (a : ℂ)) (-(t * I))) :
    HasDerivAt (branchHeight a) (deriv (fun z => virV z (a : ℂ)) (-(t * I))).re t := by
  have ht : HasDerivAt (fun z : ℂ => -(z * I)) (-I) (t : ℂ) := by
    have h := ((hasDerivAt_id (t : ℂ)).mul_const I).neg
    rw [one_mul] at h
    exact h
  have hc := (hd.hasDerivAt.comp (t : ℂ) ht).comp_ofReal
  have hi := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc).neg)
  convert hi using 1
  · funext x
    rfl
  · change _ = -(deriv (fun z => virV z (a : ℂ)) (-(t * I)) * -I).im
    simp [Complex.mul_im]

/-- C11 (2), `cts:regI-vdC`: for small real parameters the reviewed branch
height `sigmaDelta δ a` is the actual preimage of `-i etaDelta δ` under the
exact chart, with two-sided bounds uniform in both parameters.
The hypotheses express smallness in terms of the unscaled branch height. -/
theorem sigmaDelta_virV_preimage :
    ∃ r m M : ℝ, 0 < r ∧ 0 < m ∧ 0 < M ∧
      ∀ a δ : ℝ, |a| < r → 0 < etaDelta δ → etaDelta δ < m * r →
        0 < sigmaDelta δ a ∧ sigmaDelta δ a < r ∧
        virV (-(sigmaDelta δ a * I)) (a : ℂ) = -(etaDelta δ * I) ∧
        etaDelta δ / M ≤ sigmaDelta δ a ∧ sigmaDelta δ a ≤ etaDelta δ / m := by
  let κ : ℝ := 1 / virD0
  have hκ : 0 < κ := one_div_pos.mpr virD0_pos
  let m := κ / 2
  let M := 2 * κ
  have hm : 0 < m := half_pos hκ
  have hM : 0 < M := mul_pos two_pos hκ
  have hcont : ContinuousAt (fun p : ℂ × ℂ => (deriv (fun z => virV z p.2) p.1).re) (0, 0) :=
    Complex.continuous_re.continuousAt.comp contDiffAt_virDerivS.continuousAt
  have hval : (deriv (fun z => virV z 0) 0).re = κ := by
    rw [virDerivS_zero_zero, ← ofReal_one, ← ofReal_div, ofReal_re]
  have hder : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      m < (deriv (fun z => virV z p.2) p.1).re ∧
      (deriv (fun z => virV z p.2) p.1).re < M :=
    hcont.eventually (Ioo_mem_nhds (by simpa only [hval] using half_lt_self hκ)
      (by simpa only [hval, M] using lt_mul_of_one_lt_left hκ one_lt_two))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (contDiffAt2_virV.and (virV_conj.and hder))
  let r := R / 2
  refine ⟨r, m, M, half_pos hR, hm, hM, ?_⟩
  intro a δ ha hη₀ hηr
  have harg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) :
      ((-((t : ℂ) * I)), (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R := by
    change dist ((-((t : ℂ) * I)), (a : ℂ)) (0 : ℂ × ℂ) < R
    rw [dist_zero_right, Prod.norm_def, norm_neg, norm_mul, norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, max_lt_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ⟨ht.2.trans_lt (half_lt_self hR), ha.trans (half_lt_self hR)⟩
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) :
      HasDerivAt (branchHeight a) (deriv (fun z => virV z (a : ℂ)) (-(t * I))).re t :=
    hasDerivAt_branchHeight a t ((contDiffAt2_virV_slice (hball _ (harg t ht)).1).differentiableAt (by norm_num))
  have hcont' : ContinuousOn (branchHeight a) (Icc 0 r) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hlow : StrictMonoOn (fun t => branchHeight a t - m * t) (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (hcont'.sub (continuous_const.mul continuous_id).continuousOn)
    rw [interior_Icc]
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    change 0 < deriv (fun x => branchHeight a x - m * x) t
    have h : HasDerivAt (fun x => branchHeight a x - m * x) _ t :=
      (hD t ht').sub ((hasDerivAt_id t).const_mul m)
    rw [h.deriv, mul_one]
    exact sub_pos.mpr (hball _ (harg t ht')).2.2.1
  have hhigh : StrictMonoOn (fun t => M * t - branchHeight a t) (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      ((continuous_const.mul continuous_id).continuousOn.sub hcont')
    rw [interior_Icc]
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    change 0 < deriv (fun x => M * x - branchHeight a x) t
    have h : HasDerivAt (fun x => M * x - branchHeight a x) _ t :=
      ((hasDerivAt_id t).const_mul M).sub (hD t ht')
    rw [h.deriv, mul_one]
    exact sub_pos.mpr (hball _ (harg t ht')).2.2.2
  have hr : 0 < r := half_pos hR
  have h0mem : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hrmem : r ∈ Icc 0 r := ⟨hr.le, le_rfl⟩
  have hgr := hlow h0mem hrmem hr
  simp only [branchHeight_zero, mul_zero, sub_self] at hgr
  have himage := intermediate_value_Icc hr.le hcont'
  obtain ⟨t, ht, he⟩ := himage (show etaDelta δ ∈ Icc (branchHeight a 0) (branchHeight a r) by
    rw [branchHeight_zero]
    exact ⟨hη₀.le, hηr.le.trans ((sub_pos.mp hgr).le)⟩)
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    exact hη₀.ne' (by simpa only [branchHeight_zero] using he.symm)
  have htr : t < r := by
    refine lt_of_le_of_ne ht.2 ?_
    intro h
    rw [h] at he
    rw [he] at hgr
    exact (not_lt_of_ge hηr.le) (sub_pos.mp hgr)
  have hconj := (hball _ (harg t ht)).2.1
  change virV (starRingEnd ℂ (-(t * I))) (starRingEnd ℂ (a : ℂ)) =
    starRingEnd ℂ (virV (-(t * I)) (a : ℂ)) at hconj
  simp only [map_neg, map_mul, conj_ofReal, conj_I, mul_neg, virV_neg] at hconj
  have hre : (virV (-(t * I)) (a : ℂ)).re = 0 := by
    have h := congrArg Complex.re hconj
    simp only [neg_re, conj_re, neg_neg] at h
    rw [virV_neg, neg_re]
    linarith only [h]
  have hv : virV (-(t * I)) (a : ℂ) = -(etaDelta δ * I) := by
    apply Complex.ext
    · simp [hre, mul_re]
    · simpa [branchHeight, mul_im, neg_eq_iff_eq_neg] using he
  let S : Set ℝ := {t | 0 < t ∧ virV (-(t * I)) (a : ℂ) = -(etaDelta δ * I)}
  have hleast : IsLeast S t := by
    refine ⟨⟨ht0, hv⟩, ?_⟩
    intro y hy
    by_contra! hyt
    have hy' : 0 < y ∧ virV (-(y * I)) (a : ℂ) = -(etaDelta δ * I) := hy
    have hymem : y ∈ Icc 0 r := ⟨hy'.1.le, hyt.le.trans ht.2⟩
    have hgy : branchHeight a y = etaDelta δ := by simp [branchHeight, hy'.2, mul_im]
    have h := hlow hymem ht hyt
    change branchHeight a y - m * y < branchHeight a t - m * t at h
    rw [hgy, he] at h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hyt.le hm.le)) (by linarith only [h])
  have hσ : sigmaDelta δ a = t := by
    simpa only [sigmaDelta, S, neg_mul] using hleast.csInf_eq
  have hl := hlow h0mem ht ht0
  have hu := hhigh h0mem ht ht0
  simp only [branchHeight_zero, mul_zero, sub_self, he] at hl hu
  rw [hσ]
  refine ⟨ht0, htr, hv, (div_le_iff₀ hM).mpr ?_, (le_div_iff₀ hm).mpr ?_⟩
  · linarith only [hu]
  · linarith only [hl]

/-- C11 (2), `cts:regI-vdC`: the denominator of the squared upper
regulariser vanishes at the specified unscaled branch point. -/
theorem yVirC_etaDelta {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    yVirC (-(etaDelta δ * I)) = -(((δ / (2 - δ) : ℝ) : ℂ) * I) := by
  let t := δ / (2 - δ)
  have hd : 0 < 2 - δ := by linarith only [hδ']
  have ht : 0 < t := div_pos hδ hd
  have ht₁ : t < 1 := (div_lt_one hd).mpr (by linarith only [hδ'])
  have htden : 0 < 1 + t ^ 2 := by positivity
  let ζ := π * etaDelta δ
  have hsin : Real.sin ζ = √2 * (2 * t) / (1 + t ^ 2) := by
    rw [show ζ = π * etaDelta δ from rfl, sin_pi_etaDelta hδ hδ']
    have hδden : 0 < 2 - 2 * δ + δ ^ 2 := by nlinarith only [hδ', sq_nonneg δ]
    have hratio : (2 * δ - δ ^ 2) / (2 - 2 * δ + δ ^ 2) = (2 * t) / (1 + t ^ 2) := by
      rw [div_eq_div_iff hδden.ne' htden.ne']
      dsimp only [t]
      field_simp [hd.ne']
      ring
    simp only [mul_div_assoc, hratio]
  have hsqrt : √(1 + Real.cos ζ ^ 2) = √2 * (1 - t ^ 2) / (1 + t ^ 2) := by
    have hR : 0 ≤ √2 * (1 - t ^ 2) / (1 + t ^ 2) := by
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (sub_nonneg.mpr (pow_le_one₀ ht.le ht₁.le))) htden.le
    have hR_sq : (√2 * (1 - t ^ 2) / (1 + t ^ 2)) ^ 2 = 1 + Real.cos ζ ^ 2 := by
      have h := Real.sin_sq_add_cos_sq ζ
      rw [hsin, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have he : 2 * (1 - t ^ 2) ^ 2 / (1 + t ^ 2) ^ 2 =
          2 - 2 * (2 * t) ^ 2 / (1 + t ^ 2) ^ 2 := by
        field_simp [htden.ne']
        ring
      rw [he]
      linarith only [h]
    rw [← hR_sq, Real.sqrt_sq hR]
  have hq : Real.sin ζ / (√(1 + Real.cos ζ ^ 2) + √2) = t := by
    rw [hsin, hsqrt]
    have hsum : √2 * (1 - t ^ 2) / (1 + t ^ 2) + √2 = (2 * √2) / (1 + t ^ 2) := by
      field_simp [htden.ne']
      ring
    rw [hsum, div_div_div_cancel_right₀ htden.ne']
    have h₂ : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h₂]
  unfold yVirC
  rw [show (π : ℂ) * -(etaDelta δ * I) = -((ζ : ℂ) * I) by dsimp [ζ]; push_cast; ring,
    Complex.sinh_neg, Complex.cosh_neg, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← ofReal_pow, ← ofReal_one, ← ofReal_add,
    show ((1 : ℝ) : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, ← ofReal_add]
  rw [neg_div, mul_div_right_comm, ← ofReal_div, hq]

private lemma deriv_yVirC_zero : deriv yVirC 0 = ((π / (2 * √2) : ℝ) : ℂ) := by
  let q (z : ℂ) := (1 + Complex.cosh ((π : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ)
  have hq₀ : q 0 = (√2 : ℝ) := by
    simp only [q, mul_zero, cosh_zero, one_pow, one_add_one_eq_two]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
    push_cast
    norm_num
  have hq : DifferentiableAt ℂ q 0 := by
    have h := one_add_cosh_pi_sq_slit (z := (0 : ℂ)) (by norm_num)
    exact DifferentiableAt.cpow_const (by fun_prop) h
  have hden : q 0 + (√2 : ℝ) ≠ 0 := by
    rw [hq₀, ← ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos (by positivity) (by positivity)).ne'
  have hn : HasDerivAt (fun z : ℂ => Complex.sinh ((π : ℂ) * z)) (π : ℂ) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).csinh
    simpa only [id_eq, mul_one, mul_zero, cosh_zero, one_mul] using h
  have hd := hn.div (hq.add (differentiableAt_const (√2 : ℂ))).hasDerivAt hden
  change HasDerivAt yVirC _ 0 at hd
  rw [hd.deriv]
  simp only [mul_zero, sinh_zero, zero_mul, sub_zero, Pi.add_apply]
  rw [hq₀, ← ofReal_add, ← ofReal_pow,
    ← ofReal_mul, ← ofReal_div]
  congr 1
  have h₂ : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h₂]
  ring

/-- C11 (2), `cts:regI-vdC`: on the exact chart the denominator of the
squared regulariser has a simple zero at `s = -i sigmaDelta δ a`. The
divided difference is analytic at the branch point and nonzero there.
This is the local denominator factorisation, before taking the square root. -/
theorem upperCfu_branch_simple_zero :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧
      ∀ a δ : ℝ, |a| < r → 0 < δ → δ < 1 / 4 → etaDelta δ < m * r →
        let σ := sigmaDelta δ a
        ∃ D : ℂ → ℂ, AnalyticAt ℂ D (-(σ * I)) ∧ D (-(σ * I)) ≠ 0 ∧
          ∀ s : ℂ, yVirC (virV s (a : ℂ)) + (δ / (2 - δ) : ℝ) * I =
            (s + σ * I) * D s := by
  let V (p : ℂ × ℂ) := virV p.1 p.2
  have hV : ContinuousAt V (0, 0) := contDiffAt_virV.continuousAt
  have hV' : Tendsto V (𝓝 (0, 0)) (𝓝 0) := by simpa only [V, virV_zero_zero] using hV.tendsto
  have hy : AnalyticAt ℂ yVirC 0 := analyticOnNhd_yVirC 0 (by norm_num)
  have hy' : ∀ᶠ z in 𝓝 (0 : ℂ), deriv yVirC z ≠ 0 := by
    apply hy.deriv.continuousAt.eventually_ne
    rw [deriv_yVirC_zero]
    exact ofReal_ne_zero.mpr (div_pos Real.pi_pos (by positivity)).ne'
  have hVd : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), deriv (fun z => virV z p.2) p.1 ≠ 0 := by
    apply contDiffAt_virDerivS.continuousAt.eventually_ne
    rw [virDerivS_zero_zero]
    exact one_div_ne_zero virD0C_ne
  have hy_dom : ∀ᶠ z : ℂ in 𝓝 0, z ∈ {z : ℂ | |z.im| < 1 / 2} :=
    isOpen_virStrip.mem_nhds (by norm_num)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (contDiffAt2_virV.and (hVd.and (hV'.eventually (hy_dom.and hy'))))
  obtain ⟨r₀, m, M, hr₀, hm, _, hroot⟩ := sigmaDelta_virV_preimage
  let r := min r₀ R
  have hr : 0 < r := lt_min hr₀ hR
  refine ⟨r, m, hr, hm, ?_⟩
  intro a δ ha hδ hδ' hηr σ
  have hη := (etaDelta_mem hδ hδ').1
  have hηr₀ : etaDelta δ < m * r₀ :=
    hηr.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le)
  obtain ⟨hσ₀, _, hσ_eq, _, hσhi⟩ :=
    hroot a δ (ha.trans_le (min_le_left _ _)) hη hηr₀
  have hσr : σ < r :=
    hσhi.trans_lt ((div_lt_iff₀ hm).mpr (by rwa [mul_comm]))
  have harg (s : ℂ) (hs : s ∈ ball (0 : ℂ) R) : (s, (a : ℂ)) ∈ ball (0 : ℂ × ℂ) R := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨mem_ball_zero_iff.mp hs, ha.trans_le (min_le_right _ _)⟩
  let s₀ : ℂ := -(σ * I)
  have hs₀ : s₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, show s₀ = -(σ * I) from rfl, norm_neg, norm_mul, norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hσ₀.le]
    exact hσr.trans_le (min_le_right _ _)
  let f (s : ℂ) := yVirC (virV s (a : ℂ))
  have hdiff (s : ℂ) (hs : s ∈ ball (0 : ℂ) R) : DifferentiableAt ℂ f s := by
    have h := hball _ (harg s hs)
    exact (analyticOnNhd_yVirC _ h.2.2.1).differentiableAt.comp s
      ((contDiffAt2_virV_slice h.1).differentiableAt (by norm_num))
  have hf : AnalyticAt ℂ f s₀ :=
    ((show DifferentiableOn ℂ f (ball 0 R) from
      fun s hs => (hdiff s hs).differentiableWithinAt).analyticOnNhd isOpen_ball) _ hs₀
  have h0 := hball _ (harg s₀ hs₀)
  have hd : deriv f s₀ ≠ 0 := by
    have heq := (((analyticOnNhd_yVirC _ h0.2.2.1).differentiableAt.hasDerivAt).comp s₀
      ((contDiffAt2_virV_slice h0.1).differentiableAt (by norm_num)).hasDerivAt).deriv
    exact heq.trans_ne (mul_ne_zero h0.2.2.2 h0.2.1)
  refine ⟨dslope f s₀, hf.dslope s₀, ?_, fun s => ?_⟩
  · change dslope f s₀ s₀ ≠ 0
    simpa only [dslope_same] using hd
  · have hzero : f s₀ = -((δ / (2 - δ) : ℝ) * I : ℂ) := by
      dsimp only [f, s₀]
      rw [hσ_eq, yVirC_etaDelta hδ hδ']
    have hdiv := sub_smul_dslope f s₀ s
    simpa only [hzero, f, s₀, smul_eq_mul, sub_neg_eq_add] using hdiv.symm

/-- C11 (2), `cts:regI-vdC`: moving a linear amplitude phase into the
cubic parameter on the exact chart. The choice of the upper saddle phase
and its identification with the comb coordinate are separate steps. -/
theorem upperCfu_virV_phase_shift {c : ℂ} (hc : c ≠ 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), ∀ ψ : ℂ,
      Complex.exp (I * c * virPhiDualC (virV p.1 p.2) (virXPrime p.2)) *
        Complex.exp (I * ψ * p.1) =
      Complex.exp (I * c * ((p.2 + ψ / c) * p.1 + p.1 ^ 3 / 3)) := by
  filter_upwards [virPhiDualC_virV_eq] with p hψ ψ
  rw [hψ, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- `slitSlope (s, a) = V_s-quotient`: `y(V(s; a)) = s * slitSlope (s, a)`, the holomorphic slope of the
slit coordinate in the exact CFU chart (`slitSlope_mul`). -/
noncomputable def slitSlope (p : ℂ × ℂ) : ℂ :=
  virU (p.1 ^ 2) p.2 * dslope yVirC 0 (virV p.1 p.2)

lemma slitSlope_mul (s a : ℂ) : s * slitSlope (s, a) = yVirC (virV s a) := by
  unfold slitSlope
  simp only
  rw [← mul_assoc, ← virV_eq_mul_virU]
  simpa only [sub_zero, smul_eq_mul, yVirC_zero] using sub_smul_dslope yVirC 0 (virV s a)

lemma contDiffAt_slitSlope : ContDiffAt ℂ ∞ slitSlope (0, 0) := by
  have hp : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => (p.1 ^ 2, p.2)) (0, 0) :=
    ((contDiff_fst.pow 2).prodMk contDiff_snd).contDiffAt
  have hu : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => virU p.1 p.2) ((0 : ℂ) ^ 2, 0) := by
    simpa only [zero_pow two_ne_zero] using contDiffAt_virU
  have hy : ContDiffAt ℂ ∞ (dslope yVirC 0) (virV 0 0) := by
    rw [virV_zero_zero]
    exact ((analyticOnNhd_yVirC 0 (by norm_num)).dslope 0).contDiffAt
  exact (hu.comp (0, 0) hp).mul (hy.comp (0, 0) contDiffAt_virV)

lemma slitSlope_zero :
    slitSlope (0, 0) = ((1 / virD0 * (π / (2 * √2)) : ℝ) : ℂ) := by
  unfold slitSlope
  rw [zero_pow two_ne_zero, virU_zero_zero, virV_zero_zero, dslope_same, deriv_yVirC_zero]
  push_cast
  rfl

private lemma norm_dslope_le_of_deriv {f : ℂ → ℂ} {r M : ℝ} {s z : ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) r, DifferentiableAt ℂ f w)
    (hM : ∀ w ∈ ball (0 : ℂ) r, ‖deriv f w‖ ≤ M)
    (hs : s ∈ ball (0 : ℂ) r) (hz : z ∈ ball (0 : ℂ) r) : ‖dslope f z s‖ ≤ M := by
  by_cases h : s = z
  · rw [h, dslope_same]
    exact hM _ hz
  rw [dslope_of_ne _ h, slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  exact (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le hf hM hz hs

/-- C11 (2), `cts:regI-vdC`, line 972. After cancelling the zero at `s = 0`
and the branch preimage at `s = -i sigmaDelta δ a`, the squared regulariser
is a holomorphic factor `W = 1 + O(δ)` on a fixed disc. The bound
`‖W - 1‖ < 1/2` places it on the principal square-root branch. This concerns
the regulariser factor alone, before multiplication by the other amplitudes. -/
theorem upperCfu_regularizer_quotient :
    ∃ r m δ₀ C : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < C ∧
      ∀ a δ : ℝ, |a| < r → 0 < δ → δ < δ₀ → etaDelta δ < m * r →
        let σ := sigmaDelta δ a
        ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (ball (0 : ℂ) r) ∧
          ∀ s ∈ ball (0 : ℂ) r,
            ‖W s - 1‖ ≤ C * δ ∧ ‖W s - 1‖ < 1 / 2 ∧
            (2 / (2 - δ) : ℝ) * yVirC (virV s (a : ℂ)) * (s + σ * I) =
              s * (yVirC (virV s (a : ℂ)) + (δ / (2 - δ) : ℝ) * I) * W s := by
  let κ : ℝ := 1 / virD0 * (π / (2 * √2))
  have hκ : 0 < κ := by dsimp [κ]; positivity [virD0_pos, Real.pi_pos]
  have hG := contDiffAt_slitSlope
  let M : ℝ := ‖fderiv ℂ slitSlope (0, 0)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hcont : ContinuousAt (fun p : ℂ × ℂ => ‖fderiv ℂ slitSlope p‖) (0, 0) :=
    (hG.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.norm
  have hlo : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), κ / 2 < ‖slitSlope p‖ := by
    apply hG.continuousAt.norm.eventually
    apply Ioi_mem_nhds
    change κ / 2 < ‖slitSlope (0, 0)‖
    rw [slitSlope_zero, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    exact half_lt_self hκ
  have hhi : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖fderiv ℂ slitSlope p‖ < M :=
    hcont.eventually (Iio_mem_nhds (lt_add_one _))
  have hdiff : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 slitSlope p :=
    (hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and (hlo.and hhi))
  obtain ⟨r₀, m, _, hr₀, hm, _, hroot⟩ := sigmaDelta_virV_preimage
  let r := min r₀ (min R (κ / (4 * M)))
  have hr : 0 < r := lt_min hr₀ (lt_min hR (by positivity))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrR : r ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hrκ : r ≤ κ / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
  let C := 1 + 16 * M / κ ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  let δ₀ := min (1 / 4) (1 / (2 * C))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  refine ⟨r, m, δ₀, C, hr, hm, hδ₀, hC, ?_⟩
  intro a δ ha hδ hlt hη σ
  have hδ4 : δ < 1 / 4 := hlt.trans_le (min_le_left _ _)
  obtain ⟨hσ, _, hσeq, _, hσle⟩ := hroot a δ (ha.trans_le hrr₀) (etaDelta_mem hδ hδ4).1
    (hη.trans_le (mul_le_mul_of_nonneg_left hrr₀ hm.le))
  let z : ℂ := -(σ * I)
  have hz_norm : ‖z‖ = σ := by
    simp only [z, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (show 0 < σ from hσ)
  have hz : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, hz_norm]
    exact hσle.trans_lt ((div_lt_iff₀ hm).mpr (by rwa [mul_comm]))
  let f (s : ℂ) := slitSlope (s, (a : ℂ))
  have hf_arg (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : (s, (a : ℂ)) ∈ ball (0 : ℂ × ℂ) R := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨(mem_ball_zero_iff.mp hs).trans_le hrR, ha.trans_le hrR⟩
  have hf (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) :
      HasDerivAt f (fderiv ℂ slitSlope (s, (a : ℂ)) (1, 0)) s := by
    have hi : HasDerivAt (fun t : ℂ => (t, (a : ℂ))) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (a : ℂ))
    exact ((hball _ (hf_arg s hs)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hi
  have hf' (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : ‖deriv f s‖ ≤ M := by
    rw [(hf s hs).deriv]
    have h₁ : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [h₁, mul_one])).trans
      (hball _ (hf_arg s hs)).2.2.le
  have hfl (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : κ / 2 < ‖f s‖ :=
    (hball _ (hf_arg s hs)).2.1
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) r) :=
    fun s hs => (hf s hs).differentiableAt.differentiableWithinAt
  have hf_an := hf_diff.analyticOnNhd isOpen_ball
  let Q := dslope f z
  let D (s : ℂ) := f s + z * Q s
  let W (s : ℂ) := (2 / (2 - δ) : ℝ) * f s / D s
  have hQ (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : ‖Q s‖ ≤ M :=
    norm_dslope_le_of_deriv (fun w hw => (hf w hw).differentiableAt) hf' hs hz
  have hD (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : κ / 4 ≤ ‖D s‖ := by
    have htri : ‖f s‖ ≤ ‖D s‖ + ‖z‖ * ‖Q s‖ := by
      simpa only [D, add_sub_cancel_right, norm_mul] using norm_sub_le (D s) (z * Q s)
    have hprod : ‖z‖ * ‖Q s‖ ≤ κ / 4 := by
      calc
        _ ≤ (κ / (4 * M)) * M :=
          mul_le_mul ((mem_ball_zero_iff.mp hz).le.trans hrκ) (hQ s hs) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    linarith only [hfl s hs, htri, hprod]
  have hD_ne (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : D s ≠ 0 :=
    norm_pos_iff.mp ((show 0 < κ / 4 by positivity).trans_le (hD s hs))
  have hy (s : ℂ) : yVirC (virV s (a : ℂ)) = s * f s := (slitSlope_mul s _).symm
  have hzero : z * f z = -((δ / (2 - δ) : ℝ) * I : ℂ) := by
    rw [← hy, show z = -(sigmaDelta δ a * I) from rfl, hσeq, yVirC_etaDelta hδ hδ4]
  have hβ : 0 < δ / (2 - δ) := div_pos hδ (by linarith only [hδ4])
  have hβ_le : δ / (2 - δ) ≤ δ :=
    div_le_self hδ.le (by linarith only [hδ4])
  have hσ' : σ ≤ 2 * δ / κ := by
    have hn := congrArg norm hzero
    rw [norm_mul, hz_norm, norm_neg, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hβ.le] at hn
    rw [le_div_iff₀ hκ]
    have hprod := mul_le_mul_of_nonneg_left (hfl z hz).le hσ.le
    nlinarith only [hprod, hn, hβ_le]
  have hD_eq (s : ℂ) : yVirC (virV s (a : ℂ)) + (δ / (2 - δ) : ℝ) * I = (s - z) * D s := by
    have hq : (s - z) * Q s = f s - f z := sub_smul_dslope f z s
    have heq : (s - z) * D s = s * f s - z * f z := by
      rw [show (s - z) * D s = (s - z) * f s + z * ((s - z) * Q s) by unfold D; ring, hq]
      ring
    rw [heq, ← hy, hzero, sub_neg_eq_add]
  refine ⟨W, fun s hs => ?_, fun s hs => ?_⟩
  · have hDa : AnalyticAt ℂ D s := (hf_an s hs).add (analyticAt_const.mul ((hf_an s hs).dslope z))
    exact ((analyticAt_const.mul (hf_an s hs)).div hDa (hD_ne s hs)).differentiableAt.differentiableWithinAt
  · have hdiv : ‖z * Q s / D s‖ ≤ (8 * M / κ ^ 2) * δ := by
      rw [norm_div, norm_mul, hz_norm]
      calc
        _ ≤ (2 * δ / κ * M) / (κ / 4) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hσ' (hQ s hs) (norm_nonneg _) (by positivity)) (by positivity) (hD s hs)
        _ = _ := by field_simp; ring
    have hscale : (2 / (2 - δ) : ℝ) = 1 + δ / (2 - δ) := by
      field_simp [show 2 - δ ≠ 0 by linarith only [hδ4]]
      ring
    have hsc : (2 / (2 - δ) : ℝ) ≤ 2 := by rw [hscale]; linarith only [hβ_le, hδ4]
    have hsc₀ : 0 ≤ (2 / (2 - δ) : ℝ) := by rw [hscale]; positivity
    have hW : W s - 1 = ((δ / (2 - δ) : ℝ) : ℂ) - (2 / (2 - δ) : ℝ) * (z * Q s / D s) := by
      have he : f s = D s - z * Q s := by unfold D; ring
      change (2 / (2 - δ) : ℝ) * f s / D s - 1 = _
      rw [he, hscale]
      push_cast
      field_simp [hD_ne s hs]
      ring
    have hWbound : ‖W s - 1‖ ≤ C * δ := by
      rw [hW]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc₀, Real.norm_of_nonneg hβ.le]
      calc
        _ ≤ δ + 2 * ((8 * M / κ ^ 2) * δ) :=
          add_le_add hβ_le (mul_le_mul hsc hdiv (norm_nonneg _) (by norm_num))
        _ = _ := by unfold C; ring
    refine ⟨hWbound, hWbound.trans_lt ?_, ?_⟩
    · have hδC : δ < 1 / (2 * C) := hlt.trans_le (min_le_right _ _)
      have := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hδC
      linarith only [this]
    · rw [hD_eq, hy]
      change _ = s * ((s - z) * D s) * ((2 / (2 - δ) : ℝ) * f s / D s)
      rw [show s - z = s + σ * I by simp [z]]
      field_simp [hD_ne s hs]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.sigmaDelta_virV_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaDelta_virV_preimage

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.yVirC_etaDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms yVirC_etaDelta

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_branch_simple_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_branch_simple_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_virV_phase_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_virV_phase_shift

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_regularizer_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_regularizer_quotient

end FormalResearch.ModularBootstrap.FiveTerm
