module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuBranch

/-!
# The regulariser factor of the upper amplitude in the exact CFU chart

C11 (2), `cts:regI-vdC`, line 972. On the edge `b = v + i/2` one has
`ζ_D(b) = (1 - i y(v)) / (1 + i y(v))` with `y = yVirC`, for complex `v` near `0`.
Hence the regulariser `1 - (1 - δ) ζ_D` of the envelope `EeExt δ` is
`i (2 - δ) (y - i δ/(2-δ)) / (1 + i y)`; its reflection has the simple zero at `v = -i η_δ`
that `upperCfu_regularizer_quotient` removes in the chart `v = V(s; a)`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- The principal square root has non-negative real part. -/
lemma cpow_half_re_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  by_cases hw : w = 0
  · subst hw; simp
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have h1 := Complex.neg_pi_lt_arg w
    have : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      simp [Complex.log_im, div_eq_mul_inv]
    rw [this]; linarith [Real.pi_pos]
  · have h1 := Complex.arg_le_pi w
    have : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      simp [Complex.log_im, div_eq_mul_inv]
    rw [this]; linarith [Real.pi_pos]

/-- `(u²)^{1/2} = u` when `Re u > 0`. -/
lemma cpow_sq_half_of_re_pos {u : ℂ} (hu : 0 < u.re) : (u ^ 2) ^ (1 / 2 : ℂ) = u := by
  have h2 : ((u ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = u ^ 2 := by
    simp
  have hre := cpow_half_re_nonneg (u ^ 2)
  set t := (u ^ 2) ^ (1 / 2 : ℂ)
  have : (t - u) * (t + u) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · have ht : t = -u := eq_neg_of_add_eq_zero_left h
    rw [ht, Complex.neg_re] at hre
    linarith

lemma cosh_pi_add_I_half (v : ℂ) :
    Complex.cosh ((π : ℂ) * (v + Complex.I / 2)) = Complex.I * Complex.sinh ((π : ℂ) * v) := by
  have : (π : ℂ) * (v + Complex.I / 2) = (π : ℂ) * v + ((π / 2 : ℂ)) * Complex.I := by ring
  rw [this, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  have h1 : Complex.cos ((π / 2 : ℂ)) = 0 := by
    simp
  have h2 : Complex.sin ((π / 2 : ℂ)) = 1 := by
    simp
  rw [h1, h2]; ring

/-- On the edge `b = v + i/2`, `ζ_D(b) = (1 - i y(v)) / (1 + i y(v))` with `y = yVirC`, for `v` near `0`
(`‖sinh πv‖ < 1/2`, `‖y(v)‖ < 1/4`; the principal branch of `ζ_D` is the right one there). -/
theorem zetaD_edge_chart {v : ℂ} (hv : |v.im| < 1 / 2)
    (hS : ‖Complex.sinh ((π : ℂ) * v)‖ < 1 / 2) (hy : ‖yVirC v‖ < 1 / 4) :
    zetaD (v + Complex.I / 2) = (1 - Complex.I * yVirC v) / (1 + Complex.I * yVirC v) := by
  set S := Complex.sinh ((π : ℂ) * v) with hSdef
  set R := (1 + Complex.cosh ((π : ℂ) * v) ^ 2) ^ (1 / 2 : ℂ) with hRdef
  set r2 : ℂ := ((√2 : ℝ) : ℂ) with hr2def
  set y := yVirC v with hydef
  have hr2 : r2 ^ 2 = 2 := by
    rw [hr2def, ← Complex.ofReal_pow]; simp
  have hR : R ^ 2 = 2 + S ^ 2 := by
    have h := Complex.cpow_nat_inv_pow (1 + Complex.cosh ((π : ℂ) * v) ^ 2) (n := 2) (by norm_num)
    have h' : R ^ 2 = 1 + Complex.cosh ((π : ℂ) * v) ^ 2 := by
      rw [hRdef]; simp
    rw [h', Complex.cosh_sq]; ring
  have hRre : 0 < R.re := sqrt_one_add_cosh_re_pos hv
  have hs2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hDre : 1 < (R + r2).re := by
    rw [Complex.add_re, hr2def, Complex.ofReal_re]; linarith
  have hSre : ‖S‖ < 1 / 2 := hS
  have hr2re : r2.re = √2 := by rw [hr2def, Complex.ofReal_re]
  have hD : R + r2 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hDre; linarith
  have hy_eq : y = S / (R + r2) := rfl
  have hDiS : R + r2 + Complex.I * S ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, Complex.zero_re] at this
    have h2 : |S.im| ≤ ‖S‖ := Complex.abs_im_le_norm S
    have h3 := (abs_le.mp h2).1
    have h4 := (abs_le.mp h2).2
    linarith only [this, h3, h4, hSre, hRre, hs2, hr2re]
  have hDiS' : R + r2 - Complex.I * S ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, Complex.zero_re] at this
    have h2 : |S.im| ≤ ‖S‖ := Complex.abs_im_le_norm S
    have h3 := (abs_le.mp h2).1
    have h4 := (abs_le.mp h2).2
    linarith only [this, h3, h4, hSre, hRre, hs2, hr2re]
  have hr2S : r2 + Complex.I * S ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, hr2def, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.zero_re] at this
    have h2 : |S.im| ≤ ‖S‖ := Complex.abs_im_le_norm S
    have h3 := (abs_le.mp h2).1
    have h4 := (abs_le.mp h2).2
    linarith only [this, h3, h4, hSre, hRre, hs2, hr2re]
  have hiy : 1 + Complex.I * y ≠ 0 := by
    intro h
    have : Complex.I * y = -1 := eq_neg_of_add_eq_zero_right h
    have h2 := congrArg norm this
    rw [norm_mul, Complex.norm_I, one_mul, norm_neg, norm_one] at h2
    linarith
  have hu : (1 - Complex.I * y) / (1 + Complex.I * y) = (R + r2 - Complex.I * S) / (R + r2 + Complex.I * S) := by
    rw [hy_eq]; field_simp
  have hure : 0 < ((1 - Complex.I * y) / (1 + Complex.I * y)).re := by
    have hd : (1 - Complex.I * y) / (1 + Complex.I * y) - 1 = -2 * Complex.I * y / (1 + Complex.I * y) := by
      field_simp; ring
    have hn : ‖(1 - Complex.I * y) / (1 + Complex.I * y) - 1‖ < 1 := by
      rw [hd, norm_div, norm_mul, norm_mul, Complex.norm_I]
      have h1 : 3 / 4 ≤ ‖1 + Complex.I * y‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(Complex.I * y))
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_one] at this
        linarith
      rw [div_lt_one (by linarith)]
      norm_num
      linarith
    have := Complex.abs_re_le_norm ((1 - Complex.I * y) / (1 + Complex.I * y) - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have := (abs_le.mp this).1
    linarith
  unfold zetaD
  rw [cosh_pi_add_I_half]
  have hsq : (r2 - Complex.I * S) / (r2 + Complex.I * S) =
      ((1 - Complex.I * y) / (1 + Complex.I * y)) ^ 2 := by
    rw [hu, div_pow, div_eq_div_iff hr2S (pow_ne_zero 2 hDiS)]
    linear_combination (-(2 * Complex.I * S)) * hR + (2 * Complex.I * S) * hr2 + (-(2 * Complex.I * S ^ 3)) * Complex.I_sq
  change ((r2 - Complex.I * S) / (r2 + Complex.I * S)) ^ (1 / 2 : ℂ) = _
  rw [hsq, cpow_sq_half_of_re_pos hure]

/-- The reflected `ζ_D` on the edge: `zc v = conj (ζ_D (conj v + i/2))`. -/
noncomputable def zetaDRefl (v : ℂ) : ℂ := starRingEnd ℂ (zetaD (starRingEnd ℂ v + Complex.I / 2))

theorem zetaDRefl_chart {v : ℂ} (hv : |v.im| < 1 / 2)
    (hS : ‖Complex.sinh ((π : ℂ) * v)‖ < 1 / 2) (hy : ‖yVirC v‖ < 1 / 4) :
    zetaDRefl v = (1 + Complex.I * yVirC v) / (1 - Complex.I * yVirC v) := by
  have hv' : |(starRingEnd ℂ v).im| < 1 / 2 := by simpa using hv
  have hS' : ‖Complex.sinh ((π : ℂ) * starRingEnd ℂ v)‖ < 1 / 2 := by
    rw [show (π : ℂ) * starRingEnd ℂ v = starRingEnd ℂ ((π : ℂ) * v) by simp, Complex.sinh_conj,
      Complex.norm_conj]
    exact hS
  have hy' : ‖yVirC (starRingEnd ℂ v)‖ < 1 / 4 := by
    rw [yVirC_conj hv, Complex.norm_conj]; exact hy
  unfold zetaDRefl
  rw [zetaD_edge_chart hv' hS' hy', yVirC_conj hv]
  simp only [map_div₀, map_sub, map_add, map_mul, map_one, Complex.conj_I, Complex.conj_conj]
  ring

/-- The regulariser factor in the chart: `1 - (1-δ) ζ_D^refl = (δ - i (2-δ) y) / (1 - i y)`. -/
theorem regulariser_chart {δ : ℝ} {v : ℂ} (hv : |v.im| < 1 / 2)
    (hS : ‖Complex.sinh ((π : ℂ) * v)‖ < 1 / 2) (hy : ‖yVirC v‖ < 1 / 4) :
    1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl v =
      ((δ : ℂ) - Complex.I * (2 - δ) * yVirC v) / (1 - Complex.I * yVirC v) := by
  have hne : 1 - Complex.I * yVirC v ≠ 0 := by
    intro h
    have : Complex.I * yVirC v = 1 := by linear_combination -h
    have h2 := congrArg norm this
    rw [norm_mul, Complex.norm_I, one_mul, norm_one] at h2
    linarith
  rw [zetaDRefl_chart hv hS hy]
  field_simp
  push_cast
  ring

/-- `‖sinh πv‖`, `‖y(v)‖` and `|Im v|` are small on a small ball around `0`. -/
lemma exists_chart_ball : ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : ℂ, ‖v‖ < ρ →
    |v.im| < 1 / 2 ∧ ‖Complex.sinh ((π : ℂ) * v)‖ < 1 / 2 ∧ ‖yVirC v‖ < 1 / 16 := by
  have h1 : ∀ᶠ v : ℂ in 𝓝 0, ‖Complex.sinh ((π : ℂ) * v)‖ < 1 / 2 :=
    (Complex.continuous_sinh.comp (continuous_const.mul continuous_id)).norm.continuousAt.eventually_lt
      continuousAt_const (by simp)
  have hyc : ContinuousAt yVirC 0 :=
    (differentiableOn_yVirC.differentiableAt (isOpen_virStrip.mem_nhds (by simp))).continuousAt
  have h2 : ∀ᶠ v : ℂ in 𝓝 0, ‖yVirC v‖ < 1 / 16 :=
    hyc.norm.eventually_lt continuousAt_const (by simp [yVirC_zero])
  have h3 : ∀ᶠ v : ℂ in 𝓝 0, ‖v‖ < 1 / 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
    simpa using hv
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (h2.and h3))
  refine ⟨ρ, hρ, fun v hv => ?_⟩
  have := hball v (by simpa using hv)
  exact ⟨lt_of_le_of_lt (Complex.abs_im_le_norm v) this.2.2, this.1, this.2.1⟩

/-- Numerical control of the quotient `f / (W (1 - i y))` near `κ > 0`. -/
lemma regulariser_quotient_bounds {κ : ℝ} (hκ : 0 < κ) {f W y : ℂ} (hf : ‖f - (κ : ℂ)‖ < κ / 16)
    (hW : ‖W - 1‖ ≤ 1 / 8) (hy : ‖y‖ < 1 / 16) :
    W * (1 - Complex.I * y) ≠ 0 ∧ κ / 2 < (f / (W * (1 - Complex.I * y))).re ∧
      κ / 2 < ‖f / (W * (1 - Complex.I * y))‖ := by
  have hWn : ‖W‖ ≤ 9 / 8 := by
    have := norm_le_norm_add_norm_sub' W 1
    have h1 : ‖W‖ ≤ ‖(1 : ℂ)‖ + ‖W - 1‖ := by
      calc ‖W‖ = ‖(W - 1) + 1‖ := by ring_nf
        _ ≤ ‖W - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖(1 : ℂ)‖ + ‖W - 1‖ := add_comm _ _
    rw [norm_one] at h1; linarith
  set Dn := W * (1 - Complex.I * y) with hDn
  have hD1 : ‖Dn - 1‖ < 1 / 4 := by
    have : Dn - 1 = (W - 1) - Complex.I * y * W := by rw [hDn]; ring
    rw [this]
    calc ‖(W - 1) - Complex.I * y * W‖ ≤ ‖W - 1‖ + ‖Complex.I * y * W‖ := norm_sub_le _ _
      _ ≤ 1 / 8 + 1 / 16 * (9 / 8) := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
          exact add_le_add hW (mul_le_mul hy.le hWn (norm_nonneg _) (by norm_num))
      _ < 1 / 4 := by norm_num
  have hDn_lo : 3 / 4 ≤ ‖Dn‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - Dn)
    rw [show (1 : ℂ) - (1 - Dn) = Dn by ring, norm_one, norm_sub_rev] at this
    linarith
  have hDn0 : Dn ≠ 0 := norm_pos_iff.mp (by linarith)
  have hg : ‖f / Dn - (κ : ℂ)‖ < κ / 2 := by
    have e : f / Dn - (κ : ℂ) = ((f - (κ : ℂ)) + (κ : ℂ) * (1 - Dn)) / Dn := by field_simp; ring
    rw [e, norm_div, div_lt_iff₀ (by linarith)]
    calc ‖(f - (κ : ℂ)) + (κ : ℂ) * (1 - Dn)‖ ≤ ‖f - (κ : ℂ)‖ + ‖(κ : ℂ) * (1 - Dn)‖ := norm_add_le _ _
      _ < κ / 16 + κ * (1 / 4) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le, norm_sub_rev (1 : ℂ) Dn]
          exact add_lt_add hf (mul_lt_mul_of_pos_left hD1 hκ)
      _ ≤ κ / 2 * ‖Dn‖ := by nlinarith only [hDn_lo, hκ]
  refine ⟨hDn0, ?_, ?_⟩
  · have h1 := Complex.abs_re_le_norm (f / Dn - (κ : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := (abs_le.mp h1).1
    linarith
  · have h1 := norm_sub_norm_le (κ : ℂ) (κ - f / Dn : ℂ)
    rw [show (κ : ℂ) - (κ - f / Dn) = f / Dn by ring, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, norm_sub_rev] at h1
    linarith


/-- C11 (2), `cts:regI-vdC`, line 972. In the exact CFU chart the regulariser factor
`1 - (1-δ) ζ_D^refl(V(s; a))` of the reflected envelope `EeExt δ` equals `(s + i σ_δ(a)) / R(s)²` with a
zero-free holomorphic `R` on a fixed disc, `‖R‖ ≤ C`, and, for `Im s > -σ_δ`, the principal inverse square root
factorises as `(s + iσ_δ)^{-1/2} R(s)`. This concerns the regulariser alone (not the comb, the Hankel factor or
the Hermitian symmetry of the full amplitude). -/
theorem upperCfu_regulariser_root :
    ∃ r m δ₀ C : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < C ∧
      ∀ a δ : ℝ, |a| < r → 0 < δ → δ < δ₀ → etaDelta δ < m * r →
        let σ := sigmaDelta δ a
        0 < σ ∧ ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (ball (0 : ℂ) r) ∧
          ∀ s ∈ ball (0 : ℂ) r, ‖R s‖ ≤ C ∧ R s ≠ 0 ∧
            (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s (a : ℂ))) * R s ^ 2 = s + σ * I ∧
            (-σ < s.im →
              (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s (a : ℂ))) ^ (-(1 / 2 : ℂ)) =
                (s + σ * I) ^ (-(1 / 2 : ℂ)) * R s) := by
  obtain ⟨r0, m, δ0, C0, hr0, hm, hδ0, hC0, hq⟩ := upperCfu_regularizer_quotient
  obtain ⟨ρ, hρ, hchart⟩ := exists_chart_ball
  set κ : ℝ := 1 / virD0 * (π / (2 * √2)) with hκdef
  have hκ : 0 < κ := by rw [hκdef]; positivity [virD0_pos, Real.pi_pos]
  have hG := contDiffAt_slitSlope
  have hlo : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖slitSlope p - (κ : ℂ)‖ < κ / 16 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖slitSlope p - (κ : ℂ)‖) (0, 0) :=
      (hG.continuousAt.sub continuousAt_const).norm
    refine hc.eventually_lt continuousAt_const ?_
    change ‖slitSlope (0, 0) - (κ : ℂ)‖ < κ / 16
    have h0 : slitSlope (0, 0) = (κ : ℂ) := slitSlope_zero
    rw [h0, sub_self, norm_zero]; positivity
  have hV : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖virV p.1 p.2‖ < ρ := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖virV p.1 p.2‖) (0, 0) := contDiffAt_virV.continuousAt.norm
    refine hc.eventually_lt continuousAt_const ?_
    change ‖virV 0 0‖ < ρ
    rw [virV_zero_zero]; simpa using hρ
  have hdiff : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 slitSlope p :=
    (hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨R1, hR1, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hlo.and (hV.and hdiff))
  obtain ⟨r2, m2, _, hr2, hm2, _, hpre⟩ := sigmaDelta_virV_preimage
  refine ⟨min (min r0 R1) r2, min m m2, min (1 / 4) (min δ0 (1 / (8 * C0))), κ ^ (-(1 / 2 : ℝ)),
    lt_min (lt_min hr0 hR1) hr2, lt_min hm hm2,
    lt_min (by norm_num) (lt_min hδ0 (by positivity)), Real.rpow_pos_of_pos hκ _, ?_⟩
  intro a δ ha0 hδ hlt hη0 σ
  have hsub : ball (0 : ℂ) (min (min r0 R1) r2) ⊆ ball (0 : ℂ) (min r0 R1) :=
    ball_subset_ball (min_le_left _ _)
  have ha : |a| < min r0 R1 := ha0.trans_le (min_le_left _ _)
  have hη : etaDelta δ < m * min r0 R1 :=
    hη0.trans_le ((mul_le_mul (min_le_left _ _) (min_le_left _ _) (lt_min (lt_min hr0 hR1) hr2).le
      hm.le))
  have hr_le0 : min r0 R1 ≤ r0 := min_le_left _ _
  have hr_leR : min r0 R1 ≤ R1 := min_le_right _ _
  have hlt1 : δ < 1 / 4 := hlt.trans_le (min_le_left _ _)
  have hlt2 : δ < δ0 := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt3 : δ < 1 / (8 * C0) := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : C0 * δ ≤ 1 / 8 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * C0)).mp hlt3
    nlinarith only [this]
  obtain ⟨W, hWd, hW⟩ := hq a δ (ha.trans_le hr_le0) hδ hlt2
    (hη.trans_le (mul_le_mul_of_nonneg_left hr_le0 hm.le))
  have hmem : ∀ s ∈ ball (0 : ℂ) (min r0 R1), (s, (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R1 := by
    intro s hs
    change (s, (a : ℂ)) ∈ ball (0 : ℂ × ℂ) R1
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨(mem_ball_zero_iff.mp hs).trans_le hr_leR, ha.trans_le hr_leR⟩
  set f : ℂ → ℂ := fun s => slitSlope (s, (a : ℂ)) with hfdef
  have hy : ∀ s : ℂ, yVirC (virV s (a : ℂ)) = s * f s := fun s => (slitSlope_mul s a).symm
  have hf_diff : ∀ s ∈ ball (0 : ℂ) (min r0 R1), DifferentiableAt ℂ f s := by
    intro s hs
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact ((hball _ (hmem s hs)).2.2.differentiableAt (by norm_num)).comp s hi
  have hWball : ∀ s ∈ ball (0 : ℂ) (min r0 R1), s ∈ ball (0 : ℂ) r0 := fun s hs =>
    ball_subset_ball hr_le0 hs
  have hWdiff : ∀ s ∈ ball (0 : ℂ) (min r0 R1), DifferentiableAt ℂ W s := fun s hs =>
    hWd.differentiableAt (isOpen_ball.mem_nhds (hWball s hs))
  -- the data at each point
  have hdata : ∀ s ∈ ball (0 : ℂ) (min r0 R1),
      |(virV s (a : ℂ)).im| < 1 / 2 ∧ ‖Complex.sinh ((π : ℂ) * virV s (a : ℂ))‖ < 1 / 2 ∧
      ‖s * f s‖ < 1 / 16 ∧ ‖W s - 1‖ ≤ 1 / 8 := by
    intro s hs
    have h1 := hchart (virV s (a : ℂ)) (hball _ (hmem s hs)).2.1
    refine ⟨h1.1, h1.2.1, by rw [← hy]; exact h1.2.2, ?_⟩
    exact ((hW s (hWball s hs)).1).trans hCδ
  have hq_bd : ∀ s ∈ ball (0 : ℂ) (min r0 R1),
      W s * (1 - Complex.I * (s * f s)) ≠ 0 ∧
      κ / 2 < (f s / (W s * (1 - Complex.I * (s * f s)))).re ∧
      κ / 2 < ‖f s / (W s * (1 - Complex.I * (s * f s)))‖ := fun s hs =>
    regulariser_quotient_bounds hκ (by simpa [hfdef] using (hball _ (hmem s hs)).1)
      (hdata s hs).2.2.2 (hdata s hs).2.2.1
  let q : ℂ → ℂ := fun s => -2 * Complex.I * (f s / (W s * (1 - Complex.I * (s * f s))))
  have hq_im : ∀ s ∈ ball (0 : ℂ) (min r0 R1), (q s).im < 0 := by
    intro s hs
    have := (hq_bd s hs).2.1
    have e : (q s).im = -2 * (f s / (W s * (1 - Complex.I * (s * f s)))).re := by
      simp only [q, mul_assoc]
      simp [Complex.mul_im, Complex.mul_re]
    rw [e]; linarith [hκ]
  have hq_slit : ∀ s ∈ ball (0 : ℂ) (min r0 R1), q s ∈ Complex.slitPlane := fun s hs =>
    Complex.mem_slitPlane_iff.mpr (Or.inr (hq_im s hs).ne)
  have hq_ne : ∀ s ∈ ball (0 : ℂ) (min r0 R1), q s ≠ 0 := fun s hs =>
    Complex.slitPlane_ne_zero (hq_slit s hs)
  have hq_norm : ∀ s ∈ ball (0 : ℂ) (min r0 R1), κ < ‖q s‖ := by
    intro s hs
    have := (hq_bd s hs).2.2
    have h2 : ‖(-2 * Complex.I : ℂ)‖ = 2 := by simp
    change κ < ‖(-2 * Complex.I) * (f s / (W s * (1 - Complex.I * (s * f s))))‖
    rw [norm_mul, h2]
    linarith
  have hq_diff : ∀ s ∈ ball (0 : ℂ) (min r0 R1), DifferentiableAt ℂ q s := by
    intro s hs
    have hfs := hf_diff s hs
    have hdn : DifferentiableAt ℂ (fun t => W t * (1 - Complex.I * (t * f t))) s :=
      (hWdiff s hs).mul ((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (differentiableAt_id.mul hfs)))
    exact (differentiableAt_const _).mul (hfs.div hdn (hq_bd s hs).1)
  let R : ℂ → ℂ := fun s => (q s) ^ (-(1 / 2 : ℂ))
  have hR_diff : ∀ s ∈ ball (0 : ℂ) (min r0 R1), DifferentiableAt ℂ R s := fun s hs =>
    (hq_diff s hs).cpow (differentiableAt_const _) (hq_slit s hs)
  have hR_sq : ∀ s ∈ ball (0 : ℂ) (min r0 R1), R s ^ 2 = (q s)⁻¹ := by
    intro s hs
    have h := Complex.cpow_nat_mul (q s) 2 (-(1 / 2 : ℂ))
    rw [show ((2 : ℕ) : ℂ) * (-(1 / 2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one] at h
    exact h.symm
  -- z1 = q (s + σ i)
  have hz1a : ∀ s ∈ ball (0 : ℂ) (min r0 R1),
      1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s (a : ℂ)) =
        ((δ : ℂ) - Complex.I * (2 - δ) * (s * f s)) / (1 - Complex.I * (s * f s)) := by
    intro s hs
    have h := hdata s hs
    have := regulariser_chart (δ := δ) h.1 h.2.1 (by rw [hy]; linarith [h.2.2.1])
    rw [this, hy]
  have hz1 : ∀ s ∈ ball (0 : ℂ) (min r0 R1),
      1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s (a : ℂ)) = q s * (s + σ * I) := by
    have h2c : (2 - (δ : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
      norm_num at this
      linarith
    have hβ : (2 - (δ : ℂ)) * ((δ / (2 - δ) : ℝ) : ℂ) = δ := by
      push_cast; field_simp [h2c]
    have hc2 : (2 - (δ : ℂ)) * ((2 / (2 - δ) : ℝ) : ℂ) = 2 := by
      push_cast; field_simp [h2c]
    have hne0 : ∀ s ∈ ball (0 : ℂ) (min r0 R1), s ≠ 0 →
        ((δ : ℂ) - Complex.I * (2 - δ) * (s * f s)) / (1 - Complex.I * (s * f s)) = q s * (s + σ * I) := by
      intro s hs hs0
      have hA := (hW s (hWball s hs)).2.2
      rw [hy s] at hA
      have hk : W s * ((δ : ℂ) - Complex.I * (2 - δ) * (s * f s)) =
          -2 * Complex.I * f s * (s + σ * I) := by
        apply mul_left_cancel₀ hs0
        linear_combination (Complex.I * (2 - δ)) * hA - (s * W s) * hβ - (Complex.I * (s * f s) * (s + σ * I)) * hc2 + ((2 - (δ : ℂ)) * s * ((δ / (2 - δ) : ℝ) : ℂ) * W s) * Complex.I_sq
      have hDn := (hq_bd s hs).1
      have hW0 : W s ≠ 0 := left_ne_zero_of_mul hDn
      rw [show q s * (s + σ * I) = (-2 * Complex.I * f s * (s + σ * I)) /
        (W s * (1 - Complex.I * (s * f s))) by simp only [q]; ring, ← hk, mul_div_mul_left _ _ hW0]
    have hne : ∀ s ∈ ball (0 : ℂ) (min r0 R1),
        ((δ : ℂ) - Complex.I * (2 - δ) * (s * f s)) / (1 - Complex.I * (s * f s)) = q s * (s + σ * I) := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (min r0 R1) := mem_ball_self (lt_min hr0 hR1)
        have hZ : ContinuousAt (fun t : ℂ => ((δ : ℂ) - Complex.I * (2 - δ) * (t * f t)) /
            (1 - Complex.I * (t * f t))) 0 := by
          have hf0 := hf_diff 0 h0
          have hden : DifferentiableAt ℂ (fun t : ℂ => 1 - Complex.I * (t * f t)) 0 :=
            (differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.mul hf0))
          have hnum : DifferentiableAt ℂ (fun t : ℂ => (δ : ℂ) - Complex.I * (2 - δ) * (t * f t)) 0 :=
            (differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.mul hf0))
          exact (hnum.div hden (by simp)).continuousAt
        have hQ : ContinuousAt (fun t : ℂ => q t * (t + σ * I)) 0 :=
          ((hq_diff 0 h0).mul (differentiableAt_id.add (differentiableAt_const _))).continuousAt
        have hev : (fun t : ℂ => ((δ : ℂ) - Complex.I * (2 - δ) * (t * f t)) /
            (1 - Complex.I * (t * f t))) =ᶠ[𝓝[≠] (0 : ℂ)] (fun t : ℂ => q t * (t + σ * I)) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min hr0 hR1)),
            self_mem_nhdsWithin] with t ht ht0
          exact hne0 t ht ht0
        exact tendsto_nhds_unique_of_eventuallyEq (hZ.tendsto.mono_left nhdsWithin_le_nhds)
          (hQ.tendsto.mono_left nhdsWithin_le_nhds) hev
      · exact hne0 s hs hs0
    intro s hs
    rw [hz1a s hs, hne s hs]
  have hσ : 0 < σ := by
    have hlt1' : 0 < etaDelta δ := (etaDelta_mem hδ hlt1).1
    exact (hpre a δ (ha0.trans_le ((min_le_right _ _))) hlt1'
      (hη0.trans_le (mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (lt_min (lt_min hr0 hR1) hr2).le hm2.le))).1
  refine ⟨hσ, R, fun s hs => (hR_diff s (hsub hs)).differentiableWithinAt, fun s hs0 => ?_⟩
  have hs := hsub hs0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.norm_cpow_of_ne_zero (hq_ne s hs)]
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
    have him : (-(1 / 2 : ℂ)).im = 0 := by norm_num
    rw [hre, him, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_rpow_of_nonpos hκ (hq_norm s hs).le (by norm_num)
  · exact fun h => hq_ne s hs ((Complex.cpow_eq_zero_iff _ _).mp h).1
  · rw [hz1 s hs, mul_right_comm, hR_sq s hs, mul_inv_cancel₀ (hq_ne s hs), one_mul]
  · intro hsσ
    have hp_im : 0 < (s + σ * I).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero]
      linarith
    have harg1 : (q s).arg < 0 := Complex.arg_neg_iff.mpr (hq_im s hs)
    have harg2 : 0 ≤ (s + σ * I).arg := Complex.arg_nonneg_iff.mpr hp_im.le
    rw [hz1 s hs, Complex.mul_cpow ⟨by linarith [Complex.neg_pi_lt_arg (q s)],
      by linarith [Complex.arg_le_pi (s + σ * I)]⟩, mul_comm]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.zetaD_edge_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zetaD_edge_chart

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.regulariser_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regulariser_chart

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_regulariser_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_regulariser_root

end FormalResearch.ModularBootstrap.FiveTerm
