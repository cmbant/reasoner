module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Circ2

/-!
# FIVE-U package E8, part 23: the angular integrals of `‖W - f_*‖/e` on the good circle

For `u = R e^{iθ}`, `θ ∈ [0, 2π]`: `W - f_* = f_* [(T - 1) + (d/(u - a_1)) T]` (`W = airyWindowProd 1 (a_1 - d) us es`),
so `G(θ) = ‖W - f_*‖/e ≤ 54 N^{-1} (e^{S_max} S_b(θ) + 6 N^{-2/3} |d| e^{S_max})` (`G_le`), and
`circle_main`: `∫_0^π G, ∫_π^{2π} G ≤ K N^{-4/3} log (2N)/R`, `K` depending only on `K_d, K_e, K_l` (for `|d| ≤ N^{-1/3}`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

namespace CircHyp

variable {N : ℕ} {R : ℝ} {us es : ℕ → ℝ} {Kd Ke Kl lam : ℝ}

/-- `R ≤ 6 N^{2/3}`. -/
lemma R_upper (h : CircHyp N R us es Kd Ke Kl lam) : R ≤ 6 * (N : ℝ) ^ (2 / 3 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by have := h.hN; omega : 0 < N)
  have hb := (airyZero_abs_bounds (n := N + 1) (by have := h.hN; omega)).2
  have h1 : ((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by have := h.hN; omega : 1 ≤ N)
    push_cast; linarith
  rw [Real.mul_rpow (by norm_num) hN0.le] at h1
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h3 : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN0.le _
  have h4 : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have := h.h2
  rw [abs_of_neg (airyZero_neg (N + 1))] at this
  rw [show (2.85 : ℝ) = 57 / 20 by norm_num] at hb
  nlinarith only [hb, h1, h2, h3, h4, this, mul_le_mul_of_nonneg_right h2 h3]

/-- `‖u - a_1‖ ≥ N^{2/3}/6`. -/
lemma x1_lower (h : CircHyp N R us es Kd Ke Kl lam) (θ : ℝ) :
    (N : ℝ) ^ (2 / 3 : ℝ) / 6 ≤ ‖circleMap 0 R θ - (airyZero 1 : ℂ)‖ := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := h.Ac_ge (le_refl 1) (by omega)
  have h2 := h.Ac_le_dist 1 θ
  have habs : |((1 : ℕ) : ℝ) - N| = N - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
  rw [habs] at h1
  have e := rpow_third_two hN0
  have : (N : ℝ) ^ (-(1 / 3) : ℝ) * (1 + (N - 1)) / 6 = (N : ℝ) ^ (2 / 3 : ℝ) / 6 := by
    rw [← e]; ring
  linarith

lemma Sb_nonneg (h : CircHyp N R us es Kd Ke Kl lam) (θ : ℝ) : 0 ≤ Sb N R Kd Ke lam θ := by
  unfold Sb
  have := h.Sb_ge_tail
  have : 0 ≤ ∑ m ∈ Finset.range (2 * N - 1), (tcon R Kd lam (1 + 1 + m) + tvar N R Kd Ke lam (1 + 1 + m) θ) :=
    Finset.sum_nonneg fun m _ => add_nonneg (h.tcon_nonneg _) (h.tvar_nonneg _ _)
  linarith

lemma Sb_continuous (h : CircHyp N R us es Kd Ke Kl lam) : Continuous fun θ : ℝ => Sb N R Kd Ke lam θ := by
  unfold Sb
  refine Continuous.add (continuous_finsetSum _ fun m hm => ?_) continuous_const
  rw [Finset.mem_range] at hm
  exact continuous_const.add (h.tvar_cont (by omega) (by omega))

/-- The angular integrand. -/
noncomputable def Gfun (us es : ℕ → ℝ) (R d : ℝ) (θ : ℝ) : ℝ :=
  ‖airyWindowProd 1 (airyZero 1 - d) us es (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)

/-- **Pointwise bound** for `G`. -/
lemma G_le (h : CircHyp N R us es Kd Ke Kl lam) (d : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * π) :
    Gfun us es R d θ ≤ 54 * (((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3)⁻¹ *
      (Real.exp (Smax Kd Ke Kl) * Sb N R Kd Ke lam θ +
        6 * (((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ * |d| * Real.exp (Smax Kd Ke Kl)) := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha, h3, h2', -, -⟩ := cube_facts hN1
  set a := (N : ℝ) ^ (1 / 3 : ℝ) with hadef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hR := h.R_pos
  set u := circleMap 0 R θ with hu
  have hun : ‖u‖ = R := by rw [hu, norm_circleMap_zero, abs_of_pos hR]
  have hne : ∀ n : ℕ, 1 ≤ n → u ≠ (airyZero n : ℂ) := fun n hn => h.ne_zero_k hn θ
  set T := airyProdTail 1 us es u with hT
  set x : ℂ := u - (airyZero 1 : ℂ) with hx
  have hx0 : x ≠ 0 := sub_ne_zero.mpr (hne 1 le_rfl)
  have hX := h.x1_lower θ
  rw [← hu] at hX
  rw [← hx] at hX
  have hXpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hidentity : airyWindowProd 1 (airyZero 1 - d) us es u - fAiry u = fAiry u * ((T - 1) + (d : ℂ) / x * T) := by
    rw [airyWindowProd_eq_of_ne 1 (airyZero 1 - d) us es hne]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    unfold fAiry
    have hx' : (u - (airyZero 1 : ℂ)) ≠ 0 := hx0
    have hx'' : ((airyZero 1 : ℂ) - u) ≠ 0 := by
      intro hc; apply hx0; rw [hx]; linear_combination -hc
    rw [← hT]
    push_cast
    field_simp
    ring
  have hTb := h.tail_sub_one_le hθ0 hθ1
  rw [← hT] at hTb
  have hSb0 := h.Sb_nonneg θ
  have hSbmax := h.Sb_le θ
  set E := Real.exp (Smax Kd Ke Kl) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (h.Smax_nonneg)
  have hTn : ‖T‖ ≤ E := by
    have : ‖T‖ ≤ 1 + ‖T - 1‖ := by
      have := norm_add_le (T - 1) 1
      simp only [sub_add_cancel, norm_one] at this
      linarith
    have h1 : Real.exp (Sb N R Kd Ke lam θ) ≤ E := Real.exp_le_exp.mpr hSbmax
    linarith
  have hP : ‖T - 1‖ ≤ E * Sb N R Kd Ke lam θ := by
    refine hTb.trans ?_
    have h1 : Real.exp (Sb N R Kd Ke lam θ) - 1 ≤ Sb N R Kd Ke lam θ * Real.exp (Sb N R Kd Ke lam θ) := by
      have hn := Real.add_one_le_exp (-Sb N R Kd Ke lam θ)
      have hm : Real.exp (Sb N R Kd Ke lam θ) * Real.exp (-Sb N R Kd Ke lam θ) = 1 := by
        rw [← Real.exp_add]; simp
      have hp := Real.exp_pos (Sb N R Kd Ke lam θ)
      nlinarith only [hn, hm, hp]
    have h2 : Real.exp (Sb N R Kd Ke lam θ) ≤ E := Real.exp_le_exp.mpr hSbmax
    nlinarith only [h1, h2, hSb0, mul_le_mul_of_nonneg_left h2 hSb0]
  -- the norm of `f_*`
  have he := airyEnv_pos u
  have hAi := airyAiC_norm_sq_le u
  rw [hun] at hAi
  have hAi' : (1 + R) ^ (-(1 / 2) : ℝ) ≤ a⁻¹ := by
    have h1 : (a ^ 2) ≤ 1 + R := by
      have := radius_lower (by have := h.hN; omega : 2 ≤ N) h.h1
      rw [← h2']
      linarith
    have h2 : (1 + R) ^ (-(1 / 2) : ℝ) ≤ (a ^ 2) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    refine h2.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num [Real.rpow_neg_one]
  have hfn : ‖fAiry u‖ ≤ 9 * a⁻¹ * airyEnv u / ‖x‖ := by
    unfold fAiry
    rw [norm_div, norm_pow]
    have : ‖(airyZero 1 : ℂ) - u‖ = ‖x‖ := by rw [hx, norm_sub_rev]
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    calc ‖airyAiC u‖ ^ 2 ≤ 9 * (1 + R) ^ (-(1 / 2) : ℝ) * airyEnv u := hAi
      _ ≤ 9 * a⁻¹ * airyEnv u := by gcongr
  have hinvX : 1 / ‖x‖ ≤ 6 * (a ^ 2)⁻¹ := by
    have hX' : a ^ 2 / 6 ≤ ‖x‖ := by rw [← h2']; exact hX
    have := one_div_le_one_div_of_le (by positivity : 0 < a ^ 2 / 6) hX'
    refine this.trans (le_of_eq ?_)
    field_simp
  -- assemble
  unfold Gfun
  rw [← hu, hidentity, norm_mul]
  have hinner : ‖(T - 1) + (d : ℂ) / x * T‖ ≤ E * Sb N R Kd Ke lam θ + |d| * E * (1 / ‖x‖) := by
    refine (norm_add_le _ _).trans (add_le_add hP ?_)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc |d| / ‖x‖ * ‖T‖ ≤ |d| / ‖x‖ * E := mul_le_mul_of_nonneg_left hTn (by positivity)
      _ = |d| * E * (1 / ‖x‖) := by ring
  have h0 : 0 ≤ ‖(T - 1) + (d : ℂ) / x * T‖ := norm_nonneg _
  rw [div_le_iff₀ he]
  have step1 : ‖fAiry u‖ * ‖(T - 1) + (d : ℂ) / x * T‖ ≤
      9 * a⁻¹ * airyEnv u / ‖x‖ * (E * Sb N R Kd Ke lam θ + |d| * E * (1 / ‖x‖)) :=
    mul_le_mul hfn hinner h0 (by positivity)
  refine step1.trans ?_
  have hd0 : 0 ≤ |d| * E := by positivity
  have hq : 0 ≤ E * Sb N R Kd Ke lam θ + |d| * E * (1 / ‖x‖) := by positivity
  have s2 : E * Sb N R Kd Ke lam θ + |d| * E * (1 / ‖x‖) ≤
      E * Sb N R Kd Ke lam θ + |d| * E * (6 * (a ^ 2)⁻¹) := by
    gcongr
  have s3 : 9 * a⁻¹ * airyEnv u / ‖x‖ = 9 * a⁻¹ * airyEnv u * (1 / ‖x‖) := by ring
  have s4 : 1 / ‖x‖ * (E * Sb N R Kd Ke lam θ + |d| * E * (6 * (a ^ 2)⁻¹)) ≥ 0 := by positivity
  calc 9 * a⁻¹ * airyEnv u / ‖x‖ * (E * Sb N R Kd Ke lam θ + |d| * E * (1 / ‖x‖))
      ≤ 9 * a⁻¹ * airyEnv u * (6 * (a ^ 2)⁻¹) * (E * Sb N R Kd Ke lam θ + |d| * E * (6 * (a ^ 2)⁻¹)) := by
        rw [s3]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hinvX (by positivity)) s2 hq (by positivity)
    _ = 54 * (a ^ 3)⁻¹ * (E * Sb N R Kd Ke lam θ + 6 * (a ^ 2)⁻¹ * |d| * E) * airyEnv u := by
        field_simp
        ring

/-- The majorant `B` of `G`. -/
noncomputable def Bfun (N : ℕ) (R Kd Ke Kl lam d : ℝ) (θ : ℝ) : ℝ :=
  54 * (((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3)⁻¹ *
      (Real.exp (Smax Kd Ke Kl) * Sb N R Kd Ke lam θ +
        6 * (((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ * |d| * Real.exp (Smax Kd Ke Kl))

lemma Bfun_continuous (h : CircHyp N R us es Kd Ke Kl lam) (d : ℝ) :
    Continuous (Bfun N R Kd Ke Kl lam d) := by
  unfold Bfun
  have := h.Sb_continuous
  fun_prop

lemma Gfun_measurable (h : CircHyp N R us es Kd Ke Kl lam) (d : ℝ) : Measurable (Gfun us es R d) := by
  have hW : Differentiable ℂ (airyWindowProd 1 (airyZero 1 - d) us es) :=
    airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) us es h.hH
  have hcm : Continuous (circleMap (0 : ℂ) R) := continuous_circleMap 0 R
  have h1 : Continuous fun θ : ℝ => airyWindowProd 1 (airyZero 1 - d) us es (circleMap 0 R θ) - fAiry (circleMap 0 R θ) :=
    (hW.continuous.comp hcm).sub (fAiry_differentiable.continuous.comp hcm)
  have h2 : Measurable fun θ : ℝ => airyEnv (circleMap 0 R θ) := by
    have : Measurable airyEnv := by unfold airyEnv; fun_prop
    exact this.comp hcm.measurable
  unfold Gfun
  exact h1.norm.measurable.div h2

lemma Gfun_nonneg (us es : ℕ → ℝ) (R d θ : ℝ) : 0 ≤ Gfun us es R d θ :=
  div_nonneg (norm_nonneg _) (airyEnv_pos _).le

lemma G_integrable (h : CircHyp N R us es Kd Ke Kl lam) (d : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * π) : IntervalIntegrable (Gfun us es R d) volume a b := by
  refine IntervalIntegrable.mono_fun ((h.Bfun_continuous d).intervalIntegrable a b)
    (h.Gfun_measurable d).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun θ hθ => ?_
  rw [Set.uIoc_of_le hab] at hθ
  have h1 := h.G_le d (θ := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
  calc ‖Gfun us es R d θ‖ = Gfun us es R d θ := Real.norm_of_nonneg (Gfun_nonneg _ _ _ _ _)
    _ ≤ Bfun N R Kd Ke Kl lam d θ := h1
    _ ≤ ‖Bfun N R Kd Ke Kl lam d θ‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _

/-- The integral of `G` over a subinterval of `[0, 2π]` of length `≤ π`. -/
lemma G_integral_le (h : CircHyp N R us es Kd Ke Kl lam) {d : ℝ} (hd : |d| ≤ (N : ℝ) ^ (-(1 / 3) : ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * π) (hba : b - a ≤ π) :
    ∫ θ in a..b, Gfun us es R d θ ≤
      54 * Real.exp (Smax Kd Ke Kl) *
        ((π * (120 * Kd * Kl + 12 * (Kd + (Kd ^ 2 + Ke)) * Kl) + 42 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * Kl) + 6 * π) *
        ((N : ℝ)⁻¹ ^ 2 * (1 + Real.log (2 * N))) := by
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha3, h3, h2', hq, -⟩ := cube_facts hN1
  set a' := (N : ℝ) ^ (1 / 3 : ℝ) with hadef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set E := Real.exp (Smax Kd Ke Kl) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hL1 : 1 ≤ 1 + Real.log (2 * N) := by
    have := Real.log_nonneg (x := 2 * N) (by linarith)
    linarith
  have hmono : ∫ θ in a..b, Gfun us es R d θ ≤ ∫ θ in a..b, Bfun N R Kd Ke Kl lam d θ :=
    intervalIntegral.integral_mono_on hab (h.G_integrable d ha hab hb) ((h.Bfun_continuous d).intervalIntegrable a b)
      fun θ hθ => h.G_le d (θ := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
  refine hmono.trans ?_
  have hSbint := h.Sb_integral hab hba
  have hSbc : IntervalIntegrable (fun θ => Sb N R Kd Ke lam θ) volume a b := (h.Sb_continuous).intervalIntegrable a b
  have e : ∫ θ in a..b, Bfun N R Kd Ke Kl lam d θ =
      54 * (a' ^ 3)⁻¹ * (E * (∫ θ in a..b, Sb N R Kd Ke lam θ) + (b - a) * (6 * (a' ^ 2)⁻¹ * |d| * E)) := by
    unfold Bfun
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hSbc.const_mul E)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 6 * (a' ^ 2)⁻¹ * |d| * E) volume a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [e]
  set Kj := π * (120 * Kd * Kl + 12 * (Kd + (Kd ^ 2 + Ke)) * Kl) + 42 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * Kl with hKj
  have hKj0 : 0 ≤ Kj := by have := h.hKd; have := h.hKe; have := h.hKl; positivity
  have hdN : |d| ≤ a'⁻¹ := by rw [← hq]; exact hd
  have hinvN : (N : ℝ)⁻¹ = (a' ^ 3)⁻¹ := by rw [h3]
  have hd2 : (a' ^ 2)⁻¹ * |d| ≤ (N : ℝ)⁻¹ := by
    calc (a' ^ 2)⁻¹ * |d| ≤ (a' ^ 2)⁻¹ * a'⁻¹ := mul_le_mul_of_nonneg_left hdN (by positivity)
      _ = (N : ℝ)⁻¹ := by rw [hinvN]; field_simp
  have hbpos : 0 ≤ b - a := by linarith
  have t1 : (b - a) * (6 * (a' ^ 2)⁻¹ * |d| * E) ≤ π * (6 * (N : ℝ)⁻¹ * E) := by
    calc (b - a) * (6 * (a' ^ 2)⁻¹ * |d| * E) = (b - a) * (6 * ((a' ^ 2)⁻¹ * |d|) * E) := by ring
      _ ≤ π * (6 * (N : ℝ)⁻¹ * E) := mul_le_mul hba (by gcongr) (by positivity) Real.pi_pos.le
  have t2 : E * (∫ θ in a..b, Sb N R Kd Ke lam θ) ≤ E * (Kj * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N)))) :=
    mul_le_mul_of_nonneg_left hSbint hE0.le
  have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have t3 : π * (6 * (N : ℝ)⁻¹ * E) ≤ 6 * π * E * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by
    have : (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ * (1 + Real.log (2 * N)) := by nlinarith only [hL1, hNi]
    have h6 : 0 ≤ 6 * π * E := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this h6]
  have hfin : E * (∫ θ in a..b, Sb N R Kd Ke lam θ) + (b - a) * (6 * (a' ^ 2)⁻¹ * |d| * E) ≤
      E * (Kj + 6 * π) * ((N : ℝ)⁻¹ * (1 + Real.log (2 * N))) := by
    nlinarith only [t1, t2, t3]
  rw [hinvN] at hfin ⊢
  calc 54 * (a' ^ 3)⁻¹ * (E * (∫ θ in a..b, Sb N R Kd Ke lam θ) + (b - a) * (6 * (a' ^ 2)⁻¹ * |d| * E))
      ≤ 54 * (a' ^ 3)⁻¹ * (E * (Kj + 6 * π) * ((a' ^ 3)⁻¹ * (1 + Real.log (2 * N)))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end CircHyp

open CircHyp in
/-- **The circle estimate of `E8 (iv)`**: `∫_0^π G` and `∫_π^{2π} G` are `≤ K N^{-4/3} log (2N)/R`, with `K` depending only
on `K_d, K_e, K_l`, for `|d| ≤ N^{-1/3}`; `G` is interval integrable on both halves. -/
theorem circle_main (Kd Ke Kl : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {N : ℕ} {R : ℝ} {us es : ℕ → ℝ} {lam : ℝ},
    CircHyp N R us es Kd Ke Kl lam → ∀ d : ℝ, |d| ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) →
      IntervalIntegrable (Gfun us es R d) volume 0 π ∧ IntervalIntegrable (Gfun us es R d) volume π (2 * π) ∧
      (∫ θ in (0 : ℝ)..π, Gfun us es R d θ) ≤ K * ((N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) / R) ∧
      (∫ θ in π..(2 * π), Gfun us es R d θ) ≤ K * ((N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) / R) := by
  set Kj := π * (120 * Kd * Kl + 12 * (Kd + (Kd ^ 2 + Ke)) * Kl) + 42 * π ^ 2 / 5 * (Kd ^ 2 + Ke) * Kl with hKj
  refine ⟨648 * Real.exp (Smax Kd Ke Kl) * (|Kj| + 6 * π), by positivity, fun {N R us es lam} h d hd => ?_⟩
  have hpi := Real.pi_pos
  have hN1 : 1 ≤ N := by have := h.hN; omega
  obtain ⟨ha3, h3, h2', hq, -⟩ := cube_facts hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN10 : (10 : ℝ) ≤ N := by exact_mod_cast h.hN
  have hR := h.R_pos
  have hlog1 : 1 ≤ Real.log (2 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, hN10]
  have hE0 : 0 < Real.exp (Smax Kd Ke Kl) := Real.exp_pos _
  -- conversion of the common bound
  have hconv : 54 * Real.exp (Smax Kd Ke Kl) * (Kj + 6 * π) * ((N : ℝ)⁻¹ ^ 2 * (1 + Real.log (2 * N))) ≤
      648 * Real.exp (Smax Kd Ke Kl) * (|Kj| + 6 * π) * ((N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) / R) := by
    have e1 : (N : ℝ)⁻¹ ^ 2 = (N : ℝ) ^ (-(4 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hN0, show (-(4 / 3) : ℝ) + -(2 / 3) = -2 by norm_num, Real.rpow_neg hN0.le]
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    have e2 : (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ 6 / R := by
      rw [Real.rpow_neg hN0.le, ← one_div, div_le_div_iff₀ (by positivity) hR]
      linarith [h.R_upper]
    have hp : 0 ≤ (N : ℝ) ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hN0.le _
    have hL2 : 1 + Real.log (2 * N) ≤ 2 * Real.log (2 * N) := by linarith
    have hKj' : Kj + 6 * π ≤ |Kj| + 6 * π := by linarith [le_abs_self Kj]
    have hlg0 : 0 ≤ Real.log (2 * N) := by linarith
    have hA : (N : ℝ)⁻¹ ^ 2 * (1 + Real.log (2 * N)) ≤
        (N : ℝ) ^ (-(4 / 3) : ℝ) * (6 / R) * (2 * Real.log (2 * N)) := by
      rw [e1]
      gcongr
    have hB : 0 ≤ 54 * Real.exp (Smax Kd Ke Kl) * (Kj + 6 * π) := by
      have : 0 ≤ Kj := by have := h.hKd; have := h.hKe; have := h.hKl; positivity
      positivity
    calc 54 * Real.exp (Smax Kd Ke Kl) * (Kj + 6 * π) * ((N : ℝ)⁻¹ ^ 2 * (1 + Real.log (2 * N)))
        ≤ 54 * Real.exp (Smax Kd Ke Kl) * (Kj + 6 * π) *
            ((N : ℝ) ^ (-(4 / 3) : ℝ) * (6 / R) * (2 * Real.log (2 * N))) := mul_le_mul_of_nonneg_left hA hB
      _ ≤ 54 * Real.exp (Smax Kd Ke Kl) * (|Kj| + 6 * π) *
            ((N : ℝ) ^ (-(4 / 3) : ℝ) * (6 / R) * (2 * Real.log (2 * N))) := by
          gcongr
      _ = _ := by field_simp; ring
  have i1 := h.G_integral_le hd (a := 0) (b := π) le_rfl hpi.le (by linarith) (by linarith)
  have i2 := h.G_integral_le hd (a := π) (b := 2 * π) hpi.le (by linarith) le_rfl (by linarith)
  refine ⟨h.G_integrable d le_rfl hpi.le (by linarith), h.G_integrable d hpi.le (by linarith) le_rfl, ?_, ?_⟩
  · exact i1.trans hconv
  · exact i2.trans hconv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.circle_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circle_main

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
