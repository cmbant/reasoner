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

end CircHyp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
