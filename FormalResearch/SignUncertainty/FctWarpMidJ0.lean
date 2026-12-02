/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinJ0

/-!
# Middle band: `ℓ`-uniform decomposition of the Jacobian `J₀` (`fct:warp-mid`)

`mid_J0_decomp`: for every `0 ≤ ℓ ≤ 13/5` (the whole middle band, `ℓ = c^{1/2} L ≤ 2.54`, not only the Airy window
`ℓ ≤ S_w c^{-1/6}`) the chart Jacobian `J₀(ℓ, Y(u)) = J(q₀(ℓ), Y(u))` equals `1 + κ u² + R(u)` with `R ∈ 𝒮⁴(C c^{-4/3})`
and `C` independent of `ℓ`: the Hadamard decomposition `J_rs(p, w) - 1 = ∂_w J_rs(p, 0) w + w² Q_rs(p, w)` has a
quadratic remainder bounded uniformly on the chart box, and the linear part `∂_w J_rs(p, 0) w(u)` is a multiple of `u²`
(absorbed by the quadratic model of the middle band).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

/-- Lipschitz bound of `p ↦ ∂_w J(p, 0)` at the origin (`∂_w J((0,0), 0) = 0`): `|∂_w J(p, 0)| ≤ B ‖p‖`. -/
lemma rs_deriv_lip {J : (ℝ × ℝ) × ℝ → ℝ} {B : ℝ} (hJ : JC 15 (fctOmegaRs ×ˢ Yint) J B)
    (h0 : deriv (fun w : ℝ => J ((0, 0), w)) 0 = 0) {p : ℝ × ℝ} (hp : p ∈ fctOmegaRs) :
    |deriv (fun w : ℝ => J (p, w)) 0| ≤ B * ‖p‖ := by
  have hO : IsOpen (fctOmegaRs ×ˢ Yint) := isOpen_fctOmegaRs.prod isOpen_Ioo
  have hd14 : JC 14 (fctOmegaRs ×ˢ Yint) (fun q => fderiv ℝ J q (0, 1)) B := JC.deriv_snd hO hJ
  have hderiv_eq : ∀ q : ℝ × ℝ, q ∈ fctOmegaRs →
      deriv (fun w : ℝ => J (q, w)) 0 = fderiv ℝ J (q, 0) (0, 1) := by
    intro q hq
    have hmem : (q, (0 : ℝ)) ∈ fctOmegaRs ×ˢ Yint := ⟨hq, zero_mem_Yint⟩
    have hf1 := ((hJ.1.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
    exact (hf1.comp_hasDerivAt (0 : ℝ) (by simpa using (hasDerivAt_const (0 : ℝ) q).prodMk (hasDerivAt_id (0 : ℝ)))).deriv
  have hp00 : ((0 : ℝ), (0 : ℝ)) ∈ fctOmegaRs := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hconv : Convex ℝ (fctOmegaRs ×ˢ Yint) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).prod (convex_Ioo _ _)
  have hdiff : DifferentiableOn ℝ (fun q => fderiv ℝ J q (0, 1)) (fctOmegaRs ×ˢ Yint) :=
    (hd14.1.differentiableOn (by norm_num))
  have hbound : ∀ x ∈ fctOmegaRs ×ˢ Yint,
      ‖fderivWithin ℝ (fun q => fderiv ℝ J q (0, 1)) (fctOmegaRs ×ˢ Yint) x‖ ≤ B := by
    intro x hx
    have := hd14.2 1 (by norm_num) x hx
    rwa [norm_iteratedFDerivWithin_one _ (hO.uniqueDiffOn _ hx)] at this
  have hmv := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound
    (show (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ fctOmegaRs ×ˢ Yint from ⟨hp00, zero_mem_Yint⟩)
    (show (p, (0 : ℝ)) ∈ fctOmegaRs ×ˢ Yint from ⟨hp, zero_mem_Yint⟩)
  rw [← hderiv_eq p hp, ← hderiv_eq (0, 0) hp00, h0, sub_zero, Real.norm_eq_abs] at hmv
  have hn : ‖(p, (0 : ℝ)) - (((0 : ℝ), (0 : ℝ)), (0 : ℝ))‖ = ‖p‖ := by
    simp [Prod.norm_def]
  rwa [hn] at hmv

/-- Kind-indexed **`ℓ`-uniform decomposition of `J₀`**: see the module docstring. -/
theorem mid_J0_decompK (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {ε c α ell : ℝ},
      kindEps kind ε → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ ell → ell ≤ 13 / 5 →
      ∃ κ : ℝ, |κ| ≤ C * c ^ (-(7 / 6 : ℝ)) ∧ FctSymClsOn (Icc 0 (fctUc c)) 8 4 (C * c ^ (-(4 / 3 : ℝ)))
        (fun u => ((Jfun (concreteBoxSK kind K4 ε c).V fctH ((c ^ (-(1 / 4 : ℝ))) ^ 2)
          ((ell, 0, α), fctInnerY c u) - 1 - κ * u ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨r_star, B_Jrs, δH, hr_pos, _, hδH_pos, _, _, hr_cR, hB_Jrs0, hSrs_all⟩ :=
    r_rs_chart_exist (pbM_nonnegK kind) (by norm_num : (0 : ℝ) ≤ 2) (pbC0_nonnegK kind)
  have hr2_pos : 0 < r_star ^ 2 := sq_pos_of_pos hr_pos
  let Y_Q : Set ℝ := Ioo (-(1 / 10 : ℝ)) 1
  let bw_Q : ℝ := 2 ^ 13 * 1 * ((Nat.factorial 13 : ℝ) * 1)
  let C_comp_Q : ℝ := (Nat.factorial 13 : ℝ) * (max 1 (max 1 bw_Q)) ^ 13
  let B_Q1 : ℝ := 2 ^ 13 * 2 * C_comp_Q * B_Jrs
  let B_Q : ℝ := (Nat.factorial 8 : ℝ) * B_Q1
  let B_D1 : ℝ := (Nat.factorial 8 : ℝ) * (C_comp_Q * B_Jrs)
  let C_Q_sym : ℝ := 100 ^ 8 * ((Nat.factorial 8 : ℝ) * B_Q)
  let C_D1_sym : ℝ := 100 ^ 8 * ((Nat.factorial 8 : ℝ) * B_D1)
  let C_w : ℝ := 2 / r_star ^ 2
  let C_tot : ℝ := 2 ^ 8 * (2 ^ 8 * C_w * C_w) * C_Q_sym
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (160000 : ℝ) ≤ c ∧ (30 * pbC0K kind + 1) ^ 2 ≤ c ∧
      (161 / r_star ^ 2) ^ 2 ≤ c ∧ 2 / r_star ^ 2 ≤ c ∧
      c ^ (-(1 / 2 : ℝ)) < δH / 6 ∧
      (13 / 5 / r_star ^ 2) * c ^ (-(1 / 2 : ℝ)) < 1 / 20 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
        (Eventually.and ?_ ?_))))
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually (Iio_mem_nhds (by positivity))
    · have h0 : Tendsto (fun c : ℝ => (13 / 5 / r_star ^ 2) * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (13 / 5 / r_star ^ 2)
      exact h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hc_ev
  refine ⟨C_tot + 4 * B_Jrs / r_star ^ 4, max (32 ^ 4) c_ev, by positivity, le_max_left _ _,
    fun {ε c α ell} hε hc hτ_lim hK4t hα hell0 hell_ub => ?_⟩
  obtain ⟨hc160000, hc_C0, hc_r1, hc_r2, hτ1_δH, hprs_small⟩ :=
    hc_ev c ((le_max_right _ _).trans hc)
  have hc32 : (32 : ℝ) ^ 4 ≤ c := (le_max_left _ _).trans hc
  have hc100 : (100 : ℝ) ≤ c := le_trans (by norm_num) hc32
  have hc0 : 0 < c := by linarith only [hc100]
  have hc1 : 1 ≤ c := by linarith only [hc100]
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDu := uniqueDiffOn_Icc hUc0
  have hvalid : concreteBoxValidK kind K4 ε c := ⟨hK4, hε, hc0, hτ_lim, hK4t⟩
  set T := concreteBoxTK kind K4 ε c
  set S := concreteBoxSK kind K4 ε c
  obtain ⟨hTM, hTmt, _, hSΩ, hSℓ, hSr, hSε, _, _, _⟩ := concreteBox_specK kind hvalid
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁_4 : τ₁ ^ 4 = c⁻¹ := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
  have hc_half : 161 / r_star ^ 2 ≤ c ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hc_r1
  have hc_neg_half : c ^ (-(1 / 2 : ℝ)) ≤ r_star ^ 2 / 161 := by
    rw [Real.rpow_neg hc0.le, inv_le_comm₀ (Real.rpow_pos_of_pos hc0 _) (by positivity)]
    simpa [inv_div] using hc_half
  have hsub30 : Ioo (-(1 / 30 : ℝ)) (1 / 30) ⊆ Ioo (-1 : ℝ) 6 := fun x hx =>
    ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have jc_30 : ∀ {g : ℝ → ℝ}, JC 18 (Ioo (-1 : ℝ) 6) g (pbMK kind) → JC 18 (Ioo (-(1 / 30 : ℝ)) (1 / 30)) g (pbMK kind) :=
    fun {g} hg => ⟨hg.1.mono hsub30, fun i hi x hx => by
      rw [iteratedFDerivWithin_of_isOpen (n := i) isOpen_Ioo hx,
        ← iteratedFDerivWithin_of_isOpen (n := i) isOpen_Ioo (hsub30 hx)]
      exact hg.2 i hi x (hsub30 hx)⟩
  obtain ⟨S_rs, hSrs_Ω, hSrs_ℓ, hSrs_r, h15rs, hJrs_jc, hJrs_0, hJrs_d0⟩ :=
    hSrs_all (jc_30 (by rw [← hTM, ← hTmt]; exact T.jc_mt)) (jc_30 (by rw [← hTM]; exact T.jc_θt))
  let J_rs : (ℝ × ℝ) × ℝ → ℝ := Jfun S_rs.V fctH (r_star ^ 2)
  have hO_rs : IsOpen (fctOmegaRs ×ˢ Yint) := isOpen_fctOmegaRs.prod isOpen_Ioo
  have hUd_rs : UniqueDiffOn ℝ (fctOmegaRs ×ˢ Yint) := hO_rs.uniqueDiffOn
  let lam : ℝ := τ₁ ^ 2 / r_star ^ 2
  have hlam_pos : 0 < lam := div_pos (sq_pos_of_pos hτ₁_pos) hr2_pos
  have hlam_16 : lam ≤ 1 / 6 := by
    have h1 : τ₁ ^ 2 ≤ r_star ^ 2 / 161 := hτ₁_sq ▸ hc_neg_half
    dsimp only [lam]; rw [div_le_iff₀ hr2_pos]; linarith
  have hlam_le_c : lam ≤ (1 / r_star ^ 2) * c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [lam]; rw [hτ₁_sq]; ring_nf; rfl
  have hlam_div_le : lam ≤ c ^ (-(1 / 2 : ℝ)) / r_star ^ 2 := by
    dsimp only [lam]; rw [hτ₁_sq]
  have hSε_bd : 15 * S.ε ≤ 1 / 2 := by
    have h1 : 30 * pbC0K kind + 1 ≤ c ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hc_C0
    have hpos : (0 : ℝ) < 30 * pbC0K kind + 1 := by linarith only [pbC0_nonnegK kind]
    rw [hSε, hτ₁_sq, Real.rpow_neg hc0.le]
    have h2 : pbC0K kind * (c ^ (1 / 2 : ℝ))⁻¹ ≤ 1 / 30 := by
      calc pbC0K kind * (c ^ (1 / 2 : ℝ))⁻¹ ≤ pbC0K kind * (30 * pbC0K kind + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hpos h1) (pbC0_nonnegK kind)
        _ ≤ 1 / 30 := by rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]; linarith only
    linarith only [h2]
  have hα_om : |α| < 2 * τ₁ ^ 2 := by
    rw [hτ₁_sq]; linarith only [hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
  have hp_mem_of : ∀ {ell : ℝ}, 0 ≤ ell → ell ≤ 13 / 5 →
      (ell, 0, α) ∈ S.Ω := fun {ell} hell0 hell_ub => by
    rw [hSΩ]
    exact ⟨⟨by linarith only [hell0], by linarith only [hell_ub]⟩,
      ⟨by norm_num, by norm_num⟩, by simpa [abs_lt] using hα_om⟩
  have hp_rs_of : ∀ {ell : ℝ}, 0 ≤ ell → ell ≤ 13 / 5 →
      (lam * ell, τ₁ ^ 4 / r_star ^ 2) ∈ fctOmegaRs := by
    intro ell hell0 hell_ub
    have hc4_lt : τ₁ ^ 4 / r_star ^ 2 < 1 := by
      rw [hτ₁_4, div_lt_one hr2_pos]
      have h1 : c⁻¹ ≤ r_star ^ 2 / 2 := by
        rw [inv_le_comm₀ hc0 (by positivity), ← inv_div]
        simpa [inv_div] using hc_r2
      linarith only [h1, hr2_pos]
    have hlam_ell_lt : lam * ell < 1 / 20 := by
      calc lam * ell ≤ (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) * (13 / 5) :=
            mul_le_mul hlam_div_le hell_ub hell0 (by positivity)
        _ = (13 / 5 / r_star ^ 2) * c ^ (-(1 / 2 : ℝ)) := by ring
        _ < 1 / 20 := hprs_small
    exact ⟨⟨by linarith [mul_nonneg hlam_pos.le hell0], hlam_ell_lt⟩,
      ⟨by linarith [div_pos (pow_pos hτ₁_pos 4) hr2_pos], hc4_lt⟩⟩
  have hR_small_of : ∀ {ell : ℝ}, 0 ≤ ell → ell ≤ 13 / 5 →
      ∀ z ∈ Ioo (-1 : ℝ) 6, |lam⁻¹ * S.R ((ell, 0, α), z)| < 1 / 50 := by
    intro ell hell0 hell_ub z hz
    have hp_mem := hp_mem_of hell0 hell_ub
    have hReq := S.out.2.2.2.2.2.1 ((ell, 0, α), z) ⟨hp_mem, hz⟩
    have hBmem := (S.out.2.1 _ hp_mem).1
    have hd_abs := abs_le.mp (S.d_dev hp_mem)
    have hd_lo : (92 / 100 : ℝ) ≤ S.d (ell, 0, α) := by linarith only [hd_abs.1, dStar_bounds.1]
    have hd_hi : S.d (ell, 0, α) ≤ 95 / 100 := by linarith only [hd_abs.2, dStar_bounds.2]
    have hz6 : |z| ≤ 6 := by rw [abs_le]; constructor <;> linarith only [hz.1, hz.2]
    have hzB7 : |z - S.B (ell, 0, α)| ≤ 7 := by rw [abs_le]; constructor <;> linarith only [hz.1, hz.2, hBmem.1, hBmem.2]
    have hR50 : |S.R ((ell, 0, α), z)| ≤ 1 / 50 := hReq.1.le
    let coef := S.d (ell, 0, α) ^ 2 + S.d (ell, 0, α) * z * S.R ((ell, 0, α), z) +
      1 / 3 * z * (z - S.B (ell, 0, α)) * S.R ((ell, 0, α), z) ^ 2
    have h1 : |S.d (ell, 0, α) * z * S.R ((ell, 0, α), z)| ≤ (95 / 100) * 6 * (1 / 50) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hd_lo])]
      exact mul_le_mul (mul_le_mul hd_hi hz6 (abs_nonneg z) (by positivity)) hR50 (abs_nonneg _) (by positivity)
    have h2 : |1 / 3 * z * (z - S.B (ell, 0, α)) * S.R ((ell, 0, α), z) ^ 2| ≤
        (1 / 3 : ℝ) * 6 * 7 * (1 / 50) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      have hh : (1 / 3 : ℝ) * |z| * |z - S.B (ell, 0, α)| ≤ (1 / 3 : ℝ) * 6 * 7 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz6 (by norm_num)) hzB7 (abs_nonneg _) (by positivity)
      exact mul_le_mul hh (pow_le_pow_left₀ (abs_nonneg _) hR50 2) (sq_nonneg _) (by positivity)
    have hcoef_ge : (1 / 2 : ℝ) ≤ coef := by
      have hdsq : (92 / 100 : ℝ) ^ 2 ≤ S.d (ell, 0, α) ^ 2 := by nlinarith only [hd_lo]
      dsimp only [coef]; linarith only [hdsq, (abs_le.mp h1).1, (abs_le.mp h2).1]
    have hhad_bd : |hadH S.r S.B ((ell, 0, α), z)| ≤ S.ε := by
      unfold hadH
      have hO : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
      have h17 := (S.hr.succ_fderiv hO).clm_apply_const hO.uniqueDiffOn ((0 : ℝ × ℝ × ℝ), (1 : ℝ))
      have h_int_bd : ∀ σ ∈ Icc (0 : ℝ) 1,
          ‖(1 - σ) * fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1))
            ((ell, 0, α), S.B (ell, 0, α) + σ * (z - S.B (ell, 0, α))) (0, 1)‖ ≤ S.ε := by
        intro σ hσ
        have hqσ : ((ell, 0, α), S.B (ell, 0, α) + σ * (z - S.B (ell, 0, α))) ∈ S.Ω ×ˢ Ioo (-1 : ℝ) 6 :=
          ⟨hp_mem, by simpa [smul_eq_mul] using (convex_Ioo (-1 : ℝ) 6).add_smul_sub_mem hBmem hz hσ⟩
        have hbd := h17.2 1 (by norm_num) _ hqσ
        rw [norm_iteratedFDerivWithin_one _ (hO.uniqueDiffOn _ hqσ), fderivWithin_of_isOpen hO hqσ] at hbd
        have hbd' : ‖fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1))
            ((ell, 0, α), S.B (ell, 0, α) + σ * (z - S.B (ell, 0, α)))‖ ≤ S.ε := by
          simpa [Prod.norm_def] using hbd
        have hfd : ‖fderiv ℝ (fun x => fderiv ℝ S.r x (0, 1))
            ((ell, 0, α), S.B (ell, 0, α) + σ * (z - S.B (ell, 0, α))) ((0 : ℝ × ℝ × ℝ), (1 : ℝ))‖ ≤ S.ε :=
          ((fderiv ℝ _ _).le_opNorm _).trans (by rw [show ‖((0 : ℝ × ℝ × ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]; exact hbd')
        have h1σ : ‖(1 - σ : ℝ)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hσ.2])]; linarith only [hσ.1]
        rw [norm_mul]; exact (mul_le_mul h1σ hfd (norm_nonneg _) zero_le_one).trans_eq (one_mul S.ε)
      have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
        (show volume (Icc (0 : ℝ) 1) < ⊤ by simp) h_int_bd
      simpa [Real.norm_eq_abs, Real.volume_Icc] using hint_le
    have hR_le : |S.R ((ell, 0, α), z)| ≤ 2 * S.ε := by
      have hReq2 := hReq.2; dsimp only at hReq2
      have heq : S.R ((ell, 0, α), z) * coef = -hadH S.r S.B ((ell, 0, α), z) := by
        dsimp only [coef]; exact eq_neg_of_add_eq_zero_right hReq2
      have hab : |S.R ((ell, 0, α), z)| * |coef| = |hadH S.r S.B ((ell, 0, α), z)| := by
        rw [← abs_mul, heq, abs_neg]
      rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hcoef_ge)] at hab
      calc |S.R ((ell, 0, α), z)| = 2 * (1 / 2 * |S.R ((ell, 0, α), z)|) := by ring
        _ ≤ 2 * (|S.R ((ell, 0, α), z)| * coef) := by
            have := mul_le_mul_of_nonneg_right hcoef_ge (abs_nonneg (S.R ((ell, 0, α), z))); linarith only [this]
        _ = 2 * |hadH S.r S.B ((ell, 0, α), z)| := by rw [hab]
        _ ≤ 2 * S.ε := by gcongr
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc lam⁻¹ * |S.R ((ell, 0, α), z)| ≤ lam⁻¹ * (2 * S.ε) := by gcongr
      _ = 2 * pbC0K kind * r_star ^ 2 := by dsimp only [lam]; rw [hSε, inv_div]; field_simp [pow_ne_zero 2 hτ₁_pos.ne']
      _ < 1 / 50 := hr_cR
  -- `JC` setup for `Jrs_d`, `Jrs_dd`, `Q_rs`, `D1_rs`
  have hJrs_d14 : JC 14 (fctOmegaRs ×ˢ Yint) (fun q => fderiv ℝ J_rs q (0, 1)) B_Jrs :=
    JC.deriv_snd hO_rs hJrs_jc
  let Jrs_d : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ J_rs q (0, 1)
  let Jrs_dd : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ Jrs_d q (0, 1)
  have hJrs_dd_jc : JC 13 (fctOmegaRs ×ˢ Yint) Jrs_dd B_Jrs := JC.deriv_snd hO_rs hJrs_d14
  have hO_Q : IsOpen (fctOmegaRs ×ˢ Y_Q) := isOpen_fctOmegaRs.prod isOpen_Ioo
  have hUd_Q : UniqueDiffOn ℝ (fctOmegaRs ×ˢ Y_Q) := hO_Q.uniqueDiffOn
  have hUd_Q3 : UniqueDiffOn ℝ ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1) :=
    hUd_Q.prod (uniqueDiffOn_Icc zero_lt_one)
  have hσ_jc : JC 13 ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1) (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x.2) 1 :=
    JC.snd hUd_Q3 le_rfl fun x hx => by rw [abs_le]; constructor <;> linarith only [hx.2.1, hx.2.2]
  have hw0_jc : JC 13 (fctOmegaRs ×ˢ Y_Q) (fun q : (ℝ × ℝ) × ℝ => q.2) 1 :=
    JC.snd hUd_Q le_rfl fun q hq => by rw [abs_le]; constructor <;> linarith only [hq.2.1, hq.2.2]
  have hw_jc : JC 13 ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1)
      (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x.1.2) ((Nat.factorial 13 : ℝ) * 1) :=
    JC.comp_clm hUd_Q3 hUd_Q (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ) (norm_fst_le_one _ _)
      (by norm_num : (0 : ℝ) ≤ 1) hw0_jc fun x hx => hx.1
  let L_p : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ)
  have hLp_n : ‖L_p‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    have h1 := norm_fst_le_one (ℝ × ℝ) ℝ
    have h2 := norm_fst_le_one ((ℝ × ℝ) × ℝ) ℝ
    nlinarith only [h1, h2, norm_nonneg (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
      norm_nonneg (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ)])
  have hmul_σw : JC 13 ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1)
      (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x.2 * x.1.2) bw_Q :=
    (JC.mul hUd_Q3 zero_le_one (by positivity) hσ_jc hw_jc).mono (le_of_eq (by dsimp only [bw_Q]))
  have hLp_u : ∀ i, 1 ≤ i → i ≤ 13 → ∀ y ∈ ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1),
      ‖iteratedFDerivWithin ℝ i (fun x : ((ℝ × ℝ) × ℝ) × ℝ => L_p x)
        ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1) y‖ ≤ 1 :=
    fun i hi _ y hy => (norm_iteratedFDerivWithin_clm_le hUd_Q3 L_p hi hy).trans hLp_n
  have hmap_sw : MapsTo (fun x : ((ℝ × ℝ) × ℝ) × ℝ => (L_p x, x.2 * x.1.2))
      ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1) (fctOmegaRs ×ˢ Yint) := fun x hx => by
    have hq2 : x.1.2 ∈ Ioo (-(1 / 10 : ℝ)) 1 := hx.1.2
    exact ⟨hx.1.1, ⟨by nlinarith only [hx.2.1, hx.2.2, hq2.1, hq2.2],
      by nlinarith only [hx.2.1, hx.2.2, hq2.1, hq2.2]⟩⟩
  have hQ_comp := JC.comp_pair hUd_Q3 hUd_rs (g := Jrs_dd)
    (u := fun x => L_p x) (w := fun x => x.2 * x.1.2) (b1 := 1) (b2 := bw_Q)
    hB_Jrs0 hJrs_dd_jc L_p.contDiff.contDiffOn hmul_σw.1 hLp_u
    (fun i _ hi y hy => hmul_σw.2 i hi y hy) hmap_sw
  have h1mσ : JC 13 ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1)
      (fun x : ((ℝ × ℝ) × ℝ) × ℝ => 1 - x.2) 2 :=
    ((JC.const hUd_Q3 (1 : ℝ)).sub hUd_Q3 hσ_jc).mono (by norm_num)
  have hQ_integrand : JC 13 ((fctOmegaRs ×ˢ Y_Q) ×ˢ Icc (0 : ℝ) 1)
      (fun x : ((ℝ × ℝ) × ℝ) × ℝ => (1 - x.2) * Jrs_dd (x.1.1, x.2 * x.1.2)) B_Q1 :=
    (JC.mul hUd_Q3 (by norm_num : (0 : ℝ) ≤ 2) (by positivity) h1mσ hQ_comp).mono (le_of_eq (by dsimp only [B_Q1, C_comp_Q]; ring))
  let Q_rs : (ℝ × ℝ) × ℝ → ℝ := fun q => ∫ σ in Icc (0 : ℝ) 1, (1 - σ) * Jrs_dd (q.1, σ * q.2)
  have hQ_rs_jc : JC 13 (fctOmegaRs ×ˢ Y_Q) Q_rs B_Q1 :=
    JC.integral01 hO_Q (f := fun q σ => (1 - σ) * Jrs_dd (q.1, σ * q.2)) hQ_integrand
  have hD1_comp := JC.comp_pair hUd_Q3 hUd_rs (g := Jrs_d)
    (u := fun x => L_p x) (w := fun x => x.2 * x.1.2) (b1 := 1) (b2 := bw_Q)
    hB_Jrs0 (hJrs_d14.mono_order (by norm_num)) L_p.contDiff.contDiffOn hmul_σw.1 hLp_u
    (fun i _ hi y hy => hmul_σw.2 i hi y hy) hmap_sw
  let D1_rs : (ℝ × ℝ) × ℝ → ℝ := fun q => ∫ σ in Icc (0 : ℝ) 1, Jrs_d (q.1, σ * q.2)
  have hD1_rs_jc : JC 13 (fctOmegaRs ×ˢ Y_Q) D1_rs (C_comp_Q * B_Jrs) :=
    JC.integral01 hO_Q (f := fun q σ => Jrs_d (q.1, σ * q.2))
      (hD1_comp.mono (le_of_eq (by dsimp only [C_comp_Q]; ring)))
  let w_fn : ℝ → ℝ := fun u => lam * fctInnerY c u
  have hw_sym : FctSymClsOn (Icc 0 (fctUc c)) 8 2 (C_w * c ^ (-(2 / 3 : ℝ))) (fun u => ((w_fn u : ℝ) : ℂ)) := by
    let k_w : ℝ := lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ))
    have hsc := (u_sq_sym_win hc0).const_mul hDu (k_w : ℂ)
    have hkw_nn : 0 ≤ k_w := by dsimp only [k_w]; positivity
    have hle : ‖(k_w : ℂ)‖ * 2 ≤ C_w * c ^ (-(2 / 3 : ℝ)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkw_nn]
      have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have hc_eq : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) = c ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add hc0]; norm_num
      calc k_w * 2 ≤ (1 / r_star ^ 2 * c ^ (-(1 / 2 : ℝ))) * 1 * c ^ (-(1 / 6 : ℝ)) * 2 := by
            dsimp only [k_w]; gcongr
        _ = C_w * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ))) := by dsimp only [C_w]; ring
        _ = C_w * c ^ (-(2 / 3 : ℝ)) := by rw [hc_eq]
    refine (hsc.mono_B Icc_subset_Ici_self hle).congr hDu fun u _ => ?_
    dsimp only [k_w, w_fn, fctInnerY]; push_cast; ring
  have hp_rs_mem := hp_rs_of hell0 hell_ub
  let p_rs : ℝ × ℝ := (lam * ell, τ₁ ^ 4 / r_star ^ 2)
  have hUd_YQ : UniqueDiffOn ℝ Y_Q := isOpen_Ioo.uniqueDiffOn
  have hp00_mem : ((0 : ℝ), (0 : ℝ)) ∈ fctOmegaRs := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hQ_p_jc : JC 8 Y_Q (fun w => Q_rs (p_rs, w)) B_Q := by
    have hcomp8 := JC.comp_pair (k := 8) hUd_YQ hUd_Q (g := Q_rs)
      (u := fun _ : ℝ => p_rs) (w := fun t : ℝ => t) (b1 := 1) (b2 := 1)
      (by positivity) (hQ_rs_jc.mono_order (by norm_num)) contDiffOn_const contDiffOn_id
      (fun j hj1 _ t ht => by
        simp [iteratedFDerivWithin_eq_iteratedFDeriv hUd_YQ contDiffAt_const ht,
          iteratedFDeriv_const_of_ne (by omega : j ≠ 0) p_rs])
      (fun j hj1 _ t ht => by change ‖iteratedFDerivWithin ℝ j (id : ℝ → ℝ) Y_Q t‖ ≤ 1; exact norm_iteratedFDerivWithin_id_le hUd_YQ hj1 ht)
      (fun _ ht => ⟨hp_rs_mem, ht⟩)
    refine hcomp8.mono (le_of_eq ?_)
    have hmax1 : max (1 : ℝ) (max 1 1) = 1 := by norm_num
    rw [hmax1, one_pow, mul_one]
  have hQ_w_sym := win_Q_w_sym_of_jc hr2_pos (by positivity) hc100 hc_neg_half hlam_pos hlam_div_le hQ_p_jc
  have hquad_sym : FctSymClsOn (Icc 0 (fctUc c)) 8 4 ((2 ^ 8 * (2 ^ 8 * C_w * C_w) * C_Q_sym) * c ^ (-(4 / 3 : ℝ)))
      (fun u => ((w_fn u ^ 2 * Q_rs (p_rs, w_fn u) : ℝ) : ℂ)) := by
    have hw2 := hw_sym.mul Icc_subset_Ici_self hDu hw_sym
    have hcexp : c ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hw2_bd : 2 ^ 8 * (C_w * c ^ (-(2 / 3 : ℝ))) * (C_w * c ^ (-(2 / 3 : ℝ))) =
        2 ^ 8 * C_w * C_w * c ^ (-(4 / 3 : ℝ)) := by rw [← hcexp]; ring
    have hmul := (hw2.mono_B Icc_subset_Ici_self hw2_bd.le).mul Icc_subset_Ici_self hDu hQ_w_sym
    refine ((hmul.mono_B Icc_subset_Ici_self (le_of_eq (by ring))).mono_p Icc_subset_Ici_self (by positivity)
      (by norm_num)).congr hDu fun u _ => by push_cast; ring
  have hC_le : C_tot ≤ C_tot + 4 * B_Jrs / r_star ^ 4 := by
    have : 0 ≤ 4 * B_Jrs / r_star ^ 4 := by positivity
    linarith only [this]
  have hquad2 := hquad_sym.mono_B Icc_subset_Ici_self
    (mul_le_mul_of_nonneg_right hC_le (by positivity : 0 ≤ c ^ (-(4 / 3 : ℝ))))
  have hκbd : |deriv (fun w => J_rs (p_rs, w)) 0 * (lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)))| ≤
      (C_tot + 4 * B_Jrs / r_star ^ 4) * c ^ (-(7 / 6 : ℝ)) := by
    have hd := rs_deriv_lip hJrs_jc hJrs_d0 hp_rs_mem
    have hpn : ‖p_rs‖ ≤ 3 * (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) := by
      have h1 : |lam * ell| ≤ (13 / 5) * (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hell0)]
        calc lam * ell ≤ (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) * (13 / 5) :=
              mul_le_mul hlam_div_le hell_ub hell0 (by positivity)
          _ = _ := by ring
      have h2 : |τ₁ ^ 4 / r_star ^ 2| ≤ c ^ (-(1 / 2 : ℝ)) / r_star ^ 2 := by
        rw [abs_of_nonneg (by positivity), hτ₁_4]
        refine div_le_div_of_nonneg_right ?_ hr2_pos.le
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      have hnn : 0 ≤ c ^ (-(1 / 2 : ℝ)) / r_star ^ 2 := by positivity
      simp only [p_rs, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (by linarith only [h1, hnn]) (by linarith only [h2, hnn])
    have hk : |lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ))| ≤
        (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) * c ^ (-(1 / 6 : ℝ)) := by
      rw [abs_of_nonneg (by positivity)]
      have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      calc lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) ≤ lam * 1 * c ^ (-(1 / 6 : ℝ)) := by gcongr
        _ ≤ (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) * c ^ (-(1 / 6 : ℝ)) := by
            rw [mul_one]; gcongr
    have hc76 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c ^ (-(7 / 6 : ℝ)) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
    have hB0 : 0 ≤ B_Jrs := hB_Jrs0
    calc |deriv (fun w => J_rs (p_rs, w)) 0 * (lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)))|
        = |deriv (fun w => J_rs (p_rs, w)) 0| * |lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ))| := abs_mul _ _
      _ ≤ (B_Jrs * (3 * (c ^ (-(1 / 2 : ℝ)) / r_star ^ 2))) *
          ((c ^ (-(1 / 2 : ℝ)) / r_star ^ 2) * c ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hpn hB0)) hk (abs_nonneg _) (by positivity)
      _ = (3 * B_Jrs / r_star ^ 4) * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ))) := by
          field_simp
      _ = (3 * B_Jrs / r_star ^ 4) * c ^ (-(7 / 6 : ℝ)) := by rw [hc76]
      _ ≤ (C_tot + 4 * B_Jrs / r_star ^ 4) * c ^ (-(7 / 6 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h3 : 3 * B_Jrs / r_star ^ 4 ≤ 4 * B_Jrs / r_star ^ 4 :=
            div_le_div_of_nonneg_right (by linarith only [hB0]) (by positivity)
          have hCt : 0 ≤ C_tot := by positivity
          linarith only [h3, hCt]
  refine ⟨deriv (fun w => J_rs (p_rs, w)) 0 * (lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ))),
    hκbd, hquad2.congr hDu fun u hu => ?_⟩
  have hY_mem : fctInnerY c u ∈ Icc (0 : ℝ) 3.5 := fctInnerY_mem_35 hc1 hu
  have hscale := Jfun_scale_eq (c := c) hr_pos hSrs_Ω hSrs_ℓ hSrs_r h15rs hτ₁_pos hTmt rfl hSΩ hSℓ hSr
    (hp_mem_of hell0 hell_ub) hlam_pos hlam_16 hp_rs_mem (hR_small_of hell0 hell_ub)
    (fctInnerY c u) hY_mem
  have hJrs_w_cd : ContDiffOn ℝ 3 (fun w => J_rs (p_rs, w)) Yint :=
    (hJrs_jc.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨hp_rs_mem, hw⟩
  have hwnn : 0 ≤ w_fn u := mul_nonneg hlam_pos.le hY_mem.1
  have hw_YQ : w_fn u ∈ Y_Q := ⟨by linarith only [hwnn], by
    have hy35 : fctInnerY c u ≤ 3.5 := hY_mem.2
    have hY0 : 0 ≤ fctInnerY c u := hY_mem.1
    dsimp only [w_fn]
    nlinarith only [hy35, hY0, hlam_16, hlam_pos]⟩
  have hw_int : w_fn u ∈ Yint := ⟨by linarith only [hw_YQ.1], by linarith only [hw_YQ.2]⟩
  have hhad := hadamard_second_order_win (hJrs_w_cd.sub contDiffOn_const)
    (by dsimp only [J_rs]; rw [hJrs_0 p_rs hp_rs_mem, sub_self]) hw_int
  have hderiv_sub : deriv (fun w => J_rs (p_rs, w) - 1) 0 = deriv (fun w => J_rs (p_rs, w)) 0 := deriv_sub_const _
  have h2_sub : ∀ x : ℝ, iteratedDeriv 2 (fun t => J_rs (p_rs, t) - 1) x = iteratedDeriv 2 (fun t => J_rs (p_rs, t)) x := fun x => by
    have h1 : deriv (fun t => J_rs (p_rs, t) - 1) = deriv (fun t => J_rs (p_rs, t)) := funext fun t => deriv_sub_const _
    rw [iteratedDeriv_succ', h1, ← iteratedDeriv_succ']
  have hJrs_dd_eq : ∀ y ∈ Yint, iteratedDeriv 2 (fun t => J_rs (p_rs, t)) y = Jrs_dd (p_rs, y) := fun y hy => by
    have hev1 : deriv (fun t => J_rs (p_rs, t)) =ᶠ[𝓝 y] fun t => Jrs_d (p_rs, t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      have hf1 := ((hJrs_jc.1.contDiffAt (hO_rs.mem_nhds
        (show ((p_rs, t) : (ℝ × ℝ) × ℝ) ∈ fctOmegaRs ×ˢ Yint from ⟨hp_rs_mem, ht⟩))).differentiableAt (by norm_num)).hasFDerivAt
      exact (hf1.comp_hasDerivAt t (by simpa using (hasDerivAt_const t p_rs).prodMk (hasDerivAt_id t))).deriv
    have hdd : HasDerivAt (fun t => Jrs_d (p_rs, t)) (Jrs_dd (p_rs, y)) y := by
      have hf2 := ((hJrs_d14.1.contDiffAt (hO_rs.mem_nhds
        (show ((p_rs, y) : (ℝ × ℝ) × ℝ) ∈ fctOmegaRs ×ˢ Yint from ⟨hp_rs_mem, hy⟩))).differentiableAt (by norm_num)).hasFDerivAt
      exact hf2.comp_hasDerivAt y (by simpa using (hasDerivAt_const y p_rs).prodMk (hasDerivAt_id y))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq, hdd.deriv]
  have hint_sub : ∫ σ in Icc (0 : ℝ) 1, (1 - σ) * iteratedDeriv 2 (fun t => J_rs (p_rs, t) - 1) (σ * w_fn u) =
      Q_rs (p_rs, w_fn u) := by
    refine setIntegral_congr_fun measurableSet_Icc fun σ hσ => ?_
    rw [h2_sub (σ * w_fn u)]
    have hσw_int : σ * w_fn u ∈ Yint := by
      simpa [smul_eq_mul] using (convex_Ioo _ _).smul_mem_of_zero_mem zero_mem_Yint hw_int hσ
    rw [hJrs_dd_eq _ hσw_int]
  have heq_sub : J_rs (p_rs, w_fn u) - 1 =
      deriv (fun w => J_rs (p_rs, w)) 0 * w_fn u + w_fn u ^ 2 * Q_rs (p_rs, w_fn u) := by
    rw [hderiv_sub, hint_sub] at hhad; linarith only [hhad]
  have hκu : deriv (fun w => J_rs (p_rs, w)) 0 * (lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ))) * u ^ 2 =
      deriv (fun w => J_rs (p_rs, w)) 0 * w_fn u := by simp only [w_fn, fctInnerY]; ring
  have hfin : J_rs (p_rs, w_fn u) - 1 -
      deriv (fun w => J_rs (p_rs, w)) 0 * (lam * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ))) * u ^ 2 =
      w_fn u ^ 2 * Q_rs (p_rs, w_fn u) := by rw [hκu]; linarith only [heq_sub]
  rw [hscale]
  exact congrArg (fun x : ℝ => (x : ℂ)) hfin

/-- **`ℓ`-uniform decomposition of `J₀`**: see the module docstring. -/
theorem mid_J0_decomp {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {ε c α ell : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ ell → ell ≤ 13 / 5 →
      ∃ κ : ℝ, |κ| ≤ C * c ^ (-(7 / 6 : ℝ)) ∧ FctSymClsOn (Icc 0 (fctUc c)) 8 4 (C * c ^ (-(4 / 3 : ℝ)))
        (fun u => ((Jfun (concreteBoxS K4 ε c).V fctH ((c ^ (-(1 / 4 : ℝ))) ^ 2)
          ((ell, 0, α), fctInnerY c u) - 1 - κ * u ^ 2 : ℝ) : ℂ)) :=
  mid_J0_decompK .star hK4

/-- info: 'FormalResearch.SignUncertainty.mid_J0_decompK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_J0_decompK

/-- info: 'FormalResearch.SignUncertainty.mid_J0_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_J0_decomp

end FormalResearch.SignUncertainty
