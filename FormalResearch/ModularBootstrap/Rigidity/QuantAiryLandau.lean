module

public import FormalResearch.ModularBootstrap.ConcreteBootstrap.AiryDiscBounds
public import FormalResearch.Special.AiryCftZeros

/-!
# Landau–Kolmogorov Node-Derivative Back-Shift and `O(E^{1/6})` Principal-Part Sum (`TE.0'`, `teb:node-deriv`, `teb:SR`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`) and
Proposition `TE.0` (`teb:quant_c1`) at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `r_∞ = 0`),
`teb:node-deriv` and `teb:SR` (eqs. `(133)` and `(154)`).

This leaf module is part of the quantitative route to the `O(E^{1/6})` / `O(E^{1/12})`
rates of Theorem `R` (`rig:R`, `CFT/modular_bootstrap/paper/rigidity.tex`) and the cluster
position rate `O(c^{-1/18} (log c)^{1/6})` of `sr:single-level`(a)
(`CFT/modular_bootstrap/paper/spectral_rigidity.tex`).

Main declarations:
* `landau_kolmogorov_nonneg`: Landau–Kolmogorov inequality `(H5)` on a compact interval
  (`two_edge_bootstrap.tex`): if `g ≥ 0` on `[x - s, x + s]`, `|g''| ≤ M`, and
  `g(x) ≤ M s² / 2`, then `|g'(x)| ≤ √(2 M g(x))`.
* `airy_node_deriv_backshift`: Taylor back-shift `(teb:node-deriv)` (eq. `(133)`) from
  `a_j + δ` to `a_j` with the exact paper constants `46`, `92`, `376`, `422`.
* `airy_node_sum_rate_sixth`: Cauchy–Schwarz / scaled AM-GM combination of `(teb:S1)` and
  summable local budgets `∑ b_j ≤ C_B` at scale `r = E^{-2/3}`, yielding the `O(E^{1/6})`
  principal-part coefficient sum of `(teb:SR)` (eq. `(154)`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special

/-! ### Elementary Helpers: AM-GM and Second-Order Real Taylor Bound -/

private lemma sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (1 / 2 : ℝ) * (a + b) := by
  have hsq : 0 ≤ (√a - √b) ^ 2 := sq_nonneg _
  have hmul : 2 * √a * √b = 2 * √(a * b) := by rw [mul_assoc, ← Real.sqrt_mul ha]
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, hmul] at hsq
  linarith only [hsq]

/-- Second-order Taylor upper and lower bounds on `[a, b]` from a uniform bound `|f''| ≤ M`. -/
private lemma real_taylor2_bound {f f' f'' : ℝ → ℝ} {a b x₀ M : ℝ}
    (hx₀ : x₀ ∈ Icc a b)
    (hd1 : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hbd2 : ∀ t ∈ Icc a b, |f'' t| ≤ M) :
    ∀ t ∈ Icc a b, |f t - f x₀ - f' x₀ * (t - x₀)| ≤ (M / 2) * (t - x₀) ^ 2 := by
  have upper : ∀ (g g' g'' : ℝ → ℝ),
      (∀ t ∈ Icc a b, HasDerivAt g (g' t) t) →
      (∀ t ∈ Icc a b, HasDerivAt g' (g'' t) t) →
      (∀ t ∈ Icc a b, g'' t ≤ M) →
      ∀ t ∈ Icc a b, g t - g x₀ - g' x₀ * (t - x₀) ≤ (M / 2) * (t - x₀) ^ 2 := by
    intro g g' g'' hgd1 hgd2 hgbd t ht
    set φ : ℝ → ℝ := fun u => g u - g x₀ - g' x₀ * (u - x₀) - (M / 2) * (u - x₀) ^ 2
    set φ' : ℝ → ℝ := fun u => g' u - g' x₀ - M * (u - x₀)
    have hφ_x₀ : φ x₀ = 0 := by dsimp [φ]; ring
    have hφ'_x₀ : φ' x₀ = 0 := by dsimp [φ']; ring
    have hφ_d1 : ∀ u ∈ Icc a b, HasDerivAt φ (φ' u) u := fun u hu => by
      dsimp [φ, φ']
      have hlin : HasDerivAt (fun s : ℝ => g' x₀ * (s - x₀)) (g' x₀) u := by
        simpa using ((hasDerivAt_id u).sub_const x₀).const_mul (g' x₀)
      have hsq : HasDerivAt (fun s : ℝ => (M / 2) * (s - x₀) ^ 2) (M * (u - x₀)) u := by
        refine ((((hasDerivAt_id u).sub_const x₀).pow 2).const_mul (M / 2)).congr_deriv ?_
        dsimp only [id]
        ring
      exact (((hgd1 u hu).sub_const (g x₀)).sub hlin).sub hsq
    have hφ'_d1 : ∀ u ∈ Icc a b, HasDerivAt φ' (g'' u - M) u := fun u hu => by
      dsimp [φ']
      have hlin : HasDerivAt (fun s : ℝ => M * (s - x₀)) M u := by
        simpa using ((hasDerivAt_id u).sub_const x₀).const_mul M
      exact ((hgd2 u hu).sub_const (g' x₀)).sub hlin
    have hφ'_cont : ContinuousOn φ' (Icc a b) :=
      fun u hu => (hφ'_d1 u hu).continuousAt.continuousWithinAt
    have hφ_cont : ContinuousOn φ (Icc a b) :=
      fun u hu => (hφ_d1 u hu).continuousAt.continuousWithinAt
    have hφ'_anti : AntitoneOn φ' (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hφ'_cont
        (fun u hu => (hφ'_d1 u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [(hφ'_d1 u (interior_subset hu)).deriv]
      linarith only [hgbd u (interior_subset hu)]
    rcases le_total x₀ t with hle | hge
    · have hsub : Icc x₀ t ⊆ Icc a b := Icc_subset_Icc hx₀.1 ht.2
      have hanti_φ : AntitoneOn φ (Icc x₀ t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ t) (hφ_cont.mono hsub)
          (fun u hu => (hφ_d1 u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [(hφ_d1 u (hsub (interior_subset hu))).deriv]
        have hle' := hφ'_anti hx₀ (hsub (interior_subset hu)) (interior_subset hu).1
        linarith only [hle', hφ'_x₀]
      have hval := hanti_φ ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      dsimp [φ] at hval hφ_x₀
      linarith only [hval, hφ_x₀]
    · have hsub : Icc t x₀ ⊆ Icc a b := Icc_subset_Icc ht.1 hx₀.2
      have hmono_φ : MonotoneOn φ (Icc t x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t x₀) (hφ_cont.mono hsub)
          (fun u hu => (hφ_d1 u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [(hφ_d1 u (hsub (interior_subset hu))).deriv]
        have hge' := hφ'_anti (hsub (interior_subset hu)) hx₀ (interior_subset hu).2
        linarith only [hge', hφ'_x₀]
      have hval := hmono_φ ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
      dsimp [φ] at hval hφ_x₀
      linarith only [hval, hφ_x₀]
  intro t ht
  have h_hi := upper f f' f'' hd1 hd2 (fun u hu => (abs_le.mp (hbd2 u hu)).2) t ht
  have h_lo_neg := upper (fun u => -f u) (fun u => -f' u) (fun u => -f'' u)
    (fun u hu => (hd1 u hu).neg) (fun u hu => (hd2 u hu).neg)
    (fun u hu => by linarith only [(abs_le.mp (hbd2 u hu)).1]) t ht
  exact abs_le.mpr ⟨by linarith only [h_lo_neg], h_hi⟩

/-! ### Landau–Kolmogorov `(H5)`, Back-Shift `(teb:node-deriv)`, and `O(E^{1/6})` Node Sum -/

/-- **Landau–Kolmogorov inequality `(H5)` on a compact interval** (`two_edge_bootstrap.tex`,
`teb:node-deriv`): if `g ≥ 0` on `[x - s, x + s]`, `|g''| ≤ M`, and `g(x) ≤ M s² / 2`, then
`|g'(x)| ≤ √(2 M g(x))`. -/
theorem landau_kolmogorov_nonneg {g g' g'' : ℝ → ℝ} {x s M : ℝ}
    (hs : 0 < s) (hM : 0 < M)
    (hd1 : ∀ t ∈ Icc (x - s) (x + s), HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Icc (x - s) (x + s), HasDerivAt g' (g'' t) t)
    (hbd2 : ∀ t ∈ Icc (x - s) (x + s), |g'' t| ≤ M)
    (hnn : ∀ t ∈ Icc (x - s) (x + s), 0 ≤ g t)
    (hgx : g x ≤ M * s ^ 2 / 2) :
    |g' x| ≤ √(2 * M * g x) := by
  have hx_mem : x ∈ Icc (x - s) (x + s) := ⟨by linarith only [hs], by linarith only [hs]⟩
  have htay := real_taylor2_bound hx_mem hd1 hd2 hbd2
  have h_step : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s → |g' x| * τ ≤ g x + (M / 2) * τ ^ 2 := by
    intro τ hτ0 hτs
    by_cases hsign : 0 ≤ g' x
    · have ht_mem : x - τ ∈ Icc (x - s) (x + s) :=
        ⟨by linarith only [hτs], by linarith only [hτ0, hs]⟩
      have h1 := (abs_le.mp (htay (x - τ) ht_mem)).2
      have h2 := hnn (x - τ) ht_mem
      have habs : |g' x| = g' x := abs_of_nonneg hsign
      rw [habs]
      have halg : g (x - τ) - g x - g' x * ((x - τ) - x) = g (x - τ) - g x + g' x * τ := by ring
      have hsq : ((x - τ) - x) ^ 2 = τ ^ 2 := by ring
      rw [halg, hsq] at h1
      linarith only [h1, h2]
    · push Not at hsign
      have ht_mem : x + τ ∈ Icc (x - s) (x + s) :=
        ⟨by linarith only [hτ0, hs], by linarith only [hτs]⟩
      have h1 := (abs_le.mp (htay (x + τ) ht_mem)).2
      have h2 := hnn (x + τ) ht_mem
      have habs : |g' x| = -g' x := abs_of_neg hsign
      rw [habs]
      have halg : g (x + τ) - g x - g' x * ((x + τ) - x) = g (x + τ) - g x + (-g' x) * τ := by
        ring
      have hsq : ((x + τ) - x) ^ 2 = τ ^ 2 := by ring
      rw [halg, hsq] at h1
      linarith only [h1, h2]
  have h_le_Ms : |g' x| ≤ M * s := by
    by_contra hgt
    push Not at hgt
    have hs_step := h_step s hs.le le_rfl
    have hmul : M * s ^ 2 < |g' x| * s := by
      calc M * s ^ 2 = (M * s) * s := by ring
        _ < |g' x| * s := mul_lt_mul_of_pos_right hgt hs
    linarith only [hs_step, hgx, hmul]
  set τ₀ : ℝ := |g' x| / M
  have hτ0_nn : 0 ≤ τ₀ := div_nonneg (abs_nonneg _) hM.le
  have hτ0_le : τ₀ ≤ s := (div_le_iff₀ hM).mpr (by linarith only [h_le_Ms])
  have h_opt := h_step τ₀ hτ0_nn hτ0_le
  have hsq_le : |g' x| ^ 2 ≤ 2 * M * g x := by
    dsimp [τ₀] at h_opt
    have hmul := mul_le_mul_of_nonneg_left h_opt hM.le
    have hleft : M * (|g' x| * (|g' x| / M)) = |g' x| ^ 2 := by field_simp [hM.ne']
    have hright : M * (g x + M / 2 * (|g' x| / M) ^ 2) = M * g x + |g' x| ^ 2 / 2 := by
      field_simp [hM.ne']
    linarith only [hmul, hleft, hright]
  exact Real.le_sqrt_of_sq_le hsq_le

/-- **Proposition `TE.0'`: Back-shift node-derivative and node-value bounds
`(teb:node-deriv)`** (`CFT/common/two_edge_bootstrap.tex`, eq. `(133)`, at
`r_∞ = 0`): given the local Cauchy budgets (`(110)`, constants `46`, `92`) on the interval
`[a - c_* X^{-1/2}, a + c_* X^{-1/2}]` (`X = 1 + |a|`, `0 < c_* ≤ 1/60`) and positivity on
`[a + δ - (1/2) c_* X^{-1/2}, a + δ + (1/2) c_* X^{-1/2}]` (`0 ≤ δ ≤ (1/4) c_* X^{-1/2}`), with
`v_j = Re F(a + δ)` and `C₃ = 422 * c_*⁻²`:
`‖F'(a)‖ ≤ C₃ (X^{3/4} √(b_j v_j) + δ X^{3/2} b_j)` and `‖F(a)‖ ≤ 2 v_j + C₃ δ² X^{3/2} b_j`. -/
theorem airy_node_deriv_backshift {F : ℂ → ℂ} {a c_star δ b_j : ℝ}
    (hc_pos : 0 < c_star) (hc_60 : c_star ≤ 1 / 60) (hb_pos : 0 < b_j)
    (hδ0 : 0 ≤ δ) (hδ_hi : δ ≤ (1 / 4 : ℝ) * c_star * (1 + |a|) ^ (-(1 / 2 : ℝ)))
    (hAn : AnalyticOnNhd ℂ F (closedBall (a : ℂ) (c_star * (1 + |a|) ^ (-(1 / 2 : ℝ)))))
    (hReal : ∀ t ∈ Icc (a - c_star * (1 + |a|) ^ (-(1 / 2 : ℝ)))
        (a + c_star * (1 + |a|) ^ (-(1 / 2 : ℝ))), (F (t : ℂ)).im = 0)
    (hnn : ∀ t ∈ Icc (a + δ - (1 / 2 : ℝ) * c_star * (1 + |a|) ^ (-(1 / 2 : ℝ)))
        (a + δ + (1 / 2 : ℝ) * c_star * (1 + |a|) ^ (-(1 / 2 : ℝ))), 0 ≤ (F (t : ℂ)).re)
    (hF0 : ∀ z ∈ closedBall (a : ℂ) (c_star * (1 + |a|) ^ (-(1 / 2 : ℝ))),
        ‖F z‖ ≤ 46 * (1 + |a|) ^ (1 / 2 : ℝ) * b_j)
    (hF2 : ∀ z ∈ closedBall (a : ℂ) (c_star * (1 + |a|) ^ (-(1 / 2 : ℝ))),
        ‖iteratedDeriv 2 F z‖ ≤ 92 * c_star ^ (-2 : ℝ) * (1 + |a|) ^ (3 / 2 : ℝ) * b_j) :
    let X := 1 + |a|
    let v_j := (F ((a + δ : ℝ) : ℂ)).re
    let C₃ := 422 * c_star ^ (-2 : ℝ)
    ‖deriv F (a : ℂ)‖ ≤ C₃ * (X ^ (3 / 4 : ℝ) * √(b_j * v_j) + δ * X ^ (3 / 2 : ℝ) * b_j) ∧
    ‖F (a : ℂ)‖ ≤ 2 * v_j + C₃ * δ ^ 2 * X ^ (3 / 2 : ℝ) * b_j := by
  set X : ℝ := 1 + |a|
  have hX_ge1 : 1 ≤ X := by dsimp [X]; linarith only [abs_nonneg a]
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
  set ρ : ℝ := c_star * X ^ (-(1 / 2 : ℝ))
  have hρ_pos : 0 < ρ := mul_pos hc_pos (Real.rpow_pos_of_pos hX_pos _)
  set s : ℝ := (1 / 2 : ℝ) * ρ
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_eq : (1 / 2 : ℝ) * c_star * (1 + |a|) ^ (-(1 / 2 : ℝ)) = s := by
    dsimp [s, ρ, X]; ring
  have hδ_ρ : δ ≤ (1 / 4 : ℝ) * ρ := by
    calc δ ≤ (1 / 4 : ℝ) * c_star * (1 + |a|) ^ (-(1 / 2 : ℝ)) := hδ_hi
      _ = (1 / 4 : ℝ) * ρ := by dsimp [ρ, X]; ring
  set g : ℝ → ℝ := fun t => (F (t : ℂ)).re
  set g' : ℝ → ℝ := fun t => (deriv F (t : ℂ)).re
  set g'' : ℝ → ℝ := fun t => (iteratedDeriv 2 F (t : ℂ)).re
  have hnn_s : ∀ t ∈ Icc (a + δ - s) (a + δ + s), 0 ≤ g t := fun t ht => by
    rw [← hs_eq] at ht
    exact hnn t ht
  have hmem_ball : ∀ t ∈ Icc (a - ρ) (a + ρ), (t : ℂ) ∈ closedBall (a : ℂ) ρ := fun t ht => by
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hd1 : ∀ t ∈ Icc (a - ρ) (a + ρ), HasDerivAt g (g' t) t := fun t ht => by
    have hcomp : HasDerivAt (fun u : ℝ => F (u : ℂ)) (deriv F (t : ℂ)) t :=
      (hAn (t : ℂ) (hmem_ball t ht)).differentiableAt.hasDerivAt.comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hd2 : ∀ t ∈ Icc (a - ρ) (a + ρ), HasDerivAt g' (g'' t) t := fun t ht => by
    have hcomp : HasDerivAt (fun u : ℝ => deriv F (u : ℂ)) (deriv (deriv F) (t : ℂ)) t :=
      ((hAn.deriv) (t : ℂ) (hmem_ball t ht)).differentiableAt.hasDerivAt.comp_ofReal
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have hit : iteratedDeriv 2 F (t : ℂ) = deriv (deriv F) (t : ℂ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [g'']
    rwa [hit]
  set M₂ : ℝ := 376 * c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j
  have hM₂_pos : 0 < M₂ := by
    dsimp [M₂]
    have : 0 < c_star ^ (-2 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have : 0 < X ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    positivity
  have hbd2_92 : ∀ t ∈ Icc (a - ρ) (a + ρ),
      |g'' t| ≤ 92 * c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j := fun t ht =>
    (Complex.abs_re_le_norm _).trans (hF2 (t : ℂ) (hmem_ball t ht))
  have hbd2_M₂ : ∀ t ∈ Icc (a - ρ) (a + ρ), |g'' t| ≤ M₂ := fun t ht => by
    refine (hbd2_92 t ht).trans ?_
    dsimp [M₂]
    have hpos : 0 ≤ c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg hX_pos.le _)) hb_pos.le
    nlinarith only [hpos]
  have hsub_s : Icc (a + δ - s) (a + δ + s) ⊆ Icc (a - ρ) (a + ρ) := fun t ht =>
    ⟨by dsimp [s] at ht; linarith only [ht.1, hδ0, hρ_pos],
      by dsimp [s] at ht; linarith only [ht.2, hδ_ρ, hρ_pos]⟩
  set v_j : ℝ := g (a + δ)
  have hv_nn : 0 ≤ v_j := hnn_s (a + δ) ⟨by linarith only [hs_pos], by linarith only [hs_pos]⟩
  have haδ_mem : a + δ ∈ Icc (a - ρ) (a + ρ) :=
    ⟨by linarith only [hδ0, hρ_pos], by linarith only [hδ_ρ, hρ_pos]⟩
  have hv_ub : v_j ≤ M₂ * s ^ 2 / 2 := by
    have hv46 : v_j ≤ 46 * X ^ (1 / 2 : ℝ) * b_j :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hF0 _ (hmem_ball _ haδ_mem)))
    have hMs2 : M₂ * s ^ 2 / 2 = 47 * X ^ (1 / 2 : ℝ) * b_j := by
      dsimp [M₂, s, ρ]
      have hc2 : c_star ^ (-2 : ℝ) * c_star ^ 2 = 1 := by
        rw [← Real.rpow_natCast c_star 2, ← Real.rpow_add hc_pos]
        norm_num
      have hX2 : X ^ (3 / 2 : ℝ) * (X ^ (-(1 / 2 : ℝ))) ^ 2 = X ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (X ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hX_pos.le,
          ← Real.rpow_add hX_pos]
        norm_num
      calc 376 * c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j * (1 / 2 * (c_star * X ^ (-(1 / 2 : ℝ)))) ^ 2 / 2
          = 47 * (c_star ^ (-2 : ℝ) * c_star ^ 2) *
              (X ^ (3 / 2 : ℝ) * (X ^ (-(1 / 2 : ℝ))) ^ 2) * b_j := by ring
        _ = 47 * X ^ (1 / 2 : ℝ) * b_j := by rw [hc2, hX2]; ring
    rw [hMs2]
    have hpos : 0 ≤ X ^ (1 / 2 : ℝ) * b_j :=
      mul_nonneg (Real.rpow_nonneg hX_pos.le _) hb_pos.le
    nlinarith only [hv46, hpos]
  have hLK := landau_kolmogorov_nonneg hs_pos hM₂_pos
    (fun t ht => hd1 t (hsub_s ht)) (fun t ht => hd2 t (hsub_s ht))
    (fun t ht => hbd2_M₂ t (hsub_s ht)) hnn_s hv_ub
  have hLK_simp : |g' (a + δ)| ≤ √752 * c_star ^ (-1 : ℝ) * X ^ (3 / 4 : ℝ) * √(b_j * v_j) := by
    have h2M : 2 * M₂ * v_j =
        (√752 * c_star ^ (-1 : ℝ) * X ^ (3 / 4 : ℝ)) ^ 2 * (b_j * v_j) := by
      dsimp [M₂]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        ← Real.rpow_natCast (c_star ^ (-1 : ℝ)) 2, ← Real.rpow_mul hc_pos.le,
        ← Real.rpow_natCast (X ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]
      norm_num
      ring
    rw [h2M, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by
        have := Real.rpow_pos_of_pos hc_pos (-1 : ℝ)
        have := Real.rpow_pos_of_pos hX_pos (3 / 4 : ℝ)
        positivity)] at hLK
    exact hLK
  -- Reality of `F(a)` and `F'(a)`
  have ha_mem : a ∈ Icc (a - ρ) (a + ρ) := ⟨by linarith only [hρ_pos], by linarith only [hρ_pos]⟩
  have hFa_im : (F (a : ℂ)).im = 0 := hReal a ha_mem
  have hFa_norm : ‖F (a : ℂ)‖ = |g a| := by
    have heq : F (a : ℂ) = ((g a : ℝ) : ℂ) := Complex.ext rfl (by simp [hFa_im])
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hdFa_im : (deriv F (a : ℂ)).im = 0 := by
    have hcomp : HasDerivAt (fun u : ℝ => F (u : ℂ)) (deriv F (a : ℂ)) a :=
      (hAn (a : ℂ) (hmem_ball a ha_mem)).differentiableAt.hasDerivAt.comp_ofReal
    have him_d : HasDerivAt (fun u : ℝ => (F (u : ℂ)).im) (deriv F (a : ℂ)).im a :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hcomp
    have hev0 : (fun u : ℝ => (F (u : ℂ)).im) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [Icc_mem_nhds (by linarith only [hρ_pos] : a - ρ < a)
        (by linarith only [hρ_pos] : a < a + ρ)] with u hu
      exact hReal u hu
    exact him_d.unique ((hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hev0)
  have hdFa_norm : ‖deriv F (a : ℂ)‖ = |g' a| := by
    have heq : deriv F (a : ℂ) = ((g' a : ℝ) : ℂ) := Complex.ext rfl (by simp [hdFa_im])
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  -- Back-shift from `a + δ` to `a`
  set M₉₂ : ℝ := 92 * c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j
  have hM₉₂_nn : 0 ≤ M₉₂ := by
    dsimp [M₉₂]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hc_pos.le _))
      (Real.rpow_nonneg hX_pos.le _)) hb_pos.le
  have hg'_diff : |g' a - g' (a + δ)| ≤ M₉₂ * δ := by
    have hsub_δ : Icc a (a + δ) ⊆ Icc (a - ρ) (a + ρ) := fun t ht =>
      ⟨by linarith only [ht.1, hρ_pos], by linarith only [ht.2, hδ_ρ, hρ_pos]⟩
    have hm := (convex_Icc a (a + δ)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd2 t (hsub_δ ht)).differentiableAt)
      (fun t ht => by
        rw [(hd2 t (hsub_δ ht)).deriv, Real.norm_eq_abs]
        exact hbd2_92 t (hsub_δ ht))
      ⟨le_rfl, by linarith only [hδ0]⟩ ⟨by linarith only [hδ0], le_rfl⟩
    simp only [Real.norm_eq_abs] at hm
    calc |g' a - g' (a + δ)| = |g' (a + δ) - g' a| := abs_sub_comm _ _
      _ ≤ M₉₂ * |(a + δ) - a| := hm
      _ = M₉₂ * δ := by rw [show (a + δ) - a = δ by ring, abs_of_nonneg hδ0]
  have hc_inv_le : c_star ^ (-1 : ℝ) ≤ (1 / 60 : ℝ) * c_star ^ (-2 : ℝ) := by
    rw [Real.rpow_neg_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_pos.le,
      Real.rpow_natCast]
    have hsq_pos : 0 < c_star ^ 2 := sq_pos_of_pos hc_pos
    calc c_star⁻¹ = c_star * (c_star ^ 2)⁻¹ := by field_simp [hc_pos.ne']
      _ ≤ (1 / 60 : ℝ) * (c_star ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hc_60 (inv_nonneg.mpr hsq_pos.le)
  have hsqrt752 : √752 ≤ 30 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)]; exact Real.sqrt_le_sqrt (by norm_num)
  set C₃ : ℝ := 422 * c_star ^ (-2 : ℝ)
  have hderiv_bound : ‖deriv F (a : ℂ)‖ ≤
      C₃ * (X ^ (3 / 4 : ℝ) * √(b_j * v_j) + δ * X ^ (3 / 2 : ℝ) * b_j) := by
    rw [hdFa_norm]
    have htri : |g' a| ≤ |g' (a + δ)| + |g' a - g' (a + δ)| := by
      simpa only [add_sub_cancel] using abs_add_le (g' (a + δ)) (g' a - g' (a + δ))
    have ht1 : √752 * c_star ^ (-1 : ℝ) ≤ C₃ := by
      dsimp [C₃]
      have h1 : √752 * c_star ^ (-1 : ℝ) ≤ 30 * ((1 / 60 : ℝ) * c_star ^ (-2 : ℝ)) :=
        mul_le_mul hsqrt752 hc_inv_le (Real.rpow_nonneg hc_pos.le _) (by norm_num)
      have hc2_nn : 0 ≤ c_star ^ (-2 : ℝ) := Real.rpow_nonneg hc_pos.le _
      linarith only [h1, hc2_nn]
    have ht1_mul : |g' (a + δ)| ≤ C₃ * (X ^ (3 / 4 : ℝ) * √(b_j * v_j)) := by
      refine hLK_simp.trans ?_
      have hpos : 0 ≤ X ^ (3 / 4 : ℝ) * √(b_j * v_j) :=
        mul_nonneg (Real.rpow_nonneg hX_pos.le _) (Real.sqrt_nonneg _)
      calc √752 * c_star ^ (-1 : ℝ) * X ^ (3 / 4 : ℝ) * √(b_j * v_j)
          = (√752 * c_star ^ (-1 : ℝ)) * (X ^ (3 / 4 : ℝ) * √(b_j * v_j)) := by ring
        _ ≤ C₃ * (X ^ (3 / 4 : ℝ) * √(b_j * v_j)) := mul_le_mul_of_nonneg_right ht1 hpos
    have ht2_mul : M₉₂ * δ ≤ C₃ * (δ * X ^ (3 / 2 : ℝ) * b_j) := by
      dsimp [M₉₂, C₃]
      have hpos : 0 ≤ c_star ^ (-2 : ℝ) * δ * X ^ (3 / 2 : ℝ) * b_j :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc_pos.le _) hδ0)
          (Real.rpow_nonneg hX_pos.le _)) hb_pos.le
      nlinarith only [hpos]
    linarith only [htri, ht1_mul, hg'_diff, ht2_mul]
  -- Value bound `‖F(a)‖ ≤ 2 v_j + C₃ δ² X^{3/2} b_j`
  have hval_bound : ‖F (a : ℂ)‖ ≤ 2 * v_j + C₃ * δ ^ 2 * X ^ (3 / 2 : ℝ) * b_j := by
    rw [hFa_norm]
    have htay := real_taylor2_bound haδ_mem hd1 hd2 hbd2_92 a ha_mem
    have hdiff_eq : a - (a + δ) = -δ := by ring
    rw [hdiff_eq, neg_sq] at htay
    have hga_tri : |g a| ≤ v_j + δ * |g' (a + δ)| + (M₉₂ / 2) * δ ^ 2 := by
      have h1 := abs_le.mp htay
      have h2 : |g' (a + δ) * (-δ)| = δ * |g' (a + δ)| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hδ0, mul_comm]
      have h3 := le_abs_self (g' (a + δ) * (-δ))
      have h4 := neg_le_abs (g' (a + δ) * (-δ))
      rw [h2] at h3 h4
      exact abs_le.mpr ⟨by linarith only [h1.1, hv_nn, h3, h4, hM₉₂_nn],
        by linarith only [h1.2, hv_nn, h3, h4]⟩
    have hamgm : δ * |g' (a + δ)| ≤
        (1 / 2 : ℝ) * v_j + 376 * c_star ^ (-2 : ℝ) * δ ^ 2 * X ^ (3 / 2 : ℝ) * b_j := by
      have h1 : δ * |g' (a + δ)| ≤ δ * √(2 * M₂ * v_j) :=
        mul_le_mul_of_nonneg_left hLK hδ0
      have h2 : δ * √(2 * M₂ * v_j) = √(v_j * (2 * δ ^ 2 * M₂)) := by
        nth_rewrite 1 [← Real.sqrt_sq hδ0]
        rw [← Real.sqrt_mul (sq_nonneg δ)]
        congr 1; ring
      have h3 := sqrt_mul_le_half_add hv_nn (show 0 ≤ 2 * δ ^ 2 * M₂ by positivity)
      have h4 : (1 / 2 : ℝ) * (v_j + 2 * δ ^ 2 * M₂) =
          (1 / 2 : ℝ) * v_j + 376 * c_star ^ (-2 : ℝ) * δ ^ 2 * X ^ (3 / 2 : ℝ) * b_j := by
        dsimp [M₂]; ring
      exact h1.trans ((le_of_eq h2).trans (h3.trans_eq h4))
    have hsum_coeff : (1 / 2 : ℝ) * v_j +
        376 * c_star ^ (-2 : ℝ) * δ ^ 2 * X ^ (3 / 2 : ℝ) * b_j + (M₉₂ / 2) * δ ^ 2 =
        (1 / 2 : ℝ) * v_j + C₃ * δ ^ 2 * X ^ (3 / 2 : ℝ) * b_j := by
      dsimp [M₉₂, C₃]; ring
    linarith only [hga_tri, hamgm, hsum_coeff, hv_nn]
  exact ⟨hderiv_bound, hval_bound⟩

/-- **Proposition `TE.0'`: `O(E^{1/6})` principal-part node sum `(teb:SR)`**
(`CFT/common/two_edge_bootstrap.tex`, eq. `(154)`, at `r_∞ = 0`): combining
`∑_{j ∈ S} X_j^{-1/2} v_j ≤ C_{S1} E` (`(teb:S1)`), `∑_{j ∈ S} b_j ≤ C_B` (`(teb:budget-sum)`),
and the per-node back-shift bounds `(teb:node-deriv)` over band nodes with `|a_j| ≤ 2 E^{-2/3}`
(`0 < E ≤ 1`, `0 ≤ δ ≤ E`) yields
`∑_{j ∈ S} (X_j^{-1/2} ‖F'(a_j)‖ + ‖F(a_j)‖) ≤ C_tot * E^{1/6}`. -/
theorem airy_node_sum_rate_sixth {F : ℂ → ℂ} {S : Finset ℕ}
    {c_star δ E C_S1 C_B : ℝ} {b : ℕ → ℝ}
    (hc_pos : 0 < c_star) (hE_pos : 0 < E) (hE_1 : E ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ_E : δ ≤ E)
    (hCS1 : 0 ≤ C_S1) (hCB : 0 ≤ C_B)
    (hS_range : ∀ j ∈ S, |airyZero j| ≤ 2 * E ^ (-(2 / 3 : ℝ)))
    (hb_nn : ∀ j ∈ S, 0 ≤ b j)
    (hv_nn : ∀ j ∈ S, 0 ≤ (F ((airyZero j + δ : ℝ) : ℂ)).re)
    (hS1 : ∑ j ∈ S, (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) *
        (F ((airyZero j + δ : ℝ) : ℂ)).re ≤ C_S1 * E)
    (hB_sum : ∑ j ∈ S, b j ≤ C_B)
    (hnode_bd : ∀ j ∈ S,
      let X := 1 + |airyZero j|
      let v_j := (F ((airyZero j + δ : ℝ) : ℂ)).re
      let C₃ := 422 * c_star ^ (-2 : ℝ)
      ‖deriv F (airyZero j : ℂ)‖ ≤
        C₃ * (X ^ (3 / 4 : ℝ) * √(b j * v_j) + δ * X ^ (3 / 2 : ℝ) * b j) ∧
      ‖F (airyZero j : ℂ)‖ ≤ 2 * v_j + C₃ * δ ^ 2 * X ^ (3 / 2 : ℝ) * b j) :
    ∑ j ∈ S, ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
        ‖F (airyZero j : ℂ)‖) ≤
      (422 * c_star ^ (-2 : ℝ) * ((1 / 2 : ℝ) * C_S1 + (9 / 2 : ℝ) * C_B + 3 * √3 * C_B) +
        2 * √3 * C_S1) * E ^ (1 / 6 : ℝ) := by
  set C₃ : ℝ := 422 * c_star ^ (-2 : ℝ)
  have hC₃_nn : 0 ≤ C₃ := by dsimp [C₃]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hc_pos.le _)
  set r : ℝ := E ^ (-(2 / 3 : ℝ))
  have hr_ge1 : 1 ≤ r := by
    dsimp [r]
    rw [Real.rpow_neg hE_pos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hE_pos _) |>.mpr
      (Real.rpow_le_one hE_pos.le hE_1 (by norm_num))
  have h1_2r : ∀ j ∈ S, 1 + |airyZero j| ≤ 3 * r := fun j hj => by
    have := hS_range j hj
    linarith only [this, hr_ge1]
  set t : ℝ := E ^ (5 / 6 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hE_pos _
  have hpt : ∀ j ∈ S,
      (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
        ‖F (airyZero j : ℂ)‖ ≤
      (C₃ * ((1 / 2 : ℝ) * t⁻¹) + 2 * √(3 * r)) *
        ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * (F ((airyZero j + δ : ℝ) : ℂ)).re) +
      C₃ * ((1 / 2 : ℝ) * t * (3 * r) + E * (3 * r) + E ^ 2 * (3 * r) ^ (3 / 2 : ℝ)) * b j := by
    intro j hj
    set X : ℝ := 1 + |airyZero j|
    have hX_pos : 0 < X := by dsimp [X]; linarith only [abs_nonneg (airyZero j)]
    have hX_le : X ≤ 3 * r := h1_2r j hj
    set v_j : ℝ := (F ((airyZero j + δ : ℝ) : ℂ)).re
    have hvj : 0 ≤ v_j := hv_nn j hj
    have hbj : 0 ≤ b j := hb_nn j hj
    obtain ⟨hd_bd, hv_bd⟩ := hnode_bd j hj
    have hX_mul1 : X ^ (-(1 / 2 : ℝ)) * X ^ (3 / 4 : ℝ) = X ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX_mul2 : X ^ (-(1 / 2 : ℝ)) * X ^ (3 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hd_scaled : X ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ ≤
        C₃ * (X ^ (1 / 4 : ℝ) * √(b j * v_j) + δ * X * b j) := by
      have h1 := mul_le_mul_of_nonneg_left hd_bd (Real.rpow_nonneg hX_pos.le (-(1 / 2 : ℝ)))
      have hrew : X ^ (-(1 / 2 : ℝ)) *
          (C₃ * (X ^ (3 / 4 : ℝ) * √(b j * v_j) + δ * X ^ (3 / 2 : ℝ) * b j)) =
          C₃ * ((X ^ (-(1 / 2 : ℝ)) * X ^ (3 / 4 : ℝ)) * √(b j * v_j) +
            δ * (X ^ (-(1 / 2 : ℝ)) * X ^ (3 / 2 : ℝ)) * b j) := by ring
      rwa [hrew, hX_mul1, hX_mul2] at h1
    have hamgm : X ^ (1 / 4 : ℝ) * √(b j * v_j) ≤
        (1 / 2 : ℝ) * (t⁻¹ * (X ^ (-(1 / 2 : ℝ)) * v_j) + t * (3 * r) * b j) := by
      set A_j : ℝ := X ^ (-(1 / 2 : ℝ)) * v_j
      set B_j : ℝ := X * b j
      have hAj_nn : 0 ≤ A_j := mul_nonneg (Real.rpow_nonneg hX_pos.le _) hvj
      have hBj_nn : 0 ≤ B_j := mul_nonneg hX_pos.le hbj
      have hprod_eq : X ^ (1 / 4 : ℝ) * √(b j * v_j) = √((t⁻¹ * A_j) * (t * B_j)) := by
        have hX14 : X ^ (1 / 4 : ℝ) = √(X ^ (1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; norm_num
        have hX_half : X ^ (1 / 2 : ℝ) * (b j * v_j) = (t⁻¹ * A_j) * (t * B_j) := by
          dsimp [A_j, B_j]
          have h1 : X ^ (-(1 / 2 : ℝ)) * X = X ^ (1 / 2 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one X]
            rw [← Real.rpow_add hX_pos]; norm_num
          calc X ^ (1 / 2 : ℝ) * (b j * v_j) = (X ^ (-(1 / 2 : ℝ)) * X) * (b j * v_j) := by rw [h1]
            _ = (t⁻¹ * (X ^ (-(1 / 2 : ℝ)) * v_j)) * (t * (X * b j)) := by
                field_simp [ht_pos.ne']
        rw [hX14, ← Real.sqrt_mul (Real.rpow_nonneg hX_pos.le _), hX_half]
      rw [hprod_eq]
      have h1 := sqrt_mul_le_half_add (mul_nonneg (inv_nonneg.mpr ht_pos.le) hAj_nn)
        (mul_nonneg ht_pos.le hBj_nn)
      have hBj_le : t * B_j ≤ t * (3 * r) * b j := by
        dsimp [B_j]
        have := mul_le_mul_of_nonneg_right hX_le hbj
        have := mul_le_mul_of_nonneg_left this ht_pos.le
        linarith only [this]
      linarith only [h1, hBj_le]
    have hδX : δ * X * b j ≤ E * (3 * r) * b j := by
      have h1 : δ * X ≤ E * (3 * r) := mul_le_mul hδ_E hX_le hX_pos.le hE_pos.le
      exact mul_le_mul_of_nonneg_right h1 hbj
    have hv_A : 2 * v_j ≤ 2 * √(3 * r) * (X ^ (-(1 / 2 : ℝ)) * v_j) := by
      have h1 : 1 ≤ √(3 * r) * X ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hX_pos.le, ← Real.sqrt_eq_rpow]
        have hsqX : 0 < √X := Real.sqrt_pos.mpr hX_pos
        exact (le_mul_inv_iff₀ hsqX).mpr (by rw [one_mul]; exact Real.sqrt_le_sqrt hX_le)
      calc 2 * v_j = 2 * (1 * v_j) := by ring
        _ ≤ 2 * ((√(3 * r) * X ^ (-(1 / 2 : ℝ))) * v_j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hvj) zero_le_two
        _ = 2 * √(3 * r) * (X ^ (-(1 / 2 : ℝ)) * v_j) := by ring
    have hδ2X : C₃ * δ ^ 2 * X ^ (3 / 2 : ℝ) * b j ≤
        C₃ * (E ^ 2 * (3 * r) ^ (3 / 2 : ℝ)) * b j := by
      have hδ2 : δ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hδ0 hδ_E 2
      have hX32 : X ^ (3 / 2 : ℝ) ≤ (3 * r) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hX_pos.le hX_le (by norm_num)
      have hmul := mul_le_mul hδ2 hX32 (Real.rpow_nonneg hX_pos.le _) (sq_nonneg E)
      have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hC₃_nn) hbj
      linarith only [hmul2]
    have hd_comb : X ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ ≤
        C₃ * ((1 / 2 : ℝ) * (t⁻¹ * (X ^ (-(1 / 2 : ℝ)) * v_j) + t * (3 * r) * b j) +
          E * (3 * r) * b j) :=
      hd_scaled.trans (mul_le_mul_of_nonneg_left (add_le_add hamgm hδX) hC₃_nn)
    linarith only [hd_comb, hv_bd, hv_A, hδ2X]
  have hsum_AB : ∑ j ∈ S, ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
        ‖F (airyZero j : ℂ)‖) ≤
      (C₃ * ((1 / 2 : ℝ) * t⁻¹) + 2 * √(3 * r)) * (C_S1 * E) +
      C₃ * ((1 / 2 : ℝ) * t * (3 * r) + E * (3 * r) + E ^ 2 * (3 * r) ^ (3 / 2 : ℝ)) * C_B := by
    calc ∑ j ∈ S, ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
          ‖F (airyZero j : ℂ)‖)
        ≤ ∑ j ∈ S, ((C₃ * ((1 / 2 : ℝ) * t⁻¹) + 2 * √(3 * r)) *
            ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * (F ((airyZero j + δ : ℝ) : ℂ)).re) +
          C₃ * ((1 / 2 : ℝ) * t * (3 * r) + E * (3 * r) + E ^ 2 * (3 * r) ^ (3 / 2 : ℝ)) * b j) :=
          Finset.sum_le_sum hpt
      _ = (C₃ * ((1 / 2 : ℝ) * t⁻¹) + 2 * √(3 * r)) *
            (∑ j ∈ S, (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * (F ((airyZero j + δ : ℝ) : ℂ)).re) +
          C₃ * ((1 / 2 : ℝ) * t * (3 * r) + E * (3 * r) + E ^ 2 * (3 * r) ^ (3 / 2 : ℝ)) *
            (∑ j ∈ S, b j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hS1 (by positivity))
          (mul_le_mul_of_nonneg_left hB_sum (by positivity))
  have he1 : t⁻¹ * E = E ^ (1 / 6 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_neg hE_pos.le]
    nth_rewrite 2 [← Real.rpow_one E]
    rw [← Real.rpow_add hE_pos]
    norm_num
  have he2 : √(3 * r) * E ≤ √3 * E ^ (1 / 6 : ℝ) := by
    dsimp [r]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (E ^ (-(2 / 3 : ℝ))),
      ← Real.rpow_mul hE_pos.le]
    have hmul_E : E ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) * E = E ^ (2 / 3 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one E]
      rw [← Real.rpow_add hE_pos]
      norm_num
    rw [mul_assoc, hmul_E]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)) (Real.sqrt_nonneg 3)
  have he3 : t * (3 * r) = 3 * E ^ (1 / 6 : ℝ) := by
    dsimp [t, r]
    calc E ^ (5 / 6 : ℝ) * (3 * E ^ (-(2 / 3 : ℝ)))
        = 3 * (E ^ (5 / 6 : ℝ) * E ^ (-(2 / 3 : ℝ))) := by ring
      _ = 3 * E ^ (1 / 6 : ℝ) := by rw [← Real.rpow_add hE_pos]; norm_num
  have he4 : E * (3 * r) ≤ 3 * E ^ (1 / 6 : ℝ) := by
    dsimp [r]
    have h1 : E * E ^ (-(2 / 3 : ℝ)) = E ^ (1 / 3 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one E]
      rw [← Real.rpow_add hE_pos]; norm_num
    calc E * (3 * E ^ (-(2 / 3 : ℝ))) = 3 * (E * E ^ (-(2 / 3 : ℝ))) := by ring
      _ = 3 * E ^ (1 / 3 : ℝ) := by rw [h1]
      _ ≤ 3 * E ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)) (by norm_num)
  have he5 : E ^ 2 * (3 * r) ^ (3 / 2 : ℝ) ≤ 3 * √3 * E ^ (1 / 6 : ℝ) := by
    dsimp [r]
    have h3_32 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) =
        (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num)]
      norm_num
    have hr_32 : (E ^ (-(2 / 3 : ℝ))) ^ (3 / 2 : ℝ) = E ^ (-1 : ℝ) := by
      rw [← Real.rpow_mul hE_pos.le]; norm_num
    have hE2_1 : E ^ 2 * E ^ (-1 : ℝ) = E := by
      rw [← Real.rpow_natCast E 2, ← Real.rpow_add hE_pos]; norm_num
    have hE_16 : E ≤ E ^ (1 / 6 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one E]
      exact Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)
    calc E ^ 2 * (3 * E ^ (-(2 / 3 : ℝ))) ^ (3 / 2 : ℝ)
        = E ^ 2 * ((3 : ℝ) ^ (3 / 2 : ℝ) * (E ^ (-(2 / 3 : ℝ))) ^ (3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hE_pos.le _)]
      _ = 3 * √3 * (E ^ 2 * E ^ (-1 : ℝ)) := by rw [h3_32, hr_32]; ring
      _ = 3 * √3 * E := by rw [hE2_1]
      _ ≤ 3 * √3 * E ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hE_16 (by positivity)
  have hpart1 : (C₃ * ((1 / 2 : ℝ) * t⁻¹) + 2 * √(3 * r)) * (C_S1 * E) ≤
      (C₃ * ((1 / 2 : ℝ) * C_S1) + 2 * √3 * C_S1) * E ^ (1 / 6 : ℝ) := by
    have hexpand : (C₃ * ((1 / 2 : ℝ) * t⁻¹) + 2 * √(3 * r)) * (C_S1 * E) =
        C₃ * (1 / 2 : ℝ) * C_S1 * (t⁻¹ * E) + 2 * C_S1 * (√(3 * r) * E) := by ring
    rw [hexpand, he1]
    have h2 : 2 * C_S1 * (√(3 * r) * E) ≤ 2 * C_S1 * (√3 * E ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    linarith only [h2]
  have hpart2 : C₃ * ((1 / 2 : ℝ) * t * (3 * r) + E * (3 * r) +
      E ^ 2 * (3 * r) ^ (3 / 2 : ℝ)) * C_B ≤
      C₃ * ((9 / 2 : ℝ) * C_B + 3 * √3 * C_B) * E ^ (1 / 6 : ℝ) := by
    have hinner : (1 / 2 : ℝ) * t * (3 * r) + E * (3 * r) + E ^ 2 * (3 * r) ^ (3 / 2 : ℝ) ≤
        ((9 / 2 : ℝ) + 3 * √3) * E ^ (1 / 6 : ℝ) := by
      have ht_half : (1 / 2 : ℝ) * t * (3 * r) = (3 / 2 : ℝ) * E ^ (1 / 6 : ℝ) := by
        calc (1 / 2 : ℝ) * t * (3 * r) = (1 / 2 : ℝ) * (t * (3 * r)) := by ring
          _ = (3 / 2 : ℝ) * E ^ (1 / 6 : ℝ) := by rw [he3]; ring
      linarith only [ht_half, he4, he5]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hC₃_nn) hCB
    linarith only [hmul]
  exact hsum_AB.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp [C₃]; ring))

/-! ### Guards -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.landau_kolmogorov_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms landau_kolmogorov_nonneg

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_node_deriv_backshift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_node_deriv_backshift

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_node_sum_rate_sixth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_node_sum_rate_sixth

end FormalResearch.ModularBootstrap.Rigidity
