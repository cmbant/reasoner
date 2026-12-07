module

public import FormalResearch.TwoEdgeBootstrap.Bootstrap

/-!
# Sign-Free Band-Moment Feedback and Near-Threshold Bootstrap (Theorem `TE.2(6)`)

Source: `CFT/common/two_edge_bootstrap.tex`, Theorem `TE.2` (`teb:bootstrap`), parts `(1)–(2)` and `(6)`
(proof near line 296).

At general chiral weight `(w, Q)`, the constant term `c₀*(w, Q)` can be nonnegative, so near-extremal
thresholds `u_T` need not be violators (`x̃ = u_T - a₁ > 0` may fail). Parts `(1)–(2)` of Theorem `TE.2`
depend neither on `x̃ > 0` (`BootstrapCore.hx_pos`) nor on the terminal slope bound (`P_theta_bound`).
This module factors out the sign-free band-moment feedback engine and proves the near-threshold node
estimate of `TE.2(6)` directly from the paper's proof:

* `BootstrapBandCore`: sign-free version of `BootstrapCore` (no `x_tilde`, `hx_pos`, `hx_ub`; requires
  `0 < ℓ` on the shift interval so `D₁ = 0` is admissible, matching `two_edge_bootstrap.tex` line 249).
* `teb_nearThreshold_node_estimate` and `teb_nearThreshold_shift_absorb`: the paper's near-threshold
  terminal-node lower bound `-r_∞ - C₁ (ℓ + K₁ c^{-1/3})` (`two_edge_bootstrap.tex` line 296) and its
  absorption into `-r_∞ - O(ℓ)` for the bootstrap shift `ℓ = λ₀ k₁ c^{-1/3}`.
* `teb_band_part1`, `teb_band_part2_of_part1`, `teb_band_feedback`: sign-free parts `(1)–(2)` of
  Theorem `TE.2` for any `BootstrapBandCore` with node lower bound `-Λ ℓ - Λ₀ c^{-1/3} - C_α R^{3/2} r_∞`. The paper now has `R r_∞` in place of `R^{3/2} r_∞`, which is stronger; the Lean form is weaker but sufficient.
* `BootstrapNearThresholdInstance`, `teb_bootstrap_nearThreshold`: Theorem `TE.2(6)` packaged with
  `hP_nodes_lb_nt` (`-(C₁ / w_*) (ℓ + K₁ c^{-1/3}) - C_α R^{3/2} r_∞ ≤ P_nodes k ℓ`).
* `bootstrapNearThresholdInstance_nonvacuous`: explicit witness for all `c ≥ 2` and `K₁ ≥ 0` with `D₁ = 0`.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.TwoEdgeBootstrap

open FormalResearch.Asymptotics

/-! ### Part 1: Near-Threshold Terminal-Node Estimate (`TE.2(6)`, proof near line 296) -/

section NearThresholdNodeEstimate

/-- **Near-threshold terminal-node estimate (`two_edge_bootstrap.tex`, `teb:bootstrap` (6), line 296)**:
if `φ : ℝ → ℝ` (representing `Re Ψ̃`) is differentiable on `[a₁ - 1, a₁ + 1]` with `|φ'| ≤ C₁`,
satisfies `φ(x) ≥ -r_∞` at `x = a₁ + ℓ` (when `a₁ + ℓ ≤ u_T`) and at `x = u_T` (when `u_T < a₁ + ℓ`),
and `a₁ - K₁ c^{-1/3} ≤ u_T` with `K₁ c^{-1/3} ≤ 1` and `0 ≤ ℓ ≤ 1`, then
`-r_∞ - C₁ (ℓ + K₁ c^{-1/3}) ≤ φ (a₁ + ℓ)`. No sign assumption on `u_T - a₁` is made. -/
theorem teb_nearThreshold_node_estimate {φ φ' : ℝ → ℝ} {a₁ u_T r_inf C₁ K₁ c ℓ : ℝ}
    (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hK₁ : 0 ≤ K₁)
    (hK₁_le : K₁ * c ^ (-(1 / 3 : ℝ)) ≤ 1)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_le : ℓ ≤ 1)
    (huT_lo : a₁ - K₁ * c ^ (-(1 / 3 : ℝ)) ≤ u_T)
    (hφ_le : a₁ + ℓ ≤ u_T → -r_inf ≤ φ (a₁ + ℓ))
    (hφ_uT : u_T < a₁ + ℓ → -r_inf ≤ φ u_T)
    (hdiff : ∀ x ∈ Set.Icc (a₁ - 1) (a₁ + 1), HasDerivAt φ (φ' x) x)
    (hder_bd : ∀ x ∈ Set.Icc (a₁ - 1) (a₁ + 1), |φ' x| ≤ C₁) :
    -r_inf - C₁ * (ℓ + K₁ * c ^ (-(1 / 3 : ℝ))) ≤ φ (a₁ + ℓ) := by
  by_cases hcase : a₁ + ℓ ≤ u_T
  · have hge := hφ_le hcase
    have hnonneg : 0 ≤ C₁ * (ℓ + K₁ * c ^ (-(1 / 3 : ℝ))) :=
      mul_nonneg hC₁ (add_nonneg hℓ_nn (mul_nonneg hK₁ (Real.rpow_nonneg hc.le _)))
    linarith
  · push Not at hcase
    have huT_ge : -r_inf ≤ φ u_T := hφ_uT hcase
    have hsub : Set.Icc u_T (a₁ + ℓ) ⊆ Set.Icc (a₁ - 1) (a₁ + 1) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨ξ, hξ_mem, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' hcase
      (fun x hx => (hdiff x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hdiff x (hsub (Set.Ioo_subset_Icc_self hx)))
    have hξ_bd : |φ' ξ| ≤ C₁ := hder_bd ξ (hsub (Set.Ioo_subset_Icc_self hξ_mem))
    have hpos : 0 < a₁ + ℓ - u_T := sub_pos.mpr hcase
    have hdiff_eq : φ (a₁ + ℓ) - φ u_T = φ' ξ * (a₁ + ℓ - u_T) := by
      have hne : a₁ + ℓ - u_T ≠ 0 := hpos.ne'
      rw [hmv]; field_simp [hne]
    have habs : |φ (a₁ + ℓ) - φ u_T| ≤ C₁ * (a₁ + ℓ - u_T) := by
      rw [hdiff_eq, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hξ_bd hpos.le
    have hstep : a₁ + ℓ - u_T ≤ ℓ + K₁ * c ^ (-(1 / 3 : ℝ)) := by linarith
    have hC_le : C₁ * (a₁ + ℓ - u_T) ≤ C₁ * (ℓ + K₁ * c ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hstep hC₁
    have hlo := (abs_le.mp habs).1
    linarith

/-- **Shift absorption (`two_edge_bootstrap.tex`, `teb:bootstrap` (6), line 296)**:
for the first bootstrap shift `ℓ = λ₀ k₁ c^{-1/3}` with `k₁ ≥ k₀ ≥ 1`, the near-threshold offset
`K₁ c^{-1/3}` is bounded by `(K₁ / (λ₀ k₀)) ℓ`, so `-r_∞ - C₁ (ℓ + K₁ c^{-1/3})` is absorbed into
`-r_∞ - C₁ (1 + K₁ / (λ₀ k₀)) ℓ = -r_∞ - O(ℓ)`. -/
lemma teb_nearThreshold_shift_absorb (P : BootstrapParams) {c K₁ C₁ r_inf : ℝ} {k₁ : ℕ}
    (hc : 0 < c) (hK₁ : 0 ≤ K₁) (hC₁ : 0 ≤ C₁) (hk₁ : P.k_0 ≤ k₁) :
    let ℓ := tebLambda0 P * (k₁ : ℝ) * c ^ (-(1 / 3 : ℝ))
    K₁ * c ^ (-(1 / 3 : ℝ)) ≤ (K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ℓ ∧
    -r_inf - C₁ * (1 + K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ℓ ≤
      -r_inf - C₁ * (ℓ + K₁ * c ^ (-(1 / 3 : ℝ))) := by
  intro ℓ
  have hlam : 0 < tebLambda0 P := tebLambda0_pos P
  have hk0 : (0 : ℝ) < (P.k_0 : ℝ) := Nat.cast_pos.mpr P.hk0
  have hden : 0 < tebLambda0 P * (P.k_0 : ℝ) := mul_pos hlam hk0
  have hk_le : (P.k_0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
  have hcm_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc.le _
  have h1 : K₁ * c ^ (-(1 / 3 : ℝ)) ≤ (K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ℓ := by
    dsimp [ℓ]
    have hmul : tebLambda0 P * (P.k_0 : ℝ) ≤ tebLambda0 P * (k₁ : ℝ) :=
      mul_le_mul_of_nonneg_left hk_le hlam.le
    calc K₁ * c ^ (-(1 / 3 : ℝ))
        = (K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ((tebLambda0 P * (P.k_0 : ℝ)) * c ^ (-(1 / 3 : ℝ))) := by
            field_simp [hden.ne']
      _ ≤ (K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ((tebLambda0 P * (k₁ : ℝ)) * c ^ (-(1 / 3 : ℝ))) := by
            gcongr
  refine ⟨h1, ?_⟩
  have h2 : C₁ * (ℓ + K₁ * c ^ (-(1 / 3 : ℝ))) ≤
      C₁ * (1 + K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ℓ := by
    have hadd : ℓ + K₁ * c ^ (-(1 / 3 : ℝ)) ≤ (1 + K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ℓ := by
      linarith
    calc C₁ * (ℓ + K₁ * c ^ (-(1 / 3 : ℝ)))
        ≤ C₁ * ((1 + K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ℓ) := mul_le_mul_of_nonneg_left hadd hC₁
      _ = C₁ * (1 + K₁ / (tebLambda0 P * (P.k_0 : ℝ))) * ℓ := by ring
  linarith

end NearThresholdNodeEstimate

/-! ### Part 2: Sign-Free `BootstrapBandCore` and Theorem `TE.2(1)–(2)` -/

section SignFreeBandCore

/-- Sign-free core for parts `(1)–(2)` of Theorem `TE.2` (`two_edge_bootstrap.tex`, `teb:bootstrap`):
identical to `BootstrapCore P` except that `x_tilde`, `hx_pos`, and `hx_ub` are omitted, and the
shift hypotheses `hP_le`, `hArc_cov`, `hI_line` carry `0 < ℓ` so that `P.D_1 = 0` is admissible
(matching `TE.2(6)`, paper line 249). -/
structure BootstrapBandCore (P : BootstrapParams) where
  c : ℝ
  R : ℝ
  a : ℝ
  B_1 : ℝ
  B_2 : ℝ
  L : ℝ
  r_inf : ℝ
  C_err : ℝ
  hc : 2 ≤ c
  ha_lb : P.b * c ^ (1 / 3 : ℝ) ≤ a
  ha_sq : a ^ 2 = R
  hR_ub : R ≤ 2 * P.b ^ 2 * c ^ (2 / 3 : ℝ) + 1
  hB1 : 0 ≤ B_1
  hB2 : 0 ≤ B_2
  hL_lb : 1 ≤ L
  hL_ub : L ≤ P.C_L * c ^ P.γ
  hr_inf_nn : 0 ≤ r_inf
  hr_inf_ub : r_inf ≤ P.C_0 * c ^ (1 / 3 : ℝ) * Real.exp (-P.κ * c)
  hC_err_nn : 0 ≤ C_err
  hC_err_ub : C_err ≤ P.C_0
  B_1k : ℕ → ℝ
  B_2' : ℕ → ℝ
  P_nodes : ℕ → ℝ → ℝ
  I_line : ℕ → ℝ → ℝ
  Arc_cov : ℕ → ℝ → ℝ
  Arc_unc : ℝ
  hB1k_nn : ∀ k : ℕ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 → 0 ≤ B_1k k
  hB2'_nn : ∀ k : ℕ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 → 0 ≤ B_2' k
  hB_sum : ∀ k : ℕ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 → B_1 + B_2 ≤ B_1k k + B_2' k
  hP_le : ∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 → 0 < ℓ →
    ℓ ∈ Set.Icc (P.D_1 * c ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
    P_nodes k ℓ ≤ I_line k ℓ + Arc_cov k ℓ + Arc_unc
  hArc_cov : ∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 → 0 < ℓ →
    ℓ ∈ Set.Icc (P.D_1 * c ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
    Arc_cov k ℓ ≤ P.C_a * L * a⁻¹ *
      ((2 : ℝ) ^ (k + 1) * Real.Gamma ((k : ℝ) + 1 / 2) *
        (Real.pi / (4 * ℓ * a)) ^ ((k : ℝ) + 1 / 2))
  hArc_unc : Arc_unc ≤ P.C_unc * c ^ (-(3 / 8 : ℝ))
  hI_line : ∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 → 0 < ℓ →
    ℓ ∈ Set.Icc (P.D_1 * c ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
    I_line k ℓ ≤ -(63 / 100 : ℝ) * B_1k k - B_2' k +
      P.C_a * ((k : ℝ) + 1) / R + R * r_inf + C_err * c * Real.exp (-P.κ * c)

/-- Every existing violator `BootstrapCore P` forgets `x_tilde` to give a `BootstrapBandCore P`. -/
def BootstrapCore.toBandCore {P : BootstrapParams} (I : BootstrapCore P) : BootstrapBandCore P where
  c := I.c
  R := I.R
  a := I.a
  B_1 := I.B_1
  B_2 := I.B_2
  L := I.L
  r_inf := I.r_inf
  C_err := I.C_err
  hc := I.hc
  ha_lb := I.ha_lb
  ha_sq := I.ha_sq
  hR_ub := I.hR_ub
  hB1 := I.hB1
  hB2 := I.hB2
  hL_lb := I.hL_lb
  hL_ub := I.hL_ub
  hr_inf_nn := I.hr_inf_nn
  hr_inf_ub := I.hr_inf_ub
  hC_err_nn := I.hC_err_nn
  hC_err_ub := I.hC_err_ub
  B_1k := I.B_1k
  B_2' := I.B_2'
  P_nodes := I.P_nodes
  I_line := I.I_line
  Arc_cov := I.Arc_cov
  Arc_unc := I.Arc_unc
  hB1k_nn := I.hB1k_nn
  hB2'_nn := I.hB2'_nn
  hB_sum := I.hB_sum
  hP_le := fun k ℓ hk0 hkR _ hℓ => I.hP_le k ℓ hk0 hkR hℓ
  hArc_cov := fun k ℓ hk0 hkR _ hℓ => I.hArc_cov k ℓ hk0 hkR hℓ
  hArc_unc := I.hArc_unc
  hI_line := fun k ℓ hk0 hkR _ hℓ => I.hI_line k ℓ hk0 hkR hℓ

/-- Explicit `C_X` constant for sign-free part `(1)` with node slope `Λ ≥ 0` and additive
`c^{-1/3}` node offset `Λ₀ ≥ 0` (at `Λ₀ = 0`, coincides with `tebCXOf P Λ`). -/
noncomputable def tebCXBand (P : BootstrapParams) (Λ Λ₀ : ℝ) : ℝ :=
  (100 / 63 : ℝ) * (Λ * tebLambda0 P * (P.k_0 : ℝ) + Λ₀ +
    2 * P.C_a * (P.k_0 : ℝ) / P.b ^ 2 + 4 * P.C_a / P.b + P.C_unc + 1)

lemma tebCXBand_zero_eq (P : BootstrapParams) (Λ : ℝ) :
    tebCXBand P Λ 0 = tebCXOf P Λ := by
  unfold tebCXBand tebCXOf; ring

lemma tebCXBand_pos (P : BootstrapParams) {Λ Λ₀ : ℝ} (hΛ : 0 ≤ Λ) (hΛ₀ : 0 ≤ Λ₀) :
    0 < tebCXBand P Λ Λ₀ := by
  unfold tebCXBand
  have hlam := (tebLambda0_pos P).le; have hCa := P.hCa; have hCunc := P.hCunc; have hb := P.hb
  positivity

/-- Explicit `C_*` and `L_♯` constants for sign-free part `(2)`. -/
noncomputable def tebCStarBand (P : BootstrapParams) (Λ Λ₀ : ℝ) : ℝ :=
  max 1 (P.C_fb * (tebCXBand P Λ Λ₀ + 1))

noncomputable def tebLSharpBand (P : BootstrapParams) (Λ Λ₀ : ℝ) : ℝ :=
  tebLogSharp (tebCStarBand P Λ Λ₀)

lemma one_le_tebLSharpBand (P : BootstrapParams) (Λ Λ₀ : ℝ) :
    1 ≤ tebLSharpBand P Λ Λ₀ :=
  one_le_tebLogSharp (le_max_left _ _)

private lemma band_R_ge (P : BootstrapParams) (I : BootstrapBandCore P) :
    P.b ^ 2 * I.c ^ (2 / 3 : ℝ) ≤ I.R := by
  have hc_nn : 0 ≤ I.c := by linarith [I.hc]
  have hnn : 0 ≤ P.b * I.c ^ (1 / 3 : ℝ) := mul_nonneg P.hb.le (Real.rpow_nonneg hc_nn _)
  have hsq : (P.b * I.c ^ (1 / 3 : ℝ)) ^ 2 ≤ I.a ^ 2 := by nlinarith [I.ha_lb]
  rw [I.ha_sq, mul_pow, ← Real.rpow_natCast (I.c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc_nn] at hsq
  norm_num at hsq; exact hsq

private lemma band_a_inv_le (P : BootstrapParams) (I : BootstrapBandCore P) :
    I.a⁻¹ ≤ P.b⁻¹ * I.c ^ (-(1 / 3 : ℝ)) := by
  have hc_pos : 0 < I.c := by linarith [I.hc]
  have hp : 0 < P.b * I.c ^ (1 / 3 : ℝ) := mul_pos P.hb (Real.rpow_pos_of_pos hc_pos _)
  calc I.a⁻¹ ≤ (P.b * I.c ^ (1 / 3 : ℝ))⁻¹ := inv_anti₀ hp I.ha_lb
    _ = P.b⁻¹ * I.c ^ (-(1 / 3 : ℝ)) := by rw [mul_inv, ← Real.rpow_neg hc_pos.le]

private lemma band_R_inv_le (P : BootstrapParams) (I : BootstrapBandCore P) :
    I.R⁻¹ ≤ (P.b ^ 2)⁻¹ * I.c ^ (-(1 / 3 : ℝ)) := by
  have hc1 : 1 ≤ I.c := by linarith [I.hc]
  have hc_pos : 0 < I.c := by linarith
  have hR_lb13 : P.b ^ 2 * I.c ^ (1 / 3 : ℝ) ≤ I.R :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num))
      (sq_nonneg P.b)).trans (band_R_ge P I)
  have hb := P.hb
  calc I.R⁻¹ ≤ (P.b ^ 2 * I.c ^ (1 / 3 : ℝ))⁻¹ := inv_anti₀ (by positivity) hR_lb13
    _ = (P.b ^ 2)⁻¹ * I.c ^ (-(1 / 3 : ℝ)) := by rw [mul_inv, ← Real.rpow_neg hc_pos.le]

private lemma band_Arc_unc_le (P : BootstrapParams) (I : BootstrapBandCore P) :
    I.Arc_unc ≤ P.C_unc * I.c ^ (-(1 / 3 : ℝ)) :=
  I.hArc_unc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [I.hc]) (by norm_num)) P.hCunc)

/-- **Sign-free Theorem `TE.2(1)`**: without `x_tilde > 0` or `P_theta_bound`, a `BootstrapBandCore`
with shifted-node lower bound `-Λ ℓ - Λ₀ c^{-1/3} - C_α R^{3/2} r_∞ ≤ P_nodes k ℓ` obeys
`B₁ + B₂ ≤ tebCXBand P Λ Λ₀ * (1 + log L) * c^{-1/3}` for `c ≥ tebC2 P`. The paper now has `R r_∞` in place of `R^{3/2} r_∞` (TE.6 error, stronger); the Lean form is weaker but sufficient. -/
theorem teb_band_part1 (P : BootstrapParams) (I : BootstrapBandCore P)
    (hc : tebC2 P ≤ I.c) {Λ Λ₀ : ℝ} (hΛ : 0 ≤ Λ) (hΛ₀ : 0 ≤ Λ₀)
    (hP_lb : ∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ I.R / 5 → 0 < ℓ →
      ℓ ∈ Set.Icc (P.D_1 * I.c ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
      -Λ * ℓ - Λ₀ * I.c ^ (-(1 / 3 : ℝ)) - P.C_α * I.R ^ (3 / 2 : ℝ) * I.r_inf ≤ I.P_nodes k ℓ) :
    I.B_1 + I.B_2 ≤ tebCXBand P Λ Λ₀ * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
  set k₁ := tebK1 P I.L
  set lam0 := tebLambda0 P
  set ℓ := lam0 * (k₁ : ℝ) * I.c ^ (-(1 / 3 : ℝ))
  have hc_pos : 0 < I.c := by linarith [I.hc]
  have h1log_ge1 : 1 ≤ 1 + Real.log I.L := by linarith [Real.log_nonneg I.hL_lb]
  obtain ⟨hℓ_mem, hk1_le_R5, h_exp_abs⟩ :=
    tebCThresh_spec P ((le_max_right (2 : ℝ) _).trans hc) I.hL_lb I.hL_ub (band_R_ge P I)
      I.hR_ub I.hr_inf_nn I.hr_inf_ub I.hC_err_ub
  have hk1_ge : P.k_0 ≤ k₁ := le_max_left _ _
  have hk1_pos : 1 ≤ k₁ := P.hk0.trans hk1_ge
  have hlam0_pos : 0 < lam0 := tebLambda0_pos P
  have hℓ_pos : 0 < ℓ :=
    mul_pos (mul_pos hlam0_pos (Nat.cast_pos.mpr hk1_pos)) (Real.rpow_pos_of_pos hc_pos _)
  have ha_pos : 0 < I.a := by
    have : 0 < P.b * I.c ^ (1 / 3 : ℝ) := mul_pos P.hb (Real.rpow_pos_of_pos hc_pos _)
    linarith [I.ha_lb]
  have hla : (Real.pi / 2) * (k₁ : ℝ) ≤ ℓ * I.a := by
    have hlam0_lb : Real.pi / (2 * P.b) ≤ lam0 := by
      dsimp [lam0, tebLambda0]
      split_ifs with h0
      · exact absurd h0 (Nat.ne_of_gt P.hk0)
      · exact le_max_left _ _
    have hc_inv : I.c ^ (-(1 / 3 : ℝ)) * I.c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero]
    have hlam_nn : 0 ≤ lam0 * (k₁ : ℝ) * I.c ^ (-(1 / 3 : ℝ)) := by positivity
    have hb_nn : 0 ≤ P.b * I.c ^ (1 / 3 : ℝ) := by have := P.hb; positivity
    calc (Real.pi / 2) * (k₁ : ℝ)
        = (Real.pi / (2 * P.b)) * (k₁ : ℝ) * (I.c ^ (-(1 / 3 : ℝ)) * I.c ^ (1 / 3 : ℝ)) * P.b := by
            rw [hc_inv]; field_simp [P.hb.ne']
      _ = (Real.pi / (2 * P.b)) * (k₁ : ℝ) * I.c ^ (-(1 / 3 : ℝ)) * (P.b * I.c ^ (1 / 3 : ℝ)) := by
            ring
      _ ≤ lam0 * (k₁ : ℝ) * I.c ^ (-(1 / 3 : ℝ)) * (P.b * I.c ^ (1 / 3 : ℝ)) := by gcongr
      _ ≤ lam0 * (k₁ : ℝ) * I.c ^ (-(1 / 3 : ℝ)) * I.a := mul_le_mul_of_nonneg_left I.ha_lb hlam_nn
  have hstir := teb_stirling_bound hk1_pos hℓ_pos ha_pos hla
  have hexp_k1 : Real.exp (-(k₁ : ℝ)) ≤ 1 / I.L := by
    have hlog_le : Real.log I.L ≤ (k₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right P.k_0 ⌈Real.log I.L⌉₊)
    calc Real.exp (-(k₁ : ℝ)) ≤ Real.exp (-Real.log I.L) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / I.L := by rw [Real.exp_neg, Real.exp_log (by linarith [I.hL_lb]), one_div]
  have hArc_cov_le : I.Arc_cov k₁ ℓ ≤ (4 * P.C_a / P.b) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
    have hCaL_nn : 0 ≤ P.C_a * I.L * I.a⁻¹ := by have := P.hCa; have := I.hL_lb; positivity
    have hL_pos : 0 < I.L := by linarith [I.hL_lb]
    have h4Ca_nn : 0 ≤ 4 * P.C_a := by linarith [P.hCa]
    calc I.Arc_cov k₁ ℓ
        ≤ P.C_a * I.L * I.a⁻¹ * (4 * Real.exp (-(k₁ : ℝ))) :=
          (I.hArc_cov k₁ ℓ hk1_ge hk1_le_R5 hℓ_pos hℓ_mem).trans (mul_le_mul_of_nonneg_left hstir hCaL_nn)
      _ ≤ P.C_a * I.L * I.a⁻¹ * (4 * (1 / I.L)) := by gcongr
      _ = 4 * P.C_a * I.a⁻¹ := by field_simp [hL_pos.ne']
      _ ≤ 4 * P.C_a * (P.b⁻¹ * I.c ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left (band_a_inv_le P I) h4Ca_nn
      _ = (4 * P.C_a / P.b) * 1 * I.c ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ (4 * P.C_a / P.b) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
          gcongr; exact div_nonneg (by linarith [P.hCa]) P.hb.le
  have hArc_unc_le : I.Arc_unc ≤ P.C_unc * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
    calc I.Arc_unc ≤ P.C_unc * 1 * I.c ^ (-(1 / 3 : ℝ)) := by
          simpa [mul_one] using band_Arc_unc_le P I
      _ ≤ P.C_unc * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by gcongr; exact P.hCunc
  have hk1_le_log : (k₁ : ℝ) ≤ (P.k_0 : ℝ) * (1 + Real.log I.L) := by
    have hk0_ge1 : (1 : ℝ) ≤ P.k_0 := by exact_mod_cast P.hk0
    have h1 : (P.k_0 : ℝ) ≤ (P.k_0 : ℝ) * (1 + Real.log I.L) :=
      le_mul_of_one_le_right (by positivity) h1log_ge1
    have h2 : (⌈Real.log I.L⌉₊ : ℝ) ≤ (P.k_0 : ℝ) * (1 + Real.log I.L) := by
      have hceil := Nat.ceil_lt_add_one (Real.log_nonneg I.hL_lb)
      nlinarith
    have hmax : (k₁ : ℝ) = max (P.k_0 : ℝ) (⌈Real.log I.L⌉₊ : ℝ) := by
      dsimp [k₁, tebK1]; push_cast [Nat.cast_max]; rfl
    rw [hmax]; exact max_le h1 h2
  have hLine_k_le : P.C_a * ((k₁ : ℝ) + 1) / I.R ≤
      (2 * P.C_a * (P.k_0 : ℝ) / P.b ^ 2) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
    have hk1_plus : (k₁ : ℝ) + 1 ≤ 2 * (P.k_0 : ℝ) * (1 + Real.log I.L) := by
      have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk1_pos
      linarith
    have hR_nn : 0 ≤ I.R⁻¹ := inv_nonneg.mpr (le_trans (by have := P.hb; positivity) (band_R_ge P I))
    have hCa_k_nn : 0 ≤ P.C_a * (2 * (P.k_0 : ℝ) * (1 + Real.log I.L)) := by have := P.hCa; positivity
    calc P.C_a * ((k₁ : ℝ) + 1) / I.R
        = P.C_a * ((k₁ : ℝ) + 1) * I.R⁻¹ := div_eq_mul_inv _ _
      _ ≤ P.C_a * (2 * (P.k_0 : ℝ) * (1 + Real.log I.L)) * I.R⁻¹ := by gcongr; exact P.hCa
      _ ≤ P.C_a * (2 * (P.k_0 : ℝ) * (1 + Real.log I.L)) * ((P.b ^ 2)⁻¹ * I.c ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (band_R_inv_le P I) hCa_k_nn
      _ = (2 * P.C_a * (P.k_0 : ℝ) / P.b ^ 2) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by ring
  have hLam_ell_le : Λ * ℓ ≤ (Λ * lam0 * (P.k_0 : ℝ)) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
    calc Λ * (lam0 * (k₁ : ℝ) * I.c ^ (-(1 / 3 : ℝ)))
        ≤ Λ * (lam0 * ((P.k_0 : ℝ) * (1 + Real.log I.L)) * I.c ^ (-(1 / 3 : ℝ))) := by gcongr
      _ = (Λ * lam0 * (P.k_0 : ℝ)) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by ring
  have hLam0_le : Λ₀ * I.c ^ (-(1 / 3 : ℝ)) ≤ Λ₀ * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
    calc Λ₀ * I.c ^ (-(1 / 3 : ℝ)) = Λ₀ * 1 * I.c ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ Λ₀ * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by gcongr
  have hexp_le : I.R * I.r_inf + I.C_err * I.c * Real.exp (-P.κ * I.c) +
      P.C_α * I.R ^ (3 / 2 : ℝ) * I.r_inf ≤ 1 * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by
    calc I.R * I.r_inf + I.C_err * I.c * Real.exp (-P.κ * I.c) + P.C_α * I.R ^ (3 / 2 : ℝ) * I.r_inf
        ≤ 1 * 1 * I.c ^ (-(1 / 3 : ℝ)) := by simpa only [one_mul] using h_exp_abs
      _ ≤ 1 * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by gcongr
  have hP_comb : (63 / 100 : ℝ) * I.B_1k k₁ + I.B_2' k₁ ≤
      Λ * ℓ + Λ₀ * I.c ^ (-(1 / 3 : ℝ)) + P.C_a * ((k₁ : ℝ) + 1) / I.R +
        (I.R * I.r_inf + I.C_err * I.c * Real.exp (-P.κ * I.c) + P.C_α * I.R ^ (3 / 2 : ℝ) * I.r_inf) +
        I.Arc_cov k₁ ℓ + I.Arc_unc := by
    linarith [hP_lb k₁ ℓ hk1_ge hk1_le_R5 hℓ_pos hℓ_mem, I.hP_le k₁ ℓ hk1_ge hk1_le_R5 hℓ_pos hℓ_mem,
      I.hI_line k₁ ℓ hk1_ge hk1_le_R5 hℓ_pos hℓ_mem]
  have hB_comb : (63 / 100 : ℝ) * (I.B_1 + I.B_2) ≤ (63 / 100 : ℝ) * I.B_1k k₁ + I.B_2' k₁ := by
    nlinarith [I.hB_sum k₁ hk1_ge hk1_le_R5, I.hB2'_nn k₁ hk1_ge hk1_le_R5]
  have h63 : (63 / 100 : ℝ) * (I.B_1 + I.B_2) ≤
      (Λ * lam0 * (P.k_0 : ℝ) + Λ₀ + 2 * P.C_a * (P.k_0 : ℝ) / P.b ^ 2 +
        4 * P.C_a / P.b + P.C_unc + 1) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by linarith
  calc I.B_1 + I.B_2
      = (100 / 63 : ℝ) * ((63 / 100 : ℝ) * (I.B_1 + I.B_2)) := by ring
    _ ≤ (100 / 63 : ℝ) * ((Λ * lam0 * (P.k_0 : ℝ) + Λ₀ + 2 * P.C_a * (P.k_0 : ℝ) / P.b ^ 2 +
          4 * P.C_a / P.b + P.C_unc + 1) * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left h63 (by norm_num)
    _ = tebCXBand P Λ Λ₀ * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)) := by unfold tebCXBand; ring

/-- **Sign-free Theorem `TE.2(2)`**: logarithmic closure from part `(1)` and `(B3)`. -/
theorem teb_band_part2_of_part1 (P : BootstrapParams) (I : BootstrapBandCore P)
    {C_X : ℝ} (h1 : I.B_1 + I.B_2 ≤ C_X * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ)))
    (hB3 : I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1)) :
    I.L ≤ tebLogSharp (max 1 (P.C_fb * (C_X + 1))) := by
  have hc_pos : 0 < I.c := by linarith [I.hc]
  have hc_cancel : I.c ^ (1 / 3 : ℝ) * I.c ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero]
  have hcB_le : I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) ≤ C_X * (1 + Real.log I.L) := by
    calc I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2)
        ≤ I.c ^ (1 / 3 : ℝ) * (C_X * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc_pos.le _)
      _ = C_X * (1 + Real.log I.L) * (I.c ^ (1 / 3 : ℝ) * I.c ^ (-(1 / 3 : ℝ))) := by ring
      _ = C_X * (1 + Real.log I.L) := by rw [hc_cancel, mul_one]
  have h1log : 1 ≤ 1 + Real.log I.L := by linarith [Real.log_nonneg I.hL_lb]
  have hL_log : I.L ≤ max 1 (P.C_fb * (C_X + 1)) * (1 + Real.log I.L) := by
    calc I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) := hB3
      _ ≤ P.C_fb * (C_X * (1 + Real.log I.L) + (1 + Real.log I.L)) := by
          gcongr; exact le_trans (by norm_num) P.hCfb
      _ = P.C_fb * (C_X + 1) * (1 + Real.log I.L) := by ring
      _ ≤ max 1 (P.C_fb * (C_X + 1)) * (1 + Real.log I.L) := by gcongr; exact le_max_right _ _
  exact log_bootstrap_bound (le_max_left _ _) I.hL_lb hL_log

/-- **Sign-free band-moment feedback (`teb:bootstrap` parts `(1)–(2)` without `hx_pos` or `P_theta_bound`)**:
gives part `(1)` unconditionally, and under `(B3)` gives both `L ≤ tebLSharpBand P Λ Λ₀` and the
closed `O(c^{-1/3})` band-moment bound `B₁ + B₂ ≤ C_X (1 + log L_♯) c^{-1/3}`. -/
theorem teb_band_feedback (P : BootstrapParams) (I : BootstrapBandCore P)
    (hc : tebC2 P ≤ I.c) {Λ Λ₀ : ℝ} (hΛ : 0 ≤ Λ) (hΛ₀ : 0 ≤ Λ₀)
    (hP_lb : ∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ I.R / 5 → 0 < ℓ →
      ℓ ∈ Set.Icc (P.D_1 * I.c ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
      -Λ * ℓ - Λ₀ * I.c ^ (-(1 / 3 : ℝ)) - P.C_α * I.R ^ (3 / 2 : ℝ) * I.r_inf ≤ I.P_nodes k ℓ) :
    (I.B_1 + I.B_2 ≤ tebCXBand P Λ Λ₀ * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ))) ∧
    (I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) →
      I.L ≤ tebLSharpBand P Λ Λ₀ ∧
      I.B_1 + I.B_2 ≤
        tebCXBand P Λ Λ₀ * (1 + Real.log (tebLSharpBand P Λ Λ₀)) * I.c ^ (-(1 / 3 : ℝ))) := by
  have h1 := teb_band_part1 P I hc hΛ hΛ₀ hP_lb
  refine ⟨h1, fun hB3 => ?_⟩
  have hL : I.L ≤ tebLSharpBand P Λ Λ₀ := teb_band_part2_of_part1 P I h1 hB3
  have hlog : Real.log I.L ≤ Real.log (tebLSharpBand P Λ Λ₀) :=
    Real.log_le_log (by linarith [I.hL_lb]) hL
  have hCX_nn := (tebCXBand_pos P hΛ hΛ₀).le
  have hc_nn : 0 ≤ I.c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith [I.hc]) _
  refine ⟨hL, h1.trans ?_⟩
  gcongr

end SignFreeBandCore

/-! ### Part 3: Packaged Near-Threshold Instance (`TE.2(6)`) and Non-Vacuity Witness -/

section NearThresholdInstance

/-- Near-threshold one-level bootstrap instance packaging `TE.2(6)` (`two_edge_bootstrap.tex`,
`teb:bootstrap` (6)): extends `BootstrapBandCore P` (no `hx_pos`, no `P_theta_bound`) with the
near-threshold shifted-node lower bound `-(C₁ / w_*) (ℓ + K₁ c^{-1/3}) - C_α R^{3/2} r_∞ ≤ P_nodes k ℓ`. The paper now has `R r_∞` in place of `R^{3/2} r_∞` (stronger); the Lean form is weaker but sufficient. -/
structure BootstrapNearThresholdInstance (P : BootstrapParams) (K₁ : ℝ)
    extends BootstrapBandCore P where
  hK₁ : 0 ≤ K₁
  hP_nodes_lb_nt : ∀ k : ℕ, ∀ ℓ : ℝ, P.k_0 ≤ k → (k : ℝ) ≤ R / 5 → 0 < ℓ →
    ℓ ∈ Set.Icc (P.D_1 * c ^ (-(1 / 3 : ℝ))) (min P.δ_star (min P.η_0 1)) →
    -(P.C_1 / P.w_star) * (ℓ + K₁ * c ^ (-(1 / 3 : ℝ))) - P.C_α * R ^ (3 / 2 : ℝ) * r_inf ≤
      P_nodes k ℓ

/-- Explicit `C_X`, `C_*`, `L_♯` constants for Theorem `TE.2(6)` (near-threshold one-level tests). -/
noncomputable def tebCXNearThreshold (P : BootstrapParams) (K₁ : ℝ) : ℝ :=
  tebCXBand P (P.C_1 / P.w_star) (P.C_1 * K₁ / P.w_star)

noncomputable def tebCStarNearThreshold (P : BootstrapParams) (K₁ : ℝ) : ℝ :=
  tebCStarBand P (P.C_1 / P.w_star) (P.C_1 * K₁ / P.w_star)

noncomputable def tebLSharpNearThreshold (P : BootstrapParams) (K₁ : ℝ) : ℝ :=
  tebLSharpBand P (P.C_1 / P.w_star) (P.C_1 * K₁ / P.w_star)

lemma tebCXNearThreshold_pos (P : BootstrapParams) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    0 < tebCXNearThreshold P K₁ :=
  tebCXBand_pos P (div_nonneg P.hC1.le P.hw_star.le)
    (div_nonneg (mul_nonneg P.hC1.le hK₁) P.hw_star.le)

lemma one_le_tebLSharpNearThreshold (P : BootstrapParams) (K₁ : ℝ) :
    1 ≤ tebLSharpNearThreshold P K₁ :=
  one_le_tebLSharpBand P _ _

/-- **Theorem `TE.2(6)` (`teb:bootstrap`, parts `(1)–(2)` for near-threshold one-level tests)**:
without any violator condition (`x̃ > 0`) or terminal slope bound, for `c ≥ tebC2 P`:
1. `B₁ + B₂ ≤ C_X(P, K₁) (1 + log L) c^{-1/3}`;
2. adding `(B3)`, `L ≤ L_♯(P, K₁)` and `B₁ + B₂ ≤ C_X(P, K₁) (1 + log L_♯(P, K₁)) c^{-1/3}`. -/
theorem teb_bootstrap_nearThreshold (P : BootstrapParams) {K₁ : ℝ}
    (I : BootstrapNearThresholdInstance P K₁) (hc : tebC2 P ≤ I.c) :
    (I.B_1 + I.B_2 ≤ tebCXNearThreshold P K₁ * (1 + Real.log I.L) * I.c ^ (-(1 / 3 : ℝ))) ∧
    (I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) →
      I.L ≤ tebLSharpNearThreshold P K₁ ∧
      I.B_1 + I.B_2 ≤
        tebCXNearThreshold P K₁ * (1 + Real.log (tebLSharpNearThreshold P K₁)) *
          I.c ^ (-(1 / 3 : ℝ))) := by
  refine teb_band_feedback P I.toBootstrapBandCore hc
    (div_nonneg P.hC1.le P.hw_star.le)
    (div_nonneg (mul_nonneg P.hC1.le I.hK₁) P.hw_star.le)
    (fun k ℓ hk0 hkR hℓ_pos hℓ_mem => ?_)
  have hrew : -(P.C_1 / P.w_star) * ℓ - P.C_1 * K₁ / P.w_star * I.c ^ (-(1 / 3 : ℝ)) -
        P.C_α * I.R ^ (3 / 2 : ℝ) * I.r_inf =
      -(P.C_1 / P.w_star) * (ℓ + K₁ * I.c ^ (-(1 / 3 : ℝ))) -
        P.C_α * I.R ^ (3 / 2 : ℝ) * I.r_inf := by ring
  rw [hrew]
  exact I.hP_nodes_lb_nt k ℓ hk0 hkR hℓ_pos hℓ_mem

/-- Non-vacuity witness for `BootstrapNearThresholdInstance` with `D₁ = 0`, for all `c ≥ 2` and `K₁ ≥ 0`. -/
theorem bootstrapNearThresholdInstance_nonvacuous :
    ∀ c : ℝ, 2 ≤ c → ∀ K₁ : ℝ, 0 ≤ K₁ →
      ∃ I : BootstrapNearThresholdInstance defaultBootstrapParams K₁,
        I.c = c ∧ I.L ≤ defaultBootstrapParams.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) := by
  intro c hc K₁ hK₁
  have hc_pos : 0 < c := by linarith
  let R : ℝ := c ^ (2 / 3 : ℝ)
  let a : ℝ := c ^ (1 / 3 : ℝ)
  refine ⟨{
    c := c, R := R, a := a, B_1 := 0, B_2 := 0, L := 1, r_inf := 0, C_err := 0
    hc := hc
    ha_lb := by simp [defaultBootstrapParams, a]
    ha_sq := by
      dsimp [a, R]
      rw [← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc_pos.le]; norm_num
    hR_ub := by dsimp [R, defaultBootstrapParams]; linarith [Real.rpow_nonneg hc_pos.le (2 / 3 : ℝ)]
    hB1 := le_rfl, hB2 := le_rfl, hL_lb := le_rfl
    hL_ub := by simp [defaultBootstrapParams]
    hr_inf_nn := le_rfl
    hr_inf_ub := by simp only [defaultBootstrapParams, one_mul, neg_mul]; positivity
    hC_err_nn := le_rfl, hC_err_ub := by simp [defaultBootstrapParams]
    B_1k := fun _ => 0, B_2' := fun _ => 0
    P_nodes := fun k _ => ((k : ℝ) + 1) / R
    I_line := fun k _ => ((k : ℝ) + 1) / R
    Arc_cov := fun _ _ => 0, Arc_unc := 0
    hB1k_nn := fun _ _ _ => le_rfl, hB2'_nn := fun _ _ _ => le_rfl
    hB_sum := fun _ _ _ => by norm_num
    hP_le := fun _ _ _ _ _ _ => by simp
    hArc_cov := fun k ℓ _ _ hℓ_pos _ => by
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hc_pos _
      have hgam_pos : 0 < Real.Gamma ((k : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hpow_nn : 0 ≤ (Real.pi / (4 * ℓ * a)) ^ ((k : ℝ) + 1 / 2) :=
        Real.rpow_nonneg (by positivity) _
      simp only [defaultBootstrapParams, mul_one]; positivity
    hArc_unc := by simp only [defaultBootstrapParams, one_mul]; positivity
    hI_line := fun k _ _ _ _ _ => by
      simp only [defaultBootstrapParams, mul_zero, zero_mul, sub_zero, zero_add, add_zero, one_mul]; rfl
    hK₁ := hK₁
    hP_nodes_lb_nt := fun k ℓ _ _ hℓ_pos _ => by
      have hR_pos : 0 < R := Real.rpow_pos_of_pos hc_pos _
      have hp_nn : 0 ≤ ((k : ℝ) + 1) / R := by positivity
      have hcm_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc_pos.le _
      simp only [defaultBootstrapParams, div_one, mul_zero, sub_zero]
      have h1 : 0 ≤ ℓ + K₁ * c ^ (-(1 / 3 : ℝ)) := add_nonneg hℓ_pos.le (mul_nonneg hK₁ hcm_nn)
      linarith
  }, rfl, by simp [defaultBootstrapParams]⟩

end NearThresholdInstance

/-! ### Verification Guards -/

/-- info: 'FormalResearch.TwoEdgeBootstrap.teb_nearThreshold_node_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.TwoEdgeBootstrap.teb_nearThreshold_node_estimate

/-- info: 'FormalResearch.TwoEdgeBootstrap.teb_nearThreshold_shift_absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.TwoEdgeBootstrap.teb_nearThreshold_shift_absorb

/-- info: 'FormalResearch.TwoEdgeBootstrap.teb_band_part1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.TwoEdgeBootstrap.teb_band_part1

/-- info: 'FormalResearch.TwoEdgeBootstrap.teb_band_part2_of_part1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.TwoEdgeBootstrap.teb_band_part2_of_part1

/-- info: 'FormalResearch.TwoEdgeBootstrap.teb_band_feedback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.TwoEdgeBootstrap.teb_band_feedback

/-- info: 'FormalResearch.TwoEdgeBootstrap.teb_bootstrap_nearThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.TwoEdgeBootstrap.teb_bootstrap_nearThreshold

/-- info: 'FormalResearch.TwoEdgeBootstrap.bootstrapNearThresholdInstance_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.TwoEdgeBootstrap.bootstrapNearThresholdInstance_nonvacuous

end FormalResearch.TwoEdgeBootstrap
