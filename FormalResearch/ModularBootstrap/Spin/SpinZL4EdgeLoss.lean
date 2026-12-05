module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxSlope

/-!
# SPIN-Z Part L (L7b): the integrated edge loss of Lemma L.4(b)(iii)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
case (b)(iii), lines ~527-615.  The Bromwich edge coordinate `u_A = u(s; A)` is `eq:K2` of
`spinning_integer_exact_slope.tex`, in Lean `edgeU (AOf κ Δ) s` (`SpinZEnclosures`).

## What is proved here

* (b) `tanh_le_half_coth`, `sinh_pi_btOf_le_one`: for `0 ≤ κ ≤ κ_*` and `Δ ≥ 0`,
  `b_t ≤ ξ_*` (exact: `κ_*/4 = ξ_*²`), so `sinh(π b_t) ≤ 1`, hence `tanh(π b_t) ≤ ½ coth(π b_t)`
  (equivalent to `sinh² ≤ 1`).
* (a) `hasDerivAt_edgeU`: for `κ > 2Δ`, `∂_κ u_A = (1/8) tanh(π u_A) tanh(π b_t)/b_t`
  (`edgeUDeriv`).  Derivation: `sinh(π u_A) = √((1+A)/2) sinh(π u_0)` with `A = sinh²(π b_t)`.
* The monotone increment bound `edgeU_increment`: for `κ₁ ≤ κ₂` in `[0.24, κ_*]`,
  `0 ≤ u_A(κ₂) - u_A(κ₁) ≤ (1/16) tanh(π u_0(s)) (G κ₂ - G κ₁)`, `G = boxWeightInt Δ`.
  It uses `tanh(π u_A) ≤ tanh(π u_0)` (since `u_A ≤ u_0`, as `A ≤ 1`).
* (d) `lEdgeB_eq_bL`: for `u ≥ 0`, `0 < Δ' ≤ 0.072`, the component-defined `b_L = lEdgeB` equals the
  principal root `bL` (both square to `(u+i/2)²+Δ'`, both have positive imaginary part); hence
  `lEdgeTheta = arg b_L - π/2 = arctan(-p_L/v_L)` (`lEdgeTheta_eq_arg_bL`, `lEdgeTheta_eq_bL_arctan`),
  and `lEdgeD` is the paper's `D(u, θ)` with the principal `b_L`.
* (c) `edgeLoss_envelope_inG`: the edge functional `Ed κ = (2/π) ∫_0^1 max(E_raw(u_A(κ,s)), W(s) - γ)
  + shift(s) ds`, with `E_raw = sSup_i (Rv_i - ρ_i D(u, θ_i))` (`edgeEnv`), satisfies
  `EdgeLossInG Ed (boxWeightInt Δ) (Y/8)` whenever `(2/π)∫ lEdgeC·W·tanh(π u_0) ≤ Y`.
  The pointwise input is `lEdgeD_envelope_lipschitz` (`|E(u) - E(u')| ≤ 2 W C_Δ |u - u'|`).
  The constants `Y = 70(4Δ' + (4/3)√Δ')` (`K.4`(2), `Δ' ≤ 0.0038`) and
  `Y = 0.38(4·0.925 + (4/3)·9.25)` (`K.4`(3)) give `Y/8 < 9/10` (`edge_lam_K42`, `edge_lam_K43`).

## Named inputs (hypotheses, not Lean axioms)

* The Bromwich data `Rv s i = Re Q(q_i; -i/s)`, `ρ_i`, `θ_i`, the envelope `W(s) = W_abs(s)` and
  `shift(s) = -Δ' Re h(-i/s)` are arguments, with the paper's bounds `Rv ≤ W`, `ρ ≥ 0`, `∃ ρ_i = 0,
  Rv_i ≥ -W` (the choice `ρ_q = 0`), `W ≥ 0` on `[0,1]`.
* `hWint`: integrability in `s` of `lEdgeC·W·tanh(π u_0)` (the paper's "integrable Wiener bound").
* `hInt`: integrability in `s` of the edge integrand at each `κ` (measurability of the supremum over
  the Bromwich parameters is not formalised).
* `hY`: the `K.4` enclosure bound on `(2/π)∫ lEdgeC·W·tanh(π u_0)` (the paper's numerical constants).

Not formalised: the Bromwich rescaling `r̃ ↦ ρ_q` of `edgeQuad`/`qEdge` (`SpinZEnclosures`).  The paper's
`E_raw` is stated in the `A`-independent coordinate `ρ_q`, which is the one used here.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Part (b): `sinh(π b_t) ≤ 1` and `tanh(π b_t) ≤ ½ coth(π b_t)` -/

lemma btOf_nonneg' (κ Δ : ℝ) : 0 ≤ btOf κ Δ := Real.sqrt_nonneg _

/-- `b_t ≤ ξ_*` for `0 ≤ κ ≤ κ_*`, `Δ ≥ 0`, since `κ_*/4 = ξ_*²`. -/
lemma edgeBtOf_le_xiStar {κ Δ : ℝ} (hκ0 : 0 ≤ κ) (hΔ : 0 ≤ Δ) (hκ : κ ≤ kappaStar) :
    btOf κ Δ ≤ xiStar := by
  have h1 : max 0 (κ - 2 * Δ) ≤ κ := max_le hκ0 (by linarith)
  have hk : κ ≤ 4 * xiStar ^ 2 := hκ
  have h2 : max 0 (κ - 2 * Δ) / 4 ≤ xiStar ^ 2 := by linarith
  unfold btOf
  calc √(max 0 (κ - 2 * Δ) / 4) ≤ √(xiStar ^ 2) := Real.sqrt_le_sqrt h2
    _ = xiStar := Real.sqrt_sq xiStar_pos.le

/-- `sinh(π b_t) ≤ 1` on `0 ≤ κ ≤ κ_*`, `Δ ≥ 0`: the exact bound `π ξ_* = arsinh 1`. -/
lemma sinh_pi_btOf_le_one {κ Δ : ℝ} (hκ0 : 0 ≤ κ) (hΔ : 0 ≤ Δ) (hκ : κ ≤ kappaStar) :
    Real.sinh (π * btOf κ Δ) ≤ 1 := by
  have hpi : π * xiStar = Real.arsinh 1 := by
    unfold xiStar; field_simp
  calc Real.sinh (π * btOf κ Δ) ≤ Real.sinh (π * xiStar) :=
        Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left (edgeBtOf_le_xiStar hκ0 hΔ hκ) Real.pi_pos.le)
    _ = 1 := by rw [hpi, Real.sinh_arsinh]

/-- `tanh x ≤ ½ coth x` for `0 < x` with `sinh x ≤ 1` (equivalent to `sinh² x ≤ 1`). -/
lemma tanh_le_half_coth {x : ℝ} (hx : 0 < x) (hs : Real.sinh x ≤ 1) :
    Real.tanh x ≤ 1 / 2 * (Real.cosh x / Real.sinh x) := by
  have hsp : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hcs : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := Real.cosh_sq x
  have hrw : 1 / 2 * (Real.cosh x / Real.sinh x) = Real.cosh x / (2 * Real.sinh x) := by ring
  rw [Real.tanh_eq_sinh_div_cosh, hrw, div_le_div_iff₀ hc (by positivity)]
  nlinarith [hcs, hs, hsp]

lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

/-- `tanh x = sinh x / √(1 + sinh² x)`. -/
lemma tanh_eq_sinh_div_sqrt (x : ℝ) :
    Real.tanh x = Real.sinh x / √(1 + Real.sinh x ^ 2) := by
  have h : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by rw [Real.cosh_sq]; ring
  rw [Real.tanh_eq_sinh_div_cosh, h, Real.sqrt_sq (Real.cosh_pos x).le]

/-- `w / √(1 + w²)` is nondecreasing on `w ≥ 0`. -/
lemma div_sqrt_one_add_sq_mono {w W : ℝ} (h0 : 0 ≤ w) (hw : w ≤ W) :
    w / √(1 + w ^ 2) ≤ W / √(1 + W ^ 2) := by
  have hW0 : 0 ≤ W := h0.trans hw
  have hp : 0 < √(1 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hq : 0 < √(1 + W ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ hp hq]
  have hl : 0 ≤ w * √(1 + W ^ 2) := mul_nonneg h0 hq.le
  have hr : 0 ≤ W * √(1 + w ^ 2) := mul_nonneg hW0 hp.le
  refine (pow_le_pow_iff_left₀ hl hr two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul hw hw h0 hW0]

/-! ### Part (a): the `κ`-derivative of the edge coordinate `u_A` -/

lemma edgePi_mul_div (x : ℝ) : π * (x / π) = x := by
  field_simp

/-- `π u(s; A) = arsinh(√((1+A)/2) sinh(π u_0(s)))` (`eq:K2`). -/
lemma pi_mul_edgeU (A s : ℝ) :
    π * edgeU A s = Real.arsinh (√((1 + A) / 2) * Real.sinh (π * edgeU0 s)) := by
  unfold edgeU
  exact edgePi_mul_div _

lemma sinh_pi_edgeU0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Real.sinh (π * edgeU0 s) := by
  have h : π * edgeU0 s = Real.arsinh (√2 * s / √(1 - s ^ 2)) := by
    unfold edgeU0; exact edgePi_mul_div _
  rw [h, Real.sinh_arsinh]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs) (Real.sqrt_nonneg _)

/-- `tanh(π u(s; A)) = w/√(1+w²)` with `w = √((1+A)/2) sinh(π u_0(s))`. -/
lemma tanh_pi_edgeU (A s : ℝ) :
    Real.tanh (π * edgeU A s) =
      √((1 + A) / 2) * Real.sinh (π * edgeU0 s) /
        √(1 + (√((1 + A) / 2) * Real.sinh (π * edgeU0 s)) ^ 2) := by
  rw [pi_mul_edgeU, Real.tanh_arsinh]

lemma tanh_pi_edgeU_nonneg (A s : ℝ) (hS : 0 ≤ Real.sinh (π * edgeU0 s)) :
    0 ≤ Real.tanh (π * edgeU A s) := by
  rw [tanh_pi_edgeU]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hS) (Real.sqrt_nonneg _)

/-- `b_t(·, Δ)` has derivative `1/(8 b_t)` at `κ > 2Δ`. -/
lemma edge_hasDerivAt_btOf {κ Δ : ℝ} (h : 2 * Δ < κ) :
    HasDerivAt (fun k => btOf k Δ) (1 / (8 * btOf κ Δ)) κ := by
  have hpos : 0 < (κ - 2 * Δ) / 4 := by linarith
  have hf : HasDerivAt (fun k : ℝ => (k - 2 * Δ) / 4) (1 / 4) κ := by
    have := ((hasDerivAt_id κ).sub_const (2 * Δ)).div_const 4
    simpa using this
  have hs := hf.sqrt hpos.ne'
  have hev : (fun k => btOf k Δ) =ᶠ[𝓝 κ] (fun k => √((k - 2 * Δ) / 4)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show κ ∈ Ioi (2 * Δ) from h)] with k hk
    unfold btOf
    rw [max_eq_right (by linarith [show 2 * Δ < k from hk])]
  have hb : btOf κ Δ = √((κ - 2 * Δ) / 4) := by
    unfold btOf; rw [max_eq_right (by linarith)]
  refine (hs.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : 0 < √((κ - 2 * Δ) / 4) := Real.sqrt_pos.2 hpos
  rw [hb]
  field_simp
  norm_num

/-- Algebra of the derivative: with `2R² = c²`, the two sides agree. -/
lemma edgeDeriv_alg {R S Q s c b p : ℝ} (hR : 0 < R) (hQ : 0 < Q) (hs : 0 < s) (hc : 0 < c)
    (hb : 0 < b) (hp : 0 < p) (hRc : 2 * R ^ 2 = c ^ 2) :
    Q⁻¹ * (2 * (s * (c * (p * (1 / (8 * b))))) / 2 / (2 * R) * S) / p =
      1 / 8 * (R * S / Q) * (s / c) / b := by
  have hR' := hR.ne'
  have hQ' := hQ.ne'
  have hb' := hb.ne'
  have hc' := hc.ne'
  have hp' := hp.ne'
  have e1 : Q⁻¹ * (2 * (s * (c * (p * (1 / (8 * b))))) / 2 / (2 * R) * S) / p =
      Q⁻¹ * (s * c * S / (16 * b * R)) := by
    field_simp
    ring
  have e2 : 1 / 8 * (R * S / Q) * (s / c) / b = Q⁻¹ * (R * S * s / (8 * c * b)) := by
    field_simp
  have key : s * c * S / (16 * b * R) = R * S * s / (8 * c * b) := by
    rw [div_eq_div_iff (mul_pos (mul_pos (by norm_num) hb) hR).ne' (mul_pos (mul_pos (by norm_num) hc) hb).ne']
    linear_combination (-8 * s * S * b) * hRc
  rw [e1, e2, key]

/-- The `κ`-derivative of `u_A` (`spinnotes:L4`(b)(iii): `∂_κ̃ u_A = (1/8) tanh(π u_A) tanh(π b_t)/b_t`). -/
noncomputable def edgeUDeriv (Δ s κ : ℝ) : ℝ :=
  1 / 8 * Real.tanh (π * edgeU (AOf κ Δ) s) * Real.tanh (π * btOf κ Δ) / btOf κ Δ

/-- **Part (a)** (`spinnotes:L4`(b)(iii), the derivative of the edge coordinate):
for `κ > 2Δ`, `∂_κ u_A = (1/8) tanh(π u_A) tanh(π b_t)/b_t`, with `u_A = edgeU (AOf κ Δ) s`. -/
theorem hasDerivAt_edgeU {Δ s κ : ℝ} (h : 2 * Δ < κ) :
    HasDerivAt (fun k => edgeU (AOf k Δ) s) (edgeUDeriv Δ s κ) κ := by
  have hb0 : 0 < btOf κ Δ := boxBtOf_pos h
  have hb := edge_hasDerivAt_btOf h
  have hsh : HasDerivAt (fun k => Real.sinh (π * btOf k Δ))
      (Real.cosh (π * btOf κ Δ) * (π * (1 / (8 * btOf κ Δ)))) κ :=
    (hb.const_mul π).sinh
  have hA : HasDerivAt (fun k => AOf k Δ)
      (2 * (Real.sinh (π * btOf κ Δ) * (Real.cosh (π * btOf κ Δ) * (π * (1 / (8 * btOf κ Δ)))))) κ := by
    have hfun : (fun k => AOf k Δ) = fun k => Real.sinh (π * btOf k Δ) * Real.sinh (π * btOf k Δ) := by
      funext k; unfold AOf; ring
    rw [hfun]
    have := hsh.mul hsh
    convert this using 1
    ring
  have hA1 : 0 < (1 + AOf κ Δ) / 2 := by unfold AOf; positivity
  have hR : HasDerivAt (fun k => √((1 + AOf k Δ) / 2))
      (2 * (Real.sinh (π * btOf κ Δ) * (Real.cosh (π * btOf κ Δ) * (π * (1 / (8 * btOf κ Δ))))) / 2 /
        (2 * √((1 + AOf κ Δ) / 2))) κ :=
    ((hA.const_add 1).div_const 2).sqrt hA1.ne'
  have hu := (Real.hasDerivAt_arsinh (√((1 + AOf κ Δ) / 2) * Real.sinh (π * edgeU0 s))).comp κ
    (hR.mul_const (Real.sinh (π * edgeU0 s)))
  have hfun : (fun k => edgeU (AOf k Δ) s) =
      fun k => Real.arsinh (√((1 + AOf k Δ) / 2) * Real.sinh (π * edgeU0 s)) / π := by
    funext k; unfold edgeU; rfl
  rw [hfun]
  refine (hu.div_const π).congr_deriv ?_
  unfold edgeUDeriv
  rw [tanh_pi_edgeU, Real.tanh_eq_sinh_div_cosh (π * btOf κ Δ)]
  have hRpos : 0 < √((1 + AOf κ Δ) / 2) := Real.sqrt_pos.2 hA1
  have hRc : 2 * (√((1 + AOf κ Δ) / 2)) ^ 2 = Real.cosh (π * btOf κ Δ) ^ 2 := by
    rw [Real.sq_sqrt hA1.le, Real.cosh_sq]
    unfold AOf; ring
  have hsp : 0 < Real.sinh (π * btOf κ Δ) := Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hb0)
  exact edgeDeriv_alg hRpos (Real.sqrt_pos.2 (by positivity)) hsp (Real.cosh_pos _)
    hb0 Real.pi_pos hRc

lemma edgeUDeriv_nonneg {Δ s κ : ℝ} (h : 2 * Δ < κ) (hS : 0 ≤ Real.sinh (π * edgeU0 s)) :
    0 ≤ edgeUDeriv Δ s κ := by
  unfold edgeUDeriv
  have hb0 := boxBtOf_pos h
  have hTA := tanh_pi_edgeU_nonneg (AOf κ Δ) s hS
  have hTb := tanh_nonneg_of_nonneg (mul_nonneg Real.pi_pos.le hb0.le)
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hTA) hTb) hb0.le

/-- `u_A ≤ u_0`: `A ≤ 1` (`sinh(π b_t) ≤ 1`), so `tanh(π u_A) ≤ tanh(π u_0)`. -/
lemma tanh_pi_edgeU_le {Δ s κ : ℝ} (hΔ0 : 0 ≤ Δ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ kappaStar)
    (hS : 0 ≤ Real.sinh (π * edgeU0 s)) :
    Real.tanh (π * edgeU (AOf κ Δ) s) ≤ Real.tanh (π * edgeU0 s) := by
  have hs1 : Real.sinh (π * btOf κ Δ) ≤ 1 := sinh_pi_btOf_le_one hκ0 hΔ0 hκ
  have hsp : 0 ≤ Real.sinh (π * btOf κ Δ) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg Real.pi_pos.le (btOf_nonneg' _ _))
  have hA1 : AOf κ Δ ≤ 1 := by
    unfold AOf; nlinarith
  have hR1 : √((1 + AOf κ Δ) / 2) ≤ 1 := by
    calc √((1 + AOf κ Δ) / 2) ≤ √1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hw : √((1 + AOf κ Δ) / 2) * Real.sinh (π * edgeU0 s) ≤ Real.sinh (π * edgeU0 s) :=
    mul_le_of_le_one_left hS hR1
  have hw0 : 0 ≤ √((1 + AOf κ Δ) / 2) * Real.sinh (π * edgeU0 s) :=
    mul_nonneg (Real.sqrt_nonneg _) hS
  rw [tanh_pi_edgeU, tanh_eq_sinh_div_sqrt (π * edgeU0 s)]
  exact div_sqrt_one_add_sq_mono hw0 hw

/-- `E ≥ 0` side: `u_A` bounds of the derivative, `(1/8)tanh(πu_A)tanh(πb_t)/b_t ≤ (1/16) tanh(πu_0) coth(πb_t)/b_t`. -/
lemma edgeUDeriv_le_boxWeight {Δ s κ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 0.072)
    (hS : 0 ≤ Real.sinh (π * edgeU0 s)) (hκ : κ ∈ Icc kLo kappaStar) :
    edgeUDeriv Δ s κ ≤ 1 / 16 * Real.tanh (π * edgeU0 s) * boxWeight κ Δ := by
  have hκL : kLo ≤ κ := hκ.1
  have hκ0 : 0 ≤ κ := by unfold kLo at hκL; linarith
  have hκ2 : 2 * Δ < κ := by unfold kLo at hκL; linarith
  have hb0 := boxBtOf_pos hκ2
  have hTA := tanh_pi_edgeU_le hΔ0 hκ0 hκ.2 hS
  have hTA0 := tanh_pi_edgeU_nonneg (AOf κ Δ) s hS
  have hTb := tanh_le_half_coth (x := π * btOf κ Δ) (mul_pos Real.pi_pos hb0)
    (sinh_pi_btOf_le_one hκ0 hΔ0 hκ.2)
  have hTb0 := tanh_nonneg_of_nonneg (mul_nonneg Real.pi_pos.le hb0.le)
  have hT00 : 0 ≤ Real.tanh (π * edgeU0 s) := by
    rw [tanh_eq_sinh_div_sqrt]; exact div_nonneg hS (Real.sqrt_nonneg _)
  have key : Real.tanh (π * edgeU (AOf κ Δ) s) * Real.tanh (π * btOf κ Δ) ≤
      Real.tanh (π * edgeU0 s) * (1 / 2 * (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ))) :=
    mul_le_mul hTA hTb hTb0 hT00
  unfold edgeUDeriv boxWeight
  calc 1 / 8 * Real.tanh (π * edgeU (AOf κ Δ) s) * Real.tanh (π * btOf κ Δ) / btOf κ Δ
      = (1 / 8 * (Real.tanh (π * edgeU (AOf κ Δ) s) * Real.tanh (π * btOf κ Δ))) / btOf κ Δ := by
        ring
    _ ≤ (1 / 8 * (Real.tanh (π * edgeU0 s) * (1 / 2 * (Real.cosh (π * btOf κ Δ) /
          Real.sinh (π * btOf κ Δ))))) / btOf κ Δ :=
        div_le_div_of_nonneg_right (by linarith) hb0.le
    _ = 1 / 16 * Real.tanh (π * edgeU0 s) * (Real.cosh (π * btOf κ Δ) /
          Real.sinh (π * btOf κ Δ) / btOf κ Δ) := by ring

/-- **Monotone increment of `u_A`** (`spinnotes:L4`(b)(iii)): on `[0.24, κ_*]`,
`0 ≤ u_A(κ₂) - u_A(κ₁) ≤ (1/16) tanh(π u_0(s)) (G κ₂ - G κ₁)`, `G = boxWeightInt Δ`. -/
theorem edgeU_increment {Δ s : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 0.072)
    (hS : 0 ≤ Real.sinh (π * edgeU0 s)) {k1 k2 : ℝ} (hk1 : k1 ∈ Icc kLo kappaStar)
    (hk2 : k2 ∈ Icc kLo kappaStar) (h12 : k1 ≤ k2) :
    0 ≤ edgeU (AOf k2 Δ) s - edgeU (AOf k1 Δ) s ∧
      edgeU (AOf k2 Δ) s - edgeU (AOf k1 Δ) s ≤
        1 / 16 * Real.tanh (π * edgeU0 s) * (boxWeightInt Δ k2 - boxWeightInt Δ k1) := by
  have hK : ∀ k ∈ Icc kLo kappaStar, 2 * Δ < k := fun k hk => by
    have := hk.1; unfold kLo at this; linarith
  have hK3 : ∀ k ∈ Icc kLo kappaStar, 3 / 20 < k := fun k hk => by
    have := hk.1; unfold kLo at this; linarith
  have hmono : MonotoneOn (fun k => edgeU (AOf k Δ) s) (Icc kLo kappaStar) :=
    monotoneOn_of_hasDerivAt_nonneg (f' := fun k => edgeUDeriv Δ s k)
      (fun k hk => hasDerivAt_edgeU (hK k hk))
      (fun k hk => edgeUDeriv_nonneg (hK k hk) hS)
  have hcmp : MonotoneOn
      (fun k => 1 / 16 * Real.tanh (π * edgeU0 s) * boxWeightInt Δ k - edgeU (AOf k Δ) s)
      (Icc kLo kappaStar) := by
    refine monotoneOn_of_hasDerivAt_nonneg
      (f' := fun k => 1 / 16 * Real.tanh (π * edgeU0 s) * boxWeight k Δ - edgeUDeriv Δ s k) ?_ ?_
    · intro k hk
      exact ((hasDerivAt_boxWeightInt hΔ (hK3 k hk)).const_mul _).sub (hasDerivAt_edgeU (hK k hk))
    · intro k hk
      have := edgeUDeriv_le_boxWeight hΔ0 hΔ hS hk
      linarith
  have h1 := hmono hk1 hk2 h12
  have h2 := hcmp hk1 hk2 h12
  dsimp only at h1 h2
  constructor
  · linarith
  · linarith

/-! ### Part (c): the integrated edge loss -/

/-- The raw edge envelope `E(u) = sup_i (Rv_i - ρ_i D(u, θ_i))` (`spinnotes:L4`(b)(iii)), with the
`u`-free score `Rv_i = Re Q(q_i; -i/s)` and the Bromwich data `(ρ_i, θ_i)` (`ρ_q`, `θ`). -/
noncomputable def edgeEnv (Δ : ℝ) {ι : Type*} (Rv ρ θ : ι → ℝ) (u : ℝ) : ℝ :=
  sSup (range fun i => Rv i - ρ i * lEdgeD Δ u (θ i))

/-- The edge integrand `max(E_raw(u_A), W_abs - γ) + shift` at `(κ, s)` (`spinnotes:L4`(b)(iii)). -/
noncomputable def edgeIntegrand (Δ : ℝ) {ι : Type*} (Rv : ℝ → ι → ℝ) (ρ θ : ι → ℝ)
    (W shift : ℝ → ℝ) (κ s : ℝ) : ℝ :=
  max (edgeEnv Δ (Rv s) ρ θ (edgeU (AOf κ Δ) s)) (W s - gammaK) + shift s

/-- The edge functional `Ed(κ) = (2/π) ∫_0^1 edgeIntegrand(κ, s) ds` (`spinnotes:L4`(b)(iii)). -/
noncomputable def edgeLossFun (Δ : ℝ) {ι : Type*} (Rv : ℝ → ι → ℝ) (ρ θ : ι → ℝ)
    (W shift : ℝ → ℝ) (κ : ℝ) : ℝ :=
  2 / π * ∫ s in (0 : ℝ)..1, edgeIntegrand Δ Rv ρ θ W shift κ s

lemma lEdgeD_nonneg' {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u θ : ℝ) : 0 ≤ lEdgeD Δ u θ := by
  unfold lEdgeD
  have h1 := lEdge_alpha1_pos hΔ hΔ1 u
  have h2 : 0 ≤ lEdgeAlpha2 Δ u := by unfold lEdgeAlpha2 lEdgeR; positivity
  nlinarith [mul_nonneg h2 (sq_nonneg (Real.sin (θ - lEdgeTheta Δ u)))]

/-- The envelope `edgeEnv` is the least upper bound of its family. -/
lemma edgeEnv_isLUB {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {ι : Type*} {Rv ρ θ : ι → ℝ}
    {W : ℝ} (hR : ∀ i, Rv i ≤ W) (hρ : ∀ i, 0 ≤ ρ i) (h0 : ∃ i, ρ i = 0 ∧ -W ≤ Rv i)
    (u : ℝ) : IsLUB (range fun i => Rv i - ρ i * lEdgeD Δ u (θ i)) (edgeEnv Δ Rv ρ θ u) := by
  obtain ⟨i0, -, -⟩ := h0
  have hne : (range fun i => Rv i - ρ i * lEdgeD Δ u (θ i)).Nonempty := ⟨_, i0, rfl⟩
  have hbdd : BddAbove (range fun i => Rv i - ρ i * lEdgeD Δ u (θ i)) := by
    refine ⟨W, ?_⟩
    rintro _ ⟨i, rfl⟩
    have h1 := mul_nonneg (hρ i) (lEdgeD_nonneg' hΔ hΔ1 u (θ i))
    linarith [hR i]
  exact isLUB_csSup hne hbdd

/-- Pointwise Lipschitz bound of the raw envelope (`lEdgeD_envelope_lipschitz`). -/
lemma edgeEnv_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {ι : Type*} {Rv ρ θ : ι → ℝ}
    {W : ℝ} (hW : 0 ≤ W) (hR : ∀ i, Rv i ≤ W) (hρ : ∀ i, 0 ≤ ρ i)
    (h0 : ∃ i, ρ i = 0 ∧ -W ≤ Rv i) (u u' : ℝ) :
    |edgeEnv Δ Rv ρ θ u - edgeEnv Δ Rv ρ θ u'| ≤ 2 * W * lEdgeC Δ * |u - u'| :=
  lEdgeD_envelope_lipschitz hΔ hΔ1 hW hR hρ (edgeEnv_isLUB hΔ hΔ1 hR hρ h0 u)
    (edgeEnv_isLUB hΔ hΔ1 hR hρ h0 u') h0

/-- **Part (c)** (`spinnotes:L4`(b)(iii), integrated over `s`): for `0 < Δ ≤ 0.072`, the edge
functional `Ed` of `edgeLossFun` loses at most `Y/8` times the `G`-increment, where
`(2/π) ∫_0^1 lEdgeC·W·tanh(π u_0) ≤ Y`.  Inputs: the Bromwich data and the envelope bounds, and the
integrability hypotheses `hWint`, `hInt` (named in the module header). -/
theorem edgeLoss_envelope_inG {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {ι : Type*}
    {Rv : ℝ → ι → ℝ} {ρ θ : ι → ℝ} {W shift : ℝ → ℝ}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, Rv s i ≤ W s)
    (hρ : ∀ i, 0 ≤ ρ i)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i, ρ i = 0 ∧ -W s ≤ Rv s i)
    (hWint : IntervalIntegrable (fun s => lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) volume 0 1)
    (hInt : ∀ κ ∈ Icc kLo kappaStar,
      IntervalIntegrable (fun s => edgeIntegrand Δ Rv ρ θ W shift κ s) volume 0 1)
    {Y : ℝ} (hY : 2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s) ≤ Y) :
    EdgeLossInG (edgeLossFun Δ Rv ρ θ W shift) (boxWeightInt Δ) (Y / 8) := by
  intro k1 hk1 k2 hk2 h12
  have hΔ0 : 0 ≤ Δ := hΔ.le
  have hG : 0 ≤ boxWeightInt Δ k2 - boxWeightInt Δ k1 :=
    sub_nonneg.2 (boxWeightInt_monotoneOn hΔ1 hk1 hk2 h12)
  set G := boxWeightInt Δ k2 - boxWeightInt Δ k1 with hGdef
  -- pointwise bound of the integrand difference
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s‖ ≤
        G / 8 * (lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) := by
    intro s hs
    rw [Real.norm_eq_abs]
    have hS := sinh_pi_edgeU0_nonneg hs.1
    have hWs := hW s hs
    have hu := edgeU_increment hΔ0 hΔ1 hS hk1 hk2 h12
    have hmax : |edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s| ≤
        |edgeEnv Δ (Rv s) ρ θ (edgeU (AOf k2 Δ) s) - edgeEnv Δ (Rv s) ρ θ (edgeU (AOf k1 Δ) s)| := by
      unfold edgeIntegrand
      rw [show max (edgeEnv Δ (Rv s) ρ θ (edgeU (AOf k2 Δ) s)) (W s - gammaK) + shift s -
          (max (edgeEnv Δ (Rv s) ρ θ (edgeU (AOf k1 Δ) s)) (W s - gammaK) + shift s) =
          max (edgeEnv Δ (Rv s) ρ θ (edgeU (AOf k2 Δ) s)) (W s - gammaK) -
          max (edgeEnv Δ (Rv s) ρ θ (edgeU (AOf k1 Δ) s)) (W s - gammaK) by ring]
      exact abs_max_sub_max_le_abs _ _ _
    have hlip := edgeEnv_sub_le (θ := θ) hΔ hΔ1 hWs (hR s hs) hρ (h0 s hs)
      (edgeU (AOf k2 Δ) s) (edgeU (AOf k1 Δ) s)
    rw [abs_of_nonneg hu.1] at hlip
    have hWC : 0 ≤ 2 * W s * lEdgeC Δ := by
      unfold lEdgeC; have : 0 ≤ 4 / (3 * √Δ) := by positivity
      nlinarith
    calc |edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s|
        ≤ _ := hmax
      _ ≤ 2 * W s * lEdgeC Δ * (edgeU (AOf k2 Δ) s - edgeU (AOf k1 Δ) s) := hlip
      _ ≤ 2 * W s * lEdgeC Δ *
            (1 / 16 * Real.tanh (π * edgeU0 s) * (boxWeightInt Δ k2 - boxWeightInt Δ k1)) :=
          mul_le_mul_of_nonneg_left hu.2 hWC
      _ = G / 8 * (lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) := by rw [hGdef]; ring
  -- integrate over s
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      (edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s)‖ ≤
      G / 8 * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (f := fun s =>
        edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s)
      (g := fun s => G / 8 * (lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)))
      zero_le_one
      (ae_of_all _ (fun s hs => hpt s ⟨hs.1.le, hs.2⟩))
      (hWint.const_mul (G / 8))
    rw [intervalIntegral.integral_const_mul] at hbd
    exact hbd
  have hdiff : edgeLossFun Δ Rv ρ θ W shift k2 - edgeLossFun Δ Rv ρ θ W shift k1 =
      2 / π * ∫ s in (0 : ℝ)..1,
        (edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s) := by
    unfold edgeLossFun
    rw [intervalIntegral.integral_sub (hInt k2 hk2) (hInt k1 hk1), mul_sub]
  have hpos : 0 < 2 / π := by positivity
  have habs : |edgeLossFun Δ Rv ρ θ W shift k2 - edgeLossFun Δ Rv ρ θ W shift k1| ≤
      G / 8 * Y := by
    rw [hdiff, abs_mul, abs_of_pos hpos]
    have h1 : |∫ s in (0 : ℝ)..1,
        (edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s)| ≤
        G / 8 * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s) := by
      simpa [Real.norm_eq_abs] using hint_le
    have h2 : 2 / π * |∫ s in (0 : ℝ)..1,
        (edgeIntegrand Δ Rv ρ θ W shift k2 s - edgeIntegrand Δ Rv ρ θ W shift k1 s)| ≤
        2 / π * (G / 8 * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) :=
      mul_le_mul_of_nonneg_left h1 hpos.le
    have h3 : 2 / π * (G / 8 * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) =
        G / 8 * (2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) := by ring
    have h4 : G / 8 * (2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) ≤
        G / 8 * Y := mul_le_mul_of_nonneg_left hY (by linarith)
    linarith
  have hb := abs_le.1 habs
  have : Y / 8 * (boxWeightInt Δ k2 - boxWeightInt Δ k1) = G / 8 * Y := by rw [hGdef]; ring
  linarith [hb.1]

/-! ### The numerical constants and the conclusion `lam < 9/10` -/

/-- `K.4`(2): `Y = 70(4Δ' + (4/3)√Δ')` with `Δ' ≤ 0.0038` gives `Y/8 < 9/10`. -/
lemma edge_lam_K42 {Δ : ℝ} (h : Δ ≤ 0.0038) : 70 * (4 * Δ + 4 / 3 * √Δ) / 8 < 9 / 10 :=
  lt_of_lt_of_eq (edge_losses_lt_gain h).1 (by norm_num)

/-- `K.4`(3): `Y = 0.38(4·0.925 + (4/3)·9.25)`, so `Y/8 < 9/10` on `Δ' ∈ [0.0038, 0.072]`. -/
lemma edge_lam_K43 :
    (0.38 : ℝ) * (4 * 0.925 + 4 / 3 * 9.25) / 8 < 9 / 10 :=
  lt_trans edge_loss_k4c.1 (by norm_num)

/-! ### Item (b) on the stated range, and item (d): the principal root `bL` -/

/-- `tanh(π b_t) ≤ ½ coth(π b_t)` on `κ ∈ [0.24, κ_*]`, `0 ≤ Δ ≤ 0.072` (`spinnotes:L4`(b)). -/
lemma tanh_pi_btOf_le_half_coth {κ Δ : ℝ} (hκ : κ ∈ Icc kLo kappaStar) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ 0.072) :
    Real.tanh (π * btOf κ Δ) ≤ 1 / 2 * (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ)) := by
  have hκL : kLo ≤ κ := hκ.1
  have hκ0 : 0 ≤ κ := by unfold kLo at hκL; linarith
  have hκ2 : 2 * Δ < κ := by unfold kLo at hκL; linarith
  exact tanh_le_half_coth (mul_pos Real.pi_pos (boxBtOf_pos hκ2))
    (sinh_pi_btOf_le_one hκ0 hΔ0 hκ.2)

/-- `(bL u Δ)² = (u + i/2)² + Δ` for the principal root `bL = csqrt`. -/
lemma bL_sq_eq (u Δ : ℝ) : bL u Δ ^ 2 = ((u : ℂ) + Complex.I / 2) ^ 2 + (Δ : ℂ) := by
  unfold bL csqrt
  have h := Complex.cpow_nat_inv_pow (((u : ℂ) + Complex.I / 2) ^ 2 + (Δ : ℂ)) (n := 2) (by norm_num)
  rw [show ((2 : ℕ) : ℂ)⁻¹ = (1 / 2 : ℂ) by norm_num] at h
  exact h

/-- **Item (d)** (bridge): for `u ≥ 0`, `0 < Δ' ≤ 0.072`, the component-defined `b_L = lEdgeB` of
`SpinZL4Edge` is the principal root `bL` of `SpinZEnclosures` (both square to `(u+i/2)²+Δ'` and have
positive imaginary part, and `w₁ + w₂` cannot vanish). -/
lemma lEdgeB_eq_bL {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {u : ℝ} (hu : 0 ≤ u) :
    lEdgeB Δ u = bL u Δ := by
  have h1 := lEdgeB_sq hΔ hΔ1 u
  have h2 := bL_sq_eq u Δ
  have hi1 : 0 < (lEdgeB Δ u).im := lEdgeV_pos hΔ hΔ1 u
  have hi2 : 0 < (bL u Δ).im := bL_im_pos (u := u) (Δ := Δ) hu (by linarith)
  have hfac : (lEdgeB Δ u - bL u Δ) * (lEdgeB Δ u + bL u Δ) = 0 := by
    have : (lEdgeB Δ u - bL u Δ) * (lEdgeB Δ u + bL u Δ) =
        lEdgeB Δ u ^ 2 - bL u Δ ^ 2 := by ring
    rw [this, h1, h2, sub_self]
  rcases mul_eq_zero.1 hfac with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.zero_im] at this
    linarith

/-- The paper's angle `θ_* = arg b_L - π/2` (principal root) is `lEdgeTheta`, for `u ≥ 0`. -/
lemma lEdgeTheta_eq_arg_bL {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {u : ℝ} (hu : 0 ≤ u) :
    lEdgeTheta Δ u = Complex.arg (bL u Δ) - π / 2 := by
  unfold lEdgeTheta
  rw [lEdgeB_eq_bL hΔ hΔ1 hu]

/-- The angle `θ_* = arg b_L - π/2` of `lEdgeD` equals `arctan(-p_L/v_L)` for the principal root,
the angle in the paper's `D(u, θ)` and in `edgeQuad`. -/
lemma lEdgeTheta_eq_bL_arctan {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {u : ℝ} (hu : 0 ≤ u) :
    lEdgeTheta Δ u = Real.arctan (-(bL u Δ).re / (bL u Δ).im) := by
  have hb := lEdgeB_eq_bL hΔ hΔ1 hu
  have hv := lEdgeV_pos hΔ hΔ1 u
  have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
  have hre : (bL u Δ).re = u / (2 * lEdgeV Δ u) := by rw [← hb]; rfl
  have him : (bL u Δ).im = lEdgeV Δ u := by rw [← hb]; rfl
  rw [lEdgeTheta_eq_neg_arctan hΔ hΔ1 u, hre, him, ← Real.arctan_neg]
  congr 1
  rw [← hsq]
  field_simp

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_edgeU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_edgeU

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tanh_le_half_coth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tanh_le_half_coth

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.sinh_pi_btOf_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.sinh_pi_btOf_le_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edgeU_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edgeU_increment

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edgeLoss_envelope_inG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edgeLoss_envelope_inG

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeB_eq_bL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeB_eq_bL

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeTheta_eq_arg_bL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lEdgeTheta_eq_arg_bL

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tanh_pi_btOf_le_half_coth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tanh_pi_btOf_le_half_coth

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edge_lam_K42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edge_lam_K42

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edge_lam_K43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edge_lam_K43

end FormalResearch.ModularBootstrap.Spin.SpinZ
