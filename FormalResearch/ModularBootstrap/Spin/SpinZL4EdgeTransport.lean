module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4EdgeInt
public import FormalResearch.ModularBootstrap.Spin.SpinZK4Clamp

/-!
# SPIN-Z Part L (L7d): transport of an edge majorant from `κ_*` to `κ'` (Lemma L.4(b)(iii))

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
Part I against `dν_V`, case (b)(iii) "Edge" (lines ~532-612): "If `M(u') ≥ E_raw(u', Δ')` is a pointwise
upper bound at the reference point, the same argument gives `E_raw(u, Δ') ≤ α M(u') + (1-α) W_abs`.
This transports a witness bound."

The enclosure `IsEdgeMaj F κ_* Δ Em` of `SpinZEnclosures` is a pointwise bound over the Bromwich
parameters `(r̃, θ)`; the paper's `A`-independent coordinate is `ρ_q = ((u²+1/4)/v_L) r̃`.  This module

* `edgeQuad_eq_lEdgeD`: `edgeQuad u Δ r θ = -ρ_q D(u, θ)` with `D = lEdgeD` of `SpinZL4Edge` (the bridge
  that `SpinZL4BoxSlope` listed as not yet done: `b_L` principal, `ρ_q` vs `r̃`);
* `qEdge_eq_of_rho`: `qEdge u Δ r θ` depends only on `ρ_q` and `θ`;
* `isEdgeMaj_transport`: an edge majorant `Em` of a family `F` at `κ_*` yields the edge majorant
  `Em + 2 W C_{Δ'} (u_*(s) - u_{κ'}(s))` at every `κ' ∈ [0.24, κ_*]` (`W = F.edgeW`, `‖F.edgeP s q‖ ≤ W`
  on `‖q‖ ≤ 1`, `0 < Δ ≤ 0.072`): `e^{-C|u-u'|} D(u) ≤ D(u')` and `Re P ≤ W`;
* `edgeShift_le`: the shift `u_*(s) - u_{κ'}(s) ≤ (1/16) tanh(π u_0(s)) (G(κ_*) - G(κ'))`
  (`edgeU_increment`).

Class: proved; no new hypotheses beyond the pointwise Wiener bound `‖P(q)‖ ≤ W` on the unit disc.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Section 1: `edgeQuad = -ρ_q D` -/

lemma bL_re_im_eq {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {u : ℝ} (hu : 0 ≤ u) :
    (bL u Δ).re = u / (2 * lEdgeV Δ u) ∧ (bL u Δ).im = lEdgeV Δ u := by
  have hb := lEdgeB_eq_bL hΔ hΔ1 hu
  exact ⟨by rw [← hb]; rfl, by rw [← hb]; rfl⟩

/-- `|b_L|² = R` (the real part and imaginary part of `lEdgeB_sq`). -/
lemma lEdge_pL_sq_add {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    (u / (2 * lEdgeV Δ u)) ^ 2 + lEdgeV Δ u ^ 2 = lEdgeR Δ u := by
  have hV := lEdgeV_pos hΔ hΔ1 u
  have h := lEdgeB_sq hΔ hΔ1 u
  have hre := congrArg Complex.re h
  simp only [pow_two, Complex.mul_re, lEdgeB, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.div_ofNat_im] at hre
  have hpv : u / (2 * lEdgeV Δ u) * lEdgeV Δ u = u / 2 := by field_simp
  have hR := lEdgeR_pos hΔ hΔ1 u
  have hRsq := lEdgeR_sq hΔ u
  have hyd : lEdgeY Δ u = u ^ 2 + 1 / 4 + Δ := rfl
  set p : ℝ := u / (2 * lEdgeV Δ u) with hp
  set V : ℝ := lEdgeV Δ u with hVdef
  have h1 : p * p - V * V = u ^ 2 - 1 / 4 + Δ := by nlinarith [hre]
  have h2 : (p ^ 2 + V ^ 2) ^ 2 = lEdgeR Δ u ^ 2 := by
    rw [hRsq, hyd]
    have : (p ^ 2 + V ^ 2) ^ 2 = (p * p - V * V) ^ 2 + 4 * (p * V) ^ 2 := by ring
    rw [this, h1, hpv]
    ring
  have hpos : 0 ≤ p ^ 2 + V ^ 2 := by positivity
  exact (sq_eq_sq₀ hpos hR.le).1 h2

/-- `2 v_L² (y + R) = u² + v_L²`. -/
lemma lEdge_two_V_sq_q {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (u : ℝ) :
    2 * lEdgeV Δ u ^ 2 * lEdgeQ Δ u = u ^ 2 + lEdgeV Δ u ^ 2 := by
  have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
  have hA := lEdgeV_four_mul hΔ u
  have hq0 := (lEdgeQ_pos hΔ u).ne'
  have hRsq := lEdgeR_sq hΔ u
  have hyd : lEdgeY Δ u = u ^ 2 + 1 / 4 + Δ := rfl
  have hqd : lEdgeQ Δ u = lEdgeY Δ u + lEdgeR Δ u := rfl
  rw [hsq]
  set q := lEdgeQ Δ u with hq
  set V2 := lEdgeV2 Δ u with hV2
  have hq2 : q ^ 2 = 2 * lEdgeY Δ u * q - Δ := by
    rw [hqd]; nlinarith [hRsq]
  apply mul_left_cancel₀ hq0
  linear_combination (q / 2 - 1 / 4) * hA + (1 / 2 : ℝ) * hq2 + q * hyd

lemma qEdge_eq_of_rho {u u' Δ r r' θ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (h : (u ^ 2 + 1 / 4) / lEdgeV Δ u * r = (u' ^ 2 + 1 / 4) / lEdgeV Δ u' * r') :
    qEdge u Δ r θ = qEdge u' Δ r' θ := by
  rw [qEdge_eq_qRT, qEdge_eq_qRT, (bL_re_im_eq hΔ hΔ1 hu).2, (bL_re_im_eq hΔ hΔ1 hu').2]
  unfold qRT
  rw [h]

/-- **`edgeQuad = -ρ_q D`** (the bridge of `spinnotes:L4`(b)(iii)): for `u ≥ 0`, `0 < Δ ≤ 0.072`,
`edgeQuad u Δ r θ = -(((u²+1/4)/v_L) r) · D(u, θ)` with `D = lEdgeD`. -/
lemma edgeQuad_eq_lEdgeD {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {u : ℝ} (hu : 0 ≤ u) (r θ : ℝ) :
    edgeQuad u Δ r θ = -(((u ^ 2 + 1 / 4) / lEdgeV Δ u * r) * lEdgeD Δ u θ) := by
  obtain ⟨hre, him⟩ := bL_re_im_eq hΔ hΔ1 hu
  have hV := lEdgeV_pos hΔ hΔ1 u
  have hpR := lEdge_pL_sq_add hΔ hΔ1 u
  have hkey := lEdge_two_V_sq_q hΔ hΔ1 u
  have hA := lEdgeV_four_mul hΔ u
  have hsq : lEdgeV Δ u ^ 2 = lEdgeV2 Δ u := Real.sq_sqrt (lEdgeV2_pos hΔ hΔ1 u).le
  have hθ := lEdgeTheta_eq_bL_arctan hΔ hΔ1 hu
  unfold edgeQuad lEdgeD lEdgeAlpha1 lEdgeAlpha2
  simp only [hre, him]
  have hθ' : lEdgeTheta Δ u = Real.arctan (-(u / (2 * lEdgeV Δ u)) / lEdgeV Δ u) := by
    rw [hθ, hre, him]
  rw [← hθ', hpR]
  set V := lEdgeV Δ u with hVdef
  set S := Real.sin (θ - lEdgeTheta Δ u) ^ 2 with hS
  have h1V : 0 < 1 + 2 * V := by linarith
  have huV : 0 < u ^ 2 + V ^ 2 := by positivity
  have hid : 8 * V ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * V) * (u ^ 2 + V ^ 2)) =
      2 * (u ^ 2 + 1 / 4) * (1 - 2 * V) := by
    rw [div_eq_iff (mul_pos h1V huV).ne']
    have hA' : 4 * V ^ 2 * lEdgeQ Δ u = lEdgeQ Δ u - 2 * Δ := by rw [hsq]; exact hA
    have hq0 := lEdgeQ_pos hΔ u
    have : (4 * V ^ 2 * Δ) = (1 - 4 * V ^ 2) * (u ^ 2 + V ^ 2) := by
      rw [← hkey]
      linear_combination (2 * V ^ 2) * hA'
    linear_combination (2 * (u ^ 2 + 1 / 4)) * this
  rw [hid]
  field_simp


/-! ### Section 2: transport of the edge majorant -/

/-- `0 ≤ u_{κ'}(s) ≤ u_*(s)` and the `G`-increment bound for the edge coordinate shift. -/
lemma edgeShift_le {Δ κ' s : ℝ} (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 0.072) (hκ' : κ' ∈ Icc kLo kappaStar)
    (hs : 0 ≤ s) :
    0 ≤ edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s ∧
      edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s ≤
        1 / 16 * Real.tanh (π * edgeU0 s) * (boxWeightInt Δ kappaStar - boxWeightInt Δ κ') :=
  edgeU_increment hΔ hΔ1 (sinh_pi_edgeU0_nonneg hs) hκ' ⟨hκ'.1.trans hκ'.2, le_rfl⟩ hκ'.2

/-- **Transport of an edge majorant from `κ_*` to `κ' ∈ [0.24, κ_*]`** (`spinnotes:L4`(b)(iii)):
if `Em` majorises the edge exponent of the family `F` at `κ_*` and `‖F.edgeP s q‖ ≤ F.edgeW s` on the
unit disc, then `Em + 2 W C_{Δ} (u_*(s) - u_{κ'}(s))` majorises it at `κ'`
(`0 < Δ ≤ 0.072`, `C_Δ = lEdgeC Δ = 4 + 4/(3√Δ)`).  Proof: same `(ρ_q, θ)`, same `q`, same
`Re P ≤ W`, and `D(u') ≥ e^{-C(u-u')} D(u)` (`lEdgeD_exp_lower`), so the score at `u'` is at most
`α Em + (1-α) W`, `α = e^{-C(u-u')}`, and `Em ≥ -W`. -/
theorem isEdgeMaj_transport {F : Fam} {Δ κ' : ℝ} {Em : ℝ → ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072)
    (hκ' : κ' ∈ Icc kLo kappaStar)
    (hP : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → ‖F.edgeP s q‖ ≤ F.edgeW s)
    (hEm : IsEdgeMaj F kappaStar Δ Em) :
    IsEdgeMaj F κ' Δ (fun s => Em s + 2 * F.edgeW s * lEdgeC Δ *
      (edgeU (AOf kappaStar Δ) s - edgeU (AOf κ' Δ) s)) := by
  intro s hs r hr θ hθ
  have hΔ14 : Δ < 1 / 4 := by linarith
  set u := edgeU (AOf kappaStar Δ) s with hu
  set u' := edgeU (AOf κ' Δ) s with hu'
  have hu0 : 0 ≤ u := edgeU_nonneg_of_mem_Ioo (AOf_nonneg _ _) hs
  have hu'0 : 0 ≤ u' := edgeU_nonneg_of_mem_Ioo (AOf_nonneg _ _) hs
  obtain ⟨hinc0, -⟩ := edgeShift_le hΔ.le hΔ1 hκ' hs.1.le
  have hP1 : ‖F.edgeP s 1‖ ≤ F.edgeW s := hP s hs 1 (by simp)
  have hW0 : 0 ≤ F.edgeW s := (norm_nonneg _).trans hP1
  have hnegW := neg_edgeW_le_of_isEdgeMaj hEm hs hP1
  have hV := lEdgeV_pos hΔ hΔ1 u
  have hV' := lEdgeV_pos hΔ hΔ1 u'
  have hU4 : 0 < u ^ 2 + 1 / 4 := by positivity
  have hU4' : 0 < u' ^ 2 + 1 / 4 := by positivity
  set ρ : ℝ := (u' ^ 2 + 1 / 4) / lEdgeV Δ u' * r with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set r1 : ℝ := ρ * lEdgeV Δ u / (u ^ 2 + 1 / 4) with hr1
  have hr10 : 0 ≤ r1 := by positivity
  have hrel : (u ^ 2 + 1 / 4) / lEdgeV Δ u * r1 = (u' ^ 2 + 1 / 4) / lEdgeV Δ u' * r := by
    rw [hr1, ← hρ]; field_simp
  have hq : qEdge u Δ r1 θ = qEdge u' Δ r θ := qEdge_eq_of_rho hΔ hΔ1 hu0 hu'0 hrel
  have h0 := hEm s hs r1 hr10 θ hθ
  rw [hq, edgeQuad_eq_lEdgeD hΔ hΔ1 hu0, hrel] at h0
  rw [edgeQuad_eq_lEdgeD hΔ hΔ1 hu'0, ← hρ]
  have hD := lEdgeD_exp_lower hΔ hΔ1 θ u' u
  set α : ℝ := Real.exp (-(lEdgeC Δ * |u' - u|)) with hα
  have habs : |u' - u| = u - u' := by rw [abs_sub_comm, abs_of_nonneg hinc0]
  rw [habs] at hα
  set h : ℝ := lEdgeC Δ * (u - u') with hh
  have hC0 : 0 ≤ lEdgeC Δ := lEdgeC_nonneg hΔ
  have hh0 : 0 ≤ h := mul_nonneg hC0 hinc0
  have hα0 : 0 ≤ α := (Real.exp_pos _).le
  have hα1 : α ≤ 1 := by rw [hα]; exact Real.exp_le_one_iff.2 (by linarith)
  have hα2 : 1 - α ≤ h := by
    have := Real.add_one_le_exp (-h)
    rw [hα]; linarith
  have hqn : ‖qEdge u' Δ r θ‖ ≤ 1 := norm_qEdge_le_one hu'0 hΔ14 hr hθ
  have hRe : (F.edgeP s (qEdge u' Δ r θ)).re ≤ F.edgeW s :=
    (Complex.re_le_norm _).trans (hP s hs _ hqn)
  have hDp : 0 ≤ lEdgeD Δ u θ := (lEdgeD_pos hΔ hΔ1 u θ).le
  have hρD : α * (ρ * lEdgeD Δ u θ) ≤ ρ * lEdgeD Δ u' θ := by
    have := mul_le_mul_of_nonneg_left hD hρ0
    linarith
  set X : ℝ := ρ * lEdgeD Δ u θ with hX
  set Pq : ℝ := (F.edgeP s (qEdge u' Δ r θ)).re with hPq
  have h0' : -X + Pq ≤ Em s := by linarith
  have hstep : -(ρ * lEdgeD Δ u' θ) + Pq ≤ α * Em s + (1 - α) * F.edgeW s := by
    have h1 : α * (-X + Pq) ≤ α * Em s := mul_le_mul_of_nonneg_left h0' hα0
    have h2 : (1 - α) * Pq ≤ (1 - α) * F.edgeW s :=
      mul_le_mul_of_nonneg_left hRe (by linarith)
    nlinarith [hρD]
  have h3 : (1 - α) * (F.edgeW s - Em s) ≤ (1 - α) * (2 * F.edgeW s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : 2 * F.edgeW s * (1 - α) ≤ 2 * F.edgeW s * h :=
    mul_le_mul_of_nonneg_left hα2 (by linarith)
  have hfin : 2 * F.edgeW s * lEdgeC Δ * (u - u') = 2 * F.edgeW s * h := by rw [hh]; ring
  dsimp only
  rw [hfin]
  nlinarith [hstep, h3, h4]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edgeQuad_eq_lEdgeD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edgeQuad_eq_lEdgeD

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isEdgeMaj_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isEdgeMaj_transport


end FormalResearch.ModularBootstrap.Spin.SpinZ
