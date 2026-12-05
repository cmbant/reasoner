module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSmallSpin

/-!
# SPIN-Z Part L (L7): the elementary estimates of the medium-spin case of Lemma L.4

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
Part I against `dν_V`, (b) medium spin, items (i) plain slope and (iii) edge:

* `szF_I_lt_82_75`, `plain_slope_gain`: `b_t > 3/20`, `Δ' ≤ 0.072` give `b_t/√(b_t²+Δ') > 12/25`,
  `I < 82/75` and `∂_κ̃ (12 C₁^orig) = (2 - I) coth(π b_t)/b_t > 0.9 coth(π b_t)/b_t`.
* `edge_loss_k4b`, `edge_loss_k4c`: the numerical edge losses `< 0.86`, `< 0.77`, both `< 0.9`.
* `edge_envelope_transport`, `edge_envelope_lipschitz`, `exp_lower_of_logderiv`: the convex-combination
  comparison of the raw edge envelope `E_raw(u) = sup_{ρ_q, θ} {-ρ_q D(u, θ) + Re Q}`: from
  `D(u) ≥ e^{-C|u-u'|} D(u')` one gets `|E_raw(u) - E_raw(u')| ≤ 2 W_abs (1 - e^{-C|u-u'|})`
  without differentiating a supremum.  The explicit bound `|∂_u log D| ≤ C_{Δ'}` for
  `D = α₁ + α₂ sin²(θ - θ_*)` is the (unformalised) calculus of the paper.
-/

@[expose] public section

open Real MeasureTheory Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Plain slope -/

lemma coth_one_lt_four_thirds : Real.cosh 1 / Real.sinh 1 < 4 / 3 := by
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  rw [div_lt_iff₀ hs, Real.cosh_eq, Real.sinh_eq]
  have he : (7 : ℝ) < Real.exp 1 ^ 2 := by
    have := Real.exp_one_gt_d9
    nlinarith
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h7 : 7 * Real.exp (-1) < Real.exp 1 := by
    by_contra h
    have h' : Real.exp 1 ≤ 7 * Real.exp (-1) := not_lt.mp h
    nlinarith [mul_le_mul_of_nonneg_left h' hpos.le]
  linarith

/-- `I < 82/75` (`spinnotes:L4`(b)(i)): for `b_t > 3/20` and `0 ≤ Δ ≤ 0.072`
(`2/(3√3) < 2/5`, `coth 1 < 4/3`, `b_t/√(b_t² + Δ) > 12/25` in `isl:eq-F-I`). -/
theorem szF_I_lt_82_75 {b Δ : ℝ} (hb : 3 / 20 < b) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 0.072) :
    ∫ s in Ioi (0 : ℝ), szDerivIntegrand b Δ s < 82 / 75 := by
  have hb0 : 0 < b := by linarith
  rcases hΔ0.eq_or_lt with rfl | hΔp
  · have : ∫ s in Ioi (0 : ℝ), szDerivIntegrand b 0 s = 0 := by simp [szDerivIntegrand]
    rw [this]; norm_num
  · have h1 := (szF_I_bound hb0 hΔp).1
    have hs0 : 0 < √(b ^ 2 + Δ) := Real.sqrt_pos.2 (by positivity)
    have hratio : 12 / 25 < b / √(b ^ 2 + Δ) := by
      rw [lt_div_iff₀ hs0]
      have : √(b ^ 2 + Δ) < b / (12 / 25) := by
        rw [Real.sqrt_lt' (by positivity), div_pow]
        rw [lt_div_iff₀ (by norm_num)]
        nlinarith
      rw [lt_div_iff₀ (by norm_num)] at this
      linarith
    have hr1 : b / √(b ^ 2 + Δ) ≤ 1 := by
      rw [div_le_one hs0]; exact Real.le_sqrt_of_sq_le (by linarith)
    have h2 : 2 / (3 * Real.sqrt 3) < 2 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (5 / 3 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      nlinarith
    have hc0 : 0 ≤ Real.cosh 1 / Real.sinh 1 :=
      div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.2 one_pos).le
    have hc := coth_one_lt_four_thirds
    have h3 : (Real.cosh 1 / Real.sinh 1) * (1 - b / √(b ^ 2 + Δ)) < 4 / 3 * (13 / 25) := by
      have hn : 0 < 1 - b / √(b ^ 2 + Δ) ∨ 1 - b / √(b ^ 2 + Δ) = 0 := by
        rcases (sub_nonneg.2 hr1).eq_or_lt with h | h
        · exact Or.inr h.symm
        · exact Or.inl h
      rcases hn with hn | hn
      · calc (Real.cosh 1 / Real.sinh 1) * (1 - b / √(b ^ 2 + Δ))
            ≤ (Real.cosh 1 / Real.sinh 1) * (13 / 25) :=
              mul_le_mul_of_nonneg_left (by linarith) hc0
          _ < 4 / 3 * (13 / 25) := mul_lt_mul_of_pos_right hc (by norm_num)
      · rw [hn, mul_zero]; norm_num
    linarith

/-- **Plain slope** (`spinnotes:L4`(b)(i)): for `2Δ < κ`, `b_t = b_t(κ, Δ) > 3/20`, `Δ ≤ 0.072`,
`∂_κ̃ (12 C₁^orig) = (2 - I) coth(π b_t)/b_t > 0.9 coth(π b_t)/b_t`. -/
theorem plain_slope_gain {κ Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 0.072)
    (hb : 3 / 20 < btOf κ Δ) :
    9 / 10 * (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) / btOf κ Δ) <
      szF12Kappa κ Δ := by
  have hb0 : 0 < btOf κ Δ := by linarith
  have hI := szF_I_lt_82_75 hb hΔ0 hΔ
  have hcoth : 0 < Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) :=
    div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.2 (by positivity))
  unfold szF12Kappa
  have hq : 0 < Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) / btOf κ Δ :=
    div_pos hcoth hb0
  have e : (2 - ∫ s in Ioi (0 : ℝ), szDerivIntegrand (btOf κ Δ) Δ s) *
      (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ)) / btOf κ Δ =
      (2 - ∫ s in Ioi (0 : ℝ), szDerivIntegrand (btOf κ Δ) Δ s) *
        (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) / btOf κ Δ) := by ring
  rw [e]
  have h2 : 9 / 10 < 2 - ∫ s in Ioi (0 : ℝ), szDerivIntegrand (btOf κ Δ) Δ s := by linarith
  exact mul_lt_mul_of_pos_right h2 hq

/-! ### Edge losses -/

/-- `K.4`(2) edge loss: `70 (4Δ' + (4/3)√Δ')/8 < 0.86` for `0 ≤ Δ' ≤ 0.0038`. -/
theorem edge_loss_k4b {Δ : ℝ} (h : Δ ≤ 0.0038) :
    70 * (4 * Δ + 4 / 3 * √Δ) / 8 < 0.86 := by
  have hs : √Δ < 0.062 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  linarith

/-- `K.4`(3) edge loss: `0.38 (4 · 0.925 + (4/3) · 9.25)/8 < 0.77` and `(4 - 2√2)/π < 0.38`. -/
theorem edge_loss_k4c :
    (0.38 : ℝ) * (4 * 0.925 + 4 / 3 * 9.25) / 8 < 0.77 ∧ (4 - 2 * √2) / π < 0.38 := by
  refine ⟨by norm_num, ?_⟩
  rw [div_lt_iff₀ Real.pi_pos]
  have : (1.414 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  nlinarith [Real.pi_gt_d2]

/-- Both edge losses are below the plain gain `0.9` of `plain_slope_gain`. -/
theorem edge_losses_lt_gain {Δ : ℝ} (h : Δ ≤ 0.0038) :
    70 * (4 * Δ + 4 / 3 * √Δ) / 8 < 0.9 ∧ (0.38 : ℝ) * (4 * 0.925 + 4 / 3 * 9.25) / 8 < 0.9 := by
  refine ⟨by linarith [edge_loss_k4b h], ?_⟩
  linarith [edge_loss_k4c.1]

/-! ### The convex-combination comparison of the raw edge envelope -/

/-- Pointwise comparison of an envelope at two points: if `R_i ≤ W`, `ρ_i ≥ 0`,
`D_i(u) ≥ α D_i(u')` and `E`, `E'` are the suprema of `R_i - ρ_i D_i(·)` at `u`, `u'`, then
`E ≤ α E' + (1 - α) W`. -/
theorem edge_envelope_transport {ι : Type*} {R ρ : ι → ℝ} {D : ι → ℝ → ℝ} {W α u u' E E' : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : ∀ i, R i ≤ W) (hρ : ∀ i, 0 ≤ ρ i)
    (hD : ∀ i, α * D i u' ≤ D i u)
    (hE : IsLUB (range fun i => R i - ρ i * D i u) E)
    (hE' : IsLUB (range fun i => R i - ρ i * D i u') E') :
    E ≤ α * E' + (1 - α) * W := by
  refine hE.2 ?_
  rintro _ ⟨i, rfl⟩
  have h1 : R i - ρ i * D i u ≤ α * (R i - ρ i * D i u') + (1 - α) * R i := by
    have := mul_le_mul_of_nonneg_left (hD i) (hρ i)
    nlinarith
  have h2 : R i - ρ i * D i u' ≤ E' := hE'.1 ⟨i, rfl⟩
  have h3 : α * (R i - ρ i * D i u') ≤ α * E' := mul_le_mul_of_nonneg_left h2 hα0
  have h4 : (1 - α) * R i ≤ (1 - α) * W := mul_le_mul_of_nonneg_left (hR i) (by linarith)
  linarith

/-- **Lipschitz bound for the raw edge envelope** (`spinnotes:L4`(b)(iii)):
if `D_i(u) ≥ e^{-C|u-u'|} D_i(u')` and `D_i(u') ≥ e^{-C|u-u'|} D_i(u)`, `R_i ≤ W`, `ρ_i ≥ 0`, and the
envelopes contain a zero-penalty score `≥ -W` (the choice `ρ_q = 0`), then
`|E(u) - E(u')| ≤ 2 W (1 - e^{-C|u-u'|}) ≤ 2 W C |u-u'|`. -/
theorem edge_envelope_lipschitz {ι : Type*} {R ρ : ι → ℝ} {D : ι → ℝ → ℝ} {W C u u' E E' : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hR : ∀ i, R i ≤ W) (hρ : ∀ i, 0 ≤ ρ i)
    (hD : ∀ i, Real.exp (-(C * |u - u'|)) * D i u' ≤ D i u)
    (hD' : ∀ i, Real.exp (-(C * |u - u'|)) * D i u ≤ D i u')
    (hE : IsLUB (range fun i => R i - ρ i * D i u) E)
    (hE' : IsLUB (range fun i => R i - ρ i * D i u') E')
    (h0 : ∃ i, ρ i = 0 ∧ -W ≤ R i) :
    |E - E'| ≤ 2 * W * (1 - Real.exp (-(C * |u - u'|))) ∧
      |E - E'| ≤ 2 * W * C * |u - u'| := by
  set α : ℝ := Real.exp (-(C * |u - u'|)) with hα
  have hα0 : 0 ≤ α := (Real.exp_pos _).le
  have hα1 : α ≤ 1 := by
    rw [hα]; exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (u - u')])
  obtain ⟨i0, hρ0, hR0⟩ := h0
  have hEge : -W ≤ E := by
    have := hE.1 ⟨i0, rfl⟩
    simp only [hρ0, zero_mul, sub_zero] at this; linarith
  have hE'ge : -W ≤ E' := by
    have := hE'.1 ⟨i0, rfl⟩
    simp only [hρ0, zero_mul, sub_zero] at this; linarith
  have h1 := edge_envelope_transport hα0 hα1 hR hρ hD hE hE'
  have h2 := edge_envelope_transport hα0 hα1 hR hρ hD' hE' hE
  have hA : E - E' ≤ 2 * W * (1 - α) := by nlinarith
  have hB : E' - E ≤ 2 * W * (1 - α) := by nlinarith
  have habs : |E - E'| ≤ 2 * W * (1 - α) := abs_le.2 ⟨by linarith, hA⟩
  refine ⟨habs, habs.trans ?_⟩
  have : 1 - α ≤ C * |u - u'| := by
    have := Real.add_one_le_exp (-(C * |u - u'|))
    rw [hα]; linarith
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 2 * W)]

/-- **Grönwall for a positive function with bounded logarithmic derivative**: if `D > 0` is
differentiable with `|D'| ≤ C D` then `D(u) ≥ e^{-C|u-u'|} D(u')`.  (This turns the paper's bound
`|∂_u log D| ≤ C_{Δ'}` into the hypothesis of `edge_envelope_lipschitz`.) -/
theorem exp_lower_of_logderiv {D : ℝ → ℝ} {C : ℝ} (hpos : ∀ x, 0 < D x)
    (hdiff : Differentiable ℝ D) (hder : ∀ x, |deriv D x| ≤ C * D x) (u u' : ℝ) :
    Real.exp (-(C * |u - u'|)) * D u' ≤ D u := by
  have hlog : Differentiable ℝ fun x => Real.log (D x) := fun x =>
    (hdiff x).log (hpos x).ne'
  have hbound : ∀ x, ‖deriv (fun x => Real.log (D x)) x‖ ≤ C := by
    intro x
    rw [deriv.log (hdiff x) (hpos x).ne', Real.norm_eq_abs, abs_div, abs_of_pos (hpos x)]
    rw [div_le_iff₀ (hpos x)]
    exact hder x
  have hlip := (Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun x _ => hlog x)
    (fun x _ => hbound x) convex_univ (mem_univ u') (mem_univ u))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  have h1 : Real.log (D u') - Real.log (D u) ≤ C * |u - u'| := by
    have := (abs_le.1 hlip).1
    linarith
  have h2 : Real.log (D u') ≤ Real.log (D u) + C * |u - u'| := by linarith
  have h3 : D u' ≤ D u * Real.exp (C * |u - u'|) := by
    rw [← Real.exp_log (hpos u'), ← Real.exp_log (hpos u), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-(C * |u - u'|)) * Real.exp (C * |u - u'|) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-(C * |u - u'|)) * D u' ≤
      Real.exp (-(C * |u - u'|)) * (D u * Real.exp (C * |u - u'|)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = D u := by rw [mul_left_comm, h4, mul_one]

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF_I_lt_82_75' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szF_I_lt_82_75

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.plain_slope_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.plain_slope_gain

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edge_loss_k4b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edge_loss_k4b

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edge_loss_k4c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edge_loss_k4c

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edge_envelope_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edge_envelope_lipschitz

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.exp_lower_of_logderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.exp_lower_of_logderiv

end FormalResearch.ModularBootstrap.Spin.SpinZ
