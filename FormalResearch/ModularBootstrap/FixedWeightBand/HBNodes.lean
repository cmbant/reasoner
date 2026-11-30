module

public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapClarkNodes
public import FormalResearch.SignUncertainty.HankelBootMultilevelNodes

/-!
# Node-sum lower bounds at a general strict Hermite--Biehler level `D : ShellHBData`

Source: `CFT/common/two_edge_bootstrap.tex` (`teb:bootstrap`(4), hypotheses `hP_nodes_lb_hb`, `P_theta_bound`) and
`CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `FT-L.FW` (`wone:ftlfw`), Step 4, equations
`wone:ftlfwnodes`, `wone:ftlfwtnodes`, for `N = D.P Ai + D.Q Ai'` and `r_∞ = 0`.

The estimates are stated for an arbitrary analytic `Ψ` that is real on the real axis and nonnegative on
`[-R_dom, u_T]` (the fixed-weight `Ψ̃ = psiTilde prob c' g` of a violator), so that they serve both the
`FixedWeightProblem` and the `CommonSource` instances.

* `hbNodeSum D Ψ R ℓ k = ∑_{|z| ≤ R, N(z) = 0} Re (Ψ(z + ℓ) (1 + z/R)^{k+1} D(z)/N'(z)²)`;
* `hb_nodes_lb`: `hbNodeSum ≥ -Λ ℓ` with `Λ = 2 e^{M_S+1} C₁ (w_{m₀} + W_top)` for `ℓ ∈ [d, min δ_* (min gap 1)]`;
* `hb_nodes_theta`: `hbNodeSum ≥ (κ_* w_{m₀}/2 - 2 e^{M_S+1} C₁ W_top θ) x̃` at `ℓ = θ x̃`, `x̃ = u_T - t_{m₀}`.

Here `(δ_*, κ_*, C₁) = shellHBQuantData D` and `QuantC1MultilevelB2Holds` is the output of
`teb_quant_c1_hb_typeII`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Metric Polynomial
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FixedWeightBand

open FormalResearch.Special FormalResearch.SignUncertainty

/-- The finite node sum `∑_{|z| ≤ R, N(z) = 0} Re (Ψ(z + ℓ) (1 + z/R)^{k+1} D(z) / N'(z)²)` for
`N = D.P Ai + D.Q Ai'` (with `Ψ = psiTilde prob c' g` this is `pNodesHB`). -/
noncomputable def hbNodeSum (D : ShellHBData) (Ψ : ℂ → ℂ) (R ℓ : ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ hbZerosInDisc D R,
    ((Ψ (z + (ℓ : ℂ)) * (1 + z / (R : ℂ)) ^ (k + 1)) *
      (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re

private lemma hb_zeros_re_abs_le' (D : ShellHBData) {R : ℝ} {z : ℂ}
    (hz0 : airyPQN D.P D.Q z = 0) (hzR : ‖z‖ ≤ R) : |z.re| ≤ R := by
  have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
  calc |z.re| = ‖(z.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖z‖ := by rw [← hzr]
    _ ≤ R := hzR

/-- The term of `hbNodeSum` at a zero `z` of `N`. -/
lemma hb_node_term_eq' (D : ShellHBData) {R ℓ : ℝ} (Ψ : ℂ → ℂ) (k : ℕ) {z : ℂ}
    (hz : airyPQN D.P D.Q z = 0) :
    ((Ψ (z + (ℓ : ℂ)) * (1 + z / (R : ℂ)) ^ (k + 1)) *
      (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re =
      (1 + z.re / R) ^ (k + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re * hbWeight D z := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = (x : ℂ) := ⟨z.re, airyPQ_zero_eq_ofReal D.hHB hz⟩
  have hwt := hbWeight_real_of_zero D hz
  have hpow : (1 + (x : ℂ) / (R : ℂ)) ^ (k + 1) = (((1 + x / R) ^ (k + 1) : ℝ) : ℂ) := by
    push_cast; ring
  have hshift : (x : ℂ) + (ℓ : ℂ) = ((x + ℓ : ℝ) : ℂ) := by push_cast; ring
  rw [hwt, hpow, hshift, mul_comm (Ψ _), Complex.re_mul_ofReal, Complex.re_ofReal_mul,
    Complex.ofReal_re]

/-- Lower bound at an upper prescribed site: `Re Ψ(s + ℓ) ≥ -2 C₁ ℓ` from `Re Ψ(u_s) ≥ 0`, `|u_s - s| ≤ d ≤ ℓ`
and `‖Ψ'‖ ≤ C₁` on `[s - 1/2, s + 1/2]`. -/
lemma hb_site_re_lb {Ψ : ℂ → ℂ} {R_dom d ℓ s u_s C1 : ℝ}
    (hAn : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R_dom))
    (hd : d ≤ 1 / 4) (hℓ0 : 0 ≤ ℓ) (hℓ_lb : d ≤ ℓ) (hℓ_half : ℓ ≤ 1 / 4)
    (hs_dom : |s| + 1 / 2 ≤ R_dom)
    (hu_diff : |u_s - s| ≤ d) (hu_sign : 0 ≤ (Ψ (u_s : ℂ)).re)
    (hder : ∀ x ∈ Icc (s - 1 / 2) (s + 1 / 2), ‖deriv Ψ (x : ℂ)‖ ≤ C1) :
    -(2 * C1 * ℓ) ≤ (Ψ ((s + ℓ : ℝ) : ℂ)).re := by
  have hC1_nn : 0 ≤ C1 := (norm_nonneg _).trans (hder s ⟨by linarith, by linarith⟩)
  have hdom : ∀ t ∈ Icc (s - 1 / 2) (s + 1 / 2), |t| ≤ R_dom := fun t ht => by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, neg_abs_le s, le_abs_self s]
  have hu_mem : u_s ∈ Icc (s - 1 / 2) (s + 1 / 2) :=
    ⟨by linarith [(abs_le.mp hu_diff).1], by linarith [(abs_le.mp hu_diff).2]⟩
  have hy_mem : s + ℓ ∈ Icc (s - 1 / 2) (s + 1 / 2) := ⟨by linarith, by linarith⟩
  have h := re_sub_le_of_deriv_le hAn hdom hder hu_mem hy_mem
  have hgap : |s + ℓ - u_s| ≤ 2 * ℓ := by
    have h1 : |s + ℓ - u_s| ≤ ℓ + d := by
      calc |s + ℓ - u_s| = |ℓ + (s - u_s)| := by ring_nf
        _ ≤ |ℓ| + |s - u_s| := abs_add_le _ _
        _ = ℓ + |u_s - s| := by rw [abs_of_nonneg hℓ0, abs_sub_comm]
        _ ≤ ℓ + d := by linarith
    linarith
  have h2 : C1 * |s + ℓ - u_s| ≤ C1 * (2 * ℓ) := mul_le_mul_of_nonneg_left hgap hC1_nn
  have h3 := (abs_le.mp h).1
  linarith

/-- Secant bound from a slope bound: `Re Ψ(b) + 2 κ (b - a) ≤ Re Ψ(a)` when `Re Ψ' ≤ -2κ` on `[a, b]`. -/
lemma re_secant_lower {Ψ : ℂ → ℂ} {R_dom a b κ : ℝ}
    (hAn : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R_dom))
    (hdom : ∀ x ∈ Icc a b, |x| ≤ R_dom) (hab : a ≤ b)
    (hslope : ∀ x ∈ Icc a b, (deriv Ψ (x : ℂ)).re ≤ -2 * κ) :
    (Ψ (b : ℂ)).re + 2 * κ * (b - a) ≤ (Ψ (a : ℂ)).re := by
  have hball : ∀ x ∈ Icc a b, (x : ℂ) ∈ closedBall (0 : ℂ) R_dom := fun x hx => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hdom x hx
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => (Ψ (t : ℂ)).re) ((deriv Ψ (x : ℂ)).re) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hAn (x : ℂ) (hball x hx)).differentiableAt.hasDerivAt.comp_ofReal
  have hcont : ContinuousOn (fun x : ℝ => (deriv Ψ (x : ℂ)).re) (Icc a b) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact hAn.deriv.continuousOn.comp continuous_ofReal.continuousOn fun x hx => hball x hx
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hab)
  have hint_le : ∫ x in a..b, (deriv Ψ (x : ℂ)).re ≤ ∫ _ in a..b, (-2 * κ) :=
    intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
      intervalIntegrable_const fun x hx => hslope x hx
  rw [hev, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  linarith

/-- The threshold `u_T` of a violator lies in `(t_{m₀}, t_{m₀} + 1/4] ⊂ [-M_S, 0)`. -/
private lemma hb_uT_range (D : ShellHBData) {u_T : ℝ} (htm_uT : D.tm < u_T)
    (hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
      (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) Ψ u_T) :
    u_T < 0 ∧ |u_T| ≤ |D.tm| := by
  have hδ_le : (shellHBQuantData D).1.1 ≤ 1 / 4 := (shellHBQuantData D).2.2.1
  have h1 := hB2.uT_sub_le.trans (min_le_left _ _)
  have ha := airyZero_one
  have htm := D.tm_le_airyZero_one
  have hneg : u_T < 0 := by linarith [ha.2]
  refine ⟨hneg, ?_⟩
  rw [abs_of_neg hneg, abs_of_neg (by linarith [ha.2] : D.tm < 0)]
  linarith

/-- **`hP_nodes_lb_hb` (`wone:ftlfwnodes`) at a general strict HB level.**  For an analytic `Ψ` that is
nonnegative on `[-R_dom, u_T]` with `Re Ψ ≥ 0` at the points `u_site t`, `|u_site t - t| ≤ d`, of the prescribed
sites, `QuantC1MultilevelB2Holds` for `Ψ` at `u_T > t_{m₀}`, a radius `R` with `M_S + 1 ≤ R`, `10 ≤ R`,
`R + 1 ≤ R_dom`, and a shift `ℓ ∈ [d, min δ_* (min gap 1)]`, `k ≤ R/5`:
`hbNodeSum ≥ -Λ ℓ`, `Λ = 2 e^{M_S+1} C₁ (w_{m₀} + W_top)` (`W_top` = sum of the weights at the upper sites). -/
theorem hb_nodes_lb (D : ShellHBData) {Ψ : ℂ → ℂ} {R_dom u_T R d ℓ : ℝ}
    {u_site : ℝ → ℝ}
    (hAn : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R_dom))
    (hsign : ∀ x ∈ Icc (-R_dom) u_T, 0 ≤ (Ψ (x : ℂ)).re)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (htm_uT : D.tm < u_T)
    (hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
      (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) Ψ u_T)
    (hR_S : max (D.S.sup' D.S_nonempty (fun s => |s|) + 1) 10 ≤ R)
    (hRA : R + 1 ≤ R_dom)
    (hsites : ∀ t ∈ D.S.erase D.tm, |u_site t - t| ≤ d ∧ |u_site t| ≤ R_dom ∧
      0 ≤ (Ψ (u_site t : ℂ)).re)
    (hℓ_lb : d ≤ ℓ) (hℓ_ub : ℓ ≤ min (shellHBQuantData D).1.1 (min (hbZeroGapBelow D) 1))
    {k : ℕ} (hkR : (k : ℝ) ≤ R / 5) :
    let M_S := D.S.sup' D.S_nonempty (fun s => |s|)
    let C1_q := (shellHBQuantData D).1.2.2
    let M_pow := Real.exp (M_S + 1);
    -(2 * (M_pow * C1_q) * (hbWeight D (D.tm : ℂ) + hbTopWeights D)) * ℓ ≤
      hbNodeSum D Ψ R ℓ k := by
  intro M_S C1_q M_pow
  have hC1_pos : 0 < C1_q := (shellHBQuantData D).2.2.2.2.1
  have hδ_le_q : (shellHBQuantData D).1.1 ≤ 1 / 4 := (shellHBQuantData D).2.2.1
  have hM_S_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun s => |s|) D.tm_mem)
  have hMpow_ge1 : 1 ≤ M_pow := Real.one_le_exp (by linarith)
  have hR10 : 10 ≤ R := (le_max_right _ _).trans hR_S
  have hR_pos : 0 < R := by linarith
  have hR_ge1 : 1 ≤ R := by linarith
  have hR5 : max M_S 5 ≤ R :=
    (max_le_max (by linarith : M_S ≤ M_S + 1) (by norm_num : (5 : ℝ) ≤ 10)).trans hR_S
  have hMS1R : M_S + 1 ≤ R := (le_max_left _ _).trans hR_S
  have hℓ0 : 0 ≤ ℓ := hd0.trans hℓ_lb
  have hℓ_delta : ℓ ≤ (shellHBQuantData D).1.1 := hℓ_ub.trans (min_le_left _ _)
  have hℓ_gap : ℓ ≤ hbZeroGapBelow D := hℓ_ub.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓ_q : ℓ ≤ 1 / 4 := hℓ_delta.trans hδ_le_q
  have hS_sub : D.S.image (fun t : ℝ => (t : ℂ)) ⊆ hbZerosInDisc D R := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨t, htS, rfl⟩ := hz
    refine (mem_hbZerosInDisc D).mpr ⟨D.S_zero htS, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) htS
    linarith
  have hS_dom : ∀ s ∈ D.S, |s| + 1 / 2 ≤ R_dom := fun s hs => by
    have h1 : |s| ≤ M_S := Finset.le_sup' (fun s => |s|) hs
    linarith
  have hterm_lb : ∀ z ∈ hbZerosInDisc D R,
      -(if z.re ∈ D.S then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) ≤
      ((Ψ (z + (ℓ : ℂ)) * (1 + z / (R : ℂ)) ^ (k + 1)) *
        (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re := by
    intro z hz
    obtain ⟨hz0, hzR⟩ := (mem_hbZerosInDisc D).mp hz
    have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
    have hzw : 0 ≤ hbWeight D z := hbWeight_nonneg_of_zero D hz0
    have hz_abs : |z.re| ≤ R := hb_zeros_re_abs_le' D hz0 hzR
    have hz_M : z.re ≤ M_S := by
      by_cases hzS : z.re ∈ D.S
      · exact (abs_le.mp (Finset.le_sup' (fun s => |s|) hzS)).2
      · have hlt := D.S_top z.re (hzr ▸ hz0) hzS D.tm D.tm_mem
        linarith only [hlt, le_abs_self D.tm, Finset.le_sup' (fun s => |s|) D.tm_mem]
    have hpow_bd := hb_node_pow_upper hM_S_nn hR5 (abs_le.mp hz_abs).1 hz_M hkR
    rw [hb_node_term_eq' D Ψ k hz0]
    by_cases hzS : z.re ∈ D.S
    · simp only [hzS, reduceIte]
      have hre_psi : -(2 * C1_q * ℓ) ≤ (Ψ ((z.re + ℓ : ℝ) : ℂ)).re := by
        by_cases hztm : z.re = D.tm
        · rw [hztm]
          have hsg : 0 ≤ (Ψ (D.tm : ℂ)).re := hsign D.tm
            ⟨by linarith [hS_dom D.tm D.tm_mem, neg_abs_le D.tm, abs_nonneg D.tm], htm_uT.le⟩
          exact hb_site_re_lb (d := 0) (u_s := D.tm) hAn (by norm_num) hℓ0 hℓ0 hℓ_q
            (hS_dom D.tm D.tm_mem) (by simp) hsg (fun x hx => hB2.deriv_norm_le D.tm D.tm_mem x hx)
        · have hz_erase : z.re ∈ D.S.erase D.tm := Finset.mem_erase.mpr ⟨hztm, hzS⟩
          obtain ⟨hu_diff, hu_A, hu_sign⟩ := hsites z.re hz_erase
          exact hb_site_re_lb hAn hd hℓ0 hℓ_lb hℓ_q (hS_dom z.re hzS) hu_diff hu_sign
            (fun x hx => hB2.deriv_norm_le z.re hzS x hx)
      have h_mul1 : -(M_pow * (2 * C1_q * ℓ)) ≤
          (1 + z.re / R) ^ (k + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re := by
        have hpos_b : 0 ≤ 2 * C1_q * ℓ := by positivity
        have h1 : -(M_pow * (2 * C1_q * ℓ)) ≤ -((1 + z.re / R) ^ (k + 1) * (2 * C1_q * ℓ)) := by
          have := mul_le_mul_of_nonneg_right hpow_bd.2 hpos_b
          linarith only [this]
        have h2 : -((1 + z.re / R) ^ (k + 1) * (2 * C1_q * ℓ)) ≤
            (1 + z.re / R) ^ (k + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hre_psi hpow_bd.1
        linarith only [h1, h2]
      have h_fin := mul_le_mul_of_nonneg_right h_mul1 hzw
      linarith only [h_fin]
    · simp only [hzS, reduceIte, neg_zero]
      have hz_lt : z.re < D.tm := D.S_top z.re (hzr ▸ hz0) hzS D.tm D.tm_mem
      have hgap := hbZeroGapBelow_spec D (hzr ▸ hz0) hz_lt
      have hzℓ_le : z.re + ℓ ≤ u_T := by linarith only [hgap, hℓ_gap, htm_uT]
      have hsg : 0 ≤ (Ψ ((z.re + ℓ : ℝ) : ℂ)).re :=
        hsign _ ⟨by linarith only [(abs_le.mp hz_abs).1, hℓ0, hRA], hzℓ_le⟩
      have h1 : 0 ≤ (1 + z.re / R) ^ (k + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re :=
        mul_nonneg hpow_bd.1 hsg
      exact mul_nonneg h1 hzw
  have hsum_lb := Finset.sum_le_sum hterm_lb
  have h_ell_sum : ∑ z ∈ hbZerosInDisc D R,
      (if z.re ∈ D.S then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) =
      2 * (M_pow * C1_q) * (hbWeight D (D.tm : ℂ) + hbTopWeights D) * ℓ := by
    have hinj : ∀ a ∈ D.S, ∀ b ∈ D.S, (a : ℂ) = (b : ℂ) → a = b :=
      fun _ _ _ _ h => Complex.ofReal_injective h
    have hsub : ∀ z ∈ hbZerosInDisc D R,
        (if z.re ∈ D.S then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) =
        (if z ∈ D.S.image (fun t : ℝ => (t : ℂ)) then 2 * (M_pow * C1_q) * hbWeight D z * ℓ
          else 0) := by
      intro z hz
      obtain ⟨hz0, _⟩ := (mem_hbZerosInDisc D).mp hz
      have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
      have hiff : z.re ∈ D.S ↔ z ∈ D.S.image (fun t : ℝ => (t : ℂ)) := by
        constructor
        · intro ht; rw [Finset.mem_image]; exact ⟨z.re, ht, hzr.symm⟩
        · intro ht; rw [Finset.mem_image] at ht; obtain ⟨t, htS, htz⟩ := ht
          have heq : t = z.re := by simpa using congrArg Complex.re htz
          rwa [← heq]
      simp [hiff]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    have hfilt : (hbZerosInDisc D R).filter (fun z => z ∈ D.S.image (fun t : ℝ => (t : ℂ))) =
        D.S.image (fun t : ℝ => (t : ℂ)) := by
      ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hz; exact hS_sub hz
    rw [hfilt, Finset.sum_image hinj]
    have hsum_w : ∑ t ∈ D.S, hbWeight D (t : ℂ) = hbWeight D (D.tm : ℂ) + hbTopWeights D := by
      unfold hbTopWeights
      exact (Finset.add_sum_erase D.S (fun t => hbWeight D (t : ℂ)) D.tm_mem).symm
    calc ∑ t ∈ D.S, 2 * (M_pow * C1_q) * hbWeight D (t : ℂ) * ℓ
        = 2 * (M_pow * C1_q) * (∑ t ∈ D.S, hbWeight D (t : ℂ)) * ℓ := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by rw [hsum_w]
  unfold hbNodeSum
  rw [Finset.sum_neg_distrib, h_ell_sum] at hsum_lb
  linarith only [hsum_lb]

/-- **`P_theta_bound` (`wone:ftlfwtnodes`) at a general strict HB level**, at `ℓ = θ x̃`, `x̃ = u_T - t_{m₀}`:
`hbNodeSum ≥ (κ_* w_{m₀}/2 - 2 e^{M_S+1} C₁ W_top θ) x̃` for `k₀ ≤ R/5` and `2 (k₀ + 1) |t_{m₀}| ≤ R`
(the secant bound `Re Ψ(t_{m₀} + θ x̃) ≥ κ_* x̃` at the terminal node and the slope bound `C₁` at the other sites). -/
theorem hb_nodes_theta (D : ShellHBData) {Ψ : ℂ → ℂ} {R_dom u_T R d θ : ℝ}
    {u_site : ℝ → ℝ}
    (hAn : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R_dom))
    (hsign : ∀ x ∈ Icc (-R_dom) u_T, 0 ≤ (Ψ (x : ℂ)).re)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (htm_uT : D.tm < u_T)
    (hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
      (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) Ψ u_T)
    (hR_S : max (D.S.sup' D.S_nonempty (fun s => |s|) + 1) 10 ≤ R)
    (hRA : R + 1 ≤ R_dom)
    (hsites : ∀ t ∈ D.S.erase D.tm, |u_site t - t| ≤ d ∧ |u_site t| ≤ R_dom ∧
      0 ≤ (Ψ (u_site t : ℂ)).re)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hℓ_lb : d ≤ θ * (u_T - D.tm))
    (hℓ_ub : θ * (u_T - D.tm) ≤ min (shellHBQuantData D).1.1 (min (hbZeroGapBelow D) 1))
    {k₀ : ℕ} (hk0R : (k₀ : ℝ) ≤ R / 5) (hR_tm : 2 * ((k₀ : ℝ) + 1) * (-D.tm) ≤ R) :
    let M_S := D.S.sup' D.S_nonempty (fun s => |s|)
    let C1_q := (shellHBQuantData D).1.2.2
    let κ_q := (shellHBQuantData D).1.2.1
    let M_pow := Real.exp (M_S + 1);
    (κ_q * hbWeight D (D.tm : ℂ) / 2 - 2 * (M_pow * C1_q) * hbTopWeights D * θ) * (u_T - D.tm) ≤
      hbNodeSum D Ψ R (θ * (u_T - D.tm)) k₀ := by
  intro M_S C1_q κ_q M_pow
  set ℓ := θ * (u_T - D.tm) with hℓ_def
  have hδ_le_q : (shellHBQuantData D).1.1 ≤ 1 / 4 := (shellHBQuantData D).2.2.1
  have hκ_pos : 0 < κ_q := (shellHBQuantData D).2.2.2.1
  have hC1_pos : 0 < C1_q := (shellHBQuantData D).2.2.2.2.1
  have hM_S_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun s => |s|) D.tm_mem)
  have hMpow_ge1 : 1 ≤ M_pow := Real.one_le_exp (by linarith)
  have hR10 : 10 ≤ R := (le_max_right _ _).trans hR_S
  have hR_pos : 0 < R := by linarith
  have hR5 : max M_S 5 ≤ R :=
    (max_le_max (by linarith : M_S ≤ M_S + 1) (by norm_num : (5 : ℝ) ≤ 10)).trans hR_S
  have hMS1R : M_S + 1 ≤ R := (le_max_left _ _).trans hR_S
  have hux : 0 ≤ u_T - D.tm := (sub_pos.mpr htm_uT).le
  have hℓ0 : 0 ≤ ℓ := mul_nonneg hθ0.le hux
  have hℓ_delta : ℓ ≤ (shellHBQuantData D).1.1 := hℓ_ub.trans (min_le_left _ _)
  have hℓ_gap : ℓ ≤ hbZeroGapBelow D := hℓ_ub.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓ_q : ℓ ≤ 1 / 4 := hℓ_delta.trans hδ_le_q
  have hS_sub : D.S.image (fun t : ℝ => (t : ℂ)) ⊆ hbZerosInDisc D R := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨t, htS, rfl⟩ := hz
    refine (mem_hbZerosInDisc D).mpr ⟨D.S_zero htS, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) htS
    linarith
  have hS_dom : ∀ s ∈ D.S, |s| + 1 / 2 ≤ R_dom := fun s hs => by
    have h1 : |s| ≤ M_S := Finset.le_sup' (fun s => |s|) hs
    linarith
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
  obtain ⟨huT_neg, huT_abs⟩ := hb_uT_range D htm_uT hB2
  have htm_M : |D.tm| ≤ M_S := Finset.le_sup' (fun s => |s|) D.tm_mem
  -- terminal node
  have htm_term_lb : (κ_q * hbWeight D (D.tm : ℂ) / 2) * (u_T - D.tm) ≤
      ((Ψ ((D.tm : ℂ) + (ℓ : ℂ)) * (1 + (D.tm : ℂ) / (R : ℂ)) ^ (k₀ + 1)) *
        (airyPQD D.P D.Q (D.tm : ℂ) / airyPQN' D.P D.Q (D.tm : ℂ) ^ 2)).re := by
    have hwt_pos : 0 < hbWeight D (D.tm : ℂ) := (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
    have huT_sub_δ : u_T - D.tm ≤ (shellHBQuantData D).1.1 := hB2.uT_sub_le.trans (min_le_left _ _)
    have hdom : ∀ x ∈ Icc (D.tm + ℓ) u_T, |x| ≤ R_dom := fun x hx => by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, (abs_le.mp huT_abs).1, neg_abs_le D.tm,
        hMS1R, hRA, abs_nonneg D.tm, le_abs_self D.tm, htm_M, hℓ0]
    have hsl : ∀ x ∈ Icc (D.tm + ℓ) u_T, (deriv Ψ (x : ℂ)).re ≤ -2 * κ_q := fun x hx =>
      hB2.deriv_re_le x ⟨by linarith [hx.1, hℓ0], by linarith [hx.2]⟩
    have htmℓ_le_uT : D.tm + ℓ ≤ u_T := by
      have : ℓ ≤ u_T - D.tm := by nlinarith [hθ1, htm_uT]
      linarith
    have h_sec := re_secant_lower hAn hdom htmℓ_le_uT hsl
    have h_uT_sign : 0 ≤ (Ψ (u_T : ℂ)).re := hsign u_T
      ⟨by linarith [(abs_le.mp huT_abs).1, neg_abs_le D.tm, htm_M, hMS1R, hRA], le_rfl⟩
    have h_psi_tm : κ_q * (u_T - D.tm) ≤ (Ψ ((D.tm + ℓ : ℝ) : ℂ)).re := by
      have hlen : (1 / 2 : ℝ) * (u_T - D.tm) ≤ u_T - (D.tm + ℓ) := by
        have : u_T - (D.tm + ℓ) = (1 - θ) * (u_T - D.tm) := by rw [hℓ_def]; ring
        rw [this]; nlinarith [htm_uT]
      have h1 : 2 * κ_q * ((1 / 2 : ℝ) * (u_T - D.tm)) ≤ 2 * κ_q * (u_T - (D.tm + ℓ)) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      linarith
    have hw_half : (1 / 2 : ℝ) ≤ (1 + D.tm / R) ^ (k₀ + 1) :=
      hb_node_pow_ge_half k₀ hR_tm htm_neg
    have hpow_bd := hb_node_pow_upper hM_S_nn hR5
      (by linarith [(abs_le.mp htm_M).1, neg_abs_le D.tm, hMS1R]) (abs_le.mp htm_M).2 hk0R
    have h_prod_lb : (1 / 2 : ℝ) * (κ_q * (u_T - D.tm)) ≤
        (1 + D.tm / R) ^ (k₀ + 1) * (Ψ ((D.tm + ℓ : ℝ) : ℂ)).re := by
      have hκu_nn : 0 ≤ κ_q * (u_T - D.tm) := mul_nonneg hκ_pos.le hux
      have hA := mul_le_mul_of_nonneg_left h_psi_tm hpow_bd.1
      have h_mul_k := mul_nonneg (by linarith only [hw_half] : 0 ≤ (1 + D.tm / R) ^ (k₀ + 1) - 1 / 2)
        hκu_nn
      linarith only [hA, h_mul_k]
    rw [hb_node_term_eq' D Ψ k₀ (D.S_zero D.tm_mem)]
    simp only [Complex.ofReal_re]
    have h_mul := mul_le_mul_of_nonneg_right h_prod_lb hwt_pos.le
    linarith only [h_mul]
  have hother_lb : ∀ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
      -(if z.re ∈ D.S.erase D.tm then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) ≤
      ((Ψ (z + (ℓ : ℂ)) * (1 + z / (R : ℂ)) ^ (k₀ + 1)) *
        (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re := by
    intro z hz
    rw [Finset.mem_erase] at hz
    obtain ⟨hz_ne_tm, hz_in⟩ := hz
    obtain ⟨hz0, hzR⟩ := (mem_hbZerosInDisc D).mp hz_in
    have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
    have hzw : 0 ≤ hbWeight D z := hbWeight_nonneg_of_zero D hz0
    have hz_abs : |z.re| ≤ R := hb_zeros_re_abs_le' D hz0 hzR
    have hz_re_ne : z.re ≠ D.tm := fun h => hz_ne_tm (by rw [hzr, h])
    have hz_M : z.re ≤ M_S := by
      by_cases hzS : z.re ∈ D.S
      · exact (abs_le.mp (Finset.le_sup' (fun s => |s|) hzS)).2
      · have hlt := D.S_top z.re (hzr ▸ hz0) hzS D.tm D.tm_mem
        linarith only [hlt, le_abs_self D.tm, Finset.le_sup' (fun s => |s|) D.tm_mem]
    have hpow_bd := hb_node_pow_upper hM_S_nn hR5 (abs_le.mp hz_abs).1 hz_M hk0R
    rw [hb_node_term_eq' D Ψ k₀ hz0]
    by_cases hzS : z.re ∈ D.S.erase D.tm
    · simp only [hzS, reduceIte]
      have hzS' : z.re ∈ D.S := (Finset.mem_erase.mp hzS).2
      obtain ⟨hu_diff, hu_A, hu_sign⟩ := hsites z.re hzS
      have hre_psi := hb_site_re_lb hAn hd hℓ0 (hℓ_lb) hℓ_q (hS_dom z.re hzS') hu_diff hu_sign
        (fun x hx => hB2.deriv_norm_le z.re hzS' x hx)
      have h_mul1 : -(M_pow * (2 * C1_q * ℓ)) ≤
          (1 + z.re / R) ^ (k₀ + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re := by
        have hpos_b : 0 ≤ 2 * C1_q * ℓ := by positivity
        have h1 : -(M_pow * (2 * C1_q * ℓ)) ≤ -((1 + z.re / R) ^ (k₀ + 1) * (2 * C1_q * ℓ)) := by
          have := mul_le_mul_of_nonneg_right hpow_bd.2 hpos_b
          linarith only [this]
        have h2 : -((1 + z.re / R) ^ (k₀ + 1) * (2 * C1_q * ℓ)) ≤
            (1 + z.re / R) ^ (k₀ + 1) * (Ψ ((z.re + ℓ : ℝ) : ℂ)).re := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hre_psi hpow_bd.1
        linarith only [h1, h2]
      have h_fin := mul_le_mul_of_nonneg_right h_mul1 hzw
      linarith only [h_fin]
    · simp only [hzS, reduceIte, neg_zero]
      have hz_not_S : z.re ∉ D.S := fun h => hzS (Finset.mem_erase.mpr ⟨hz_re_ne, h⟩)
      have hz_lt : z.re < D.tm := D.S_top z.re (hzr ▸ hz0) hz_not_S D.tm D.tm_mem
      have hgap := hbZeroGapBelow_spec D (hzr ▸ hz0) hz_lt
      have hzℓ_le : z.re + ℓ ≤ u_T := by linarith only [hgap, hℓ_gap, htm_uT]
      have hsg : 0 ≤ (Ψ ((z.re + ℓ : ℝ) : ℂ)).re :=
        hsign _ ⟨by linarith only [(abs_le.mp hz_abs).1, hℓ0, hRA], hzℓ_le⟩
      exact mul_nonneg (mul_nonneg hpow_bd.1 hsg) hzw
  have htm_mem_disc : (D.tm : ℂ) ∈ hbZerosInDisc D R :=
    hS_sub (Finset.mem_image.mpr ⟨D.tm, D.tm_mem, rfl⟩)
  have hsplit : hbNodeSum D Ψ R ℓ k₀ =
      ((Ψ ((D.tm : ℂ) + (ℓ : ℂ)) * (1 + (D.tm : ℂ) / (R : ℂ)) ^ (k₀ + 1)) *
        (airyPQD D.P D.Q (D.tm : ℂ) / airyPQN' D.P D.Q (D.tm : ℂ) ^ 2)).re +
      ∑ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
        ((Ψ (z + (ℓ : ℂ)) * (1 + z / (R : ℂ)) ^ (k₀ + 1)) *
          (airyPQD D.P D.Q z / airyPQN' D.P D.Q z ^ 2)).re := by
    unfold hbNodeSum
    exact (Finset.add_sum_erase (hbZerosInDisc D R) _ htm_mem_disc).symm
  have hsum_other := Finset.sum_le_sum hother_lb
  have h_top_sum : ∑ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
      (if z.re ∈ D.S.erase D.tm then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) =
      2 * (M_pow * C1_q) * hbTopWeights D * ℓ := by
    have hinj : ∀ a ∈ D.S.erase D.tm, ∀ b ∈ D.S.erase D.tm, (a : ℂ) = (b : ℂ) → a = b :=
      fun _ _ _ _ h => Complex.ofReal_injective h
    have hsub : ∀ z ∈ (hbZerosInDisc D R).erase (D.tm : ℂ),
        (if z.re ∈ D.S.erase D.tm then 2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) =
        (if z ∈ (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ)) then
          2 * (M_pow * C1_q) * hbWeight D z * ℓ else 0) := by
      intro z hz
      obtain ⟨_, hz_in⟩ := Finset.mem_erase.mp hz
      obtain ⟨hz0, _⟩ := (mem_hbZerosInDisc D).mp hz_in
      have hzr := airyPQ_zero_eq_ofReal D.hHB hz0
      have hiff : z.re ∈ D.S.erase D.tm ↔ z ∈ (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ)) := by
        constructor
        · intro ht; rw [Finset.mem_image]; exact ⟨z.re, ht, hzr.symm⟩
        · intro ht; rw [Finset.mem_image] at ht; obtain ⟨t, htS, htz⟩ := ht
          have heq : t = z.re := by simpa using congrArg Complex.re htz
          rwa [← heq]
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    have hfilt : ((hbZerosInDisc D R).erase (D.tm : ℂ)).filter
          (fun z => z ∈ (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ))) =
        (D.S.erase D.tm).image (fun t : ℝ => (t : ℂ)) := by
      ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp, Finset.mem_erase, Finset.mem_image]
      rintro ⟨t, ht, rfl⟩
      exact ⟨fun h => ht.1 (Complex.ofReal_injective h),
        hS_sub (Finset.mem_image.mpr ⟨t, ht.2, rfl⟩)⟩
    rw [hfilt, Finset.sum_image hinj]
    unfold hbTopWeights
    rw [Finset.mul_sum, Finset.sum_mul]
  have h_ell_mul : 2 * (M_pow * C1_q) * hbTopWeights D * ℓ =
      (2 * (M_pow * C1_q) * hbTopWeights D * θ) * (u_T - D.tm) := by
    rw [hℓ_def]; ring
  rw [Finset.sum_neg_distrib, h_top_sum] at hsum_other
  have hshift_tm : (D.tm : ℂ) + (ℓ : ℂ) = ((D.tm + ℓ : ℝ) : ℂ) := by push_cast; ring
  linarith only [hsplit, htm_term_lb, hsum_other, h_ell_mul]

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.hb_nodes_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_nodes_lb

/-- info: 'FormalResearch.ModularBootstrap.FixedWeightBand.hb_nodes_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_nodes_theta

end FormalResearch.ModularBootstrap.FixedWeightBand
