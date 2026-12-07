module

public import FormalResearch.SignUncertainty.AiryCircleCauchy

/-!
# Division at Finitely Many Exceptional Nodes (`airy_poisson.tex`, Lemma Q3 / `ap:finite-exception`)

Source: `CFT/common/airy_poisson.tex`, **Lemma Q3** (`ap:finite-exception`, lines 534–565).

Let `N ≢ 0` be real entire with only simple real zeros giving an absolutely convergent positive
quadrature on `𝒢` (`InAiryClass`), satisfying `|N(z)|² ≲ (1 + |z|)^{m - 3/2} e(z)` globally and
`|N(z)|² ≳ (1 + |z|)^{m - 3/2} e(z)` on circles `|z| = s → ∞` (for any `m : ℕ`; the hypothesis
`m ≥ 1` of the paper is not needed by the proof). For any finite set `J` of zeros of `N`
(`r = J.card`):

* `airy_finite_exception_vanish`: positivity quadrature forces `∫ H = 0` and `H(t) = 0` at every
  zero `t` of `N`.
* `airy_finite_exception_exists`: for every real polynomial `R` with `R = 0 ∨ R.natDegree + m ≤ r`,
  there is a unique entire `H` with `H(z) ∏_{t ∈ J} (t - z) = N(z)² R(z)`; it belongs to `𝒢`,
  satisfies `∫ H = 0`, vanishes at every zero of `N`, and has `H'(t) = 0` at every zero `t ∉ J`.
* `airy_finite_exception`: full equivalence (`ap:finite-exception`, Lemma Q3): `H ∈ 𝒢` satisfies
  `∫ H ≥ 0`, `H(t) ≤ 0` at every zero `t` of `N`, and `H'(t) = 0` at every zero `t ∉ J` iff `H`
  is entire and `H(z) ∏_{t ∈ J} (t - z) = N(z)² R(z)` for a real polynomial `R` with
  `R = 0 ∨ R.natDegree + m ≤ J.card`.
-/

@[expose] public section

open Complex Polynomial MeasureTheory Filter Topology Metric Set intervalIntegral
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-- Positivity quadrature step: if `H ∈ 𝒢`, `∫ H ≥ 0`, and `H(t) ≤ 0` at every zero `t` of `N`,
then `H` vanishes at every zero of `N` and `∫ H = 0`. -/
theorem airy_finite_exception_vanish
    {N : ℂ → ℂ} {w : {t : ℝ // N (t : ℂ) = 0} → ℝ} (hw_pos : ∀ t, 0 < w t)
    (hquad : ∀ F : ℂ → ℂ, InAiryClass F →
      HasSum (fun t : {t : ℝ // N (t : ℂ) = 0} => (F (t.1 : ℂ)).re * w t)
        (∫ x : ℝ, (F (x : ℂ)).re))
    {H : ℂ → ℂ} (hH : InAiryClass H)
    (hHint : 0 ≤ ∫ x : ℝ, (H (x : ℂ)).re)
    (hHnodes : ∀ t : ℝ, N (t : ℂ) = 0 → (H (t : ℂ)).re ≤ 0) :
    (∫ x : ℝ, (H (x : ℂ)).re) = 0 ∧ ∀ t : ℝ, N (t : ℂ) = 0 → H (t : ℂ) = 0 := by
  have hq := hquad H hH
  have hnonpos : ∀ t : {t : ℝ // N (t : ℂ) = 0}, (H (t.1 : ℂ)).re * w t ≤ 0 := fun t =>
    mul_nonpos_of_nonpos_of_nonneg (hHnodes t.1 t.2) (hw_pos t).le
  have hneg_sum : HasSum (fun t : {t : ℝ // N (t : ℂ) = 0} => -((H (t.1 : ℂ)).re * w t))
      (-(∫ x : ℝ, (H (x : ℂ)).re)) := hq.neg
  have hterm_zero : ∀ t : {t : ℝ // N (t : ℂ) = 0}, (H (t.1 : ℂ)).re * w t = 0 := by
    intro t
    have hle := le_hasSum hneg_sum t fun s _ => neg_nonneg.mpr (hnonpos s)
    linarith only [hle, hHint, hnonpos t]
  have hvan : ∀ t : ℝ, N (t : ℂ) = 0 → H (t : ℂ) = 0 := by
    intro t ht
    have h0 := hterm_zero ⟨t, ht⟩
    have hre0 : (H (t : ℂ)).re = 0 := (mul_eq_zero.mp h0).resolve_right (hw_pos ⟨t, ht⟩).ne'
    exact Complex.ext hre0 (hH.2.2.2 t)
  have hint0 : (∫ x : ℝ, (H (x : ℂ)).re) = 0 := by
    have hzero : HasSum (fun t : {t : ℝ // N (t : ℂ) = 0} => (H (t.1 : ℂ)).re * w t) 0 := by
      have : (fun t : {t : ℝ // N (t : ℂ) = 0} => (H (t.1 : ℂ)).re * w t) = fun _ => 0 :=
        funext hterm_zero
      rw [this]; exact hasSum_zero
    exact hq.unique hzero
  exact ⟨hint0, hvan⟩


/-! ### Part 4: Converse existence and Lemma Q3 (`ap:finite-exception`) -/

/-- **Converse existence for Lemma Q3 (`ap:finite-exception`)**: for every real polynomial `R` with
`R = 0 ∨ R.natDegree + m ≤ J.card`, there is a unique entire `H` satisfying
`H(z) ∏_{t ∈ J} (t - z) = N(z)² R(z)`; it lies in `𝒢`, has `∫ H = 0`, vanishes at every zero of
`N`, and satisfies `H'(t) = 0` at every zero `t ∉ J`. -/
theorem airy_finite_exception_exists
    {N : ℂ → ℂ} (hNd : Differentiable ℂ N)
    (hNreal : ∀ x : ℝ, (N (x : ℂ)).im = 0)
    {w : {t : ℝ // N (t : ℂ) = 0} → ℝ}
    (hquad : ∀ F : ℂ → ℂ, InAiryClass F →
      HasSum (fun t : {t : ℝ // N (t : ℂ) = 0} => (F (t.1 : ℂ)).re * w t)
        (∫ x : ℝ, (F (x : ℂ)).re))
    (m : ℕ)
    (hNhi : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, ‖N z‖ ^ 2 ≤ C * (1 + ‖z‖) ^ ((m : ℝ) - 3 / 2) * airyEnv z)
    (J : Finset ℝ) (hJz : ∀ t ∈ J, N (t : ℂ) = 0)
    (R : ℝ[X]) (hdeg : R = 0 ∨ R.natDegree + m ≤ J.card) :
    ∃! H : ℂ → ℂ, Differentiable ℂ H ∧
      (∀ z : ℂ, H z * ∏ t ∈ J, ((t : ℂ) - z) = N z ^ 2 * Polynomial.aeval z R) ∧
      InAiryClass H ∧
      (∫ x : ℝ, (H (x : ℂ)).re) = 0 ∧
      (∀ t : ℝ, N (t : ℂ) = 0 → H (t : ℂ) = 0) ∧
      (∀ t : ℝ, N (t : ℂ) = 0 → t ∉ J → deriv H (t : ℂ) = 0) := by
  classical
  obtain ⟨ψ, hψd, hψeq⟩ := entire_div_prod_sub J hNd hJz
  let H : ℂ → ℂ := fun z => N z * ψ z * Polynomial.aeval z R
  have hRdiff : Differentiable ℂ (fun z : ℂ => Polynomial.aeval z R) := by
    have heq : (fun z : ℂ => Polynomial.aeval z R) = fun z : ℂ => (R.map (algebraMap ℝ ℂ)).eval z := by
      funext z; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [heq]; exact Polynomial.differentiable _
  have hHd : Differentiable ℂ H := (hNd.mul hψd).mul hRdiff
  have hHeq : ∀ z : ℂ, H z * ∏ t ∈ J, ((t : ℂ) - z) = N z ^ 2 * Polynomial.aeval z R := by
    intro z
    dsimp [H]
    calc N z * ψ z * Polynomial.aeval z R * ∏ t ∈ J, ((t : ℂ) - z)
        = N z * (ψ z * ∏ t ∈ J, ((t : ℂ) - z)) * Polynomial.aeval z R := by ring
      _ = N z * N z * Polynomial.aeval z R := by rw [← hψeq z]
      _ = N z ^ 2 * Polynomial.aeval z R := by ring
  have hHreal : ∀ x : ℝ, (H (x : ℂ)).im = 0 := by
    have hfin : {x : ℝ | ∏ t ∈ J, (x - t) = 0}.Finite := by
      refine J.finite_toSet.subset fun x hx => ?_
      obtain ⟨t, ht, h0⟩ := Finset.prod_eq_zero_iff.mp hx
      exact (sub_eq_zero.mp h0) ▸ ht
    have hdense : Dense {x : ℝ | ∏ t ∈ J, (x - t) = 0}ᶜ := hfin.countable.dense_compl ℝ
    have hcont_im : Continuous (fun x : ℝ => (H (x : ℂ)).im) :=
      Complex.continuous_im.comp (hHd.continuous.comp Complex.continuous_ofReal)
    have hzero_on : ∀ x ∈ {x : ℝ | ∏ t ∈ J, (x - t) = 0}ᶜ, (H (x : ℂ)).im = 0 := by
      intro x hx
      have hprod_ne : ∏ t ∈ J, (t - x) ≠ 0 := by
        intro h0
        apply hx
        obtain ⟨t, ht, ht0⟩ := Finset.prod_eq_zero_iff.mp h0
        exact Finset.prod_eq_zero ht (by linarith only [sub_eq_zero.mp ht0])
      have heq_x := congrArg Complex.im (hHeq (x : ℂ))
      have hprod_c : ∏ t ∈ J, ((t : ℂ) - (x : ℂ)) = ((∏ t ∈ J, (t - x) : ℝ) : ℂ) := by
        push_cast; rfl
      have hNx : N (x : ℂ) = (((N (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hNreal x)
      have hRx : Polynomial.aeval (x : ℂ) R = ((R.eval x : ℝ) : ℂ) := by
        have h := Polynomial.aeval_algebraMap_apply ℂ x R
        simpa using h
      rw [hprod_c, hNx, hRx, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.im_mul_ofReal, Complex.ofReal_im] at heq_x
      exact (mul_eq_zero.mp heq_x).resolve_right hprod_ne
    exact congrFun (Continuous.ext_on hdense hcont_im continuous_const hzero_on)
  have hH_bound : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u : ℂ, ‖H u‖ ≤ C₁ * (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u := by
    rcases hdeg with rfl | hdeg_le
    · refine ⟨0, le_rfl, fun u => ?_⟩
      simp [H]
    · obtain ⟨C, hC, hN2⟩ := hNhi
      set T : ℝ := ∑ t ∈ J, |t| with hT_def
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
      set A : ℝ := max 1 (2 * T + 1) with hA_def
      have hA1 : 1 ≤ A := le_max_left _ _
      have hA0 : 0 ≤ A := by linarith only [hA1]
      set BR : ℝ := ∑ k ∈ Finset.range (R.natDegree + 1), |R.coeff k| with hBR_def
      have hBR0 : 0 ≤ BR := Finset.sum_nonneg fun _ _ => abs_nonneg _
      set C_out : ℝ := C * BR * 4 ^ J.card with hCout_def
      have hCout0 : 0 ≤ C_out := by positivity
      have h_out : ∀ u : ℂ, A ≤ ‖u‖ → ‖H u‖ ≤ C_out * (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u := by
        intro u hu
        have hu1 : 1 ≤ ‖u‖ := hA1.trans hu
        have hu2T : 2 * T + 1 ≤ ‖u‖ := (le_max_right _ _).trans hu
        have h1u : 1 + ‖u‖ ≤ 2 * ‖u‖ := by linarith only [hu1]
        have h1u_pos : 0 < 1 + ‖u‖ := by linarith only [hu1]
        have hprod_lo : ((1 + ‖u‖) / 4) ^ J.card ≤ ‖∏ t ∈ J, ((t : ℂ) - u)‖ := by
          rw [norm_prod]
          calc ((1 + ‖u‖) / 4) ^ J.card = ∏ _t ∈ J, ((1 + ‖u‖) / 4) := by rw [Finset.prod_const]
            _ ≤ ∏ t ∈ J, ‖(t : ℂ) - u‖ := by
                gcongr with t ht
                have htT : |t| ≤ T :=
                  Finset.single_le_sum (f := fun s => |s|) (fun _ _ => abs_nonneg _) ht
                have hrev := norm_sub_norm_le u (t : ℂ)
                rw [Complex.norm_real, Real.norm_eq_abs] at hrev
                rw [norm_sub_rev]
                linarith only [hrev, htT, hu2T, h1u]
        have hprod_pos : 0 < ((1 + ‖u‖) / 4) ^ J.card := by positivity
        have hmul_norm : ‖H u‖ * ‖∏ t ∈ J, ((t : ℂ) - u)‖ = ‖N u‖ ^ 2 * ‖Polynomial.aeval u R‖ := by
          rw [← norm_mul, hHeq u, norm_mul, norm_pow]
        have hnum : ‖N u‖ ^ 2 * ‖Polynomial.aeval u R‖ ≤
            C * BR * (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2 + (R.natDegree : ℝ)) * airyEnv u := by
          have h1 := hN2 u
          have h2 := norm_aeval_real_poly_le R u
          have hexp : (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2) * (1 + ‖u‖) ^ R.natDegree =
              (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2 + (R.natDegree : ℝ)) := by
            rw [Real.rpow_add h1u_pos, Real.rpow_natCast]
          have henv0 : 0 ≤ airyEnv u := (airyEnv_pos u).le
          calc ‖N u‖ ^ 2 * ‖Polynomial.aeval u R‖
              ≤ (C * (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2) * airyEnv u) * (BR * (1 + ‖u‖) ^ R.natDegree) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = C * BR * ((1 + ‖u‖) ^ ((m : ℝ) - 3 / 2) * (1 + ‖u‖) ^ R.natDegree) * airyEnv u := by
                ring
            _ = _ := by rw [hexp]
        have hle_mul : ‖H u‖ * ((1 + ‖u‖) / 4) ^ J.card ≤
            C * BR * (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2 + (R.natDegree : ℝ)) * airyEnv u := by
          calc ‖H u‖ * ((1 + ‖u‖) / 4) ^ J.card
              ≤ ‖H u‖ * ‖∏ t ∈ J, ((t : ℂ) - u)‖ :=
                mul_le_mul_of_nonneg_left hprod_lo (norm_nonneg _)
            _ = ‖N u‖ ^ 2 * ‖Polynomial.aeval u R‖ := hmul_norm
            _ ≤ _ := hnum
        have hdiv : ‖H u‖ ≤
            (C * BR * (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2 + (R.natDegree : ℝ)) * airyEnv u) /
              ((1 + ‖u‖) / 4) ^ J.card := (le_div_iff₀ hprod_pos).mpr hle_mul
        have hpow_le : (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2 + (R.natDegree : ℝ)) / (1 + ‖u‖) ^ J.card ≤
            (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (1 + ‖u‖) J.card, ← Real.rpow_sub h1u_pos]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hu1]) ?_
          have hcast : (R.natDegree : ℝ) + (m : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hdeg_le
          linarith only [hcast]
        have hsimp : (C * BR * (1 + ‖u‖) ^ ((m : ℝ) - 3 / 2 + (R.natDegree : ℝ)) * airyEnv u) /
            ((1 + ‖u‖) / 4) ^ J.card =
            C_out * ((1 + ‖u‖) ^ ((m : ℝ) - 3 / 2 + (R.natDegree : ℝ)) / (1 + ‖u‖) ^ J.card) *
              airyEnv u := by
          rw [hCout_def, div_pow]
          field_simp [pow_ne_zero J.card h1u_pos.ne']
        rw [hsimp] at hdiv
        exact hdiv.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le hCout0) (airyEnv_pos u).le)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) A).exists_bound_of_continuousOn
        hHd.continuous.continuousOn
      set e0 : ℝ := Real.exp (-(4 / 3) * A ^ (3 / 2 : ℝ)) with he0_def
      set m1 : ℝ := min 1 ((1 + A) ^ (-(3 / 2 : ℝ))) with hm1_def
      have he0_pos : 0 < e0 := Real.exp_pos _
      have hm1_pos : 0 < m1 := lt_min one_pos (Real.rpow_pos_of_pos (by linarith only [hA1]) _)
      refine ⟨max C_out (|M| / (m1 * e0)), le_max_of_le_left hCout0, fun u => ?_⟩
      by_cases hu : ‖u‖ ≤ A
      · have h1 : ‖H u‖ ≤ |M| := (hM u (by simpa using hu)).trans (le_abs_self _)
        have h2 : m1 * e0 ≤ (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u :=
          mul_le_mul (at47_rpow_lower hu) (at47_env_lower hu hA0) he0_pos.le
            (Real.rpow_nonneg (by linarith only [norm_nonneg u]) _)
        have h3 : |M| ≤ |M| / (m1 * e0) * ((1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hm1_pos he0_pos)]
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        calc ‖H u‖ ≤ |M| / (m1 * e0) * ((1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u) := h1.trans h3
          _ ≤ max C_out (|M| / (m1 * e0)) * ((1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u) := by
              refine mul_le_mul_of_nonneg_right (le_max_right _ _) ?_
              exact mul_nonneg (Real.rpow_nonneg (by linarith only [norm_nonneg u]) _)
                (airyEnv_pos u).le
          _ = _ := by ring
      · have h1 := h_out u (not_le.mp hu).le
        calc ‖H u‖ ≤ C_out * (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u := h1
          _ ≤ max C_out (|M| / (m1 * e0)) * (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) * airyEnv u := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (Real.rpow_nonneg (by linarith only [norm_nonneg u]) _)) (airyEnv_pos u).le
  obtain ⟨C₁, hC₁, hHenv⟩ := hH_bound
  have hHi : Integrable (fun x : ℝ => H (x : ℂ)) := by
    refine Integrable.mono' (integrable_one_add_abs_neg_three_halves.const_mul C₁)
      (hHd.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h1 := hHenv (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right
      (mul_nonneg hC₁ (Real.rpow_nonneg (by linarith only [abs_nonneg x]) _))
      (airyEnv_ofReal_le_one x))
  have hHin : InAiryClass H := ⟨hHd, hHi, ⟨C₁, -(3 / 2 : ℝ), hC₁, hHenv⟩, hHreal⟩
  have hHvan : ∀ t : ℝ, N (t : ℂ) = 0 → H (t : ℂ) = 0 := by
    intro t ht; simp [H, ht]
  have hHderiv : ∀ t : ℝ, N (t : ℂ) = 0 → t ∉ J → deriv H (t : ℂ) = 0 := by
    intro t ht htJ
    have hψt : ψ (t : ℂ) = 0 := by
      have h := hψeq (t : ℂ)
      rw [ht] at h
      have hprod_ne : ∏ s ∈ J, ((s : ℂ) - (t : ℂ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro s hs h0
        have : s = t := by exact_mod_cast sub_eq_zero.mp h0
        exact htJ (this ▸ hs)
      exact (mul_eq_zero.mp h.symm).resolve_right hprod_ne
    have hd_Nψ : deriv (fun z => N z * ψ z) (t : ℂ) = 0 := by
      have hd := ((hNd (t : ℂ)).hasDerivAt.mul (hψd (t : ℂ)).hasDerivAt).deriv
      change deriv (fun z => N z * ψ z) (t : ℂ) = _ at hd
      rw [hd, ht, hψt]
      simp
    have hd_H : deriv H (t : ℂ) =
        deriv (fun z => N z * ψ z) (t : ℂ) * Polynomial.aeval (t : ℂ) R +
          (N (t : ℂ) * ψ (t : ℂ)) * deriv (fun z => Polynomial.aeval z R) (t : ℂ) := by
      have hd := (((hNd.mul hψd) (t : ℂ)).hasDerivAt.mul (hRdiff (t : ℂ)).hasDerivAt).deriv
      exact hd
    rw [hd_H, hd_Nψ, ht, hψt]
    simp
  have hHint : (∫ x : ℝ, (H (x : ℂ)).re) = 0 := by
    have hq := hquad H hHin
    have hzero : HasSum (fun t : {t : ℝ // N (t : ℂ) = 0} => (H (t.1 : ℂ)).re * w t) 0 := by
      have : (fun t : {t : ℝ // N (t : ℂ) = 0} => (H (t.1 : ℂ)).re * w t) = fun _ => 0 := by
        funext t; rw [hHvan t.1 t.2]; simp
      rw [this]; exact hasSum_zero
    exact hq.unique hzero
  refine ⟨H, ⟨hHd, hHeq, hHin, hHint, hHvan, hHderiv⟩, ?_⟩
  intro H' ⟨hH'd, hH'eq, _, _, _, _⟩
  funext z
  exact eq_of_mul_prod_sub_eq hH'd.continuous hHd.continuous (fun w => by rw [hH'eq w, hHeq w]) z

/-- **Lemma Q3 (`ap:finite-exception`, `CFT/common/airy_poisson.tex`, lines 534–565)**:
division at finitely many exceptional nodes.
Let `N ≢ 0` be real entire with only simple real zeros giving a positive quadrature on `𝒢`,
with `|N(z)|² ≲ (1 + |z|)^{m - 3/2} e(z)` globally and `|N(z)|² ≳ (1 + |z|)^{m - 3/2} e(z)` on
circles `|z| = s → ∞`. For any finite set `J` of zeros of `N` (`r = |J|`), a function `H : ℂ → ℂ`
belongs to `𝒢` with `∫ H ≥ 0`, `H(t) ≤ 0` at every zero `t` of `N`, and `H'(t) = 0` at every zero
`t ∉ J` if and only if `H` is entire and `H(z) ∏_{t ∈ J} (t - z) = N(z)² R(z)` for a real
polynomial `R` with `deg R ≤ r - m` (where a negative degree bound allows only `R = 0`, encoded as
`R = 0 ∨ R.natDegree + m ≤ J.card`). -/
theorem airy_finite_exception
    {N : ℂ → ℂ} (hNd : Differentiable ℂ N)
    (hNreal : ∀ x : ℝ, (N (x : ℂ)).im = 0)
    (hNne : ∃ z : ℂ, N z ≠ 0)
    (hNzeros : ∀ z : ℂ, N z = 0 → z.im = 0 ∧ deriv N z ≠ 0)
    {w : {t : ℝ // N (t : ℂ) = 0} → ℝ} (hw_pos : ∀ t, 0 < w t)
    (hquad : ∀ F : ℂ → ℂ, InAiryClass F →
      HasSum (fun t : {t : ℝ // N (t : ℂ) = 0} => (F (t.1 : ℂ)).re * w t)
        (∫ x : ℝ, (F (x : ℂ)).re))
    (m : ℕ)
    (hNhi : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, ‖N z‖ ^ 2 ≤ C * (1 + ‖z‖) ^ ((m : ℝ) - 3 / 2) * airyEnv z)
    (hNlo : ∃ c : ℝ, 0 < c ∧
      ∀ R : ℝ, ∃ s : ℝ, R ≤ s ∧ ∀ z : ℂ, ‖z‖ = s →
        c * (1 + s) ^ ((m : ℝ) - 3 / 2) * airyEnv z ≤ ‖N z‖ ^ 2)
    (J : Finset ℝ) (hJz : ∀ t ∈ J, N (t : ℂ) = 0)
    (H : ℂ → ℂ) :
    (InAiryClass H ∧
      0 ≤ ∫ x : ℝ, (H (x : ℂ)).re ∧
      (∀ t : ℝ, N (t : ℂ) = 0 → (H (t : ℂ)).re ≤ 0) ∧
      (∀ t : ℝ, N (t : ℂ) = 0 → t ∉ J → deriv H (t : ℂ) = 0))
    ↔
    (Differentiable ℂ H ∧
      ∃ R : ℝ[X], (R = 0 ∨ R.natDegree + m ≤ J.card) ∧
        ∀ z : ℂ, H z * ∏ t ∈ J, ((t : ℂ) - z) = N z ^ 2 * Polynomial.aeval z R) := by
  constructor
  · rintro ⟨hH, hHint, hHnodes, hHderiv⟩
    have ⟨hHd, hHi, _, hHreal⟩ := hH
    obtain ⟨-, hHvan⟩ := airy_finite_exception_vanish hw_pos hquad hH hHint hHnodes
    let P_J : ℂ → ℂ := fun z => ∏ t ∈ J, ((t : ℂ) - z)
    have hPJ_diff : Differentiable ℂ P_J := by
      dsimp [P_J]; fun_prop
    let φ : ℂ → ℂ := fun z => H z * P_J z
    have hφd : Differentiable ℂ φ := hHd.mul hPJ_diff
    have hzφ : ∀ z : ℂ, N z = 0 → φ z = 0 ∧ deriv φ z = 0 ∧ deriv N z ≠ 0 := by
      intro z hz
      obtain ⟨hzim, hN'ne⟩ := hNzeros z hz
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl hzim
      set x : ℝ := z.re
      rw [hzeq] at hz hN'ne ⊢
      have hHx : H (x : ℂ) = 0 := hHvan x hz
      refine ⟨by simp [φ, hHx], ?_, hN'ne⟩
      have hd : deriv φ (x : ℂ) =
          deriv H (x : ℂ) * P_J (x : ℂ) + H (x : ℂ) * deriv P_J (x : ℂ) :=
        deriv_mul (hHd (x : ℂ)) (hPJ_diff (x : ℂ))
      rw [hd, hHx, zero_mul, add_zero]
      by_cases hxJ : x ∈ J
      · have hPJ0 : P_J (x : ℂ) = 0 := Finset.prod_eq_zero hxJ (sub_self _)
        rw [hPJ0, mul_zero]
      · rw [hHderiv x hz hxJ, zero_mul]
    obtain ⟨R_c, hRcd, hRceq⟩ := EntireDiv.entire_exists_div_sq hφd hNd hzφ
    -- Cauchy estimate on circles `|z| = s → ∞`: `iteratedDeriv ℓ R_c 0 = 0` whenever `J.card - m < ℓ`.
    obtain ⟨c, hc, hcirc⟩ := hNlo
    set T : ℝ := ∑ t ∈ J, |t| with hT_def
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hderiv_van : ∀ ℓ : ℕ, (J.card : ℤ) - (m : ℤ) < (ℓ : ℤ) → iteratedDeriv ℓ R_c 0 = 0 := by
      intro ℓ hℓ
      set K : ℝ := (ℓ.factorial : ℝ) * (2 * π)⁻¹ * (4 * (1 + T) ^ J.card * 2 ^ J.card / c) *
          (∫ x : ℝ, ‖H (x : ℂ)‖) with hK_def
      have hK0 : 0 ≤ K := by
        have hI0 : 0 ≤ ∫ x : ℝ, ‖H (x : ℂ)‖ := integral_nonneg fun _ => norm_nonneg _
        positivity
      have hbound : ∀ s : ℝ, 1 ≤ s →
          (∀ z : ℂ, ‖z‖ = s → c * (1 + s) ^ ((m : ℝ) - 3 / 2) * airyEnv z ≤ ‖N z‖ ^ 2) →
          ‖iteratedDeriv ℓ R_c 0‖ ≤ K * s ^ (-(1 / 2 : ℝ)) := by
        intro s hs1 hNs
        have hs0 : 0 < s := by linarith only [hs1]
        have h1s_pos : 0 < 1 + s := by linarith only [hs1]
        have h1s_le : 1 + s ≤ 2 * s := by linarith only [hs1]
        have hpt : ∀ θ : ℝ, ‖R_c (circleMap 0 s θ)‖ ≤
            ((1 + T) ^ J.card * 2 ^ J.card / c) *
              (s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) *
              (‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) := by
          intro θ
          set z : ℂ := circleMap 0 s θ
          have hzn : ‖z‖ = s := by rw [norm_circleMap_zero, abs_of_pos hs0]
          have hNz := hNs z hzn
          have henv := airyEnv_pos z
          have hprod_le : ‖P_J z‖ ≤ ((1 + T) * (2 * s)) ^ J.card := by
            dsimp [P_J]
            rw [norm_prod]
            calc ∏ t ∈ J, ‖(t : ℂ) - z‖ ≤ ∏ _t ∈ J, ((1 + T) * (2 * s)) := by
                  gcongr with t ht
                  have htT : |t| ≤ T :=
                    Finset.single_le_sum (f := fun a => |a|) (fun _ _ => abs_nonneg _) ht
                  have htri := norm_sub_le (t : ℂ) z
                  rw [Complex.norm_real, Real.norm_eq_abs, hzn] at htri
                  nlinarith only [htri, htT, hs1, hT0]
              _ = _ := by rw [Finset.prod_const]
          have heq_n := congrArg norm (hRceq z)
          dsimp [φ] at heq_n
          rw [norm_mul, norm_mul, norm_pow] at heq_n
          have hA_pos : 0 < c * (1 + s) ^ ((m : ℝ) - 3 / 2) * airyEnv z := by positivity
          have hmul : ‖R_c z‖ * (c * (1 + s) ^ ((m : ℝ) - 3 / 2) * airyEnv z) ≤
              ‖H z‖ * ((1 + T) * (2 * s)) ^ J.card := by
            calc ‖R_c z‖ * (c * (1 + s) ^ ((m : ℝ) - 3 / 2) * airyEnv z)
                ≤ ‖R_c z‖ * ‖N z‖ ^ 2 := mul_le_mul_of_nonneg_left hNz (norm_nonneg _)
              _ = ‖H z‖ * ‖P_J z‖ := heq_n.symm
              _ ≤ ‖H z‖ * ((1 + T) * (2 * s)) ^ J.card :=
                mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
          have hdiv := (le_div_iff₀ hA_pos).mpr hmul
          refine hdiv.trans (le_of_eq ?_)
          rw [mul_pow, mul_pow]
          have hpow_ne : (1 + s) ^ ((m : ℝ) - 3 / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos h1s_pos _).ne'
          field_simp [hc.ne', hpow_ne, henv.ne']
        have hf_int : IntervalIntegrable
            (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) volume 0 (2 * π) :=
          (intervalIntegrable_norm_div_airyEnv_circle hHd hs0).2.2
        have hRc_cont : Continuous (fun θ : ℝ => ‖R_c (circleMap 0 s θ)‖) :=
          (hRcd.continuous.comp (continuous_circleMap 0 s)).norm
        have hint_le : ∫ θ in (0 : ℝ)..(2 * π), ‖R_c (circleMap 0 s θ)‖ ≤
            ((1 + T) ^ J.card * 2 ^ J.card / c) * (s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) *
              ∫ θ in (0 : ℝ)..(2 * π), ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith only [Real.pi_pos])
            (hRc_cont.intervalIntegrable _ _) (hf_int.const_mul _)
            fun θ _ => hpt θ
        have hcauchy := norm_cauchyCoeff_le_circle_integral (R := R_c) hs0 ℓ
        rw [cauchyCoeff_eq_iteratedDeriv hRcd hs0 ℓ, norm_mul, norm_inv, Complex.norm_natCast] at hcauchy
        have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
        have hiter_le : ‖iteratedDeriv ℓ R_c 0‖ ≤
            (ℓ.factorial : ℝ) * (2 * π * s ^ (ℓ + 1))⁻¹ *
              (s * ∫ θ in (0 : ℝ)..(2 * π), ‖R_c (circleMap 0 s θ)‖) := by
          have h := mul_le_mul_of_nonneg_left hcauchy hfac_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at h
          linarith only [h]
        have harc := airyClass_circle_integral_le_l1 hH hs0
        have h1s_lo : (1 / 4 : ℝ) * s ^ ((m : ℝ) - 3 / 2) ≤ (1 + s) ^ ((m : ℝ) - 3 / 2) := by
          rcases le_or_gt 0 ((m : ℝ) - 3 / 2) with hm_nn | hm_neg
          · have hle : s ^ ((m : ℝ) - 3 / 2) ≤ (1 + s) ^ ((m : ℝ) - 3 / 2) :=
              Real.rpow_le_rpow hs0.le (by linarith only) hm_nn
            have hsp : 0 ≤ s ^ ((m : ℝ) - 3 / 2) := Real.rpow_nonneg hs0.le _
            linarith only [hle, hsp]
          · have hm_ge : -(2 : ℝ) ≤ (m : ℝ) - 3 / 2 := by
              have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              linarith only [this]
            have hle1 : (2 * s) ^ ((m : ℝ) - 3 / 2) ≤ (1 + s) ^ ((m : ℝ) - 3 / 2) :=
              Real.rpow_le_rpow_of_nonpos h1s_pos h1s_le hm_neg.le
            rw [Real.mul_rpow (by norm_num) hs0.le] at hle1
            have h2pow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) - 3 / 2) := by
              have h1 : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ ((m : ℝ) - 3 / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
              norm_num at h1
              exact h1
            exact (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hs0.le _)).trans hle1
        have hpow_cmp : (s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) / s ^ (ℓ + 1) ≤
            4 * s ^ (-(1 / 2 : ℝ)) := by
          have hlo_pos : 0 < (1 / 4 : ℝ) * s ^ ((m : ℝ) - 3 / 2) := by positivity
          have hdiv1 : s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2) ≤
              s ^ J.card / ((1 / 4 : ℝ) * s ^ ((m : ℝ) - 3 / 2)) :=
            div_le_div_of_nonneg_left (by positivity) hlo_pos h1s_lo
          have hdiv2 := div_le_div_of_nonneg_right hdiv1 (by positivity : 0 ≤ s ^ (ℓ + 1))
          refine hdiv2.trans ?_
          have hrew : s ^ J.card / ((1 / 4 : ℝ) * s ^ ((m : ℝ) - 3 / 2)) / s ^ (ℓ + 1) =
              4 * s ^ ((J.card : ℝ) - (m : ℝ) + 1 / 2 - (ℓ : ℝ)) := by
            rw [← Real.rpow_natCast s J.card, ← Real.rpow_natCast s (ℓ + 1)]
            have hsub1 : s ^ (J.card : ℝ) / s ^ ((m : ℝ) - 3 / 2) / s ^ ((ℓ + 1 : ℕ) : ℝ) =
                s ^ ((J.card : ℝ) - ((m : ℝ) - 3 / 2) - ((ℓ + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_sub hs0, ← Real.rpow_sub hs0]
            have hexp_eq : (J.card : ℝ) - ((m : ℝ) - 3 / 2) - ((ℓ + 1 : ℕ) : ℝ) =
                (J.card : ℝ) - (m : ℝ) + 1 / 2 - (ℓ : ℝ) := by push_cast; ring
            rw [← hexp_eq, ← hsub1]
            ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine Real.rpow_le_rpow_of_exponent_le hs1 ?_
          have hle_int : (J.card : ℤ) - (m : ℤ) + 1 ≤ (ℓ : ℤ) := by omega
          have hle_real : (J.card : ℝ) - (m : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hle_int
          linarith only [hle_real]
        have hstep1 : s * ∫ θ in (0 : ℝ)..(2 * π), ‖R_c (circleMap 0 s θ)‖ ≤
            ((1 + T) ^ J.card * 2 ^ J.card / c) * (s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) *
              ∫ x : ℝ, ‖H (x : ℂ)‖ := by
          have h1 := mul_le_mul_of_nonneg_left hint_le hs0.le
          have h2 : s * (((1 + T) ^ J.card * 2 ^ J.card / c) * (s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) *
              ∫ θ in (0 : ℝ)..(2 * π), ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) =
              ((1 + T) ^ J.card * 2 ^ J.card / c) * (s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) *
              (s * ∫ θ in (0 : ℝ)..(2 * π), ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) := by ring
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left harc (by positivity))
        have hstep2 := hiter_le.trans (mul_le_mul_of_nonneg_left hstep1 (by positivity))
        have hrew2 : (ℓ.factorial : ℝ) * (2 * π * s ^ (ℓ + 1))⁻¹ *
            (((1 + T) ^ J.card * 2 ^ J.card / c) * (s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) *
              ∫ x : ℝ, ‖H (x : ℂ)‖) =
            (ℓ.factorial : ℝ) * (2 * π)⁻¹ * ((1 + T) ^ J.card * 2 ^ J.card / c) *
              (∫ x : ℝ, ‖H (x : ℂ)‖) * ((s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) / s ^ (ℓ + 1)) := by
          rw [mul_inv, div_eq_mul_inv]; ring
        rw [hrew2] at hstep2
        have hI0 : 0 ≤ ∫ x : ℝ, ‖H (x : ℂ)‖ := integral_nonneg fun _ => norm_nonneg _
        refine hstep2.trans ?_
        calc (ℓ.factorial : ℝ) * (2 * π)⁻¹ * ((1 + T) ^ J.card * 2 ^ J.card / c) *
              (∫ x : ℝ, ‖H (x : ℂ)‖) * ((s ^ J.card / (1 + s) ^ ((m : ℝ) - 3 / 2)) / s ^ (ℓ + 1))
            ≤ (ℓ.factorial : ℝ) * (2 * π)⁻¹ * ((1 + T) ^ J.card * 2 ^ J.card / c) *
                (∫ x : ℝ, ‖H (x : ℂ)‖) * (4 * s ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
          _ = K * s ^ (-(1 / 2 : ℝ)) := by rw [hK_def]; ring
      -- Let `s → ∞` along the sequence of good circles to deduce `iteratedDeriv ℓ R_c 0 = 0`.
      by_contra hne
      have hpos : 0 < ‖iteratedDeriv ℓ R_c 0‖ := norm_pos_iff.mpr hne
      set R_big : ℝ := max 1 ((2 * K / ‖iteratedDeriv ℓ R_c 0‖ + 1) ^ 2)
      obtain ⟨s, hsR, hNs⟩ := hcirc R_big
      have hs1 : 1 ≤ s := (le_max_left _ _).trans hsR
      have hs_big : (2 * K / ‖iteratedDeriv ℓ R_c 0‖ + 1) ^ 2 ≤ s := (le_max_right _ _).trans hsR
      have hsqrt_ge : 2 * K / ‖iteratedDeriv ℓ R_c 0‖ + 1 ≤ √s :=
        Real.le_sqrt_of_sq_le hs_big
      have hs0 : 0 < s := by linarith only [hs1]
      have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs0
      have hrpow_inv : s ^ (-(1 / 2 : ℝ)) = (√s)⁻¹ := by
        rw [Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
      have hbd := hbound s hs1 hNs
      rw [hrpow_inv] at hbd
      have hmul_bd : ‖iteratedDeriv ℓ R_c 0‖ * √s ≤ K := by
        have h := mul_le_mul_of_nonneg_right hbd hsqrt_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one] at h
      have hmul_lo : 2 * K + ‖iteratedDeriv ℓ R_c 0‖ ≤ ‖iteratedDeriv ℓ R_c 0‖ * √s := by
        have h := mul_le_mul_of_nonneg_left hsqrt_ge hpos.le
        have heq : ‖iteratedDeriv ℓ R_c 0‖ * (2 * K / ‖iteratedDeriv ℓ R_c 0‖ + 1) =
            2 * K + ‖iteratedDeriv ℓ R_c 0‖ := by field_simp [hpos.ne']
        rwa [heq] at h
      linarith only [hmul_bd, hmul_lo, hK0, hpos]
    -- Show `R_c` is real on `ℝ` using that `N` is nonzero on a dense set of `ℝ`.
    have hRc_real : ∀ x : ℝ, (R_c (x : ℂ)).im = 0 := by
      have hN_zero_ctbl : {x : ℝ | N (x : ℂ) = 0}.Countable := by
        have hNa : AnalyticOnNhd ℂ N univ := fun z _ => hNd.analyticAt z
        have h_iso : ∀ x : ℝ, N (x : ℂ) = 0 → ∀ᶠ y : ℝ in 𝓝[≠] x, N (y : ℂ) ≠ 0 := by
          intro x hx
          have hne_zero : ¬(∀ᶠ z : ℂ in 𝓝 (x : ℂ), N z = 0) := by
            intro hev
            have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (x : ℂ), N z = 0 :=
              (hev.filter_mono nhdsWithin_le_nhds).frequently
            obtain ⟨z₀, hz₀⟩ := hNne
            exact hz₀ (hNa.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
              (mem_univ (x : ℂ)) hfreq (mem_univ z₀))
          have h_ev := ((hNd.analyticAt (x : ℂ)).eventually_eq_zero_or_eventually_ne_zero).resolve_left hne_zero
          have hcomp : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds)
              (by filter_upwards [self_mem_nhdsWithin] with y hy; simpa using hy)
          exact hcomp.eventually h_ev
        have hdisc : ∀ x ∈ {x : ℝ | N (x : ℂ) = 0}, ∃ ε > 0,
            ∀ y ∈ {x : ℝ | N (x : ℂ) = 0}, |y - x| < ε → y = x := by
          intro x hx
          have hev := h_iso x hx
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨ε, hε, hball⟩ := hev
          refine ⟨ε, hε, fun y hy hlt => ?_⟩
          by_contra hne
          exact hball (by simpa [Real.dist_eq] using hlt) hne hy
        have hbox : ∀ x : {x : ℝ // N (x : ℂ) = 0}, ∃ q : ℚ × ℚ,
            (q.1 : ℝ) < (x : ℝ) ∧ (x : ℝ) < (q.2 : ℝ) ∧
            ∀ y : {x : ℝ // N (x : ℂ) = 0}, (q.1 : ℝ) < (y : ℝ) → (y : ℝ) < (q.2 : ℝ) → y = x := by
          intro ⟨x, hx⟩
          obtain ⟨ε, hε, hball⟩ := hdisc x hx
          obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith only [hε])
          obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith only [hε])
          refine ⟨(q₁, q₂), hq₁b, hq₂a, fun ⟨y, hy⟩ h1 h2 => Subtype.ext ?_⟩
          refine hball y hy ?_
          rw [abs_lt]
          constructor <;> linarith only [hq₁a, hq₂b, h1, h2]
        choose q hq using hbox
        have hq_inj : Function.Injective q := fun x y hxy => by
          have hx := hq x
          have hy := hq y
          rw [hxy] at hx
          exact hy.2.2 x hx.1 hx.2.1
        exact Set.countable_coe_iff.mp (hq_inj.countable)
      have hdense : Dense {x : ℝ | N (x : ℂ) = 0}ᶜ := hN_zero_ctbl.dense_compl ℝ
      have hcont_im : Continuous (fun x : ℝ => (R_c (x : ℂ)).im) :=
        Complex.continuous_im.comp (hRcd.continuous.comp Complex.continuous_ofReal)
      have hzero_on : ∀ x ∈ {x : ℝ | N (x : ℂ) = 0}ᶜ, (R_c (x : ℂ)).im = 0 := by
        intro x hx
        have hNx_ne : (N (x : ℂ)).re ≠ 0 := by
          intro h0; apply hx; exact Complex.ext h0 (hNreal x)
        have hNx : N (x : ℂ) = (((N (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hNreal x)
        have hHx : H (x : ℂ) = (((H (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hHreal x)
        have hPx : P_J (x : ℂ) = ((∏ t ∈ J, (t - x) : ℝ) : ℂ) := by
          dsimp [P_J]; push_cast; rfl
        have him := congrArg Complex.im (hRceq (x : ℂ))
        dsimp [φ] at him
        rw [hHx, hPx, hNx, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_im,
          Complex.im_mul_ofReal] at him
        exact (mul_eq_zero.mp him.symm).resolve_right (pow_ne_zero 2 hNx_ne)
      exact congrFun (Continuous.ext_on hdense hcont_im continuous_const hzero_on)
    -- Convert `R_c` into a real polynomial `R` with `R = 0 ∨ R.natDegree + m ≤ J.card`.
    by_cases hrm : m ≤ J.card
    · let degB : ℕ := J.card - m
      have hvan_ge : ∀ ℓ : ℕ, degB + 1 ≤ ℓ → iteratedDeriv ℓ R_c 0 = 0 := fun ℓ hℓ =>
        hderiv_van ℓ (by omega)
      let Pc : ℂ[X] := ∑ ℓ ∈ Finset.range (degB + 1),
        Polynomial.C (((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R_c 0) * Polynomial.X ^ ℓ
      have hPc_eval : ∀ z : ℂ, Pc.eval z = R_c z := by
        intro z
        rw [entire_eq_taylor_sum hRcd (degB + 1) hvan_ge z]
        have hms := map_sum (Polynomial.evalRingHom z)
          (fun ℓ => Polynomial.C (((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R_c 0) * Polynomial.X ^ ℓ)
          (Finset.range (degB + 1))
        dsimp [Pc]
        change (Polynomial.evalRingHom z) _ = _
        rw [hms]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      have hPc_deg : Pc.natDegree ≤ degB := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun k hk => ?_⟩
        have hkle : k ≤ degB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le k).trans hkle)
      obtain ⟨R, hRdeg, hReval⟩ := real_poly_of_real_eval (P := Pc) fun x => by
        rw [hPc_eval (x : ℂ)]; exact hRc_real x
      refine ⟨hHd, R, Or.inr (by omega), fun z => ?_⟩
      have h := hRceq z
      dsimp [φ, P_J] at h
      rw [h, ← hPc_eval z, ← hReval z, mul_comm]
    · have hvan_all : ∀ ℓ : ℕ, 0 ≤ ℓ → iteratedDeriv ℓ R_c 0 = 0 := fun ℓ _ =>
        hderiv_van ℓ (by omega)
      have hRc0 : ∀ z : ℂ, R_c z = 0 := fun z => by
        simpa using entire_eq_taylor_sum hRcd 0 hvan_all z
      refine ⟨hHd, 0, Or.inl rfl, fun z => ?_⟩
      have h := hRceq z
      dsimp [φ, P_J] at h
      rw [h, hRc0 z, zero_mul, map_zero, mul_zero]
  · rintro ⟨hHd, R, hdeg, hHeq⟩
    obtain ⟨H₀, ⟨hH₀d, hH₀eq, hH₀in, hH₀int, hH₀van, hH₀deriv⟩, -⟩ :=
      airy_finite_exception_exists hNd hNreal hquad m hNhi J hJz R hdeg
    have hHH₀ : H = H₀ := funext fun z =>
      eq_of_mul_prod_sub_eq hHd.continuous hH₀d.continuous (fun w => by rw [hHeq w, hH₀eq w]) z
    rw [hHH₀]
    refine ⟨hH₀in, hH₀int.ge, fun t ht => ?_, hH₀deriv⟩
    rw [hH₀van t ht]; simp

/-- info: 'FormalResearch.SignUncertainty.airy_finite_exception_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_finite_exception_exists

/-- info: 'FormalResearch.SignUncertainty.airy_finite_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airy_finite_exception

end FormalResearch.SignUncertainty
