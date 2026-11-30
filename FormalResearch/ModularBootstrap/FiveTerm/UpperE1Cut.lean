module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum

/-!
# FIVE-U package E1, the cutoff `θ(a/N)` (Lemma C11 (1), taper derivative clauses)

The fixed cutoff `thetaCut` is `C^∞`, with `0 ≤ θ ≤ 1` and derivatives of orders `1, 2, 3` bounded by an absolute constant
and supported in `t ∈ [1, 2]`; the scaled cutoff `a ↦ θ(a/N)` therefore has `|θ^{(j)}(a)| ≤ B a^{-j}` for `a > 0`
(`thetaScale_jet`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open UpperDesign

lemma thetaCut_contDiff : ContDiff ℝ 4 thetaCut := by
  unfold thetaCut
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma thetaCut_deriv_zero_lt {t : ℝ} (ht : t < 1) : deriv thetaCut t = 0 := by
  have : thetaCut =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    (show ∀ᶠ y in 𝓝 t, y < 1 from Iio_mem_nhds ht).mono fun y hy => thetaCut_one_of_le (le_of_lt hy)
  rw [this.deriv_eq]; simp

lemma thetaCut_deriv_zero_gt {t : ℝ} (ht : 2 < t) : deriv thetaCut t = 0 := by
  have h0 : thetaCut =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    refine (show ∀ᶠ y in 𝓝 t, 2 < y from Ioi_mem_nhds ht).mono fun y hy => ?_
    unfold thetaCut
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
  rw [h0.deriv_eq]; simp

lemma deriv_eq_zero_of_eventually {f : ℝ → ℝ} {t : ℝ} (h : f =ᶠ[𝓝 t] fun _ => (0 : ℝ)) : deriv f t = 0 := by
  rw [h.deriv_eq]; simp

/-- The three derivatives of `thetaCut` are bounded and vanish outside `[1, 2]`, and are differentiable. -/
lemma thetaCut_jet : ∃ B : ℝ, 0 < B ∧
    (∀ t : ℝ, HasDerivAt thetaCut (deriv thetaCut t) t ∧ HasDerivAt (deriv thetaCut) (deriv (deriv thetaCut) t) t ∧
      HasDerivAt (deriv (deriv thetaCut)) (deriv (deriv (deriv thetaCut)) t) t) ∧
    (∀ t : ℝ, (t < 1 ∨ 2 < t) → deriv thetaCut t = 0 ∧ deriv (deriv thetaCut) t = 0 ∧
      deriv (deriv (deriv thetaCut)) t = 0) ∧
    ∀ t : ℝ, |deriv thetaCut t| ≤ B ∧ |deriv (deriv thetaCut) t| ≤ B ∧ |deriv (deriv (deriv thetaCut)) t| ≤ B := by
  have h4 := thetaCut_contDiff
  have h1 : ContDiff ℝ 3 (deriv thetaCut) := (contDiff_succ_iff_deriv (n := 3)).mp h4 |>.2.2
  have h2 : ContDiff ℝ 2 (deriv (deriv thetaCut)) := (contDiff_succ_iff_deriv (n := 2)).mp h1 |>.2.2
  have h3 : ContDiff ℝ 1 (deriv (deriv (deriv thetaCut))) := (contDiff_succ_iff_deriv (n := 1)).mp h2 |>.2.2
  have d0 : Differentiable ℝ thetaCut := h4.differentiable (by norm_num)
  have d1 : Differentiable ℝ (deriv thetaCut) := h1.differentiable (by norm_num)
  have d2 : Differentiable ℝ (deriv (deriv thetaCut)) := h2.differentiable (by norm_num)
  have c1 : Continuous (deriv thetaCut) := h1.continuous
  have c2 : Continuous (deriv (deriv thetaCut)) := h2.continuous
  have c3 : Continuous (deriv (deriv (deriv thetaCut))) := h3.continuous
  have z1 : ∀ t : ℝ, (t < 1 ∨ 2 < t) → deriv thetaCut t = 0 ∧ deriv (deriv thetaCut) t = 0 ∧
      deriv (deriv (deriv thetaCut)) t = 0 := by
    intro t ht
    have e0 : ∀ y : ℝ, (y < 1 ∨ 2 < y) → deriv thetaCut y = 0 := fun y hy => by
      rcases hy with hy | hy
      · exact thetaCut_deriv_zero_lt hy
      · exact thetaCut_deriv_zero_gt hy
    have nb : ∀ F : ℝ → ℝ, (∀ y : ℝ, (y < 1 ∨ 2 < y) → F y = 0) → ∀ y : ℝ, (y < 1 ∨ 2 < y) → deriv F y = 0 := by
      intro F hF y hy
      apply deriv_eq_zero_of_eventually
      rcases hy with hy | hy
      · exact (show ∀ᶠ z in 𝓝 y, z < 1 from Iio_mem_nhds hy).mono fun z hz => hF z (Or.inl hz)
      · exact (show ∀ᶠ z in 𝓝 y, 2 < z from Ioi_mem_nhds hy).mono fun z hz => hF z (Or.inr hz)
    have e1 := nb _ e0
    have e2 := nb _ e1
    exact ⟨e0 t ht, e1 t ht, e2 t ht⟩
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn c2.continuousOn
  obtain ⟨B3, hB3⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn c3.continuousOn
  refine ⟨max B1 (max B2 (max B3 1)) + 1, by positivity, fun t => ⟨(d0 t).hasDerivAt, (d1 t).hasDerivAt, (d2 t).hasDerivAt⟩,
    z1, fun t => ?_⟩
  have m1 : B1 ≤ max B1 (max B2 (max B3 1)) + 1 := by
    have := le_max_left B1 (max B2 (max B3 1)); linarith
  have m2 : B2 ≤ max B1 (max B2 (max B3 1)) + 1 := by
    have := le_trans (le_max_left B2 (max B3 1)) (le_max_right B1 (max B2 (max B3 1))); linarith
  have m3 : B3 ≤ max B1 (max B2 (max B3 1)) + 1 := by
    have := le_trans (le_trans (le_max_left B3 1) (le_max_right B2 (max B3 1))) (le_max_right B1 (max B2 (max B3 1)))
    linarith
  have m0 : 0 ≤ max B1 (max B2 (max B3 1)) + 1 := by
    have := le_trans (le_trans (le_max_right B3 1) (le_max_right B2 (max B3 1))) (le_max_right B1 (max B2 (max B3 1)))
    linarith
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · have a1 := hB1 t ht
    have a2 := hB2 t ht
    have a3 := hB3 t ht
    rw [Real.norm_eq_abs] at a1 a2 a3
    exact ⟨a1.trans m1, a2.trans m2, a3.trans m3⟩
  · have ht' : t < 1 ∨ 2 < t := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      exact ht
    obtain ⟨e1, e2, e3⟩ := z1 t ht'
    rw [e1, e2, e3]; simp only [abs_zero]
    exact ⟨m0, m0, m0⟩

/-- The scaled cutoff `a ↦ θ(a/N)` and its three derivatives. -/
noncomputable def thS (N : ℝ) (a : ℝ) : ℝ := thetaCut (a / N)
noncomputable def thS1 (N : ℝ) (a : ℝ) : ℝ := deriv thetaCut (a / N) / N
noncomputable def thS2 (N : ℝ) (a : ℝ) : ℝ := deriv (deriv thetaCut) (a / N) / N ^ 2
noncomputable def thS3 (N : ℝ) (a : ℝ) : ℝ := deriv (deriv (deriv thetaCut)) (a / N) / N ^ 3

lemma thetaCut_mem' (t : ℝ) : 0 ≤ thetaCut t ∧ thetaCut t ≤ 1 := by
  unfold thetaCut
  have := Real.smoothTransition.nonneg (t - 1)
  have := Real.smoothTransition.le_one (t - 1)
  constructor <;> linarith

/-- **Scaled cutoff jet**: `θ(a/N)` has the derivative chain `thS1, thS2, thS3`, `0 ≤ θ ≤ 1`, and for `a > 0`
`|θ^{(j)}(a)| ≤ B a^{-j}` (the derivatives vanish unless `N ≤ a ≤ 2N`). -/
lemma thetaScale_jet : ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 0 < N →
    (∀ a : ℝ, HasDerivAt (thS N) (thS1 N a) a ∧ HasDerivAt (thS1 N) (thS2 N a) a ∧
      HasDerivAt (thS2 N) (thS3 N a) a) ∧
    (∀ a : ℝ, 0 ≤ thS N a ∧ thS N a ≤ 1) ∧
    (∀ a : ℝ, 0 < a → |thS1 N a| ≤ B / a ∧ |thS2 N a| ≤ B / a ^ 2 ∧ |thS3 N a| ≤ B / a ^ 3) ∧
    (∀ a : ℝ, a ≤ N → thS N a = 1) ∧ (∀ a : ℝ, 2 * N ≤ a → thS N a = 0) := by
  obtain ⟨B, hB, hd, hz, hb⟩ := thetaCut_jet
  refine ⟨8 * B, by positivity, fun N hN => ⟨fun a => ?_, fun a => thetaCut_mem' _, fun a ha => ?_, fun a ha => ?_,
    fun a ha => ?_⟩⟩
  · have hl : HasDerivAt (fun a : ℝ => a / N) (1 / N) a := (hasDerivAt_id a).div_const N
    obtain ⟨d0, d1, d2⟩ := hd (a / N)
    have h0 := d0.comp a hl
    have h1 := d1.comp a hl
    have h2 := d2.comp a hl
    refine ⟨?_, ?_, ?_⟩
    · refine h0.congr_deriv ?_
      unfold thS1; field_simp
    · have := h1.div_const N
      refine this.congr_deriv ?_
      unfold thS2; field_simp
    · have := h2.div_const (N ^ 2)
      refine this.congr_deriv ?_
      unfold thS3; field_simp
  · have ha0 : 0 < a := ha
    by_cases ht : a / N ∈ Icc (1 : ℝ) 2
    · obtain ⟨ht1, ht2⟩ := ht
      have hNa : a ≤ 2 * N := by rw [div_le_iff₀ hN] at ht2; linarith
      obtain ⟨b1, b2, b3⟩ := hb (a / N)
      have p1 : B / N ≤ 8 * B / a := by
        rw [div_le_div_iff₀ hN ha0]; nlinarith only [mul_nonneg hB.le (sub_nonneg.mpr hNa), mul_pos hB hN]
      have p2 : B / N ^ 2 ≤ 8 * B / a ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : a ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ ha0.le hNa 2
        nlinarith only [this, hB]
      have p3 : B / N ^ 3 ≤ 8 * B / a ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : a ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ ha0.le hNa 3
        nlinarith only [this, hB]
      refine ⟨?_, ?_, ?_⟩
      · unfold thS1; rw [abs_div, abs_of_pos hN]
        exact (div_le_div_of_nonneg_right b1 hN.le).trans p1
      · unfold thS2; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N ^ 2)]
        exact (div_le_div_of_nonneg_right b2 (by positivity)).trans p2
      · unfold thS3; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N ^ 3)]
        exact (div_le_div_of_nonneg_right b3 (by positivity)).trans p3
    · have ht' : a / N < 1 ∨ 2 < a / N := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        exact ht
      obtain ⟨z1, z2, z3⟩ := hz (a / N) ht'
      unfold thS1 thS2 thS3
      rw [z1, z2, z3]
      simp only [zero_div, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
  · unfold thS; exact thetaCut_one_of_le (by rw [div_le_iff₀ hN]; linarith)
  · have h2 : 2 ≤ a / N := by rw [le_div_iff₀ hN]; linarith
    unfold thS thetaCut
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
