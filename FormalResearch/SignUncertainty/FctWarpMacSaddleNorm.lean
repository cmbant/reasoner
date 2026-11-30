/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpG

/-!
# Macroscopic band `fct:warp-asymp` (3): the normalised saddle integral (cubic regime)

`saddle_normalised` combines `phaseOfF_props`, `ampG_props` and `saddle_cubic`: for the normalised phase `p = phaseOfF F` (deviation `F`
of the dispersion from the quadratic model, `F(1) = 0`, `|F^{(j)}| ≤ δ_F K_j` on `win0`) and the normalised amplitude `G`
(`G(1) = 1`, `|G^{(j)} - (y^{-1/2})^{(j)}| ≤ δ_G K'_j` on `win0`), with `δ = δ_F + δ_G` small:

`|∫ (saddleCut w χ p) G e^{iμ p}| ≤ √(2π/μ) (1 - 5/(2μ²) + K δ/μ² + K'/μ⁴)`  for `μ ≥ μ₀`,

with `w, χ, K, K', μ₀` depending only on the sequences `K, K'` (not on `F, G, μ`).  This is the saddle-zone input of
`fct:warp-asymp` (3): `μ = (4√3/π) c u^{3/2}` gives the paper's `γ(u) = 1 - 5π²c⁻²u⁻³/96` for the saddle modulus (`fct:PQ-id`), with the
error `δ μ⁻² ≲ c⁻² u⁻²` from `δ = O(u)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- **The normalised saddle integral** (see the module docstring). -/
theorem saddle_normalised (Kf Kg : ℕ → ℝ) (hKf : ∀ j, 0 ≤ Kf j) (hKg : ∀ j, 0 ≤ Kg j) :
    ∃ (w : ℝ) (χ : ℝ → ℝ) (K K' μ₀ Λ : ℝ), 0 < w ∧ 0 ≤ K ∧ 0 ≤ K' ∧ 1 ≤ μ₀ ∧ 1 ≤ Λ ∧
      ∀ {F G : ℝ → ℝ} {δF δG μ : ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → F 1 = 0 → G 1 = 1 →
        0 ≤ δF → 0 ≤ δG → (δF + δG) * Λ ≤ 1 → δF * Kf 1 ≤ 1 / 2 →
        (∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j F y| ≤ δF * Kf j) →
        (∀ j : ℕ, ∀ y ∈ win0,
          |iteratedDeriv j G y - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| ≤ δG * Kg j) →
        μ₀ ≤ μ →
        ‖∫ y : ℝ, ((saddleCut w χ (phaseOfF F) y * G y : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ))‖ ≤
          Real.sqrt (2 * π / μ) * (1 - 5 / (2 * μ ^ 2) + K * (δF + δG) / μ ^ 2 + K' / μ ^ 4) := by
  obtain ⟨P, Kc, hP0, hKc0, hPF⟩ := phaseOfF_props Kf hKf
  obtain ⟨Kg', Kcg, hKg'0, hKcg0, hGF⟩ := ampG_props Kg hKg
  set m₁ : ℝ := 2 / 5 with hm₁
  have hm₁0 : 0 < m₁ := by norm_num
  set w : ℝ := chartW P m₁ with hw
  have hw0 : 0 < w := chartW_pos P m₁
  let bump : ContDiffBump (0 : ℝ) := ⟨w / 8, w / 4, by positivity, by linarith⟩
  set χ : ℝ → ℝ := fun x => bump x with hχ
  have hχcd : ContDiff ℝ ∞ χ := bump.contDiff
  have hχs : tsupport χ ⊆ Ioo (-(w / 2)) (w / 2) := by
    show tsupport (fun x => bump x) ⊆ _
    rw [show (fun x => bump x) = ⇑bump from rfl, bump.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    have h4 : |x| ≤ w / 4 := hx
    rw [abs_le] at h4
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hχ1 : ∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1 := by
    have hmem : Metric.closedBall (0 : ℝ) (w / 8) ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds _ (by positivity)
    filter_upwards [hmem] with x hx
    exact bump.one_of_mem_closedBall hx
  set M : ℝ := 1 + Kc + Kcg with hM
  obtain ⟨C, K, hK0, hsc⟩ := saddle_cubic w hw0 hχcd hχs hχ1 M
  set S : ℝ := ∑ j ∈ Finset.range 9, chartKB P m₁ Kg' j with hS
  set μ₀ : ℝ := 1 + 8 * |S| + 8 * |C * S| with hμ₀
  set K' : ℝ := max 0 (modK S (1 / 2) (C * S)) with hK'
  have hμ₀1 : 1 ≤ μ₀ := by rw [hμ₀]; have := abs_nonneg S; have := abs_nonneg (C * S); linarith
  refine ⟨w, χ, K * (Kc + Kcg), K', μ₀, 1 + Kc + Kcg, hw0, mul_nonneg hK0 (add_nonneg hKc0 hKcg0),
    le_max_left _ _, hμ₀1, by linarith [hKc0, hKcg0], ?_⟩
  intro F G δF δG μ hF hG hF1 hG1 hδF hδG hδΛ hδK hFb hGb hμ
  have hΛ1 : 1 ≤ 1 + Kc + Kcg := by linarith [hKc0, hKcg0]
  have hsum1 : δF + δG ≤ 1 := by
    have : (δF + δG) ≤ (δF + δG) * (1 + Kc + Kcg) := le_mul_of_one_le_right (by linarith) hΛ1
    linarith only [this, hδΛ]
  obtain ⟨hp_cd, hpS, hp2, hp1, hdp1, hd2, hTc⟩ := hPF hF hF1 hδF (by linarith) hδK hFb
  obtain ⟨hGS, hGtc⟩ := hGF hG hG1 hδG (by linarith) hGb
  have hμ1 : 1 ≤ μ := le_trans hμ₀1 hμ
  set δ' : ℝ := (δF + δG) * (Kc + Kcg) with hδ'
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ']
    have : (δF + δG) * (Kc + Kcg) ≤ (δF + δG) * (1 + Kc + Kcg) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith only [this, hδΛ]
  -- the smallness hypothesis
  have hsmall : S / (8 * μ ^ 2) + C * S / μ ^ 4 ≤ 1 / 4 := by
    have hμ0 : 0 < μ := by linarith
    have h2 : μ ≤ μ ^ 2 := by nlinarith
    have h4 : μ ≤ μ ^ 4 := by nlinarith [pow_le_pow_right₀ hμ1 (show 1 ≤ 4 by norm_num)]
    have hSμ : |S| / μ ≤ 1 / 8 := by
      rw [div_le_iff₀ hμ0]
      have := abs_nonneg (C * S)
      nlinarith only [hμ, hμ₀, this]
    have hCSμ : |C * S| / μ ≤ 1 / 8 := by
      rw [div_le_iff₀ hμ0]
      have := abs_nonneg S
      nlinarith only [hμ, hμ₀, this]
    have a1 : S / (8 * μ ^ 2) ≤ |S| / μ / 8 := by
      calc S / (8 * μ ^ 2) ≤ |S| / (8 * μ ^ 2) := div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
        _ ≤ |S| / (8 * μ) := div_le_div_of_nonneg_left (abs_nonneg S) (by positivity) (by nlinarith)
        _ = |S| / μ / 8 := by field_simp
    have a2 : C * S / μ ^ 4 ≤ |C * S| / μ := by
      calc C * S / μ ^ 4 ≤ |C * S| / μ ^ 4 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C * S| / μ := div_le_div_of_nonneg_left (abs_nonneg _) hμ0 h4
    linarith only [a1, a2, hSμ, hCSμ]
  have hmain := hsc (P := P) (p := phaseOfF F) (m₁ := m₁) (g := G) (Kg := Kg') (δ := δ') (μ := μ) rfl hp_cd hpS hm₁0
    (fun z hz => by rw [hm₁]; exact hp2 z hz) hp1 hdp1 hd2 hGS hG1
    (fun k hk => by
      obtain ⟨h1, h2⟩ := hTc k hk
      refine ⟨by rw [hM]; linarith only [h1, hKcg0], h2.trans ?_⟩
      rw [hδ']; nlinarith only [mul_nonneg hδF hKc0, mul_nonneg hδG hKc0, mul_nonneg hδF hKcg0, mul_nonneg hδG hKcg0])
    (fun k hk => by
      obtain ⟨h1, h2⟩ := hGtc k hk
      refine ⟨by rw [hM]; linarith only [h1, hKc0], h2.trans ?_⟩
      rw [hδ']; nlinarith only [mul_nonneg hδF hKc0, mul_nonneg hδG hKc0, mul_nonneg hδF hKcg0, mul_nonneg hδG hKcg0])
    hδ'1 hμ1 hsmall
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hμ4 : 0 ≤ μ ^ 4 := by positivity
  have hmk : modK S (1 / 2) (C * S) / μ ^ 4 ≤ K' / μ ^ 4 :=
    div_le_div_of_nonneg_right (le_max_right _ _) hμ4
  have hK1 : K * δ' / μ ^ 2 = K * (Kc + Kcg) * (δF + δG) / μ ^ 2 := by rw [hδ']; ring
  rw [hK1] at *
  linarith only [hmk]

/-- info: 'FormalResearch.SignUncertainty.FctSym.saddle_normalised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_normalised

end FormalResearch.SignUncertainty.FctSym
