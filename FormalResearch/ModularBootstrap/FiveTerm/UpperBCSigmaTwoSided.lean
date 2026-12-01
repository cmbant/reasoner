module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperSigmaHol
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandBe

/-!
# `σ_δ(a) ≍ δ` uniformly on the real chart (`ETauReg`, first clause; TeX lines 795, 797)

`σ_δ(a) = σ̃(a, β)`, `β = δ/(2 - δ)` (`sigmaDelta_eq_sigmaHol`), and `σ̃` solves `σ · slitSlope(-iσ, a) = β` (`sigmaHol_eq`).  Since
`slitSlope(0, 0) = s_0 = (1/D_0) π/(2√2) > 0` and `σ̃(a, β) → 0`, the continuity of `slitSlope` gives `|slitSlope(-iσ, a) - s_0| < s_0/2` for small `(a, δ)`,
hence `σ = β/|slitSlope(-iσ, a)| ∈ [β/(3s_0/2), β/(s_0/2)]`.  No derivative of `σ̃` is needed.  Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **`δ/C ≤ σ_δ(a) ≤ C δ`** for real `|a| < r₀` and `0 < δ < δ₀`.  Class: proved. -/
theorem sigmaDelta_two_sided : ∃ r₀ δ₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ a δ : ℝ, |a| < r₀ → 0 < δ → δ < δ₀ →
    δ / C ≤ sigmaDelta δ a ∧ sigmaDelta δ a ≤ C * δ := by
  obtain ⟨r₁, m, δ₁, hr₁, hm, hδ₁, hσ⟩ := sigmaDelta_eq_sigmaHol
  set s₀ : ℝ := 1 / virD0 * (π / (2 * √2)) with hs₀
  have hs₀pos : 0 < s₀ := by positivity [virD0_pos, Real.pi_pos]
  have hc : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => (-(Complex.I * sigmaHol q), q.1)) (0, 0) :=
    ((contDiffAt_const.mul contDiffAt_sigmaHol).neg).prodMk contDiff_fst.contDiffAt
  have h0 : ContDiffAt ℂ ∞ slitSlope ((fun q : ℂ × ℂ => (-(Complex.I * sigmaHol q), q.1)) (0, 0)) := by
    simp only [sigmaHol_zero, mul_zero, neg_zero]
    exact contDiffAt_slitSlope
  have hS : ContinuousAt (fun q : ℂ × ℂ => slitSlope (-(Complex.I * sigmaHol q), q.1)) (0, 0) :=
    (ContDiffAt.comp (g := slitSlope) (f := fun q : ℂ × ℂ => (-(Complex.I * sigmaHol q), q.1)) (0, 0) h0 hc).continuousAt
  have hS0 : (fun q : ℂ × ℂ => slitSlope (-(Complex.I * sigmaHol q), q.1)) (0, 0) = (s₀ : ℂ) := by
    simp only [sigmaHol_zero, mul_zero, neg_zero]
    exact slitSlope_zero
  have hball0 : ball (s₀ : ℂ) (s₀ / 2) ∈ 𝓝 ((fun q : ℂ × ℂ => slitSlope (-(Complex.I * sigmaHol q), q.1)) (0, 0)) := by
    rw [hS0]; exact Metric.ball_mem_nhds _ (half_pos hs₀pos)
  have hev : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)),
      dist (slitSlope (-(Complex.I * sigmaHol q), q.1)) (s₀ : ℂ) < s₀ / 2 ∧ sigmaEq (sigmaHol q, q) = 0 := by
    filter_upwards [hS.eventually hball0, sigmaHol_eq] with q hq1 hq2
    exact ⟨Metric.mem_ball.mp hq1, hq2⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r₁ ρ, min (min δ₁ (m * min r₁ ρ)) (min (1 / 4) ρ), 3 * s₀ + 2 / s₀ + 1,
    lt_min hr₁ hρ, lt_min (lt_min hδ₁ (mul_pos hm (lt_min hr₁ hρ))) (lt_min (by norm_num) hρ), by positivity, ?_⟩
  intro a δ ha hδ hδδ
  have haρ : |a| < ρ := ha.trans_le (min_le_right _ _)
  have har₁ : |a| < r₁ := ha.trans_le (min_le_left _ _)
  have hδ1 : δ < δ₁ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδm : δ < m * min r₁ ρ := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδρ : δ < ρ := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hηδ : etaDelta δ ≤ δ := etaDelta_le hδ hδ4
  have hη : etaDelta δ < m * r₁ := by
    refine lt_of_le_of_lt hηδ (hδm.trans_le ?_)
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le
  have hσeq := hσ a δ har₁ hδ hδ1 hη
  set β : ℝ := δ / (2 - δ) with hβ
  have h2 : 0 < 2 - δ := by linarith
  have hβ0 : 0 < β := by positivity
  have hβδ : β ≤ δ := by rw [hβ, div_le_iff₀ h2]; nlinarith only [hδ, hδ4]
  have hδβ : δ / 2 ≤ β := by rw [hβ, le_div_iff₀ h2]; nlinarith only [hδ, hδ4]
  have hdist0 : dist ((a : ℂ), (β : ℂ)) ((0 : ℂ), (0 : ℂ)) < ρ := by
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, dist_zero_right, Prod.norm_def, max_lt_iff,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hβ0.le]
    exact ⟨haρ, by linarith⟩
  have hq' := hball hdist0
  obtain ⟨hdist, heq⟩ := hq'
  set S : ℂ := slitSlope (-(Complex.I * sigmaHol ((a : ℂ), (β : ℂ))), ((a : ℂ), (β : ℂ)).1) with hSdef
  have hSn : s₀ / 2 < ‖S‖ ∧ ‖S‖ < 3 * s₀ / 2 := by
    rw [dist_eq_norm] at hdist
    have h1 := norm_sub_norm_le S (s₀ : ℂ)
    have h2 := norm_sub_norm_le (s₀ : ℂ) S
    have hn : ‖(s₀ : ℂ)‖ = s₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hs₀pos.le]
    rw [hn] at h1 h2
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  -- the equation `σ · S = β`
  set σ : ℝ := sigmaDelta δ a with hσdef
  have hσ0 : 0 ≤ σ := Real.sInf_nonneg (fun x hx => hx.1.le)
  have hσc : (σ : ℂ) = sigmaHol ((a : ℂ), (β : ℂ)) := hσeq
  have hprod : (σ : ℂ) * S = (β : ℂ) := by
    unfold sigmaEq at heq
    simp only at heq
    rw [hσc]
    linear_combination heq
  have hnorm : σ * ‖S‖ = β := by
    have := congrArg norm hprod
    rwa [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ0, Real.norm_of_nonneg hβ0.le] at this
  have hSpos : 0 < ‖S‖ := lt_trans (half_pos hs₀pos) hSn.1
  set Cc : ℝ := 3 * s₀ + 2 / s₀ + 1 with hCc
  have hσ_up : σ ≤ 2 * δ / s₀ := by
    have : σ = β / ‖S‖ := by field_simp; linarith
    rw [this, div_le_iff₀ hSpos]
    have : 2 * δ / s₀ * ‖S‖ ≥ 2 * δ / s₀ * (s₀ / 2) := mul_le_mul_of_nonneg_left hSn.1.le (by positivity)
    have e : 2 * δ / s₀ * (s₀ / 2) = δ := by field_simp
    linarith
  have hσ_lo : δ / (3 * s₀) ≤ σ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : σ * ‖S‖ = β := hnorm
    have h2 : σ * ‖S‖ ≤ σ * (3 * s₀ / 2) := mul_le_mul_of_nonneg_left hSn.2.le hσ0
    nlinarith only [h1, h2, hδβ, hs₀pos]
  have hs0inv : 0 < 1 / s₀ := by positivity
  constructor
  · calc δ / Cc ≤ δ / (3 * s₀) := by
          apply div_le_div_of_nonneg_left hδ.le (by positivity)
          have : 0 < 2 / s₀ := by positivity
          rw [hCc]; linarith
      _ ≤ σ := hσ_lo
  · calc σ ≤ 2 * δ / s₀ := hσ_up
      _ ≤ Cc * δ := by
          have : 2 / s₀ ≤ Cc := by
            rw [hCc]
            have : 0 < s₀ := hs₀pos
            linarith
          calc 2 * δ / s₀ = (2 / s₀) * δ := by ring
            _ ≤ Cc * δ := mul_le_mul_of_nonneg_right this hδ.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.sigmaDelta_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaDelta_two_sided

end FormalResearch.ModularBootstrap.FiveTerm
