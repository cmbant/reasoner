module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuBranch
public import FormalResearch.SignUncertainty.CtChartIft

/-!
# The branch height `σ_δ(a)` as a holomorphic function of `(a, β)` (C11 (2), `cts:regI-vdC`; `E4`)

`sigmaDelta δ a` is defined by an `sInf` over real preimages.  Its dependence on `a` (needed for `C¹` of `C_pre` in `x`) is
read off from the implicit function theorem for `σ · slitSlope(-iσ, a) = β`, `β = δ/(2-δ)` (the equation `y(V(-iσ; a)) = -iβ`,
`y(-iη_δ) = -iβ`):

* `sigmaHol : ℂ × ℂ → ℂ` is `C^∞` at `(0, 0)` with `sigmaHol (0, 0) = 0` (`contDiffAt_sigmaHol`);
* `sigmaDelta δ a = sigmaHol (a, δ/(2-δ))` for small `a`, `δ` (`sigmaDelta_eq_sigmaHol`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.SignUncertainty.CtChart

/-- The equation `σ · slitSlope(-iσ, a) = β` for `p = (σ, (a, β))`. -/
noncomputable def sigmaEq (p : ℂ × (ℂ × ℂ)) : ℂ := p.1 * slitSlope (-(Complex.I * p.1), p.2.1) - p.2.2

lemma contDiffAt_sigmaEq : ContDiffAt ℂ ∞ sigmaEq (0, (0, 0)) := by
  have hs : ContDiffAt ℂ ∞ (fun p : ℂ × (ℂ × ℂ) => slitSlope (-(Complex.I * p.1), p.2.1)) (0, (0, 0)) := by
    have hc : ContDiffAt ℂ ∞ (fun p : ℂ × (ℂ × ℂ) => (-(Complex.I * p.1), p.2.1)) (0, (0, 0)) :=
      ((contDiff_const.mul contDiff_fst).neg.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    have h0 : ContDiffAt ℂ ∞ slitSlope ((fun p : ℂ × (ℂ × ℂ) => (-(Complex.I * p.1), p.2.1)) (0, (0, 0))) := by
      simpa using contDiffAt_slitSlope
    exact h0.comp (0, (0, 0)) hc
  exact (contDiff_fst.contDiffAt.mul hs).sub (contDiff_snd.comp contDiff_snd).contDiffAt

lemma sigmaEq_zero : sigmaEq (0, (0, 0)) = 0 := by simp [sigmaEq]

lemma hasDerivAt_sigmaEq : HasDerivAt (fun x : ℂ => sigmaEq (x, ((0 : ℂ), (0 : ℂ))))
    (((1 / virD0 * (π / (2 * √2)) : ℝ) : ℂ)) 0 := by
  have hs : DifferentiableAt ℂ (fun x : ℂ => slitSlope (-(Complex.I * x), (0 : ℂ))) 0 := by
    have hc : ContDiffAt ℂ ∞ (fun x : ℂ => (-(Complex.I * x), (0 : ℂ))) 0 :=
      ((contDiff_const.mul contDiff_id).neg.prodMk contDiff_const).contDiffAt
    have h0 : ContDiffAt ℂ ∞ slitSlope ((fun x : ℂ => (-(Complex.I * x), (0 : ℂ))) 0) := by
      simpa using contDiffAt_slitSlope
    exact (ContDiffAt.comp (g := slitSlope) (f := fun x : ℂ => (-(Complex.I * x), (0 : ℂ))) 0 h0 hc).differentiableAt (by simp)
  have hm := (hasDerivAt_id (0 : ℂ)).mul hs.hasDerivAt
  have hm' : HasDerivAt (fun x : ℂ => x * slitSlope (-(Complex.I * x), (0 : ℂ)))
      (slitSlope (-(Complex.I * 0), (0 : ℂ))) 0 := by
    refine hm.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun x : ℂ => sigmaEq (x, ((0 : ℂ), (0 : ℂ)))) (slitSlope (-(Complex.I * 0), (0 : ℂ))) 0 := by
    simpa [sigmaEq] using hm'
  convert h2 using 1
  simp [slitSlope_zero]

lemma exists_sigmaHol : ∃ ξ : ℂ × ℂ → ℂ, ContDiffAt ℂ ∞ ξ (0, 0) ∧ ξ (0, 0) = 0 ∧
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), sigmaEq (ξ q, q) = 0) ∧
    ∃ U ∈ 𝓝 (0 : ℂ), ∃ V ∈ 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ q ∈ V, ∀ x ∈ U, sigmaEq (x, q) = 0 → x = ξ q := by
  have hne : (((1 / virD0 * (π / (2 * √2)) : ℝ) : ℂ)) ≠ 0 := by
    have : 0 < 1 / virD0 * (π / (2 * √2)) := by positivity [virD0_pos, Real.pi_pos]
    exact_mod_cast this.ne'
  exact scalar_ift contDiffAt_sigmaEq sigmaEq_zero hasDerivAt_sigmaEq hne

/-- The holomorphic branch height `σ̃(a, β)`. -/
noncomputable def sigmaHol : ℂ × ℂ → ℂ := Classical.choose exists_sigmaHol

lemma contDiffAt_sigmaHol : ContDiffAt ℂ ∞ sigmaHol (0, 0) := (Classical.choose_spec exists_sigmaHol).1
lemma sigmaHol_zero : sigmaHol (0, 0) = 0 := (Classical.choose_spec exists_sigmaHol).2.1
lemma sigmaHol_eq : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), sigmaEq (sigmaHol q, q) = 0 :=
  (Classical.choose_spec exists_sigmaHol).2.2.1
lemma sigmaHol_unique : ∃ U ∈ 𝓝 (0 : ℂ), ∃ V ∈ 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ q ∈ V, ∀ x ∈ U,
    sigmaEq (x, q) = 0 → x = sigmaHol q := (Classical.choose_spec exists_sigmaHol).2.2.2

/-- **`σ_δ(a) = σ̃(a, δ/(2-δ))`** for small `a`, `δ`: the `sInf`-defined branch height is the holomorphic branch.
Class: proved. -/
theorem sigmaDelta_eq_sigmaHol : ∃ r m δ₀ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧
    ∀ a δ : ℝ, |a| < r → 0 < δ → δ < δ₀ → etaDelta δ < m * r →
      ((sigmaDelta δ a : ℝ) : ℂ) = sigmaHol ((a : ℂ), (((δ / (2 - δ) : ℝ)) : ℂ)) := by
  obtain ⟨U, hU, V, hV, huniq⟩ := sigmaHol_unique
  obtain ⟨ρU, hρU, hUb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ρV, hρV, hVb⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r₁, m, M, hr₁, hm, hM, hpre⟩ := sigmaDelta_virV_preimage
  set ρ : ℝ := min ρU ρV with hρ
  have hρpos : 0 < ρ := lt_min hρU hρV
  refine ⟨min r₁ ρ, m, min (1 / 4) ρ, lt_min hr₁ hρpos, hm, lt_min (by norm_num) hρpos, ?_⟩
  intro a δ ha hδ hδ0 hη
  have hδ4 : δ < 1 / 4 := hδ0.trans_le (min_le_left _ _)
  have hδρ : δ < ρ := hδ0.trans_le (min_le_right _ _)
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
  have har₁ : |a| < r₁ := ha.trans_le (min_le_left _ _)
  have hηr₁ : etaDelta δ < m * r₁ := hη.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le)
  obtain ⟨hσ0, hσr, hσV, -, hσle⟩ := hpre a δ har₁ hη0 hηr₁
  set σ : ℝ := sigmaDelta δ a with hσdef
  have hσρ : σ < ρ := by
    have h1 : σ ≤ etaDelta δ / m := hσle
    have h2 : etaDelta δ / m < ρ := by
      rw [div_lt_iff₀ hm]
      calc etaDelta δ < m * min r₁ ρ := hη
        _ ≤ m * ρ := mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
        _ = ρ * m := mul_comm _ _
    linarith
  have hβ : (δ / (2 - δ) : ℝ) < ρ := by
    have h2 : 0 < 2 - δ := by linarith
    rw [div_lt_iff₀ h2]
    nlinarith only [hδρ, hδ, hδ4, hρpos]
  have hβ0 : 0 < (δ / (2 - δ) : ℝ) := by
    have h2 : 0 < 2 - δ := by linarith
    positivity
  -- the equation at `σ`
  have heq : sigmaEq ((σ : ℂ), ((a : ℂ), (((δ / (2 - δ) : ℝ)) : ℂ))) = 0 := by
    unfold sigmaEq
    simp only
    have hy := yVirC_etaDelta hδ hδ4
    have hy2 : yVirC (virV (-(σ * Complex.I)) (a : ℂ)) = -((((δ / (2 - δ) : ℝ)) : ℂ) * Complex.I) := by
      rw [hσV, hy]
    have hsl := slitSlope_mul (-(Complex.I * (σ : ℂ))) (a : ℂ)
    have hneg : (-(Complex.I * (σ : ℂ))) = -((σ : ℂ) * Complex.I) := by ring
    rw [hneg] at hsl ⊢
    rw [hy2] at hsl
    -- hsl : -(σ I) * slope = -(β I)
    have hI : (Complex.I) ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    linear_combination (-1 : ℂ) * hsl
  have hUmem : (σ : ℂ) ∈ U := by
    apply hUb
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    exact lt_of_lt_of_le hσρ (min_le_left _ _)
  have hVmem : ((a : ℂ), (((δ / (2 - δ) : ℝ)) : ℂ)) ∈ V := by
    apply hVb
    change ((a : ℂ), (((δ / (2 - δ) : ℝ)) : ℂ)) ∈ ball (0 : ℂ × ℂ) ρV
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hβ0.le]
    exact ⟨lt_of_lt_of_le (ha.trans_le (min_le_right _ _)) (min_le_right _ _),
      lt_of_lt_of_le hβ (min_le_right _ _)⟩
  exact huniq _ hVmem _ hUmem heq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.sigmaDelta_eq_sigmaHol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaDelta_eq_sigmaHol

end FormalResearch.ModularBootstrap.FiveTerm
