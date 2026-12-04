module

public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierCauchy
public import FormalResearch.ModularBootstrap.Spin.SpinZSeriesInversion

/-!
# SPIN-Z: local Taylor-coefficient calculus and `M^{-1} M = 1` on a disc (`spinnotes:K1`(4), `isl:eq-H28`)

The Taylor coefficients `m_n = multCoeff a P n` of `M(q) = exp(a P(q))` depend only on the germ of
`P` at `0`.  This module localises `multCoeff_convolution` and `multiplier_inversion_exp`
(`SpinZMultiplierInverse`) from entire symbols `P` to symbols holomorphic on an open ball
`Metric.ball 0 ρ` (`0 < ρ`), as needed for the rational symbol `P_4` (`spinnotes:K1`(4)) on
`|q| < 1/|w|`.

It also records two small local power-series helpers used by `SpinZWienerExp` and `SpinZEqK13`:
* `taylorCoeff0_mul`: Leibniz product rule for `iteratedDeriv m (f * g) 0 / m!` at `ContDiffAt`.
* `taylorCoeff0_eq_of_hasSum`: uniqueness of Taylor coefficients from a convergent power series on
  a ball `Metric.ball 0 ρ` (`0 < ρ`).
* `hasSum_multCoeff_ball`: `exp(a P(q)) = ∑' n, multCoeff a P n * q ^ n` on `Metric.ball 0 ρ`.
-/

@[expose] public section

open Complex Finset Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Local Leibniz product rule for Taylor coefficients at `0`: for `f, g` of class `C^m` at `0`,
`(f * g)^{(m)}(0) / m! = ∑_{k + l = m} (f^{(k)}(0) / k!) * (g^{(l)}(0) / l!)`. -/
lemma taylorCoeff0_mul {f g : ℂ → ℂ} {m : ℕ}
    (hf : ContDiffAt ℂ m f 0) (hg : ContDiffAt ℂ m g 0) :
    iteratedDeriv m (f * g) 0 / m.factorial =
      ∑ kl ∈ antidiagonal m,
        (iteratedDeriv kl.1 f 0 / kl.1.factorial) *
          (iteratedDeriv kl.2 g 0 / kl.2.factorial) := by
  have hL := iteratedDeriv_mul (n := m) (x := (0 : ℂ)) hf hg
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => (iteratedDeriv k f 0 / k.factorial) * (iteratedDeriv l g 0 / l.factorial))]
  have hterm : ∀ i ∈ range (m + 1),
      (iteratedDeriv i f 0 / i.factorial) * (iteratedDeriv (m - i) g 0 / (m - i).factorial) =
        (m.choose i * iteratedDeriv i f 0 * iteratedDeriv (m - i) g 0) / m.factorial := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hch : (m.choose i : ℂ) * i.factorial * (m - i).factorial = m.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    have h2 : ((m - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h3 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    rw [eq_div_iff h3, ← hch]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← hL]

/-- If `P` is holomorphic on `Metric.ball 0 ρ` (`0 < ρ`), then `q ↦ exp (a * P q)` is analytic at `0`. -/
lemma analyticAt_exp_mul_of_ball {a ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) :
    AnalyticAt ℂ (fun q => Complex.exp ((a : ℂ) * P q)) 0 := by
  have hP0 : AnalyticAt ℂ P 0 := hP.analyticAt (ball_mem_nhds 0 hρ)
  exact (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul hP0)

/-- **`M^{-1} M = 1` on a disc** (`spinnotes:K1`(4), `isl:eq-H28`): for any symbol `P` holomorphic
on `Metric.ball 0 ρ` (`0 < ρ`) and any real `a`, the Taylor coefficients of `exp(-a P)` and
`exp(a P)` at `0` satisfy `∑_{k + l = m} m_k^{(-1)} m_l = δ_{m, 0}`. -/
theorem multCoeff_convolution_ball {a ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) (m : ℕ) :
    ∑ kl ∈ antidiagonal m, multCoeff (-a) P kl.1 * multCoeff a P kl.2 =
      if m = 0 then 1 else 0 := by
  set f : ℂ → ℂ := fun q => Complex.exp (((-a : ℝ) : ℂ) * P q) with hf
  set g : ℂ → ℂ := fun q => Complex.exp ((a : ℂ) * P q) with hg
  have hfg : (f * g) = fun _ => (1 : ℂ) := by
    funext q
    simp only [hf, hg, Pi.mul_apply, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  have hfc : ContDiffAt ℂ m f 0 :=
    (analyticAt_exp_mul_of_ball (a := -a) hρ hP).contDiffAt.of_le le_top
  have hgc : ContDiffAt ℂ m g 0 :=
    (analyticAt_exp_mul_of_ball (a := a) hρ hP).contDiffAt.of_le le_top
  have hmul := taylorCoeff0_mul hfc hgc
  change ∑ kl ∈ antidiagonal m,
      (iteratedDeriv kl.1 f 0 / kl.1.factorial) * (iteratedDeriv kl.2 g 0 / kl.2.factorial) = _
  rw [← hmul, hfg, iteratedDeriv_const]
  split_ifs with h
  · subst h; simp
  · simp

/-- **`isl:eq-H28` / `spinnotes:K1`(4) on a disc**: for any symbol `P` holomorphic on
`Metric.ball 0 ρ` (`0 < ρ`), absolutely summable coefficient sequences of `exp(±a P)`, and any
bounded sequence `H`, `∑_k m_k^{(-1)} (∑_n m_n H_{k+n}) = H_0`. -/
theorem multiplier_inversion_exp_ball {a ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) {H : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖H n‖ ≤ B)
    (hinv : Summable fun k => ‖multCoeff (-a) P k‖)
    (hfwd : Summable fun n => ‖multCoeff a P n‖) :
    ∑' k, multCoeff (-a) P k * ∑' n, multCoeff a P n * H (k + n) = H 0 :=
  multiplier_inversion hB hinv hfwd (multCoeff_convolution_ball hρ hP)

/-- Uniqueness of Taylor coefficients at `0`: if `f(q) = ∑' n, c n * q ^ n` (via `HasSum`) on
`Metric.ball 0 ρ` (`0 < ρ`), then `iteratedDeriv n f 0 / n! = c n` for every `n`. -/
lemma taylorCoeff0_eq_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsum : ∀ q ∈ ball (0 : ℂ) ρ, HasSum (fun n : ℕ => c n * q ^ n) (f q)) (n : ℕ) :
    iteratedDeriv n f 0 / n.factorial = c n := by
  let r : NNReal := ⟨ρ / 2, by positivity⟩
  have hr_pos : (0 : ℝ) < r := half_pos hρ
  have hr_lt : (r : ℝ) < ρ := half_lt_self hρ
  have hmem : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    exact hr_lt
  have hsumm : Summable fun k : ℕ => c k * ((r : ℝ) : ℂ) ^ k := (hsum _ hmem).summable
  have htend : Tendsto (fun k : ℕ => ‖c k * ((r : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using hsumm.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := htend.bddAbove_range
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hr_le : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun k => ?_
    have hk : ‖c k * ((r : ℝ) : ℂ) ^ k‖ ≤ C := hC ⟨k, rfl⟩
    have hnorm : ‖p k‖ = ‖c k‖ := FormalMultilinearSeries.ofScalars_norm ℂ c k
    rw [hnorm]
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hk
  have hp : HasFPowerSeriesOnBall f p 0 (r : ENNReal) :=
    { r_le := hr_le
      r_pos := by exact_mod_cast hr_pos
      hasSum := fun {y} hy => by
        have hy_lt : ‖y‖ < ρ := by
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
          have hyr : (‖y‖₊ : ℝ) < r := by exact_mod_cast hy
          exact hyr.trans hr_lt
        have hs := hsum y (by simpa [mem_ball_zero_iff] using hy_lt)
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs }
  have hp_at : HasFPowerSeriesAt f p 0 := ⟨r, hp⟩
  have hf_an : AnalyticAt ℂ f 0 := ⟨p, hp_at⟩
  have heq : FormalMultilinearSeries.ofScalars ℂ (fun k => iteratedDeriv k f 0 / k.factorial) = p :=
    hf_an.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_at
  have hfun := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ heq
  exact congrFun hfun n

/-- Power-series representation on the disc: if `P` is holomorphic on `Metric.ball 0 ρ` (`0 < ρ`),
then `HasSum (fun n => multCoeff a P n * q ^ n) (exp (a * P q))` for every `q ∈ Metric.ball 0 ρ`. -/
theorem hasSum_multCoeff_ball {a ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) {q : ℂ} (hq : q ∈ ball (0 : ℂ) ρ) :
    HasSum (fun n : ℕ => multCoeff a P n * q ^ n) (Complex.exp ((a : ℂ) * P q)) := by
  have hq_lt : ‖q‖ < ρ := by simpa [mem_ball_zero_iff] using hq
  let R : NNReal := ⟨(‖q‖ + ρ) / 2, by linarith [norm_nonneg q]⟩
  have hR_pos : (0 : NNReal) < R := by
    change (0 : ℝ) < (‖q‖ + ρ) / 2
    linarith [norm_nonneg q]
  have hR_lt : (R : ℝ) < ρ := by
    change (‖q‖ + ρ) / 2 < ρ
    linarith
  have hq_lt_R : ‖q‖ < (R : ℝ) := by
    change ‖q‖ < (‖q‖ + ρ) / 2
    linarith
  have hsub : closedBall (0 : ℂ) (R : ℝ) ⊆ ball (0 : ℂ) ρ :=
    closedBall_subset_ball hR_lt
  have hf_diff : DifferentiableOn ℂ (fun z => Complex.exp ((a : ℂ) * P z)) (closedBall 0 (R : ℝ)) := by
    intro z hz
    have hPz : DifferentiableWithinAt ℂ P (closedBall 0 (R : ℝ)) z :=
      (hP z (hsub hz)).mono hsub
    exact ((differentiableWithinAt_const _).mul hPz).cexp
  have hfps : HasFPowerSeriesOnBall (fun z => Complex.exp ((a : ℂ) * P z))
      (cauchyPowerSeries (fun z => Complex.exp ((a : ℂ) * P z)) 0 R) 0 R :=
    hf_diff.hasFPowerSeriesOnBall hR_pos
  have hf_an : AnalyticAt ℂ (fun z => Complex.exp ((a : ℂ) * P z)) 0 :=
    analyticAt_exp_mul_of_ball hρ hP
  have hfps' : HasFPowerSeriesOnBall (fun z => Complex.exp ((a : ℂ) * P z))
      (FormalMultilinearSeries.ofScalars ℂ (multCoeff a P)) 0 R := by
    have h2 : HasFPowerSeriesAt (fun z => Complex.exp ((a : ℂ) * P z))
        (FormalMultilinearSeries.ofScalars ℂ (multCoeff a P)) 0 :=
      hf_an.hasFPowerSeriesAt
    exact h2.eq_formalMultilinearSeries hfps.hasFPowerSeriesAt ▸ hfps
  have hq_eball : q ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hq_lt_R
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    hfps'.hasSum hq_eball

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeff_convolution_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeff_convolution_ball

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion_exp_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion_exp_ball

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasSum_multCoeff_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hasSum_multCoeff_ball

end FormalResearch.ModularBootstrap.Spin.SpinZ
