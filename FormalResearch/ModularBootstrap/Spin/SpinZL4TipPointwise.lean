module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartISlice
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen

/-!
# SPIN-Z Part L (L7): the pointwise `(N, μ)` deficit bound for the tip row

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
Part I against `dν_V`. This is the pointwise version of `partITerm_le_of_deficit`
(`Spin/SpinZL4PartISlice`): the same deficit hypothesis, but stated for the tip row
`‖tipRow a Φ N μ j Δ b‖` at a general shift pair `(N, μ)` (`6 ∣ N`, `1 ≤ μ`, `N + μ ≤ a`) at a
given point `b`, instead of the (6,1) Part I lattice term `partITerm` at a shifted point `x`.

The Part I geometry (`eq:L25`, the lower bound `√ε₀ ≤ ξ_{b_t}(b)`) is a hypothesis here, as the
caller supplies it from `partI_geom`. The `ξ ≤ 1` bound and the strip membership are derived.

**Proved, unconditional** (guards `[propext, Classical.choice, Quot.sound]`):
* `tipRow_le_of_deficit`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- **Pointwise deficit bound for the tip row at a general shift pair `(N, μ)`.** If `Δ = j/(2a) ≤ 1`,
`2Δ < κ ≤ κ_*`, `0 ≤ b < b_t(κ, Δ)`, the Part I lower bound `√ε₀ ≤ ξ_{b_t}(b)` holds, and the
deficit `12(U_orig + L_Δ)(b) ≤ -θ min(ξ, ξ₀)` holds, then
`‖tipRow a Φ N μ j Δ b‖ ≤ C (1 + ε₀^{-1/2})^P N² μ a² log(2+a) M[Φ] e^{-aθ min(√ε₀, ξ₀)}`,
with `C, P` independent of `(a, ε₀, κ, θ, ξ₀, Δ, N, μ, j, Φ, b)`. -/
theorem tipRow_le_of_deficit : ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ {a ε0 κ θ ξ₀ Δ : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {b : ℝ},
      100 ≤ a → 0 < ε0 → κ ≤ kappaStar → 0 ≤ θ → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      (N + μ : ℝ) ≤ a → SpinTestClass a Φ → (j : ℝ) / (2 * a) = Δ → Δ ≤ 1 → 2 * Δ < κ →
      0 ≤ b → b < btOf κ Δ → √ε0 ≤ xiChart (btOf κ Δ) b →
      12 * (uOrig (btOf κ Δ) Δ (b : ℂ) + spinL Δ b) ≤ -θ * min (xiChart (btOf κ Δ) b) ξ₀ →
      ‖tipRow a Φ N μ j Δ (b : ℂ)‖ ≤
        C * (1 + (√ε0)⁻¹) ^ P * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
        Real.exp (-(a * θ * min (√ε0) ξ₀)) := by
  obtain ⟨CF, PF, hCF, hPF, hF⟩ := plainRow_bound_all (B0 := xiStar) (Z := 1)
    xiStar_pos.le one_pos
  refine ⟨CF, PF, hCF, hPF, ?_⟩
  intro a ε0 κ θ ξ₀ Δ N μ j Φ b ha hε hκ hθ hN6 hN1 hμ hNμ hΦ hΔj hΔ1 hΔκ hb0 hbt hξ_ge hdef
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by rw [← hΔj]; positivity
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hLpos : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hsqε : 0 < √ε0 := Real.sqrt_pos.2 hε
  set bt : ℝ := btOf κ Δ with hbt_def
  set ξ : ℝ := xiChart bt b with hξ
  have hbt_sq : bt ^ 2 = (κ - 2 * Δ) / 4 := by
    rw [hbt_def]; unfold btOf
    rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
  have hbt_pos : 0 < bt := by
    rw [hbt_def]; unfold btOf
    exact Real.sqrt_pos.2 (by rw [max_eq_right (by linarith)]; linarith)
  have hbtx : bt ≤ xiStar := by
    have : bt ^ 2 ≤ xiStar ^ 2 := by
      rw [hbt_sq]
      have h2 : kappaStar = 4 * xiStar ^ 2 := rfl
      linarith
    exact (pow_le_pow_iff_left₀ hbt_pos.le xiStar_pos.le (by norm_num)).1 this
  have hstrip : (b : ℂ) ∈ slitStrip bt := by
    refine ⟨by simp, ?_⟩
    rintro ⟨-, h⟩
    simp only [Complex.ofReal_re] at h
    rw [abs_of_nonneg hb0] at h
    linarith
  have hζ : zetaB (aOfBt bt) (b : ℂ) = (ξ : ℂ) := zetaB_ofReal_eq_xiChart hb0 hbt.le
  have hξ_le_one : ξ ≤ 1 := by
    have hsb : Real.sinh (π * bt) ≤ 1 := by
      rw [← sinh_pi_mul_xiStar]
      exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbtx Real.pi_pos.le)
    have hc1 : 1 ≤ Real.cosh (π * b) := Real.one_le_cosh _
    have hs0 : 0 ≤ Real.sinh (π * bt) := Real.sinh_nonneg_iff.mpr (by positivity)
    rw [hξ]
    unfold xiChart
    calc √(Real.sinh (π * bt) ^ 2 - Real.sinh (π * b) ^ 2) / Real.cosh (π * b)
        ≤ √(Real.sinh (π * bt) ^ 2 - Real.sinh (π * b) ^ 2) :=
          div_le_self (Real.sqrt_nonneg _) hc1
      _ ≤ √(Real.sinh (π * bt) ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = Real.sinh (π * bt) := Real.sqrt_sq hs0
      _ ≤ 1 := hsb
  have hζnorm : ‖zetaB (aOfBt bt) (b : ℂ)‖ ≤ 1 := by
    rw [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hsqε hξ_ge)]
    exact hξ_le_one
  have hmain := hF (a := a) (N := N) (μ := μ) (j := j) (Φ := Φ) ha hN6 hN1 hμ hNμ
    (by rw [hΔj]; exact hΔ1) hΦ hbt_pos hbtx hstrip hζnorm
  rw [hζ, Complex.ofReal_re, hΔj, slitHarmonicExt_eq_twelve_uOrig hΔ0 hb0 hbt] at hmain
  have hexp : Real.exp (a * (12 * uOrig bt Δ (b : ℂ))) * Real.exp (12 * a * spinL Δ b) ≤
      Real.exp (-(a * θ * min (√ε0) ξ₀)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hmin : θ * min (√ε0) ξ₀ ≤ θ * min ξ ξ₀ :=
      mul_le_mul_of_nonneg_left (min_le_min hξ_ge le_rfl) hθ
    have h3 := mul_le_mul_of_nonneg_left hdef ha0.le
    nlinarith [h3, mul_le_mul_of_nonneg_left hmin ha0.le, ha0]
  have hpos1 : 0 ≤ 1 + ξ⁻¹ := add_nonneg zero_le_one (inv_nonneg.2 (le_trans hsqε.le hξ_ge))
  have hpow : (1 + ξ⁻¹) ^ PF ≤ (1 + (√ε0)⁻¹) ^ PF := by
    apply Real.rpow_le_rpow hpos1 _ hPF
    have : ξ⁻¹ ≤ (√ε0)⁻¹ := inv_anti₀ hsqε hξ_ge
    linarith only [this]
  have hX : 0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (sq_nonneg _)) hLpos) hM0
  have hCpow : 0 ≤ CF * (1 + ξ⁻¹) ^ PF := mul_nonneg hCF.le (Real.rpow_nonneg hpos1 _)
  rw [norm_tipRow, spinLC_ofReal hΔ0 hb0]
  calc ‖h8F a Φ N μ j (b : ℂ)‖ * Real.exp (12 * a * spinL Δ b)
      ≤ CF * (1 + ξ⁻¹) ^ PF * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (a * (12 * uOrig bt Δ (b : ℂ))) * Real.exp (12 * a * spinL Δ b) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_nonneg _)
    _ = CF * (1 + ξ⁻¹) ^ PF * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          (Real.exp (a * (12 * uOrig bt Δ (b : ℂ))) * Real.exp (12 * a * spinL Δ b)) := by ring
    _ ≤ CF * (1 + ξ⁻¹) ^ PF * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (-(a * θ * min (√ε0) ξ₀)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hCpow hX)
    _ ≤ CF * (1 + (√ε0)⁻¹) ^ PF * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (-(a * θ * min (√ε0) ξ₀)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCF.le) hX

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tipRow_le_of_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tipRow_le_of_deficit

end FormalResearch.ModularBootstrap.Spin.SpinZ
