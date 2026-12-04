module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSzC1Tip
public import FormalResearch.ModularBootstrap.Spin.SpinZTipDeriv

/-!
# SPIN-Z Part L (L3a, part 4): analytic low-energy range `isl:F3`(3)

Paper II, `spinning_integer_poincare.tex`, Section `isl:F3`(3).

For `b_t > 0`, `Δ ≥ 0`, and `4 b_t² + 2 Δ ≤ 1 / 4`, the tip coefficient `C_1(b_t, Δ)` is
uniformly strictly negative:
`szC1 b_t Δ ≤ (2 / (3 π)) * log (5 / (3 √3)) < 0`.

The proof follows `isl:F3`(3) verbatim:
1. With `ℓ = log sinh(π b_t)` and `R = √(b_t² + Δ)`, `x(s; b_t) ≥ max(b_t, (s + ℓ) / π)` gives
   `(3 π / 2) C_1(b_t, Δ) ≤ (1 + b_t / R) log(((1 - e^{-2 π b_t}) e^{π R}) / 2)`.
2. By Cauchy-Schwarz, `(b_t + R)² ≤ 4 b_t² + 2 Δ ≤ 1 / 4`, so `b_t + R ≤ 1 / 2`.
3. With `y = e^{-π b_t} ∈ (0, 1)`, the log argument is at most
   `(1 / 2) e^{π / 2} (y - y³) ≤ e^{π / 2} / (3 √3) < 5 / (3 √3) < 1`.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `exp (π / 2) < 5` (via `π < 3.1416`, `exp (0.7854) < 2.2`, `2.2² = 4.84 < 5`). -/
lemma exp_pi_div_two_lt_five : Real.exp (π / 2) < 5 := by
  have hpi : π / 2 < 7854 / 10000 * 2 := by
    have := Real.pi_lt_d4
    linarith
  have hx : (0 : ℝ) ≤ 7854 / 10000 := by norm_num
  have hxb : |(7854 / 10000 : ℝ)| ≤ 1 := by norm_num
  have hbd := Real.exp_bound (x := (7854 / 10000 : ℝ)) hxb (n := 6) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, (7854 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
      |(7854 / 10000 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ).factorial * (6 : ℕ))) < 22 / 10 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have he1 : Real.exp (7854 / 10000) < 22 / 10 := by
    have := (abs_sub_le_iff.mp hbd).1
    linarith
  have he2 : Real.exp (7854 / 10000 * 2) = Real.exp (7854 / 10000) ^ 2 := by
    rw [show (7854 / 10000 : ℝ) * 2 = 7854 / 10000 + 7854 / 10000 by ring, Real.exp_add, sq]
  have hsq : Real.exp (7854 / 10000) ^ 2 < (22 / 10 : ℝ) ^ 2 := by
    have := Real.exp_pos (7854 / 10000)
    nlinarith
  calc Real.exp (π / 2) < Real.exp (7854 / 10000 * 2) := Real.exp_lt_exp.mpr hpi
    _ = Real.exp (7854 / 10000) ^ 2 := he2
    _ < (22 / 10 : ℝ) ^ 2 := hsq
    _ < 5 := by norm_num

/-- Shifted tail integral `∫_{s₁}^∞ (1 - ((s + ℓ)/π) / √(((s + ℓ)/π)² + Δ)) ds = π (√(b² + Δ) - b)`
for `s₁ = π b - ℓ`, `b > 0`, `Δ ≥ 0`. -/
lemma low_energy_tail_integral {b ℓ Δ : ℝ} (hb : 0 < b) (hΔ : 0 ≤ Δ) :
    let s1 := π * b - ℓ
    IntegrableOn (fun s : ℝ => 1 - ((s + ℓ) / π) / Real.sqrt (((s + ℓ) / π) ^ 2 + Δ)) (Ioi s1) ∧
    ∫ s in Ioi s1, (1 - ((s + ℓ) / π) / Real.sqrt (((s + ℓ) / π) ^ 2 + Δ)) =
      π * (Real.sqrt (b ^ 2 + Δ) - b) := by
  intro s1
  have hpi := Real.pi_pos
  let G : ℝ → ℝ := fun s => π * ((s + ℓ) / π - Real.sqrt (((s + ℓ) / π) ^ 2 + Δ))
  have hderiv : ∀ s ∈ Ioi s1,
      HasDerivAt G (1 - ((s + ℓ) / π) / Real.sqrt (((s + ℓ) / π) ^ 2 + Δ)) s := by
    intro s hs
    have hy : b < (s + ℓ) / π := by
      have : π * b - ℓ < s := hs
      rw [lt_div_iff₀ hpi]; linarith
    have hy_pos : 0 < (s + ℓ) / π := hb.trans hy
    have hpos : 0 < ((s + ℓ) / π) ^ 2 + Δ := by positivity
    have h1 : HasDerivAt (fun t : ℝ => (t + ℓ) / π) (1 / π) s :=
      ((hasDerivAt_id s).add_const ℓ).div_const π
    have h2 := ((h1.pow 2).add_const Δ).sqrt hpos.ne'
    have h3 := (h1.sub h2).const_mul π
    refine h3.congr_deriv ?_
    have hsr : Real.sqrt (((s + ℓ) / π) ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    field_simp [hsr, hpi.ne']
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hy : Tendsto (fun s : ℝ => (s + ℓ) / π) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hpi
    have hz : Tendsto (fun y : ℝ => y - Real.sqrt (y ^ 2 + Δ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y => -(Δ / y)) (h := fun _ => 0)
        (by simpa using ((tendsto_const_nhds (x := Δ)).div_atTop tendsto_id).neg) tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have h1 : Real.sqrt (y ^ 2 + Δ) ≤ y + Δ / y := by
          rw [Real.sqrt_le_left (by positivity)]
          have : (y + Δ / y) ^ 2 = y ^ 2 + 2 * Δ + (Δ / y) ^ 2 := by field_simp; ring
          rw [this]; nlinarith [sq_nonneg (Δ / y)]
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have : y ≤ Real.sqrt (y ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
        linarith
    simpa [G] using (hz.comp hy).const_mul π
  have hG_s1 : G s1 = π * (b - Real.sqrt (b ^ 2 + Δ)) := by
    dsimp only [G, s1]
    have : (π * b - ℓ + ℓ) / π = b := by field_simp [hpi.ne']; ring
    rw [this]
  have hcont : ContinuousWithinAt G (Ici s1) s1 := by
    have hc : Continuous G := by dsimp [G]; fun_prop
    exact hc.continuousWithinAt
  have hnn : ∀ s ∈ Ioi s1, 0 ≤ 1 - ((s + ℓ) / π) / Real.sqrt (((s + ℓ) / π) ^ 2 + Δ) := by
    intro s hs
    have hy : 0 < (s + ℓ) / π := by
      have : π * b - ℓ < s := hs
      exact hb.trans ((lt_div_iff₀ hpi).mpr (by linarith))
    have hle : ((s + ℓ) / π) / Real.sqrt (((s + ℓ) / π) ^ 2 + Δ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by linarith)
    linarith
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim, hG_s1]
  ring

/-- **`isl:F3`(3) (analytic low-energy range):**
for `b_t > 0`, `Δ ≥ 0`, and `4 b_t² + 2 Δ ≤ 1 / 4`, the tip coefficient satisfies the uniform
strict negative bound `szC1 b_t Δ ≤ (2 / (3 π)) * log (5 / (3 √3)) < 0`. -/
theorem szC1_low_energy_neg {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (hlow : 4 * bt ^ 2 + 2 * Δ ≤ 1 / 4) :
    szC1 bt Δ ≤ 2 / (3 * π) * Real.log (5 / (3 * Real.sqrt 3)) ∧
    2 / (3 * π) * Real.log (5 / (3 * Real.sqrt 3)) < 0 := by
  have hpi := Real.pi_pos
  set ℓ : ℝ := Real.log (Real.sinh (π * bt)) with hℓ_def
  set R : ℝ := Real.sqrt (bt ^ 2 + Δ) with hR_def
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = bt ^ 2 + Δ := Real.sq_sqrt (by positivity)
  have hS_pos : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
  -- `s₁ = π bt - ℓ > 0` because `sinh(π bt) < exp(π bt)`
  have hsinh_lt : Real.sinh (π * bt) < Real.exp (π * bt) := by
    rw [Real.sinh_eq]
    have h1 := Real.exp_pos (π * bt)
    have h2 := Real.exp_pos (-(π * bt))
    linarith
  have hℓ_lt : ℓ < π * bt := by
    have := Real.log_lt_log hS_pos hsinh_lt
    rwa [Real.log_exp] at this
  set s1 : ℝ := π * bt - ℓ with hs1_def
  have hs1_pos : 0 < s1 := sub_pos.mpr hℓ_lt
  -- Split `∫_0^∞ szPhi bt Δ s ds` at `s1`
  have hint := szPhi_integrableOn hbt hΔ
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s1 ∪ Ioi s1 := (Ioc_union_Ioi_eq_Ioi hs1_pos.le).symm
  have hI_bound : ∫ s in Ioi (0 : ℝ), szPhi bt Δ s ≤
      s1 * (1 - bt / R) + π * (R - bt) := by
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set (by rw [hsplit]; exact subset_union_left))
      (hint.mono_set (by rw [hsplit]; exact subset_union_right))]
    have h1 : ∫ s in Ioc (0 : ℝ) s1, szPhi bt Δ s ≤ s1 * (1 - bt / R) := by
      have hc : ∫ _ in Ioc (0 : ℝ) s1, (1 - bt / R) = s1 * (1 - bt / R) := by
        simp [Measure.real, Real.volume_Ioc, hs1_pos.le]
      rw [← hc]
      refine setIntegral_mono_on (hint.mono_set (by rw [hsplit]; exact subset_union_left))
        (by simp) measurableSet_Ioc fun s _ => ?_
      have hx_ge : bt ≤ szX bt s := by
        have hx0 : szX bt 0 = bt := by
          unfold szX; rw [Real.cosh_zero, mul_one, Real.arsinh_sinh]; field_simp [hpi.ne']
        calc bt = szX bt 0 := hx0.symm
          _ ≤ szX bt s := szX_zero_le hbt s
      have := div_sqrt_mono hbt hx_ge hΔ le_rfl
      unfold szPhi
      linarith
    have h2 : ∫ s in Ioi s1, szPhi bt Δ s ≤ π * (R - bt) := by
      obtain ⟨hti, htv⟩ := low_energy_tail_integral (ℓ := ℓ) hbt hΔ
      rw [← htv]
      refine setIntegral_mono_on (hint.mono_set (by rw [hsplit]; exact subset_union_right))
        hti measurableSet_Ioi fun s hs => ?_
      have hy : bt < (s + ℓ) / π := by
        have : π * bt - ℓ < s := hs
        rw [lt_div_iff₀ hpi]; linarith
      have hy_pos : 0 < (s + ℓ) / π := hbt.trans hy
      have hyx : (s + ℓ) / π ≤ szX bt s := szX_ge hbt s
      have := div_sqrt_mono hy_pos hyx hΔ le_rfl
      unfold szPhi
      linarith
    linarith
  -- Rewrite upper bound as `(1 + bt / R) * log (((1 - e^{-2 π bt}) e^{π R}) / 2)`
  have hlog_arg_pos : 0 < (1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2 := by
    have h1 : Real.exp (-2 * π * bt) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    positivity
  have hlog_eq : ℓ - π * bt + π * R =
      Real.log ((1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2) := by
    have hsinh_eq : Real.sinh (π * bt) = Real.exp (π * bt) * (1 - Real.exp (-2 * π * bt)) / 2 := by
      rw [Real.sinh_eq]
      have hmul : Real.exp (π * bt) * Real.exp (-2 * π * bt) = Real.exp (-(π * bt)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hprod : Real.sinh (π * bt) * Real.exp (-(π * bt)) * Real.exp (π * R) =
        (1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2 := by
      rw [hsinh_eq]
      have h1 : Real.exp (π * bt) * Real.exp (-(π * bt)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp (π * bt) * (1 - Real.exp (-2 * π * bt)) / 2 * Real.exp (-(π * bt)) *
            Real.exp (π * R)
          = (Real.exp (π * bt) * Real.exp (-(π * bt))) *
            ((1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2) := by ring
        _ = (1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2 := by rw [h1, one_mul]
    rw [← hprod, Real.log_mul (mul_pos hS_pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hS_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, ← hℓ_def]
    ring
  have hscaled : 3 * π / 2 * szC1 bt Δ ≤
      (1 + bt / R) * Real.log ((1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2) := by
    have h1 : 3 * π / 2 * szC1 bt Δ = 2 * ℓ + ∫ s in Ioi (0 : ℝ), szPhi bt Δ s := by
      rw [szC1_eq]; field_simp [hpi.ne']; ring
    have h2 : 2 * ℓ + (s1 * (1 - bt / R) + π * (R - bt)) =
        (1 + bt / R) * (ℓ - π * bt + π * R) := by
      dsimp only [s1]
      field_simp [hR_pos.ne']
      ring
    rw [h1, ← hlog_eq, ← h2]
    linarith
  -- Cauchy-Schwarz: `bt + R ≤ 1 / 2`
  have hbtR : bt + R ≤ 1 / 2 := by
    have hsq : (bt + R) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have : (bt + R) ^ 2 ≤ 2 * (bt ^ 2 + R ^ 2) := by nlinarith [sq_nonneg (bt - R)]
      rw [hR2] at this
      linarith
    nlinarith [hbt, hR_pos]
  -- Bound the log argument by `5 / (3 √3)`
  set y : ℝ := Real.exp (-(π * bt)) with hy_def
  have hy_pos : 0 < y := Real.exp_pos _
  have harg_le : (1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2 ≤ 5 / (3 * Real.sqrt 3) := by
    have heR : Real.exp (π * R) ≤ Real.exp (π / 2) * y := by
      rw [hy_def, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hy2 : Real.exp (-2 * π * bt) = y ^ 2 := by
      rw [hy_def, sq, ← Real.exp_add]; congr 1; ring
    have h1y2 : 0 ≤ 1 - y ^ 2 := by
      have hy1 : y ≤ 1 := by rw [hy_def, Real.exp_le_one_iff]; nlinarith
      nlinarith
    have hcubic : y - y ^ 3 ≤ 2 / (3 * Real.sqrt 3) := by
      have hfact : 2 / (3 * Real.sqrt 3) - (y - y ^ 3) =
          (y - 1 / Real.sqrt 3) ^ 2 * (y + 2 / Real.sqrt 3) := by
        have hsr : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
        field_simp [hsr]
        ring_nf
        rw [hsq, h3]
        ring
      have hnn : 0 ≤ (y - 1 / Real.sqrt 3) ^ 2 * (y + 2 / Real.sqrt 3) := by positivity
      linarith
    calc (1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2
        ≤ (1 - y ^ 2) * (Real.exp (π / 2) * y) / 2 := by
          rw [hy2]; gcongr
      _ = Real.exp (π / 2) / 2 * (y - y ^ 3) := by ring
      _ ≤ Real.exp (π / 2) / 2 * (2 / (3 * Real.sqrt 3)) := by
          gcongr
      _ = Real.exp (π / 2) / (3 * Real.sqrt 3) := by ring
      _ ≤ 5 / (3 * Real.sqrt 3) := by
          gcongr; exact exp_pi_div_two_lt_five.le
  have h5_lt : 5 / (3 * Real.sqrt 3) < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq : (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hlog_neg : Real.log (5 / (3 * Real.sqrt 3)) < 0 :=
    Real.log_neg (by positivity) h5_lt
  have hlog_le : Real.log ((1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2) ≤
      Real.log (5 / (3 * Real.sqrt 3)) :=
    Real.log_le_log hlog_arg_pos harg_le
  have h1_le : 1 ≤ 1 + bt / R := le_add_of_nonneg_right (by positivity)
  have hprod_le : (1 + bt / R) * Real.log ((1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2) ≤
      Real.log (5 / (3 * Real.sqrt 3)) := by
    calc (1 + bt / R) * Real.log ((1 - Real.exp (-2 * π * bt)) * Real.exp (π * R) / 2)
        ≤ (1 + bt / R) * Real.log (5 / (3 * Real.sqrt 3)) :=
          mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ ≤ 1 * Real.log (5 / (3 * Real.sqrt 3)) := by nlinarith
      _ = Real.log (5 / (3 * Real.sqrt 3)) := one_mul _
  refine ⟨?_, mul_neg_of_pos_of_neg (by positivity) hlog_neg⟩
  have h3p : 0 < 3 * π / 2 := by positivity
  have hfin : 3 * π / 2 * szC1 bt Δ ≤ Real.log (5 / (3 * Real.sqrt 3)) := hscaled.trans hprod_le
  have hmul := mul_le_mul_of_nonneg_left hfin (by positivity : (0 : ℝ) ≤ 2 / (3 * π))
  have hcancel : 2 / (3 * π) * (3 * π / 2 * szC1 bt Δ) = szC1 bt Δ := by field_simp [hpi.ne']
  rwa [hcancel] at hmul

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szC1_low_energy_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szC1_low_energy_neg

end FormalResearch.ModularBootstrap.Spin.SpinZ
