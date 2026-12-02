module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfPrimitiveBounds

/-!
# `E4cAll`, clause (i): the bounded-window bound for the primitive `Pprim`

For `τ ∈ (0, 1]` and `v ≤ 2`, the primitive `P(v, τ) = Pprim v τ` and its `τ`-derivative are bounded
uniformly in `τ` and `v`.  Proof: `|airyPrimB t| ≤ K e^{-(2/3) t}` on all of `ℝ`, so with `X = 2^{2/3} v`
the weight `s^p e^{-τ s} |airyPrimB (s - X)|` is dominated by `K e^{2X/3} s^p e^{-(2/3) s}`, which is
integrable and independent of `τ ≥ 0`.  For `v ≥ 2` the bounds `pprim_X_bound`, `pprim_X_deriv_bound` apply.

Class: proved (no integration by parts is needed for the window, since the exponential majorant of `airyPrimB`
already gives a `τ`-uniform bound for `X` bounded above).
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open UpperDesign FormalResearch.Special

/-- `|airyPrimB t| ≤ K e^{-(2/3) t}` on all of `ℝ` (the decay of `airyPrimB` at `+∞` and the boundedness of the
tail integral, with the indicator contributing `≤ e^{-(2/3)t}` as well). -/
lemma airyPrimB_abs_le_exp_all : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |airyPrimB t| ≤ K * Real.exp (-(2 / 3) * t) := by
  obtain ⟨C, hC, hA⟩ := abs_airyAi_le_exp
  refine ⟨1 + C * (3 / 2), by positivity, fun t => ?_⟩
  have hG := (exp_neg_integrableOn_Ioi t (by norm_num : (0 : ℝ) < 2 / 3)).const_mul C
  have hb : ∀ᵐ s ∂volume.restrict (Ioi t), ‖airyAi s‖ ≤ C * Real.exp (-(2 / 3) * s) :=
    Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hA s
  have h := norm_integral_le_of_norm_le hG hb
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : -(2 / 3 : ℝ) < 0)] at h
  have hi : |(if 0 < t then (0 : ℝ) else 1)| ≤ Real.exp (-(2 / 3) * t) := by
    rcases le_or_gt t 0 with ht | ht
    · rw [ite_eq_right (not_lt.mpr ht), abs_one, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [ht])
    · rw [ite_eq_left ht, abs_zero]
      exact (Real.exp_pos _).le
  have hJ : |∫ s in Ioi t, airyAi s| ≤ C * (3 / 2) * Real.exp (-(2 / 3) * t) := by
    refine h.trans_eq ?_
    field_simp
  unfold airyPrimB
  calc _ ≤ |(if 0 < t then (0 : ℝ) else 1)| + |∫ s in Ioi t, airyAi s| := abs_sub _ _
    _ ≤ _ := by nlinarith only [hi, hJ]

/-- Uniform bound for the Laplace-Airy moments of `airyPrimB` with an exponential majorant in the shift:
`|∫_0^∞ s^p e^{-τ s} B(s - X) ds| ≤ K e^{2X/3}` for `τ ≥ 0`. -/
lemma pweight_airyPrimB_bound {p : ℝ} (hp : -1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ X : ℝ, 0 ≤ τ →
      |∫ s in Ioi (0 : ℝ), airyLaplaceWeight p τ s * airyPrimB (s - X)| ≤ K * Real.exp ((2 / 3) * X) := by
  obtain ⟨KB, hKB, hK⟩ := airyPrimB_abs_le_exp_all
  have hint := integrableOn_airyLaplaceWeight (p := p) (τ := 2 / 3) hp (by norm_num)
  have hI0 : 0 ≤ ∫ s in Ioi (0 : ℝ), airyLaplaceWeight p (2 / 3) s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs => airyLaplaceWeight_nonneg p _ (le_of_lt hs)
  refine ⟨KB * ∫ s in Ioi (0 : ℝ), airyLaplaceWeight p (2 / 3) s, mul_nonneg hKB hI0,
    fun τ X hτ => ?_⟩
  have hbd : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖airyLaplaceWeight p τ s * airyPrimB (s - X)‖ ≤
        (KB * Real.exp ((2 / 3) * X)) * airyLaplaceWeight p (2 / 3) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg p τ hs0.le)]
    have hb := hK (s - X)
    have hexp : Real.exp (-(2 / 3) * (s - X)) = Real.exp ((2 / 3) * X) * Real.exp (-((2 / 3) * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at hb
    have hw : 0 ≤ s ^ p := Real.rpow_nonneg hs0.le p
    have h1 : Real.exp (-(τ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hτ, hs0])
    have hE : 0 ≤ Real.exp (-(τ * s)) := (Real.exp_pos _).le
    simp only [airyLaplaceWeight]
    calc s ^ p * Real.exp (-(τ * s)) * |airyPrimB (s - X)|
        ≤ s ^ p * 1 * (KB * (Real.exp ((2 / 3) * X) * Real.exp (-((2 / 3) * s)))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hw) hb (abs_nonneg _)
          positivity
      _ = (KB * Real.exp ((2 / 3) * X)) * (s ^ p * Real.exp (-((2 / 3) * s))) := by ring
  have hdom := (hint.const_mul (KB * Real.exp ((2 / 3) * X)))
  have h := norm_integral_le_of_norm_le hdom hbd
  rw [MeasureTheory.integral_const_mul] at h
  refine (Real.norm_eq_abs _ ▸ h).trans_eq ?_
  ring

/-- **Bounded-window bound.** For `v ≤ 2` and `τ > 0`, both `|P(v,τ)|` and `|∂_τ P(v,τ)|` are bounded by a constant
independent of `τ` and `v`. -/
theorem pprim_window_bound : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ v : ℝ, v ≤ 2 →
    |Pprim v τ| ≤ C ∧ |deriv (fun t => Pprim v t) τ| ≤ C := by
  obtain ⟨K1, hK1, h1⟩ := pweight_airyPrimB_bound (p := -(1 / 2)) (by norm_num)
  obtain ⟨K2, hK2, h2⟩ := pweight_airyPrimB_bound (p := 1 / 2) (by norm_num)
  set E : ℝ := Real.exp ((2 / 3) * (2 * (2 : ℝ) ^ (2 / 3 : ℝ))) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hC : 0 < (K1 + K2) * E + 1 := by positivity
  refine ⟨(K1 + K2) * E + 1, hC, fun τ hτ v hv => ?_⟩
  have hk : (0 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hX : (2 : ℝ) ^ (2 / 3 : ℝ) * v ≤ 2 * (2 : ℝ) ^ (2 / 3 : ℝ) := by nlinarith only [hk, hv]
  have hexp : Real.exp ((2 / 3) * ((2 : ℝ) ^ (2 / 3 : ℝ) * v)) ≤ E :=
    Real.exp_le_exp.mpr (by nlinarith only [hX])
  have hτ2 : -(2 / 3 : ℝ) < τ := by linarith only [hτ]
  have hP : |Pprim v τ| ≤ K1 * E := by
    have := h1 τ ((2 : ℝ) ^ (2 / 3 : ℝ) * v) hτ.le
    unfold Pprim
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left hexp hK1
  have hD : |deriv (fun t => Pprim v t) τ| ≤ K2 * E := by
    rw [(hasDerivAt_pprim v hτ2).deriv, abs_neg]
    have := h2 τ ((2 : ℝ) ^ (2 / 3 : ℝ) * v) hτ.le
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left hexp hK2
  have hK1E : 0 ≤ K1 * E := mul_nonneg hK1 hEpos.le
  have hK2E : 0 ≤ K2 * E := mul_nonneg hK2 hEpos.le
  refine ⟨hP.trans ?_, hD.trans ?_⟩ <;> nlinarith only [hK1E, hK2E, hEpos]

/-- The lower bound `(3/2) ≤ 2^{2/3}`, used to compare `2^{2/3} v` with `1 + v`. -/
lemma three_halves_le_two_rpow_two_thirds : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
  have h3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < (3 / 2) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt hpos (by norm_num)
  norm_num at this
  linarith only [this, h3]

/-- **Clause (i) of `E4cAll`.** Uniform bounds for `|P|` and `|∂_τ P|` on `τ ∈ (0, 1]` and all `v`, with the
decay rates `(1 + v_+)^{-1}` and `(1 + v_+)^{-1/2}`. -/
theorem pprim_clause_i : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ v : ℝ,
    |Pprim v τ| ≤ C * (1 + max v 0)⁻¹ ∧
      |deriv (fun t => Pprim v t) τ| ≤ C * (1 + max v 0) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨Cw, hCw, hw⟩ := pprim_window_bound
  obtain ⟨K1, hK1, h1⟩ := pprim_X_bound
  obtain ⟨K2, hK2, h2⟩ := pprim_X_deriv_bound
  refine ⟨3 * Cw + K1 + K2, by positivity, fun τ hτ hτ1 v => ?_⟩
  have hm0 : 0 ≤ max v 0 := le_max_right _ _
  have hD0 : 0 < 1 + max v 0 := by linarith only [hm0]
  rcases le_total v 2 with hv | hv
  · -- bounded window
    have hmax : max v 0 ≤ 2 := max_le hv (by norm_num)
    have hinv : (1 / 3 : ℝ) ≤ (1 + max v 0)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hD0 (by linarith only [hmax])
    have hrp : (1 / 3 : ℝ) ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := 1 + max v 0) (by linarith only [hm0])
        (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)
      rw [Real.rpow_neg_one] at h
      linarith only [h, hinv]
    obtain ⟨hwP, hwD⟩ := hw τ hτ v hv
    constructor
    · refine hwP.trans ?_
      nlinarith only [hinv, hCw, hK1, hK2, mul_le_mul_of_nonneg_left hinv (le_of_lt (by positivity : (0:ℝ) < 3 * Cw + K1 + K2))]
    · refine hwD.trans ?_
      nlinarith only [hrp, hCw, hK1, hK2, mul_le_mul_of_nonneg_left hrp (le_of_lt (by positivity : (0:ℝ) < 3 * Cw + K1 + K2))]
  · -- large v: X = 2^{2/3} v ≥ 1 + v
    have hmx : max v 0 = v := max_eq_left (by linarith only [hv])
    rw [hmx]
    have hX2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * v := by
      nlinarith only [three_halves_le_two_rpow_two_thirds, hv]
    have hXv : 1 + v ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * v := by
      nlinarith only [three_halves_le_two_rpow_two_thirds, hv]
    have hX0 : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * v := by linarith only [hX2]
    have hXinv : ((2 : ℝ) ^ (2 / 3 : ℝ) * v)⁻¹ ≤ (1 + v)⁻¹ :=
      inv_anti₀ (by linarith only [hv]) hXv
    have hP := h1 (2 ^ (2 / 3 : ℝ) * v) τ hX2 hτ hτ1
    have hD := h2 (2 ^ (2 / 3 : ℝ) * v) τ hX2 hτ hτ1
    rw [Real.rpow_neg_one] at hP
    have hrp : ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) ≤ (1 + v) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hv]) hXv (by norm_num)
    have hPv : |Pprim v τ| ≤ K1 * (1 + v)⁻¹ := by
      unfold Pprim
      refine hP.trans ?_
      exact mul_le_mul_of_nonneg_left hXinv hK1
    have hDv : |deriv (fun t => Pprim v t) τ| ≤ K2 * (1 + v) ^ (-(1 / 2) : ℝ) := by
      rw [(hasDerivAt_pprim v (by linarith only [hτ])).deriv, abs_neg]
      refine hD.trans ?_
      exact mul_le_mul_of_nonneg_left hrp hK2
    have hi0 : 0 ≤ (1 + v)⁻¹ := by positivity
    have hr0 : 0 ≤ (1 + v) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [hv]) _
    constructor
    · refine hPv.trans ?_
      nlinarith only [hi0, hCw, hK1, hK2]
    · refine hDv.trans ?_
      nlinarith only [hr0, hCw, hK1, hK2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.pweight_airyPrimB_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pweight_airyPrimB_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.pprim_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pprim_window_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.pprim_clause_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pprim_clause_i

end FormalResearch.ModularBootstrap.FiveTerm
