module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfE4b
public import FormalResearch.Special.AiryKernelOpSharp

/-!
# Envelopes of `I_half` and `J_{3/2}` on `v > -1` from `E4b` (`cts:regI-vdC`; `E4`)

**Proved.**  With `w = 1 + max v 0`: for `τ ∈ (0, 1)` and `v > -1`,
`|I_half(-v, τ)| ≤ C w^{-1/2}` and `|J_{3/2}(v, τ)| ≤ C (w^{1/2} e^{-2^{2/3} τ max v 0} + w^{-1/2} w^{-1/2})`.
Inputs: `e4b` (the `ΔI - M` bound for `v ≥ 1`, `|ΔI| ≤ Cτ`, `|J| ≤ C` for `|v| ≤ 4`, `|J - (2^{2/3}v)^{1/2} e^{-2^{2/3}τ v}| ≤ C/v`)
and `|Ai(-v)| ≤ 3 (1 + v)^{-1/4}`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special UpperDesign

/-- `x^{-1/2} = (√x)⁻¹`. -/
lemma rpow_neg_half_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2) : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]

/-- The `v ≥ 1` part. -/
lemma ihalf_j32_envelope_large : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ v : ℝ, 1 ≤ v →
    |Ihalf (-v) τ| ≤ C * (Real.sqrt (1 + v))⁻¹ ∧
    |J32 v τ| ≤ C * (Real.sqrt (1 + v) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) + (1 + v)⁻¹) := by
  obtain ⟨Ce, hCe, hE⟩ := e4b
  set c0 : ℝ := 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) with hc0
  have hc0pos : 0 < c0 := by positivity
  set K0 : ℝ := 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π with hK0
  have hK0pos : 0 < K0 := by positivity
  refine ⟨9 * c0 + 2 * Ce + K0 * Real.sqrt 2 + 2 ^ (1 / 3 : ℝ) + 2 * Ce, by positivity, fun τ hτ hτ1 v hv => ?_⟩
  obtain ⟨h1, -, -, h4, -, -⟩ := hE τ hτ hτ1
  have hv0 : 0 < v := by linarith only [hv]
  have hw1 : 1 ≤ 1 + v := by linarith only [hv0]
  set w : ℝ := 1 + v with hw
  have hw0 : 0 < w := by linarith only [hw1]
  have hsw : 1 ≤ Real.sqrt w := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hw1
  have hsw0 : 0 < Real.sqrt w := by linarith only [hsw]
  have hswsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw0.le
  -- `√v ≥ √w / √2`
  have hsv : Real.sqrt w ≤ Real.sqrt 2 * Real.sqrt v := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith only [hv])
  have hsv0 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hs20 : 0 < Real.sqrt 2 := by positivity
  have hinvw : (1 + v)⁻¹ ≤ (Real.sqrt w)⁻¹ := by
    refine inv_anti₀ hsw0 ?_
    nlinarith only [hsw, hswsq]
  -- Ai² bound
  have hAi : airyAi (-v) ^ 2 ≤ 9 * (Real.sqrt w)⁻¹ := by
    have h := abs_airyAi_le_of_nonpos (x := -v) (by linarith only [hv0])
    rw [abs_neg, abs_of_pos hv0] at h
    have h2 : (airyAi (-v)) ^ 2 = |airyAi (-v)| ^ 2 := (sq_abs _).symm
    rw [h2]
    have hpos : 0 ≤ |airyAi (-v)| := abs_nonneg _
    calc |airyAi (-v)| ^ 2 ≤ (3 * (1 + v) ^ (-(1 / 4) : ℝ)) ^ 2 := pow_le_pow_left₀ hpos h 2
      _ = 9 * ((1 + v) ^ (-(1 / 4) : ℝ)) ^ 2 := by ring
      _ = 9 * (Real.sqrt w)⁻¹ := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le, ← rpow_neg_half_eq hw0.le]
          norm_num
  have hdelta : |DeltaI v τ - Mker v τ| ≤ Ce * τ / v := h1 v hv
  have hCeτ : Ce * τ / v ≤ Ce * (Real.sqrt w)⁻¹ * 2 := by
    have : Ce * τ / v ≤ Ce / v := by
      rw [div_le_div_iff_of_pos_right hv0]; nlinarith only [hCe, hτ1, hτ]
    refine this.trans ?_
    have hvw : 1 / v ≤ 2 * (Real.sqrt w)⁻¹ := by
      rw [div_le_iff₀ hv0]
      have : (Real.sqrt w)⁻¹ * Real.sqrt w = 1 := inv_mul_cancel₀ hsw0.ne'
      nlinarith only [hv, hsw, this, hsw0, hswsq, inv_pos.mpr hsw0]
    calc Ce / v = Ce * (1 / v) := by ring
      _ ≤ Ce * (2 * (Real.sqrt w)⁻¹) := mul_le_mul_of_nonneg_left hvw hCe.le
      _ = _ := by ring
  have hMker : |Mker v τ| ≤ K0 * Real.sqrt 2 * (Real.sqrt w)⁻¹ := by
    unfold Mker
    have h23 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
    have hE1 : 0 ≤ 1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) := by
      rw [sub_nonneg]
      refine Real.exp_le_one_iff.mpr ?_
      have := mul_pos (mul_pos h23 hτ) hv0
      linarith only [this]
    have hE2 : 1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ 1 := by
      have := Real.exp_pos (-(2 ^ (2 / 3 : ℝ) * τ * v)); linarith only [this]
    rw [abs_of_nonneg (by positivity)]
    have hvm : v ^ (-(1 / 2) : ℝ) ≤ Real.sqrt 2 * (Real.sqrt w)⁻¹ := by
      rw [rpow_neg_half_eq hv0.le]
      have e : (Real.sqrt v)⁻¹ = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt v)⁻¹ := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hsw0 hsv) hs20.le
    calc 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))
        ≤ K0 * (Real.sqrt 2 * (Real.sqrt w)⁻¹) * 1 := by
          rw [← hK0]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hvm hK0pos.le) hE2 hE1 (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hI : Ihalf (-v) τ = c0 * airyAi (-v) ^ 2 - DeltaI v τ := by unfold DeltaI; rw [← hc0]; ring
    rw [hI]
    have hD : |DeltaI v τ| ≤ Ce * (Real.sqrt w)⁻¹ * 2 + K0 * Real.sqrt 2 * (Real.sqrt w)⁻¹ := by
      have := abs_sub_abs_le_abs_sub (DeltaI v τ) (Mker v τ)
      linarith only [this, hdelta, hCeτ, hMker]
    have hAi' : |c0 * airyAi (-v) ^ 2| ≤ c0 * (9 * (Real.sqrt w)⁻¹) := by
      rw [abs_mul, abs_of_pos hc0pos, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hAi hc0pos.le
    calc |c0 * airyAi (-v) ^ 2 - DeltaI v τ| ≤ |c0 * airyAi (-v) ^ 2| + |DeltaI v τ| := abs_sub _ _
      _ ≤ c0 * (9 * (Real.sqrt w)⁻¹) + (Ce * (Real.sqrt w)⁻¹ * 2 + K0 * Real.sqrt 2 * (Real.sqrt w)⁻¹) := add_le_add hAi' hD
      _ ≤ _ := by
          have : 0 ≤ (Real.sqrt w)⁻¹ := (inv_pos.mpr hsw0).le
          nlinarith only [this, hCe, hK0pos, hs20, hc0pos, (by positivity : (0 : ℝ) ≤ 2 ^ (1 / 3 : ℝ)),
            mul_nonneg hCe.le this]
  · have hJ := h4 v hv
    have habs := abs_sub_abs_le_abs_sub (J32 v τ) ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))
    have hlead : (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 / 3 : ℝ) * Real.sqrt w := by
      rw [Real.mul_rpow (by positivity) hv0.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_eq_rpow]
      have : v ≤ w := by linarith only [hw]
      have h2 := Real.sqrt_le_sqrt this
      have h3 : (2 : ℝ) ^ (2 / 3 * (1 / 2) : ℝ) = 2 ^ (1 / 3 : ℝ) := by norm_num
      rw [h3]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hexp0 := (Real.exp_pos (-(2 ^ (2 / 3 : ℝ) * τ * v))).le
    have hlead' : |(2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤
        2 ^ (1 / 3 : ℝ) * (Real.sqrt w * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) := by
      rw [abs_of_nonneg (by positivity)]
      calc (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))
          ≤ (2 ^ (1 / 3 : ℝ) * Real.sqrt w) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) :=
            mul_le_mul_of_nonneg_right hlead hexp0
        _ = _ := by ring
    have hJv : |J32 v τ| ≤ 2 ^ (1 / 3 : ℝ) * (Real.sqrt w * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) + Ce / v := by
      linarith only [habs, hJ, hlead']
    have hCv : Ce / v ≤ Ce * 2 * (1 + v)⁻¹ := by
      rw [div_le_iff₀ hv0]
      have : (1 + v)⁻¹ * (1 + v) = 1 := inv_mul_cancel₀ (by linarith only [hw0, hw])
      have hi : 0 < (1 + v)⁻¹ := inv_pos.mpr (by linarith only [hw0, hw])
      nlinarith only [this, hi, hv, hCe, mul_nonneg hCe.le hi.le]
    have hp : 0 ≤ Real.sqrt w * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) := by positivity
    have hq : 0 ≤ (1 + v)⁻¹ := by positivity
    have hK2 : 0 ≤ K0 * Real.sqrt 2 := by positivity
    have h213 : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hnn : 0 ≤ 9 * c0 + 2 * Ce + K0 * Real.sqrt 2 + 2 ^ (1 / 3 : ℝ) + 2 * Ce := by positivity
    calc |J32 v τ| ≤ 2 ^ (1 / 3 : ℝ) * (Real.sqrt w * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) + Ce * 2 * (1 + v)⁻¹ := by
          linarith only [hJv, hCv]
      _ ≤ _ := by
          nlinarith only [mul_nonneg (by positivity : 0 ≤ 9 * c0 + 4 * Ce + K0 * Real.sqrt 2) hp,
            mul_nonneg (by positivity : 0 ≤ 9 * c0 + 2 * Ce + K0 * Real.sqrt 2 + 2 ^ (1 / 3 : ℝ)) hq,
            mul_nonneg h213 hp, mul_nonneg hCe.le hq]

/-- The `-1 < v < 1` part. -/
lemma ihalf_j32_envelope_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ v : ℝ, -1 < v → v < 1 →
    |Ihalf (-v) τ| ≤ C ∧ |J32 v τ| ≤ C := by
  obtain ⟨Ce, hCe, hE⟩ := e4b
  set c0 : ℝ := 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) with hc0
  have hc0pos : 0 < c0 := by positivity
  refine ⟨9 * c0 + Ce, by positivity, fun τ hτ hτ1 v hv1 hv2 => ?_⟩
  obtain ⟨-, h2, -, -, h5, -⟩ := hE τ hτ hτ1
  have hv4 : |v| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hv1, hv2]
  have hD := h2 v hv4
  have hJ := h5 v hv4
  refine ⟨?_, hJ.trans (by nlinarith only [hc0pos, hCe])⟩
  have hI : Ihalf (-v) τ = c0 * airyAi (-v) ^ 2 - DeltaI v τ := by unfold DeltaI; rw [← hc0]; ring
  rw [hI]
  have h3 := abs_airyAi_le_three (-v)
  have hA2 : airyAi (-v) ^ 2 ≤ 9 := by
    have : |airyAi (-v)| ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at this; linarith only [this]
  have : |c0 * airyAi (-v) ^ 2| ≤ c0 * 9 := by
    rw [abs_mul, abs_of_pos hc0pos, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hA2 hc0pos.le
  calc |c0 * airyAi (-v) ^ 2 - DeltaI v τ| ≤ |c0 * airyAi (-v) ^ 2| + |DeltaI v τ| := abs_sub _ _
    _ ≤ c0 * 9 + Ce * τ := add_le_add this hD
    _ ≤ _ := by nlinarith only [hCe, hτ1, hτ, hc0pos, mul_nonneg hCe.le hτ.le]

/-- `exp(-x) ≥ 1/8` for `0 ≤ x ≤ 2`. -/
lemma exp_neg_ge_eighth {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 2) : 1 / 8 ≤ Real.exp (-x) := by
  have h1 : Real.exp x ≤ Real.exp 2 := Real.exp_le_exp.mpr hx
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 : 0 < Real.exp 1 := Real.exp_pos 1
  have h5 : Real.exp 2 ≤ 8 := by rw [h2]; nlinarith only [h3, h4]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos x) (h1.trans h5)

/-- **`I_half`, `J_{3/2}` envelopes.**  Class: proved from `e4b`. -/
theorem ihalf_j32_envelope : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ v : ℝ, -1 < v →
    |Ihalf (-v) τ| ≤ C * (1 + max v 0) ^ (-(1 / 2) : ℝ) ∧
    |J32 v τ| ≤ C * ((1 + max v 0) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) +
      (1 + max v 0) ^ (-(1 / 2) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C1, hC1, h1⟩ := ihalf_j32_envelope_large
  obtain ⟨C2, hC2, h2⟩ := ihalf_j32_envelope_small
  refine ⟨1 + C1 + 8 * C2, by linarith only [hC1, hC2], fun τ hτ hτ1 v hv => ?_⟩
  have hm0 : 0 ≤ max v 0 := le_max_right _ _
  have hw1 : 1 ≤ 1 + max v 0 := by linarith only [hm0]
  have hw0 : 0 < 1 + max v 0 := by linarith only [hw1]
  have hinv : (1 + max v 0) ^ (-(1 / 2) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) = (1 + max v 0)⁻¹ := by
    rw [rpow_neg_half_eq hw0.le, ← mul_inv, Real.mul_self_sqrt hw0.le]
  rw [hinv, rpow_neg_half_eq hw0.le, ← Real.sqrt_eq_rpow]
  set w : ℝ := 1 + max v 0 with hw
  have hsw : 1 ≤ Real.sqrt w := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hw1
  have hsw0 : 0 < Real.sqrt w := by linarith only [hsw]
  have hiw : 0 ≤ (Real.sqrt w)⁻¹ := (inv_pos.mpr hsw0).le
  have hE0 := (Real.exp_pos (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))).le
  have hwi : 0 ≤ w⁻¹ := (inv_pos.mpr hw0).le
  by_cases hv1 : 1 ≤ v
  · have hv0 : 0 < v := by linarith only [hv1]
    have hm : max v 0 = v := max_eq_left hv0.le
    obtain ⟨a1, a2⟩ := h1 τ hτ hτ1 v hv1
    have hwv : w = 1 + v := by rw [hw, hm]
    rw [hwv, hm]
    have hiw' : 0 ≤ (Real.sqrt (1 + v))⁻¹ := by rw [← hwv]; exact hiw
    have hX : 0 ≤ Real.sqrt (1 + v) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) + (1 + v)⁻¹ := by
      rw [← hwv, ← hm]; positivity
    refine ⟨a1.trans ?_, a2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith only [hC1, hC2]) hiw'
    · exact mul_le_mul_of_nonneg_right (by linarith only [hC1, hC2]) hX
  · have hvl : v < 1 := not_le.mp hv1
    obtain ⟨b1, b2⟩ := h2 τ hτ hτ1 v hv hvl
    have hmle : max v 0 ≤ 1 := max_le hvl.le zero_le_one
    have hw2 : w ≤ 2 := by rw [hw]; linarith only [hmle]
    have hsw2 : Real.sqrt w ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by linarith only [hw2])
    have hhalf : 1 / 2 ≤ (Real.sqrt w)⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le hsw0 hsw2
    have hEge : 1 / 8 ≤ Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := by
      refine exp_neg_ge_eighth (by positivity) ?_
      have h23 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hτm : τ * max v 0 ≤ 1 := by nlinarith only [hτ1, hmle, hm0, hτ]
      calc 2 ^ (2 / 3 : ℝ) * τ * max v 0 = 2 ^ (2 / 3 : ℝ) * (τ * max v 0) := by ring
        _ ≤ 2 * 1 := mul_le_mul h23 hτm (by positivity) (by norm_num)
        _ = 2 := by norm_num
    refine ⟨b1.trans ?_, b2.trans ?_⟩
    · nlinarith only [hhalf, hC1, hC2, mul_nonneg hC2 hiw]
    · have hsE : 1 / 8 ≤ Real.sqrt w * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := by
        nlinarith only [hsw, hEge, hE0]
      have hCC : 0 ≤ 1 + C1 + 8 * C2 := by linarith only [hC1, hC2]
      have hpp : 0 ≤ Real.sqrt w * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) + w⁻¹ := by positivity
      nlinarith only [hsE, hwi, hC1, hC2, mul_nonneg hC2 hwi]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ihalf_j32_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ihalf_j32_envelope

end FormalResearch.ModularBootstrap.FiveTerm
