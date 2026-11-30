module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAiry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfOde
public import FormalResearch.Special.AiryBound

/-!
# The odd Laplace-Airy kernel `K₁(v, τ) = ∫_0^∞ t^{-1/2} e^{-τ t} Ai'(t - 2^{2/3} v) dt` (`cts:regI-vdC`; `E4`)

**Proved.**  `K₁` is the first-derivative companion of `I_half`: `K₁(v, 0) = 2π Ai(-v) Ai'(-v)` (the `u`-derivative of the Airy-square
identity), and the damping difference is the first moment of `w_1 = w_0'` against `Ai`: `K₁(v, τ) - K₁(v, 0) = ∫ w_1 Ai(· - X)`
(`airyMomX_k1_sub`).  Hence, for `τ ∈ (0, 1]`:

* `k1ker_large`: `|K₁(v, τ) - 2π Ai(-v) Ai'(-v)| ≤ C τ v^{-1/2}` for `v ≥ 1` (`airyBC_bnd_W1`);
* `k1ker_compact`: `|K₁(v, τ)| ≤ C` for `v ≤ 4` and `τ ≥ 0` (`|Ai'(s - X)| ≲ e^{X/2} e^{-s/2}`);
* `k1ker_lobe`: `|K₁(v, τ)| ≤ C e^{-|v|^{3/2}}` for `v ≤ -1`, `τ ≥ 0` (`|Ai'(y)| ≲ y^{1/4} e^{-(2/3) y^{3/2}}`).

Together they give the `K₁` envelope `|K₁ - 2π Ai Ai' 1_{1 ≤ v}| ≤ C (1 + v₊)^{-1/2}` (`k1ker_envelope`), the input of `etilde_bound_arith`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special

lemma k1ker_eq_airyMomX (v τ : ℝ) : K1ker v τ = airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) τ 1 := by
  unfold K1ker airyMomX airyLaplaceWeight
  simp only [airyD_one]

/-- **`K₁` minus its `τ = 0` value** is `O(τ v^{-1/2})` for `v ≥ 1`.  Class: proved. -/
theorem k1ker_large : ∃ C : ℝ, ∀ τ v : ℝ, 0 < τ → τ ≤ 1 → 1 ≤ v →
    |K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v)| ≤ C * τ * v ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := airyBC_bnd_W1
  refine ⟨C, fun τ v hτ hτ1 hv => ?_⟩
  have h0 : airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) 0 1 = 2 * π * airyAi (-v) * airyAi' (-v) := by
    have := integral_rpow_neg_half_airyAi' (-v)
    rw [← this]
    unfold airyMomX airyLaplaceWeight
    simp only [airyD_one, zero_mul, neg_zero, Real.exp_zero, mul_one]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [mul_neg]
    rfl
  have hsub := airyMomX_k1_sub hτ.le (2 ^ (2 / 3 : ℝ) * v)
  rw [h0, ← k1ker_eq_airyMomX] at hsub
  rw [hsub]
  exact hC τ v hτ hτ1 hv

/-- **`K₁` is bounded for `v ≤ 4`.**  Class: proved. -/
theorem k1ker_compact : ∃ C : ℝ, 0 < C ∧ ∀ τ v : ℝ, 0 ≤ τ → v ≤ 4 → |K1ker v τ| ≤ C := by
  obtain ⟨K, hK, hb⟩ := airyD_shift_abs_le 1
  set W : ℝ := ∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) (1 / 2) s with hW
  have hint := integrableOn_airyLaplaceWeight (p := -(1 / 2)) (τ := 1 / 2) (by norm_num) (by norm_num)
  have hWnn : 0 ≤ W := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    airyLaplaceWeight_nonneg _ _ (le_of_lt hs)
  refine ⟨K * Real.exp (1 / 2 * (2 ^ (2 / 3 : ℝ) * 4)) * W + 1, by positivity, fun τ v hτ hv => ?_⟩
  have hX : Real.exp (1 / 2 * (2 ^ (2 / 3 : ℝ) * v)) ≤ Real.exp (1 / 2 * (2 ^ (2 / 3 : ℝ) * 4)) :=
    Real.exp_le_exp.mpr (by
      have : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
      nlinarith only [hv, this])
  rw [k1ker_eq_airyMomX]
  unfold airyMomX
  have hg : IntegrableOn (fun s => (K * Real.exp (1 / 2 * (2 ^ (2 / 3 : ℝ) * 4))) *
      airyLaplaceWeight (-(1 / 2)) (1 / 2) s) (Ioi 0) := hint.const_mul _
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun s => airyLaplaceWeight (-(1 / 2)) τ s * airyD 1 (s - 2 ^ (2 / 3 : ℝ) * v)) hg (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs0.le)]
    have h1 := hb (2 ^ (2 / 3 : ℝ) * v) s
    have hτs : Real.exp (-(τ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hτ, hs0])
    have hs' : s ^ (-(1 / 2) : ℝ) ≥ 0 := Real.rpow_nonneg hs0.le _
    calc airyLaplaceWeight (-(1 / 2)) τ s * |airyD 1 (s - 2 ^ (2 / 3 : ℝ) * v)|
        ≤ (s ^ (-(1 / 2) : ℝ) * 1) * ((K * Real.exp (1 / 2 * (2 ^ (2 / 3 : ℝ) * 4))) *
            Real.exp (-((1 / 2 : ℝ) * s))) := by
          unfold airyLaplaceWeight
          refine mul_le_mul (mul_le_mul_of_nonneg_left hτs hs') (h1.trans ?_) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hK) (Real.exp_pos _).le
      _ = _ := by
          simp only [airyLaplaceWeight]
          rw [show -((1 / 2 : ℝ) * s) = -((1 / 2 : ℝ) * s) from rfl]
          ring)
  rw [Real.norm_eq_abs, integral_const_mul] at hle
  linarith only [hle]

/-- The `Ai'` decay on the forbidden side: for `s ≥ 0`, `a ≥ 1`, `|Ai'(s + a)| ≤ K₀ e^{-a^{3/2}/2} e^{-s/2}`. -/
lemma abs_airyAi'_add_le : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ s a : ℝ, 0 ≤ s → 1 ≤ a →
    |airyAi' (s + a)| ≤ K₀ * Real.exp (-(1 / 2) * a ^ (3 / 2 : ℝ)) * Real.exp (-(1 / 2) * s) := by
  refine ⟨(1 / (2 * π) * (√π + 1)) * 6 * Real.exp (1 / 2), by positivity, fun s a hs ha => ?_⟩
  have hy : 1 ≤ s + a := by linarith only [hs, ha]
  have hy0 : 0 < s + a := by linarith only [hy]
  have h1 := airyAi'_abs_le hy0
  set y : ℝ := s + a with hydef
  have h14 : y ^ (1 / 4 : ℝ) ≤ y ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have hm12 : y ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  have h14' : 1 ≤ y ^ (1 / 4 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hpoly : √π * y ^ (1 / 4 : ℝ) + y ^ (-(1 / 2) : ℝ) ≤ (√π + 1) * y ^ (1 / 4 : ℝ) := by
    nlinarith only [hm12, h14', Real.sqrt_nonneg π]
  have hlin : y ^ (3 / 2 : ℝ) ≤ 6 * Real.exp (y ^ (3 / 2 : ℝ) / 6) := by
    have := Real.add_one_le_exp (y ^ (3 / 2 : ℝ) / 6)
    linarith only [this]
  have hsup : s ^ (3 / 2 : ℝ) + a ^ (3 / 2 : ℝ) ≤ y ^ (3 / 2 : ℝ) :=
    Real.add_rpow_le_rpow_add hs (by linarith only [ha]) (by norm_num)
  have hs32 : s - 1 ≤ s ^ (3 / 2 : ℝ) := by
    by_cases hs1 : 1 ≤ s
    · have : s ^ (1 : ℝ) ≤ s ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      rw [Real.rpow_one] at this
      linarith only [this]
    · have := Real.rpow_nonneg hs (3 / 2 : ℝ)
      linarith only [this, not_le.mp hs1]
  have hπ : 0 < π := Real.pi_pos
  have hc : 0 ≤ 1 / (2 * π) * (√π + 1) := by positivity
  calc |airyAi' y| ≤ 1 / (2 * π) * (√π * y ^ (1 / 4 : ℝ) + y ^ (-(1 / 2) : ℝ)) * Real.exp (-(2 / 3) * y ^ (3 / 2 : ℝ)) := h1
    _ ≤ 1 / (2 * π) * ((√π + 1) * (6 * Real.exp (y ^ (3 / 2 : ℝ) / 6))) * Real.exp (-(2 / 3) * y ^ (3 / 2 : ℝ)) := by
        gcongr
        exact hpoly.trans (mul_le_mul_of_nonneg_left (h14.trans hlin) (by positivity))
    _ = (1 / (2 * π) * (√π + 1)) * 6 * Real.exp (-(1 / 2) * y ^ (3 / 2 : ℝ)) := by
        have : Real.exp (y ^ (3 / 2 : ℝ) / 6) * Real.exp (-(2 / 3) * y ^ (3 / 2 : ℝ)) =
            Real.exp (-(1 / 2) * y ^ (3 / 2 : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc 1 / (2 * π) * ((√π + 1) * (6 * Real.exp (y ^ (3 / 2 : ℝ) / 6))) * Real.exp (-(2 / 3) * y ^ (3 / 2 : ℝ))
            = (1 / (2 * π) * (√π + 1)) * 6 * (Real.exp (y ^ (3 / 2 : ℝ) / 6) * Real.exp (-(2 / 3) * y ^ (3 / 2 : ℝ))) := by
              ring
          _ = _ := by rw [this]
    _ ≤ (1 / (2 * π) * (√π + 1)) * 6 * (Real.exp (1 / 2) * Real.exp (-(1 / 2) * a ^ (3 / 2 : ℝ)) *
          Real.exp (-(1 / 2) * s)) := by
        gcongr
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hsup, hs32])
    _ = _ := by ring

/-- **Lobe decay of `K₁`.**  Class: proved. -/
theorem k1ker_lobe : ∃ C : ℝ, 0 < C ∧ ∀ τ v : ℝ, 0 ≤ τ → v ≤ -1 →
    |K1ker v τ| ≤ C * Real.exp (-(|v| ^ (3 / 2 : ℝ))) := by
  obtain ⟨K₀, hK₀, hbd⟩ := abs_airyAi'_add_le
  set W : ℝ := ∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) (1 / 2) s with hW
  have hint := integrableOn_airyLaplaceWeight (p := -(1 / 2)) (τ := 1 / 2) (by norm_num) (by norm_num)
  have hWnn : 0 ≤ W := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    airyLaplaceWeight_nonneg _ _ (le_of_lt hs)
  refine ⟨K₀ * W + 1, by positivity, fun τ v hτ hv => ?_⟩
  have hvabs : |v| = -v := abs_of_nonpos (by linarith only [hv])
  have hw : 1 ≤ |v| := by rw [hvabs]; linarith only [hv]
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have ha : 1 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * |v| := by nlinarith only [hk, hw]
  have ha3 : ((2 : ℝ) ^ (2 / 3 : ℝ) * |v|) ^ (3 / 2 : ℝ) = 2 * |v| ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (abs_nonneg v), ← Real.rpow_mul (by norm_num)]
    norm_num
  set a : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * |v| with hadef
  have hsa : ∀ s : ℝ, s - 2 ^ (2 / 3 : ℝ) * v = s + a := by
    intro s; rw [hadef, hvabs]; ring
  rw [k1ker_eq_airyMomX]
  unfold airyMomX
  have hg : IntegrableOn (fun s => (K₀ * Real.exp (-(1 / 2) * a ^ (3 / 2 : ℝ))) *
      airyLaplaceWeight (-(1 / 2)) (1 / 2) s) (Ioi 0) := hint.const_mul _
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun s => airyLaplaceWeight (-(1 / 2)) τ s * airyD 1 (s - 2 ^ (2 / 3 : ℝ) * v)) hg (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs0.le), airyD_one, hsa]
    have h1 := hbd s a hs0.le ha
    have hτs : Real.exp (-(τ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hτ, hs0])
    have hs' : s ^ (-(1 / 2) : ℝ) ≥ 0 := Real.rpow_nonneg hs0.le _
    calc airyLaplaceWeight (-(1 / 2)) τ s * |airyAi' (s + a)|
        ≤ (s ^ (-(1 / 2) : ℝ) * 1) * (K₀ * Real.exp (-(1 / 2) * a ^ (3 / 2 : ℝ)) * Real.exp (-(1 / 2) * s)) := by
          unfold airyLaplaceWeight
          exact mul_le_mul (mul_le_mul_of_nonneg_left hτs hs') h1 (abs_nonneg _) (by positivity)
      _ = _ := by
          simp only [airyLaplaceWeight]
          rw [show -((1 / 2 : ℝ) * s) = -(1 / 2) * s by ring]
          ring)
  rw [Real.norm_eq_abs, integral_const_mul] at hle
  have hexp : Real.exp (-(1 / 2) * a ^ (3 / 2 : ℝ)) = Real.exp (-(|v| ^ (3 / 2 : ℝ))) := by
    rw [ha3]; congr 1; ring
  rw [hexp] at hle
  have hE0 := (Real.exp_pos (-(|v| ^ (3 / 2 : ℝ)))).le
  nlinarith only [hle, hE0, hWnn, hK₀]

/-- **The `K₁` envelope.**  Class: proved.  For `τ ∈ (0, 1]` and `v > -1`:
`|K₁(v, τ) - 2π Ai(-v) Ai'(-v) 1_{1 ≤ v}| ≤ C (1 + max v 0)^{-1/2}`; and for `v ≤ -1`: `|K₁| ≤ C e^{-|v|^{3/2}}`. -/
theorem k1ker_envelope : ∃ C : ℝ, 0 < C ∧ ∀ τ v : ℝ, 0 < τ → τ ≤ 1 →
    (-1 < v → |K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
        C * (1 + max v 0) ^ (-(1 / 2) : ℝ)) ∧
    (v ≤ -1 → |K1ker v τ| ≤ C * Real.exp (-(|v| ^ (3 / 2 : ℝ)))) := by
  obtain ⟨C1, h1⟩ := k1ker_large
  obtain ⟨C2, hC2, h2⟩ := k1ker_compact
  obtain ⟨C3, hC3, h3⟩ := k1ker_lobe
  refine ⟨max (|C1| * Real.sqrt 2) (max (C2 * Real.sqrt 2) C3) + 1, by positivity, fun τ v hτ hτ1 => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    by_cases h1v : 1 ≤ v
    · have hv0 : 0 < v := by linarith only [h1v]
      simp only [h1v, ↓reduceIte, mul_one]
      refine (h1 τ v hτ hτ1 h1v).trans ?_
      have hm : max v 0 = v := max_eq_left hv0.le
      rw [hm]
      have hrel : v ^ (-(1 / 2) : ℝ) ≤ Real.sqrt 2 * (1 + v) ^ (-(1 / 2) : ℝ) := by
        have h2v : 1 + v ≤ 2 * v := by linarith only [h1v]
        have : (2 * v) ^ (-(1 / 2) : ℝ) ≤ (1 + v) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith only [hv0]) h2v (by norm_num)
        rw [Real.mul_rpow (by norm_num) hv0.le] at this
        have h2 : (2 : ℝ) ^ (-(1 / 2) : ℝ) * Real.sqrt 2 = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
        have h2' : 0 < (2 : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
        calc v ^ (-(1 / 2) : ℝ) = Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ)) := by
              rw [← mul_assoc, mul_comm (Real.sqrt 2), h2, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left this hs2.le
      have hτv : 0 ≤ v ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hv0.le _
      have hw : 0 ≤ (1 + v) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [hv0]) _
      have hC1' : C1 * τ * v ^ (-(1 / 2) : ℝ) ≤ |C1| * (Real.sqrt 2 * (1 + v) ^ (-(1 / 2) : ℝ)) := by
        have a1 : C1 * τ ≤ |C1| := by
          calc C1 * τ ≤ |C1 * τ| := le_abs_self _
            _ = |C1| * τ := by rw [abs_mul, abs_of_pos hτ]
            _ ≤ |C1| * 1 := mul_le_mul_of_nonneg_left hτ1 (abs_nonneg _)
            _ = |C1| := mul_one _
        exact (mul_le_mul_of_nonneg_right a1 hτv).trans (mul_le_mul_of_nonneg_left hrel (abs_nonneg _))
      refine hC1'.trans ?_
      have hM : |C1| * Real.sqrt 2 ≤ max (|C1| * Real.sqrt 2) (max (C2 * Real.sqrt 2) C3) + 1 := by
        linarith only [le_max_left (|C1| * Real.sqrt 2) (max (C2 * Real.sqrt 2) C3)]
      calc |C1| * (Real.sqrt 2 * (1 + v) ^ (-(1 / 2) : ℝ)) = (|C1| * Real.sqrt 2) * (1 + v) ^ (-(1 / 2) : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM hw
    · simp only [h1v, ↓reduceIte, mul_zero, sub_zero]
      refine (h2 τ v hτ.le (by linarith only [not_le.mp h1v])).trans ?_
      have hm : max v 0 ≤ 1 := max_le (not_le.mp h1v).le zero_le_one
      have hmm : 0 ≤ max v 0 := le_max_right _ _
      have hrel : 1 ≤ Real.sqrt 2 * (1 + max v 0) ^ (-(1 / 2) : ℝ) := by
        have : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith only [hmm]) (by linarith only [hm]) (by norm_num)
        have h2 : (2 : ℝ) ^ (-(1 / 2) : ℝ) * Real.sqrt 2 = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
        calc (1 : ℝ) = Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2) : ℝ) := by rw [mul_comm, h2]
          _ ≤ _ := mul_le_mul_of_nonneg_left this hs2.le
      have hw : 0 ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [hmm]) _
      have hM : C2 * Real.sqrt 2 ≤ max (|C1| * Real.sqrt 2) (max (C2 * Real.sqrt 2) C3) + 1 := by
        linarith only [le_max_left (C2 * Real.sqrt 2) C3, le_max_right (|C1| * Real.sqrt 2) (max (C2 * Real.sqrt 2) C3)]
      calc C2 = C2 * 1 := (mul_one _).symm
        _ ≤ C2 * (Real.sqrt 2 * (1 + max v 0) ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left hrel hC2.le
        _ = (C2 * Real.sqrt 2) * (1 + max v 0) ^ (-(1 / 2) : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM hw
  · refine (h3 τ v hτ.le hv).trans ?_
    have hE := (Real.exp_pos (-(|v| ^ (3 / 2 : ℝ)))).le
    have hM : C3 ≤ max (|C1| * Real.sqrt 2) (max (C2 * Real.sqrt 2) C3) + 1 := by
      linarith only [le_max_right (C2 * Real.sqrt 2) C3, le_max_right (|C1| * Real.sqrt 2) (max (C2 * Real.sqrt 2) C3)]
    exact mul_le_mul_of_nonneg_right hM hE

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.k1ker_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k1ker_large

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.k1ker_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k1ker_compact

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.k1ker_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k1ker_lobe

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.k1ker_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k1ker_envelope

end FormalResearch.ModularBootstrap.FiveTerm
