module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfOde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfDuhamel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfBounds
public import FormalResearch.Special.AiryEnergyAsym

/-!
# The one-sided bound for `ΔI - M`

Third line of `cts:Ihalf-bnds`: `ΔI - M ≤ ½ c_A Ai(-v)² + C (τ v^{-5/2} + τ² v^{-3/2})` for `v ≥ 1`, `τ ∈ (0,1)`.
With `E_J(u) = J_{3/2}(v,u) - X^{1/2} e^{-uX}`, `X = 2^{2/3} v`, one has `∂_u(ΔI - M) = √π E_J`, the damping equation
`E_J' + X E_J = ½ K₁ + (u/2) I - u² J` (`airyMomX_ode`) with the right side bounded above by `a₀ + a₁u + a₂u²`,
`a₀ = π Ai(-v) Ai'(-v)`, and `E_J(0) = (2/2^{2/3})(π(Ai'² + v Ai²) - √v)` of size `v^{-3/4}|Ai| + v^{-5/2}`
(`airy_energy_asymptotic`).  The Duhamel comparison (`duhamel_upper`) and `ab ≤ εa² + b²/4ε` finish.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special UpperDesign

lemma J32_eq_airyMomX (v u : ℝ) : J32 v u = airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) u 0 := by
  unfold J32 airyMomX
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [airyLaplaceWeight, airyD_zero]

lemma Ihalf_neg_eq (v u : ℝ) :
    Ihalf (-v) u = √π * airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) u 0 := by
  unfold Ihalf airyMomX
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [airyLaplaceWeight, airyD_zero]
  congr 2
  ring

lemma Mker_eq {v : ℝ} (hv : 0 < v) (u : ℝ) :
    Mker v u = √π * ((2 ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) *
      (1 - Real.exp (-(u * (2 ^ (2 / 3 : ℝ) * v))))) := by
  have hX : ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) =
      2 ^ (-(1 / 3) : ℝ) * v ^ (-(1 / 2) : ℝ) := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hE : u * (2 ^ (2 / 3 : ℝ) * v) = 2 ^ (2 / 3 : ℝ) * u * v := by ring
  rw [Mker, hX, hE]
  ring

lemma hasDerivAt_G {v : ℝ} (hv : 0 < v) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t => DeltaI v t - Mker v t)
      (√π * (J32 v u - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(u * (2 ^ (2 / 3 : ℝ) * v))))) u := by
  set k : ℝ := 2 ^ (2 / 3 : ℝ) with hk
  have hk0 : 0 < k := by positivity
  set X : ℝ := k * v with hX
  have hX0 : 0 < X := by positivity
  -- derivative of `ΔI`
  have h1 := hasDerivAt_airyMomX (p := -(1 / 2)) (by norm_num) hu X
  rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num] at h1
  have h2 : HasDerivAt (fun t => DeltaI v t) (√π * airyMomX X (1 / 2) u 0) u := by
    have e : (fun t => DeltaI v t) = fun t => 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2 -
        √π * airyMomX X (-(1 / 2)) t 0 := by
      funext t
      unfold DeltaI
      rw [Ihalf_neg_eq]
    rw [e]
    exact ((h1.const_mul (√π)).const_sub _).congr_deriv (by ring)
  -- derivative of `M`
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t * X))) (-(X * Real.exp (-(u * X)))) u := by
    have h := (((hasDerivAt_id' u).mul_const X).neg).exp
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have h3 : HasDerivAt (fun t => Mker v t) (√π * (X ^ (1 / 2 : ℝ) * Real.exp (-(u * X)))) u := by
    have e : (fun t => Mker v t) = fun t => √π * (X ^ (-(1 / 2) : ℝ) * (1 - Real.exp (-(t * X)))) :=
      funext (Mker_eq hv)
    rw [e]
    refine ((hexp.const_sub 1).const_mul (X ^ (-(1 / 2) : ℝ)) |>.const_mul (√π)).congr_deriv ?_
    have : X ^ (-(1 / 2) : ℝ) * X = X ^ (1 / 2 : ℝ) := by
      have := Real.rpow_add hX0 (-(1 / 2)) 1
      rw [Real.rpow_one] at this
      rw [← this]
      norm_num
    calc √π * (X ^ (-(1 / 2) : ℝ) * - -(X * Real.exp (-(u * X))))
        = √π * ((X ^ (-(1 / 2) : ℝ) * X) * Real.exp (-(u * X))) := by ring
      _ = _ := by rw [this]
  have h := h2.sub h3
  refine h.congr_deriv ?_
  rw [J32_eq_airyMomX]
  ring

/-- `E_J(u) = J_{3/2}(v, u) - X^{1/2} e^{-uX}`, `X = 2^{2/3} v`, and its derivative. -/
lemma hasDerivAt_EJ {X : ℝ} {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t => airyMomX X (1 / 2) t 0 - X ^ (1 / 2 : ℝ) * Real.exp (-(t * X)))
      (-airyMomX X (1 / 2 + 1) u 0 + X ^ (1 / 2 : ℝ) * (X * Real.exp (-(u * X)))) u := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t * X))) (-(X * Real.exp (-(u * X)))) u := by
    have h := (((hasDerivAt_id' u).mul_const X).neg).exp
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  exact ((hasDerivAt_airyMomX (p := 1 / 2) (by norm_num) hu X).sub
    (hexp.const_mul (X ^ (1 / 2 : ℝ)))).congr_deriv (by ring)

lemma EJ_ode {X : ℝ} {u : ℝ} (hu : 0 ≤ u) :
    (-airyMomX X (1 / 2 + 1) u 0 + X ^ (1 / 2 : ℝ) * (X * Real.exp (-(u * X)))) +
        X * (airyMomX X (1 / 2) u 0 - X ^ (1 / 2 : ℝ) * Real.exp (-(u * X))) =
      1 / 2 * airyMomX X (-(1 / 2)) u 1 + u / 2 * airyMomX X (-(1 / 2)) u 0 -
        u ^ 2 * airyMomX X (1 / 2) u 0 := by
  rw [← airyMomX_ode hu X]
  ring

private lemma airyMomX_zero_one (v : ℝ) :
    airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) 0 1 = 2 * π * airyAi (-v) * airyAi' (-v) := by
  rw [← integral_rpow_neg_half_airyAi' (-v)]
  unfold airyMomX
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [airyLaplaceWeight, zero_mul, neg_zero, Real.exp_zero, mul_one, airyD_one]
  congr 2
  ring

private lemma Mker_nonneg {v : ℝ} (hv : 0 < v) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Mker v u := by
  rw [Mker_eq hv]
  refine mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_)
  have : Real.exp (-(u * (2 ^ (2 / 3 : ℝ) * v))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  linarith only [this]

/-- The right side of the damping equation is bounded above by a quadratic in `u`. -/
theorem damping_rhs_upper : ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ v u : ℝ, 1 ≤ v → 0 < u → u ≤ 1 →
    1 / 2 * airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) u 1 +
        u / 2 * airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) u 0 -
        u ^ 2 * airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) u 0 ≤
      π * airyAi (-v) * airyAi' (-v) +
        (C1 * v ^ (-(1 / 2) : ℝ) + (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) / (2 * √π) * airyAi (-v) ^ 2) * u +
        (C2 / v) * u ^ 2 := by
  obtain ⟨CW, hCW⟩ := airyBC_bnd_W1
  obtain ⟨CD, hCD0, hCD⟩ := deltaI_sub_mker_bound
  obtain ⟨CJ, hCJ0, hCJ⟩ := j32_large_bound
  refine ⟨max CW 0 / 2, CD / (2 * √π) + CJ, by positivity,
    add_nonneg (div_nonneg hCD0.le (by positivity)) hCJ0.le, fun v u hv hu hu1 => ?_⟩
  have hv0 : 0 < v := by linarith only [hv]
  set X : ℝ := 2 ^ (2 / 3 : ℝ) * v with hX
  have hsp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  -- (i) the `K₁` term
  have hK1 := airyMomX_k1_sub hu.le X
  rw [airyMomX_zero_one] at hK1
  have hR := hCW u v hu hu1 hv
  have hR' : |∫ s in Ioi (0 : ℝ), stepW1 u s * airyAi (s - X)| ≤ max CW 0 * u * v ^ (-(1 / 2) : ℝ) :=
    hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le)
      (Real.rpow_nonneg hv0.le _))
  have hK1b : airyMomX X (-(1 / 2)) u 1 ≤
      2 * π * airyAi (-v) * airyAi' (-v) + max CW 0 * u * v ^ (-(1 / 2) : ℝ) := by
    have := (le_abs_self _).trans hR'
    linarith only [hK1, this]
  -- (ii) the `I` term
  have hI : airyMomX X (-(1 / 2)) u 0 ≤
      ((2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * airyAi (-v) ^ 2 + CD * u / v) / √π := by
    rw [le_div_iff₀ hsp, mul_comm]
    have h1 := hCD u v hu hu1 hv
    have h2 := (abs_le.mp h1).1
    have h3 := Mker_nonneg hv0 hu.le
    have h4 : Ihalf (-v) u = √π * airyMomX X (-(1 / 2)) u 0 := Ihalf_neg_eq v u
    have h5 : DeltaI v u = 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2 - Ihalf (-v) u := rfl
    have h6 : CD * u / v = CD * u / v := rfl
    linarith only [h2, h3, h4, h5]
  -- (iii) the `J` term
  have hJ : -(CJ / v) ≤ airyMomX X (1 / 2) u 0 := by
    have h := hCJ u v hu hu1 hv
    rw [J32_eq_airyMomX] at h
    have h1 := (abs_le.mp h).1
    have h2 : 0 ≤ X ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * u * v)) := by positivity
    linarith only [h1, h2]
  have t1 : 1 / 2 * airyMomX X (-(1 / 2)) u 1 ≤
      π * airyAi (-v) * airyAi' (-v) + max CW 0 / 2 * v ^ (-(1 / 2) : ℝ) * u := by
    nlinarith only [hK1b]
  have t2 : u / 2 * airyMomX X (-(1 / 2)) u 0 ≤
      u / 2 * (((2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * airyAi (-v) ^ 2 + CD * u / v) / √π) :=
    mul_le_mul_of_nonneg_left hI (by positivity)
  have t3 : -(u ^ 2 * airyMomX X (1 / 2) u 0) ≤ u ^ 2 * (CJ / v) := by
    have := mul_le_mul_of_nonneg_left hJ (sq_nonneg u)
    nlinarith only [this]
  have e : u / 2 * (((2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * airyAi (-v) ^ 2 + CD * u / v) / √π) =
      (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) / (2 * √π) * airyAi (-v) ^ 2 * u + CD / (2 * √π) / v * u ^ 2 := by
    field_simp
  have e2 : (CD / (2 * √π) + CJ) / v * u ^ 2 = CD / (2 * √π) / v * u ^ 2 + CJ / v * u ^ 2 := by ring
  rw [e2]
  nlinarith only [t1, t2, t3, e]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.damping_rhs_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms damping_rhs_upper

/-- The initial value `E_J(0)` through the Airy energy. -/
lemma EJ_zero_eq {v : ℝ} (hv : 0 < v) :
    airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) 0 0 -
        (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(0 * (2 ^ (2 / 3 : ℝ) * v))) =
      (2 / 2 ^ (2 / 3 : ℝ)) * (π * (airyAi' (-v) ^ 2 + v * airyAi (-v) ^ 2) - √v) := by
  have hk0 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have hmom : airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) 0 0 =
      (2 * π / 2 ^ (2 / 3 : ℝ)) * (airyAi' (-v) ^ 2 + v * airyAi (-v) ^ 2) := by
    have h := integral_rpow_half_airyAi (-v)
    unfold airyMomX
    have e : (∫ s in Ioi (0 : ℝ), airyLaplaceWeight (1 / 2) 0 s * airyD 0 (s - 2 ^ (2 / 3 : ℝ) * v)) =
        ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * airyAi (s + 2 ^ (2 / 3 : ℝ) * (-v)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
      simp only [airyLaplaceWeight, zero_mul, neg_zero, Real.exp_zero, mul_one, airyD_zero]
      congr 2
      ring
    rw [e, h]
    ring
  have hsq : (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) = (2 / 2 ^ (2 / 3 : ℝ)) * √v := by
    rw [Real.mul_rpow hk0.le hv.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_eq_rpow]
    have : (2 : ℝ) / 2 ^ (2 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) := by
      rw [eq_comm, eq_div_iff hk0.ne', ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [this]
    norm_num
  rw [hmom, hsq]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  field_simp

/-- `|E_J(0)| ≤ C₀ (v^{-3/4} |Ai(-v)| + v^{-5/2})` for `v ≥ 1`. -/
lemma EJ_zero_bound : ∃ C0 : ℝ, 0 < C0 ∧ ∀ v : ℝ, 1 ≤ v →
    |airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) 0 0 -
        (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(0 * (2 ^ (2 / 3 : ℝ) * v)))| ≤
      C0 * (v ^ (-(3 / 4) : ℝ) * |airyAi (-v)| + v ^ (-(5 / 2) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := airy_energy_asymptotic
  refine ⟨2 * C, by positivity, fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith only [hv]
  have hk : (1 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  rw [EJ_zero_eq hv0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / 2 ^ (2 / 3 : ℝ))]
  have h2 : 2 / (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hk]
  calc 2 / (2 : ℝ) ^ (2 / 3 : ℝ) * |π * (airyAi' (-v) ^ 2 + v * airyAi (-v) ^ 2) - √v|
      ≤ 2 * (C * (v ^ (-(3 / 4) : ℝ) * |airyAi (-v)| + v ^ (-(5 / 2) : ℝ))) :=
        mul_le_mul h2 (hC v hv) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.EJ_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EJ_zero_bound

/-- The Duhamel comparison for `ΔI - M`: an upper bound in terms of the `a_i`, `E_J(0)`. -/
theorem deltaI_sub_mker_duhamel {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hS : ∀ v u : ℝ, 1 ≤ v → 0 < u → u ≤ 1 →
      1 / 2 * airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) u 1 +
        u / 2 * airyMomX (2 ^ (2 / 3 : ℝ) * v) (-(1 / 2)) u 0 -
        u ^ 2 * airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) u 0 ≤
      π * airyAi (-v) * airyAi' (-v) +
        (C1 * v ^ (-(1 / 2) : ℝ) + (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) / (2 * √π) * airyAi (-v) ^ 2) * u +
        (C2 / v) * u ^ 2)
    {τ v : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hv : 1 ≤ v) :
    DeltaI v τ - Mker v τ ≤ √π * (
      |airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) 0 0 -
        (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(0 * (2 ^ (2 / 3 : ℝ) * v)))| * τ +
      π * |airyAi (-v)| * |airyAi' (-v)| * τ / (2 ^ (2 / 3 : ℝ) * v) +
      (C1 * v ^ (-(1 / 2) : ℝ) + (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) / (2 * √π) * airyAi (-v) ^ 2) *
        τ ^ 2 / 2 / (2 ^ (2 / 3 : ℝ) * v) + (C2 / v) * τ ^ 3 / 3 / (2 ^ (2 / 3 : ℝ) * v)) := by
  have hv0 : 0 < v := by linarith only [hv]
  set k : ℝ := 2 ^ (2 / 3 : ℝ) with hk
  have hk0 : 0 < k := by positivity
  set X : ℝ := k * v with hX
  have hX0 : 0 < X := by positivity
  have hsp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hcA : 0 ≤ k * π ^ (3 / 2 : ℝ) / (2 * √π) := by positivity
  have hduh := duhamel_upper (E := fun u => airyMomX X (1 / 2) u 0 - X ^ (1 / 2 : ℝ) * Real.exp (-(u * X)))
    (E' := fun u => -airyMomX X (1 / 2 + 1) u 0 + X ^ (1 / 2 : ℝ) * (X * Real.exp (-(u * X))))
    (S := fun u => 1 / 2 * airyMomX X (-(1 / 2)) u 1 + u / 2 * airyMomX X (-(1 / 2)) u 0 -
      u ^ 2 * airyMomX X (1 / 2) u 0) (G := fun u => DeltaI v u - Mker v u)
    (X := X) (a0 := π * airyAi (-v) * airyAi' (-v))
    (a1 := C1 * v ^ (-(1 / 2) : ℝ) + k * π ^ (3 / 2 : ℝ) / (2 * √π) * airyAi (-v) ^ 2)
    (a2 := C2 / v) (c := √π) (τ := τ) hX0 (by positivity) (by positivity) hsp.le hτ.le
    (fun u hu => hasDerivAt_EJ hu.1)
    (fun u hu => EJ_ode hu.1)
    (fun u hu => hS v u hv hu.1 (by linarith only [hu.2, hτ1]))
    (fun u hu => by
      have := hasDerivAt_G hv0 hu.1
      rw [J32_eq_airyMomX] at this
      exact this)
    (by
      simp only [DeltaI, Mker]
      rw [ihalf_zero]
      simp)
  refine hduh.trans (mul_le_mul_of_nonneg_left ?_ hsp.le)
  set Q : ℝ := (1 - Real.exp (-(τ * X))) / X with hQ
  have hQ0 : 0 ≤ Q := by
    have : Real.exp (-(τ * X)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact div_nonneg (by linarith only [this]) hX0.le
  have hQτ : Q ≤ τ := by
    have := Real.add_one_le_exp (-(τ * X))
    rw [hQ, div_le_iff₀ hX0]
    nlinarith only [this]
  have h1 : (airyMomX X (1 / 2) 0 0 - X ^ (1 / 2 : ℝ) * Real.exp (-(0 * X))) * Q ≤
      |airyMomX X (1 / 2) 0 0 - X ^ (1 / 2 : ℝ) * Real.exp (-(0 * X))| * τ := by
    calc _ ≤ |(airyMomX X (1 / 2) 0 0 - X ^ (1 / 2 : ℝ) * Real.exp (-(0 * X))) * Q| := le_abs_self _
      _ = |airyMomX X (1 / 2) 0 0 - X ^ (1 / 2 : ℝ) * Real.exp (-(0 * X))| * Q := by
          rw [abs_mul, abs_of_nonneg hQ0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hQτ (abs_nonneg _)
  have h2 : π * airyAi (-v) * airyAi' (-v) * ((τ - Q) / X) ≤
      π * |airyAi (-v)| * |airyAi' (-v)| * τ / X := by
    have hq : 0 ≤ (τ - Q) / X := div_nonneg (by linarith only [hQτ]) hX0.le
    have hq2 : (τ - Q) / X ≤ τ / X := div_le_div_of_nonneg_right (by linarith only [hQ0]) hX0.le
    calc π * airyAi (-v) * airyAi' (-v) * ((τ - Q) / X)
        ≤ |π * airyAi (-v) * airyAi' (-v) * ((τ - Q) / X)| := le_abs_self _
      _ = π * |airyAi (-v)| * |airyAi' (-v)| * ((τ - Q) / X) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hq]
      _ ≤ π * |airyAi (-v)| * |airyAi' (-v)| * (τ / X) :=
          mul_le_mul_of_nonneg_left hq2 (by positivity)
      _ = _ := by ring
  have h3 : ((C1 * v ^ (-(1 / 2) : ℝ) + k * π ^ (3 / 2 : ℝ) / (2 * √π) * airyAi (-v) ^ 2) * τ ^ 2 / 2 +
      C2 / v * τ ^ 3 / 3) / X =
      (C1 * v ^ (-(1 / 2) : ℝ) + k * π ^ (3 / 2 : ℝ) / (2 * √π) * airyAi (-v) ^ 2) * τ ^ 2 / 2 / X +
        C2 / v * τ ^ 3 / 3 / X := by ring
  simp only [hQ] at h1 h2 ⊢
  linarith only [h1, h2, h3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.deltaI_sub_mker_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deltaI_sub_mker_duhamel

private lemma rpow_aux_facts {v : ℝ} (hv : 1 ≤ v) :
    v ^ (-(3 / 4) : ℝ) * v ^ (-(3 / 4) : ℝ) = v ^ (-(3 / 2) : ℝ) ∧
    v ^ (-(1 / 2) : ℝ) * v⁻¹ = v ^ (-(3 / 2) : ℝ) ∧
    v ^ (1 / 4 : ℝ) * v⁻¹ = v ^ (-(3 / 4) : ℝ) ∧
    v⁻¹ * v⁻¹ ≤ v ^ (-(3 / 2) : ℝ) ∧
    |airyAi (-v)| ≤ 3 * v ^ (-(1 / 4) : ℝ) ∧ |airyAi' (-v)| ≤ 10 * v ^ (1 / 4 : ℝ) := by
  have hv0 : 0 < v := by linarith only [hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hv0]; norm_num
  · rw [← Real.rpow_neg_one, ← Real.rpow_add hv0]; norm_num
  · rw [← Real.rpow_neg_one, ← Real.rpow_add hv0]; norm_num
  · have h1 : v⁻¹ ≤ v ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
    have : v ^ (-(1 / 2) : ℝ) * v⁻¹ = v ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hv0]; norm_num
    rw [← this]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hv0.le)
  · have h := abs_airyAi_le_of_nonpos (x := -v) (by linarith only [hv0])
    rw [abs_neg, abs_of_pos hv0] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow_of_nonpos hv0 (by linarith only []) (by norm_num)
  · have h := abs_airyAi'_le_of_nonpos (x := -v) (by linarith only [hv0])
    rw [abs_neg, abs_of_pos hv0] at h
    refine h.trans ?_
    have h2 : (1 + v) ^ (1 / 4 : ℝ) ≤ 2 * v ^ (1 / 4 : ℝ) := by
      have h3 : (1 + v) ^ (1 / 4 : ℝ) ≤ (2 * v) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hv0]) (by linarith only [hv]) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hv0.le] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv0.le _))
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    nlinarith only [h2]

/-- **`cts:Ihalf-bnds`, third line**: the one-sided bound `ΔI - M ≤ ½ c_A Ai(-v)² + C(τ v^{-5/2} + τ² v^{-3/2})`
for `v ≥ 1`, `τ ∈ (0, 1)` (`c_A = 2^{2/3} π^{3/2}`).  Proved by the Duhamel argument of the TeX proof, with the
energy asymptotic `airy_energy_asymptotic` giving `E_J(0)`. -/
theorem deltaI_sub_mker_one_sided : ∃ C : ℝ, 0 < C ∧ ∀ τ v : ℝ, 0 < τ → τ < 1 → 1 ≤ v →
    DeltaI v τ - Mker v τ ≤ (1 / 2) * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2) +
      C * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C1, C2, hC1, hC2, hS⟩ := damping_rhs_upper
  obtain ⟨C0, hC0, hE0⟩ := EJ_zero_bound
  have hk1 : (1 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hk0 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have hsp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  set cA : ℝ := 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) with hcA
  have hcA0 : 0 < cA := by positivity
  set B : ℝ := √π * C0 + 10 * π * √π with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (√π * C0) (B ^ 2 / (2 * cA) + √π * C1 / 2 + 9 * cA / 4 + √π * C2 / 3) + 1,
    by positivity, fun τ v hτ hτ1 hv => ?_⟩
  have hv0 : 0 < v := by linarith only [hv]
  have hD := deltaI_sub_mker_duhamel hC1 hC2 hS hτ hτ1 hv
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rpow_aux_facts hv
  have f7 : v ^ (-(1 / 4) : ℝ) * v ^ (-(1 / 4) : ℝ) = v ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hv0]; norm_num
  have hinvv : 0 < v⁻¹ := inv_pos.mpr hv0
  have hvX : (2 ^ (2 / 3 : ℝ) * v)⁻¹ ≤ v⁻¹ :=
    inv_anti₀ hv0 (le_mul_of_one_le_left hv0.le hk1)
  have hinvX : 0 ≤ (2 ^ (2 / 3 : ℝ) * v)⁻¹ := by positivity
  set y : ℝ := |airyAi (-v)| with hy
  set p34 : ℝ := v ^ (-(3 / 4) : ℝ) with hp34
  set p32 : ℝ := v ^ (-(3 / 2) : ℝ) with hp32
  set p52 : ℝ := v ^ (-(5 / 2) : ℝ) with hp52
  set p12 : ℝ := v ^ (-(1 / 2) : ℝ) with hp12
  have hp34' : 0 ≤ p34 := Real.rpow_nonneg hv0.le _
  have hp32' : 0 ≤ p32 := Real.rpow_nonneg hv0.le _
  have hp52' : 0 ≤ p52 := Real.rpow_nonneg hv0.le _
  have hp12' : 0 ≤ p12 := Real.rpow_nonneg hv0.le _
  have hy0 : 0 ≤ y := abs_nonneg _
  have hτ2 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ.le hτ1.le (by norm_num)
  have hsq : airyAi (-v) ^ 2 = y ^ 2 := (sq_abs _).symm
  -- the four terms
  have b1 : |airyMomX (2 ^ (2 / 3 : ℝ) * v) (1 / 2) 0 0 -
        (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(0 * (2 ^ (2 / 3 : ℝ) * v)))| * τ ≤
      C0 * τ * (p34 * y + p52) := by
    have := mul_le_mul_of_nonneg_right (hE0 v hv) hτ.le
    linarith only [this]
  have b2 : π * y * |airyAi' (-v)| * τ / (2 ^ (2 / 3 : ℝ) * v) ≤ 10 * π * τ * (p34 * y) := by
    rw [div_eq_mul_inv]
    have h1 : π * y * |airyAi' (-v)| * τ ≤ π * y * (10 * v ^ (1 / 4 : ℝ)) * τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f6 (by positivity)) hτ.le
    calc π * y * |airyAi' (-v)| * τ * (2 ^ (2 / 3 : ℝ) * v)⁻¹
        ≤ π * y * (10 * v ^ (1 / 4 : ℝ)) * τ * v⁻¹ :=
          mul_le_mul h1 hvX hinvX (by positivity)
      _ = 10 * π * τ * (y * (v ^ (1 / 4 : ℝ) * v⁻¹)) := by ring
      _ = _ := by rw [f3]; ring
  have hy2 : y ^ 2 ≤ 9 * p12 := by
    have h := mul_le_mul f5 f5 hy0 (by positivity)
    nlinarith only [h, f7]
  have b3 : (C1 * p12 + cA / (2 * √π) * airyAi (-v) ^ 2) * τ ^ 2 / 2 / (2 ^ (2 / 3 : ℝ) * v) ≤
      (C1 / 2 + 9 * cA / (4 * √π)) * (τ ^ 2 * p32) := by
    rw [div_eq_mul_inv, hsq]
    have hnn : 0 ≤ (C1 * p12 + cA / (2 * √π) * y ^ 2) * τ ^ 2 / 2 := by positivity
    have h1 : (C1 * p12 + cA / (2 * √π) * y ^ 2) * τ ^ 2 / 2 * (2 ^ (2 / 3 : ℝ) * v)⁻¹ ≤
        (C1 * p12 + cA / (2 * √π) * y ^ 2) * τ ^ 2 / 2 * v⁻¹ := mul_le_mul_of_nonneg_left hvX hnn
    have h2 : cA / (2 * √π) * y ^ 2 ≤ cA / (2 * √π) * (9 * p12) :=
      mul_le_mul_of_nonneg_left hy2 (by positivity)
    have h3 : (C1 * p12 + cA / (2 * √π) * y ^ 2) * τ ^ 2 / 2 * v⁻¹ ≤
        (C1 * p12 + cA / (2 * √π) * (9 * p12)) * τ ^ 2 / 2 * v⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ hinvv.le
      have := mul_le_mul_of_nonneg_right (add_le_add_left h2 (C1 * p12)) (by positivity : (0 : ℝ) ≤ τ ^ 2 / 2)
      nlinarith only [this]
    refine h1.trans (h3.trans (le_of_eq ?_))
    have : p12 * v⁻¹ = p32 := f2
    calc (C1 * p12 + cA / (2 * √π) * (9 * p12)) * τ ^ 2 / 2 * v⁻¹
        = (C1 / 2 + 9 * cA / (4 * √π)) * (τ ^ 2 * (p12 * v⁻¹)) := by
          field_simp
          ring
      _ = _ := by rw [this]
  have b4 : C2 / v * τ ^ 3 / 3 / (2 ^ (2 / 3 : ℝ) * v) ≤ C2 / 3 * (τ ^ 2 * p32) := by
    rw [div_eq_mul_inv]
    have hnn : 0 ≤ C2 / v * τ ^ 3 / 3 := by positivity
    have h1 : C2 / v * τ ^ 3 / 3 * (2 ^ (2 / 3 : ℝ) * v)⁻¹ ≤ C2 / v * τ ^ 3 / 3 * v⁻¹ :=
      mul_le_mul_of_nonneg_left hvX hnn
    have h2 : C2 / v * τ ^ 3 / 3 * v⁻¹ = C2 / 3 * τ ^ 3 * (v⁻¹ * v⁻¹) := by
      field_simp
    have h3 : C2 / 3 * τ ^ 3 * (v⁻¹ * v⁻¹) ≤ C2 / 3 * τ ^ 2 * p32 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ C2 / 3)) f4
        (by positivity) (by positivity)
      linarith only [this]
    nlinarith only [h1, h2, h3]
  -- the Young inequality for the cross term
  have young : B * (τ * p34) * y ≤ cA / 2 * y ^ 2 + B ^ 2 / (2 * cA) * (τ * p34) ^ 2 := by
    have key : 0 ≤ (cA * y - B * (τ * p34)) ^ 2 / (2 * cA) := by positivity
    have e : (cA * y - B * (τ * p34)) ^ 2 / (2 * cA) =
        cA / 2 * y ^ 2 + B ^ 2 / (2 * cA) * (τ * p34) ^ 2 - B * (τ * p34) * y := by
      field_simp
      ring
    linarith only [key, e]
  have hsq34 : (τ * p34) ^ 2 = τ ^ 2 * p32 := by rw [← f1]; ring
  -- assemble
  have hG1 := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) hsp.le
  have e1 : √π * (C0 * τ * (p34 * y + p52) + 10 * π * τ * (p34 * y) +
      (C1 / 2 + 9 * cA / (4 * √π)) * (τ ^ 2 * p32) + C2 / 3 * (τ ^ 2 * p32)) =
      B * (τ * p34) * y + √π * C0 * (τ * p52) +
        (√π * C1 / 2 + 9 * cA / 4 + √π * C2 / 3) * (τ ^ 2 * p32) := by
    rw [hB]
    field_simp
    ring
  have hτp52 : 0 ≤ τ * p52 := by positivity
  have hτp32 : 0 ≤ τ ^ 2 * p32 := by positivity
  have hm1 : √π * C0 ≤ max (√π * C0) (B ^ 2 / (2 * cA) + √π * C1 / 2 + 9 * cA / 4 + √π * C2 / 3) :=
    le_max_left _ _
  have hm2 : B ^ 2 / (2 * cA) + √π * C1 / 2 + 9 * cA / 4 + √π * C2 / 3 ≤
      max (√π * C0) (B ^ 2 / (2 * cA) + √π * C1 / 2 + 9 * cA / 4 + √π * C2 / 3) :=
    le_max_right _ _
  have n1 := mul_le_mul_of_nonneg_right (show √π * C0 ≤ max (√π * C0)
    (B ^ 2 / (2 * cA) + √π * C1 / 2 + 9 * cA / 4 + √π * C2 / 3) + 1 by linarith only [hm1]) hτp52
  have n2 := mul_le_mul_of_nonneg_right (show B ^ 2 / (2 * cA) + √π * C1 / 2 + 9 * cA / 4 +
    √π * C2 / 3 ≤ max (√π * C0) (B ^ 2 / (2 * cA) + √π * C1 / 2 + 9 * cA / 4 + √π * C2 / 3) + 1 by
      linarith only [hm2]) hτp32
  rw [hsq34] at young
  rw [hsq] at hD hG1 ⊢
  have hD' := hD.trans hG1
  rw [e1] at hD'
  nlinarith only [hD', young, n1, n2, hcA]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.deltaI_sub_mker_one_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deltaI_sub_mker_one_sided

end FormalResearch.ModularBootstrap.FiveTerm
