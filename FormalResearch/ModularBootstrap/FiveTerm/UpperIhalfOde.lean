module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfSquareMoments
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfPrimitiveBounds
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAiryBCBounds

/-!
# The damping equation for `J_{3/2}`

With the weighted moments `m(p, j) = ∫₀^∞ s^p e^{-us} Ai^{(j)}(s - X) ds`, two integrations by parts against
`Ai'' = (s - X) Ai` (boundary terms vanish because `s^{p} = 0` at `s = 0`) give the exact damping equation
`(∂_u + X) E_J = ½ K₁ + (u/2) I - u² J`, `E_J = J - X^{1/2} e^{-uX}`, used in the Duhamel argument for the one-sided
bound on `ΔI - M`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special

/-- The weighted moment `∫₀^∞ s^p e^{-us} Ai^{(j)}(s - X) ds`. -/
noncomputable def airyMomX (X p u : ℝ) (j : ℕ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), airyLaplaceWeight p u s * airyD j (s - X)

lemma airyD_shift_abs_le (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X s : ℝ), |airyD j (s - X)| ≤ (K * Real.exp (1 / 2 * X)) * Real.exp (-((1 / 2 : ℝ) * s)) := by
  obtain ⟨K, hK, h⟩ := airyD_abs_le_exp_half j
  refine ⟨K, hK, fun X s => (h (s - X)).trans_eq ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma integrableOn_airyMomX {p u : ℝ} (hp : -1 < p) (hu : 0 ≤ u) (j : ℕ) (X : ℝ) :
    IntegrableOn (fun s => airyLaplaceWeight p u s * airyD j (s - X)) (Ioi 0) := by
  obtain ⟨K, hK, h⟩ := airyD_shift_abs_le j
  exact integrableOn_airyLaplaceWeight_mul (a := 1 / 2)
    ((continuous_airyD j).measurable.comp (measurable_id.sub_const X)) hp (by linarith only [hu])
    (fun s _ => h X s)

/-- Integration by parts for the weighted moments, `p > 0`, `u ≥ 0`. -/
theorem airyMomX_ibp {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (j : ℕ) (X : ℝ) :
    airyMomX X p u (j + 1) = -(p * airyMomX X (p - 1) u j - u * airyMomX X p u j) := by
  obtain ⟨K, hK, hKb⟩ := airyD_shift_abs_le j
  have hg : ∀ s, HasDerivAt (fun s : ℝ => airyD j (s - X)) (airyD (j + 1) (s - X)) s := fun s =>
    (hasDerivAt_airyD j (s - X)).comp_sub_const s X
  have hWcont : Continuous (airyLaplaceWeight p u) := by
    unfold airyLaplaceWeight
    exact (Real.continuous_rpow_const hp.le).mul (by fun_prop)
  have hW0 : airyLaplaceWeight p u 0 = 0 := by
    simp [airyLaplaceWeight, Real.zero_rpow hp.ne']
  have i1 : IntegrableOn (fun s => airyLaplaceWeight p u s * airyD (j + 1) (s - X)) (Ioi 0) :=
    integrableOn_airyMomX (by linarith only [hp]) hu (j + 1) X
  have ia := integrableOn_airyMomX (p := p - 1) (by linarith only [hp]) hu j X
  have ib := integrableOn_airyMomX (p := p) (by linarith only [hp]) hu j X
  have i2 : IntegrableOn (fun s => weightDeriv p u s * airyD j (s - X)) (Ioi 0) := by
    have := (ia.const_mul p).sub (ib.const_mul u)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [weightDeriv, Pi.sub_apply]
    ring
  have hlim : Tendsto (fun s => airyLaplaceWeight p u s * airyD j (s - X)) atTop (𝓝 0) := by
    have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2) (by norm_num)).const_mul
      (K * Real.exp (1 / 2 * X))
    rw [mul_zero] at hT
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg p u hs.le)]
    have hw : airyLaplaceWeight p u s ≤ s ^ p := (le_abs_self _).trans (weight_le hu hs)
    calc airyLaplaceWeight p u s * |airyD j (s - X)|
        ≤ s ^ p * ((K * Real.exp (1 / 2 * X)) * Real.exp (-((1 / 2 : ℝ) * s))) :=
          mul_le_mul hw (hKb X s) (abs_nonneg _) (Real.rpow_nonneg hs.le _)
      _ = K * Real.exp (1 / 2 * X) * (s ^ p * Real.exp (-(1 / 2) * s)) := by
          rw [neg_mul]; ring
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun s => airyLaplaceWeight p u s * airyD j (s - X))
    (f' := fun s => weightDeriv p u s * airyD j (s - X) + airyLaplaceWeight p u s * airyD (j + 1) (s - X))
    ((hWcont.mul (continuous_airyD j |>.comp (continuous_id.sub continuous_const))).continuousWithinAt)
    (fun s hs => (hasDerivAt_weight (p := p) (τ := u) hs).mul (hg s)) (i2.add i1) hlim
  rw [integral_add i2 i1, hW0, zero_mul, sub_zero] at hmain
  have hsplit : (∫ s in Ioi (0 : ℝ), weightDeriv p u s * airyD j (s - X)) =
      p * airyMomX X (p - 1) u j - u * airyMomX X p u j := by
    unfold airyMomX
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_sub (ia.const_mul p) (ib.const_mul u)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [weightDeriv]
    ring
  unfold airyMomX at hsplit ⊢
  rw [← hsplit]
  linarith only [hmain]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.airyMomX_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyMomX_ibp

/-- The damping derivative of the zeroth moment, for every `u ≥ 0` and `p > -1`. -/
theorem hasDerivAt_airyMomX {p u : ℝ} (hp : -1 < p) (hu : 0 ≤ u) (X : ℝ) :
    HasDerivAt (fun t => airyMomX X p t 0) (-airyMomX X (p + 1) u 0) u := by
  obtain ⟨K, hK, hKb⟩ := airyD_shift_abs_le 0
  exact hasDerivAt_integral_airyLaplaceWeight_mul (f := fun s => airyD 0 (s - X)) (p := p)
    (τ := u) (a := 1 / 2) (K := K * Real.exp (1 / 2 * X))
    ((continuous_airyD 0).measurable.comp (measurable_id.sub_const X)) hp
    (by linarith only [hu]) (by positivity) (fun s _ => hKb X s)

/-- **The damping equation**: `(∂_u + X) J = ½ K₁ + (u/2) I - u² J` in terms of weighted moments. -/
theorem airyMomX_ode {u : ℝ} (hu : 0 ≤ u) (X : ℝ) :
    -airyMomX X (1 / 2 + 1) u 0 + X * airyMomX X (1 / 2) u 0 =
      1 / 2 * airyMomX X (-(1 / 2)) u 1 + u / 2 * airyMomX X (-(1 / 2)) u 0 -
        u ^ 2 * airyMomX X (1 / 2) u 0 := by
  have i0 := integrableOn_airyMomX (p := 1 / 2) (by norm_num) hu 0 X
  have i32 := integrableOn_airyMomX (p := 1 / 2 + 1) (by norm_num) hu 0 X
  -- `m(1/2, 2) = m(3/2, 0) - X m(1/2, 0)`
  have h2 : airyMomX X (1 / 2) u 2 = airyMomX X (1 / 2 + 1) u 0 - X * airyMomX X (1 / 2) u 0 := by
    unfold airyMomX
    rw [← MeasureTheory.integral_const_mul, ← integral_sub i32 (i0.const_mul X)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs0 : 0 < s := hs
    simp only [airyD_two_eq, airyD_zero, airyLaplaceWeight]
    have : s ^ (1 / 2 + 1 : ℝ) = s ^ (1 / 2 : ℝ) * s := by
      rw [Real.rpow_add hs0, Real.rpow_one]
    rw [this]
    ring
  have b1 := airyMomX_ibp (p := 1 / 2) (u := u) (by norm_num) hu 1 X
  have b0 := airyMomX_ibp (p := 1 / 2) (u := u) (by norm_num) hu 0 X
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at b1 b0
  simp only [Nat.reduceAdd, zero_add] at b1 b0
  rw [b0] at b1
  linear_combination h2 - b1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.airyMomX_ode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyMomX_ode

/-! ### The first moment `K₁` against the undamped one -/

lemma hasDerivAt_stepW0' {τ s : ℝ} (hs : 0 < s) : HasDerivAt (stepW0 τ) (stepW1 τ s) s := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (-(1 / 2) * (s ^ (-(1 / 2) : ℝ) / s)) s := by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := -(1 / 2)) (Or.inl hs.ne')
    rwa [Real.rpow_sub_one hs.ne'] at h
  have h2 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(τ * x))) (-(Real.exp (-(τ * s)) * (-(τ * 1)))) s :=
    ((((hasDerivAt_id' s).const_mul τ).neg).exp).const_sub 1
  have h := h1.mul h2
  refine HasDerivAt.congr_deriv (f := stepW0 τ) h ?_
  unfold stepW1
  field_simp
  ring

/-- Integration by parts on `(0, ∞)` with a weight vanishing at `0`. -/
lemma ibp_Ioi {w w' g g' : ℝ → ℝ} (hw : ∀ s, 0 < s → HasDerivAt w (w' s) s)
    (hw0 : w 0 = 0) (hwc : ContinuousWithinAt w (Ici 0) 0) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hwg' : IntegrableOn (fun s => w s * g' s) (Ioi 0))
    (hw'g : IntegrableOn (fun s => w' s * g s) (Ioi 0))
    (hlim : Tendsto (fun s => w s * g s) atTop (𝓝 0)) :
    ∫ s in Ioi (0 : ℝ), w s * g' s = -∫ s in Ioi (0 : ℝ), w' s * g s := by
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun s => w s * g s) (f' := fun s => w' s * g s + w s * g' s)
    (hwc.mul (hg 0).continuousAt.continuousWithinAt)
    (fun s hs => (hw s hs).mul (hg s)) (hw'g.add hwg') hlim
  rw [integral_add hw'g hwg', hw0, zero_mul, sub_zero] at hmain
  linarith only [hmain]

lemma stepW0_measurable (τ : ℝ) : Measurable (stepW0 τ) := by
  unfold stepW0
  fun_prop

lemma stepW1_measurable (τ : ℝ) : Measurable (stepW1 τ) := by
  unfold stepW1
  fun_prop

lemma stepW0_tendsto_zero {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (stepW0 τ) (𝓝[Ici 0] 0) (𝓝 0) := by
  have hb : Tendsto (fun s : ℝ => τ * s ^ (1 / 2 : ℝ)) (𝓝[Ici 0] 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).const_mul τ).tendsto 0
    simp only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_eq_abs]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
  · subst h
    simp [stepW0]
  · exact stepW0_bound hτ h

theorem airyMomX_k1_sub {u : ℝ} (hu : 0 ≤ u) (X : ℝ) :
    airyMomX X (-(1 / 2)) u 1 - airyMomX X (-(1 / 2)) 0 1 =
      ∫ s in Ioi (0 : ℝ), stepW1 u s * airyAi (s - X) := by
  obtain ⟨K, hK, hKb⟩ := airyD_shift_abs_le 0
  have hg : ∀ s, HasDerivAt (fun s : ℝ => airyD 0 (s - X)) (airyD 1 (s - X)) s := fun s =>
    (hasDerivAt_airyD 0 (s - X)).comp_sub_const s X
  have iA := integrableOn_airyMomX (p := 1 / 2) (u := 0) (by norm_num) le_rfl 1 X
  have iB := integrableOn_airyMomX (p := -(1 / 2)) (u := 0) (by norm_num) le_rfl 0 X
  have hwg : IntegrableOn (fun s => stepW0 u s * airyD 1 (s - X)) (Ioi 0) := by
    refine (iA.norm.const_mul u).mono' ((stepW0_measurable u).mul
      ((continuous_airyD 1).measurable.comp (measurable_id.sub_const X))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := stepW0_bound hu hs0
    have h2 : ‖airyLaplaceWeight (1 / 2) 0 s * airyD 1 (s - X)‖ = s ^ (1 / 2 : ℝ) * |airyD 1 (s - X)| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs0.le)]
      simp [airyLaplaceWeight]
    rw [h2]
    calc |stepW0 u s| * |airyD 1 (s - X)| ≤ (u * s ^ (1 / 2 : ℝ)) * |airyD 1 (s - X)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := by ring
  have hw'g : IntegrableOn (fun s => stepW1 u s * airyD 0 (s - X)) (Ioi 0) := by
    refine (iB.norm.const_mul u).mono' ((stepW1_measurable u).mul
      ((continuous_airyD 0).measurable.comp (measurable_id.sub_const X))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := stepW1_bound hu hs0
    have h2 : ‖airyLaplaceWeight (-(1 / 2)) 0 s * airyD 0 (s - X)‖ =
        s ^ (-(1 / 2) : ℝ) * |airyD 0 (s - X)| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs0.le)]
      simp [airyLaplaceWeight]
    rw [h2]
    calc |stepW1 u s| * |airyD 0 (s - X)| ≤ (u * s ^ (-(1 / 2) : ℝ)) * |airyD 0 (s - X)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := by ring
  have hlim : Tendsto (fun s => stepW0 u s * airyD 0 (s - X)) atTop (𝓝 0) := by
    have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (1 / 2) (by norm_num)).const_mul
      (u * (K * Real.exp (1 / 2 * X)))
    rw [mul_zero] at hT
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    calc |stepW0 u s| * |airyD 0 (s - X)|
        ≤ (u * s ^ (1 / 2 : ℝ)) * ((K * Real.exp (1 / 2 * X)) * Real.exp (-((1 / 2 : ℝ) * s))) :=
          mul_le_mul (stepW0_bound hu hs) (hKb X s) (abs_nonneg _) (by positivity)
      _ = u * (K * Real.exp (1 / 2 * X)) * (s ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * s)) := by
          rw [neg_mul]; ring
  have hibp := ibp_Ioi (w := stepW0 u) (w' := stepW1 u) (g := fun s => airyD 0 (s - X))
    (g' := fun s => airyD 1 (s - X)) (fun s hs => hasDerivAt_stepW0' hs) (by simp [stepW0])
    (by rw [ContinuousWithinAt, show stepW0 u 0 = 0 by simp [stepW0]]; exact stepW0_tendsto_zero hu)
    hg hwg hw'g hlim
  have iU := integrableOn_airyMomX (p := -(1 / 2)) (by norm_num) hu 1 X
  have i0 := integrableOn_airyMomX (p := -(1 / 2)) (u := 0) (by norm_num) le_rfl 1 X
  have hdiff : airyMomX X (-(1 / 2)) u 1 - airyMomX X (-(1 / 2)) 0 1 =
      -∫ s in Ioi (0 : ℝ), stepW0 u s * airyD 1 (s - X) := by
    unfold airyMomX
    rw [← integral_sub iU i0, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    simp only [airyLaplaceWeight, stepW0, zero_mul, neg_zero, Real.exp_zero, mul_one]
    ring
  rw [hdiff, hibp, neg_neg]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  simp only [airyD_zero]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.airyMomX_k1_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyMomX_k1_sub

end FormalResearch.ModularBootstrap.FiveTerm
