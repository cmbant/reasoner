module

public import FormalResearch.ModularBootstrap.Spin.SpinD3V

/-!
# Strong `M_2`-continuity of Mehler means on `\overline{\mathcal A}_{\rm spin}` (`spinnotes:L0a`(2), Step I)

Proves Theorem A of the constructive proof of `spinnotes:L0a`(2):
for every `a ≥ 2` and every `Φ` with `SpinTestClass a Φ`,
`lim_{r ↑ 1} spinM2 a (fun p => spinMehlerOp r Φ p - Φ p) = 0`.

## Main results

- `spinMehlerOp_d4_inv`: `A_r` preserves `D_4`-invariance.
- `spinMehlerOp_measurable`: `A_r Φ` is measurable whenever `Φ` is measurable.
- `spinMehlerOp_abs_le_exp`: Gaussian envelope `|A_r Φ(p)| ≤ 2 C exp(-τ_r (p.1² + p.2²))`.
- `spinDV_inner_tail_uniform`: uniform `h`-independent bound on `∫_{K_{R/2}} Φ (A_r W_{out} - F_{r,out})`.
- `tendsto_spinM2_mehler_sub`: `Tendsto (fun r => spinM2 a (fun p => spinMehlerOp r Φ p - Φ p)) (𝓝[<] 1) (𝓝 0)`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal FourierTransform RealInnerProductSpace

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight

/-! ### Section 1: Symmetry, measurability, and Gaussian envelope of `spinMehlerOp` -/

/-- `spinMehlerOp r` preserves `D_4`-invariance for `r ∈ [0, 1)`. -/
lemma spinMehlerOp_d4_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {Φ : ℝ × ℝ → ℝ} (hΦ : IsD4Invariant Φ) :
    IsD4Invariant (spinMehlerOp r Φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold spinMehlerOp
    rw [Measure.volume_eq_prod]
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change spinMehlerKernel1D r (-x) (-q.1) * spinMehlerKernel1D r y q.2 * Φ (-q.1, q.2) =
      spinMehlerKernel1D r x q.1 * spinMehlerKernel1D r y q.2 * Φ q
    rw [spinMehlerKernel1D_neg hr0 hr1 x q.1, hΦ.1 q.1 q.2]
  · intro x y
    unfold spinMehlerOp
    rw [Measure.volume_eq_prod]
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change spinMehlerKernel1D r x q.1 * spinMehlerKernel1D r (-y) (-q.2) * Φ (q.1, -q.2) =
      spinMehlerKernel1D r x q.1 * spinMehlerKernel1D r y q.2 * Φ q
    rw [spinMehlerKernel1D_neg hr0 hr1 y q.2, hΦ.2.1 q.1 q.2]
  · intro x y
    unfold spinMehlerOp
    rw [Measure.volume_eq_prod]
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change spinMehlerKernel1D r y q.2 * spinMehlerKernel1D r x q.1 * Φ (q.2, q.1) =
      spinMehlerKernel1D r x q.1 * spinMehlerKernel1D r y q.2 * Φ q
    rw [hΦ.2.2 q.1 q.2]; ring

/-- `spinMehlerOp r Φ` is measurable whenever `Φ` is measurable. -/
lemma spinMehlerOp_measurable {r : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (spinMehlerOp r Φ) := by
  unfold spinMehlerOp
  have hK : Continuous (fun z : ℝ × ℝ => spinMehlerKernel1D r z.1 z.2) := by
    unfold spinMehlerKernel1D; fun_prop
  have h1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      spinMehlerKernel1D r z.1.1 z.2.1 * spinMehlerKernel1D r z.1.2 z.2.2 * Φ z.2) :=
    ((hK.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).mul
      (hK.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))).mul
      (hΦ.comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- Gaussian envelope for `spinMehlerOp r Φ` when `|Φ| ≤ C`. -/
lemma spinMehlerOp_abs_le_exp {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (_hC : 0 ≤ C)
    {Φ : ℝ × ℝ → ℝ} (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_bd : ∀ q, |Φ q| ≤ C)
    (p : ℝ × ℝ) :
    |spinMehlerOp r Φ p| ≤ (2 / (1 + r)) * C * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) := by
  unfold spinMehlerOp
  have h1 := integral_spinMehlerKernel1D_cosh hr0 hr1 (b := 0) le_rfl p.1
  have h2 := integral_spinMehlerKernel1D_cosh hr0 hr1 (b := 0) le_rfl p.2
  simp only [Real.sqrt_zero, mul_zero, zero_mul, Real.cosh_zero, mul_one, add_zero] at h1 h2
  have hK_int : Integrable (fun q : ℝ × ℝ =>
      spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by
    rw [Measure.volume_eq_prod]
    exact h1.1.mul_prod h2.1
  have hint : Integrable (fun q : ℝ × ℝ =>
      spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * Φ q) := by
    refine (hK_int.const_mul C).mono' ?_ (Eventually.of_forall fun q => ?_)
    · have hK : Continuous (fun q : ℝ × ℝ =>
          spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by
        unfold spinMehlerKernel1D; fun_prop
      exact hK.aestronglyMeasurable.mul hΦ_meas
    · rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1)
            (spinMehlerKernel1D_nonneg hr1 p.2 q.2))]
      calc spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * |Φ q|
          ≤ spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * C :=
            mul_le_mul_of_nonneg_left (hΦ_bd q)
              (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1) (spinMehlerKernel1D_nonneg hr1 p.2 q.2))
        _ = C * (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by ring
  calc |∫ q : ℝ × ℝ, spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * Φ q|
      ≤ ∫ q : ℝ × ℝ, |spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * Φ q| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q : ℝ × ℝ, C * (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by
        refine integral_mono hint.abs (hK_int.const_mul C) fun q => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1)
          (spinMehlerKernel1D_nonneg hr1 p.2 q.2))]
        calc spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * |Φ q|
            ≤ spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * C :=
              mul_le_mul_of_nonneg_left (hΦ_bd q)
                (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1) (spinMehlerKernel1D_nonneg hr1 p.2 q.2))
          _ = C * (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by ring
    _ = C * ((∫ u : ℝ, spinMehlerKernel1D r p.1 u) * (∫ v : ℝ, spinMehlerKernel1D r p.2 v)) := by
        rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
    _ = C * ((Real.sqrt (2 / (1 + r)) * Real.exp (-mTau r * p.1 ^ 2)) *
          (Real.sqrt (2 / (1 + r)) * Real.exp (-mTau r * p.2 ^ 2))) := by
        rw [h1.2, h2.2]
    _ = (2 / (1 + r)) * C * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) := by
        have hsq : Real.sqrt (2 / (1 + r)) * Real.sqrt (2 / (1 + r)) = 2 / (1 + r) :=
          Real.mul_self_sqrt (by positivity)
        have hexp : Real.exp (-mTau r * p.1 ^ 2) * Real.exp (-mTau r * p.2 ^ 2) =
            Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc C * ((Real.sqrt (2 / (1 + r)) * Real.exp (-mTau r * p.1 ^ 2)) *
              (Real.sqrt (2 / (1 + r)) * Real.exp (-mTau r * p.2 ^ 2)))
            = (Real.sqrt (2 / (1 + r)) * Real.sqrt (2 / (1 + r))) * C *
              (Real.exp (-mTau r * p.1 ^ 2) * Real.exp (-mTau r * p.2 ^ 2)) := by ring
          _ = (2 / (1 + r)) * C * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) := by rw [hsq, hexp]

/-- Gaussian-with-linear-exponential integrability `x ↦ exp(-τ x² + c |x|)` for `τ > 0`. -/
lemma spinIntegrable_exp_neg_quad_linear {τ c : ℝ} (hτ : 0 < τ) :
    Integrable (fun x : ℝ => Real.exp (-τ * x ^ 2 + c * |x|)) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-τ * x ^ 2 + c * x)) := by
    have hcomp : ∀ x : ℝ, Real.exp (-τ * x ^ 2 + c * x) =
        Real.exp (c ^ 2 / (4 * τ)) * Real.exp (-τ * (x - c / (2 * τ)) ^ 2) := by
      intro x; rw [← Real.exp_add]; congr 1; field_simp [hτ.ne']; ring
    simp_rw [hcomp]
    exact ((integrable_exp_neg_mul_sq hτ).comp_sub_right _).const_mul _
  have h2 : Integrable (fun x : ℝ => Real.exp (-τ * x ^ 2 - c * x)) := by
    have hcomp : ∀ x : ℝ, Real.exp (-τ * x ^ 2 - c * x) =
        Real.exp (c ^ 2 / (4 * τ)) * Real.exp (-τ * (x + c / (2 * τ)) ^ 2) := by
      intro x; rw [← Real.exp_add]; congr 1; field_simp [hτ.ne']; ring
    simp_rw [hcomp]
    exact ((integrable_exp_neg_mul_sq hτ).comp_add_right _).const_mul _
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_abs))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-τ * x ^ 2 - c * x)]
    · rw [abs_of_nonpos hx]
      have : -τ * x ^ 2 + c * -x = -τ * x ^ 2 - c * x := by ring
      rw [this]; linarith [Real.exp_pos (-τ * x ^ 2 + c * x)]

/-- `|A_r Φ| V_1 ⊗ V_1` is integrable for every `Φ ∈ SpinTestClass a` and `r ∈ [0, 1)`. -/
lemma spinMehlerOp_M2_integrable {a r : ℝ} (ha : 2 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    Integrable (fun p : ℝ × ℝ => |spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := spinTestClass_L1_le_M2 ha
  obtain ⟨hΦ_inf, _⟩ := hC₀ hΦ
  have h1D : Integrable (fun x : ℝ => Real.exp (-mTau r * x ^ 2 + 2 * π * Real.sqrt a * |x|)) :=
    spinIntegrable_exp_neg_quad_linear (mTau_pos hr0 hr1)
  have hdom : Integrable (fun p : ℝ × ℝ =>
      ((2 / (1 + r)) * (C₀ * spinM2 a Φ)) *
        (Real.exp (-mTau r * p.1 ^ 2 + 2 * π * Real.sqrt a * |p.1|) *
         Real.exp (-mTau r * p.2 ^ 2 + 2 * π * Real.sqrt a * |p.2|))) := by
    rw [Measure.volume_eq_prod]
    exact (h1D.mul_prod h1D).const_mul _
  refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
  · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
    exact (((continuous_abs.measurable.comp (spinMehlerOp_measurable hΦ.cont.measurable)).mul
      (hV.measurable.comp measurable_fst)).mul (hV.measurable.comp measurable_snd)).aestronglyMeasurable
  · have hnn : 0 ≤ |spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2 :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1)) (spinV1_nonneg ha p.2)
    rw [Real.norm_of_nonneg hnn]
    have hbd := spinMehlerOp_abs_le_exp hr0 hr1 (mul_nonneg hC₀_pos.le (spinM2_nonneg ha Φ))
      hΦ.cont.aestronglyMeasurable hΦ_inf p
    have hv1 := spinV1_le_exp ha p.1
    have hv2 := spinV1_le_exp ha p.2
    have hv1_nn := spinV1_nonneg ha p.1
    have hv2_nn := spinV1_nonneg ha p.2
    have hC_nn : 0 ≤ (2 / (1 + r)) * (C₀ * spinM2 a Φ) * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hC₀_pos.le (spinM2_nonneg ha Φ))) (Real.exp_pos _).le
    calc |spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2
        ≤ ((2 / (1 + r)) * (C₀ * spinM2 a Φ) * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2))) *
            Real.exp (2 * π * Real.sqrt a * |p.1|) * Real.exp (2 * π * Real.sqrt a * |p.2|) := by
          gcongr
      _ = ((2 / (1 + r)) * (C₀ * spinM2 a Φ)) *
            (Real.exp (-mTau r * p.1 ^ 2 + 2 * π * Real.sqrt a * |p.1|) *
             Real.exp (-mTau r * p.2 ^ 2 + 2 * π * Real.sqrt a * |p.2|)) := by
          rw [mul_assoc ((2 / (1 + r)) * (C₀ * spinM2 a Φ)),
              mul_assoc ((2 / (1 + r)) * (C₀ * spinM2 a Φ)),
              ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring

/-! ### Section 2: Uniform `h`-independent inner-box tail bound -/

/-- Uniform inner-box bound (independent of `h` with `|h| ≤ 1`):
for `R ≥ 2`, `K = [-R, R]²`, `K2 = [-R/2, R/2]²`, there is `η : ℝ → ℝ` with `η r → 0` as `r ↑ 1`
such that for all `r ∈ [1/2, 1)` and all measurable `h` with `|h| ≤ 1`,
`|∫_{K2} Φ (A_r W_{out} - F_{r,out})| ≤ η r`. -/
lemma spinDV_inner_tail_uniform {a R : ℝ} (ha : 2 ≤ a) (hR : 2 ≤ R)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    let K2 : Set (ℝ × ℝ) := Icc (-(R / 2)) (R / 2) ×ˢ Icc (-(R / 2)) (R / 2)
    ∃ η : ℝ → ℝ, Tendsto η (𝓝[<] 1) (𝓝 0) ∧
      ∀ r ∈ Ico (1 / 2 : ℝ) 1, ∀ {h : ℝ × ℝ → ℝ}, Measurable h → (∀ p, |h p| ≤ 1) →
        |∫ p in K2, Φ p * (spinMehlerOp r (vW a (Kᶜ.indicator h)) p -
          vFr a r (Kᶜ.indicator h) p)| ≤ η r := by
  intro K K2
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hK2_meas : MeasurableSet K2 := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := spinTestClass_L1_le_M2 ha
  obtain ⟨hΦ_inf, _⟩ := hC₀ hΦ
  obtain ⟨CU, hCU_pos, hCU⟩ := spinUr_bounds ha
  -- Gaussian kernel bound `K_r(x, u) ≤ √(2/(1-r)) exp(-π/(1-r) (x - u)²)` for `r ∈ [1/2, 1)`
  have hK1_half : ∀ {r : ℝ}, (1 / 2 : ℝ) ≤ r → r < 1 → ∀ x u : ℝ,
      spinMehlerKernel1D r x u ≤
        Real.sqrt (2 / (1 - r)) * Real.exp (-π / (1 - r) * (x - u) ^ 2) := by
    intro r hr12 hr1 x u
    rw [spinMehlerKernel1D_eq_symm_form (by linarith) hr1 x u]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hsq_r : (1 : ℝ) ≤ 2 * Real.sqrt r := by
      have : (1 : ℝ) ≤ 4 * r := by linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (4 * r) := Real.sqrt_le_sqrt this
        _ = 2 * Real.sqrt r := by
            rw [show (4 : ℝ) * r = 2 ^ 2 * r by ring, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
    have hquad : 2 * Real.sqrt r * (x - u) ^ 2 ≤ (1 + r) * (x ^ 2 + u ^ 2) - 4 * Real.sqrt r * x * u := by
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by linarith)
      have : (1 + r) * (x ^ 2 + u ^ 2) - 4 * Real.sqrt r * x * u - 2 * Real.sqrt r * (x - u) ^ 2 =
          (1 - Real.sqrt r) ^ 2 * (x ^ 2 + u ^ 2) := by
        linear_combination (x ^ 2 + u ^ 2) * hsq.symm
      have hnn : 0 ≤ (1 - Real.sqrt r) ^ 2 * (x ^ 2 + u ^ 2) := by positivity
      linarith
    have hge : (x - u) ^ 2 ≤ (1 + r) * (x ^ 2 + u ^ 2) - 4 * Real.sqrt r * x * u := by
      have : (x - u) ^ 2 ≤ 2 * Real.sqrt r * (x - u) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hsq_r
      linarith
    have hdiv : -π * ((1 + r) * (x ^ 2 + u ^ 2) - 4 * Real.sqrt r * x * u) / (1 - r) ≤
        -π * (x - u) ^ 2 / (1 - r) := by
      refine div_le_div_of_nonneg_right ?_ h1r.le
      nlinarith [Real.pi_pos]
    exact hdiv.trans_eq (by ring)
  set I_tail : ℝ := ∫ s : ℝ, Real.exp (-π * s ^ 2 + 2 * π * Real.sqrt a * |s|)
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun _ => (Real.exp_pos _).le
  set C_U_box : ℝ := CU * Real.exp (2 * π * Real.sqrt a * (R / 2))
  have htail_1D : ∀ r ∈ Ico (1 / 2 : ℝ) 1, ∀ x : ℝ, |x| ≤ R / 2 →
      (∫ u in {u : ℝ | R < |u|}, spinMehlerKernel1D r x u * spinV1 a u) ≤
        Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
          Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by
    intro r ⟨hr12, hr1⟩ x hx
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_le : 1 - r ≤ 1 / 2 := by linarith
    have hint_dom : Integrable (fun u : ℝ =>
        (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
          Real.exp (2 * π * Real.sqrt a * (R / 2))) *
          Real.exp (-π * (x - u) ^ 2 + 2 * π * Real.sqrt a * |x - u|)) := by
      have h1 : Integrable (fun s : ℝ => Real.exp (-π * s ^ 2 + 2 * π * Real.sqrt a * |s|)) :=
        spinIntegrable_exp_neg_quad_linear Real.pi_pos
      exact (h1.comp_sub_left x).const_mul _
    have hle1 : ∫ u in {u : ℝ | R < |u|}, spinMehlerKernel1D r x u * spinV1 a u ≤
        ∫ u in {u : ℝ | R < |u|},
          (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
            Real.exp (2 * π * Real.sqrt a * (R / 2))) *
            Real.exp (-π * (x - u) ^ 2 + 2 * π * Real.sqrt a * |x - u|) := by
      refine setIntegral_mono_on (spinUr_integrable ha (by linarith) hr1 x).integrableOn
        hint_dom.integrableOn
        (measurableSet_lt measurable_const continuous_abs.measurable) fun u hu => ?_
      have hxu : 1 ≤ |x - u| := by
        have h1 : |u| - |x| ≤ |u - x| := abs_sub_abs_le_abs_sub u x
        rw [abs_sub_comm] at h1
        have hu' : R < |u| := hu
        linarith
      have hxusq : 1 ≤ (x - u) ^ 2 := by rw [← sq_abs (x - u)]; nlinarith [abs_nonneg (x - u)]
      have hhalf : -π / (1 - r) * (x - u) ^ 2 ≤ -π / (2 * (1 - r)) - π * (x - u) ^ 2 := by
        have hpos : 0 < π / (2 * (1 - r)) := by positivity
        have h1 : π / (2 * (1 - r)) ≤ π / (2 * (1 - r)) * (x - u) ^ 2 :=
          le_mul_of_one_le_right hpos.le hxusq
        have h2 : π * (x - u) ^ 2 ≤ π / (2 * (1 - r)) * (x - u) ^ 2 := by
          have : π ≤ π / (2 * (1 - r)) := by rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        have hsplit : -π / (1 - r) * (x - u) ^ 2 =
            -(π / (2 * (1 - r)) * (x - u) ^ 2) - (π / (2 * (1 - r)) * (x - u) ^ 2) := by
          field_simp [h1r.ne']; ring
        have hneg : -π / (2 * (1 - r)) = -(π / (2 * (1 - r))) := by ring
        linarith
      have hu_tri : |u| ≤ R / 2 + |x - u| := by
        have h1 : |u| - |x| ≤ |u - x| := abs_sub_abs_le_abs_sub u x
        rw [abs_sub_comm] at h1; linarith
      calc spinMehlerKernel1D r x u * spinV1 a u
          ≤ (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (1 - r) * (x - u) ^ 2)) *
              Real.exp (2 * π * Real.sqrt a * |u|) :=
            mul_le_mul (hK1_half hr12 hr1 x u) (spinV1_le_exp ha u) (spinV1_nonneg ha u) (by positivity)
        _ = Real.sqrt (2 / (1 - r)) *
              Real.exp (-π / (1 - r) * (x - u) ^ 2 + 2 * π * Real.sqrt a * |u|) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ Real.sqrt (2 / (1 - r)) *
              Real.exp (-π / (2 * (1 - r)) - π * (x - u) ^ 2 +
                2 * π * Real.sqrt a * (R / 2 + |x - u|)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
            have := mul_le_mul_of_nonneg_left hu_tri (by positivity : 0 ≤ 2 * π * Real.sqrt a)
            linarith
        _ = (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
              Real.exp (2 * π * Real.sqrt a * (R / 2))) *
              Real.exp (-π * (x - u) ^ 2 + 2 * π * Real.sqrt a * |x - u|) := by
            rw [mul_assoc (Real.sqrt _), mul_assoc (Real.sqrt _), ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
    have hle2 := setIntegral_le_integral (s := {u : ℝ | R < |u|}) hint_dom
      (Eventually.of_forall fun _ => by positivity)
    have heq : (∫ u : ℝ, (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
            Real.exp (2 * π * Real.sqrt a * (R / 2))) *
            Real.exp (-π * (x - u) ^ 2 + 2 * π * Real.sqrt a * |x - u|)) =
        Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
          Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by
      rw [integral_const_mul, integral_sub_left_eq_self
        (f := fun s => Real.exp (-π * s ^ 2 + 2 * π * Real.sqrt a * |s|)) volume x]
    exact (hle1.trans hle2).trans_eq heq
  have hUr_K2 : ∀ r ∈ Ico (1 / 2 : ℝ) 1, ∀ x : ℝ, |x| ≤ R / 2 → spinUr a r x ≤ C_U_box := by
    intro r hr x hx
    have h1 := (hCU r hr).2.2 x
    have he1 : Real.exp (-mTau r * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mTau_pos (by linarith [hr.1]) hr.2, sq_nonneg x])
    have he2 : Real.exp (2 * π * Real.sqrt a * |x|) ≤ Real.exp (2 * π * Real.sqrt a * (R / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by positivity))
    calc spinUr a r x
        ≤ CU * Real.exp (-mTau r * x ^ 2 + 2 * π * Real.sqrt a * |x|) := h1
      _ = CU * (Real.exp (-mTau r * x ^ 2) * Real.exp (2 * π * Real.sqrt a * |x|)) := by
          rw [Real.exp_add]
      _ ≤ CU * (1 * Real.exp (2 * π * Real.sqrt a * (R / 2))) := by gcongr
      _ = C_U_box := by dsimp [C_U_box]; ring
  let η : ℝ → ℝ := fun r =>
    (C₀ * spinM2 a Φ * R ^ 2) *
      (2 * C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
          Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail +
       2 * C_U_box * spinCr a r)
  have hη_tend : Tendsto η (𝓝[<] 1) (𝓝 0) := by
    have hdecay : Tendsto (fun r : ℝ => Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))))
        (𝓝[<] 1) (𝓝 0) := by
      have ht : Tendsto (fun r : ℝ => (1 - r)⁻¹) (𝓝[<] 1) atTop := by
        refine Tendsto.inv_tendsto_nhdsGT_zero ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub tendsto_id
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_pos.mpr hr
      have h0 : Tendsto (fun t : ℝ => Real.sqrt (2 * t) * Real.exp (-(π / 2) * t)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have h2 := h1.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < π / 2))
          have h3 := h2.const_mul (4 / π)
          simpa [mul_zero] using h3 :
            Tendsto (fun t : ℝ => (4 / π) * (((π / 2) * t) ^ 1 * Real.exp (-((π / 2) * t)))) atTop (𝓝 0))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : Real.sqrt (2 * t) ≤ 2 * t := by
          rw [Real.sqrt_le_iff]; refine ⟨by linarith, by nlinarith⟩
        have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(π / 2) * t)).le
        refine hmul.trans_eq ?_
        field_simp [Real.pi_pos.ne']; ring
      refine (h0.comp ht).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨_, hr1⟩
      dsimp [Function.comp]
      have h1 : 2 * (1 - r)⁻¹ = 2 / (1 - r) := by rw [div_eq_mul_inv]
      have h2 : -(π / 2) * (1 - r)⁻¹ = -π / (2 * (1 - r)) := by
        have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr hr1.ne'
        field_simp [h1r]
      rw [h1, h2]
    have h1 := (hdecay.const_mul (2 * C_U_box)).mul_const
      (Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail)
    have h2 := (spinCr_tendsto_zero a).const_mul (2 * C_U_box)
    have h3 := (h1.add h2).const_mul (C₀ * spinM2 a Φ * R ^ 2)
    have hfin : (fun r => (C₀ * spinM2 a Φ * R ^ 2) *
        (2 * C_U_box * (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r)))) *
          (Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail) +
         2 * C_U_box * spinCr a r)) = η := by
      ext r; dsimp [η]; ring
    rw [hfin] at h3
    simpa using h3
  refine ⟨η, hη_tend, fun r hr {h} hh hbd => ?_⟩
  have ⟨hr12, hr1⟩ := hr
  have hr0 : 0 ≤ r := by linarith
  set h_out : ℝ × ℝ → ℝ := Kᶜ.indicator h
  have hh_out : Measurable h_out := hh.indicator hK_meas.compl
  have hbd_out : ∀ p, |h_out p| ≤ 1 := fun p => by
    dsimp [h_out]
    by_cases hp : p ∈ Kᶜ
    · rw [Set.indicator_of_mem hp]; exact hbd p
    · rw [Set.indicator_of_notMem hp, abs_zero]; norm_num
  -- Pointwise bound on `K2`
  have hpt_K2 : ∀ p ∈ K2,
      |Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)| ≤
        (C₀ * spinM2 a Φ) *
          (2 * C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
              Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail +
           2 * C_U_box * spinCr a r) := by
    intro p hp
    have hp1 : |p.1| ≤ R / 2 := abs_le.mpr hp.1
    have hp2 : |p.2| ≤ R / 2 := abs_le.mpr hp.2
    have hAW_out : |spinMehlerOp r (vW a h_out) p| ≤
        2 * C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
          Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by
      unfold spinMehlerOp
      rw [Measure.volume_eq_prod]
      let S1 : Set (ℝ × ℝ) := {q : ℝ × ℝ | R < |q.1|}
      let S2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | R < |q.2|}
      have hS1_m : MeasurableSet S1 :=
        measurableSet_lt measurable_const (continuous_abs.comp continuous_fst).measurable
      have hS2_m : MeasurableSet S2 :=
        measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable
      have hdom_all : Integrable (fun q : ℝ × ℝ =>
          (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
            (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2)) (volume.prod volume) :=
        (spinUr_integrable ha hr0 hr1 p.1).mul_prod (spinUr_integrable ha hr0 hr1 p.2)
      have hint_Wout : Integrable (fun q : ℝ × ℝ =>
          spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * vW a h_out q)
          (volume.prod volume) := by
        refine hdom_all.mono' ?_ (Eventually.of_forall fun q => ?_)
        · have hK1 : Continuous (fun u : ℝ => spinMehlerKernel1D r p.1 u) := by
            unfold spinMehlerKernel1D; fun_prop
          have hK2 : Continuous (fun v : ℝ => spinMehlerKernel1D r p.2 v) := by
            unfold spinMehlerKernel1D; fun_prop
          have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
          exact (((hK1.measurable.comp measurable_fst).mul (hK2.measurable.comp measurable_snd)).mul
            ((hh_out.mul (hV.measurable.comp measurable_fst)).mul
              (hV.measurable.comp measurable_snd))).aestronglyMeasurable
        · unfold vW
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1),
              abs_of_nonneg (spinMehlerKernel1D_nonneg hr1 p.2 q.2),
              abs_of_nonneg (spinV1_nonneg ha q.1), abs_of_nonneg (spinV1_nonneg ha q.2)]
          have hnn : 0 ≤ (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
              (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2) :=
            mul_nonneg (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1) (spinV1_nonneg ha q.1))
              (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.2 q.2) (spinV1_nonneg ha q.2))
          have := mul_le_mul_of_nonneg_right (hbd_out q) hnn; linarith
      have hpt_ind : ∀ q : ℝ × ℝ,
          |spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * vW a h_out q| ≤
          S1.indicator (fun q => (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
            (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2)) q +
          S2.indicator (fun q => (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
            (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2)) q := by
        intro q
        have hnn_f : ∀ z : ℝ × ℝ, 0 ≤ (spinMehlerKernel1D r p.1 z.1 * spinV1 a z.1) *
            (spinMehlerKernel1D r p.2 z.2 * spinV1 a z.2) := fun z =>
          mul_nonneg (mul_nonneg (spinMehlerKernel1D_nonneg hr1 _ _) (spinV1_nonneg ha _))
            (mul_nonneg (spinMehlerKernel1D_nonneg hr1 _ _) (spinV1_nonneg ha _))
        by_cases hqK : q ∈ K
        · have h0 : h_out q = 0 := Set.indicator_of_notMem (not_not.mpr hqK) h
          unfold vW; rw [h0, zero_mul, zero_mul, mul_zero, abs_zero]
          exact add_nonneg (Set.indicator_nonneg (fun z _ => hnn_f z) q)
            (Set.indicator_nonneg (fun z _ => hnn_f z) q)
        · have hq_or : q ∈ S1 ∨ q ∈ S2 := by
            by_contra hneither
            push Not at hneither
            exact hqK ⟨abs_le.mp (not_lt.mp hneither.1), abs_le.mp (not_lt.mp hneither.2)⟩
          have hbound_q : |spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * vW a h_out q| ≤
              (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
                (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2) := by
            unfold vW
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1),
                abs_of_nonneg (spinMehlerKernel1D_nonneg hr1 p.2 q.2),
                abs_of_nonneg (spinV1_nonneg ha q.1), abs_of_nonneg (spinV1_nonneg ha q.2)]
            have := mul_le_mul_of_nonneg_right (hbd_out q) (hnn_f q); linarith
          rcases hq_or with hq1 | hq2
          · rw [Set.indicator_of_mem hq1]
            linarith [Set.indicator_nonneg (s := S2) (fun z _ => hnn_f z) q]
          · rw [Set.indicator_of_mem hq2]
            linarith [Set.indicator_nonneg (s := S1) (fun z _ => hnn_f z) q]
      have hI1 : ∫ q : ℝ × ℝ, S1.indicator (fun q =>
            (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
            (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2)) q ∂(volume.prod volume) ≤
          C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
            Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by
        have hfac : S1.indicator (fun q : ℝ × ℝ =>
            (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
            (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2)) =
            fun q => ({u : ℝ | R < |u|}.indicator (fun u => spinMehlerKernel1D r p.1 u * spinV1 a u) q.1) *
              (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2) := by
          ext q; by_cases hq : R < |q.1| <;> simp [S1, hq]
        rw [hfac, integral_prod_mul
            (fun u => {u : ℝ | R < |u|}.indicator (fun u => spinMehlerKernel1D r p.1 u * spinV1 a u) u)
            (fun v => spinMehlerKernel1D r p.2 v * spinV1 a v),
            integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
        have h1 := htail_1D r hr p.1 hp1
        have h2 := hUr_K2 r hr p.2 hp2
        change (∫ u in {u : ℝ | R < |u|}, spinMehlerKernel1D r p.1 u * spinV1 a u) * spinUr a r p.2 ≤ _
        calc (∫ u in {u : ℝ | R < |u|}, spinMehlerKernel1D r p.1 u * spinV1 a u) * spinUr a r p.2
            ≤ (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
                Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail) * C_U_box :=
              mul_le_mul h1 h2 (spinUr_nonneg ha hr1 p.2) (by positivity)
          _ = C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
                Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by ring
      have hI2 : ∫ q : ℝ × ℝ, S2.indicator (fun q =>
            (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
            (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2)) q ∂(volume.prod volume) ≤
          C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
            Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by
        have hfac : S2.indicator (fun q : ℝ × ℝ =>
            (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
            (spinMehlerKernel1D r p.2 q.2 * spinV1 a q.2)) =
            fun q => (spinMehlerKernel1D r p.1 q.1 * spinV1 a q.1) *
              ({v : ℝ | R < |v|}.indicator (fun v => spinMehlerKernel1D r p.2 v * spinV1 a v) q.2) := by
          ext q; by_cases hq : R < |q.2| <;> simp [S2, hq]
        rw [hfac, integral_prod_mul
            (fun u => spinMehlerKernel1D r p.1 u * spinV1 a u)
            (fun v => {v : ℝ | R < |v|}.indicator (fun v => spinMehlerKernel1D r p.2 v * spinV1 a v) v),
            integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
        have h1 := hUr_K2 r hr p.1 hp1
        have h2 := htail_1D r hr p.2 hp2
        change spinUr a r p.1 * (∫ v in {v : ℝ | R < |v|}, spinMehlerKernel1D r p.2 v * spinV1 a v) ≤ _
        have hnn : 0 ≤ ∫ v in {v : ℝ | R < |v|}, spinMehlerKernel1D r p.2 v * spinV1 a v :=
          setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
            fun v _ => mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.2 v) (spinV1_nonneg ha v)
        calc spinUr a r p.1 * (∫ v in {v : ℝ | R < |v|}, spinMehlerKernel1D r p.2 v * spinV1 a v)
            ≤ C_U_box * (Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
                Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail) :=
              mul_le_mul h1 h2 hnn (by positivity)
          _ = C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
                Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by ring
      calc |∫ q : ℝ × ℝ, spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
              vW a h_out q ∂(volume.prod volume)|
          ≤ ∫ q : ℝ × ℝ, |spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
              vW a h_out q| ∂(volume.prod volume) := abs_integral_le_integral_abs
        _ ≤ ∫ q : ℝ × ℝ, (S1.indicator _ q + S2.indicator _ q) ∂(volume.prod volume) :=
            integral_mono hint_Wout.abs ((hdom_all.indicator hS1_m).add (hdom_all.indicator hS2_m)) hpt_ind
        _ = (∫ q : ℝ × ℝ, S1.indicator _ q ∂(volume.prod volume)) +
            (∫ q : ℝ × ℝ, S2.indicator _ q ∂(volume.prod volume)) :=
            integral_add (hdom_all.indicator hS1_m) (hdom_all.indicator hS2_m)
        _ ≤ 2 * C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
              Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail := by linarith
    have hFr_out : |vFr a r h_out p| ≤ 2 * C_U_box * spinCr a r := by
      have hL : ∀ x y : ℝ, |y| ≤ R / 2 → |vFrL a r h_out (x, y)| ≤ C_U_box * spinCr a r := by
        intro x y hy
        unfold vFrL
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (-π * x ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
        have hc1 : |Real.cos (2 * π * 8 * x * y)| ≤ 1 := Real.abs_cos_le_one _
        have ha1 : |vAlpha a r h_out y| ≤ 1 * spinCr a r * spinUr a r y :=
          vAlpha_abs_le ha hr0 hr1 zero_le_one hh_out hbd_out y
        have hu1 := hUr_K2 r hr y hy
        have hcr_nn := (spinCr_pos hr0 hr1 (a := a)).le
        calc Real.exp (-π * x ^ 2) * |Real.cos (2 * π * 8 * x * y)| * |vAlpha a r h_out y|
            ≤ 1 * 1 * (1 * spinCr a r * C_U_box) := by
              have ha2 : |vAlpha a r h_out y| ≤ 1 * spinCr a r * C_U_box :=
                ha1.trans (mul_le_mul_of_nonneg_left hu1 (by positivity))
              have hprod : Real.exp (-π * x ^ 2) * |Real.cos (2 * π * 8 * x * y)| ≤ 1 * 1 :=
                mul_le_mul he1 hc1 (abs_nonneg _) zero_le_one
              exact mul_le_mul hprod ha2 (abs_nonneg _) (by norm_num)
          _ = C_U_box * spinCr a r := by ring
      unfold vFr
      calc |vFrL a r h_out p + vFrL a r h_out p.swap|
          ≤ |vFrL a r h_out p| + |vFrL a r h_out p.swap| := abs_add_le _ _
        _ ≤ C_U_box * spinCr a r + C_U_box * spinCr a r :=
            add_le_add (hL p.1 p.2 hp2) (hL p.2 p.1 hp1)
        _ = 2 * C_U_box * spinCr a r := by ring
    rw [abs_mul]
    have hdiff : |spinMehlerOp r (vW a h_out) p - vFr a r h_out p| ≤
        2 * C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
            Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail +
        2 * C_U_box * spinCr a r := by
      calc |spinMehlerOp r (vW a h_out) p - vFr a r h_out p|
          ≤ |spinMehlerOp r (vW a h_out) p| + |vFr a r h_out p| := abs_sub _ _
        _ ≤ _ := add_le_add hAW_out hFr_out
    exact mul_le_mul (hΦ_inf p) hdiff (abs_nonneg _) (mul_nonneg hC₀_pos.le (spinM2_nonneg ha Φ))
  -- Integrate the uniform bound over `K2` (measure `R²`)
  have hK2_vol : volume.real K2 = R ^ 2 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  set B_r : ℝ := (C₀ * spinM2 a Φ) *
      (2 * C_U_box * Real.sqrt (2 / (1 - r)) * Real.exp (-π / (2 * (1 - r))) *
          Real.exp (2 * π * Real.sqrt a * (R / 2)) * I_tail +
       2 * C_U_box * spinCr a r)
  have hB_nn : 0 ≤ B_r := by
    have := spinCr_pos hr0 hr1 (a := a)
    have := spinM2_nonneg ha Φ
    dsimp [B_r]; positivity
  calc |∫ p in K2, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)|
      ≤ ∫ p in K2, |Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in K2, B_r := by
        have hint_lhs : IntegrableOn
            (fun p => |Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)|) K2 volume := by
          have hint_const : IntegrableOn (fun _ : ℝ × ℝ => B_r) K2 volume :=
            integrableOn_const (hs := by
              rw [Measure.volume_eq_prod, Measure.prod_prod]
              exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne)
          refine hint_const.mono' ?_ (ae_restrict_of_forall_mem hK2_meas fun p hp => ?_)
          · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
            have hW_m : Measurable (vW a h_out) :=
              (hh_out.mul (hV.measurable.comp measurable_fst)).mul (hV.measurable.comp measurable_snd)
            have hF_m : Measurable (vFr a r h_out) := by
              have hFL : Measurable (vFrL a r h_out) := by
                unfold vFrL
                exact (((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))).measurable).mul
                  ((Real.continuous_cos.comp ((continuous_const.mul continuous_fst).mul continuous_snd)).measurable)).mul
                  ((vAlpha_meas hh_out).comp measurable_snd)
              exact hFL.add (hFL.comp measurable_swap)
            exact (continuous_abs.measurable.comp
              (hΦ.cont.measurable.mul ((spinMehlerOp_measurable hW_m).sub hF_m))).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact hpt_K2 p hp
        refine setIntegral_mono_on hint_lhs (integrableOn_const (hs := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne)) hK2_meas hpt_K2
    _ = volume.real K2 * B_r := by rw [setIntegral_const, smul_eq_mul]
    _ = η r := by rw [hK2_vol]; dsimp [η, B_r]; ring

/-! ### Section 3: Box convergence and Theorem A (`tendsto_spinM2_mehler_sub`) -/

/-- On a compact box `K_R = [-R, R]²`, `∫_{K_R} |A_r Φ - Φ| V_1 ⊗ V_1 → 0` as `r ↑ 1`. -/
lemma tendsto_spinM2_mehler_sub_box {a R : ℝ} (ha : 2 ≤ a) (hR : 0 ≤ R)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    Tendsto (fun r => ∫ p in K, |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2)
      (𝓝[<] 1) (𝓝 0) := by
  intro K
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := spinTestClass_L1_le_M2 ha
  obtain ⟨hΦ_inf, _⟩ := hC₀ hΦ
  -- Pointwise convergence `A_r Φ(p) → Φ(p)` via `tendsto_mehlerMean_of_continuous_weight`
  have hpt_tend : ∀ p : ℝ × ℝ, Tendsto (fun r => spinMehlerOp r Φ p) (𝓝[<] 1) (𝓝 (Φ p)) := by
    intro p
    let fE : RadialSpace 1 → ℝ := fun x => Φ (vE2ToProd x)
    have hfE_cont : Continuous fE := hΦ.cont.comp (by
      show Continuous vE2ToProd
      exact ((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).prodMk
        ((continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous) :
        Continuous vE2ToProd)
    have hfE_bd : ∀ y : RadialSpace 1, |fE y| ≤ (C₀ * spinM2 a Φ) * euclideanWeight 0 0 y := by
      intro y; unfold euclideanWeight; simp [fE]; exact hΦ_inf (vE2ToProd y)
    have ht := tendsto_mehlerMean_of_continuous_weight hfE_cont (b := 0) (d := 0)
      (mul_nonneg hC₀_pos.le (spinM2_nonneg ha Φ)) hfE_bd (vE2ToProd.symm p)
    have hval : fE (vE2ToProd.symm p) = Φ p := by simp [fE]
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    unfold mehlerMean spinMehlerOp
    rw [← vVolume_preserving_e2ToProd.integral_comp' (g := fun q : ℝ × ℝ =>
      spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * Φ q)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [fE]
    have hK := spinMehlerKernel1D_prod_eq_mehlerKernel hr0.le hr1 p (vE2ToProd y)
    have heq_p : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2] = vE2ToProd.symm p := by
      ext i; fin_cases i <;> rfl
    have heq_y : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(vE2ToProd y).1, (vE2ToProd y).2] = y := by
      ext i; fin_cases i <;> rfl
    rw [heq_p, heq_y] at hK
    rw [hK]
  set B_box : ℝ := 3 * C₀ * spinM2 a Φ * Real.cosh (2 * π * Real.sqrt a * R) ^ 2
  have hdom : IntegrableOn (fun _ : ℝ × ℝ => B_box) K volume :=
    integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne)
  have hzero : (∫ _p in K, (0 : ℝ)) = 0 := integral_zero _ _
  rw [← hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B_box) ?_ ?_ hdom ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r _
    have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
    exact (((continuous_abs.measurable.comp
      ((spinMehlerOp_measurable hΦ.cont.measurable).sub hΦ.cont.measurable)).mul
      (hV.measurable.comp measurable_fst)).mul (hV.measurable.comp measurable_snd)).aestronglyMeasurable
  · filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r ⟨hr12, hr1⟩
    filter_upwards [ae_restrict_mem hK_meas] with p hp
    have hnn : 0 ≤ |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2 :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1)) (spinV1_nonneg ha p.2)
    rw [Real.norm_of_nonneg hnn]
    have hAr_bd : |spinMehlerOp r Φ p| ≤ 2 * (C₀ * spinM2 a Φ) := by
      have h1 := spinMehlerOp_abs_le_exp (by linarith) hr1
        (mul_nonneg hC₀_pos.le (spinM2_nonneg ha Φ)) hΦ.cont.aestronglyMeasurable hΦ_inf p
      have h2 : 2 / (1 + r) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h3 : Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mTau_pos (by linarith) hr1, sq_nonneg p.1, sq_nonneg p.2])
      have hC_nn : 0 ≤ C₀ * spinM2 a Φ := mul_nonneg hC₀_pos.le (spinM2_nonneg ha Φ)
      calc |spinMehlerOp r Φ p|
          ≤ (2 / (1 + r)) * (C₀ * spinM2 a Φ) * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) := h1
        _ ≤ 2 * (C₀ * spinM2 a Φ) * 1 := by gcongr
        _ = 2 * (C₀ * spinM2 a Φ) := by ring
    have hdiff : |spinMehlerOp r Φ p - Φ p| ≤ 3 * (C₀ * spinM2 a Φ) := by
      calc |spinMehlerOp r Φ p - Φ p|
          ≤ |spinMehlerOp r Φ p| + |Φ p| := abs_sub _ _
        _ ≤ 2 * (C₀ * spinM2 a Φ) + C₀ * spinM2 a Φ := add_le_add hAr_bd (hΦ_inf p)
        _ = 3 * (C₀ * spinM2 a Φ) := by ring
    have hV_le : ∀ x : ℝ, |x| ≤ R → spinV1 a x ≤ Real.cosh (2 * π * Real.sqrt a * R) := by
      intro x hx
      have h1 : spinV1 a x ≤ Real.cosh (2 * π * Real.sqrt a * x) := by
        unfold spinV1; linarith [Real.one_le_cosh (2 * π * Real.sqrt (a - 2) * x)]
      have h2 : Real.cosh (2 * π * Real.sqrt a * x) ≤ Real.cosh (2 * π * Real.sqrt a * R) := by
        rw [Real.cosh_le_cosh]
        simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * Real.sqrt a), abs_of_nonneg hR]
        exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact h1.trans h2
    have hv1 := hV_le p.1 (abs_le.mpr hp.1)
    have hv2 := hV_le p.2 (abs_le.mpr hp.2)
    have hv1_nn := spinV1_nonneg ha p.1
    have hv2_nn := spinV1_nonneg ha p.2
    have hC_nn : 0 ≤ 3 * (C₀ * spinM2 a Φ) := mul_nonneg (by norm_num) (mul_nonneg hC₀_pos.le (spinM2_nonneg ha Φ))
    have hch_nn : 0 ≤ Real.cosh (2 * π * Real.sqrt a * R) := (Real.cosh_pos _).le
    calc |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2
        ≤ (3 * (C₀ * spinM2 a Φ)) * Real.cosh (2 * π * Real.sqrt a * R) *
            Real.cosh (2 * π * Real.sqrt a * R) := by gcongr
      _ = B_box := by dsimp [B_box]; ring
  · filter_upwards with p
    have h1 : Tendsto (fun r => |spinMehlerOp r Φ p - Φ p|) (𝓝[<] 1) (𝓝 |Φ p - Φ p|) :=
      ((hpt_tend p).sub tendsto_const_nhds).abs
    simpa [sub_self, abs_zero] using (h1.mul_const (spinV1 a p.1)).mul_const (spinV1 a p.2)

/-- Tail integral of any nonnegative integrable function on `ℝ × ℝ` vanishes outside `[-R, R]²` as `R → ∞`. -/
private lemma tendsto_tail_box_zero {f : ℝ × ℝ → ℝ} (hf : Integrable f) (hnn : ∀ p, 0 ≤ f p) :
    Tendsto (fun R : ℝ => ∫ p in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ, f p) atTop (𝓝 0) := by
  have hrewrite : ∀ R : ℝ,
      ∫ p in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ, f p =
        ∫ p : ℝ × ℝ, ((Icc (-R) R ×ˢ Icc (-R) R)ᶜ).indicator f p := fun R =>
    (integral_indicator (measurableSet_Icc.prod measurableSet_Icc).compl).symm
  simp_rw [hrewrite]
  have hzero : (∫ _p : ℝ × ℝ, (0 : ℝ)) = 0 := integral_zero _ _
  rw [← hzero]
  refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf ?_
  · exact Eventually.of_forall fun R =>
      hf.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc).compl
  · exact Eventually.of_forall fun R => Eventually.of_forall fun p => by
      by_cases hp : p ∈ (Icc (-R) R ×ˢ Icc (-R) R)ᶜ
      · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (hnn p)]
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hnn p
  · refine Eventually.of_forall fun p => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max |p.1| |p.2|)] with R hR
    have hp : p ∈ Icc (-R) R ×ˢ Icc (-R) R :=
      ⟨abs_le.mp ((le_max_left _ _).trans hR), abs_le.mp ((le_max_right _ _).trans hR)⟩
    rw [Set.indicator_of_notMem (not_not.mpr hp)]

/-- **Theorem A (Strong `M_2`-continuity of Mehler means, `spinnotes:L0a`(2) Step I):**
for every `a ≥ 2` and `Φ ∈ SpinTestClass a`, `M_2[A_r Φ - Φ] → 0` as `r ↑ 1`. -/
theorem tendsto_spinM2_mehler_sub {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    Tendsto (fun r => spinM2 a (fun p => spinMehlerOp r Φ p - Φ p)) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨CD, hCD_pos, hCD⟩ := v_Dr_dom ha
  obtain ⟨CF, hCF_pos, hCF⟩ := vFr_fourier_pairing_bound ha
  obtain ⟨_, _, hΘ_int⟩ := spinTestClass_Theta_integrable ha
  have hΘ : Integrable (fun p : ℝ × ℝ => |Φ p| * spinTheta a p) := (hΘ_int hΦ).1
  -- Choose `R ≥ 2` so that both `∫_{K_Rᶜ} |Φ| V_1 ⊗ V_1 < ε/5` and `CD * ∫_{K_{R/2}ᶜ} |Φ| Θ < ε/5`
  have ht1 : Tendsto (fun R : ℝ => ∫ p in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ,
      |Φ p| * spinV1 a p.1 * spinV1 a p.2) atTop (𝓝 0) :=
    tendsto_tail_box_zero hΦ.int_M2 fun p =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1)) (spinV1_nonneg ha p.2)
  have ht2 : Tendsto (fun R : ℝ => CD * ∫ p in (Icc (-(R / 2)) (R / 2) ×ˢ Icc (-(R / 2)) (R / 2))ᶜ,
      |Φ p| * spinTheta a p) atTop (𝓝 0) := by
    have hsub := (tendsto_tail_box_zero hΘ fun p =>
      mul_nonneg (abs_nonneg _) (spinTheta_nonneg ha p)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa [mul_zero] using hsub.const_mul CD
  have hR_ev : ∀ᶠ R : ℝ in atTop,
      2 ≤ R ∧
      (∫ p in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ, |Φ p| * spinV1 a p.1 * spinV1 a p.2) < ε / 5 ∧
      CD * (∫ p in (Icc (-(R / 2)) (R / 2) ×ˢ Icc (-(R / 2)) (R / 2))ᶜ, |Φ p| * spinTheta a p) < ε / 5 := by
    have h1 := eventually_ge_atTop (2 : ℝ)
    have h2 := ht1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 5))
    have h3 := ht2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 5))
    filter_upwards [h1, h2, h3] with R hR1 hR2 hR3
    exact ⟨hR1, hR2, hR3⟩
  obtain ⟨R, hR2, hΦ_tail, hΘ_tail⟩ := hR_ev.exists
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  set K2 : Set (ℝ × ℝ) := Icc (-(R / 2)) (R / 2) ×ˢ Icc (-(R / 2)) (R / 2)
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hK2_meas : MeasurableSet K2 := measurableSet_Icc.prod measurableSet_Icc
  -- Uniform inner-box tail bound `η(r) → 0`
  obtain ⟨η, hη_tend, hη_bd⟩ := spinDV_inner_tail_uniform ha hR2 hΦ
  -- Box convergence on `K`
  have hbox_tend := tendsto_spinM2_mehler_sub_box ha (by linarith : 0 ≤ R) hΦ
  -- Fourier-space term `CF * spinCr a r * spinM2 a Φ → 0`
  have hfour_tend : Tendsto (fun r => CF * 1 * spinCr a r * spinM2 a Φ) (𝓝[<] 1) (𝓝 0) := by
    have := ((spinCr_tendsto_zero a).const_mul (CF * 1)).mul_const (spinM2 a Φ)
    simpa [mul_zero] using this
  -- Combine all four `r ↑ 1` conditions
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    hη_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 5)),
    hfour_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 5)),
    hbox_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 5))] with r hr hη_lt hfour_lt hbox_lt
  have ⟨hr12, hr1⟩ := hr
  have hr0 : 0 ≤ r := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (spinM2_nonneg ha _)]
  -- Tail sign weight `h_out = Kᶜ.indicator (sgn (A_r Φ))`
  let sgn_r : ℝ × ℝ → ℝ := fun p => if 0 ≤ spinMehlerOp r Φ p then 1 else -1
  let h_out : ℝ × ℝ → ℝ := Kᶜ.indicator sgn_r
  have hsgn_meas : Measurable sgn_r :=
    Measurable.ite (measurableSet_le measurable_const (spinMehlerOp_measurable hΦ.cont.measurable))
      measurable_const measurable_const
  have hh_out_meas : Measurable h_out := hsgn_meas.indicator hK_meas.compl
  have hh_out_bd : ∀ p, |h_out p| ≤ 1 := fun p => by
    dsimp [h_out, sgn_r]
    by_cases hp : p ∈ Kᶜ
    · rw [Set.indicator_of_mem hp]; split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem hp, abs_zero]; norm_num
  have hh_out_d4 : IsD4Invariant h_out := by
    have hAr_d4 := spinMehlerOp_d4_inv hr0 hr1 hΦ.d4_inv
    have hK_d4 : ∀ x y : ℝ,
        (((-x, y) ∈ Kᶜ ↔ (x, y) ∈ Kᶜ) ∧
         ((x, -y) ∈ Kᶜ ↔ (x, y) ∈ Kᶜ) ∧
         ((y, x) ∈ Kᶜ ↔ (x, y) ∈ Kᶜ)) := fun x y => by
      have h1 : (-x, y) ∈ K ↔ (x, y) ∈ K := by
        simp only [K, mem_prod, mem_Icc]; constructor <;> rintro ⟨⟨a1, a2⟩, b⟩ <;> exact ⟨⟨by linarith, by linarith⟩, b⟩
      have h2 : (x, -y) ∈ K ↔ (x, y) ∈ K := by
        simp only [K, mem_prod, mem_Icc]; constructor <;> rintro ⟨a, ⟨b1, b2⟩⟩ <;> exact ⟨a, ⟨by linarith, by linarith⟩⟩
      have h3 : (y, x) ∈ K ↔ (x, y) ∈ K := by
        simp only [K, mem_prod, mem_Icc]; tauto
      exact ⟨not_congr h1, not_congr h2, not_congr h3⟩
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · by_cases hp : (x, y) ∈ Kᶜ
      · dsimp only [h_out]
        rw [Set.indicator_of_mem ((hK_d4 x y).1.mpr hp), Set.indicator_of_mem hp]
        dsimp only [sgn_r]; rw [hAr_d4.1 x y]
      · dsimp only [h_out]
        rw [Set.indicator_of_notMem (mt (hK_d4 x y).1.mp hp), Set.indicator_of_notMem hp]
    · by_cases hp : (x, y) ∈ Kᶜ
      · dsimp only [h_out]
        rw [Set.indicator_of_mem ((hK_d4 x y).2.1.mpr hp), Set.indicator_of_mem hp]
        dsimp only [sgn_r]; rw [hAr_d4.2.1 x y]
      · dsimp only [h_out]
        rw [Set.indicator_of_notMem (mt (hK_d4 x y).2.1.mp hp), Set.indicator_of_notMem hp]
    · by_cases hp : (x, y) ∈ Kᶜ
      · dsimp only [h_out]
        rw [Set.indicator_of_mem ((hK_d4 x y).2.2.mpr hp), Set.indicator_of_mem hp]
        dsimp only [sgn_r]; rw [hAr_d4.2.2 x y]
      · dsimp only [h_out]
        rw [Set.indicator_of_notMem (mt (hK_d4 x y).2.2.mp hp), Set.indicator_of_notMem hp]
  -- Apply `v_mehler_decomp` to `h_out`
  have hAr_tail_eq :
      (∫ p in Kᶜ, |spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2) =
        ∫ p : ℝ × ℝ, spinMehlerOp r Φ p * vW a h_out p := by
    rw [← integral_indicator hK_meas.compl]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Kᶜ
    · rw [Set.indicator_of_mem hp]
      unfold vW; dsimp [h_out, sgn_r]; rw [Set.indicator_of_mem hp]
      split_ifs with h0
      · rw [abs_of_nonneg h0]; ring
      · rw [abs_of_neg (not_le.mp h0)]; ring
    · rw [Set.indicator_of_notMem hp]
      unfold vW; dsimp [h_out]; rw [Set.indicator_of_notMem hp]; ring
  have hdecomp := v_mehler_decomp ha hr zero_le_one hh_out_meas hh_out_d4 hh_out_bd hΦ
  -- Bound the `D_r` integral by splitting `ℝ² = K2 ∪ K2ᶜ`
  have hDr_int : Integrable (fun p : ℝ × ℝ =>
      Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)) := by
    refine (hΘ.const_mul (CD * 1)).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      have hW_m : Measurable (vW a h_out) :=
        (hh_out_meas.mul (hV.measurable.comp measurable_fst)).mul (hV.measurable.comp measurable_snd)
      have hF_m : Measurable (vFr a r h_out) := by
        have hFL : Measurable (vFrL a r h_out) := by
          unfold vFrL
          exact (((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))).measurable).mul
            ((Real.continuous_cos.comp ((continuous_const.mul continuous_fst).mul continuous_snd)).measurable)).mul
            ((vAlpha_meas hh_out_meas).comp measurable_snd)
        exact hFL.add (hFL.comp measurable_swap)
      exact (hΦ.cont.measurable.mul ((spinMehlerOp_measurable hW_m).sub hF_m)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hbd := hCD r hr zero_le_one hh_out_meas hh_out_d4 hh_out_bd p
      calc |Φ p| * |spinMehlerOp r (vW a h_out) p - vFr a r h_out p|
          ≤ |Φ p| * (CD * 1 * spinTheta a p) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = CD * 1 * (|Φ p| * spinTheta a p) := by ring
  have hDr_split :
      (∫ p : ℝ × ℝ, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)) =
        (∫ p in K2, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)) +
        (∫ p in K2ᶜ, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)) :=
    (integral_add_compl hK2_meas hDr_int).symm
  have hDr_K2 : |∫ p in K2, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)| ≤ η r :=
    hη_bd r hr hsgn_meas (fun p => by dsimp [sgn_r]; split_ifs <;> norm_num)
  have hDr_K2c : |∫ p in K2ᶜ, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)| ≤
      CD * ∫ p in K2ᶜ, |Φ p| * spinTheta a p := by
    calc |∫ p in K2ᶜ, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)|
        ≤ ∫ p in K2ᶜ, |Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p in K2ᶜ, CD * (|Φ p| * spinTheta a p) := by
          refine setIntegral_mono_on hDr_int.abs.integrableOn (hΘ.const_mul CD).integrableOn
            hK2_meas.compl fun p _ => ?_
          rw [abs_mul]
          have hbd := hCD r hr zero_le_one hh_out_meas hh_out_d4 hh_out_bd p
          calc |Φ p| * |spinMehlerOp r (vW a h_out) p - vFr a r h_out p|
              ≤ |Φ p| * (CD * 1 * spinTheta a p) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
            _ = CD * (|Φ p| * spinTheta a p) := by ring
      _ = CD * ∫ p in K2ᶜ, |Φ p| * spinTheta a p := integral_const_mul _ _
  have hFour_bd : |∫ p : ℝ × ℝ, Φ p * (𝓕 (spinToEuc (vFr a r h_out)) (vE2ToProd.symm p)).re| ≤
      CF * 1 * spinCr a r * spinM2 a Φ :=
    hCF r hr zero_le_one hh_out_meas hh_out_bd hΦ
  have hAr_tail_lt : (∫ p in Kᶜ, |spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2) < 3 * (ε / 5) := by
    rw [hAr_tail_eq, hdecomp, hDr_split]
    have h1 := le_abs_self (∫ p in K2, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p))
    have h2 := le_abs_self (∫ p in K2ᶜ, Φ p * (spinMehlerOp r (vW a h_out) p - vFr a r h_out p))
    have h3 := neg_le_abs (∫ p : ℝ × ℝ, Φ p * (𝓕 (spinToEuc (vFr a r h_out)) (vE2ToProd.symm p)).re)
    linarith
  -- Combine `K` and `Kᶜ` for `spinM2 a (A_r Φ - Φ)`
  have hAr_int := spinMehlerOp_M2_integrable ha hr0 hr1 hΦ
  have hdiff_int : Integrable (fun p : ℝ × ℝ =>
      |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
    refine (hAr_int.add hΦ.int_M2).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      exact (((continuous_abs.measurable.comp
        ((spinMehlerOp_measurable hΦ.cont.measurable).sub hΦ.cont.measurable)).mul
        (hV.measurable.comp measurable_fst)).mul (hV.measurable.comp measurable_snd)).aestronglyMeasurable
    · have hnn : 0 ≤ |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2 :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1)) (spinV1_nonneg ha p.2)
      rw [Real.norm_of_nonneg hnn]
      dsimp only [Pi.add_apply]
      have htri := abs_sub (spinMehlerOp r Φ p) (Φ p)
      have hv1 := spinV1_nonneg ha p.1
      have hv2 := spinV1_nonneg ha p.2
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri hv1) hv2
      linarith
  have hM2_split : spinM2 a (fun p => spinMehlerOp r Φ p - Φ p) =
      (∫ p in K, |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2) +
      (∫ p in Kᶜ, |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2) :=
    (integral_add_compl hK_meas hdiff_int).symm
  have hKc_tri : (∫ p in Kᶜ, |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2) ≤
      (∫ p in Kᶜ, |spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2) +
      (∫ p in Kᶜ, |Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
    calc (∫ p in Kᶜ, |spinMehlerOp r Φ p - Φ p| * spinV1 a p.1 * spinV1 a p.2)
        ≤ ∫ p in Kᶜ, (|spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2 +
            |Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
          refine setIntegral_mono_on hdiff_int.integrableOn
            (hAr_int.integrableOn.add hΦ.int_M2.integrableOn) hK_meas.compl fun p _ => ?_
          have htri := abs_sub (spinMehlerOp r Φ p) (Φ p)
          have hv1 := spinV1_nonneg ha p.1
          have hv2 := spinV1_nonneg ha p.2
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri hv1) hv2
          linarith
      _ = (∫ p in Kᶜ, |spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2) +
          (∫ p in Kᶜ, |Φ p| * spinV1 a p.1 * spinV1 a p.2) :=
          integral_add hAr_int.integrableOn hΦ.int_M2.integrableOn
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.tendsto_spinM2_mehler_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.tendsto_spinM2_mehler_sub

end FormalResearch.ModularBootstrap.Spin
