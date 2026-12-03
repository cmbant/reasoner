module

public import FormalResearch.ModularBootstrap.Spin.SpinZL0aStrong

/-!
# Hilbert–Schmidt `L² → M_2` Continuity of the 2D Mehler Operator (`spinnotes:L0a`(2), Step II.1)

Proves the Hilbert–Schmidt bound for fixed `r ∈ [0, 1)` and `a ≥ 2`:
`spinM2 a (spinMehlerOp r g) ≤ B_{a,r} * √(∫ q, (g q) ^ 2)` for every `g ∈ L²(ℝ²)`.

## Main results

- `integral_sq_spinMehlerKernel1D`: exact 1D `L²`-norm squared of `spinMehlerKernel1D r x`.
- `abs_spinMehlerOp_le_L2`: pointwise Cauchy–Schwarz bound with Gaussian decay `exp(-τ_r (x² + y²))`.
- `spinM2_mehlerOp_le_L2`: `M_2[A_r g] ≤ B_{a,r} ‖g‖_{L²}` and `M_2`-integrability of `A_r g`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap

/-- Elementary real Cauchy–Schwarz on a measure space: if `f^2` and `g^2` are integrable,
then `f * g` is integrable and `|∫ f * g| ≤ √(∫ f^2) * √(∫ g^2)`. -/
lemma integrable_mul_and_abs_integral_le_sqrt_mul_sqrt
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hint_fg : Integrable (fun x => f x * g x) μ := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hf_m.mul hg_m) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hsq : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
    have : |f x| * |g x| ≤ (1 / 2 : ℝ) * (f x ^ 2 + g x ^ 2) := by
      have h1 : |f x| ^ 2 = f x ^ 2 := sq_abs _
      have h2 : |g x| ^ 2 = g x ^ 2 := sq_abs _
      nlinarith
    exact this
  refine ⟨hint_fg, ?_⟩
  set A : ℝ := Real.sqrt (∫ x, f x ^ 2 ∂μ)
  set B : ℝ := Real.sqrt (∫ x, g x ^ 2 ∂μ)
  have hI_f_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hI_g_nn : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hA_sq : A ^ 2 = ∫ x, f x ^ 2 ∂μ := Real.sq_sqrt hI_f_nn
  have hB_sq : B ^ 2 = ∫ x, g x ^ 2 ∂μ := Real.sq_sqrt hI_g_nn
  by_cases hA0 : A = 0
  · have hIf0 : ∫ x, f x ^ 2 ∂μ = 0 := by rw [← hA_sq, hA0]; norm_num
    have hfae : (fun x => f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf2).mp hIf0
    have hfg0 : (fun x => f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hfae] with x hx
      have hfx : f x = 0 := sq_eq_zero_iff.mp hx
      simp [hfx]
    rw [integral_congr_ae hfg0]; simp [hA0]
  · by_cases hB0 : B = 0
    · have hIg0 : ∫ x, g x ^ 2 ∂μ = 0 := by rw [← hB_sq, hB0]; norm_num
      have hgae : (fun x => g x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg2).mp hIg0
      have hfg0 : (fun x => f x * g x) =ᵐ[μ] 0 := by
        filter_upwards [hgae] with x hx
        have hgx : g x = 0 := sq_eq_zero_iff.mp hx
        simp [hgx]
      rw [integral_congr_ae hfg0]; simp [hB0]
    · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
      have hdom : Integrable (fun x => (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) μ :=
        (hf2.const_mul _).add (hg2.const_mul _)
      have hpt : ∀ x, |f x * g x| ≤ (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2 := by
        intro x
        rw [abs_mul]
        have hsq : 0 ≤ (Real.sqrt (B / A) * |f x| - Real.sqrt (A / B) * |g x|) ^ 2 := sq_nonneg _
        have h1 : Real.sqrt (B / A) ^ 2 = B / A := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (A / B) ^ 2 = A / B := Real.sq_sqrt (by positivity)
        have h3 : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
          rw [← Real.sqrt_mul (by positivity), show (B / A) * (A / B) = 1 by field_simp, Real.sqrt_one]
        have h4 : |f x| ^ 2 = f x ^ 2 := sq_abs _
        have h5 : |g x| ^ 2 = g x ^ 2 := sq_abs _
        have hexp : (Real.sqrt (B / A) * |f x| - Real.sqrt (A / B) * |g x|) ^ 2 =
            (B / A) * f x ^ 2 - 2 * (|f x| * |g x|) + (A / B) * g x ^ 2 := by
          calc (Real.sqrt (B / A) * |f x| - Real.sqrt (A / B) * |g x|) ^ 2
              = Real.sqrt (B / A) ^ 2 * |f x| ^ 2 -
                  2 * (Real.sqrt (B / A) * Real.sqrt (A / B)) * (|f x| * |g x|) +
                  Real.sqrt (A / B) ^ 2 * |g x| ^ 2 := by ring
            _ = (B / A) * f x ^ 2 - 2 * (|f x| * |g x|) + (A / B) * g x ^ 2 := by
                rw [h1, h2, h3, h4, h5]; ring
        have : |f x| * |g x| ≤ (B / A) * f x ^ 2 / 2 + (A / B) * g x ^ 2 / 2 := by linarith
        refine this.trans_eq ?_
        field_simp
      calc |∫ x, f x * g x ∂μ|
          ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) ∂μ :=
            integral_mono hint_fg.abs hdom hpt
        _ = (B / (2 * A)) * (∫ x, f x ^ 2 ∂μ) + (A / (2 * B)) * (∫ x, g x ^ 2 ∂μ) := by
            rw [integral_add (hf2.const_mul _) (hg2.const_mul _),
                integral_const_mul, integral_const_mul]
        _ = (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by rw [hA_sq, hB_sq]
        _ = A * B := by field_simp; ring

/-- Exact 1D `L²`-norm squared of the Mehler kernel `u ↦ spinMehlerKernel1D r x u`. -/
lemma integral_sq_spinMehlerKernel1D {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    Integrable (fun u : ℝ => spinMehlerKernel1D r x u ^ 2) ∧
      (∫ u : ℝ, spinMehlerKernel1D r x u ^ 2) =
        Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-2 * mTau r * x ^ 2) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rp : 0 < 1 + r := by linarith
  set b : ℝ := 2 * π * ((1 + r) / (1 - r))
  have hb_pos : 0 < b := by positivity
  have hpt : (fun u : ℝ => spinMehlerKernel1D r x u ^ 2) =
      fun u : ℝ => ((2 / (1 - r)) * Real.exp (-2 * mTau r * x ^ 2)) *
        Real.exp (-b * (u - mLam r * x) ^ 2) := by
    ext u
    unfold spinMehlerKernel1D mTau mLam
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    rw [mul_assoc (2 / (1 - r)), ← Real.exp_add]
    congr 2; push_cast; dsimp [b]; ring
  have hint_g : Integrable (fun u : ℝ => Real.exp (-b * (u - mLam r * x) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb_pos).comp_sub_right (mLam r * x)
  rw [hpt]
  refine ⟨hint_g.const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-b * u ^ 2)) (mLam r * x),
      integral_gaussian b]
  have hcoef : (2 / (1 - r)) * Real.sqrt (π / b) = Real.sqrt (2 / (1 - r ^ 2)) := by
    have hpi_b : π / b = (1 - r) / (2 * (1 + r)) := by
      dsimp [b]; field_simp [Real.pi_pos.ne', h1r.ne', h1rp.ne']
    rw [hpi_b]
    have hpos1 : 0 ≤ 2 / (1 - r) := by positivity
    rw [← Real.sqrt_sq hpos1, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have h1r2 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [h1r2]
    field_simp [h1r.ne', h1rp.ne']
  calc (2 / (1 - r)) * Real.exp (-2 * mTau r * x ^ 2) * Real.sqrt (π / b)
      = ((2 / (1 - r)) * Real.sqrt (π / b)) * Real.exp (-2 * mTau r * x ^ 2) := by ring
    _ = Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-2 * mTau r * x ^ 2) := by rw [hcoef]

/-- Pointwise Hilbert–Schmidt Cauchy–Schwarz bound for `spinMehlerOp r g` with `g ∈ L²(ℝ²)`. -/
lemma abs_spinMehlerOp_le_L2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : ℝ × ℝ → ℝ} (hg_m : AEStronglyMeasurable g volume)
    (hg2 : Integrable (fun q : ℝ × ℝ => g q ^ 2)) (p : ℝ × ℝ) :
    |spinMehlerOp r g p| ≤
      Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) *
        Real.sqrt (∫ q : ℝ × ℝ, g q ^ 2) := by
  unfold spinMehlerOp
  have h1 := integral_sq_spinMehlerKernel1D hr0 hr1 p.1
  have h2 := integral_sq_spinMehlerKernel1D hr0 hr1 p.2
  have hK_cont : Continuous (fun q : ℝ × ℝ =>
      spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by
    unfold spinMehlerKernel1D; fun_prop
  have hK2_int : Integrable (fun q : ℝ × ℝ =>
      (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) ^ 2) := by
    have hfac : (fun q : ℝ × ℝ =>
        (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) ^ 2) =
        fun q => spinMehlerKernel1D r p.1 q.1 ^ 2 * spinMehlerKernel1D r p.2 q.2 ^ 2 := by
      ext q; ring
    rw [hfac, Measure.volume_eq_prod]
    exact h1.1.mul_prod h2.1
  have hcs := (integrable_mul_and_abs_integral_le_sqrt_mul_sqrt
    hK_cont.aestronglyMeasurable hg_m hK2_int hg2).2
  have hK2_val : Real.sqrt (∫ q : ℝ × ℝ,
      (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) ^ 2) =
      Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) := by
    have hfac : (fun q : ℝ × ℝ =>
        (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) ^ 2) =
        fun q => spinMehlerKernel1D r p.1 q.1 ^ 2 * spinMehlerKernel1D r p.2 q.2 ^ 2 := by
      ext q; ring
    rw [hfac, Measure.volume_eq_prod,
        integral_prod_mul (fun u => spinMehlerKernel1D r p.1 u ^ 2)
          (fun v => spinMehlerKernel1D r p.2 v ^ 2), h1.2, h2.2]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hsq_eq : (Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-2 * mTau r * p.1 ^ 2)) *
        (Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-2 * mTau r * p.2 ^ 2)) =
        (Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      calc (Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-2 * mTau r * p.1 ^ 2)) *
            (Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-2 * mTau r * p.2 ^ 2))
          = (Real.sqrt (2 / (1 - r ^ 2)) * Real.sqrt (2 / (1 - r ^ 2))) *
              (Real.exp (-2 * mTau r * p.1 ^ 2) * Real.exp (-2 * mTau r * p.2 ^ 2)) := by ring
        _ = (2 / (1 - r ^ 2)) * Real.exp (2 * (-mTau r * (p.1 ^ 2 + p.2 ^ 2))) := by
            rw [Real.mul_self_sqrt (by positivity), ← Real.exp_add]; congr 2; ring
    rw [hsq_eq, Real.sqrt_sq (by positivity)]
  rw [hK2_val] at hcs
  exact hcs

/-- **Hilbert–Schmidt `L² → M_2` continuity (`spinnotes:L0a`(2), Step II.1):**
for fixed `a ≥ 2` and `r ∈ [0, 1)`, there exists `B > 0` such that for every measurable
`g ∈ L²(ℝ²)`, `A_r g` is `M_2`-integrable and `spinM2 a (spinMehlerOp r g) ≤ B * √(∫ q, g q ^ 2)`. -/
theorem spinM2_mehlerOp_le_L2 {a r : ℝ} (ha : 2 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {g : ℝ × ℝ → ℝ}, Measurable g →
      Integrable (fun q : ℝ × ℝ => g q ^ 2) →
      Integrable (fun p : ℝ × ℝ => |spinMehlerOp r g p| * spinV1 a p.1 * spinV1 a p.2) ∧
      spinM2 a (spinMehlerOp r g) ≤ B * Real.sqrt (∫ q : ℝ × ℝ, g q ^ 2) := by
  have hτ : 0 < mTau r := mTau_pos hr0 hr1
  have h1D_int : Integrable (fun x : ℝ => Real.exp (-mTau r * x ^ 2) * spinV1 a x) := by
    refine (spinIntegrable_exp_neg_quad_linear (c := 2 * π * Real.sqrt a) hτ).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul hV).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (spinV1_nonneg ha x))]
      calc Real.exp (-mTau r * x ^ 2) * spinV1 a x
          ≤ Real.exp (-mTau r * x ^ 2) * Real.exp (2 * π * Real.sqrt a * |x|) :=
            mul_le_mul_of_nonneg_left (spinV1_le_exp ha x) (Real.exp_pos _).le
        _ = Real.exp (-mTau r * x ^ 2 + 2 * π * Real.sqrt a * |x|) := (Real.exp_add _ _).symm
  set J : ℝ := ∫ x : ℝ, Real.exp (-mTau r * x ^ 2) * spinV1 a x
  have hJ_nn : 0 ≤ J := integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (spinV1_nonneg ha x)
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  set B : ℝ := Real.sqrt (2 / (1 - r ^ 2)) * J ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun {g} hg_m hg2 => ?_⟩
  set N : ℝ := Real.sqrt (∫ q : ℝ × ℝ, g q ^ 2)
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (Real.sqrt (2 / (1 - r ^ 2)) * N) *
        ((Real.exp (-mTau r * p.1 ^ 2) * spinV1 a p.1) *
         (Real.exp (-mTau r * p.2 ^ 2) * spinV1 a p.2))) := by
    rw [Measure.volume_eq_prod]
    exact (h1D_int.mul_prod h1D_int).const_mul _
  have hpt : ∀ p : ℝ × ℝ,
      |spinMehlerOp r g p| * spinV1 a p.1 * spinV1 a p.2 ≤
        (Real.sqrt (2 / (1 - r ^ 2)) * N) *
          ((Real.exp (-mTau r * p.1 ^ 2) * spinV1 a p.1) *
           (Real.exp (-mTau r * p.2 ^ 2) * spinV1 a p.2)) := by
    intro p
    have hbd := abs_spinMehlerOp_le_L2 hr0 hr1 hg_m.aestronglyMeasurable hg2 p
    have hv1 := spinV1_nonneg ha p.1
    have hv2 := spinV1_nonneg ha p.2
    calc |spinMehlerOp r g p| * spinV1 a p.1 * spinV1 a p.2
        ≤ (Real.sqrt (2 / (1 - r ^ 2)) * Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) * N) *
            spinV1 a p.1 * spinV1 a p.2 := by gcongr
      _ = (Real.sqrt (2 / (1 - r ^ 2)) * N) *
            ((Real.exp (-mTau r * p.1 ^ 2) * spinV1 a p.1) *
             (Real.exp (-mTau r * p.2 ^ 2) * spinV1 a p.2)) := by
          have hexp : Real.exp (-mTau r * (p.1 ^ 2 + p.2 ^ 2)) =
              Real.exp (-mTau r * p.1 ^ 2) * Real.exp (-mTau r * p.2 ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
  have hint_M2 : Integrable (fun p : ℝ × ℝ =>
      |spinMehlerOp r g p| * spinV1 a p.1 * spinV1 a p.2) := by
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      have hAr_m : Measurable (spinMehlerOp r g) := by
        unfold spinMehlerOp
        have hK : Continuous (fun z : ℝ × ℝ => spinMehlerKernel1D r z.1 z.2) := by
          unfold spinMehlerKernel1D; fun_prop
        have h1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
            spinMehlerKernel1D r z.1.1 z.2.1 * spinMehlerKernel1D r z.1.2 z.2.2 * g z.2) :=
          ((hK.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd))).mul
            (hK.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd)))).mul
            (hg_m.comp measurable_snd)
        exact h1.stronglyMeasurable.integral_prod_right'.measurable
      exact (((continuous_abs.measurable.comp hAr_m).mul
        (hV.measurable.comp measurable_fst)).mul (hV.measurable.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1))
        (spinV1_nonneg ha p.2))]
      exact hpt p
  refine ⟨hint_M2, ?_⟩
  calc spinM2 a (spinMehlerOp r g)
      ≤ ∫ p : ℝ × ℝ, (Real.sqrt (2 / (1 - r ^ 2)) * N) *
          ((Real.exp (-mTau r * p.1 ^ 2) * spinV1 a p.1) *
           (Real.exp (-mTau r * p.2 ^ 2) * spinV1 a p.2)) :=
        integral_mono hint_M2 hdom hpt
    _ = (Real.sqrt (2 / (1 - r ^ 2)) * N) * (J * J) := by
        rw [integral_const_mul, Measure.volume_eq_prod,
            integral_prod_mul (fun u => Real.exp (-mTau r * u ^ 2) * spinV1 a u)
              (fun v => Real.exp (-mTau r * v ^ 2) * spinV1 a v)]
    _ = (Real.sqrt (2 / (1 - r ^ 2)) * J ^ 2) * N := by ring
    _ ≤ B * N := by
        dsimp [B]
        nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinM2_mehlerOp_le_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinM2_mehlerOp_le_L2

end FormalResearch.ModularBootstrap.Spin
