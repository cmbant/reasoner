module

public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedCrossing
public import FormalResearch.ModularBootstrap.Duality.ThermalSeparation
public import FormalResearch.ModularBootstrap.Duality.ConstrainedFeasible

/-!
# Dual majorant, constrained finiteness, and crossing-measure attainment for `(H_{w, λ})`

Proves the fixed-charge dual ingredients needed for Theorem E′ (`ds:primal`) on any general
dominated source `D : DominatedSource` (arbitrary finite signed Borel measure `λ` on `[0, S_λ]`):

* `thermalDiff_mem_TestClass_dom`, `hMaj_mem_TestClass_dom`: `Ξ_β, h ∈ Ā_w(V)`;
* `dualC0D`, `dualC0D_pos`: `C₀ := -h_vac > 0` for small `β₀`;
* `exists_feasible_unconstrained_dom`, `exists_feasible_of_compact_dom`: finiteness `T_V, T_F < ∞`
  and monotonicity `T_V ≤ T_F` for every compact `F ⊂ (0, ∞)`;
* `exists_crossingMeasure_at_threshold_dom` (`ds:E`(b) attainment): given `0 < D.T_V`, there exists
  a crossing measure `meas : D.CrossingMeasure` supported on `F ∪ [T_F, ∞)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight

namespace DominatedSource

variable (D : DominatedSource)

private lemma trivial_cardyV_eq_dom (w : ℕ) (hw : 1 ≤ w) (a t : ℝ) :
    (trivialProductProblem w hw).cardyV a t = kernelK w a t := by
  unfold FixedWeightProblem.cardyV
  have h1 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s; simp [Finset.eq_empty_of_isEmpty]
  change ∑ s ∈ (Finset.univ : Finset (Finset (Fin 0))), _ = _
  rw [h1, Finset.sum_singleton]
  simp [FixedWeightProblem.shiftSum, trivialProductProblem]

lemma thermalDiff_mem_TestClass {β : ℝ} (hβ : 0 < β) :
    D.TestClass (thermalDiff D.w β) := by
  let prob0 := trivialProductProblem D.w D.hw
  have hK : Crossing.TestClass prob0 D.a (thermalDiff prob0.w β) :=
    Crossing.thermalDiff_mem_TestClass prob0
      (by simp [prob0, trivialProductProblem_totalShift, D.ha_pos.le]) hβ
  refine ⟨hK.cont, hK.int_lift, hK.fourier_odd, ?_⟩
  have hV_m : AEStronglyMeasurable (fun t => |thermalDiff D.w β t| * D.cardyV t)
      (volume.restrict (Ioi 0)) :=
    (((hK.cont.abs.mono Ioi_subset_Ici_self).mul
      D.continuous_cardyV.continuousOn)).aestronglyMeasurable measurableSet_Ioi
  refine (hK.int_cardy.const_mul D.tv).mono' hV_m ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (D.cardyV_nonneg ht0))]
  have hKV : prob0.cardyV D.a t = kernelK D.w D.a t := trivial_cardyV_eq_dom D.w D.hw D.a t
  have hw0 : prob0.w = D.w := rfl
  calc |thermalDiff D.w β t| * D.cardyV t
      ≤ |thermalDiff D.w β t| * (D.tv * kernelK D.w D.a t) :=
        mul_le_mul_of_nonneg_left (D.cardyV_le ht0) (abs_nonneg _)
    _ = D.tv * (|thermalDiff prob0.w β t| * prob0.cardyV D.a t) := by rw [hKV, hw0]; ring

lemma hMaj_mem_TestClass (β₀ : ℝ) : D.TestClass (FixedWeight.hMaj D.w D.a β₀) := by
  let prob0 := trivialProductProblem D.w D.hw
  have hM : Crossing.TestClass prob0 D.a (FixedWeight.hMaj prob0.w D.a β₀) :=
    FixedWeight.hMaj_mem_TestClass prob0
      (by simp [prob0, trivialProductProblem_totalShift, D.ha_pos.le]) D.ha_pos
  refine ⟨hM.cont, hM.int_lift, hM.fourier_odd, ?_⟩
  have hV_m : AEStronglyMeasurable (fun t => |FixedWeight.hMaj D.w D.a β₀ t| * D.cardyV t)
      (volume.restrict (Ioi 0)) :=
    (((hM.cont.abs.mono Ioi_subset_Ici_self).mul
      D.continuous_cardyV.continuousOn)).aestronglyMeasurable measurableSet_Ioi
  refine (hM.int_cardy.const_mul D.tv).mono' hV_m ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (D.cardyV_nonneg ht0))]
  have hKV : prob0.cardyV D.a t = kernelK D.w D.a t := trivial_cardyV_eq_dom D.w D.hw D.a t
  have hw0 : prob0.w = D.w := rfl
  calc |FixedWeight.hMaj D.w D.a β₀ t| * D.cardyV t
      ≤ |FixedWeight.hMaj D.w D.a β₀ t| * (D.tv * kernelK D.w D.a t) :=
        mul_le_mul_of_nonneg_left (D.cardyV_le ht0) (abs_nonneg _)
    _ = D.tv * (|FixedWeight.hMaj prob0.w D.a β₀ t| * prob0.cardyV D.a t) := by rw [hKV, hw0]; ring

/-- `C₀ := -g_vac(h)` for `D : DominatedSource`. -/
noncomputable def dualC0D (β₀ : ℝ) : ℝ := -D.gVac (FixedWeight.hMaj D.w D.a β₀)

private lemma integrable_prod_V_dom (β₀ : ℝ) :
    Integrable (fun p : ℝ × ℝ => thermalDiff D.w p.2 p.1 * D.cardyV p.1 * thetaW D.a p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 β₀))) := by
  let prob0 := trivialProductProblem D.w D.hw
  have hP0 := FixedWeight.integrable_prod_V prob0 (β₀ := β₀)
    (by simp [prob0, trivialProductProblem_totalShift, D.ha_pos.le]) D.ha_pos
  have hFm : Measurable (fun p : ℝ × ℝ => thermalDiff D.w p.2 p.1 * D.cardyV p.1 * thetaW D.a p.2) := by
    have := measurable_thetaW D.a
    have hV := D.continuous_cardyV.measurable
    unfold thermalDiff; fun_prop
  refine (hP0.norm.const_mul D.tv).mono' hFm.aestronglyMeasurable ?_
  have hKV : ∀ t, prob0.cardyV D.a t = kernelK D.w D.a t := fun t => trivial_cardyV_eq_dom D.w D.hw D.a t
  have hw0 : prob0.w = D.w := rfl
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 β₀))),
      p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioc (0 : ℝ) β₀ := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)
  filter_upwards [hae] with p hp
  have ht0 : 0 ≤ p.1 := (mem_Ioi.mp hp.1).le
  have hK0 : 0 ≤ kernelK D.w D.a p.1 := kernelK_nonneg D.ha_pos.le ht0
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (D.cardyV_nonneg ht0),
    abs_of_pos (thetaW_pos D.a p.2), Real.norm_eq_abs, abs_mul, abs_mul, hKV p.1, hw0,
    abs_of_nonneg hK0, abs_of_pos (thetaW_pos D.a p.2)]
  calc |thermalDiff D.w p.2 p.1| * D.cardyV p.1 * thetaW D.a p.2
      ≤ |thermalDiff D.w p.2 p.1| * (D.tv * kernelK D.w D.a p.1) * thetaW D.a p.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (D.cardyV_le ht0) (abs_nonneg _))
          (thetaW_pos D.a p.2).le
    _ = D.tv * (|thermalDiff D.w p.2 p.1| * kernelK D.w D.a p.1 * thetaW D.a p.2) := by ring

lemma dualC0D_eq_integral (β₀ : ℝ) :
    D.dualC0D β₀ = 2 * ∫ β in Ioc 0 β₀, (-D.gVac (thermalDiff D.w β)) * thetaW D.a β := by
  have hP := D.integrable_prod_V_dom β₀
  have hswap := integral_integral_swap (μ := volume.restrict (Ioi 0))
    (ν := volume.restrict (Ioc 0 β₀))
    (f := fun t β => thermalDiff D.w β t * D.cardyV t * thetaW D.a β) hP
  have hvac : D.gVac (FixedWeight.hMaj D.w D.a β₀) =
      2 * ∫ β in Ioc 0 β₀, D.gVac (thermalDiff D.w β) * thetaW D.a β := by
    unfold gVac FixedWeight.hMaj
    have e1 : ∀ t : ℝ, 2 * (∫ β in Ioc 0 β₀, thermalDiff D.w β t * thetaW D.a β) * D.cardyV t =
        2 * ∫ β in Ioc 0 β₀, thermalDiff D.w β t * D.cardyV t * thetaW D.a β := fun t => by
      rw [mul_assoc, ← integral_mul_const]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun β => by ring)
    have e2 : ∀ β : ℝ, ∫ t in Ioi 0, thermalDiff D.w β t * D.cardyV t * thetaW D.a β =
        (∫ t in Ioi 0, thermalDiff D.w β t * D.cardyV t) * thetaW D.a β := fun β =>
      integral_mul_const _ _
    simp_rw [e1]; rw [integral_const_mul, hswap]; simp_rw [e2]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun β => by ring)
  unfold dualC0D
  rw [hvac, ← mul_neg, ← integral_neg]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun β => by ring)

lemma dualC0D_pos {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hvac_neg : ∀ {β : ℝ}, 0 < β → β ≤ β₀ → D.gVac (thermalDiff D.w β) < 0) :
    0 < D.dualC0D β₀ := by
  rw [D.dualC0D_eq_integral β₀]
  refine mul_pos two_pos ?_
  have hint : IntegrableOn (fun β => (-D.gVac (thermalDiff D.w β)) * thetaW D.a β) (Ioc 0 β₀) := by
    have hi := (D.integrable_prod_V_dom β₀).integral_prod_right
    have heq : (fun β => (-D.gVac (thermalDiff D.w β)) * thetaW D.a β) =
        fun β => (2 * π) * ∫ t in Ioi 0, thermalDiff D.w β t * D.cardyV t * thetaW D.a β := by
      ext β; unfold gVac; rw [integral_mul_const]; ring
    rw [heq]; exact hi.const_mul (2 * π)
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun β => (-D.gVac (thermalDiff D.w β)) * thetaW D.a β) ∩
        Ioc 0 β₀ = Ioc 0 β₀ := by
      ext β; simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      intro hβ; exact (mul_pos (neg_pos.mpr (hvac_neg hβ.1 hβ.2)) (thetaW_pos D.a β)).ne'
    rw [hsupp, Real.volume_Ioc]; simp [hβ₀]
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun β hβ => ?_)
    exact mul_nonneg (neg_nonneg.mpr (hvac_neg hβ.1 hβ.2).le) (thetaW_pos D.a β).le
  · exact hint

/-! ### Constrained and unconstrained finiteness `T_V, T_F < ∞` -/

lemma neg_gVac_thermalDiff_ge {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    D.d * D.Q₀.nullPoly (Real.exp (-2 * π)) * γ ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / γ) -
      D.tv * Real.exp (2 * π * D.a) ≤ -D.gVac (thermalDiff D.w γ) := by
  rw [D.gVac_thermalDiff hγ0]
  have hup : D.srcFun γ ≤ D.tv * Real.exp (2 * π * D.a) := by
    calc D.srcFun γ ≤ D.tv * Real.exp (2 * π * D.a * γ) := D.srcFun_le hγ0.le
      _ ≤ D.tv * Real.exp (2 * π * D.a) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) D.tv_nonneg
          have hpa : 0 < 2 * π * D.a := by positivity [Real.pi_pos, D.ha_pos]
          nlinarith only [hpa, hγ1]
  have hnull_le : D.Q₀.nullPoly (Real.exp (-2 * π)) ≤ D.Q₀.nullPoly (Real.exp (-2 * π / γ)) := by
    have hexp_le : Real.exp (-2 * π / γ) ≤ Real.exp (-2 * π) := by
      refine Real.exp_le_exp.2 ?_
      have h1 : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).2 hγ1
      have h2 : 0 < 2 * π := by positivity [Real.pi_pos]
      rw [div_eq_mul_inv]; nlinarith only [h1, h2]
    have hlt1 : Real.exp (-2 * π) < 1 := Real.exp_lt_one_iff.2 (by linarith only [Real.pi_pos])
    unfold FixedWeightProblem.nullPoly
    have hprod_le : ∀ s : Finset (Fin D.Q₀.m),
        ∏ l ∈ s, (1 - Real.exp (-2 * π) ^ D.Q₀.μ l) ≤
          ∏ l ∈ s, (1 - Real.exp (-2 * π / γ) ^ D.Q₀.μ l) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha1 : 0 ≤ 1 - Real.exp (-2 * π) ^ D.Q₀.μ a := by
          have := Real.rpow_le_one (Real.exp_pos _).le hlt1.le (D.Q₀.hμ a).le
          linarith only [this]
        have ha2 : 1 - Real.exp (-2 * π) ^ D.Q₀.μ a ≤ 1 - Real.exp (-2 * π / γ) ^ D.Q₀.μ a := by
          have := Real.rpow_le_rpow (Real.exp_pos _).le hexp_le (D.Q₀.hμ a).le
          linarith only [this]
        have hs1 : 0 ≤ ∏ l ∈ s, (1 - Real.exp (-2 * π) ^ D.Q₀.μ l) :=
          Finset.prod_nonneg fun l _ => by
            have := Real.rpow_le_one (Real.exp_pos _).le hlt1.le (D.Q₀.hμ l).le
            linarith only [this]
        exact mul_le_mul ha2 ih hs1 (ha1.trans ha2)
    exact hprod_le Finset.univ
  have hfl_int : D.d * (2 * π * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * γ * t)) ≤
      2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * γ * t) := by
    have hQ0_int := (D.Q₀.cardyV_laplace D.a hγ0).1
    have hD_int := (D.cardyV_laplace hγ0).1
    have hle : ∫ t in Ioi (0 : ℝ), (D.d * D.Q₀.cardyV D.a t) * Real.exp (-2 * π * γ * t) ≤
        ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * γ * t) :=
      setIntegral_mono_on
        ((hQ0_int.const_mul D.d).congr (Eventually.of_forall fun t => by ring))
        hD_int measurableSet_Ioi fun t ht =>
          mul_le_mul_of_nonneg_right (D.cardyV_floor ht) (Real.exp_pos _).le
    have hpull : ∫ t in Ioi (0 : ℝ), (D.d * D.Q₀.cardyV D.a t) * Real.exp (-2 * π * γ * t) =
        D.d * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * γ * t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hpull] at hle; nlinarith only [hle, Real.pi_pos]
  have hQ0_lap := (D.Q₀.cardyV_laplace D.a hγ0).2
  have hD_lap := (D.cardyV_laplace hγ0).2
  rw [D.hQ₀_w] at hQ0_lap
  have hlow : D.d * D.Q₀.nullPoly (Real.exp (-2 * π)) * γ ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / γ) ≤
      γ ^ (-(D.w : ℝ)) * D.srcFun γ⁻¹ := by
    have hmul : 0 ≤ D.d * (γ ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / γ)) := by
      have : 0 ≤ γ ^ (-(D.w : ℝ)) := Real.rpow_nonneg hγ0.le _
      positivity [D.hd]
    calc D.d * D.Q₀.nullPoly (Real.exp (-2 * π)) * γ ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / γ)
        = (D.d * (γ ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / γ))) *
            D.Q₀.nullPoly (Real.exp (-2 * π)) := by ring
      _ ≤ (D.d * (γ ^ (-(D.w : ℝ)) * Real.exp (2 * π * D.a / γ))) *
            D.Q₀.nullPoly (Real.exp (-2 * π / γ)) := mul_le_mul_of_nonneg_left hnull_le hmul
      _ = D.d * (2 * π * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * γ * t)) := by
            rw [hQ0_lap]; ring
      _ ≤ 2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * γ * t) := hfl_int
      _ = γ ^ (-(D.w : ℝ)) * D.srcFun γ⁻¹ := hD_lap
  linarith only [hup, hlow]

/-- Unconstrained finiteness `T_V < ∞` for any `D : DominatedSource`. -/
theorem exists_feasible_unconstrained :
    ∃ T : ℝ, 0 < T ∧ ∃ g, D.IsFeasible T g := by
  obtain ⟨β₂, hβ₂_pos, hβ₂_half, hvac_neg⟩ := D.exists_small_beta_gVac_neg
  let β₁ : ℝ := β₂ / 2
  have hβ₁ : 0 < β₁ := half_pos hβ₂_pos
  have hβ₁₂ : β₁ < β₂ := half_lt_self hβ₂_pos
  have hβ₂1 : β₂ < 1 := by linarith only [hβ₂_half]
  have hv₁ : D.gVac (thermalDiff D.w β₁) < 0 := hvac_neg hβ₁ hβ₁₂.le
  have hv₂ : D.gVac (thermalDiff D.w β₂) < 0 := hvac_neg hβ₂_pos le_rfl
  let A : ℝ := (-D.gVac (thermalDiff D.w β₂)) / (2 * (-D.gVac (thermalDiff D.w β₁)))
  have hA : 0 < A := div_pos (neg_pos.2 hv₂) (by linarith only [hv₁])
  let g : ℝ → ℝ := fun t => A * thermalDiff D.w β₁ t + (-1 : ℝ) * thermalDiff D.w β₂ t
  have hg_mem : D.TestClass g :=
    D.testClass_add (D.testClass_smul A (D.thermalDiff_mem_TestClass hβ₁))
      (D.testClass_smul (-1) (D.thermalDiff_mem_TestClass hβ₂_pos))
  have hg_vac : 0 < D.gVac g := by
    rw [D.gVac_add (D.testClass_smul A (D.thermalDiff_mem_TestClass hβ₁))
      (D.testClass_smul (-1) (D.thermalDiff_mem_TestClass hβ₂_pos)),
      D.gVac_smul, D.gVac_smul]
    have hA_eq : A * D.gVac (thermalDiff D.w β₁) = D.gVac (thermalDiff D.w β₂) / 2 := by
      dsimp [A]; field_simp [hv₁.ne]
    rw [hA_eq]; linarith only [hv₂]
  let c₁ : ℝ := 2 * π * (β₂ - β₁)
  let c₂ : ℝ := 2 * π * (1 / β₁ - β₁)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; nlinarith only [Real.pi_pos, hβ₁₂]
  have hc₂_pos : 0 < c₂ := by
    dsimp [c₂]
    have h1 : β₁ < 1 := hβ₁₂.trans hβ₂1
    have h2 : 1 < 1 / β₁ := one_lt_one_div hβ₁ h1
    nlinarith only [Real.pi_pos, h1, h2]
  let T₁ : ℝ := Real.log (2 / A) / c₁
  let T₂ : ℝ := Real.log (2 * β₁ ^ (-(D.w : ℝ))) / c₂
  let T : ℝ := max 1 (max T₁ T₂)
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨T, hT_pos, g, hg_mem, hg_vac, fun t ht => ?_⟩
  have hpt1 : T₁ ≤ t := (le_max_left _ _ |>.trans (le_max_right _ _)).trans ht
  have hpt2 : T₂ ≤ t := (le_max_right _ _ |>.trans (le_max_right _ _)).trans ht
  have hexp1 : Real.exp (-2 * π * β₂ * t) ≤ (A / 2) * Real.exp (-2 * π * β₁ * t) := by
    have hlog : Real.log (2 / A) ≤ c₁ * t := by
      have := (div_le_iff₀ hc₁_pos).mp hpt1; linarith only [this]
    have hle : 2 / A ≤ Real.exp (c₁ * t) := by
      have := Real.exp_le_exp.mpr hlog; rwa [Real.exp_log (by positivity)] at this
    have hle' : Real.exp (-(c₁ * t)) ≤ A / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]; simpa [inv_div] using hle
    have eadd : -2 * π * β₂ * t = -2 * π * β₁ * t + -(c₁ * t) := by dsimp [c₁]; ring
    rw [eadd, Real.exp_add]
    calc Real.exp (-2 * π * β₁ * t) * Real.exp (-(c₁ * t))
        ≤ Real.exp (-2 * π * β₁ * t) * (A / 2) := mul_le_mul_of_nonneg_left hle' (Real.exp_pos _).le
      _ = (A / 2) * Real.exp (-2 * π * β₁ * t) := mul_comm _ _
  have hexp2 : β₁ ^ (-(D.w : ℝ)) * Real.exp (-2 * π * t / β₁) ≤
      (1 / 2) * Real.exp (-2 * π * β₁ * t) := by
    have hbw_pos : 0 < β₁ ^ (-(D.w : ℝ)) := Real.rpow_pos_of_pos hβ₁ _
    have hlog : Real.log (2 * β₁ ^ (-(D.w : ℝ))) ≤ c₂ * t := by
      have := (div_le_iff₀ hc₂_pos).mp hpt2; linarith only [this]
    have hle : 2 * β₁ ^ (-(D.w : ℝ)) ≤ Real.exp (c₂ * t) := by
      have := Real.exp_le_exp.mpr hlog; rwa [Real.exp_log (by positivity)] at this
    have hle' : β₁ ^ (-(D.w : ℝ)) * Real.exp (-(c₂ * t)) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith only [hle]
    have eadd : -2 * π * t / β₁ = -2 * π * β₁ * t + -(c₂ * t) := by
      dsimp [c₂]; field_simp [hβ₁.ne']; ring
    rw [eadd, Real.exp_add]
    calc β₁ ^ (-(D.w : ℝ)) * (Real.exp (-2 * π * β₁ * t) * Real.exp (-(c₂ * t)))
        = (β₁ ^ (-(D.w : ℝ)) * Real.exp (-(c₂ * t))) * Real.exp (-2 * π * β₁ * t) := by ring
      _ ≤ (1 / 2) * Real.exp (-2 * π * β₁ * t) := mul_le_mul_of_nonneg_right hle' (Real.exp_pos _).le
  have hterm_nn : 0 ≤ β₂ ^ (-(D.w : ℝ)) * Real.exp (-2 * π * t / β₂) :=
    mul_nonneg (Real.rpow_nonneg hβ₂_pos.le _) (Real.exp_pos _).le
  dsimp [g]; unfold thermalDiff; nlinarith only [hexp1, hexp2, hterm_nn, hA]

/-- Constrained finiteness `T_F < ∞` for any `D : DominatedSource` and compact `F ⊂ (0, ∞)`. -/
theorem exists_feasible_of_compact {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    (D.constrainedGaps F).Nonempty := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨T, hT, g, hg⟩ := D.exists_feasible_unconstrained
    exact ⟨T, hT, g, hg.1, hg.2.1, fun t ht => by
      rw [empty_union] at ht; exact hg.2.2 t ht⟩
  obtain ⟨β₀, hβ₀, hβ₀2, hvac_neg⟩ := D.exists_small_beta_gVac_neg
  obtain ⟨m, hmF, hmin⟩ := hFc.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨R, hRF, hmax⟩ := hFc.exists_isMaxOn hne continuous_id.continuousOn
  have hm : 0 < m := hF hmF
  have hmt : ∀ t ∈ F, m ≤ t := fun t ht => isMinOn_iff.1 hmin t ht
  have htR : ∀ t ∈ F, t ≤ R := fun t ht => isMaxOn_iff.1 hmax t ht
  obtain ⟨b', hb'0, hb'2, hb'm⟩ := FixedWeight.exists_beta0 D.w hm
  let b : ℝ := min b' β₀
  have hb0 : 0 < b := lt_min hb'0 hβ₀
  have hbβ₀ : b ≤ β₀ := min_le_right _ _
  have hb1 : b < 1 := lt_of_le_of_lt (hbβ₀.trans hβ₀2) (by norm_num)
  have ht0b : FixedWeight.t0 D.w b ≤ m := by
    calc FixedWeight.t0 D.w b ≤ FixedWeight.t0 D.w b' :=
          FixedWeight.t0_mono D.w hb0 (min_le_left _ _) (lt_of_le_of_lt hb'2 (by norm_num))
      _ = t0Star D.w b' := (t0Star_eq_t0 hb'0 (lt_of_le_of_lt hb'2 (by norm_num))).symm
      _ ≤ m := hb'm
  set δ : ℝ := (1 / 2) * Real.exp (-2 * π * b * R) with hδdef
  have hδ : 0 < δ := by positivity
  have hΞb : ∀ t ∈ F, δ ≤ thermalDiff D.w b t := fun t ht => by
    have h1 := FixedWeight.two_thermalDiff_ge hb0 hb1 (ht0b.trans (hmt t ht))
    have h2 : Real.exp (-2 * π * b * R) ≤ Real.exp (-2 * π * b * t) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_nonneg (by positivity : 0 ≤ 2 * π * b) (sub_nonneg.mpr (htR t ht))
      linarith only [this]
    linarith only [h1, h2, hδdef]
  set vb := D.gVac (thermalDiff D.w b) with hvbdef
  have hvb : vb < 0 := hvac_neg hb0 hbβ₀
  have hvb' : 0 < -vb := neg_pos.2 hvb
  set K : ℝ := 2 * (-vb) / δ with hKdef
  have hK : 0 < K := div_pos (by linarith only [hvb']) hδ
  set q₀ := D.d * D.Q₀.nullPoly (Real.exp (-2 * π)) with hq₀def
  have hq₀ : 0 < q₀ := mul_pos D.hd (D.Q₀.nullPoly_pos (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith only [Real.pi_pos])))
  have hev1 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioo (0 : ℝ) b := Ioo_mem_nhdsGT hb0
  have hev2 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), (2 * K + D.tv * Real.exp (2 * π * D.a)) / q₀ ≤
      Real.exp (2 * π * D.a * γ⁻¹) := by
    have h1 : Tendsto (fun γ : ℝ => 2 * π * D.a * γ⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity [Real.pi_pos, D.ha_pos])
    exact (Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop _
  obtain ⟨γ, ⟨hγ0, hγb⟩, hγ2⟩ := (hev1.and hev2).exists
  have hγ1 : γ < 1 := hγb.trans hb1
  have hγβ₀ : γ ≤ β₀ := hγb.le.trans hbβ₀
  set vγ := D.gVac (thermalDiff D.w γ) with hvγdef
  have hvγ : vγ < 0 := hvac_neg hγ0 hγβ₀
  set P : ℝ := γ ^ (-(D.w : ℝ)) with hPdef
  have hP : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ0 hγ1.le (by simp)
  have hvγK : K * (1 + P) ≤ -vγ := by
    have hlow := D.neg_gVac_thermalDiff_ge hγ0 hγ1.le
    rw [div_eq_mul_inv] at hlow
    have hX : 2 * K + D.tv * Real.exp (2 * π * D.a) ≤ q₀ * Real.exp (2 * π * D.a * γ⁻¹) := by
      rw [div_le_iff₀ hq₀] at hγ2
      linarith only [hγ2, mul_comm q₀ (Real.exp (2 * π * D.a * γ⁻¹))]
    have hX' : 0 ≤ q₀ * Real.exp (2 * π * D.a * γ⁻¹) - K := by
      have := Real.exp_pos (2 * π * D.a)
      have := D.tv_nonneg
      nlinarith only [hX, hK, this, ‹0 < Real.exp (2 * π * D.a)›]
    have h3 : q₀ * Real.exp (2 * π * D.a * γ⁻¹) - K ≤
        P * (q₀ * Real.exp (2 * π * D.a * γ⁻¹) - K) := le_mul_of_one_le_left hX' hP
    have hlow' : P * (q₀ * Real.exp (2 * π * D.a * γ⁻¹)) - D.tv * Real.exp (2 * π * D.a) ≤ -vγ := by
      have : q₀ * P * Real.exp (2 * π * D.a * γ⁻¹) = P * (q₀ * Real.exp (2 * π * D.a * γ⁻¹)) := by ring
      simpa only [← hPdef, ← hq₀def, ← hvγdef, this] using hlow
    nlinarith only [hlow', h3, hX]
  set c : ℝ := 2 * (-vb) / (-vγ) with hcdef
  have hc : 0 < c := div_pos (by linarith only [hvb']) (by linarith only [hvγ])
  have hcvγ : c * (-vγ) = 2 * (-vb) := by rw [hcdef, div_mul_cancel₀ _ (neg_pos.2 hvγ).ne']
  have hcP : c * (1 + P) ≤ δ := by
    rw [hcdef, div_mul_eq_mul_div, div_le_iff₀ (neg_pos.2 hvγ)]
    have hKδ : K * δ = 2 * (-vb) := by rw [hKdef, div_mul_cancel₀ _ hδ.ne']
    rw [← hKδ]
    linarith only [mul_le_mul_of_nonneg_left hvγK hδ.le]
  set d₀ : ℝ := γ / 2 with hddef
  have hd0 : 0 < d₀ := half_pos hγ0
  have hdγ : d₀ < γ := half_lt_self hγ0
  have hdβ₀ : d₀ ≤ β₀ := hdγ.le.trans hγβ₀
  set vd := D.gVac (thermalDiff D.w d₀) with hvddef
  have hvd : vd < 0 := hvac_neg hd0 hdβ₀
  set lam : ℝ := (-vb) / (2 * (-vd)) with hlamdef
  have hlam : 0 < lam := div_pos hvb' (by linarith only [hvd])
  have hlamvd : lam * vd = -((-vb) / 2) := by rw [hlamdef]; field_simp [hvd.ne]
  obtain ⟨τ₁, hτ₁⟩ := tail_nonneg D.w hd0 hdγ hγb hb1 hc hlam
  set g : ℝ → ℝ := fun t => (thermalDiff D.w b t + (-c) * thermalDiff D.w γ t) +
    lam * thermalDiff D.w d₀ t with hgdef
  have hTb := D.thermalDiff_mem_TestClass hb0
  have hTγ := D.thermalDiff_mem_TestClass hγ0
  have hTd := D.thermalDiff_mem_TestClass hd0
  have hg : D.TestClass g :=
    D.testClass_add (D.testClass_add hTb (D.testClass_smul (-c) hTγ)) (D.testClass_smul lam hTd)
  have hgvac : 0 < D.gVac g := by
    have h1 := D.gVac_add hTb (D.testClass_smul (-c) hTγ)
    have h2 := D.gVac_add (D.testClass_add hTb (D.testClass_smul (-c) hTγ))
      (D.testClass_smul lam hTd)
    rw [D.gVac_smul (-c)] at h1; rw [h1, D.gVac_smul lam] at h2
    change 0 < D.gVac _
    rw [h2]; change 0 < vb + -c * vγ + lam * vd
    linarith only [hcvγ, hlamvd, hvb']
  have hΞγ_abs : ∀ t : ℝ, 0 ≤ t → |thermalDiff D.w γ t| ≤ 1 + P := fun t ht => by
    unfold thermalDiff
    have h1 : Real.exp (-2 * π * γ * t) ≤ 1 := by
      have hγt : 0 ≤ γ * t := mul_nonneg hγ0.le ht
      exact Real.exp_le_one_iff.2 (by nlinarith only [Real.pi_pos, hγt])
    have h2 : Real.exp (-2 * π * t / γ) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith only [Real.pi_pos, ht]) hγ0.le)
    have h3 : 0 ≤ P * Real.exp (-2 * π * t / γ) := mul_nonneg (by linarith only [hP]) (Real.exp_pos _).le
    have h4 : P * Real.exp (-2 * π * t / γ) ≤ P := mul_le_of_le_one_right (by linarith only [hP]) h2
    rw [abs_le]; constructor <;> linarith only [h1, h3, h4, Real.exp_pos (-2 * π * γ * t)]
  have hΞd_nn : ∀ t ∈ F, 0 ≤ thermalDiff D.w d₀ t := fun t ht => by
    have ht0d : FixedWeight.t0 D.w d₀ ≤ m := by
      calc FixedWeight.t0 D.w d₀ ≤ FixedWeight.t0 D.w b :=
            FixedWeight.t0_mono D.w hd0 (hdγ.trans hγb).le hb1
        _ ≤ m := ht0b
    have h1 := FixedWeight.two_thermalDiff_ge hd0 (hdγ.trans hγ1) (ht0d.trans (hmt t ht))
    linarith only [h1, Real.exp_pos (-2 * π * d₀ * t)]
  refine ⟨max τ₁ 1, lt_of_lt_of_le one_pos (le_max_right _ _), g, hg, hgvac, fun t ht => ?_⟩
  rcases ht with htF | htτ
  · have hb_ge := hΞb t htF
    have hγ_le : thermalDiff D.w γ t ≤ 1 + P := (le_abs_self _).trans (hΞγ_abs t (hF htF).le)
    have hd_ge := hΞd_nn t htF
    have hmul1 : c * thermalDiff D.w γ t ≤ c * (1 + P) := mul_le_mul_of_nonneg_left hγ_le hc.le
    have hmul2 : 0 ≤ lam * thermalDiff D.w d₀ t := mul_nonneg hlam.le hd_ge
    dsimp [g]; linarith only [hb_ge, hmul1, hcP, hmul2]
  · have h := hτ₁ t ((le_max_left _ _).trans htτ)
    dsimp [g]; linarith only [h]

lemma T_V_le_constrainedThreshold {F : Set ℝ} (hne : (D.constrainedGaps F).Nonempty) :
    D.T_V ≤ D.constrainedThreshold F := by
  refine le_csInf hne fun τ ⟨hτ0, g, hg1, hg2, hg3⟩ => ?_
  unfold T_V
  exact csInf_le ⟨0, fun T hT => hT.1.le⟩ ⟨hτ0, g, hg1, hg2, fun t ht => hg3 t (Or.inr ht)⟩

/-! ### Existence of an attaining crossing measure on `F ∪ [T_F, ∞)` (`ds:E`(b)) -/

private lemma finsupp_sum_single_mul_dom (u : Finset (Ioi (0 : ℝ))) (lam : Ioi (0 : ℝ) → ℝ)
    (F : ℝ → ℝ) :
    (∑ β ∈ (∑ i ∈ u, Finsupp.single i.1 (lam i)).support,
      (∑ i ∈ u, Finsupp.single i.1 (lam i)) β * F β) = ∑ i ∈ u, lam i * F i.1 := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    set l := ∑ j ∈ s, Finsupp.single j.1 (lam j)
    have heq : (Finsupp.single i.1 (lam i) + l).sum (fun β c => c * F β) =
        (Finsupp.single i.1 (lam i)).sum (fun β c => c * F β) + l.sum (fun β c => c * F β) :=
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    change (Finsupp.single i.1 (lam i) + l).sum (fun β c => c * F β) = lam i * F i.1 + _
    rw [heq, Finsupp.sum_single_index (zero_mul _)]
    exact congrArg (fun x => lam i * F i.1 + x) ih

private lemma support_sum_single_pos_dom (u : Finset (Ioi (0 : ℝ))) (lam : Ioi (0 : ℝ) → ℝ) :
    ∀ β ∈ (∑ i ∈ u, Finsupp.single i.1 (lam i)).support, 0 < β := by
  classical
  intro β hβ
  have : β ∈ ⋃ i ∈ u, ((Finsupp.single i.1 (lam i)).support : Set ℝ) := by
    induction u using Finset.induction with
    | empty => simp at hβ
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi] at hβ
      rcases Finset.mem_union.1 (Finsupp.support_add hβ) with h1 | h2
      · exact Set.mem_biUnion (Finset.mem_insert_self i s) h1
      · obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (ih h2)
        exact Set.mem_biUnion (Finset.mem_insert_of_mem hj) hmem
  obtain ⟨j, -, hjβ⟩ := Set.mem_iUnion₂.1 this
  have hsingle := Finsupp.support_single_subset hjβ
  rw [Finset.mem_singleton] at hsingle
  rw [hsingle]; exact j.2

private lemma gVac_sum_dom {ι : Type*} (s : Finset ι) (l : ι → ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, D.TestClass (g i)) :
    D.gVac (fun t => ∑ i ∈ s, l i * g i t) = ∑ i ∈ s, l i * D.gVac (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gVac]
  | @insert a s ha ih =>
    have hsum : (fun t => ∑ i ∈ insert a s, l i * g i t) =
        fun t => l a * g a t + ∑ i ∈ s, l i * g i t := by
      ext t; rw [Finset.sum_insert ha]
    rw [hsum, Finset.sum_insert ha,
      D.gVac_add (D.testClass_smul _ (hg a (Finset.mem_insert_self a s)))
        (D.testClass_sum s l g fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      D.gVac_smul, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- **Crossing-measure attainment at `T_F`** (`ds:E`(b)) for any general dominated source
`D : DominatedSource` (`(H_{w, λ})`), given `0 < D.T_V` and compact `F ⊂ (0, ∞)`. -/
theorem exists_crossingMeasure_at_threshold {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hTV : 0 < D.T_V) :
    ∃ meas : D.CrossingMeasure, meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 := by
  have hne := D.exists_feasible_of_compact hFc hF
  set TF : ℝ := D.constrainedThreshold F with hTF
  have hTVF : D.T_V ≤ TF := D.T_V_le_constrainedThreshold hne
  obtain ⟨m, hm, hFm⟩ : ∃ m : ℝ, 0 < m ∧ F ⊆ Ici m := by
    rcases F.eq_empty_or_nonempty with rfl | hneF
    · exact ⟨1, one_pos, empty_subset _⟩
    · obtain ⟨m, hmF, hmin⟩ := hFc.exists_isMinOn hneF continuous_id.continuousOn
      exact ⟨m, hF hmF, fun t ht => isMinOn_iff.1 hmin t ht⟩
  set T₀ : ℝ := min (D.T_V / 2) m with hT₀def
  have hT₀pos : 0 < T₀ := lt_min (half_pos hTV) hm
  have hT₀V : T₀ < D.T_V := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hTV)
  have hT₀F : T₀ < TF := lt_of_lt_of_le hT₀V hTVF
  have hF0 : F ⊆ Ici T₀ := hFm.trans (Ici_subset_Ici.2 (min_le_right _ _))
  obtain ⟨β₁, hβ₁_pos, hβ₁_half, hvac_neg₁⟩ := D.exists_small_beta_gVac_neg
  obtain ⟨β₂, hβ₂_pos, hβ₂_half, hβ₂_t0⟩ := FixedWeight.exists_beta0 D.w hT₀pos
  set β₀ : ℝ := min β₁ β₂ with hβ₀def
  have hβ₀ : 0 < β₀ := lt_min hβ₁_pos hβ₂_pos
  have hβ₀2 : β₀ ≤ 1 / 2 := (min_le_left _ _).trans hβ₁_half
  have hβ₀1 : β₀ < 1 := by linarith only [hβ₀2]
  have ht0_le : t0Star D.w β₀ ≤ T₀ := by
    rw [t0Star_eq_t0 hβ₀ hβ₀1]
    calc FixedWeight.t0 D.w β₀ ≤ FixedWeight.t0 D.w β₂ :=
          FixedWeight.t0_mono D.w hβ₀ (min_le_right _ _) (by linarith only [hβ₂_half])
      _ = t0Star D.w β₂ := (t0Star_eq_t0 hβ₂_pos (by linarith only [hβ₂_half])).symm
      _ ≤ T₀ := hβ₂_t0
  have hvac_neg : ∀ {β : ℝ}, 0 < β → β ≤ β₀ → D.gVac (thermalDiff D.w β) < 0 := fun hβ hle =>
    hvac_neg₁ hβ (hle.trans (min_le_left _ _))
  have hC₀ : 0 < D.dualC0D β₀ := D.dualC0D_pos hβ₀ hvac_neg
  have hm_ge_all : ∀ t : ℝ, T₀ ≤ t → wStar D.a β₀ t ≤ FixedWeight.hMaj D.w D.a β₀ t := fun t ht =>
    FixedWeight.wStar_le_hMaj D.hw D.ha_pos hβ₀ hβ₀1 ht0_le ht
  -- Decreasing closed sets `X_n = F ∪ [τ_n, ∞)` with `τ_n ↑ TF`
  let τ : ℕ → ℝ := fun n => TF - (TF - T₀) / (n + 2)
  have hτ0 : ∀ n, T₀ ≤ τ n := fun n => by
    have h1 : (TF - T₀) / (n + 2) ≤ TF - T₀ :=
      div_le_self (by linarith only [hT₀F]) (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this])
    show T₀ ≤ TF - (TF - T₀) / (n + 2); linarith only [h1]
  have hτlt : ∀ n, τ n < TF := fun n => by
    have h1 : 0 < (TF - T₀) / (n + 2) :=
      div_pos (by linarith only [hT₀F]) (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this])
    show TF - (TF - T₀) / (n + 2) < TF; linarith only [h1]
  have hτmono : Monotone τ := monotone_nat_of_le_succ fun n => by
    show TF - (TF - T₀) / (n + 2) ≤ TF - (TF - T₀) / ((n + 1 : ℕ) + 2)
    have h1 : (TF - T₀) / (((n + 1 : ℕ) : ℝ) + 2) ≤ (TF - T₀) / (n + 2) := by
      refine div_le_div_of_nonneg_left (by linarith only [hT₀F])
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this]) ?_
      push_cast; linarith only
    linarith only [h1]
  let X : ℕ → Set ℝ := fun n => F ∪ Ici (τ n)
  have hXc : ∀ n, IsClosed (X n) := fun n => hFc.isClosed.union isClosed_Ici
  have hXa : Antitone X := fun m n hmn => union_subset_union_right F (Ici_subset_Ici.2 (hτmono hmn))
  have hX0 : X 0 ⊆ Ici T₀ := union_subset hF0 (Ici_subset_Ici.2 (hτ0 0))
  have hinter : (⋂ n, X n) = F ∪ Ici TF := by
    ext t
    simp only [mem_iInter, mem_union, mem_Ici, X]
    constructor
    · intro h
      by_cases htF : t ∈ F
      · exact Or.inl htF
      · refine Or.inr ?_
        have hτt : ∀ n, τ n ≤ t := fun n => (h n).resolve_left htF
        have htend : Tendsto τ atTop (𝓝 TF) := by
          have h0 : Tendsto (fun n : ℕ => (TF - T₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        exact le_of_tendsto htend (Eventually.of_forall hτt)
    · rintro (htF | htT) n
      · exact Or.inl htF
      · exact Or.inr ((hτlt n).le.trans htT)
  -- Apply `farkas_separation`
  have hwpos : ∀ y : ℝ, 0 < wTilde D.a β₀ T₀ y := fun y => wTilde_pos D.ha_pos hβ₀ hT₀pos y
  obtain ⟨ν, _, hsupp, hbud, hmom⟩ := farkas_separation (Y := ℝ) (I := Ioi (0 : ℝ))
    (continuous_wTilde (β₀ := β₀) D.ha_pos hT₀pos) hwpos hC₀ hXc hXa
    (fun β => continuous_fTilde D.w T₀ β.1)
    (fun β ε hε => fTilde_decay (w := D.w) D.ha_pos hβ₀ hT₀pos β.2 hX0 ε hε)
    (a := fun β : Ioi (0 : ℝ) => -D.gVac (thermalDiff D.w β.1))
    (fun j u lam b hb hpos => by
      let l : ℝ →₀ ℝ := ∑ i ∈ u, Finsupp.single i.1 (lam i)
      have hl : ∀ β ∈ l.support, 0 < β := support_sum_single_pos_dom u lam
      let g : ℝ → ℝ := fun t => (∑ β ∈ l.support, l β * thermalDiff D.w β t) +
        b * FixedWeight.hMaj D.w D.a β₀ t
      have hg_tc : D.TestClass g :=
        D.testClass_add
          (D.testClass_sum l.support (fun β => l β) (fun β => thermalDiff D.w β)
            fun β hβ => D.thermalDiff_mem_TestClass (hl β hβ))
          (D.testClass_smul b (D.hMaj_mem_TestClass β₀))
      have hXj_sub : X j ⊆ Ici T₀ := (hXa (Nat.zero_le j)).trans hX0
      have hnn : ∀ t ∈ X j, 0 ≤ g t := fun t ht => by
        have htT : T₀ ≤ t := hXj_sub ht
        have ht0 : 0 ≤ t := hT₀pos.le.trans htT
        have hwpos' : 0 < wStar D.a β₀ t := wStar_pos D.ha_pos.le hβ₀ ht0
        have hmul := mul_nonneg (hpos t ht) hwpos'.le
        have hl_sum : (∑ β ∈ l.support, l β * thermalDiff D.w β t) =
            ∑ i ∈ u, lam i * thermalDiff D.w i.1 t :=
          finsupp_sum_single_mul_dom u lam (fun β => thermalDiff D.w β t)
        have hrhs_eq : (b + ∑ i ∈ u, lam i * (fTilde D.w T₀ i.1 t / wTilde D.a β₀ T₀ t)) *
              wStar D.a β₀ t =
            b * wStar D.a β₀ t + ∑ i ∈ u, lam i * thermalDiff D.w i.1 t := by
          rw [add_mul, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [wTilde_of_le htT, fTilde_of_le htT]; field_simp [hwpos'.ne']
        have hbw : b * wStar D.a β₀ t ≤ b * FixedWeight.hMaj D.w D.a β₀ t :=
          mul_le_mul_of_nonneg_left (hm_ge_all t htT) hb
        dsimp [g]; rw [hl_sum]; linarith only [hmul, hrhs_eq, hbw]
      -- Since `τ j < TF`, `g` cannot have `gVac > 0`
      have hvac_le : D.gVac g ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hmem : τ j ∈ D.constrainedGaps F :=
          ⟨lt_of_lt_of_le hT₀pos (hτ0 j), g, hg_tc, hgt, hnn⟩
        have hle : TF ≤ τ j := csInf_le ⟨0, fun t ht => ht.1.le⟩ hmem
        linarith only [hle, hτlt j]
      have hgvac_eq : D.gVac g = (∑ i ∈ u, lam i * D.gVac (thermalDiff D.w i.1)) - b * D.dualC0D β₀ := by
        dsimp [g]
        rw [D.gVac_add
            (D.testClass_sum l.support (fun β => l β) (fun β => thermalDiff D.w β)
              fun β hβ => D.thermalDiff_mem_TestClass (hl β hβ))
            (D.testClass_smul b (D.hMaj_mem_TestClass β₀)),
          D.gVac_sum_dom l.support (fun β => l β) (fun β => thermalDiff D.w β)
            fun β hβ => D.thermalDiff_mem_TestClass (hl β hβ),
          D.gVac_smul, finsupp_sum_single_mul_dom u lam (fun β => D.gVac (thermalDiff D.w β))]
        unfold dualC0D; ring
      have hsum_neg : (∑ i ∈ u, lam i * (-D.gVac (thermalDiff D.w i.1))) =
          -(∑ i ∈ u, lam i * D.gVac (thermalDiff D.w i.1)) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [hsum_neg]; linarith only [hvac_le, hgvac_eq])
  -- Package `ν` as a `D.CrossingMeasure`
  rw [hinter] at hsupp
  have hsubT : F ∪ Ici TF ⊆ Ici T₀ := union_subset hF0 (Ici_subset_Ici.2 hT₀F.le)
  have hIci_compl : ν (Ici T₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsubT) hsupp
  have haeT : ∀ᵐ t ∂ν, T₀ ≤ t := by
    have := measure_eq_zero_iff_ae_notMem.1 hIci_compl
    exact this.mono fun t ht => Set.notMem_compl_iff.1 ht
  have hIio : ν (Iio 0) = 0 :=
    measure_mono_null (fun t ht => by
      change ¬ T₀ ≤ t; linarith only [hT₀pos, mem_Iio.1 ht]) hIci_compl
  have hw_int : Integrable (wTilde D.a β₀ T₀) ν := by
    refine ⟨(continuous_wTilde (β₀ := β₀) D.ha_pos hT₀pos).aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ t, ‖wTilde D.a β₀ T₀ t‖ₑ ∂ν) = ∫⁻ t, ENNReal.ofReal (wTilde D.a β₀ T₀ t) ∂ν :=
      lintegral_congr_ae (Eventually.of_forall fun t => Real.eNorm_of_nonneg (hwpos t).le)
    unfold HasFiniteIntegral
    rw [heq]
    exact hbud.trans_lt ENNReal.ofReal_lt_top
  have hlap : ∀ {β : ℝ}, 0 < β → IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) ν := by
    intro β hβ
    obtain ⟨C, _, hC⟩ := exp_le_const_wStar (a := D.a) (β₀ := β₀) D.ha_pos.le hβ₀ hβ
    refine (hw_int.const_mul C).integrableOn.mono'
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * π * β * t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae haeT] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, wTilde_of_le ht]
    exact hC t (hT₀pos.le.trans ht)
  have hcross : ∀ {β : ℝ}, 0 < β →
      ∫ t in Ici (0 : ℝ), thermalDiff D.w β t ∂ν =
        ∫ t in Ioi (0 : ℝ), thermalDiff D.w β t * D.cardyDensity t := by
    intro β hβ
    have hIci_ae : ∀ᵐ t ∂ν, t ∈ Ici (0 : ℝ) := haeT.mono fun t ht => hT₀pos.le.trans ht
    rw [Measure.restrict_eq_self_of_ae_mem hIci_ae]
    have heq1 : ∫ t, thermalDiff D.w β t ∂ν = ∫ t, fTilde D.w T₀ β t ∂ν :=
      integral_congr_ae (haeT.mono fun t ht => (fTilde_of_le ht).symm)
    rw [heq1, (hmom ⟨β, hβ⟩).2]
    unfold gVac cardyDensity
    have heq2 : (fun t => thermalDiff D.w β t * (2 * π * D.cardyV t)) =
        fun t => (2 * π) * (thermalDiff D.w β t * D.cardyV t) := by ext t; ring
    rw [heq2, integral_const_mul]; ring
  exact ⟨⟨ν, hIio, hlap, hcross⟩, hsupp⟩

end DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_feasible_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_feasible_of_compact

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_crossingMeasure_at_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_crossingMeasure_at_threshold

end FormalResearch.ModularBootstrap.Duality
