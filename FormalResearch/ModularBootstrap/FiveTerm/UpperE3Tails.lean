module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Edge

/-!
# Integrability, closing tails and edge reflection of the saddle integrand (`E3`, `cts:SDV-upper`)

Generic hypotheses-to-hypotheses lemmas for `slit_two_saddle`: an exponentially decaying amplitude gives integrability on the
edge, vanishing of the closing vertical segments, and the edge reflection of `saddleIntegrand` from `A(-b̄) = i conj A(b)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.FiveTerm

lemma integrable_exp_neg_abs : Integrable (fun v : ℝ => Real.exp (-|v|)) volume := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-|v|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).congr_fun
      (fun v hv => ?_) measurableSet_Iic
    rw [mem_Iic] at hv
    rw [abs_of_nonpos hv]
    show Real.exp (1 * v) = _
    rw [one_mul, neg_neg]
  have h2 : IntegrableOn (fun v : ℝ => Real.exp (-|v|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0).congr_fun
      (fun v hv => ?_) measurableSet_Ioi
    rw [mem_Ioi] at hv
    rw [abs_of_pos hv]
    show Real.exp (-1 * v) = _
    rw [neg_one_mul]
  have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := by ext v; simp
  rw [← integrableOn_univ, huniv]
  exact h1.union h2

/-- `Re φ_x` is bounded above on the strip below the edge. -/
lemma phiX_re_strip_le {δ C₃ C₄ : ℝ} {Φ₀ : ℂ → ℂ} (hδ0 : 0 < δ) (hΦ : EdgePhaseData δ C₃ C₄ Φ₀)
    {x : ℝ} (hx : xiStar < x) (v t : ℝ) (ht1 : 1 / 2 - δ ≤ t) (ht2 : t ≤ 1 / 2) :
    (phiX Φ₀ x ((v : ℂ) + (t : ℂ) * Complex.I)).re ≤ (4 * Real.pi / 3) * δ * x + C₃ * δ ^ 3 / 6 := by
  let u : ℝ := t - 1 / 2
  have hu_abs : |u| ≤ δ := by dsimp [u]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht_Tay := phiX_re_normal_taylor hΦ hδ0.le x v u hu_abs
  have heq_pt : (v : ℂ) + Complex.I * ((1 / 2 + u : ℝ) : ℂ) = (v : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [u]
  rw [heq_pt] at ht_Tay
  have ht_le := (abs_le.mp ht_Tay).2
  have hF_pos : 0 < edgeF v := by
    unfold edgeF
    exact div_pos (Real.arsinh_pos_iff.mpr (Real.cosh_pos _)) Real.pi_pos
  have hu_nonpos : u ≤ 0 := by dsimp [u]; linarith
  have h1 : (4 * Real.pi / 3) * u * (edgeF v - x) ≤ (4 * Real.pi / 3) * δ * x := by
    have hFu : u * edgeF v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu_nonpos hF_pos.le
    have hx_pos : 0 < x := lt_trans xiStar_pos hx
    have hneg : -u ≤ δ := by linarith [(abs_le.mp hu_abs).1]
    calc (4 * Real.pi / 3) * u * (edgeF v - x)
        = (4 * Real.pi / 3) * (u * edgeF v) + (4 * Real.pi / 3) * (-u) * x := by ring
      _ ≤ 0 + (4 * Real.pi / 3) * δ * x := by
          refine add_le_add (mul_nonpos_of_nonneg_of_nonpos (by positivity) hFu) ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hneg (by positivity)) hx_pos.le
      _ = (4 * Real.pi / 3) * δ * x := zero_add _
  have h2 : C₃ * |u| ^ 3 / 6 ≤ C₃ * δ ^ 3 / 6 := by
    have hC₃_nn : 0 ≤ C₃ := (norm_nonneg _).trans (hΦ.deriv3_bound (bX x) (bX_mem_edgeStrip hδ0.le x))
    gcongr
  linarith

/-- Vanishing of the closing vertical segment from an exponential bound. -/
lemma vert_tendsto {f : ℂ → ℂ} {u₀ E : ℝ} (hu₀ : 0 ≤ u₀)
    (hbd : ∀ R t : ℝ, 0 ≤ R → 1 / 2 - u₀ ≤ t → t ≤ 1 / 2 → ‖f ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ E * Real.exp (-R)) :
    Tendsto (fun R : ℝ => ∫ t in (1 / 2 - u₀ : ℝ)..(1 / 2), f ((R : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hE : Tendsto (fun R : ℝ => (E * Real.exp (-R)) * |(1 / 2 : ℝ) - (1 / 2 - u₀)|) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using (this.const_mul E).mul_const |(1 / 2 : ℝ) - (1 / 2 - u₀)|
  refine squeeze_zero_norm' ?_ hE
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
  rw [Set.uIoc_of_le (by linarith)] at ht
  exact hbd R t hR ht.1.le ht.2

lemma saddleIntegrand_reflect {Φ₀ : ℂ → ℂ} {δ C₃ C₄ : ℝ} {A : ℂ → ℂ} {x n : ℝ}
    (_hΦ : EdgePhaseData δ C₃ C₄ Φ₀) (hΦe : ∀ v : ℝ, phiX Φ₀ x ((-v : ℂ) + Complex.I / 2) =
      starRingEnd ℂ (phiX Φ₀ x ((v : ℂ) + Complex.I / 2)))
    (hA : ∀ v : ℝ, A ((-v : ℂ) + Complex.I / 2) = Complex.I * starRingEnd ℂ (A ((v : ℂ) + Complex.I / 2)))
    (v : ℝ) :
    saddleIntegrand Φ₀ x n A ((-v : ℂ) + Complex.I / 2) =
      starRingEnd ℂ (saddleIntegrand Φ₀ x n A ((v : ℂ) + Complex.I / 2)) := by
  unfold saddleIntegrand
  rw [hA v, hΦe v]
  have e1 : starRingEnd ℂ (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) =
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * Complex.I := by
    calc starRingEnd ℂ (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)))
        = Complex.exp (-Complex.I * (Real.pi / 4 : ℂ) + (Real.pi / 2 : ℂ) * Complex.I) := by
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_neg, Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat]
          ring
      _ = Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) :=
          Complex.exp_add _ _
      _ = _ := by rw [Complex.exp_pi_div_two_mul_I]
  have hn : starRingEnd ℂ (Complex.exp ((n : ℂ) * phiX Φ₀ x ((v : ℂ) + Complex.I / 2))) =
      Complex.exp ((n : ℂ) * starRingEnd ℂ (phiX Φ₀ x ((v : ℂ) + Complex.I / 2))) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  rw [map_mul, map_mul, e1, hn]
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
