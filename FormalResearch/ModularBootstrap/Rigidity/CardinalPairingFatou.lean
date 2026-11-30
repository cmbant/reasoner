module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Fatou step of the cardinal-series extension (PM-3A, Step 5)

`sq_integral_of_cauchy_pointwise`: if continuous `g_l → f` pointwise `ν`-a.e., `g_l² ∈ L¹(ν)`, the sequence is
`L²(ν)`-Cauchy in the explicit sense `∫ (g_l - g_j)² dν ≤ ε_l + ε_j` with `ε → 0`, and `∫ g_l² dν → σ`, then
`f² ∈ L¹(ν)` and `∫ f² dν = σ`.  Only Fatou's lemma on `|g_j - g_l|²` and the elementary inequality
`a² ≤ (1+t) b² + (1+1/t)(a-b)²` are used (no `L²(ν)` space).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

lemma sq_le_add_sq_aux {a b t : ℝ} (ht : 0 < t) :
    a ^ 2 ≤ (1 + t) * b ^ 2 + (1 + 1 / t) * (a - b) ^ 2 := by
  have h : 0 ≤ (1 / t) * (t * b - (a - b)) ^ 2 := by positivity
  have h2 : (1 / t) * (t * b - (a - b)) ^ 2 = t * b ^ 2 - 2 * b * (a - b) + (1 / t) * (a - b) ^ 2 := by
    field_simp
    ring
  nlinarith

theorem sq_integral_of_cauchy_pointwise {ν : Measure ℝ} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hgc : ∀ l, Continuous (g l)) (hf : Continuous f)
    (hlim : ∀ᵐ u ∂ν, Tendsto (fun l => g l u) atTop (𝓝 (f u)))
    (hint : ∀ l, Integrable (fun u => (g l u) ^ 2) ν) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hcauchy : ∀ l j, ∫ u, (g l u - g j u) ^ 2 ∂ν ≤ ε l + ε j)
    {σ : ℝ} (hσ : Tendsto (fun l => ∫ u, (g l u) ^ 2 ∂ν) atTop (𝓝 σ)) :
    Integrable (fun u => (f u) ^ 2) ν ∧ ∫ u, (f u) ^ 2 ∂ν = σ := by
  have hdiffint : ∀ l j, Integrable (fun u => (g l u - g j u) ^ 2) ν := fun l j => by
    refine Integrable.mono' (((hint l).add (hint j)).const_mul 2)
      (((hgc l).sub (hgc j)).pow 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (g l u + g j u)]
  have hε0 : ∀ l, 0 ≤ ε l := fun l => by
    have := hcauchy l l
    simp at this; linarith
  -- Fatou for each `l`
  have hfat : ∀ l, ∫⁻ u, ENNReal.ofReal ((f u - g l u) ^ 2) ∂ν ≤ ENNReal.ofReal (ε l) := fun l => by
    have hF := lintegral_liminf_le (μ := ν) (u := (atTop : Filter ℕ)) (f := fun j u => ENNReal.ofReal ((g j u - g l u) ^ 2))
      (fun j => (((hgc j).sub (hgc l)).pow 2).measurable.ennreal_ofReal)
    have hpt : ∀ᵐ u ∂ν, Filter.liminf (fun j => ENNReal.ofReal ((g j u - g l u) ^ 2)) atTop =
        ENNReal.ofReal ((f u - g l u) ^ 2) := by
      filter_upwards [hlim] with u hu
      have hT : Tendsto (fun j => ENNReal.ofReal ((g j u - g l u) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((f u - g l u) ^ 2))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (((hu.sub_const _).pow 2))
      exact hT.liminf_eq
    rw [lintegral_congr_ae hpt] at hF
    refine hF.trans ?_
    have hle : ∀ j, ∫⁻ u, ENNReal.ofReal ((g j u - g l u) ^ 2) ∂ν ≤ ENNReal.ofReal (ε j + ε l) := fun j => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hdiffint j l)
        (Eventually.of_forall fun u => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hcauchy j l)
    have htend : Tendsto (fun j => ENNReal.ofReal (ε j + ε l)) atTop (𝓝 (ENNReal.ofReal (ε l))) := by
      have : Tendsto (fun j => ε j + ε l) atTop (𝓝 (0 + ε l)) := hε.add_const _
      rw [zero_add] at this
      exact (ENNReal.continuous_ofReal.tendsto _).comp this
    calc Filter.liminf (fun j => ∫⁻ u, ENNReal.ofReal ((g j u - g l u) ^ 2) ∂ν) atTop
        ≤ Filter.liminf (fun j => ENNReal.ofReal (ε j + ε l)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hle)
      _ = ENNReal.ofReal (ε l) := htend.liminf_eq
  have hdI : ∀ l, Integrable (fun u => (f u - g l u) ^ 2) ν ∧ ∫ u, (f u - g l u) ^ 2 ∂ν ≤ ε l := fun l => by
    have hm : AEStronglyMeasurable (fun u => (f u - g l u) ^ 2) ν :=
      ((hf.sub (hgc l)).pow 2).aestronglyMeasurable
    have hI : Integrable (fun u => (f u - g l u) ^ 2) ν := by
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => sq_nonneg _)]
      exact (hfat l).trans_lt ENNReal.ofReal_lt_top
    refine ⟨hI, ?_⟩
    have h := hfat l
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun u => sq_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hε0 l)).1 h
  -- integrability of `f²`
  have hfint : Integrable (fun u => (f u) ^ 2) ν := by
    refine Integrable.mono' ((((hdI 0).1).add (hint 0)).const_mul 2) (hf.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f u - 2 * g 0 u)]
  refine ⟨hfint, ?_⟩
  set I : ℝ := ∫ u, (f u) ^ 2 ∂ν with hI
  have hσ0 : 0 ≤ σ := ge_of_tendsto hσ (Eventually.of_forall fun l => integral_nonneg fun u => sq_nonneg _)
  have hI0 : 0 ≤ I := integral_nonneg fun u => sq_nonneg _
  -- `I ≤ (1 + t) σ`
  have h1 : ∀ t : ℝ, 0 < t → I ≤ (1 + t) * σ := fun t ht => by
    have hb : ∀ l, I ≤ (1 + t) * ∫ u, (g l u) ^ 2 ∂ν + (1 + 1 / t) * ε l := fun l => by
      have e1 : Integrable (fun u => (1 + t) * g l u ^ 2) ν := (hint l).const_mul _
      have e2 : Integrable (fun u => (1 + 1 / t) * (f u - g l u) ^ 2) ν := ((hdI l).1).const_mul _
      have := integral_mono hfint (e1.add e2) (fun u => sq_le_add_sq_aux ht)
      simp only [Pi.add_apply] at this
      rw [integral_add e1 e2, integral_const_mul, integral_const_mul] at this
      have h2 := (hdI l).2
      nlinarith [one_div_pos.2 ht]
    have hlim' : Tendsto (fun l => (1 + t) * ∫ u, (g l u) ^ 2 ∂ν + (1 + 1 / t) * ε l) atTop
        (𝓝 ((1 + t) * σ + (1 + 1 / t) * 0)) := (hσ.const_mul _).add (hε.const_mul _)
    rw [mul_zero, add_zero] at hlim'
    exact ge_of_tendsto hlim' (Eventually.of_forall hb)
  have h2 : ∀ t : ℝ, 0 < t → σ ≤ (1 + t) * I := fun t ht => by
    have hb : ∀ l, ∫ u, (g l u) ^ 2 ∂ν ≤ (1 + t) * I + (1 + 1 / t) * ε l := fun l => by
      have e1 : Integrable (fun u => (1 + t) * f u ^ 2) ν := hfint.const_mul _
      have e2 : Integrable (fun u => (1 + 1 / t) * (f u - g l u) ^ 2) ν := ((hdI l).1).const_mul _
      have := integral_mono (hint l) (e1.add e2)
        (fun u => by
          have := sq_le_add_sq_aux (a := g l u) (b := f u) ht
          rw [show (g l u - f u) ^ 2 = (f u - g l u) ^ 2 by ring] at this
          simpa only [Pi.add_apply] using this)
      simp only [Pi.add_apply] at this
      rw [integral_add e1 e2, integral_const_mul, integral_const_mul] at this
      have h2 := (hdI l).2
      nlinarith [one_div_pos.2 ht]
    have hlim' : Tendsto (fun l => (1 + t) * I + (1 + 1 / t) * ε l) atTop
        (𝓝 ((1 + t) * I + (1 + 1 / t) * 0)) := tendsto_const_nhds.add (hε.const_mul _)
    rw [mul_zero, add_zero] at hlim'
    exact le_of_tendsto_of_tendsto hσ hlim' (Eventually.of_forall hb)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := h1 (δ / (σ + 1)) (by positivity)
    have h3 : δ / (σ + 1) * σ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := h2 (δ / (I + 1)) (by positivity)
    have h3 : δ / (I + 1) * I ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.sq_integral_of_cauchy_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sq_integral_of_cauchy_pointwise

end FormalResearch.ModularBootstrap.Rigidity
