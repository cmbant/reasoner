module

public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptVague
public import FormalResearch.ModularBootstrap.Duality.Primal.HbClusters

/-!
# Cardy--Jacobian asymptotics for common sources

The normalization in `dsl:d1-asym` uses the source amplitude at the tip.
The ratio to the trivial product cancels the Bessel exponential.
-/

@[expose] public section

open Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open Bessel Crossing FixedWeight Upper.Rigidity WeightAxioms
open FormalResearch.Special FormalResearch.SignUncertainty

lemma ShiftSource.continuous_ampl (src : ShiftSource) : Continuous src.ampl := by
  have heq : src.ampl = fun x : ℝ => (src.amplC (x : ℂ)).re := by
    funext x
    rw [src.amplC_ofReal, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp (src.amplC_entire.continuous.comp Complex.continuous_ofReal)

lemma sqrt_energy_tendsto_of_uAiry {c t : ℕ → ℝ} {z : ℝ} (hc : Tendsto c atTop atTop)
    (hu : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z)) :
    Tendsto (fun n => Real.sqrt (3 * t n / c n)) atTop (𝓝 xiStar) := by
  have h23 : Tendsto (fun n => (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
  have h : Tendsto (fun n => xiStar - uAiry (c n) (t n) * (c n) ^ (-(2 / 3 : ℝ)) / betaTip)
      atTop (𝓝 xiStar) := by
    simpa only [mul_zero, zero_div, sub_zero] using tendsto_const_nhds.sub ((hu.mul h23).div_const betaTip)
  refine h.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0] with n hn
  unfold uAiry
  rw [Real.rpow_neg hn.le]
  field_simp [betaTip_pos.ne', (Real.rpow_pos_of_pos hn (2 / 3 : ℝ)).ne']
  ring

/-- Asymptotic normalization of the source Cardy density times the Airy Jacobian,
as used in `dsl:d1-asym`. The charge is the charge of the common source. -/
theorem src_cardyV_mul_jAiry_asymp (C : CommonSource) {c t : ℕ → ℝ} {z : ℝ}
    (hc : Tendsto c atTop atTop)
    (hu : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 z)) :
    let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
      C.src.ampl xiStar / (Real.sqrt 3 * betaTip)
    let b := fun n => t n - xiBar * c n + cStar * z * (c n) ^ ((1 : ℝ) / 3)
    Tendsto (fun n => (2 * Real.pi * C.src.cardyV (c n / 12) (t n) * jAiry (c n) (t n)) /
      (amp * (c n) ^ (-(1 / 6 : ℝ)) *
        Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
          (2 * Real.pi * z / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
          (Real.pi / xiStar) * b n))) atTop (𝓝 1) := by
  intro amp b
  let x : ℕ → ℝ := fun n => Real.sqrt (3 * t n / c n)
  let D := fun n => (2 * x n) ^ (C.src.w - 1) * besselAs (c n * (2 * Real.pi * x n / 3))
  let V := fun n => C.src.cardyV (c n / 12) (t n)
  let V₀ := fun n => C.src.triv.cardyV (c n / 12) (t n)
  have hx : Tendsto x atTop (𝓝 xiStar) := sqrt_energy_tendsto_of_uAiry hc hu
  have hξ : ∀ᶠ n in atTop, xiStar / 2 ≤ x n :=
    hx.eventually (eventually_ge_nhds (half_lt_self xiStar_pos))
  have ht := eventually_pos_of_uAiry_tendsto hc hu
  have ht_eq : ∀ᶠ n in atTop, c n * x n ^ 2 / 3 = t n := by
    filter_upwards [hc.eventually_gt_atTop 0, ht] with n hcn htn
    dsimp only [x]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨⟨E, c₀, _, hsrc⟩, _, _, hA, _⟩ := pmix_weight_b C (half_pos xiStar_pos)
  obtain ⟨E₀, _, htriv⟩ := cardyV_asymptotic_real C.src.triv (half_pos xiStar_pos)
  have hdiff : Tendsto (fun n => V n / D n - C.src.ampl (x n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => E / c n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hc
    apply squeeze_zero_norm' _ h0
    filter_upwards [hξ, ht_eq, hc.eventually_ge_atTop c₀] with n hxn heq hcn
    rw [Real.norm_eq_abs]
    simpa only [heq, V, D] using hsrc hcn hxn
  have hV : Tendsto (fun n => V n / D n) atTop (𝓝 (C.src.ampl xiStar)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add (C.src.continuous_ampl.continuousAt.tendsto.comp hx)
  have hdiff₀ : Tendsto (fun n => V₀ n / D n - 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => E₀ / c n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hc
    apply squeeze_zero_norm' _ h0
    filter_upwards [hξ, ht_eq, hc.eventually_ge_atTop (max 1 (24 * C.src.triv.totalShift))]
      with n hxn heq hcn
    rw [Real.norm_eq_abs]
    have hw : C.src.triv.w = C.src.w := rfl
    simpa only [heq, V₀, D, hw, ShiftSource.triv, trivialProductProblem_nullPoly] using htriv hcn hxn
  have hV₀ : Tendsto (fun n => V₀ n / D n) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hdiff₀.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hratio : Tendsto (fun n => V n / V₀ n) atTop (𝓝 (C.src.ampl xiStar)) := by
    have h : Tendsto (fun n => (V n / D n) / (V₀ n / D n)) atTop (𝓝 (C.src.ampl xiStar)) := by
      have h := hV.div hV₀ one_ne_zero
      change Tendsto (fun n => (V n / D n) / (V₀ n / D n)) atTop (𝓝 (C.src.ampl xiStar / 1)) at h
      simpa only [div_one] using h
    refine h.congr' ?_
    filter_upwards [hξ, hc.eventually_gt_atTop 0] with n hxn hcn
    have hxpos := (half_pos xiStar_pos).trans_le hxn
    have hD : D n ≠ 0 := by
      dsimp only [D]
      have hpos := besselAs_pos (show 0 < c n * (2 * Real.pi * x n / 3) by positivity)
      positivity
    exact div_div_div_cancel_right₀ hD _ _
  let A := C.src.ampl xiStar
  have htriv := cardyV_mul_jAiry_asymp C.src.triv hc hu
  simp only [ShiftSource.triv, trivialProductProblem_nullPoly, mul_one] at htriv
  have h := (hratio.div_const A).mul htriv
  rw [div_self hA.ne', mul_one] at h
  refine h.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0, ht] with n hcn htn
  have hV₀_ne := (C.src.triv.cardyV_pos
    (show C.src.triv.totalShift ≤ c n / 12 by simpa using (div_nonneg hcn.le (by norm_num : (0 : ℝ) ≤ 12))) htn).ne'
  dsimp only [V, V₀, A, amp, b, ShiftSource.triv]
  have hs : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hc16 := (Real.rpow_pos_of_pos hcn (-(1 / 6 : ℝ))).ne'
  have hw : (2 * xiStar) ^ (C.src.w - 1) ≠ 0 := by have := xiStar_pos; positivity
  have hξs : Real.sqrt xiStar ≠ 0 := (Real.sqrt_pos_of_pos xiStar_pos).ne'
  have hweight : (trivialProductProblem C.src.w C.src.hw).w = C.src.w := rfl
  rw [hweight]
  field_simp [hV₀_ne, hA.ne', hs.ne', betaTip_pos.ne', hc16, hw, hξs]

/-- The Airy terminal specialization of the source Cardy--Jacobian factor.
The exponent uses the physical offset from `TStar`, as in `dsl:d1-asym`. -/
lemma src_airy_cardyV_mul_jAiry_asymp (C : CommonSource) {c t : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hu : Tendsto (fun n => uAiry (c n) (t n)) atTop (𝓝 (airyZero 1))) :
    let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
      C.src.ampl xiStar / (Real.sqrt 3 * betaTip)
    Tendsto (fun n => (2 * Real.pi * C.src.cardyV (c n / 12) (t n) * jAiry (c n) (t n)) /
      (amp * ((c n) ^ (-(1 / 6 : ℝ)) *
        Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
          (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
          (Real.pi / xiStar) * (t n - TStar (c n)))))) atTop (𝓝 1) := by
  intro amp
  have h := src_cardyV_mul_jAiry_asymp C hc hu
  dsimp only at h
  have hcoef : cStar * airyZero 1 = -Aopt := by
    unfold Aopt
    rw [abs_of_neg (airyZero_neg 1)]
    ring
  rw [hcoef] at h
  have hsign : (2 * Real.pi * |airyZero 1| / (3 * betaTip)) =
      -(2 * Real.pi * airyZero 1 / (3 * betaTip)) := by
    rw [abs_of_neg (airyZero_neg 1)]
    ring
  refine h.congr (fun n => ?_)
  dsimp only [amp, TStar]
  rw [hsign, ← mul_assoc]
  congr 3
  ring

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_cardyV_mul_jAiry_asymp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_cardyV_mul_jAiry_asymp

end FormalResearch.ModularBootstrap.Mixtures
