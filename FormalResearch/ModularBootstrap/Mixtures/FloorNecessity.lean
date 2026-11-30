module

public import FormalResearch.ModularBootstrap.Mixtures.CommonSource

/-!
# PM-S0 necessity: the uniform Cardy floor forces `λ({0}) > 0` and `A > 0`
(`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`, necessity half)

For an atomic signed shift source `src` (`ShiftSource`) and floor data `F` (`FloorData`): if the floor
`V_a ≥ d V_{w,Q₀}(a)` of `ds:source-floor` holds at **one** admissible charge `a` (`F.At a`), then

* `A(x) ≥ d Q₀(e^{-4π x})` for every `x > 0` (`FloorData.At.ampl_ge`), by integrating the floor against
  the kernel `e^{-2πβt}` and the Laplace identity `ShiftSource.cardyV_laplace` at `β = 1/(2x)`, where
  `srcFun a (2x) = e^{4π a x} A(x)` (`ShiftSource.srcFun_two_mul`);
* `λ({0}) ≥ d` (`FloorData.At.zeroMass_ge`), letting `x → ∞` (`ShiftSource.tendsto_ampl_atTop`);
* hence `λ({0}) > 0` and `A(x) > 0` for `x > 0` (`FloorData.At.criterion`), the criterion
  `(ds:uniform-floor)`.

Scope: atomic `λ` (finite family of atoms). The compact signed measure of the paper is not covered.
`λ({0})` is `ShiftSource.zeroMass`, the total coefficient of the atoms at shift `0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.Crossing

namespace ShiftSource

variable (src : ShiftSource)

/-- `λ({0})`: the total coefficient of the atoms at shift `0`. -/
noncomputable def zeroMass : ℝ := ∑ j ∈ Finset.univ.filter fun j => src.shift j = 0, src.coef j

/-- `srcFun a (2x) = e^{4π a x} A(x)`. -/
lemma srcFun_two_mul (a x : ℝ) : src.srcFun a (2 * x) = Real.exp (4 * π * a * x) * src.ampl x := by
  unfold srcFun ampl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Real.exp (2 * π * (a - src.shift j) * (2 * x)) =
      Real.exp (4 * π * a * x) * Real.exp (-4 * π * src.shift j * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- `A(x) → λ({0})` as `x → ∞`. -/
lemma tendsto_ampl_atTop : Tendsto src.ampl atTop (𝓝 src.zeroMass) := by
  have hz : src.zeroMass = ∑ j, (if src.shift j = 0 then src.coef j else 0) := by
    unfold zeroMass; rw [Finset.sum_filter]
  rw [hz]
  unfold ampl
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases h0 : src.shift j = 0
  · simp [h0]
  · have hpos : 0 < src.shift j := lt_of_le_of_ne (src.hshift j) (Ne.symm h0)
    simp only [h0, ite_false]
    have h1 : Tendsto (fun x : ℝ => -4 * π * src.shift j * x) atTop atBot := by
      have hneg : -4 * π * src.shift j < 0 := by
        have := mul_pos Real.pi_pos hpos; linarith
      exact tendsto_id.const_mul_atTop_of_neg hneg
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (src.coef j)
    simpa using this

end ShiftSource

/-- `Q₀(q) = ∏_l (1 - q^{μ_l}) > 0` on `(0, 1)`. -/
lemma nullPoly_pos_of_lt_one (prob : FixedWeightProblem) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : 0 < prob.nullPoly q := by
  unfold FixedWeightProblem.nullPoly
  refine Finset.prod_pos fun l _ => ?_
  have : q ^ prob.μ l < 1 := Real.rpow_lt_one hq0.le hq1 (prob.hμ l)
  linarith

namespace FloorData

variable {src : ShiftSource} {F : FloorData src}

/-- `Q₀(e^{-4π x}) → 1` as `x → ∞`. -/
lemma tendsto_nullPoly_atTop :
    Tendsto (fun x : ℝ => F.prob.nullPoly (Real.exp (-4 * π * x))) atTop (𝓝 1) := by
  unfold FixedWeightProblem.nullPoly
  have key : Tendsto (fun x : ℝ => ∏ l : Fin F.prob.m, (1 - Real.exp (-4 * π * x) ^ F.prob.μ l))
      atTop (𝓝 (∏ _l : Fin F.prob.m, (1 - (0 : ℝ)))) := by
    refine tendsto_finsetProd _ fun l _ => ?_
    refine Filter.Tendsto.const_sub (1 : ℝ) ?_
    have hμ : 0 < F.prob.μ l := F.hμ l
    have h1 : Tendsto (fun x : ℝ => -4 * π * F.prob.μ l * x) atTop atBot := by
      have hneg : -4 * π * F.prob.μ l < 0 := by
        have := mul_pos Real.pi_pos hμ; linarith
      exact tendsto_id.const_mul_atTop_of_neg hneg
    refine (Real.tendsto_exp_atBot.comp h1).congr fun x => ?_
    simp only [Function.comp]
    rw [← Real.exp_mul]; congr 1; ring
  simpa using key

end FloorData

namespace FloorData.At

variable {src : ShiftSource} {F : FloorData src} {a : ℝ}

/-- **PM-S0 necessity (pointwise amplitude comparison)** (`pmix:floor-criterion`): if the floor holds at
one admissible charge `a`, then `A(x) ≥ d Q₀(e^{-4π x})` for every `x > 0`. -/
theorem ampl_ge (h : F.At a) {x : ℝ} (hx : 0 < x) :
    F.d * F.prob.nullPoly (Real.exp (-4 * π * x)) ≤ src.ampl x := by
  set P : ShiftSource := ShiftSource.ofProblem F.prob with hP
  set β : ℝ := (2 * x)⁻¹ with hβdef
  have hβ : 0 < β := inv_pos.mpr (by linarith)
  have hβinv : β⁻¹ = 2 * x := by rw [hβdef, inv_inv]
  obtain ⟨hI1, hL1⟩ := src.cardyV_laplace a hβ
  obtain ⟨hI0, hL0⟩ := P.cardyV_laplace a hβ
  have hmono : F.d * ∫ t in Ioi (0 : ℝ), P.cardyV a t * Real.exp (-2 * π * β * t) ≤
      ∫ t in Ioi (0 : ℝ), src.cardyV a t * Real.exp (-2 * π * β * t) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hI0.const_mul F.d) hI1 measurableSet_Ioi fun t ht => ?_
    have h1 : F.d * P.cardyV a t ≤ src.cardyV a t := h.floor t ht
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * π * β * t)).le
    calc F.d * (P.cardyV a t * Real.exp (-2 * π * β * t))
        = F.d * P.cardyV a t * Real.exp (-2 * π * β * t) := by ring
      _ ≤ _ := h2
  have h2 := mul_le_mul_of_nonneg_left hmono Real.two_pi_pos.le
  rw [mul_left_comm, hL0, hL1, hβinv, P.srcFun_two_mul, src.srcFun_two_mul] at h2
  have hP' : P.ampl x = F.prob.nullPoly (Real.exp (-4 * π * x)) := ofProblem_ampl F.prob x
  rw [hP'] at h2
  have hpos : 0 < β ^ (-(src.w : ℝ)) * Real.exp (4 * π * a * x) :=
    mul_pos (Real.rpow_pos_of_pos hβ _) (Real.exp_pos _)
  have hw : P.w = src.w := rfl
  rw [hw] at h2
  refine le_of_mul_le_mul_left ?_ hpos
  calc β ^ (-(src.w : ℝ)) * Real.exp (4 * π * a * x) *
        (F.d * F.prob.nullPoly (Real.exp (-4 * π * x)))
      = F.d * (β ^ (-(src.w : ℝ)) * (Real.exp (4 * π * a * x) *
          F.prob.nullPoly (Real.exp (-4 * π * x)))) := by ring
    _ ≤ β ^ (-(src.w : ℝ)) * (Real.exp (4 * π * a * x) * src.ampl x) := h2
    _ = _ := by ring

/-- **PM-S0 necessity (atom at zero)**: `λ({0}) ≥ d`. -/
theorem zeroMass_ge (h : F.At a) : F.d ≤ src.zeroMass := by
  have h1 : Tendsto (fun x : ℝ => F.d * F.prob.nullPoly (Real.exp (-4 * π * x))) atTop
      (𝓝 (F.d * 1)) := tendsto_nullPoly_atTop.const_mul F.d
  have h2 := le_of_tendsto_of_tendsto h1 src.tendsto_ampl_atTop
    (eventually_atTop.mpr ⟨1, fun x hx => h.ampl_ge (by linarith)⟩)
  simpa using h2

/-- **PM-S0 necessity** (`pmix:floor-criterion`, `(ds:uniform-floor)`): if the floor holds at one admissible
charge, then `λ({0}) > 0` and `A(x) > 0` for all `x > 0`. -/
theorem criterion (h : F.At a) : 0 < src.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < src.ampl x :=
  ⟨lt_of_lt_of_le F.hd h.zeroMass_ge, fun x hx =>
    lt_of_lt_of_le (mul_pos F.hd (nullPoly_pos_of_lt_one F.prob (Real.exp_pos _) (by
      rw [Real.exp_lt_one_iff]; have := mul_pos Real.pi_pos hx; linarith))) (h.ampl_ge hx)⟩

end FloorData.At

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorData.At.ampl_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorData.At.ampl_ge

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorData.At.zeroMass_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorData.At.zeroMass_ge

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorData.At.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorData.At.criterion

end FormalResearch.ModularBootstrap.Mixtures
