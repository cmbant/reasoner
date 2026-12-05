module

public import FormalResearch.ModularBootstrap.Mixtures.PmixJets

/-!
# `ctu:table` (Corollary ctu.6), part 1: the shift-chart blocks and their integrals

Source: `CFT/modular_bootstrap/paper/constant_term_universality.tex`, Lemma `ctu:piece4` and Corollary `ctu:table`.

With `q = qChart t = √(1+t²)`, `a = √q`, `b = √(1+q)` and `r = rr t = t/(1+q)` (the paper's `r = tanh(u/2)` for
`t = sinh u`), the integrands `ℓ_μ` (`μ ∈ {1/2, 1, 2, 3}`) of `I₁`, `I₃` (`ctu:IA13`) are linear combinations
of the blocks

* `bl2 = q⁻²`, `bl1 = 1/(q(1+q))`, `blLam λ = 1/(q(q+λ))` (`0 < λ < 1`) and `blRad = 1/(a³b)`.

Each block `f` is `Good`: `f` and `T f := (f - f 0)/t²` are integrable on `(0,∞)`, with the integrals recorded in
`Good f v₁ v₃`.  All are proved by explicit antiderivatives (`r`, `arctan`, `arsinh r`) or by pointwise partial fractions.
Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTable

/-! ### The dictionary `t ↦ (q, a, b, r)` -/

/-- `r(t) = t/(1+q(t))`. -/
noncomputable def rr (t : ℝ) : ℝ := t / (1 + qChart t)

lemma rr_zero : rr 0 = 0 := by simp [rr]

lemma rr_hasDerivAt (t : ℝ) : HasDerivAt rr (1 / (qChart t * (1 + qChart t))) t := by
  have hq := qChart_hasDerivAt t
  have hqp := qChart_pos t
  have h1q : 0 < 1 + qChart t := by linarith
  have h0 := (hasDerivAt_id t).div (hq.const_add 1) h1q.ne'
  have h2 := qChart_sq t
  have e : (1 * (1 + qChart t) - id t * (t / qChart t)) / (1 + qChart t) ^ 2 =
      1 / (qChart t * (1 + qChart t)) := by
    simp only [id]
    field_simp
    nlinarith [h2]
  exact h0.congr_deriv e

lemma rr_sq (t : ℝ) : rr t ^ 2 = (qChart t - 1) / (qChart t + 1) := by
  have hqp := qChart_pos t
  have h2 := qChart_sq t
  unfold rr
  field_simp
  nlinarith [h2]

lemma rr_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rr t := by
  unfold rr; have := qChart_pos t; positivity

lemma rr_lt_one (t : ℝ) : rr t < 1 := by
  have hqp := qChart_pos t
  have h2 := qChart_sq t
  have : rr t ^ 2 < 1 := by
    rw [rr_sq, div_lt_one (by linarith)]; linarith
  nlinarith [sq_nonneg (rr t - 1), sq_nonneg (rr t + 1)]

lemma tendsto_rr : Tendsto rr atTop (𝓝 1) := by
  have h1 := (Real.continuous_sinh.tendsto (Real.pi * Real.sqrt 2 * (xiStar / Real.sqrt 2))).comp
    (tendsto_shiftPrim.const_mul (π * Real.sqrt 2))
  have hv : Real.pi * Real.sqrt 2 * (xiStar / Real.sqrt 2) = Real.arsinh 1 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    unfold xiStar; field_simp
  rw [hv, Real.sinh_arsinh] at h1
  refine h1.congr fun t => ?_
  simp only [Function.comp, shiftPrim, rr]
  have : Real.pi * Real.sqrt 2 ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ this, Real.sinh_arsinh]

/-! ### FTC on `(0,∞)` -/

/-- Fundamental theorem on `(0,∞)` for a nonnegative derivative: integrability and the value. -/
lemma ioi_prim {f F : ℝ → ℝ} {L : ℝ} (hc : ContinuousWithinAt F (Ici 0) 0)
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (f t) t) (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    (hF : Tendsto F atTop (𝓝 L)) :
    IntegrableOn f (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), f t = L - F 0 := by
  have hint : IntegrableOn f (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg hc hd hnn hF
  exact ⟨hint, integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint hF⟩

/-- The same for a nonpositive derivative. -/
lemma ioi_prim_nonpos {f F : ℝ → ℝ} {L : ℝ} (hc : ContinuousWithinAt F (Ici 0) 0)
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (f t) t) (hnn : ∀ t ∈ Ioi (0 : ℝ), f t ≤ 0)
    (hF : Tendsto F atTop (𝓝 L)) :
    IntegrableOn f (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), f t = L - F 0 := by
  have hc' : ContinuousWithinAt (fun t => -F t) (Ici 0) 0 := hc.neg
  have hd' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -F t) (-f t) t := fun t ht => (hd t ht).neg
  obtain ⟨h1, h2⟩ := ioi_prim hc' hd' (fun t ht => neg_nonneg.2 (hnn t ht)) hF.neg
  refine ⟨by simpa using h1.neg, ?_⟩
  have : ∫ t in Ioi (0 : ℝ), f t = -∫ t in Ioi (0 : ℝ), -f t := by
    rw [integral_neg, neg_neg]
  rw [this, h2]; ring

/-! ### `Good` blocks -/

/-- The `I₃`-integrand `T f (t) = (f t - f 0)/t²`. -/
noncomputable def T (f : ℝ → ℝ) (t : ℝ) : ℝ := (f t - f 0) / t ^ 2

/-- `f` and `T f` are integrable on `(0,∞)` with integrals `v₁`, `v₃`. -/
def Good (f : ℝ → ℝ) (v1 v3 : ℝ) : Prop :=
  IntegrableOn f (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), f t = v1 ∧
    IntegrableOn (T f) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), T f t = v3

lemma Good.add {f g : ℝ → ℝ} {a1 a3 b1 b3 : ℝ} (hf : Good f a1 a3) (hg : Good g b1 b3) :
    Good (fun t => f t + g t) (a1 + b1) (a3 + b3) := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have e : T (fun t => f t + g t) = fun t => T f t + T g t := by
    funext t; simp only [T]; ring
  refine ⟨f1.add g1, ?_, by rw [e]; exact f3.add g3, ?_⟩
  · rw [integral_add f1 g1, f2, g2]
  · rw [e, integral_add f3 g3, f4, g4]

lemma Good.smul {f : ℝ → ℝ} {a1 a3 : ℝ} (c : ℝ) (hf : Good f a1 a3) :
    Good (fun t => c * f t) (c * a1) (c * a3) := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have e : T (fun t => c * f t) = fun t => c * T f t := by
    funext t; simp only [T]; ring
  refine ⟨f1.const_mul c, ?_, by rw [e]; exact f3.const_mul c, ?_⟩
  · rw [integral_const_mul, f2]
  · rw [e, integral_const_mul, f4]

lemma Good.sub {f g : ℝ → ℝ} {a1 a3 b1 b3 : ℝ} (hf : Good f a1 a3) (hg : Good g b1 b3) :
    Good (fun t => f t - g t) (a1 - b1) (a3 - b3) := by
  have := hf.add (hg.smul (-1))
  simpa [sub_eq_add_neg] using this

/-- Replace `f` by a function equal to it on `(0, ∞)` and at `0`. -/
lemma Good.congr {f g : ℝ → ℝ} {v1 v3 : ℝ} (hf : Good f v1 v3) (h : ∀ t, f t = g t) : Good g v1 v3 := by
  have : f = g := funext h
  rwa [this] at hf


lemma Good.mk' {f g : ℝ → ℝ} {v1 v3 : ℝ} (h1 : IntegrableOn f (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), f t = v1)
    (h3 : IntegrableOn g (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), g t = v3) (hT : ∀ t : ℝ, 0 < t → T f t = g t) :
    Good f v1 v3 := by
  refine ⟨h1.1, h1.2, h3.1.congr_fun (fun t ht => (hT t ht).symm) measurableSet_Ioi, ?_⟩
  rw [← h3.2]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => hT t ht)

/-! ### The blocks -/

/-- `q⁻²`. -/
noncomputable def bl2 (t : ℝ) : ℝ := 1 / qChart t ^ 2
/-- `1/(q(1+q))`. -/
noncomputable def bl1 (t : ℝ) : ℝ := 1 / (qChart t * (1 + qChart t))
/-- `1/(1+q)²`. -/
noncomputable def bl3 (t : ℝ) : ℝ := 1 / (1 + qChart t) ^ 2
/-- `1/(q(q+λ))`. -/
noncomputable def blLam (l t : ℝ) : ℝ := 1 / (qChart t * (qChart t + l))
/-- `1/(a³ b)`, `a = √q`, `b = √(1+q)`; `= 2π · shiftDensity`. -/
noncomputable def blRad (t : ℝ) : ℝ := 1 / ((qChart t * √(qChart t)) * √(1 + qChart t))

lemma bl2_eq (t : ℝ) : bl2 t = 1 / (1 + t ^ 2) := by unfold bl2; rw [qChart_sq]

lemma bl2_nonneg (t : ℝ) : 0 ≤ bl2 t := by unfold bl2; positivity

lemma good_bl2 : Good bl2 (π / 2) (-(π / 2)) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Real.arctan (bl2 t) t := fun t _ => by
    rw [bl2_eq]; simpa using Real.hasDerivAt_arctan t
  have hc : ContinuousWithinAt Real.arctan (Ici 0) 0 := Real.continuous_arctan.continuousWithinAt
  have h1 := ioi_prim hc hd (fun t _ => bl2_nonneg t)
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  simp only [Real.arctan_zero, sub_zero] at h1
  refine Good.mk' (g := fun t => -bl2 t) h1 ⟨h1.1.neg, by rw [integral_neg, h1.2]⟩ fun t ht => ?_
  have h0 : bl2 0 = 1 := by simp [bl2, qChart]
  simp only [T, h0, bl2_eq]
  field_simp
  ring

lemma bl3_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t => (rr t + rr t ^ 3 / 3) / 2) (bl3 t) t := by
  have hr := rr_hasDerivAt t
  have hqp := qChart_pos t
  have h := ((hr.add ((hr.pow 3).div_const 3)).div_const 2)
  refine h.congr_deriv ?_
  have h2 := rr_sq t
  have e : rr t ^ 2 = (qChart t - 1) / (qChart t + 1) := h2
  have e2 : rr t ^ (3 - 1) = rr t ^ 2 := rfl
  simp only [Nat.cast_ofNat, e2]
  unfold bl3
  field_simp
  have : rr t ^ 2 * (qChart t + 1) = qChart t - 1 := by rw [e]; field_simp
  nlinarith [this]

lemma good_bl3_int : IntegrableOn bl3 (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), bl3 t = 2 / 3 := by
  have hc : ContinuousWithinAt (fun t => (rr t + rr t ^ 3 / 3) / 2) (Ici 0) 0 :=
    (bl3_hasDerivAt 0).continuousAt.continuousWithinAt
  have hF : Tendsto (fun t => (rr t + rr t ^ 3 / 3) / 2) atTop (𝓝 ((1 + 1 ^ 3 / 3) / 2)) :=
    ((tendsto_rr.add ((tendsto_rr.pow 3).div_const 3)).div_const 2)
  have h := ioi_prim hc (fun t _ => bl3_hasDerivAt t) (fun t _ => by unfold bl3; positivity) hF
  simp only [rr_zero] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]; norm_num


lemma bl1_pos (t : ℝ) : 0 < bl1 t := by
  unfold bl1; have := qChart_pos t; positivity

lemma good_bl1 : Good bl1 1 (-(2 / 3)) := by
  have hc : ContinuousWithinAt rr (Ici 0) 0 := (rr_hasDerivAt 0).continuousAt.continuousWithinAt
  have h1 := ioi_prim (f := bl1) hc (fun t _ => rr_hasDerivAt t) (fun t _ => (bl1_pos t).le) tendsto_rr
  simp only [rr_zero, sub_zero] at h1
  have hb3 := good_bl3_int
  have hg : IntegrableOn (fun t => -bl1 t + 1 / 2 * bl3 t) (Ioi 0) :=
    h1.1.neg.add (hb3.1.const_mul _)
  have hgi : ∫ t in Ioi (0 : ℝ), (-bl1 t + 1 / 2 * bl3 t) = -(2 / 3) := by
    rw [integral_add (f := fun t => -bl1 t) (g := fun t => 1 / 2 * bl3 t) h1.1.neg (hb3.1.const_mul _),
      integral_neg, integral_const_mul]
    have : ∫ t in Ioi (0 : ℝ), bl1 t = 1 := h1.2
    rw [this, hb3.2]; norm_num
  refine Good.mk' h1 ⟨hg, hgi⟩ fun t ht => ?_
  have hqp := qChart_pos t
  have h2 := qChart_sq t
  have h0 : bl1 0 = 1 / 2 := by simp [bl1, qChart]; norm_num
  simp only [T, h0]
  unfold bl1 bl3
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  nlinarith [h2]

lemma blLam_hasDerivAt {l κ C : ℝ} (hl : 0 < l) (hκ2 : κ ^ 2 * (1 + l) = 1 - l)
    (hC : C * κ * (1 + l) = 2) (t : ℝ) :
    HasDerivAt (fun t => C * Real.arctan (κ * rr t)) (blLam l t) t := by
  have hr := ((rr_hasDerivAt t).const_mul κ).arctan.const_mul C
  refine hr.congr_deriv ?_
  have hqp := qChart_pos t
  have hr2 := rr_sq t
  have h1 : 1 + (κ * rr t) ^ 2 = 2 * (qChart t + l) / ((1 + l) * (qChart t + 1)) := by
    rw [mul_pow, hr2]
    field_simp
    nlinarith [hκ2]
  rw [h1]
  unfold blLam
  have h3 : qChart t + l ≠ 0 := by linarith
  have h4 : (1 + l) ≠ 0 := by linarith
  field_simp
  nlinarith [hC]

lemma blLam_pos {l : ℝ} (hl : 0 < l) (t : ℝ) : 0 < blLam l t := by
  unfold blLam; have := qChart_pos t; positivity

lemma good_blLam {l κ C : ℝ} (hl : 0 < l) (hl1 : l < 1) (hκ2 : κ ^ 2 * (1 + l) = 1 - l)
    (hC : C * κ * (1 + l) = 2) :
    Good (blLam l) (C * Real.arctan κ) ((l - C * Real.arctan κ) / (1 - l ^ 2)) := by
  have hc : ContinuousWithinAt (fun t => C * Real.arctan (κ * rr t)) (Ici 0) 0 :=
    (blLam_hasDerivAt hl hκ2 hC 0).continuousAt.continuousWithinAt
  have hF : Tendsto (fun t => C * Real.arctan (κ * rr t)) atTop (𝓝 (C * Real.arctan (κ * 1))) :=
    ((Real.continuous_arctan.tendsto _).comp (tendsto_rr.const_mul κ)).const_mul C
  have h1 := ioi_prim hc (fun t _ => blLam_hasDerivAt hl hκ2 hC t) (fun t _ => (blLam_pos hl t).le) hF
  simp only [rr_zero, mul_zero, Real.arctan_zero, sub_zero, mul_one] at h1
  have hb1 := good_bl1
  have h1e : 1 - l ^ 2 ≠ 0 := by nlinarith
  have hg : IntegrableOn (fun t => (l * bl1 t - blLam l t) / (1 - l ^ 2)) (Ioi 0) :=
    ((hb1.1.const_mul l).sub h1.1).div_const _
  have hgi : ∫ t in Ioi (0 : ℝ), (l * bl1 t - blLam l t) / (1 - l ^ 2) =
      (l - C * Real.arctan κ) / (1 - l ^ 2) := by
    rw [integral_div, integral_sub (hb1.1.const_mul l) h1.1, integral_const_mul, hb1.2.1, h1.2]
    ring
  refine Good.mk' h1 ⟨hg, hgi⟩ fun t ht => ?_
  have hqp := qChart_pos t
  have h2 := qChart_sq t
  have h0 : blLam l 0 = 1 / (1 + l) := by simp [blLam, qChart]
  simp only [T, h0]
  unfold blLam bl1
  have ht0 : t ≠ 0 := ht.ne'
  have h3 : qChart t + l ≠ 0 := by linarith
  have h4 : (1 + l) ≠ 0 := by linarith
  have h5 : 1 + qChart t ≠ 0 := by linarith
  field_simp
  linear_combination ((1 + l) * (l * (qChart t + l) - (1 + qChart t))) * h2


/-! ### The radical block `1/(a³ b)` -/

lemma blRad_eq_shift (t : ℝ) : blRad t = 2 * π * shiftDensity t := by
  have hqp := qChart_pos t
  have hs : 0 < √(qChart t) := Real.sqrt_pos.2 hqp
  have hs1 : 0 < √(1 + qChart t) := Real.sqrt_pos.2 (by linarith)
  unfold blRad shiftDensity
  field_simp

lemma blRad_pos (t : ℝ) : 0 < blRad t := by
  unfold blRad
  have := qChart_pos t
  have : 0 < √(qChart t) := Real.sqrt_pos.2 this
  have : 0 < √(1 + qChart t) := Real.sqrt_pos.2 (by linarith [qChart_pos t])
  positivity

lemma blRad_zero : blRad 0 = 1 / √2 := by simp [blRad, qChart]; norm_num

lemma blRad_int : IntegrableOn blRad (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), blRad t = 2 * π * (xiStar / √2) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 2 * π * shiftPrim t) (blRad t) t := fun t => by
    rw [blRad_eq_shift]; exact (shiftPrim_hasDerivAt t).const_mul _
  have hc : ContinuousWithinAt (fun t => 2 * π * shiftPrim t) (Ici 0) 0 :=
    (hd 0).continuousAt.continuousWithinAt
  have h := ioi_prim hc (fun t _ => hd t) (fun t _ => (blRad_pos t).le)
    (tendsto_shiftPrim.const_mul (2 * π))
  simp only [shiftPrim_zero, mul_zero, sub_zero] at h
  exact h

/-- The antiderivative of `((1-r²)²/c - c²)/(2√2 r²)`-integrand (as a function of `r`): `Hr`. -/
noncomputable def Hr (r : ℝ) : ℝ :=
  -r / (√(1 + r ^ 2) + 1) - 5 / 2 * Real.arsinh r + r * √(1 + r ^ 2) / 2 - r

lemma Hr_hasDerivAt (r : ℝ) :
    HasDerivAt Hr (-1 / (√(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) - 5 / (2 * √(1 + r ^ 2)) +
      (1 + 2 * r ^ 2) / (2 * √(1 + r ^ 2)) - 1) r := by
  have hp : 0 < 1 + r ^ 2 := by positivity
  have hc : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 hp
  have hc2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hp.le
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_add 1)
  have hs := h1.sqrt hp.ne'
  have h2 := ((hasDerivAt_id r).neg).div (hs.add_const 1) (by positivity)
  have h3 := (Real.hasDerivAt_arsinh r).const_mul (5 / 2 : ℝ)
  have h4 := ((hasDerivAt_id r).mul hs).div_const 2
  have h5 := ((h2.sub h3).add h4).sub (hasDerivAt_id r)
  refine h5.congr_deriv ?_
  simp only [id, Pi.neg_apply]
  generalize √(1 + r ^ 2) = c at *
  field_simp
  linear_combination (c ^ 2 + 2 * c - 1) * hc2


/-- The derivative of `Hr` in closed form (`r ≠ 0`). -/
lemma Hr_deriv_eq {r : ℝ} (hr : r ≠ 0) :
    (-1 / (√(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) - 5 / (2 * √(1 + r ^ 2)) +
      (1 + 2 * r ^ 2) / (2 * √(1 + r ^ 2)) - 1) =
    ((1 - r ^ 2) ^ 2 / √(1 + r ^ 2) - √(1 + r ^ 2) ^ 2) / r ^ 2 := by
  have hp : 0 < 1 + r ^ 2 := by positivity
  have hc : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 hp
  have hc2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hp.le
  generalize √(1 + r ^ 2) = c at *
  field_simp
  linear_combination (2 * c ^ 2 + 2 * c + 2) * hc2


/-- `1 + r² = 2q/(1+q)`, `c = √(1+r²) = √2 a / b`. -/
lemma sqrt_one_add_rr_sq (t : ℝ) :
    √(1 + rr t ^ 2) = √2 * √(qChart t) / √(1 + qChart t) := by
  have hqp := qChart_pos t
  have h1q : 0 < 1 + qChart t := by linarith
  have hr2 := rr_sq t
  have e : 1 + rr t ^ 2 = 2 * qChart t / (1 + qChart t) := by
    rw [hr2]; field_simp; ring
  rw [e, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]

lemma blRad_dict (t : ℝ) :
    blRad t = (1 - rr t ^ 2) ^ 2 / (√2 * √(1 + rr t ^ 2) ^ 3) := by
  have hqp := qChart_pos t
  have h1q : 0 < 1 + qChart t := by linarith
  have hr2 := rr_sq t
  have e1 : 1 - rr t ^ 2 = 2 / (1 + qChart t) := by
    rw [hr2]; field_simp; ring
  rw [sqrt_one_add_rr_sq, e1]
  unfold blRad
  have ha : √(qChart t) ^ 2 = qChart t := Real.sq_sqrt hqp.le
  have hb : √(1 + qChart t) ^ 2 = 1 + qChart t := Real.sq_sqrt h1q.le
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < √(qChart t) := Real.sqrt_pos.2 hqp
  have hb0 : 0 < √(1 + qChart t) := Real.sqrt_pos.2 h1q
  have hs0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  clear hr2 e1
  generalize √(qChart t) = a at *
  generalize √(1 + qChart t) = b at *
  generalize √2 = s at *
  generalize qChart t = q at *
  subst ha
  field_simp
  have h4 : s ^ 4 = 4 := by nlinarith [hs]
  rw [h4, ← hb]; ring


lemma rad_identity {r c s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hs : 0 < s)
    (hc2 : c ^ 2 = 1 + r ^ 2) :
    (1 / (2 * s)) * (((1 - r ^ 2) ^ 2 / c - c ^ 2) / r ^ 2 *
        (1 / (((1 + r ^ 2) / (1 - r ^ 2)) * (1 + (1 + r ^ 2) / (1 - r ^ 2))))) =
      ((1 - r ^ 2) ^ 2 / (s * c ^ 3) - 1 / s) / (r * (1 + (1 + r ^ 2) / (1 - r ^ 2))) ^ 2 := by
  have hu : 0 < 1 - r ^ 2 := by nlinarith
  have hp : 0 < 1 + r ^ 2 := by positivity
  field_simp
  linear_combination (2 * ((1 - r ^ 2) ^ 2 - c ^ 3)) * hc2

/-- The antiderivative of `T blRad`. -/
noncomputable def HR (t : ℝ) : ℝ := 1 / (2 * √2) * Hr (rr t)

lemma HR_hasDerivAt (t : ℝ) :
    HasDerivAt HR (1 / (2 * √2) *
      ((-1 / (√(1 + rr t ^ 2) * (√(1 + rr t ^ 2) + 1)) - 5 / (2 * √(1 + rr t ^ 2)) +
            (1 + 2 * rr t ^ 2) / (2 * √(1 + rr t ^ 2)) - 1) * (1 / (qChart t * (1 + qChart t))))) t :=
  ((Hr_hasDerivAt (rr t)).comp t (rr_hasDerivAt t)).const_mul (1 / (2 * √2))

lemma HR_hasDerivAt_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt HR (T blRad t) t := by
  refine (HR_hasDerivAt t).congr_deriv ?_
  have hqp := qChart_pos t
  have h1q : 0 < 1 + qChart t := by linarith
  have hr2 := rr_sq t
  have hr0 : 0 < rr t := by unfold rr; positivity
  have hr1 := rr_lt_one t
  have hc2 : √(1 + rr t ^ 2) ^ 2 = 1 + rr t ^ 2 := Real.sq_sqrt (by positivity)
  have hc : 0 < √(1 + rr t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have e1 : 1 - rr t ^ 2 = 2 / (1 + qChart t) := by
    rw [hr2]; field_simp; ring
  have e2 : qChart t = (1 + rr t ^ 2) / (1 - rr t ^ 2) := by
    rw [e1, hr2]; field_simp; ring
  have e3 : t = rr t * (1 + qChart t) := by unfold rr; field_simp
  have h0 : blRad 0 = 1 / √2 := blRad_zero
  simp only [T, h0]
  rw [blRad_dict, Hr_deriv_eq hr0.ne']
  have key := rad_identity hr0 hr1 hc hs hc2
  rw [← e2] at key
  have e4 : (rr t * (1 + qChart t)) ^ 2 = t ^ 2 := by rw [← e3]
  rw [e4] at key
  exact key


lemma continuous_Hr : Continuous Hr :=
  continuous_iff_continuousAt.2 fun r => (Hr_hasDerivAt r).continuousAt

lemma Hr_zero : Hr 0 = 0 := by simp [Hr]

lemma Hr_one : Hr 1 = -(√2 / 2) - 5 / 2 * Real.arsinh 1 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold Hr
  norm_num
  field_simp
  nlinarith [hs]

lemma good_blRad_raw :
    Good blRad (2 * π * (xiStar / √2)) (1 / (2 * √2) * Hr 1) := by
  have hc : ContinuousWithinAt HR (Ici 0) 0 := (HR_hasDerivAt 0).continuousAt.continuousWithinAt
  have hF : Tendsto HR atTop (𝓝 (1 / (2 * √2) * Hr 1)) :=
    ((continuous_Hr.tendsto 1).comp tendsto_rr).const_mul _
  have hnp : ∀ t ∈ Ioi (0 : ℝ), T blRad t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := ht
    have hq := qChart_pos t
    have h2 := qChart_sq t
    unfold T
    rw [blRad_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have : blRad t ≤ 1 / √2 := by
      unfold blRad
      have h1 : 1 ≤ qChart t := one_le_qChart t
      have h2 : 1 ≤ √(qChart t) := Real.one_le_sqrt.2 h1
      have h3 : √2 ≤ √(1 + qChart t) := Real.sqrt_le_sqrt (by linarith)
      have h4 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
      apply one_div_le_one_div_of_le h4
      calc √2 = 1 * 1 * √2 := by ring
        _ ≤ (qChart t * √(qChart t)) * √(1 + qChart t) := by
          gcongr
    linarith
  have h3 := ioi_prim_nonpos hc (fun t ht => HR_hasDerivAt_pos ht) hnp hF
  have hHR0 : HR 0 = 0 := by simp [HR, rr_zero, Hr_zero]
  rw [hHR0, sub_zero] at h3
  exact ⟨blRad_int.1, blRad_int.2, h3.1, h3.2⟩


/-- **The radical block**: `∫₀^∞ dt/(a³b) = √2 A_*` and `∫₀^∞ (1/(a³b) - 1/√2)/t² dt = -1/4 - 5√2 A_*/8`,
`A_* = arsinh 1 = π ξ_*`. -/
lemma good_blRad : Good blRad (√2 * Real.arsinh 1) (-(1 / 4) - 5 * √2 / 8 * Real.arsinh 1) := by
  have h := good_blRad_raw
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have e1 : 2 * π * (xiStar / √2) = √2 * Real.arsinh 1 := by
    unfold xiStar; field_simp; nlinarith [hs]
  have e2 : 1 / (2 * √2) * Hr 1 = -(1 / 4) - 5 * √2 / 8 * Real.arsinh 1 := by
    rw [Hr_one]; field_simp; linear_combination (80 * Real.arsinh 1) * hs
  rwa [e1, e2] at h


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.good_blRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms good_blRad

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.good_bl1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms good_bl1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuTable.good_bl2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms good_bl2

end FormalResearch.ModularBootstrap.FiveTerm.CtuTable
