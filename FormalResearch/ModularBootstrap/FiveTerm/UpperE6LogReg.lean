module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor

/-!
# FIVE-U package E6, step F2a: logarithmically regular functions and the `arcosh` height

`LogReg u u1 u2 C`: `u` is twice differentiable on `[1, ∞)` with `|u'| ≤ C/a`, `|u''| ≤ C/a²`.  Then

* `LogReg.exp_weight`: `exp ∘ u` satisfies `WeightHyp` (the `pair_drift` hypothesis on weights);
* `LogReg.add`, `LogReg.const_mul`, `logReg_log`: closure properties;
* `arcoshLog` (`u ↦ log arcosh(1 + e^u)`, the logarithm of the height `2πη` as a function of `log(cosh 2πη - 1)`):
  `arcoshLog' ∈ (0, 1/2]` and `arcoshLog'' = (arcoshLog')² (t/sinh t - 1) ∈ [-1/4, 0]`, so `LogReg u` implies
  `LogReg (arcoshLog ∘ u)`.

Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- Twice differentiable on `[1, ∞)` with `|u'| ≤ C/a`, `|u''| ≤ C/a²`. -/
structure LogReg (u u1 u2 : ℝ → ℝ) (C : ℝ) : Prop where
  d0 : ∀ a : ℝ, 1 ≤ a → HasDerivAt u (u1 a) a
  d1 : ∀ a : ℝ, 1 ≤ a → HasDerivAt u1 (u2 a) a
  b1 : ∀ a : ℝ, 1 ≤ a → |u1 a| ≤ C / a
  b2 : ∀ a : ℝ, 1 ≤ a → |u2 a| ≤ C / a ^ 2

lemma LogReg.c0 {u u1 u2 : ℝ → ℝ} {C : ℝ} (h : LogReg u u1 u2 C) : 0 ≤ C := by
  have := h.b1 1 le_rfl
  simp only [div_one] at this
  exact (abs_nonneg _).trans this

lemma LogReg.mono {u u1 u2 : ℝ → ℝ} {C C' : ℝ} (h : LogReg u u1 u2 C) (hC : C ≤ C') : LogReg u u1 u2 C' :=
  ⟨h.d0, h.d1, fun a ha => (h.b1 a ha).trans (div_le_div_of_nonneg_right hC (by linarith)),
    fun a ha => (h.b2 a ha).trans (div_le_div_of_nonneg_right hC (by positivity))⟩

lemma LogReg.add {u u1 u2 v v1 v2 : ℝ → ℝ} {C D : ℝ} (hu : LogReg u u1 u2 C) (hv : LogReg v v1 v2 D) :
    LogReg (fun a => u a + v a) (fun a => u1 a + v1 a) (fun a => u2 a + v2 a) (C + D) :=
  ⟨fun a ha => (hu.d0 a ha).add (hv.d0 a ha), fun a ha => (hu.d1 a ha).add (hv.d1 a ha),
    fun a ha => by
      refine (abs_add_le _ _).trans ?_
      rw [add_div]; exact add_le_add (hu.b1 a ha) (hv.b1 a ha),
    fun a ha => by
      refine (abs_add_le _ _).trans ?_
      rw [add_div]; exact add_le_add (hu.b2 a ha) (hv.b2 a ha)⟩

lemma LogReg.const_mul {u u1 u2 : ℝ → ℝ} {C : ℝ} (k : ℝ) (hu : LogReg u u1 u2 C) :
    LogReg (fun a => k * u a) (fun a => k * u1 a) (fun a => k * u2 a) (|k| * C) :=
  ⟨fun a ha => (hu.d0 a ha).const_mul k, fun a ha => (hu.d1 a ha).const_mul k,
    fun a ha => by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hu.b1 a ha) (abs_nonneg _),
    fun a ha => by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hu.b2 a ha) (abs_nonneg _)⟩

lemma LogReg.sub_const {u u1 u2 : ℝ → ℝ} {C : ℝ} (k : ℝ) (hu : LogReg u u1 u2 C) :
    LogReg (fun a => u a - k) u1 u2 C :=
  ⟨fun a ha => (hu.d0 a ha).sub_const k, hu.d1, hu.b1, hu.b2⟩

/-- `exp ∘ L` is a weight (`WeightHyp`) when `L` is logarithmically regular. -/
lemma LogReg.exp_weight {L L1 L2 : ℝ → ℝ} {C : ℝ} (h : LogReg L L1 L2 C) :
    WeightHyp (fun a => Real.exp (L a)) (fun a => L1 a * Real.exp (L a))
      (fun a => (L2 a + L1 a ^ 2) * Real.exp (L a)) (C + C ^ 2) := by
  have hC := h.c0
  refine ⟨by positivity, fun a ha => ?_, fun a ha => ?_, fun a _ => Real.exp_pos _, fun a ha => ?_,
    fun a ha => ?_⟩
  · exact ((h.d0 a ha).exp).congr_deriv (by ring)
  · exact ((h.d1 a ha).mul ((h.d0 a ha).exp)).congr_deriv (by ring)
  · have ha0 : 0 < a := by linarith
    have hw := Real.exp_pos (L a)
    rw [abs_mul, abs_of_pos hw, le_div_iff₀ ha0]
    have h1 := h.b1 a ha
    rw [le_div_iff₀ ha0] at h1
    have : |L1 a| * a ≤ C + C ^ 2 := by nlinarith only [h1, sq_nonneg C, hC]
    nlinarith only [mul_le_mul_of_nonneg_right this hw.le]
  · have ha0 : 0 < a := by linarith
    have hw := Real.exp_pos (L a)
    rw [abs_mul, abs_of_pos hw, le_div_iff₀ (by positivity)]
    have h1 := h.b1 a ha
    rw [le_div_iff₀ ha0] at h1
    have h2 := h.b2 a ha
    rw [le_div_iff₀ (by positivity)] at h2
    have h1' : |L1 a| ^ 2 * a ^ 2 ≤ C ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith only [this]
    have h3 : |L2 a + L1 a ^ 2| * a ^ 2 ≤ C + C ^ 2 := by
      have : |L2 a + L1 a ^ 2| ≤ |L2 a| + |L1 a| ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_pow]
      nlinarith only [this, h1', h2, sq_nonneg a]
    nlinarith only [mul_le_mul_of_nonneg_right h3 hw.le]

/-- The logarithm of a positive regular function is regular. -/
lemma logReg_log {f f1 f2 : ℝ → ℝ} {C : ℝ} (hd0 : ∀ a : ℝ, 1 ≤ a → HasDerivAt f (f1 a) a)
    (hd1 : ∀ a : ℝ, 1 ≤ a → HasDerivAt f1 (f2 a) a) (hpos : ∀ a : ℝ, 1 ≤ a → 0 < f a)
    (hb1 : ∀ a : ℝ, 1 ≤ a → |f1 a| ≤ C * f a / a) (hb2 : ∀ a : ℝ, 1 ≤ a → |f2 a| ≤ C * f a / a ^ 2) :
    LogReg (fun a => Real.log (f a)) (fun a => f1 a / f a) (fun a => (f2 a * f a - f1 a * f1 a) / f a ^ 2)
      (C + C ^ 2) := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb1 1 le_rfl)
    have h1 := hpos 1 le_rfl
    simp only [div_one] at this
    by_contra hneg
    push Not at hneg
    nlinarith only [this, h1, hneg]
  refine ⟨fun a ha => (hd0 a ha).log (hpos a ha).ne', fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · exact ((hd1 a ha).div (hd0 a ha) (hpos a ha).ne').congr_deriv (by ring)
  · have hf := hpos a ha
    have ha0 : 0 < a := by linarith
    rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
    have := hb1 a ha
    calc |f1 a| ≤ C * f a / a := this
      _ = C / a * f a := by ring
      _ ≤ (C + C ^ 2) / a * f a := by
        apply mul_le_mul_of_nonneg_right _ hf.le
        exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg C]) ha0.le
  · have hf := hpos a ha
    have ha0 : 0 < a := by linarith
    have e : (f2 a * f a - f1 a * f1 a) / f a ^ 2 = f2 a / f a - (f1 a / f a) ^ 2 := by
      field_simp
    rw [e]
    have t1 : |f2 a / f a| ≤ C / a ^ 2 := by
      rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
      calc |f2 a| ≤ C * f a / a ^ 2 := hb2 a ha
        _ = C / a ^ 2 * f a := by ring
    have t2 : (f1 a / f a) ^ 2 ≤ C ^ 2 / a ^ 2 := by
      have : |f1 a / f a| ≤ C / a := by
        rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
        calc |f1 a| ≤ C * f a / a := hb1 a ha
          _ = C / a * f a := by ring
      calc (f1 a / f a) ^ 2 = |f1 a / f a| ^ 2 := (sq_abs _).symm
        _ ≤ (C / a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = C ^ 2 / a ^ 2 := by rw [div_pow]
    calc |f2 a / f a - (f1 a / f a) ^ 2| ≤ |f2 a / f a| + |(f1 a / f a) ^ 2| := abs_sub _ _
      _ ≤ C / a ^ 2 + C ^ 2 / a ^ 2 := by
        rw [abs_pow, sq_abs]; exact add_le_add t1 t2
      _ = (C + C ^ 2) / a ^ 2 := by ring

/-! ### The height `t = arcosh(1 + e^u)` -/

/-- `u ↦ log arcosh(1 + e^u)`. -/
noncomputable def arcoshLog (u : ℝ) : ℝ := Real.log (Real.arcosh (1 + Real.exp u))

/-- `√((1+e^u)² - 1) = sinh arcosh(1+e^u)`. -/
noncomputable def arSinh (u : ℝ) : ℝ := √((1 + Real.exp u) ^ 2 - 1)

noncomputable def arcoshLog1 (u : ℝ) : ℝ := Real.exp u / (Real.arcosh (1 + Real.exp u) * arSinh u)

noncomputable def arcoshLog2 (u : ℝ) : ℝ :=
  arcoshLog1 u ^ 2 * (Real.arcosh (1 + Real.exp u) / arSinh u - 1)

lemma arSinh_pos (u : ℝ) : 0 < arSinh u := by
  unfold arSinh
  apply Real.sqrt_pos.mpr
  have := Real.exp_pos u
  nlinarith only [this]

lemma arSinh_sq (u : ℝ) : arSinh u ^ 2 = Real.exp u ^ 2 + 2 * Real.exp u := by
  unfold arSinh
  rw [Real.sq_sqrt]
  · ring
  · have := Real.exp_pos u
    nlinarith only [this]

lemma arcosh_pos' (u : ℝ) : 0 < Real.arcosh (1 + Real.exp u) :=
  Real.arcosh_pos (by linarith [Real.exp_pos u])

lemma sinh_arcosh' (u : ℝ) : Real.sinh (Real.arcosh (1 + Real.exp u)) = arSinh u :=
  Real.sinh_arcosh (by linarith [Real.exp_pos u])

lemma cosh_arcosh' (u : ℝ) : Real.cosh (Real.arcosh (1 + Real.exp u)) = 1 + Real.exp u :=
  Real.cosh_arcosh (by linarith [Real.exp_pos u])

/-- `s sinh... `: `sinh s ≤ s cosh s` for `s ≥ 0`. -/
lemma sinh_le_mul_cosh {s : ℝ} (hs : 0 ≤ s) : Real.sinh s ≤ s * Real.cosh s := by
  have hmono : MonotoneOn (fun s : ℝ => s * Real.cosh s - Real.sinh s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun s : ℝ => s * Real.cosh s - Real.sinh s).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun s : ℝ => s * Real.cosh s - Real.sinh s).differentiableOn
    · intro s hs'
      rw [interior_Ici] at hs'
      have h : HasDerivAt (fun s : ℝ => s * Real.cosh s - Real.sinh s) (s * Real.sinh s) s := by
        have := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
        refine this.congr_deriv ?_
        simp only [id]; ring
      rw [h.deriv]
      exact mul_nonneg (le_of_lt hs') (Real.sinh_nonneg_iff.mpr (le_of_lt hs'))
  have := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show s ∈ Ici 0 from hs) hs
  simp only [zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

/-- `2 (cosh t - 1) ≤ t sinh t` for `t ≥ 0`. -/
lemma two_cosh_sub_two_le {t : ℝ} (ht : 0 ≤ t) : 2 * (Real.cosh t - 1) ≤ t * Real.sinh t := by
  have hs : 0 ≤ t / 2 := by linarith
  have h := sinh_le_mul_cosh hs
  have hsn : 0 ≤ Real.sinh (t / 2) := Real.sinh_nonneg_iff.mpr hs
  have e1 : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; ring_nf
  have e2 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have e3 := Real.cosh_sq (t / 2)
  have e4 : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
    rw [e1]; nlinarith only [e3]
  rw [e4, e2]
  have : 2 * Real.sinh (t / 2) ≤ t * Real.cosh (t / 2) := by linarith only [h]
  nlinarith only [mul_le_mul_of_nonneg_left this hsn]

lemma arcoshLog1_pos (u : ℝ) : 0 < arcoshLog1 u := by
  unfold arcoshLog1
  have := arcosh_pos' u
  have := arSinh_pos u
  positivity

lemma arcoshLog1_le (u : ℝ) : arcoshLog1 u ≤ 1 / 2 := by
  unfold arcoshLog1
  have ht := arcosh_pos' u
  have hS := arSinh_pos u
  set t := Real.arcosh (1 + Real.exp u)
  rw [div_le_iff₀ (mul_pos ht hS)]
  have h := two_cosh_sub_two_le ht.le
  rw [cosh_arcosh' u, sinh_arcosh' u] at h
  linarith only [h]

lemma arcosh_le_arSinh (u : ℝ) : Real.arcosh (1 + Real.exp u) ≤ arSinh u := by
  have ht := arcosh_pos' u
  have := Real.self_le_sinh_iff.mpr ht.le
  rwa [sinh_arcosh' u] at this

lemma abs_arcoshLog2_le (u : ℝ) : |arcoshLog2 u| ≤ 1 / 4 := by
  unfold arcoshLog2
  have h1 := arcoshLog1_pos u
  have h2 := arcoshLog1_le u
  have ht := arcosh_pos' u
  have hS := arSinh_pos u
  have hr : Real.arcosh (1 + Real.exp u) / arSinh u ≤ 1 := by
    rw [div_le_one hS]; exact arcosh_le_arSinh u
  have hr0 : 0 < Real.arcosh (1 + Real.exp u) / arSinh u := div_pos ht hS
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonpos (by linarith)]
  have : arcoshLog1 u ^ 2 ≤ 1 / 4 := by nlinarith only [h1, h2]
  nlinarith only [this, hr0, sq_nonneg (arcoshLog1 u)]

lemma hasDerivAt_arcoshLog (u : ℝ) : HasDerivAt arcoshLog (arcoshLog1 u) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + Real.exp u) (Real.exp u) u := (Real.hasDerivAt_exp u).const_add 1
  have hi : (1 + Real.exp u) ∈ Ioi (1 : ℝ) := by
    simp only [mem_Ioi]; linarith [Real.exp_pos u]
  have h2 := (Real.hasDerivAt_arcosh hi).comp u h1
  have h3 := h2.log (arcosh_pos' u).ne'
  refine h3.congr_deriv ?_
  unfold arcoshLog1 arSinh
  simp only [Function.comp]
  field_simp

lemma hasDerivAt_arcoshLog1 (u : ℝ) : HasDerivAt arcoshLog1 (arcoshLog2 u) u := by
  have hE := Real.hasDerivAt_exp u
  have h1 : HasDerivAt (fun u : ℝ => 1 + Real.exp u) (Real.exp u) u := hE.const_add 1
  have hi : (1 + Real.exp u) ∈ Ioi (1 : ℝ) := by
    simp only [mem_Ioi]; linarith [Real.exp_pos u]
  have ht := (Real.hasDerivAt_arcosh hi).comp u h1
  have hS0 : (1 + Real.exp u) ^ 2 - 1 ≠ 0 := (by
    have := Real.exp_pos u
    nlinarith only [this] : (1 + Real.exp u) ^ 2 - 1 > 0).ne'
  have hq : HasDerivAt (fun u : ℝ => (1 + Real.exp u) ^ 2 - 1) (2 * (1 + Real.exp u) * Real.exp u) u := by
    have := (h1.pow 2).sub_const 1
    refine this.congr_deriv ?_
    simp
  have hS := hq.sqrt hS0
  have h := hE.div (ht.mul hS) (mul_pos (arcosh_pos' u) (arSinh_pos u)).ne'
  refine h.congr_deriv ?_
  have hsq := arSinh_sq u
  have hS1 := (arSinh_pos u).ne'
  have ht1 := (arcosh_pos' u).ne'
  simp only [Pi.mul_apply, Function.comp_apply]
  unfold arcoshLog2 arcoshLog1
  change _ = (Real.exp u / (Real.arcosh (1 + Real.exp u) * arSinh u)) ^ 2 *
    (Real.arcosh (1 + Real.exp u) / arSinh u - 1)
  have hS : √((1 + Real.exp u) ^ 2 - 1) = arSinh u := rfl
  rw [hS]
  have hE := Real.exp_pos u
  generalize arSinh u = S at *
  generalize Real.arcosh (1 + Real.exp u) = t at *
  generalize Real.exp u = E at *
  field_simp
  linear_combination t * hsq

/-- `LogReg u` implies `LogReg (arcoshLog ∘ u)` (`arcoshLog' ∈ (0,1/2]`, `|arcoshLog''| ≤ 1/4`). -/
lemma LogReg.arcosh {u u1 u2 : ℝ → ℝ} {C : ℝ} (h : LogReg u u1 u2 C) :
    LogReg (fun a => arcoshLog (u a)) (fun a => arcoshLog1 (u a) * u1 a)
      (fun a => arcoshLog2 (u a) * u1 a ^ 2 + arcoshLog1 (u a) * u2 a) (C ^ 2 / 4 + C / 2) := by
  have hC := h.c0
  refine ⟨fun a ha => ((hasDerivAt_arcoshLog (u a)).comp a (h.d0 a ha)).congr_deriv (by simp),
    fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · exact (((hasDerivAt_arcoshLog1 (u a)).comp a (h.d0 a ha)).mul (h.d1 a ha)).congr_deriv (by simp; ring)
  · have ha0 : 0 < a := by linarith
    rw [abs_mul, abs_of_pos (arcoshLog1_pos _)]
    calc arcoshLog1 (u a) * |u1 a| ≤ 1 / 2 * (C / a) :=
          mul_le_mul (arcoshLog1_le _) (h.b1 a ha) (abs_nonneg _) (by norm_num)
      _ ≤ (C ^ 2 / 4 + C / 2) / a := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg C]) ha0.le
  · have ha0 : 0 < a := by linarith
    have t1 : |arcoshLog2 (u a) * u1 a ^ 2| ≤ 1 / 4 * (C ^ 2 / a ^ 2) := by
      rw [abs_mul, abs_pow]
      have h1 : |u1 a| ^ 2 ≤ C ^ 2 / a ^ 2 := by
        rw [← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h.b1 a ha) 2
      exact mul_le_mul (abs_arcoshLog2_le _) h1 (by positivity) (by norm_num)
    have t2 : |arcoshLog1 (u a) * u2 a| ≤ 1 / 2 * (C / a ^ 2) := by
      rw [abs_mul, abs_of_pos (arcoshLog1_pos _)]
      exact mul_le_mul (arcoshLog1_le _) (h.b2 a ha) (abs_nonneg _) (by norm_num)
    calc |arcoshLog2 (u a) * u1 a ^ 2 + arcoshLog1 (u a) * u2 a|
        ≤ |arcoshLog2 (u a) * u1 a ^ 2| + |arcoshLog1 (u a) * u2 a| := abs_add_le _ _
      _ ≤ 1 / 4 * (C ^ 2 / a ^ 2) + 1 / 2 * (C / a ^ 2) := add_le_add t1 t2
      _ = (C ^ 2 / 4 + C / 2) / a ^ 2 := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.LogReg.exp_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogReg.exp_weight

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.LogReg.arcosh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogReg.arcosh

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
