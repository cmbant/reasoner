module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Rw
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauWindow

/-!
# FIVE-U package E8, part 47: composition, `1 - e^{-A}` and the `σ_δ` factor (step C5.2d, steps 2 and 6)

* `WOn.comp`: `f ∘ x` is `WOn A` when `f` is `WOn B` (gauge `ρ = id`, the variable `s`) and the curve satisfies `|x'| ≤ C x/a`, `|x''| ≤ C x/a²`,
  `1 ≤ x ≤ B` (`weightOn_comp`);
* `WOn.one_sub_exp_neg`: `Θ = 1 - e^{-A}` is `WOn` with constant `C + 2C²` when `A` is `WOn` with constant `C`
  (`t e^{-t} ≤ 1 - e^{-t}`, `t² e^{-t} ≤ 2 (1 - e^{-t})`);
* `regX_of_bdd`: positive `f` with `|f'|, |f''| ≤ B f` on `(x₀, x₀ + r]` is `RegX` (constant `B (r + r²)`);
* `sigma_regX`: `x ↦ σ_δ(a(x))` is `RegX` at the tip, uniformly in `δ ∈ (0, δ₀)` (`tau_window`, two-sided bound).

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip

/-- **Composition of a `WOn` function of `s` with a curve `s(a)`.** -/
lemma WOn.comp {A B : ℝ} {f : ℝ → ℝ} {Cf : ℝ} (hf : WOn B f Cf) {x x1 x2 : ℝ → ℝ} {Cx : ℝ} (hCx : 0 ≤ Cx)
    (hrange : ∀ a : ℝ, 1 ≤ a → a ≤ A → 1 ≤ x a ∧ x a ≤ B)
    (hx0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt x (x1 a) a)
    (hx1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt x1 (x2 a) a)
    (hxb1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |x1 a| ≤ Cx * x a / a)
    (hxb2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |x2 a| ≤ Cx * x a / a ^ 2) :
    WOn A (fun a => f (x a)) (Cf * Cx + Cf * Cx ^ 2 + Cf * Cx) := by
  obtain ⟨f1, f2, hf⟩ := hf
  refine ⟨_, _, weightOn_comp (ρ := fun s => s) hf.c0 hCx
    (fun a ha haA => hf.d0 _ (hrange a ha haA).1 (hrange a ha haA).2)
    (fun a ha haA => hf.pos _ (hrange a ha haA).1 (hrange a ha haA).2)
    (fun a ha haA => by have := (hrange a ha haA).1; show 0 < x a; linarith)
    (fun a ha haA => hf.b1 _ (hrange a ha haA).1 (hrange a ha haA).2)
    (fun a ha haA => hf.b2 _ (hrange a ha haA).1 (hrange a ha haA).2)
    hx0 hx1 hxb1 hxb2 (fun a ha haA => ?_)⟩
  exact ((hf.d1 _ (hrange a ha haA).1 (hrange a ha haA).2).comp a (hx0 a ha haA)).mul (hx1 a ha haA)

lemma exp_neg_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-t) < 1 := by
  have := Real.exp_lt_exp.2 (show -t < 0 by linarith)
  rwa [Real.exp_zero] at this

/-- **`1 - e^{-A}` of a `WOn` function.** -/
lemma WOn.one_sub_exp_neg {A : ℝ} {f : ℝ → ℝ} {C : ℝ} (hf : WOn A f C) :
    WOn A (fun a => 1 - Real.exp (-f a)) (C + 2 * C ^ 2) := by
  obtain ⟨f1, f2, hf⟩ := hf
  have hC := hf.c0
  have e1 : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-t) ≤ 1 - Real.exp (-t) := fun t ht => by
    have h := Real.add_one_le_exp t
    have h2 : 0 < Real.exp (-t) := Real.exp_pos _
    have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h, h2, h3]
  have e2 : ∀ t : ℝ, 0 ≤ t → t ^ 2 * Real.exp (-t) ≤ 2 * (1 - Real.exp (-t)) := fun t ht => by
    have h := Real.quadratic_le_exp_of_nonneg ht
    have h2 : 0 < Real.exp (-t) := Real.exp_pos _
    have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_left h h2.le
    have h5 : 0 ≤ t * Real.exp (-t) := mul_nonneg ht h2.le
    nlinarith only [h4, h5, h3]
  have hd : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt (fun a => 1 - Real.exp (-f a)) (f1 a * Real.exp (-f a)) a :=
    fun a ha haA => by
    have := ((hf.d0 a ha haA).neg.exp).const_sub 1
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  refine ⟨fun a => f1 a * Real.exp (-f a), fun a => (f2 a - f1 a ^ 2) * Real.exp (-f a),
    ⟨by positivity, hd, fun a ha haA => ?_, fun a ha haA => ?_, fun a ha haA => ?_, fun a ha haA => ?_⟩⟩
  · have := (hf.d1 a ha haA).mul ((hf.d0 a ha haA).neg.exp)
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  · have h0 := hf.pos a ha haA
    have := exp_neg_lt_one (hf.pos a ha haA)
    linarith
  · have ha0 : 0 < a := by linarith
    have h0 := hf.pos a ha haA
    have h1 := hf.b1 a ha haA
    rw [abs_mul, abs_of_pos (Real.exp_pos _), le_div_iff₀ ha0]
    have := e1 (f a) h0.le
    have h1' : |f1 a| * a ≤ C * f a := by rwa [le_div_iff₀ ha0] at h1
    have h2 := Real.exp_pos (-f a)
    calc |f1 a| * Real.exp (-f a) * a = (|f1 a| * a) * Real.exp (-f a) := by ring
      _ ≤ (C * f a) * Real.exp (-f a) := mul_le_mul_of_nonneg_right h1' h2.le
      _ = C * (f a * Real.exp (-f a)) := by ring
      _ ≤ C * (1 - Real.exp (-f a)) := mul_le_mul_of_nonneg_left this hC
      _ ≤ (C + 2 * C ^ 2) * (1 - Real.exp (-f a)) := by
        have : 0 ≤ 1 - Real.exp (-f a) := by
          have := exp_neg_lt_one (hf.pos a ha haA); linarith
        nlinarith only [mul_nonneg (sq_nonneg C) this]
  · have ha0 : 0 < a := by linarith
    have h0 := hf.pos a ha haA
    have h1 := hf.b1 a ha haA
    have h2 := hf.b2 a ha haA
    have hΘ : 0 ≤ 1 - Real.exp (-f a) := by
      have := exp_neg_lt_one (hf.pos a ha haA); linarith
    have hE := Real.exp_pos (-f a)
    have h1' : |f1 a| * a ≤ C * f a := by rwa [le_div_iff₀ ha0] at h1
    have h2' : |f2 a| * a ^ 2 ≤ C * f a := by rwa [le_div_iff₀ (by positivity)] at h2
    have h1sq : f1 a ^ 2 * a ^ 2 ≤ C ^ 2 * f a ^ 2 := by
      have := mul_self_le_mul_self (by positivity) h1'
      nlinarith only [this, sq_abs (f1 a)]
    rw [abs_mul, abs_of_pos hE, le_div_iff₀ (by positivity)]
    have t1 := e1 (f a) h0.le
    have t2 := e2 (f a) h0.le
    have habs : |f2 a - f1 a ^ 2| * a ^ 2 ≤ C * f a + C ^ 2 * f a ^ 2 := by
      calc |f2 a - f1 a ^ 2| * a ^ 2 ≤ (|f2 a| + |f1 a ^ 2|) * a ^ 2 := by gcongr; exact abs_sub _ _
        _ = |f2 a| * a ^ 2 + f1 a ^ 2 * a ^ 2 := by rw [abs_of_nonneg (sq_nonneg (f1 a))]; ring
        _ ≤ _ := by linarith only [h2', h1sq]
    calc |f2 a - f1 a ^ 2| * Real.exp (-f a) * a ^ 2 = (|f2 a - f1 a ^ 2| * a ^ 2) * Real.exp (-f a) := by ring
      _ ≤ (C * f a + C ^ 2 * f a ^ 2) * Real.exp (-f a) := mul_le_mul_of_nonneg_right habs hE.le
      _ = C * (f a * Real.exp (-f a)) + C ^ 2 * (f a ^ 2 * Real.exp (-f a)) := by ring
      _ ≤ C * (1 - Real.exp (-f a)) + C ^ 2 * (2 * (1 - Real.exp (-f a))) := by gcongr
      _ = (C + 2 * C ^ 2) * (1 - Real.exp (-f a)) := by ring

/-- `RegX` from bounded logarithmic derivatives. -/
lemma regX_of_bdd {x0 r : ℝ} (hr : 0 < r) {f f1 f2 : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (d0 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → HasDerivAt f (f1 x) x)
    (d1 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → HasDerivAt f1 (f2 x) x)
    (pos : ∀ x : ℝ, x0 < x → x ≤ x0 + r → 0 < f x)
    (b1 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → |f1 x| ≤ B * f x)
    (b2 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → |f2 x| ≤ B * f x) :
    RegX x0 r f f1 f2 (B * (r + r ^ 2)) := by
  refine ⟨by positivity, d0, d1, pos, fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · have hρ : 0 < x - x0 := by linarith
    rw [le_div_iff₀ hρ]
    have := b1 x h1 h2
    have hfx := pos x h1 h2
    have hrx : x - x0 ≤ r := by linarith
    nlinarith only [this, hfx, hrx, hB, hρ, mul_nonneg hB hfx.le, mul_nonneg (mul_nonneg hB hfx.le) (sq_nonneg r),
      mul_nonneg (mul_nonneg hB hfx.le) hρ.le]
  · have hρ : 0 < x - x0 := by linarith
    rw [le_div_iff₀ (by positivity)]
    have := b2 x h1 h2
    have hfx := pos x h1 h2
    have hrx : x - x0 ≤ r := by linarith
    have h3 : (x - x0) ^ 2 ≤ r ^ 2 := by nlinarith only [hrx, hρ]
    nlinarith only [this, hfx, h3, hB, mul_nonneg hB hfx.le, mul_nonneg (mul_nonneg hB hfx.le) (sq_nonneg r),
      mul_nonneg (mul_nonneg hB hfx.le) (sq_nonneg (x - x0)), mul_nonneg (mul_nonneg hB hfx.le) hr.le]

/-- **`x ↦ σ_δ(a(x))` is tip-gauge regular**, uniformly in small `δ` (`tau_window` with `s = 1`). -/
theorem sigma_regX : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    RegX xiStar r (fun y => sigmaDelta δ (aOfX y)) (deriv fun y => sigmaDelta δ (aOfX y))
      (deriv (deriv fun y => sigmaDelta δ (aOfX y))) C := by
  obtain ⟨r₁, δ₀, C, hr₁, hδ₀, hC, hw⟩ := tau_window
  refine ⟨r₁ / 2, δ₀, C * C * ((r₁ / 2) + (r₁ / 2) ^ 2), by positivity, hδ₀, by positivity, fun δ hδ hδδ => ?_⟩
  have hC0 : 0 < C := by linarith
  have key : ∀ x : ℝ, xiStar < x → x ≤ xiStar + r₁ / 2 →
      ((δ / C ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ C * δ) ∧
      ContDiffAt ℝ 2 (fun y => 1 * sigmaDelta δ (aOfX y)) x ∧
      |deriv (fun y => 1 * sigmaDelta δ (aOfX y)) x| ≤ C * |(1 : ℝ)| * δ ∧
      |deriv (deriv (fun y => 1 * sigmaDelta δ (aOfX y))) x| ≤ C * |(1 : ℝ)| * δ) := fun x h1 h2 =>
    hw 1 δ x hδ hδδ (by rw [abs_of_pos (by linarith)]; linarith)
  have hfun : (fun y => 1 * sigmaDelta δ (aOfX y)) = fun y => sigmaDelta δ (aOfX y) := funext fun y => one_mul _
  simp only [hfun, abs_one, mul_one] at key
  have hpos : ∀ x : ℝ, xiStar < x → x ≤ xiStar + r₁ / 2 → 0 < sigmaDelta δ (aOfX x) := fun x h1 h2 =>
    lt_of_lt_of_le (by positivity) (key x h1 h2).1.1
  have hδf : ∀ x : ℝ, xiStar < x → x ≤ xiStar + r₁ / 2 → δ ≤ C * sigmaDelta δ (aOfX x) := fun x h1 h2 => by
    have := (key x h1 h2).1.1
    rwa [div_le_iff₀ hC0, mul_comm] at this
  refine regX_of_bdd (by positivity) (B := C * C) (by positivity) (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
    hpos (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
  · exact (((key x h1 h2).2.1).differentiableAt (by norm_num)).hasDerivAt
  · exact ((((key x h1 h2).2.1).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  · calc _ ≤ C * δ := (key x h1 h2).2.2.1
      _ ≤ C * (C * sigmaDelta δ (aOfX x)) := by gcongr; exact hδf x h1 h2
      _ = _ := by ring
  · calc _ ≤ C * δ := (key x h1 h2).2.2.2
      _ ≤ C * (C * sigmaDelta δ (aOfX x)) := by gcongr; exact hδf x h1 h2
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.WOn.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WOn.comp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.WOn.one_sub_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WOn.one_sub_exp_neg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.regX_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regX_of_bdd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.sigma_regX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigma_regX

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
