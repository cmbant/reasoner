module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Ext

/-!
# FIVE-U package E8, part 36: a calculus of positive regular functions on `[1, A]` (step C5.2)

`WeightOn A w w1 w2 C`: `WeightHyp` with the hypotheses only on `1 ≤ a ≤ A` (`w > 0`, `|w'| ≤ C w/a`, `|w''| ≤ C w/a²`).

* `weightOn_extend`: a `WeightOn` function agrees on `[1, A/2]` with a global `WeightHyp` function (constant `extC K C`);
* `WeightOn.mul`, `WeightOn.add`, `WeightOn.const_mul`: products (constant `C + D + 2CD`), sums (constant `max C D`),
  positive multiples;
* `weightOn_comp`: a function `f(x)` with `|f'| ≤ C_f f/ρ(x)`, `|f''| ≤ C_f f/ρ(x)²` composed with a curve `x(a)` with
  `|x'| ≤ C_x ρ(x)/a`, `|x''| ≤ C_x ρ(x)/a²` is a `WeightOn` function (`ρ` is any positive gauge, e.g. `x - ξ_*`).

These are the closure properties needed for the real-index height of the middle band (`cts:design`: every term is positive with
`|∂_k| ≲ term/k`, `|∂_k²| ≲ term/k²`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperE6

/-- `WeightHyp` with the hypotheses only on `1 ≤ a ≤ A`. -/
structure WeightOn (A : ℝ) (w w1 w2 : ℝ → ℝ) (C : ℝ) : Prop where
  c0 : 0 ≤ C
  d0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt w (w1 a) a
  d1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt w1 (w2 a) a
  pos : ∀ a : ℝ, 1 ≤ a → a ≤ A → 0 < w a
  b1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |w1 a| ≤ C * w a / a
  b2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |w2 a| ≤ C * w a / a ^ 2

lemma WeightHyp.on {w w1 w2 : ℝ → ℝ} {C : ℝ} (A : ℝ) (h : WeightHyp w w1 w2 C) : WeightOn A w w1 w2 C :=
  ⟨h.c0, fun a ha _ => h.d0 a ha, fun a ha _ => h.d1 a ha, fun a ha _ => h.pos a ha, fun a ha _ => h.b1 a ha,
    fun a ha _ => h.b2 a ha⟩

lemma WeightOn.mono {A : ℝ} {w w1 w2 : ℝ → ℝ} {C D : ℝ} (h : WeightOn A w w1 w2 C) (hCD : C ≤ D) :
    WeightOn A w w1 w2 D :=
  ⟨h.c0.trans hCD, h.d0, h.d1, h.pos, fun a ha haA => (h.b1 a ha haA).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (h.pos a ha haA).le) (by linarith)),
    fun a ha haA => (h.b2 a ha haA).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (h.pos a ha haA).le) (by positivity))⟩

lemma WeightOn.restrict {A B : ℝ} {w w1 w2 : ℝ → ℝ} {C : ℝ} (h : WeightOn A w w1 w2 C) (hBA : B ≤ A) :
    WeightOn B w w1 w2 C :=
  ⟨h.c0, fun a ha haB => h.d0 a ha (haB.trans hBA), fun a ha haB => h.d1 a ha (haB.trans hBA),
    fun a ha haB => h.pos a ha (haB.trans hBA), fun a ha haB => h.b1 a ha (haB.trans hBA),
    fun a ha haB => h.b2 a ha (haB.trans hBA)⟩

/-- **Extension of a `WeightOn` function to a global `WeightHyp` function.** -/
theorem weightOn_extend : ∃ K : ℝ, 0 < K ∧ ∀ (A : ℝ) (w w1 w2 : ℝ → ℝ) (C : ℝ), 2 ≤ A → WeightOn A w w1 w2 C →
    ∃ W W1 W2 : ℝ → ℝ, WeightHyp W W1 W2 (extC K C) ∧ ∀ a : ℝ, 1 ≤ a → a ≤ A / 2 → W a = w a := by
  obtain ⟨K, hK, hext⟩ := logRegOn_extend
  refine ⟨K, hK, fun A w w1 w2 C hA h => ?_⟩
  have hlr := logRegOn_log (A := A) (f := w) (f1 := w1) (f2 := w2) h.c0 h.d0 h.d1 h.pos h.b1 h.b2
  obtain ⟨v, v1, v2, hv, hveq⟩ := hext A _ _ _ _ hA hlr
  refine ⟨_, _, _, hv.exp_weight, fun a ha ha2 => ?_⟩
  show Real.exp (v a) = w a
  rw [hveq a ha ha2]
  exact Real.exp_log (h.pos a ha (by linarith))

/-- Products. -/
lemma WeightOn.mul {A : ℝ} {f f1 f2 g g1 g2 : ℝ → ℝ} {C D : ℝ} (hf : WeightOn A f f1 f2 C)
    (hg : WeightOn A g g1 g2 D) :
    WeightOn A (fun a => f a * g a) (fun a => f1 a * g a + f a * g1 a)
      (fun a => f2 a * g a + 2 * (f1 a * g1 a) + f a * g2 a) (C + D + 2 * C * D) := by
  have hC := hf.c0
  have hD := hg.c0
  refine ⟨by positivity, fun a ha haA => (hf.d0 a ha haA).mul (hg.d0 a ha haA), fun a ha haA => ?_,
    fun a ha haA => mul_pos (hf.pos a ha haA) (hg.pos a ha haA), fun a ha haA => ?_, fun a ha haA => ?_⟩
  · have := ((hf.d1 a ha haA).mul (hg.d0 a ha haA)).add ((hf.d0 a ha haA).mul (hg.d1 a ha haA))
    exact this.congr_deriv (by ring)
  · have ha0 : 0 < a := by linarith
    have hfp := hf.pos a ha haA
    have hgp := hg.pos a ha haA
    have e1 := hf.b1 a ha haA
    have e2 := hg.b1 a ha haA
    rw [le_div_iff₀ ha0] at e1 e2 ⊢
    calc |f1 a * g a + f a * g1 a| * a ≤ (|f1 a| * g a + f a * |g1 a|) * a := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hgp, abs_of_pos hfp]
      _ = |f1 a| * a * g a + f a * (|g1 a| * a) := by ring
      _ ≤ C * f a * g a + f a * (D * g a) := by
          gcongr
      _ ≤ (C + D + 2 * C * D) * (f a * g a) := by
          nlinarith only [mul_pos hfp hgp, mul_nonneg (mul_nonneg hC hD) (mul_pos hfp hgp).le]
  · have ha0 : 0 < a := by linarith
    have hfp := hf.pos a ha haA
    have hgp := hg.pos a ha haA
    have e1 := hf.b1 a ha haA
    have e2 := hg.b1 a ha haA
    have e3 := hf.b2 a ha haA
    have e4 := hg.b2 a ha haA
    rw [le_div_iff₀ ha0] at e1 e2
    rw [le_div_iff₀ (by positivity)] at e3 e4 ⊢
    have t1 : |f1 a| * |g1 a| * a ^ 2 ≤ C * f a * (D * g a) := by
      have := mul_le_mul e1 e2 (by positivity) (by positivity)
      nlinarith only [this]
    calc |f2 a * g a + 2 * (f1 a * g1 a) + f a * g2 a| * a ^ 2
        ≤ (|f2 a| * g a + 2 * (|f1 a| * |g1 a|) + f a * |g2 a|) * a ^ 2 := by
          gcongr
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_of_pos hgp]
          · rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          · rw [abs_mul, abs_of_pos hfp]
      _ = |f2 a| * a ^ 2 * g a + 2 * (|f1 a| * |g1 a| * a ^ 2) + f a * (|g2 a| * a ^ 2) := by ring
      _ ≤ C * f a * g a + 2 * (C * f a * (D * g a)) + f a * (D * g a) := by gcongr
      _ ≤ (C + D + 2 * C * D) * (f a * g a) := by nlinarith only [mul_pos hfp hgp, hC, hD]

/-- Sums of positive regular functions. -/
lemma WeightOn.add {A : ℝ} {f f1 f2 g g1 g2 : ℝ → ℝ} {C D : ℝ} (hf : WeightOn A f f1 f2 C)
    (hg : WeightOn A g g1 g2 D) :
    WeightOn A (fun a => f a + g a) (fun a => f1 a + g1 a) (fun a => f2 a + g2 a) (max C D) := by
  have hC := hf.c0
  refine ⟨hC.trans (le_max_left _ _), fun a ha haA => (hf.d0 a ha haA).add (hg.d0 a ha haA),
    fun a ha haA => (hf.d1 a ha haA).add (hg.d1 a ha haA),
    fun a ha haA => add_pos (hf.pos a ha haA) (hg.pos a ha haA), fun a ha haA => ?_, fun a ha haA => ?_⟩
  · have ha0 : 0 < a := by linarith
    have hfp := hf.pos a ha haA
    have hgp := hg.pos a ha haA
    have e1 := hf.b1 a ha haA
    have e2 := hg.b1 a ha haA
    rw [le_div_iff₀ ha0] at e1 e2 ⊢
    have m1 := mul_le_mul_of_nonneg_right (le_max_left C D) hfp.le
    have m2 := mul_le_mul_of_nonneg_right (le_max_right C D) hgp.le
    have := abs_add_le (f1 a) (g1 a)
    nlinarith only [this, e1, e2, m1, m2, ha0]
  · have ha0 : 0 < a := by linarith
    have hfp := hf.pos a ha haA
    have hgp := hg.pos a ha haA
    have e1 := hf.b2 a ha haA
    have e2 := hg.b2 a ha haA
    rw [le_div_iff₀ (by positivity)] at e1 e2 ⊢
    have m1 := mul_le_mul_of_nonneg_right (le_max_left C D) hfp.le
    have m2 := mul_le_mul_of_nonneg_right (le_max_right C D) hgp.le
    have := abs_add_le (f2 a) (g2 a)
    nlinarith only [this, e1, e2, m1, m2, sq_nonneg a]

/-- Positive multiples. -/
lemma WeightOn.const_mul {A : ℝ} {f f1 f2 : ℝ → ℝ} {C : ℝ} (k : ℝ) (hk : 0 < k) (hf : WeightOn A f f1 f2 C) :
    WeightOn A (fun a => k * f a) (fun a => k * f1 a) (fun a => k * f2 a) C := by
  refine ⟨hf.c0, fun a ha haA => (hf.d0 a ha haA).const_mul k, fun a ha haA => (hf.d1 a ha haA).const_mul k,
    fun a ha haA => mul_pos hk (hf.pos a ha haA), fun a ha haA => ?_, fun a ha haA => ?_⟩
  · rw [abs_mul, abs_of_pos hk]
    calc k * |f1 a| ≤ k * (C * f a / a) := mul_le_mul_of_nonneg_left (hf.b1 a ha haA) hk.le
      _ = C * (k * f a) / a := by ring
  · rw [abs_mul, abs_of_pos hk]
    calc k * |f2 a| ≤ k * (C * f a / a ^ 2) := mul_le_mul_of_nonneg_left (hf.b2 a ha haA) hk.le
      _ = C * (k * f a) / a ^ 2 := by ring

/-- **Composition with a curve.**  `f` is regular relative to the gauge `ρ` and the curve `x(a)` moves like `ρ/a`. -/
theorem weightOn_comp {A : ℝ} {f f1 f2 ρ x x1 x2 : ℝ → ℝ} {Cf Cx : ℝ} (hCf : 0 ≤ Cf) (hCx : 0 ≤ Cx)
    (hf0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt f (f1 (x a)) (x a))
    (hfp : ∀ a : ℝ, 1 ≤ a → a ≤ A → 0 < f (x a))
    (hρ : ∀ a : ℝ, 1 ≤ a → a ≤ A → 0 < ρ (x a))
    (hfb1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |f1 (x a)| ≤ Cf * f (x a) / ρ (x a))
    (hfb2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |f2 (x a)| ≤ Cf * f (x a) / ρ (x a) ^ 2)
    (hx0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt x (x1 a) a)
    (_hx1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt x1 (x2 a) a)
    (hxb1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |x1 a| ≤ Cx * ρ (x a) / a)
    (hxb2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |x2 a| ≤ Cx * ρ (x a) / a ^ 2)
    (hd : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt (fun a => f1 (x a) * x1 a) (f2 (x a) * x1 a * x1 a + f1 (x a) * x2 a) a) :
    WeightOn A (fun a => f (x a)) (fun a => f1 (x a) * x1 a)
      (fun a => f2 (x a) * x1 a * x1 a + f1 (x a) * x2 a) (Cf * Cx + Cf * Cx ^ 2 + Cf * Cx) := by
  refine ⟨by positivity, fun a ha haA => ?_, hd, hfp, fun a ha haA => ?_, fun a ha haA => ?_⟩
  · exact (hf0 a ha haA).comp a (hx0 a ha haA)
  · have ha0 : 0 < a := by linarith
    have hr := hρ a ha haA
    have hfp' := hfp a ha haA
    have e1 := hfb1 a ha haA
    have e2 := hxb1 a ha haA
    rw [le_div_iff₀ hr] at e1
    rw [le_div_iff₀ ha0] at e2
    rw [le_div_iff₀ ha0, abs_mul]
    have : |f1 (x a)| * |x1 a| * a ≤ Cf * f (x a) / ρ (x a) * (Cx * ρ (x a)) := by
      have h3 : |f1 (x a)| ≤ Cf * f (x a) / ρ (x a) := by rwa [le_div_iff₀ hr]
      calc |f1 (x a)| * |x1 a| * a = |f1 (x a)| * (|x1 a| * a) := by ring
        _ ≤ Cf * f (x a) / ρ (x a) * (Cx * ρ (x a)) :=
          mul_le_mul h3 e2 (by positivity) (by positivity)
    calc |f1 (x a)| * |x1 a| * a ≤ _ := this
      _ = Cf * Cx * f (x a) := by field_simp
      _ ≤ (Cf * Cx + Cf * Cx ^ 2 + Cf * Cx) * f (x a) := by
        have := mul_pos hfp' hfp'
        nlinarith only [hfp', mul_nonneg hCf (sq_nonneg Cx), mul_nonneg hCf hCx]
  · have ha0 : 0 < a := by linarith
    have hr := hρ a ha haA
    have hfp' := hfp a ha haA
    have g1 : |f1 (x a)| ≤ Cf * f (x a) / ρ (x a) := hfb1 a ha haA
    have g2 : |f2 (x a)| ≤ Cf * f (x a) / ρ (x a) ^ 2 := hfb2 a ha haA
    have h1 : |x1 a| ≤ Cx * ρ (x a) / a := hxb1 a ha haA
    have h2 : |x2 a| ≤ Cx * ρ (x a) / a ^ 2 := hxb2 a ha haA
    have t1 : |f2 (x a) * x1 a * x1 a| ≤ Cf * f (x a) / ρ (x a) ^ 2 * (Cx * ρ (x a) / a) * (Cx * ρ (x a) / a) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul g2 h1 (abs_nonneg _) (by positivity)) h1 (abs_nonneg _) (by positivity)
    have t2 : |f1 (x a) * x2 a| ≤ Cf * f (x a) / ρ (x a) * (Cx * ρ (x a) / a ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul g1 h2 (abs_nonneg _) (by positivity)
    calc |f2 (x a) * x1 a * x1 a + f1 (x a) * x2 a| ≤ |f2 (x a) * x1 a * x1 a| + |f1 (x a) * x2 a| := abs_add_le _ _
      _ ≤ Cf * f (x a) / ρ (x a) ^ 2 * (Cx * ρ (x a) / a) * (Cx * ρ (x a) / a) +
          Cf * f (x a) / ρ (x a) * (Cx * ρ (x a) / a ^ 2) := add_le_add t1 t2
      _ = (Cf * Cx ^ 2 + Cf * Cx) * f (x a) / a ^ 2 := by field_simp
      _ ≤ (Cf * Cx + Cf * Cx ^ 2 + Cf * Cx) * f (x a) / a ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hCf hCx]) hfp'.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.weightOn_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightOn_extend

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.weightOn_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightOn_comp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
