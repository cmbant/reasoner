module

public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTBounds

/-!
# Paper J, WP4: Weighted Transport — Derivative Bounds & `C^m` Regularity across `α = 0`

Builds on `PCCoordWTBounds.lean` to establish:
1. Scaling identity `wtGreenR_rescale` and `a = 1` inner derivative bounds for `i ≤ 3`,
   yielding `|∂_x^i (wtGreenR lam a F) x| ≤ C * M * a^{q - 1 - i}` on `[0, 2 a]`.
2. `C^m` regularity (`m = 1` for `q ≥ 3`, `m = 3` for `q ≥ 5`) of `wtGreenZero` at `x = 0`,
   hence `ContDiffOn ℝ m (wtSolR lam R α) (Icc (-R0) R0)` for ALL `α ∈ [-α0, α0]`.
3. Unified derivative bounds `|∂_x^i (wtSolR lam R α) x| ≤ C_i * M * (max |x| √|α|)^{q - 1 - i}`
   for `i ≤ m`, uniformly in `α ∈ [-α0, α0]` and `x ∈ [-R0, R0]`.

All proofs use the `a = 1` rescaling in the inner region `|x| ≤ 2√α` and the algebraic ODE
formulas (`wt_ode_higher_derivs`) in the outer / nonpositive region `|x^2 - α| ≥ (3/4) ρ^2`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. Scaling lemmas for `iteratedDerivWithin` and `wtGreenR` -/

/-- `iteratedDerivWithin` under affine map `x ↦ d + c * x` from `[a, b]` into `[A, B]`. -/
lemma iteratedDerivWithin_comp_affine {d c a b A B : ℝ} (hab : a < b) (hAB : A < B)
    (hmaps : MapsTo (fun y => d + c * y) (Icc a b) (Icc A B))
    (n : ℕ) : ∀ (h : ℝ → ℝ),
    ContDiffOn ℝ (n : WithTop ℕ∞) h (Icc A B) →
    ∀ x ∈ Icc a b,
      iteratedDerivWithin n (fun y => h (d + c * y)) (Icc a b) x =
        c ^ n * iteratedDerivWithin n h (Icc A B) (d + c * x) := by
  have hud1 : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hud2 : UniqueDiffOn ℝ (Icc A B) := uniqueDiffOn_Icc hAB
  induction n with
  | zero =>
    intro h _ x _
    simp [iteratedDerivWithin_zero]
  | succ n ih =>
    intro h hh x hx
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ∞) + 1 := by norm_cast
    rw [hsucc, contDiffOn_succ_iff_derivWithin hud2] at hh
    have hderiv : ∀ y ∈ Icc a b,
        derivWithin (fun z => h (d + c * z)) (Icc a b) y =
          c * derivWithin h (Icc A B) (d + c * y) := by
      intro y hy
      have hd1 : HasDerivWithinAt (fun z => d + c * z) c (Icc a b) y :=
        (((hasDerivAt_id y).const_mul c).const_add d).congr_deriv (by ring) |>.hasDerivWithinAt
      have hd2 : HasDerivWithinAt h (derivWithin h (Icc A B) (d + c * y)) (Icc A B) (d + c * y) :=
        (hh.1 (d + c * y) (hmaps hy)).hasDerivWithinAt
      have hcomp := (hd2.comp y hd1 hmaps).derivWithin (hud1 y hy)
      change derivWithin (h ∘ fun z => d + c * z) (Icc a b) y = c * derivWithin h (Icc A B) (d + c * y)
      rw [hcomp]; ring
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ']
    have hcong : iteratedDerivWithin n (derivWithin (fun z => h (d + c * z)) (Icc a b)) (Icc a b) x =
        iteratedDerivWithin n (fun y => c * derivWithin h (Icc A B) (d + c * y)) (Icc a b) x :=
      iteratedDerivWithin_congr hderiv hx
    rw [hcong, iteratedDerivWithin_const_mul_field, ih _ hh.2.2 x hx]
    ring

/-- `iteratedDerivWithin` under positive linear scaling `x ↦ c * x` on `[a, b]`. -/
lemma iteratedDerivWithin_comp_mul_left {c a b : ℝ} (hc : 0 < c) (hab : a < b)
    (n : ℕ) (h : ℝ → ℝ) (hh : ContDiffOn ℝ (n : WithTop ℕ∞) h (Icc (c * a) (c * b)))
    {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin n (fun y => h (c * y)) (Icc a b) x =
      c ^ n * iteratedDerivWithin n h (Icc (c * a) (c * b)) (c * x) := by
  have h1 := iteratedDerivWithin_comp_affine (d := 0) (c := c) hab (mul_lt_mul_of_pos_left hab hc)
    (fun y hy => ⟨by simpa only [zero_add] using mul_le_mul_of_nonneg_left hy.1 hc.le,
      by simpa only [zero_add] using mul_le_mul_of_nonneg_left hy.2 hc.le⟩)
    n h hh x hx
  simpa only [zero_add] using h1

/-- Scaling identity for `wtGreenR`: `wtGreenR lam a F x = a⁻¹ * wtGreenR lam 1 (F(a·)) (a⁻¹ x)`. -/
lemma wtGreenR_rescale {lam a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) {x : ℝ} (hx : -a < x) :
    wtGreenR lam a F x = a⁻¹ * wtGreenR lam 1 (fun t => F (a * t)) (a⁻¹ * x) := by
  unfold wtGreenR
  have hxa : 0 < x + a := by linarith only [hx]
  have h1 : (x + a) ^ (-lam / 2) = a ^ (-lam / 2) * (a⁻¹ * x + 1) ^ (-lam / 2) := by
    have hrew : x + a = a * (a⁻¹ * x + 1) := by field_simp [ha.ne']
    have hpos0 : 0 < a⁻¹ * x + 1 := by
      rw [show a⁻¹ * x + 1 = (x + a) / a by field_simp [ha.ne']]; exact div_pos hxa ha
    rw [hrew, Real.mul_rpow ha.le hpos0.le]
  have h2 : ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a)) =
      a ^ (lam / 2 - 1) * ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * 1 + u ^ 2 * (a⁻¹ * x - 1)) ^ (lam / 2 - 1) *
        F (a * (1 + u ^ 2 * (a⁻¹ * x - 1))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hpos : 0 < 2 * 1 + u ^ 2 * (a⁻¹ * x - 1) := by
      have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
      have h3 : 0 < a⁻¹ * x + 1 := by
        rw [show a⁻¹ * x + 1 = (x + a) / a by field_simp [ha.ne']]; exact div_pos hxa ha
      have hrew0 : 2 * 1 + u ^ 2 * (a⁻¹ * x - 1) = 2 * (1 - u ^ 2) + u ^ 2 * (a⁻¹ * x + 1) := by ring
      rcases eq_or_lt_of_le hu2.1 with h0 | hpos
      · rw [← h0]; norm_num
      · nlinarith only [hrew0, hu2.2, hpos, h3]
    have hrew1 : 2 * a + u ^ 2 * (x - a) = a * (2 * 1 + u ^ 2 * (a⁻¹ * x - 1)) := by field_simp [ha.ne']
    have hrew2 : a + u ^ 2 * (x - a) = a * (1 + u ^ 2 * (a⁻¹ * x - 1)) := by field_simp [ha.ne']
    rw [hrew1, hrew2, Real.mul_rpow ha.le hpos.le]; ring
  rw [h1, h2]
  have hap : a ^ (-lam / 2) * a ^ (lam / 2 - 1) = a⁻¹ := by
    rw [← Real.rpow_add ha, show -lam / 2 + (lam / 2 - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  calc 2 * (a ^ (-lam / 2) * (a⁻¹ * x + 1) ^ (-lam / 2)) *
        (a ^ (lam / 2 - 1) * ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * 1 + u ^ 2 * (a⁻¹ * x - 1)) ^ (lam / 2 - 1) *
          F (a * (1 + u ^ 2 * (a⁻¹ * x - 1))))
      = (a ^ (-lam / 2) * a ^ (lam / 2 - 1)) * (2 * (a⁻¹ * x + 1) ^ (-lam / 2) *
        ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * 1 + u ^ 2 * (a⁻¹ * x - 1)) ^ (lam / 2 - 1) *
          F (a * (1 + u ^ 2 * (a⁻¹ * x - 1)))) := by ring
    _ = a⁻¹ * (2 * (a⁻¹ * x + 1) ^ (-lam / 2) *
        ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * 1 + u ^ 2 * (a⁻¹ * x - 1)) ^ (lam / 2 - 1) *
          F (a * (1 + u ^ 2 * (a⁻¹ * x - 1)))) := by rw [hap]

/-! ### 2. Unit-scale (`a = 1`) inner derivative bounds on `[0, 2]` for `i ≤ 3` -/

/-- Explicit derivative bound constant for `wtGreenR lam 1 G` on `[0, 2]`. -/
noncomputable def wtCinner (lam : ℝ) : ℝ :=
  128 * (lam + 4) ^ 6 * (3 : ℝ) ^ (lam / 2)

lemma wtCinner_pos {lam : ℝ} (hlam : 1 ≤ lam) : 0 < wtCinner lam := by
  unfold wtCinner; positivity

/-- Helper: Leibniz-rule bound for `i ≤ 3` derivatives of a product `f * g` on `[0, 2]`. -/
lemma iteratedDerivWithin_mul_bound_le3 {f g : ℝ → ℝ} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (_hMg : 0 ≤ Mg)
    {k : ℕ} (hk : k ≤ 3)
    (hf : ContDiffOn ℝ (k : WithTop ℕ∞) f (Icc 0 2))
    (hg : ContDiffOn ℝ (k : WithTop ℕ∞) g (Icc 0 2))
    (hfb : ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin j f (Icc 0 2) x| ≤ Mf)
    (hgb : ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin j g (Icc 0 2) x| ≤ Mg) :
    ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin k (fun y => f y * g y) (Icc 0 2) x| ≤ 2 ^ k * Mf * Mg := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hid2 : ∀ φ : ℝ → ℝ, iteratedDerivWithin 2 φ (Icc (0 : ℝ) 2) =
      derivWithin (derivWithin φ (Icc 0 2)) (Icc 0 2) := fun φ => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  intro x hx
  rcases Nat.le_succ_iff.mp hk with hk2 | rfl
  · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
    · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
      · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk0
        simp only [iteratedDerivWithin_zero, pow_zero, one_mul, abs_mul]
        exact mul_le_mul (hfb 0 le_rfl x hx) (hgb 0 le_rfl x hx) (abs_nonneg _) hMf
      · -- k = 1
        rw [iteratedDerivWithin_one]
        have df : HasDerivWithinAt f (derivWithin f (Icc 0 2) x) (Icc 0 2) x :=
          (hf.differentiableOn one_ne_zero x hx).hasDerivWithinAt
        have dg : HasDerivWithinAt g (derivWithin g (Icc 0 2) x) (Icc 0 2) x :=
          (hg.differentiableOn one_ne_zero x hx).hasDerivWithinAt
        have hdmul : derivWithin (fun y => f y * g y) (Icc 0 2) x =
            derivWithin f (Icc 0 2) x * g x + f x * derivWithin g (Icc 0 2) x :=
          (df.mul dg).derivWithin (hud x hx)
        rw [hdmul]
        have hf0 := hfb 0 (by omega) x hx; rw [iteratedDerivWithin_zero] at hf0
        have hf1 := hfb 1 le_rfl x hx; rw [iteratedDerivWithin_one] at hf1
        have hg0 := hgb 0 (by omega) x hx; rw [iteratedDerivWithin_zero] at hg0
        have hg1 := hgb 1 le_rfl x hx; rw [iteratedDerivWithin_one] at hg1
        calc |derivWithin f (Icc 0 2) x * g x + f x * derivWithin g (Icc 0 2) x|
            ≤ |derivWithin f (Icc 0 2) x| * |g x| + |f x| * |derivWithin g (Icc 0 2) x| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ Mf * Mg + Mf * Mg := add_le_add
              (mul_le_mul hf1 hg0 (abs_nonneg _) hMf) (mul_le_mul hf0 hg1 (abs_nonneg _) hMf)
          _ = 2 ^ 1 * Mf * Mg := by ring
    · -- k = 2
      have hf1 : ContDiffOn ℝ 1 (derivWithin f (Icc 0 2)) (Icc 0 2) := by
        rw [show ((2 : ℕ) : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hf
        exact hf.2.2
      have hg1 : ContDiffOn ℝ 1 (derivWithin g (Icc 0 2)) (Icc 0 2) := by
        rw [show ((2 : ℕ) : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hg
        exact hg.2.2
      have hd1 : EqOn (derivWithin (fun y => f y * g y) (Icc 0 2))
          (fun y => derivWithin f (Icc 0 2) y * g y + f y * derivWithin g (Icc 0 2) y) (Icc 0 2) := by
        intro y hy
        have df := ((hf.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
        have dg := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
        exact (df.mul dg).derivWithin (hud y hy)
      rw [hid2, derivWithin_congr hd1 (hd1 hx)]
      have df0 := ((hf.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have dg0 := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have df1 := (hf1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have dg1 := (hg1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have hdm2 : derivWithin (fun y => derivWithin f (Icc 0 2) y * g y + f y * derivWithin g (Icc 0 2) y) (Icc 0 2) x =
          derivWithin (derivWithin f (Icc 0 2)) (Icc 0 2) x * g x +
          derivWithin f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
          (derivWithin f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
            f x * derivWithin (derivWithin g (Icc 0 2)) (Icc 0 2) x) :=
        ((df1.mul dg0).add (df0.mul dg1)).derivWithin (hud x hx)
      rw [hdm2]
      have hf0 := hfb 0 (by omega) x hx; rw [iteratedDerivWithin_zero] at hf0
      have hf1' := hfb 1 (by omega) x hx; rw [iteratedDerivWithin_one] at hf1'
      have hf2 := hfb 2 le_rfl x hx; rw [hid2] at hf2
      have hg0 := hgb 0 (by omega) x hx; rw [iteratedDerivWithin_zero] at hg0
      have hg1' := hgb 1 (by omega) x hx; rw [iteratedDerivWithin_one] at hg1'
      have hg2 := hgb 2 le_rfl x hx; rw [hid2] at hg2
      have htri : ∀ a b c d : ℝ, |a + b + (c + d)| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
        (abs_add_le _ _).trans (by linarith only [abs_add_le a b, abs_add_le c d])
      calc |derivWithin (derivWithin f (Icc 0 2)) (Icc 0 2) x * g x +
              derivWithin f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
              (derivWithin f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
                f x * derivWithin (derivWithin g (Icc 0 2)) (Icc 0 2) x)|
          ≤ |derivWithin (derivWithin f (Icc 0 2)) (Icc 0 2) x| * |g x| +
            |derivWithin f (Icc 0 2) x| * |derivWithin g (Icc 0 2) x| +
            |derivWithin f (Icc 0 2) x| * |derivWithin g (Icc 0 2) x| +
            |f x| * |derivWithin (derivWithin g (Icc 0 2)) (Icc 0 2) x| := by
              refine (htri _ _ _ _).trans_eq ?_; simp only [abs_mul]
        _ ≤ Mf * Mg + Mf * Mg + Mf * Mg + Mf * Mg := by
              nlinarith only [hf0, hf1', hf2, hg0, hg1', hg2, hMf, abs_nonneg (g x),
                abs_nonneg (derivWithin g (Icc 0 2) x), abs_nonneg (derivWithin (derivWithin g (Icc 0 2)) (Icc 0 2) x)]
        _ = 2 ^ 2 * Mf * Mg := by ring
  · -- k = 3
    have hf1 : ContDiffOn ℝ 2 (derivWithin f (Icc 0 2)) (Icc 0 2) := by
      rw [show ((3 : ℕ) : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hf
      exact hf.2.2
    have hg1 : ContDiffOn ℝ 2 (derivWithin g (Icc 0 2)) (Icc 0 2) := by
      rw [show ((3 : ℕ) : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hg
      exact hg.2.2
    have hf2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f (Icc 0 2)) (Icc 0 2) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hf1
      rw [hid2]; exact hf1.2.2
    have hg2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 g (Icc 0 2)) (Icc 0 2) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hg1
      rw [hid2]; exact hg1.2.2
    have hd1 : EqOn (derivWithin (fun y => f y * g y) (Icc 0 2))
        (fun y => derivWithin f (Icc 0 2) y * g y + f y * derivWithin g (Icc 0 2) y) (Icc 0 2) := by
      intro y hy
      have df := ((hf.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have dg := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
      exact (df.mul dg).derivWithin (hud y hy)
    have hd2 : EqOn (iteratedDerivWithin 2 (fun y => f y * g y) (Icc 0 2))
        (fun y => iteratedDerivWithin 2 f (Icc 0 2) y * g y +
          2 * derivWithin f (Icc 0 2) y * derivWithin g (Icc 0 2) y +
          f y * iteratedDerivWithin 2 g (Icc 0 2) y) (Icc 0 2) := by
      intro y hy
      rw [hid2, derivWithin_congr hd1 (hd1 hy)]
      have df0 := ((hf.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have dg0 := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have df1 : HasDerivWithinAt (derivWithin f (Icc 0 2)) (iteratedDerivWithin 2 f (Icc 0 2) y) (Icc 0 2) y := by
        rw [hid2]; exact ((hf1.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have dg1 : HasDerivWithinAt (derivWithin g (Icc 0 2)) (iteratedDerivWithin 2 g (Icc 0 2) y) (Icc 0 2) y := by
        rw [hid2]; exact ((hg1.of_le (by norm_num)).differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have hdm2 : derivWithin (fun y => derivWithin f (Icc 0 2) y * g y + f y * derivWithin g (Icc 0 2) y) (Icc 0 2) y =
          iteratedDerivWithin 2 f (Icc 0 2) y * g y + derivWithin f (Icc 0 2) y * derivWithin g (Icc 0 2) y +
          (derivWithin f (Icc 0 2) y * derivWithin g (Icc 0 2) y + f y * iteratedDerivWithin 2 g (Icc 0 2) y) :=
        ((df1.mul dg0).add (df0.mul dg1)).derivWithin (hud y hy)
      rw [hdm2]; ring
    have h3eq : iteratedDerivWithin 3 (fun y => f y * g y) (Icc 0 2) x =
        derivWithin (iteratedDerivWithin 2 (fun y => f y * g y) (Icc 0 2)) (Icc 0 2) x :=
      congrFun (iteratedDerivWithin_succ (n := 2)) x
    rw [h3eq, derivWithin_congr hd2 (hd2 hx)]
    have df0 := ((hf.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have dg0 := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have df1 : HasDerivWithinAt (derivWithin f (Icc 0 2)) (iteratedDerivWithin 2 f (Icc 0 2) x) (Icc 0 2) x := by
      rw [hid2]; exact ((hf1.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have dg1 : HasDerivWithinAt (derivWithin g (Icc 0 2)) (iteratedDerivWithin 2 g (Icc 0 2) x) (Icc 0 2) x := by
      rw [hid2]; exact ((hg1.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have df2 : HasDerivWithinAt (iteratedDerivWithin 2 f (Icc 0 2)) (iteratedDerivWithin 3 f (Icc 0 2) x) (Icc 0 2) x := by
      rw [congrFun (iteratedDerivWithin_succ (n := 2)) x]
      exact (hf2.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have dg2 : HasDerivWithinAt (iteratedDerivWithin 2 g (Icc 0 2)) (iteratedDerivWithin 3 g (Icc 0 2) x) (Icc 0 2) x := by
      rw [congrFun (iteratedDerivWithin_succ (n := 2)) x]
      exact (hg2.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hder : derivWithin (fun y => iteratedDerivWithin 2 f (Icc 0 2) y * g y +
          2 * derivWithin f (Icc 0 2) y * derivWithin g (Icc 0 2) y +
          f y * iteratedDerivWithin 2 g (Icc 0 2) y) (Icc 0 2) x =
        iteratedDerivWithin 3 f (Icc 0 2) x * g x + iteratedDerivWithin 2 f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
        (2 * iteratedDerivWithin 2 f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
          2 * derivWithin f (Icc 0 2) x * iteratedDerivWithin 2 g (Icc 0 2) x) +
        (derivWithin f (Icc 0 2) x * iteratedDerivWithin 2 g (Icc 0 2) x +
          f x * iteratedDerivWithin 3 g (Icc 0 2) x) :=
      (((df2.mul dg0).add ((df1.const_mul 2).mul dg1)).add (df0.mul dg2)).derivWithin (hud x hx)
    rw [hder]
    have hf0 := hfb 0 (by omega) x hx; rw [iteratedDerivWithin_zero] at hf0
    have hf1' := hfb 1 (by omega) x hx; rw [iteratedDerivWithin_one] at hf1'
    have hf2' := hfb 2 (by omega) x hx
    have hf3 := hfb 3 le_rfl x hx
    have hg0 := hgb 0 (by omega) x hx; rw [iteratedDerivWithin_zero] at hg0
    have hg1' := hgb 1 (by omega) x hx; rw [iteratedDerivWithin_one] at hg1'
    have hg2' := hgb 2 (by omega) x hx
    have hg3 := hgb 3 le_rfl x hx
    have hrew : iteratedDerivWithin 3 f (Icc 0 2) x * g x + iteratedDerivWithin 2 f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
        (2 * iteratedDerivWithin 2 f (Icc 0 2) x * derivWithin g (Icc 0 2) x +
          2 * derivWithin f (Icc 0 2) x * iteratedDerivWithin 2 g (Icc 0 2) x) +
        (derivWithin f (Icc 0 2) x * iteratedDerivWithin 2 g (Icc 0 2) x +
          f x * iteratedDerivWithin 3 g (Icc 0 2) x) =
        iteratedDerivWithin 3 f (Icc 0 2) x * g x +
          3 * (iteratedDerivWithin 2 f (Icc 0 2) x * derivWithin g (Icc 0 2) x) +
          3 * (derivWithin f (Icc 0 2) x * iteratedDerivWithin 2 g (Icc 0 2) x) +
          f x * iteratedDerivWithin 3 g (Icc 0 2) x := by ring
    rw [hrew]
    have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
      (abs_add_le _ _).trans (by linarith only [abs_add_le (a + b) c, abs_add_le a b])
    have h1 := htri (iteratedDerivWithin 3 f (Icc 0 2) x * g x)
      (3 * (iteratedDerivWithin 2 f (Icc 0 2) x * derivWithin g (Icc 0 2) x))
      (3 * (derivWithin f (Icc 0 2) x * iteratedDerivWithin 2 g (Icc 0 2) x))
      (f x * iteratedDerivWithin 3 g (Icc 0 2) x)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
    nlinarith only [h1, hf0, hf1', hf2', hf3, hg0, hg1', hg2', hg3, hMf,
      abs_nonneg (g x), abs_nonneg (derivWithin g (Icc 0 2) x),
      abs_nonneg (iteratedDerivWithin 2 g (Icc 0 2) x), abs_nonneg (iteratedDerivWithin 3 g (Icc 0 2) x)]

/-- Explicit derivative bound for `x ↦ (A + B * x) ^ p` on `[0, 2]` when `A + B * x ∈ [1, 3]` and `|B| ≤ 1`. -/
lemma iteratedDerivWithin_affine_rpow_bound_le3 {A B p : ℝ} (hB : |B| ≤ 1)
    (hlo : ∀ x ∈ Icc (0 : ℝ) 2, 1 ≤ A + B * x)
    (hhi : ∀ x ∈ Icc (0 : ℝ) 2, A + B * x ≤ 3)
    {j : ℕ} (hj : j ≤ 3) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    |iteratedDerivWithin j (fun y : ℝ => (A + B * y) ^ p) (Icc 0 2) x| ≤
      (|p| + 3) ^ j * (3 : ℝ) ^ (max p 0) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hpow_bd : ∀ (r : ℝ) (y : ℝ), y ∈ Icc (0 : ℝ) 2 → r ≤ p →
      (A + B * y) ^ r ≤ (3 : ℝ) ^ (max p 0) := by
    intro r y hy hr
    have h1 : 1 ≤ A + B * y := hlo y hy
    have h3 : A + B * y ≤ 3 := hhi y hy
    calc (A + B * y) ^ r ≤ (A + B * y) ^ (max p 0) :=
          Real.rpow_le_rpow_of_exponent_le h1 (hr.trans (le_max_left p 0))
      _ ≤ (3 : ℝ) ^ (max p 0) := Real.rpow_le_rpow (by linarith only [h1]) h3 (le_max_right p 0)
  have hd_step : ∀ (r : ℝ), EqOn (derivWithin (fun y : ℝ => (A + B * y) ^ r) (Icc 0 2))
      (fun y => r * B * (A + B * y) ^ (r - 1)) (Icc 0 2) := by
    intro r y hy
    have hpos : 0 < A + B * y := by linarith only [hlo y hy]
    have h1 : HasDerivAt (fun z : ℝ => A + B * z) B y :=
      ((hasDerivAt_id y).const_mul B |>.const_add A).congr_deriv (by ring)
    exact ((HasDerivAt.rpow_const (p := r) h1 (Or.inl hpos.ne')).congr_deriv (by ring)).hasDerivWithinAt.derivWithin (hud y hy)
  have hB_pow : ∀ n : ℕ, |B| ^ n ≤ 1 := fun n => pow_le_one₀ (abs_nonneg B) hB
  rcases Nat.le_succ_iff.mp hj with hj2 | rfl
  · rcases Nat.le_succ_iff.mp hj2 with hj1 | rfl
    · rcases Nat.le_succ_iff.mp hj1 with hj0 | rfl
      · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
        simp only [iteratedDerivWithin_zero, pow_zero, one_mul]
        rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith only [hlo x hx]) _)]
        exact hpow_bd p x hx le_rfl
      · rw [iteratedDerivWithin_one, hd_step p hx, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith only [hlo x hx]) _), pow_one]
        have h1 : |p| * |B| ≤ |p| + 3 := by nlinarith only [hB, abs_nonneg p]
        exact mul_le_mul h1 (hpow_bd (p - 1) x hx (by linarith)) (Real.rpow_nonneg (by linarith only [hlo x hx]) _) (by positivity)
    · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr (hd_step p) (hd_step p hx),
        derivWithin_const_mul_field (p * B), hd_step (p - 1) hx]
      have hrew : p * B * ((p - 1) * B * (A + B * x) ^ (p - 1 - 1)) =
          p * (p - 1) * B ^ 2 * (A + B * x) ^ (p - 2) := by ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith only [hlo x hx]) _)]
      have h1 : |p| * |p - 1| * |B| ^ 2 ≤ (|p| + 3) ^ 2 := by
        have hp1 : |p - 1| ≤ |p| + 1 := by
          have := abs_sub p 1; norm_num at this; exact this
        have hB2 : |B| ^ 2 ≤ 1 := hB_pow 2
        calc |p| * |p - 1| * |B| ^ 2 ≤ |p| * |p - 1| * 1 :=
              mul_le_mul_of_nonneg_left hB2 (by positivity)
          _ ≤ (|p| + 3) ^ 2 := by nlinarith only [hp1, abs_nonneg p, abs_nonneg (p - 1)]
      exact mul_le_mul h1 (hpow_bd (p - 2) x hx (by linarith)) (Real.rpow_nonneg (by linarith only [hlo x hx]) _) (by positivity)
  · have h2eq : EqOn (iteratedDerivWithin 2 (fun y : ℝ => (A + B * y) ^ p) (Icc 0 2))
        (fun y => (p * (p - 1) * B ^ 2) * (A + B * y) ^ (p - 2)) (Icc 0 2) := by
      intro y hy
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr (hd_step p) (hd_step p hy),
        derivWithin_const_mul_field (p * B), hd_step (p - 1) hy]; ring
    rw [congrFun (iteratedDerivWithin_succ (n := 2)) x, derivWithin_congr h2eq (h2eq hx),
      derivWithin_const_mul_field, hd_step (p - 2) hx]
    have hrew : p * (p - 1) * B ^ 2 * ((p - 2) * B * (A + B * x) ^ (p - 2 - 1)) =
        p * (p - 1) * (p - 2) * B ^ 3 * (A + B * x) ^ (p - 3) := by ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith only [hlo x hx]) _)]
    have hp1 : |p - 1| ≤ |p| + 1 := by have := abs_sub p 1; norm_num at this; exact this
    have hp2 : |p - 2| ≤ |p| + 2 := by have := abs_sub p 2; norm_num at this; exact this
    have hB3 : |B| ^ 3 ≤ 1 := hB_pow 3
    have h1 : |p| * |p - 1| * |p - 2| * |B| ^ 3 ≤ (|p| + 3) ^ 3 := by
      have ha : |p| * |p - 1| ≤ (|p| + 3) ^ 2 := by nlinarith only [hp1, abs_nonneg p, abs_nonneg (p - 1)]
      have hb : |p| * |p - 1| * |p - 2| ≤ (|p| + 3) ^ 3 := by
        calc |p| * |p - 1| * |p - 2| ≤ (|p| + 3) ^ 2 * (|p| + 3) :=
              mul_le_mul ha (by linarith only [hp2]) (abs_nonneg _) (by positivity)
          _ = (|p| + 3) ^ 3 := by ring
      calc |p| * |p - 1| * |p - 2| * |B| ^ 3 ≤ (|p| + 3) ^ 3 * 1 :=
            mul_le_mul hb hB3 (by positivity) (by positivity)
        _ = (|p| + 3) ^ 3 := mul_one _
    exact mul_le_mul h1 (hpow_bd (p - 3) x hx (by linarith)) (Real.rpow_nonneg (by linarith only [hlo x hx]) _) (by positivity)

/-- Unit-scale (`a = 1`) derivative bound for `wtGreenR lam 1 G` on `[0, 2]`:
if `G` is `C^k` (`k ≤ 3`) on `[0, 2]` with `|G^{(j)}| ≤ MG` for all `j ≤ k`, then
`|∂_x^k (wtGreenR lam 1 G) x| ≤ wtCinner lam * MG` for all `x ∈ [0, 2]`. -/
lemma wtGreenR_unit_deriv_le {lam MG : ℝ} (hlam : 1 ≤ lam) (hMG : 0 ≤ MG)
    {k : ℕ} (hk : k ≤ 3) {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ (k : WithTop ℕ∞) G (Icc 0 2))
    (hGb : ∀ j ≤ k, ∀ s ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin j G (Icc 0 2) s| ≤ MG)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    |iteratedDerivWithin k (wtGreenR lam 1 G) (Icc 0 2) x| ≤ wtCinner lam * MG := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  set P : ℝ → ℝ := fun y => 2 * (y + 1) ^ (-lam / 2)
  set K : ℝ → ℝ → ℝ := fun y u =>
    u ^ (lam - 1) * (2 * 1 + u ^ 2 * (y - 1)) ^ (lam / 2 - 1) * G (1 + u ^ 2 * (y - 1))
  set I : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..1, K y u
  have heq : wtGreenR lam 1 G = fun y => P y * I y := by ext y; rfl
  rw [heq]
  have hP_cd : ContDiffOn ℝ (k : WithTop ℕ∞) P (Icc 0 2) := by
    refine contDiffOn_const.mul ((contDiffOn_id.add contDiffOn_const).rpow_const_of_ne fun y hy => ?_)
    dsimp only [id]; linarith only [hy.1]
  have hP_bd : ∀ j ≤ k, ∀ y ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin j P (Icc 0 2) y| ≤ 2 * (lam + 3) ^ j := by
    intro j hj y hy
    have hP_eq : P = fun z => 2 * (1 + 1 * z) ^ (-lam / 2) := by ext z; dsimp only [P]; ring_nf
    rw [hP_eq, iteratedDerivWithin_const_mul_field, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := iteratedDerivWithin_affine_rpow_bound_le3 (A := 1) (B := 1) (p := -lam / 2)
      (by norm_num) (fun z hz => by linarith only [hz.1]) (fun z hz => by linarith only [hz.2]) (hj.trans hk) hy
    have hmax : max (-lam / 2) 0 = 0 := max_eq_right (by linarith only [hlam])
    have habs : |-lam / 2| + 3 ≤ lam + 3 := by rw [abs_of_neg (by linarith only [hlam])]; linarith only [hlam]
    rw [hmax, Real.rpow_zero, mul_one] at h1
    exact mul_le_mul_of_nonneg_left (h1.trans (pow_le_pow_left₀ (by positivity) habs j)) (by norm_num)
  have hK_cd : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (k : WithTop ℕ∞) (fun y => K y u) (Icc 0 2) := by
    intro u hu
    have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
    have hq : ContDiffOn ℝ (k : WithTop ℕ∞) (fun y => (2 * 1 + u ^ 2 * (y - 1)) ^ (lam / 2 - 1)) (Icc 0 2) :=
      (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))).rpow_const_of_ne
        fun y hy => by dsimp only [id]; nlinarith only [hu2.1, hu2.2, hy.1, hy.2]
    have hg : ContDiffOn ℝ (k : WithTop ℕ∞) (fun y => G (1 + u ^ 2 * (y - 1))) (Icc 0 2) :=
      hG.comp (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)))
        fun y hy => ⟨by nlinarith only [hu2.1, hu2.2, hy.1, hy.2], by nlinarith only [hu2.1, hu2.2, hy.1, hy.2]⟩
    exact (contDiffOn_const.mul hq).mul hg
  -- Continuity of `iteratedDerivWithin i (K · u) (Icc 0 2) y` on `[0,2] × [0,1]`
  -- follows from `wtGreenR_contDiffOn`! Actually, we get `I` is `C^k` and `iteratedDerivWithin i I`
  -- by applying `contDiffOn_integral_Icc` directly to `K`.
  -- Wait: let's prove `hK_cont` via `ContDiffOn` of `(y, u) ↦ ...`? Even simpler:
  -- `K y u = u^(lam - 1) * K0 y u`, where `K0` is `C^k` in `y` with `iteratedDerivWithin i (K0 · u)`
  -- continuous jointly in `(y, u)` because `K0` is a composition of smooth maps with `G`.
  have hK_cont : ∀ i ≤ k, ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin i (fun y => K y p.2) (Icc 0 2) p.1)
      (Icc 0 2 ×ˢ Icc 0 1) := by
    intro i hi
    have hK_eq : ∀ u : ℝ, (fun y => K y u) = fun y => u ^ (lam - 1) *
        ((2 - u ^ 2 + u ^ 2 * y) ^ (lam / 2 - 1) * G (1 - u ^ 2 + u ^ 2 * y)) := fun u => by
      ext y; dsimp only [K]; ring_nf
    -- Since `K y u = u^(lam-1) * (q y u * g y u)` and `q, g` are `C^k` jointly on `[0,2] × [0,1]`:
    have hcont_pow : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (lam - 1)) (Icc 0 2 ×ˢ Icc 0 1) :=
      fun p hp => (continuousAt_snd.rpow_const (Or.inr (by linarith only [hlam]))).continuousWithinAt
    -- Joint continuity of `iteratedDerivWithin i` of `y ↦ H(y, u)` when `H` is `C^k` on `Icc 0 2 ×ˢ Icc 0 1`:
    have hH_cd : ContDiffOn ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ =>
        (2 * 1 + p.2 ^ 2 * (p.1 - 1)) ^ (lam / 2 - 1) * G (1 + p.2 ^ 2 * (p.1 - 1))) (Icc 0 2 ×ˢ Icc 0 1) := by
      have hq : ContDiffOn ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ => (2 * 1 + p.2 ^ 2 * (p.1 - 1)) ^ (lam / 2 - 1))
          (Icc 0 2 ×ˢ Icc 0 1) :=
        (contDiffOn_const.add ((contDiffOn_snd.pow 2).mul (contDiffOn_fst.sub contDiffOn_const))).rpow_const_of_ne
          fun p hp => by
            have hu2 : 0 ≤ p.2 ^ 2 ∧ p.2 ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith only [hp.2.1, hp.2.2]⟩
            nlinarith only [hu2.1, hu2.2, hp.1.1, hp.1.2]
      have hg : ContDiffOn ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ => G (1 + p.2 ^ 2 * (p.1 - 1)))
          (Icc 0 2 ×ˢ Icc 0 1) :=
        hG.comp (contDiffOn_const.add ((contDiffOn_snd.pow 2).mul (contDiffOn_fst.sub contDiffOn_const)))
          fun p hp => by
            have hu2 : 0 ≤ p.2 ^ 2 ∧ p.2 ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith only [hp.2.1, hp.2.2]⟩
            exact ⟨by nlinarith only [hu2.1, hu2.2, hp.1.1, hp.1.2], by nlinarith only [hu2.1, hu2.2, hp.1.1, hp.1.2]⟩
      exact hq.mul hg
    have hH_deriv_cont : ContinuousOn (fun p : ℝ × ℝ =>
        iteratedDerivWithin i (fun y => (2 * 1 + p.2 ^ 2 * (y - 1)) ^ (lam / 2 - 1) * G (1 + p.2 ^ 2 * (y - 1)))
          (Icc 0 2) p.1) (Icc 0 2 ×ˢ Icc 0 1) := by
      have hudP : UniqueDiffOn ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) :=
        hud.prod (uniqueDiffOn_Icc zero_lt_one)
      have hcont_fderiv := hH_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hudP
      have h1 : ContinuousOn (fun p : ℝ × ℝ =>
          iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ =>
            (2 * 1 + q.2 ^ 2 * (q.1 - 1)) ^ (lam / 2 - 1) * G (1 + q.2 ^ 2 * (q.1 - 1)))
            (Icc 0 2 ×ˢ Icc 0 1) p (fun _ => ((1 : ℝ), (0 : ℝ)))) (Icc 0 2 ×ˢ Icc 0 1) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn hcont_fderiv
      refine h1.congr fun p hp => ?_
      have heq_f : (fun y : ℝ => (2 * 1 + p.2 ^ 2 * (y - 1)) ^ (lam / 2 - 1) * G (1 + p.2 ^ 2 * (y - 1))) =
          (fun q : ℝ × ℝ => (2 * 1 + q.2 ^ 2 * (q.1 - 1)) ^ (lam / 2 - 1) * G (1 + q.2 ^ 2 * (q.1 - 1))) ∘
            (fun y : ℝ => (y, p.2)) := rfl
      rw [heq_f, iteratedDerivWithin_eq_iteratedFDerivWithin]
      have hslice : ∀ (m : ℕ), m ≤ k → ∀ (H : ℝ × ℝ → ℝ),
          ContDiffOn ℝ (m : WithTop ℕ∞) H (Icc 0 2 ×ˢ Icc 0 1) →
          ∀ y ∈ Icc (0 : ℝ) 2,
            iteratedFDerivWithin ℝ m (H ∘ fun z : ℝ => (z, p.2)) (Icc 0 2) y (fun _ => (1 : ℝ)) =
              iteratedFDerivWithin ℝ m H (Icc 0 2 ×ˢ Icc 0 1) (y, p.2) (fun _ => ((1 : ℝ), (0 : ℝ))) := by
        intro m hm
        induction m with
        | zero => intro H _ y _; simp [iteratedFDerivWithin_zero_apply]
        | succ m ihm =>
          intro H hH y hy
          have hmaps : MapsTo (fun z : ℝ => (z, p.2)) (Icc 0 2) (Icc 0 2 ×ˢ Icc 0 1) := fun z hz => ⟨hz, hp.2⟩
          have hL : ContDiffOn ℝ (m + 1 : ℕ) (fun z : ℝ => (z, p.2)) (Icc 0 2) :=
            contDiffOn_id.prodMk contDiffOn_const
          have h1' : HasFDerivWithinAt (fun z : ℝ => (z, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) (Icc 0 2) y :=
            (hasFDerivAt_id y).prodMk (hasFDerivAt_const p.2 y) |>.hasFDerivWithinAt
          have hH_succ : ContDiffOn ℝ ((m : ℕ∞) + 1) H (Icc 0 2 ×ˢ Icc 0 1) := by
            have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ∞) + 1 := by norm_cast
            rwa [← hcast]
          -- Direct computation via `iteratedFDerivWithin_succ_apply_left` and `fderivWithin_comp`
          have hcomp_deriv : ∀ z ∈ Icc (0 : ℝ) 2,
              derivWithin (H ∘ fun w : ℝ => (w, p.2)) (Icc 0 2) z =
                fderivWithin ℝ H (Icc 0 2 ×ˢ Icc 0 1) (z, p.2) (1, 0) := by
            intro z hz
            have hHz := (hH.differentiableOn (by positivity) (z, p.2) ⟨hz, hp.2⟩).hasFDerivWithinAt
            have hlin : HasFDerivWithinAt (fun w : ℝ => (w, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) (Icc 0 2) z :=
              (hasFDerivAt_id z).prodMk (hasFDerivAt_const p.2 z) |>.hasFDerivWithinAt
            have hfc := hHz.comp z hlin hmaps
            rw [← fderivWithin_derivWithin, hfc.fderivWithin (hud z hz)]
            rfl
          have hfd_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun q : ℝ × ℝ =>
              fderivWithin ℝ H (Icc 0 2 ×ˢ Icc 0 1) q (1, 0)) (Icc 0 2 ×ˢ Icc 0 1) := by
            have hfd := (contDiffOn_succ_iff_fderivWithin hudP).mp hH_succ |>.2.2
            exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hfd
          have hlhs : iteratedFDerivWithin ℝ (m + 1) (H ∘ fun z : ℝ => (z, p.2)) (Icc 0 2) y (fun _ => (1 : ℝ)) =
              iteratedFDerivWithin ℝ m (fun z => fderivWithin ℝ H (Icc 0 2 ×ˢ Icc 0 1) (z, p.2) (1, 0))
                (Icc 0 2) y (fun _ => (1 : ℝ)) := by
            rw [← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_succ',
              iteratedDerivWithin_congr hcomp_deriv hy, iteratedDerivWithin_eq_iteratedFDerivWithin]
          rw [hlhs]
          change (iteratedFDerivWithin ℝ m ((fun q => fderivWithin ℝ H (Icc 0 2 ×ˢ Icc 0 1) q (1, 0)) ∘
            fun z : ℝ => (z, p.2)) (Icc 0 2) y) (fun _ => (1 : ℝ)) = _
          rw [ihm (Nat.le_of_succ_le hm) _ hfd_cd y hy]
          -- Now relate `iteratedFDerivWithin m (fun q => fderivWithin H q (1,0))` to `iteratedFDerivWithin (m+1) H`
          have hstep : iteratedFDerivWithin ℝ m (fun q => fderivWithin ℝ H (Icc 0 2 ×ˢ Icc 0 1) q (1, 0))
                (Icc 0 2 ×ˢ Icc 0 1) (y, p.2) (fun _ => ((1 : ℝ), (0 : ℝ))) =
              iteratedFDerivWithin ℝ (m + 1) H (Icc 0 2 ×ˢ Icc 0 1) (y, p.2)
                (Fin.snoc (fun _ : Fin m => ((1 : ℝ), (0 : ℝ))) (1, 0)) := by
            rw [iteratedFDerivWithin_succ_apply_right (x := (y, p.2)) hudP ⟨hy, hp.2⟩]
            have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).iteratedFDerivWithin_comp_left
              (f := fderivWithin ℝ H (Icc 0 2 ×ˢ Icc 0 1)) (s := Icc 0 2 ×ˢ Icc 0 1) (x := (y, p.2)) (i := m)
              (((contDiffOn_succ_iff_fderivWithin hudP).mp hH_succ).2.2 (y, p.2) ⟨hy, hp.2⟩) hudP ⟨hy, hp.2⟩)
              (by exact_mod_cast le_rfl)
            simpa only [Fin.init_snoc, Fin.snoc_last, ContinuousLinearMap.compContinuousMultilinearMap_coe,
              Function.comp_def, ContinuousLinearMap.apply_apply] using
              congrFun (congrArg DFunLike.coe hcomp) (fun _ => ((1 : ℝ), (0 : ℝ)))
          rw [hstep]
          congr 1; funext j; refine Fin.lastCases ?_ ?_ j <;> simp
      exact hslice i hi _ (hH_cd.of_le (by exact_mod_cast hi)) p.1 hp.1
    refine (hcont_pow.mul hH_deriv_cont).congr fun p hp => ?_
    have hmul : (fun y => K y p.2) = fun y => p.2 ^ (lam - 1) *
        ((2 * 1 + p.2 ^ 2 * (y - 1)) ^ (lam / 2 - 1) * G (1 + p.2 ^ 2 * (y - 1))) := by
      ext y; dsimp only [K]; ring
    rw [hmul, iteratedDerivWithin_const_mul_field]; rfl
  obtain ⟨hI_cd, hI_deriv⟩ := contDiffOn_integral_Icc (by norm_num : (0 : ℝ) < 2) k K hK_cd hK_cont
  -- Bound `|iteratedDerivWithin j I (Icc 0 2) y|` for `j ≤ k`:
  have hI_bd : ∀ j ≤ k, ∀ y ∈ Icc (0 : ℝ) 2,
      |iteratedDerivWithin j I (Icc 0 2) y| ≤ 2 ^ j * (lam / 2 + 4) ^ j * (3 : ℝ) ^ (lam / 2) * MG := by
    intro j hj y hy
    rw [hI_deriv j hj y hy]
    have hpt : ∀ u ∈ uIoc (0 : ℝ) 1,
        ‖iteratedDerivWithin j (fun z => K z u) (Icc 0 2) y‖ ≤
          2 ^ j * (lam / 2 + 4) ^ j * (3 : ℝ) ^ (lam / 2) * MG := by
      intro u hu
      rw [uIoc_of_le zero_le_one] at hu
      have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
      have hK_rew : (fun z => K z u) = fun z => u ^ (lam - 1) *
          ((2 - u ^ 2 + u ^ 2 * z) ^ (lam / 2 - 1) * G (1 + u ^ 2 * (z - 1))) := by
        ext z; dsimp only [K]; ring_nf
      rw [Real.norm_eq_abs, hK_rew, iteratedDerivWithin_const_mul_field, abs_mul]
      have hu_le : |u ^ (lam - 1)| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
        exact Real.rpow_le_one hu.1.le hu.2 (by linarith only [hlam])
      have hq_cd : ContDiffOn ℝ (j : WithTop ℕ∞) (fun z => (2 - u ^ 2 + u ^ 2 * z) ^ (lam / 2 - 1)) (Icc 0 2) :=
        (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).rpow_const_of_ne
          fun z hz => by dsimp only [id]; nlinarith only [hu2.1, hu2.2, hz.1, hz.2]
      have hg_cd : ContDiffOn ℝ (j : WithTop ℕ∞) (fun z => G (1 + u ^ 2 * (z - 1))) (Icc 0 2) :=
        (hG.of_le (by exact_mod_cast hj)).comp
          (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)))
          fun z hz => ⟨by nlinarith only [hu2.1, hu2.2, hz.1, hz.2], by nlinarith only [hu2.1, hu2.2, hz.1, hz.2]⟩
      have hq_bd : ∀ i ≤ j, ∀ z ∈ Icc (0 : ℝ) 2,
          |iteratedDerivWithin i (fun w => (2 - u ^ 2 + u ^ 2 * w) ^ (lam / 2 - 1)) (Icc 0 2) z| ≤
            (lam / 2 + 4) ^ j * (3 : ℝ) ^ (lam / 2) := by
        intro i hi z hz
        have h1 := iteratedDerivWithin_affine_rpow_bound_le3 (A := 2 - u ^ 2) (B := u ^ 2) (p := lam / 2 - 1)
          (by rw [abs_of_nonneg hu2.1]; exact hu2.2)
          (fun w hw => by nlinarith only [hu2.1, hu2.2, hw.1, hw.2])
          (fun w hw => by nlinarith only [hu2.1, hu2.2, hw.1, hw.2]) (hi.trans (hj.trans hk)) hz
        have h1' : (|lam / 2 - 1| + 3) ^ i ≤ (lam / 2 + 4) ^ j := by
          have habs : |lam / 2 - 1| + 3 ≤ lam / 2 + 4 := by
            have hle : |lam / 2 - 1| ≤ lam / 2 + 1 := abs_le.mpr ⟨by linarith only [hlam], by linarith only [hlam]⟩
            linarith only [hle]
          calc (|lam / 2 - 1| + 3) ^ i ≤ (lam / 2 + 4) ^ i := pow_le_pow_left₀ (by positivity) habs i
            _ ≤ (lam / 2 + 4) ^ j := pow_le_pow_right₀ (by linarith only [hlam]) hi
        have h3' : (3 : ℝ) ^ (max (lam / 2 - 1) 0) ≤ (3 : ℝ) ^ (lam / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (max_le (by linarith) (by linarith only [hlam]))
        exact h1.trans (mul_le_mul h1' h3' (by positivity) (by positivity))
      have hg_bd : ∀ i ≤ j, ∀ z ∈ Icc (0 : ℝ) 2,
          |iteratedDerivWithin i (fun w => G (1 + u ^ 2 * (w - 1))) (Icc 0 2) z| ≤ MG := by
        intro i hi z hz
        have hrew : (fun w => G (1 + u ^ 2 * (w - 1))) = fun w => G ((1 - u ^ 2) + u ^ 2 * w) := by
          ext w; ring_nf
        rw [hrew]
        have hu_pos : 0 < u ^ 2 := sq_pos_of_pos hu.1
        have hmaps : MapsTo (fun w => (1 - u ^ 2) + u ^ 2 * w) (Icc 0 2) (Icc 0 2) :=
          fun w hw => ⟨by nlinarith only [hu2.1, hu2.2, hw.1, hw.2], by nlinarith only [hu2.1, hu2.2, hw.1, hw.2]⟩
        have hcomp := iteratedDerivWithin_comp_affine (d := 1 - u ^ 2) (c := u ^ 2) (by norm_num) (by norm_num) hmaps i G
          (hG.of_le (by exact_mod_cast (hi.trans hj))) z hz
        rw [hcomp, abs_mul, abs_pow, abs_of_nonneg hu2.1]
        have hu2i : (u ^ 2) ^ i ≤ 1 := pow_le_one₀ hu2.1 hu2.2
        have hG' := hGb i (hi.trans hj) ((1 - u ^ 2) + u ^ 2 * z) (hmaps hz)
        calc (u ^ 2) ^ i * |iteratedDerivWithin i G (Icc 0 2) ((1 - u ^ 2) + u ^ 2 * z)|
            ≤ 1 * MG := mul_le_mul hu2i hG' (abs_nonneg _) zero_le_one
          _ = MG := one_mul _
      have hprod := iteratedDerivWithin_mul_bound_le3 (by positivity) hMG (hj.trans hk) hq_cd hg_cd hq_bd hg_bd y hy
      calc |u ^ (lam - 1)| * |iteratedDerivWithin j (fun z => (2 - u ^ 2 + u ^ 2 * z) ^ (lam / 2 - 1) * G (1 + u ^ 2 * (z - 1))) (Icc 0 2) y|
          ≤ 1 * (2 ^ j * ((lam / 2 + 4) ^ j * (3 : ℝ) ^ (lam / 2)) * MG) :=
            mul_le_mul hu_le hprod (abs_nonneg _) zero_le_one
        _ = 2 ^ j * (lam / 2 + 4) ^ j * (3 : ℝ) ^ (lam / 2) * MG := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hint
  -- Combine `P` and `I` via `iteratedDerivWithin_mul_bound_le3`:
  have hP_bd' : ∀ j ≤ k, ∀ y ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin j P (Icc 0 2) y| ≤ 2 * (lam + 3) ^ k :=
    fun j hj y hy => (hP_bd j hj y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hlam]) hj) (by norm_num))
  have hI_bd' : ∀ j ≤ k, ∀ y ∈ Icc (0 : ℝ) 2,
      |iteratedDerivWithin j I (Icc 0 2) y| ≤ 2 ^ k * (lam / 2 + 4) ^ k * (3 : ℝ) ^ (lam / 2) * MG := fun j hj y hy => by
    have h1 := hI_bd j hj y hy
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
    have h3 : (lam / 2 + 4) ^ j ≤ (lam / 2 + 4) ^ k := pow_le_pow_right₀ (by linarith only [hlam]) hj
    calc |iteratedDerivWithin j I (Icc 0 2) y|
        ≤ 2 ^ j * (lam / 2 + 4) ^ j * (3 : ℝ) ^ (lam / 2) * MG := h1
      _ ≤ 2 ^ k * (lam / 2 + 4) ^ k * (3 : ℝ) ^ (lam / 2) * MG := by gcongr
  have hcomb := iteratedDerivWithin_mul_bound_le3 (by positivity) (by positivity) hk hP_cd hI_cd hP_bd' hI_bd' x hx
  have hconst : 2 ^ k * (2 * (lam + 3) ^ k) * (2 ^ k * (lam / 2 + 4) ^ k * (3 : ℝ) ^ (lam / 2) * MG) ≤
      wtCinner lam * MG := by
    unfold wtCinner
    have hk2 : (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
    have hlam1 : (lam + 3) ^ k ≤ (lam + 4) ^ 3 :=
      (pow_le_pow_left₀ (by linarith only [hlam]) (by linarith) k).trans (pow_le_pow_right₀ (by linarith only [hlam]) hk)
    have hlam2 : (lam / 2 + 4) ^ k ≤ (lam + 4) ^ 3 :=
      (pow_le_pow_left₀ (by linarith only [hlam]) (by linarith only [hlam]) k).trans (pow_le_pow_right₀ (by linarith only [hlam]) hk)
    have h1 : 2 ^ k * (2 * (lam + 3) ^ k) * (2 ^ k * (lam / 2 + 4) ^ k) ≤ 128 * (lam + 4) ^ 6 := by
      have ha : (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ k) ≤ 128 := by nlinarith only [hk2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have hb : (lam + 3) ^ k * (lam / 2 + 4) ^ k ≤ (lam + 4) ^ 6 := by
        calc (lam + 3) ^ k * (lam / 2 + 4) ^ k ≤ (lam + 4) ^ 3 * (lam + 4) ^ 3 :=
              mul_le_mul hlam1 hlam2 (by positivity) (by positivity)
          _ = (lam + 4) ^ 6 := by ring
      calc 2 ^ k * (2 * (lam + 3) ^ k) * (2 ^ k * (lam / 2 + 4) ^ k)
          = (2 ^ k * (2 * 2 ^ k)) * ((lam + 3) ^ k * (lam / 2 + 4) ^ k) := by ring
        _ ≤ 128 * (lam + 4) ^ 6 := mul_le_mul ha hb (by positivity) (by norm_num)
    calc 2 ^ k * (2 * (lam + 3) ^ k) * (2 ^ k * (lam / 2 + 4) ^ k * (3 : ℝ) ^ (lam / 2) * MG)
        = (2 ^ k * (2 * (lam + 3) ^ k) * (2 ^ k * (lam / 2 + 4) ^ k)) * ((3 : ℝ) ^ (lam / 2) * MG) := by ring
      _ ≤ (128 * (lam + 4) ^ 6) * ((3 : ℝ) ^ (lam / 2) * MG) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 128 * (lam + 4) ^ 6 * (3 : ℝ) ^ (lam / 2) * MG := by ring
  exact hcomb.trans hconst

/-! ### 3. Rescaled inner derivative bounds for `wtGreenPos` on `[-2 a, 2 a]` -/

/-- `iteratedDerivWithin` agrees on nested closed intervals `[a, b] ⊆ [A, B]`. -/
lemma iteratedDerivWithin_Icc_subset {a b A B : ℝ} (hab : a < b) (hAB : A < B)
    (hsub : Icc a b ⊆ Icc A B) {n : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ (n : WithTop ℕ∞) h (Icc A B)) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin n h (Icc a b) x = iteratedDerivWithin n h (Icc A B) x := by
  have h1 := iteratedDerivWithin_comp_affine (d := 0) (c := 1) hab hAB
    (fun y hy => by simpa only [zero_add, one_mul] using hsub hy) n h hh x hx
  simpa only [zero_add, one_mul, one_pow] using h1

/-- Inner derivative bound for `wtGreenPos lam a (R - wtMean lam R (a^2))` on `[-2 a, 2 a]`:
for `k ≤ 3` and `k + 1 ≤ q`, `|∂_x^k (wtGreenPos ...) x| ≤ wtCinner lam * 2^(q+1) * M * a^(q - 1 - k)`. -/
lemma wtGreenPos_inner_deriv_le {lam a R0 M : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (haR : 2 * a ≤ R0)
    (hM : 0 ≤ M) {q k : ℕ} (hq : 3 ≤ q) (hk3 : k ≤ 3) (hkq : k + 1 ≤ q) {R : ℝ → ℝ}
    (hR : ContDiffOn ℝ (k : WithTop ℕ∞) R (Icc (-R0) R0))
    (hRbd : ∀ j ≤ k, ∀ s ∈ Icc (-R0) R0, |iteratedDerivWithin j R (Icc (-R0) R0) s| ≤ M * |s| ^ (q - j))
    {x : ℝ} (hx : x ∈ Icc (-(2 * a)) (2 * a)) :
    |iteratedDerivWithin k (wtGreenPos lam a (fun s => R s - wtMean lam R (a ^ 2))) (Icc (-R0) R0) x| ≤
      wtCinner lam * (2 : ℝ) ^ (q + 1) * M * a ^ (q - 1 - k) := by
  have hR0 : 0 < R0 := by linarith only [ha, haR]
  set F : ℝ → ℝ := fun s => R s - wtMean lam R (a ^ 2)
  have hF_cd : ContDiffOn ℝ (k : WithTop ℕ∞) F (Icc (-R0) R0) := hR.sub contDiffOn_const
  have hF_mean : wtMean lam F (a ^ 2) = 0 := by
    have hR0' : ContinuousOn R (Icc (-Real.sqrt (a ^ 2)) (Real.sqrt (a ^ 2))) := by
      rw [Real.sqrt_sq ha.le]
      exact hR.continuousOn.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))
    rw [wtMean_sub hlam hR0' continuousOn_const, wtMean_const hlam, sub_self]
  have hpos_cd : ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenPos lam a F) (Icc (-R0) R0) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [Nat.cast_zero, contDiffOn_zero]
      -- `wtGreenPos` is continuous since `wtGreenR` and `wtGreenL` agree on `(-a/2, a/2)`
      have heqR : EqOn (wtGreenPos lam a F) (wtGreenR lam a F) (Icc (-(a / 2)) R0) := by
        intro y hy; unfold wtGreenPos; split_ifs with hy0
        · rfl
        · exact (wtGreenR_eq_wtGreenL hlam ha (by linarith only [hy.1, ha]) (by linarith only [hy0, ha])
            (hF_cd.continuousOn.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))) hF_mean).symm
      have heqL : EqOn (wtGreenPos lam a F) (wtGreenL lam a F) (Icc (-R0) (a / 2)) := by
        intro y hy; unfold wtGreenPos; split_ifs with hy0
        · exact wtGreenR_eq_wtGreenL hlam ha (by linarith only [hy0, ha]) (by linarith only [hy.2, ha])
            (hF_cd.continuousOn.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))) hF_mean
        · rfl
      have hcdR := (wtGreenR_contDiffOn (c := -(a / 2)) (R0 := R0) (k := 0) hlam ha (by linarith only [ha])
        (by linarith only [ha, haR]) (by linarith only [ha, haR]) (by linarith only [ha])
        (hF_cd.mono (Icc_subset_Icc (by linarith only [ha, haR]) le_rfl))).continuousOn
      have hcdL : ContinuousOn (wtGreenL lam a F) (Icc (-R0) (a / 2)) := by
        unfold wtGreenL
        have hFn : ContDiffOn ℝ ((0 : ℕ) : WithTop ℕ∞) (fun s => F (-s)) (Icc (-(a / 2)) R0) :=
          hF_cd.comp (s := Icc (-(a / 2)) R0) contDiff_neg.contDiffOn
            (fun s hs => ⟨by linarith only [hs.2], by linarith only [hs.1, ha, haR]⟩)
        have hR' := (wtGreenR_contDiffOn (c := -(a / 2)) (R0 := R0) (k := 0) hlam ha (by linarith only [ha])
          (by linarith only [ha, haR]) (by linarith only [ha, haR]) (by linarith only [ha]) hFn).continuousOn
        exact (hR'.comp continuous_neg.continuousOn (fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩)).neg
      intro y hy
      rcases le_total 0 y with hy0 | hy0
      · have hmem : Icc (-(a / 2)) R0 ∈ 𝓝[Icc (-R0) R0] y := by
          rw [mem_nhdsWithin]
          exact ⟨Ioi (-(a / 2)), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith only [hy0, ha]), fun z hz => ⟨hz.1.le, hz.2.2⟩⟩
        exact ((hcdR.congr heqR) y ⟨by linarith only [hy0, ha], hy.2⟩).mono_of_mem_nhdsWithin hmem
      · have hmem : Icc (-R0) (a / 2) ∈ 𝓝[Icc (-R0) R0] y := by
          rw [mem_nhdsWithin]
          exact ⟨Iio (a / 2), isOpen_Iio, Set.mem_Iio.mpr (by linarith only [hy0, ha]), fun z hz => ⟨hz.2.1, hz.1.le⟩⟩
        exact ((hcdL.congr heqL) y ⟨hy.1, by linarith only [hy0, ha]⟩).mono_of_mem_nhdsWithin hmem
    · exact wtGreenPos_contDiffOn hlam ha haR hkpos hF_cd hF_mean
  have hmean_bd : |wtMean lam R (a ^ 2)| ≤ M * a ^ q := by
    have hR0c : ContinuousOn R (Icc (-Real.sqrt (a ^ 2)) (Real.sqrt (a ^ 2))) := by
      rw [Real.sqrt_sq ha.le]
      exact hR.continuousOn.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))
    refine wtMean_abs_le hlam hR0c (fun s hs => ?_)
    rw [Real.sqrt_sq ha.le] at hs
    have h1 := hRbd 0 (Nat.zero_le k) s ⟨by linarith only [hs.1, ha, haR], by linarith only [hs.2, ha, haR]⟩
    simp only [iteratedDerivWithin_zero, Nat.sub_zero] at h1
    have habs : |s| ≤ a := abs_le.mpr hs
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) habs q) hM)
  -- Helper for `0 ≤ y ≤ 2 a` applied to any `H` with the same derivative bounds as `F`:
  have hright : ∀ {H : ℝ → ℝ},
      ContDiffOn ℝ (k : WithTop ℕ∞) H (Icc (-R0) R0) →
      (∀ s ∈ Icc (0 : ℝ) (2 * a), |H s| ≤ M * (|s| ^ q + a ^ q)) →
      (∀ j, 1 ≤ j → j ≤ k → ∀ s ∈ Icc (0 : ℝ) (2 * a), |iteratedDerivWithin j H (Icc (-R0) R0) s| ≤ M * |s| ^ (q - j)) →
      ∀ y ∈ Icc (0 : ℝ) (2 * a),
        |iteratedDerivWithin k (wtGreenR lam a H) (Icc 0 (2 * a)) y| ≤
          wtCinner lam * (2 : ℝ) ^ (q + 1) * M * a ^ (q - 1 - k) := by
    intro H hH_cd hH0 hHj y hy
    set G : ℝ → ℝ := fun t => H (a * t)
    have hmaps_a : MapsTo (fun t : ℝ => a * t) (Icc 0 2) (Icc (-R0) R0) :=
      fun t ht => ⟨by nlinarith only [ht.1, ha, haR], by nlinarith only [ht.2, ha, haR]⟩
    have hG_cd : ContDiffOn ℝ (k : WithTop ℕ∞) G (Icc 0 2) :=
      hH_cd.comp (contDiffOn_const.mul contDiffOn_id) hmaps_a
    have hG_bd : ∀ j ≤ k, ∀ t ∈ Icc (0 : ℝ) 2,
        |iteratedDerivWithin j G (Icc 0 2) t| ≤ (2 : ℝ) ^ (q + 1) * M * a ^ q := by
      intro j hj t ht
      have hcomp := iteratedDerivWithin_comp_affine (d := 0) (c := a) (by norm_num : (0 : ℝ) < 2)
        (by linarith only [hR0]) (fun s hs => by simpa only [zero_add] using hmaps_a hs) j H
        (hH_cd.of_le (by exact_mod_cast hj)) t ht
      simp only [zero_add] at hcomp
      change |iteratedDerivWithin j (fun s => H (a * s)) (Icc 0 2) t| ≤ _
      rw [hcomp, abs_mul, abs_pow, abs_of_pos ha]
      have hat_mem : a * t ∈ Icc (0 : ℝ) (2 * a) := ⟨mul_nonneg ha.le ht.1, by nlinarith only [ht.2, ha]⟩
      have hat_abs : |a * t| ≤ 2 * a := by rw [abs_of_nonneg hat_mem.1]; exact hat_mem.2
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [pow_zero, one_mul, iteratedDerivWithin_zero]
        have h1 := hH0 (a * t) hat_mem
        have h2 : |a * t| ^ q ≤ (2 * a) ^ q := pow_le_pow_left₀ (abs_nonneg _) hat_abs q
        have h3 : (2 * a) ^ q + a ^ q ≤ (2 : ℝ) ^ (q + 1) * a ^ q := by
          rw [mul_pow, pow_succ]
          have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
          nlinarith only [h1le, pow_nonneg ha.le q]
        calc |H (a * t)| ≤ M * (|a * t| ^ q + a ^ q) := h1
          _ ≤ M * ((2 * a) ^ q + a ^ q) := by gcongr
          _ ≤ M * ((2 : ℝ) ^ (q + 1) * a ^ q) := by gcongr
          _ = (2 : ℝ) ^ (q + 1) * M * a ^ q := by ring
      · have h1 := hHj j hjpos hj (a * t) hat_mem
        have h2 : |a * t| ^ (q - j) ≤ (2 * a) ^ (q - j) := pow_le_pow_left₀ (abs_nonneg _) hat_abs (q - j)
        have h3 : a ^ j * (2 * a) ^ (q - j) = (2 : ℝ) ^ (q - j) * a ^ q := by
          rw [mul_pow, show a ^ j * ((2 : ℝ) ^ (q - j) * a ^ (q - j)) = (2 : ℝ) ^ (q - j) * (a ^ j * a ^ (q - j)) by ring,
            ← pow_add, Nat.add_sub_cancel' (hj.trans (by omega : k ≤ q))]
        have h2le : (2 : ℝ) ^ (q - j) ≤ (2 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc a ^ j * |iteratedDerivWithin j H (Icc (-R0) R0) (a * t)|
            ≤ a ^ j * (M * |a * t| ^ (q - j)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha.le j)
          _ ≤ a ^ j * (M * (2 * a) ^ (q - j)) := by gcongr
          _ = M * (a ^ j * (2 * a) ^ (q - j)) := by ring
          _ = M * ((2 : ℝ) ^ (q - j) * a ^ q) := by rw [h3]
          _ ≤ M * ((2 : ℝ) ^ (q + 1) * a ^ q) := by gcongr
          _ = (2 : ℝ) ^ (q + 1) * M * a ^ q := by ring
    have hunit := wtGreenR_unit_deriv_le hlam (by positivity) hk3 hG_cd hG_bd
      (x := a⁻¹ * y) ⟨mul_nonneg (inv_nonneg.mpr ha.le) hy.1, by rw [inv_mul_le_iff₀ ha]; linarith only [hy.2]⟩
    have hresc : EqOn (wtGreenR lam a H) (fun z => a⁻¹ * wtGreenR lam 1 G (a⁻¹ * z)) (Icc 0 (2 * a)) :=
      fun z hz => wtGreenR_rescale ha H (by linarith only [hz.1, ha])
    have hunit_cd' : ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenR lam 1 G) (Icc 0 2) :=
      wtGreenR_contDiffOn (c := 0) (R0 := 2) hlam zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG_cd
    have hcomp := iteratedDerivWithin_comp_affine (d := 0) (c := a⁻¹) (by linarith only [ha] : (0 : ℝ) < 2 * a)
      (by norm_num : (0 : ℝ) < 2)
      (fun z hz => ⟨by simpa only [zero_add] using mul_nonneg (inv_nonneg.mpr ha.le) hz.1,
        by simpa only [zero_add] using (inv_mul_le_iff₀ ha).mpr (by linarith only [hz.2])⟩)
      k (wtGreenR lam 1 G) hunit_cd' y hy
    simp only [zero_add] at hcomp
    rw [iteratedDerivWithin_congr hresc hy, iteratedDerivWithin_const_mul_field, hcomp,
      abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ha), abs_pow, abs_of_pos (inv_pos.mpr ha)]
    have ha_pow : a⁻¹ * (a⁻¹) ^ k * a ^ q = a ^ (q - 1 - k) := by
      have h1 : a ^ (q - 1 - k) * a ^ (k + 1) = a ^ q := by
        rw [← pow_add, show q - 1 - k + (k + 1) = q by omega]
      rw [← h1, pow_succ, inv_pow]; field_simp [ha.ne']
    calc a⁻¹ * ((a⁻¹) ^ k * |iteratedDerivWithin k (wtGreenR lam 1 G) (Icc 0 2) (a⁻¹ * y)|)
        ≤ a⁻¹ * ((a⁻¹) ^ k * (wtCinner lam * ((2 : ℝ) ^ (q + 1) * M * a ^ q))) := by gcongr
      _ = wtCinner lam * (2 : ℝ) ^ (q + 1) * M * (a⁻¹ * (a⁻¹) ^ k * a ^ q) := by ring
      _ = wtCinner lam * (2 : ℝ) ^ (q + 1) * M * a ^ (q - 1 - k) := by rw [ha_pow]
  -- Now split `0 ≤ x` vs `x ≤ 0`:
  rcases le_total 0 x with hx0 | hx0
  · have hsub : Icc (0 : ℝ) (2 * a) ⊆ Icc (-R0) R0 := Icc_subset_Icc (by linarith only [hR0]) haR
    rw [← iteratedDerivWithin_Icc_subset (by linarith only [ha]) (by linarith only [hR0]) hsub hpos_cd ⟨hx0, hx.2⟩]
    have heq : EqOn (wtGreenPos lam a F) (wtGreenR lam a F) (Icc 0 (2 * a)) := fun y hy => by
      unfold wtGreenPos; simp only [hy.1, ↓reduceIte]
    rw [iteratedDerivWithin_congr heq ⟨hx0, hx.2⟩]
    refine hright hF_cd (fun s hs => ?_) (fun j hj1 hjk s hs => ?_) x ⟨hx0, hx.2⟩
    · have h1 := hRbd 0 (Nat.zero_le k) s (hsub hs)
      simp only [iteratedDerivWithin_zero, Nat.sub_zero] at h1
      calc |R s - wtMean lam R (a ^ 2)| ≤ |R s| + |wtMean lam R (a ^ 2)| := abs_sub _ _
        _ ≤ M * |s| ^ q + M * a ^ q := add_le_add h1 hmean_bd
        _ = M * (|s| ^ q + a ^ q) := by ring
    · have hsub_deriv : iteratedDerivWithin j F (Icc (-R0) R0) s = iteratedDerivWithin j R (Icc (-R0) R0) s := by
        have hudR : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
        cases j with
        | zero => omega
        | succ m =>
          rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ']
          refine iteratedDerivWithin_congr (fun z hz => ?_) (hsub hs)
          exact (((hR.of_le (by exact_mod_cast (by omega : 1 ≤ k))).differentiableOn one_ne_zero z hz).hasDerivWithinAt.sub_const
            (wtMean lam R (a ^ 2))).derivWithin (hudR z hz)
      rw [hsub_deriv]
      exact hRbd j hjk s (hsub hs)
  · have hsub : Icc (-(2 * a)) 0 ⊆ Icc (-R0) R0 := Icc_subset_Icc (by linarith only [haR]) hR0.le
    rw [← iteratedDerivWithin_Icc_subset (by linarith only [ha]) (by linarith only [hR0]) hsub hpos_cd ⟨hx.1, hx0⟩]
    have heq : EqOn (wtGreenPos lam a F) (wtGreenL lam a F) (Icc (-(2 * a)) 0) := fun y hy => by
      unfold wtGreenPos; split_ifs with hy0
      · obtain rfl : y = 0 := le_antisymm hy.2 hy0
        exact wtGreenR_eq_wtGreenL hlam ha (by linarith only [ha]) ha
          (hF_cd.continuousOn.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))) hF_mean
      · rfl
    rw [iteratedDerivWithin_congr heq ⟨hx.1, hx0⟩]
    set Fn : ℝ → ℝ := fun s => F (-s)
    have hFn_cd : ContDiffOn ℝ (k : WithTop ℕ∞) Fn (Icc (-R0) R0) :=
      hF_cd.comp contDiff_neg.contDiffOn (fun s hs => ⟨by linarith only [hs.2], by linarith only [hs.1]⟩)
    have hR'_cd : ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenR lam a Fn) (Icc 0 (2 * a)) :=
      wtGreenR_contDiffOn (c := 0) (R0 := 2 * a) hlam ha (by linarith only [ha]) (by linarith only [ha])
        (by linarith only [ha]) (by linarith only [ha])
        (hFn_cd.mono (Icc_subset_Icc (by linarith only [hR0]) haR))
    have hL_rew : wtGreenL lam a F = fun y => (-1 : ℝ) * wtGreenR lam a Fn (0 + (-1 : ℝ) * y) := by
      ext y; unfold wtGreenL; simp [Fn]
    rw [hL_rew, iteratedDerivWithin_const_mul_field]
    have hcomp := iteratedDerivWithin_comp_affine (d := 0) (c := -1) (by linarith only [ha]) (by linarith only [ha])
      (fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩) k (wtGreenR lam a Fn) hR'_cd x ⟨hx.1, hx0⟩
    rw [hcomp, abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp only [zero_add, neg_one_mul]
    refine hright hFn_cd (fun s hs => ?_) (fun j hj1 hjk s hs => ?_) (-x) ⟨by linarith only [hx0], by linarith only [hx.1]⟩
    · have h1 := hRbd 0 (Nat.zero_le k) (-s) ⟨by linarith only [hs.2, haR], by linarith only [hs.1, hR0]⟩
      simp only [iteratedDerivWithin_zero, Nat.sub_zero, abs_neg] at h1
      calc |R (-s) - wtMean lam R (a ^ 2)| ≤ |R (-s)| + |wtMean lam R (a ^ 2)| := abs_sub _ _
        _ ≤ M * |s| ^ q + M * a ^ q := add_le_add h1 hmean_bd
        _ = M * (|s| ^ q + a ^ q) := by ring
    · have hFn_eq : Fn = fun y => F (0 + (-1 : ℝ) * y) := by ext y; simp [Fn]
      have hcomp_F := iteratedDerivWithin_comp_affine (d := 0) (c := -1) (a := -R0) (b := R0) (A := -R0) (B := R0)
        (by linarith only [hR0]) (by linarith only [hR0])
        (fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩) j F (hF_cd.of_le (by exact_mod_cast hjk)) s
        ⟨by linarith only [hs.1, hR0], by linarith only [hs.2, haR]⟩
      rw [hFn_eq, hcomp_F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      simp only [zero_add, neg_one_mul]
      have hsub_deriv : iteratedDerivWithin j F (Icc (-R0) R0) (-s) = iteratedDerivWithin j R (Icc (-R0) R0) (-s) := by
        have hudR : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
        cases j with
        | zero => omega
        | succ m =>
          rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ']
          refine iteratedDerivWithin_congr (fun z hz => ?_) ⟨by linarith only [hs.2, haR], by linarith only [hs.1, hR0]⟩
          exact (((hR.of_le (by exact_mod_cast (by omega : 1 ≤ k))).differentiableOn one_ne_zero z hz).hasDerivWithinAt.sub_const
            (wtMean lam R (a ^ 2))).derivWithin (hudR z hz)
      rw [hsub_deriv]
      simpa only [abs_neg] using hRbd j hjk (-s) ⟨by linarith only [hs.2, haR], by linarith only [hs.1, hR0]⟩

end FormalResearch.JacobiEigenvectors.Charts
