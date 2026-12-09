module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWT

/-!
# Paper J, WP4: Weighted Transport `C^m` Regularity & Derivative Bounds (`thm:smo-WT2`)

Upgrades the `C^3` regularity and derivative bounds of `Charts/PCCoordWTDeriv.lean` and
`Charts/PCCoordWTZero.lean` to arbitrary order `m : ℕ` (`q ≥ m + 2`), needed for `SoftPCCoordC6`
(`m = 6`, `q = 8`).

* `wtGreenR_unit_deriv_le_n`: unit-scale (`a = 1`) inner derivative bounds for `wtGreenR` up to order `m`.
* `wt_ode_higher_deriv_ind`: general `n`-th derivative 3-term ODE identity for `(x^2 - α) b' + λ x b = F`.
* `wtGreenZero_Cm`: `ContDiffOn ℝ m` and `|b^{(i)}(x)| ≤ C M |x|^{q - 1 - i}` for `wtGreenZero` (`q ≥ m + 2`).
* `wtSolR_Cm`: unified `ContDiffOn ℝ m`, exact ODE, and `|b^{(i)}(x)| ≤ C M (max |x| √|α|)^{q - 1 - i}` for `wtSolR`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. General `iteratedDerivWithin` helpers on `Icc a b` -/

/-- If `f` is `C^{k + r}` on `Icc a b` (`a < b`), then `iteratedDerivWithin k f (Icc a b)` is `C^r` on `Icc a b`. -/
lemma contDiffOn_iteratedDerivWithin_Icc {a b : ℝ} (hab : a < b) :
    ∀ (k r : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ ((k + r : ℕ) : WithTop ℕ∞) f (Icc a b) →
      ContDiffOn ℝ (r : WithTop ℕ∞) (iteratedDerivWithin k f (Icc a b)) (Icc a b) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro k
  induction k with
  | zero =>
    intro r f hf
    simpa only [zero_add, iteratedDerivWithin_zero] using hf
  | succ k ih =>
    intro r f hf
    have hf' : ContDiffOn ℝ ((k + (r + 1) : ℕ) : WithTop ℕ∞) f (Icc a b) := by
      simpa only [Nat.succ_add, Nat.add_succ] using hf
    have h1 := ih (r + 1) hf'
    have hsucc : ((r + 1 : ℕ) : WithTop ℕ∞) = ((r : ℕ∞) : WithTop ℕ∞) + 1 := by norm_cast
    rw [hsucc, contDiffOn_succ_iff_derivWithin hud] at h1
    exact h1.2.2.congr fun x _ => congrFun (iteratedDerivWithin_succ (f := f) (s := Icc a b) (n := k)) x

/-- `iteratedDerivWithin n (fun y => f y - c) (Icc a b) x = iteratedDerivWithin n f (Icc a b) x` for `1 ≤ n`. -/
lemma iteratedDerivWithin_sub_const_Icc {a b c : ℝ} (hab : a < b) {f : ℝ → ℝ} :
    ∀ {n : ℕ}, 1 ≤ n → ContDiffOn ℝ (n : WithTop ℕ∞) f (Icc a b) →
      ∀ x ∈ Icc a b, iteratedDerivWithin n (fun y => f y - c) (Icc a b) x =
        iteratedDerivWithin n f (Icc a b) x := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro n hn hf x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hf1 : ContDiffOn ℝ 1 f (Icc a b) := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hdeq : EqOn (derivWithin (fun y => f y - c) (Icc a b)) (derivWithin f (Icc a b)) (Icc a b) := by
    intro y hy
    have hd := (hf1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
    exact (hd.sub_const c).derivWithin (hud y hy)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr hdeq hx

/-- Product derivative bound on `Icc a b`: if `|f^{(j)}| ≤ Mf` and `|g^{(j)}| ≤ Mg` for all `j ≤ n`,
then `|iteratedDerivWithin n (f * g) (Icc a b) x| ≤ 2^n * Mf * Mg`. -/
lemma iteratedDerivWithin_mul_le {a b : ℝ} (hab : a < b) :
    ∀ (n : ℕ) {f g : ℝ → ℝ} {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      ContDiffOn ℝ (n : WithTop ℕ∞) f (Icc a b) →
      ContDiffOn ℝ (n : WithTop ℕ∞) g (Icc a b) →
      (∀ j ≤ n, ∀ x ∈ Icc a b, |iteratedDerivWithin j f (Icc a b) x| ≤ Mf) →
      (∀ j ≤ n, ∀ x ∈ Icc a b, |iteratedDerivWithin j g (Icc a b) x| ≤ Mg) →
      ∀ x ∈ Icc a b, |iteratedDerivWithin n (fun y => f y * g y) (Icc a b) x| ≤ 2 ^ n * Mf * Mg := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro n
  induction n with
  | zero =>
    intro f g Mf Mg hMf hMg _ _ hfbd hgbd x hx
    simp only [iteratedDerivWithin_zero, pow_zero, one_mul, abs_mul]
    exact mul_le_mul (hfbd 0 le_rfl x hx) (hgbd 0 le_rfl x hx) (abs_nonneg _) hMf
  | succ n ih =>
    intro f g Mf Mg hMf hMg hf hg hfbd hgbd x hx
    have hf1 : ContDiffOn ℝ 1 f (Icc a b) := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hg1 : ContDiffOn ℝ 1 g (Icc a b) := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hdeq : EqOn (derivWithin (fun y => f y * g y) (Icc a b))
        (fun y => derivWithin f (Icc a b) y * g y + f y * derivWithin g (Icc a b) y) (Icc a b) := by
      intro y hy
      have hdf := (hf1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have hdg := (hg1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
      exact (hdf.mul hdg).derivWithin (hud y hy)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdeq hx]
    have hfn : ContDiffOn ℝ (n : WithTop ℕ∞) f (Icc a b) := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hgn : ContDiffOn ℝ (n : WithTop ℕ∞) g (Icc a b) := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have hdfn : ContDiffOn ℝ (n : WithTop ℕ∞) (derivWithin f (Icc a b)) (Icc a b) := by
      have h := contDiffOn_iteratedDerivWithin_Icc hab 1 n (by simpa only [Nat.add_comm 1 n] using hf)
      simpa only [iteratedDerivWithin_one] using h
    have hdgn : ContDiffOn ℝ (n : WithTop ℕ∞) (derivWithin g (Icc a b)) (Icc a b) := by
      have h := contDiffOn_iteratedDerivWithin_Icc hab 1 n (by simpa only [Nat.add_comm 1 n] using hg)
      simpa only [iteratedDerivWithin_one] using h
    rw [iteratedDerivWithin_fun_add hx hud ((hdfn.mul hgn) x hx) ((hfn.mul hdgn) x hx)]
    have h1 := ih hMf hMg hdfn hgn
      (fun j hj y hy => by
        rw [← congrFun (iteratedDerivWithin_succ' (n := j) (f := f) (s := Icc a b)) y]
        exact hfbd (j + 1) (Nat.succ_le_succ hj) y hy)
      (fun j hj y hy => hgbd j (hj.trans (Nat.le_succ n)) y hy) x hx
    have h2 := ih hMf hMg hfn hdgn
      (fun j hj y hy => hfbd j (hj.trans (Nat.le_succ n)) y hy)
      (fun j hj y hy => by
        rw [← congrFun (iteratedDerivWithin_succ' (n := j) (f := g) (s := Icc a b)) y]
        exact hgbd (j + 1) (Nat.succ_le_succ hj) y hy) x hx
    calc |iteratedDerivWithin n (fun y => derivWithin f (Icc a b) y * g y) (Icc a b) x +
            iteratedDerivWithin n (fun y => f y * derivWithin g (Icc a b) y) (Icc a b) x|
        ≤ |iteratedDerivWithin n (fun y => derivWithin f (Icc a b) y * g y) (Icc a b) x| +
          |iteratedDerivWithin n (fun y => f y * derivWithin g (Icc a b) y) (Icc a b) x| := abs_add_le _ _
      _ ≤ 2 ^ n * Mf * Mg + 2 ^ n * Mf * Mg := add_le_add h1 h2
      _ = 2 ^ (n + 1) * Mf * Mg := by ring

/-- Exact `n`-th derivative of `(A + B * x)^p` on `Icc a b` where `A + B * x > 0`. -/
lemma iteratedDerivWithin_affine_rpow_eq {a b A B : ℝ} (hab : a < b)
    (hpos : ∀ x ∈ Icc a b, 0 < A + B * x) :
    ∀ (n : ℕ) (p : ℝ), ∀ x ∈ Icc a b,
      iteratedDerivWithin n (fun y => (A + B * y) ^ p) (Icc a b) x =
        B ^ n * (∏ j ∈ Finset.range n, (p - (j : ℝ))) * (A + B * x) ^ (p - (n : ℝ)) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro n
  induction n with
  | zero =>
    intro p x _
    simp [iteratedDerivWithin_zero]
  | succ n ih =>
    intro p x hx
    have hdeq : EqOn (derivWithin (fun y => (A + B * y) ^ p) (Icc a b))
        (fun y => (B * p) * (A + B * y) ^ (p - 1)) (Icc a b) := by
      intro y hy
      have haff : HasDerivWithinAt (fun z => A + B * z) B (Icc a b) y :=
        (((hasDerivWithinAt_id y (Icc a b)).const_mul B).const_add A).congr_deriv (by ring)
      have hd : HasDerivWithinAt (fun z => (A + B * z) ^ p) (B * p * (A + B * y) ^ (p - 1)) (Icc a b) y :=
        (HasDerivWithinAt.rpow_const haff (Or.inl (hpos y hy).ne')).congr_deriv (by ring)
      exact hd.derivWithin (hud y hy)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdeq hx,
      iteratedDerivWithin_const_mul_field, ih (p - 1) x hx]
    have hprod : p * ∏ j ∈ Finset.range n, (p - 1 - (j : ℝ)) = ∏ j ∈ Finset.range (n + 1), (p - (j : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by ring
    have hexp : p - 1 - (n : ℝ) = p - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, pow_succ']
    calc B * p * (B ^ n * (∏ j ∈ Finset.range n, (p - 1 - (j : ℝ))) * (A + B * x) ^ (p - ((n + 1 : ℕ) : ℝ)))
        = B * B ^ n * (p * ∏ j ∈ Finset.range n, (p - 1 - (j : ℝ))) * (A + B * x) ^ (p - ((n + 1 : ℕ) : ℝ)) := by ring
      _ = B * B ^ n * (∏ j ∈ Finset.range (n + 1), (p - (j : ℝ))) * (A + B * x) ^ (p - ((n + 1 : ℕ) : ℝ)) := by rw [hprod]

/-- Uniform bound on `iteratedDerivWithin i (fun y => (A + B * y)^p) (Icc a b) x` for `i ≤ m`. -/
lemma exists_affine_rpow_deriv_bound {a b c D : ℝ} (hab : a < b) (hc : 0 < c) (_hD : c ≤ D) (p : ℝ) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ A B : ℝ, |B| ≤ 1 → (∀ x ∈ Icc a b, c ≤ A + B * x ∧ A + B * x ≤ D) →
      ∀ i ≤ m, ∀ x ∈ Icc a b, |iteratedDerivWithin i (fun y => (A + B * y) ^ p) (Icc a b) x| ≤ M := by
  set Pmax : ℝ := ∑ i ∈ Finset.range (m + 1),
    |∏ j ∈ Finset.range i, (p - (j : ℝ))| * max (c ^ (p - (i : ℝ))) (D ^ (p - (i : ℝ)))
  refine ⟨Pmax, Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc.le _))), ?_⟩
  intro A B hB hAB i hi x hx
  have hpos : ∀ y ∈ Icc a b, 0 < A + B * y := fun y hy => lt_of_lt_of_le hc (hAB y hy).1
  rw [iteratedDerivWithin_affine_rpow_eq hab hpos i p x hx, abs_mul, abs_mul, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos (hpos x hx) _)]
  have hBi : |B| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg B) hB
  have hrpow : (A + B * x) ^ (p - (i : ℝ)) ≤ max (c ^ (p - (i : ℝ))) (D ^ (p - (i : ℝ))) := by
    rcases le_or_gt 0 (p - (i : ℝ)) with hp | hp
    · exact (Real.rpow_le_rpow (hpos x hx).le (hAB x hx).2 hp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc (hAB x hx).1 hp.le).trans (le_max_left _ _)
  have hterm : |B| ^ i * |∏ j ∈ Finset.range i, (p - (j : ℝ))| * (A + B * x) ^ (p - (i : ℝ)) ≤
      |∏ j ∈ Finset.range i, (p - (j : ℝ))| * max (c ^ (p - (i : ℝ))) (D ^ (p - (i : ℝ))) := by
    have h1 : |B| ^ i * |∏ j ∈ Finset.range i, (p - (j : ℝ))| ≤ 1 * |∏ j ∈ Finset.range i, (p - (j : ℝ))| :=
      mul_le_mul_of_nonneg_right hBi (abs_nonneg _)
    rw [one_mul] at h1
    exact mul_le_mul h1 hrpow (Real.rpow_nonneg (hpos x hx).le _) (abs_nonneg _)
  exact hterm.trans (Finset.single_le_sum (f := fun k => |∏ j ∈ Finset.range k, (p - (j : ℝ))| * max (c ^ (p - (k : ℝ))) (D ^ (p - (k : ℝ))))
    (fun k _ => mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc.le _))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

/-- Commutation of `iteratedDerivWithin` with `∫ u in 0..1` on `Icc a b`. -/
lemma iteratedDerivWithin_integral_Icc_eq {a b : ℝ} (hab : a < b) :
    ∀ (n : ℕ) {K : ℝ → ℝ → ℝ},
      (∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => K x u) (Icc a b)) →
      (∀ i ≤ n, ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin i (fun x => K x p.2) (Icc a b) p.1)
        (Icc a b ×ˢ Icc 0 1)) →
      ∀ x ∈ Icc a b,
        iteratedDerivWithin n (fun y => ∫ u in (0 : ℝ)..1, K y u) (Icc a b) x =
          ∫ u in (0 : ℝ)..1, iteratedDerivWithin n (fun y => K y u) (Icc a b) x := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro n
  induction n with
  | zero =>
    intro K _ _ x _
    simp [iteratedDerivWithin_zero]
  | succ n ih =>
    intro K hK_cd hK_cont x hx
    have hdeq : EqOn (derivWithin (fun y => ∫ u in (0 : ℝ)..1, K y u) (Icc a b))
        (fun y => ∫ u in (0 : ℝ)..1, derivWithin (fun z => K z u) (Icc a b) y) (Icc a b) := by
      intro y hy
      have h0 : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
        simpa only [iteratedDerivWithin_zero] using hK_cont 0 (Nat.zero_le _)
      have h1 : ContinuousOn (fun p : ℝ × ℝ => derivWithin (fun z => K z p.2) (Icc a b) p.1) (Icc a b ×ˢ Icc 0 1) := by
        simpa only [iteratedDerivWithin_one] using hK_cont 1 (Nat.succ_le_succ (Nat.zero_le _))
      have hd : ∀ z ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun w => K w u) (derivWithin (fun w => K w u) (Icc a b) z) (Icc a b) z :=
        fun z hz u hu => (((hK_cd u hu).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))).differentiableOn one_ne_zero z hz).hasDerivWithinAt
      exact (hasDerivWithinAt_integral_Icc h0 h1 hd hy).derivWithin (hud y hy)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdeq hx]
    have hK'_cd : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => derivWithin (fun z => K z u) (Icc a b) y) (Icc a b) :=
      fun u hu => by
        have h := contDiffOn_iteratedDerivWithin_Icc hab 1 n (by simpa only [Nat.add_comm 1 n] using hK_cd u hu)
        simpa only [iteratedDerivWithin_one] using h
    have hK'_cont : ∀ i ≤ n, ContinuousOn
        (fun p : ℝ × ℝ => iteratedDerivWithin i (fun y => derivWithin (fun z => K z p.2) (Icc a b) y) (Icc a b) p.1)
        (Icc a b ×ˢ Icc 0 1) := by
      intro i hi
      refine (hK_cont (i + 1) (Nat.succ_le_succ hi)).congr fun p _ => ?_
      exact (congrFun (iteratedDerivWithin_succ' (n := i) (f := fun z => K z p.2) (s := Icc a b)) p.1).symm
    rw [ih hK'_cd hK'_cont x hx]
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact (congrFun (iteratedDerivWithin_succ' (n := n) (f := fun z => K z u) (s := Icc a b)) x).symm

/-! ### 2. Unit-scale (`a = 1`) inner derivative bounds for `wtGreenR` at arbitrary order `m` -/

/-- For any `m : ℕ` and `lam ≥ 1`, there is a constant `C ≥ 0` such that on `[0, 2]`,
`|iteratedDerivWithin i (wtGreenR lam 1 G) (Icc 0 2) x| ≤ C * MG` for all `i ≤ m`. -/
lemma wtGreenR_unit_deriv_le_n {lam : ℝ} (hlam : 1 ≤ lam) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {MG : ℝ}, 0 ≤ MG → ∀ {G : ℝ → ℝ},
      ContDiffOn ℝ (m : WithTop ℕ∞) G (Icc 0 2) →
      (∀ i ≤ m, ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin i G (Icc 0 2) x| ≤ MG) →
      ∀ i ≤ m, ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin i (wtGreenR lam 1 G) (Icc 0 2) x| ≤ C * MG := by
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc h02
  obtain ⟨M1, hM1, hbd1⟩ := exists_affine_rpow_deriv_bound h02 one_pos (by norm_num : (1 : ℝ) ≤ 3) (-lam / 2) m
  obtain ⟨M2, hM2, hbd2⟩ := exists_affine_rpow_deriv_bound h02 one_pos (by norm_num : (1 : ℝ) ≤ 3) (lam / 2 - 1) m
  refine ⟨2 * 2 ^ m * M1 * (2 ^ m * M2), by positivity, ?_⟩
  intro MG hMG G hG hGbd i hi x hx
  have hpre_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y : ℝ => 2 * (1 + 1 * y) ^ (-lam / 2)) (Icc 0 2) :=
    contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      fun y hy => by linarith only [hy.1])
  have hpre_bd : ∀ j ≤ i, ∀ y ∈ Icc (0 : ℝ) 2,
      |iteratedDerivWithin j (fun z => 2 * (1 + 1 * z) ^ (-lam / 2)) (Icc 0 2) y| ≤ 2 * M1 := by
    intro j hj y hy
    rw [iteratedDerivWithin_const_mul_field, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left
      (hbd1 1 1 (by norm_num) (fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2]⟩) j (hj.trans hi) y hy)
      two_pos.le
  set K : ℝ → ℝ → ℝ := fun y u =>
    u ^ (lam - 1) * ((2 - u ^ 2 + u ^ 2 * y) ^ (lam / 2 - 1) * G (1 - u ^ 2 + u ^ 2 * y))
  have hmap : ∀ y ∈ Icc (0 : ℝ) 2, ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ^ 2 + u ^ 2 * y ∈ Icc (0 : ℝ) 2 := by
    intro y hy u hu
    have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
    exact ⟨by nlinarith only [hu2.1, hu2.2, hy.1], by nlinarith only [hu2.1, hu2.2, hy.2]⟩
  have h2u_pos : ∀ y ∈ Icc (0 : ℝ) 2, ∀ u ∈ Icc (0 : ℝ) 1, 1 ≤ 2 - u ^ 2 + u ^ 2 * y ∧ 2 - u ^ 2 + u ^ 2 * y ≤ 3 := by
    intro y hy u hu
    have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
    exact ⟨by nlinarith only [hu2.1, hu2.2, hy.1], by nlinarith only [hu2.1, hu2.2, hy.2]⟩
  have hK_cd : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (i : WithTop ℕ∞) (fun y => K y u) (Icc 0 2) := by
    intro u hu
    have h1 : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y => (2 - u ^ 2 + u ^ 2 * y) ^ (lam / 2 - 1)) (Icc 0 2) :=
      ContDiffOn.rpow_const_of_ne (by fun_prop) fun y hy => by linarith only [(h2u_pos y hy u hu).1]
    have h2 : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y => G (1 - u ^ 2 + u ^ 2 * y)) (Icc 0 2) :=
      (hG.of_le (by exact_mod_cast hi)).comp (by fun_prop) (fun y hy => hmap y hy u hu)
    exact contDiffOn_const.mul (h1.mul h2)
  have hK_cont : ∀ j ≤ i, ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin j (fun y => K y p.2) (Icc 0 2) p.1)
      (Icc 0 2 ×ˢ Icc 0 1) := by
    intro j hj
    set K1 : ℝ × ℝ → ℝ := fun p => (2 - p.2 ^ 2 + p.2 ^ 2 * p.1) ^ (lam / 2 - 1) * G (1 - p.2 ^ 2 + p.2 ^ 2 * p.1)
    have hK1_cd : ContDiffOn ℝ (i : WithTop ℕ∞) K1 (Icc 0 2 ×ˢ Icc 0 1) := by
      have h1 : ContDiffOn ℝ (i : WithTop ℕ∞) (fun p : ℝ × ℝ => (2 - p.2 ^ 2 + p.2 ^ 2 * p.1) ^ (lam / 2 - 1))
          (Icc 0 2 ×ˢ Icc 0 1) :=
        ContDiffOn.rpow_const_of_ne (by fun_prop) fun p hp => by linarith only [(h2u_pos p.1 hp.1 p.2 hp.2).1]
      have h2 : ContDiffOn ℝ (i : WithTop ℕ∞) (fun p : ℝ × ℝ => G (1 - p.2 ^ 2 + p.2 ^ 2 * p.1))
          (Icc 0 2 ×ˢ Icc 0 1) :=
        (hG.of_le (by exact_mod_cast hi)).comp (by fun_prop) (fun p hp => hmap p.1 hp.1 p.2 hp.2)
      exact h1.mul h2
    have hprod_ud : UniqueDiffOn ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) := hud.prod (uniqueDiffOn_Icc zero_lt_one)
    have hK1_cont : ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin j (fun y => K1 (y, p.2)) (Icc 0 2) p.1)
        (Icc 0 2 ×ˢ Icc 0 1) := by
      have hfd := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn
        (hK1_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hprod_ud)
      refine hfd.congr fun p hp => ?_
      have haux : ∀ (r : ℕ), r ≤ i → ∀ (q : ℝ × ℝ), q ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 →
          iteratedDerivWithin r (fun y => K1 (y, q.2)) (Icc 0 2) q.1 =
            iteratedFDerivWithin ℝ r K1 (Icc 0 2 ×ˢ Icc 0 1) q (fun _ => ((1 : ℝ), (0 : ℝ))) := by
        intro r hr
        induction r with
        | zero => intro q _; simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
        | succ r ihr =>
          intro q hq
          rw [iteratedDerivWithin_succ]
          have hfm_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) K1 (Icc 0 2 ×ˢ Icc 0 1) :=
            hK1_cd.of_le (by exact_mod_cast hr)
          have hdiff_r : DifferentiableWithinAt ℝ (fun w => iteratedFDerivWithin ℝ r K1 (Icc 0 2 ×ˢ Icc 0 1) w)
              (Icc 0 2 ×ˢ Icc 0 1) q :=
            (hfm_cd.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_self r) hprod_ud) q hq
          have hfd_eval : HasFDerivWithinAt
              (fun w => iteratedFDerivWithin ℝ r K1 (Icc 0 2 ×ˢ Icc 0 1) w (fun _ => ((1 : ℝ), (0 : ℝ))))
              ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).comp
                (fderivWithin ℝ (iteratedFDerivWithin ℝ r K1 (Icc 0 2 ×ˢ Icc 0 1)) (Icc 0 2 ×ˢ Icc 0 1) q))
              (Icc 0 2 ×ˢ Icc 0 1) q :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp_hasFDerivWithinAt
              q hdiff_r.hasFDerivWithinAt
          have hslice : HasDerivWithinAt (fun y : ℝ => (y, q.2)) ((1 : ℝ), (0 : ℝ)) (Icc 0 2) q.1 :=
            (hasDerivWithinAt_id q.1 (Icc 0 2)).prodMk (hasDerivWithinAt_const q.1 (Icc 0 2) q.2)
          have hmaps_s : MapsTo (fun y : ℝ => (y, q.2)) (Icc (0 : ℝ) 2) (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) :=
            fun y hy => ⟨hy, hq.2⟩
          have hcomp := (hfd_eval.comp q.1 hslice.hasFDerivWithinAt hmaps_s).hasDerivWithinAt.congr
            (fun y hy => ihr (Nat.le_of_succ_le hr) (y, q.2) ⟨hy, hq.2⟩)
            (ihr (Nat.le_of_succ_le hr) q hq)
          rw [hcomp.derivWithin (hud q.1 hq.1), iteratedFDerivWithin_succ_apply_left]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
            ContinuousMultilinearMap.apply_apply]
          rfl
      exact haux j hj p hp
    have hupow : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (lam - 1)) (Icc 0 2 ×ˢ Icc 0 1) :=
      continuousOn_snd.rpow_const fun p hp => Or.inr (by linarith only [hlam])
    refine (hupow.mul hK1_cont).congr fun p hp => ?_
    dsimp only [K, K1]
    rw [iteratedDerivWithin_const_mul_field]; rfl
  have hint_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y => ∫ u in (0 : ℝ)..1, K y u) (Icc 0 2) :=
    (contDiffOn_integral_Icc h02 i K hK_cd hK_cont).1
  have hint_bd : ∀ j ≤ i, ∀ y ∈ Icc (0 : ℝ) 2,
      |iteratedDerivWithin j (fun z => ∫ u in (0 : ℝ)..1, K z u) (Icc 0 2) y| ≤ 2 ^ m * M2 * MG := by
    intro j hj y hy
    rw [iteratedDerivWithin_integral_Icc_eq h02 j (fun u hu => (hK_cd u hu).of_le (by exact_mod_cast hj))
      (fun r hr => hK_cont r (hr.trans hj)) y hy]
    have hpt : ∀ u ∈ uIoc (0 : ℝ) 1, ‖iteratedDerivWithin j (fun z => K z u) (Icc 0 2) y‖ ≤ 2 ^ m * M2 * MG := by
      intro u hu
      rw [uIoc_of_le zero_le_one] at hu
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [huI.1, huI.2]⟩
      rw [Real.norm_eq_abs]
      dsimp only [K]
      rw [iteratedDerivWithin_const_mul_field, abs_mul, abs_of_nonneg (Real.rpow_nonneg huI.1 _)]
      have hup1 : u ^ (lam - 1) ≤ 1 := Real.rpow_le_one huI.1 huI.2 (by linarith only [hlam])
      have h1_cd : ContDiffOn ℝ (j : WithTop ℕ∞) (fun z => (2 - u ^ 2 + u ^ 2 * z) ^ (lam / 2 - 1)) (Icc 0 2) :=
        ContDiffOn.rpow_const_of_ne (by fun_prop) fun z hz => by linarith only [(h2u_pos z hz u huI).1]
      have h2_cd : ContDiffOn ℝ (j : WithTop ℕ∞) (fun z => G (1 - u ^ 2 + u ^ 2 * z)) (Icc 0 2) :=
        (hG.of_le (by exact_mod_cast hj.trans hi)).comp (by fun_prop) (fun z hz => hmap z hz u huI)
      have h1_bd : ∀ r ≤ j, ∀ z ∈ Icc (0 : ℝ) 2,
          |iteratedDerivWithin r (fun w => (2 - u ^ 2 + u ^ 2 * w) ^ (lam / 2 - 1)) (Icc 0 2) z| ≤ M2 :=
        fun r hr z hz => hbd2 (2 - u ^ 2) (u ^ 2) (by rw [abs_of_nonneg hu2.1]; exact hu2.2)
          (fun w hw => h2u_pos w hw u huI) r ((hr.trans hj).trans hi) z hz
      have h2_bd : ∀ r ≤ j, ∀ z ∈ Icc (0 : ℝ) 2,
          |iteratedDerivWithin r (fun w => G (1 - u ^ 2 + u ^ 2 * w)) (Icc 0 2) z| ≤ MG := by
        intro r hr z hz
        rw [iteratedDerivWithin_comp_affine h02 h02 (fun w hw => hmap w hw u huI) r G
          (hG.of_le (by exact_mod_cast (hr.trans hj).trans hi)) z hz, abs_mul, abs_pow, abs_of_nonneg hu2.1]
        have hu2r : (u ^ 2) ^ r ≤ 1 := pow_le_one₀ hu2.1 hu2.2
        calc (u ^ 2) ^ r * |iteratedDerivWithin r G (Icc 0 2) (1 - u ^ 2 + u ^ 2 * z)|
            ≤ 1 * MG := mul_le_mul hu2r (hGbd r ((hr.trans hj).trans hi) _ (hmap z hz u huI)) (abs_nonneg _) zero_le_one
          _ = MG := one_mul MG
      have hmul := iteratedDerivWithin_mul_le h02 j hM2 hMG h1_cd h2_cd h1_bd h2_bd y hy
      have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (hj.trans hi)
      calc u ^ (lam - 1) * |iteratedDerivWithin j (fun z => (2 - u ^ 2 + u ^ 2 * z) ^ (lam / 2 - 1) * G (1 - u ^ 2 + u ^ 2 * z)) (Icc 0 2) y|
          ≤ 1 * (2 ^ j * M2 * MG) := mul_le_mul hup1 hmul (abs_nonneg _) zero_le_one
        _ = 2 ^ j * M2 * MG := one_mul _
        _ ≤ 2 ^ m * M2 * MG := by gcongr
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
    exact hle
  have hwt_eq : EqOn (wtGreenR lam 1 G) (fun y => (2 * (1 + 1 * y) ^ (-lam / 2)) * ∫ u in (0 : ℝ)..1, K y u) (Icc 0 2) := by
    intro y _
    unfold wtGreenR; dsimp only [K]
    congr 1
    · congr 1; congr 1; ring
    · refine intervalIntegral.integral_congr fun u _ => ?_
      have e1 : 2 * (1 : ℝ) + u ^ 2 * (y - 1) = 2 - u ^ 2 + u ^ 2 * y := by ring
      have e2 : (1 : ℝ) + u ^ 2 * (y - 1) = 1 - u ^ 2 + u ^ 2 * y := by ring
      rw [e1, e2]; ring
  rw [iteratedDerivWithin_congr hwt_eq hx]
  have hprod := iteratedDerivWithin_mul_le h02 i (by positivity : 0 ≤ 2 * M1) (by positivity : 0 ≤ 2 ^ m * M2 * MG)
    hpre_cd hint_cd hpre_bd hint_bd x hx
  have h2i : (2 : ℝ) ^ i ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hi
  calc |iteratedDerivWithin i (fun y => 2 * (1 + 1 * y) ^ (-lam / 2) * ∫ u in (0 : ℝ)..1, K y u) (Icc 0 2) x|
      ≤ 2 ^ i * (2 * M1) * (2 ^ m * M2 * MG) := hprod
    _ ≤ 2 ^ m * (2 * M1) * (2 ^ m * M2 * MG) := by gcongr
    _ = 2 * 2 ^ m * M1 * (2 ^ m * M2) * MG := by ring

/-! ### 3. General `n`-th derivative ODE identity -/

/-- General `n`-th derivative identity for `(x^2 - α) b' + λ x b = F` on `Icc (-R0) R0` (`n ≥ 1`):
`(x^2 - α) b^{(n+1)} + (2 n + λ) x b^{(n)} + (n (n - 1) + n λ) b^{(n-1)} = F^{(n)}`. -/
lemma wt_ode_higher_deriv_ind {lam R0 α : ℝ} (hR0 : 0 < R0) {F b : ℝ → ℝ} :
    ∀ (n : ℕ), 1 ≤ n →
      ContDiffOn ℝ (n : WithTop ℕ∞) F (Icc (-R0) R0) →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) b (Icc (-R0) R0) →
      (∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin b (Icc (-R0) R0) x + lam * x * b x = F x) →
      ∀ x ∈ Icc (-R0) R0,
        (x ^ 2 - α) * iteratedDerivWithin (n + 1) b (Icc (-R0) R0) x +
          (2 * (n : ℝ) + lam) * x * iteratedDerivWithin n b (Icc (-R0) R0) x +
          ((n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * lam) * iteratedDerivWithin (n - 1) b (Icc (-R0) R0) x =
            iteratedDerivWithin n F (Icc (-R0) R0) x := by
  have hR0_lt : -R0 < R0 := by linarith only [hR0]
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc hR0_lt
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hF hb hode x hx
    cases n with
    | zero =>
      have hb2 : ContDiffOn ℝ 2 b (Icc (-R0) R0) := hb
      have hb1 : ContDiffOn ℝ 1 b (Icc (-R0) R0) := hb2.of_le (by norm_num)
      have hdb1 : ContDiffOn ℝ 1 (derivWithin b (Icc (-R0) R0)) (Icc (-R0) R0) := by
        have h := contDiffOn_iteratedDerivWithin_Icc hR0_lt 1 1 hb2
        simpa only [iteratedDerivWithin_one, Nat.cast_one] using h
      have hd_lhs : HasDerivWithinAt (fun y => (y ^ 2 - α) * derivWithin b (Icc (-R0) R0) y + lam * y * b y)
          ((x ^ 2 - α) * iteratedDerivWithin 2 b (Icc (-R0) R0) x +
            (2 * (1 : ℝ) + lam) * x * iteratedDerivWithin 1 b (Icc (-R0) R0) x +
            ((1 : ℝ) * ((1 : ℝ) - 1) + (1 : ℝ) * lam) * iteratedDerivWithin 0 b (Icc (-R0) R0) x)
          (Icc (-R0) R0) x := by
        have hq : HasDerivWithinAt (fun y : ℝ => y ^ 2 - α) (2 * x) (Icc (-R0) R0) x :=
          (((hasDerivWithinAt_id x (Icc (-R0) R0)).pow 2).sub_const α).congr_deriv (by simp)
        have hdb : HasDerivWithinAt (derivWithin b (Icc (-R0) R0)) (iteratedDerivWithin 2 b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
          have h := (hdb1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
          have heq : derivWithin (derivWithin b (Icc (-R0) R0)) (Icc (-R0) R0) x = iteratedDerivWithin 2 b (Icc (-R0) R0) x := by
            rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
          rwa [heq] at h
        have hbb : HasDerivWithinAt b (iteratedDerivWithin 1 b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
          have h := (hb1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
          rwa [← iteratedDerivWithin_one (f := b)] at h
        have hlx : HasDerivWithinAt (fun y : ℝ => lam * y) lam (Icc (-R0) R0) x :=
          ((hasDerivWithinAt_id x (Icc (-R0) R0)).const_mul lam).congr_deriv (by ring)
        refine ((hq.mul hdb).add (hlx.mul hbb)).congr_deriv ?_
        rw [iteratedDerivWithin_one, iteratedDerivWithin_zero]; ring
      have hd_F : HasDerivWithinAt F (iteratedDerivWithin 1 F (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
        have h := (hF.differentiableOn one_ne_zero x hx).hasDerivWithinAt
        rwa [← iteratedDerivWithin_one (f := F)] at h
      have h1 := (hd_lhs.congr (fun y hy => (hode y hy).symm) (hode x hx).symm).derivWithin (hud x hx)
      have h2 := hd_F.derivWithin (hud x hx)
      simpa only [zero_add, Nat.cast_one, Nat.sub_self] using h1.symm.trans h2
    | succ m =>
      set k := m + 1
      have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
      have hFk : ContDiffOn ℝ (k : WithTop ℕ∞) F (Icc (-R0) R0) := hF.of_le (by exact_mod_cast Nat.le_succ k)
      have hbk1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) b (Icc (-R0) R0) := hb.of_le (by exact_mod_cast Nat.le_succ (k + 1))
      have heq_k : EqOn (fun y => (y ^ 2 - α) * iteratedDerivWithin (k + 1) b (Icc (-R0) R0) y +
          (2 * (k : ℝ) + lam) * y * iteratedDerivWithin k b (Icc (-R0) R0) y +
          ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * iteratedDerivWithin (k - 1) b (Icc (-R0) R0) y)
          (iteratedDerivWithin k F (Icc (-R0) R0)) (Icc (-R0) R0) :=
        fun y hy => ih hk hFk hbk1 hode y hy
      have hd_b : ∀ r ≤ k + 1, HasDerivWithinAt (iteratedDerivWithin r b (Icc (-R0) R0))
          (iteratedDerivWithin (r + 1) b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
        intro r hr
        have hcd_r : ContDiffOn ℝ 1 (iteratedDerivWithin r b (Icc (-R0) R0)) (Icc (-R0) R0) :=
          contDiffOn_iteratedDerivWithin_Icc hR0_lt r 1 (hb.of_le (by exact_mod_cast Nat.succ_le_succ hr))
        have h := (hcd_r.differentiableOn one_ne_zero x hx).hasDerivWithinAt
        rwa [← congrFun (iteratedDerivWithin_succ (f := b) (n := r)) x] at h
      have hq : HasDerivWithinAt (fun y : ℝ => y ^ 2 - α) (2 * x) (Icc (-R0) R0) x :=
        (((hasDerivWithinAt_id x (Icc (-R0) R0)).pow 2).sub_const α).congr_deriv (by simp)
      have hlx : HasDerivWithinAt (fun y : ℝ => (2 * (k : ℝ) + lam) * y) (2 * (k : ℝ) + lam) (Icc (-R0) R0) x :=
        ((hasDerivWithinAt_id x (Icc (-R0) R0)).const_mul _).congr_deriv (by ring)
      have hd1 := hq.mul (hd_b (k + 1) le_rfl)
      have hd2 := hlx.mul (hd_b k (Nat.le_succ k))
      have hd3 := (hd_b (k - 1) (by omega)).const_mul ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam)
      have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [hkm1] at hd3
      have hd_lhs := ((hd1.add hd2).add hd3).congr_deriv (by
        show _ = (x ^ 2 - α) * iteratedDerivWithin (k + 2) b (Icc (-R0) R0) x +
          (2 * ((k + 1 : ℕ) : ℝ) + lam) * x * iteratedDerivWithin (k + 1) b (Icc (-R0) R0) x +
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) + ((k + 1 : ℕ) : ℝ) * lam) *
            iteratedDerivWithin k b (Icc (-R0) R0) x
        push_cast; ring)
      have hFk1_cd : ContDiffOn ℝ 1 (iteratedDerivWithin k F (Icc (-R0) R0)) (Icc (-R0) R0) :=
        contDiffOn_iteratedDerivWithin_Icc hR0_lt k 1 hF
      have hd_F : HasDerivWithinAt (iteratedDerivWithin k F (Icc (-R0) R0))
          (iteratedDerivWithin (k + 1) F (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
        have h := (hFk1_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
        rwa [← congrFun (iteratedDerivWithin_succ (f := F) (n := k)) x] at h
      have h1 := (hd_lhs.congr (fun y hy => (heq_k hy).symm) (heq_k hx).symm).derivWithin (hud x hx)
      have h2 := hd_F.derivWithin (hud x hx)
      simpa only [Nat.add_sub_cancel] using h1.symm.trans h2

/-! ### 4. `C^m` regularity and unified derivative bounds for `wtGreenZero` and `wtSolR` -/

/-- `wtGreenZero` is `C^m` on `Icc (-R0) R0` with `|b^{(i)}(x)| ≤ C M |x|^{q - 1 - i}` (`q ≥ 3`, `q ≥ m + 2`). -/
lemma wtGreenZero_Cm {lam R0 : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) :
    ∀ (m : ℕ) {q : ℕ}, 3 ≤ q → m + 2 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ}, 0 ≤ M → ∀ {R : ℝ → ℝ},
        ContDiffOn ℝ (m : WithTop ℕ∞) R (Icc (-R0) R0) →
        (∀ i ≤ m, ∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin i R (Icc (-R0) R0) x| ≤ M * |x| ^ (q - i)) →
        ContDiffOn ℝ (m : WithTop ℕ∞) (wtGreenZero lam R) (Icc (-R0) R0) ∧
        (∀ i ≤ m, iteratedDerivWithin i (wtGreenZero lam R) (Icc (-R0) R0) 0 = 0) ∧
        (∀ i ≤ m, ∀ x ∈ Icc (-R0) R0,
          |iteratedDerivWithin i (wtGreenZero lam R) (Icc (-R0) R0) x| ≤ C * M * |x| ^ (q - 1 - i)) := by
  have hR0_lt : -R0 < R0 := by linarith only [hR0]
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc hR0_lt
  intro m
  induction m with
  | zero =>
    intro q hq3 hq
    refine ⟨1, zero_le_one, fun {M} hM {R} hR hRbd => ?_⟩
    have hb0 : wtGreenZero lam R 0 = 0 := by simp [wtGreenZero]
    have hbd : ∀ x ∈ Icc (-R0) R0, |wtGreenZero lam R x| ≤ M * |x| ^ (q - 1) :=
      fun x hx => wtGreenZero_abs_le hlam hR0 hM hq3 (fun s hs => by simpa [iteratedDerivWithin_zero] using hRbd 0 le_rfl s hs) hx
    have hcont : ContinuousOn (wtGreenZero lam R) (Icc (-R0) R0) := by
      refine continuousOn_of_ne_zero_and_linear_bound (C := M * R0 ^ (q - 2)) (by positivity) hb0
        (fun x hx hx0 => (wtGreenZero_ode_ne hlam hR0 hR.continuousOn
          (fun s hs => by
            have hs_le : |s| ≤ R0 := abs_le.mpr hs
            have h1 : |R s| ≤ M * |s| ^ q := by simpa [iteratedDerivWithin_zero] using hRbd 0 le_rfl s hs
            have hpow : |s| ^ q = |s| ^ (q - 3) * |s| ^ 3 := by rw [← pow_add, Nat.sub_add_cancel hq3]
            calc |R s| ≤ M * |s| ^ q := h1
              _ = M * (|s| ^ (q - 3) * |s| ^ 3) := by rw [hpow]
              _ ≤ M * (R0 ^ (q - 3) * |s| ^ 3) := by gcongr
              _ = M * R0 ^ (q - 3) * |s| ^ 3 := by ring) hx hx0).continuousWithinAt)
        (fun x hx => by
          have hx_le : |x| ≤ R0 := abs_le.mpr hx
          have hpow : |x| ^ (q - 1) = |x| ^ (q - 2) * |x| := by rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
          calc |wtGreenZero lam R x| ≤ M * |x| ^ (q - 1) := hbd x hx
            _ = M * (|x| ^ (q - 2) * |x|) := by rw [hpow]
            _ ≤ M * (R0 ^ (q - 2) * |x|) := by gcongr
            _ = M * R0 ^ (q - 2) * |x| := by ring)
    exact ⟨contDiffOn_zero.mpr hcont, fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simpa using hb0,
      fun i hi x hx => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simpa [iteratedDerivWithin_zero] using hbd x hx⟩
  | succ m ih =>
    intro q hq3 hq
    cases m with
    | zero =>
      refine ⟨1 + lam, by linarith only [hlam], fun {M} hM {R} hR hRbd => ?_⟩
      have hR0bd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q := fun s hs => by
        simpa [iteratedDerivWithin_zero] using hRbd 0 (Nat.zero_le _) s hs
      obtain ⟨hcd1, _, hd0, hd_bd⟩ := wtGreenZero_C1 hlam hR0 hM hq3 hR hR0bd
      refine ⟨hcd1, fun i hi => ?_, fun i hi x hx => ?_⟩
      · interval_cases i
        · simp [wtGreenZero]
        · rw [iteratedDerivWithin_one]; exact hd0
      · interval_cases i
        · rw [iteratedDerivWithin_zero]
          have h0 := wtGreenZero_abs_le hlam hR0 hM hq3 hR0bd hx
          have h1 : 0 ≤ M * |x| ^ (q - 1) := mul_nonneg hM (pow_nonneg (abs_nonneg x) (q - 1))
          have h2 : M * |x| ^ (q - 1) ≤ (1 + lam) * (M * |x| ^ (q - 1)) := by nlinarith only [hlam, h1]
          calc |wtGreenZero lam R x| ≤ M * |x| ^ (q - 1) := h0
            _ ≤ (1 + lam) * (M * |x| ^ (q - 1)) := h2
            _ = (1 + lam) * M * |x| ^ (q - 1) := by ring
        · rw [iteratedDerivWithin_one]; exact hd_bd x hx
    | succ k =>
      set r := k + 1
      obtain ⟨Cprev, hCprev, hprev⟩ := ih (q := q) hq3 (by omega)
      set Cnext := max Cprev (1 + (2 * (r : ℝ) + lam) * Cprev + ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * Cprev)
      have hCnext : 0 ≤ Cnext := le_trans hCprev (le_max_left _ _)
      refine ⟨Cnext, hCnext, fun {M} hM {R} hR hRbd => ?_⟩
      obtain ⟨hb_cd, hb0_i, hb_bd⟩ := hprev hM (hR.of_le (by exact_mod_cast Nat.le_succ r))
        (fun i hi x hx => hRbd i (hi.trans (Nat.le_succ r)) x hx)
      set b := wtGreenZero lam R
      have hR0bd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q := fun s hs => by
        simpa [iteratedDerivWithin_zero] using hRbd 0 (Nat.zero_le _) s hs
      have hode := (wtGreenZero_C1 hlam hR0 hM hq3 (hR.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))) hR0bd).2.1
      have hode_r : ∀ x ∈ Icc (-R0) R0,
          x ^ 2 * iteratedDerivWithin r b (Icc (-R0) R0) x +
            (2 * ((r - 1 : ℕ) : ℝ) + lam) * x * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x +
            (((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) - 1) + ((r - 1 : ℕ) : ℝ) * lam) *
              iteratedDerivWithin (r - 2) b (Icc (-R0) R0) x =
            iteratedDerivWithin (r - 1) R (Icc (-R0) R0) x := by
        cases k with
        | zero =>
          intro x hx
          have h1 := hode x hx
          simp only [r, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_add, zero_sub,
            iteratedDerivWithin_one, iteratedDerivWithin_zero, add_zero]
          exact h1
        | succ k' =>
          intro x hx
          have h := wt_ode_higher_deriv_ind (α := 0) hR0 (k' + 1) (by omega)
            (hR.of_le (by exact_mod_cast (by omega : k' + 1 ≤ k' + 1 + 1 + 1)))
            (by simpa only [show k' + 1 + 1 = r by omega] using hb_cd)
            (fun y hy => by simpa only [sub_zero] using hode y hy) x hx
          have hr1 : r - 1 = k' + 1 := by omega
          have hr2 : r - 2 = k' := by omega
          have hr0 : k' + 1 + 1 = r := by omega
          have hr2' : k' + 1 - 1 = k' := by omega
          rw [hr1, hr2, ← hr0]; rw [sub_zero, hr2'] at h; exact h
      have hb_cd_ne : ∀ x ∈ Icc (-R0) R0, x ≠ 0 →
          ∃ g : ℝ, HasDerivWithinAt (iteratedDerivWithin r b (Icc (-R0) R0)) g (Icc (-R0) R0) x ∧
            x ^ 2 * g + (2 * (r : ℝ) + lam) * x * iteratedDerivWithin r b (Icc (-R0) R0) x +
              ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x =
              iteratedDerivWithin r R (Icc (-R0) R0) x := by
        intro x hx hx0
        set A := fun y => iteratedDerivWithin (r - 1) R (Icc (-R0) R0) y -
          (2 * ((r - 1 : ℕ) : ℝ) + lam) * y * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) y -
          (((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) - 1) + ((r - 1 : ℕ) : ℝ) * lam) *
            iteratedDerivWithin (r - 2) b (Icc (-R0) R0) y
        have hbr_eq : ∀ y ∈ Icc (-R0) R0, y ≠ 0 → iteratedDerivWithin r b (Icc (-R0) R0) y = A y / y ^ 2 := by
          intro y hy hy0
          have := hode_r y hy
          rw [eq_div_iff (pow_ne_zero 2 hy0)]; linarith only [this]
        have hR_cd1 : ContDiffOn ℝ 1 (iteratedDerivWithin (r - 1) R (Icc (-R0) R0)) (Icc (-R0) R0) :=
          contDiffOn_iteratedDerivWithin_Icc hR0_lt (r - 1) 1 (hR.of_le (by exact_mod_cast (by omega : r - 1 + 1 ≤ r + 1)))
        have hb_cd1_1 : ContDiffOn ℝ 1 (iteratedDerivWithin (r - 1) b (Icc (-R0) R0)) (Icc (-R0) R0) :=
          contDiffOn_iteratedDerivWithin_Icc hR0_lt (r - 1) 1 (hb_cd.of_le (by exact_mod_cast (by omega : r - 1 + 1 ≤ r)))
        have hb_cd1_2 : ContDiffOn ℝ 1 (iteratedDerivWithin (r - 2) b (Icc (-R0) R0)) (Icc (-R0) R0) :=
          contDiffOn_iteratedDerivWithin_Icc hR0_lt (r - 2) 1 (hb_cd.of_le (by exact_mod_cast (by omega : r - 2 + 1 ≤ r)))
        have hdR : HasDerivWithinAt (iteratedDerivWithin (r - 1) R (Icc (-R0) R0))
            (iteratedDerivWithin r R (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
          have h := (hR_cd1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
          rwa [← congrFun (iteratedDerivWithin_succ (f := R) (n := r - 1)) x, show r - 1 + 1 = r by omega] at h
        have hdb1 : HasDerivWithinAt (iteratedDerivWithin (r - 1) b (Icc (-R0) R0))
            (iteratedDerivWithin r b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
          have h := (hb_cd1_1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
          rwa [← congrFun (iteratedDerivWithin_succ (f := b) (n := r - 1)) x, show r - 1 + 1 = r by omega] at h
        have hdb2 : HasDerivWithinAt (iteratedDerivWithin (r - 2) b (Icc (-R0) R0))
            (iteratedDerivWithin (r - 2 + 1) b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
          have h := (hb_cd1_2.differentiableOn one_ne_zero x hx).hasDerivWithinAt
          rwa [← congrFun (iteratedDerivWithin_succ (f := b) (n := r - 2)) x] at h
        have hA_d : HasDerivWithinAt A
            (iteratedDerivWithin r R (Icc (-R0) R0) x -
              (2 * ((r - 1 : ℕ) : ℝ) + lam) * (iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x + x * iteratedDerivWithin r b (Icc (-R0) R0) x) -
              (((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) - 1) + ((r - 1 : ℕ) : ℝ) * lam) *
                iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
          have hlin : HasDerivWithinAt (fun y : ℝ => (2 * ((r - 1 : ℕ) : ℝ) + lam) * y) (2 * ((r - 1 : ℕ) : ℝ) + lam) (Icc (-R0) R0) x :=
            ((hasDerivWithinAt_id x (Icc (-R0) R0)).const_mul _).congr_deriv (by ring)
          refine ((hdR.sub (hlin.mul hdb1)).sub (hdb2.const_mul _)).congr_deriv ?_
          cases k with
          | zero => simp [r]; ring
          | succ k' =>
            have e : r - 2 + 1 = r - 1 := by omega
            rw [e]; ring
        have hsq_d : HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * x) (Icc (-R0) R0) x :=
          ((hasDerivWithinAt_id x (Icc (-R0) R0)).pow 2).congr_deriv (by simp)
        have hdiv_d := hA_d.div hsq_d (pow_ne_zero 2 hx0)
        have hev : iteratedDerivWithin r b (Icc (-R0) R0) =ᶠ[𝓝[Icc (-R0) R0] x] fun y => A y / y ^ 2 := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0), self_mem_nhdsWithin] with y hyne hyI
          exact hbr_eq y hyI hyne
        have hfinal := hdiv_d.congr_of_eventuallyEq hev (hbr_eq x hx hx0)
        refine ⟨_, hfinal, ?_⟩
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
        have hA_val : A x = x ^ 2 * iteratedDerivWithin r b (Icc (-R0) R0) x := by
          have := hode_r x hx; dsimp only [A]; linarith only [this]
        rw [hA_val]
        have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hr_cast]
        field_simp [hx2]; ring
      set gfun : ℝ → ℝ := fun x =>
        if x = 0 then 0
        else (iteratedDerivWithin r R (Icc (-R0) R0) x -
          (2 * (r : ℝ) + lam) * x * iteratedDerivWithin r b (Icc (-R0) R0) x -
          ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x) / x ^ 2
      have hbr_d : ∀ x ∈ Icc (-R0) R0, HasDerivWithinAt (iteratedDerivWithin r b (Icc (-R0) R0)) (gfun x) (Icc (-R0) R0) x := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0
          simp only [gfun, ↓reduceIte]
          refine hasDerivWithinAt_zero_of_sq_bound hR0 (by positivity : 0 ≤ Cprev * M * R0 ^ (q - 1 - r - 2))
            (hb0_i r le_rfl) fun s hs => ?_
          have hs_le : |s| ≤ R0 := abs_le.mpr hs
          have hpow : |s| ^ (q - 1 - r) = |s| ^ (q - 1 - r - 2) * |s| ^ 2 := by
            rw [← pow_add, show q - 1 - r - 2 + 2 = q - 1 - r by omega]
          calc |iteratedDerivWithin r b (Icc (-R0) R0) s| ≤ Cprev * M * |s| ^ (q - 1 - r) := hb_bd r le_rfl s hs
            _ = Cprev * M * (|s| ^ (q - 1 - r - 2) * |s| ^ 2) := by rw [hpow]
            _ ≤ Cprev * M * (R0 ^ (q - 1 - r - 2) * |s| ^ 2) := by gcongr
            _ = Cprev * M * R0 ^ (q - 1 - r - 2) * |s| ^ 2 := by ring
        · obtain ⟨g, hg, hgeq⟩ := hb_cd_ne x hx hx0
          have hg_eq : g = gfun x := by
            simp only [gfun, hx0, ↓reduceIte]
            rw [eq_div_iff (pow_ne_zero 2 hx0)]; linarith only [hgeq]
          rwa [← hg_eq]
      have hg_bd : ∀ x ∈ Icc (-R0) R0, |gfun x| ≤ Cnext * M * |x| ^ (q - 1 - (r + 1)) := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0; simp only [gfun, ↓reduceIte, abs_zero]; positivity
        · simp only [gfun, hx0, ↓reduceIte]
          have hxa : 0 < |x| := abs_pos.mpr hx0
          rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hx0), ← sq_abs x, div_le_iff₀ (sq_pos_of_pos hxa)]
          have h1 := hRbd r (Nat.le_succ r) x hx
          have h2 := hb_bd r le_rfl x hx
          have h3 := hb_bd (r - 1) (Nat.sub_le r 1) x hx
          have hcoef1 : 0 ≤ 2 * (r : ℝ) + lam := by positivity
          have hcoef2 : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
            nlinarith only [hr1, hlam]
          have htri : |iteratedDerivWithin r R (Icc (-R0) R0) x -
              (2 * (r : ℝ) + lam) * x * iteratedDerivWithin r b (Icc (-R0) R0) x -
              ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x| ≤
              |iteratedDerivWithin r R (Icc (-R0) R0) x| +
              (2 * (r : ℝ) + lam) * |x| * |iteratedDerivWithin r b (Icc (-R0) R0) x| +
              ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * |iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x| := by
            calc _ ≤ |iteratedDerivWithin r R (Icc (-R0) R0) x - (2 * (r : ℝ) + lam) * x * iteratedDerivWithin r b (Icc (-R0) R0) x| +
                    |((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x| := abs_sub _ _
              _ ≤ (|iteratedDerivWithin r R (Icc (-R0) R0) x| + |(2 * (r : ℝ) + lam) * x * iteratedDerivWithin r b (Icc (-R0) R0) x|) +
                    |((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) x| := by
                  gcongr; exact abs_sub _ _
              _ = _ := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hcoef1, abs_of_nonneg hcoef2]
          have hp1 : |x| ^ (q - r) = |x| ^ (q - 1 - (r + 1)) * |x| ^ 2 := by
            rw [← pow_add, show q - 1 - (r + 1) + 2 = q - r by omega]
          have hp2 : |x| * |x| ^ (q - 1 - r) = |x| ^ (q - 1 - (r + 1)) * |x| ^ 2 := by
            rw [mul_comm, ← pow_succ, ← pow_add, show q - 1 - r + 1 = q - 1 - (r + 1) + 2 by omega]
          have hp3 : |x| ^ (q - 1 - (r - 1)) = |x| ^ (q - 1 - (r + 1)) * |x| ^ 2 := by
            rw [← pow_add, show q - 1 - (r + 1) + 2 = q - 1 - (r - 1) by omega]
          have hC_ge : 1 + (2 * (r : ℝ) + lam) * Cprev + ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * Cprev ≤ Cnext :=
            le_max_right _ _
          calc _ ≤ M * |x| ^ (q - r) + (2 * (r : ℝ) + lam) * |x| * (Cprev * M * |x| ^ (q - 1 - r)) +
                  ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * (Cprev * M * |x| ^ (q - 1 - (r - 1))) := by
                refine htri.trans (add_le_add (add_le_add h1 ?_) ?_)
                · exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hcoef1 (abs_nonneg x))
                · exact mul_le_mul_of_nonneg_left h3 hcoef2
            _ = (1 + (2 * (r : ℝ) + lam) * Cprev + ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * Cprev) *
                  M * (|x| ^ (q - 1 - (r + 1)) * |x| ^ 2) := by
                rw [hp1, ← hp3, show (2 * (r : ℝ) + lam) * |x| * (Cprev * M * |x| ^ (q - 1 - r)) =
                  (2 * (r : ℝ) + lam) * Cprev * M * (|x| * |x| ^ (q - 1 - r)) by ring, hp2, hp3]; ring
            _ ≤ Cnext * M * (|x| ^ (q - 1 - (r + 1)) * |x| ^ 2) := by gcongr
            _ = Cnext * M * |x| ^ (q - 1 - (r + 1)) * |x| ^ 2 := by ring
      have hg_cont : ContinuousOn gfun (Icc (-R0) R0) := by
        refine continuousOn_of_ne_zero_and_linear_bound (C := Cnext * M * R0 ^ (q - 1 - (r + 1) - 1)) (by positivity)
          (by simp [gfun]) ?_ fun x hx => ?_
        · intro x hx hx0
          have hRc : ContinuousOn (iteratedDerivWithin r R (Icc (-R0) R0)) (Icc (-R0) R0) :=
            (contDiffOn_iteratedDerivWithin_Icc hR0_lt r 0 (hR.of_le (by exact_mod_cast (by omega : r + 0 ≤ r + 1)))).continuousOn
          have hbc1 : ContinuousOn (iteratedDerivWithin r b (Icc (-R0) R0)) (Icc (-R0) R0) :=
            (contDiffOn_iteratedDerivWithin_Icc hR0_lt r 0 (by simpa only [add_zero] using hb_cd)).continuousOn
          have hbc2 : ContinuousOn (iteratedDerivWithin (r - 1) b (Icc (-R0) R0)) (Icc (-R0) R0) :=
            (contDiffOn_iteratedDerivWithin_Icc hR0_lt (r - 1) 0 (hb_cd.of_le (by exact_mod_cast (by omega : r - 1 + 0 ≤ r)))).continuousOn
          have hrat : ContinuousWithinAt (fun y => (iteratedDerivWithin r R (Icc (-R0) R0) y -
              (2 * (r : ℝ) + lam) * y * iteratedDerivWithin r b (Icc (-R0) R0) y -
              ((r : ℝ) * ((r : ℝ) - 1) + (r : ℝ) * lam) * iteratedDerivWithin (r - 1) b (Icc (-R0) R0) y) / y ^ 2)
              (Icc (-R0) R0) x :=
            (((hRc x hx).sub (((continuousWithinAt_const.mul continuousWithinAt_id).mul (hbc1 x hx)))).sub
              (continuousWithinAt_const.mul (hbc2 x hx))).div (continuousWithinAt_id.pow 2) (pow_ne_zero 2 hx0)
          refine hrat.congr_of_eventuallyEq ?_ (by simp [gfun, hx0])
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)] with y hy0
          simp [gfun, hy0]
        · have hx_le : |x| ≤ R0 := abs_le.mpr hx
          have hpow : |x| ^ (q - 1 - (r + 1)) = |x| ^ (q - 1 - (r + 1) - 1) * |x| := by
            rw [← pow_succ, show q - 1 - (r + 1) - 1 + 1 = q - 1 - (r + 1) by omega]
          calc |gfun x| ≤ Cnext * M * |x| ^ (q - 1 - (r + 1)) := hg_bd x hx
            _ = Cnext * M * (|x| ^ (q - 1 - (r + 1) - 1) * |x|) := by rw [hpow]
            _ ≤ Cnext * M * (R0 ^ (q - 1 - (r + 1) - 1) * |x|) := by gcongr
            _ = Cnext * M * R0 ^ (q - 1 - (r + 1) - 1) * |x| := by ring
      have hb_cd_next : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) b (Icc (-R0) R0) := by
        have hstep : ∀ (j : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ (j : WithTop ℕ∞) f (Icc (-R0) R0) →
            ContDiffOn ℝ 1 (iteratedDerivWithin j f (Icc (-R0) R0)) (Icc (-R0) R0) →
            ContDiffOn ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f (Icc (-R0) R0) := by
          intro j; induction j with
          | zero => intro f _ h1; simpa only [iteratedDerivWithin_zero, zero_add, Nat.cast_one] using h1
          | succ j ihj =>
            intro f hf h1
            have hsucc : ((j + 1 + 1 : ℕ) : WithTop ℕ∞) = ((j + 1 : ℕ) : ℕ∞) + 1 := by norm_cast
            rw [hsucc, contDiffOn_succ_iff_derivWithin hud]
            have hf1 : ContDiffOn ℝ 1 f (Icc (-R0) R0) := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
            refine ⟨hf1.differentiableOn one_ne_zero, by simp, ?_⟩
            have hdf_j : ContDiffOn ℝ (j : WithTop ℕ∞) (derivWithin f (Icc (-R0) R0)) (Icc (-R0) R0) := by
              have h := contDiffOn_iteratedDerivWithin_Icc hR0_lt 1 j (by simpa only [Nat.add_comm 1 j] using hf)
              simpa only [iteratedDerivWithin_one] using h
            have h1' : ContDiffOn ℝ 1 (iteratedDerivWithin j (derivWithin f (Icc (-R0) R0)) (Icc (-R0) R0)) (Icc (-R0) R0) :=
              h1.congr fun x _ => (congrFun (iteratedDerivWithin_succ' (f := f) (s := Icc (-R0) R0) (n := j)) x).symm
            exact ihj hdf_j h1'
        have hbr_C1 : ContDiffOn ℝ 1 (iteratedDerivWithin r b (Icc (-R0) R0)) (Icc (-R0) R0) := by
          rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
          refine ⟨fun x hx => (hbr_d x hx).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
          exact hg_cont.congr fun x hx => (hbr_d x hx).derivWithin (hud x hx)
        exact hstep r hb_cd hbr_C1
      refine ⟨hb_cd_next, fun i hi => ?_, fun i hi x hx => ?_⟩
      · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · exact hb0_i i (Nat.le_of_lt_succ hlt)
        · rw [iteratedDerivWithin_succ, (hbr_d 0 ⟨by linarith only [hR0], hR0.le⟩).derivWithin (hud 0 ⟨by linarith only [hR0], hR0.le⟩)]
          simp [gfun]
      · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · exact (hb_bd i (Nat.le_of_lt_succ hlt) x hx).trans (by gcongr; exact le_max_left _ _)
        · rw [iteratedDerivWithin_succ, (hbr_d x hx).derivWithin (hud x hx)]
          exact hg_bd x hx

/-- Unified `C^m` regularity, exact ODE, and derivative bounds for `wtSolR` (`1 ≤ m`, `q ≥ m + 2`) across all `α ∈ [-α0, α0]`. -/
lemma wtSolR_Cm {lam R0 α0 : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (h4α0 : 4 * α0 ≤ R0 ^ 2)
    {m q : ℕ} (hm : 1 ≤ m) (hq : m + 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ}, 0 ≤ M → ∀ {R : ℝ → ℝ},
      ContDiffOn ℝ (m : WithTop ℕ∞) R (Icc (-R0) R0) →
      (∀ i ≤ m, ∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin i R (Icc (-R0) R0) x| ≤ M * |x| ^ (q - i)) →
      ∀ α ∈ Icc (-α0) α0,
        ContDiffOn ℝ (m : WithTop ℕ∞) (wtSolR lam R α) (Icc (-R0) R0) ∧
        (∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x +
          lam * x * wtSolR lam R α x = R x - wtObsR lam R α) ∧
        (∀ i ≤ m, ∀ x ∈ Icc (-R0) R0,
          |iteratedDerivWithin i (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            C * M * (max |x| (Real.sqrt |α|)) ^ (q - 1 - i)) := by
  have hq3 : 3 ≤ q := by omega
  have hR0_lt : -R0 < R0 := by linarith only [hR0]
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc hR0_lt
  obtain ⟨Cz, hCz, hzero⟩ := wtGreenZero_Cm hlam hR0 m hq3 hq
  obtain ⟨Cin, hCin, hunit⟩ := wtGreenR_unit_deriv_le_n hlam m
  let Cout : ℕ → ℝ := Nat.rec (wtC0 lam q) fun i prev =>
    max prev ((4 / 3 : ℝ) * (2 + (2 * (i : ℝ) + lam) * prev + ((i : ℝ) * ((i : ℝ) - 1) + (i : ℝ) * lam) * prev))
  have hCout_nn : ∀ i, 0 ≤ Cout i := by
    intro i; induction i with
    | zero => exact (wtC0_pos lam q).le
    | succ i ih => exact le_trans ih (le_max_left _ _)
  have hCout_mono : ∀ {i j}, i ≤ j → Cout i ≤ Cout j := by
    intro i j hij; induction hij with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (le_max_left _ _)
  set Ctot := max (max Cz (Cin * (2 ^ q + 1))) (Cout m)
  refine ⟨Ctot, le_trans (hCout_nn m) (le_max_right _ _), ?_⟩
  intro M hM R hR hRbd α hα
  have hR0bd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q := fun s hs => by
    simpa [iteratedDerivWithin_zero] using hRbd 0 (Nat.zero_le _) s hs
  have hobs_bd : |wtObsR lam R α| ≤ M * (Real.sqrt |α|) ^ q := by
    unfold wtObsR
    split_ifs with hαpos
    · have haR : Real.sqrt α ≤ R0 := by
        have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos.le
        nlinarith only [hsq, hα.2, h4α0, Real.sqrt_nonneg α, hR0]
      rw [abs_of_pos hαpos]
      exact wtMean_abs_le hlam (hR.continuousOn.mono (Icc_subset_Icc (by linarith only [haR]) haR))
        (fun s hs => (hR0bd s ⟨by linarith only [hs.1, haR], hs.2.trans haR⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) q) hM))
    · rw [abs_zero]; positivity
  have houter : ∀ {b : ℝ → ℝ}, ContDiffOn ℝ (m : WithTop ℕ∞) b (Icc (-R0) R0) →
      (∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin b (Icc (-R0) R0) x + lam * x * b x = R x - wtObsR lam R α) →
      (∀ x ∈ Icc (-R0) R0, |b x| ≤ wtC0 lam q * M * (max |x| (Real.sqrt |α|)) ^ (q - 1)) →
      ∀ i, i ≤ m → ∀ x ∈ Icc (-R0) R0, 0 < max |x| (Real.sqrt |α|) →
        (3 / 4 : ℝ) * (max |x| (Real.sqrt |α|)) ^ 2 ≤ |x ^ 2 - α| →
        |iteratedDerivWithin i b (Icc (-R0) R0) x| ≤ Cout i * M * (max |x| (Real.sqrt |α|)) ^ (q - 1 - i) := by
    intro b hb_cd hode hb0 i
    induction i using Nat.strongRecOn with
    | ind n ihn =>
      intro hn x hx hρ_pos hsep
      cases n with
      | zero => simpa [iteratedDerivWithin_zero, Cout] using hb0 x hx
      | succ i =>
        set ρ := max |x| (Real.sqrt |α|)
        have hx_le : |x| ≤ ρ := le_max_left _ _
        have ha_le : Real.sqrt |α| ≤ ρ := le_max_right _ _
        have hF_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (fun y => R y - wtObsR lam R α) (Icc (-R0) R0) :=
          (hR.of_le (by exact_mod_cast (Nat.le_of_succ_le hn))).sub contDiffOn_const
        have hF_bd : |iteratedDerivWithin i (fun y => R y - wtObsR lam R α) (Icc (-R0) R0) x| ≤ 2 * M * ρ ^ (q - i) := by
          cases i with
          | zero =>
            simp only [iteratedDerivWithin_zero, Nat.sub_zero]
            calc |R x - wtObsR lam R α| ≤ |R x| + |wtObsR lam R α| := abs_sub _ _
              _ ≤ M * |x| ^ q + M * (Real.sqrt |α|) ^ q := add_le_add (hR0bd x hx) hobs_bd
              _ ≤ M * ρ ^ q + M * ρ ^ q := add_le_add (by gcongr) (by gcongr)
              _ = 2 * M * ρ ^ q := by ring
          | succ j =>
            rw [iteratedDerivWithin_sub_const_Icc hR0_lt (Nat.succ_le_succ (Nat.zero_le j))
              (hR.of_le (by exact_mod_cast (Nat.le_of_succ_le hn))) x hx]
            have h1 := hRbd (j + 1) (Nat.le_of_succ_le hn) x hx
            have h2 : M * |x| ^ (q - (j + 1)) ≤ M * ρ ^ (q - (j + 1)) := by gcongr
            linarith only [h1, h2, mul_nonneg hM (pow_nonneg hρ_pos.le (q - (j + 1)))]
        have hprev_bd := ihn i (Nat.lt_succ_self i) (Nat.le_of_succ_le hn) x hx hρ_pos hsep
        have hbi_eq : |(x ^ 2 - α) * iteratedDerivWithin (i + 1) b (Icc (-R0) R0) x| ≤
            (2 + (2 * (i : ℝ) + lam) * Cout i + ((i : ℝ) * ((i : ℝ) - 1) + (i : ℝ) * lam) * Cout i) * M * ρ ^ (q - i) := by
          cases i with
          | zero =>
            have heq := hode x hx
            rw [iteratedDerivWithin_one]
            have hrew : (x ^ 2 - α) * derivWithin b (Icc (-R0) R0) x = (R x - wtObsR lam R α) - lam * x * b x := by linarith only [heq]
            rw [hrew]
            have hb0' := hb0 x hx
            have hp : ρ * ρ ^ (q - 1) = ρ ^ q := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
            have hC0_eq : Cout 0 = wtC0 lam q := rfl
            rw [hC0_eq]
            simp only [Nat.cast_zero, mul_zero, zero_add, zero_sub, Nat.sub_zero]
            calc |(R x - wtObsR lam R α) - lam * x * b x|
                ≤ |R x - wtObsR lam R α| + |lam * x * b x| := abs_sub _ _
              _ ≤ 2 * M * ρ ^ q + lam * |x| * (wtC0 lam q * M * ρ ^ (q - 1)) := by
                  refine add_le_add (by simpa [iteratedDerivWithin_zero] using hF_bd) ?_
                  rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hlam])]
                  exact mul_le_mul_of_nonneg_left hb0' (by positivity)
              _ ≤ 2 * M * ρ ^ q + lam * ρ * (wtC0 lam q * M * ρ ^ (q - 1)) := by
                  have hC0 : 0 ≤ wtC0 lam q := (wtC0_pos lam q).le
                  gcongr
              _ = (2 + lam * wtC0 lam q + (0 * -1 + 0 * lam) * wtC0 lam q) * M * ρ ^ q := by
                  rw [show lam * ρ * (wtC0 lam q * M * ρ ^ (q - 1)) = lam * wtC0 lam q * M * (ρ * ρ ^ (q - 1)) by ring, hp]; ring
          | succ j =>
            set k := j + 1
            have hind := wt_ode_higher_deriv_ind (lam := lam) (α := α) hR0 k (by omega) hF_cd
              (hb_cd.of_le (by exact_mod_cast hn)) hode x hx
            have hrew : (x ^ 2 - α) * iteratedDerivWithin (k + 1) b (Icc (-R0) R0) x =
                iteratedDerivWithin k (fun y => R y - wtObsR lam R α) (Icc (-R0) R0) x -
                (2 * (k : ℝ) + lam) * x * iteratedDerivWithin k b (Icc (-R0) R0) x -
                ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * iteratedDerivWithin (k - 1) b (Icc (-R0) R0) x := by
              linarith only [hind]
            rw [hrew]
            have hcoef1 : 0 ≤ 2 * (k : ℝ) + lam := by positivity
            have hcoef2 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
              nlinarith only [hk1, hlam]
            have hbd_km1 : |iteratedDerivWithin (k - 1) b (Icc (-R0) R0) x| ≤ Cout k * M * ρ ^ (q - 1 - (k - 1)) :=
              (ihn (k - 1) (by omega) (by omega) x hx hρ_pos hsep).trans
                (by gcongr; exact hCout_mono (Nat.sub_le k 1))
            have htri : |iteratedDerivWithin k (fun y => R y - wtObsR lam R α) (Icc (-R0) R0) x -
                (2 * (k : ℝ) + lam) * x * iteratedDerivWithin k b (Icc (-R0) R0) x -
                ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * iteratedDerivWithin (k - 1) b (Icc (-R0) R0) x| ≤
                |iteratedDerivWithin k (fun y => R y - wtObsR lam R α) (Icc (-R0) R0) x| +
                (2 * (k : ℝ) + lam) * |x| * |iteratedDerivWithin k b (Icc (-R0) R0) x| +
                ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * |iteratedDerivWithin (k - 1) b (Icc (-R0) R0) x| := by
              calc _ ≤ |iteratedDerivWithin k (fun y => R y - wtObsR lam R α) (Icc (-R0) R0) x -
                      (2 * (k : ℝ) + lam) * x * iteratedDerivWithin k b (Icc (-R0) R0) x| +
                    |((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * iteratedDerivWithin (k - 1) b (Icc (-R0) R0) x| := abs_sub _ _
                _ ≤ (|iteratedDerivWithin k (fun y => R y - wtObsR lam R α) (Icc (-R0) R0) x| +
                      |(2 * (k : ℝ) + lam) * x * iteratedDerivWithin k b (Icc (-R0) R0) x|) +
                    |((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * iteratedDerivWithin (k - 1) b (Icc (-R0) R0) x| := by
                    gcongr; exact abs_sub _ _
                _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hcoef1, abs_of_nonneg hcoef2]
            have hp1 : ρ * ρ ^ (q - 1 - k) = ρ ^ (q - k) := by
              rw [mul_comm, ← pow_succ, show q - 1 - k + 1 = q - k by omega]
            have hp2 : q - 1 - (k - 1) = q - k := by omega
            have hmid : (2 * (k : ℝ) + lam) * |x| * |iteratedDerivWithin k b (Icc (-R0) R0) x| ≤
                (2 * (k : ℝ) + lam) * ρ * (Cout k * M * ρ ^ (q - 1 - k)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx_le hcoef1) hprev_bd (abs_nonneg _) (mul_nonneg hcoef1 hρ_pos.le)
            calc _ ≤ 2 * M * ρ ^ (q - k) + (2 * (k : ℝ) + lam) * ρ * (Cout k * M * ρ ^ (q - 1 - k)) +
                    ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * (Cout k * M * ρ ^ (q - 1 - (k - 1))) :=
                  htri.trans (add_le_add (add_le_add hF_bd hmid) (mul_le_mul_of_nonneg_left hbd_km1 hcoef2))
              _ = (2 + (2 * (k : ℝ) + lam) * Cout k + ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * lam) * Cout k) * M * ρ ^ (q - k) := by
                  rw [hp2, show (2 * (k : ℝ) + lam) * ρ * (Cout k * M * ρ ^ (q - 1 - k)) =
                    (2 * (k : ℝ) + lam) * Cout k * M * (ρ * ρ ^ (q - 1 - k)) by ring, hp1]; ring
        rw [abs_mul] at hbi_eq
        have hmul : (3 / 4 : ℝ) * ρ ^ 2 * |iteratedDerivWithin (i + 1) b (Icc (-R0) R0) x| ≤
            (2 + (2 * (i : ℝ) + lam) * Cout i + ((i : ℝ) * ((i : ℝ) - 1) + (i : ℝ) * lam) * Cout i) * M * ρ ^ (q - i) :=
          le_trans (mul_le_mul_of_nonneg_right hsep (abs_nonneg _)) hbi_eq
        have hpow : ρ ^ (q - i) = ρ ^ 2 * ρ ^ (q - 1 - (i + 1)) := by
          rw [← pow_add, show 2 + (q - 1 - (i + 1)) = q - i by omega]
        rw [hpow] at hmul
        have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
        have hdiv : |iteratedDerivWithin (i + 1) b (Icc (-R0) R0) x| ≤
            ((4 / 3 : ℝ) * (2 + (2 * (i : ℝ) + lam) * Cout i + ((i : ℝ) * ((i : ℝ) - 1) + (i : ℝ) * lam) * Cout i)) *
              M * ρ ^ (q - 1 - (i + 1)) := by
          nlinarith only [hmul, hρ2]
        exact hdiv.trans (by gcongr; exact le_max_right _ _)
  rcases lt_trichotomy α 0 with hαneg | rfl | hαpos
  · set σ := -α
    have hσ : 0 < σ := neg_pos.mpr hαneg
    have hsol_eq : wtSolR lam R α = wtGreenNeg lam σ R := by
      ext x; unfold wtSolR; rw [if_neg (not_lt.mpr hαneg.le), if_pos hαneg]
    have hobs0 : wtObsR lam R α = 0 := by unfold wtObsR; rw [if_neg (not_lt.mpr hαneg.le)]
    have hcd : ContDiffOn ℝ (m : WithTop ℕ∞) (wtSolR lam R α) (Icc (-R0) R0) := by
      rw [hsol_eq]; exact wtGreenNeg_contDiffOn hσ hR0 m hR
    have hode : ∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x +
        lam * x * wtSolR lam R α x = R x - wtObsR lam R α := by
      intro x hx
      rw [hsol_eq, hobs0, sub_zero]
      have hd := (wtGreenNeg_ode (lam := lam) hσ hR0 hR.continuousOn x hx).derivWithin (hud x hx)
      rw [hd]
      have hpos : 0 < x ^ 2 + σ := by positivity
      have e : x ^ 2 - α = x ^ 2 + σ := by dsimp only [σ]; ring
      rw [e]; field_simp [hpos.ne']; ring
    have hb0 : ∀ x ∈ Icc (-R0) R0, |wtSolR lam R α x| ≤ wtC0 lam q * M * (max |x| (Real.sqrt |α|)) ^ (q - 1) :=
      fun x hx => wtSolR_abs_le hlam hR0 hM h4α0 hq3 hR.continuousOn hR0bd hα hx
    refine ⟨hcd, hode, fun i hi x hx => ?_⟩
    have hρ_pos : 0 < max |x| (Real.sqrt |α|) := lt_of_lt_of_le (Real.sqrt_pos.mpr (abs_pos.mpr hαneg.ne)) (le_max_right _ _)
    have hsep : (3 / 4 : ℝ) * (max |x| (Real.sqrt |α|)) ^ 2 ≤ |x ^ 2 - α| := by
      have hpos : 0 < x ^ 2 - α := by nlinarith only [sq_nonneg x, hαneg]
      rw [abs_of_pos hpos]
      rcases le_total |x| (Real.sqrt |α|) with hle | hle
      · rw [max_eq_right hle, Real.sq_sqrt (abs_nonneg α), abs_of_neg hαneg]
        nlinarith only [sq_nonneg x, hαneg]
      · rw [max_eq_left hle, sq_abs]
        nlinarith only [sq_nonneg x, hαneg]
    exact (houter hcd hode hb0 i hi x hx hρ_pos hsep).trans
      (by gcongr; exact (hCout_mono hi).trans (le_max_right _ _))
  · have hsol_eq : wtSolR lam R 0 = wtGreenZero lam R := by ext x; simp [wtSolR]
    have hobs0 : wtObsR lam R 0 = 0 := by simp [wtObsR]
    obtain ⟨hcd, _, hbd⟩ := hzero hM hR hRbd
    have hode := (wtGreenZero_C1 hlam hR0 hM hq3 (hR.of_le (by exact_mod_cast hm)) hR0bd).2.1
    refine ⟨by rwa [hsol_eq], fun x hx => by rw [hsol_eq, hobs0, sub_zero, sub_zero]; exact hode x hx,
      fun i hi x hx => ?_⟩
    rw [hsol_eq, abs_zero, Real.sqrt_zero, max_eq_left (abs_nonneg x)]
    exact (hbd i hi x hx).trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  · set a := Real.sqrt α
    have ha : 0 < a := Real.sqrt_pos.mpr hαpos
    have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
    have haR : 2 * a ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
    set F := fun s => R s - wtMean lam R α
    have hsol_eq : wtSolR lam R α = wtGreenPos lam a F := by
      ext x; unfold wtSolR; rw [if_pos hαpos]
    have hobs_eq : wtObsR lam R α = wtMean lam R α := by unfold wtObsR; rw [if_pos hαpos]
    have hmean0 : wtMean lam F (a ^ 2) = 0 := by
      rw [ha2]
      dsimp only [F]
      rw [wtMean_sub hlam (hR.continuousOn.mono (Icc_subset_Icc (by linarith only [haR, ha]) (by linarith only [haR, ha]))) continuousOn_const,
        wtMean_const hlam, sub_self]
    have hF_cd : ContDiffOn ℝ (m : WithTop ℕ∞) F (Icc (-R0) R0) := hR.sub contDiffOn_const
    have hcd : ContDiffOn ℝ (m : WithTop ℕ∞) (wtSolR lam R α) (Icc (-R0) R0) := by
      rw [hsol_eq]; exact wtGreenPos_contDiffOn hlam ha haR hm hF_cd hmean0
    have hode : ∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x +
        lam * x * wtSolR lam R α x = R x - wtObsR lam R α := by
      intro x hx
      have h1 := (wtGreenPos_ode hlam ha haR (hF_cd.of_le (by exact_mod_cast hm)) hmean0).2 x hx
      rw [hsol_eq, hobs_eq]
      simpa only [F, ha2] using h1
    have hb0 : ∀ x ∈ Icc (-R0) R0, |wtSolR lam R α x| ≤ wtC0 lam q * M * (max |x| (Real.sqrt |α|)) ^ (q - 1) :=
      fun x hx => wtSolR_abs_le hlam hR0 hM h4α0 hq3 hR.continuousOn hR0bd hα hx
    refine ⟨hcd, hode, fun i hi x hx => ?_⟩
    have ha_abs : Real.sqrt |α| = a := by rw [abs_of_pos hαpos]
    rcases le_or_gt (2 * a) |x| with hout | hin
    · have hρ_pos : 0 < max |x| (Real.sqrt |α|) := lt_of_lt_of_le (by rw [ha_abs]; exact ha) (le_max_right _ _)
      have hsep : (3 / 4 : ℝ) * (max |x| (Real.sqrt |α|)) ^ 2 ≤ |x ^ 2 - α| := by
        rw [ha_abs, max_eq_left (by linarith only [ha, hout]), sq_abs]
        have h1 : 4 * α ≤ x ^ 2 := by rw [← ha2, ← sq_abs x]; nlinarith only [hout, ha]
        rw [abs_of_nonneg (by linarith only [h1, hαpos])]
        linarith only [h1]
      exact (houter hcd hode hb0 i hi x hx hρ_pos hsep).trans
        (by gcongr; exact (hCout_mono hi).trans (le_max_right _ _))
    · rw [ha_abs]
      have hρ_ge : a ≤ max |x| a := le_max_right _ _
      have hMG_nn : 0 ≤ (2 ^ q + 1) * M * a ^ q := by positivity
      have hinner_pos : ∀ {F' : ℝ → ℝ}, ContDiffOn ℝ (m : WithTop ℕ∞) F' (Icc 0 (2 * a)) →
          (∀ s ∈ Icc 0 (2 * a), |F' s| ≤ (2 ^ q + 1) * M * a ^ q) →
          (∀ j, 1 ≤ j → j ≤ m → ∀ s ∈ Icc 0 (2 * a), |iteratedDerivWithin j F' (Icc 0 (2 * a)) s| ≤ M * (2 * a) ^ (q - j)) →
          ∀ y ∈ Icc 0 (2 * a), |iteratedDerivWithin i (wtGreenR lam a F') (Icc 0 (2 * a)) y| ≤
            Cin * (2 ^ q + 1) * M * a ^ (q - 1 - i) := by
        intro F' hF'cd hF'0 hF'd y hy
        set G : ℝ → ℝ := fun t => F' (a * t)
        have h02 : (0 : ℝ) < 2 := by norm_num
        have h02a : (0 : ℝ) < 2 * a := by linarith only [ha]
        have hmaps : MapsTo (fun t => a * t) (Icc 0 2) (Icc 0 (2 * a)) := fun t ht =>
          ⟨mul_nonneg ha.le ht.1, by nlinarith only [ht.2, ha]⟩
        have hG_cd : ContDiffOn ℝ (m : WithTop ℕ∞) G (Icc 0 2) :=
          hF'cd.comp (contDiffOn_const.mul contDiffOn_id) hmaps
        have hG_bd : ∀ j ≤ m, ∀ t ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin j G (Icc 0 2) t| ≤ (2 ^ q + 1) * M * a ^ q := by
          intro j hj t ht
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simpa [iteratedDerivWithin_zero, G] using hF'0 (a * t) (hmaps ht)
          · have heq := iteratedDerivWithin_comp_mul_left ha h02 j F' (by
              simpa only [mul_zero, mul_comm a 2] using hF'cd.of_le (by exact_mod_cast hj)) ht
            dsimp only [G]; rw [heq, abs_mul, abs_pow, abs_of_pos ha]
            have h1 := hF'd j hjpos hj (a * t) (hmaps ht)
            have h2 : a ^ j * (M * (2 * a) ^ (q - j)) = 2 ^ (q - j) * M * a ^ q := by
              rw [mul_pow]; ring_nf; rw [mul_assoc, ← pow_add, show j + (q - j) = q by omega]; ring
            have h2le : (2 : ℝ) ^ (q - j) ≤ 2 ^ q + 1 :=
              (pow_le_pow_right₀ (by norm_num) (Nat.sub_le q j)).trans (by linarith)
            calc a ^ j * |iteratedDerivWithin j F' (Icc (a * 0) (a * 2)) (a * t)|
                ≤ a ^ j * (M * (2 * a) ^ (q - j)) := by
                  rw [mul_zero, mul_comm a 2]
                  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg ha.le j)
              _ = 2 ^ (q - j) * M * a ^ q := h2
              _ ≤ (2 ^ q + 1) * M * a ^ q := by gcongr
        have hres : EqOn (wtGreenR lam a F') (fun z => a⁻¹ * wtGreenR lam 1 G (a⁻¹ * z)) (Icc 0 (2 * a)) :=
          fun z hz => wtGreenR_rescale ha F' (by linarith only [hz.1, ha])
        rw [iteratedDerivWithin_congr hres hy, iteratedDerivWithin_const_mul_field]
        have hwt_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (wtGreenR lam 1 G) (Icc (a⁻¹ * 0) (a⁻¹ * (2 * a))) := by
          have heqI : Icc (a⁻¹ * 0) (a⁻¹ * (2 * a)) = Icc 0 2 := by
            rw [mul_zero, show a⁻¹ * (2 * a) = 2 by field_simp [ha.ne']]
          rw [heqI]
          exact wtGreenR_contDiffOn hlam one_pos (by norm_num) h02 (by norm_num) (by norm_num)
            (hG_cd.of_le (by exact_mod_cast hi))
        rw [iteratedDerivWithin_comp_mul_left (inv_pos.mpr ha) h02a i (wtGreenR lam 1 G) hwt_cd hy,
          abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr ha)]
        have hy_in : a⁻¹ * y ∈ Icc (0 : ℝ) 2 := ⟨mul_nonneg (inv_pos.mpr ha).le hy.1, by
          rw [inv_mul_le_iff₀ ha]; linarith only [hy.2]⟩
        have heqI : Icc (a⁻¹ * 0) (a⁻¹ * (2 * a)) = Icc 0 2 := by
          rw [mul_zero, show a⁻¹ * (2 * a) = 2 by field_simp [ha.ne']]
        rw [heqI]
        have hu := hunit hMG_nn hG_cd hG_bd i hi (a⁻¹ * y) hy_in
        have hpow : a⁻¹ * (a⁻¹) ^ i * a ^ q = a ^ (q - 1 - i) := by
          rw [← pow_succ', inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero (i + 1) ha.ne'),
            ← pow_add, show q - 1 - i + (i + 1) = q by omega]
        calc a⁻¹ * ((a⁻¹) ^ i * |iteratedDerivWithin i (wtGreenR lam 1 G) (Icc 0 2) (a⁻¹ * y)|)
            ≤ a⁻¹ * ((a⁻¹) ^ i * (Cin * ((2 ^ q + 1) * M * a ^ q))) := by gcongr
          _ = Cin * (2 ^ q + 1) * M * (a⁻¹ * (a⁻¹) ^ i * a ^ q) := by ring
          _ = Cin * (2 ^ q + 1) * M * a ^ (q - 1 - i) := by rw [hpow]
      have hF0_bd : ∀ s ∈ Icc (-2 * a) (2 * a), |F s| ≤ (2 ^ q + 1) * M * a ^ q := by
        intro s hs
        have hsI : s ∈ Icc (-R0) R0 := ⟨by linarith only [hs.1, haR], by linarith only [hs.2, haR]⟩
        have h1 := hR0bd s hsI
        have h2 : |wtMean lam R α| ≤ M * a ^ q := by simpa only [hobs_eq, ha_abs] using hobs_bd
        have h3 : |s| ^ q ≤ (2 * a) ^ q := pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr ⟨by linarith only [hs.1], hs.2⟩) q
        calc |F s| ≤ |R s| + |wtMean lam R α| := abs_sub _ _
          _ ≤ M * (2 * a) ^ q + M * a ^ q := add_le_add (h1.trans (by gcongr)) h2
          _ = (2 ^ q + 1) * M * a ^ q := by rw [mul_pow]; ring
      have hFd_bd : ∀ j, 1 ≤ j → j ≤ m → ∀ s ∈ Icc (-2 * a) (2 * a),
          |iteratedDerivWithin j F (Icc (-R0) R0) s| ≤ M * (2 * a) ^ (q - j) := by
        intro j hj1 hjm s hs
        have hsI : s ∈ Icc (-R0) R0 := ⟨by linarith only [hs.1, haR], by linarith only [hs.2, haR]⟩
        rw [iteratedDerivWithin_sub_const_Icc hR0_lt hj1 (hR.of_le (by exact_mod_cast hjm)) s hsI]
        exact (hRbd j hjm s hsI).trans (by gcongr; exact abs_le.mpr ⟨by linarith only [hs.1], hs.2⟩)
      rcases le_total 0 x with hx0 | hx0
      · have hxI : x ∈ Icc 0 (2 * a) := ⟨hx0, by linarith only [(abs_le.mp hin.le).2]⟩
        have hsub : Icc 0 (2 * a) ⊆ Icc (-R0) R0 := Icc_subset_Icc (by linarith only [hR0]) haR
        have heq_sub := iteratedDerivWithin_Icc_subset (by linarith only [ha]) hR0_lt hsub
          (hcd.of_le (by exact_mod_cast hi)) hxI
        rw [← heq_sub]
        have heqR : EqOn (wtSolR lam R α) (wtGreenR lam a F) (Icc 0 (2 * a)) := by
          intro y hy; rw [hsol_eq]; unfold wtGreenPos; rw [if_pos hy.1]
        rw [iteratedDerivWithin_congr heqR hxI]
        have hbd := hinner_pos (hF_cd.mono hsub)
          (fun s hs => hF0_bd s ⟨by linarith only [hs.1, ha], hs.2⟩)
          (fun j hj1 hjm s hs => by
            rw [iteratedDerivWithin_Icc_subset (by linarith only [ha]) hR0_lt hsub
              (hF_cd.of_le (by exact_mod_cast hjm)) hs]
            exact hFd_bd j hj1 hjm s ⟨by linarith only [hs.1, ha], hs.2⟩) x hxI
        exact hbd.trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _))
      · have hnxI : -x ∈ Icc 0 (2 * a) := ⟨by linarith only [hx0], by linarith only [(abs_le.mp hin.le).1]⟩
        have hsub : Icc (-2 * a) 0 ⊆ Icc (-R0) R0 := Icc_subset_Icc (by linarith only [haR]) hR0.le
        have hxI : x ∈ Icc (-2 * a) 0 := ⟨by linarith only [(abs_le.mp hin.le).1], hx0⟩
        have heq_sub := iteratedDerivWithin_Icc_subset (by linarith only [ha]) hR0_lt hsub
          (hcd.of_le (by exact_mod_cast hi)) hxI
        rw [← heq_sub]
        have heqL : EqOn (wtSolR lam R α) (fun y => -wtGreenR lam a (fun s => F (-s)) (-y)) (Icc (-2 * a) 0) := by
          intro y hy; rw [hsol_eq]; unfold wtGreenPos
          rcases hy.2.eq_or_lt with rfl | hylt
          · rw [if_pos le_rfl]
            exact wtGreenR_eq_wtGreenL hlam ha (by linarith only [ha]) ha
              (hF_cd.continuousOn.mono (Icc_subset_Icc (by linarith only [haR, ha]) (by linarith only [haR, ha]))) hmean0
          · rw [if_neg (not_le.mpr hylt)]; rfl
        rw [iteratedDerivWithin_congr heqL hxI, iteratedDerivWithin_fun_neg, abs_neg]
        set Fneg : ℝ → ℝ := fun s => F (-s)
        have hFneg_cd : ContDiffOn ℝ (m : WithTop ℕ∞) Fneg (Icc 0 (2 * a)) :=
          hF_cd.comp contDiff_neg.contDiffOn (fun s hs => ⟨by linarith only [hs.2, haR], by linarith only [hs.1, hR0]⟩)
        have hwt_cd : ContDiffOn ℝ (i : WithTop ℕ∞) (wtGreenR lam a Fneg) (Icc 0 (2 * a)) :=
          wtGreenR_contDiffOn hlam ha (by linarith only [ha]) (by linarith only [ha]) (by linarith only [ha])
            (by linarith only [ha]) (hFneg_cd.of_le (by exact_mod_cast hi))
        have haff := iteratedDerivWithin_comp_affine (d := 0) (c := -1) (a := -2 * a) (b := 0) (A := 0) (B := 2 * a)
          (by linarith only [ha]) (by linarith only [ha])
          (fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩) i (wtGreenR lam a Fneg) hwt_cd x hxI
        simp only [zero_add, neg_one_mul] at haff
        rw [haff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hbd := hinner_pos hFneg_cd
          (fun s hs => hF0_bd (-s) ⟨by linarith only [hs.2], by linarith only [hs.1, ha]⟩)
          (fun j hj1 hjm s hs => by
            have haffF := iteratedDerivWithin_comp_affine (d := 0) (c := -1) (a := 0) (b := 2 * a) (A := -R0) (B := R0)
              (by linarith only [ha]) hR0_lt
              (fun y hy => ⟨by linarith only [hy.2, haR], by linarith only [hy.1, hR0]⟩) j F
              (hF_cd.of_le (by exact_mod_cast hjm)) s hs
            simp only [zero_add, neg_one_mul] at haffF
            dsimp only [Fneg]; rw [haffF, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hFd_bd j hj1 hjm (-s) ⟨by linarith only [hs.2], by linarith only [hs.1, ha]⟩) (-x) hnxI
        exact hbd.trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _))

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.wtSolR_Cm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtSolR_Cm

end FormalResearch.JacobiEigenvectors.Charts
