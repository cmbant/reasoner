module

public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTDeriv

/-!
# Paper J, WP4: Weighted Transport — `α = 0` Regularity & Unified `C^m` Bounds

Builds on `PCCoordWTDeriv.lean` to establish:
1. `wtGreenZero_C1` (`q ≥ 3`) and `wtGreenZero_C3` (`q ≥ 5`): `C^1` / `C^3` regularity of
   `wtGreenZero lam R` across `x = 0`, ODE on all of `Icc (-R0) R0`, and `|b^{(i)}(x)| ≤ C_i M |x|^{q - 1 - i}`.
2. `wtSolR_C1` (`q ≥ 3`) and `wtSolR_C3` (`q ≥ 5`): unified `C^1` / `C^3` regularity, ODE on
   `Icc (-R0) R0`, and uniform derivative bounds
   `|iteratedDerivWithin i (wtSolR lam R α) (Icc (-R0) R0) x| ≤ wtCd lam q i * M * (max |x| √|α|)^{q - 1 - i}`
   for all `α ∈ [-α0, α0]` and `x ∈ [-R0, R0]`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. Helpers at `x = 0` -/

/-- If `f 0 = 0` and `|f x| ≤ C * |x|^2` on `Icc (-R0) R0`, then `HasDerivWithinAt f 0 (Icc (-R0) R0) 0`. -/
lemma hasDerivWithinAt_zero_of_sq_bound {R0 C : ℝ} (_hR0 : 0 < R0) (_hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hbd : ∀ x ∈ Icc (-R0) R0, |f x| ≤ C * |x| ^ 2) :
    HasDerivWithinAt f 0 (Icc (-R0) R0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h0 : Tendsto (fun x : ℝ => C * |x|) (𝓝[Icc (-R0) R0 \ {0}] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => C * |x|) 0 := by fun_prop
    simpa only [abs_zero, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' (a := fun x => C * |x|) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx.2
  rw [slope_def_field, hf0, sub_zero, sub_zero, Real.norm_eq_abs, abs_div]
  have h1 := hbd x hx.1
  rw [div_le_iff₀ (abs_pos.mpr hx0)]
  nlinarith only [h1, abs_nonneg x]

/-- If `f` is continuous on `Icc (-R0) R0` away from `0` and `|f x| ≤ C * |x|` on `Icc (-R0) R0`
with `f 0 = 0`, then `f` is continuous on all of `Icc (-R0) R0`. -/
lemma continuousOn_of_ne_zero_and_linear_bound {R0 C : ℝ} (_hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hcont_ne : ∀ x ∈ Icc (-R0) R0, x ≠ 0 → ContinuousWithinAt f (Icc (-R0) R0) x)
    (hbd : ∀ x ∈ Icc (-R0) R0, |f x| ≤ C * |x|) :
    ContinuousOn f (Icc (-R0) R0) := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ContinuousWithinAt, hf0]
    have h0 : Tendsto (fun y : ℝ => C * |y|) (𝓝[Icc (-R0) R0] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ => C * |y|) 0 := by fun_prop
      simpa only [abs_zero, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (a := fun y => C * |y|)
      (by filter_upwards [self_mem_nhdsWithin] with y hy using by rw [Real.norm_eq_abs]; exact hbd y hy) h0
  · exact hcont_ne x hx hx0

/-! ### 2. `C^1` and `C^3` regularity and derivative bounds for `wtGreenZero` -/

/-- `C^1` regularity, ODE, and derivative bound for `wtGreenZero lam R` when `q ≥ 3`. -/
lemma wtGreenZero_C1 {lam R0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M)
    {q : ℕ} (hq : 3 ≤ q) {R : ℝ → ℝ}
    (hR : ContDiffOn ℝ 1 R (Icc (-R0) R0))
    (hRbd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q) :
    ContDiffOn ℝ 1 (wtGreenZero lam R) (Icc (-R0) R0) ∧
    (∀ x ∈ Icc (-R0) R0, x ^ 2 * derivWithin (wtGreenZero lam R) (Icc (-R0) R0) x +
      lam * x * wtGreenZero lam R x = R x) ∧
    (derivWithin (wtGreenZero lam R) (Icc (-R0) R0) 0 = 0) ∧
    (∀ x ∈ Icc (-R0) R0, |derivWithin (wtGreenZero lam R) (Icc (-R0) R0) x| ≤
      (1 + lam) * M * |x| ^ (q - 2)) := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  set b := wtGreenZero lam R
  have hb0 : b 0 = 0 := by simp [b, wtGreenZero]
  have hb_bd : ∀ x ∈ Icc (-R0) R0, |b x| ≤ M * |x| ^ (q - 1) :=
    fun x hx => wtGreenZero_abs_le hlam hR0 hM hq hRbd hx
  have hR3 : ∀ s ∈ Icc (-R0) R0, |R s| ≤ (M * R0 ^ (q - 3)) * |s| ^ 3 := by
    intro s hs
    have hs_le : |s| ≤ R0 := abs_le.mpr hs
    have hpow : |s| ^ q = |s| ^ (q - 3) * |s| ^ 3 := by rw [← pow_add, Nat.sub_add_cancel hq]
    calc |R s| ≤ M * |s| ^ q := hRbd s hs
      _ = M * (|s| ^ (q - 3) * |s| ^ 3) := by rw [hpow]
      _ ≤ M * (R0 ^ (q - 3) * |s| ^ 3) := by gcongr
      _ = (M * R0 ^ (q - 3)) * |s| ^ 3 := by ring
  have hd_all : ∀ x ∈ Icc (-R0) R0, HasDerivWithinAt b
      (if x = 0 then 0 else (R x - lam * x * b x) / x ^ 2) (Icc (-R0) R0) x := by
    intro x hx
    split_ifs with hx0
    · subst hx0
      refine hasDerivWithinAt_zero_of_sq_bound hR0 (by positivity : 0 ≤ M * R0 ^ (q - 3)) hb0 fun s hs => ?_
      have hs_le : |s| ≤ R0 := abs_le.mpr hs
      have hpow : |s| ^ (q - 1) = |s| ^ (q - 3) * |s| ^ 2 := by rw [← pow_add, show q - 3 + 2 = q - 1 by omega]
      calc |b s| ≤ M * |s| ^ (q - 1) := hb_bd s hs
        _ = M * (|s| ^ (q - 3) * |s| ^ 2) := by rw [hpow]
        _ ≤ M * (R0 ^ (q - 3) * |s| ^ 2) := by gcongr
        _ = (M * R0 ^ (q - 3)) * |s| ^ 2 := by ring
    · exact wtGreenZero_ode_ne hlam hR0 hR.continuousOn hR3 hx hx0
  have hd_eq : ∀ x ∈ Icc (-R0) R0, derivWithin b (Icc (-R0) R0) x =
      if x = 0 then 0 else (R x - lam * x * b x) / x ^ 2 :=
    fun x hx => (hd_all x hx).derivWithin (hud x hx)
  have hd0 : derivWithin b (Icc (-R0) R0) 0 = 0 := by
    rw [hd_eq 0 ⟨by linarith only [hR0], hR0.le⟩]; simp
  have hode : ∀ x ∈ Icc (-R0) R0, x ^ 2 * derivWithin b (Icc (-R0) R0) x + lam * x * b x = R x := by
    intro x hx
    rw [hd_eq x hx]
    split_ifs with hx0
    · subst hx0
      have hR0' : R 0 = 0 := abs_nonpos_iff.mp (by simpa [zero_pow (by omega : q ≠ 0)] using hRbd 0 hx)
      simp [hR0']
    · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      field_simp [hx2]; ring
  have hd_bd : ∀ x ∈ Icc (-R0) R0, |derivWithin b (Icc (-R0) R0) x| ≤ (1 + lam) * M * |x| ^ (q - 2) := by
    intro x hx
    rw [hd_eq x hx]
    split_ifs with hx0
    · rw [abs_zero]; positivity
    · have hxa : 0 < |x| := abs_pos.mpr hx0
      have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hx0), hx2, div_le_iff₀ (sq_pos_of_pos hxa)]
      have h1 := hRbd x hx
      have h2 := hb_bd x hx
      have hpow1 : |x| * |x| ^ (q - 1) = |x| ^ q := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpow2 : |x| ^ (q - 2) * |x| ^ 2 = |x| ^ q := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc |R x - lam * x * b x| ≤ |R x| + |lam * x * b x| := abs_sub _ _
        _ = |R x| + lam * |x| * |b x| := by rw [abs_mul, abs_mul, abs_of_pos (show 0 < lam by linarith only [hlam])]
        _ ≤ M * |x| ^ q + lam * |x| * (M * |x| ^ (q - 1)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (1 + lam) * M * |x| ^ q := by rw [show lam * |x| * (M * |x| ^ (q - 1)) = lam * M * (|x| * |x| ^ (q - 1)) by ring, hpow1]; ring
        _ = (1 + lam) * M * |x| ^ (q - 2) * |x| ^ 2 := by rw [← hpow2]; ring
  have hb_cont : ContinuousOn b (Icc (-R0) R0) :=
    fun x hx => (hd_all x hx).continuousWithinAt
  have hd_cont : ContinuousOn (derivWithin b (Icc (-R0) R0)) (Icc (-R0) R0) := by
    refine continuousOn_of_ne_zero_and_linear_bound (C := (1 + lam) * M * R0 ^ (q - 3)) (by positivity) hd0 ?_ ?_
    · intro x hx hx0
      have h_ev : derivWithin b (Icc (-R0) R0) =ᶠ[𝓝[Icc (-R0) R0] x] fun y => (R y - lam * y * b y) / y ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0), self_mem_nhdsWithin] with y hy hyI
        rw [hd_eq y hyI]; simp [hy]
      have hc : ContinuousWithinAt (fun y => (R y - lam * y * b y) / y ^ 2) (Icc (-R0) R0) x :=
        ((hR.continuousOn x hx).sub ((continuousWithinAt_const.mul continuousWithinAt_id).mul (hb_cont x hx))).div
          (continuousWithinAt_id.pow 2) (pow_ne_zero 2 hx0)
      exact hc.congr_of_eventuallyEq h_ev (by rw [hd_eq x hx]; simp [hx0])
    · intro x hx
      have hs_le : |x| ≤ R0 := abs_le.mpr hx
      have hpow : |x| ^ (q - 2) = |x| ^ (q - 3) * |x| := by rw [← pow_succ, show q - 3 + 1 = q - 2 by omega]
      calc |derivWithin b (Icc (-R0) R0) x| ≤ (1 + lam) * M * |x| ^ (q - 2) := hd_bd x hx
        _ = (1 + lam) * M * (|x| ^ (q - 3) * |x|) := by rw [hpow]
        _ ≤ (1 + lam) * M * (R0 ^ (q - 3) * |x|) := by gcongr
        _ = (1 + lam) * M * R0 ^ (q - 3) * |x| := by ring
  have hC1 : ContDiffOn ℝ 1 b (Icc (-R0) R0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨fun x hx => (hd_all x hx).differentiableWithinAt, by simp, contDiffOn_zero.mpr hd_cont⟩
  exact ⟨hC1, hode, hd0, hd_bd⟩

/-- `C^3` regularity and derivative bounds for `wtGreenZero lam R` when `q ≥ 5`. -/
lemma wtGreenZero_C3 {lam R0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M)
    {q : ℕ} (hq : 5 ≤ q) {R : ℝ → ℝ}
    (hR : ContDiffOn ℝ 3 R (Icc (-R0) R0))
    (hRbd : ∀ j ≤ 3, ∀ s ∈ Icc (-R0) R0, |iteratedDerivWithin j R (Icc (-R0) R0) s| ≤ M * |s| ^ (q - j)) :
    ContDiffOn ℝ 3 (wtGreenZero lam R) (Icc (-R0) R0) ∧
    (∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 2 (wtGreenZero lam R) (Icc (-R0) R0) x| ≤
      (1 + (lam + 2) * (1 + lam) + lam) * M * |x| ^ (q - 3)) ∧
    (∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 3 (wtGreenZero lam R) (Icc (-R0) R0) x| ≤
      (1 + (lam + 4) * (1 + (lam + 2) * (1 + lam) + lam) + 2 * (lam + 1) * (1 + lam)) * M * |x| ^ (q - 4)) := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  have hid2 : ∀ f : ℝ → ℝ, iteratedDerivWithin 2 f (Icc (-R0) R0) =
      derivWithin (derivWithin f (Icc (-R0) R0)) (Icc (-R0) R0) := fun f => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  set b := wtGreenZero lam R
  have hR0bd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q := fun s hs => by
    simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hRbd 0 (by omega) s hs
  have hR1bd : ∀ s ∈ Icc (-R0) R0, |derivWithin R (Icc (-R0) R0) s| ≤ M * |s| ^ (q - 1) := fun s hs => by
    simpa only [iteratedDerivWithin_one] using hRbd 1 (by omega) s hs
  have hR2bd : ∀ s ∈ Icc (-R0) R0, |iteratedDerivWithin 2 R (Icc (-R0) R0) s| ≤ M * |s| ^ (q - 2) := fun s hs =>
    hRbd 2 (by omega) s hs
  obtain ⟨hbC1, hode, hb1_zero, hb1_bd⟩ := wtGreenZero_C1 hlam hR0 hM (by omega) (hR.of_le (by norm_num)) hR0bd
  have hb_bd : ∀ x ∈ Icc (-R0) R0, |b x| ≤ M * |x| ^ (q - 1) :=
    fun x hx => wtGreenZero_abs_le hlam hR0 hM (by omega) hR0bd hx
  have hR1_cd : ContDiffOn ℝ 2 (derivWithin R (Icc (-R0) R0)) (Icc (-R0) R0) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hR
    exact hR.2.2
  have hR2_cd : ContDiffOn ℝ 1 (iteratedDerivWithin 2 R (Icc (-R0) R0)) (Icc (-R0) R0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hR1_cd
    rw [hid2]; exact hR1_cd.2.2
  -- Step 1: Differentiate `b'` to get `b''` and `C^2` regularity!
  set b1 := derivWithin b (Icc (-R0) R0)
  have hb1_cont : ContinuousOn b1 (Icc (-R0) R0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hbC1
    exact contDiffOn_zero.mp hbC1.2.2
  have hb1_eq_ne : ∀ x ∈ Icc (-R0) R0, x ≠ 0 → b1 x = (R x - lam * x * b x) / x ^ 2 := by
    intro x hx hx0
    have h1 := hode x hx
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    field_simp [hx2]; linarith only [h1]
  have hd2_all : ∀ x ∈ Icc (-R0) R0, HasDerivWithinAt b1
      (if x = 0 then 0 else (derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x - lam * b x) / x ^ 2)
      (Icc (-R0) R0) x := by
    intro x hx
    split_ifs with hx0
    · subst hx0
      refine hasDerivWithinAt_zero_of_sq_bound hR0 (by positivity : 0 ≤ (1 + lam) * M * R0 ^ (q - 4)) hb1_zero fun s hs => ?_
      have hs_le : |s| ≤ R0 := abs_le.mpr hs
      have hpow : |s| ^ (q - 2) = |s| ^ (q - 4) * |s| ^ 2 := by rw [← pow_add, show q - 4 + 2 = q - 2 by omega]
      calc |b1 s| ≤ (1 + lam) * M * |s| ^ (q - 2) := hb1_bd s hs
        _ = (1 + lam) * M * (|s| ^ (q - 4) * |s| ^ 2) := by rw [hpow]
        _ ≤ (1 + lam) * M * (R0 ^ (q - 4) * |s| ^ 2) := by gcongr
        _ = (1 + lam) * M * R0 ^ (q - 4) * |s| ^ 2 := by ring
    · have h_ev : b1 =ᶠ[𝓝[Icc (-R0) R0] x] fun y => (R y - lam * y * b y) / y ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0), self_mem_nhdsWithin] with y hy hyI
        exact hb1_eq_ne y hyI hy
      have dR : HasDerivWithinAt R (derivWithin R (Icc (-R0) R0) x) (Icc (-R0) R0) x :=
        ((hR.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have db : HasDerivWithinAt b (b1 x) (Icc (-R0) R0) x :=
        (hbC1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have dnum : HasDerivWithinAt (fun y => R y - lam * y * b y)
          (derivWithin R (Icc (-R0) R0) x - (lam * b x + lam * x * b1 x)) (Icc (-R0) R0) x := by
        have dlx : HasDerivWithinAt (fun y : ℝ => lam * y) lam (Icc (-R0) R0) x :=
          ((hasDerivAt_id x).const_mul lam).congr_deriv (by ring) |>.hasDerivWithinAt
        exact dR.sub (dlx.mul db)
      have dden : HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * x) (Icc (-R0) R0) x :=
        ((hasDerivAt_pow 2 x).congr_deriv (by ring)).hasDerivWithinAt
      have hq' := (dnum.div dden (pow_ne_zero 2 hx0)).congr_of_eventuallyEq h_ev (hb1_eq_ne x hx hx0)
      refine hq'.congr_deriv ?_
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      have h1 := hode x hx
      field_simp [hx2]
      nlinarith only [h1]
  set C2 := 1 + (lam + 2) * (1 + lam) + lam
  have hb2_eq : ∀ x ∈ Icc (-R0) R0, iteratedDerivWithin 2 b (Icc (-R0) R0) x =
      if x = 0 then 0 else (derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x - lam * b x) / x ^ 2 := by
    intro x hx; rw [hid2]; exact (hd2_all x hx).derivWithin (hud x hx)
  have hb2_zero : iteratedDerivWithin 2 b (Icc (-R0) R0) 0 = 0 := by
    rw [hb2_eq 0 ⟨by linarith only [hR0], hR0.le⟩]; simp
  have hb2_bd : ∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 2 b (Icc (-R0) R0) x| ≤ C2 * M * |x| ^ (q - 3) := by
    intro x hx
    rw [hb2_eq x hx]
    split_ifs with hx0
    · rw [abs_zero]; positivity
    · have hxa : 0 < |x| := abs_pos.mpr hx0
      rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hx0), (sq_abs x).symm, div_le_iff₀ (sq_pos_of_pos hxa)]
      have h1 := hR1bd x hx
      have h2 := hb1_bd x hx
      have h3 := hb_bd x hx
      have hp1 : |x| * |x| ^ (q - 2) = |x| ^ (q - 1) := by rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
      have hp2 : |x| ^ (q - 3) * |x| ^ 2 = |x| ^ (q - 1) := by rw [← pow_add, show q - 3 + 2 = q - 1 by omega]
      have htri : |derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x - lam * b x| ≤
          |derivWithin R (Icc (-R0) R0) x| + (lam + 2) * |x| * |b1 x| + lam * |b x| := by
        calc |derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x - lam * b x|
            ≤ |derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x| + |lam * b x| := abs_sub _ _
          _ ≤ |derivWithin R (Icc (-R0) R0) x| + |(lam + 2) * x * b1 x| + |lam * b x| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = |derivWithin R (Icc (-R0) R0) x| + (lam + 2) * |x| * |b1 x| + lam * |b x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < lam + 2 by linarith only [hlam]),
                abs_of_pos (show 0 < lam by linarith only [hlam])]
      calc |derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x - lam * b x|
          ≤ M * |x| ^ (q - 1) + (lam + 2) * |x| * ((1 + lam) * M * |x| ^ (q - 2)) + lam * (M * |x| ^ (q - 1)) := by
            have ha := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (lam + 2) * |x|)
            have hb := mul_le_mul_of_nonneg_left h3 (by linarith only [hlam] : 0 ≤ lam)
            linarith only [htri, h1, ha, hb]
        _ = C2 * M * |x| ^ (q - 1) := by
            rw [show (lam + 2) * |x| * ((1 + lam) * M * |x| ^ (q - 2)) =
              (lam + 2) * (1 + lam) * M * (|x| * |x| ^ (q - 2)) by ring, hp1]
            dsimp only [C2]; ring
        _ = C2 * M * |x| ^ (q - 3) * |x| ^ 2 := by rw [← hp2]; ring
  have hb2_cont : ContinuousOn (iteratedDerivWithin 2 b (Icc (-R0) R0)) (Icc (-R0) R0) := by
    refine continuousOn_of_ne_zero_and_linear_bound (C := C2 * M * R0 ^ (q - 4)) (by positivity) hb2_zero ?_ ?_
    · intro x hx hx0
      have h_ev : iteratedDerivWithin 2 b (Icc (-R0) R0) =ᶠ[𝓝[Icc (-R0) R0] x]
          fun y => (derivWithin R (Icc (-R0) R0) y - (lam + 2) * y * b1 y - lam * b y) / y ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0), self_mem_nhdsWithin] with y hy hyI
        rw [hb2_eq y hyI]; simp [hy]
      have hc : ContinuousWithinAt (fun y => (derivWithin R (Icc (-R0) R0) y - (lam + 2) * y * b1 y - lam * b y) / y ^ 2)
          (Icc (-R0) R0) x :=
        (((hR1_cd.continuousOn x hx).sub ((continuousWithinAt_const.mul continuousWithinAt_id).mul (hb1_cont x hx))).sub
          (continuousWithinAt_const.mul (hbC1.continuousOn x hx))).div (continuousWithinAt_id.pow 2) (pow_ne_zero 2 hx0)
      exact hc.congr_of_eventuallyEq h_ev (by rw [hb2_eq x hx]; simp [hx0])
    · intro x hx
      have hs_le : |x| ≤ R0 := abs_le.mpr hx
      have hpow : |x| ^ (q - 3) = |x| ^ (q - 4) * |x| := by rw [← pow_succ, show q - 4 + 1 = q - 3 by omega]
      calc |iteratedDerivWithin 2 b (Icc (-R0) R0) x| ≤ C2 * M * |x| ^ (q - 3) := hb2_bd x hx
        _ = C2 * M * (|x| ^ (q - 4) * |x|) := by rw [hpow]
        _ ≤ C2 * M * (R0 ^ (q - 4) * |x|) := by gcongr
        _ = C2 * M * R0 ^ (q - 4) * |x| := by ring
  -- Step 2: Differentiate `b''` to get `b'''` and `C^3` regularity!
  set b2 := iteratedDerivWithin 2 b (Icc (-R0) R0)
  have hd3_all : ∀ x ∈ Icc (-R0) R0, HasDerivWithinAt b2
      (if x = 0 then 0 else (iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * b2 x - 2 * (lam + 1) * b1 x) / x ^ 2)
      (Icc (-R0) R0) x := by
    intro x hx
    split_ifs with hx0
    · subst hx0
      refine hasDerivWithinAt_zero_of_sq_bound hR0 (by positivity : 0 ≤ C2 * M * R0 ^ (q - 5)) hb2_zero fun s hs => ?_
      have hs_le : |s| ≤ R0 := abs_le.mpr hs
      have hpow : |s| ^ (q - 3) = |s| ^ (q - 5) * |s| ^ 2 := by rw [← pow_add, show q - 5 + 2 = q - 3 by omega]
      calc |b2 s| ≤ C2 * M * |s| ^ (q - 3) := hb2_bd s hs
        _ = C2 * M * (|s| ^ (q - 5) * |s| ^ 2) := by rw [hpow]
        _ ≤ C2 * M * (R0 ^ (q - 5) * |s| ^ 2) := by gcongr
        _ = C2 * M * R0 ^ (q - 5) * |s| ^ 2 := by ring
    · have h_ev : b2 =ᶠ[𝓝[Icc (-R0) R0] x]
          fun y => (derivWithin R (Icc (-R0) R0) y - (lam + 2) * y * b1 y - lam * b y) / y ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0), self_mem_nhdsWithin] with y hy hyI
        rw [hb2_eq y hyI]; simp [hy]
      have dR1 : HasDerivWithinAt (derivWithin R (Icc (-R0) R0)) (iteratedDerivWithin 2 R (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
        rw [hid2]; exact ((hR1_cd.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have db1 : HasDerivWithinAt b1 (b2 x) (Icc (-R0) R0) x := by
        have h1 := hd2_all x hx; simp only [hx0, ↓reduceIte] at h1
        have h2 := hb2_eq x hx; simp only [hx0, ↓reduceIte] at h2
        rwa [← h2] at h1
      have db : HasDerivWithinAt b (b1 x) (Icc (-R0) R0) x :=
        (hbC1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have dnum : HasDerivWithinAt (fun y => derivWithin R (Icc (-R0) R0) y - (lam + 2) * y * b1 y - lam * b y)
          (iteratedDerivWithin 2 R (Icc (-R0) R0) x - ((lam + 2) * b1 x + (lam + 2) * x * b2 x) - lam * b1 x)
          (Icc (-R0) R0) x := by
        have dlx : HasDerivWithinAt (fun y : ℝ => (lam + 2) * y) (lam + 2) (Icc (-R0) R0) x :=
          ((hasDerivAt_id x).const_mul (lam + 2)).congr_deriv (by ring) |>.hasDerivWithinAt
        exact (dR1.sub (dlx.mul db1)).sub (db.const_mul lam)
      have dden : HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * x) (Icc (-R0) R0) x :=
        ((hasDerivAt_pow 2 x).congr_deriv (by ring)).hasDerivWithinAt
      have hq' := (dnum.div dden (pow_ne_zero 2 hx0)).congr_of_eventuallyEq h_ev (by
        show b2 x = (derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x - lam * b x) / x ^ 2
        rw [hb2_eq x hx]; simp [hx0])
      refine hq'.congr_deriv ?_
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      have h2 := hb2_eq x hx; simp only [hx0, ↓reduceIte] at h2
      have h2' : x ^ 2 * b2 x = derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * b1 x - lam * b x := by
        have := (eq_div_iff hx2).mp h2; linarith only [this]
      field_simp [hx2]
      nlinarith only [h2']
  set C3 := 1 + (lam + 4) * C2 + 2 * (lam + 1) * (1 + lam)
  have hb3_eq : ∀ x ∈ Icc (-R0) R0, iteratedDerivWithin 3 b (Icc (-R0) R0) x =
      if x = 0 then 0 else (iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * b2 x - 2 * (lam + 1) * b1 x) / x ^ 2 := by
    intro x hx
    rw [congrFun (iteratedDerivWithin_succ (n := 2)) x]
    exact (hd3_all x hx).derivWithin (hud x hx)
  have hb3_zero : iteratedDerivWithin 3 b (Icc (-R0) R0) 0 = 0 := by
    rw [hb3_eq 0 ⟨by linarith only [hR0], hR0.le⟩]; simp
  have hb3_bd : ∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 3 b (Icc (-R0) R0) x| ≤ C3 * M * |x| ^ (q - 4) := by
    intro x hx
    rw [hb3_eq x hx]
    split_ifs with hx0
    · rw [abs_zero]; positivity
    · have hxa : 0 < |x| := abs_pos.mpr hx0
      rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hx0), (sq_abs x).symm, div_le_iff₀ (sq_pos_of_pos hxa)]
      have h1 := hR2bd x hx
      have h2 := hb2_bd x hx
      have h3 := hb1_bd x hx
      have hp1 : |x| * |x| ^ (q - 3) = |x| ^ (q - 2) := by rw [← pow_succ', show q - 3 + 1 = q - 2 by omega]
      have hp2 : |x| ^ (q - 4) * |x| ^ 2 = |x| ^ (q - 2) := by rw [← pow_add, show q - 4 + 2 = q - 2 by omega]
      have htri : |iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * b2 x - 2 * (lam + 1) * b1 x| ≤
          |iteratedDerivWithin 2 R (Icc (-R0) R0) x| + (lam + 4) * |x| * |b2 x| + 2 * (lam + 1) * |b1 x| := by
        calc |iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * b2 x - 2 * (lam + 1) * b1 x|
            ≤ |iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * b2 x| + |2 * (lam + 1) * b1 x| := abs_sub _ _
          _ ≤ |iteratedDerivWithin 2 R (Icc (-R0) R0) x| + |(lam + 4) * x * b2 x| + |2 * (lam + 1) * b1 x| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = |iteratedDerivWithin 2 R (Icc (-R0) R0) x| + (lam + 4) * |x| * |b2 x| + 2 * (lam + 1) * |b1 x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < lam + 4 by linarith only [hlam]),
                abs_of_pos (show 0 < 2 * (lam + 1) by linarith only [hlam])]
      calc |iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * b2 x - 2 * (lam + 1) * b1 x|
          ≤ M * |x| ^ (q - 2) + (lam + 4) * |x| * (C2 * M * |x| ^ (q - 3)) + 2 * (lam + 1) * ((1 + lam) * M * |x| ^ (q - 2)) := by
            have ha := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (lam + 4) * |x|)
            have hb := mul_le_mul_of_nonneg_left h3 (by linarith only [hlam] : 0 ≤ 2 * (lam + 1))
            linarith only [htri, h1, ha, hb]
        _ = C3 * M * |x| ^ (q - 2) := by
            rw [show (lam + 4) * |x| * (C2 * M * |x| ^ (q - 3)) = (lam + 4) * C2 * M * (|x| * |x| ^ (q - 3)) by ring, hp1]
            dsimp only [C3]; ring
        _ = C3 * M * |x| ^ (q - 4) * |x| ^ 2 := by rw [← hp2]; ring
  have hb3_cont : ContinuousOn (iteratedDerivWithin 3 b (Icc (-R0) R0)) (Icc (-R0) R0) := by
    refine continuousOn_of_ne_zero_and_linear_bound (C := C3 * M * R0 ^ (q - 5)) (by positivity) hb3_zero ?_ ?_
    · intro x hx hx0
      have h_ev : iteratedDerivWithin 3 b (Icc (-R0) R0) =ᶠ[𝓝[Icc (-R0) R0] x]
          fun y => (iteratedDerivWithin 2 R (Icc (-R0) R0) y - (lam + 4) * y * b2 y - 2 * (lam + 1) * b1 y) / y ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0), self_mem_nhdsWithin] with y hy hyI
        rw [hb3_eq y hyI]; simp [hy]
      have hc : ContinuousWithinAt
          (fun y => (iteratedDerivWithin 2 R (Icc (-R0) R0) y - (lam + 4) * y * b2 y - 2 * (lam + 1) * b1 y) / y ^ 2)
          (Icc (-R0) R0) x :=
        (((hR2_cd.continuousOn x hx).sub ((continuousWithinAt_const.mul continuousWithinAt_id).mul (hb2_cont x hx))).sub
          (continuousWithinAt_const.mul (hb1_cont x hx))).div (continuousWithinAt_id.pow 2) (pow_ne_zero 2 hx0)
      exact hc.congr_of_eventuallyEq h_ev (by rw [hb3_eq x hx]; simp [hx0])
    · intro x hx
      have hs_le : |x| ≤ R0 := abs_le.mpr hx
      have hpow : |x| ^ (q - 4) = |x| ^ (q - 5) * |x| := by rw [← pow_succ, show q - 5 + 1 = q - 4 by omega]
      calc |iteratedDerivWithin 3 b (Icc (-R0) R0) x| ≤ C3 * M * |x| ^ (q - 4) := hb3_bd x hx
        _ = C3 * M * (|x| ^ (q - 5) * |x|) := by rw [hpow]
        _ ≤ C3 * M * (R0 ^ (q - 5) * |x|) := by gcongr
        _ = C3 * M * R0 ^ (q - 5) * |x| := by ring
  have hb2_C1 : ContDiffOn ℝ 1 b2 (Icc (-R0) R0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    have hdeq : EqOn (derivWithin b2 (Icc (-R0) R0)) (iteratedDerivWithin 3 b (Icc (-R0) R0)) (Icc (-R0) R0) :=
      fun x _ => (congrFun (iteratedDerivWithin_succ (n := 2)) x).symm
    exact ⟨fun x hx => (hd3_all x hx).differentiableWithinAt, by simp, contDiffOn_zero.mpr (hb3_cont.congr hdeq)⟩
  have hb1_C2 : ContDiffOn ℝ 2 b1 (Icc (-R0) R0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    have hdeq : EqOn (derivWithin b1 (Icc (-R0) R0)) b2 (Icc (-R0) R0) := fun x _ => by dsimp only [b2, b1]; rw [hid2]
    exact ⟨fun x hx => (hd2_all x hx).differentiableWithinAt, by simp, hb2_C1.congr hdeq⟩
  have hbC3 : ContDiffOn ℝ 3 b (Icc (-R0) R0) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨hbC1.differentiableOn one_ne_zero, by simp, hb1_C2⟩
  exact ⟨hbC3, hb2_bd, hb3_bd⟩

/-! ### 3. Unified `C^1` and `C^3` regularity, ODE, and derivative bounds for `wtSolR` -/

/-- Unified derivative bound constants for `wtSolR lam R α` (`i = 0, 1, 2, 3`). -/
noncomputable def wtC1 (lam : ℝ) (q : ℕ) : ℝ :=
  max (wtCinner lam * (2 : ℝ) ^ (q + 1)) (4 / 3 * (2 + lam * wtC0 lam q))

noncomputable def wtC2 (lam : ℝ) (q : ℕ) : ℝ :=
  max (wtCinner lam * (2 : ℝ) ^ (q + 1)) (4 / 3 * (1 + (lam + 2) * wtC1 lam q + lam * wtC0 lam q))

noncomputable def wtC3 (lam : ℝ) (q : ℕ) : ℝ :=
  max (wtCinner lam * (2 : ℝ) ^ (q + 1)) (4 / 3 * (1 + (lam + 4) * wtC2 lam q + 2 * (lam + 1) * wtC1 lam q))

noncomputable def wtCd (lam : ℝ) (q : ℕ) : ℕ → ℝ
  | 0 => wtC0 lam q
  | 1 => wtC1 lam q
  | 2 => wtC2 lam q
  | _ => wtC3 lam q

lemma wtCd_nonneg {lam : ℝ} (hlam : 1 ≤ lam) (q i : ℕ) : 0 ≤ wtCd lam q i := by
  have h0 : 0 ≤ wtC0 lam q := by unfold wtC0; positivity
  have hi : 0 ≤ wtCinner lam * (2 : ℝ) ^ (q + 1) := mul_nonneg (wtCinner_pos hlam).le (by positivity)
  match i with
  | 0 => exact h0
  | 1 => exact le_trans hi (le_max_left _ _)
  | 2 => exact le_trans hi (le_max_left _ _)
  | _ + 3 => exact le_trans hi (le_max_left _ _)

/-- Unified `C^1` regularity, ODE, and `i = 0, 1` bounds for `wtSolR lam R α` (`q ≥ 3`). -/
lemma wtSolR_C1 {lam R0 α0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {q : ℕ} (hq : 3 ≤ q) {R : ℝ → ℝ}
    (hR : ContDiffOn ℝ 1 R (Icc (-R0) R0))
    (hRbd : ∀ j ≤ 1, ∀ s ∈ Icc (-R0) R0, |iteratedDerivWithin j R (Icc (-R0) R0) s| ≤ M * |s| ^ (q - j))
    {α : ℝ} (hα : α ∈ Icc (-α0) α0) :
    ContDiffOn ℝ 1 (wtSolR lam R α) (Icc (-R0) R0) ∧
    (∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x +
      lam * x * wtSolR lam R α x = R x - wtObsR lam R α) ∧
    (∀ x ∈ Icc (-R0) R0, |wtSolR lam R α x| ≤ wtCd lam q 0 * M * (max |x| (Real.sqrt |α|)) ^ (q - 1)) ∧
    (∀ x ∈ Icc (-R0) R0, |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
      wtCd lam q 1 * M * (max |x| (Real.sqrt |α|)) ^ (q - 2)) := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  have hR0bd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q := fun s hs => by
    simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hRbd 0 (by omega) s hs
  have hC0 : ∀ x ∈ Icc (-R0) R0, |wtSolR lam R α x| ≤ wtCd lam q 0 * M * (max |x| (Real.sqrt |α|)) ^ (q - 1) :=
    fun x hx => wtSolR_abs_le hlam hR0 hM h4α0 hq hR.continuousOn hR0bd hα hx
  have hmain : ContDiffOn ℝ 1 (wtSolR lam R α) (Icc (-R0) R0) ∧
      (∀ x ∈ Icc (-R0) R0, (x ^ 2 - α) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x +
        lam * x * wtSolR lam R α x = R x - wtObsR lam R α) := by
    unfold wtSolR wtObsR
    split_ifs with hαpos hαneg
    · set a := Real.sqrt α
      have ha : 0 < a := Real.sqrt_pos.mpr hαpos
      have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
      have haR : 2 * a ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
      set F : ℝ → ℝ := fun s => R s - wtMean lam R α
      have hF_cd : ContDiffOn ℝ 1 F (Icc (-R0) R0) := hR.sub contDiffOn_const
      have hF_mean : wtMean lam F (a ^ 2) = 0 := by
        rw [ha2]
        have hRc : ContinuousOn R (Icc (-a) a) :=
          hR.continuousOn.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))
        rw [wtMean_sub hlam hRc continuousOn_const, wtMean_const hlam, sub_self]
      refine ⟨wtGreenPos_contDiffOn hlam ha haR le_rfl hF_cd hF_mean, fun x hx => ?_⟩
      have hd := (wtGreenPos_ode hlam ha haR hF_cd hF_mean).2 x hx
      rwa [ha2] at hd
    · have hσ : 0 < -α := neg_pos.mpr hαneg
      refine ⟨wtGreenNeg_contDiffOn hσ hR0 1 hR, fun x hx => ?_⟩
      have hd := wtGreenNeg_ode (lam := lam) hσ hR0 hR.continuousOn x hx
      rw [hd.derivWithin (hud x hx), sub_zero]
      have hpos : x ^ 2 - α ≠ 0 := by linarith only [sq_nonneg x, hαneg]
      have hrew : x ^ 2 + -α = x ^ 2 - α := by ring
      rw [hrew]; field_simp [hpos]; ring
    · have hα0 : α = 0 := le_antisymm (not_lt.mp hαpos) (not_lt.mp hαneg)
      subst hα0
      obtain ⟨hC1, hode, _, _⟩ := wtGreenZero_C1 hlam hR0 hM hq hR hR0bd
      exact ⟨hC1, fun x hx => by simpa only [sub_zero] using hode x hx⟩
  refine ⟨hmain.1, hmain.2, hC0, fun x hx => ?_⟩
  set ρ := max |x| (Real.sqrt |α|)
  have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg x) (le_max_left _ _)
  have hx_le_ρ : |x| ≤ ρ := le_max_left _ _
  have ha_le_ρ : Real.sqrt |α| ≤ ρ := le_max_right _ _
  -- Outer/nonpositive bound whenever `(3/4) * ρ^2 ≤ |x^2 - α|`:
  have houter : (3 / 4 : ℝ) * ρ ^ 2 ≤ |x ^ 2 - α| →
      |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤ wtCd lam q 1 * M * ρ ^ (q - 2) := by
    intro hden
    rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
    · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by linarith only [hx_le_ρ, hρ0]) (abs_nonneg x))
      have hα0 : α = 0 := by
        have hsq : Real.sqrt |α| = 0 := le_antisymm (by linarith only [ha_le_ρ, hρ0]) (Real.sqrt_nonneg _)
        exact abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg α)).mp hsq)
      subst hx0; subst hα0
      have hsol : wtSolR lam R 0 = wtGreenZero lam R := by ext y; simp [wtSolR]
      rw [hsol, (wtGreenZero_C1 hlam hR0 hM hq hR hR0bd).2.2.1, abs_zero]
      exact mul_nonneg (mul_nonneg (wtCd_nonneg hlam q 1) hM) (pow_nonneg hρ_nn _)
    · have hden_pos : 0 < |x ^ 2 - α| := lt_of_lt_of_le (by positivity) hden
      have hode := hmain.2 x hx
      have hobs_bd : |wtObsR lam R α| ≤ M * ρ ^ q := by
        unfold wtObsR; split_ifs with hαpos
        · have hRc : ContinuousOn R (Icc (-Real.sqrt α) (Real.sqrt α)) := by
            have haR : Real.sqrt α ≤ R0 := by
              have h1 : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos.le
              nlinarith only [h1, hα.2, h4α0, Real.sqrt_nonneg α, hR0]
            exact hR.continuousOn.mono (Icc_subset_Icc (by linarith only [haR]) haR)
          have h1 : |wtMean lam R α| ≤ M * (Real.sqrt α) ^ q := by
            refine wtMean_abs_le hlam hRc fun s hs => ?_
            have haR : Real.sqrt α ≤ R0 := by
              have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos.le
              nlinarith only [hsq, hα.2, h4α0, Real.sqrt_nonneg α, hR0]
            have hRs := hR0bd s ⟨by linarith only [hs.1, haR], by linarith only [hs.2, haR]⟩
            exact hRs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) q) hM)
          have ha_eq : Real.sqrt α = Real.sqrt |α| := by rw [abs_of_pos hαpos]
          rw [ha_eq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ha_le_ρ q) hM)
        · rw [abs_zero]; positivity
      have hRx : |R x| ≤ M * ρ ^ q :=
        (hR0bd x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le_ρ q) hM)
      have hbx := hC0 x hx
      have hmul : |x ^ 2 - α| * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
          (2 + lam * wtC0 lam q) * M * ρ ^ q := by
        rw [← abs_mul, show (x ^ 2 - α) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x =
          R x - wtObsR lam R α - lam * x * wtSolR lam R α x by linarith only [hode]]
        have htri : |R x - wtObsR lam R α - lam * x * wtSolR lam R α x| ≤
            |R x| + |wtObsR lam R α| + lam * |x| * |wtSolR lam R α x| := by
          calc |R x - wtObsR lam R α - lam * x * wtSolR lam R α x|
              ≤ |R x - wtObsR lam R α| + |lam * x * wtSolR lam R α x| := abs_sub _ _
            _ ≤ |R x| + |wtObsR lam R α| + |lam * x * wtSolR lam R α x| := add_le_add (abs_sub _ _) le_rfl
            _ = |R x| + |wtObsR lam R α| + lam * |x| * |wtSolR lam R α x| := by
                rw [abs_mul, abs_mul, abs_of_pos (show 0 < lam by linarith only [hlam])]
        have hp : ρ * ρ ^ (q - 1) = ρ ^ q := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hterm3 : lam * |x| * |wtSolR lam R α x| ≤ lam * wtC0 lam q * M * ρ ^ q := by
          have h1 : lam * |x| * |wtSolR lam R α x| ≤ lam * ρ * (wtC0 lam q * M * ρ ^ (q - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_le_ρ (show 0 ≤ lam by linarith only [hlam])) hbx (abs_nonneg _) (by positivity)
          calc lam * |x| * |wtSolR lam R α x| ≤ lam * ρ * (wtC0 lam q * M * ρ ^ (q - 1)) := h1
            _ = lam * wtC0 lam q * M * (ρ * ρ ^ (q - 1)) := by ring
            _ = lam * wtC0 lam q * M * ρ ^ q := by rw [hp]
        linarith only [htri, hRx, hobs_bd, hterm3]
      have hdiv : |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
          (4 / 3 * (2 + lam * wtC0 lam q)) * M * ρ ^ (q - 2) := by
        have hpow : ρ ^ (q - 2) * ρ ^ 2 = ρ ^ q := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h1 : (3 / 4 : ℝ) * ρ ^ 2 * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            (2 + lam * wtC0 lam q) * M * ρ ^ q :=
          (mul_le_mul_of_nonneg_right hden (abs_nonneg _)).trans hmul
        have h2 : (3 / 4 : ℝ) * ρ ^ 2 * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            (3 / 4 : ℝ) * ρ ^ 2 * ((4 / 3 * (2 + lam * wtC0 lam q)) * M * ρ ^ (q - 2)) := by
          calc (3 / 4 : ℝ) * ρ ^ 2 * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x|
              ≤ (2 + lam * wtC0 lam q) * M * ρ ^ q := h1
            _ = (3 / 4 : ℝ) * ((4 / 3 * (2 + lam * wtC0 lam q)) * M * (ρ ^ (q - 2) * ρ ^ 2)) := by rw [hpow]; ring
            _ = (3 / 4 : ℝ) * ρ ^ 2 * ((4 / 3 * (2 + lam * wtC0 lam q)) * M * ρ ^ (q - 2)) := by ring
        exact le_of_mul_le_mul_left h2 (by positivity)
      exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (pow_nonneg hρ_nn _))
  -- Split `α ≤ 0` vs `α > 0` (outer `|x| ≥ 2√α` vs inner `|x| ≤ 2√α`):
  by_cases hαpos : 0 < α
  · set a := Real.sqrt α
    have ha : 0 < a := Real.sqrt_pos.mpr hαpos
    have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
    have haR : 2 * a ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
    rcases le_or_gt (2 * a) |x| with h2a | h2a
    · refine houter ?_
      have hρ_eq : ρ = |x| := max_eq_left (by rw [abs_of_pos hαpos]; linarith only [h2a, ha])
      rw [hρ_eq, sq_abs, abs_of_pos (by nlinarith only [h2a, ha2, ha, sq_abs x])]
      nlinarith only [h2a, ha2, ha, sq_abs x]
    · have hsol : wtSolR lam R α = wtGreenPos lam a (fun s => R s - wtMean lam R (a ^ 2)) := by
        ext y; simp [wtSolR, hαpos, a, ha2]
      rw [hsol, ← iteratedDerivWithin_one]
      have h1 := wtGreenPos_inner_deriv_le (k := 1) hlam ha haR hM hq (by omega) (by omega) hR hRbd
        (abs_le.mp h2a.le)
      have ha_le : a ≤ ρ := by simpa only [abs_of_pos hαpos] using ha_le_ρ
      have h2 : a ^ (q - 1 - 1) ≤ ρ ^ (q - 2) := by
        simpa only [show q - 1 - 1 = q - 2 by omega] using pow_le_pow_left₀ ha.le ha_le (q - 2)
      calc |iteratedDerivWithin 1 (wtGreenPos lam a (fun s => R s - wtMean lam R (a ^ 2))) (Icc (-R0) R0) x|
          ≤ wtCinner lam * (2 : ℝ) ^ (q + 1) * M * a ^ (q - 1 - 1) := h1
        _ ≤ wtCd lam q 1 * M * ρ ^ (q - 2) := by
            have hC : wtCinner lam * (2 : ℝ) ^ (q + 1) ≤ wtCd lam q 1 := le_max_left _ _
            exact mul_le_mul (mul_le_mul_of_nonneg_right hC hM) h2 (pow_nonneg ha.le _)
              (mul_nonneg (wtCd_nonneg hlam q 1) hM)
  · refine houter ?_
    have hα_le : α ≤ 0 := not_lt.mp hαpos
    have hρ2 : ρ ^ 2 = max (x ^ 2) (-α) := by
      have h1 : (max |x| (Real.sqrt |α|)) ^ 2 = max (|x| ^ 2) ((Real.sqrt |α|) ^ 2) := by
        rcases le_total |x| (Real.sqrt |α|) with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg x) h 2)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)]
      rw [h1, sq_abs, Real.sq_sqrt (abs_nonneg α), abs_of_nonpos hα_le]
    rw [hρ2, abs_of_nonneg (by linarith only [sq_nonneg x, hα_le])]
    have hmax : max (x ^ 2) (-α) ≤ x ^ 2 - α := max_le (by linarith only [hα_le]) (by linarith only [sq_nonneg x])
    linarith only [hmax, sq_nonneg x, hα_le]

/-- Unified `C^3` regularity and `i = 2, 3` bounds for `wtSolR lam R α` (`q ≥ 5`). -/
lemma wtSolR_C3 {lam R0 α0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {q : ℕ} (hq : 5 ≤ q) {R : ℝ → ℝ}
    (hR : ContDiffOn ℝ 3 R (Icc (-R0) R0))
    (hRbd : ∀ j ≤ 3, ∀ s ∈ Icc (-R0) R0, |iteratedDerivWithin j R (Icc (-R0) R0) s| ≤ M * |s| ^ (q - j))
    {α : ℝ} (hα : α ∈ Icc (-α0) α0) :
    ContDiffOn ℝ 3 (wtSolR lam R α) (Icc (-R0) R0) ∧
    (∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
      wtCd lam q 2 * M * (max |x| (Real.sqrt |α|)) ^ (q - 3)) ∧
    (∀ x ∈ Icc (-R0) R0, |iteratedDerivWithin 3 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
      wtCd lam q 3 * M * (max |x| (Real.sqrt |α|)) ^ (q - 4)) := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  obtain ⟨_, hode, hC0, hC1⟩ := wtSolR_C1 hlam hR0 hM h4α0 (by omega) (hR.of_le (by norm_num))
    (fun j hj => hRbd j (by omega)) hα
  have hC3 : ContDiffOn ℝ 3 (wtSolR lam R α) (Icc (-R0) R0) := by
    unfold wtSolR
    split_ifs with hαpos hαneg
    · set a := Real.sqrt α
      have ha : 0 < a := Real.sqrt_pos.mpr hαpos
      have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
      have haR : 2 * a ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
      set F : ℝ → ℝ := fun s => R s - wtMean lam R α
      have hF_cd : ContDiffOn ℝ 3 F (Icc (-R0) R0) := hR.sub contDiffOn_const
      have hF_mean : wtMean lam F (a ^ 2) = 0 := by
        rw [ha2]
        have hRc : ContinuousOn R (Icc (-a) a) :=
          hR.continuousOn.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))
        rw [wtMean_sub hlam hRc continuousOn_const, wtMean_const hlam, sub_self]
      exact wtGreenPos_contDiffOn (k := 3) hlam ha haR (by omega) hF_cd hF_mean
    · exact wtGreenNeg_contDiffOn (neg_pos.mpr hαneg) hR0 3 hR
    · have hα0 : α = 0 := le_antisymm (not_lt.mp hαpos) (not_lt.mp hαneg)
      subst hα0
      exact (wtGreenZero_C3 hlam hR0 hM hq hR hRbd).1
  -- Higher ODE identities on `Icc (-R0) R0` for `F s = R s - wtObsR lam R α`:
  set F : ℝ → ℝ := fun s => R s - wtObsR lam R α
  have hF_cd : ContDiffOn ℝ 2 F (Icc (-R0) R0) := (hR.of_le (by norm_num)).sub contDiffOn_const
  obtain ⟨hode2, hode3⟩ := wt_ode_higher_derivs hR0 hF_cd hC3 hode
  have hF1_eq : ∀ s ∈ Icc (-R0) R0, derivWithin F (Icc (-R0) R0) s = derivWithin R (Icc (-R0) R0) s := fun s hs =>
    (((hR.of_le (by norm_num)).differentiableOn one_ne_zero s hs).hasDerivWithinAt.sub_const _).derivWithin (hud s hs)
  have hF2_eq : ∀ s ∈ Icc (-R0) R0, iteratedDerivWithin 2 F (Icc (-R0) R0) s = iteratedDerivWithin 2 R (Icc (-R0) R0) s := by
    intro s hs
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_congr hF1_eq (hF1_eq s hs)
  -- Helper for outer/nonpositive region `(3/4) * ρ^2 ≤ |x^2 - α|`:
  have houter23 : ∀ x ∈ Icc (-R0) R0, (3 / 4 : ℝ) * (max |x| (Real.sqrt |α|)) ^ 2 ≤ |x ^ 2 - α| →
      |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
        wtCd lam q 2 * M * (max |x| (Real.sqrt |α|)) ^ (q - 3) ∧
      |iteratedDerivWithin 3 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
        wtCd lam q 3 * M * (max |x| (Real.sqrt |α|)) ^ (q - 4) := by
    intro x hx hden
    set ρ := max |x| (Real.sqrt |α|)
    have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg x) (le_max_left _ _)
    have hx_le_ρ : |x| ≤ ρ := le_max_left _ _
    have ha_le_ρ : Real.sqrt |α| ≤ ρ := le_max_right _ _
    rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
    · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by linarith only [hx_le_ρ, hρ0]) (abs_nonneg x))
      have hα0 : α = 0 := by
        have hsq : Real.sqrt |α| = 0 := le_antisymm (by linarith only [ha_le_ρ, hρ0]) (Real.sqrt_nonneg _)
        exact abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg α)).mp hsq)
      subst hx0; subst hα0
      have hsol : wtSolR lam R 0 = wtGreenZero lam R := by ext y; simp [wtSolR]
      obtain ⟨_, h2z, h3z⟩ := wtGreenZero_C3 hlam hR0 hM hq hR hRbd
      rw [hsol]
      have h20 := h2z 0 hx; rw [abs_zero, zero_pow (by omega), mul_zero] at h20
      have h30 := h3z 0 hx; rw [abs_zero, zero_pow (by omega), mul_zero] at h30
      exact ⟨h20.trans (mul_nonneg (mul_nonneg (wtCd_nonneg hlam q 2) hM) (pow_nonneg hρ_nn _)),
        h30.trans (mul_nonneg (mul_nonneg (wtCd_nonneg hlam q 3) hM) (pow_nonneg hρ_nn _))⟩
    · have hR1x : |derivWithin R (Icc (-R0) R0) x| ≤ M * ρ ^ (q - 1) := by
        have h1 := hRbd 1 (by omega) x hx; rw [iteratedDerivWithin_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le_ρ _) hM)
      have hR2x : |iteratedDerivWithin 2 R (Icc (-R0) R0) x| ≤ M * ρ ^ (q - 2) :=
        (hRbd 2 (by omega) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le_ρ _) hM)
      have hb0x := hC0 x hx
      have hb1x := hC1 x hx
      have hbd2 : |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| ≤ wtCd lam q 2 * M * ρ ^ (q - 3) := by
        have hmul : |x ^ 2 - α| * |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            (1 + (lam + 2) * wtCd lam q 1 + lam * wtC0 lam q) * M * ρ ^ (q - 1) := by
          rw [← abs_mul, hode2 x hx, hF1_eq x hx]
          have htri : |derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x -
              lam * wtSolR lam R α x| ≤
              |derivWithin R (Icc (-R0) R0) x| + (lam + 2) * |x| * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| +
              lam * |wtSolR lam R α x| := by
            calc _ ≤ |derivWithin R (Icc (-R0) R0) x - (lam + 2) * x * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| +
                  |lam * wtSolR lam R α x| := abs_sub _ _
              _ ≤ |derivWithin R (Icc (-R0) R0) x| + |(lam + 2) * x * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| +
                  |lam * wtSolR lam R α x| := add_le_add (abs_sub _ _) le_rfl
              _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < lam + 2 by linarith only [hlam]),
                abs_of_pos (show 0 < lam by linarith only [hlam])]
          have hp1 : ρ * ρ ^ (q - 2) = ρ ^ (q - 1) := by rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
          have ht2 : (lam + 2) * |x| * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
              (lam + 2) * wtC1 lam q * M * ρ ^ (q - 1) := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hx_le_ρ (show 0 ≤ lam + 2 by linarith only [hlam])) hb1x (abs_nonneg _) (by positivity)
            simp only [wtCd] at h1
            calc _ ≤ (lam + 2) * ρ * (wtC1 lam q * M * ρ ^ (q - 2)) := h1
              _ = (lam + 2) * wtC1 lam q * M * (ρ * ρ ^ (q - 2)) := by ring
              _ = (lam + 2) * wtC1 lam q * M * ρ ^ (q - 1) := by rw [hp1]
          have ht3 : lam * |wtSolR lam R α x| ≤ lam * wtC0 lam q * M * ρ ^ (q - 1) := by
            have h1 := mul_le_mul_of_nonneg_left hb0x (show 0 ≤ lam by linarith only [hlam])
            simp only [wtCd] at h1; linarith only [h1]
          simp only [wtCd]; linarith only [htri, hR1x, ht2, ht3]
        have hpow : ρ ^ (q - 3) * ρ ^ 2 = ρ ^ (q - 1) := by rw [← pow_add, show q - 3 + 2 = q - 1 by omega]
        have h1 : (3 / 4 : ℝ) * ρ ^ 2 * |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            (3 / 4 : ℝ) * ρ ^ 2 * ((4 / 3 * (1 + (lam + 2) * wtC1 lam q + lam * wtC0 lam q)) * M * ρ ^ (q - 3)) := by
          simp only [wtCd] at hmul
          calc (3 / 4 : ℝ) * ρ ^ 2 * |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x|
              ≤ |x ^ 2 - α| * |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| :=
                mul_le_mul_of_nonneg_right hden (abs_nonneg _)
            _ ≤ (1 + (lam + 2) * wtC1 lam q + lam * wtC0 lam q) * M * ρ ^ (q - 1) := hmul
            _ = (3 / 4 : ℝ) * ρ ^ 2 * ((4 / 3 * (1 + (lam + 2) * wtC1 lam q + lam * wtC0 lam q)) * M * ρ ^ (q - 3)) := by
                rw [← hpow]; ring
        have hdiv := le_of_mul_le_mul_left h1 (by positivity)
        exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (pow_nonneg hρ_nn _))
      refine ⟨hbd2, ?_⟩
      have hmul3 : |x ^ 2 - α| * |iteratedDerivWithin 3 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
          (1 + (lam + 4) * wtC2 lam q + 2 * (lam + 1) * wtC1 lam q) * M * ρ ^ (q - 2) := by
        rw [← abs_mul, hode3 x hx, hF2_eq x hx]
        have htri : |iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x -
            2 * (lam + 1) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            |iteratedDerivWithin 2 R (Icc (-R0) R0) x| + (lam + 4) * |x| * |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| +
            2 * (lam + 1) * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| := by
          calc _ ≤ |iteratedDerivWithin 2 R (Icc (-R0) R0) x - (lam + 4) * x * iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| +
                |2 * (lam + 1) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| := abs_sub _ _
            _ ≤ |iteratedDerivWithin 2 R (Icc (-R0) R0) x| + |(lam + 4) * x * iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| +
                |2 * (lam + 1) * derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| := add_le_add (abs_sub _ _) le_rfl
            _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < lam + 4 by linarith only [hlam]),
              abs_of_pos (show 0 < 2 * (lam + 1) by linarith only [hlam])]
        have hp1 : ρ * ρ ^ (q - 3) = ρ ^ (q - 2) := by rw [← pow_succ', show q - 3 + 1 = q - 2 by omega]
        have ht2 : (lam + 4) * |x| * |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            (lam + 4) * wtC2 lam q * M * ρ ^ (q - 2) := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hx_le_ρ (show 0 ≤ lam + 4 by linarith only [hlam])) hbd2 (abs_nonneg _) (by positivity)
          simp only [wtCd] at h1
          calc _ ≤ (lam + 4) * ρ * (wtC2 lam q * M * ρ ^ (q - 3)) := h1
            _ = (lam + 4) * wtC2 lam q * M * (ρ * ρ ^ (q - 3)) := by ring
            _ = (lam + 4) * wtC2 lam q * M * ρ ^ (q - 2) := by rw [hp1]
        have ht3 : 2 * (lam + 1) * |derivWithin (wtSolR lam R α) (Icc (-R0) R0) x| ≤
            2 * (lam + 1) * wtC1 lam q * M * ρ ^ (q - 2) := by
          have h1 := mul_le_mul_of_nonneg_left hb1x (show 0 ≤ 2 * (lam + 1) by linarith only [hlam])
          simp only [wtCd] at h1; linarith only [h1]
        linarith only [htri, hR2x, ht2, ht3]
      have hpow : ρ ^ (q - 4) * ρ ^ 2 = ρ ^ (q - 2) := by rw [← pow_add, show q - 4 + 2 = q - 2 by omega]
      have h1 : (3 / 4 : ℝ) * ρ ^ 2 * |iteratedDerivWithin 3 (wtSolR lam R α) (Icc (-R0) R0) x| ≤
          (3 / 4 : ℝ) * ρ ^ 2 * ((4 / 3 * (1 + (lam + 4) * wtC2 lam q + 2 * (lam + 1) * wtC1 lam q)) * M * ρ ^ (q - 4)) := by
        calc (3 / 4 : ℝ) * ρ ^ 2 * |iteratedDerivWithin 3 (wtSolR lam R α) (Icc (-R0) R0) x|
            ≤ |x ^ 2 - α| * |iteratedDerivWithin 3 (wtSolR lam R α) (Icc (-R0) R0) x| :=
              mul_le_mul_of_nonneg_right hden (abs_nonneg _)
          _ ≤ (1 + (lam + 4) * wtC2 lam q + 2 * (lam + 1) * wtC1 lam q) * M * ρ ^ (q - 2) := hmul3
          _ = (3 / 4 : ℝ) * ρ ^ 2 * ((4 / 3 * (1 + (lam + 4) * wtC2 lam q + 2 * (lam + 1) * wtC1 lam q)) * M * ρ ^ (q - 4)) := by
              rw [← hpow]; ring
      have hdiv := le_of_mul_le_mul_left h1 (by positivity)
      exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (pow_nonneg hρ_nn _))
  have hall : ∀ x ∈ Icc (-R0) R0,
      |iteratedDerivWithin 2 (wtSolR lam R α) (Icc (-R0) R0) x| ≤ wtCd lam q 2 * M * (max |x| (Real.sqrt |α|)) ^ (q - 3) ∧
      |iteratedDerivWithin 3 (wtSolR lam R α) (Icc (-R0) R0) x| ≤ wtCd lam q 3 * M * (max |x| (Real.sqrt |α|)) ^ (q - 4) := by
    intro x hx
    set ρ := max |x| (Real.sqrt |α|)
    have ha_le_ρ : Real.sqrt |α| ≤ ρ := le_max_right _ _
    by_cases hαpos : 0 < α
    · set a := Real.sqrt α
      have ha : 0 < a := Real.sqrt_pos.mpr hαpos
      have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
      have haR : 2 * a ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
      rcases le_or_gt (2 * a) |x| with h2a | h2a
      · refine houter23 x hx ?_
        change (3 / 4 : ℝ) * ρ ^ 2 ≤ |x ^ 2 - α|
        have hρ_eq : ρ = |x| := max_eq_left (by rw [abs_of_pos hαpos]; linarith only [h2a, ha])
        rw [hρ_eq, sq_abs, abs_of_pos (by nlinarith only [h2a, ha2, ha, sq_abs x])]
        nlinarith only [h2a, ha2, ha, sq_abs x]
      · have hsol : wtSolR lam R α = wtGreenPos lam a (fun s => R s - wtMean lam R (a ^ 2)) := by
          ext y; simp [wtSolR, hαpos, a, ha2]
        rw [hsol]
        have ha_le : a ≤ ρ := by simpa only [abs_of_pos hαpos] using ha_le_ρ
        have h2 := wtGreenPos_inner_deriv_le (k := 2) hlam ha haR hM (by omega) (by omega) (by omega)
          (hR.of_le (by norm_num)) (fun j hj => hRbd j (by omega)) (abs_le.mp h2a.le)
        have h3 := wtGreenPos_inner_deriv_le (k := 3) hlam ha haR hM (by omega) le_rfl (by omega)
          hR hRbd (abs_le.mp h2a.le)
        constructor
        · have hp : a ^ (q - 1 - 2) ≤ ρ ^ (q - 3) := by
            simpa only [show q - 1 - 2 = q - 3 by omega] using pow_le_pow_left₀ ha.le ha_le (q - 3)
          exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hp
            (pow_nonneg ha.le _) (mul_nonneg (wtCd_nonneg hlam q 2) hM))
        · have hp : a ^ (q - 1 - 3) ≤ ρ ^ (q - 4) := by
            simpa only [show q - 1 - 3 = q - 4 by omega] using pow_le_pow_left₀ ha.le ha_le (q - 4)
          exact h3.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hp
            (pow_nonneg ha.le _) (mul_nonneg (wtCd_nonneg hlam q 3) hM))
    · refine houter23 x hx ?_
      have hα_le : α ≤ 0 := not_lt.mp hαpos
      have hρ2 : ρ ^ 2 = max (x ^ 2) (-α) := by
        have h1 : (max |x| (Real.sqrt |α|)) ^ 2 = max (|x| ^ 2) ((Real.sqrt |α|) ^ 2) := by
          rcases le_total |x| (Real.sqrt |α|) with h | h
          · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg x) h 2)]
          · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)]
        rw [h1, sq_abs, Real.sq_sqrt (abs_nonneg α), abs_of_nonpos hα_le]
      rw [hρ2, abs_of_nonneg (by linarith only [sq_nonneg x, hα_le])]
      have hmax : max (x ^ 2) (-α) ≤ x ^ 2 - α := max_le (by linarith only [hα_le]) (by linarith only [sq_nonneg x])
      linarith only [hmax, sq_nonneg x, hα_le]
  exact ⟨hC3, fun x hx => (hall x hx).1, fun x hx => (hall x hx).2⟩

end FormalResearch.JacobiEigenvectors.Charts
