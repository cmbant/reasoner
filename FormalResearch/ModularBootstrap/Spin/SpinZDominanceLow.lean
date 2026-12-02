module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDensitySigma
public import FormalResearch.ModularBootstrap.Spin.SpinZDensityL7
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainFibre
public import FormalResearch.ModularBootstrap.Spin.SpinZVirasoroD

/-!
# SPIN-Z Part A: dominance in the low-`Y` regime, `eq:L12` and the `c >= 2` part of `eq:L11`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2).  With `Y = yExp a E J`
(`Y = pi sqrt a R_+`, `R_+ = sqrt(E+J) + sqrt(E-J)`), `Lambda_a = e^{2 gamma a}`, `r = sqrt(E^2-J^2)`:

* `narain_floor_low`: on `{Y <= gamma a}`, `a >= 1`, any density `rho_B` that dominates the `(J,1)` and
  `(1,0)` fibre densities (`NarainDominates`: the Narain density is a sum of nonnegative fibre densities)
  satisfies `rho_B r >= theta Lambda_a / (32 a^2)`, `theta = 1` for `J != 0`, `theta = min(1, E)` for
  `J = 0` (from `eq:L14` and the `(1,0)` fibre; this is the paper's floor
  `>~ a^{-1} e^{2 gamma a}` for `J >= 1`, `>~ a^{-2} e^{2 gamma a}` for `J = 0`, `s >= 1`, and the
  factor `s` for `J = 0`, `s < 1`).  The paper's `E = O(a)` is the explicit `E <= a/18` (`E_le_low`).
* **`rhoSigma_le_B_low`** (`eq:L12`): for `a >= 2`, `|J| < E`, `Y <= gamma a`:
  `|rho_{sigma,>=2}(E,J)| <= C_1 a^4 e^{-gamma a} rho_B(E,J)` with `C_1 = 102400 pi^2/3`.
* **`rhoGe2_le_low`** (`eq:L11`, second line, on `{Y <= gamma a}`): for `a >= 2`, `N, M >= 1`, `6 | N`,
  `|Im b| <= 1/2`: `sum_{c >= 2} |rho^{(8,N,M,c)}_{b,j}(E,J)| <= C_1 (N^2 + M) a^2 e^{-gamma a} (rho_V + rho_B)`,
  with the same `C_1`.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

lemma gammaK_pos : 0 < gammaK := by
  unfold gammaK
  have : 0 < Real.log 1728 := Real.log_pos (by norm_num)
  linarith

lemma gammaK_lt_one : gammaK < 1 := by
  unfold gammaK
  have h : (1728 : ℝ) < Real.exp 8 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (1728 : ℝ) < 2.7 ^ 8 := by norm_num
      _ < Real.exp 1 ^ 8 := by gcongr
  have : Real.log 1728 < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact h
  linarith

/-- A density `rho_B` on `(E, J)` dominating the `(J, 1)` fibre densities (`|J| >= 1`; `Rplus` is even
in `J`, so this is the swap-symmetric statement) and the `(1, 0)` fibre density at `J = 0`: the
Narain density is a sum of such nonnegative fibre densities. -/
structure NarainDominates (a : ℝ) (ρB : ℝ → ℤ → ℝ) : Prop where
  fib_J1 : ∀ (E : ℝ) (J : ℤ), 1 ≤ |J| → |(J : ℝ)| < E →
    rhoFib (fun E => Rplus E (J : ℝ)) a E ≤ ρB E J
  fib_10 : ∀ E : ℝ, 0 < E → rhoFib Rone a E ≤ ρB E 0

/-- `Rplus` is even in `J`. -/
lemma Rplus_neg (E J : ℝ) : Rplus E (-J) = Rplus E J := by
  unfold Rplus; rw [sub_neg_eq_add, add_comm]; rfl

lemma Rplus_abs (E x : ℝ) : Rplus E |x| = Rplus E x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, Rplus_neg]

/-- `eq:L14` for `J : Z`, `|J| >= 1`. -/
theorem rhoFib_J1_ge_int {a E : ℝ} {J : ℤ} (hJ : 1 ≤ |J|) (hE : |(J : ℝ)| < E) :
    3 * Real.sqrt 3 / (2 * π) * ((Rplus E J) ^ 2)⁻¹ * lamA a ≤
      rhoFib (fun E => Rplus E (J : ℝ)) a E * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have hn : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  have h1 : 1 ≤ J.natAbs := by
    have := Int.natCast_natAbs J
    omega
  have h := rhoFib_J1_ge (a := a) (E := E) h1 (by rw [hn]; exact hE)
  have hfun : (fun E => Rplus E ((J.natAbs : ℕ) : ℝ)) = fun E => Rplus E (J : ℝ) := by
    funext x; rw [hn, Rplus_abs]
  rw [hfun, hn, Rplus_abs, sq_abs] at h
  exact h

/-- `theta = 1` for `J != 0`, `min(1, E)` for `J = 0`: the vanishing factor of the spin-zero floor. -/
noncomputable def thetaF (E : ℝ) (J : ℤ) : ℝ := if J = 0 then min 1 E else 1

lemma thetaF_pos {E : ℝ} {J : ℤ} (hE : 0 < E) : 0 < thetaF E J := by
  unfold thetaF; split_ifs
  · exact lt_min one_pos hE
  · exact one_pos

lemma thetaF_le_one (E : ℝ) (J : ℤ) : thetaF E J ≤ 1 := by
  unfold thetaF; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- On `Y <= gamma a`: `R_+ <= sqrt a` and `E <= a/18`. -/
lemma Rplus_sq_le_low {a E : ℝ} {J : ℤ} (ha : 1 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : yExp a E J ≤ gammaK * a) : Rplus E J ^ 2 ≤ a := by
  have ha0 : 0 ≤ a := by linarith
  rw [yExp_eq ha0] at hY
  have hR : π * Real.sqrt a * Rplus E J ≤ gammaK * a := hY
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have hR0 := Rplus_pos (E := E) (J := (J : ℝ)) hEJ
  have hg := gammaK_lt_one
  have hp := Real.pi_gt_three
  -- pi sqrt a R <= gamma a <= a = (sqrt a)^2  =>  pi R <= sqrt a
  have h1 : π * Rplus E J ≤ Real.sqrt a := by
    by_contra hc
    have hc := not_le.mp hc
    have := mul_lt_mul_of_pos_left hc hsa
    nlinarith [gammaK_pos]
  have h2 : Rplus E J ≤ Real.sqrt a := by nlinarith
  nlinarith

lemma E_le_low {a E : ℝ} {J : ℤ} (ha : 1 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : yExp a E J ≤ gammaK * a) : E ≤ a / 18 := by
  have ha0 : 0 < a := by linarith
  have h := yExp_sq_ge_mul (a := a) (E := E) (J := J) (by linarith) hEJ.le
  have hY0 := yExp_nonneg a E J
  have hg := gammaK_lt_one
  have hp := Real.pi_gt_three
  have hY2 : yExp a E J ^ 2 ≤ a ^ 2 := by
    have : yExp a E J ≤ a := by nlinarith [gammaK_pos]
    nlinarith
  have : 2 * π ^ 2 * a * E ≤ a ^ 2 := h.trans hY2
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  by_contra hc
  have hc := not_le.mp hc
  have hπ2 : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have h18 : a ^ 2 < 18 * a * E := by nlinarith
  have : 18 * a * E ≤ 2 * π ^ 2 * a * E := by
    have := mul_le_mul_of_nonneg_right hπ2 (mul_pos ha0 hE0).le
    nlinarith
  linarith

/-- The floor of `rho_B r` on `{Y <= gamma a}` (`eq:L14` for `J != 0`, the `(1,0)` fibre for `J = 0`). -/
theorem narain_floor_low {a E : ℝ} {J : ℤ} (ha : 1 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : yExp a E J ≤ gammaK * a) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    thetaF E J * lamA a / (32 * a ^ 2) ≤ ρB E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hΛ := lamA_pos a
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have ha0 : 0 < a := by linarith
  by_cases hJ : J = 0
  · subst hJ
    have hth : thetaF E 0 = min 1 E := by simp [thetaF]
    have hE18 := E_le_low ha hEJ hY
    have h10 := rhoFib_10_ge (a := a) (s := E / 2) (by linarith)
    have e2 : 2 * (E / 2) = E := by ring
    rw [e2] at h10
    have hd10 := hd.fib_10 E hE0
    have hsq : Real.sqrt (E ^ 2 - ((0 : ℤ) : ℝ) ^ 2) = E := by
      simp [Real.sqrt_sq hE0.le]
    rw [hsq, hth]
    have hmin : min 1 E / 2 ≤ min 1 (E / 2) := by
      rcases le_total E 1 with h | h
      · rw [min_eq_right h]
        exact le_min (by linarith) (le_refl _)
      · rw [min_eq_left h]; exact le_min (by linarith) (by linarith)
    have hden : (1 + E / 2) ^ 2 ≤ 4 * a ^ 2 := by nlinarith
    have hm0 : 0 ≤ min 1 E := le_min zero_le_one hE0.le
    have h3 : 1 / 4 * min 1 (E / 2) / (1 + E / 2) ^ 2 * lamA a ≤ rhoFib Rone a E * E := h10
    calc min 1 E * lamA a / (32 * a ^ 2)
        ≤ 1 / 4 * min 1 (E / 2) / (1 + E / 2) ^ 2 * lamA a := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 / 4 * min 1 (E / 2) / (1 + E / 2) ^ 2 * lamA a * (32 * a ^ 2) =
              8 * a ^ 2 / (1 + E / 2) ^ 2 * (min 1 (E / 2) * lamA a) := by
            field_simp; ring
          rw [this]
          have h8 : 2 ≤ 8 * a ^ 2 / (1 + E / 2) ^ 2 := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          have hP : 0 ≤ min 1 (E / 2) * lamA a := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h8 hP, mul_le_mul_of_nonneg_right hmin hΛ.le]
      _ ≤ rhoFib Rone a E * E := h3
      _ ≤ ρB E 0 * E := mul_le_mul_of_nonneg_right hd10 hE0.le
  · have hJ1 : 1 ≤ |J| := Int.one_le_abs hJ
    have hth : thetaF E J = 1 := by simp [thetaF, hJ]
    have h14 := rhoFib_J1_ge_int (a := a) hJ1 hEJ
    have hdJ := hd.fib_J1 E J hJ1 hEJ
    have hR2 := Rplus_sq_le_low ha hEJ hY
    have hR0 : 0 < Rplus E J ^ 2 := by
      have := Rplus_pos (E := E) (J := (J : ℝ)) hEJ; positivity
    have hc0 : (4 : ℝ) / 5 ≤ 3 * Real.sqrt 3 / (2 * π) := by
      have h3 : (1.73 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hp := Real.pi_lt_d2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hinv : 1 / a ≤ ((Rplus E J) ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hR0 hR2
    rw [hth]
    calc 1 * lamA a / (32 * a ^ 2) ≤ 4 / 5 * (1 / a) * lamA a := by
          rw [div_le_iff₀ (by positivity)]
          have : 4 / 5 * (1 / a) * lamA a * (32 * a ^ 2) = 128 / 5 * a * lamA a := by
            field_simp; ring
          rw [this]; nlinarith
      _ ≤ 3 * Real.sqrt 3 / (2 * π) * ((Rplus E J) ^ 2)⁻¹ * lamA a := by gcongr
      _ ≤ rhoFib (fun E => Rplus E (J : ℝ)) a E * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := h14
      _ ≤ ρB E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hdJ hr.le

/-- `E <= a theta` on `{Y <= gamma a}`. -/
lemma E_le_theta {a E : ℝ} {J : ℤ} (ha : 1 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : yExp a E J ≤ gammaK * a) : E ≤ a * thetaF E J := by
  have h18 := E_le_low ha hEJ hY
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  unfold thetaF
  split_ifs
  · rcases le_total E 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; linarith
  · linarith

/-- The `c >= 2` sum `sum_{c >= 2} |rho^{(8,N,M,c)}|`, indexed by `n = c - 2`. -/
noncomputable def rhoGe2 (a : ℝ) (N M j : ℕ) (b : ℂ) (E : ℝ) (J : ℤ) : ℝ :=
  ∑' n : ℕ, ‖rhoC a N M (n + 1).succPNat j b E J‖

/-- `eq:L11` numerator bound: `sum_{c >= 2} |rho^{(c)}| <= (8 pi^4 N^2 theta e^Y +
(3200 pi^2/3) M theta e^{Y/2})/r` for `6 | N`, `|Im b| <= 1/2`, `a >= 1`. -/
theorem rhoGe2_le_theta {a : ℝ} (ha : 1 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M)
    (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    rhoGe2 a N M j b E J ≤
      (8 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (yExp a E J) +
        3200 * π ^ 2 / 3 * M * thetaF E J * Real.exp (yExp a E J / 2)) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have h1 := abs_lt.mp hEJ
  have hY0 := yExp_nonneg a E J
  obtain ⟨hs4, hsum4⟩ := rhoC_tail_four_le ha N M hM j hb hEJ
  obtain ⟨hs2, -⟩ := rhoC_tail_two_le ha0 N M j b hEJ.le
  have hm : min 1 (E + J) * min 1 (E - J) ≤ thetaF E J := by
    unfold thetaF; split_ifs with h
    · subst h; simp only [Int.cast_zero, add_zero, sub_zero]
      have h0 : 0 ≤ min 1 E := le_min zero_le_one hE0.le
      have h1' : min 1 E ≤ 1 := min_le_left _ _
      nlinarith
    · exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min zero_le_one (by linarith)) zero_le_one).trans (by norm_num)
  have hm1 : min 1 E ≤ thetaF E J := by
    unfold thetaF; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hθ0 := thetaF_pos (J := J) hE0
  have hc : ∀ c : ℕ+, (c : ℕ) = 2 ∨ (c : ℕ) = 3 → ‖rhoC a N M c j b E J‖ ≤
      4 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (yExp a E J) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    intro c hc
    have hc2 : 2 ≤ (c : ℕ) := by omega
    have hc3 : (c : ℕ) ≤ 3 := by omega
    have hcN : (c : ℕ) ∣ N := by
      rcases hc with h | h <;> rw [h] <;> exact (Nat.dvd_trans (by norm_num) hN)
    refine (norm_rhoC_le_L6 ha0 hN1 M c hcN hc3 j hb hEJ).trans ?_
    have hcr : (2 : ℝ) ≤ (c : ℕ) := by exact_mod_cast hc2
    have hc4 : (16 : ℝ) ≤ ((c : ℕ) : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hcr 4
      norm_num at this; exact this
    have hexp : Real.exp (2 / ((c : ℕ) : ℝ) * yExp a E J) ≤ Real.exp (yExp a E J) := by
      refine Real.exp_le_exp.mpr ?_
      have : 2 / ((c : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hcr
      nlinarith
    have hP : 0 ≤ 4 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by positivity
    have hQ : 0 ≤ 64 * π ^ 4 * (N : ℝ) ^ 2 * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by positivity
    have hA : 64 * π ^ 4 * (N : ℝ) ^ 2 * (min 1 (E + J) * min 1 (E - J)) /
        (((c : ℕ) : ℝ) ^ 4 * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) ≤
        4 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hr]
      nlinarith [mul_le_mul_of_nonneg_left hc4 hP, mul_le_mul_of_nonneg_right hm hQ]
    calc _ ≤ 4 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
          Real.exp (yExp a E J) := mul_le_mul hA hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  -- split off `c = 2` and `c = 3`
  have hs2' : Summable (fun n : ℕ => ‖rhoC a N M (n + 1 + 1).succPNat j b E J‖) :=
    (summable_nat_add_iff 1).mpr hs2
  unfold rhoGe2
  rw [hs2.tsum_eq_zero_add, hs2'.tsum_eq_zero_add]
  have hf0 := hc (0 + 1).succPNat (Or.inl (by simp))
  have hf1 := hc (1 + 1).succPNat (Or.inr (by simp))
  have htail : ∑' n : ℕ, ‖rhoC a N M (n + 1 + 1 + 1).succPNat j b E J‖ ≤
      3200 * π ^ 2 / 3 * M * thetaF E J * Real.exp (yExp a E J / 2) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    refine hsum4.trans ?_
    gcongr
  have e : ∀ x : ℝ, 4 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (yExp a E J) / x +
      4 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (yExp a E J) / x =
      8 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (yExp a E J) / x := by intro x; ring
  have := add_le_add hf0 (add_le_add hf1 htail)
  calc _ ≤ _ := this
    _ = _ := by rw [← add_assoc, e, add_div]

/-- `exp(pi sqrt(2a)(sqrt t_L + sqrt t_R)) = exp(Y)` (the exponent of `eq:F20` is `Y`). -/
lemma yExp_eq_sigma {a E : ℝ} (ha : 0 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    π * Real.sqrt (2 * a) * (Real.sqrt ((E + J) / 2) + Real.sqrt ((E - J) / 2)) = yExp a E J := by
  have h1 := abs_le.mp hEJ
  unfold yExp
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a) ((E + J) / 2),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a) ((E - J) / 2)]
  ring

/-- **`eq:L12`**: on `{Y <= gamma a}` (`a >= 2`), for any `rho_B` dominating the Narain fibre densities,
`|rho_{sigma,>=2}(E,J)| <= C_1 a^4 e^{-gamma a} rho_B(E,J)`, `C_1 = 102400 pi^2/3`. -/
theorem rhoSigma_le_B_low {a E : ℝ} {J : ℤ} (ha : 2 ≤ a) (hEJ : |(J : ℝ)| < E)
    (hY : yExp a E J ≤ gammaK * a) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    ‖rhoSigTail a 0 E J‖ ≤ 102400 * π ^ 2 / 3 * a ^ 4 * Real.exp (-(gammaK * a)) * ρB E J := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hfl := narain_floor_low ha1 hEJ hY hd
  have hθ0 := thetaF_pos (J := J) hE0
  have hΛ := lamA_pos a
  have hEθ := E_le_theta ha1 hEJ hY
  have hσ := rhoSigma_le ha0 hEJ.le
  rw [yExp_eq_sigma ha0.le hEJ.le] at hσ
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  set K := 32 * π ^ 2 * (π ^ 2 / 6 - 1) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; have : 0 ≤ π ^ 2 / 6 - 1 := by nlinarith [Real.pi_gt_three]
    positivity
  have hK1 : K ≤ 3200 * π ^ 2 / 3 := by
    have h : 32 * (π ^ 2 / 6 - 1) ≤ 3200 / 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    calc K = π ^ 2 * (32 * (π ^ 2 / 6 - 1)) := by rw [hK]; ring
      _ ≤ π ^ 2 * (3200 / 3) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hex : Real.exp (yExp a E J) ≤ Real.exp (gammaK * a) := Real.exp_le_exp.mpr hY
  have hΛe : lamA a = Real.exp (gammaK * a) * Real.exp (gammaK * a) := by
    unfold lamA; rw [← Real.exp_add]; ring_nf
  have hnum : K * a * E * Real.exp (yExp a E J) ≤ K * a ^ 2 * thetaF E J * Real.exp (gammaK * a) := by
    have h1 : K * a * E ≤ K * a * (a * thetaF E J) := by gcongr
    calc K * a * E * Real.exp (yExp a E J) ≤ K * a * (a * thetaF E J) * Real.exp (gammaK * a) :=
          mul_le_mul h1 hex (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hρ : 0 < ρB E J := by
    by_contra hc; have hc := not_lt.mp hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hr.le
    have : 0 < thetaF E J * lamA a / (32 * a ^ 2) := by positivity
    linarith
  refine hσ.trans ?_
  rw [div_le_iff₀ hr]
  have hflr : thetaF E J ≤ 32 * a ^ 2 * (ρB E J * r) / lamA a := by
    rw [le_div_iff₀ hΛ]; rw [div_le_iff₀ (by positivity)] at hfl; nlinarith
  have hen : Real.exp (-(gammaK * a)) * Real.exp (gammaK * a) = 1 := by
    rw [← Real.exp_add]; simp
  calc K * a * E * Real.exp (yExp a E J) ≤ K * a ^ 2 * thetaF E J * Real.exp (gammaK * a) := hnum
    _ ≤ K * a ^ 2 * (32 * a ^ 2 * (ρB E J * r) / lamA a) * Real.exp (gammaK * a) := by
        gcongr
    _ = 32 * K * a ^ 4 * Real.exp (-(gammaK * a)) * (ρB E J * r) := by
        rw [hΛe]
        have hq := Real.exp_pos (gammaK * a)
        have hq' : Real.exp (-(gammaK * a)) = (Real.exp (gammaK * a))⁻¹ := Real.exp_neg _
        rw [hq']; field_simp
    _ ≤ 102400 * π ^ 2 / 3 * a ^ 4 * Real.exp (-(gammaK * a)) * ρB E J * r := by
        have hpos : 0 ≤ a ^ 4 * Real.exp (-(gammaK * a)) * (ρB E J * r) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (show 32 * K ≤ 102400 * π ^ 2 / 3 by nlinarith) hpos]

/-- **`eq:L11`, second line, on `{Y <= gamma a}`**: for `a >= 2`, `N, M >= 1`, `6 | N`,
`|Im b| <= 1/2` and `rho_B` dominating the Narain fibre densities,
`sum_{c >= 2} |rho^{(8,N,M,c)}_{b,j}(E,J)| <= C_1 (N^2 + M) a^2 e^{-gamma a} (rho_V + rho_B)`,
`C_1 = 102400 pi^2/3`. -/
theorem rhoGe2_le_low {a E : ℝ} {J : ℤ} (ha : 2 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) {M : ℕ}
    (hM : 1 ≤ M) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E)
    (hY : yExp a E J ≤ gammaK * a) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    rhoGe2 a N M j b E J ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 *
      Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hfl := narain_floor_low ha1 hEJ hY hd
  have hθ0 := thetaF_pos (J := J) hE0
  have hΛ := lamA_pos a
  have hV := rhoV_pos ha hEJ
  have hY0 := yExp_nonneg a E J
  have hmain := rhoGe2_le_theta ha1 hN hN1 hM j hb hEJ
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hrdef
  have hex : Real.exp (yExp a E J) ≤ Real.exp (gammaK * a) := Real.exp_le_exp.mpr hY
  have hex2 : Real.exp (yExp a E J / 2) ≤ Real.exp (gammaK * a) :=
    Real.exp_le_exp.mpr (by linarith)
  have hΛe : lamA a = Real.exp (gammaK * a) * Real.exp (gammaK * a) := by
    unfold lamA; rw [← Real.exp_add]; ring_nf
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hπ : 8 * π ^ 4 ≤ 3200 * π ^ 2 / 3 := by
    have h : 8 * π ^ 2 ≤ 3200 / 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    calc 8 * π ^ 4 = π ^ 2 * (8 * π ^ 2) := by ring
      _ ≤ π ^ 2 * (3200 / 3) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hX : 8 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (yExp a E J) +
        3200 * π ^ 2 / 3 * M * thetaF E J * Real.exp (yExp a E J / 2) ≤
      3200 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * thetaF E J * Real.exp (gammaK * a) := by
    have h1 : 8 * π ^ 4 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (yExp a E J) ≤
        3200 * π ^ 2 / 3 * (N : ℝ) ^ 2 * thetaF E J * Real.exp (gammaK * a) := by
      gcongr
    have h2 : 3200 * π ^ 2 / 3 * M * thetaF E J * Real.exp (yExp a E J / 2) ≤
        3200 * π ^ 2 / 3 * M * thetaF E J * Real.exp (gammaK * a) := by gcongr
    nlinarith
  have hflr : thetaF E J ≤ 32 * a ^ 2 * (ρB E J * r) / lamA a := by
    rw [le_div_iff₀ hΛ]; rw [div_le_iff₀ (by positivity)] at hfl; nlinarith
  have hρB : 0 < ρB E J := by
    by_contra hc; have hc := not_lt.mp hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hr.le
    have : 0 < thetaF E J * lamA a / (32 * a ^ 2) := by positivity
    linarith
  refine hmain.trans ?_
  rw [div_le_iff₀ hr]
  have hP : 0 ≤ 3200 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * Real.exp (gammaK * a) := by positivity
  calc _ ≤ 3200 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * thetaF E J * Real.exp (gammaK * a) := hX
    _ = (3200 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * Real.exp (gammaK * a)) * thetaF E J := by ring
    _ ≤ (3200 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * Real.exp (gammaK * a)) *
          (32 * a ^ 2 * (ρB E J * r) / lamA a) := mul_le_mul_of_nonneg_left hflr hP
    _ = 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 * Real.exp (-(gammaK * a)) *
          (ρB E J * r) := by
        rw [hΛe]
        have hq := Real.exp_pos (gammaK * a)
        have hq' : Real.exp (-(gammaK * a)) = (Real.exp (gammaK * a))⁻¹ := Real.exp_neg _
        rw [hq']; field_simp; ring
    _ ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 * Real.exp (-(gammaK * a)) *
          (rhoV a E J + ρB E J) * r := by
        have hc : 0 ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 * Real.exp (-(gammaK * a)) * r := by
          positivity
        nlinarith [mul_le_mul_of_nonneg_left (show ρB E J ≤ rhoV a E J + ρB E J by linarith) hc]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSigma_le_B_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSigma_le_B_low

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoGe2_le_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoGe2_le_low

end FormalResearch.ModularBootstrap.Spin.SpinZ
