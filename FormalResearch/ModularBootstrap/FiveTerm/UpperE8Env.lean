module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8vi

/-!
# FIVE-U package E8, part 7: the envelope `(i)`, uniform version of Paper I's Lemma G

Paper I's `airyWindowProd_bound` has an existential constant depending on the particular sites and widths.  `E8 (i)`
needs a constant uniform in `(P, c, d)`; the proof of Paper I is parametrised here by the constants of
`AiryProdTailHypothesis` (the helper lemmas of `Upper/Window/Product.lean` that are `private` there are repeated verbatim).

* `airyProdTail_norm_le_unif`: `‖tail(u)‖ ≤ C(C_H, c_0)` off the `c_0 gap_k` discs, for **all** sites/widths satisfying the hypothesis
  with constant `C_H`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.Upper.Window

open FormalResearch.Special

private lemma airyProdFactor_sub_one_eq (uSite epsU : ℕ → ℝ) (k : ℕ) {u : ℂ}
    (hu : u ≠ (airyZero k : ℂ)) :
    airyProdFactor uSite epsU k u - 1 =
      2 * ((airyZero k - uSite k : ℝ) : ℂ) / (u - (airyZero k : ℂ)) +
      (((airyZero k - uSite k : ℝ) : ℂ) ^ 2 + (epsU k : ℂ) ^ 2) / (u - (airyZero k : ℂ)) ^ 2 := by
  unfold airyProdFactor
  have hne : u - (airyZero k : ℂ) ≠ 0 := sub_ne_zero.mpr hu
  have heq : u - (uSite k : ℂ) = (u - (airyZero k : ℂ)) + ((airyZero k - uSite k : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq]
  field_simp [hne]
  push_cast
  ring

private lemma norm_airyProdFactor_sub_one_le (uSite epsU : ℕ → ℝ) (k : ℕ) {u : ℂ}
    (hu : u ≠ (airyZero k : ℂ)) :
    ‖airyProdFactor uSite epsU k u - 1‖ ≤
      2 * |airyZero k - uSite k| / ‖u - (airyZero k : ℂ)‖ +
      (|airyZero k - uSite k| ^ 2 + |epsU k| ^ 2) / ‖u - (airyZero k : ℂ)‖ ^ 2 := by
  rw [airyProdFactor_sub_one_eq uSite epsU k hu]
  refine (norm_add_le _ _).trans ?_
  gcongr
  · rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_div, norm_pow]
    gcongr
    exact (norm_add_le _ _).trans (by
      rw [norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs])


/-- On each closed disc $\overline{D_n} = \overline{B}(a_n, \mathrm{gap}_n / 4)$ ($n \ge 1$),
$e(u) = \exp(-(4/3) \operatorname{Re} u^{3/2})$ satisfies $1 \le e(u) \le C_e$ with $C_e$ absolute. -/
private lemma airyEnv_on_gap_disc_bounds :
    ∃ C_e > 0, ∀ n : ℕ, 1 ≤ n → ∀ u : ℂ, ‖u - (airyZero n : ℂ)‖ ≤ airyGap n / 4 →
      1 ≤ airyEnv u ∧ airyEnv u ≤ C_e := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hgap⟩ := airyGap_bounds_exists
  set B := (3 / 2 : ℝ) * c₂ + 2 * (c₂ / 8) ^ 3
  refine ⟨Real.exp (4 / 3 * B), Real.exp_pos _, fun n hn u hu => ?_⟩
  have h_gap_bd : airyGap n ≤ c₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := (hgap n hn).2
  have hx_lb : 1 ≤ -u.re := by
    have ha1 : (233 / 100 : ℝ) < -airyZero 1 := by linarith [airyZero_one.2]
    have han : (233 / 100 : ℝ) < -airyZero n := by
      rcases hn.eq_or_lt with rfl | h1n
      · exact ha1
      · linarith [airyZero_lt_of_lt le_rfl h1n]
    have hre : u.re - airyZero n ≤ airyGap n / 4 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).2
    have hgap_ub : airyGap n / 4 ≤ 1 := by
      rcases hn.eq_or_lt with rfl | hn2
      · unfold airyGap
        have h1 := airyZero_one.2
        have h2 := airyZero_two.1
        linarith
      · have hg := (airyZero_gap_bounds hn2).2
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hpow : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        have hgap1 : airyGap n ≤ 2.05 := by unfold airyGap; nlinarith
        linarith
    linarith
  have hx_ub : -u.re ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hre : -(airyGap n / 4) ≤ u.re - airyZero n := (abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).1
    rcases hn.eq_or_lt with rfl | hn2
    · simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have h1 := airyZero_one.1
      have h2 := airyZero_two.1
      unfold airyGap at hre
      linarith
    · have han_ub := (airyZero_abs_bounds hn2).2
      have hgap2 : airyGap n ≤ 2.05 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := (airyZero_gap_bounds hn2).2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpow_le : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have hgap3 : airyGap n ≤ 2.05 * (n : ℝ) ^ (2 / 3 : ℝ) :=
        hgap2.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
      unfold airyGap at hgap3 hre
      linarith
  set x := -u.re
  set y := u.im
  set α := airySqrtRe u
  set β := (u ^ (1 / 2 : ℂ)).im
  have h1 := airySqrtRe_sq_sub u
  have h2 := airySqrtRe_mul_im u
  dsimp [airySqrtRe] at h1 h2
  have hα_nn : 0 ≤ α := cpow_half_re_nonneg u
  have hα2 : α ^ 2 - β ^ 2 = -x := by
    change (u ^ (1 / 2 : ℂ)).re ^ 2 - (u ^ (1 / 2 : ℂ)).im ^ 2 = -(-u.re)
    rw [neg_neg]; exact h1
  have hβ2 : x ≤ β ^ 2 := by linarith [sq_nonneg α]
  have h_re_cube : (u ^ (3 / 2 : ℂ)).re = α * (α ^ 2 - 3 * β ^ 2) := by
    rw [← cpow_half_cube, re_cube]
    change (u ^ (1 / 2 : ℂ)).re ^ 3 - 3 * (u ^ (1 / 2 : ℂ)).re * (u ^ (1 / 2 : ℂ)).im ^ 2 =
      (u ^ (1 / 2 : ℂ)).re * ((u ^ (1 / 2 : ℂ)).re ^ 2 - 3 * (u ^ (1 / 2 : ℂ)).im ^ 2)
    ring
  have h_re_nonpos : (u ^ (3 / 2 : ℂ)).re ≤ 0 := by
    rw [h_re_cube]
    have : α ^ 2 - 3 * β ^ 2 ≤ 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    exact mul_nonpos_of_nonneg_of_nonpos hα_nn this
  have h_env_ge : 1 ≤ airyEnv u := by
    unfold airyEnv; exact Real.one_le_exp (by linarith)
  have h_im_le : |y| ≤ airyGap n / 4 := by
    have := (Complex.abs_im_le_norm (u - (airyZero n : ℂ))).trans hu
    simpa [y] using this
  have h_sqrt_x : √x ≤ |β| := by
    rw [← Real.sqrt_sq (abs_nonneg β), sq_abs]
    exact Real.sqrt_le_sqrt hβ2
  have h_sqrt_x_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have h_α_le : α ≤ |y| / (2 * √x) := by
    have h2ab : 2 * α * |β| = |y| := by
      have : |2 * α * β| = |y| := congrArg abs h2
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hα_nn] at this
      exact this
    rw [le_div_iff₀ (by positivity)]
    calc α * (2 * √x) ≤ α * (2 * |β|) := by gcongr
      _ = 2 * α * |β| := by ring
      _ = |y| := h2ab
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_α_rpow : α ≤ c₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) / (8 * √x) := by
    calc α ≤ |y| / (2 * √x) := h_α_le
      _ ≤ (airyGap n / 4) / (2 * √x) := by gcongr
      _ ≤ (c₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) / 4) / (2 * √x) := by gcongr
      _ = c₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) / (8 * √x) := by ring
  have h_α_sqrt : α * √x ≤ c₂ / 8 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    calc α * √x ≤ (c₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) / (8 * √x)) * √x := by gcongr
      _ = c₂ / 8 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by field_simp [h_sqrt_x_pos.ne']
  have h_sx_ub : √x ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1' := Real.sqrt_le_sqrt hx_ub
    have h4 : √(4 * (n : ℝ) ^ (2 / 3 : ℝ)) = 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_pos.le]
      norm_num
    linarith
  have h_α_ub : α ≤ c₂ / 8 := by
    have h1' : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
    have h2' : 1 ≤ √x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx_lb
    calc α ≤ c₂ * (n : ℝ) ^ (-(1 / 3 : ℝ)) / (8 * √x) := h_α_rpow
      _ ≤ c₂ * 1 / (8 * 1) := by gcongr
      _ = c₂ / 8 := by ring
  have h_cube_eq : -(u ^ (3 / 2 : ℂ)).re = 3 * α * x + 2 * α ^ 3 := by
    rw [h_re_cube, show β ^ 2 = x + α ^ 2 by linarith]
    ring
  have h_3ax : 3 * α * x ≤ (3 / 2 : ℝ) * c₂ := by
    have hx_sq : x = √x * √x := (Real.mul_self_sqrt (by linarith)).symm
    have hmul : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    calc 3 * α * x = 3 * (α * √x) * √x := by (conv_lhs => rw [hx_sq]); ring
      _ ≤ 3 * (c₂ / 8 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (2 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = (3 / 4 : ℝ) * c₂ * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = (3 / 4 : ℝ) * c₂ := by rw [hmul, mul_one]
      _ ≤ (3 / 2 : ℝ) * c₂ := by linarith
  have h_2a3 : 2 * α ^ 3 ≤ 2 * (c₂ / 8) ^ 3 := by
    gcongr
  have h_env_le : airyEnv u ≤ Real.exp (4 / 3 * B) := by
    unfold airyEnv
    refine Real.exp_le_exp.mpr ?_
    have : -(4 / 3 : ℝ) * (u ^ (3 / 2 : ℂ)).re = 4 / 3 * (3 * α * x + 2 * α ^ 3) := by
      rw [← h_cube_eq]; ring
    rw [this]
    dsimp [B]
    linarith
  exact ⟨h_env_ge, h_env_le⟩

private lemma gap_disc_disjoint {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hkn : k ≠ n) :
    airyGap k / 4 + airyGap n / 4 < |airyZero k - airyZero n| := by
  have h_ordered : ∀ a b : ℕ, 1 ≤ a → a < b →
      airyGap a / 4 + airyGap b / 4 < airyZero a - airyZero b := by
    intro a b ha hab
    have hba : airyZero b ≤ airyZero (a + 1) := by
      rcases eq_or_lt_of_le (by omega : a + 1 ≤ b) with rfl | hlt
      · exact le_rfl
      · exact (airyZero_lt_of_lt (by omega) hlt).le
    have hgap_a : airyGap a ≤ airyZero a - airyZero b := by unfold airyGap; linarith
    rcases ha.eq_or_lt with rfl | ha2
    · have hg1 : airyGap 1 ≤ 251 / 100 := by
        unfold airyGap; linarith [airyZero_one.2, airyZero_two.1]
      have h12 : 165 / 100 ≤ airyGap 1 := by
        unfold airyGap; linarith [airyZero_one.1, airyZero_two.2]
      have hb2 : 2 ≤ b := by omega
      have hgb : airyGap b ≤ (41 / 20 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have h1 : airyGap b ≤ (41 / 20 : ℝ) * (b : ℝ) ^ (-(1 / 3 : ℝ)) := by
          unfold airyGap; linarith [(airyZero_gap_bounds hb2).2]
        have hpow : (b : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hb2) (by norm_num)
        linarith
      have h2pow : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / 5 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        norm_num
      linarith
    · have hga : (9 / 5 : ℝ) * ((a : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ airyGap a := by
        unfold airyGap; linarith [(airyZero_gap_bounds ha2).1]
      have hgb : airyGap b ≤ (41 / 20 : ℝ) * (b : ℝ) ^ (-(1 / 3 : ℝ)) := by
        unfold airyGap; linarith [(airyZero_gap_bounds (by omega : 2 ≤ b)).2]
      have hpow : (b : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ((a : ℝ) + 1) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : a + 1 ≤ b)) (by norm_num)
      have hgb' : airyGap b ≤ (41 / 20 : ℝ) * ((a : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by linarith
      have hgab : airyGap b ≤ (41 / 36 : ℝ) * airyGap a := by linarith
      have hga_pos := airyGap_pos ha
      linarith
  rcases lt_or_gt_of_ne hkn with hlt | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr (airyZero_lt_of_lt hk hlt).le)]
    exact h_ordered k n hk hlt
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (airyZero_lt_of_lt hn hgt).le), add_comm]
    exact h_ordered n k hn hgt


/-- For $u \in \mathbb{C}$ outside the $c_0\,\mathrm{gap}_k$-discs, $\|P(u)\| \le C(c_0)$. -/
lemma airyProdTail_norm_le_unif (f : ℕ) {C_H : ℝ} (hC_H : 0 < C_H) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ (uSite epsU : ℕ → ℝ), (∀ k : ℕ, f < k → |uSite k - uWKB k| ≤ C_H * (k : ℝ) ^ (-(4 / 3 : ℝ)) ∧
      |epsU k| ≤ C_H * (k : ℝ) ^ (-(1 / 3 : ℝ))) →
    ∀ u : ℂ, (∀ k : ℕ, 1 ≤ k → c₀ * airyGap k ≤ ‖u - (airyZero k : ℂ)‖) →
      ‖airyProdTail f uSite epsU u‖ ≤ C := by
  obtain ⟨K_sum, hK_sum, hsum_lem⟩ := airyGap_kernel_sum hc₀
  obtain ⟨C_Z, hC_Z, hZ_bd⟩ := deltaWKB_le_exists
  obtain ⟨c₁, _, hc₁, _, hgap⟩ := airyGap_bounds_exists
  set Z₂ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  have hZ₂ : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using this
  have hZ₂_nn : 0 ≤ Z₂ := tsum_nonneg fun _ => by positivity
  set M_H := (C_H + C_Z) / c₁
  set C_eps := C_H / c₁
  set B := 2 * M_H * √(K_sum * Z₂) + (M_H ^ 2 + C_eps ^ 2) * K_sum
  refine ⟨Real.exp B, Real.exp_pos _, fun uSite epsU hH_bd u hu => ?_⟩
  have hH : AiryProdTailHypothesis f uSite epsU := ⟨C_H, hC_H, hH_bd⟩
  have hu_ne : ∀ k : ℕ, f < k → u ≠ (airyZero k : ℂ) := fun k hk h => by
    have := hu k (by omega)
    rw [h, sub_self, norm_zero] at this
    linarith [mul_pos hc₀ (airyGap_pos (by omega : 1 ≤ k))]
  have hp := hasProd_airyProdTail hH hu_ne
  have hnorm_tend : Tendsto (fun s : Finset ℕ => ‖∏ m ∈ s, airyProdFactor uSite epsU (f + 1 + m) u‖)
      atTop (𝓝 ‖airyProdTail f uSite epsU u‖) :=
    continuous_norm.continuousAt.tendsto.comp hp
  obtain ⟨hker_sum, hker_le⟩ := hsum_lem u hu
  refine le_of_tendsto hnorm_tend (Eventually.of_forall fun s => ?_)
  rw [norm_prod]
  have hfac_bd : ∀ m : ℕ,
      ‖airyProdFactor uSite epsU (f + 1 + m) u‖ ≤
        Real.exp (2 * M_H * (airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖) *
            (1 / ((f + 1 + m : ℕ) : ℝ)) +
          (M_H ^ 2 + C_eps ^ 2) *
            (airyGap (f + 1 + m) ^ 2 / ‖u - (airyZero (f + 1 + m) : ℂ)‖ ^ 2)) := by
    intro m
    set k := f + 1 + m
    have hk1 : 1 ≤ k := by omega
    have hfk : f < k := by omega
    have hnorm := norm_airyProdFactor_sub_one_le uSite epsU k (hu_ne k hfk)
    have htri : ‖airyProdFactor uSite epsU k u‖ ≤ 1 + ‖airyProdFactor uSite epsU k u - 1‖ := by
      have := norm_add_le (1 : ℂ) (airyProdFactor uSite epsU k u - 1)
      simpa using this
    obtain ⟨h_u, h_e⟩ := hH_bd k hfk
    have h_δ := hZ_bd k hk1
    have hgap_k := (hgap k hk1).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_rpow : (k : ℝ) ^ (-(4 / 3 : ℝ)) = (k : ℝ) ^ (-(1 / 3 : ℝ)) / k := by
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos]; congr 2; norm_num
    have h_diff : |airyZero k - uSite k| ≤ M_H * airyGap k / k := by
      have htri2 : |airyZero k - uSite k| ≤ |airyZero k - uWKB k| + |uSite k - uWKB k| := by
        have : airyZero k - uSite k = (airyZero k - uWKB k) - (uSite k - uWKB k) := by ring
        rw [this]; exact abs_sub _ _
      have h1 : |airyZero k - uSite k| ≤ (C_H + C_Z) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
        have : |airyZero k - uWKB k| ≤ C_Z * (k : ℝ) ^ (-(4 / 3 : ℝ)) := h_δ
        linarith
      rw [hk_rpow] at h1
      calc |airyZero k - uSite k| ≤ (C_H + C_Z) * ((k : ℝ) ^ (-(1 / 3 : ℝ)) / k) := h1
        _ = M_H * (c₁ * (k : ℝ) ^ (-(1 / 3 : ℝ))) / k := by dsimp [M_H]; field_simp [hc₁.ne']
        _ ≤ M_H * airyGap k / k := by gcongr
    have h_eps : |epsU k| ≤ C_eps * airyGap k := by
      calc |epsU k| ≤ C_H * (k : ℝ) ^ (-(1 / 3 : ℝ)) := h_e
        _ = C_eps * (c₁ * (k : ℝ) ^ (-(1 / 3 : ℝ))) := by dsimp [C_eps]; field_simp [hc₁.ne']
        _ ≤ C_eps * airyGap k := by gcongr
    have h_abs1 : 2 * |airyZero k - uSite k| / ‖u - (airyZero k : ℂ)‖ ≤
        2 * M_H * (airyGap k / ‖u - (airyZero k : ℂ)‖) * (1 / (k : ℝ)) := by
      calc 2 * |airyZero k - uSite k| / ‖u - (airyZero k : ℂ)‖
          ≤ 2 * (M_H * airyGap k / k) / ‖u - (airyZero k : ℂ)‖ := by gcongr
        _ = 2 * M_H * (airyGap k / ‖u - (airyZero k : ℂ)‖) * (1 / (k : ℝ)) := by ring
    have h_abs2 : (|airyZero k - uSite k| ^ 2 + |epsU k| ^ 2) / ‖u - (airyZero k : ℂ)‖ ^ 2 ≤
        (M_H ^ 2 + C_eps ^ 2) * (airyGap k ^ 2 / ‖u - (airyZero k : ℂ)‖ ^ 2) := by
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have h_diff2 : |airyZero k - uSite k| ≤ M_H * airyGap k := by
        calc |airyZero k - uSite k| ≤ M_H * airyGap k / k := h_diff
          _ ≤ M_H * airyGap k / 1 := by gcongr; exact mul_nonneg (by positivity) (airyGap_pos hk1).le
          _ = M_H * airyGap k := div_one _
      have hs1 := pow_le_pow_left₀ (abs_nonneg _) h_diff2 2
      have hs2 := pow_le_pow_left₀ (abs_nonneg _) h_eps 2
      rw [mul_pow] at hs1 hs2
      calc (|airyZero k - uSite k| ^ 2 + |epsU k| ^ 2) / ‖u - (airyZero k : ℂ)‖ ^ 2
          ≤ ((M_H * airyGap k) ^ 2 + (C_eps * airyGap k) ^ 2) / ‖u - (airyZero k : ℂ)‖ ^ 2 := by gcongr
        _ = (M_H ^ 2 + C_eps ^ 2) * (airyGap k ^ 2 / ‖u - (airyZero k : ℂ)‖ ^ 2) := by ring
    exact (htri.trans (by linarith [hnorm, h_abs1, h_abs2])).trans (Real.add_one_le_exp _)
  have hprod_le : ∏ m ∈ s, ‖airyProdFactor uSite epsU (f + 1 + m) u‖ ≤
      Real.exp (∑ m ∈ s, (2 * M_H * (airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖) *
          (1 / ((f + 1 + m : ℕ) : ℝ)) +
        (M_H ^ 2 + C_eps ^ 2) * (airyGap (f + 1 + m) ^ 2 / ‖u - (airyZero (f + 1 + m) : ℂ)‖ ^ 2))) := by
    calc ∏ m ∈ s, ‖airyProdFactor uSite epsU (f + 1 + m) u‖
        ≤ ∏ m ∈ s, Real.exp _ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun m _ => hfac_bd m)
      _ = Real.exp _ := (Real.exp_sum s _).symm
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  set S_ker := ∑ m ∈ s, airyGap (f + 1 + m) ^ 2 / ‖u - (airyZero (f + 1 + m) : ℂ)‖ ^ 2
  have hS_ker_le : S_ker ≤ K_sum := by
    have hinj : Set.InjOn (fun m : ℕ => f + m) s := fun a _ b _ h => Nat.add_left_cancel h
    have hsub_sum : S_ker = ∑ j ∈ s.image (fun m => f + m),
        airyGap (j + 1) ^ 2 / ‖u - (airyZero (j + 1) : ℂ)‖ ^ 2 := by
      dsimp [S_ker]; rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m _ => by
        rw [show f + m + 1 = f + 1 + m by ring]
    rw [hsub_sum]
    exact (hker_sum.sum_le_tsum _ fun _ _ => by positivity).trans hker_le
  have hS_inv_le : ∑ m ∈ s, (1 / ((f + 1 + m : ℕ) : ℝ)) ^ 2 ≤ Z₂ := by
    have hinj : Set.InjOn (fun m : ℕ => f + m) s := fun a _ b _ h => Nat.add_left_cancel h
    have hsub_sum : ∑ m ∈ s, (1 / ((f + 1 + m : ℕ) : ℝ)) ^ 2 =
        ∑ j ∈ s.image (fun m => f + m), 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m _ => by push_cast; rw [one_div, one_div, inv_pow]; congr 1; ring
    rw [hsub_sum]
    exact hZ₂.sum_le_tsum _ fun _ _ => by positivity
  have hcs : ∑ m ∈ s, 2 * M_H * (airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖) *
      (1 / ((f + 1 + m : ℕ) : ℝ)) ≤ 2 * M_H * √(K_sum * Z₂) := by
    have h1 : ∑ m ∈ s, 2 * M_H * (airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖) *
        (1 / ((f + 1 + m : ℕ) : ℝ)) =
        2 * M_H * ∑ m ∈ s, (airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖) *
          (1 / ((f + 1 + m : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun m => airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖)
      (fun m => 1 / ((f + 1 + m : ℕ) : ℝ))
    have hsq_ker : ∑ m ∈ s, (airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖) ^ 2 = S_ker := by
      refine Finset.sum_congr rfl fun m _ => by rw [div_pow]
    rw [hsq_ker] at hcs0
    have hsqrt := Real.sqrt_le_sqrt hcs0
    have hnn : 0 ≤ ∑ m ∈ s, (airyGap (f + 1 + m) / ‖u - (airyZero (f + 1 + m) : ℂ)‖) *
        (1 / ((f + 1 + m : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun m _ => mul_nonneg (div_nonneg (airyGap_pos (by omega)).le (norm_nonneg _)) (by positivity)
    rw [Real.sqrt_sq hnn] at hsqrt
    have hprod_le2 : S_ker * ∑ m ∈ s, (1 / ((f + 1 + m : ℕ) : ℝ)) ^ 2 ≤ K_sum * Z₂ :=
      mul_le_mul hS_ker_le hS_inv_le (Finset.sum_nonneg fun _ _ => by positivity) hK_sum.le
    exact mul_le_mul_of_nonneg_left (hsqrt.trans (Real.sqrt_le_sqrt hprod_le2)) (by positivity)
  have h2 : (M_H ^ 2 + C_eps ^ 2) * S_ker ≤ (M_H ^ 2 + C_eps ^ 2) * K_sum :=
    mul_le_mul_of_nonneg_left hS_ker_le (by positivity)
  linarith


/-- **Uniform growth bound for `W^{(f)}`** (parametrised version of `airyWindowProd_bound`): the constant depends only on
`f, C_H` and the ratio constant. -/
theorem airyWindowProd_bound_unif (f : ℕ) (hf : 1 ≤ f) {C_H : ℝ} (hC_H : 0 < C_H) (UF : Set ℝ) {C_rat : ℝ}
    (hC_rat : 0 < C_rat)
    (hrat_bd : ∀ uF ∈ UF, ∀ u : ℂ, (∀ k : ℕ, 1 ≤ k → (1 / 4 : ℝ) * airyGap k ≤ ‖u - (airyZero k : ℂ)‖) →
      ‖(u - (uF : ℂ)) / (∏ k ∈ Finset.Icc 1 f, (u - (airyZero k : ℂ)) ^ 2)‖ ≤
        C_rat * (1 + ‖u‖) ^ (1 - 2 * (f : ℝ))) :
    ∃ C > 0, ∀ uF ∈ UF, ∀ (uSite epsU : ℕ → ℝ), (∀ k : ℕ, f < k → |uSite k - uWKB k| ≤ C_H * (k : ℝ) ^ (-(4 / 3 : ℝ)) ∧
      |epsU k| ≤ C_H * (k : ℝ) ^ (-(1 / 3 : ℝ))) → ∀ u : ℂ, ‖airyWindowProd f uF uSite epsU u‖ ≤
      C * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv u := by
  obtain ⟨C_tail, hC_tail, htail_all⟩ := airyProdTail_norm_le_unif f hC_H (c₀ := 1 / 4) (by norm_num)
  obtain ⟨C_env, hC_env, henv_disc⟩ := airyEnv_on_gap_disc_bounds
  set C_out := 9 * C_rat * C_tail
  have hC_out : 0 < C_out := by positivity
  have h_out : ∀ uF ∈ UF, ∀ (uSite epsU : ℕ → ℝ), (∀ k : ℕ, f < k → |uSite k - uWKB k| ≤ C_H * (k : ℝ) ^ (-(4 / 3 : ℝ)) ∧
      |epsU k| ≤ C_H * (k : ℝ) ^ (-(1 / 3 : ℝ))) → ∀ u : ℂ, (∀ k : ℕ, 1 ≤ k → airyGap k / 4 ≤ ‖u - (airyZero k : ℂ)‖) →
      ‖airyWindowProd f uF uSite epsU u‖ ≤
        C_out * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv u := by
    intro uF huF uSite epsU hHbd u hu
    have hu' : ∀ k : ℕ, 1 ≤ k → (1 / 4 : ℝ) * airyGap k ≤ ‖u - (airyZero k : ℂ)‖ := fun k hk => by
      linarith [hu k hk]
    have hu_ne : ∀ k : ℕ, 1 ≤ k → u ≠ (airyZero k : ℂ) := fun k hk h => by
      have := hu k hk
      rw [h, sub_self, norm_zero] at this
      linarith [airyGap_pos hk]
    rw [airyWindowProd_eq_of_ne f uF uSite epsU hu_ne]
    have hai := airyAiC_norm_sq_le u
    have hrat := hrat_bd uF huF u hu'
    have htail := htail_all uSite epsU hHbd u hu'
    have h1u : 0 < 1 + ‖u‖ := by positivity
    have henv_nn : 0 ≤ airyEnv u := (airyEnv_pos u).le
    have h_eq : -airyAiC u ^ 2 * (u - (uF : ℂ)) /
        (∏ k ∈ Finset.Icc 1 f, (u - (airyZero k : ℂ)) ^ 2) * airyProdTail f uSite epsU u =
        (-airyAiC u ^ 2) * ((u - (uF : ℂ)) / ∏ k ∈ Finset.Icc 1 f, (u - (airyZero k : ℂ)) ^ 2) *
          airyProdTail f uSite epsU u := by ring
    rw [h_eq, norm_mul, norm_mul, norm_neg, norm_pow]
    have hrpow : (1 + ‖u‖) ^ (-(1 / 2 : ℝ)) * (1 + ‖u‖) ^ (1 - 2 * (f : ℝ)) =
        (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) := by
      rw [← Real.rpow_add h1u]
      congr 1; ring
    calc ‖airyAiC u‖ ^ 2 * ‖(u - (uF : ℂ)) / ∏ k ∈ Finset.Icc 1 f, (u - (airyZero k : ℂ)) ^ 2‖ *
          ‖airyProdTail f uSite epsU u‖
        ≤ (9 * (1 + ‖u‖) ^ (-(1 / 2 : ℝ)) * airyEnv u) *
            (C_rat * (1 + ‖u‖) ^ (1 - 2 * (f : ℝ))) * C_tail := by
          gcongr
      _ = C_out * ((1 + ‖u‖) ^ (-(1 / 2 : ℝ)) * (1 + ‖u‖) ^ (1 - 2 * (f : ℝ))) * airyEnv u := by
          dsimp [C_out]; ring
      _ = C_out * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv u := by rw [hrpow]
  set C := (3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) * C_env * C_out
  refine ⟨C, by positivity, fun uF huF uSite epsU hHbd u => ?_⟩
  have hH : AiryProdTailHypothesis f uSite epsU := ⟨C_H, hC_H, hHbd⟩
  by_cases hu : ∀ k : ℕ, 1 ≤ k → airyGap k / 4 ≤ ‖u - (airyZero k : ℂ)‖
  · refine (h_out uF huF uSite epsU hHbd u hu).trans ?_
    have h13 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) := by
      refine Real.one_le_rpow (by norm_num) ?_
      have : (1 : ℝ) ≤ f := by exact_mod_cast hf
      linarith
    have h1e : 1 ≤ C_env := by
      have := henv_disc 1 le_rfl (airyZero 1 : ℂ)
        (by rw [sub_self, norm_zero]; exact div_nonneg (airyGap_pos le_rfl).le (by norm_num))
      linarith [this.1, this.2]
    have hle : C_out ≤ C := by
      dsimp [C]
      calc C_out = 1 * 1 * C_out := by ring
        _ ≤ (3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) * C_env * C_out := by gcongr
    gcongr
    exact (airyEnv_pos u).le
  · push Not at hu
    obtain ⟨n, hn, hu_in⟩ := hu
    set r := airyGap n / 4
    have hr_pos : 0 < r := by dsimp [r]; linarith [airyGap_pos hn]
    have hdiff_W := airyWindowProd_differentiable f hf uF uSite epsU hH
    have hdc : DiffContOnCl ℂ (airyWindowProd f uF uSite epsU) (ball (airyZero n : ℂ) r) :=
      hdiff_W.differentiableOn.diffContOnCl
    have hfr_out : ∀ w ∈ frontier (ball (airyZero n : ℂ) r),
        ∀ k : ℕ, 1 ≤ k → airyGap k / 4 ≤ ‖w - (airyZero k : ℂ)‖ := by
      intro w hw k hk
      rw [frontier_ball (airyZero n : ℂ) hr_pos.ne'] at hw
      have hwn : ‖w - (airyZero n : ℂ)‖ = r := mem_sphere_iff_norm.mp hw
      by_cases hkn : k = n
      · subst hkn; exact hwn.ge
      · have hdisj := gap_disc_disjoint hk hn hkn
        have h_ak : ‖(airyZero k : ℂ) - (airyZero n : ℂ)‖ ≤ ‖w - (airyZero k : ℂ)‖ + ‖w - (airyZero n : ℂ)‖ := by
          have := norm_add_le ((airyZero k : ℂ) - w) (w - (airyZero n : ℂ))
          rw [sub_add_sub_cancel, norm_sub_rev (airyZero k : ℂ) w] at this
          exact this
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hwn] at h_ak
        dsimp [r] at h_ak
        linarith
    have hgap_le_4 : airyGap n ≤ 4 := by
      rcases hn.eq_or_lt with rfl | hn2
      · unfold airyGap; linarith [airyZero_one.2, airyZero_two.1]
      · have hg : airyGap n ≤ (41 / 20 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          unfold airyGap; linarith [(airyZero_gap_bounds hn2).2]
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hpow : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        linarith
    have hbd_fr : ∀ w ∈ frontier (ball (airyZero n : ℂ) r),
        ‖airyWindowProd f uF uSite epsU w‖ ≤ C * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv u := by
      intro w hw
      have h_w_out := h_out uF huF uSite epsU hHbd w (hfr_out w hw)
      rw [frontier_ball (airyZero n : ℂ) hr_pos.ne'] at hw
      have hwn : ‖w - (airyZero n : ℂ)‖ = r := mem_sphere_iff_norm.mp hw
      have henv_w := (henv_disc n hn w hwn.le).2
      have henv_u := (henv_disc n hn u hu_in.le).1
      have hnorm_uw : 1 + ‖u‖ ≤ 3 * (1 + ‖w‖) := by
        have h1 : ‖u - w‖ ≤ ‖u - (airyZero n : ℂ)‖ + ‖w - (airyZero n : ℂ)‖ := by
          have := norm_sub_le (u - (airyZero n : ℂ)) (w - (airyZero n : ℂ))
          simpa [sub_sub_sub_cancel_right] using this
        have h2 : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := by
          have := norm_add_le w (u - w)
          simpa [add_sub_cancel] using this
        have h_r2 : 2 * r ≤ 2 := by dsimp [r]; linarith
        linarith [norm_nonneg w]
      have h_exp_pos : 0 < 2 * (f : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ f := by exact_mod_cast hf
        linarith
      have hrpow_le : (1 + ‖w‖) ^ (-((2 * (f : ℝ) - 1 / 2))) ≤
          (3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) := by
        have h1w : 0 < 1 + ‖w‖ := by positivity
        have h1u : 0 < 1 + ‖u‖ := by positivity
        have hpow := Real.rpow_le_rpow_of_nonpos h1u hnorm_uw (neg_nonpos.mpr h_exp_pos.le)
        rw [Real.mul_rpow (by norm_num) h1w.le, Real.rpow_neg (by norm_num)] at hpow
        have h3pos : 0 < (3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) := by positivity
        calc (1 + ‖w‖) ^ (-((2 * (f : ℝ) - 1 / 2)))
            = (3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) *
                (((3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2))⁻¹ * (1 + ‖w‖) ^ (-((2 * (f : ℝ) - 1 / 2)))) := by
              field_simp [h3pos.ne']
          _ ≤ (3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) := by
              gcongr
      calc ‖airyWindowProd f uF uSite epsU w‖
          ≤ C_out * (1 + ‖w‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv w := h_w_out
        _ ≤ C_out * ((3 : ℝ) ^ (2 * (f : ℝ) - 1 / 2) * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2)))) *
              (C_env * airyEnv u) := by
            have henv_w_nn : 0 ≤ airyEnv w := (airyEnv_pos w).le
            have henv_le_mul : airyEnv w ≤ C_env * airyEnv u := by
              calc airyEnv w ≤ C_env := henv_w
                _ = C_env * 1 := (mul_one C_env).symm
                _ ≤ C_env * airyEnv u := mul_le_mul_of_nonneg_left henv_u hC_env.le
            gcongr
        _ = C * (1 + ‖u‖) ^ (-((2 * (f : ℝ) - 1 / 2))) * airyEnv u := by dsimp [C]; ring
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hbd_fr
      (subset_closure (mem_ball_iff_norm.mpr hu_in))


end FormalResearch.ModularBootstrap.Upper.Window
