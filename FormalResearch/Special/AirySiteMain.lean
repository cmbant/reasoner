module

public import FormalResearch.Special.AiryZeroSecondOrder
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipMatch

/-!
# The main term of the Airy site curve and the node defects `e_k` (FIVE-U, package U-Ai, part 1)

Source: `constant_term_slit_strip.tex`, the Airy-phase interpolation `a(t)` of the tapered sites
(`cts:Mc-scales`, C11 (1); derivative bounds in C12, C13 (2)); design `FIVEU_DESIGN.md` 4.3.1.

With `u = t - 1/4`, `κ = κ_comb = (3π/2)^{2/3}`, the model site `Φ_t = ((3π/2) u)^{2/3}/κ_comb` equals `u^{2/3}`
(`airySitePhi_eq`).  The main term of the curve is the second-order Airy-zero expansion
`T^{2/3}(1 + 5/(48 T²))/κ_comb = u^{2/3} + β u^{-4/3}`, `T = (3π/2) u`, `β = 5/(48 (3π/2)²)`
(`airySiteMain`, `airySiteMain_nat`), and `e_k = |a_k|/κ_comb - airySiteMain k` is the node defect.

* `airySite_e_bounds`: for `k ≥ 1`, `|e_k| ≤ 2 k^{-10/3}` and `|e_k| ≤ k^{-1/3}/50` (`k ≥ 2`: `airyZero_second_order`; `k = 1`: the
  numerical location `a_1 ∈ (-2.35, -2.33)` and `κ_comb ∈ (2.8, 2.84)`);
* the derivatives of `airySiteMain` (`hasDerivAt_airySiteMain*`), and for `t ≥ 1` the differences with those of `Φ`
  and the lower bound `airySiteMain1 t ≥ (3/5) (t - 1/4)^{-1/3}`.

All statements are proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.Special

open FormalResearch.ModularBootstrap.FiveTerm

/-! ### Definitions -/

/-- The model site `Φ_t = ((3π/2)(t - 1/4))^{2/3}/κ_comb`, written as `(t - 1/4)^{2/3}`. -/
noncomputable def airySitePhi (t : ℝ) : ℝ := (t - 1 / 4) ^ (2 / 3 : ℝ)
noncomputable def airySitePhi1 (t : ℝ) : ℝ := 2 / 3 * (t - 1 / 4) ^ (-(1 / 3) : ℝ)
noncomputable def airySitePhi2 (t : ℝ) : ℝ := -(2 / 9) * (t - 1 / 4) ^ (-(4 / 3) : ℝ)
noncomputable def airySitePhi3 (t : ℝ) : ℝ := 8 / 27 * (t - 1 / 4) ^ (-(7 / 3) : ℝ)

/-- `β = 5/(48 (3π/2)²)`, the coefficient of the second Airy-zero correction. -/
noncomputable def airySiteBeta : ℝ := 5 / (48 * (3 * π / 2) ^ 2)

noncomputable def airySiteMain (t : ℝ) : ℝ := airySitePhi t + airySiteBeta * (t - 1 / 4) ^ (-(4 / 3) : ℝ)
noncomputable def airySiteMain1 (t : ℝ) : ℝ :=
  airySitePhi1 t - 4 / 3 * airySiteBeta * (t - 1 / 4) ^ (-(7 / 3) : ℝ)
noncomputable def airySiteMain2 (t : ℝ) : ℝ :=
  airySitePhi2 t + 28 / 9 * airySiteBeta * (t - 1 / 4) ^ (-(10 / 3) : ℝ)
noncomputable def airySiteMain3 (t : ℝ) : ℝ :=
  airySitePhi3 t - 280 / 27 * airySiteBeta * (t - 1 / 4) ^ (-(13 / 3) : ℝ)

/-- The node defect `e_k = |a_k|/κ_comb - airySiteMain k`. -/
noncomputable def airySiteE (k : ℕ) : ℝ := |airyZero k| / kappaComb - airySiteMain k

/-! ### Elementary facts -/

lemma airySiteBeta_pos : 0 < airySiteBeta := by
  unfold airySiteBeta; have := Real.pi_pos; positivity

lemma three_pi_half_bounds : 4.71 < 3 * π / 2 ∧ 3 * π / 2 < 4.725 := by
  have := Real.pi_gt_d2; have := Real.pi_lt_d2; constructor <;> linarith

lemma airySiteBeta_le : airySiteBeta ≤ 1 / 200 := by
  obtain ⟨h1, -⟩ := three_pi_half_bounds
  unfold airySiteBeta
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [h1]

lemma kappaComb_cube : kappaComb ^ 3 = (3 * π / 2) ^ 2 := by
  unfold kappaComb
  have : 0 ≤ 3 * π / 2 := by have := Real.pi_pos; positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul this]
  norm_num

lemma kappaComb_bounds : 2.8 < kappaComb ∧ kappaComb < 2.84 := by
  obtain ⟨h1, h2⟩ := three_pi_half_bounds
  have hk := kappaComb_pos
  have hc := kappaComb_cube
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 hk.le ?_
    rw [hc]; norm_num; nlinarith only [h1]
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 3
    rw [hc] at this; norm_num at this
    have h3 : (3 * π / 2) ^ 2 < 4.725 ^ 2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    norm_num at h3; linarith only [h3, this]

lemma airySitePhi_eq {t : ℝ} (ht : 1 / 4 < t) :
    airySitePhi t = (3 * π / 2 * (t - 1 / 4)) ^ (2 / 3 : ℝ) / kappaComb := by
  have hu : 0 < t - 1 / 4 := by linarith
  have hc : 0 < 3 * π / 2 := by have := Real.pi_pos; positivity
  unfold airySitePhi kappaComb
  rw [Real.mul_rpow hc.le hu.le]
  field_simp [(Real.rpow_pos_of_pos hc (2 / 3 : ℝ)).ne']

/-! ### The main term at the nodes -/

lemma airySiteMain_nat {n : ℕ} (hn : 1 ≤ n) :
    airyZeroT n ^ (2 / 3 : ℝ) * (1 + 5 / (48 * airyZeroT n ^ 2)) = kappaComb * airySiteMain n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 < (n : ℝ) - 1 / 4 := by linarith
  have hc : 0 < 3 * π / 2 := by have := Real.pi_pos; positivity
  have hT : airyZeroT n = 3 * π / 2 * ((n : ℝ) - 1 / 4) := rfl
  set u := (n : ℝ) - 1 / 4 with hu_def
  have e1 : (3 * π / 2 * u) ^ (2 / 3 : ℝ) = kappaComb * u ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow hc.le hu.le]; rfl
  have e2 : u ^ (2 / 3 : ℝ) * (u ^ 2)⁻¹ = u ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]; norm_num
  have hk := kappaComb_pos
  unfold airySiteMain airySitePhi airySiteBeta
  rw [hT, e1]
  rw [show (n : ℝ) - 1 / 4 = u from rfl]
  rw [← e2]
  field_simp

lemma airySite_e_eq {n : ℕ} (hn : 1 ≤ n) :
    airySiteE n = -(airyZero n + airyZeroT n ^ (2 / 3 : ℝ) * (1 + 5 / (48 * airyZeroT n ^ 2))) / kappaComb := by
  rw [airySiteMain_nat hn]
  have := airyZero_neg n
  have hk := kappaComb_pos
  unfold airySiteE
  rw [abs_of_neg this]
  field_simp
  ring

/-- Numerics at the first node: `|e_1| ≤ 1/50`. -/
lemma airySite_e_one : |airySiteE 1| ≤ 1 / 50 := by
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hk1, hk2⟩ := kappaComb_bounds
  obtain ⟨h1, -⟩ := three_pi_half_bounds
  have hβ := airySiteBeta_le
  have hβ0 := airySiteBeta_pos
  have hneg := airyZero_neg 1
  have hy1 : 0.82 ≤ |airyZero 1| / kappaComb ∧ |airyZero 1| / kappaComb ≤ 0.84 := by
    rw [abs_of_neg hneg]
    constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith only [ha2, hk2]
    · rw [div_le_iff₀ (by linarith)]; nlinarith only [ha2, hk1, ha1]
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  obtain ⟨hx3, hx2, hx4, -⟩ := airySO_rpow h34
  set x := (3 / 4 : ℝ) ^ (1 / 3 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos h34 _
  have hxl : 0.908 < x := by
    refine lt_of_pow_lt_pow_left₀ 3 hx0.le ?_
    rw [hx3]; norm_num
  have hxu : x < 0.91 := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 3
    rw [hx3] at this; norm_num at this
  have hm1 : airySiteMain 1 = x ^ 2 + airySiteBeta * (1 / x ^ 4) := by
    unfold airySiteMain airySitePhi
    norm_num
    rw [hx2, hx4]; simp only [one_div]
  have hm : 0.82 ≤ airySiteMain 1 ∧ airySiteMain 1 ≤ 0.84 := by
    rw [hm1]
    have hx4' : 1 / x ^ 4 ≤ 1.5 := by
      rw [div_le_iff₀ (by positivity)]
      have : (0.908 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hxl.le 4
      norm_num at this ⊢; linarith
    have hx4'' : 0 ≤ 1 / x ^ 4 := by positivity
    constructor
    · nlinarith only [hxl, mul_nonneg hβ0.le hx4'']
    · nlinarith only [hxu, hx0, mul_le_mul hβ hx4' hx4'' (by norm_num : (0 : ℝ) ≤ 1 / 200), hβ0]
  unfold airySiteE
  rw [Nat.cast_one] at *
  rw [abs_le]
  constructor <;> linarith only [hy1.1, hy1.2, hm.1, hm.2]

/-- `k^{-10/3} = k^{-1/3} k^{-3}`. -/
lemma rpow_ten_third {K : ℝ} (hK : 0 < K) :
    K ^ (-(10 / 3) : ℝ) = K ^ (-(1 / 3) : ℝ) * (K ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg hK.le, ← Real.rpow_add hK]; norm_num

/-- **Node defects.** For `k ≥ 1`: `|e_k| ≤ 2 k^{-10/3}` and `|e_k| ≤ k^{-1/3}/50`. -/
lemma airySite_e_bounds {k : ℕ} (hk : 1 ≤ k) :
    |airySiteE k| ≤ 2 * (k : ℝ) ^ (-(10 / 3) : ℝ) ∧ |airySiteE k| ≤ 1 / 50 * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · have : k = 1 := by omega
    subst this
    have := airySite_e_one
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    constructor <;> linarith
  · have hK : (2 : ℝ) ≤ k := by exact_mod_cast h2
    have hK0 : (0 : ℝ) < k := by linarith
    have hκ : 1 ≤ kappaComb := by have := kappaComb_bounds; linarith [this.1]
    have hT0 := airyZeroT_pos (by omega : 1 ≤ k)
    have hso := airyZero_second_order h2
    rw [airySite_e_eq (by omega : 1 ≤ k), abs_div, abs_neg, abs_of_pos kappaComb_pos]
    have h1 : |airyZero k + airyZeroT k ^ (2 / 3 : ℝ) * (1 + 5 / (48 * airyZeroT k ^ 2))| / kappaComb ≤
        2 * airyZeroT k ^ (-(10 / 3) : ℝ) := by
      rw [div_le_iff₀ kappaComb_pos]
      refine hso.trans ?_
      have : 0 ≤ 2 * airyZeroT k ^ (-(10 / 3) : ℝ) := by positivity
      nlinarith only [this, hκ]
    have hT3 : 3 * (k : ℝ) ≤ airyZeroT k := by
      unfold airyZeroT; obtain ⟨h, -⟩ := three_pi_half_bounds; nlinarith only [h, hK]
    have h3 : airyZeroT k ^ (-(10 / 3) : ℝ) ≤ (3 * (k : ℝ)) ^ (-(10 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hT3 (by norm_num)
    have h4 : (3 * (k : ℝ)) ^ (-(10 / 3) : ℝ) ≤ 1 / 27 * (k : ℝ) ^ (-(10 / 3) : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hK0.le]
      have : (3 : ℝ) ^ (-(10 / 3) : ℝ) ≤ 1 / 27 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : -(10 / 3 : ℝ) ≤ -(3 : ℝ))
        refine this.trans (le_of_eq ?_)
        rw [Real.rpow_neg (by norm_num)]
        norm_num
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hp : 0 < (k : ℝ) ^ (-(10 / 3) : ℝ) := Real.rpow_pos_of_pos hK0 _
    constructor
    · linarith only [h1, h3, h4, hp]
    · have h5 : (k : ℝ) ^ (-(10 / 3) : ℝ) ≤ 1 / 8 * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [rpow_ten_third hK0]
        have : ((k : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          have := pow_le_pow_left₀ (by norm_num) hK 3
          norm_num at this ⊢; linarith only [this]
        have hq : 0 < (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hK0 _
        nlinarith only [this, hq]
      nlinarith only [h1, h3, h4, h5, hp]

/-! ### Derivatives of the main term -/

lemma hasDerivAt_upow (p q : ℝ) (hq : q = p - 1) {t : ℝ} (ht : 1 / 4 < t) :
    HasDerivAt (fun t : ℝ => (t - 1 / 4) ^ p) (p * (t - 1 / 4) ^ q) t := by
  have h := (Real.hasDerivAt_rpow_const (x := t - 1 / 4) (p := p) (Or.inl (by linarith))).comp_sub_const t (1 / 4)
  rw [hq]; exact h

lemma hasDerivAt_airySitePhi {t : ℝ} (ht : 1 / 4 < t) : HasDerivAt airySitePhi (airySitePhi1 t) t := by
  have := hasDerivAt_upow (2 / 3) (-(1 / 3)) (by norm_num) ht
  exact this

lemma hasDerivAt_airySitePhi1 {t : ℝ} (ht : 1 / 4 < t) : HasDerivAt airySitePhi1 (airySitePhi2 t) t := by
  have := (hasDerivAt_upow (-(1 / 3)) (-(4 / 3)) (by norm_num) ht).const_mul (2 / 3 : ℝ)
  refine this.congr_deriv ?_
  unfold airySitePhi2; ring

lemma hasDerivAt_airySitePhi2 {t : ℝ} (ht : 1 / 4 < t) : HasDerivAt airySitePhi2 (airySitePhi3 t) t := by
  have := (hasDerivAt_upow (-(4 / 3)) (-(7 / 3)) (by norm_num) ht).const_mul (-(2 / 9) : ℝ)
  refine this.congr_deriv ?_
  unfold airySitePhi3; ring

lemma hasDerivAt_airySiteMain {t : ℝ} (ht : 1 / 4 < t) : HasDerivAt airySiteMain (airySiteMain1 t) t := by
  have := (hasDerivAt_airySitePhi ht).add
    ((hasDerivAt_upow (-(4 / 3)) (-(7 / 3)) (by norm_num) ht).const_mul airySiteBeta)
  refine this.congr_deriv ?_
  unfold airySiteMain1; ring

lemma hasDerivAt_airySiteMain1 {t : ℝ} (ht : 1 / 4 < t) : HasDerivAt airySiteMain1 (airySiteMain2 t) t := by
  have := (hasDerivAt_airySitePhi1 ht).sub
    ((hasDerivAt_upow (-(7 / 3)) (-(10 / 3)) (by norm_num) ht).const_mul (4 / 3 * airySiteBeta))
  refine this.congr_deriv ?_
  unfold airySiteMain2; ring

lemma hasDerivAt_airySiteMain2 {t : ℝ} (ht : 1 / 4 < t) : HasDerivAt airySiteMain2 (airySiteMain3 t) t := by
  have := (hasDerivAt_airySitePhi2 ht).add
    ((hasDerivAt_upow (-(10 / 3)) (-(13 / 3)) (by norm_num) ht).const_mul (28 / 9 * airySiteBeta))
  refine this.congr_deriv ?_
  unfold airySiteMain3; ring

/-! ### Size bounds on `t ≥ 1` -/

/-- Scaling of negative real powers: `a y ≤ x`, `p ∈ [0,5]` give `x^{-p} ≤ (1/a)^5 y^{-p}`. -/
lemma rpow_neg_scale {p a x y : ℝ} (hp0 : 0 ≤ p) (hp5 : p ≤ 5) (ha : 0 < a) (ha1 : a ≤ 1) (hy : 0 < y)
    (h : a * y ≤ x) : x ^ (-p) ≤ (a⁻¹) ^ 5 * y ^ (-p) := by
  have h1 : x ^ (-p) ≤ (a * y) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos ha hy) h (neg_nonpos.mpr hp0)
  rw [Real.mul_rpow ha.le hy.le] at h1
  have h2 : a ^ (-p) = (a⁻¹) ^ p := by rw [Real.rpow_neg ha.le, Real.inv_rpow ha.le]
  have h3 : (a⁻¹) ^ p ≤ (a⁻¹) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_inv_iff₀.mpr ⟨ha, ha1⟩) hp5
  have h4 : (a⁻¹) ^ (5 : ℝ) = (a⁻¹) ^ 5 := by exact_mod_cast Real.rpow_natCast (a⁻¹) 5
  rw [h2] at h1
  have hy' : 0 ≤ y ^ (-p) := (Real.rpow_pos_of_pos hy _).le
  calc _ ≤ _ := h1
    _ ≤ (a⁻¹) ^ 5 * y ^ (-p) := by rw [← h4]; exact mul_le_mul_of_nonneg_right h3 hy'

lemma upow_le {p t : ℝ} (hp0 : 0 ≤ p) (hp5 : p ≤ 5) (ht : 1 ≤ t) :
    (t - 1 / 4) ^ (-p) ≤ 32 * t ^ (-p) := by
  have := rpow_neg_scale hp0 hp5 (a := 1 / 2) (by norm_num) (by norm_num) (by linarith : 0 < t)
    (x := t - 1 / 4) (by linarith)
  norm_num at this ⊢; exact this

lemma beta_term_le {c q t : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq5 : q ≤ 5) (ht : 1 ≤ t) :
    c * airySiteBeta * (t - 1 / 4) ^ (-q) ≤ c * (32 / 200) * t ^ (-q) := by
  have h1 := upow_le hq0 hq5 ht
  have hb := airySiteBeta_le
  have hb0 := airySiteBeta_pos
  have hu : 0 ≤ (t - 1 / 4) ^ (-q) := (Real.rpow_pos_of_pos (by linarith) _).le
  have ht0 : 0 ≤ t ^ (-q) := (Real.rpow_pos_of_pos (by linarith) _).le
  calc c * airySiteBeta * (t - 1 / 4) ^ (-q) ≤ c * (1 / 200) * (32 * t ^ (-q)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hb hc) h1 hu (by positivity)
    _ = _ := by ring

lemma airySiteMain_sub_Phi {t : ℝ} (ht : 1 ≤ t) : |airySiteMain t - airySitePhi t| ≤ 1 / 6 * t ^ (-(4 / 3) : ℝ) := by
  have h := beta_term_le (c := 1) (q := 4 / 3) (t := t) (by norm_num) (by norm_num) (by norm_num) ht
  have e : airySiteMain t - airySitePhi t = airySiteBeta * (t - 1 / 4) ^ (-(4 / 3) : ℝ) := by
    unfold airySiteMain; ring
  have hu : 0 ≤ airySiteBeta * (t - 1 / 4) ^ (-(4 / 3) : ℝ) :=
    mul_nonneg airySiteBeta_pos.le (Real.rpow_pos_of_pos (by linarith) _).le
  rw [e, abs_of_nonneg hu]
  have ht0 : 0 ≤ t ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  norm_num at h; nlinarith only [h, ht0]

lemma airySiteMain1_sub_Phi1 {t : ℝ} (ht : 1 ≤ t) :
    |airySiteMain1 t - airySitePhi1 t| ≤ 1 / 4 * t ^ (-(7 / 3) : ℝ) := by
  have h := beta_term_le (c := 4 / 3) (q := 7 / 3) (t := t) (by norm_num) (by norm_num) (by norm_num) ht
  have e : airySiteMain1 t - airySitePhi1 t = -(4 / 3 * airySiteBeta * (t - 1 / 4) ^ (-(7 / 3) : ℝ)) := by
    unfold airySiteMain1; ring
  have ht0 : 0 ≤ t ^ (-(7 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) airySiteBeta_pos.le)
    (Real.rpow_pos_of_pos (by linarith) _).le)]
  nlinarith only [h, ht0]

lemma airySiteMain2_sub_Phi2 {t : ℝ} (ht : 1 ≤ t) :
    |airySiteMain2 t - airySitePhi2 t| ≤ 1 / 2 * t ^ (-(10 / 3) : ℝ) := by
  have h := beta_term_le (c := 28 / 9) (q := 10 / 3) (t := t) (by norm_num) (by norm_num) (by norm_num) ht
  have e : airySiteMain2 t - airySitePhi2 t = 28 / 9 * airySiteBeta * (t - 1 / 4) ^ (-(10 / 3) : ℝ) := by
    unfold airySiteMain2; ring
  have ht0 : 0 ≤ t ^ (-(10 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  rw [e, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) airySiteBeta_pos.le)
    (Real.rpow_pos_of_pos (by linarith) _).le)]
  nlinarith only [h, ht0]

lemma airySiteMain3_sub_Phi3 {t : ℝ} (ht : 1 ≤ t) :
    |airySiteMain3 t - airySitePhi3 t| ≤ 2 * t ^ (-(13 / 3) : ℝ) := by
  have h := beta_term_le (c := 280 / 27) (q := 13 / 3) (t := t) (by norm_num) (by norm_num) (by norm_num) ht
  have e : airySiteMain3 t - airySitePhi3 t = -(280 / 27 * airySiteBeta * (t - 1 / 4) ^ (-(13 / 3) : ℝ)) := by
    unfold airySiteMain3; ring
  have ht0 : 0 ≤ t ^ (-(13 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) airySiteBeta_pos.le)
    (Real.rpow_pos_of_pos (by linarith) _).le)]
  nlinarith only [h, ht0]

lemma airySitePhi2_abs {t : ℝ} (ht : 1 ≤ t) : |airySitePhi2 t| ≤ 8 * t ^ (-(4 / 3) : ℝ) := by
  have h1 := upow_le (p := 4 / 3) (t := t) (by norm_num) (by norm_num) ht
  have hu : 0 ≤ (t - 1 / 4) ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  unfold airySitePhi2
  rw [abs_mul, abs_of_neg (by norm_num : -(2 / 9 : ℝ) < 0), abs_of_nonneg hu]
  have ht0 : 0 ≤ t ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  nlinarith only [h1, ht0]

lemma airySitePhi3_abs {t : ℝ} (ht : 1 ≤ t) : |airySitePhi3 t| ≤ 10 * t ^ (-(7 / 3) : ℝ) := by
  have h1 := upow_le (p := 7 / 3) (t := t) (by norm_num) (by norm_num) ht
  have hu : 0 ≤ (t - 1 / 4) ^ (-(7 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  unfold airySitePhi3
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 27), abs_of_nonneg hu]
  have ht0 : 0 ≤ t ^ (-(7 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith) _).le
  nlinarith only [h1, ht0]

/-- `airySiteMain1 t ≥ (3/5) (t - 1/4)^{-1/3}` for `t ≥ 1`. -/
lemma airySiteMain1_lower {t : ℝ} (ht : 1 ≤ t) :
    3 / 5 * (t - 1 / 4) ^ (-(1 / 3) : ℝ) ≤ airySiteMain1 t := by
  have hu : 3 / 4 ≤ t - 1 / 4 := by linarith
  have hu0 : 0 < t - 1 / 4 := by linarith
  set u := t - 1 / 4 with hudef
  have e : u ^ (-(7 / 3) : ℝ) = u ^ (-(1 / 3) : ℝ) * (u ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]; norm_num
  have h2 : (u ^ 2)⁻¹ ≤ 16 / 9 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith only [hu]
  have hw : 0 < u ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hb := airySiteBeta_le
  have hb0 := airySiteBeta_pos
  have h3 : airySiteBeta * (u ^ 2)⁻¹ ≤ 1 / 200 * (16 / 9) :=
    mul_le_mul hb h2 (by positivity) (by norm_num)
  unfold airySiteMain1 airySitePhi1
  rw [e]
  nlinarith only [h3, hw, mul_le_mul_of_nonneg_left h3 hw.le]

end FormalResearch.Special
