module

public import FormalResearch.ModularBootstrap.Integrality.HBRoundNumerics

/-!
# Quantitative estimates for the wide-cell repair, exterior tail (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), "Repair without introducing forbidden support":
the Hankel--Sonine exterior density is at most `(δ/2) ρ` beyond the wide cell (`hb_round_htail`), by
`min(1, z^m) ≤ z^q` and the weighted power bound, for `r` large.  Continuation of `HBRoundNumerics`.

All statements are **proved**.
-/

@[expose] public section

open Real Filter Topology Set

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap

/-- `ρ_core(t) · (a t)^{1/4} e^{-4π √(a t)} = (t/a)^{(w-1)/2}`. -/
lemma rhoLowerCore_mul_g {w : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    rhoLowerCore w a t * ((a * t) ^ (1 / 4 : ℝ) * Real.exp (-4 * π * Real.sqrt (a * t))) =
      (t / a) ^ (((w - 1 : ℕ) : ℝ) / 2) := by
  unfold rhoLowerCore
  have h1 : (a * t) ^ (-(1 / 4 : ℝ)) * (a * t) ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have h2 : Real.exp (4 * π * Real.sqrt (a * t)) * Real.exp (-4 * π * Real.sqrt (a * t)) = 1 := by
    rw [← Real.exp_add]; simp
  calc (t / a) ^ (((w - 1 : ℕ) : ℝ) / 2) * (a * t) ^ (-(1 / 4 : ℝ)) * Real.exp (4 * π * Real.sqrt (a * t)) *
        ((a * t) ^ (1 / 4 : ℝ) * Real.exp (-4 * π * Real.sqrt (a * t)))
      = (t / a) ^ (((w - 1 : ℕ) : ℝ) / 2) * ((a * t) ^ (-(1 / 4 : ℝ)) * (a * t) ^ (1 / 4 : ℝ)) *
          (Real.exp (4 * π * Real.sqrt (a * t)) * Real.exp (-4 * π * Real.sqrt (a * t))) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- **Reduction of the tail to a `t`-free inequality** (`int:hb-integer`, "Repair without introducing
forbidden support"): with `X₂ ≥ 0` the (constant) inverse term, `q ≤ m`,
`2π N (a/B₀)^e ((q/m · h/√(a B₀))^q + X₂) ≤ Δ c_v` implies, for every `t > 0`,
`2π N (t/B₀)^e (min(1, z_t^m) + X₂) ≤ Δ c_v ρ_core(t)`. -/
lemma hb_tail_reduce {w : ℕ} {a B0 h t N Δ cv X2 : ℝ} {m q : ℕ} (ha : 0 < a) (hB0 : 0 < B0)
    (hh : 0 < h) (ht : 0 < t) (hq0 : 0 < q) (hqm : q ≤ m) (hN : 0 ≤ N) (hX2 : 0 ≤ X2)
    (hbound : 2 * π * N * (a / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) *
        (((q : ℝ) / m * (h / Real.sqrt (a * B0))) ^ q + X2) ≤ Δ * cv) :
    2 * π * N * (t / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) *
        (min 1 ((2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0)) ^ m) + X2) ≤
      Δ * (cv * rhoLowerCore w a t) := by
  set e : ℝ := ((w - 1 : ℕ) : ℝ) / 2 with he
  set g : ℝ := (a * t) ^ (1 / 4 : ℝ) * Real.exp (-4 * π * Real.sqrt (a * t)) with hg
  have hg0 : 0 < g := by positivity
  have hg1 : g ≤ 1 := rpow_quarter_mul_exp_le_one _ (by positivity)
  set X1 : ℝ := min 1 ((2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0)) ^ m) with hX1
  have hX1g : X1 * g ≤ ((q : ℝ) / m * (h / Real.sqrt (a * B0))) ^ q :=
    hb_tail_pointwise ha hB0 hh ht hq0 hqm
  have hX10 : 0 ≤ X1 := le_min zero_le_one (by positivity)
  set U : ℝ := 2 * π * N * (a / B0) ^ e with hU
  have hU0 : 0 ≤ U := by positivity
  have hmain : U * (X1 + X2) * g ≤ Δ * cv := by
    have : U * (X1 + X2) * g = U * (X1 * g + X2 * g) := by ring
    rw [this]
    refine le_trans ?_ hbound
    refine mul_le_mul_of_nonneg_left ?_ hU0
    have : X2 * g ≤ X2 := by nlinarith
    linarith
  have hcore := rhoLowerCore_mul_g (w := w) ha ht
  rw [← hg] at hcore
  have htB : (t / B0) ^ e = (t / a) ^ e * (a / B0) ^ e := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have hL : 2 * π * N * (t / B0) ^ e * (X1 + X2) = (t / a) ^ e * (U * (X1 + X2)) := by
    rw [htB, hU]; ring
  rw [hL]
  have hρ : Δ * (cv * rhoLowerCore w a t) * g = (t / a) ^ e * (Δ * cv) := by
    rw [← hcore]; ring
  have hta : 0 ≤ (t / a) ^ e := by positivity
  refine le_of_mul_le_mul_right ?_ hg0
  rw [hρ]
  calc (t / a) ^ e * (U * (X1 + X2)) * g = (t / a) ^ e * (U * (X1 + X2) * g) := by ring
    _ ≤ (t / a) ^ e * (Δ * cv) := mul_le_mul_of_nonneg_left hmain hta

/-- Geometry of the Hermite--Biehler sites at scale `r = c^{1/3}`. -/
lemma hb_geom {E : ℝ} (hE : 0 ≤ E) :
    ∃ r₀ : ℝ, 4 ≤ r₀ ∧ ∀ {r B0 T : ℝ}, r₀ ≤ r → xiBar * r ^ 3 - E * r ≤ B0 → B0 ≤ T →
      T ≤ xiBar * r ^ 3 + E * r →
      r ^ 3 / 96 ≤ B0 ∧ r ^ 3 / 180 ≤ B0 ∧ T ≤ r ^ 3 ∧ E * r + 1 ≤ r ^ 3 ∧
        r ^ 3 / 47 ≤ √(r ^ 3 / 12 * B0) := by
  have hξ1 := xiBar_ge
  have hξ2 := xiBar_lt
  refine ⟨max 4 (max (16 * E / xiBar + 1) (2 * E + 2)), le_max_left _ _, ?_⟩
  intro r B0 T hr hB0lo hB0T hThi
  have hr4 : 4 ≤ r := (le_max_left _ _).trans hr
  have hrE : 16 * E / xiBar + 1 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrE2 : 2 * E + 2 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hξpos : 0 < xiBar := by linarith
  have hEr : E * r ≤ xiBar * r ^ 3 / 16 := by
    have h1 : 16 * E / xiBar ≤ r := by linarith
    have h2 : 16 * E ≤ xiBar * r := by rw [div_le_iff₀ hξpos] at h1; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  have hr3p : 0 < r ^ 3 := by positivity
  have hB96 : r ^ 3 / 96 ≤ B0 := by
    have : r ^ 3 / 90 ≤ xiBar * r ^ 3 := by nlinarith
    nlinarith
  have hB0 : r ^ 3 / 180 ≤ B0 := by linarith
  have hEr3 : E * r ≤ r ^ 3 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show E ≤ r / 2 by linarith) (sq_nonneg r)]
  refine ⟨hB96, hB0, by nlinarith, ?_, ?_⟩
  · have : 1 ≤ r ^ 3 / 2 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hr4 3]
    linarith
  · have hB00 : 0 ≤ B0 := hB0.trans' (by positivity)
    rw [Real.le_sqrt (by positivity) (mul_nonneg (by positivity) hB00)]
    have h1 : r ^ 3 / 12 * (r ^ 3 / 180) ≤ r ^ 3 / 12 * B0 := mul_le_mul_of_nonneg_left hB0 (by positivity)
    have h2 : (r ^ 3 / 47) ^ 2 ≤ r ^ 3 / 12 * (r ^ 3 / 180) := by nlinarith [sq_nonneg (r ^ 3)]
    exact h2.trans h1

lemma intL_le_one : intL ≤ 1 := by
  rw [intL_eq_arsinh]; have := arsinh_one_lt_one'; linarith

/-- The `t`-free scalar inequality of the tail: `A r⁹ e^{C₂ r²} e^{-2r³} ≤ δ-part`. -/
lemma eventually_tail_scalar {Q : ℝ} (hQ : 0 < Q) (A C2 : ℝ) :
    ∀ᶠ r : ℝ in atTop, A * r ^ 9 * Real.exp (C2 * r ^ 2) * Real.exp (-2 * r ^ 3) ≤
      Q * r⁻¹ * Real.exp (-1 * r ^ 3 + (C2 + 1) * r ^ 2) := by
  filter_upwards [eventually_mul_pow_exp_le (A / Q) 0 10 2 (by norm_num), eventually_gt_atTop (0 : ℝ)]
    with r hr hr0
  simp only [zero_mul, Real.exp_zero, mul_one] at hr
  have h1 : A * r ^ 10 ≤ Q * Real.exp (r ^ 3) := by
    have := mul_le_mul_of_nonneg_left hr hQ.le
    have e : Q * (A / Q * r ^ 10) = A * r ^ 10 := by field_simp
    rw [e] at this
    simpa using this
  have e1 : Real.exp (C2 * r ^ 2) * Real.exp (-2 * r ^ 3) * Real.exp (r ^ 3) =
      Real.exp (-1 * r ^ 3 + (C2 + 1) * r ^ 2) * Real.exp (-(r ^ 2)) := by
    simp only [← Real.exp_add]; congr 1; ring
  have e2 : 0 < Real.exp (-(r ^ 2)) := Real.exp_pos _
  have e3 : Real.exp (-(r ^ 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg r]
  calc A * r ^ 9 * Real.exp (C2 * r ^ 2) * Real.exp (-2 * r ^ 3)
      = (A * r ^ 10) * r⁻¹ * (Real.exp (C2 * r ^ 2) * Real.exp (-2 * r ^ 3)) := by field_simp
    _ ≤ (Q * Real.exp (r ^ 3)) * r⁻¹ * (Real.exp (C2 * r ^ 2) * Real.exp (-2 * r ^ 3)) := by
        gcongr
    _ = Q * r⁻¹ * (Real.exp (C2 * r ^ 2) * Real.exp (-2 * r ^ 3) * Real.exp (r ^ 3)) := by ring
    _ = Q * r⁻¹ * (Real.exp (-1 * r ^ 3 + (C2 + 1) * r ^ 2) * Real.exp (-(r ^ 2))) := by rw [e1]
    _ ≤ Q * r⁻¹ * (Real.exp (-1 * r ^ 3 + (C2 + 1) * r ^ 2) * 1) := by gcongr
    _ = _ := by ring

lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith [Real.exp_pos 1]

lemma one_eighth_le_exp_neg_two : 1 / 8 ≤ Real.exp (-2) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos 2) exp_two_le_eight

lemma exp_neg_one_ge : 1 / 3 ≤ Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos 1) ?_
  have := Real.exp_one_lt_d9; linarith

/-- First tail term: `((q/m) · h/√(a B₀))^q ≤ exp(-2 c)` for `q = ⌈c⌉`, `m ≥ K c`. -/
lemma hb_tail_term1 {r h S : ℝ} {M q : ℕ} (hr3 : 1 ≤ r ^ 3) (hq1 : r ^ 3 ≤ q)
    (hq2 : (q : ℝ) < r ^ 3 + 1) (hm : hbRoundK * r ^ 3 + 1 ≤ ((M + 1 : ℕ) : ℝ)) (hh0 : 0 < h)
    (hhle : h ≤ r ^ 3) (hsq : r ^ 3 / 47 ≤ S) :
    ((q : ℝ) / ((M + 1 : ℕ) : ℝ) * (h / S)) ^ q ≤ Real.exp (-2 * r ^ 3) := by
  have hK := two_thousand_le_hbRoundK
  have hr30 : 0 < r ^ 3 := by linarith
  have hrne : r ≠ 0 := fun h0 => by simp [h0] at hr30
  have hqr : (q : ℝ) ≤ 2 * r ^ 3 := by linarith
  have hqmr : (q : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 / hbRoundK := by
    have h1 : (q : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 * r ^ 3 / (hbRoundK * r ^ 3) :=
      div_le_div₀ (by positivity) hqr (by positivity) (by linarith)
    have h2 : 2 * r ^ 3 / (hbRoundK * r ^ 3) = 2 / hbRoundK := by
      have : hbRoundK ≠ 0 := by linarith
      field_simp [hr30.ne', hrne]
    rwa [h2] at h1
  have hsq0 : 0 < r ^ 3 / 47 := by positivity
  have hS0 : 0 < S := hsq0.trans_le hsq
  have hhs : h / S ≤ 47 := by
    have h1 : h / S ≤ r ^ 3 / (r ^ 3 / 47) :=
      div_le_div₀ hr30.le hhle hsq0 hsq
    have h2 : r ^ 3 / (r ^ 3 / 47) = 47 := by field_simp [hr30.ne', hrne]
    rwa [h2] at h1
  have hϑ : (q : ℝ) / ((M + 1 : ℕ) : ℝ) * (h / S) ≤ 1 / 8 := by
    have h1 : (q : ℝ) / ((M + 1 : ℕ) : ℝ) * (h / S) ≤ 2 / hbRoundK * 47 :=
      mul_le_mul hqmr hhs (div_nonneg hh0.le hS0.le) (by positivity)
    have h2 : 2 / hbRoundK * 47 ≤ 1 / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hϑ0 : 0 ≤ (q : ℝ) / ((M + 1 : ℕ) : ℝ) * (h / S) := by positivity
  calc ((q : ℝ) / ((M + 1 : ℕ) : ℝ) * (h / S)) ^ q ≤ (Real.exp (-2)) ^ q :=
        pow_le_pow_left₀ hϑ0 (hϑ.trans one_eighth_le_exp_neg_two) q
    _ = Real.exp (q * (-2)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-2 * r ^ 3) := Real.exp_le_exp.2 (by linarith)

/-- Second tail term: `C_s e^{C_s (B_w + w)} z_B^m ≤ C_s e^{C_s w} e^{-3 c}`. -/
lemma hb_tail_term2 (w : ℕ) {r h Bw B0 : ℝ} {M : ℕ} (hr3 : 1 ≤ r ^ 3) (hB0g : r ^ 3 / 180 ≤ B0)
    (hBw3 : Bw ≤ 3 * r ^ 3) (hm : hbRoundK * r ^ 3 + 1 ≤ ((M + 1 : ℕ) : ℝ)) (hh0 : 0 < h)
    (hhle : h ≤ r ^ 3) (hBw0 : 0 < Bw) :
    sonineRepairConst * Real.exp (sonineRepairConst * (Bw + w)) *
      (2 * π * Real.exp 1 * h * √Bw / (((M + 1 : ℕ) : ℝ) * √B0)) ^ (M + 1) ≤
      sonineRepairConst * Real.exp (sonineRepairConst * w) * Real.exp (-3 * r ^ 3) := by
  have hCs := sonineRepairConst_nonneg
  set Cs := sonineRepairConst with hCsdef
  have hK := two_thousand_le_hbRoundK
  have hK2 := three_sonine_add_three_le_hbRoundK
  have hr30 : 0 < r ^ 3 := by linarith
  have hrne : r ≠ 0 := fun h0 => by simp [h0] at hr30
  have hB00 : 0 < B0 := by linarith
  have hsB : √Bw ≤ 24 * √B0 := by
    have h1 : Bw ≤ 576 * B0 := by linarith
    calc √Bw ≤ √(576 * B0) := Real.sqrt_le_sqrt h1
      _ = 24 * √B0 := by
          rw [Real.sqrt_mul (by norm_num), show (576 : ℝ) = 24 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hπe : 2 * π * Real.exp 1 ≤ 18 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : 2 * π * Real.exp 1 ≤ 2 * 3.15 * 2.72 :=
      mul_le_mul (by linarith [Real.pi_lt_d2]) (by linarith) (Real.exp_pos 1).le (by norm_num)
    linarith
  have hsB0 : 0 < √B0 := Real.sqrt_pos.2 hB00
  have hzB : 2 * π * Real.exp 1 * h * √Bw / (((M + 1 : ℕ) : ℝ) * √B0) ≤ 1 / 3 := by
    have hnum : 2 * π * Real.exp 1 * h * √Bw ≤ 18 * r ^ 3 * (24 * √B0) := by
      have h1 : 2 * π * Real.exp 1 * h ≤ 18 * r ^ 3 := mul_le_mul hπe hhle hh0.le (by norm_num)
      exact mul_le_mul h1 hsB (Real.sqrt_nonneg _) (by positivity)
    have hden : hbRoundK * r ^ 3 * √B0 ≤ ((M + 1 : ℕ) : ℝ) * √B0 :=
      mul_le_mul_of_nonneg_right (by linarith) hsB0.le
    have h1 : 2 * π * Real.exp 1 * h * √Bw / (((M + 1 : ℕ) : ℝ) * √B0) ≤
        18 * r ^ 3 * (24 * √B0) / (hbRoundK * r ^ 3 * √B0) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have h2 : 18 * r ^ 3 * (24 * √B0) / (hbRoundK * r ^ 3 * √B0) = 432 / hbRoundK := by
      have : hbRoundK ≠ 0 := by linarith
      field_simp [hr30.ne', hrne, hsB0.ne']
      ring
    rw [h2] at h1
    have h3 : 432 / hbRoundK ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hzB0 : 0 ≤ 2 * π * Real.exp 1 * h * √Bw / (((M + 1 : ℕ) : ℝ) * √B0) := by positivity
  have hzBm : (2 * π * Real.exp 1 * h * √Bw / (((M + 1 : ℕ) : ℝ) * √B0)) ^ (M + 1) ≤
      Real.exp (-(hbRoundK * r ^ 3)) := by
    calc _ ≤ (Real.exp (-1)) ^ (M + 1) := pow_le_pow_left₀ hzB0 (hzB.trans exp_neg_one_ge) _
      _ = Real.exp (((M + 1 : ℕ) : ℝ) * (-1)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(hbRoundK * r ^ 3)) := Real.exp_le_exp.2 (by linarith)
  have h1 : Real.exp (Cs * (Bw + w)) * Real.exp (-(hbRoundK * r ^ 3)) ≤
      Real.exp (Cs * w) * Real.exp (-3 * r ^ 3) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 := mul_le_mul_of_nonneg_left hBw3 hCs
    have e2 := mul_le_mul_of_nonneg_right hK2 hr30.le
    linarith
  calc Cs * Real.exp (Cs * (Bw + w)) * _ ≤ Cs * Real.exp (Cs * (Bw + w)) * Real.exp (-(hbRoundK * r ^ 3)) :=
        mul_le_mul_of_nonneg_left hzBm (by positivity)
    _ = Cs * (Real.exp (Cs * (Bw + w)) * Real.exp (-(hbRoundK * r ^ 3))) := by ring
    _ ≤ Cs * (Real.exp (Cs * w) * Real.exp (-3 * r ^ 3)) := mul_le_mul_of_nonneg_left h1 hCs
    _ = _ := by ring

/-- The mass `N ≤ 3 c · ns · ((K+2) c)² exp(C₂ r²)`. -/
lemma hb_tail_mass {E r B0 T : ℝ} {M : ℕ} (ns : ℕ) (hE : 0 ≤ E) (hr1 : 1 ≤ r)
    (hMhi : (M : ℝ) ≤ hbRoundK * r ^ 3 + 1) (hTB0 : T - B0 ≤ E * r) :
    (ns : ℝ) + ((T + r ^ 3 + 1) - T) * ((ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0)) ≤
      3 * r ^ 3 * ((ns : ℝ) * (((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2))) := by
  have hK := two_thousand_le_hbRoundK
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  have hKk := hbCellBound_le (T := T) (M := M) hE hr1 hMhi hTB0
  have hKb1 : 1 ≤ ((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2) := by
    have h1 : 1 ≤ ((hbRoundK + 2) * r ^ 3) ^ 2 := by
      have : 1 ≤ (hbRoundK + 2) * r ^ 3 := by nlinarith
      exact one_le_pow₀ this
    have h2 : 1 ≤ Real.exp (hbRoundC2 E * r ^ 2) := by
      rw [Real.one_le_exp_iff]
      unfold hbRoundC2
      positivity
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set Kb : ℝ := ((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2) with hKb
  have hBwT : (T + r ^ 3 + 1) - T = r ^ 3 + 1 := by ring
  rw [hBwT]
  have hns0 : (0 : ℝ) ≤ ns := Nat.cast_nonneg _
  have h1 : (ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0) ≤ (ns : ℝ) * Kb :=
    mul_le_mul_of_nonneg_left hKk hns0
  have h2 : (ns : ℝ) ≤ (ns : ℝ) * Kb := by
    simpa using mul_le_mul_of_nonneg_left hKb1 hns0
  have hKk0 : 0 ≤ hbCellBound M T (T + r ^ 3 + 1) (T - B0) := by
    unfold hbCellBound
    have : T + r ^ 3 + 1 - T = r ^ 3 + 1 := by ring
    rw [this]; positivity
  have h3 : (r ^ 3 + 1) * ((ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0)) ≤
      (2 * r ^ 3) * ((ns : ℝ) * Kb) :=
    mul_le_mul (by linarith) h1 (mul_nonneg hns0 hKk0) (by positivity)
  have h4 : (ns : ℝ) * Kb ≤ r ^ 3 * ((ns : ℝ) * Kb) := by
    have := mul_le_mul_of_nonneg_right hr3 (by positivity : 0 ≤ (ns : ℝ) * Kb)
    simpa using this
  calc (ns : ℝ) + (r ^ 3 + 1) * ((ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0))
      ≤ (ns : ℝ) * Kb + (2 * r ^ 3) * ((ns : ℝ) * Kb) := add_le_add h2 h3
    _ ≤ 3 * r ^ 3 * ((ns : ℝ) * Kb) := by linarith

/-- Combination of the tail estimates: `2π N R (T₁ + X₂) ≤ (δ/2) c_v`. -/
lemma hb_tail_combine (w ns : ℕ) {cv κ E r Nn Rt T1 X2 : ℝ} (hcv : 0 < cv) (hκ : 0 < κ)
    (hr0 : 0 < r) (hr3 : 1 ≤ r ^ 3) (hNn0 : 0 ≤ Nn)
    (hNn : Nn ≤ 3 * r ^ 3 * ((ns : ℝ) * (((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2))))
    (hRt0 : 0 ≤ Rt) (hRt : Rt ≤ (15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2)) (hT10 : 0 ≤ T1)
    (hT1 : T1 ≤ Real.exp (-2 * r ^ 3)) (hX20 : 0 ≤ X2)
    (hX2 : X2 ≤ sonineRepairConst * Real.exp (sonineRepairConst * w) * Real.exp (-3 * r ^ 3))
    (hscal : (2 * π * (3 * (ns : ℝ) * (hbRoundK + 2) ^ 2) * (15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) *
        (1 + sonineRepairConst * Real.exp (sonineRepairConst * w))) * r ^ 9 *
          Real.exp (hbRoundC2 E * r ^ 2) * Real.exp (-2 * r ^ 3) ≤
        κ * cv / 2 * r⁻¹ * Real.exp (-1 * r ^ 3 + (hbRoundC2 E + 1) * r ^ 2)) :
    2 * π * Nn * Rt * (T1 + X2) ≤ hbRoundDelta κ E r / 2 * cv := by
  have hCs := sonineRepairConst_nonneg
  set Cs := sonineRepairConst with hCsdef
  set Kb : ℝ := ((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2) with hKb
  set e : ℝ := ((w - 1 : ℕ) : ℝ) / 2 with he
  have hpi0 := Real.pi_pos
  have hexp3 : Real.exp (-3 * r ^ 3) ≤ Real.exp (-2 * r ^ 3) := Real.exp_le_exp.2 (by linarith)
  have hV : T1 + X2 ≤ (1 + Cs * Real.exp (Cs * w)) * Real.exp (-2 * r ^ 3) := by
    have h1 : X2 ≤ Cs * Real.exp (Cs * w) * Real.exp (-2 * r ^ 3) :=
      hX2.trans (mul_le_mul_of_nonneg_left hexp3 (by positivity))
    linarith
  have hU : 2 * π * Nn * Rt ≤ 2 * π * (3 * r ^ 3 * ((ns : ℝ) * Kb)) * (15 : ℝ) ^ e := by
    have h1 : Nn * Rt ≤ (3 * r ^ 3 * ((ns : ℝ) * Kb)) * (15 : ℝ) ^ e :=
      mul_le_mul hNn hRt hRt0 (by positivity)
    calc 2 * π * Nn * Rt = 2 * π * (Nn * Rt) := by ring
      _ ≤ 2 * π * ((3 * r ^ 3 * ((ns : ℝ) * Kb)) * (15 : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hU0 : 0 ≤ 2 * π * Nn * Rt := by positivity
  have hdelta : κ * cv / 2 * r⁻¹ * Real.exp (-1 * r ^ 3 + (hbRoundC2 E + 1) * r ^ 2) ≤
      hbRoundDelta κ E r / 2 * cv := by
    unfold hbRoundDelta hbRoundC0
    have h1 : Real.exp (-1 * r ^ 3 + (hbRoundC2 E + 1) * r ^ 2) ≤
        Real.exp (-intL * r ^ 3 + (hbRoundC2 E + 1) * r ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right intL_le_one (by positivity : 0 ≤ r ^ 3)
      linarith
    have h2 : 0 ≤ κ * cv / 2 * r⁻¹ := by positivity
    calc κ * cv / 2 * r⁻¹ * Real.exp (-1 * r ^ 3 + (hbRoundC2 E + 1) * r ^ 2)
        ≤ κ * cv / 2 * r⁻¹ * Real.exp (-intL * r ^ 3 + (hbRoundC2 E + 1) * r ^ 2) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  have hmain : 2 * π * Nn * Rt * (T1 + X2) ≤
      (2 * π * (3 * (ns : ℝ) * (hbRoundK + 2) ^ 2) * (15 : ℝ) ^ e * (1 + Cs * Real.exp (Cs * w))) *
        r ^ 9 * Real.exp (hbRoundC2 E * r ^ 2) * Real.exp (-2 * r ^ 3) := by
    calc 2 * π * Nn * Rt * (T1 + X2)
        ≤ (2 * π * (3 * r ^ 3 * ((ns : ℝ) * Kb)) * (15 : ℝ) ^ e) *
            ((1 + Cs * Real.exp (Cs * w)) * Real.exp (-2 * r ^ 3)) :=
          mul_le_mul hU hV (by positivity) (by positivity)
      _ = _ := by rw [hKb]; ring
  exact hmain.trans (hscal.trans hdelta)


/-- **`htail`**: the Hankel--Sonine exterior density of the site-defect repair is at most `(δ/2) ρ`
for all `t > B_w = T + c + 1` (`c = r³`, `M = ⌈K c⌉`). -/
theorem hb_round_htail (w : ℕ) (ns : ℕ) {cv κ E : ℝ} (hcv : 0 < cv) (hκ : 0 < κ) (hE : 0 ≤ E) :
    ∃ r₀ : ℝ, 4 ≤ r₀ ∧ ∀ {r B0 T : ℝ} {M : ℕ}, r₀ ≤ r → xiBar * r ^ 3 - E * r ≤ B0 → B0 ≤ T →
      T - B0 ≤ E * r → T ≤ xiBar * r ^ 3 + E * r → hbRoundK * r ^ 3 ≤ M →
      (M : ℝ) ≤ hbRoundK * r ^ 3 + 1 → ∀ {t : ℝ}, T + r ^ 3 + 1 < t →
      2 * π * ((ns : ℝ) + ((T + r ^ 3 + 1) - T) *
          ((ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0))) *
        (t / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) *
        (min 1 ((2 * π * Real.exp 1 * ((T + r ^ 3 + 1 - B0) / 2) * Real.sqrt t /
              (((M + 1 : ℕ) : ℝ) * Real.sqrt B0)) ^ (M + 1)) +
          sonineRepairConst * Real.exp (sonineRepairConst * ((T + r ^ 3 + 1) + w)) *
            (2 * π * Real.exp 1 * ((T + r ^ 3 + 1 - B0) / 2) * Real.sqrt (T + r ^ 3 + 1) /
              (((M + 1 : ℕ) : ℝ) * Real.sqrt B0)) ^ (M + 1)) ≤
        hbRoundDelta κ E r / 2 * (cv * rhoLowerCore w (r ^ 3 / 12) t) := by
  obtain ⟨rg, hrg4, hgeom⟩ := hb_geom hE
  have hCs := sonineRepairConst_nonneg
  set Cs := sonineRepairConst with hCsdef
  set Aq : ℝ := 2 * π * (3 * (ns : ℝ) * (hbRoundK + 2) ^ 2) * (15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) *
    (1 + Cs * Real.exp (Cs * w)) with hAq
  obtain ⟨r₂, hr₂⟩ := eventually_atTop.1 (eventually_tail_scalar (show 0 < κ * cv / 2 by positivity) Aq
    (hbRoundC2 E))
  refine ⟨max rg (max r₂ 1), hrg4.trans (le_max_left _ _),
    fun {r B0 T M} hr hB0lo hB0T hTB0 hThi hMlo hMhi t ht => ?_⟩
  have hrg : rg ≤ r := (le_max_left _ _).trans hr
  have hr₂r : r₂ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := by linarith
  obtain ⟨-, hB0g, hTr3, hEr, hsq⟩ := hgeom hrg hB0lo hB0T hThi
  have hK := two_thousand_le_hbRoundK
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  have hr30 : 0 < r ^ 3 := by positivity
  have hB00 : 0 < B0 := by linarith
  have ha0 : 0 < r ^ 3 / 12 := by positivity
  have hm : hbRoundK * r ^ 3 + 1 ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hBw3 : T + r ^ 3 + 1 ≤ 3 * r ^ 3 := by linarith
  have hBw0 : 0 < T + r ^ 3 + 1 := by linarith
  have hh0 : 0 < (T + r ^ 3 + 1 - B0) / 2 := by linarith
  have hhle : (T + r ^ 3 + 1 - B0) / 2 ≤ r ^ 3 := by linarith
  have hq1 : r ^ 3 ≤ (⌈r ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have hq2 : ((⌈r ^ 3⌉₊ : ℕ) : ℝ) < r ^ 3 + 1 := Nat.ceil_lt_add_one hr30.le
  have hq0 : 0 < ⌈r ^ 3⌉₊ := Nat.ceil_pos.2 hr30
  have hqm : ⌈r ^ 3⌉₊ ≤ M + 1 := by
    have hKr := mul_le_mul_of_nonneg_right hK hr30.le
    have : ((⌈r ^ 3⌉₊ : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hterm1 := hb_tail_term1 (M := M) hr3 hq1 hq2 hm hh0 hhle hsq
  have hterm2 := hb_tail_term2 w (M := M) hr3 hB0g hBw3 hm hh0 hhle hBw0 (B0 := B0)
  have hN := hb_tail_mass ns (B0 := B0) (T := T) hE hr1 hMhi hTB0
  have hN0 : 0 ≤ (ns : ℝ) + ((T + r ^ 3 + 1) - T) *
      ((ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0)) := by
    have : 0 < (T + r ^ 3 + 1) - T := by linarith
    have : 0 ≤ hbCellBound M T (T + r ^ 3 + 1) (T - B0) := by unfold hbCellBound; positivity
    positivity
  have hX20 : 0 ≤ Cs * Real.exp (Cs * (T + r ^ 3 + 1 + w)) *
      (2 * π * Real.exp 1 * ((T + r ^ 3 + 1 - B0) / 2) * √(T + r ^ 3 + 1) /
        (((M + 1 : ℕ) : ℝ) * √B0)) ^ (M + 1) := by positivity
  have ha15 : (r ^ 3 / 12) / B0 ≤ 15 := by
    rw [div_le_iff₀ hB00]; linarith
  have hae : ((r ^ 3 / 12) / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) ≤ (15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) ha15 (by positivity)
  have hRt0 : 0 ≤ ((r ^ 3 / 12) / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) := by positivity
  have hT10 : 0 ≤ (((⌈r ^ 3⌉₊ : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) *
      (((T + r ^ 3 + 1 - B0) / 2) / √(r ^ 3 / 12 * B0))) ^ ⌈r ^ 3⌉₊ := by positivity
  have hbound : 2 * π * ((ns : ℝ) + ((T + r ^ 3 + 1) - T) *
        ((ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0))) *
      ((r ^ 3 / 12) / B0) ^ (((w - 1 : ℕ) : ℝ) / 2) *
      (((⌈r ^ 3⌉₊ : ℕ) / ((M + 1 : ℕ) : ℝ) * (((T + r ^ 3 + 1 - B0) / 2) / √(r ^ 3 / 12 * B0))) ^ ⌈r ^ 3⌉₊ +
        Cs * Real.exp (Cs * (T + r ^ 3 + 1 + w)) *
          (2 * π * Real.exp 1 * ((T + r ^ 3 + 1 - B0) / 2) * √(T + r ^ 3 + 1) /
            (((M + 1 : ℕ) : ℝ) * √B0)) ^ (M + 1)) ≤
      hbRoundDelta κ E r / 2 * cv := by
    exact hb_tail_combine w ns hcv hκ (E := E) hr0 hr3 hN0 hN hRt0 hae hT10 hterm1 hX20 hterm2 (hr₂ r hr₂r)
  have ht0 : 0 < t := by linarith
  exact hb_tail_reduce (w := w) ha0 hB00 hh0 ht0 hq0 hqm hN0 hX20 hbound

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_round_htail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_round_htail

end FormalResearch.ModularBootstrap.Integrality
