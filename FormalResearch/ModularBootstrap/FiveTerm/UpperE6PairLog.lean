module

public import FormalResearch.ModularBootstrap.Upper.Comb.Factors
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# FIVE-U package E6, step S8 (C): the logarithm of a pair factor on the real axis

`pairQ_log_corr`: for `x₀ > 0`, `χ ≥ 0`, `x ≥ x₀`, `x ≠ χ` and `|ε| ≤ 1/8`,
`|log Q(χ, ε, x) - 2 realLogT x χ - log(1 + ε²/(x - χ)²)| ≤ C ε²`, with `Q = blaschkePairQ` and `C = C(x₀)`.
So the pair factor of the comb is the zero-width factor `T_χ(x)²` times `1 + ε²/(x - χ)²`, up to a relative error
`O(ε²)` that is summable over the comb (`Σ ε_k² = O(c⁻¹ log c)`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb

lemma sinh_le_mul_cosh_pl {z : ℝ} (hz : 0 ≤ z) : Real.sinh z ≤ z * Real.cosh z := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (t * Real.sinh t) t := fun t => by
    have h2 : HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    convert h2 using 1; ring
  have hm : MonotoneOn (fun t => t * Real.cosh t - Real.sinh t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.mpr (le_of_lt ht))
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  simp at this
  linarith

/-- `sinh² z - z² ≤ z² sinh² z`. -/
lemma sinh_sq_sub_le {z : ℝ} (hz : 0 < z) : Real.sinh z ^ 2 - z ^ 2 ≤ z ^ 2 * Real.sinh z ^ 2 := by
  have h1 := sinh_le_mul_cosh_pl hz.le
  have h0 : 0 ≤ Real.sinh z := (Real.sinh_pos_iff.mpr hz).le
  have h2 : Real.sinh z ^ 2 ≤ (z * Real.cosh z) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : Real.cosh z ^ 2 = 1 + Real.sinh z ^ 2 := by nlinarith only [Real.cosh_sq z]
  rw [mul_pow, h3] at h2
  nlinarith only [h2]

/-- `0 ≤ log(1 + u²/z²) - log(1 + sin²u/sinh² z) ≤ 2u²` for `z > 0`, `0 < u ≤ 1`. -/
lemma log_sinh_corr {z u : ℝ} (hz : 0 < z) (hu : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ Real.log (1 + u ^ 2 / z ^ 2) - Real.log (1 + Real.sin u ^ 2 / Real.sinh z ^ 2) ∧
    Real.log (1 + u ^ 2 / z ^ 2) - Real.log (1 + Real.sin u ^ 2 / Real.sinh z ^ 2) ≤ 2 * u ^ 2 := by
  have hs : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hP : z ^ 2 ≤ Real.sinh z ^ 2 := pow_le_pow_left₀ hz.le (Real.self_le_sinh_iff.mpr hz.le) 2
  have hsin0 : 0 < Real.sin u := Real.sin_pos_of_pos_of_le_one hu hu1
  have hsin1 : Real.sin u ≤ u := Real.sin_le hu.le
  have hsin2 : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu
  have hSq : Real.sin u ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hsin0.le hsin1 2
  have hSq2 : u ^ 2 - (u ^ 2) ^ 2 / 3 ≤ Real.sin u ^ 2 := by
    have h1 : u * (1 - u ^ 2 / 6) < Real.sin u := by nlinarith only [hsin2]
    have h2 : 0 ≤ u * (1 - u ^ 2 / 6) := mul_nonneg hu.le (by nlinarith only [hu1, hu])
    have h3 := pow_le_pow_left₀ h2 h1.le 2
    have h4 : (u * (1 - u ^ 2 / 6)) ^ 2 = u ^ 2 * (1 - u ^ 2 / 6) ^ 2 := by ring
    have h5 : 1 - u ^ 2 / 3 ≤ (1 - u ^ 2 / 6) ^ 2 := by nlinarith only [sq_nonneg (u ^ 2)]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg u)
    nlinarith only [h3, h4, h6]
  set P := Real.sinh z ^ 2 with hPdef
  set Z := z ^ 2 with hZdef
  set U := u ^ 2 with hUdef
  set Sq := Real.sin u ^ 2 with hSqdef
  have hZ : 0 < Z := by positivity
  have hPp : 0 < P := lt_of_lt_of_le hZ hP
  have hU : 0 < U := by positivity
  have hU1 : U ≤ 1 := by nlinarith only [hu1, hu]
  have hF1 : P - Z ≤ Z * P := sinh_sq_sub_le hz
  have hSq3 : 2 / 3 * U ≤ Sq := by nlinarith only [hSq2, hU1, hU]
  have ha : 0 < Sq / P := by positivity
  have hb : 0 < U / Z := by positivity
  have hab : Sq / P ≤ U / Z := by
    rw [div_le_div_iff₀ hPp hZ]; nlinarith only [hSq, hP, hU, hZ, mul_le_mul hSq hP hZ.le hU.le]
  have hl1 : Real.log (1 + Sq / P) ≤ Real.log (1 + U / Z) := Real.log_le_log (by linarith) (by linarith)
  refine ⟨by linarith, ?_⟩
  have hkey : 1 + U / Z ≤ (1 + Sq / P) * (1 + 2 * U) := by
    have e1 : 1 + U / Z = (Z + U) / Z := by field_simp
    have e2 : 1 + Sq / P = (P + Sq) / P := by field_simp
    rw [e1, e2, div_mul_eq_mul_div, div_le_div_iff₀ hZ hPp]
    have hUZ : 0 ≤ U * Z := mul_nonneg hU.le hZ.le
    nlinarith only [mul_le_mul_of_nonneg_left hF1 hU.le, mul_le_mul_of_nonneg_left hSq2 hZ.le,
      mul_le_mul_of_nonneg_left hSq3 (mul_nonneg hU.le hZ.le), mul_nonneg hUZ hPp.le, mul_nonneg hUZ hU.le, hUZ]
  have h2 : Real.log (1 + U / Z) ≤ Real.log (1 + Sq / P) + Real.log (1 + 2 * U) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) hkey
  have h3 : Real.log (1 + 2 * U) ≤ 2 * U := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * U by linarith)
    linarith
  linarith

lemma sinh_sq_abs (z : ℝ) : Real.sinh z ^ 2 = Real.sinh |z| ^ 2 := by
  rcases abs_cases z with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, Real.sinh_neg, neg_sq]

/-- `0 ≤ -log(1 - d) ≤ 2d` for `0 ≤ d ≤ 1/2`. -/
lemma neg_log_one_sub_le {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 2) : 0 ≤ -Real.log (1 - d) ∧ -Real.log (1 - d) ≤ 2 * d := by
  have hp : 0 < 1 - d := by linarith
  refine ⟨?_, ?_⟩
  · have := Real.log_nonpos hp.le (by linarith); linarith
  · have h := Real.one_sub_inv_le_log_of_pos hp
    have e : 1 - (1 - d)⁻¹ = -(d / (1 - d)) := by field_simp; ring
    have h2 : d / (1 - d) ≤ 2 * d := by
      rw [div_le_iff₀ hp]; nlinarith only [h0, h1]
    linarith only [h, e, h2]

/-- `0 ≤ log(1 + a) ≤ a` for `a ≥ 0`. -/
lemma log_one_add_le {a : ℝ} (h : 0 ≤ a) : 0 ≤ Real.log (1 + a) ∧ Real.log (1 + a) ≤ a := by
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + a by linarith); linarith

/-- **The pair factor against `T_χ(x)² (1 + ε²/(x-χ)²)`.** -/
theorem pairQ_log_corr_w {x0 : ℝ} (hx0 : 0 < x0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ ε x : ℝ, 0 ≤ χ → x0 ≤ x → x ≠ χ → |ε| ≤ 1 / 8 →
      0 < blaschkePairQ χ ε x ∧
      |Real.log (blaschkePairQ χ ε x) - 2 * realLogT x χ - Real.log (1 + ε ^ 2 / (x - χ) ^ 2)| ≤
        C * (ε ^ 2 / (1 + (x - χ) ^ 2)) := by
  have hpi := Real.pi_pos
  set sh0 : ℝ := Real.sinh (π * x0 / 2) with hsh0
  have hsh0p : 0 < sh0 := Real.sinh_pos_iff.mpr (by positivity)
  set κ : ℝ := min (1 / 2) (sh0 ^ 2 / 2) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  refine ⟨π ^ 2 / 4 * (8 + 1 / κ), by positivity, fun χ ε x hχ hx hxχ hε => ?_⟩
  set z1 : ℝ := π * (x - χ) / 2 with hz1
  set z2 : ℝ := π * (x + χ) / 2 with hz2
  set S : ℝ := Real.sin (π * ε / 2) with hS
  set u : ℝ := π * |ε| / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ π / 16 := by rw [hu]; nlinarith only [hε, hpi]
  have hu2 : u ≤ 1 := by have := Real.pi_lt_four; linarith only [hu1, this]
  have hS2 : S ^ 2 = Real.sin u ^ 2 := by
    rw [hS, hu]
    rcases abs_cases ε with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, show π * -ε / 2 = -(π * ε / 2) by ring, Real.sin_neg, neg_sq]
  have hSu : S ^ 2 ≤ u ^ 2 := by
    rw [hS2]
    rcases hu0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact pow_le_pow_left₀ (Real.sin_pos_of_pos_of_le_one h hu2).le (Real.sin_le hu0) 2
  have hu2' : u ^ 2 ≤ 1 / 2 := by nlinarith only [hu1, hu0, Real.pi_lt_four]
  have hz1ne : z1 ≠ 0 := by
    rw [hz1]; have : x - χ ≠ 0 := sub_ne_zero.mpr hxχ
    positivity
  have hz2p : π * x0 / 2 ≤ z2 := by rw [hz2]; nlinarith only [hx, hχ, hpi]
  have hz2pos : 0 < z2 := lt_of_lt_of_le (by positivity) hz2p
  have hsh1 : 0 < Real.sinh |z1| := Real.sinh_pos_iff.mpr (abs_pos.mpr hz1ne)
  have hsh2 : 0 < Real.sinh z2 := Real.sinh_pos_iff.mpr hz2pos
  have hc1 : 1 ≤ Real.cosh z1 ^ 2 := by nlinarith only [Real.cosh_sq z1, sq_nonneg (Real.sinh z1)]
  have hc2 : 1 ≤ Real.cosh z2 ^ 2 := by nlinarith only [Real.cosh_sq z2, sq_nonneg (Real.sinh z2)]
  have hd1 : S ^ 2 / Real.cosh z1 ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hSu, hu2', hc1, sq_nonneg S]
  have hd2 : S ^ 2 / Real.cosh z2 ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hSu, hu2', hc2, sq_nonneg S]
  have hd1' : S ^ 2 / Real.cosh z1 ^ 2 ≤ u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hSu, hc1, sq_nonneg u]
  have hd2' : S ^ 2 / Real.cosh z2 ^ 2 ≤ u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hSu, hc2, sq_nonneg u]
  have hsq1 : 0 < Real.sinh z1 ^ 2 := by rw [sinh_sq_abs]; positivity
  have hsq2 : 0 < Real.sinh z2 ^ 2 := by positivity
  have hcc1 : 0 < Real.cosh z1 ^ 2 := by linarith
  have hcc2 : 0 < Real.cosh z2 ^ 2 := by linarith
  -- Q as a product
  have hQ := blaschkePairQ_eq χ ε x
  have hQ1 : (Real.sinh (π * (x - χ) / 2) ^ 2 + Real.sin (π * ε / 2) ^ 2) /
      (Real.cosh (π * (x - χ) / 2) ^ 2 - Real.sin (π * ε / 2) ^ 2) =
      Real.sinh z1 ^ 2 / Real.cosh z1 ^ 2 * ((1 + S ^ 2 / Real.sinh z1 ^ 2) / (1 - S ^ 2 / Real.cosh z1 ^ 2)) := by
    rw [← hz1, ← hS]
    have : Real.cosh z1 ^ 2 - S ^ 2 ≠ 0 := by nlinarith only [hSu, hu2', hc1]
    field_simp
  have hQ2 : (Real.sinh (π * (x + χ) / 2) ^ 2 + Real.sin (π * ε / 2) ^ 2) /
      (Real.cosh (π * (x + χ) / 2) ^ 2 - Real.sin (π * ε / 2) ^ 2) =
      Real.sinh z2 ^ 2 / Real.cosh z2 ^ 2 * ((1 + S ^ 2 / Real.sinh z2 ^ 2) / (1 - S ^ 2 / Real.cosh z2 ^ 2)) := by
    rw [← hz2, ← hS]
    have : Real.cosh z2 ^ 2 - S ^ 2 ≠ 0 := by nlinarith only [hSu, hu2', hc2]
    field_simp
  rw [hQ1, hQ2] at hQ
  have hp1 : 0 < 1 - S ^ 2 / Real.cosh z1 ^ 2 := by linarith
  have hp2 : 0 < 1 - S ^ 2 / Real.cosh z2 ^ 2 := by linarith
  have ha1 : 0 ≤ S ^ 2 / Real.sinh z1 ^ 2 := by positivity
  have ha2 : 0 ≤ S ^ 2 / Real.sinh z2 ^ 2 := by positivity
  have hr1 : 0 < Real.sinh z1 ^ 2 / Real.cosh z1 ^ 2 := by positivity
  have hr2 : 0 < Real.sinh z2 ^ 2 / Real.cosh z2 ^ 2 := by positivity
  have hQpos : 0 < blaschkePairQ χ ε x := by
    rw [hQ]; have : 0 < 1 + S ^ 2 / Real.sinh z1 ^ 2 := by linarith
    have : 0 < 1 + S ^ 2 / Real.sinh z2 ^ 2 := by linarith
    positivity
  refine ⟨hQpos, ?_⟩
  -- log Q
  have hlogQ : Real.log (blaschkePairQ χ ε x) =
      Real.log (Real.sinh z1 ^ 2 / Real.cosh z1 ^ 2) + Real.log (Real.sinh z2 ^ 2 / Real.cosh z2 ^ 2) +
      (Real.log (1 + S ^ 2 / Real.sinh z1 ^ 2) - Real.log (1 - S ^ 2 / Real.cosh z1 ^ 2)) +
      (Real.log (1 + S ^ 2 / Real.sinh z2 ^ 2) - Real.log (1 - S ^ 2 / Real.cosh z2 ^ 2)) := by
    rw [hQ]
    have b1 : 0 < 1 + S ^ 2 / Real.sinh z1 ^ 2 := by linarith
    have b2 : 0 < 1 + S ^ 2 / Real.sinh z2 ^ 2 := by linarith
    have hmul : ∀ A B C D : ℝ, A * B * (C * D) = (A * C) * (B * D) := fun A B C D => by ring
    have q1 : 0 < (1 + S ^ 2 / Real.sinh z1 ^ 2) / (1 - S ^ 2 / Real.cosh z1 ^ 2) := by positivity
    have q2 : 0 < (1 + S ^ 2 / Real.sinh z2 ^ 2) / (1 - S ^ 2 / Real.cosh z2 ^ 2) := by positivity
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_mul hr1.ne' hr2.ne',
      Real.log_mul q1.ne' q2.ne', Real.log_div b1.ne' hp1.ne', Real.log_div b2.ne' hp2.ne']
    ring
  -- 2 realLogT
  have hQ0 : blaschkePairQ χ 0 x = ‖blaschkeT (χ : ℂ) (x : ℂ)‖ ^ 2 := by
    unfold blaschkePairQ; simp [sq]
  have hRL : 2 * realLogT x χ = Real.log (Real.sinh z1 ^ 2 / Real.cosh z1 ^ 2) +
      Real.log (Real.sinh z2 ^ 2 / Real.cosh z2 ^ 2) := by
    have h1 : 2 * realLogT x χ = Real.log (‖blaschkeT (χ : ℂ) (x : ℂ)‖ ^ 2) := by
      unfold realLogT; rw [Real.log_pow]; norm_num
    rw [h1, ← hQ0, blaschkePairQ_zero_eps, ← hz1, ← hz2, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      ← Real.log_mul hr1.ne' hr2.ne']
    congr 1; field_simp
  rw [hlogQ, hRL]
  -- the four corrections
  have hb : Real.log (1 + ε ^ 2 / (x - χ) ^ 2) = Real.log (1 + u ^ 2 / |z1| ^ 2) := by
    congr 2
    rw [hu, hz1, sq_abs]
    have : x - χ ≠ 0 := sub_ne_zero.mpr hxχ
    have e : |ε| ^ 2 = ε ^ 2 := sq_abs ε
    field_simp
    rw [e]
  have hω0 : 0 < 1 + z1 ^ 2 := by positivity
  set ω : ℝ := 1 / (1 + z1 ^ 2) with hω
  have hω1 : 0 < ω := by positivity
  have hz12 : z1 ^ 2 ≤ z2 ^ 2 := by
    have e : z2 ^ 2 - z1 ^ 2 = π ^ 2 * x * χ := by rw [hz1, hz2]; ring
    have : 0 ≤ π ^ 2 * x * χ := by
      have : 0 ≤ x := by linarith
      positivity
    linarith only [e, this]
  have hT1 : |Real.log (1 + S ^ 2 / Real.sinh z1 ^ 2) - Real.log (1 + ε ^ 2 / (x - χ) ^ 2)| ≤ 4 * (u ^ 2 * ω) := by
    rw [hb, hS2, sinh_sq_abs]
    rcases hu0.eq_or_lt with h | h
    · rw [← h]; simp
    · obtain ⟨l1, l2⟩ := log_sinh_corr (abs_pos.mpr hz1ne) h hu2
      have hz2' : |z1| ^ 2 = z1 ^ 2 := sq_abs z1
      have hLle : Real.log (1 + u ^ 2 / |z1| ^ 2) ≤ u ^ 2 / |z1| ^ 2 := (log_one_add_le (by positivity)).2
      have hLs0 : 0 ≤ Real.log (1 + Real.sin u ^ 2 / Real.sinh |z1| ^ 2) :=
        (log_one_add_le (by positivity)).1
      have hb1 : |Real.log (1 + Real.sin u ^ 2 / Real.sinh |z1| ^ 2) - Real.log (1 + u ^ 2 / |z1| ^ 2)| ≤
          min (2 * u ^ 2) (u ^ 2 / z1 ^ 2) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        refine le_min (by linarith) ?_
        rw [← hz2']; linarith
      rcases le_or_gt (z1 ^ 2) 1 with hz | hz
      · refine hb1.trans ((min_le_left _ _).trans ?_)
        have : 2 * u ^ 2 * (1 + z1 ^ 2) ≤ 4 * u ^ 2 := by nlinarith only [hz, sq_nonneg u]
        rw [hω, show 4 * (u ^ 2 * (1 / (1 + z1 ^ 2))) = 4 * u ^ 2 / (1 + z1 ^ 2) by ring, le_div_iff₀ hω0]
        exact this
      · refine hb1.trans ((min_le_right _ _).trans ?_)
        rw [hω, show 4 * (u ^ 2 * (1 / (1 + z1 ^ 2))) = 4 * u ^ 2 / (1 + z1 ^ 2) by ring,
          div_le_div_iff₀ (by linarith) hω0]
        nlinarith only [hz, sq_nonneg u]
  have hcosh : ∀ z : ℝ, 1 + z ^ 2 ≤ Real.cosh z ^ 2 := by
    intro z
    have h1 : |z| ≤ Real.sinh |z| := Real.self_le_sinh_iff.mpr (abs_nonneg z)
    have h2 : |z| ^ 2 ≤ Real.sinh |z| ^ 2 := pow_le_pow_left₀ (abs_nonneg z) h1 2
    rw [← sinh_sq_abs, sq_abs] at h2
    nlinarith only [h2, Real.cosh_sq z]
  have hD1 := neg_log_one_sub_le (by positivity : 0 ≤ S ^ 2 / Real.cosh z1 ^ 2) hd1
  have hD2 := neg_log_one_sub_le (by positivity : 0 ≤ S ^ 2 / Real.cosh z2 ^ 2) hd2
  have hA2 := log_one_add_le ha2
  have hc1w : S ^ 2 / Real.cosh z1 ^ 2 ≤ u ^ 2 * ω := by
    rw [hω, show u ^ 2 * (1 / (1 + z1 ^ 2)) = u ^ 2 / (1 + z1 ^ 2) by ring]
    exact le_trans (div_le_div_of_nonneg_right hSu hcc1.le) (by
      rw [div_le_div_iff₀ hcc1 hω0]
      exact mul_le_mul_of_nonneg_left (hcosh z1) (sq_nonneg u))
  have hc2w : S ^ 2 / Real.cosh z2 ^ 2 ≤ u ^ 2 * ω := by
    rw [hω, show u ^ 2 * (1 / (1 + z1 ^ 2)) = u ^ 2 / (1 + z1 ^ 2) by ring]
    refine le_trans (div_le_div_of_nonneg_right hSu hcc2.le) ?_
    rw [div_le_div_iff₀ hcc2 hω0]
    have : 1 + z1 ^ 2 ≤ Real.cosh z2 ^ 2 := by linarith only [hcosh z2, hz12]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg u)
  have hs2w : S ^ 2 / Real.sinh z2 ^ 2 ≤ 1 / κ * (u ^ 2 * ω) := by
    have hk : κ * (1 + z1 ^ 2) ≤ Real.sinh z2 ^ 2 := by
      have hsh : sh0 ≤ Real.sinh z2 := Real.sinh_le_sinh.mpr hz2p
      have h3 : sh0 ^ 2 ≤ Real.sinh z2 ^ 2 := pow_le_pow_left₀ hsh0p.le hsh 2
      have h4 : z2 ^ 2 ≤ Real.sinh z2 ^ 2 := pow_le_pow_left₀ hz2pos.le (Real.self_le_sinh_iff.mpr hz2pos.le) 2
      have hk1 : κ ≤ 1 / 2 := min_le_left _ _
      have hk2 : κ ≤ sh0 ^ 2 / 2 := min_le_right _ _
      rcases le_or_gt (z2 ^ 2) 1 with hz | hz
      · nlinarith only [hk2, h3, hz, hz12, hκ0]
      · nlinarith only [hk1, h4, hz, hz12, hκ0]
    rw [hω, show 1 / κ * (u ^ 2 * (1 / (1 + z1 ^ 2))) = u ^ 2 / (κ * (1 + z1 ^ 2)) by field_simp]
    refine le_trans (div_le_div_of_nonneg_right hSu hsq2.le) ?_
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hk
  have hu4 : u ^ 2 = π ^ 2 / 4 * ε ^ 2 := by
    rw [hu, div_pow, mul_pow, sq_abs]; ring
  have hωε : ω ≤ 1 / (1 + (x - χ) ^ 2) := by
    rw [hω]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have e : z1 ^ 2 = π ^ 2 / 4 * (x - χ) ^ 2 := by rw [hz1]; ring
    have hpi2 : 1 ≤ π ^ 2 / 4 := by nlinarith only [Real.pi_gt_three]
    nlinarith only [e, mul_le_mul_of_nonneg_right hpi2 (sq_nonneg (x - χ))]
  have hT1' := abs_le.mp hT1
  have hfin : (4 + 2 + 2 + 1 / κ) * (u ^ 2 * ω) ≤ π ^ 2 / 4 * (8 + 1 / κ) * (ε ^ 2 / (1 + (x - χ) ^ 2)) := by
    have h1 : u ^ 2 * ω ≤ π ^ 2 / 4 * ε ^ 2 * (1 / (1 + (x - χ) ^ 2)) := by
      rw [hu4]; exact mul_le_mul_of_nonneg_left hωε (by positivity)
    calc (4 + 2 + 2 + 1 / κ) * (u ^ 2 * ω) ≤ (4 + 2 + 2 + 1 / κ) * (π ^ 2 / 4 * ε ^ 2 * (1 / (1 + (x - χ) ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = π ^ 2 / 4 * (8 + 1 / κ) * (ε ^ 2 / (1 + (x - χ) ^ 2)) := by ring
  rw [abs_le]
  constructor <;> nlinarith only [hT1'.1, hT1'.2, hD1.1, hD1.2, hD2.1, hD2.2, hA2.1, hA2.2, hc1w, hc2w, hs2w, hfin]

/-- **The pair factor against `T_χ(x)² (1 + ε²/(x-χ)²)`** (unweighted form of `pairQ_log_corr_w`). -/
theorem pairQ_log_corr {x0 : ℝ} (hx0 : 0 < x0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ ε x : ℝ, 0 ≤ χ → x0 ≤ x → x ≠ χ → |ε| ≤ 1 / 8 →
      0 < blaschkePairQ χ ε x ∧
      |Real.log (blaschkePairQ χ ε x) - 2 * realLogT x χ - Real.log (1 + ε ^ 2 / (x - χ) ^ 2)| ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, h⟩ := pairQ_log_corr_w hx0
  refine ⟨C, hC, fun χ ε x hχ hx hxχ hε => ?_⟩
  obtain ⟨hq, hb⟩ := h χ ε x hχ hx hxχ hε
  refine ⟨hq, hb.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ε, sq_nonneg (x - χ), mul_nonneg (sq_nonneg ε) (sq_nonneg (x - χ))]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.pairQ_log_corr_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairQ_log_corr_w


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.pairQ_log_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairQ_log_corr

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
