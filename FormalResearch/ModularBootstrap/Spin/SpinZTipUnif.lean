module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipCritical
public import FormalResearch.ModularBootstrap.Spin.SpinZTipUnifG
public import FormalResearch.ModularBootstrap.Spin.SpinZTipUnifF

/-!
# SPIN-Z Part L (L3b): uniformity of the tip expansion near `(A, Δ) = (1, 0)` (`eq:L29b`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, "The two tip expansions",
`eq:L29b`: near `(A, Δ) = (1, 0)` the Taylor expansion
`𝒲(ζ) = 12 C₁^orig ζ + c₃(A, Δ) ζ³ + O(|ζ|⁵)` is uniform, and
`c₃(A, Δ) = -32/(3π) + O(|A - 1| + |Δ|)`.

* `tipC3_sub_le`: for two tip data with a common `(r, M, N)`, `|c₃ - c₃'|` is bounded by the sup
  distance `η` of the holomorphic jets on `|z| < 4r²` and the pointwise distance `η'` of the slit
  functions (Cauchy estimates for the jet part, the exact identity `H = K(v²)` near the tip and
  the explicit formula for `H` away from it).
* `tip_uniform`: the concrete slit data `(tipG A Δ, tipF A Δ)` satisfy `TipHyp` with one
  `(r, M, N)` for all `|A - 1| < δ`, `0 ≤ Δ < δ`, and `c₃(A, Δ)` is Lipschitz at `(1, 0)` with the
  critical value `-32/(3π)`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

section Abstract

variable {G G0 : ℂ → ℂ} {f f0 : ℝ → ℝ} {r M N η η' : ℝ}

/-- `K` is linear in `G` at points `z ≠ 0`. -/
lemma tipK_sub_of_ne {z : ℂ} (hz : z ≠ 0) {G G0 : ℂ → ℂ} (hG : DifferentiableAt ℂ G 0)
    (hG0 : DifferentiableAt ℂ G0 0) :
    tipK (fun w => G w - G0 w) z = tipK G z - tipK G0 z := by
  have h1 := tipK_taylor G z
  have h2 := tipK_taylor G0 z
  have h3 := tipK_taylor (fun w => G w - G0 w) z
  have hd : deriv (fun w => G w - G0 w) 0 = deriv G 0 - deriv G0 0 := deriv_sub hG hG0
  rw [hd] at h3
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  apply mul_left_cancel₀ hz2
  linear_combination h1 - h2 - h3

/-- Distance of two tip coefficients `c₃` with common data `(r, M, N)`. -/
lemma tipC3_sub_le (h : TipHyp G f r M N) (h0 : TipHyp G0 f0 r M N) (hη : 0 ≤ η) (hη' : 0 ≤ η')
    (hD : ∀ z ∈ ball (0 : ℂ) (4 * r ^ 2), ‖G z - G0 z‖ ≤ η)
    (hg : ∀ v ∈ Ioo (0 : ℝ) 1, |f v - f0 v| ≤ η') :
    ‖tipC3 G f - tipC3 G0 f0‖ ≤
      η / 3 + η / (3 * r ^ 2) + (η' + η + η / (3 * r ^ 2)) / (r ^ 2) ^ 2 := by
  have hρ := h.rho_pos
  set ρ := r ^ 2 with hρdef
  have hn : ball (0 : ℂ) (4 * ρ) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by positivity)
  have hGd : DifferentiableAt ℂ G 0 := h.diff.differentiableAt hn
  have hG0d : DifferentiableAt ℂ G0 0 := h0.diff.differentiableAt hn
  have hDd : DifferentiableOn ℂ (fun w => G w - G0 w) (ball 0 (4 * ρ)) := h.diff.sub h0.diff
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (4 * ρ) := mem_ball_self (by positivity)
  have hD0 : ‖G 0 - G0 0‖ ≤ η := hD 0 h0mem
  have hD1 : ‖deriv G 0 - deriv G0 0‖ ≤ η / (3 * ρ) := by
    rw [← deriv_sub hGd hG0d]
    exact norm_deriv_G_zero_le hρ hDd hD
  have hSpos : 0 ≤ (η' + η + η / (3 * ρ)) / ρ ^ 2 := by positivity
  -- pointwise bound for `H - H0`
  have hpt : ∀ v ∈ Ioo (0 : ℝ) 1, ‖tipH G f v - tipH G0 f0 v‖ ≤
      (η' + η + η / (3 * ρ)) / ρ ^ 2 := by
    intro v hv
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.1.ne'
    by_cases hvr : v ≤ r
    · have hvm : v ∈ Ioc (0 : ℝ) r := ⟨hv.1, hvr⟩
      rw [h.tipH_near hvm, h0.tipH_near hvm, ← tipK_sub_of_ne (pow_ne_zero 2 hv0) hGd hG0d]
      have hz : ((v : ℂ) ^ 2) ∈ closedBall (0 : ℂ) (3 * ρ) := by
        have := TipHyp.sq_mem_closedBall_aux (r := r) hvm (c := r ^ 2) le_rfl
        rw [mem_closedBall, dist_zero_right] at this ⊢
        linarith
      have := tipK_bound hρ hDd hD _ hz
      refine this.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ η * ρ ^ 2 := by positivity
      have h2 : 0 ≤ η / (3 * ρ) * (3 * ρ ^ 2) := by positivity
      have h3 : 0 ≤ η' * (3 * ρ ^ 2) := by positivity
      have h4 : η * (3 * ρ ^ 2) ≤ (η + η) * (3 * ρ ^ 2) := by nlinarith
      nlinarith
    · replace hvr := not_le.1 hvr
      have hid : tipH G f v - tipH G0 f0 v =
          ((((f v - f0 v : ℝ) : ℂ) - (G 0 - G0 0) - (deriv G 0 - deriv G0 0) * (v : ℂ) ^ 2)) /
            (v : ℂ) ^ 4 := by
        unfold tipH; push_cast; ring
      rw [hid, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1]
      have hv4 : ρ ^ 2 ≤ v ^ 4 := by
        have : ρ ≤ v ^ 2 := by rw [hρdef]; nlinarith [h.r_pos]
        nlinarith
      have hnum : ‖(((f v - f0 v : ℝ) : ℂ) - (G 0 - G0 0) - (deriv G 0 - deriv G0 0) * (v : ℂ) ^ 2)‖ ≤
          η' + η + η / (3 * ρ) := by
        calc _ ≤ ‖((f v - f0 v : ℝ) : ℂ)‖ + ‖G 0 - G0 0‖ + ‖(deriv G 0 - deriv G0 0) * (v : ℂ) ^ 2‖ := by
              refine (norm_sub_le _ _).trans ?_
              have := norm_sub_le (((f v - f0 v : ℝ) : ℂ)) (G 0 - G0 0)
              linarith
          _ ≤ η' + η + η / (3 * ρ) := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hv.1]
              have h1 := hg v hv
              have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
              have h2 : ‖deriv G 0 - deriv G0 0‖ * v ^ 2 ≤ η / (3 * ρ) := by
                calc _ ≤ η / (3 * ρ) * 1 := mul_le_mul hD1 hv2 (by positivity) (by positivity)
                  _ = _ := by ring
              linarith
      calc _ ≤ (η' + η + η / (3 * ρ)) / v ^ 4 := by gcongr
        _ ≤ (η' + η + η / (3 * ρ)) / ρ ^ 2 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) hv4
  have hI : tipI1 G f - tipI1 G0 f0 = ∫ v in Ioo (0 : ℝ) 1, (tipH G f v - tipH G0 f0 v) := by
    unfold tipI1
    exact (integral_sub h.integrableOn_H h0.integrableOn_H).symm
  have hI' : ‖tipI1 G f - tipI1 G0 f0‖ ≤ (η' + η + η / (3 * ρ)) / ρ ^ 2 := by
    rw [hI]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      (by simp) hpt
    simpa using this
  have hid : tipC3 G f - tipC3 G0 f0 = (2 / (π : ℂ)) * (-(G 0 - G0 0) / 3 -
      (deriv G 0 - deriv G0 0) + (tipI1 G f - tipI1 G0 f0)) := by
    unfold tipC3; ring
  rw [hid, norm_mul]
  have h2pi : ‖(2 / (π : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hsum : ‖-(G 0 - G0 0) / 3 - (deriv G 0 - deriv G0 0) + (tipI1 G f - tipI1 G0 f0)‖ ≤
      η / 3 + η / (3 * ρ) + (η' + η + η / (3 * ρ)) / ρ ^ 2 := by
    calc _ ≤ ‖-(G 0 - G0 0) / 3‖ + ‖deriv G 0 - deriv G0 0‖ + ‖tipI1 G f - tipI1 G0 f0‖ := by
          refine (norm_add_le _ _).trans ?_
          have := norm_sub_le (-(G 0 - G0 0) / 3) (deriv G 0 - deriv G0 0)
          linarith
      _ ≤ _ := by
          have : ‖-(G 0 - G0 0) / 3‖ ≤ η / 3 := by
            rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
          linarith
  calc _ ≤ 1 * (η / 3 + η / (3 * ρ) + (η' + η + η / (3 * ρ)) / ρ ^ 2) :=
        mul_le_mul h2pi hsum (norm_nonneg _) zero_le_one
    _ = _ := by ring

end Abstract

lemma aOfBt_xiStar : aOfBt xiStar = 1 := by
  unfold aOfBt; rw [sinh_pi_mul_xiStar]; norm_num

lemma tipC3_one_zero :
    tipC3 (tipG 1 0) (tipF 1 0) = ((-32 / (3 * π) : ℝ) : ℂ) := by
  have := tipC3_xiStar
  rwa [aOfBt_xiStar] at this

lemma norm_ofReal_sub_one (A : ℝ) : ‖((A : ℝ) : ℂ) - 1‖ = |A - 1| := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **`eq:L29b` (uniformity near `(A, Δ) = (1, 0)`).**  There are `δ, r, M, N, C` such that for all
`|A - 1| < δ` and `0 ≤ Δ < δ`: the slit data `(tipG A Δ, tipF A Δ)` satisfy the tip hypotheses
`TipHyp` with these *same* `(r, M, N)` (so `tipW_taylor` gives the `O(|ζ|⁵)` remainder with the
uniform constant `tipCbound r M N`), and
`‖c₃(A, Δ) - (-32/(3π))‖ ≤ C (|A - 1| + Δ)`. -/
theorem tip_uniform : ∃ δ r M N C : ℝ, 0 < δ ∧ 0 < r ∧ r < 1 ∧ 0 ≤ C ∧
    ∀ A Δ : ℝ, |A - 1| < δ → 0 ≤ Δ → Δ < δ →
      TipHyp (tipG A Δ) (tipF A Δ) r M N ∧
      ‖tipC3 (tipG A Δ) (tipF A Δ) - ((-32 / (3 * π) : ℝ) : ℂ)‖ ≤ C * (|A - 1| + Δ) := by
  obtain ⟨ρ, M, hρ, hM0, hb, hdz, hlip⟩ := tipGc_uniform
  obtain ⟨L, hL0, hLf⟩ := tipF_lip
  set δ : ℝ := min (ρ / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδ12 : δ ≤ 1 / 2 := min_le_right _ _
  set r : ℝ := min (1 / 2) (√ρ / 2) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by have := Real.sqrt_pos.2 hρ; positivity)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr2 : 4 * r ^ 2 ≤ ρ := by
    have h1 : r ≤ √ρ / 2 := min_le_right _ _
    have h2 : (√ρ / 2) ^ 2 = ρ / 4 := by rw [div_pow, Real.sq_sqrt hρ.le]; norm_num
    have : r ^ 2 ≤ (√ρ / 2) ^ 2 := by gcongr
    linarith
  set N : ℝ := ∫ v in Ioo (0 : ℝ) 1, tipF 2 1 v with hN
  have hH : ∀ A Δ : ℝ, |A - 1| < δ → 0 ≤ Δ → Δ < δ → TipHyp (tipG A Δ) (tipF A Δ) r M N := by
    intro A Δ hA hΔ0 hΔ
    have hA12 : 1 / 2 ≤ A := by
      have := (abs_lt.1 hA).1; linarith
    have hA0 : 0 ≤ A := by linarith
    have hA2 : A ≤ 2 := by have := (abs_lt.1 hA).2; linarith
    refine ⟨hr0, hr1, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      have := hdz (A : ℂ) (Δ : ℂ) z (by rw [norm_ofReal_sub_one]; linarith)
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ0]; linarith) (by linarith)
      rw [tipG_eq_tipGc]
      exact this.differentiableWithinAt
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [tipG_eq_tipGc]
      exact hb (A : ℂ) (Δ : ℂ) z (by rw [norm_ofReal_sub_one]; linarith)
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ0]; linarith) (by linarith)
    · unfold tipF
      exact (spinL_slitX_integrableOn hA0 hΔ0).const_mul 12
    · have hint : IntegrableOn (fun v : ℝ => tipF A Δ v) (Ioo (0 : ℝ) 1) := by
        unfold tipF
        exact (spinL_slitX_integrableOn hA0 hΔ0).const_mul 12
      have hint2 : IntegrableOn (fun v : ℝ => tipF 2 1 v) (Ioo (0 : ℝ) 1) := by
        unfold tipF
        exact (spinL_slitX_integrableOn (by norm_num) (by norm_num)).const_mul 12
      refine setIntegral_mono_on hint.abs hint2 measurableSet_Ioo (fun v hv => ?_)
      rw [abs_of_nonneg (tipF_nonneg hΔ0 hv.1.le hv.2)]
      exact tipF_mono hA0 hA2 hΔ0 (by linarith) hv.1.le hv.2
    · intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt (hv.2.trans (min_le_left _ _)) (by norm_num)
      rw [tipG_real hA0 hΔ0 hv.1.le hv1, tipF_eq hv.1.le hv1]
  refine ⟨δ, r, M, N, 4 * M / ρ / 3 + 4 * M / ρ / (3 * r ^ 2) +
    (L + 4 * M / ρ + 4 * M / ρ / (3 * r ^ 2)) / (r ^ 2) ^ 2, hδ0, hr0, hr1, ?_, ?_⟩
  · have : 0 ≤ 4 * M / ρ := by positivity
    positivity
  intro A Δ hA hΔ0 hΔ
  refine ⟨hH A Δ hA hΔ0 hΔ, ?_⟩
  have hA12 : 1 / 2 ≤ A := by
    have := (abs_lt.1 hA).1; linarith
  set ε := |A - 1| + Δ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hone : TipHyp (tipG 1 0) (tipF 1 0) r M N :=
    (by simpa using hH 1 0 (by simpa using hδ0) le_rfl hδ0)
  have e10 : tipG 1 0 = tipGc 1 0 := by rw [tipG_eq_tipGc]; simp
  have hD : ∀ z ∈ ball (0 : ℂ) (4 * r ^ 2), ‖tipG A Δ z - tipG 1 0 z‖ ≤ 4 * M / ρ * ε := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [e10, tipG_eq_tipGc]
    have := hlip (A : ℂ) (Δ : ℂ) z (by rw [norm_ofReal_sub_one]; linarith)
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ0]; linarith) (by linarith)
    rwa [norm_ofReal_sub_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ0] at this
  have hg : ∀ v ∈ Ioo (0 : ℝ) 1, |tipF A Δ v - tipF 1 0 v| ≤ L * ε := fun v hv =>
    hLf hA12 hΔ0 hv.1.le hv.2
  have hη : 0 ≤ 4 * M / ρ * ε := by positivity
  have hη' : 0 ≤ L * ε := by positivity
  have key := tipC3_sub_le (hH A Δ hA hΔ0 hΔ) hone hη hη' hD hg
  rw [tipC3_one_zero] at key
  refine key.trans (le_of_eq ?_)
  field_simp

/-- **`eq:L29b`, packaged.**  Near `(A, Δ) = (1, 0)` (`|A - 1| < δ`, `0 ≤ Δ < δ`), with one
`(δ, r, K, C)`: `𝒲_{A,Δ}` is holomorphic and odd on `|ζ| < r`,
`‖𝒲(ζ) - c₁ ζ - c₃ ζ³‖ ≤ K ‖ζ‖⁵` for `‖ζ‖ ≤ r/2`, and
`‖c₃(A, Δ) + 32/(3π)‖ ≤ C (|A - 1| + Δ)`.  (`c₁ = 12 C₁^orig` is `tipC1_eq`.) -/
theorem tip_uniform_taylor : ∃ δ r K C : ℝ, 0 < δ ∧ 0 < r ∧ r < 1 ∧ 0 ≤ K ∧ 0 ≤ C ∧
    ∀ A Δ : ℝ, |A - 1| < δ → 0 ≤ Δ → Δ < δ →
      DifferentiableOn ℂ (tipW (tipG A Δ) (tipF A Δ)) (ball 0 r) ∧
      (∀ ζ : ℂ, ‖ζ‖ < 1 → tipW (tipG A Δ) (tipF A Δ) (-ζ) = -tipW (tipG A Δ) (tipF A Δ) ζ) ∧
      (∀ ζ : ℂ, ‖ζ‖ ≤ r / 2 →
        ‖tipW (tipG A Δ) (tipF A Δ) ζ - tipC1 (tipG A Δ) (tipF A Δ) * ζ -
          tipC3 (tipG A Δ) (tipF A Δ) * ζ ^ 3‖ ≤ K * ‖ζ‖ ^ 5) ∧
      ‖tipC3 (tipG A Δ) (tipF A Δ) - ((-32 / (3 * π) : ℝ) : ℂ)‖ ≤ C * (|A - 1| + Δ) := by
  obtain ⟨δ, r, M, N, C, hδ, hr0, hr1, hC, h⟩ := tip_uniform
  refine ⟨δ, r, tipCbound r M N, C, hδ, hr0, hr1, ?_, hC, ?_⟩
  · have h1 := (h 1 0 (by simpa using hδ) le_rfl hδ).1
    unfold tipCbound tipCJ tipCH tipMK
    have hM := h1.M_nonneg
    have hρ := h1.rho_pos
    have hN : 0 ≤ N := (integral_nonneg fun v => abs_nonneg _).trans h1.norm_le
    positivity
  intro A Δ hA hΔ0 hΔ
  obtain ⟨hh, hc3⟩ := h A Δ hA hΔ0 hΔ
  exact ⟨hh.tipW_differentiableOn, fun ζ hζ => TipHyp.tipW_neg hζ, fun ζ hζ => hh.tipW_taylor hζ, hc3⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_uniform

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_uniform_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_uniform_taylor

end FormalResearch.ModularBootstrap.Spin.SpinZ
