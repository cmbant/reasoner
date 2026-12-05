module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipUnif

/-!
# SPIN-Z Part L (L3b): the tip expansion is uniform on compact real parameter sets (`eq:L29a`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, "The two tip expansions":
"This gives a uniform radius on compact real sets with `A > 0` and joint holomorphy in
`(v², A, Δ)` near `(0, 1, 0)`."

`SpinZTipUnif.tip_uniform` is the neighbourhood of `(A, Δ) = (1, 0)` (with the sharp value of
`c₃`).  Here: for every `0 < A₁ ≤ A₂` and `0 ≤ Δ₂` one `(r, M, N)` with `TipHyp` for all real
`(A, Δ) ∈ [A₁, A₂] × [0, Δ₂]`, and a uniform bound on `‖c₃(A, Δ)‖`.

Route: the chain `TipGood` of the joint-holomorphy argument holds at every real `(A, Δ, 0)` with
`A > 0`, `Δ ≥ 0` (`tipGood_real_zero`; `x = arsinh(√A)/π > 0`), and is open in `(A, Δ, z)`.  The
compact set `K = [A₁, A₂] × [0, Δ₂] × {0}` therefore has a closed thickening `cthickening R K`
inside the good set, on which the jointly holomorphic continuation `tipGc` is continuous, hence
bounded (this replaces the finite subcover by the Lebesgue-number form of compactness).  The
`N`-field is the monotonicity `0 ≤ tipF A Δ ≤ tipF A₂ Δ₂`, and `‖c₃‖` is bounded by `M`, `N` and
`r` alone (`TipHyp.integral_norm_H_le`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- The chain `TipGood` at `z = 0` holds at every real `A > 0`, `Δ ≥ 0`. -/
lemma tipGood_real_zero {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 ≤ Δ) :
    TipGood (A : ℂ) (Δ : ℂ) 0 := by
  have hslit : ∀ x : ℝ, 0 < x → ((x : ℝ) : ℂ) ∈ Complex.slitPlane := fun x hx =>
    Complex.ofReal_mem_slitPlane.2 hx
  have hq : ((A : ℂ) + 0) / (1 - 0) = ((A : ℝ) : ℂ) := by simp
  have hS : tipSc (A : ℂ) 0 = ((√A : ℝ) : ℂ) := by
    unfold tipSc
    rw [hq, csqrt_ofReal hA.le]
  have hsA : 0 < √A := Real.sqrt_pos.2 hA
  have h2 : (1 : ℂ) + tipSc (A : ℂ) 0 ^ 2 = ((1 + A : ℝ) : ℂ) := by
    rw [hS]
    have : (√A) ^ 2 = A := Real.sq_sqrt hA.le
    push_cast
    rw [← Complex.ofReal_pow, this]
  have hT : tipTc (A : ℂ) 0 = ((√(1 + A) : ℝ) : ℂ) := by
    unfold tipTc; rw [h2, csqrt_ofReal (by linarith)]
  have hY : tipYc (A : ℂ) 0 = ((√A + √(1 + A) : ℝ) : ℂ) := by
    unfold tipYc; rw [hS, hT]; push_cast; rfl
  have h1A : 1 < √(1 + A) := by
    exact (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hypos : 1 < √A + √(1 + A) := by linarith
  have hX : tipXc (A : ℂ) 0 = ((Real.log (√A + √(1 + A)) / π : ℝ) : ℂ) := by
    unfold tipXc; rw [hY, ← Complex.ofReal_log (by linarith), ← Complex.ofReal_div]
  have hxpos : 0 < Real.log (√A + √(1 + A)) / π :=
    div_pos (Real.log_pos hypos) Real.pi_pos
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [hq]; exact hslit A hA
  · rw [h2]; exact hslit _ (by linarith)
  · rw [hY]; exact hslit _ (by linarith)
  · rw [hX]
    have : ((Real.log (√A + √(1 + A)) / π : ℝ) : ℂ) ^ 2 + (Δ : ℂ) =
        (((Real.log (√A + √(1 + A)) / π) ^ 2 + Δ : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact hslit _ (by positivity)

/-- The good set of the chain is open. -/
lemma isOpen_tipGood : IsOpen {p : E3 | TipGood p.1 p.2.1 p.2.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact tipGood_eventually hp

/-- `‖c₃‖` is bounded in terms of `(r, M, N)` alone. -/
lemma TipHyp.norm_tipC3_le {G : ℂ → ℂ} {f : ℝ → ℝ} {r M N : ℝ} (h : TipHyp G f r M N) :
    ‖tipC3 G f‖ ≤ M / 3 + M / (3 * r ^ 2) + (tipCH r M + N / (r ^ 2) ^ 2) := by
  have h1 := h.norm_G0_le
  have h2 := h.norm_G1_le
  have hI : ‖tipI1 G f‖ ≤ tipCH r M + N / (r ^ 2) ^ 2 := by
    unfold tipI1
    exact (norm_integral_le_integral_norm _).trans h.integral_norm_H_le
  have h2pi : ‖(2 / (π : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hsum : ‖-(G 0) / 3 - deriv G 0 + tipI1 G f‖ ≤
      M / 3 + M / (3 * r ^ 2) + (tipCH r M + N / (r ^ 2) ^ 2) := by
    calc _ ≤ ‖-(G 0) / 3‖ + ‖deriv G 0‖ + ‖tipI1 G f‖ := by
          refine (norm_add_le _ _).trans ?_
          have := norm_sub_le (-(G 0) / 3) (deriv G 0)
          linarith
      _ ≤ _ := by
          have : ‖-(G 0) / 3‖ ≤ M / 3 := by
            rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
          linarith
  unfold tipC3
  rw [norm_mul]
  calc _ ≤ 1 * (M / 3 + M / (3 * r ^ 2) + (tipCH r M + N / (r ^ 2) ^ 2)) :=
        mul_le_mul h2pi hsum (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- **Uniformity of the tip expansion on compact real parameter sets** (`eq:L29a`, `eq:L29b`; paper:
"a uniform radius on compact real sets with `A > 0`").  For `0 < A₁ ≤ A₂` and `0 ≤ Δ₂` there is one
`(r, M, N, C)` such that for all real `A ∈ [A₁, A₂]`, `Δ ∈ [0, Δ₂]` the slit data
`(tipG A Δ, tipF A Δ)` satisfy `TipHyp` with these same `(r, M, N)` (so `tipW_taylor` gives the
`O(|ζ|⁵)` remainder with the uniform constant `tipCbound r M N`), and `‖c₃(A, Δ)‖ ≤ C`.  (The
sharp `c₃ = -32/(3π) + O(|A-1| + Δ)` is the neighbourhood statement `tip_uniform`.) -/
theorem tip_uniform_compact {A₁ A₂ Δ₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : A₁ ≤ A₂) (hΔ₂ : 0 ≤ Δ₂) :
    ∃ r M N C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧
    ∀ A Δ : ℝ, A₁ ≤ A → A ≤ A₂ → 0 ≤ Δ → Δ ≤ Δ₂ →
      TipHyp (tipG A Δ) (tipF A Δ) r M N ∧ ‖tipC3 (tipG A Δ) (tipF A Δ)‖ ≤ C := by
  -- the compact parameter set, embedded at `z = 0`
  set K : Set E3 := (fun p : ℝ × ℝ => (((p.1 : ℝ) : ℂ), ((p.2 : ℝ) : ℂ), (0 : ℂ))) ''
    (Icc A₁ A₂ ×ˢ Icc 0 Δ₂) with hK
  have hKc : IsCompact K :=
    ((isCompact_Icc).prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ {p : E3 | TipGood p.1 p.2.1 p.2.2} := by
    rintro _ ⟨⟨A, Δ⟩, ⟨hA, hΔ⟩, rfl⟩
    exact tipGood_real_zero (hA₁.trans_le hA.1) hΔ.1
  obtain ⟨R, hR, hRU⟩ := hKc.exists_cthickening_subset_open isOpen_tipGood hKU
  have hcomp : IsCompact (cthickening R K) := hKc.cthickening
  have hcont : ContinuousOn (fun p : E3 => tipGc p.1 p.2.1 p.2.2) (cthickening R K) := by
    intro p hp
    exact (dG (hRU hp)).continuousAt.continuousWithinAt
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn hcont
  set M := max M0 0 with hMdef
  have hM0' : 0 ≤ M := le_max_right _ _
  -- membership of `(A, Δ, z)` in the thickening
  have hmem : ∀ A Δ : ℝ, A₁ ≤ A → A ≤ A₂ → 0 ≤ Δ → Δ ≤ Δ₂ → ∀ z : ℂ, ‖z‖ ≤ R →
      ((A : ℂ), (Δ : ℂ), z) ∈ cthickening R K := by
    intro A Δ hA1 hA2 hΔ0 hΔ1 z hz
    refine mem_cthickening_of_dist_le _ ((A : ℂ), (Δ : ℂ), (0 : ℂ)) R K
      ⟨(A, Δ), ⟨⟨hA1, hA2⟩, ⟨hΔ0, hΔ1⟩⟩, rfl⟩ ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, dist_zero_right]
    exact max_le hR.le (max_le hR.le hz)
  set r : ℝ := min (1 / 2) (√R / 2) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by have := Real.sqrt_pos.2 hR; positivity)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr2 : 4 * r ^ 2 ≤ R := by
    have h1 : r ≤ √R / 2 := min_le_right _ _
    have h2 : (√R / 2) ^ 2 = R / 4 := by rw [div_pow, Real.sq_sqrt hR.le]; norm_num
    have : r ^ 2 ≤ (√R / 2) ^ 2 := by gcongr
    linarith
  have hA20 : 0 ≤ A₂ := by linarith
  set N : ℝ := ∫ v in Ioo (0 : ℝ) 1, tipF A₂ Δ₂ v with hN
  have hH : ∀ A Δ : ℝ, A₁ ≤ A → A ≤ A₂ → 0 ≤ Δ → Δ ≤ Δ₂ →
      TipHyp (tipG A Δ) (tipF A Δ) r M N := by
    intro A Δ hA1 hA2 hΔ0 hΔ1
    have hA0 : 0 ≤ A := by linarith
    have hgood : ∀ z : ℂ, ‖z‖ ≤ R → TipGood (A : ℂ) (Δ : ℂ) z := fun z hz =>
      hRU (hmem A Δ hA1 hA2 hΔ0 hΔ1 z hz)
    refine ⟨hr0, hr1, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      have := dG (hgood z (by linarith))
      rw [tipG_eq_tipGc]
      exact (DifferentiableAt.comp (g := fun p : E3 => tipGc p.1 p.2.1 p.2.2)
        (f := fun w : ℂ => (((A : ℂ), (Δ : ℂ), w) : E3)) z this (by fun_prop)).differentiableWithinAt
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [tipG_eq_tipGc]
      exact (hM0 _ (hmem A Δ hA1 hA2 hΔ0 hΔ1 z (by linarith))).trans (le_max_left _ _)
    · unfold tipF
      exact (spinL_slitX_integrableOn hA0 hΔ0).const_mul 12
    · have hint : IntegrableOn (fun v : ℝ => tipF A Δ v) (Ioo (0 : ℝ) 1) := by
        unfold tipF
        exact (spinL_slitX_integrableOn hA0 hΔ0).const_mul 12
      have hint2 : IntegrableOn (fun v : ℝ => tipF A₂ Δ₂ v) (Ioo (0 : ℝ) 1) := by
        unfold tipF
        exact (spinL_slitX_integrableOn hA20 hΔ₂).const_mul 12
      refine setIntegral_mono_on hint.abs hint2 measurableSet_Ioo (fun v hv => ?_)
      rw [abs_of_nonneg (tipF_nonneg hΔ0 hv.1.le hv.2)]
      exact tipF_mono hA0 hA2 hΔ0 hΔ1 hv.1.le hv.2
    · intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt (hv.2.trans (min_le_left _ _)) (by norm_num)
      rw [tipG_real hA0 hΔ0 hv.1.le hv1, tipF_eq hv.1.le hv1]
  refine ⟨r, M, N, M / 3 + M / (3 * r ^ 2) + (tipCH r M + N / (r ^ 2) ^ 2), hr0, hr1, ?_, ?_⟩
  · have h := hH A₁ 0 le_rfl hA₂ le_rfl hΔ₂
    exact (norm_nonneg _).trans h.norm_tipC3_le
  · intro A Δ hA1 hA2 hΔ0 hΔ1
    have h := hH A Δ hA1 hA2 hΔ0 hΔ1
    exact ⟨h, h.norm_tipC3_le⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_uniform_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_uniform_compact

end FormalResearch.ModularBootstrap.Spin.SpinZ
