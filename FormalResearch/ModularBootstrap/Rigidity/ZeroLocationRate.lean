module

public import FormalResearch.Complex.Hurwitz
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative zero location near a double zero (abstract part of Theorem R `(R3)` rates)

Abstract complex analysis, no CFT objects.  **Proved.**  Abstract part of `rig:R` (`rigidity.tex`, Theorem R `(R3)`): the
zero-location rates `O(E^{1/12})`, improved to `O(E^{1/6})` for a real double zero, *given* the profile rate `(R1)`
(`sup |Φ_E - Φ_*| = O(E^{1/6})` on a fixed disc).  The rate of `(R1)` itself is not formalised here.

Let `Φ_*` be analytic at `c` with a zero of order exactly `2` there (`analyticOrderAt Φ_* c = 2`; for the application
`Φ_* = (2L_*)^{-1} Ai(-βs)² / (s - s₁*)` at a node `s_n`, `n ≥ 2`, this follows from `Ai(-β s_n) = 0` being simple, so the
cheapest input is the order, not a quantitative bound).  `DoubleZeroBounds` extracts constants `κ, r₀` with
`κ|z-c|² ≤ |Φ_*|` and `κ|z-c| ≤ |Φ_*'|` on `ball c r₀` (`doubleZeroBounds_of_order`).  For `Φ` holomorphic on that disc with
`‖Φ - Φ_*‖ ≤ η` there:

* `zero_location_sqrt`: every zero of `Φ` in `ball c r₀` has `|z-c| ≤ √(η/κ)`;
* `zeroCount_eq_two_of_small`: for `0 < r < r₀` and `η < κ r²`, `Φ` has no zero on `sphere c r` and exactly two zeros with
  multiplicity in `ball c r` (Rouché);
* `double_zero_location_linear`: a double zero `Φ ζ = Φ' ζ = 0` with `|ζ-c| < r₀/2` has `|ζ-c| ≤ 2η/(κ r₀)` (Cauchy estimate
  for `Φ' - Φ_*'`);
* `rate_R3`: with `η = C₀ E^{1/6}`, the zeros are within `C E^{1/12}` and a double zero within `C E^{1/6}`.
-/

@[expose] public section

open Complex Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap

open FormalResearch.ArgPrinciple

/-- Quantitative form of "`f` has a zero of order exactly `2` at `c`" on `ball c r₀`. -/
structure DoubleZeroBounds (f : ℂ → ℂ) (c : ℂ) (κ r₀ : ℝ) : Prop where
  kappa_pos : 0 < κ
  r_pos : 0 < r₀
  diff : DifferentiableOn ℂ f (ball c r₀)
  order : analyticOrderNatAt f c = 2
  lower2 : ∀ z ∈ ball c r₀, κ * ‖z - c‖ ^ 2 ≤ ‖f z‖
  lower1 : ∀ z ∈ ball c r₀, κ * ‖z - c‖ ≤ ‖deriv f z‖

/-- **`rig:R` (R3), abstract, step 1.** An analytic function with a zero of order exactly `2` at `c` satisfies the quantitative
bounds `κ|z-c|² ≤ |f|`, `κ|z-c| ≤ |f'|` on a small disc. -/
theorem doubleZeroBounds_of_order {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c)
    (ho : analyticOrderAt f c = 2) : ∃ κ r₀ : ℝ, DoubleZeroBounds f c κ r₀ := by
  obtain ⟨g, hg, hgc, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := 2)).mp (by simpa using ho)
  have hgn : 0 < ‖g c‖ := norm_pos_iff.mpr hgc
  set h : ℂ → ℂ := fun z => 2 * g z + (z - c) * deriv g z with hh
  have hhc : ContinuousAt h c := by
    have := hg.continuousAt
    have hd : ContinuousAt (deriv g) c := hg.deriv.continuousAt
    fun_prop
  have hhc0 : h c = 2 * g c := by simp [hh]
  have e1 : ∀ᶠ z in 𝓝 c, ‖g c‖ / 2 < ‖g z‖ := by
    have := (hg.continuousAt.norm).eventually (lt_mem_nhds (show ‖g c‖ / 2 < ‖g c‖ by linarith))
    exact this
  have e2 : ∀ᶠ z in 𝓝 c, ‖g c‖ < ‖h z‖ := by
    have := (hhc.norm).eventually (lt_mem_nhds (show ‖g c‖ < ‖h c‖ by
      rw [hhc0, norm_mul]; simp; linarith))
    exact this
  have e3 : ∀ᶠ z in 𝓝 c, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have e4 : ∀ᶠ z in 𝓝 c, AnalyticAt ℂ f z := hf.eventually_analyticAt
  have e5 : ∀ᶠ z in 𝓝 c, f =ᶠ[𝓝 z] fun w => (w - c) ^ 2 • g w := by
    have := hfg.eventually_nhds
    exact this
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp (e1.and (e2.and (e3.and (e4.and e5))))
  have hderiv : ∀ z ∈ ball c r₀, deriv f z = (z - c) * h z := by
    intro z hz
    obtain ⟨-, -, hgz, -, hez⟩ := hball z hz
    rw [hez.deriv_eq]
    have hd : HasDerivAt (fun w => (w - c) ^ 2 • g w) _ z :=
      (((hasDerivAt_id z).sub_const c).pow 2).smul hgz.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simp only [hh, smul_eq_mul]
    simp; ring
  refine ⟨‖g c‖ / 2, r₀, ⟨by positivity, hr₀, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    exact (hball z hz).2.2.2.1.differentiableAt.differentiableWithinAt
  · rw [analyticOrderNatAt, ho]; rfl
  · intro z hz
    obtain ⟨h1, -, -, -, hez⟩ := hball z hz
    rw [hez.eq_of_nhds]
    simp only [smul_eq_mul, norm_mul, norm_pow]
    nlinarith only [h1, sq_nonneg ‖z - c‖]
  · intro z hz
    obtain ⟨-, h2, -⟩ := hball z hz
    rw [hderiv z hz, norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (show ‖g c‖ / 2 ≤ ‖h z‖ by linarith only [h2, hgn])
      (norm_nonneg (z - c))]

variable {Φ Φs : ℂ → ℂ} {c : ℂ} {κ r₀ η : ℝ}

/-- **`rig:R` (R3), abstract, step 2.** Every zero of `Φ` in the disc satisfies `κ|z-c|² ≤ η`, i.e. `|z-c| ≤ √(η/κ)`. -/
theorem zero_location_sqrt (hΦs : DoubleZeroBounds Φs c κ r₀)
    (hclose : ∀ z ∈ ball c r₀, ‖Φ z - Φs z‖ ≤ η) {z : ℂ} (hz : z ∈ ball c r₀) (h0 : Φ z = 0) :
    ‖z - c‖ ≤ √(η / κ) := by
  have h1 := hclose z hz
  have h2 := hΦs.lower2 z hz
  rw [h0, zero_sub, norm_neg] at h1
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hΦs.kappa_pos]
  nlinarith only [h1, h2]

/-- **`rig:R` (R3), abstract, step 3 (Rouché).** For `0 < r < r₀` and `η < κ r²`, `Φ` has no zero on `sphere c r` and
exactly two zeros with multiplicity in `ball c r`. -/
theorem zeroCount_eq_two_of_small (hΦs : DoubleZeroBounds Φs c κ r₀) (hΦ : DifferentiableOn ℂ Φ (ball c r₀))
    (hclose : ∀ z ∈ ball c r₀, ‖Φ z - Φs z‖ ≤ η) {r : ℝ} (hr : 0 < r) (hrR : r < r₀) (hη : η < κ * r ^ 2) :
    (∀ z ∈ sphere c r, Φ z ≠ 0) ∧ zeroCount Φ c r = 2 := by
  have hsph : ∀ z ∈ sphere c r, ‖Φ z - Φs z‖ < ‖Φs z‖ := by
    intro z hz
    have hzb : z ∈ ball c r₀ := by
      rw [mem_ball, mem_sphere.mp hz]; exact hrR
    have h1 := hclose z hzb
    have h2 := hΦs.lower2 z hzb
    have : ‖z - c‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
    rw [this] at h2
    linarith only [h1, h2, hη]
  refine ⟨fun z hz h0 => ?_, ?_⟩
  · have := hsph z hz
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  · rw [rouche hr hrR hΦ hΦs.diff hsph]
    rw [zeroCount_eq_orderNat hΦs.diff hr hrR hrR (ρ := r₀)
      (fun z hz hzr => ?_), hΦs.order]
    have h2 := hΦs.lower2 z (by rwa [mem_ball])
    have hpos : 0 < ‖z - c‖ := by rw [← dist_eq_norm]; exact hz
    intro h0
    rw [h0, norm_zero] at h2
    have := mul_pos hΦs.kappa_pos (pow_pos hpos 2)
    linarith only [h2, this]

/-- **`rig:R` (R3), abstract, step 4: double zero.** A double zero `Φ ζ = Φ' ζ = 0` with `|ζ - c| < r₀/2` satisfies the
linear bound `|ζ - c| ≤ 2η/(κ r₀)` (Cauchy estimate for `Φ' - Φs'` on `ball ζ (r₀/2)`). -/
theorem double_zero_location_linear (hΦs : DoubleZeroBounds Φs c κ r₀) (hΦ : DifferentiableOn ℂ Φ (ball c r₀))
    (hclose : ∀ z ∈ ball c r₀, ‖Φ z - Φs z‖ ≤ η) {ζ : ℂ} (hζ : ‖ζ - c‖ < r₀ / 2)
    (hd0 : deriv Φ ζ = 0) : ‖ζ - c‖ ≤ 2 * η / (κ * r₀) := by
  have hr := hΦs.r_pos
  have hκ := hΦs.kappa_pos
  have hsub : closedBall ζ (r₀ / 2) ⊆ ball c r₀ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - c‖ = ‖(w - ζ) + (ζ - c)‖ := by ring_nf
      _ ≤ ‖w - ζ‖ + ‖ζ - c‖ := norm_add_le _ _
      _ < r₀ := by linarith
  have hζb : ζ ∈ ball c r₀ := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hD : DifferentiableOn ℂ (fun z => Φ z - Φs z) (ball c r₀) := hΦ.sub hΦs.diff
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := ζ) (R := r₀ / 2) (f := fun z => Φ z - Φs z)
    (C := η) (by positivity) (hD.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl (fun z hz => hclose z (hsub (sphere_subset_closedBall hz)))
  have hdA := (hΦ.differentiableAt (isOpen_ball.mem_nhds hζb))
  have hdB := (hΦs.diff.differentiableAt (isOpen_ball.mem_nhds hζb))
  rw [deriv_fun_sub hdA hdB, hd0, zero_sub, norm_neg] at hcauchy
  have h1 := hΦs.lower1 ζ hζb
  rw [le_div_iff₀ (by positivity)]
  have h3 : ‖deriv Φs ζ‖ * r₀ ≤ 2 * η := by
    have := (le_div_iff₀ (show 0 < r₀ / 2 by positivity)).mp hcauchy
    linarith only [this]
  nlinarith only [h1, h3, hr]

lemma rpow_twelfth_sq {E : ℝ} (hE : 0 < E) : E ^ (1 / 6 : ℝ) = (E ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hE.le]; norm_num

/-- **`rig:R` (R3), abstract rates (headline).**  Let `Φs` have a double zero at `c` (`DoubleZeroBounds`) and let `Φ E`
(`E` abstract, `0 < E ≤ E₀`) be holomorphic on `ball c r₀` with the profile rate `(R1)`
`‖Φ E - Φs‖ ≤ C₀ E^{1/6}` there.  Then there is `C` such that for all such `E`:
every zero of `Φ E` in the disc is within `C E^{1/12}` of `c`, and any `ζ` with `|ζ - c| < r₀/2` and `(Φ E)' ζ = 0`
(in particular a real double zero) is within `C E^{1/6}` of `c`;
and for each `r ∈ (0, r₀)`, for `E` small enough `Φ E` has exactly two zeros with multiplicity in `ball c r`
and none on its boundary circle.  Abstract part of `rig:R` (R3); the rate `(R1)` is not formalised. -/
theorem rate_R3 (hΦs : DoubleZeroBounds Φs c κ r₀) {Φ : ℝ → ℂ → ℂ} {E₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hE₀ : 0 < E₀)
    (hdiff : ∀ E, 0 < E → E ≤ E₀ → DifferentiableOn ℂ (Φ E) (ball c r₀))
    (hrate : ∀ E, 0 < E → E ≤ E₀ → ∀ z ∈ ball c r₀, ‖Φ E z - Φs z‖ ≤ C₀ * E ^ (1 / 6 : ℝ)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ E, 0 < E → E ≤ E₀ →
      (∀ z ∈ ball c r₀, Φ E z = 0 → ‖z - c‖ ≤ C * E ^ (1 / 12 : ℝ)) ∧
      (∀ ζ : ℂ, ‖ζ - c‖ < r₀ / 2 → deriv (Φ E) ζ = 0 → ‖ζ - c‖ ≤ C * E ^ (1 / 6 : ℝ))) ∧
    ∀ r : ℝ, 0 < r → r < r₀ → ∃ E₁ : ℝ, 0 < E₁ ∧ E₁ ≤ E₀ ∧ ∀ E, 0 < E → E ≤ E₁ →
      (∀ z ∈ sphere c r, Φ E z ≠ 0) ∧ zeroCount (Φ E) c r = 2 := by
  have hκ := hΦs.kappa_pos
  have hr₀ := hΦs.r_pos
  refine ⟨⟨max (√(C₀ / κ)) (2 * C₀ / (κ * r₀)), le_max_of_le_left (Real.sqrt_nonneg _), fun E hE hEE => ⟨?_, ?_⟩⟩, ?_⟩
  · intro z hz h0
    have h := zero_location_sqrt hΦs (hrate E hE hEE) hz h0
    have hE12 : 0 ≤ E ^ (1 / 12 : ℝ) := by positivity
    have : √(C₀ * E ^ (1 / 6 : ℝ) / κ) = √(C₀ / κ) * E ^ (1 / 12 : ℝ) := by
      rw [rpow_twelfth_sq hE, mul_div_right_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq hE12]
    rw [this] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE12)
  · intro ζ hζ hd0
    have h := double_zero_location_linear hΦs (hdiff E hE hEE) (hrate E hE hEE) hζ hd0
    have : 2 * (C₀ * E ^ (1 / 6 : ℝ)) / (κ * r₀) = 2 * C₀ / (κ * r₀) * E ^ (1 / 6 : ℝ) := by ring
    rw [this] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro r hr hrR
    set x : ℝ := κ * r ^ 2 / (2 * (C₀ + 1)) with hx
    have hxpos : 0 < x := by positivity
    refine ⟨min E₀ (x ^ 6), lt_min hE₀ (by positivity), min_le_left _ _, fun E hE hEE => ?_⟩
    have hE1 : E ^ (1 / 6 : ℝ) ≤ x := by
      calc E ^ (1 / 6 : ℝ) ≤ (x ^ 6) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hE.le (hEE.trans (min_le_right _ _)) (by norm_num)
        _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    have hlt : C₀ * E ^ (1 / 6 : ℝ) < κ * r ^ 2 := by
      have h1 : C₀ * E ^ (1 / 6 : ℝ) ≤ C₀ * x := mul_le_mul_of_nonneg_left hE1 hC₀
      have h2 : C₀ * x < κ * r ^ 2 := by
        rw [hx, mul_div_assoc', div_lt_iff₀ (by positivity)]
        have : 0 < κ * r ^ 2 := by positivity
        nlinarith only [this, hC₀]
      exact h1.trans_lt h2
    exact zeroCount_eq_two_of_small hΦs (hdiff E hE (hEE.trans (min_le_left _ _))) (hrate E hE
      (hEE.trans (min_le_left _ _))) hr hrR hlt

/-- **`rig:R` (R3), abstract, from the order.** `Φs` analytic at `c` with `analyticOrderAt Φs c = 2` (the form that
is cheapest to check for `Φs = (2L_*)⁻¹ Ai(-β s)² / (s - s₁*)` at a node `s_n`, `n ≥ 2`).  There are `κ, r₀ > 0` such
that for any family `Φ : ι → ℂ → ℂ` indexed by a filter `p`, with error parameters `E : ι → ℝ` (`0 < E j`, `E → 0`),
holomorphic on `ball c r₀` and with `‖Φ j - Φs‖ ≤ C₀ (E j)^{1/6}` there: the zeros lie within `C (E j)^{1/12}` of `c`,
the double zeros (`deriv (Φ j) ζ = 0`) in `ball c (r₀/2)` within `C (E j)^{1/6}`, and every circle `sphere c r`,
`0 < r < r₀`, is eventually zero-free with exactly two zeros inside.  A sequence family with non-injective `E` is the
case `ι = ℕ`, `p = atTop`. -/
theorem rate_R3_of_order {Φs : ℂ → ℂ} (hf : AnalyticAt ℂ Φs c) (ho : analyticOrderAt Φs c = 2) :
    ∃ κ r₀ : ℝ, 0 < κ ∧ 0 < r₀ ∧
      ∀ {ι : Type*} {p : Filter ι} {Φ : ι → ℂ → ℂ} {E : ι → ℝ} {C₀ : ℝ},
        0 ≤ C₀ →
        (∀ᶠ j in p, 0 < E j) →
        Tendsto E p (nhds 0) →
        (∀ᶠ j in p, DifferentiableOn ℂ (Φ j) (ball c r₀)) →
        (∀ᶠ j in p, ∀ z ∈ ball c r₀, ‖Φ j z - Φs z‖ ≤ C₀ * (E j) ^ (1 / 6 : ℝ)) →
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ j in p,
          (∀ z ∈ ball c r₀, Φ j z = 0 → ‖z - c‖ ≤ C * (E j) ^ (1 / 12 : ℝ)) ∧
          (∀ ζ : ℂ, ‖ζ - c‖ < r₀ / 2 → deriv (Φ j) ζ = 0 →
            ‖ζ - c‖ ≤ C * (E j) ^ (1 / 6 : ℝ))) ∧
        (∀ r : ℝ, 0 < r → r < r₀ → ∀ᶠ j in p,
          (∀ z ∈ sphere c r, Φ j z ≠ 0) ∧ zeroCount (Φ j) c r = 2) := by
  obtain ⟨κ, r₀, hdz⟩ := doubleZeroBounds_of_order hf ho
  have hκ : 0 < κ := hdz.kappa_pos
  have hr₀ : 0 < r₀ := hdz.r_pos
  refine ⟨κ, r₀, hκ, hr₀, fun {ι p Φ E C₀} hC₀ hE_pos hE_lim hdiff hrate => ?_⟩
  let C : ℝ := max (Real.sqrt (C₀ / κ)) (2 * C₀ / (κ * r₀)) + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have hnn : 0 ≤ max (Real.sqrt (C₀ / κ)) (2 * C₀ / (κ * r₀)) :=
      le_max_of_le_left (Real.sqrt_nonneg _)
    linarith only [hnn]
  refine ⟨⟨C, hC_pos, ?_⟩, fun r hr hrR => ?_⟩
  · filter_upwards [hE_pos, hdiff, hrate] with j hEj hdj hrj
    refine ⟨fun z hz h0 => ?_, fun ζ hζ hd0 => ?_⟩
    · have h := zero_location_sqrt hdz hrj hz h0
      have hE12 : 0 ≤ (E j) ^ (1 / 12 : ℝ) := Real.rpow_nonneg hEj.le _
      have hsq : Real.sqrt (C₀ * (E j) ^ (1 / 6 : ℝ) / κ) =
          Real.sqrt (C₀ / κ) * (E j) ^ (1 / 12 : ℝ) := by
        rw [rpow_twelfth_sq hEj, mul_div_right_comm, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hE12]
      rw [hsq] at h
      have hleC : Real.sqrt (C₀ / κ) ≤ C := by
        dsimp [C]; linarith only [le_max_left (Real.sqrt (C₀ / κ)) (2 * C₀ / (κ * r₀))]
      exact h.trans (mul_le_mul_of_nonneg_right hleC hE12)
    · have h := double_zero_location_linear hdz hdj hrj hζ hd0
      have heq : 2 * (C₀ * (E j) ^ (1 / 6 : ℝ)) / (κ * r₀) =
          (2 * C₀ / (κ * r₀)) * (E j) ^ (1 / 6 : ℝ) := by ring
      rw [heq] at h
      have hE6 : 0 ≤ (E j) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hEj.le _
      have hleC : 2 * C₀ / (κ * r₀) ≤ C := by
        dsimp [C]; linarith only [le_max_right (Real.sqrt (C₀ / κ)) (2 * C₀ / (κ * r₀))]
      exact h.trans (mul_le_mul_of_nonneg_right hleC hE6)
  · let x : ℝ := κ * r ^ 2 / (2 * (C₀ + 1))
    have hx_pos : 0 < x := by positivity
    have hE_lt : ∀ᶠ j in p, E j < x ^ 6 :=
      hE_lim.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < x ^ 6))
    filter_upwards [hE_pos, hE_lt, hdiff, hrate] with j hEj hEx hdj hrj
    have hE1 : (E j) ^ (1 / 6 : ℝ) ≤ x := by
      calc (E j) ^ (1 / 6 : ℝ) ≤ (x ^ 6) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hEj.le hEx.le (by norm_num)
        _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hlt : C₀ * (E j) ^ (1 / 6 : ℝ) < κ * r ^ 2 := by
      have h1 : C₀ * (E j) ^ (1 / 6 : ℝ) ≤ C₀ * x := mul_le_mul_of_nonneg_left hE1 hC₀
      have h2 : C₀ * x < κ * r ^ 2 := by
        dsimp [x]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        have hkr_pos : 0 < κ * r ^ 2 := by positivity
        nlinarith only [hkr_pos, hC₀]
      exact h1.trans_lt h2
    exact zeroCount_eq_two_of_small hdz hdj hrj hr hrR hlt

/-- info: 'FormalResearch.ModularBootstrap.doubleZeroBounds_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms doubleZeroBounds_of_order

/-- info: 'FormalResearch.ModularBootstrap.zero_location_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_location_sqrt

/-- info: 'FormalResearch.ModularBootstrap.zeroCount_eq_two_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroCount_eq_two_of_small

/-- info: 'FormalResearch.ModularBootstrap.double_zero_location_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms double_zero_location_linear

/-- info: 'FormalResearch.ModularBootstrap.rate_R3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_R3

/-- info: 'FormalResearch.ModularBootstrap.rate_R3_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_R3_of_order

end FormalResearch.ModularBootstrap
