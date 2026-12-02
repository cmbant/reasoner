module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue

/-! # A5 step (4a-i): Cauchy jets of a bounded holomorphic amplitude on the real axis

For `A` holomorphic and bounded by `M` on `ball 0 R`, the real trace `Ar v = Re A(-v)` has
`Ar 0 = A0`, `Ar' 0 = A1` and Taylor remainder `|Ar v - A0 - A1 v| <= (25 M / R^2) v^2` for `|v| < R`
and `|Ar' v - A1| <= (25 M / R^2) |v|` for `|v| <= R/2`.  This is the input of
`UpperA5WindowFinitePart.weighted_window_finite_part` with `B = 25 M / R^2 ~ lambda^2`.
Class: proved. -/

@[expose] public section

open Set Metric Complex Filter Topology

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPJet

/-- Second derivative bound `‖A''(w)‖ ≤ 25 M / R²` for `‖w‖ ≤ R/2`. -/
theorem deriv2_bound {A : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hA : DifferentiableOn ℂ A (ball 0 R))
    (hM : ∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    ‖deriv (deriv A) w‖ ≤ 25 * M / R ^ 2 := by
  have hopen : IsOpen (ball (0 : ℂ) R) := isOpen_ball
  have hdA : DifferentiableOn ℂ (deriv A) (ball 0 R) := hA.deriv hopen
  have hR5 : 0 < R / 5 := by positivity
  -- bound on `deriv A` on the sphere of radius R/5 around w
  have hsph : ∀ u ∈ sphere w (R / 5), ‖deriv A u‖ ≤ 5 * M / R := by
    intro u hu
    have hu' : ‖u - w‖ = R / 5 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
    have hun : ‖u‖ ≤ 7 * R / 10 := by
      have := norm_le_norm_add_norm_sub' u w
      have h2 : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := by
        have := norm_add_le w (u - w)
        simpa using this
      linarith only [h2, hu', hw]
    have hcl : closedBall u (R / 5) ⊆ ball 0 R := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have h2 : ‖z‖ ≤ ‖u‖ + ‖z - u‖ := by
        have := norm_add_le u (z - u)
        simpa using this
      linarith only [h2, hz, hun, hR]
    have hd : DiffContOnCl ℂ A (ball u (R / 5)) :=
      (hA.mono (by rw [closure_ball _ hR5.ne']; exact hcl)).diffContOnCl
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR5 hd
      (C := M) (fun z hz => hM z (hcl (sphere_subset_closedBall hz)))
    calc ‖deriv A u‖ ≤ M / (R / 5) := this
      _ = 5 * M / R := by field_simp
  have hcl2 : closedBall w (R / 5) ⊆ ball 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have h2 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
      have := norm_add_le w (z - w)
      simpa using this
    linarith only [h2, hz, hw, hR]
  have hd2 : DiffContOnCl ℂ (deriv A) (ball w (R / 5)) :=
    (hdA.mono (by rw [closure_ball _ hR5.ne']; exact hcl2)).diffContOnCl
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR5 hd2 (C := 5 * M / R) hsph
  calc ‖deriv (deriv A) w‖ ≤ 5 * M / R / (R / 5) := this
    _ = 25 * M / R ^ 2 := by field_simp; ring

/-- First derivative bound `‖A'(0)‖ ≤ M / R`. -/
theorem deriv1_zero_bound {A : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hA : DifferentiableOn ℂ A (ball 0 R))
    (hM : ∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ M) : ‖deriv A 0‖ ≤ M / R := by
  have hle : ∀ r : ℝ, 0 < r → r < R → ‖deriv A 0‖ ≤ M / r := by
    intro r hr hrR
    have hcl : closedBall (0 : ℂ) r ⊆ ball 0 R := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]; linarith only [hz, hrR]
    have hd : DiffContOnCl ℂ A (ball 0 r) :=
      (hA.mono (by rw [closure_ball _ hr.ne']; exact hcl)).diffContOnCl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
      (fun z hz => hM z (hcl (sphere_subset_closedBall hz)))
  have hlim : Filter.Tendsto (fun r : ℝ => M / r) (𝓝[<] R) (𝓝 (M / R)) :=
    (tendsto_const_nhds.div tendsto_id hR.ne').mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show 0 < R from hR)] with r hr
  exact hle r hr.1 hr.2

/-- The real trace `Ar v = Re A(-v)`. -/
noncomputable def realTrace (A : ℂ → ℂ) (v : ℝ) : ℝ := (A ((-v : ℝ) : ℂ)).re

theorem hasDerivAt_realTrace {A : ℂ → ℂ} {R : ℝ} (hA : DifferentiableOn ℂ A (ball 0 R)) {v : ℝ}
    (hv : |v| < R) :
    HasDerivAt (realTrace A) (-(deriv A ((-v : ℝ) : ℂ)).re) v := by
  have hmem : ((-v : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hv
  have hAd : HasDerivAt A (deriv A ((-v : ℝ) : ℂ)) ((-v : ℝ) : ℂ) :=
    ((hA.differentiableAt (isOpen_ball.mem_nhds hmem))).hasDerivAt
  have hneg : HasDerivAt (fun x : ℝ => ((-x : ℝ) : ℂ)) (-1 : ℂ) v := by
    have := (hasDerivAt_neg v).ofReal_comp
    simpa using this
  have hc := hAd.comp_ofReal
  have h1 : HasDerivAt (fun x : ℝ => A ((-x : ℝ) : ℂ)) (deriv A ((-v : ℝ) : ℂ) * (-1)) v := by
    have := hAd.scomp v hneg
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using this
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt v h1
  unfold realTrace
  simpa [Function.comp_def] using h2

/-- Taylor remainder of the real trace (all `|v| < R`). -/
theorem realTrace_remainder {A : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hA : DifferentiableOn ℂ A (ball 0 R))
    (hM : ∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ M) {v : ℝ} (hv : |v| < R) :
    |realTrace A v - realTrace A 0 - (-(deriv A 0).re) * v| ≤ 25 * M / R ^ 2 * v ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR))
  have hK : 0 ≤ 25 * M / R ^ 2 := by positivity
  set K := 25 * M / R ^ 2 with hKdef
  -- complex remainder
  have hrem : ‖A ((-v : ℝ) : ℂ) - A 0 - deriv A 0 * ((-v : ℝ) : ℂ)‖ ≤ K * v ^ 2 := by
    by_cases hsmall : |v| ≤ R / 2
    · -- mean value inequality along the segment
      set z : ℂ := ((-v : ℝ) : ℂ)
      have hzn : ‖z‖ = |v| := by
        simp [z, Complex.norm_real]
      set φ : ℂ → ℂ := fun w => A w - deriv A 0 * w
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ R / 2 := by
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hzn]
        calc t * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg v)
          _ ≤ R / 2 := by linarith only [hsmall]
      have hball : ∀ w : ℂ, ‖w‖ ≤ R / 2 → w ∈ ball (0 : ℂ) R := fun w hw => by
        rw [Metric.mem_ball, dist_zero_right]; linarith only [hw, hR]
      -- derivative of φ along the segment: ‖φ'(w)‖ = ‖A'(w) - A'(0)‖ ≤ K ‖w‖
      have hder : ∀ w : ℂ, ‖w‖ ≤ R / 2 → HasDerivAt φ (deriv A w - deriv A 0) w := by
        intro w hw
        have := (hA.differentiableAt (isOpen_ball.mem_nhds (hball w hw))).hasDerivAt
        exact this.sub ((hasDerivAt_id w).const_mul (deriv A 0) |>.congr_deriv (by simp))
      have hA'bound : ∀ w : ℂ, ‖w‖ ≤ R / 2 → ‖deriv A w - deriv A 0‖ ≤ K * ‖w‖ := by
        intro w hw
        have hdA : DifferentiableOn ℂ (deriv A) (ball 0 R) := hA.deriv isOpen_ball
        -- mean value on the segment [0, w] for deriv A
        have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ ≤ R / 2 := by
          intro t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ ≤ R / 2 := by linarith only [hw]
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := deriv A) (f' := deriv (deriv A)) (s := segment ℝ 0 w) (C := K) (x := 0) (y := w)
          (fun u hu => by
            obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
            have hn : ‖(b : ℂ) * w‖ ≤ R / 2 := hseg' b ⟨hb, by linarith only [ha, hab]⟩
            have hu' : a • (0 : ℂ) + b • w = (b : ℂ) * w := by simp
            rw [hu']
            exact ((hdA.differentiableAt (isOpen_ball.mem_nhds (hball _ hn))).hasDerivAt).hasDerivWithinAt)
          (fun u hu => by
            obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
            have hn : ‖(b : ℂ) * w‖ ≤ R / 2 := hseg' b ⟨hb, by linarith only [ha, hab]⟩
            have hu' : a • (0 : ℂ) + b • w = (b : ℂ) * w := by simp
            rw [hu']
            exact deriv2_bound hR hA hM hn)
          (convex_segment 0 w) (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
        simpa using hmv
      have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun w => deriv A w - deriv A 0) (s := segment ℝ 0 z) (C := K * ‖z‖) (x := 0) (y := z)
        (fun u hu => by
          obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
          have hn : ‖(b : ℂ) * z‖ ≤ R / 2 := hseg b ⟨hb, by linarith only [ha, hab]⟩
          have hu' : a • (0 : ℂ) + b • z = (b : ℂ) * z := by simp
          rw [hu']
          exact (hder _ hn).hasDerivWithinAt)
        (fun u hu => by
          obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
          have hn : ‖(b : ℂ) * z‖ ≤ R / 2 := hseg b ⟨hb, by linarith only [ha, hab]⟩
          have hu' : a • (0 : ℂ) + b • z = (b : ℂ) * z := by simp
          rw [hu']
          refine (hA'bound _ hn).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb1 : |b| ≤ 1 := by
            rw [abs_of_nonneg hb]; linarith only [ha, hab]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb1) hK)
        (convex_segment 0 z) (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
      have e : φ z - φ 0 = A z - A 0 - deriv A 0 * z := by simp only [φ, mul_zero, sub_zero]; ring
      rw [e] at hmv2
      refine hmv2.trans ?_
      rw [sub_zero, hzn]
      have : K * |v| * |v| = K * v ^ 2 := by rw [mul_assoc, ← sq_abs v]; ring
      linarith only [this]
    · -- crude bound
      push Not at hsmall
      have hzball : ((-v : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hv
      have h1 := hM _ hzball
      have h2 := hM 0 (by simpa using hR)
      have h3 := deriv1_zero_bound hR hA hM
      have hzn : ‖((-v : ℝ) : ℂ)‖ = |v| := by simp [Complex.norm_real]
      calc ‖A ((-v : ℝ) : ℂ) - A 0 - deriv A 0 * ((-v : ℝ) : ℂ)‖
          ≤ ‖A ((-v : ℝ) : ℂ)‖ + ‖A 0‖ + ‖deriv A 0‖ * ‖((-v : ℝ) : ℂ)‖ := by
            refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_mul_le _ _))
        _ ≤ M + M + M / R * |v| := by
            rw [hzn]
            exact add_le_add (add_le_add h1 h2) (mul_le_mul h3 le_rfl (abs_nonneg _) (div_nonneg hM0 hR.le))
        _ ≤ 3 * M := by
            have : M / R * |v| ≤ M := by
              calc M / R * |v| ≤ M / R * R := mul_le_mul_of_nonneg_left hv.le (div_nonneg hM0 hR.le)
                _ = M := div_mul_cancel₀ _ hR.ne'
            linarith only [this]
        _ ≤ K * v ^ 2 := by
            have hv2 : (R / 2) ^ 2 ≤ v ^ 2 := by
              have := abs_nonneg v
              have h0 : 0 ≤ R / 2 := by positivity
              nlinarith only [hsmall, h0, sq_abs v]
            have : 3 * M ≤ 25 * M / R ^ 2 * (R / 2) ^ 2 := by
              have : 25 * M / R ^ 2 * (R / 2) ^ 2 = 25 / 4 * M := by field_simp; ring
              rw [this]; nlinarith only [hM0]
            exact this.trans (mul_le_mul_of_nonneg_left hv2 hK)
  -- real part
  have hre : |(A ((-v : ℝ) : ℂ) - A 0 - deriv A 0 * ((-v : ℝ) : ℂ)).re| ≤ K * v ^ 2 :=
    (Complex.abs_re_le_norm _).trans hrem
  have e : (A ((-v : ℝ) : ℂ) - A 0 - deriv A 0 * ((-v : ℝ) : ℂ)).re =
      realTrace A v - realTrace A 0 - (-(deriv A 0).re) * v := by
    simp [realTrace, Complex.mul_re]
  rw [e] at hre
  exact hre

/-- Derivative remainder of the real trace (`|v| ≤ R/2`). -/
theorem realTrace_deriv_remainder {A : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hA : DifferentiableOn ℂ A (ball 0 R))
    (hM : ∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ M) {v : ℝ} (hv : |v| ≤ R / 2) :
    |-(deriv A ((-v : ℝ) : ℂ)).re - (-(deriv A 0).re)| ≤ 25 * M / R ^ 2 * |v| := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR))
  have hK : 0 ≤ 25 * M / R ^ 2 := by positivity
  set K := 25 * M / R ^ 2
  have hdA : DifferentiableOn ℂ (deriv A) (ball 0 R) := hA.deriv isOpen_ball
  set w : ℂ := ((-v : ℝ) : ℂ)
  have hwn : ‖w‖ = |v| := by simp [w, Complex.norm_real]
  have hball : ∀ u : ℂ, ‖u‖ ≤ R / 2 → u ∈ ball (0 : ℂ) R := fun u hu => by
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hu, hR]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ ≤ R / 2 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hwn]
    calc t * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg v)
      _ ≤ R / 2 := by linarith only [hv]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := deriv A) (f' := deriv (deriv A)) (s := segment ℝ 0 w) (C := K) (x := 0) (y := w)
    (fun u hu => by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
      have hn : ‖(b : ℂ) * w‖ ≤ R / 2 := hseg b ⟨hb, by linarith only [ha, hab]⟩
      have hu' : a • (0 : ℂ) + b • w = (b : ℂ) * w := by simp
      rw [hu']
      exact ((hdA.differentiableAt (isOpen_ball.mem_nhds (hball _ hn))).hasDerivAt).hasDerivWithinAt)
    (fun u hu => by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
      have hn : ‖(b : ℂ) * w‖ ≤ R / 2 := hseg b ⟨hb, by linarith only [ha, hab]⟩
      have hu' : a • (0 : ℂ) + b • w = (b : ℂ) * w := by simp
      rw [hu']
      exact deriv2_bound hR hA hM hn)
    (convex_segment 0 w) (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
  rw [sub_zero, hwn] at hmv
  have hre : |(deriv A w - deriv A 0).re| ≤ K * |v| := (Complex.abs_re_le_norm _).trans hmv
  have e : -(deriv A w).re - (-(deriv A 0).re) = -((deriv A w - deriv A 0).re) := by
    simp only [Complex.sub_re]; ring
  rw [e, abs_neg]
  exact hre

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPJet.realTrace_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realTrace_remainder

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPJet.realTrace_deriv_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realTrace_deriv_remainder

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPJet
