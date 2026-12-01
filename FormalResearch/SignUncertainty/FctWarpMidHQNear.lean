/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidRem

/-!
# Middle band: Hadamard quotient, integral representation and the near-`u₀` jets

Leaf module for `fct:warp-asymp` (2) (`fct:warp-mid`, quotient step).  For `A ∈ C⁴((0,∞))` with
`A(u₀) = 0`: the parametric integral `Φ_k[G](u) = ∫₀¹ t^k G(u₀ + t(u-u₀)) dt` is `C^m` with
`Φ_k[G]' = Φ_{k+1}[G']` (`phiInt_hasDerivAt`, `phiInt_contDiffOn`), `A(u) = (u-u₀) Φ₀[A'](u)` (`hq_ftc`),
and the quotient `hqB u₀ A = Φ₀[A']/(u+u₀)` obeys the weighted jet bounds on `[u₀/2, 2u₀]`
(`near_bound`).  Closed forms of the derivatives of `(x²-u₀²)⁻¹` (`Rseq`) are used in `FctWarpMidHQ`.
Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.SignUncertainty
namespace MidHQ

/-- `Φ_k[G](u) = ∫₀¹ t^k G(u₀ + t(u - u₀)) dt`. -/
noncomputable def phiInt (u0 : ℝ) (k : ℕ) (G : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, ((t ^ k : ℝ) : ℂ) * G (u0 + t * (u - u0))

lemma seg_mem {u0 u x t : ℝ} (_hu0 : 0 < u0) (_hu : 0 < u) (hx : x ∈ Metric.ball u (u / 2))
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    u0 + t * (x - u0) ∈ Icc (min u0 (u / 2)) (max u0 (3 * u / 2)) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  obtain ⟨ht0, ht1⟩ := ht
  have h1 : u0 + t * (x - u0) = (1 - t) * u0 + t * x := by ring
  rw [h1]
  have hom : (0:ℝ) ≤ 1 - t := by linarith
  have a1 := min_le_left u0 (u / 2)
  have a2 := min_le_right u0 (u / 2)
  have b1 := le_max_left u0 (3 * u / 2)
  have b2 := le_max_right u0 (3 * u / 2)
  constructor
  · nlinarith [mul_nonneg hom (sub_nonneg.2 a1), mul_nonneg ht0.le (sub_nonneg.2 (show min u0 (u / 2) ≤ x by linarith))]
  · nlinarith [mul_nonneg hom (sub_nonneg.2 b1), mul_nonneg ht0.le (sub_nonneg.2 (show x ≤ max u0 (3 * u / 2) by linarith))]

lemma phiInt_hasDerivAt {u0 : ℝ} (hu0 : 0 < u0) {G G' : ℝ → ℂ}
    (hG : ∀ x, 0 < x → HasDerivAt G (G' x) x) (hG' : ContinuousOn G' (Ioi 0)) (k : ℕ) {u : ℝ}
    (hu : 0 < u) : HasDerivAt (phiInt u0 k G) (phiInt u0 (k + 1) G' u) u := by
  set K : Set ℝ := Icc (min u0 (u / 2)) (max u0 (3 * u / 2)) with hK
  have hKpos : K ⊆ Ioi 0 := by
    intro w hw
    have : 0 < min u0 (u / 2) := lt_min hu0 (by linarith)
    exact lt_of_lt_of_le this hw.1
  have hKc : IsCompact K := isCompact_Icc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hG'.mono hKpos)
  have hseg : ∀ x ∈ Metric.ball u (u / 2), ∀ t ∈ Ioc (0 : ℝ) 1, u0 + t * (x - u0) ∈ K :=
    fun x hx t ht => seg_mem hu0 hu hx ht
  have hcont : ∀ x ∈ Metric.ball u (u / 2), ContinuousOn
      (fun t : ℝ => ((t ^ k : ℝ) : ℂ) * G (u0 + t * (x - u0))) (Ioc 0 1) := by
    intro x hx
    refine (Complex.continuous_ofReal.comp (continuous_pow k)).continuousOn.mul ?_
    have hGc : ContinuousOn G (Ioi 0) := fun w hw => (hG w hw).continuousAt.continuousWithinAt
    exact hGc.comp (by fun_prop) (fun t ht => hKpos (hseg x hx t ht))
  have hcont' : ContinuousOn (fun t : ℝ => ((t ^ (k + 1) : ℝ) : ℂ) * G' (u0 + t * (u - u0))) (Ioc 0 1) := by
    refine (Complex.continuous_ofReal.comp (continuous_pow _)).continuousOn.mul ?_
    exact hG'.comp (by fun_prop) (fun t ht => hKpos (hseg u (Metric.mem_ball_self (by linarith)) t ht))
  have hbnd : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ x ∈ Metric.ball u (u / 2),
      ‖((t ^ (k + 1) : ℝ) : ℂ) * G' (u0 + t * (x - u0))‖ ≤ M := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht x hx => ?_)
    have hM' := hM _ (hseg x hx t ht)
    have ht1 : ‖((t ^ (k + 1) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := ht.1; positivity)]
      exact pow_le_one₀ ht.1.le ht.2
    rw [norm_mul]
    calc _ ≤ 1 * M := mul_le_mul ht1 hM' (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hint : ∀ {f : ℝ → ℂ}, ContinuousOn f (Ioc 0 1) → (∀ t ∈ Ioc (0:ℝ) 1, ‖f t‖ ≤ M) →
      Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro f hf hb
    refine Integrable.mono' (integrable_const M) (hf.aestronglyMeasurable measurableSet_Ioc) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hb)
  have hbd0 : ∀ x ∈ Metric.ball u (u / 2), ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖((t ^ k : ℝ) : ℂ) * G (u0 + t * (x - u0))‖ ≤ ‖((t ^ k : ℝ) : ℂ) * G (u0 + t * (x - u0))‖ := fun _ _ _ _ => le_rfl
  -- integrability of F u : bounded on compact
  have hGb : ∃ B, ∀ w ∈ K, ‖G w‖ ≤ B := by
    have hGc : ContinuousOn G K := fun w hw => (hG w (hKpos hw)).continuousAt.continuousWithinAt
    exact hKc.exists_bound_of_continuousOn hGc
  obtain ⟨B, hB⟩ := hGb
  have hFint : Integrable (fun t : ℝ => ((t ^ k : ℝ) : ℂ) * G (u0 + t * (u - u0)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine Integrable.mono' (integrable_const B) ((hcont u (Metric.mem_ball_self (by linarith))).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hB' := hB _ (hseg u (Metric.mem_ball_self (by linarith)) t ht)
    have ht1 : ‖((t ^ k : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := ht.1; positivity)]
      exact pow_le_one₀ ht.1.le ht.2
    rw [norm_mul]
    calc _ ≤ 1 * B := mul_le_mul ht1 hB' (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun x t => ((t ^ k : ℝ) : ℂ) * G (u0 + t * (x - u0)))
    (F' := fun x t => ((t ^ (k + 1) : ℝ) : ℂ) * G' (u0 + t * (x - u0)))
    (x₀ := u) (s := Metric.ball u (u / 2)) (bound := fun _ => M) (Metric.ball_mem_nhds _ (by linarith))
    ?_ hFint (hcont'.aestronglyMeasurable measurableSet_Ioc) ?_ (integrable_const M) ?_
  · exact hmain.2
  · have : ∀ᶠ x in 𝓝 u, x ∈ Metric.ball u (u / 2) := Metric.ball_mem_nhds _ (by linarith)
    filter_upwards [this] with x hx
    exact (hcont x hx).aestronglyMeasurable measurableSet_Ioc
  · exact hbnd
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht x hx => ?_)
    have hw : 0 < u0 + t * (x - u0) := hKpos (hseg x hx t ht)
    have h1 : HasDerivAt (fun x : ℝ => u0 + t * (x - u0)) t x := by
      simpa using ((hasDerivAt_id x).sub_const u0).const_mul t |>.const_add u0
    have h2 := (hG _ hw).scomp x h1
    have h3 := h2.const_mul (((t ^ k : ℝ) : ℂ))
    have e : (((t ^ (k + 1) : ℝ) : ℂ)) * G' (u0 + t * (x - u0)) =
        ((t ^ k : ℝ) : ℂ) * (t • G' (u0 + t * (x - u0))) := by
      rw [Complex.real_smul]; push_cast; ring
    show HasDerivAt _ (((t ^ (k + 1) : ℝ) : ℂ) * G' (u0 + t * (x - u0))) x
    rw [e]
    exact h3

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma iterD_facts {A : ℝ → ℂ} (hA : ContDiffOn ℝ 4 A (Ioi 0)) :
    (∀ j : ℕ, j ≤ 4 → ContinuousOn (iteratedDeriv j A) (Ioi 0)) ∧
    (∀ j : ℕ, j < 4 → ∀ x, 0 < x → HasDerivAt (iteratedDeriv j A) (iteratedDeriv (j + 1) A x) x) := by
  have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hU : UniqueDiffOn ℝ (Ioi (0:ℝ)) := hopen.uniqueDiffOn
  constructor
  · intro j hj
    have := hA.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) hU
    exact this.congr fun x hx => (iteratedDerivWithin_of_isOpen hopen hx).symm
  · intro j hj x hx
    have hd := hA.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) hU
    have hd' : DifferentiableAt ℝ (iteratedDeriv j A) x := by
      have h1 := (hd x hx).differentiableAt (hopen.mem_nhds hx)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx] with y hy using (iteratedDerivWithin_of_isOpen hopen hy).symm
    have := hd'.hasDerivAt
    rwa [← iteratedDeriv_succ] at this

lemma phiInt_continuousAt {u0 : ℝ} (hu0 : 0 < u0) {G : ℝ → ℂ} (hG : ContinuousOn G (Ioi 0)) (k : ℕ)
    {u : ℝ} (hu : 0 < u) : ContinuousAt (phiInt u0 k G) u := by
  set K : Set ℝ := Icc (min u0 (u / 2)) (max u0 (3 * u / 2)) with hK
  have hKpos : K ⊆ Ioi 0 := by
    intro w hw
    have : 0 < min u0 (u / 2) := lt_min hu0 (by linarith)
    exact lt_of_lt_of_le this hw.1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := min u0 (u / 2)) (b := max u0 (3 * u / 2))).exists_bound_of_continuousOn
    (hG.mono hKpos)
  have hnb : ∀ᶠ x in 𝓝 u, x ∈ Metric.ball u (u / 2) := Metric.ball_mem_nhds _ (by linarith)
  unfold phiInt
  refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [hnb] with x hx
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (Complex.continuous_ofReal.comp (continuous_pow k)).continuousOn.mul ?_
    exact hG.comp (by fun_prop) (fun t ht => hKpos (seg_mem hu0 hu hx ht))
  · filter_upwards [hnb] with x hx
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hM' := hM _ (seg_mem hu0 hu hx ht)
    have ht1 : ‖((t ^ k : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := ht.1; positivity)]
      exact pow_le_one₀ ht.1.le ht.2
    rw [norm_mul]
    calc _ ≤ 1 * M := mul_le_mul ht1 hM' (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hw : 0 < u0 + t * (u - u0) := hKpos (seg_mem hu0 hu (Metric.mem_ball_self (by linarith)) ht)
    have h1 : ContinuousAt (fun x : ℝ => u0 + t * (x - u0)) u := by fun_prop
    have h2 : ContinuousAt G (u0 + t * (u - u0)) := hG.continuousAt (Ioi_mem_nhds hw)
    exact continuousAt_const.mul (ContinuousAt.comp (g := G) (f := fun x : ℝ => u0 + t * (x - u0)) h2 h1)

lemma phiInt_contDiffOn {u0 : ℝ} (hu0 : 0 < u0) :
    ∀ (m : ℕ) (k : ℕ) (G : ℝ → ℂ), ContDiffOn ℝ (m : WithTop ℕ∞) G (Ioi 0) →
      ContDiffOn ℝ (m : WithTop ℕ∞) (phiInt u0 k G) (Ioi 0) := by
  intro m
  induction m with
  | zero =>
    intro k G hG
    have hGc : ContinuousOn G (Ioi 0) := by simpa using hG
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (phiInt_continuousAt hu0 hGc k hx).continuousWithinAt
  | succ m ih =>
    intro k G hG
    have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
    have hG1 : ContDiffOn ℝ 1 G (Ioi 0) := hG.of_le (by norm_cast; omega)
    have hder : ∀ x, 0 < x → HasDerivAt G (deriv G x) x := fun x hx =>
      ((hG1.differentiableOn (by norm_num)) x hx |>.differentiableAt (hopen.mem_nhds hx)).hasDerivAt
    have hd' : ContinuousOn (deriv G) (Ioi 0) :=
      (hG1.deriv_of_isOpen hopen (m := 0) (by norm_num)).continuousOn
    have hdG : ContDiffOn ℝ (m : WithTop ℕ∞) (deriv G) (Ioi 0) :=
      hG.deriv_of_isOpen hopen (by norm_cast)
    have hih := ih (k + 1) (deriv G) hdG
    have hcd : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (phiInt u0 k G) (Ioi 0) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen hopen]
      refine ⟨fun x hx => (phiInt_hasDerivAt hu0 hder hd' k hx).differentiableAt.differentiableWithinAt,
        fun h => ?_, ?_⟩
      · exact absurd h (by simp)
      · refine hih.congr fun x hx => ?_
        exact (phiInt_hasDerivAt hu0 hder hd' k hx).deriv
    simpa using hcd

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma seg_pos {u0 u t : ℝ} (hu0 : 0 < u0) (hu : 0 < u) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < u0 + t * (u - u0) := by
  obtain ⟨h0, h1⟩ := ht
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hu0.le, mul_nonneg h0 hu.le]

lemma phiInt_iteratedDeriv {u0 : ℝ} (hu0 : 0 < u0) {A : ℝ → ℂ} (hA : ContDiffOn ℝ 4 A (Ioi 0)) :
    ∀ i : ℕ, i ≤ 3 → ∀ u : ℝ, 0 < u →
      iteratedDeriv i (phiInt u0 0 (deriv A)) u = phiInt u0 i (iteratedDeriv (i + 1) A) u := by
  obtain ⟨hcont, hder⟩ := iterD_facts hA
  intro i
  induction i with
  | zero =>
    intro _ u _
    simp [iteratedDeriv_one]
  | succ i ih =>
    intro hi u hu
    have hev : iteratedDeriv i (phiInt u0 0 (deriv A)) =ᶠ[𝓝 u]
        phiInt u0 i (iteratedDeriv (i + 1) A) := by
      filter_upwards [Ioi_mem_nhds hu] with w hw using ih (by omega) w hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have := phiInt_hasDerivAt hu0 (G := iteratedDeriv (i + 1) A) (G' := iteratedDeriv (i + 1 + 1) A)
      (fun x hx => hder (i + 1) (by omega) x hx) (hcont (i + 1 + 1) (by omega)) i hu
    exact this.deriv

lemma phiInt_norm_le {u0 : ℝ} {k : ℕ} {G : ℝ → ℂ} {u M : ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G (u0 + t * (u - u0))‖ ≤ M) : ‖phiInt u0 k G u‖ ≤ M := by
  unfold phiInt
  have hM : 0 ≤ M := by
    have := h 1 ⟨one_pos, le_rfl⟩; exact (norm_nonneg _).trans this
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
    (f := fun t : ℝ => ((t ^ k : ℝ) : ℂ) * G (u0 + t * (u - u0))) (C := M)
    (by simp) (fun t ht => by
      rw [norm_mul]
      have ht1 : ‖((t ^ k : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := ht.1; positivity)]
        exact pow_le_one₀ ht.1.le ht.2
      calc _ ≤ 1 * M := mul_le_mul ht1 (h t ht) (norm_nonneg _) zero_le_one
        _ = M := one_mul M)
  simpa using h1

lemma hq_ftc {u0 : ℝ} (hu0 : 0 < u0) {A : ℝ → ℂ} (hA : ContDiffOn ℝ 4 A (Ioi 0)) (hA0 : A u0 = 0)
    {u : ℝ} (hu : 0 < u) : A u = ((u - u0 : ℝ) : ℂ) * phiInt u0 0 (deriv A) u := by
  obtain ⟨hcont, hder⟩ := iterD_facts hA
  have hd1 : ∀ x, 0 < x → HasDerivAt A (deriv A x) x := fun x hx => by
    have := hder 0 (by norm_num) x hx
    simpa [iteratedDeriv_one] using this
  have hc1 : ContinuousOn (deriv A) (Ioi 0) := by
    have := hcont 1 (by norm_num)
    simpa [iteratedDeriv_one] using this
  have hphi : phiInt u0 0 (deriv A) u = ∫ t in (0 : ℝ)..1, deriv A (u0 + t * (u - u0)) := by
    unfold phiInt
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp
  have hsub : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => A (u0 + t * (u - u0)))
      (((u - u0 : ℝ) : ℂ) * deriv A (u0 + t * (u - u0))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw := seg_pos hu0 hu ht
    have h1 : HasDerivAt (fun t : ℝ => u0 + t * (u - u0)) (u - u0) t := by
      simpa using ((hasDerivAt_id t).mul_const (u - u0)).const_add u0
    have h2 := (hd1 _ hw).scomp t h1
    rw [← Complex.real_smul]
    exact h2
  have hint : IntervalIntegrable (fun t : ℝ => ((u - u0 : ℝ) : ℂ) * deriv A (u0 + t * (u - u0)))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul ?_
    refine hc1.comp (by fun_prop) ?_
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact seg_pos hu0 hu ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsub hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have e1 : ((fun t : ℝ => A (u0 + t * (u - u0))) 1) - ((fun t : ℝ => A (u0 + t * (u - u0))) 0) =
      A u - A u0 := by
    show A (u0 + 1 * (u - u0)) - A (u0 + 0 * (u - u0)) = _
    rw [show u0 + 1 * (u - u0) = u by ring, show u0 + 0 * (u - u0) = u0 by ring]
  rw [hphi, hftc, e1, hA0, sub_zero]

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma iterD_seq {U : Set ℝ} (hU : IsOpen U) (f : ℕ → ℝ → ℝ) (n : ℕ)
    (h : ∀ j, j < n → ∀ x ∈ U, HasDerivAt (f j) (f (j + 1) x) x) :
    ∀ j, j ≤ n → ∀ x ∈ U, iteratedDeriv j (f 0) x = f j x := by
  intro j
  induction j with
  | zero => intro _ x _; simp
  | succ j ih =>
    intro hj x hx
    have hev : iteratedDeriv j (f 0) =ᶠ[𝓝 x] f j := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih (by omega) y hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (h j (by omega) x hx).deriv

/-- Closed forms of the derivatives of `x ↦ (x² - u₀²)⁻¹`. -/
noncomputable def Rseq (u0 : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => (x ^ 2 - u0 ^ 2)⁻¹
  | 1 => fun x => -2 * x * ((x ^ 2 - u0 ^ 2) ^ 2)⁻¹
  | 2 => fun x => (6 * x ^ 2 + 2 * u0 ^ 2) * ((x ^ 2 - u0 ^ 2) ^ 3)⁻¹
  | 3 => fun x => (-24 * x ^ 3 - 24 * x * u0 ^ 2) * ((x ^ 2 - u0 ^ 2) ^ 4)⁻¹
  | _ => fun _ => 0

lemma Rseq_hasDeriv (u0 : ℝ) : ∀ j, j < 3 → ∀ x ∈ {x : ℝ | x ^ 2 - u0 ^ 2 ≠ 0},
    HasDerivAt (Rseq u0 j) (Rseq u0 (j + 1) x) x := by
  intro j hj x hx
  have hx' : x ^ 2 - u0 ^ 2 ≠ 0 := hx
  have hd : HasDerivAt (fun x : ℝ => x ^ 2 - u0 ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).sub_const (u0 ^ 2)
  interval_cases j
  · have := hd.inv hx'
    simp only [Rseq]
    convert this using 1
    field_simp
  · have h2 := (hd.pow 2)
    have h3 := ((hasDerivAt_id x).const_mul (-2 : ℝ)).mul (h2.inv (pow_ne_zero 2 hx'))
    simp only [Rseq]
    convert h3 using 1
    · funext y; simp
    · simp only [Pi.pow_apply, id_eq]
      norm_num
      field_simp
      ring
  · have h2 := (hd.pow 3)
    have hq : HasDerivAt (fun x : ℝ => 6 * x ^ 2 + 2 * u0 ^ 2) (12 * x) x := by
      have := (((hasDerivAt_id x).pow 2).const_mul (6 : ℝ)).add_const (2 * u0 ^ 2)
      exact this.congr_deriv (by norm_num [id] ; ring)
    have h3 := hq.mul (h2.inv (pow_ne_zero 3 hx'))
    simp only [Rseq]
    convert h3 using 1
    norm_num
    field_simp
    ring

lemma Rseq_iteratedDeriv (u0 : ℝ) : ∀ j, j ≤ 3 → ∀ x, x ^ 2 - u0 ^ 2 ≠ 0 →
    iteratedDeriv j (fun x : ℝ => (x ^ 2 - u0 ^ 2)⁻¹) x = Rseq u0 j x := by
  intro j hj x hx
  have hU : IsOpen {x : ℝ | x ^ 2 - u0 ^ 2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  exact iterD_seq hU (Rseq u0) 3 (Rseq_hasDeriv u0) j hj x hx

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma rp_cmp {y x : ℝ} (hy : 0 < y) (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) (e : ℝ) :
    x ^ e ≤ (2 : ℝ) ^ |e| * y ^ e := by
  have hx : 0 < x := by linarith
  rcases le_or_gt 0 e with he | he
  · calc x ^ e ≤ (2 * y) ^ e := Real.rpow_le_rpow hx.le h2 he
      _ = 2 ^ e * y ^ e := Real.mul_rpow (by norm_num) hy.le
      _ ≤ 2 ^ |e| * y ^ e := by
        rw [abs_of_nonneg he]
  · calc x ^ e ≤ (y / 2) ^ e := Real.rpow_le_rpow_of_nonpos (by linarith) h1 he.le
      _ = y ^ e * (2 : ℝ) ^ (-e) := by
        rw [Real.div_rpow hy.le (by norm_num), Real.rpow_neg (by norm_num)]; ring
      _ = 2 ^ |e| * y ^ e := by
        rw [abs_of_neg he]; ring

lemma near_pt {u0 w : ℝ} (hu0 : 0 < u0) (h1 : u0 / 2 ≤ w) (h2 : w ≤ 2 * u0) (e q : ℝ) (hq : 0 ≤ q) :
    w ^ e * max w u0 ^ q ≤ (2 : ℝ) ^ (|e| + q) * u0 ^ (e + q) := by
  have hw : 0 < w := by linarith
  have a1 := rp_cmp hu0 h1 h2 e
  have a2 : max w u0 ^ q ≤ (2 * u0) ^ q :=
    Real.rpow_le_rpow (by positivity) (max_le h2 (by linarith)) hq
  rw [Real.mul_rpow (by norm_num) hu0.le] at a2
  calc w ^ e * max w u0 ^ q ≤ ((2 : ℝ) ^ |e| * u0 ^ e) * ((2 : ℝ) ^ q * u0 ^ q) :=
        mul_le_mul a1 a2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (|e| + q) * u0 ^ (e + q) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add hu0]; ring

/-- Closed forms of the derivatives of `x ↦ (x + u₀)⁻¹`. -/
noncomputable def Sseq (u0 : ℝ) (j : ℕ) : ℝ → ℝ :=
  fun x => (-1) ^ j * (Nat.factorial j : ℝ) * ((x + u0) ^ (j + 1))⁻¹

lemma Sseq_hasDeriv (u0 : ℝ) (j : ℕ) : ∀ x ∈ Ioi (0 : ℝ) ∩ {x : ℝ | 0 < x + u0},
    HasDerivAt (Sseq u0 j) (Sseq u0 (j + 1) x) x := by
  intro x hx
  have hne : x + u0 ≠ 0 := (ne_of_gt hx.2)
  have h1 : HasDerivAt (fun x : ℝ => x + u0) 1 x := (hasDerivAt_id x).add_const u0
  have h2 := (h1.pow (j + 1)).inv (pow_ne_zero (j + 1) hne)
  have h3 := h2.const_mul ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ))
  unfold Sseq
  refine h3.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

/-- The quotient `B = (∫₀¹ A'(u₀ + t(u-u₀)) dt)/(u+u₀)`. -/
noncomputable def hqS (u0 : ℝ) : ℝ → ℂ := fun u => (((u + u0)⁻¹ : ℝ) : ℂ)

noncomputable def hqB (u0 : ℝ) (A : ℝ → ℂ) : ℝ → ℂ :=
  fun u => phiInt u0 0 (deriv A) u * hqS u0 u

lemma hqS_contDiffAt {u0 : ℝ} (hu0 : 0 < u0) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ContDiffAt ℝ n (hqS u0) u := by
  have h1 : ContDiffAt ℝ n (fun x : ℝ => (x + u0)⁻¹) u :=
    (contDiffAt_id.add contDiffAt_const).inv (by simp only [id]; positivity)
  exact (Complex.ofRealCLM.contDiff (n := n)).contDiffAt.comp u h1

lemma hqS_norm {u0 : ℝ} (hu0 : 0 < u0) {u : ℝ} (hu : 0 < u) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedDeriv j (hqS u0) u‖ ≤ (Nat.factorial j : ℝ) * (u0 ^ (j + 1))⁻¹ := by
  have hcd : ContDiffAt ℝ j (fun x : ℝ => (x + u0)⁻¹) u :=
    (contDiffAt_id.add contDiffAt_const).inv (by simp only [id]; positivity)
  have h1 := FctSymA.norm_iteratedDeriv_ofReal (fun x : ℝ => (x + u0)⁻¹) j u hcd
  have hU : IsOpen (Ioi (0 : ℝ) ∩ {x : ℝ | 0 < x + u0}) :=
    isOpen_Ioi.inter (isOpen_lt continuous_const (by fun_prop))
  have h0 : (fun x : ℝ => (x + u0)⁻¹) = Sseq u0 0 := by funext x; simp [Sseq]
  have h2 := iterD_seq hU (Sseq u0) 3 (fun j _ => Sseq_hasDeriv u0 j) j hj u ⟨hu, show 0 < u + u0 by linarith⟩
  have hS : hqS u0 = fun x => (((fun x : ℝ => (x + u0)⁻¹) x : ℝ) : ℂ) := rfl
  rw [hS, h1, h0, h2, Sseq, Real.norm_eq_abs, abs_mul, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [abs_of_pos (inv_pos.2 (pow_pos (by linarith) _))]
  gcongr
  linarith

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma hq_phi_contDiffAt {u0 : ℝ} (hu0 : 0 < u0) {A : ℝ → ℂ} (hA : ContDiffOn ℝ 4 A (Ioi 0))
    {u : ℝ} (hu : 0 < u) (n : ℕ) (hn : n ≤ 3) : ContDiffAt ℝ n (phiInt u0 0 (deriv A)) u := by
  have hd : ContDiffOn ℝ 3 (deriv A) (Ioi 0) := hA.deriv_of_isOpen isOpen_Ioi (m := 3) (by norm_num)
  have h := phiInt_contDiffOn hu0 3 0 (deriv A) (by exact_mod_cast hd)
  exact (h.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast hn)

lemma seg_near {u0 u t : ℝ} (hu0 : 0 < u0) (h1 : u0 / 2 ≤ u) (h2 : u ≤ 2 * u0)
    (ht : t ∈ Ioc (0 : ℝ) 1) : u0 / 2 ≤ u0 + t * (u - u0) ∧ u0 + t * (u - u0) ≤ 2 * u0 := by
  obtain ⟨h0, h1'⟩ := ht
  constructor <;> nlinarith [mul_nonneg h0.le (sub_nonneg.2 h1'), mul_nonneg h0.le (sub_nonneg.2 h1)]

lemma choose_fact_le {r i : ℕ} (hr : r ≤ 3) (hi : i ≤ r) :
    ((r.choose i : ℕ) : ℝ) * ((Nat.factorial (r - i) : ℕ) : ℝ) ≤ 6 := by
  have h := Nat.choose_mul_factorial_mul_factorial hi
  have h1 : r.choose i * (r - i).factorial ≤ r.factorial := by
    calc r.choose i * (r - i).factorial ≤ r.choose i * i.factorial * (r - i).factorial := by
          have := Nat.factorial_pos i
          nlinarith [Nat.zero_le (r.choose i * (r - i).factorial)]
      _ = r.factorial := h
  have h2 : r.factorial ≤ 6 := by
    calc r.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hr
      _ = 6 := by norm_num [Nat.factorial]
  exact_mod_cast h1.trans h2

end MidHQ
end FormalResearch.SignUncertainty

namespace FormalResearch.SignUncertainty
namespace MidHQ

lemma near_bound (a q : ℝ) (hq : 2 ≤ q) {u0 E : ℝ} (hu0 : 0 < u0) (hE : 0 ≤ E) {A : ℝ → ℂ}
    (hA : ContDiffOn ℝ 4 A (Ioi 0))
    (hbd : ∀ r : ℕ, r ≤ 4 → ∀ u : ℝ, 0 < u →
      ‖iteratedDeriv r A u‖ ≤ E * u ^ (a - r) * max u u0 ^ q)
    {u : ℝ} (h1 : u0 / 2 ≤ u) (h2 : u ≤ 2 * u0) {r : ℕ} (hr : r ≤ 3) :
    ‖iteratedDeriv r (hqB u0 A) u‖ ≤
      24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3) * E *
        (u ^ (a - r) * max u u0 ^ (q - 2)) := by
  have hu : 0 < u := by linarith
  have hfA := hq_phi_contDiffAt hu0 hA hu r hr
  have hfS := hqS_contDiffAt hu0 hu r
  set T : ℝ := (2 : ℝ) ^ (|a| + 4 + q) with hT
  have hT0 : 0 < T := by positivity
  have hmul : iteratedDeriv r (hqB u0 A) u = ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℂ) * iteratedDeriv i (phiInt u0 0 (deriv A)) u *
        iteratedDeriv (r - i) (hqS u0) u := by
    unfold hqB; exact iteratedDeriv_fun_mul hfA hfS
  -- bound of each term
  have hterm : ∀ i ∈ Finset.range (r + 1),
      ‖(r.choose i : ℂ) * iteratedDeriv i (phiInt u0 0 (deriv A)) u *
        iteratedDeriv (r - i) (hqS u0) u‖ ≤ 6 * E * T * u0 ^ (a + q - 2 - (r : ℝ)) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi3 : i ≤ 3 := by omega
    have hPhi : ‖iteratedDeriv i (phiInt u0 0 (deriv A)) u‖ ≤
        E * T * u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q) := by
      rw [phiInt_iteratedDeriv hu0 hA i hi3 u hu]
      refine phiInt_norm_le fun t ht => ?_
      obtain ⟨s1, s2⟩ := seg_near hu0 h1 h2 ht
      have hw : 0 < u0 + t * (u - u0) := by linarith
      have hb := hbd (i + 1) (by omega) _ hw
      have hnp := near_pt hu0 s1 s2 (a - ((i + 1 : ℕ) : ℝ)) q (by linarith)
      have habs : |a - ((i + 1 : ℕ) : ℝ)| ≤ |a| + 4 := by
        have : ((i + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : i + 1 ≤ 4)
        calc |a - ((i + 1 : ℕ) : ℝ)| ≤ |a| + |((i + 1 : ℕ) : ℝ)| := abs_sub _ _
          _ ≤ |a| + 4 := by
            rw [abs_of_nonneg (show (0:ℝ) ≤ ((i + 1 : ℕ) : ℝ) by positivity)]; linarith
      have h2le : (2 : ℝ) ^ (|a - ((i + 1 : ℕ) : ℝ)| + q) ≤ T :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc ‖iteratedDeriv (i + 1) A (u0 + t * (u - u0))‖
          ≤ E * (u0 + t * (u - u0)) ^ (a - ((i + 1 : ℕ) : ℝ)) * max (u0 + t * (u - u0)) u0 ^ q := hb
        _ = E * ((u0 + t * (u - u0)) ^ (a - ((i + 1 : ℕ) : ℝ)) * max (u0 + t * (u - u0)) u0 ^ q) := by ring
        _ ≤ E * ((2 : ℝ) ^ (|a - ((i + 1 : ℕ) : ℝ)| + q) * u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q)) :=
            mul_le_mul_of_nonneg_left hnp hE
        _ ≤ E * (T * u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (by positivity)) hE
        _ = E * T * u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q) := by ring
    have hS := hqS_norm hu0 hu (r - i) (by omega)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hchoose := choose_fact_le hr hir
    have hpow : u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q) * (u0 ^ (r - i + 1))⁻¹ =
        u0 ^ (a + q - 2 - (r : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]
      congr 1
      push_cast [Nat.cast_sub hir]; ring
    have hE0 : 0 ≤ E * T * u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q) := by positivity
    calc (r.choose i : ℝ) * ‖iteratedDeriv i (phiInt u0 0 (deriv A)) u‖ *
          ‖iteratedDeriv (r - i) (hqS u0) u‖
        ≤ (r.choose i : ℝ) * (E * T * u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q)) *
          ((Nat.factorial (r - i) : ℝ) * (u0 ^ (r - i + 1))⁻¹) := by gcongr
      _ = ((r.choose i : ℝ) * (Nat.factorial (r - i) : ℝ)) * (E * T) *
            (u0 ^ (a - ((i + 1 : ℕ) : ℝ) + q) * (u0 ^ (r - i + 1))⁻¹) := by ring
      _ = ((r.choose i : ℝ) * (Nat.factorial (r - i) : ℝ)) * (E * T) *
            u0 ^ (a + q - 2 - (r : ℝ)) := by rw [hpow]
      _ ≤ 6 * (E * T) * u0 ^ (a + q - 2 - (r : ℝ)) := by gcongr
      _ = 6 * E * T * u0 ^ (a + q - 2 - (r : ℝ)) := by ring
  have hsum : ‖iteratedDeriv r (hqB u0 A) u‖ ≤ 24 * E * T * u0 ^ (a + q - 2 - (r : ℝ)) := by
    rw [hmul]
    calc _ ≤ ∑ i ∈ Finset.range (r + 1), ‖(r.choose i : ℂ) * iteratedDeriv i (phiInt u0 0 (deriv A)) u *
        iteratedDeriv (r - i) (hqS u0) u‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (r + 1), 6 * E * T * u0 ^ (a + q - 2 - (r : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((r : ℝ) + 1) * (6 * E * T * u0 ^ (a + q - 2 - (r : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range]; simp
      _ ≤ 4 * (6 * E * T * u0 ^ (a + q - 2 - (r : ℝ))) := by
          have : (r : ℝ) + 1 ≤ 4 := by exact_mod_cast (by omega : r + 1 ≤ 4)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 24 * E * T * u0 ^ (a + q - 2 - (r : ℝ)) := by ring
  -- compare `u0` powers with `u`, `max u u0`
  have hc1 : u0 ^ (a - (r : ℝ)) ≤ (2 : ℝ) ^ |a - (r : ℝ)| * u ^ (a - (r : ℝ)) :=
    rp_cmp hu (by linarith) (by linarith) _
  have hc2 : (2 : ℝ) ^ |a - (r : ℝ)| ≤ (2 : ℝ) ^ (|a| + 3) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    calc |a - (r : ℝ)| ≤ |a| + |(r : ℝ)| := abs_sub _ _
      _ ≤ |a| + 3 := by rw [abs_of_nonneg (show (0:ℝ) ≤ (r : ℝ) by positivity)]; linarith
  have hc3 : u0 ^ (q - 2) ≤ max u u0 ^ (q - 2) :=
    Real.rpow_le_rpow hu0.le (le_max_right _ _) (by linarith)
  have hsplit : u0 ^ (a + q - 2 - (r : ℝ)) = u0 ^ (a - (r : ℝ)) * u0 ^ (q - 2) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  have hfin : u0 ^ (a + q - 2 - (r : ℝ)) ≤
      (2 : ℝ) ^ (|a| + 3) * (u ^ (a - (r : ℝ)) * max u u0 ^ (q - 2)) := by
    rw [hsplit]
    calc u0 ^ (a - (r : ℝ)) * u0 ^ (q - 2)
        ≤ ((2 : ℝ) ^ (|a| + 3) * u ^ (a - (r : ℝ))) * max u u0 ^ (q - 2) := by
          refine mul_le_mul (hc1.trans (mul_le_mul_of_nonneg_right hc2 (by positivity))) hc3
            (by positivity) (by positivity)
      _ = _ := by ring
  calc ‖iteratedDeriv r (hqB u0 A) u‖ ≤ 24 * E * T * u0 ^ (a + q - 2 - (r : ℝ)) := hsum
    _ ≤ 24 * E * T * ((2 : ℝ) ^ (|a| + 3) * (u ^ (a - (r : ℝ)) * max u u0 ^ (q - 2))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 24 * (2 : ℝ) ^ (|a| + 4 + q) * (2 : ℝ) ^ (|a| + 3) * E *
        (u ^ (a - r) * max u u0 ^ (q - 2)) := by rw [hT]; ring

end MidHQ
end FormalResearch.SignUncertainty
