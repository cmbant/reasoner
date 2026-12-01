module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpOscHalf
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# S7 (saddle regime): the real-line oscillatory bound at scale `s₀`

C11 (2), `cts:regI-vdC`, remainders.  **Proved**, generic.  With `â = -s₀²`, `μ = λ s₀³ ≥ 2`, `X ≥ 5 s₀/4`, and `G` with `‖G(x)‖ ≤ K|x|^{-1/2}`, `‖G'(x)‖ ≤ K|x|^{-3/2}`
(`x ≠ 0`, `G` continuous on `[-X,X]`):
`‖∫_{-X}^X G(x) e^{iλ(âx + x³/3)} dx‖ ≤ 120 K/(√λ s₀)` (`osc_real`; `osc_pos` is the half line, by the substitution `x = s₀ t` and `osc_half`, the negative half by reflection and conjugation).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

lemma cubE_scale (lam s₀ t : ℝ) :
    cubE lam (-(s₀ ^ 2)) ((s₀ * t : ℝ) : ℂ) = cubE (lam * s₀ ^ 3) (-1) (t : ℂ) := by
  unfold cubE; congr 1; push_cast; ring

/-- **The positive half line at scale `s₀`.**  Class: proved. -/
theorem osc_pos {lam s₀ X K : ℝ} (hlam : 0 < lam) (hs₀ : 0 < s₀) (hμ : 2 ≤ lam * s₀ ^ 3) (hX : 5 / 4 * s₀ ≤ X)
    (hK : 0 ≤ K) {G G1 : ℝ → ℂ} (hGc : ContinuousOn G (Icc 0 X)) (hGd : ∀ x ∈ Ioc 0 X, HasDerivAt G (G1 x) x)
    (hG1c : ContinuousOn G1 (Ioc 0 X))
    (hGb : ∀ x ∈ Ioc 0 X, ‖G x‖ ≤ K * x ^ (-(1 : ℝ) / 2))
    (hG1b : ∀ x ∈ Ioc 0 X, ‖G1 x‖ ≤ K * x ^ (-(3 : ℝ) / 2)) :
    ‖∫ x in (0 : ℝ)..X, G x * cubE lam (-(s₀ ^ 2)) (x : ℂ)‖ ≤ 60 * K / (Real.sqrt lam * s₀) := by
  set T : ℝ := X / s₀ with hT
  have hsT : s₀ * T = X := by rw [hT]; field_simp
  have hT54 : 5 / 4 ≤ T := by rw [hT, le_div_iff₀ hs₀]; linarith only [hX]
  have hT0 : 0 < T := by linarith only [hT54]
  set K' : ℝ := K * Real.sqrt s₀ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hmap : ∀ t : ℝ, t ∈ Ioc 0 T → s₀ * t ∈ Ioc 0 X := fun t ht =>
    ⟨by have := ht.1; positivity, by rw [← hsT]; exact mul_le_mul_of_nonneg_left ht.2 hs₀.le⟩
  have hmapc : ∀ t : ℝ, t ∈ Icc 0 T → s₀ * t ∈ Icc 0 X := fun t ht =>
    ⟨by have := ht.1; positivity, by rw [← hsT]; exact mul_le_mul_of_nonneg_left ht.2 hs₀.le⟩
  set g : ℝ → ℂ := fun t => (s₀ : ℂ) * G (s₀ * t) with hg
  set g1 : ℝ → ℂ := fun t => (s₀ : ℂ) * ((s₀ : ℂ) * G1 (s₀ * t)) with hg1
  have hgc : ContinuousOn g (Icc 0 T) := by
    refine continuousOn_const.mul ?_
    exact hGc.comp (by fun_prop : Continuous fun t : ℝ => s₀ * t).continuousOn hmapc
  have hgd : ∀ t ∈ Ioc 0 T, HasDerivAt g (g1 t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => s₀ * t) s₀ t := by simpa using (hasDerivAt_id t).const_mul s₀
    have h2 := (hGd _ (hmap t ht)).scomp t h1
    have h3 := h2.const_mul (s₀ : ℂ)
    refine h3.congr_deriv ?_
    simp only [hg1]
    simp [Complex.real_smul]
  have hg1c : ContinuousOn g1 (Ioc 0 T) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact hG1c.comp (by fun_prop : Continuous fun t : ℝ => s₀ * t).continuousOn hmap
  have hrp1 : ∀ t : ℝ, 0 < t → s₀ * (s₀ * t) ^ (-(1 : ℝ) / 2) = Real.sqrt s₀ * t ^ (-(1 : ℝ) / 2) := by
    intro t ht
    rw [Real.mul_rpow hs₀.le ht.le, ← mul_assoc, Real.sqrt_eq_rpow]
    congr 1
    rw [mul_comm, ← Real.rpow_add_one hs₀.ne']; congr 1; ring
  have hrp3 : ∀ t : ℝ, 0 < t → s₀ * s₀ * (s₀ * t) ^ (-(3 : ℝ) / 2) = Real.sqrt s₀ * t ^ (-(3 : ℝ) / 2) := by
    intro t ht
    rw [Real.mul_rpow hs₀.le ht.le, ← mul_assoc, Real.sqrt_eq_rpow]
    congr 1
    have : s₀ * s₀ = s₀ ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    rw [this, ← Real.rpow_add hs₀]; congr 1; ring
  have hgb : ∀ t ∈ Ioc 0 T, ‖g t‖ ≤ K' * t ^ (-(1 : ℝ) / 2) := by
    intro t ht
    simp only [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    calc s₀ * ‖G (s₀ * t)‖ ≤ s₀ * (K * (s₀ * t) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hGb _ (hmap t ht)) hs₀.le
      _ = K * (s₀ * (s₀ * t) ^ (-(1 : ℝ) / 2)) := by ring
      _ = K' * t ^ (-(1 : ℝ) / 2) := by rw [hrp1 t ht.1, hK']; ring
  have hg1b : ∀ t ∈ Ioc 0 T, ‖g1 t‖ ≤ K' * t ^ (-(3 : ℝ) / 2) := by
    intro t ht
    simp only [hg1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    calc s₀ * (s₀ * ‖G1 (s₀ * t)‖) ≤ s₀ * (s₀ * (K * (s₀ * t) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG1b _ (hmap t ht)) hs₀.le) hs₀.le
      _ = K * (s₀ * s₀ * (s₀ * t) ^ (-(3 : ℝ) / 2)) := by ring
      _ = K' * t ^ (-(3 : ℝ) / 2) := by rw [hrp3 t ht.1, hK']; ring
  have key := osc_half hμ hT54 hK'0 hgc hgd hg1c hgb hg1b
  -- change of variables
  have hsub : ∫ t in (0 : ℝ)..T, g t * cubE (lam * s₀ ^ 3) (-1) (t : ℂ) =
      ∫ x in (0 : ℝ)..X, G x * cubE lam (-(s₀ ^ 2)) (x : ℂ) := by
    have h1 : ∫ t in (0 : ℝ)..T, g t * cubE (lam * s₀ ^ 3) (-1) (t : ℂ) =
        (s₀ : ℂ) * ∫ t in (0 : ℝ)..T, (G (s₀ * t) * cubE lam (-(s₀ ^ 2)) ((s₀ * t : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hg, cubE_scale]; ring
    have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := T)
      (fun x : ℝ => G x * cubE lam (-(s₀ ^ 2)) (x : ℂ)) hs₀.ne'
    simp only [mul_zero, hsT] at h2
    rw [h1, h2]
    simp only [Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs₀.ne', Complex.ofReal_one, one_mul]
  rw [← hsub]
  refine key.trans (le_of_eq ?_)
  have hsq3 : Real.sqrt (lam * s₀ ^ 3) = Real.sqrt lam * (s₀ * Real.sqrt s₀) := by
    have : lam * s₀ ^ 3 = lam * ((s₀ * Real.sqrt s₀) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hs₀.le]; ring
    rw [this, Real.sqrt_mul hlam.le, Real.sqrt_sq (by positivity)]
  rw [hsq3, hK']
  have hq : 0 < Real.sqrt s₀ := Real.sqrt_pos.mpr hs₀
  have hl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  field_simp


lemma cubE_conj (lam ah y : ℝ) : starRingEnd ℂ (cubE lam ah (y : ℂ)) = cubE lam ah ((-y : ℝ) : ℂ) := by
  unfold cubE
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_add, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast; ring

/-- **The negative half line**, by reflection and conjugation.  Class: proved. -/
theorem osc_neg {lam s₀ X K : ℝ} (hlam : 0 < lam) (hs₀ : 0 < s₀) (hμ : 2 ≤ lam * s₀ ^ 3) (hX : 5 / 4 * s₀ ≤ X)
    (hK : 0 ≤ K) {G G1 : ℝ → ℂ} (hGc : ContinuousOn G (Icc (-X) 0))
    (hGd : ∀ x ∈ Ico (-X) 0, HasDerivAt G (G1 x) x) (hG1c : ContinuousOn G1 (Ico (-X) 0))
    (hGb : ∀ x ∈ Ico (-X) 0, ‖G x‖ ≤ K * (-x) ^ (-(1 : ℝ) / 2))
    (hG1b : ∀ x ∈ Ico (-X) 0, ‖G1 x‖ ≤ K * (-x) ^ (-(3 : ℝ) / 2)) :
    ‖∫ x in (-X)..0, G x * cubE lam (-(s₀ ^ 2)) (x : ℂ)‖ ≤ 60 * K / (Real.sqrt lam * s₀) := by
  have hX0 : 0 ≤ X := by linarith only [hX, hs₀]
  have hrefl : ∫ x in (-X)..0, G x * cubE lam (-(s₀ ^ 2)) (x : ℂ) =
      ∫ y in (0 : ℝ)..X, G (-y) * cubE lam (-(s₀ ^ 2)) ((-y : ℝ) : ℂ) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := X)
      (fun x : ℝ => G x * cubE lam (-(s₀ ^ 2)) (x : ℂ))
    simp only [neg_zero] at this
    exact this.symm
  set Gh : ℝ → ℂ := fun y => starRingEnd ℂ (G (-y)) with hGh
  set Gh1 : ℝ → ℂ := fun y => -(starRingEnd ℂ (G1 (-y))) with hGh1
  have hconj : ∫ y in (0 : ℝ)..X, G (-y) * cubE lam (-(s₀ ^ 2)) ((-y : ℝ) : ℂ) =
      starRingEnd ℂ (∫ y in (0 : ℝ)..X, Gh y * cubE lam (-(s₀ ^ 2)) (y : ℂ)) := by
    rw [intervalIntegral.integral_of_le hX0, intervalIntegral.integral_of_le hX0, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hGh, map_mul, Complex.conj_conj, cubE_conj]
  have hmapc : ∀ y ∈ Icc (0 : ℝ) X, -y ∈ Icc (-X) 0 := fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hmap : ∀ y ∈ Ioc (0 : ℝ) X, -y ∈ Ico (-X) 0 := fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hGhc : ContinuousOn Gh (Icc 0 X) := by
    have := hGc.comp (by fun_prop : Continuous fun y : ℝ => -y).continuousOn hmapc
    exact (Complex.continuous_conj.comp_continuousOn this)
  have hGhd : ∀ y ∈ Ioc (0 : ℝ) X, HasDerivAt Gh (Gh1 y) y := by
    intro y hy
    have h1 := (hGd _ (hmap y hy)).scomp y (hasDerivAt_neg y)
    have h2 := h1.star
    refine h2.congr_deriv ?_
    simp [hGh1]
  have hGh1c : ContinuousOn Gh1 (Ioc 0 X) := by
    have := hG1c.comp (by fun_prop : Continuous fun y : ℝ => -y).continuousOn hmap
    exact (Complex.continuous_conj.comp_continuousOn this).neg
  have hGhb : ∀ y ∈ Ioc (0 : ℝ) X, ‖Gh y‖ ≤ K * y ^ (-(1 : ℝ) / 2) := by
    intro y hy
    have := hGb _ (hmap y hy)
    simpa [hGh] using this
  have hGh1b : ∀ y ∈ Ioc (0 : ℝ) X, ‖Gh1 y‖ ≤ K * y ^ (-(3 : ℝ) / 2) := by
    intro y hy
    have := hG1b _ (hmap y hy)
    simpa [hGh1] using this
  rw [hrefl, hconj, Complex.norm_conj]
  exact osc_pos hlam hs₀ hμ hX hK hGhc hGhd hGh1c hGhb hGh1b

/-- **The real-line oscillatory bound at scale `s₀`.**  Class: proved. -/
theorem osc_real {lam s₀ X K : ℝ} (hlam : 0 < lam) (hs₀ : 0 < s₀) (hμ : 2 ≤ lam * s₀ ^ 3) (hX : 5 / 4 * s₀ ≤ X)
    (hK : 0 ≤ K) {G G1 : ℝ → ℂ} (hGc : ContinuousOn G (Icc (-X) X))
    (hGd : ∀ x ∈ Icc (-X) X, x ≠ 0 → HasDerivAt G (G1 x) x)
    (hG1c : ContinuousOn G1 (Icc (-X) X \ {0}))
    (hGb : ∀ x ∈ Icc (-X) X, x ≠ 0 → ‖G x‖ ≤ K * |x| ^ (-(1 : ℝ) / 2))
    (hG1b : ∀ x ∈ Icc (-X) X, x ≠ 0 → ‖G1 x‖ ≤ K * |x| ^ (-(3 : ℝ) / 2)) :
    ‖∫ x in (-X)..X, G x * cubE lam (-(s₀ ^ 2)) (x : ℂ)‖ ≤ 120 * K / (Real.sqrt lam * s₀) := by
  have hX0 : 0 ≤ X := by linarith only [hX, hs₀]
  have hEc : Continuous fun x : ℝ => cubE lam (-(s₀ ^ 2)) (x : ℂ) :=
    (continuous_cubE lam _).comp Complex.continuous_ofReal
  have hgE : ContinuousOn (fun x : ℝ => G x * cubE lam (-(s₀ ^ 2)) (x : ℂ)) (Icc (-X) X) := hGc.mul hEc.continuousOn
  have hii : ∀ x y : ℝ, x ∈ Icc (-X) X → y ∈ Icc (-X) X →
      IntervalIntegrable (fun x : ℝ => G x * cubE lam (-(s₀ ^ 2)) (x : ℂ)) volume x y := fun x y hx hy =>
    (hgE.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hii (-X) 0 ⟨le_rfl, by linarith only [hX0]⟩
    ⟨by linarith only [hX0], hX0⟩) (hii 0 X ⟨by linarith only [hX0], hX0⟩ ⟨by linarith only [hX0], le_rfl⟩)
  rw [← hsplit]
  have hP := osc_pos hlam hs₀ hμ hX hK (G := G) (G1 := G1) (hGc.mono (fun x hx => ⟨by linarith only [hx.1, hX0], hx.2⟩))
    (fun x hx => hGd x ⟨by linarith only [hx.1, hX0], hx.2⟩ hx.1.ne')
    (hG1c.mono (fun x hx => ⟨⟨by linarith only [hx.1, hX0], hx.2⟩, hx.1.ne'⟩))
    (fun x hx => by have := hGb x ⟨by linarith only [hx.1, hX0], hx.2⟩ hx.1.ne'; rwa [abs_of_pos hx.1] at this)
    (fun x hx => by have := hG1b x ⟨by linarith only [hx.1, hX0], hx.2⟩ hx.1.ne'; rwa [abs_of_pos hx.1] at this)
  have hN := osc_neg hlam hs₀ hμ hX hK (G := G) (G1 := G1) (hGc.mono (fun x hx => ⟨hx.1, by linarith only [hx.2, hX0]⟩))
    (fun x hx => hGd x ⟨hx.1, by linarith only [hx.2, hX0]⟩ hx.2.ne)
    (hG1c.mono (fun x hx => ⟨⟨hx.1, by linarith only [hx.2, hX0]⟩, hx.2.ne⟩))
    (fun x hx => by
      have := hGb x ⟨hx.1, by linarith only [hx.2, hX0]⟩ hx.2.ne; rwa [abs_of_neg hx.2] at this)
    (fun x hx => by
      have := hG1b x ⟨hx.1, by linarith only [hx.2, hX0]⟩ hx.2.ne; rwa [abs_of_neg hx.2] at this)
  refine (norm_add_le _ _).trans ?_
  have : 120 * K / (Real.sqrt lam * s₀) = 60 * K / (Real.sqrt lam * s₀) + 60 * K / (Real.sqrt lam * s₀) := by ring
  rw [this]
  exact add_le_add hN hP

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.osc_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms osc_real

end

end FormalResearch.ModularBootstrap.FiveTerm
