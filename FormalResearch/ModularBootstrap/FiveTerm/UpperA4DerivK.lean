module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tip

/-!
# FIVE-U assembly A4, bridge point (ii): `x ↦ ∂_y 𝒦(x, ξ_*)` is Lipschitz on `[ξ_*, ξ_* + r]`

`derivK_lip`: `∃ r > 0, ∃ C, ∀ x y ∈ [ξ_*, ξ_*+r], |∂_y 𝒦(x,ξ_*) - ∂_y 𝒦(y,ξ_*)| ≤ C |x - y|`.
Proof: `∂_y𝒦 = -L'(x-ξ_*) - D_y(x,ξ_*)/D(x,ξ_*) + H'(x+ξ_*)` (`deriv_langerK_eq`), `D_y(x,ξ_*) = ∫₀¹ (1-t) τ''(ξ_* + t(x-ξ_*)) dt`
(`deriv_langerD_eq`, `hadInt_swap`); the Hadamard integral of a Lipschitz kernel is Lipschitz with the same constant
(`hadInt_lip`); `D(·,ξ_*)`, `L'`, `H'` are `C¹` on compact intervals; `D ≥ D_min > 0` there.  Class: proved.
-/

@[expose] public section

open Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4DerivK

open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- A `C¹` function on an open set is Lipschitz on a compact interval inside it. -/
lemma lip_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hab : Icc a b ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C * |x - y| := by
  have hd : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (hd.mono hab)
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ f z := fun z hz =>
    ((hf z (hab hz)).differentiableWithinAt one_ne_zero).differentiableAt (hU.mem_nhds (hab hz))
  have := Convex.norm_image_sub_le_of_norm_deriv_le hdiff (C := max C 0) (fun z hz => (hC z hz).trans (le_max_left _ _))
    (convex_Icc a b) hy hx
  simpa [Real.norm_eq_abs] using this

/-- The Hadamard integral of a Lipschitz kernel against a weight bounded by `1` is Lipschitz with the same constant. -/
lemma hadInt_lip {w K : ℝ → ℝ} {c r M : ℝ} (hw : Continuous w) (hw1 : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ 1)
    (hK : ∀ u ∈ Icc (c - r) (c + r), ∀ v ∈ Icc (c - r) (c + r), |K u - K v| ≤ M * |u - v|)
    (hM : 0 ≤ M) {x x' : ℝ} (hx : x ∈ Icc (c - r) (c + r)) (hx' : x' ∈ Icc (c - r) (c + r)) :
    |hadInt w K c x - hadInt w K c x'| ≤ M * |x - x'| := by
  have hmem : ∀ z ∈ Icc (c - r) (c + r), ∀ t ∈ Icc (0 : ℝ) 1, c + t * (z - c) ∈ Icc (c - r) (c + r) := by
    intro z hz t ht
    obtain ⟨h1, h2⟩ := hz
    obtain ⟨t0, t1⟩ := ht
    have hr : 0 ≤ r := by linarith
    constructor <;> nlinarith
  have hKc : ContinuousOn K (Icc (c - r) (c + r)) := by
    have : LipschitzOnWith (Real.toNNReal M) K (Icc (c - r) (c + r)) := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM]
      exact hK u hu v hv
    exact this.continuousOn
  have hint : ∀ z ∈ Icc (c - r) (c + r),
      IntervalIntegrable (fun t => w t * K (c + t * (z - c))) MeasureTheory.volume 0 1 := by
    intro z hz
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hw.continuousOn.mul (hKc.comp (by fun_prop) fun t ht => hmem z hz t ht)
  unfold hadInt
  rw [← intervalIntegral.integral_sub (hint x hx) (hint x' hx')]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => w t * K (c + t * (x - c)) - w t * K (c + t * (x' - c))) (C := M * |x - x'|) ?_
  · simpa [Real.norm_eq_abs] using this
  · intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have h1 := hK _ (hmem x hx t ht') _ (hmem x' hx' t ht')
    have h2 : |c + t * (x - c) - (c + t * (x' - c))| ≤ |x - x'| := by
      have : c + t * (x - c) - (c + t * (x' - c)) = t * (x - x') := by ring
      rw [this, abs_mul, abs_of_nonneg ht'.1]
      calc t * |x - x'| ≤ 1 * |x - x'| := by gcongr; exact ht'.2
        _ = _ := one_mul _
    calc |w t| * |K (c + t * (x - c)) - K (c + t * (x' - c))|
        ≤ 1 * (M * |x - x'|) := by
          refine mul_le_mul (hw1 t ht') (h1.trans ?_) (abs_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_left h2 hM
      _ = _ := one_mul _

/-- Quotient estimate. -/
lemma quot_lip {a a' b b' m Ba Bb : ℝ} (hm : 0 < m) (hb : m ≤ b) (hb' : m ≤ b')
    (ha' : |a'| ≤ Ba) (hbb : |b'| ≤ Bb) :
    |a / b - a' / b'| ≤ (|a - a'| * Bb + Ba * |b - b'|) / m ^ 2 := by
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  have hb0' : 0 < b' := lt_of_lt_of_le hm hb'
  have hBa : 0 ≤ Ba := (abs_nonneg _).trans ha'
  have hBb : 0 ≤ Bb := (abs_nonneg _).trans hbb
  have : a / b - a' / b' = ((a - a') * b' + a' * (b' - b)) / (b * b') := by
    field_simp; ring
  rw [this, abs_div, abs_of_pos (mul_pos hb0 hb0')]
  rw [div_le_div_iff₀ (mul_pos hb0 hb0') (pow_pos hm 2)]
  have hnum : |(a - a') * b' + a' * (b' - b)| ≤ |a - a'| * Bb + Ba * |b - b'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm b' b]
    gcongr
  have hbb2 : m ^ 2 ≤ b * b' := by nlinarith
  calc |(a - a') * b' + a' * (b' - b)| * m ^ 2
      ≤ (|a - a'| * Bb + Ba * |b - b'|) * (b * b') := by
        refine mul_le_mul hnum hbb2 (by positivity) (by positivity)
    _ = _ := by ring


lemma contDiffOn_derivL : ContDiff ℝ 1 (deriv langerL) := by
  have := (contDiff_langerL 2).iterate_deriv' 1 1
  simpa using this

lemma contDiffOn_combHDeriv : ContDiffOn ℝ 1 combHDeriv (Ioi 0) := by
  unfold combHDeriv
  refine ContDiffOn.div contDiffOn_const ?_ fun z hz => ?_
  · exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffOn
  · exact (Real.sinh_pos_iff.2 (by have : (0 : ℝ) < z := hz; positivity)).ne'

lemma contDiffOn_langerD_xi : ContDiffOn ℝ 1 (fun z => langerD xiStar z) (Ioi 0) :=
  fun _ hz => (contDiffAt_langerD 1 xiStar_pos hz).contDiffWithinAt

theorem derivK_lip : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc xiStar (xiStar + r), ∀ y ∈ Icc xiStar (xiStar + r),
    |deriv (fun z => langerK x z) xiStar - deriv (fun z => langerK y z) xiStar| ≤ C * |x - y| := by
  have hξ := xiStar_pos
  set ξ := xiStar with hξdef
  set r := ξ / 8 with hr
  have hr0 : 0 < r := by positivity
  have hI : Icc ξ (ξ + r) ⊆ ball ξ (ξ / 4) := by
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  -- the three Lipschitz pieces
  obtain ⟨CL, hCL0, hCL⟩ := lip_of_contDiffOn (U := univ) (a := 0) (b := r) isOpen_univ
    contDiffOn_derivL.contDiffOn (subset_univ _)
  obtain ⟨CH, hCH0, hCH⟩ := lip_of_contDiffOn (U := Ioi 0) (a := 2 * ξ) (b := 2 * ξ + r) isOpen_Ioi
    contDiffOn_combHDeriv (fun z hz => by show 0 < z; linarith [hz.1])
  obtain ⟨CD, hCD0, hCD⟩ := lip_of_contDiffOn (U := Ioi 0) (a := ξ) (b := ξ + r) isOpen_Ioi
    contDiffOn_langerD_xi (fun z hz => by show 0 < z; linarith [hz.1])
  obtain ⟨C2, hC20, hC2⟩ := lip_of_contDiffOn (U := Ioi 0) (a := ξ - r) (b := ξ + r) isOpen_Ioi
    contDiffOn_deriv2_langerTau (fun z hz => by show 0 < z; linarith [hz.1])
  have hDy : ∀ x ∈ Icc ξ (ξ + r), deriv (langerD x) ξ = hadInt (fun t => 1 - t) (deriv (deriv langerTau)) ξ x := by
    intro x hx
    have hx' := hI hx
    rw [mem_ball, Real.dist_eq, abs_lt] at hx'
    have hxb : ξ ∈ ball x (ξ / 4) := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
    rw [deriv_langerD_eq (by linarith [hx'.1]) hxb, hadInt_swap]
    congr 1
    funext t
    ring
  have hDyLip : ∀ x ∈ Icc ξ (ξ + r), ∀ y ∈ Icc ξ (ξ + r),
      |deriv (langerD x) ξ - deriv (langerD y) ξ| ≤ C2 * |x - y| := by
    intro x hx y hy
    rw [hDy x hx, hDy y hy]
    refine hadInt_lip (r := r) (by fun_prop) (fun t ht => ?_) (fun u hu v hv => hC2 u hu v hv) hC20
      ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  -- bounds
  have hcontDy : ContinuousOn (fun x : ℝ => deriv (langerD x) ξ) (Icc ξ (ξ + r)) :=
    continuousOn_derivD_xiStar.mono (fun x hx => hI hx)
  obtain ⟨BDy, hBDy⟩ := (isCompact_Icc (a := ξ) (b := ξ + r)).exists_bound_of_continuousOn hcontDy
  have hcontD : ContinuousOn (fun x : ℝ => langerD x ξ) (Icc ξ (ξ + r)) := by
    have : (fun x : ℝ => langerD x ξ) = fun x => langerD ξ x := funext fun z => langerD_comm z ξ
    rw [this]
    exact contDiffOn_langerD_xi.continuousOn.mono (fun z hz => by show 0 < z; linarith [hz.1])
  obtain ⟨BD, hBD⟩ := (isCompact_Icc (a := ξ) (b := ξ + r)).exists_bound_of_continuousOn hcontD
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := ξ) (b := ξ + r)).exists_isMinOn
    (Set.nonempty_Icc.2 (by linarith)) hcontD
  set m := langerD x0 ξ with hm
  have hm0 : 0 < m := langerD_pos (by linarith [hx0.1]) hξ
  have hmD : ∀ x ∈ Icc ξ (ξ + r), m ≤ langerD x ξ := fun x hx => hmin hx
  have hBD0 : 0 ≤ max BD 0 := le_max_right _ _
  have hBDy0 : 0 ≤ max BDy 0 := le_max_right _ _
  refine ⟨r, hr0, CL + CH + (C2 * max BD 0 + max BDy 0 * CD) / m ^ 2, by positivity, ?_⟩
  intro x hx y hy
  have hx0' : 0 < x := by linarith [hx.1]
  have hy0' : 0 < y := by linarith [hy.1]
  have hKx : deriv (fun z => langerK x z) ξ = -deriv langerL (x - ξ) -
      deriv (langerD x) ξ / langerD x ξ + combHDeriv (x + ξ) := deriv_langerK_eq hx0' hξ
  have hKy : deriv (fun z => langerK y z) ξ = -deriv langerL (y - ξ) -
      deriv (langerD y) ξ / langerD y ξ + combHDeriv (y + ξ) := deriv_langerK_eq hy0' hξ
  rw [hKx, hKy]
  have e1 : |deriv langerL (x - ξ) - deriv langerL (y - ξ)| ≤ CL * |x - y| := by
    have := hCL (x - ξ) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y - ξ)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa using this
  have e3 : |combHDeriv (x + ξ) - combHDeriv (y + ξ)| ≤ CH * |x - y| := by
    have := hCH (x + ξ) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y + ξ)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h' : x + ξ - (y + ξ) = x - y := by ring
    rwa [h'] at this
  have e2 : |deriv (langerD x) ξ / langerD x ξ - deriv (langerD y) ξ / langerD y ξ| ≤
      (C2 * max BD 0 + max BDy 0 * CD) / m ^ 2 * |x - y| := by
    have h := quot_lip (a := deriv (langerD x) ξ) (a' := deriv (langerD y) ξ) (b := langerD x ξ)
      (b' := langerD y ξ) (m := m) (Ba := max BDy 0) (Bb := max BD 0) hm0 (hmD x hx) (hmD y hy)
      (by have := hBDy y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _))
      (by have := hBD y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _))
    refine h.trans ?_
    have a1 := hDyLip x hx y hy
    have a2 : |langerD x ξ - langerD y ξ| ≤ CD * |x - y| := by
      have := hCD x hx y hy
      rwa [langerD_comm xiStar x, langerD_comm xiStar y] at this
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right a1 hBD0, mul_le_mul_of_nonneg_left a2 hBDy0]
  have : -deriv langerL (x - ξ) - deriv (langerD x) ξ / langerD x ξ + combHDeriv (x + ξ) -
      (-deriv langerL (y - ξ) - deriv (langerD y) ξ / langerD y ξ + combHDeriv (y + ξ)) =
      -(deriv langerL (x - ξ) - deriv langerL (y - ξ)) -
      (deriv (langerD x) ξ / langerD x ξ - deriv (langerD y) ξ / langerD y ξ) +
      (combHDeriv (x + ξ) - combHDeriv (y + ξ)) := by ring
  rw [this]
  calc _ ≤ |-(deriv langerL (x - ξ) - deriv langerL (y - ξ)) -
      (deriv (langerD x) ξ / langerD x ξ - deriv (langerD y) ξ / langerD y ξ)| +
      |combHDeriv (x + ξ) - combHDeriv (y + ξ)| := abs_add_le _ _
    _ ≤ (|-(deriv langerL (x - ξ) - deriv langerL (y - ξ))| +
      |deriv (langerD x) ξ / langerD x ξ - deriv (langerD y) ξ / langerD y ξ|) +
      |combHDeriv (x + ξ) - combHDeriv (y + ξ)| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by rw [abs_neg]; nlinarith [e1, e2, e3]

#print axioms derivK_lip

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4DerivK
