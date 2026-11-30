module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Bound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# FIVE-U package E2, part 11: the theorem `E2`

`E2` follows from `E1`: the logarithm of `B_D` is the explicit comb logarithm `combLog`, `Φ̃ = L - cΦ_0 - ΔΦ_δ - (iπ - (3/2) φ_{ξ_*})`
is `O(λ)` in sup norm on `|Im b - 1/2| ≤ 3/32` (`phit_zeroth`), and the `C²` bounds on `|Im b - 1/2| ≤ 1/16` follow by Cauchy
estimates on discs of radius `1/64`.  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory Metric
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Design

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

lemma lam_le_one {c : ℝ} (hc : 1 / kTip ≤ c) : lam c ≤ 1 := by
  have hk := kTip_pos
  have : 1 ≤ kTip * c := by
    have := (div_le_iff₀ hk).mp hc
    linarith only [this, mul_comm kTip c]
  unfold lam lambdaComb
  exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)

/-- `Re ∫ f = 0` when `Re f = 0` pointwise. -/
lemma re_setIntegral_eq_zero {f : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ y ∈ s, (f y).re = 0) :
    (∫ y in s, f y).re = 0 := by
  by_cases hint : IntegrableOn f s
  · have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    rw [setIntegral_congr_fun hs h]
    simp
  · rw [integral_undef hint]; simp

lemma phiY_half_I (y : ℝ) : phiY y (Complex.I / 2) = 0 := by
  unfold phiY
  simp

lemma Phi0_half_I : Phi0 (Complex.I / 2) = 0 := by
  unfold Phi0
  simp [phiY_half_I]

lemma DeltaPhi_half_I (δ : ℝ) : DeltaPhi δ (Complex.I / 2) = 0 := by
  unfold DeltaPhi
  simp [phiY_half_I]

lemma re_Phi0_edge (v : ℝ) : (Phi0 ((v : ℂ) + Complex.I / 2)).re = 0 := by
  unfold Phi0
  refine re_setIntegral_eq_zero measurableSet_Ioi (fun y _ => ?_)
  rw [Complex.re_ofReal_mul, re_phiY_half, mul_zero]

lemma re_DeltaPhi_edge (δ : ℝ) (v : ℝ) : (DeltaPhi δ ((v : ℂ) + Complex.I / 2)).re = 0 := by
  unfold DeltaPhi
  rw [show (1 / (π : ℂ)) = (((1 / π : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have : (∫ y in Ioi xiStar, ((deriv (dphi δ) y : ℝ) : ℂ) * phiY y ((v : ℂ) + Complex.I / 2)).re = 0 :=
    re_setIntegral_eq_zero measurableSet_Ioi (fun y _ => by
      rw [Complex.re_ofReal_mul, re_phiY_half, mul_zero])
  rw [this, mul_zero]

/-- One Cauchy step: a sup bound `B` on `|Im z - 1/2| ≤ m + 1/64` gives `‖f'‖ ≤ 64 B` on `|Im z - 1/2| ≤ m`. -/
lemma cauchy_step {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | |z.im - 1 / 2| < 1 / 8}) {m B : ℝ}
    (hm : m + 1 / 64 < 1 / 8)
    (hB : ∀ z : ℂ, |z.im - 1 / 2| ≤ m + 1 / 64 → ‖f z‖ ≤ B) {b : ℂ} (hb : |b.im - 1 / 2| ≤ m) :
    ‖deriv f b‖ ≤ 64 * B := by
  have hsub : closedBall b (1 / 64) ⊆ {z : ℂ | |z.im - 1 / 2| < 1 / 8} := by
    intro z hz
    have h1 : |z.im - b.im| ≤ 1 / 64 := by
      have := Complex.abs_im_le_norm (z - b)
      rw [Complex.sub_im] at this
      exact this.trans (by simpa [dist_eq_norm] using mem_closedBall.mp hz)
    change |z.im - 1 / 2| < 1 / 8
    have : |z.im - 1 / 2| ≤ |z.im - b.im| + |b.im - 1 / 2| := by
      have := abs_add_le (z.im - b.im) (b.im - 1 / 2)
      rwa [show z.im - b.im + (b.im - 1 / 2) = z.im - 1 / 2 by ring] at this
    linarith
  have hd : DiffContOnCl ℂ f (ball b (1 / 64)) :=
    (hf.mono (fun z hz => hsub ((closure_ball_subset_closedBall) hz)) :
      DifferentiableOn ℂ f (closure (ball b (1 / 64)))).diffContOnCl
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 64) hd (C := B) (fun z hz => by
    apply hB
    have h1 : |z.im - b.im| ≤ 1 / 64 := by
      have := Complex.abs_im_le_norm (z - b)
      rw [Complex.sub_im] at this
      exact this.trans (by simpa [dist_eq_norm] using mem_sphere.mp hz |>.le)
    have : |z.im - 1 / 2| ≤ |z.im - b.im| + |b.im - 1 / 2| := by
      have := abs_add_le (z.im - b.im) (b.im - 1 / 2)
      rwa [show z.im - b.im + (b.im - 1 / 2) = z.im - 1 / 2 by ring] at this
    linarith)
  calc ‖deriv f b‖ ≤ B / (1 / 64) := this
    _ = 64 * B := by ring

/-- Two Cauchy steps: a sup bound `B` on `|Im z - 1/2| ≤ 3/32` gives `‖f'‖, ‖f''‖ ≤ 4096 B` on `|Im z - 1/2| ≤ 1/16`. -/
lemma cauchy_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | |z.im - 1 / 2| < 1 / 8}) {B : ℝ}
    (hB : ∀ z : ℂ, |z.im - 1 / 2| ≤ 3 / 32 → ‖f z‖ ≤ B) {b : ℂ} (hb : |b.im - 1 / 2| ≤ 1 / 16) :
    ‖deriv f b‖ ≤ 64 * B ∧ ‖deriv (deriv f) b‖ ≤ 4096 * B := by
  have hopen : IsOpen {z : ℂ | |z.im - 1 / 2| < 1 / 8} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have h1 : ∀ z : ℂ, |z.im - 1 / 2| ≤ 5 / 64 → ‖deriv f z‖ ≤ 64 * B := fun z hz =>
    cauchy_step hf (m := 5 / 64) (by norm_num) (fun w hw => hB w (by linarith)) hz
  refine ⟨cauchy_step hf (m := 1 / 16) (by norm_num) (fun w hw => hB w (by linarith)) hb, ?_⟩
  have := cauchy_step (f := deriv f) (hf.deriv hopen) (m := 1 / 16) (by norm_num) (B := 64 * B)
    (fun w hw => h1 w (by linarith)) hb
  linarith

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
