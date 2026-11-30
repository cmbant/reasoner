module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpSaddle
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemLine
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemCone

/-!
# S7 (saddle regime): the remainder integral `remInt` for `â = -s₀²`

C11 (2), `cts:regI-vdC`, remainders (`v > 2`).  **Proved.**  For generic secant data (as in `remLine_bound`), `σ > 0`, `â = a + ψ/λ = -s₀²`, `λ s₀³ ≥ 2`, `s₀² ≤ s₁²/2`:
`‖∫_{-s₁}^{s₁} remAmp(x + i s₁/2) e^{iλ(a s + s³/3)} dx‖ ≤ λ⁻¹ (2 K_v e^{-λ (s₁/2)(5/12)s₁²} + 120 K/(√λ s₀) + 24 K_v/(5 λ s₁²))` (`remSaddle_bound`),
with `K_v = remK1 s₁^{-1/2}` and `K = remK1 + 20 remK5` (constants of `remH_bounds_cone`, depending only on `r_s, M`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval
open FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The cone constant for the secant remainders of `B`, `‖B‖ ≤ M` on `ball 0 rs`. -/
def remKc (rs M κ : ℝ) : ℝ := remHKc (rs ^ 2 / 16) (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs κ

lemma remKc_nonneg {rs M κ : ℝ} (hrs : 0 < rs) (hM : 0 ≤ M) (hκ : 0 ≤ κ) : 0 ≤ remKc rs M κ := by
  unfold remKc remHKc; positivity

/-- The right-hand side of `remSaddle_bound`, with `C_V = K_v`, `C_S = K`. -/
def saddleRHS (CV CS s₁ lam s₀ : ℝ) : ℝ :=
  lam⁻¹ * (2 * (CV * Real.exp (-(lam * (s₁ / 2 * (5 / 12 * s₁ ^ 2))))) + 120 * CS / (Real.sqrt lam * s₀) +
    2 * (CV * (12 / 5 / (lam * s₁ ^ 2))))

/-- **The remainder integral at a saddle.**  Class: proved. -/
theorem remSaddle_bound {B : ℂ → ℂ} {rs M σ ψ a lam s₁ s₀ : ℝ} (hrs : 0 < rs)
    (hB : DifferentiableOn ℂ B (ball (0 : ℂ) rs)) (hM : ∀ w ∈ ball (0 : ℂ) rs, ‖B w‖ ≤ M)
    (hah8 : ‖-(((a + ψ / lam : ℝ)) : ℂ)‖ ≤ rs ^ 2 / 8) (hσ2 : ‖-(σ : ℂ) ^ 2‖ ≤ rs ^ 2 / 8) (hσ : 0 < σ)
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs20 : 20 * s₁ ^ 2 ≤ rs ^ 2) (hs₀ : 0 < s₀)
    (hahs : a + ψ / lam = -(s₀ ^ 2)) (hs₀s₁ : s₀ ^ 2 ≤ s₁ ^ 2 / 2) (hμ : 2 ≤ lam * s₀ ^ 3) :
    ‖∫ x in (-s₁)..s₁, remAmp σ ψ (((a + ψ / lam : ℝ)) : ℂ) (secRev B rs (((a + ψ / lam : ℝ)) : ℂ) (σ : ℂ))
        (secQodd B rs (((a + ψ / lam : ℝ)) : ℂ)) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x‖ ≤
      lam⁻¹ * (2 * (remKc rs M 1 * s₁ ^ (-(1 : ℝ) / 2) * Real.exp (-(lam * (s₁ / 2 * (5 / 12 * s₁ ^ 2))))) +
        120 * (remKc rs M 1 + 20 * remKc rs M 5) / (Real.sqrt lam * s₀) +
        2 * (remKc rs M 1 * s₁ ^ (-(1 : ℝ) / 2) * (12 / 5 / (lam * s₁ ^ 2)))) := by
  set ahr : ℝ := a + ψ / lam with hahr
  set ϱ : ℝ := rs ^ 2 / 16 with hϱdef
  have hϱ : 0 < ϱ := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hrs))
  have h1 : -((ahr : ℝ) : ℂ) ∈ ball (0 : ℂ) (secR rs) := by
    rw [mem_ball_zero_iff]; unfold secR; nlinarith only [hah8, hrs]
  have h2 : -(σ : ℂ) ^ 2 ∈ ball (0 : ℂ) (secR rs) := by
    rw [mem_ball_zero_iff]; unfold secR; nlinarith only [hσ2, hrs]
  obtain ⟨hRd0, hQd0⟩ := sec_holo hrs hB h1 h2
  have h3ϱ : 3 * ϱ ≤ secR rs := by unfold secR; rw [hϱdef]; nlinarith only [sq_nonneg rs]
  have h3ϱ' : 3 * ϱ ≤ secS rs := h3ϱ.trans (secR_lt_secS hrs).le
  have hRd : DifferentiableOn ℂ (secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ)) (ball 0 (3 * ϱ)) :=
    hRd0.mono (ball_subset_ball h3ϱ)
  have hQd : DifferentiableOn ℂ (secQodd B rs ((ahr : ℝ) : ℂ)) (ball 0 (3 * ϱ)) := hQd0.mono (ball_subset_ball h3ϱ')
  have hbd : ∀ q : ℂ, ‖q‖ ≤ 2 * ϱ → ‖secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ) q‖ ≤ 93 * M / rs ^ 4 ∧
      ‖secQodd B rs ((ahr : ℝ) : ℂ) q‖ ≤ 4 * M / rs ^ 3 := fun q hq =>
    sec_remainder_bounds hrs hB hM hah8 hσ2 (by rw [hϱdef] at hq; linarith only [hq])
  have hσrs : σ ≤ rs / 2 := by
    have : σ ^ 2 ≤ (rs / 2) ^ 2 := by
      have e : ‖-(σ : ℂ) ^ 2‖ = σ ^ 2 := by
        rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.le]
      nlinarith only [hσ2, e, sq_nonneg rs]
    exact (pow_le_pow_iff_left₀ hσ.le (by linarith only [hrs]) two_ne_zero).mp this
  have hs₁rs : s₁ ≤ rs / 4 := by
    have : s₁ ^ 2 ≤ (rs / 4) ^ 2 := by nlinarith only [hs20, sq_nonneg rs]
    exact (pow_le_pow_iff_left₀ hs₁.le (by linarith only [hrs]) two_ne_zero).mp this
  set d : ℝ := s₁ / 2 with hd
  have hd0 : 0 < d := by rw [hd]; positivity
  set Rev := secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ) with hRev
  set Qodd := secQodd B rs ((ahr : ℝ) : ℂ) with hQodd
  have hslit : ∀ y : ℝ, 0 ≤ y → ∀ x : ℝ, (σ : ℂ) - Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    intro y hy x
    left
    have : ((σ : ℂ) - Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)).re = σ + y := by simp
    rw [this]; linarith only [hσ, hy]
  have hmemdom : ∀ x y : ℝ, |x| ≤ s₁ → 0 ≤ y → y ≤ d → ((x : ℂ) + (y : ℂ) * Complex.I) ∈ remDom σ ϱ := by
    intro x y hx hy0 hy
    obtain ⟨hn2, -⟩ := rect_norm_le hs₁ hs20 hrs hx hy0 hy
    exact ⟨by show ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ 2‖ < 3 * ϱ; rw [hϱdef]; linarith only [hn2, pow_pos hrs 2], hslit y hy0 x⟩
  have hRU : Icc (-s₁) s₁ ×ℂ Icc 0 d ⊆ remDom σ ϱ := by
    intro s hs
    have hs' : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := by simp
    rw [hs']
    exact hmemdom s.re s.im (abs_le.mpr (by simpa using hs.1)) (by simpa using hs.2.1) (by simpa using hs.2.2)
  -- vertical sides
  have hvert : ∀ s ∈ Icc (-s₁) s₁ ×ℂ Icc 0 d, (s.re = s₁ ∨ s.re = -s₁) →
      ‖remH σ Rev Qodd s‖ ≤ remKc rs M 1 * s₁ ^ (-(1 : ℝ) / 2) ∧
        ‖deriv (remH σ Rev Qodd) s‖ ≤ remKc rs M 1 * s₁ ^ (-(1 : ℝ) / 2) := by
    intro s hs hre
    obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, s = (x : ℂ) + (y : ℂ) * Complex.I := ⟨s.re, s.im, by simp⟩
    have hx : |x| ≤ s₁ := abs_le.mpr (by simpa using hs.1)
    have hy0 : 0 ≤ y := by simpa using hs.2.1
    have hy : y ≤ d := by simpa using hs.2.2
    have hre' : x = s₁ ∨ x = -s₁ := by simpa using hre
    obtain ⟨hn2, hn1⟩ := rect_norm_le hs₁ hs20 hrs hx hy0 hy
    obtain ⟨hc1, hc2⟩ := norm_le_norm_add_I_mul hσ.le (s := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy0)
    have hN : s₁ ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (σ : ℂ)‖ := by
      have := Complex.abs_re_le_norm (((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (σ : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        mul_zero, zero_mul, sub_self, add_zero, mul_one] at this
      have habs : |x| = s₁ := by rcases hre' with h | h <;> simp [h, abs_of_pos hs₁]
      linarith only [this, habs]
    have hΛ : ‖((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (σ : ℂ)‖ ≤ rs := by
      have : ‖((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (σ : ℂ)‖ ≤
          ‖(x : ℂ) + (y : ℂ) * Complex.I‖ + ‖Complex.I * (σ : ℂ)‖ := norm_add_le _ _
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le] at this
      linarith only [this, hn1, hσrs, hrs]
    have := remH_bounds_cone (ϱ := ϱ) (MR := 93 * M / rs ^ 4) (MQ := 4 * M / rs ^ 3) (Λ := rs) (κ := 1) (ν := s₁) hϱ hRd hQd
      (fun q hq => (hbd q hq).1) (fun q hq => (hbd q hq).2) (le_refl 1) hs₁ (hslit y hy0 x) hN
      (by rw [hϱdef]; exact hn2) hΛ (by rw [one_mul]; exact hc1) (by rw [one_mul]; exact hc2)
    exact ⟨this.2.1, this.2.2⟩
  -- the real axis
  have hreg := remH_real_regular (σ := σ) (ϱ := ϱ) (MR := 93 * M / rs ^ 4) (MQ := 4 * M / rs ^ 3) (Λ := rs) (X := s₁)
    (Rev := Rev) (Qodd := Qodd) hϱ hRd hQd (fun q hq => (hbd q hq).1) (fun q hq => (hbd q hq).2) hσ hs₁
    (by rw [hϱdef]; nlinarith only [hs20]) (by linarith only [hs₁rs, hσrs, hrs])
  obtain ⟨-, -, hG1c, hGb, hG1b⟩ := hreg
  have hK1 : 0 ≤ remKc rs M 1 := remKc_nonneg hrs hM0 zero_le_one
  have hK5 : 0 ≤ remKc rs M 5 := remKc_nonneg hrs hM0 (by norm_num)
  have e1 : remKc rs M 1 = remHKc ϱ (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs 1 := rfl
  have e5 : remKc rs M 5 = remHKc ϱ (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs 5 := rfl
  have hKv0 : 0 ≤ remKc rs M 1 * s₁ ^ (-(1 : ℝ) / 2) := mul_nonneg hK1 (Real.rpow_nonneg hs₁.le _)
  have hmain := saddle_line_bound (lam := lam) (ah := ahr) (s₀ := s₀) (s₁ := s₁) (d := d)
    (K := remKc rs M 1 + 20 * remKc rs M 5) (Kv := remKc rs M 1 * s₁ ^ (-(1 : ℝ) / 2)) hahs hlam hs₀ hs₁ hd0 le_rfl hμ hs₀s₁
    (by positivity) (isOpen_remDom σ ϱ) (differentiableOn_remH hRd hQd) hRU
    (fun s hs hre => (hvert s hs hre).1) (fun s hs hre => (hvert s hs hre).2)
    (fun x hx hx0 => (hGb x hx hx0).trans (by
      have : 0 ≤ |x| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
      exact mul_le_mul_of_nonneg_right (by linarith only [hK5, e1, e5]) this))
    hG1c
    (fun x hx hx0 => (hG1b x hx hx0).trans (by
      have : 0 ≤ |x| ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
      exact mul_le_mul_of_nonneg_right (by linarith only [hK1, e1, e5]) this))
  have hconv : ∀ x : ℝ, remAmp σ ψ (((a + ψ / lam : ℝ)) : ℂ) (secRev B rs (((a + ψ / lam : ℝ)) : ℂ) (σ : ℂ))
        (secQodd B rs (((a + ψ / lam : ℝ)) : ℂ)) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
      ((((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 + (ahr : ℂ)) * remH σ Rev Qodd ((x : ℂ) + (d : ℂ) * Complex.I)) *
        cubE lam ahr ((x : ℂ) + (d : ℂ) * Complex.I) := fun x => remAmp_mul_linePhase hlam _ _ x
  refine le_of_eq_of_le (congrArg norm (intervalIntegral.integral_congr fun x _ => hconv x)) (hmain.trans_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.remSaddle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remSaddle_bound

end

end FormalResearch.ModularBootstrap.FiveTerm
