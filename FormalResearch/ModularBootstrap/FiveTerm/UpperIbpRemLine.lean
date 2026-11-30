module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemH
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpSplit

/-!
# S7: the remainder integral on a horizontal line `Im s = h` (generic secant data)

C11 (2), `cts:regI-vdC`, remainders.  **Proved.**  For `B` holomorphic on `ball 0 r_s` with `‖B‖ ≤ M`, secant nodes `-â, -σ²` in `‖·‖ ≤ r_s²/8`, `20 s₁² ≤ r_s²`,
`0 < h ≤ s₁/2` and `â = a + ψ/λ ≥ -s₁²/2` (`remLine_bound`):

`‖∫_{-s₁}^{s₁} remAmp(x + i s₁/2) e^{iλ(a s + s³/3)} dx‖ ≤ λ⁻¹ K h^{-1/2} (e^{-5λ h s₁²/12}(2 + s₁) + e^{-λ h(â - h²/3)} √(π/(λ h)))`,

with `K = remHK (r_s²/16) (93M/r_s⁴) (4M/r_s³) r_s` (one integration by parts on `Im s = s₁/2`, Cauchy deformation to `Im s = h`, `|H|,|H'| ≲ h^{-1/2}`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval
open FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- Holomorphy of the secant remainders `R_ev`, `Q_odd` (they are divided differences of holomorphic functions). -/
theorem sec_holo {B : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hB : DifferentiableOn ℂ B (ball (0 : ℂ) r))
    {ah σ : ℂ} (h₁ : -ah ∈ ball (0 : ℂ) (secR r)) (h₂ : -σ ^ 2 ∈ ball (0 : ℂ) (secR r)) :
    DifferentiableOn ℂ (secRev B r ah σ) (ball 0 (secR r)) ∧ DifferentiableOn ℂ (secQodd B r ah) (ball 0 (secS r)) := by
  have hE := differentiableOn_evenPart hr hB
  have hO := differentiableOn_oddPartI hr hB
  obtain ⟨h1, h2, -⟩ := upperCfu_secant (E := evenPart B) (O := oddPartI B) (secR_pos hr) (secR_lt_secS hr)
    (secS_lt_sq hr) hE hO h₁ h₂
  exact ⟨h1, h2⟩

lemma remAmp_mul_linePhase {σ ψ a lam s₁ : ℝ} (hlam : 0 < lam) (Rev Qodd : ℂ → ℂ) (x : ℝ) :
    remAmp σ ψ (((a + ψ / lam : ℝ)) : ℂ) Rev Qodd ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
      ((((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 + ((a + ψ / lam : ℝ) : ℂ)) *
        remH σ Rev Qodd ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)) *
        cubE lam (a + ψ / lam) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [remAmp_eq]
  unfold linePhase cubE
  set s : ℂ := (x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have : Complex.exp (Complex.I * (ψ : ℂ) * s) * Complex.exp (Complex.I * (lam : ℂ) * ((a : ℂ) * s + s ^ 3 / 3)) =
      Complex.exp (Complex.I * (lam : ℂ) * (((a + ψ / lam : ℝ) : ℂ) * s + s ^ 3 / 3)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [← this]; ring

lemma remHK_nonneg {ϱ MR MQ Λ : ℝ} (hϱ : 0 < ϱ) (hMR : 0 ≤ MR) (hMQ : 0 ≤ MQ) (hΛ : 0 ≤ Λ) :
    0 ≤ remHK ϱ MR MQ Λ := by
  unfold remHK; positivity

/-- On the rectangle `|x| ≤ s₁`, `h ≤ y ≤ s₁/2` (`20 s₁² ≤ r²`): `‖s²‖ ≤ r²/16`, `‖s‖ ≤ r/4`. -/
lemma rect_norm_le {r s₁ x y : ℝ} (hs : 0 < s₁) (hs20 : 20 * s₁ ^ 2 ≤ r ^ 2) (hr : 0 < r) (hx : |x| ≤ s₁)
    (hy0 : 0 ≤ y) (hy : y ≤ s₁ / 2) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ 2‖ ≤ r ^ 2 / 16 ∧ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ r / 4 := by
  have h2 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hx2 : x ^ 2 ≤ s₁ ^ 2 := by rw [← sq_abs x]; exact sq_le_sq' (by linarith only [abs_nonneg x, hs]) hx
  have hy2 : y ^ 2 ≤ (s₁ / 2) ^ 2 := sq_le_sq' (by linarith only [hy0, hs]) hy
  have h16 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ r ^ 2 / 16 := by rw [h2]; nlinarith only [hx2, hy2, hs20]
  refine ⟨by rw [norm_pow]; exact h16, ?_⟩
  have : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ (r / 4) ^ 2 := by nlinarith only [h16]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith only [hr]) two_ne_zero).mp this

/-- **The remainder integral on a horizontal line.**  Class: proved. -/
theorem remLine_bound {B : ℂ → ℂ} {rs M σ ψ a lam s₁ h : ℝ} (hrs : 0 < rs)
    (hB : DifferentiableOn ℂ B (ball (0 : ℂ) rs)) (hM : ∀ w ∈ ball (0 : ℂ) rs, ‖B w‖ ≤ M)
    (hah8 : ‖-(((a + ψ / lam : ℝ)) : ℂ)‖ ≤ rs ^ 2 / 8) (hσ2 : ‖-(σ : ℂ) ^ 2‖ ≤ rs ^ 2 / 8) (hσ : 0 ≤ σ)
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs20 : 20 * s₁ ^ 2 ≤ rs ^ 2) (hah : -(s₁ ^ 2 / 2) ≤ a + ψ / lam)
    (hh : 0 < h) (hhd : h ≤ s₁ / 2) :
    ‖∫ x in (-s₁)..s₁, remAmp σ ψ (((a + ψ / lam : ℝ)) : ℂ) (secRev B rs (((a + ψ / lam : ℝ)) : ℂ) (σ : ℂ))
        (secQodd B rs (((a + ψ / lam : ℝ)) : ℂ)) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x‖ ≤
      lam⁻¹ * ((remHK (rs ^ 2 / 16) (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs * h ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-(lam * (5 / 12 * h * s₁ ^ 2))) * (2 + 2 * (s₁ / 2 - h)) +
          Real.exp (-(lam * (h * ((a + ψ / lam) - h ^ 2 / 3)))) * Real.sqrt (π / (lam * h)))) := by
  set ahr : ℝ := a + ψ / lam with hahr
  set ϱ : ℝ := rs ^ 2 / 16 with hϱdef
  have hϱ : 0 < ϱ := by positivity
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
  set d : ℝ := s₁ / 2 with hd
  have hdh : h ≤ d := hhd
  have hrect : ∀ x y : ℝ, |x| ≤ s₁ → h ≤ y → y ≤ d → (((x : ℂ) + (y : ℂ) * Complex.I) ∈ remDom σ ϱ ∧
      ‖remH σ (secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ)) (secQodd B rs ((ahr : ℝ) : ℂ)) ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        remHK ϱ (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs * h ^ (-(1 : ℝ) / 2) ∧
      ‖deriv (remH σ (secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ)) (secQodd B rs ((ahr : ℝ) : ℂ))) ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        remHK ϱ (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs * h ^ (-(1 : ℝ) / 2)) := by
    intro x y hx hy1 hy2
    obtain ⟨hn2, hn1⟩ := rect_norm_le hs₁ hs20 hrs hx (hh.le.trans hy1) hy2
    have hσrs : σ ≤ rs / 2 := by
      have : σ ^ 2 ≤ (rs / 2) ^ 2 := by
        have e : ‖-(σ : ℂ) ^ 2‖ = σ ^ 2 := by
          rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ]
        nlinarith only [hσ2, e, sq_nonneg rs]
      exact (pow_le_pow_iff_left₀ hσ (by linarith only [hrs]) two_ne_zero).mp this
    refine remH_bounds hϱ hRd hQd (fun q hq => (hbd q hq).1) (fun q hq => (hbd q hq).2) hσ hh (s := (x : ℂ) + (y : ℂ) * Complex.I)
      (by simpa using hy1) (by rw [hϱdef]; exact hn2) (by linarith only [hn1, hσrs, hrs])
  have hRU : Icc (-s₁) s₁ ×ℂ Icc h d ⊆ remDom σ ϱ := by
    intro s hs
    have hs' : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := by simp
    rw [hs']
    exact (hrect s.re s.im (abs_le.mpr (by simpa using hs.1)) (by simpa using hs.2.1) (by simpa using hs.2.2)).1
  have hK : ∀ s ∈ Icc (-s₁) s₁ ×ℂ Icc h d, ‖remH σ (secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ)) (secQodd B rs ((ahr : ℝ) : ℂ)) s‖ ≤
      remHK ϱ (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs * h ^ (-(1 : ℝ) / 2) := by
    intro s hs
    have hs' : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := by simp
    rw [hs']
    exact (hrect s.re s.im (abs_le.mpr (by simpa using hs.1)) (by simpa using hs.2.1) (by simpa using hs.2.2)).2.1
  have hK' : ∀ s ∈ Icc (-s₁) s₁ ×ℂ Icc h d, ‖deriv (remH σ (secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ)) (secQodd B rs ((ahr : ℝ) : ℂ))) s‖ ≤
      remHK ϱ (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs * h ^ (-(1 : ℝ) / 2) := by
    intro s hs
    have hs' : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := by simp
    rw [hs']
    exact (hrect s.re s.im (abs_le.mpr (by simpa using hs.1)) (by simpa using hs.2.1) (by simpa using hs.2.2)).2.2
  have hμ : ∀ y ∈ Icc h d, 5 / 12 * h * s₁ ^ 2 ≤ y * (ahr + s₁ ^ 2 - y ^ 2 / 3) := by
    intro y hy
    have hy2 : y ^ 2 ≤ s₁ ^ 2 / 4 := by nlinarith only [hy.2, hh, hy.1, hs₁, (show d = s₁ / 2 from hd)]
    have hpos : 5 / 12 * s₁ ^ 2 ≤ ahr + s₁ ^ 2 - y ^ 2 / 3 := by nlinarith only [hah, hy2]
    have : h * (5 / 12 * s₁ ^ 2) ≤ y * (5 / 12 * s₁ ^ 2) := mul_le_mul_of_nonneg_right hy.1 (by positivity)
    nlinarith only [this, mul_le_mul_of_nonneg_left hpos (hh.le.trans hy.1)]
  have hmain := line_ibp_bound (lam := lam) (ah := ahr) (s₁ := s₁) (h := h) (d := d) (K := remHK ϱ (93 * M / rs ^ 4) (4 * M / rs ^ 3) rs * h ^ (-(1 : ℝ) / 2))
    (μ := 5 / 12 * h * s₁ ^ 2) hlam hs₁ hh hdh
    (isOpen_remDom σ ϱ) (differentiableOn_remH hRd hQd) hRU hK hK' hμ
  have hconv : ∀ x : ℝ, remAmp σ ψ (((a + ψ / lam : ℝ)) : ℂ) (secRev B rs (((a + ψ / lam : ℝ)) : ℂ) (σ : ℂ))
        (secQodd B rs (((a + ψ / lam : ℝ)) : ℂ)) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
      ((((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 + (ahr : ℂ)) *
        remH σ (secRev B rs ((ahr : ℝ) : ℂ) (σ : ℂ)) (secQodd B rs ((ahr : ℝ) : ℂ)) ((x : ℂ) + (d : ℂ) * Complex.I)) *
        cubE lam ahr ((x : ℂ) + (d : ℂ) * Complex.I) := fun x => remAmp_mul_linePhase hlam _ _ x
  refine le_of_eq_of_le (congrArg norm (intervalIntegral.integral_congr fun x _ => hconv x)) (hmain.trans_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.remLine_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remLine_bound

end

end FormalResearch.ModularBootstrap.FiveTerm
