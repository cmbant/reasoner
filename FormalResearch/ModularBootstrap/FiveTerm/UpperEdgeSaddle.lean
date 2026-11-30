module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeRegQuot

/-!
# Real-part comparison of the upper amplitude with `B0raw` (C11 (2), `cts:regI-vdC`, the `B0ev` clause)

At a real-edge point (`s > 0`, `V(s; a) = v > 0`) where `B0raw(s; a)` is real (this is the band saddle
`s = s_* = √(-a)`, see `B0raw_real_of_saddle`), the Hermitian-symmetric amplitude `B` satisfies
`B = B0raw · u · e^{iϑ}` with `u = ρ_δ · conj(1 + ε_H)` and a real phase `ϑ`
(`amplitude_eq_B0raw_mul`), so that

`|Re B - B0raw| ≤ |B0raw| · ((‖W - 1‖ + 1/(2k)) (1 + |ϑ|) + ϑ²/2)`,

the phase entering only quadratically.  Here `‖W - 1‖ ≤ C δ` (`upperCfu_regularizer_quotient`) and `ϑ = O(λ)`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- The Hankel remainder on the edge: `‖ε_H(k (v + i/2))‖ ≤ 1/(2k)` and `‖1 + ε_H‖ ≤ 1`. -/
lemma norm_hankelEps_edge_le {k : ℝ} (hk : 0 < k) (v : ℝ) :
    ‖hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2))‖ ≤ 1 / (2 * k) ∧
      ‖1 + hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2))‖ ≤ 1 := by
  have him : 0 < ((k : ℂ) * ((v : ℂ) + Complex.I / 2)).im := by simp; linarith
  refine ⟨?_, norm_one_add_hankelEps_le him⟩
  refine (norm_hankelEps_le him).trans ?_
  have hn : k / 2 ≤ ‖(k : ℂ) * ((v : ℂ) + Complex.I / 2)‖ := by
    have := Complex.abs_im_le_norm ((k : ℂ) * ((v : ℂ) + Complex.I / 2))
    have him' : ((k : ℂ) * ((v : ℂ) + Complex.I / 2)).im = k / 2 := by simp; ring
    rw [him', abs_of_pos (by positivity)] at this
    exact this
  have hn0 : 0 < ‖(k : ℂ) * ((v : ℂ) + Complex.I / 2)‖ := lt_of_lt_of_le (half_pos hk) hn
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hn]

/-- `|Re(u e^{iϑ}) - 1| ≤ |u - 1| (1 + |ϑ|) + ϑ²/2`. -/
lemma abs_re_mul_exp_I_sub_one_le (u : ℂ) (ϑ : ℝ) :
    |(u * Complex.exp (Complex.I * (ϑ : ℂ))).re - 1| ≤ ‖u - 1‖ * (1 + |ϑ|) + ϑ ^ 2 / 2 := by
  have hexp : Complex.exp (Complex.I * (ϑ : ℂ)) = (Real.cos ϑ : ℂ) + (Real.sin ϑ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (u * Complex.exp (Complex.I * (ϑ : ℂ))).re = u.re * Real.cos ϑ - u.im * Real.sin ϑ := by
    rw [hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_im, Complex.add_im]
    ring
  rw [hre]
  have h1 : |u.re - 1| ≤ ‖u - 1‖ := by
    have := Complex.abs_re_le_norm (u - 1)
    rwa [Complex.sub_re, Complex.one_re] at this
  have h2 : |u.im| ≤ ‖u - 1‖ := by
    have := Complex.abs_im_le_norm (u - 1)
    rwa [Complex.sub_im, Complex.one_im, sub_zero] at this
  have hc0 : |Real.cos ϑ| ≤ 1 := Real.abs_cos_le_one ϑ
  have hs0 : |Real.sin ϑ| ≤ |ϑ| := Real.abs_sin_le_abs
  have hc1 : 1 - ϑ ^ 2 / 2 ≤ Real.cos ϑ := Real.one_sub_sq_div_two_le_cos
  have hc2 : Real.cos ϑ ≤ 1 := Real.cos_le_one ϑ
  have e : u.re * Real.cos ϑ - u.im * Real.sin ϑ - 1 =
      (u.re - 1) * Real.cos ϑ - (1 - Real.cos ϑ) - u.im * Real.sin ϑ := by ring
  rw [e]
  have t1 : |(u.re - 1) * Real.cos ϑ| ≤ ‖u - 1‖ := by
    rw [abs_mul]
    have := mul_le_mul h1 hc0 (abs_nonneg _) (norm_nonneg _)
    linarith
  have t2 : |1 - Real.cos ϑ| ≤ ϑ ^ 2 / 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have t3 : |u.im * Real.sin ϑ| ≤ ‖u - 1‖ * |ϑ| := by
    rw [abs_mul]; exact mul_le_mul h2 hs0 (abs_nonneg _) (norm_nonneg _)
  calc |(u.re - 1) * Real.cos ϑ - (1 - Real.cos ϑ) - u.im * Real.sin ϑ|
      ≤ |(u.re - 1) * Real.cos ϑ| + |1 - Real.cos ϑ| + |u.im * Real.sin ϑ| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ ‖u - 1‖ + ϑ ^ 2 / 2 + ‖u - 1‖ * |ϑ| := by linarith
    _ = ‖u - 1‖ * (1 + |ϑ|) + ϑ ^ 2 / 2 := by ring


/-- **Real-part comparison of the upper amplitude with `B0raw` at a real-edge point** (C11 (2), `cts:regI-vdC`,
the `B0ev` clause at the band saddle).  Hypotheses: `B` satisfies the defining relation of
`upperCfu_amplitude_factor` at the real point `s > 0` with `V(s; a) = v > 0`; `W` is the regulariser quotient of
`upperCfu_regularizer_quotient` (`‖W - 1‖ < 1/2`); the comb remainder `F` is purely imaginary on the edge
(`Re Φ̃ = 0` on `E_+`, `E2`); `ψ_0(a)` is real; `B0raw(s; a)` is real; and the total phase
`ϑ = s (ψ_0(a) - ψ) - Im F(b)` is bounded by `Θ`.  Conclusion:
`|Re B - B0raw| ≤ |B0raw| ((‖W - 1‖ + 1/(2k)) (1 + Θ) + Θ²/2)`.  Class: proved. -/
theorem upperCfu_edge_re_comparison {δ k ψ σ s v a Θ : ℝ} {F : ℂ → ℂ} {B W : ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hs : 0 < s) (hv : 0 < v) (hk : 0 < k) (hσ : 0 ≤ σ)
    (hV : virV (s : ℂ) (a : ℂ) = (v : ℂ))
    (hθ : virThetaOutC (v : ℂ) = (thetaOut (lowerY (Upper.Saddle.edgeF v)) : ℂ))
    (hrel : B * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
      starRingEnd ℂ (upperAmp δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
        deriv (fun t => virV t (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * ψ * s)))
    (hW : ((2 / (2 - δ) : ℝ) : ℂ) * yVirC (virV (s : ℂ) (a : ℂ)) * ((s : ℂ) + σ * Complex.I) =
      (s : ℂ) * (yVirC (virV (s : ℂ) (a : ℂ)) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I) * W)
    (hW1 : ‖W - 1‖ < 1 / 2)
    (hFre : (F ((v : ℂ) + Complex.I / 2)).re = 0) (hψ0 : (virPsi 0 (a : ℂ)).im = 0)
    (hB0 : (B0raw (s : ℂ) (a : ℂ)).im = 0)
    (hΘ : |s * ((virPsi 0 (a : ℂ)).re - ψ) - (F ((v : ℂ) + Complex.I / 2)).im| ≤ Θ) :
    |B.re - (B0raw (s : ℂ) (a : ℂ)).re| ≤
      ‖B0raw (s : ℂ) (a : ℂ)‖ * ((‖W - 1‖ + 1 / (2 * k)) * (1 + Θ) + Θ ^ 2 / 2) := by
  have hmain := amplitude_eq_B0raw_mul (F := F) (B := B) hδ0 hδ1 hs hv hV hθ hrel
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
  have hy := lowerY_edgeF_mem hv
  set y : ℝ := lowerY (Upper.Saddle.edgeF v) with hydef
  have hζ : zetaD b = starRingEnd ℂ (wPt y) := by
    have := zetaD_edge_eq_conj_wPt hy
    rw [(edge_chart_real hv).1] at this
    exact this
  have hy_c : yVirC (v : ℂ) = (y : ℂ) := yVirC_ofReal_nonneg hv.le
  have hW' : ((2 / (2 - δ) : ℝ) : ℂ) * (y : ℂ) * ((s : ℂ) + σ * Complex.I) =
      (s : ℂ) * ((y : ℂ) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I) * W := by
    rw [hV, hy_c] at hW; exact hW
  have hρ := regQuot_close hs hσ hy hδ0 (by linarith) hζ hW' hW1
  obtain ⟨hε, hε1⟩ := norm_hankelEps_edge_le hk v
  -- the phase
  have hψ0c : virPsi 0 (a : ℂ) = (((virPsi 0 (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hψ0)
  set ϑ : ℝ := s * ((virPsi 0 (a : ℂ)).re - ψ) - (F b).im with hϑ
  have hFc : F b = ((F b).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hFre]
  have hphase : starRingEnd ℂ (Complex.exp (F b)) * Complex.exp (Complex.I * s * (virPsi 0 (a : ℂ) - ψ)) =
      Complex.exp (Complex.I * (ϑ : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [hψ0c, hϑ]
    conv_lhs => rw [hFc]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  -- `B = B0 u e^{iϑ}`
  set u : ℂ := regQuot δ σ s b * starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) with hu
  have hBeq : B = (B0raw (s : ℂ) (a : ℂ)).re * (u * Complex.exp (Complex.I * (ϑ : ℂ))) := by
    have hB0c : B0raw (s : ℂ) (a : ℂ) = (((B0raw (s : ℂ) (a : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using hB0)
    rw [hmain, ← hphase, map_mul]
    conv_lhs => rw [hB0c]
    rw [hu]; ring
  have hu1 : ‖u - 1‖ ≤ ‖W - 1‖ + 1 / (2 * k) := by
    have e : u - 1 = (regQuot δ σ s b - 1) * starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) +
        (starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) - 1) := by rw [hu]; ring
    have hc : starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) - 1 = starRingEnd ℂ (hankelEps ((k : ℂ) * b)) := by
      simp only [map_add, map_one]; ring
    rw [e, hc]
    calc ‖(regQuot δ σ s b - 1) * starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) +
          starRingEnd ℂ (hankelEps ((k : ℂ) * b))‖
        ≤ ‖regQuot δ σ s b - 1‖ * ‖starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b))‖ +
          ‖starRingEnd ℂ (hankelEps ((k : ℂ) * b))‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ‖W - 1‖ * 1 + 1 / (2 * k) := by
          rw [Complex.norm_conj, Complex.norm_conj]
          gcongr
      _ = ‖W - 1‖ + 1 / (2 * k) := by ring
  have hRe := abs_re_mul_exp_I_sub_one_le u ϑ
  have hϑΘ : |ϑ| ≤ Θ := hΘ
  have hB0n : ‖B0raw (s : ℂ) (a : ℂ)‖ = |(B0raw (s : ℂ) (a : ℂ)).re| := by
    have hB0c : B0raw (s : ℂ) (a : ℂ) = (((B0raw (s : ℂ) (a : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using hB0)
    conv_lhs => rw [hB0c]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hBre : B.re = (B0raw (s : ℂ) (a : ℂ)).re * (u * Complex.exp (Complex.I * (ϑ : ℂ))).re := by
    rw [hBeq, Complex.re_ofReal_mul]
  rw [hBre, hB0n]
  have e2 : (B0raw (s : ℂ) (a : ℂ)).re * (u * Complex.exp (Complex.I * (ϑ : ℂ))).re -
      (B0raw (s : ℂ) (a : ℂ)).re =
      (B0raw (s : ℂ) (a : ℂ)).re * ((u * Complex.exp (Complex.I * (ϑ : ℂ))).re - 1) := by ring
  rw [e2, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine hRe.trans ?_
  have h0 : 0 ≤ 1 + |ϑ| := by positivity
  have h1 : ‖u - 1‖ * (1 + |ϑ|) ≤ (‖W - 1‖ + 1 / (2 * k)) * (1 + Θ) :=
    mul_le_mul hu1 (by linarith) h0 (by positivity)
  have h2 : ϑ ^ 2 ≤ Θ ^ 2 := by
    have := sq_abs ϑ
    nlinarith [abs_nonneg ϑ]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_edge_re_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_edge_re_comparison

end FormalResearch.ModularBootstrap.FiveTerm
