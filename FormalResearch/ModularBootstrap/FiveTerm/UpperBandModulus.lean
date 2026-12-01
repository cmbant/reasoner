module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddle
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget

/-!
# Moduli on the real edge: the regulariser quotient and the quadratic real part (`E4` band clause, ingredient)

* `norm_regQuot`: `‖ρ_δ‖ = ‖s + iσ‖^{1/2} s^{-1/2} · ‖m_δ(ζ_D(b))‖`, exactly, so the regulariser modulus of the amplitude is
  the arc multiplier `‖m_δ(e^{-iψ})‖` of `combAmp_mul_Rdel` times the elementary factor `(‖s + iσ‖/s)^{1/2} = 1 + O(σ²/s²)`.
* `re_mul_exp_ge`: for `u ≠ 0`, `‖u‖ (1 - (2‖u - 1‖ + |ϑ|)²/2) ≤ Re (u e^{iϑ}) ≤ ‖u‖`: the real part of a phase-perturbed
  amplitude equals its modulus up to the *square* of the total phase error (the mechanism behind the `δ²`, not `δ`, in the band
  clause once the regulariser modulus is matched against `‖m_δ(e^{-iψ})‖`).
-/

@[expose] public section

open Complex Set
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `‖m_δ(z)‖ = (‖1 - z‖ / ‖1 - (1-δ) z‖)^{1/2}`.  Class: proved. -/
lemma norm_mEps_eq {δ : ℝ} {z : ℂ} (h1 : 1 - z ≠ 0) (h2 : 1 - ((1 - δ : ℝ) : ℂ) * z ≠ 0) :
    ‖mEps δ z‖ = ‖1 - z‖ ^ (1 / 2 : ℝ) * ‖1 - ((1 - δ : ℝ) : ℂ) * z‖ ^ (-(1 / 2) : ℝ) := by
  unfold mEps
  rw [Complex.norm_exp]
  have hn1 : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1
  have hn2 : 0 < ‖1 - ((1 - δ : ℝ) : ℂ) * z‖ := norm_pos_iff.mpr h2
  rw [Real.rpow_def_of_pos hn1, Real.rpow_def_of_pos hn2, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.log_re, Complex.log_im]
  norm_num
  rw [Complex.norm_def] at *
  ring_nf


lemma norm_cpow_half (x : ℂ) : ‖x ^ (1 / 2 : ℂ)‖ = ‖x‖ ^ (1 / 2 : ℝ) := by
  have := Complex.norm_cpow_real x (1 / 2)
  simpa using this

lemma norm_cpow_neg_half (x : ℂ) : ‖x ^ (-(1 / 2) : ℂ)‖ = ‖x‖ ^ (-(1 / 2) : ℝ) := by
  have := Complex.norm_cpow_real x (-(1 / 2))
  simpa using this

/-- **The modulus of the regulariser quotient.**  Class: proved. -/
theorem norm_regQuot {δ σ s : ℝ} {b : ℂ} (h1 : 1 - zetaD b ≠ 0) (h2 : 1 - ((1 - δ : ℝ) : ℂ) * zetaD b ≠ 0) :
    ‖regQuot δ σ s b‖ = ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s * ‖mEps δ (zetaD b)‖ := by
  unfold regQuot
  rw [norm_mul, norm_div, Complex.norm_conj, norm_mul, norm_cpow_half, norm_cpow_neg_half, norm_cpow_half,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mEps_eq h1 h2]
  ring

/-- **Real part versus modulus.**  For `u ≠ 0`: `‖u‖ (1 - (2‖u - 1‖ + |ϑ|)²/2) ≤ Re (u e^{iϑ}) ≤ ‖u‖`.  Class: proved. -/
theorem re_mul_exp_I_bounds {u : ℂ} (hu : u ≠ 0) (ϑ : ℝ) :
    ‖u‖ * (1 - (2 * ‖u - 1‖ + |ϑ|) ^ 2 / 2) ≤ (u * Complex.exp (Complex.I * (ϑ : ℂ))).re ∧
      (u * Complex.exp (Complex.I * (ϑ : ℂ))).re ≤ ‖u‖ := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set w : ℂ := u * Complex.exp (Complex.I * (ϑ : ℂ)) with hw
  have hwn : ‖w‖ = ‖u‖ := by
    rw [hw, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨?_, (Complex.re_le_norm w).trans hwn.le⟩
  -- `w/‖w‖ = e^{iφ}`; `‖u‖ - Re w = ‖u‖ ‖w/‖u‖ - 1‖² / 2`
  set e : ℂ := w / (‖u‖ : ℂ) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, hwn, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']
  have hre : e.re = (u * Complex.exp (Complex.I * (ϑ : ℂ))).re / ‖u‖ := by
    rw [he, Complex.div_ofReal_re]
  have hkey : ‖e - 1‖ ^ 2 = 2 * (1 - e.re) := by
    have h1 : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := norm_sq_eq_re_im e
    have h2 : ‖e - 1‖ ^ 2 = (e.re - 1) ^ 2 + e.im ^ 2 := by
      rw [norm_sq_eq_re_im]; simp
    rw [hen] at h1
    nlinarith only [h1, h2]
  -- `‖e - 1‖ ≤ 2‖u - 1‖ + |ϑ|`
  have hbd : ‖e - 1‖ ≤ 2 * ‖u - 1‖ + |ϑ| := by
    have hu1 : ‖u / (‖u‖ : ℂ) - 1‖ ≤ 2 * ‖u - 1‖ := by
      have hsplit : u / (‖u‖ : ℂ) - 1 = (u / (‖u‖ : ℂ) - u) + (u - 1) := by ring
      have hnr : ‖u / (‖u‖ : ℂ) - u‖ = |1 - ‖u‖| := by
        have : u / (‖u‖ : ℂ) - u = u * (((1 / ‖u‖ - 1 : ℝ)) : ℂ) := by
          push_cast; field_simp
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : |1 / ‖u‖ - 1| = |1 - ‖u‖| / ‖u‖ := by
          rw [show 1 / ‖u‖ - 1 = (1 - ‖u‖) / ‖u‖ by field_simp, abs_div, abs_of_pos hn]
        rw [this]; field_simp
      have h4 : |1 - ‖u‖| ≤ ‖u - 1‖ := by
        rw [abs_sub_comm]
        have := abs_norm_sub_norm_le u 1
        simpa using this
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [hnr]; linarith
    have hex : ‖Complex.exp (Complex.I * (ϑ : ℂ)) - 1‖ ≤ |ϑ| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ϑ)
      simpa using this
    have hdecomp : e - 1 = (u / (‖u‖ : ℂ) - 1) * Complex.exp (Complex.I * (ϑ : ℂ)) +
        (Complex.exp (Complex.I * (ϑ : ℂ)) - 1) := by
      rw [he, hw]; ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [mul_comm Complex.I] at hex
    linarith
  have hsq : ‖e - 1‖ ^ 2 ≤ (2 * ‖u - 1‖ + |ϑ|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hre' : (u * Complex.exp (Complex.I * (ϑ : ℂ))).re = ‖u‖ * e.re := by
    rw [hre]; field_simp
  rw [hre']
  nlinarith only [hkey, hsq, hn]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.re_mul_exp_I_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms re_mul_exp_I_bounds

/-- **Modulus and real part of the amplitude at a real-edge point** (`E4` band clause, ingredient).  Under the hypotheses of
`upperCfu_edge_re_comparison` with `B0raw(s; a) > 0` and `‖W - 1‖ + 1/(2k) < 1`:
`‖B‖ = B0raw · (‖s + iσ‖^{1/2}/√s) · ‖m_δ(e^{-iψ})‖ · ‖1 + ε_H(k b)‖` (`y = y(v)`), and
`‖B‖ (1 - (2(‖W - 1‖ + 1/(2k)) + Θ)²/2) ≤ Re B ≤ ‖B‖`.  The real part equals the modulus up to the square of the
phase error, in contrast to the *linear* `‖W - 1‖ + 1/(2k)` of the comparison with `B0raw`.  Class: proved. -/
theorem upperCfu_edge_re_modulus {δ k ψ σ s v a Θ : ℝ} {F : ℂ → ℂ} {B W : ℂ}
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
    (hB0 : (B0raw (s : ℂ) (a : ℂ)).im = 0) (hB0pos : 0 < (B0raw (s : ℂ) (a : ℂ)).re)
    (hΘ : |s * ((virPsi 0 (a : ℂ)).re - ψ) - (F ((v : ℂ) + Complex.I / 2)).im| ≤ Θ)
    (hk1 : ‖W - 1‖ + 1 / (2 * k) < 1) :
    ‖B‖ = (B0raw (s : ℂ) (a : ℂ)).re * (‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s *
        ‖mEps δ (starRingEnd ℂ (wPt (lowerY (Upper.Saddle.edgeF v))))‖ *
        ‖1 + hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2))‖) ∧
      ‖B‖ * (1 - (2 * (‖W - 1‖ + 1 / (2 * k)) + Θ) ^ 2 / 2) ≤ B.re ∧ B.re ≤ ‖B‖ := by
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
  set ϑ : ℝ := s * ((virPsi 0 (a : ℂ)).re - ψ) - (F b).im with hϑ
  have hψ0c : virPsi 0 (a : ℂ) = (((virPsi 0 (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hψ0)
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
  set u : ℂ := regQuot δ σ s b * starRingEnd ℂ (1 + hankelEps ((k : ℂ) * b)) with hu
  have hB0c : B0raw (s : ℂ) (a : ℂ) = (((B0raw (s : ℂ) (a : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using hB0)
  have hBeq : B = ((B0raw (s : ℂ) (a : ℂ)).re : ℂ) * (u * Complex.exp (Complex.I * (ϑ : ℂ))) := by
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
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hu1
    linarith
  obtain ⟨hlo, hhi⟩ := re_mul_exp_I_bounds hu0 ϑ
  have hϑΘ : |ϑ| ≤ Θ := hΘ
  have hBn : ‖B‖ = (B0raw (s : ℂ) (a : ℂ)).re * ‖u‖ := by
    have hexpn : ‖Complex.exp (Complex.I * (ϑ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hBeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB0pos, norm_mul, hexpn, mul_one]
  have hBre : B.re = (B0raw (s : ℂ) (a : ℂ)).re * (u * Complex.exp (Complex.I * (ϑ : ℂ))).re := by
    rw [hBeq, Complex.re_ofReal_mul]
  -- the modulus of `u`
  have hsσ : (s : ℂ) + σ * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hwim : 0 < (wPt y).im := by rw [im_wPt]; have := hy.1; positivity
  have h1ζ : 1 - zetaD b ≠ 0 := by
    rw [hζ]; intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.one_im, Complex.zero_im] at this
    linarith
  have h2ζ : 1 - ((1 - δ : ℝ) : ℂ) * zetaD b ≠ 0 := by
    rw [hζ]; intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.zero_im, zero_mul, add_zero] at this
    have hδ' : 0 < 1 - δ := by linarith
    nlinarith only [this, mul_pos hδ' hwim]
  have hun : ‖u‖ = ‖(s : ℂ) + σ * Complex.I‖ ^ (1 / 2 : ℝ) / √s * ‖mEps δ (starRingEnd ℂ (wPt y))‖ *
      ‖1 + hankelEps ((k : ℂ) * b)‖ := by
    rw [hu, norm_mul, Complex.norm_conj, norm_regQuot h1ζ h2ζ, hζ]
  refine ⟨by rw [hBn, hun], ?_, ?_⟩
  · rw [hBn, hBre]
    have h2 : 2 * ‖u - 1‖ + |ϑ| ≤ 2 * (‖W - 1‖ + 1 / (2 * k)) + Θ := by linarith
    have hnn : 0 ≤ 2 * ‖u - 1‖ + |ϑ| := by positivity
    have h3 : (2 * ‖u - 1‖ + |ϑ|) ^ 2 ≤ (2 * (‖W - 1‖ + 1 / (2 * k)) + Θ) ^ 2 := pow_le_pow_left₀ hnn h2 2
    have h4 : ‖u‖ * (1 - (2 * (‖W - 1‖ + 1 / (2 * k)) + Θ) ^ 2 / 2) ≤ (u * Complex.exp (Complex.I * (ϑ : ℂ))).re := by
      have : ‖u‖ * (1 - (2 * (‖W - 1‖ + 1 / (2 * k)) + Θ) ^ 2 / 2) ≤ ‖u‖ * (1 - (2 * ‖u - 1‖ + |ϑ|) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      exact this.trans hlo
    calc (B0raw (s : ℂ) (a : ℂ)).re * ‖u‖ * (1 - (2 * (‖W - 1‖ + 1 / (2 * k)) + Θ) ^ 2 / 2)
        = (B0raw (s : ℂ) (a : ℂ)).re * (‖u‖ * (1 - (2 * (‖W - 1‖ + 1 / (2 * k)) + Θ) ^ 2 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hB0pos.le
  · rw [hBn, hBre]
    exact mul_le_mul_of_nonneg_left hhi hB0pos.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.norm_regQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_regQuot

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_edge_re_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_edge_re_modulus

end FormalResearch.ModularBootstrap.FiveTerm
