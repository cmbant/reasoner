module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceGeo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceDefs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TailSpec

/-!
# FIVE-U package E7, part 80: `PieceReg` for `F_tail = -log wTail`

`wTail_log_bound` (`UpperE7TailSpec`) on the disc `closedBall (u₀, N^{2/3}/5)` with `c₀ = 2/5`, where `u₀ = -κ σ̂(x) ≥ a_N` on the window and `N = N_split`;
the rate `S ≤ C/c` and `(B/λ) S / r ≤ C/c`.  Class: proved, given the site data `|a_k - u_k| ≤ C_s λ k^{-2/3}`, `ε_{k,u}² ≤ C_ε λ` (`site_data3`).
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.ModularBootstrap.FiveTerm

/-- Analyticity of `u ↦ Re (airyProdTail f u)` at a real point whose complex disc avoids the zeros `a_k`, `k > f`: it is differentiable
there, with derivative continuous at `u₀`. -/
theorem airyTail_real_c1 {f : ℕ} {uSite epsU : ℕ → ℝ} (hH : AiryProdTailHypothesis f uSite epsU) (u₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hz : ∀ z ∈ ball (u₀ : ℂ) r, ∀ k : ℕ, f < k → z ≠ (airyZero k : ℂ)) :
    HasDerivAt (fun u : ℝ => (airyProdTail f uSite epsU (u : ℂ)).re)
      (deriv (fun u : ℝ => (airyProdTail f uSite epsU (u : ℂ)).re) u₀) u₀ ∧
    ContinuousAt (deriv (fun u : ℝ => (airyProdTail f uSite epsU (u : ℂ)).re)) u₀ := by
  set T := airyProdTail f uSite epsU with hT
  have hdiff : DifferentiableOn ℂ T (ball (u₀ : ℂ) r) :=
    (differentiableOn_airyProdTail f uSite epsU hH).mono fun z hzz k hk => hz z hzz k hk
  have han : AnalyticOnNhd ℂ T (ball (u₀ : ℂ) r) := hdiff.analyticOnNhd isOpen_ball
  have hmem : (u₀ : ℂ) ∈ ball (u₀ : ℂ) r := mem_ball_self hr
  have hd0 : HasDerivAt T (deriv T u₀) (u₀ : ℂ) :=
    ((hdiff.differentiableAt (isOpen_ball.mem_nhds hmem))).hasDerivAt
  have hreal : ∀ v : ℝ, (v : ℂ) ∈ ball (u₀ : ℂ) r → HasDerivAt (fun u : ℝ => (T (u : ℂ)).re) (deriv T (v : ℂ)).re v := by
    intro v hv
    exact ((hdiff.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt).real_of_complex
  refine ⟨?_, ?_⟩
  · have := hreal u₀ hmem
    rw [this.deriv]; exact this
  · have hev : (deriv (fun u : ℝ => (T (u : ℂ)).re)) =ᶠ[𝓝 u₀] fun v : ℝ => (deriv T (v : ℂ)).re := by
      have hb : ∀ᶠ v : ℝ in 𝓝 u₀, (v : ℂ) ∈ ball (u₀ : ℂ) r := by
        have : ContinuousAt (fun v : ℝ => (v : ℂ)) u₀ := Complex.continuous_ofReal.continuousAt
        exact this.eventually (isOpen_ball.mem_nhds hmem)
      filter_upwards [hb] with v hv using (hreal v hv).deriv
    refine ContinuousAt.congr ?_ hev.symm
    have hc : ContinuousAt (deriv T) (u₀ : ℂ) := (han.deriv (u₀ : ℂ) hmem).continuousAt
    exact Complex.continuous_re.continuousAt.comp (hc.comp Complex.continuous_ofReal.continuousAt)

lemma three_halves_le_two_rpow' : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
  by_contra h
  push Not at h
  have h0 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 < (3 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ h h0 (by norm_num)
  have h4 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h4] at h3
  norm_num at h3

/-- **Pointwise tail data.**  At `u₀ ≥ a_N` (`N = N_split ≥ 2`, `K = 2N - 1`), with `r = N^{2/3}/5`, `c₀ = 2/5` and the site data of
`site_data3`: `w = wTail` is positive, differentiable with derivative continuous at `u₀`, `|log w| ≤ 4S(1 + 1/r)` and `|w'/w| ≤ 4 S / r`. -/
theorem tail_pointwise (P : UpperParams) {c : ℝ} (hc : 0 < c) {Cs Ce : ℝ} (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hN2 : 2 ≤ Nsplit P.toCutoffParams c)
    (hdisp : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3 : ℝ)))
    (heps : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Ce * lam c) {u₀ : ℝ}
    (hu₀ : airyZero (Nsplit P.toCutoffParams c) ≤ u₀)
    (hS : tailBoundS (1 + (2 * Nsplit P.toCutoffParams c - 1)) Cs (lam c) Ce (2 / 5) ≤ 1 / 4) :
    0 < wTail P c (2 * Nsplit P.toCutoffParams c - 1) u₀ ∧
    HasDerivAt (wTail P c (2 * Nsplit P.toCutoffParams c - 1))
      (deriv (wTail P c (2 * Nsplit P.toCutoffParams c - 1)) u₀) u₀ ∧
    ContinuousAt (deriv (wTail P c (2 * Nsplit P.toCutoffParams c - 1))) u₀ ∧
    |Real.log (wTail P c (2 * Nsplit P.toCutoffParams c - 1) u₀)| ≤
      4 * tailBoundS (1 + (2 * Nsplit P.toCutoffParams c - 1)) Cs (lam c) Ce (2 / 5) *
        (1 + 1 / ((Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) / 5)) ∧
    |deriv (wTail P c (2 * Nsplit P.toCutoffParams c - 1)) u₀ / wTail P c (2 * Nsplit P.toCutoffParams c - 1) u₀| ≤
      4 * tailBoundS (1 + (2 * Nsplit P.toCutoffParams c - 1)) Cs (lam c) Ce (2 / 5) /
        ((Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) / 5) := by
  set N := Nsplit P.toCutoffParams c with hNdef
  set K := 2 * N - 1 with hK
  set S := tailBoundS (1 + K) Cs (lam c) Ce (2 / 5) with hSdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnp : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
  set r : ℝ := (N : ℝ) ^ (2 / 3 : ℝ) / 5 with hr
  have hr0 : 0 < r := by positivity
  -- `hlow`
  have hlow : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ k : ℕ, 1 + K < k → 2 / 5 * (k : ℝ) ^ (2 / 3 : ℝ) ≤ z.re - airyZero k := by
    intro z hz k hk
    have hzr : u₀ - r ≤ z.re := by
      have h1 : |z.re - u₀| ≤ r := by
        have := Complex.abs_re_le_norm (z - (u₀ : ℂ))
        simp only [Complex.sub_re, Complex.ofReal_re] at this
        exact this.trans (by simpa [dist_eq_norm] using mem_closedBall.mp hz)
      linarith [(abs_le.mp h1).1]
    have hk2N : (2 * N : ℝ) ≤ k := by
      have : 2 * N ≤ k := by omega
      exact_mod_cast this
    have hk2 : 2 ≤ k := by omega
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h32 := three_halves_le_two_rpow'
    have hpow : (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hk2N (by norm_num)
    rw [Real.mul_rpow (by norm_num) hNpos.le] at hpow
    have hn : 3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
    have hak := (airyZero_abs_bounds hk2).1
    have haN := (airyZero_abs_bounds (n := N) hN2).2
    nlinarith
  have hz : ∀ z ∈ ball (u₀ : ℂ) r, ∀ k : ℕ, 1 + K < k → z ≠ (airyZero k : ℂ) := by
    intro z hzz k hk h
    have hz' := hlow z (ball_subset_closedBall hzz) k hk
    have hre : z.re = airyZero k := by rw [h]; simp
    have : 0 < 2 / 5 * (k : ℝ) ^ (2 / 3 : ℝ) := by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    linarith
  have hH : AiryProdTailHypothesis (1 + K) (uSite P.toCutoffParams c) (epsU P c) :=
    tailHyp_mono (UpperE8.wtip_tail_hyp P c) (show 1 ≤ 1 + K by omega)
  obtain ⟨hv, hd, hl⟩ := wTail_log_bound P c K hCs (lam_pos7 hc).le hCe (by norm_num : (0 : ℝ) < 2 / 5) hdisp heps u₀ hr0 hlow hS
  obtain ⟨hder, hcont⟩ := airyTail_real_c1 hH u₀ hr0 hz
  have hS0 : 0 ≤ S := by
    have := abs_nonneg (wTail P c K u₀ - 1)
    linarith
  have hw : 1 / 2 ≤ wTail P c K u₀ := by
    have := (abs_le.mp hv).1
    linarith
  have hwpos : 0 < wTail P c K u₀ := by linarith
  refine ⟨hwpos, hder, hcont, ?_, ?_⟩
  · have : 0 ≤ |deriv (fun u : ℝ => Real.log (wTail P c K u)) u₀| := abs_nonneg _
    have h2 : |Real.log (wTail P c K u₀)| ≤ 4 * S * (1 + 1 / r) := by linarith
    exact h2
  · rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos]
    have h3 : |deriv (wTail P c K) u₀| ≤ 2 * S / r := hd
    have h4 : 4 * S / r * wTail P c K u₀ ≥ 4 * S / r * (1 / 2) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    have h5 : 4 * S / r * (1 / 2) = 2 * S / r := by ring
    linarith

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
