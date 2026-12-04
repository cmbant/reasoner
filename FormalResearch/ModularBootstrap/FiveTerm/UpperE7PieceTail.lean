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

/-- The constant `T₀` with `tailConst Cs λ Cε (2/5) ≤ λ T₀` for `λ ≤ 1`. -/
lemma tailConst_le {Cs Ce l : ℝ} (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    tailConst Cs l Ce (2 / 5) ≤ l * (5 * Cs + 25 / 4 * (Cs ^ 2 + Ce)) := by
  unfold tailConst
  have h2 : l ^ 2 ≤ l := by nlinarith
  have : 0 ≤ Cs ^ 2 := sq_nonneg _
  have e : (Cs * l) ^ 2 = Cs ^ 2 * l ^ 2 := by ring
  rw [e]
  have h3 : Cs ^ 2 * l ^ 2 ≤ Cs ^ 2 * l := mul_le_mul_of_nonneg_left h2 this
  have e2 : 2 * (Cs * l) / (2 / 5) = 5 * Cs * l := by ring
  rw [e2]
  have e3 : (Cs ^ 2 * l ^ 2 + Ce * l) / (2 / 5) ^ 2 = 25 / 4 * (Cs ^ 2 * l ^ 2 + Ce * l) := by ring
  rw [e3]
  nlinarith [mul_nonneg hCe hl0]

lemma inv_five_le {n : ℝ} (h : 1 ≤ n) : 1 / (n / 5) ≤ 5 := by
  have hn : 0 < n := by linarith
  rw [one_div_div, div_le_iff₀ hn]; linarith

lemma tail_F_bound {S A L inv : ℝ} (hlg : L ≤ 4 * S * (1 + inv)) (hinv : inv ≤ 5) (hS0 : 0 ≤ S) (hS : S ≤ A) :
    L ≤ 24 * A := by
  have h1 : 4 * S * (1 + inv) ≤ 4 * S * 6 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Real-variable arithmetic of the `x`-derivative bound. -/
lemma tail_D_bound {κ B l T0 S N nu c q g : ℝ} (hκ : 0 < κ) (hl : 0 < l) (hS0 : 0 ≤ S) (hB0 : 0 < B) (hT0 : 0 ≤ T0)
    (hS : S ≤ 3 * (l * T0) * N ^ (-(1 / 3 : ℝ))) (hN : 0 < N) (hNc : c / 2 * nu ≤ N) (hc : 0 < c) (hnu : 0 < nu)
    (hq : |q| ≤ B / l) (hg : |g| ≤ 4 * S / (N ^ (2 / 3 : ℝ) / 5)) :
    |κ * q * g| ≤ 120 * κ * B * T0 / nu / c := by
  have hp : 0 < N ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hm : N ^ (-(1 / 3 : ℝ)) * (N ^ (2 / 3 : ℝ))⁻¹ = N⁻¹ := by
    rw [← Real.rpow_neg hN.le, ← Real.rpow_add hN, show (-(1 / 3) + -(2 / 3) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hg' : |g| ≤ 20 * S * (N ^ (2 / 3 : ℝ))⁻¹ := by
    refine hg.trans (le_of_eq ?_)
    field_simp
    ring
  have h1 : |κ * q * g| ≤ κ * (B / l) * (20 * S * (N ^ (2 / 3 : ℝ))⁻¹) := by
    rw [abs_mul, abs_mul, abs_of_pos hκ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq hκ.le) hg' (abs_nonneg _) (by positivity)
  have hinv : 0 ≤ (N ^ (2 / 3 : ℝ))⁻¹ := by positivity
  have h2 : 20 * S * (N ^ (2 / 3 : ℝ))⁻¹ ≤ 20 * (3 * (l * T0) * N ^ (-(1 / 3 : ℝ))) * (N ^ (2 / 3 : ℝ))⁻¹ := by
    gcongr
  have h3 : κ * (B / l) * (20 * (3 * (l * T0) * N ^ (-(1 / 3 : ℝ))) * (N ^ (2 / 3 : ℝ))⁻¹) = 60 * κ * B * T0 * N⁻¹ := by
    rw [← hm]; field_simp; ring
  have h4 : N⁻¹ ≤ 2 / nu / c := by
    rw [inv_eq_one_div, div_le_div_iff₀ hN (by positivity)]
    have : c ≤ 2 / nu * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hnu]; nlinarith
    linarith
  have h5 : κ * (B / l) * (20 * S * (N ^ (2 / 3 : ℝ))⁻¹) ≤
      κ * (B / l) * (20 * (3 * (l * T0) * N ^ (-(1 / 3 : ℝ))) * (N ^ (2 / 3 : ℝ))⁻¹) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : 60 * κ * B * T0 * N⁻¹ ≤ 60 * κ * B * T0 * (2 / nu / c) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have : 60 * κ * B * T0 * (2 / nu / c) = 120 * κ * B * T0 / nu / c := by ring
  linarith

/-- **`PieceReg` for `F_tail`** on a window of radius `r` for which the window geometry holds (`WindowGeo P r B c1g`). -/
theorem pieceReg_tail_of_geo (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) (Ce Cs : ℝ) (hCs : 0 ≤ Cs)
    (r B c1g : ℝ) (hr0 : 0 < r) (hB : 0 < B) (hc1g : 1 ≤ c1g) (hgeo : WindowGeo P r B c1g) :
    ∀ ρ₂ : ℝ, ρ₂ ≤ r → PieceReg ρ₂ P Ce Cs (pieceFTail P) := by
  obtain ⟨Cep, hCepdef⟩ : ∃ Cep : ℝ, Cep = Cs := ⟨Cs, rfl⟩
  have hCep : 0 ≤ Cep := hCepdef ▸ hCs
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1) (by norm_num)
  have hν0 := P.toCutoffParams.ν0_pos
  have hk := kTip_pos
  set T0 : ℝ := 5 * Cs + 25 / 4 * (Cs ^ 2 + Cep) with hT0
  have hT00 : 0 ≤ T0 := by positivity
  set A0 : ℝ := kTip ^ (-(2 / 3) : ℝ) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ) with hA0
  have hA00 : 0 ≤ A0 := by positivity
  refine fun ρ₂ hρ₂ => ?_
  refine ⟨72 * T0 * A0 + 120 * kappaComb * B * T0 / P.toCutoffParams.ν0,
    max (max (max 1 c1g) c1l) (max (2 / P.toCutoffParams.ν0) (12 * T0 * A0 + 1)),
    by have := kappaComb_pos; positivity, (le_max_left (1 : ℝ) c1g).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro c d hc hH hdisp heps0 hd hd3 lo hlo1 hlo2
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc1, hcg⟩, hcl⟩, hcN, hcS⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlam0 := lam_pos7 hc0
  have hlam1 : lam c ≤ 1 := hlams c hcl
  have heps : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Cep * lam c := hCepdef ▸ heps0
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  set N := Nsplit P.toCutoffParams c with hNdef
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNpos : (0 : ℝ) < N := by linarith [hNge.1]
  set K := 2 * N - 1 with hK
  set xs := xsplit P.toCutoffParams c with hxs
  -- rate of `S`
  set tc := tailConst Cs (lam c) Cep (2 / 5) with htc
  have htc1 : tc ≤ lam c * T0 := tailConst_le hCs hCep hlam0.le hlam1
  have htc0 : 0 ≤ tc := by
    rw [htc]; unfold tailConst
    have := mul_nonneg hCs hlam0.le
    have h2 : 0 ≤ (Cs * lam c) ^ 2 + Cep * lam c := by
      have := mul_nonneg hCep hlam0.le; positivity
    positivity
  set S := tailBoundS (1 + K) Cs (lam c) Cep (2 / 5) with hSdef
  have h1K : (N : ℝ) ≤ ((1 + K : ℕ) : ℝ) := by
    have : N ≤ 1 + K := by omega
    exact_mod_cast this
  have hNm13 : ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hNpos h1K (by norm_num)
  have hS1 : S ≤ 3 * (lam c * T0) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [hSdef]; unfold tailBoundS
    have h0 : 0 ≤ ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc 3 * tc * ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 3 * (lam c * T0) * ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
          gcongr
      _ ≤ _ := by gcongr
  have hNm : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (c / 2 * P.toCutoffParams.ν0) ^ (-(1 / 3 : ℝ)) := by
    have : c / 2 * P.toCutoffParams.ν0 ≤ N := by linarith [hNge.2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) this (by norm_num)
  have hQ : lam c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ A0 / c := by
    have e : (c / 2 * P.toCutoffParams.ν0) ^ (-(1 / 3 : ℝ)) =
        c ^ (-(1 / 3 : ℝ)) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ) := by
      rw [show c / 2 * P.toCutoffParams.ν0 = c * (2 / P.toCutoffParams.ν0)⁻¹ by field_simp,
        Real.mul_rpow hc0.le (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      norm_num
    calc lam c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ lam c * (c ^ (-(1 / 3 : ℝ)) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ)) := by
          rw [← e]; exact mul_le_mul_of_nonneg_left hNm hlam0.le
      _ = (lam c * c ^ (-(1 / 3 : ℝ))) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ) := by ring
      _ = A0 / c := by
          rw [UpperE6.lam_mul_cm13 hc0, hA0]; ring
  have hSle : S ≤ 3 * T0 * (A0 / c) := by
    have : S ≤ 3 * T0 * (lam c * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by nlinarith [hS1]
    exact this.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
  have hS14 : S ≤ 1 / 4 := by
    refine hSle.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hc0]
    nlinarith
  have hS14' : tailBoundS (1 + (2 * Nsplit P.toCutoffParams c - 1)) Cs (lam c) Cep (2 / 5) ≤ 1 / 4 := hS14
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold tailBoundS
    exact mul_nonneg (mul_nonneg (by norm_num) htc0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- pointwise data on the window
  have hcl_mem : ∀ x ∈ Icc lo xs, 0 < wTail P c K (-(kappaComb * sigmaHat P.toCutoffParams c x)) ∧
      HasDerivAt (wTail P c K) (deriv (wTail P c K) (-(kappaComb * sigmaHat P.toCutoffParams c x)))
        (-(kappaComb * sigmaHat P.toCutoffParams c x)) ∧
      ContinuousAt (deriv (wTail P c K)) (-(kappaComb * sigmaHat P.toCutoffParams c x)) ∧
      |Real.log (wTail P c K (-(kappaComb * sigmaHat P.toCutoffParams c x)))| ≤
        4 * S * (1 + 1 / ((N : ℝ) ^ (2 / 3 : ℝ) / 5)) ∧
      |deriv (wTail P c K) (-(kappaComb * sigmaHat P.toCutoffParams c x)) /
          wTail P c K (-(kappaComb * sigmaHat P.toCutoffParams c x))| ≤ 4 * S / ((N : ℝ) ^ (2 / 3 : ℝ) / 5) := by
    intro x hx
    exact tail_pointwise P hc0 hCs hCep hN2 hdisp heps (hge x hx) hS14'
  set u : ℝ → ℝ := fun x => -(kappaComb * sigmaHat P.toCutoffParams c x) with hu
  set D : ℝ → ℝ := fun x => kappaComb * deriv (sigmaHat P.toCutoffParams c) x *
    (deriv (wTail P c K) (u x) / wTail P c K (u x)) with hDdef
  have hfin := bad7_window_finite P c lo (by omega) hmono hge
  have hD : ∀ x ∈ Icc lo xs, HasDerivAt (pieceFTail P c d) (D x) x := by
    intro x hx
    obtain ⟨hwp, hdw, -, -, -⟩ := hcl_mem x hx
    have hσ := (hder x hx).1
    have hu' : HasDerivAt u (-(kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) x := (hσ.const_mul kappaComb).neg
    have hcomp := HasDerivAt.comp x hdw hu'
    have hlog := (hcomp.log hwp.ne').neg
    refine hlog.congr_deriv ?_
    simp only [hDdef, Function.comp_apply]
    ring
  refine ⟨pieceFTail P c d, D, {x | x ∈ Icc lo xs ∧ Bad7 P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hD x hx).hasDerivWithinAt, ?_, fun x _ _ => rfl, ?_⟩
  · intro x hx
    obtain ⟨hwp, hdw, hdc, -, -⟩ := hcl_mem x hx
    have huc : ContinuousAt u x := ((hder x hx).1.continuousAt.const_mul kappaComb).neg
    have h1 : ContinuousAt (fun y => deriv (wTail P c K) (u y)) x := ContinuousAt.comp (f := u) hdc huc
    have h2 : ContinuousAt (fun y => wTail P c K (u y)) x := ContinuousAt.comp (f := u) hdw.continuousAt huc
    have h3 : ContinuousAt (fun y => deriv (wTail P c K) (u y) / wTail P c K (u y)) x := h1.div h2 hwp.ne'
    exact ((continuousWithinAt_const.mul (hcont x hx)).mul h3.continuousWithinAt)
  · intro x hx _
    have hxI : x ∈ Icc lo xs := Ioo_subset_Icc_self hx
    have hdv := (hD x hxI).deriv
    rw [hdv]
    obtain ⟨hwp, -, -, hlg, hdl⟩ := hcl_mem x hxI
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hinv : 1 / ((N : ℝ) ^ (2 / 3 : ℝ) / 5) ≤ 5 := inv_five_le hN1
    -- bound on `F`
    have hF : |pieceFTail P c d x| ≤ 72 * T0 * A0 / c := by
      have e : pieceFTail P c d x = -Real.log (wTail P c K (u x)) := rfl
      rw [e, abs_neg]
      have h24 := tail_F_bound hlg hinv hS0 hSle
      calc _ ≤ 24 * (3 * T0 * (A0 / c)) := h24
        _ = 72 * T0 * A0 / c := by ring
    -- bound on `D`
    have hDb : |D x| ≤ 120 * kappaComb * B * T0 / P.toCutoffParams.ν0 / c := by
      have hq := (hder x hxI).2
      have e : D x = kappaComb * deriv (sigmaHat P.toCutoffParams c) x *
          (deriv (wTail P c K) (u x) / wTail P c K (u x)) := rfl
      rw [e]
      have hNc : c / 2 * P.toCutoffParams.ν0 ≤ (N : ℝ) := by linarith [hNge.2]
      exact tail_D_bound (S := S) (N := (N : ℝ)) (T0 := T0) (B := B) (l := lam c) (nu := P.toCutoffParams.ν0) (c := c)
        kappaComb_pos hlam0 hS0 hB hT00 hS1 hNpos hNc hc0 hν0 hq hdl
    have : (72 * T0 * A0 + 120 * kappaComb * B * T0 / P.toCutoffParams.ν0) / c =
        72 * T0 * A0 / c + 120 * kappaComb * B * T0 / P.toCutoffParams.ν0 / c := by ring
    rw [this]
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyTail_real_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyTail_real_c1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_pointwise

/-- **`PieceReg` for `F_tail`, uniform**: an absolute radius `r` and range `ν₀ ≤ ν_s`, for all `Ce` and `Cs ≥ 0` (the site data
enters through the hypotheses of `PieceReg`). -/
theorem pieceReg_tail : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceReg ρ₂ P Ce Cs (pieceFTail P) := by
  obtain ⟨r, hr0, -, hU⟩ := window_geo_unif
  refine ⟨r, hr0, kTip / 10, by have := kTip_pos; positivity, fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hP
  exact pieceReg_tail_of_geo P hP Ce Cs hCs r B c1g hr0 hB hc1g hgeo ρ₂ hρ₂

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_tail_of_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_tail_of_geo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_tail

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Pointwise tail data.**  At `u₀ ≥ a_N` (`N = N_split ≥ 2`, `K = 2N - 1`), with `r = N^{2/3}/5`, `c₀ = 2/5` and the site data of
`site_data3`: `w = wTail` is positive, differentiable with derivative continuous at `u₀`, `|log w| ≤ 4S(1 + 1/r)` and `|w'/w| ≤ 4 S / r`. -/
theorem tail_pointwiseOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) {Cs Ce : ℝ} (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hN2 : 2 ≤ Nsplit P.toCutoffParams c)
    (hdisp : ∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3 : ℝ)))
    (heps : ∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Ce * lam c) {u₀ : ℝ}
    (hu₀ : airyZero (Nsplit P.toCutoffParams c) ≤ u₀)
    (hS : tailBoundS (1 + (2 * Nsplit P.toCutoffParams c - 1)) Cs (lam c) Ce (2 / 5) ≤ 1 / 4) :
    0 < wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1) u₀ ∧
    HasDerivAt (wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1))
      (deriv (wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1)) u₀) u₀ ∧
    ContinuousAt (deriv (wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1))) u₀ ∧
    |Real.log (wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1) u₀)| ≤
      4 * tailBoundS (1 + (2 * Nsplit P.toCutoffParams c - 1)) Cs (lam c) Ce (2 / 5) *
        (1 + 1 / ((Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) / 5)) ∧
    |deriv (wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1)) u₀ / wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1) u₀| ≤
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
  have hH : AiryProdTailHypothesis (1 + K) (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (UpperE8.epsUOf D P c) :=
    tailHyp_mono (UpperE8.wtip_tail_hypOf D P c) (show 1 ≤ 1 + K by omega)
  obtain ⟨hv, hd, hl⟩ := wTail_log_boundOf D P c K hCs (lam_pos7 hc).le hCe (by norm_num : (0 : ℝ) < 2 / 5) hdisp heps u₀ hr0 hlow hS
  obtain ⟨hder, hcont⟩ := airyTail_real_c1 hH u₀ hr0 hz
  have hS0 : 0 ≤ S := by
    have := abs_nonneg (wTailOf D P c K u₀ - 1)
    linarith
  have hw : 1 / 2 ≤ wTailOf D P c K u₀ := by
    have := (abs_le.mp hv).1
    linarith
  have hwpos : 0 < wTailOf D P c K u₀ := by linarith
  refine ⟨hwpos, hder, hcont, ?_, ?_⟩
  · have : 0 ≤ |deriv (fun u : ℝ => Real.log (wTailOf D P c K u)) u₀| := abs_nonneg _
    have h2 : |Real.log (wTailOf D P c K u₀)| ≤ 4 * S * (1 + 1 / r) := by linarith
    exact h2
  · rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos]
    have h3 : |deriv (wTailOf D P c K) u₀| ≤ 2 * S / r := hd
    have h4 : 4 * S / r * wTailOf D P c K u₀ ≥ 4 * S / r * (1 / 2) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    have h5 : 4 * S / r * (1 / 2) = 2 * S / r := by ring
    linarith


/-- **`PieceReg` for `F_tail`** on a window of radius `r` for which the window geometry holds (`WindowGeo P r B c1g`). -/
theorem pieceReg_tail_of_geoOf (D : UpperDatum) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) (Ce Cs : ℝ) (hCs : 0 ≤ Cs)
    (r B c1g : ℝ) (hr0 : 0 < r) (hB : 0 < B) (hc1g : 1 ≤ c1g) (hgeo : WindowGeoOf D.toOuterTipDatum P r B c1g) :
    ∀ ρ₂ : ℝ, ρ₂ ≤ r → PieceRegOf D ρ₂ P Ce Cs (pieceFTailOf D P) := by
  obtain ⟨Cep, hCepdef⟩ : ∃ Cep : ℝ, Cep = Cs := ⟨Cs, rfl⟩
  have hCep : 0 ≤ Cep := hCepdef ▸ hCs
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1) (by norm_num)
  have hν0 := P.toCutoffParams.ν0_pos
  have hk := kTip_pos
  set T0 : ℝ := 5 * Cs + 25 / 4 * (Cs ^ 2 + Cep) with hT0
  have hT00 : 0 ≤ T0 := by positivity
  set A0 : ℝ := kTip ^ (-(2 / 3) : ℝ) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ) with hA0
  have hA00 : 0 ≤ A0 := by positivity
  refine fun ρ₂ hρ₂ => ?_
  refine ⟨72 * T0 * A0 + 120 * kappaComb * B * T0 / P.toCutoffParams.ν0,
    max (max (max 1 c1g) c1l) (max (2 / P.toCutoffParams.ν0) (12 * T0 * A0 + 1)),
    by have := kappaComb_pos; positivity, (le_max_left (1 : ℝ) c1g).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro c d hc hH hdisp heps0 hd hd3 lo hlo1 hlo2
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc1, hcg⟩, hcl⟩, hcN, hcS⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlam0 := lam_pos7 hc0
  have hlam1 : lam c ≤ 1 := hlams c hcl
  have heps : ∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Cep * lam c := hCepdef ▸ heps0
  obtain ⟨hN2, hgeo'⟩ := hgeo c hcg
  obtain ⟨hmono, hder, hcont, hge⟩ := hgeo' lo (by linarith) hlo2
  set N := Nsplit P.toCutoffParams c with hNdef
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNpos : (0 : ℝ) < N := by linarith [hNge.1]
  set K := 2 * N - 1 with hK
  set xs := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hxs
  -- rate of `S`
  set tc := tailConst Cs (lam c) Cep (2 / 5) with htc
  have htc1 : tc ≤ lam c * T0 := tailConst_le hCs hCep hlam0.le hlam1
  have htc0 : 0 ≤ tc := by
    rw [htc]; unfold tailConst
    have := mul_nonneg hCs hlam0.le
    have h2 : 0 ≤ (Cs * lam c) ^ 2 + Cep * lam c := by
      have := mul_nonneg hCep hlam0.le; positivity
    positivity
  set S := tailBoundS (1 + K) Cs (lam c) Cep (2 / 5) with hSdef
  have h1K : (N : ℝ) ≤ ((1 + K : ℕ) : ℝ) := by
    have : N ≤ 1 + K := by omega
    exact_mod_cast this
  have hNm13 : ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hNpos h1K (by norm_num)
  have hS1 : S ≤ 3 * (lam c * T0) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [hSdef]; unfold tailBoundS
    have h0 : 0 ≤ ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc 3 * tc * ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 3 * (lam c * T0) * ((1 + K : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
          gcongr
      _ ≤ _ := by gcongr
  have hNm : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (c / 2 * P.toCutoffParams.ν0) ^ (-(1 / 3 : ℝ)) := by
    have : c / 2 * P.toCutoffParams.ν0 ≤ N := by linarith [hNge.2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) this (by norm_num)
  have hQ : lam c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ A0 / c := by
    have e : (c / 2 * P.toCutoffParams.ν0) ^ (-(1 / 3 : ℝ)) =
        c ^ (-(1 / 3 : ℝ)) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ) := by
      rw [show c / 2 * P.toCutoffParams.ν0 = c * (2 / P.toCutoffParams.ν0)⁻¹ by field_simp,
        Real.mul_rpow hc0.le (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      norm_num
    calc lam c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ lam c * (c ^ (-(1 / 3 : ℝ)) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ)) := by
          rw [← e]; exact mul_le_mul_of_nonneg_left hNm hlam0.le
      _ = (lam c * c ^ (-(1 / 3 : ℝ))) * (2 / P.toCutoffParams.ν0) ^ (1 / 3 : ℝ) := by ring
      _ = A0 / c := by
          rw [UpperE6.lam_mul_cm13 hc0, hA0]; ring
  have hSle : S ≤ 3 * T0 * (A0 / c) := by
    have : S ≤ 3 * T0 * (lam c * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by nlinarith [hS1]
    exact this.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
  have hS14 : S ≤ 1 / 4 := by
    refine hSle.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hc0]
    nlinarith
  have hS14' : tailBoundS (1 + (2 * Nsplit P.toCutoffParams c - 1)) Cs (lam c) Cep (2 / 5) ≤ 1 / 4 := hS14
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold tailBoundS
    exact mul_nonneg (mul_nonneg (by norm_num) htc0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- pointwise data on the window
  have hcl_mem : ∀ x ∈ Icc lo xs, 0 < wTailOf D P c K (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) ∧
      HasDerivAt (wTailOf D P c K) (deriv (wTailOf D P c K) (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)))
        (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) ∧
      ContinuousAt (deriv (wTailOf D P c K)) (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) ∧
      |Real.log (wTailOf D P c K (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)))| ≤
        4 * S * (1 + 1 / ((N : ℝ) ^ (2 / 3 : ℝ) / 5)) ∧
      |deriv (wTailOf D P c K) (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) /
          wTailOf D P c K (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))| ≤ 4 * S / ((N : ℝ) ^ (2 / 3 : ℝ) / 5) := by
    intro x hx
    exact tail_pointwiseOf D P hc0 hCs hCep hN2 hdisp heps (hge x hx) hS14'
  set u : ℝ → ℝ := fun x => -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) with hu
  set Dd : ℝ → ℝ := fun x => kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x *
    (deriv (wTailOf D P c K) (u x) / wTailOf D P c K (u x)) with hDdef
  have hfin := bad7_window_finiteOf D.toOuterTipDatum P c lo (by omega) hmono hge
  have hD : ∀ x ∈ Icc lo xs, HasDerivAt (pieceFTailOf D P c d) (Dd x) x := by
    intro x hx
    obtain ⟨hwp, hdw, -, -, -⟩ := hcl_mem x hx
    have hσ := (hder x hx).1
    have hu' : HasDerivAt u (-(kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)) x := (hσ.const_mul kappaComb).neg
    have hcomp := HasDerivAt.comp x hdw hu'
    have hlog := (hcomp.log hwp.ne').neg
    refine hlog.congr_deriv ?_
    simp only [hDdef, Function.comp_apply]
    ring
  refine ⟨pieceFTailOf D P c d, Dd, {x | x ∈ Icc lo xs ∧ Bad7Of D.toOuterTipDatum P c x}, hfin, fun x hx hb => ⟨hx, hb⟩,
    fun x hx => (hD x hx).hasDerivWithinAt, ?_, fun x _ _ => rfl, ?_⟩
  · intro x hx
    obtain ⟨hwp, hdw, hdc, -, -⟩ := hcl_mem x hx
    have huc : ContinuousAt u x := ((hder x hx).1.continuousAt.const_mul kappaComb).neg
    have h1 : ContinuousAt (fun y => deriv (wTailOf D P c K) (u y)) x := ContinuousAt.comp (f := u) hdc huc
    have h2 : ContinuousAt (fun y => wTailOf D P c K (u y)) x := ContinuousAt.comp (f := u) hdw.continuousAt huc
    have h3 : ContinuousAt (fun y => deriv (wTailOf D P c K) (u y) / wTailOf D P c K (u y)) x := h1.div h2 hwp.ne'
    exact ((continuousWithinAt_const.mul (hcont x hx)).mul h3.continuousWithinAt)
  · intro x hx _
    have hxI : x ∈ Icc lo xs := Ioo_subset_Icc_self hx
    have hdv := (hD x hxI).deriv
    rw [hdv]
    obtain ⟨hwp, -, -, hlg, hdl⟩ := hcl_mem x hxI
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hinv : 1 / ((N : ℝ) ^ (2 / 3 : ℝ) / 5) ≤ 5 := inv_five_le hN1
    -- bound on `F`
    have hF : |pieceFTailOf D P c d x| ≤ 72 * T0 * A0 / c := by
      have e : pieceFTailOf D P c d x = -Real.log (wTailOf D P c K (u x)) := rfl
      rw [e, abs_neg]
      have h24 := tail_F_bound hlg hinv hS0 hSle
      calc _ ≤ 24 * (3 * T0 * (A0 / c)) := h24
        _ = 72 * T0 * A0 / c := by ring
    -- bound on `D`
    have hDb : |Dd x| ≤ 120 * kappaComb * B * T0 / P.toCutoffParams.ν0 / c := by
      have hq := (hder x hxI).2
      have e : Dd x = kappaComb * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x *
          (deriv (wTailOf D P c K) (u x) / wTailOf D P c K (u x)) := rfl
      rw [e]
      have hNc : c / 2 * P.toCutoffParams.ν0 ≤ (N : ℝ) := by linarith [hNge.2]
      exact tail_D_bound (S := S) (N := (N : ℝ)) (T0 := T0) (B := B) (l := lam c) (nu := P.toCutoffParams.ν0) (c := c)
        kappaComb_pos hlam0 hS0 hB hT00 hS1 hNpos hNc hc0 hν0 hq hdl
    have : (72 * T0 * A0 + 120 * kappaComb * B * T0 / P.toCutoffParams.ν0) / c =
        72 * T0 * A0 / c + 120 * kappaComb * B * T0 / P.toCutoffParams.ν0 / c := by ring
    rw [this]
    linarith


/-- **`PieceReg` for `F_tail`, uniform**: an absolute radius `r` and range `ν₀ ≤ ν_s`, for all `Ce` and `Cs ≥ 0` (the site data
enters through the hypotheses of `PieceReg`). -/
theorem pieceReg_tailOf (D : UpperDatum) : ∃ r : ℝ, 0 < r ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ ρ₂ : ℝ, ρ₂ ≤ r → ∀ P : UpperParams, P.ν0 ≤ νs →
    ∀ Ce Cs : ℝ, 0 ≤ Cs → PieceRegOf D ρ₂ P Ce Cs (pieceFTailOf D P) := by
  obtain ⟨r, hr0, -, hU⟩ := window_geo_unifOf D.toOuterTipDatum
  refine ⟨r, hr0, kTip / 10, by have := kTip_pos; positivity, fun ρ₂ hρ₂ P hP Ce Cs hCs => ?_⟩
  obtain ⟨B, c1g, hB, hc1g, hgeo⟩ := hU P hP
  exact pieceReg_tail_of_geoOf D P hP Ce Cs hCs r B c1g hr0 hB hc1g hgeo ρ₂ hρ₂


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_pointwiseOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_pointwiseOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_tail_of_geoOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_tail_of_geoOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceReg_tailOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceReg_tailOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
