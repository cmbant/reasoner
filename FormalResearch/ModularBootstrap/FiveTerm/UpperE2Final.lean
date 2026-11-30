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

/-- **`E2` from `E1`**: the logarithm `L = combLog` of `B_D` on the band `{|Im b - 1/2| < 1/8}`, normalised by `L(i/2) = iπ`,
with `Φ_{1,sh} = L - cΦ_0 - ΔΦ_δ` bounded in `C²(N_0)`, `Φ̃ = Φ_{1,sh} - (iπ - (3/2) φ_{ξ_*})` of size `C λ` in `C²(N_0)`, `Φ̃(i/2) = 0`
and `Re Φ_{1,sh} = Re Φ̃ = 0` on the edge.  `E1` enters only through the site-shift sum, the pair widths (`η_k < 1/4`,
`ε'_k ≤ min(1/8, C λ)`) and the summability of `e^{-π χ̃_k}`; the shell range is `E1`'s with `ν_0 ≤ min(ν0max, k_tip/10)`
(`ν_0 ≤ k_tip/10` makes `2 N_split ≤ k_tip c/4 - 1`).  Class: proved. -/
theorem e2_of_e1 (h₁ : E1) : E2 := by
  obtain ⟨r₁, hr₁, h₁⟩ := h₁
  refine ⟨r₁, hr₁, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs hsr
  have hk := kTip_pos
  refine ⟨⟨min R₁.ν0max (kTip / 10), R₁.Kmin, R₁.CIlin, R₁.n0min⟩, lt_min hR₁ (by positivity),
    fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_right _ _)
  obtain ⟨Ce, hCe, h₁⟩ := h₁ P₀ hP₁
  obtain ⟨A1, A2, hA1, hA2, c1, hc1, hz⟩ := phit_zeroth P₀
  obtain ⟨Cs, hCs, hCsb⟩ := norm_phiZeta_le
  have hCe0 : 0 ≤ Ce := by linarith
  have hB0 : 0 ≤ A1 + A2 * Ce + π + 3 / 2 * Cs := by positivity
  refine ⟨4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1, by linarith, fun P hP hPR D hD => ?_⟩
  subst hP
  have hPR₁ : R₁.ok P := ⟨hP₁, hPR.2.1, hPR.2.2⟩
  obtain ⟨c₁, h₁⟩ := h₁ P rfl hPR₁ D hD
  refine ⟨max (max (max c₁ c1) (1 / kTip)) ((16 * P.Kδ) ^ 2 + 1), fun c hc d hd => ?_⟩
  have hc₁ : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcc1 : c1 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hck : 1 / kTip ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_lt_quarter P.toCutoffParams hc4
  have hlam1 := lam_le_one hck
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  obtain ⟨_, _, _, _, _, hchi, hxi, _, hw, _, _, hsum⟩ := h₁ c hc₁ d hd
  have hw' : ∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧
      epsPrime P c k ≤ Ce * lam c := fun k hk2 => by
    obtain ⟨_, a, b, c', d'⟩ := hw k hk2
    exact ⟨a, b, c', d'⟩
  have hbound := hz Ce hCe0 P rfl hν c hcc1 d hchi hxi hw' hsum
  -- the comb data
  set sq : ℕ → ℝ := fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) with hsq
  set eq' : ℕ → ℝ := fun j => epsPrime P c (j + 2) with heq'
  have hs0 : ∀ j, 0 ≤ sq j := fun j => chiTilde_nonneg' _ c _
  have he : ∀ j, |eq' j| ≤ 1 / 8 := fun j => by
    obtain ⟨_, h2, h3, _⟩ := hw' (j + 2) (by omega)
    rw [abs_of_nonneg h2]; exact h3
  have hc10 : 0 ≤ chi1 P.toCutoffParams c d := xiStar_pos.le.trans hxi.le
  set L : ℂ → ℂ := combLog (chi1 P.toCutoffParams c d) sq eq' with hL
  have hLd : DifferentiableOn ℂ L {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
    differentiableOn_combLog hc10 hs0 he hsum
  have hLexp : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BD P c d b := fun b hb =>
    exp_combLog hc10 hs0 he hsum (band_sub_combN hb)
  -- holomorphy of the pieces
  have hPhi0 : DifferentiableOn ℂ Phi0 {b : ℂ | |b.im - 1 / 2| < 1 / 8} := differentiableOn_Phi0_band
  have hDel : DifferentiableOn ℂ (DeltaPhi (delta P.toCutoffParams c)) {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
    (differentiableOn_DeltaPhi_imStrip hδ0 hδ1).mono (fun b hb => band_sub_strip (lt_trans hb (by norm_num)))
  have hphiY : DifferentiableOn ℂ (phiY xiStar) {b : ℂ | |b.im - 1 / 2| < 1 / 8} := fun b hb =>
    (hasDerivAt_phiY (band_sub_strip (lt_trans hb (by norm_num)))).differentiableAt.differentiableWithinAt
  set F1 : ℂ → ℂ := fun b => L b - (c : ℂ) * Phi0 b - DeltaPhi (delta P.toCutoffParams c) b with hF1
  set Ft : ℂ → ℂ := fun b => F1 b - ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b) with hFt
  have hF1d : DifferentiableOn ℂ F1 {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
    (hLd.sub (hPhi0.const_mul (c : ℂ))).sub hDel
  have hFtd : DifferentiableOn ℂ Ft {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
    hF1d.sub ((differentiableOn_const _).sub (hphiY.const_mul (3 / 2 : ℂ)))
  -- sup bounds
  have hFtB : ∀ b : ℂ, |b.im - 1 / 2| ≤ 3 / 32 → ‖Ft b‖ ≤ (A1 + A2 * Ce) * lam c := fun b hb => hbound b hb
  have hphiB : ∀ b : ℂ, |b.im - 1 / 2| ≤ 3 / 32 → ‖phiY xiStar b‖ ≤ Cs := by
    intro b hb
    have hb' : |b.im - 1 / 2| < 1 / 8 := lt_of_le_of_lt hb (by norm_num)
    rw [phiY_eq_phiZeta xiStar_pos hb']
    have hbN : b ∈ combN := by change |b.im - 1 / 2| ≤ 1 / 4; linarith
    exact (hCsb hbN (mem_combZ_real xiStar_pos.le)).trans (by
      have := min_le_left (1 : ℝ) (Real.exp (-π * ((xiStar : ℂ).re - |b.re|)))
      nlinarith only [this, hCs])
  have hF1B : ∀ b : ℂ, |b.im - 1 / 2| ≤ 3 / 32 → ‖F1 b‖ ≤ A1 + A2 * Ce + π + 3 / 2 * Cs := by
    intro b hb
    have h1 := hFtB b hb
    have h2 := hphiB b hb
    have h3 : F1 b = Ft b + ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b) := by simp only [hFt]; ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖(π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b‖ ≤ π + 3 / 2 * Cs := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      rw [this]
      linarith only [h2]
    have h5 : (A1 + A2 * Ce) * lam c ≤ A1 + A2 * Ce := by
      have : 0 ≤ A1 + A2 * Ce := by positivity
      nlinarith only [hlam1, this]
    linarith only [h1, h4, h5]
  -- edge facts
  have hhalf : ∀ v : ℝ, ((v : ℂ) + Complex.I / 2).im = 1 / 2 := fun v => by simp
  have hF1re : ∀ v : ℝ, (F1 ((v : ℂ) + Complex.I / 2)).re = 0 := by
    intro v
    have hL0 : (L ((v : ℂ) + Complex.I / 2)).re = 0 := re_combLog_of_im_half hc10 hs0 he hsum (hhalf v)
    simp only [hF1, Complex.sub_re]
    rw [Complex.re_ofReal_mul, re_Phi0_edge, re_DeltaPhi_edge, hL0]
    simp
  have hFtre : ∀ v : ℝ, (Ft ((v : ℂ) + Complex.I / 2)).re = 0 := by
    intro v
    simp only [hFt, Complex.sub_re]
    rw [hF1re v]
    have : ((3 / 2 : ℂ) * phiY xiStar ((v : ℂ) + Complex.I / 2)).re = 0 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, re_phiY_half, mul_zero]
    rw [this]
    simp
  have hFt0 : Ft (Complex.I / 2) = 0 := by
    simp only [hFt, hF1, hL, combLog_half_I, Phi0_half_I, DeltaPhi_half_I, phiY_half_I]
    simp
  -- the `C²` bounds
  have hC1 : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F1 b‖ ≤ 4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1 ∧
      ‖deriv F1 b‖ ≤ 4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1 ∧
      ‖deriv (deriv F1) b‖ ≤ 4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1 := by
    intro b hb
    obtain ⟨h1, h2⟩ := cauchy_two hF1d hF1B hb
    refine ⟨?_, ?_, ?_⟩
    · have := hF1B b (by linarith); nlinarith only [this, hB0]
    · nlinarith only [h1, hB0]
    · nlinarith only [h2, hB0]
  have hCt : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
      ‖Ft b‖ ≤ (4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1) * lam c ∧
      ‖deriv Ft b‖ ≤ (4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1) * lam c ∧
      ‖deriv (deriv Ft) b‖ ≤ (4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1) * lam c := by
    intro b hb
    obtain ⟨h1, h2⟩ := cauchy_two hFtd hFtB hb
    have h0 := hFtB b (by linarith)
    have hA : 0 ≤ A1 + A2 * Ce := by positivity
    have hlB : 0 ≤ (A1 + A2 * Ce) * lam c := by positivity
    have hX : (A1 + A2 * Ce) * lam c * 4096 ≤ (4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1) * lam c := by
      have : 0 ≤ (π + 3 / 2 * Cs + 1 / 4096) * lam c := by positivity
      nlinarith only [this]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [h0, hX, hlB]
    · nlinarith only [h1, hX, hlB]
    · nlinarith only [h2, hX, hlB]
  refine ⟨L, hLd, hLexp, combLog_half_I _ _ _, ?_⟩
  intro Φ1 Φt
  exact ⟨hF1re, fun b hb => ⟨(hC1 b hb).1, (hC1 b hb).2.1, (hC1 b hb).2.2, (hCt b hb).1, (hCt b hb).2.1,
    (hCt b hb).2.2⟩, hFt0, hFtre⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE2.e2_of_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e2_of_e1

/-- **`E2`** (unconditional, from the proved `E1`): the logarithm of the comb on the band. -/
theorem e2 : E2 := e2_of_e1 e1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE2.e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
