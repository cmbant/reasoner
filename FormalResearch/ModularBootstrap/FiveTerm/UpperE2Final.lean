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

lemma DeltaPhiOf_half_I (D : OuterStripDatum) (δ : ℝ) : D.DeltaPhi δ (Complex.I / 2) = 0 := by
  unfold OuterStripDatum.DeltaPhi
  simp [phiY_half_I]

lemma DeltaPhi_half_I (δ : ℝ) : DeltaPhi δ (Complex.I / 2) = 0 :=
  DeltaPhiOf_half_I virasoroOuterStripDatum δ

lemma re_Phi0_edge (v : ℝ) : (Phi0 ((v : ℂ) + Complex.I / 2)).re = 0 := by
  unfold Phi0
  refine re_setIntegral_eq_zero measurableSet_Ioi (fun y _ => ?_)
  rw [Complex.re_ofReal_mul, re_phiY_half, mul_zero]

lemma re_DeltaPhiOf_edge (D : OuterStripDatum) (δ : ℝ) (v : ℝ) :
    (D.DeltaPhi δ ((v : ℂ) + Complex.I / 2)).re = 0 := by
  unfold OuterStripDatum.DeltaPhi
  rw [show (1 / (π : ℂ)) = (((1 / π : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have : (∫ y in Ioi xiStar, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y ((v : ℂ) + Complex.I / 2)).re = 0 :=
    re_setIntegral_eq_zero measurableSet_Ioi (fun y _ => by
      rw [Complex.re_ofReal_mul, re_phiY_half, mul_zero])
  rw [this, mul_zero]

lemma re_DeltaPhi_edge (δ : ℝ) (v : ℝ) : (DeltaPhi δ ((v : ℂ) + Complex.I / 2)).re = 0 :=
  re_DeltaPhiOf_edge virasoroOuterStripDatum δ v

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

/-- The comb `B_D^{(D)}(b; d)` (`cts:upper-design`, `ctu:tip-window`) over any `D : UpperDatum`. -/
noncomputable def BDOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) (b : ℂ) : ℂ :=
  blaschkeT (chi1Of D.toOuterTipDatum P.toCutoffParams c d : ℂ) b *
    ∏' j : ℕ, Upper.Design.pairT (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
      (epsPrimeOf D P c (j + 2)) b

/-- **`E2` over `D : UpperDatum`** (`cts:upper-design`, Lemma C11 (2), first part; `cmb:K3`; `ctu:tip-window`):
the holomorphic logarithm `L` of `BDOf D` on `{|Im b - 1/2| < 1/8}`, normalised by `L(i/2) = iπ`, with
`Φ_{1,sh} = L - c Φ_0 - D.DeltaPhi` and `Φ̃_1 = Φ_{1,sh} - (iπ - (3/2) φ_{ξ_*})` obeying the `C²(N_0)` bounds,
`Φ̃_1(i/2) = 0`, and `Re Φ_{1,sh} = Re Φ̃_1 = 0` on `E_+`. -/
def E2Of (D : UpperDatum) : Prop := UniformEst fun _ C P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {b : ℂ | |b.im - 1 / 2| < 1 / 8} ∧
    (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BDOf D P c d b) ∧ L (Complex.I / 2) = π * Complex.I ∧
    let Φ1 : ℂ → ℂ := fun b => L b - (c : ℂ) * Phi0 b - D.toOuterStripDatum.DeltaPhi δ b
    let Φt : ℂ → ℂ := fun b => Φ1 b - (π * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)
    (∀ v : ℝ, (Φ1 ((v : ℂ) + Complex.I / 2)).re = 0) ∧
    (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
      ‖Φ1 b‖ ≤ C ∧ ‖deriv Φ1 b‖ ≤ C ∧ ‖deriv (deriv Φ1) b‖ ≤ C ∧
      ‖Φt b‖ ≤ C * lam c ∧ ‖deriv Φt b‖ ≤ C * lam c ∧ ‖deriv (deriv Φt) b‖ ≤ C * lam c) ∧
    Φt (Complex.I / 2) = 0 ∧ (∀ v : ℝ, (Φt ((v : ℂ) + Complex.I / 2)).re = 0)

/-- The four `E1Of D` clauses consumed by `E2Of D`. -/
private def E1CoreForE2Of (D : UpperDatum) : Prop := UniformEst fun _ C P c d =>
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  |chi1Of D.toOuterTipDatum P0 c d - chiShOf D.toOuterStripDatum P0 c 1| +
      ∑ k ∈ Finset.Icc 2 (2 * N), |chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) - chiShOf D.toOuterStripDatum P0 c (k : ℝ)| ≤
      C * lam c ∧
  xiStar < chi1Of D.toOuterTipDatum P0 c d ∧
  (∀ k : ℕ, 2 ≤ k → etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧
      epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ≤ C * lam c) ∧
  Summable (fun j : ℕ => Real.exp (-(π * chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ))))

private lemma delta_lt_of_sq (P0 : CutoffParams) {δ0 c : ℝ} (hδ0 : 0 < δ0)
    (hc : (2 * P0.Kδ / δ0 + 1) ^ 2 + 1 ≤ c) : delta P0 c < δ0 := by
  have hKd := P0.Kδ_pos
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (2 * P0.Kδ / δ0 + 1)]
  have hsq_pos : 0 < 2 * P0.Kδ / δ0 + 1 := by positivity
  have hlt_sq : (2 * P0.Kδ / δ0) ^ 2 < c := by nlinarith [sq_nonneg (2 * P0.Kδ / δ0)]
  have hlt_sqrt : 2 * P0.Kδ / δ0 < Real.sqrt c := by
    rw [Real.lt_sqrt (by positivity)]
    exact hlt_sq
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr (by linarith)
  have h1 := delta_le P0 hc1
  have h2 : 2 * P0.Kδ / Real.sqrt c < δ0 := by
    rw [div_lt_iff₀ hsqrt_pos]
    have := (div_lt_iff₀ hδ0).mp hlt_sqrt
    linarith
  linarith

private theorem e2_of_coreOf (D : UpperDatum) (h₁ : E1CoreForE2Of D) : E2Of D := by
  obtain ⟨r₁, hr₁, h₁⟩ := h₁
  obtain ⟨δ0, hδ0pos, _, _, _, _, hS4b⟩ := outerS4bOf D.toOuterStripDatum
  refine ⟨r₁, hr₁, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs hsr
  have hk := kTip_pos
  refine ⟨⟨min R₁.ν0max (kTip / 10), R₁.Kmin, R₁.CIlin, R₁.n0min⟩, lt_min hR₁ (by positivity),
    fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_right _ _)
  obtain ⟨Ce, hCe, h₁⟩ := h₁ P₀ hP₁
  obtain ⟨A1, A2, hA1, hA2, c1, hc1, hz⟩ := phit_zerothOf D P₀
  obtain ⟨Cs, hCs, hCsb⟩ := norm_phiZeta_le
  have hCe0 : 0 ≤ Ce := by linarith
  have hB0 : 0 ≤ A1 + A2 * Ce + π + 3 / 2 * Cs := by positivity
  refine ⟨4096 * (A1 + A2 * Ce + π + 3 / 2 * Cs) + 1, by linarith, fun P hP hPR Db hDb => ?_⟩
  subst hP
  have hPR₁ : R₁.ok P := ⟨hP₁, hPR.2.1, hPR.2.2⟩
  obtain ⟨c₁, h₁⟩ := h₁ P rfl hPR₁ Db hDb
  refine ⟨max (max (max c₁ c1) (1 / kTip)) (max ((16 * P.Kδ) ^ 2 + 1) ((2 * P.Kδ / δ0 + 1) ^ 2 + 1)),
    fun c hc d hd => ?_⟩
  have hc₁ : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcc1 : c1 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hck : 1 / kTip ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcδ0 : (2 * P.Kδ / δ0 + 1) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδlt := delta_lt_of_sq P.toCutoffParams hδ0pos hcδ0
  have hlam1 := lam_le_one hck
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  obtain ⟨hchi, hxi, hw', hsum⟩ := h₁ c hc₁ d hd
  have hbound := hz Ce hCe0 P rfl hν c hcc1 d hchi hxi hw' hsum
  -- the comb data
  set sq : ℕ → ℝ := fun j => chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ) with hsq
  set eq' : ℕ → ℝ := fun j => epsPrimeOf D P c (j + 2) with heq'
  have hs0 : ∀ j, 0 ≤ sq j := fun j => chiTildeOf_nonneg' _ _ c _
  have he : ∀ j, |eq' j| ≤ 1 / 8 := fun j => by
    obtain ⟨_, h2, h3, _⟩ := hw' (j + 2) (by omega)
    rw [abs_of_nonneg h2]; exact h3
  have hc10 : 0 ≤ chi1Of D.toOuterTipDatum P.toCutoffParams c d := xiStar_pos.le.trans hxi.le
  set L : ℂ → ℂ := combLog (chi1Of D.toOuterTipDatum P.toCutoffParams c d) sq eq' with hL
  have hLd : DifferentiableOn ℂ L {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
    differentiableOn_combLog hc10 hs0 he hsum
  have hLexp : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BDOf D P c d b := fun b hb =>
    exp_combLog hc10 hs0 he hsum (band_sub_combN hb)
  -- holomorphy of the pieces
  have hPhi0 : DifferentiableOn ℂ Phi0 {b : ℂ | |b.im - 1 / 2| < 1 / 8} := differentiableOn_Phi0_band
  have hDel : DifferentiableOn ℂ (D.toOuterStripDatum.DeltaPhi (delta P.toCutoffParams c))
      {b : ℂ | |b.im - 1 / 2| < 1 / 8} :=
    (hS4b (delta P.toCutoffParams c) hδ0 hδlt).1.mono (fun b hb =>
      show |b.im - 1 / 2| < 1 / 4 from lt_trans hb (by norm_num))
  have hphiY : DifferentiableOn ℂ (phiY xiStar) {b : ℂ | |b.im - 1 / 2| < 1 / 8} := fun b hb =>
    (hasDerivAt_phiY (band_sub_strip (lt_trans hb (by norm_num)))).differentiableAt.differentiableWithinAt
  set F1 : ℂ → ℂ := fun b => L b - (c : ℂ) * Phi0 b - D.toOuterStripDatum.DeltaPhi (delta P.toCutoffParams c) b
    with hF1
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
    rw [Complex.re_ofReal_mul, re_Phi0_edge, re_DeltaPhiOf_edge, hL0]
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
    simp only [hFt, hF1, hL, combLog_half_I, Phi0_half_I, DeltaPhiOf_half_I, phiY_half_I]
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

/-- **`E2Of D` from `E1Of D`** (`cts:upper-design`, Lemma C11 (2), first part; `ctu:tip-window`):
the logarithm `L = combLog` of `BDOf D` on the band `{|Im b - 1/2| < 1/8}`, normalised by `L(i/2) = iπ`,
with `Φ_{1,sh} = L - c Φ_0 - D.DeltaPhi` bounded in `C²(N_0)` and `Φ̃ = Φ_{1,sh} - (iπ - (3/2) φ_{ξ_*})`
of size `C λ` in `C²(N_0)`.  Class: proved. -/
theorem e2_of_e1Of (D : UpperDatum) (h₁ : E1Of D) : E2Of D := by
  refine e2_of_coreOf D ?_
  obtain ⟨r₁, hr₁, h₁⟩ := h₁
  refine ⟨r₁, hr₁, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs hsr
  refine ⟨R₁, hR₁, fun P₀ hP₀ => ?_⟩
  obtain ⟨Ce, hCe, h₁⟩ := h₁ P₀ hP₀
  refine ⟨Ce, hCe, fun P hP hPR Db hDb => ?_⟩
  obtain ⟨c₁, h₁⟩ := h₁ P hP hPR Db hDb
  refine ⟨c₁, fun c hc d hd => ?_⟩
  obtain ⟨_, _, _, _, _, hchi, hxi, _, hw, _, _, hsum⟩ := h₁ c hc d hd
  exact ⟨hchi, hxi, fun k hk => by obtain ⟨_, a, b, c', d'⟩ := hw k hk; exact ⟨a, b, c', d'⟩, hsum⟩

/-- Bridge: `E2Of virasoroUpperDatum` implies `E2` (with `P0.ν0 ≤ kTip / 10` enforced in the range). -/
theorem e2_of_virasoro (h : E2Of virasoroUpperDatum) : E2 := by
  obtain ⟨r0, hr0, hE⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs0 => ?_⟩
  obtain ⟨R, hRν, hRP⟩ := hE rs hrs hrs0
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P0 hν
  refine ⟨C, hC, fun P hPP hok Db hDb => ?_⟩
  subst hPP
  obtain ⟨c0, hc0⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩ Db hDb
  refine ⟨max (max c0 c1m) 1, fun c hc d hdd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hBD : ∀ b : ℂ, BDOf virasoroUpperDatum P c d b = BD P c d b := by
    intro b
    unfold BDOf BD
    rw [virasoroUpperDatum_toOuterTipDatum, chi1Of_virasoro]
    congr 1
    refine tprod_congr fun j => ?_
    have hk2 : 2 ≤ j + 2 := by omega
    have hk1 : (1 / 2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith
    have hchiT := chiTildeOf_virasoro P.toCutoffParams c ((j + 2 : ℕ) : ℝ)
      (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
    have hcoshm1 : coshm1Of virasoroUpperDatum P c (j + 2) = coshm1 P c (j + 2) := by
      by_cases h1 : j + 2 ≤ P.n0
      · exact coshm1Of_virasoro_low P c h1
      · by_cases h2 : j + 2 ≤ Nsplit P.toCutoffParams c
        · exact coshm1Of_virasoro_mid P c (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
            (hm c hc_cm (j + 2) hk2 h2).1.le
        · exact coshm1Of_virasoro_high P c h1 h2
    have heps : epsPrimeOf virasoroUpperDatum P c (j + 2) = epsPrime P c (j + 2) := by
      unfold epsPrimeOf epsPrime etaOf UpperDesign.eta; rw [hcoshm1]; rfl
    rw [hchiT, heps]
  obtain ⟨L, hLd, hLexp, hL0, hrest⟩ := hc0 c hc_c0 d hdd
  exact ⟨L, hLd, fun b hb => (hLexp b hb).trans (hBD b), hL0, hrest⟩

/-- **`E2` from `E1`**: the logarithm `L = combLog` of `B_D` on the band `{|Im b - 1/2| < 1/8}`, normalised by `L(i/2) = iπ`,
with `Φ_{1,sh} = L - cΦ_0 - ΔΦ_δ` bounded in `C²(N_0)`, `Φ̃ = Φ_{1,sh} - (iπ - (3/2) φ_{ξ_*})` of size `C λ` in `C²(N_0)`, `Φ̃(i/2) = 0`
and `Re Φ_{1,sh} = Re Φ̃ = 0` on the edge.  Class: proved. -/
theorem e2_of_e1 (h₁ : E1) : E2 := by
  refine e2_of_virasoro (e2_of_coreOf virasoroUpperDatum ?_)
  obtain ⟨r₁, hr₁, h₁⟩ := h₁
  have hkt := kTip_pos
  refine ⟨r₁, hr₁, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs hsr
  refine ⟨⟨min (kTip / 10) R₁.ν0max, R₁.Kmin, R₁.CIlin, R₁.n0min⟩, lt_min (by positivity) hR₁, fun P₀ hP₀ => ?_⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_left _ _)
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), hP₀.2⟩
  obtain ⟨Ce, hCe, h₁⟩ := h₁ P₀ hP₁
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P₀ hν
  refine ⟨Ce, hCe, fun P hP hPR Db hDb => ?_⟩
  subst hP
  obtain ⟨c₁, h₁⟩ := h₁ P rfl ⟨hP₁, hPR.2.1, hPR.2.2⟩ Db hDb
  refine ⟨max (max c₁ c1m) 1, fun c hc d hd => ?_⟩
  have hc₁ : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  obtain ⟨_, _, _, _, _, hchi, hxi, _, hw, _, _, hsum⟩ := h₁ c hc₁ d hd
  have hchi1 : chi1Of virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c d =
      chi1 P.toCutoffParams c d := chi1Of_virasoro P.toCutoffParams c d
  have hchiT : ∀ k : ℕ, 2 ≤ k →
      chiTildeOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c (k : ℝ) =
        chiTilde P.toCutoffParams c (k : ℝ) := fun k hk =>
    chiTildeOf_virasoro P.toCutoffParams c (k : ℝ)
      (chiSh_spec_half P.toCutoffParams hcpos (by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)).1.le
  have hcoshm1 : ∀ k : ℕ, 2 ≤ k → coshm1Of virasoroUpperDatum P c k = coshm1 P c k := by
    intro k hk2
    by_cases h1 : k ≤ P.n0
    · exact coshm1Of_virasoro_low P c h1
    · by_cases h2 : k ≤ Nsplit P.toCutoffParams c
      · have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          linarith
        exact coshm1Of_virasoro_mid P c (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
          (hm c hcm k hk2 h2).1.le
      · exact coshm1Of_virasoro_high P c h1 h2
  have heta : ∀ k : ℕ, 2 ≤ k → etaOf virasoroUpperDatum P c k = UpperDesign.eta P c k := fun k hk => by
    unfold etaOf UpperDesign.eta; rw [hcoshm1 k hk]
  have heps : ∀ k : ℕ, 2 ≤ k → epsPrimeOf virasoroUpperDatum P c k = epsPrime P c k := fun k hk => by
    unfold epsPrimeOf epsPrime; rw [heta k hk]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hchi1]
    have hsum_eq : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        |chiTildeOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c (k : ℝ) -
          chiShOf virasoroUpperDatum.toOuterStripDatum P.toCutoffParams c (k : ℝ)| =
      ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        |chiTilde P.toCutoffParams c (k : ℝ) - chiSh P.toCutoffParams c (k : ℝ)| :=
      Finset.sum_congr rfl fun k hk => by rw [hchiT k (Finset.mem_Icc.mp hk).1]; rfl
    rw [hsum_eq]; exact hchi
  · rwa [hchi1]
  · intro k hk
    rw [heta k hk, heps k hk]
    obtain ⟨_, a, b, c', d'⟩ := hw k hk
    exact ⟨a, b, c', d'⟩
  · have heq : (fun j : ℕ => Real.exp (-(π * chiTildeOf virasoroUpperDatum.toOuterTipDatum
        P.toCutoffParams c ((j + 2 : ℕ) : ℝ)))) =
      fun j : ℕ => Real.exp (-(π * chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ))) :=
      funext fun j => by rw [hchiT (j + 2) (by omega)]
    rwa [heq]

/-- **`E2Of D`** (unconditional over any `D : UpperDatum`, from `e1Of D`; `cts:upper-design`, `ctu:tip-window`):
the logarithm of the comb `BDOf D` on the band `{|Im b - 1/2| < 1/8}`. -/
theorem e2Of (D : UpperDatum) : E2Of D := e2_of_e1Of D (e1Of D)

/-- **`E2`** (unconditional, Virasoro instance of `e2Of`): the logarithm of the comb on the band. -/
theorem e2 : E2 := e2_of_virasoro (e2Of virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE2.e2_of_e1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e2_of_e1Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE2.e2Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e2Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE2.e2_of_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e2_of_e1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE2.e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
