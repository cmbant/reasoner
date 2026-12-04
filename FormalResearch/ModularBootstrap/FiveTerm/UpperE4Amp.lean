module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3AmpBase
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Decay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Phase
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0ii
public import FormalResearch.ModularBootstrap.FiveTerm.UpperGamma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperGammaOdd
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreSmooth
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB1Global
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpExplicit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpLimit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpKLink
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiTilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Zero

/-!
# General-weight Region-I amplitude, `Γ`, `Γ₁`, `C_pre`, `B_1`, and `ψ̃` (`E4`; `cts:regI-vdC`, `ctu:upper-transfer`)

Parametrises the explicit Region-I CFU amplitude `ampB`, its `δ = 0, k = ∞, F = 0` limit `ampB0`, the
shifted even/odd parts `Γ = gammaFun`, `Γ₁ = gamma1Fun`, and the phase `ψ̃` over any `D : UpperDatum`:

* `ampBOf D δ k F ψ s a = (1 / virXPrime a)^{w - 1} · R_δ(s, a) · conj(smoothAmpOf D F k (conj V(s, a) + i/2)) · V_s(s, a) · e^{-i ψ(a) s}`;
* `ampB0Of D s a = ampB0OfFields D.prob.w D.ampFix D.toOuterTipDatum s a`;
* `ampBOf_smooth_le D`, `ampBOf_k_close D`, `ampB0Of_smooth D`, `ampBOf_close_ampB0Of D`: joint `C¹`
  smoothness, `O(1/k + 1/k')` `k`-link, and `O(δ + 1/k + M + ε_ψ)` Lemma-BC closeness for `k ≥ k₀(D)`;
* `ampB0Of_zero_zero_eq D`, `ampB0Of_zero_zero_pos D`: `ampB0Of D 0 0 = ampB0 0 0 > 0` (universal positive
  tip value from `D.Wslit(y) → 1`, `D.thetaOut(y) → 0` as `y → 0⁺`);
* `ampB0Of_oddPartI_saddle D`: `ampB0Of D (-s_*) a = ampB0Of D s_* a` and `oddPartI (ampB0Of D · a) (-a) = 0`
  at the real saddle `s_* = √(-a)` (`a < 0` small);
* `gammaFunOf_holo_of`, `gamma1FunOf_holo_of`, `upperCpre_smooth_of_D`, `upperB1_global_of_D`,
  `psiUpOf_eq_psiDeltaOf`, `psiTildeOf_of_E0Of`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.EvenPartParam FormalResearch.ConjSymmetry
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.UpperE3
open FormalResearch.ModularBootstrap.FiveTerm.UpperE0

/-! ### 1. Parametrised Region-I amplitude definitions -/

/-- `δ = 0, k = ∞, F = 0` smooth factor `D.ampFix(b) (-i b)^{w - 1} b^{1/2}` over `D : UpperDatum`. -/
noncomputable def smoothAmp0Of (D : UpperDatum) (b : ℂ) : ℂ :=
  smoothAmp0OfFields D.prob.w D.ampFix b

lemma smoothAmpOf_eq_smoothAmp0Of (D : UpperDatum) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) :
    smoothAmpOf D F k b =
      smoothAmp0Of D b * Complex.exp (F b) * (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * b)) := by
  unfold smoothAmpOf smoothAmp0Of smoothAmp0OfFields ampF4Ord
  ring

/-- General-weight explicit Region-I amplitude `B_δ^{(D)}(s, a)` with `(1 / x'(a))^{w - 1}` absorbed
so that all Laplace-Airy scalings remain weight-independent (`cts:regI-vdC`, `ctu:B0`). -/
noncomputable def ampBOf (D : UpperDatum) (δ k : ℝ) (F ψ : ℂ → ℂ) (s a : ℂ) : ℂ :=
  (1 / virXPrime a) ^ (D.prob.w - 1) * regR δ s a *
    starRingEnd ℂ (smoothAmpOf D F k (starRingEnd ℂ (virV s a) + Complex.I / 2)) *
    deriv (fun t => virV t a) s * Complex.exp (-(Complex.I * ψ a * s))

/-- Slice `s ↦ ampBOf D δ k F ψt s a` for real `a`. -/
noncomputable def ampBaOf (D : UpperDatum) (δ k : ℝ) (F ψt : ℂ → ℂ) (a : ℝ) : ℂ → ℂ :=
  fun s => ampBOf D δ k F ψt s (a : ℂ)

/-- General-weight limit amplitude `B_0^{(D)}(s, a)` (`δ = 0, k = ∞, F = 0, ψ = ψ_0^{(D)}`). -/
noncomputable def ampB0Of (D : UpperDatum) (s a : ℂ) : ℂ :=
  ampB0OfFields D.prob.w D.ampFix D.toOuterTipDatum s a

/-- Shifted even part `Γ^{(D)}(a) = B_e^{(D)}(-â; a)`, `â = a + ψt(a) / c`. -/
noncomputable def gammaFunOf (D : UpperDatum) (δ k c : ℝ) (F ψt : ℂ → ℂ) (a : ℂ) : ℂ :=
  evenPart (fun s => ampBOf D δ k F ψt s a) (-(a + ψt a / (c : ℂ)))

/-- Shifted odd part `Γ_1^{(D)}(a) = B_o^{(D)}(-â; a)`, `â = a + ψt(a) / c`. -/
noncomputable def gamma1FunOf (D : UpperDatum) (δ k c : ℝ) (F ψt : ℂ → ℂ) (a : ℂ) : ℂ :=
  oddPartI (fun s => ampBOf D δ k F ψt s a) (-(a + ψt a / (c : ℂ)))

/-- Explicit Region-I prefactor `C_pre^{(D)}(x) = 2 √(2/(3x)) Re Γ^{(D)}(a(x))`. -/
noncomputable def cpreExpOf (D : UpperDatum) (δ k c : ℝ) (F ψt : ℂ → ℂ) (x : ℝ) : ℝ :=
  cpreScale x * (gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re

/-- Explicit odd coefficient `B_1^{(D)}(a) = Re Γ_1^{(D)}(a)`. -/
noncomputable def b1ExpOf (D : UpperDatum) (δ k c : ℝ) (F ψt : ℂ → ℂ) (a : ℝ) : ℝ :=
  (gamma1FunOf D δ k c F ψt (a : ℂ)).re

/-- General-weight saddle-linear phase `ψ^up_δ^{(D)}(a) = -δφ_δ^{(D)}(x'(a)) / √(-a)`. -/
noncomputable def psiUpOf (D : OuterStripDatum) (δ a : ℝ) : ℝ :=
  -(D.dphi δ (virXPrime (a : ℂ)).re) / √(-a)

lemma hankelEpsOrd_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : hankelEpsOrd 0 z = hankelEps z := by
  unfold hankelEpsOrd hankelEps
  have hw : 0 < (-Complex.I * z).re := by simp [hz]
  rw [hankelRp_zero hw]

lemma ampBOf_virasoro_eq {δ k : ℝ} {F ψ : ℂ → ℂ} {s a : ℂ}
    (hk : 0 < k) (hV : ‖virV s a‖ < 1 / 2) :
    ampBOf virasoroUpperDatum δ k F ψ s a = ampB δ k F ψ s a := by
  unfold ampBOf ampB smoothAmpOf smoothAmp ampF4Ord
  have him : 0 < ((k : ℂ) * (starRingEnd ℂ (virV s a) + Complex.I / 2)).im := by
    rw [Complex.im_ofReal_mul]
    have h1 : |(virV s a).im| < 1 / 2 := (Complex.abs_im_le_norm _).trans_lt hV
    have h2 : (starRingEnd ℂ (virV s a) + Complex.I / 2).im = -(virV s a).im + 1 / 2 := by simp
    rw [h2]; nlinarith [abs_lt.mp h1]
  simp only [virasoroUpperDatum_prob, Crossing.virasoroProblem, Nat.sub_self, pow_zero, one_mul, mul_one,
    virasoroUpperDatum_ampFix, hankelEpsOrd_zero_of_im_pos him]

lemma psiUpOf_virasoro : psiUpOf virasoroOuterStripDatum = psiUp := rfl

lemma ampBOf_diffAt_s {D : UpperDatum} {δ k : ℝ} {F ψt : ℂ → ℂ} {s a : ℂ}
    (h : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampBOf D δ k F ψt p.1 p.2) (s, a)) :
    DifferentiableAt ℂ (fun t : ℂ => ampBOf D δ k F ψt t a) s := by
  have := ContDiffAt.comp (g := fun p : ℂ × ℂ => ampBOf D δ k F ψt p.1 p.2) (f := fun t : ℂ => (t, a)) s h
    (contDiff_id.prodMk contDiff_const).contDiffAt
  exact this.differentiableAt (by norm_num)

/-! ### 2. Basic local bounds for `D.ampFix`, `(1 / virXPrime a)^p`, `hankelEpsOrd`, and `psi0SaddleOf D` -/

lemma exists_ampFixOf_bound (D : UpperDatum) :
    ∃ M0 : ℝ, 0 < M0 ∧ ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖D.ampFix b‖ ≤ M0 := by
  have hsub : closedBall (Complex.I / 2) (1 / 32) ⊆ bandUpper (1 / 8) := fun b hb => by
    change |b.im - 1 / 2| < 1 / 8
    have h1 : ‖b - Complex.I / 2‖ ≤ 1 / 32 := by simpa [mem_closedBall, dist_eq_norm] using hb
    have h2 := Complex.abs_im_le_norm (b - Complex.I / 2)
    have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
    rw [h3] at h2; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (Complex.I / 2) (1 / 32)).exists_bound_of_continuousOn
    (D.hampFix_diff.continuousOn.mono hsub)
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun b hb => (hM b hb).trans (le_max_left _ _)⟩

lemma exists_inv_virXPrime_pow_bound (p : ℕ) :
    ∃ rX MX : ℝ, 0 < rX ∧ 0 < MX ∧ ∀ a : ℂ, ‖a‖ < rX →
      virXPrime a ≠ 0 ∧ ‖(1 / virXPrime a) ^ p‖ ≤ MX ∧
      ∀ s : ℂ, ContDiffAt ℂ 1 (fun q : ℂ × ℂ => (1 / virXPrime q.2) ^ p) (s, a) := by
  have h0 : virXPrime 0 ≠ 0 := by rw [virXPrime_zero]; exact Complex.ofReal_ne_zero.mpr xiStar_pos.ne'
  have hcd0 : ContDiffAt ℂ 1 virXPrime 0 := contDiffAt_virXPrime.of_le (by simp)
  have hpow0 : ContDiffAt ℂ 1 (fun a : ℂ => (1 / virXPrime a) ^ p) 0 :=
    (contDiffAt_const.div hcd0 h0).pow p
  have hev_ne : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), virXPrime a ≠ 0 := hcd0.continuousAt.eventually_ne h0
  have hev_cd : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), ContDiffAt ℂ 1 (fun z : ℂ => (1 / virXPrime z) ^ p) a :=
    hpow0.eventually (by simp)
  have hev_bd : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), ‖(1 / virXPrime a) ^ p‖ < ‖(1 / virXPrime 0) ^ p‖ + 1 :=
    hpow0.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨rX, hrX, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev_ne.and (hev_cd.and hev_bd))
  refine ⟨rX, ‖(1 / virXPrime 0) ^ p‖ + 1, hrX, by positivity, fun a ha => ?_⟩
  obtain ⟨hne, hcd, hbd⟩ := hball a (mem_ball_zero_iff.mpr ha)
  have hcomp : ∀ s : ℂ, ContDiffAt ℂ 1 (fun q : ℂ × ℂ => (1 / virXPrime q.2) ^ p) (s, a) := fun s =>
    ContDiffAt.comp (g := fun z : ℂ => (1 / virXPrime z) ^ p) (f := fun q : ℂ × ℂ => q.2) (s, a) hcd contDiffAt_snd
  exact ⟨hne, hbd.le, hcomp⟩

lemma norm_negI_mul_pow_le_one {b : ℂ} (hb : b ∈ ball (Complex.I / 2) (1 / 32)) (p : ℕ) :
    ‖(-Complex.I * b) ^ p‖ ≤ 1 := by
  have hb1 : ‖b‖ ≤ 1 := by
    have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
    have h2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    have := norm_add_le (b - Complex.I / 2) (Complex.I / 2)
    rw [sub_add_cancel] at this; linarith
  rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact pow_le_one₀ (norm_nonneg _) hb1

lemma exists_hankelEpsOrd_ball_bound (p : ℕ) :
    ∃ k₀ Cε : ℝ, 8 ≤ k₀ ∧ 0 < Cε ∧
      (∀ {k : ℝ}, k₀ ≤ k → ∀ b ∈ ball (Complex.I / 2) (1 / 32),
        ‖hankelEpsOrd p ((k : ℂ) * b)‖ ≤ Cε / k ∧ ‖1 + hankelEpsOrd p ((k : ℂ) * b)‖ ≤ 3 / 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_hankelEpsOrd_le p
  set Cε : ℝ := max (32 / 15 * C) 1 with hCεdef
  set k₀ : ℝ := max (2 * Cε + 1) 8 with hk₀def
  have hCεpos : 0 < Cε := lt_max_of_lt_right one_pos
  have hCε_ge : 32 / 15 * C ≤ Cε := le_max_left _ _
  refine ⟨k₀, Cε, le_max_right _ _, hCεpos, fun {k} hk b hb => ?_⟩
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have hkC : 2 * Cε + 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  have hbim : 15 / 32 ≤ b.im := im_pos_of_mem_ball' hb
  have hkim : 0 < ((k : ℂ) * b).im := by rw [Complex.im_ofReal_mul]; positivity
  have hnb : 15 / 32 ≤ ‖b‖ := hbim.trans (Complex.im_le_norm _)
  have hkn : ‖(k : ℂ) * b‖ = k * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  have hkn_ge : 15 / 32 * k ≤ ‖(k : ℂ) * b‖ := by rw [hkn]; nlinarith
  have hkn_half : 1 / 2 ≤ ‖(k : ℂ) * b‖ := by linarith
  have h1 : ‖hankelEpsOrd p ((k : ℂ) * b)‖ ≤ Cε / k := by
    refine (hbd ((k : ℂ) * b) hkim hkn_half).trans ?_
    calc C / ‖(k : ℂ) * b‖ ≤ (32 / 15 * C) / k := by
          rw [div_le_div_iff₀ (by linarith) hk0]; nlinarith
      _ ≤ Cε / k := div_le_div_of_nonneg_right hCε_ge hk0.le
  have h2 : Cε / k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have h3 : ‖1 + hankelEpsOrd p ((k : ℂ) * b)‖ ≤ 3 / 2 := by
    calc ‖1 + hankelEpsOrd p ((k : ℂ) * b)‖ ≤ ‖(1 : ℂ)‖ + ‖hankelEpsOrd p ((k : ℂ) * b)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
      _ = 3 / 2 := by norm_num
  exact ⟨h1, h3⟩

lemma differentiableOn_smoothAmp0Of (D : UpperDatum) :
    DifferentiableOn ℂ (smoothAmp0Of D) (ball (Complex.I / 2) (1 / 32)) := by
  intro b hb
  have hb0 := im_pos_of_mem_ball' hb
  have hband : b ∈ bandUpper (1 / 8) := by
    change |b.im - 1 / 2| < 1 / 8
    have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
    have h2 := Complex.abs_im_le_norm (b - Complex.I / 2)
    have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
    rw [h3] at h2; linarith
  have h1 : DifferentiableAt ℂ D.ampFix b :=
    D.hampFix_diff.differentiableAt
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const).mem_nhds hband)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (-Complex.I * w) ^ (D.prob.w - 1)) b :=
    ((differentiableAt_const _).mul differentiableAt_id).pow _
  have h3 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith : b.im ≠ 0)))
  exact ((h1.mul h2).mul h3).differentiableWithinAt

lemma differentiableOn_smoothAmp0OfRefl (D : UpperDatum) :
    DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmp0Of D (starRingEnd ℂ w + Complex.I / 2)))
      (ball (0 : ℂ) (1 / 32)) := by
  intro u hu
  have hu' : ‖u‖ < 1 / 32 := mem_ball_zero_iff.mp hu
  have h1 : DifferentiableAt ℂ (smoothAmp0Of D) (starRingEnd ℂ u + Complex.I / 2) :=
    (differentiableOn_smoothAmp0Of D).differentiableAt (isOpen_ball.mem_nhds (mem_ball_of_conj_chart hu'))
  exact (differentiableAt_conj_conj (g := fun w => smoothAmp0Of D (w + Complex.I / 2))
    (h1.comp (starRingEnd ℂ u) (differentiableAt_id.add_const _))).differentiableWithinAt

lemma differentiableOn_smoothAmpOf_ball (D : UpperDatum) {F : ℂ → ℂ} {k : ℝ} (hk : 0 < k)
    (hFd : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32))) :
    DifferentiableOn ℂ (smoothAmpOf D F k) (ball (Complex.I / 2) (1 / 32)) := by
  intro b hb
  have hb0 := im_pos_of_mem_ball' hb
  have h0 : DifferentiableAt ℂ (smoothAmp0Of D) b :=
    (differentiableOn_smoothAmp0Of D).differentiableAt (isOpen_ball.mem_nhds hb)
  have hF : DifferentiableAt ℂ (fun w => Complex.exp (F w)) b :=
    (hFd.differentiableAt (isOpen_ball.mem_nhds hb)).cexp
  have hε : DifferentiableAt ℂ (fun w => 1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * w)) b := by
    have hkim : 0 < ((k : ℂ) * b).im := by rw [Complex.im_ofReal_mul]; positivity
    have hd := (differentiableOn_hankelEpsOrd (D.prob.w - 1)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hkim)
    exact (differentiableAt_const _).add (hd.comp b ((differentiableAt_const _).mul differentiableAt_id))
  have heq : smoothAmpOf D F k = fun w =>
      smoothAmp0Of D w * Complex.exp (F w) * (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * w)) :=
    funext (smoothAmpOf_eq_smoothAmp0Of D F k)
  rw [heq]
  exact ((h0.mul hF).mul hε).differentiableWithinAt

lemma differentiableOn_smoothAmpOfRefl (D : UpperDatum) {F : ℂ → ℂ} {k : ℝ} (hk : 0 < k)
    (hFd : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32))) :
    DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmpOf D F k (starRingEnd ℂ w + Complex.I / 2)))
      (ball (0 : ℂ) (1 / 32)) := by
  intro u hu
  have hu' : ‖u‖ < 1 / 32 := mem_ball_zero_iff.mp hu
  have h1 : DifferentiableAt ℂ (smoothAmpOf D F k) (starRingEnd ℂ u + Complex.I / 2) :=
    (differentiableOn_smoothAmpOf_ball D hk hFd).differentiableAt (isOpen_ball.mem_nhds (mem_ball_of_conj_chart hu'))
  exact (differentiableAt_conj_conj (g := fun w => smoothAmpOf D F k (w + Complex.I / 2))
    (h1.comp (starRingEnd ℂ u) (differentiableAt_id.add_const _))).differentiableWithinAt

lemma psi0SaddleOf_holo (D : OuterTipDatum) :
    ∃ rψ Ψ0 : ℝ, 0 < rψ ∧ 0 ≤ Ψ0 ∧ DifferentiableOn ℂ (psi0SaddleOf D) (ball (0 : ℂ) rψ) ∧
      ∀ a ∈ ball (0 : ℂ) rψ, ‖psi0SaddleOf D a‖ ≤ Ψ0 := by
  obtain ⟨ρ0, MY, hρ0, -, hY, hMY, hbd, hw, hw16⟩ := radius_existsOf D 1 one_pos
  have h : RadOf D ρ0 MY := ⟨hρ0, hY, hbd, hMY, hw, hw16⟩
  have hK : 0 < psiKtip := psiKtip_pos
  have hdiff_psi0 : DifferentiableOn ℂ D.psi0 (ball (0 : ℂ) ρ0) := by
    intro z hz
    have hnz : -z ∈ ball (0 : ℂ) ρ0 := by simpa [mem_ball_zero_iff] using hz
    have h1 := (psiHolOf_differentiableOn D le_rfl (by norm_num : (0 : ℝ) ≤ 1) h).differentiableAt
      (isOpen_ball.mem_nhds hnz)
    have h2 : DifferentiableAt ℂ (fun w => -psiHolOf D 0 (-w)) z :=
      (h1.comp z differentiableAt_id.neg).neg
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w _
    have hsp := psiHolOf_split D 0 (-w)
    have hE0 : Edel 0 (-w) = 0 := by unfold Edel aArc; simp
    rw [hE0, add_zero, neg_neg] at hsp
    rw [hsp, neg_neg]
  have hd : DifferentiableOn ℂ (psi0SaddleOf D) (ball (0 : ℂ) (psiKtip * ρ0)) := by
    intro a ha
    have hmem : a / (psiKtip : ℂ) ∈ ball (0 : ℂ) ρ0 := by
      rw [mem_ball_zero_iff] at ha ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hK.le, div_lt_iff₀ hK]
      linarith
    have h1 := hdiff_psi0.differentiableAt (isOpen_ball.mem_nhds hmem)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z / (psiKtip : ℂ)) a :=
      differentiableAt_id.div_const (psiKtip : ℂ)
    exact ((h1.comp a h2).const_mul (psiKtip : ℂ)).differentiableWithinAt
  have hc : ContinuousAt (psi0SaddleOf D) 0 :=
    (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (mul_pos hK hρ0)))).continuousAt
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  refine ⟨min (psiKtip * ρ0) ρ1, ‖psi0SaddleOf D 0‖ + 1, lt_min (mul_pos hK hρ0) hρ1, by positivity,
    hd.mono (ball_subset_ball (min_le_left _ _)), fun a ha => ?_⟩
  have h1 := hb1 (show dist a 0 < ρ1 from by
    rw [dist_zero_right]; exact (mem_ball_zero_iff.mp ha).trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h1
  have h2 := norm_le_norm_add_norm_sub' (psi0SaddleOf D a) (psi0SaddleOf D 0)
  linarith

/-! ### 3. Joint smoothness, `k`-link, and Lemma-BC closeness for `ampBOf D` -/

/-- The conclusion of `ampBOf_smooth_le D` at fixed parameters `(r, δ₀, k₀, C)`. -/
def AmpBOfSmoothAt (D : UpperDatum) (r δ₀ k₀ C : ℝ) : Prop :=
  ∀ (δ k M Ψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
        ‖ampBOf D δ k F ψ s a‖ ≤ C * Real.exp (M + Ψ * r) ∧
        ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampBOf D δ k F ψ p.1 p.2) (s, a)

/-- **Joint smoothness and bound of `ampBOf D`, on every smaller polydisc** (`k ≥ k₀(D)`). -/
theorem ampBOf_smooth_le (D : UpperDatum) :
    ∃ r δ₀ k₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < C ∧ ∀ r' : ℝ, 0 < r' → r' ≤ r →
      AmpBOfSmoothAt D r' δ₀ k₀ C := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, -, hC₁, hroot⟩ := regRoot_explicit
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0pos, hM0⟩ := exists_ampFixOf_bound D
  obtain ⟨rX, MX, hrX, hMX, hX⟩ := exists_inv_virXPrime_pow_bound (D.prob.w - 1)
  obtain ⟨k₀, Cε, hk₀8, hCε, hε⟩ := exists_hankelEpsOrd_ball_bound (D.prob.w - 1)
  refine ⟨min (min r₁ R₂) rX, δ₁, k₀, (3 / 2) * MX * C₁ * M0 * Dmax,
    lt_min (lt_min hr₁ hR₂) hrX, hδ₁, hk₀8, by positivity, ?_⟩
  intro r' hr' hr'le δ k M Ψ F ψ hδ hδδ hk hFd hFb hψd hψb s a hs ha
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le (hr'le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have har₁ : ‖a‖ < r₁ := ha.trans_le (hr'le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le (hr'le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have haR₂ : ‖a‖ < R₂ := ha.trans_le (hr'le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have harX : ‖a‖ < rX := ha.trans_le (hr'le.trans (min_le_right _ _))
  have hk0 : 0 < k := by linarith
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, hVcd, hDcd, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, -, -, -, hRcd⟩ := hroot δ hδ hδδ s a hsr₁ har₁
  obtain ⟨-, hXbd, hXcd⟩ := hX a harX
  have hmemb := mem_ball_of_conj_chart hVn
  set bb : ℂ := starRingEnd ℂ (virV s a) + Complex.I / 2 with hbb
  have hGb : ‖starRingEnd ℂ (smoothAmpOf D F k bb)‖ ≤ (3 / 2) * M0 * Real.exp M := by
    rw [Complex.norm_conj, smoothAmpOf_eq_smoothAmp0Of, smoothAmp0Of, smoothAmp0OfFields,
      norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 := hM0 bb (ball_subset_closedBall hmemb)
    have h2 := norm_negI_mul_pow_le_one hmemb (D.prob.w - 1)
    have h3 := norm_cpow_half_le_one' hmemb
    have h4 : ‖Complex.exp (F bb)‖ ≤ Real.exp M := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hFb bb hmemb))
    have h5 := (hε hk bb hmemb).2
    calc ‖D.ampFix bb‖ * ‖(-Complex.I * bb) ^ (D.prob.w - 1)‖ * ‖bb ^ (1 / 2 : ℂ)‖ *
          ‖Complex.exp (F bb)‖ * ‖1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb)‖
        ≤ M0 * 1 * 1 * Real.exp M * (3 / 2) := by gcongr
      _ = (3 / 2) * M0 * Real.exp M := by ring
  have haball : a ∈ ball (0 : ℂ) r' := mem_ball_zero_iff.mpr ha
  have hEb : ‖Complex.exp (-(Complex.I * ψ a * s))‖ ≤ Real.exp (Ψ * r') := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Complex.I * ψ a * s)).re ≤ ‖ψ a‖ * ‖s‖ := by
      calc (-(Complex.I * ψ a * s)).re ≤ ‖-(Complex.I * ψ a * s)‖ := Complex.re_le_norm _
        _ = ‖ψ a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans (hψb a haball)
    exact hre.trans (mul_le_mul (hψb a haball) hs.le (norm_nonneg _) hΨ)
  refine ⟨?_, ?_⟩
  · unfold ampBOf
    rw [← hbb, norm_mul, norm_mul, norm_mul, norm_mul,
      show (3 / 2) * MX * C₁ * M0 * Dmax * Real.exp (M + Ψ * r') =
        MX * C₁ * ((3 / 2) * M0 * Real.exp M) * Dmax * Real.exp (Ψ * r') by rw [Real.exp_add]; ring]
    gcongr
  · have hGd := differentiableOn_smoothAmpOfRefl D hk0 hFd
    have hGan : AnalyticAt ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmpOf D F k (starRingEnd ℂ w + Complex.I / 2)))
        (virV s a) := (hGd.analyticOnNhd isOpen_ball) _ (mem_ball_zero_iff.mpr hVn)
    have hGcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
        starRingEnd ℂ (smoothAmpOf D F k (starRingEnd ℂ (virV p.1 p.2) + Complex.I / 2))) (s, a) :=
      ContDiffAt.comp (g := fun w => starRingEnd ℂ (smoothAmpOf D F k (starRingEnd ℂ w + Complex.I / 2)))
        (f := fun p : ℂ × ℂ => virV p.1 p.2) (s, a) (hGan.contDiffAt (n := 1)) hVcd
    have hψan : AnalyticAt ℂ ψ a := (hψd.analyticOnNhd isOpen_ball) a haball
    have hψcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ψ p.2) (s, a) :=
      ContDiffAt.comp (g := ψ) (f := fun p : ℂ × ℂ => p.2) (s, a) (hψan.contDiffAt (n := 1)) contDiffAt_snd
    have hEcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => Complex.exp (-(Complex.I * ψ p.2 * p.1))) (s, a) :=
      Complex.contDiff_exp.contDiffAt.comp (s, a) ((contDiffAt_const.mul hψcd).mul contDiffAt_fst).neg
    exact ((((hXcd s).mul hRcd).mul hGcd).mul hDcd).mul hEcd

/-- **`k` enters `ampBOf D` only through `1 + ε_p` (`k, k' ≥ k₀(D)`).** -/
theorem ampBOf_k_close (D : UpperDatum) :
    ∃ r δ₀ k₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < C ∧
      ∀ (δ k k' M Ψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → k₀ ≤ k' →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
        ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
          ‖ampBOf D δ k F ψ s a - ampBOf D δ k' F ψ s a‖ ≤ C * Real.exp (M + Ψ * r) * (1 / k + 1 / k') := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, -, hC₁, hroot⟩ := regRoot_explicit
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0pos, hM0⟩ := exists_ampFixOf_bound D
  obtain ⟨rX, MX, hrX, hMX, hX⟩ := exists_inv_virXPrime_pow_bound (D.prob.w - 1)
  obtain ⟨k₀, Cε, hk₀8, hCε, hε⟩ := exists_hankelEpsOrd_ball_bound (D.prob.w - 1)
  set r : ℝ := min (min r₁ R₂) rX with hrdef
  have hrpos : 0 < r := lt_min (lt_min hr₁ hR₂) hrX
  refine ⟨r, δ₁, k₀, MX * C₁ * M0 * Cε * Dmax, hrpos, hδ₁, hk₀8, by positivity, ?_⟩
  intro δ k k' M Ψ F ψ hδ hδδ hk hk' hFb hψb s a hs ha
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have har₁ : ‖a‖ < r₁ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have haR₂ : ‖a‖ < R₂ := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have harX : ‖a‖ < rX := ha.trans_le (min_le_right _ _)
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, -, -, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, -, -, -, -⟩ := hroot δ hδ hδδ s a hsr₁ har₁
  obtain ⟨-, hXbd, -⟩ := hX a harX
  have hmemb := mem_ball_of_conj_chart hVn
  set bb : ℂ := starRingEnd ℂ (virV s a) + Complex.I / 2 with hbb
  have h0b : ‖smoothAmp0Of D bb‖ ≤ M0 := by
    unfold smoothAmp0Of smoothAmp0OfFields
    rw [norm_mul, norm_mul]
    have h1 := hM0 bb (ball_subset_closedBall hmemb)
    have h2 := norm_negI_mul_pow_le_one hmemb (D.prob.w - 1)
    have h3 := norm_cpow_half_le_one' hmemb
    calc ‖D.ampFix bb‖ * ‖(-Complex.I * bb) ^ (D.prob.w - 1)‖ * ‖bb ^ (1 / 2 : ℂ)‖
        ≤ M0 * 1 * 1 := by gcongr
      _ = M0 := by ring
  have hexF : ‖Complex.exp (F bb)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hFb bb hmemb))
  have hYY : ‖starRingEnd ℂ (smoothAmpOf D F k bb) - starRingEnd ℂ (smoothAmpOf D F k' bb)‖ ≤
      M0 * Cε * Real.exp M * (1 / k + 1 / k') := by
    rw [← map_sub, Complex.norm_conj, smoothAmpOf_eq_smoothAmp0Of, smoothAmpOf_eq_smoothAmp0Of]
    have e : smoothAmp0Of D bb * Complex.exp (F bb) * (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb)) -
        smoothAmp0Of D bb * Complex.exp (F bb) * (1 + hankelEpsOrd (D.prob.w - 1) ((k' : ℂ) * bb)) =
        smoothAmp0Of D bb * Complex.exp (F bb) *
          (hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb) - hankelEpsOrd (D.prob.w - 1) ((k' : ℂ) * bb)) := by ring
    rw [e, norm_mul, norm_mul]
    have h2 : ‖hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb) - hankelEpsOrd (D.prob.w - 1) ((k' : ℂ) * bb)‖ ≤
        Cε * (1 / k + 1 / k') := by
      have ha1 := (hε hk bb hmemb).1
      have ha2 := (hε hk' bb hmemb).1
      calc _ ≤ Cε / k + Cε / k' := (norm_sub_le _ _).trans (add_le_add ha1 ha2)
        _ = Cε * (1 / k + 1 / k') := by ring
    calc ‖smoothAmp0Of D bb‖ * ‖Complex.exp (F bb)‖ *
          ‖hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb) - hankelEpsOrd (D.prob.w - 1) ((k' : ℂ) * bb)‖
        ≤ M0 * Real.exp M * (Cε * (1 / k + 1 / k')) := by gcongr
      _ = M0 * Cε * Real.exp M * (1 / k + 1 / k') := by ring
  have haball : a ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr ha
  have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hrpos))
  have hEb : ‖Complex.exp (-(Complex.I * ψ a * s))‖ ≤ Real.exp (Ψ * r) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc (-(Complex.I * ψ a * s)).re ≤ ‖-(Complex.I * ψ a * s)‖ := Complex.re_le_norm _
      _ = ‖ψ a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      _ ≤ Ψ * r := mul_le_mul (hψb a haball) hs.le (norm_nonneg _) hΨ
  have hdec : ampBOf D δ k F ψ s a - ampBOf D δ k' F ψ s a =
      (1 / virXPrime a) ^ (D.prob.w - 1) * regR δ s a *
        (starRingEnd ℂ (smoothAmpOf D F k bb) - starRingEnd ℂ (smoothAmpOf D F k' bb)) *
        deriv (fun t => virV t a) s * Complex.exp (-(Complex.I * ψ a * s)) := by
    unfold ampBOf; rw [← hbb]; ring
  have hDv : ‖deriv (fun t => virV t a) s‖ ≤ Dmax := hDn.le
  have hkpos : 0 < k := by linarith
  have hk'pos : 0 < k' := by linarith
  have hkk_nn : 0 ≤ 1 / k + 1 / k' := by positivity
  calc ‖ampBOf D δ k F ψ s a - ampBOf D δ k' F ψ s a‖
      = ‖(1 / virXPrime a) ^ (D.prob.w - 1)‖ * ‖regR δ s a‖ *
          ‖starRingEnd ℂ (smoothAmpOf D F k bb) - starRingEnd ℂ (smoothAmpOf D F k' bb)‖ *
          ‖deriv (fun t => virV t a) s‖ * ‖Complex.exp (-(Complex.I * ψ a * s))‖ := by
        rw [hdec]; simp only [norm_mul]
    _ ≤ MX * C₁ * (M0 * Cε * Real.exp M * (1 / k + 1 / k')) * Dmax * Real.exp (Ψ * r) := by gcongr
    _ = MX * C₁ * M0 * Cε * Dmax * Real.exp (M + Ψ * r) * (1 / k + 1 / k') := by rw [Real.exp_add]; ring

/-- **Joint smoothness and bound of the limit amplitude `ampB0Of D`.** -/
theorem ampB0Of_smooth (D : UpperDatum) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
      ‖ampB0Of D s a‖ ≤ C ∧ ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (s, a) := by
  obtain ⟨r₁, δ₁, C₁, _, hr₁, hδ₁, _, hC₁, _, hroot⟩ := regRoot_lip
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0pos, hM0⟩ := exists_ampFixOf_bound D
  obtain ⟨rX, MX, hrX, hMX, hX⟩ := exists_inv_virXPrime_pow_bound (D.prob.w - 1)
  obtain ⟨rψ, Ψ0, hrψ, hΨ0, hψd, hψb⟩ := psi0SaddleOf_holo D.toOuterTipDatum
  set r : ℝ := min (min (min r₁ R₂) rX) (min rψ 1) with hrdef
  have hrpos : 0 < r := lt_min (lt_min (lt_min hr₁ hR₂) hrX) (lt_min hrψ one_pos)
  refine ⟨r, MX * C₁ * M0 * Dmax * Real.exp Ψ0, hrpos, by positivity, fun s a hs ha => ?_⟩
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have har₁ : ‖a‖ < r₁ := ha.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have haR₂ : ‖a‖ < R₂ := ha.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have harX : ‖a‖ < rX := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have harψ : ‖a‖ < rψ := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs1 : ‖s‖ < 1 := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, hVcd, hDcd, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, -, -, -, hRcd, -⟩ := hroot 0 le_rfl hδ₁ s a hsr₁ har₁
  obtain ⟨-, hXbd, hXcd⟩ := hX a harX
  have hmemb := mem_ball_of_conj_chart hVn
  set bb : ℂ := starRingEnd ℂ (virV s a) + Complex.I / 2 with hbb
  have hGb : ‖starRingEnd ℂ (smoothAmp0Of D bb)‖ ≤ M0 := by
    rw [Complex.norm_conj]; unfold smoothAmp0Of smoothAmp0OfFields
    rw [norm_mul, norm_mul]
    have h1 := hM0 bb (ball_subset_closedBall hmemb)
    have h2 := norm_negI_mul_pow_le_one hmemb (D.prob.w - 1)
    have h3 := norm_cpow_half_le_one' hmemb
    calc ‖D.ampFix bb‖ * ‖(-Complex.I * bb) ^ (D.prob.w - 1)‖ * ‖bb ^ (1 / 2 : ℂ)‖
        ≤ M0 * 1 * 1 := by gcongr
      _ = M0 := by ring
  have haball : a ∈ ball (0 : ℂ) rψ := mem_ball_zero_iff.mpr harψ
  have hEb : ‖Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s))‖ ≤ Real.exp Ψ0 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s)).re ≤ ‖psi0SaddleOf D.toOuterTipDatum a‖ * ‖s‖ := by
      calc (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s)).re
          ≤ ‖-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s)‖ := Complex.re_le_norm _
        _ = ‖psi0SaddleOf D.toOuterTipDatum a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ ‖psi0SaddleOf D.toOuterTipDatum a‖ * ‖s‖ := hre
      _ ≤ Ψ0 * 1 := mul_le_mul (hψb a haball) hs1.le (norm_nonneg _) hΨ0
      _ = Ψ0 := mul_one _
  refine ⟨?_, ?_⟩
  · change ‖(1 / virXPrime a) ^ (D.prob.w - 1) * regR 0 s a *
      starRingEnd ℂ (smoothAmp0Of D bb) * deriv (fun t => virV t a) s *
      Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s))‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    gcongr
  · have hGd := differentiableOn_smoothAmp0OfRefl D
    have hGan : AnalyticAt ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmp0Of D (starRingEnd ℂ w + Complex.I / 2)))
        (virV s a) := (hGd.analyticOnNhd isOpen_ball) _ (mem_ball_zero_iff.mpr hVn)
    have hGcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
        starRingEnd ℂ (smoothAmp0Of D (starRingEnd ℂ (virV p.1 p.2) + Complex.I / 2))) (s, a) :=
      ContDiffAt.comp (g := fun w => starRingEnd ℂ (smoothAmp0Of D (starRingEnd ℂ w + Complex.I / 2)))
        (f := fun p : ℂ × ℂ => virV p.1 p.2) (s, a) (hGan.contDiffAt (n := 1)) hVcd
    have hψan : AnalyticAt ℂ (psi0SaddleOf D.toOuterTipDatum) a := (hψd.analyticOnNhd isOpen_ball) a haball
    have hψcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => psi0SaddleOf D.toOuterTipDatum p.2) (s, a) :=
      ContDiffAt.comp (g := psi0SaddleOf D.toOuterTipDatum) (f := fun p : ℂ × ℂ => p.2) (s, a)
        (hψan.contDiffAt (n := 1)) contDiffAt_snd
    have hEcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
        Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum p.2 * p.1))) (s, a) :=
      Complex.contDiff_exp.contDiffAt.comp (s, a) ((contDiffAt_const.mul hψcd).mul contDiffAt_fst).neg
    exact ((((hXcd s).mul hRcd).mul hGcd).mul hDcd).mul hEcd

/-- **Lemma BC (general weight)**: `ampBOf D` is `O(δ + 1/k + M + ε_ψ)`-close to `ampB0Of D` on a
complex polydisc (`k ≥ k₀(D)`). -/
theorem ampBOf_close_ampB0Of (D : UpperDatum) :
    ∃ r δ₀ k₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < C ∧ ∀ r' : ℝ, 0 < r' → r' ≤ r →
      ∀ (δ k M εψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ a ∈ ball (0 : ℂ) r', ‖ψ a - psi0SaddleOf D.toOuterTipDatum a‖ ≤ εψ) →
        ∀ s a : ℂ, ‖s‖ < r' → ‖a‖ < r' →
          ‖ampBOf D δ k F ψ s a - ampB0Of D s a‖ ≤ C * (δ + 1 / k + M + εψ) := by
  obtain ⟨r₁, δ₁, C₁, L₁, hr₁, hδ₁, -, hC₁, hL₁, hroot⟩ := regRoot_lip
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0pos, hM0_bd⟩ := exists_ampFixOf_bound D
  obtain ⟨rX, MX, hrX, hMX, hX⟩ := exists_inv_virXPrime_pow_bound (D.prob.w - 1)
  obtain ⟨rψ, Ψ0, hrψ, hΨ0, _, hψb⟩ := psi0SaddleOf_holo D.toOuterTipDatum
  obtain ⟨k₀, Cε, hk₀8, hCε, hε⟩ := exists_hankelEpsOrd_ball_bound (D.prob.w - 1)
  set r : ℝ := min (min (min r₁ R₂) rX) (min rψ 1) with hrdef
  have hrpos : 0 < r := lt_min (lt_min (lt_min hr₁ hR₂) hrX) (lt_min hrψ one_pos)
  set K : ℝ := MX * Dmax * M0 * Real.exp (Ψ0 + 1) * (5 * L₁ + 3 * C₁ * (Cε + 1) + 3 * C₁) with hKdef
  refine ⟨r, δ₁, k₀, K, hrpos, hδ₁, hk₀8, by positivity, ?_⟩
  intro r' hr' hr'le δ k M εψ F ψ hδ hδδ hk hM0 hM1 hε0 hε1 hFb hψcl s a hs ha
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le (hr'le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
  have har₁ : ‖a‖ < r₁ := ha.trans_le (hr'le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le (hr'le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
  have haR₂ : ‖a‖ < R₂ := ha.trans_le (hr'le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
  have harX : ‖a‖ < rX := ha.trans_le (hr'le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have harψ : ‖a‖ < rψ := ha.trans_le (hr'le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs1 : ‖s‖ < 1 := hs.trans_le (hr'le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, -, -, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, -, -, -, -, hRdiff⟩ := hroot δ hδ.le hδδ s a hsr₁ har₁
  obtain ⟨-, -, hRC0, -, -, -, -, -⟩ := hroot 0 le_rfl hδ₁ s a hsr₁ har₁
  obtain ⟨-, hXbd, -⟩ := hX a harX
  have hmemb := mem_ball_of_conj_chart hVn
  set bb : ℂ := starRingEnd ℂ (virV s a) + Complex.I / 2 with hbb
  have h0b : ‖smoothAmp0Of D bb‖ ≤ M0 := by
    unfold smoothAmp0Of smoothAmp0OfFields
    rw [norm_mul, norm_mul]
    have h1 := hM0_bd bb (ball_subset_closedBall hmemb)
    have h2 := norm_negI_mul_pow_le_one hmemb (D.prob.w - 1)
    have h3 := norm_cpow_half_le_one' hmemb
    calc ‖D.ampFix bb‖ * ‖(-Complex.I * bb) ^ (D.prob.w - 1)‖ * ‖bb ^ (1 / 2 : ℂ)‖
        ≤ M0 * 1 * 1 := by gcongr
      _ = M0 := by ring
  have hFbb : ‖F bb‖ ≤ M := hFb bb hmemb
  have hhexpF : ‖Complex.exp (F bb) - 1‖ ≤ 3 * M := by
    have h1 := Complex.norm_exp_sub_one_le (hFbb.trans hM1)
    linarith [hFbb, hM0]
  have hhexpF_n : ‖Complex.exp (F bb)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have h1 : (F bb).re ≤ 1 := (Complex.re_le_norm _).trans (hFbb.trans hM1)
    exact (Real.exp_le_exp.mpr h1).trans (by linarith [Real.exp_one_lt_d9])
  obtain ⟨hε_le, h1ε_le⟩ := hε hk bb hmemb
  have hSdiff : ‖starRingEnd ℂ (smoothAmpOf D F k bb) - starRingEnd ℂ (smoothAmp0Of D bb)‖ ≤
      M0 * (3 * Cε * (1 / k) + 3 * M) := by
    rw [← map_sub, Complex.norm_conj, smoothAmpOf_eq_smoothAmp0Of]
    have e : smoothAmp0Of D bb * Complex.exp (F bb) * (1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb)) -
        smoothAmp0Of D bb =
        smoothAmp0Of D bb * (Complex.exp (F bb) * hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb) +
          (Complex.exp (F bb) - 1)) := by ring
    rw [e, norm_mul]
    have h1 : ‖Complex.exp (F bb) * hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb) + (Complex.exp (F bb) - 1)‖ ≤
        3 * Cε * (1 / k) + 3 * M := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hhexpF)
      rw [norm_mul]
      calc ‖Complex.exp (F bb)‖ * ‖hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb)‖
          ≤ 3 * (Cε / k) := mul_le_mul hhexpF_n hε_le (norm_nonneg _) (by norm_num)
        _ = 3 * Cε * (1 / k) := by ring
    exact mul_le_mul h0b h1 (norm_nonneg _) hM0pos.le
  have hSnorm : ‖starRingEnd ℂ (smoothAmpOf D F k bb)‖ ≤ 5 * M0 := by
    rw [Complex.norm_conj, smoothAmpOf_eq_smoothAmp0Of, norm_mul, norm_mul]
    calc ‖smoothAmp0Of D bb‖ * ‖Complex.exp (F bb)‖ * ‖1 + hankelEpsOrd (D.prob.w - 1) ((k : ℂ) * bb)‖
        ≤ M0 * 3 * (3 / 2) := by gcongr
      _ ≤ 5 * M0 := by nlinarith
  have hψd : ‖ψ a - psi0SaddleOf D.toOuterTipDatum a‖ ≤ εψ := hψcl a (mem_ball_zero_iff.mpr ha)
  have hψ0b : ‖psi0SaddleOf D.toOuterTipDatum a‖ ≤ Ψ0 := hψb a (mem_ball_zero_iff.mpr harψ)
  have hψb' : ‖ψ a‖ ≤ Ψ0 + 1 := by
    have := norm_le_norm_add_norm_sub' (ψ a) (psi0SaddleOf D.toOuterTipDatum a)
    linarith
  have hE0 : ‖Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s))‖ ≤ Real.exp (Ψ0 + 1) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s)).re ≤ ‖psi0SaddleOf D.toOuterTipDatum a‖ * ‖s‖ := by
      calc _ ≤ ‖-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s)‖ := Complex.re_le_norm _
        _ = ‖psi0SaddleOf D.toOuterTipDatum a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have : ‖psi0SaddleOf D.toOuterTipDatum a‖ * ‖s‖ ≤ Ψ0 * 1 := mul_le_mul hψ0b hs1.le (norm_nonneg _) hΨ0
    linarith
  have hE1 : ‖Complex.exp (-(Complex.I * ψ a * s))‖ ≤ Real.exp (Ψ0 + 1) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Complex.I * ψ a * s)).re ≤ ‖ψ a‖ * ‖s‖ := by
      calc _ ≤ ‖-(Complex.I * ψ a * s)‖ := Complex.re_le_norm _
        _ = ‖ψ a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have : ‖ψ a‖ * ‖s‖ ≤ (Ψ0 + 1) * 1 := mul_le_mul hψb' hs1.le (norm_nonneg _) (by linarith)
    linarith
  have hEdiff : ‖Complex.exp (-(Complex.I * ψ a * s)) - Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s))‖ ≤
      Real.exp (Ψ0 + 1) * (3 * εψ) := by
    have e : Complex.exp (-(Complex.I * ψ a * s)) - Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s)) =
        Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s)) *
          (Complex.exp (-(Complex.I * (ψ a - psi0SaddleOf D.toOuterTipDatum a) * s)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
    rw [e, norm_mul]
    set z : ℂ := -(Complex.I * (ψ a - psi0SaddleOf D.toOuterTipDatum a) * s) with hz
    have hzn : ‖z‖ ≤ εψ := by
      rw [hz, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc ‖ψ a - psi0SaddleOf D.toOuterTipDatum a‖ * ‖s‖ ≤ εψ * 1 := mul_le_mul hψd hs1.le (norm_nonneg _) hε0
        _ = εψ := mul_one _
    have h1 := Complex.norm_exp_sub_one_le (hzn.trans hε1)
    have h3 : ‖Complex.exp z - 1‖ ≤ 3 * εψ := by linarith [h1, hzn, hε0]
    exact mul_le_mul hE0 h3 (norm_nonneg _) (Real.exp_pos _).le
  set X : ℂ := (1 / virXPrime a) ^ (D.prob.w - 1)
  set D' : ℂ := deriv (fun t => virV t a) s
  set R1 : ℂ := regR δ s a
  set R0 : ℂ := regR 0 s a
  set S1 : ℂ := starRingEnd ℂ (smoothAmpOf D F k bb)
  set S0 : ℂ := starRingEnd ℂ (smoothAmp0Of D bb)
  set E1 : ℂ := Complex.exp (-(Complex.I * ψ a * s))
  set E0 : ℂ := Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum a * s))
  have htel : ampBOf D δ k F ψ s a - ampB0Of D s a =
      X * D' * ((R1 - R0) * S1 * E1 + R0 * (S1 - S0) * E1 + R0 * S0 * (E1 - E0)) := by
    change X * R1 * S1 * D' * E1 - X * R0 * S0 * D' * E0 = _
    ring
  have hS0n : ‖S0‖ ≤ M0 := by simpa [S0, Complex.norm_conj] using h0b
  have h1 : ‖(R1 - R0) * S1 * E1‖ ≤ M0 * Real.exp (Ψ0 + 1) * (5 * L₁ * δ) := by
    rw [norm_mul, norm_mul]
    calc ‖R1 - R0‖ * ‖S1‖ * ‖E1‖ ≤ (L₁ * δ) * (5 * M0) * Real.exp (Ψ0 + 1) := by gcongr
      _ = M0 * Real.exp (Ψ0 + 1) * (5 * L₁ * δ) := by ring
  have h2 : ‖R0 * (S1 - S0) * E1‖ ≤ M0 * Real.exp (Ψ0 + 1) * (3 * C₁ * Cε * (1 / k) + 3 * C₁ * M) := by
    rw [norm_mul, norm_mul]
    have hk0 : 0 < k := by linarith
    have hnn : 0 ≤ 3 * Cε * (1 / k) + 3 * M := by positivity
    calc ‖R0‖ * ‖S1 - S0‖ * ‖E1‖ ≤ C₁ * (M0 * (3 * Cε * (1 / k) + 3 * M)) * Real.exp (Ψ0 + 1) := by gcongr
      _ = M0 * Real.exp (Ψ0 + 1) * (3 * C₁ * Cε * (1 / k) + 3 * C₁ * M) := by ring
  have h3 : ‖R0 * S0 * (E1 - E0)‖ ≤ M0 * Real.exp (Ψ0 + 1) * (3 * C₁ * εψ) := by
    rw [norm_mul, norm_mul]
    calc ‖R0‖ * ‖S0‖ * ‖E1 - E0‖ ≤ C₁ * M0 * (Real.exp (Ψ0 + 1) * (3 * εψ)) := by gcongr
      _ = M0 * Real.exp (Ψ0 + 1) * (3 * C₁ * εψ) := by ring
  have hsum : ‖(R1 - R0) * S1 * E1 + R0 * (S1 - S0) * E1 + R0 * S0 * (E1 - E0)‖ ≤
      M0 * Real.exp (Ψ0 + 1) * (5 * L₁ + 3 * C₁ * (Cε + 1) + 3 * C₁) * (δ + 1 / k + M + εψ) := by
    have ht : ‖(R1 - R0) * S1 * E1 + R0 * (S1 - S0) * E1 + R0 * S0 * (E1 - E0)‖ ≤
        ‖(R1 - R0) * S1 * E1‖ + ‖R0 * (S1 - S0) * E1‖ + ‖R0 * S0 * (E1 - E0)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hk0 : 0 < k := by linarith
    have hkk : 0 ≤ 1 / k := by positivity
    have hME : 0 < M0 * Real.exp (Ψ0 + 1) := by positivity
    have hL : 0 ≤ L₁ := hL₁.le
    have hC1 : 0 ≤ C₁ := hC₁.le
    have hCε0 : 0 ≤ Cε := hCε.le
    have hinner : 5 * L₁ * δ + (3 * C₁ * Cε * (1 / k) + 3 * C₁ * M) + 3 * C₁ * εψ ≤
        (5 * L₁ + 3 * C₁ * (Cε + 1) + 3 * C₁) * (δ + 1 / k + M + εψ) := by
      have hA : 0 ≤ (3 * C₁ * (Cε + 1) + 3 * C₁) * δ := by positivity
      have hB : 0 ≤ (5 * L₁ + 3 * C₁ + 3 * C₁) * (1 / k) := by positivity
      have hC' : 0 ≤ (5 * L₁ + 3 * C₁ * Cε + 3 * C₁) * M := by positivity
      have hD' : 0 ≤ (5 * L₁ + 3 * C₁ * (Cε + 1)) * εψ := by positivity
      nlinarith only [hA, hB, hC', hD']
    calc _ ≤ M0 * Real.exp (Ψ0 + 1) * (5 * L₁ * δ) +
          M0 * Real.exp (Ψ0 + 1) * (3 * C₁ * Cε * (1 / k) + 3 * C₁ * M) +
          M0 * Real.exp (Ψ0 + 1) * (3 * C₁ * εψ) := by linarith
      _ = M0 * Real.exp (Ψ0 + 1) * (5 * L₁ * δ + (3 * C₁ * Cε * (1 / k) + 3 * C₁ * M) + 3 * C₁ * εψ) := by ring
      _ ≤ M0 * Real.exp (Ψ0 + 1) * ((5 * L₁ + 3 * C₁ * (Cε + 1) + 3 * C₁) * (δ + 1 / k + M + εψ)) :=
          mul_le_mul_of_nonneg_left hinner hME.le
      _ = _ := by ring
  rw [htel, norm_mul, norm_mul]
  have hDn' : ‖D'‖ ≤ Dmax := hDn.le
  calc ‖X‖ * ‖D'‖ * ‖(R1 - R0) * S1 * E1 + R0 * (S1 - S0) * E1 + R0 * S0 * (E1 - E0)‖
      ≤ MX * Dmax * (M0 * Real.exp (Ψ0 + 1) * (5 * L₁ + 3 * C₁ * (Cε + 1) + 3 * C₁) * (δ + 1 / k + M + εψ)) := by
        gcongr
    _ = K * (δ + 1 / k + M + εψ) := by rw [hKdef]; ring

/-! ### 4. Real-edge formula, universal tip value `ampB0Of D 0 0 > 0`, and saddle parity -/

/-- Real-edge formula for `ampB0Of D` (`s > 0` real, `a` real small). -/
lemma ampB0Of_real_edge (D : UpperDatum) :
    ∃ r : ℝ, 0 < r ∧ ∀ s a : ℝ, |a| < r → 0 < s → s < r →
      ∃ v : ℝ, 0 < v ∧ virV (s : ℂ) (a : ℂ) = (v : ℂ) ∧
        ampB0Of D (s : ℂ) (a : ℂ) =
          (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) *
            ((edgeF v ^ (D.prob.w - 1) *
              (4 * (1 - lowerY (edgeF v) ^ 2) / (1 + lowerY (edgeF v) ^ 2) ^ 2 *
                √(edgeF v * edgeF' v) / (lowerY (edgeF v) * D.Wslit (lowerY (edgeF v)))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) *
            ((√s : ℝ) : ℂ) * deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
            Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))) := by
  obtain ⟨r₁, δ₁, _, _, hr₁, hδ₁, _, _, _, hroot⟩ := regRoot_lip
  obtain ⟨ε₁, _, hε₁, _, hσlip⟩ := exists_sigmaHol_lip
  obtain ⟨ρ, hρ, hreal⟩ := virV_real_pos
  refine ⟨min (min r₁ ε₁) ρ, lt_min (lt_min hr₁ hε₁) hρ, fun s a ha hs0 hsr => ?_⟩
  have hsr₁ : s < r₁ := hsr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsρ : s < ρ := hsr.trans_le (min_le_right _ _)
  have har₁ : |a| < r₁ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have haε : |a| < ε₁ := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have haρ : |a| < ρ := ha.trans_le (min_le_right _ _)
  have hsn : ‖(s : ℂ)‖ < r₁ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hsr₁
  have han : ‖(a : ℂ)‖ < r₁ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact har₁
  obtain ⟨v, hv, hV, -⟩ := hreal s a (by rw [abs_of_pos hs0]; exact hsρ) haρ hs0
  obtain ⟨-, h2, -, -, h5, -, -⟩ := hroot 0 le_rfl hδ₁ (s : ℂ) (a : ℂ) hsn han
  obtain ⟨hσ0, -⟩ := hσlip (a : ℂ) 0 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact haε) (by simpa using hε₁)
  have e0 : (((0 / (2 - 0) : ℝ)) : ℂ) = 0 := by simp
  rw [e0, hσ0, zero_mul, add_zero] at h5
  simp only [sub_zero, Complex.ofReal_one, one_mul] at h5
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hb
  have hZ : zetaDRefl (virV (s : ℂ) (a : ℂ)) = starRingEnd ℂ (zetaD b) := by
    rw [hV]; unfold zetaDRefl; rw [Complex.conj_ofReal]
  rw [hZ] at h5
  set w : ℂ := 1 - zetaD b with hw
  have hcw : starRingEnd ℂ w = (s : ℂ) * regQ 0 (s : ℂ) (a : ℂ) := by
    rw [hw, map_sub, map_one]; exact h5
  have hqim : (regQ 0 (s : ℂ) (a : ℂ)).im < 0 := by linarith only [h2, regKappa_pos]
  have hcw_im : (starRingEnd ℂ w).im < 0 := by
    rw [hcw]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg hs0 hqim
  have hw_arg : w.arg ≠ π := by
    intro h; have := Complex.arg_eq_pi_iff.mp h
    have him : (starRingEnd ℂ w).im = -w.im := Complex.conj_im w
    linarith [this.2]
  have hcpow : starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) = (s : ℂ) ^ (-(1 / 2 : ℂ)) * regR 0 (s : ℂ) (a : ℂ) := by
    have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by rw [map_neg, map_div₀, map_one, map_ofNat]
    have h := Complex.cpow_conj w (-(1 / 2 : ℂ)) hw_arg
    rw [h12] at h; rw [h, Complex.conj_conj, hcw]; unfold regR
    have harg1 : (regQ 0 (s : ℂ) (a : ℂ)).arg < 0 := Complex.arg_neg_iff.mpr hqim
    have hargs : ((s : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hs0.le
    exact Complex.mul_cpow ⟨by linarith [Complex.neg_pi_lt_arg (regQ 0 (s : ℂ) (a : ℂ))], by
      rw [hargs]; linarith [Real.pi_pos]⟩ _
  have hsq : (s : ℂ) ^ (-(1 / 2 : ℂ)) * ((√s : ℝ) : ℂ) = 1 := by
    rw [Complex.cpow_neg, ← b0_ofReal_cpow_half hs0.le]
    exact inv_mul_cancel₀ (by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')]; exact Complex.exp_ne_zero _)
  have hR : regR 0 (s : ℂ) (a : ℂ) = starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) * ((√s : ℝ) : ℂ) := by
    rw [hcpow, mul_assoc, mul_comm (regR 0 (s : ℂ) (a : ℂ)), ← mul_assoc, hsq, one_mul]
  obtain ⟨hvOf, hxOf, hF'⟩ := edge_chart_real hv
  have hy := lowerY_edgeF_mem hv
  have hid := ampFixOf_edge_identity D hy
  rw [hvOf, hxOf, ← hF'] at hid
  refine ⟨v, hv, hV, ?_⟩
  change (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) * regR 0 (s : ℂ) (a : ℂ) *
    starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix (starRingEnd ℂ (virV (s : ℂ) (a : ℂ)) + Complex.I / 2)) *
    deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
    Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))) = _
  rw [hV, Complex.conj_ofReal, hR]
  have hcomb : starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) *
      starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix b) =
      starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix b * w ^ (-(1 / 2 : ℂ))) := by
    rw [map_mul]; ring
  have hconj : starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix b * w ^ (-(1 / 2 : ℂ))) =
      ((edgeF v ^ (D.prob.w - 1) *
          (4 * (1 - lowerY (edgeF v) ^ 2) / (1 + lowerY (edgeF v) ^ 2) ^ 2 *
            √(edgeF v * edgeF' v) / (lowerY (edgeF v) * D.Wslit (lowerY (edgeF v)))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) := by
    unfold smoothAmp0OfFields
    rw [hb, hw, hid, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  rw [show (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) *
      (starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) * ((√s : ℝ) : ℂ)) *
      starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix ((v : ℂ) + Complex.I / 2)) *
      deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
      Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))) =
      (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) *
        (starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) * starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix b)) *
        ((√s : ℝ) : ℂ) * deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
        Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))) by rw [hb]; ring,
    hcomb, hconj]
  ring

/-- `D.Wslit y → 1` as `y → 0⁺` for any `D : UpperDatum` (since `D.Gout = exp ∘ D.logG` and `D.logG 0 = 0`). -/
lemma tendsto_WslitOf_zero (D : UpperDatum) : Tendsto D.Wslit (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hL_cont : ContinuousAt D.logG 0 :=
    (D.hlogG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self D.hρLog_pos))).continuousAt
  have hg : Tendsto (fun y : ℝ => ‖Complex.exp (D.logG (Complex.I * (y : ℂ)))‖) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ => Complex.I * (y : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => Complex.I * (y : ℂ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y : ℝ => ‖Complex.exp (D.logG (Complex.I * (y : ℂ)))‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖Complex.exp (D.logG 0)‖) :=
      (Complex.continuous_exp.continuousAt.comp hL_cont).norm.tendsto.comp h1
    simpa [D.hlogG_0] using h2
  refine hg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min D.hρLog_pos one_pos)] with y hy
  have hy0 : 0 < y := hy.1
  have hy1 : y < 1 := hy.2.trans_le (min_le_right _ _)
  have hyρ : ‖Complex.I * (y : ℂ)‖ < D.ρLog := by
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0] using
      hy.2.trans_le (min_le_left _ _)
  have hycl : Complex.I * (y : ℂ) ∈ closure halfDisc :=
    mem_closure_halfDisc (by simp [abs_of_pos hy0]; exact hy1.le) (by simp)
  rw [← D.hlogG_exp _ hycl hyρ, D.gout_polar y ⟨hy0, hy1⟩, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (D.hWslit_pos y ⟨hy0, hy1⟩), Complex.norm_exp]
  simp

/-- `D.thetaOut y → 0` as `y → 0⁺` for any `D : OuterStripDatum`. -/
lemma tendsto_thetaOutOf_zero (D : OuterStripDatum) : Tendsto D.thetaOut (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsoft := D.thetaOut_soft
  have hcont : ContinuousAt D.thetaOut 0 :=
    (hsoft.2.2 0 (by constructor <;> norm_num)).continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  simpa [hsoft.1] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Universal tip value**: `ampB0Of D 0 0 = ampB0 0 0` for every `D : UpperDatum`. -/
theorem ampB0Of_zero_zero_eq (D : UpperDatum) : ampB0Of D 0 0 = ampB0 0 0 := by
  obtain ⟨rD, _, hrD, _, hsmD⟩ := ampB0Of_smooth D
  obtain ⟨rV, _, hrV, _, hsmV⟩ := ampB0_smooth
  obtain ⟨reD, hreD, hreD_eq⟩ := ampB0Of_real_edge D
  obtain ⟨reV, hreV, hreV_eq⟩ := ampB0Of_real_edge virasoroUpperDatum
  obtain ⟨rψ, hrψ, hψ_vir⟩ := virasoroOuterTipDatum_psi0_eq
  set r : ℝ := min (min rD rV) (min reD reV) with hrdef
  have hrpos : 0 < r := lt_min (lt_min hrD hrV) (lt_min hreD hreV)
  -- continuity of `ampB0Of D · 0` and `ampB0 · 0` at `s = 0`
  have htD : Tendsto (fun s : ℝ => ampB0Of D (s : ℂ) 0) (𝓝[>] (0 : ℝ)) (𝓝 (ampB0Of D 0 0)) := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (0, 0) :=
      (hsmD 0 0 (by simpa using hrD) (by simpa using hrD)).2.continuousAt
    have h2 : ContinuousAt (fun s : ℝ => ((s : ℂ), (0 : ℂ))) (0 : ℝ) :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
    have hc : ContinuousAt (fun s : ℝ => ampB0Of D (s : ℂ) 0) (0 : ℝ) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun s : ℝ => ((s : ℂ), (0 : ℂ)))
        (by simpa using h1) h2
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htV : Tendsto (fun s : ℝ => ampB0 (s : ℂ) 0) (𝓝[>] (0 : ℝ)) (𝓝 (ampB0 0 0)) := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => ampB0 p.1 p.2) (0, 0) :=
      (hsmV 0 0 (by simpa using hrV) (by simpa using hrV)).2.continuousAt
    have h2 : ContinuousAt (fun s : ℝ => ((s : ℂ), (0 : ℂ))) (0 : ℝ) :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
    have hc : ContinuousAt (fun s : ℝ => ampB0 (s : ℂ) 0) (0 : ℝ) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => ampB0 p.1 p.2) (f := fun s : ℝ => ((s : ℂ), (0 : ℂ)))
        (by simpa using h1) h2
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  -- `v(s) = (virV s 0).re → 0⁺` and `y(s) = lowerY (edgeF v(s)) → 0⁺`
  set vf : ℝ → ℝ := fun s => (virV (s : ℂ) 0).re with hvf
  set yf : ℝ → ℝ := fun s => lowerY (edgeF (vf s)) with hyf
  have hvf_tend : Tendsto vf (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) := contDiffAt_virV.continuousAt
    have h2 : ContinuousAt (fun s : ℝ => ((s : ℂ), (0 : ℂ))) (0 : ℝ) :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
    have hc : ContinuousAt vf (0 : ℝ) :=
      Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := fun p : ℂ × ℂ => virV p.1 p.2) (f := fun s : ℝ => ((s : ℂ), (0 : ℂ)))
          (by simpa using h1) h2)
    simpa [vf, virV_zero_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hyf_tend_gt : Tendsto yf (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h2 : Tendsto (fun s : ℝ => (yVirC (vf s : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : ContinuousAt yVirC (0 : ℂ) :=
          ((differentiableOn_yVirC 0 (by simp)).differentiableAt (isOpen_virStrip.mem_nhds (by simp))).continuousAt
        have hc : ContinuousAt (fun v : ℝ => (yVirC (v : ℂ)).re) (0 : ℝ) :=
          Complex.continuous_re.continuousAt.comp
            (ContinuousAt.comp (g := yVirC) (f := fun v : ℝ => (v : ℂ)) (by simpa using h1)
              (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))))
        simpa [Function.comp_def, yVirC_zero] using hc.tendsto.comp hvf_tend
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hrpos] with s hs
      obtain ⟨v, hv, hV, -⟩ := hreD_eq s 0 (by simp [hreD]) hs.1 (hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Complex.ofReal_zero] at hV
      have hvs : vf s = v := by simp [vf, hV]
      show (yVirC (vf s : ℂ)).re = yf s
      rw [hvs, yVirC_ofReal_nonneg hv.le, Complex.ofReal_re]
      simp [yf, hvs]
    · filter_upwards [Ioo_mem_nhdsGT hrpos] with s hs
      obtain ⟨v, hv, hV, -⟩ := hreD_eq s 0 (by simp [hreD]) hs.1 (hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Complex.ofReal_zero] at hV
      have hvs : vf s = v := by simp [vf, hV]
      simpa [yf, hvs] using (lowerY_edgeF_mem hv).1
  -- ratio tends to `1`
  set rat : ℝ → ℂ := fun s =>
    ((edgeF (vf s) / xiStar) ^ (D.prob.w - 1) : ℂ) *
      ((Wslit (yf s) / D.Wslit (yf s) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((D.thetaOut (yf s) - thetaOut (yf s) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (psi0SaddleOf D.toOuterTipDatum 0 - virPsi 0 0) * (s : ℂ)))
  have hrat_tend : Tendsto rat (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => ((edgeF (vf s) / xiStar) ^ (D.prob.w - 1) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hf : ContinuousAt edgeF (0 : ℝ) := by unfold edgeF; fun_prop
      have h' : Tendsto (fun s : ℝ => edgeF (vf s) / xiStar) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [Function.comp_def, edgeF_zero, div_self xiStar_pos.ne'] using (hf.tendsto.comp hvf_tend).div_const xiStar
      have hpow : Tendsto (fun s : ℝ => (edgeF (vf s) / xiStar) ^ (D.prob.w - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using h'.pow (D.prob.w - 1)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hpow
    have h2 : Tendsto (fun s : ℝ => ((Wslit (yf s) / D.Wslit (yf s) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hV : Tendsto (fun s : ℝ => Wslit (yf s)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        (tendsto_WslitOf_zero virasoroUpperDatum).comp hyf_tend_gt
      have hD : Tendsto (fun s : ℝ => D.Wslit (yf s)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        (tendsto_WslitOf_zero D).comp hyf_tend_gt
      have hq : Tendsto (fun s : ℝ => Wslit (yf s) / D.Wslit (yf s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [Pi.div_def] using hV.div hD one_ne_zero
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hq
    have h3 : Tendsto (fun s : ℝ => Complex.exp (Complex.I * ((D.thetaOut (yf s) - thetaOut (yf s) : ℝ) : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have ht1 : Tendsto (fun s : ℝ => D.thetaOut (yf s)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (tendsto_thetaOutOf_zero D.toOuterStripDatum).comp hyf_tend_gt
      have ht2 : Tendsto (fun s : ℝ => thetaOut (yf s)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (tendsto_thetaOutOf_zero virasoroOuterStripDatum).comp hyf_tend_gt
      have hd : Tendsto (fun s : ℝ => D.thetaOut (yf s) - thetaOut (yf s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Pi.sub_def] using ht1.sub ht2
      have he := Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hd).const_mul Complex.I)
      simpa [Function.comp_def] using he
    have h4 : Tendsto (fun s : ℝ => Complex.exp (-(Complex.I * (psi0SaddleOf D.toOuterTipDatum 0 - virPsi 0 0) * (s : ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ => Complex.exp (-(Complex.I * (psi0SaddleOf D.toOuterTipDatum 0 - virPsi 0 0) * (s : ℂ)))) :=
        by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [rat] using ((h1.mul h2).mul h3).mul h4
  have hpsi0_vir : psi0SaddleOf virasoroOuterTipDatum 0 = virPsi 0 0 := by
    unfold psi0SaddleOf
    rw [zero_div, hψ_vir 0 (mem_ball_self hrψ), virPsi_zero_eq, zero_div]
  have hev : (fun s : ℝ => ampB0Of D (s : ℂ) 0) =ᶠ[𝓝[>] (0 : ℝ)] fun s : ℝ => ampB0 (s : ℂ) 0 * rat s := by
    filter_upwards [Ioo_mem_nhdsGT hrpos] with s hs
    obtain ⟨v, hv, hV, hEqD⟩ := hreD_eq s 0 (by simp [hreD]) hs.1 (hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨v', -, hV', hEqV⟩ := hreV_eq s 0 (by simp [hreV]) hs.1 (hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hvv' : v' = v := Complex.ofReal_injective (hV'.symm.trans hV)
    rw [hvv'] at hEqV
    rw [Complex.ofReal_zero] at hV hV' hEqD hEqV
    have hvs : vf s = v := by simp [vf, hV]
    have hampV : ampB0Of virasoroUpperDatum (s : ℂ) 0 = ampB0 (s : ℂ) 0 := by
      unfold ampB0Of ampB0 ampB0OfFields smoothAmp0 smoothAmp0OfFields
      simp only [virasoroUpperDatum_prob, Crossing.virasoroProblem, Nat.sub_self, pow_zero, one_mul, mul_one,
        virasoroUpperDatum_ampFix, virasoroUpperDatum_toOuterTipDatum]
      rw [show (psiKtip : ℂ) * virasoroOuterTipDatum.psi0 (0 / (psiKtip : ℂ)) = virPsi 0 0 from hpsi0_vir]
    rw [hEqD, ← hampV, hEqV]
    have hWv : virasoroUpperDatum.Wslit (lowerY (edgeF v)) = Wslit (lowerY (edgeF v)) := rfl
    have hTv : virasoroUpperDatum.thetaOut (lowerY (edgeF v)) = thetaOut (lowerY (edgeF v)) := rfl
    rw [hWv, hTv]
    simp only [virasoroUpperDatum_prob, Crossing.virasoroProblem, Nat.sub_self, pow_zero, one_mul,
      virasoroUpperDatum_toOuterTipDatum, hpsi0_vir, virXPrime_zero, rat, hvs, yf]
    have hy := lowerY_edgeF_mem hv
    have hWD : (D.Wslit (lowerY (edgeF v)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.hWslit_pos _ hy).ne'
    have hWV : (Wslit (lowerY (edgeF v)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Wslit_pos' hy).ne'
    have hxi : (xiStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr xiStar_pos.ne'
    have hex1 : Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) =
        Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ)) *
          Complex.exp (Complex.I * ((D.thetaOut (lowerY (edgeF v)) - thetaOut (lowerY (edgeF v)) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hex2 : Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum 0 * (s : ℂ))) =
        Complex.exp (-(Complex.I * virPsi 0 0 * (s : ℂ))) *
          Complex.exp (-(Complex.I * (psi0SaddleOf D.toOuterTipDatum 0 - virPsi 0 0) * (s : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hex1, hex2]
    push_cast
    rw [one_div, inv_pow, div_pow]
    have hxi_p : (xiStar : ℂ) ^ (D.prob.w - 1) ≠ 0 := pow_ne_zero _ hxi
    field_simp [hWD, hWV, hxi_p]
  have hlim : Tendsto (fun s : ℝ => ampB0 (s : ℂ) 0 * rat s) (𝓝[>] (0 : ℝ)) (𝓝 (ampB0 0 0)) := by
    simpa using htV.mul hrat_tend
  exact tendsto_nhds_unique (htD.congr' hev) hlim

/-- **`ampB0Of D 0 0` is real and strictly positive** for every `D : UpperDatum`. -/
theorem ampB0Of_zero_zero_pos (D : UpperDatum) :
    (ampB0Of D 0 0).im = 0 ∧ 0 < (ampB0Of D 0 0).re := by
  rw [ampB0Of_zero_zero_eq D]
  obtain ⟨L, hL, hB00, -, -⟩ := B0_zero_zero_pos
  obtain ⟨r, hr, hB0eq⟩ := B0_eq_ampB0
  have h := hB0eq 0 (by simpa using hr) 0 (by simpa using hr)
  rw [Complex.ofReal_zero] at h
  rw [← h, hB00]
  exact ⟨Complex.ofReal_im L, by simpa using hL⟩

/-- Exact real-saddle phase identity `√(-a) · ψ_0^{(D)}(a) = D.thetaOut (y(F(v_*)))` for small `a < 0`. -/
lemma saddle_psi0SaddleOf_eq (D : OuterTipDatum) :
    ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 →
      (√(-a) : ℂ) * psi0SaddleOf D (a : ℂ) = (D.thetaOut (yOfX (virXPrime (a : ℂ)).re) : ℂ) := by
  obtain ⟨ρ0, MY, hρ0, -, hY, hMY, hbd, hw, hw16⟩ := radius_existsOf D 1 one_pos
  have h : RadOf D ρ0 MY := ⟨hρ0, hY, hbd, hMY, hw, hw16⟩
  have hK : 0 < psiKtip := psiKtip_pos
  have hKeq : psiKtip = (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip := rfl
  have hball : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |a| < psiKtip * ρ0 :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) (mul_pos hK hρ0)) fun a ha => by
      simpa [Metric.mem_ball, Real.dist_eq] using ha
  filter_upwards [virV_saddle_real, hball] with a hsad haK ha0
  obtain ⟨hβ, -, hedge, htau⟩ := hsad ha0
  set x : ℝ := (virXPrime (a : ℂ)).re with hxdef
  have hv0 : 0 < √(virBetaOfA (a : ℂ)).re := Real.sqrt_pos.mpr hβ
  have hxξ : xiStar < x := by
    have hx_eq : edgeF (√(virBetaOfA (a : ℂ)).re) = x := by rw [hxdef, ← hedge, virEdgeFC_ofReal, Complex.ofReal_re]
    rw [← hx_eq, ← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv0.le hv0
  set τ : ℝ := -a / psiKtip with hτdef
  have hτpos : 0 < τ := div_pos (by linarith) hK
  have hτlt : τ < ρ0 := by
    rw [hτdef, div_lt_iff₀ hK]
    have : -a < psiKtip * ρ0 := by rw [abs_of_neg ha0] at haK; exact haK
    linarith
  have hlt : langerTau x = τ := by rw [langerTau_eq_tauPhase hxξ.le, htau, hτdef, hKeq]
  have hinv : langerTauInv τ = x := by rw [← hlt]; exact langerTauInv_langerTau hxξ.le
  have hsp := psiHolOf_split D 0 (τ : ℂ)
  have hE0 : Edel 0 (τ : ℂ) = 0 := by unfold Edel aArc; simp
  rw [hE0, add_zero] at hsp
  have hreal := psiHolOf_real D h (by rw [abs_of_pos hτpos]; exact hτlt.le) (δ := 0)
  have hpos := psiDeltaOf_pos D h hτpos hτlt (δ := 0)
  have hψ0_eq : D.psi0 (-(τ : ℂ)) = -(psiDeltaOf D 0 τ : ℂ) := by
    have : -D.psi0 (-(τ : ℂ)) = (psiDeltaOf D 0 τ : ℂ) := by rw [← hsp, hreal, ← hpos]
    linear_combination -this
  have ha_div : (a : ℂ) / (psiKtip : ℂ) = -(τ : ℂ) := by
    rw [hτdef]; push_cast; ring
  have hpd : psiDeltaOf D 0 τ = -D.thetaOut (yOfX x) / (3 * π * kTip * √τ) := by
    unfold psiDeltaOf OuterStripDatum.dphi
    simp only [hτpos, ↓reduceIte, hinv, sub_zero, one_mul, sub_self, mul_zero, add_zero]
    rw [D.toOuterStripDatum.thetaOut_yOfX hxξ]
  unfold psi0SaddleOf
  rw [ha_div, hψ0_eq, hpd]
  have hKK : psiKtip * √psiKtip = 3 * π * kTip := tipScale_mul_sqrt
  have hsq : √(-a) = √psiKtip * √τ := by
    rw [hτdef, ← Real.sqrt_mul hK.le]; congr 1; field_simp
  have hτs : 0 < √τ := Real.sqrt_pos.mpr hτpos
  have hKs : 0 < √psiKtip := Real.sqrt_pos.mpr hK
  rw [hsq]
  push_cast
  have hKKc : (3 * (π : ℂ) * (kTip : ℂ)) = (psiKtip : ℂ) * (√psiKtip : ℂ) := by exact_mod_cast hKK.symm
  rw [hKKc]
  have hKc : (psiKtip : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  have hKsc : (√psiKtip : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKs.ne'
  have hτsc : (√τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτs.ne'
  field_simp [hKc, hKsc, hτsc]

/-- Reflection symmetry `zetaD (-v + i/2) = conj (zetaD (v + i/2))` on the upper edge `Im b = 1/2`. -/
lemma zetaD_edge_neg (v : ℝ) :
    zetaD ((-v : ℂ) + Complex.I / 2) = starRingEnd ℂ (zetaD ((v : ℂ) + Complex.I / 2)) := by
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
  have hneg : (-v : ℂ) + Complex.I / 2 = -starRingEnd ℂ b := by
    apply Complex.ext <;> simp [hbdef, Complex.div_ofNat]
  have hb_strip : b ∈ imStrip := by
    constructor
    · simp [hbdef]
    · simp [hbdef]; norm_num
  have hcosh : Complex.cosh ((π : ℂ) * (-starRingEnd ℂ b)) = starRingEnd ℂ (Complex.cosh ((π : ℂ) * b)) := by
    rw [show (π : ℂ) * (-starRingEnd ℂ b) = -(starRingEnd ℂ ((π : ℂ) * b)) by
        rw [map_mul, Complex.conj_ofReal]; ring, Complex.cosh_neg, ← Complex.cosh_conj]
  obtain ⟨_, hw_slit⟩ := zetaD_w_mem_slitPlane_imStrip hb_strip
  have harg := Complex.slitPlane_arg_ne_pi hw_slit
  rw [hneg]
  unfold zetaD
  rw [hcosh, ← Complex.conj_ofReal √2, ← map_sub, ← map_add, ← map_div₀]
  have hc := Complex.cpow_conj (((√2 : ℂ) - Complex.cosh ((π : ℂ) * b)) /
    ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b))) (1 / 2 : ℂ) harg
  rw [show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by rw [one_div, map_inv₀, map_ofNat]] at hc
  simpa using (congrArg (starRingEnd ℂ) hc).symm

/-- `D.ampFix (-v + i/2) = conj (D.ampFix (v + i/2))` for every `D : UpperDatum` and real `v`. -/
lemma ampFixOf_edge_neg (D : UpperDatum) (v : ℝ) :
    D.ampFix ((-v : ℂ) + Complex.I / 2) = starRingEnd ℂ (D.ampFix ((v : ℂ) + Complex.I / 2)) := by
  set δ : ℝ := 1 / 20 with hδdef
  have hδ0 : 0 < δ := by norm_num [hδdef]
  have hδ1 : δ < 1 / 10 := by norm_num [hδdef]
  have hδ4 : δ < 1 / 4 := by norm_num [hδdef]
  have hη : 0 < etaDelta δ := (etaDelta_mem hδ0 hδ4).1
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
  have hneg : (-v : ℂ) + Complex.I / 2 = -starRingEnd ℂ b := by
    apply Complex.ext <;> simp [hbdef, Complex.div_ofNat]
  have hb_im : b.im = 1 / 2 := by simp [hbdef]
  have hnb_im : (-starRingEnd ℂ b).im = 1 / 2 := by simp [hbdef, Complex.div_ofNat]
  have hb16 : b ∈ bandUpper (1 / 16) := by change |b.im - 1 / 2| < 1 / 16; rw [hb_im]; norm_num
  have hb16' : (-starRingEnd ℂ b) ∈ bandUpper (1 / 16) := by
    change |(-starRingEnd ℂ b).im - 1 / 2| < 1 / 16; rw [hnb_im]; norm_num
  have hlt : b.im < 1 / 2 + etaDelta δ := by rw [hb_im]; linarith
  have hlt' : (-starRingEnd ℂ b).im < 1 / 2 + etaDelta δ := by rw [hnb_im]; linarith
  have hfac1 := D.hEeExt_factor hδ0 hδ1 hb16 hlt
  have hfac2 := D.hEeExt_factor hδ0 hδ1 hb16' hlt'
  have hEe : D.EeExt δ (-starRingEnd ℂ b) = starRingEnd ℂ (D.EeExt δ b) :=
    EeExtOf_neg_conj D hδ0 hδ1 (by rw [hb_im, abs_of_pos (by norm_num)]; linarith)
  have hDP : D.toOuterStripDatum.DeltaPhi δ (-starRingEnd ℂ b) =
      starRingEnd ℂ (D.toOuterStripDatum.DeltaPhi δ b) := DeltaPhiOf_neg_conj D.toOuterStripDatum δ b
  have hphi : phiY xiStar (-starRingEnd ℂ b) = starRingEnd ℂ (phiY xiStar b) := phiY_neg_conj xiStar b
  have hzeta : zetaD (-starRingEnd ℂ b) = starRingEnd ℂ (zetaD b) := by
    rw [← hneg, hbdef]; exact zetaD_edge_neg v
  set w : ℂ := 1 - ((1 - δ : ℝ) : ℂ) * zetaD b with hwdef
  have hw_re : 0 < w.re := by
    have hn : ‖zetaD b‖ ≤ 1 := by
      have hcl := (zetaD_edge_mem_closure v).1
      rw [← hbdef] at hcl
      have : zetaD b ∈ closedBall (0 : ℂ) 1 := by
        have hsub : halfDisc ⊆ closedBall (0 : ℂ) 1 := fun z hz => by
          rw [mem_closedBall_zero_iff]; exact le_of_lt hz.1
        exact closure_minimal hsub isClosed_closedBall hcl
      exact mem_closedBall_zero_iff.mp this
    have h1δ : 0 < 1 - δ := by rw [hδdef]; norm_num
    have hprod : ‖((1 - δ : ℝ) : ℂ) * zetaD b‖ ≤ 1 - δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1δ]
      nlinarith
    have hre_le : (((1 - δ : ℝ) : ℂ) * zetaD b).re ≤ 1 - δ := (Complex.re_le_norm _).trans hprod
    rw [hwdef, Complex.sub_re, Complex.one_re]; linarith
  have hw_arg : w.arg ≠ π := by
    intro h; have := Complex.arg_eq_pi_iff.mp h; linarith
  have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_re; linarith
  have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by rw [map_neg, map_div₀, map_one, map_ofNat]
  have hcpow : (1 - ((1 - δ : ℝ) : ℂ) * zetaD (-starRingEnd ℂ b)) ^ (-(1 / 2 : ℂ)) =
      starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) := by
    have h1 : 1 - ((1 - δ : ℝ) : ℂ) * zetaD (-starRingEnd ℂ b) = starRingEnd ℂ w := by
      rw [hzeta, hwdef]; simp
    have hc := Complex.cpow_conj w (-(1 / 2 : ℂ)) hw_arg
    rw [h12] at hc
    rw [h1]
    simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) hc).symm
  have hcpow_ne : starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) ≠ 0 := by
    rw [← hcpow, show 1 - ((1 - δ : ℝ) : ℂ) * zetaD (-starRingEnd ℂ b) = starRingEnd ℂ w by rw [hzeta, hwdef]; simp,
      Complex.cpow_def_of_ne_zero (by intro h; exact hw_ne (by simpa using congrArg (starRingEnd ℂ) h))]
    exact Complex.exp_ne_zero _
  have hlhs : D.EeExt δ (-starRingEnd ℂ b) *
        Complex.exp (D.toOuterStripDatum.DeltaPhi δ (-starRingEnd ℂ b) - (3 / 2 : ℂ) * phiY xiStar (-starRingEnd ℂ b)) =
      starRingEnd ℂ (D.EeExt δ b *
        Complex.exp (D.toOuterStripDatum.DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b)) := by
    rw [hEe, hDP, hphi, map_mul, ← Complex.exp_conj]
    congr 2; simp [map_sub, map_mul, map_div₀, map_ofNat]
  rw [hneg]
  apply mul_left_cancel₀ hcpow_ne
  rw [← hcpow, ← hfac2, hlhs, hfac1, map_mul, hcpow]

/-- Auxiliary: `(-conj q)^{-1/2} = i · conj(q^{-1/2})` when `Im q < 0`. -/
private lemma neg_conj_cpow_neg_half {q : ℂ} (hq : q.im < 0) :
    (-starRingEnd ℂ q) ^ (-(1 / 2 : ℂ)) = Complex.I * starRingEnd ℂ (q ^ (-(1 / 2 : ℂ))) := by
  have hqne : q ≠ 0 := fun h => by rw [h, Complex.zero_im] at hq; linarith
  have hnqim : (-starRingEnd ℂ q).im < 0 := by simpa using hq
  have hnqne : -starRingEnd ℂ q ≠ 0 := fun h => by rw [h, Complex.zero_im] at hnqim; linarith
  set z₁ : ℂ := (-starRingEnd ℂ q) ^ (-(1 / 2 : ℂ)) with hz₁
  set z₂ : ℂ := Complex.I * starRingEnd ℂ (q ^ (-(1 / 2 : ℂ))) with hz₂
  have hsq : ∀ w : ℂ, w ≠ 0 → (w ^ (-(1 / 2 : ℂ))) ^ 2 = w⁻¹ := fun w hw => by
    rw [sq, ← Complex.cpow_add _ _ hw]
    norm_num
    rw [Complex.cpow_neg_one]
  have hz_sq : z₁ ^ 2 = z₂ ^ 2 := by
    rw [hz₁, hz₂, hsq _ hnqne, mul_pow, Complex.I_sq, ← map_pow, hsq _ hqne, map_inv₀]
    rw [inv_neg]; ring
  have hquad : ∀ w : ℂ, w.im < 0 → 0 < (w ^ (-(1 / 2 : ℂ))).re ∧ 0 < (w ^ (-(1 / 2 : ℂ))).im := by
    intro w hw
    have hwne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; linarith
    have harg1 : w.arg < 0 := Complex.arg_neg_iff.mpr hw
    have harg2 : -π < w.arg := Complex.neg_pi_lt_arg w
    have hdef : w ^ (-(1 / 2 : ℂ)) = ((‖w‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-(w.arg / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hwne, Complex.log, mul_comm,
        show (-(1 / 2 : ℂ)) * (↑(Real.log ‖w‖) + ↑w.arg * Complex.I) =
          ↑(Real.log ‖w‖ * (-(1 / 2 : ℝ))) + ↑(-(w.arg / 2)) * Complex.I by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hwne)]
    rw [hdef, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_add]
    have hnr : 0 < ‖w‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hwne) _
    have hc : 0 < Real.cos (-(w.arg / 2)) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hs : 0 < Real.sin (-(w.arg / 2)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact ⟨mul_pos hnr hc, mul_pos hnr hs⟩
  have h1 := hquad (-starRingEnd ℂ q) hnqim
  have h2 := hquad q hq
  have hre1 : 0 < z₁.re := h1.1
  have hre2 : 0 < z₂.re := by
    rw [hz₂, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_im]
    linarith [h2.2]
  have hfac : (z₁ - z₂) * (z₁ + z₂) = 0 := by linear_combination hz_sq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith

/-- **The odd part of `ampB0Of D` vanishes at the real saddle** (`a < 0` small, `s_* = √(-a)`). -/
theorem ampB0Of_oddPartI_saddle (D : UpperDatum) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, a < 0 → |a| < ε →
      ampB0Of D (-((√(-a) : ℝ) : ℂ)) (a : ℂ) = ampB0Of D ((√(-a) : ℝ) : ℂ) (a : ℂ) ∧
      oddPartI (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ)) = 0 := by
  obtain ⟨r₁, δ₁, _, _, hr₁, hδ₁, _, _, _, hroot⟩ := regRoot_lip
  obtain ⟨ε₁, _, hε₁, _, hσlip⟩ := exists_sigmaHol_lip
  obtain ⟨reD, hreD, hreD_eq⟩ := ampB0Of_real_edge D
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨εs, hεs, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (saddle_Vs_sq.and ((saddle_psi0SaddleOf_eq D.toOuterTipDatum).and (hta.eventually virXPrime_conj)))
  set r : ℝ := min (min r₁ ε₁) (min reD εs) with hrdef
  have hrpos : 0 < r := lt_min (lt_min hr₁ hε₁) (lt_min hreD hεs)
  refine ⟨min r (r ^ 2), lt_min hrpos (sq_pos_of_pos hrpos), fun a ha0 ha => ?_⟩
  have har : |a| < r := ha.trans_le (min_le_left _ _)
  have har2 : |a| < r ^ 2 := ha.trans_le (min_le_right _ _)
  set s : ℝ := √(-a) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsr : s < r := by
    have : -a < r ^ 2 := by rw [abs_of_neg ha0] at har2; exact har2
    calc s < √(r ^ 2) := Real.sqrt_lt_sqrt (by linarith) this
      _ = r := Real.sqrt_sq hrpos.le
  have haεs : a ∈ ball (0 : ℝ) εs := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact har.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hVs_sad, hpsi_sad, hxc⟩ := hball a haεs
  obtain ⟨v, hv, hV, hFv, hVs_im, hVs_pos, -⟩ := hVs_sad ha0
  have hpsi_eq := hpsi_sad ha0
  obtain ⟨v', -, hV', hB0_pos⟩ := hreD_eq s a (har.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hs0
    (hsr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hvv' : v' = v := Complex.ofReal_injective (hV'.symm.trans hV)
  rw [hvv'] at hB0_pos
  have hx_im : (virXPrime (a : ℂ)).im = 0 := by
    rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hxc.symm
  have hx_eq : virXPrime (a : ℂ) = (edgeF v : ℂ) := Complex.ext hFv.symm hx_im
  have hy_eq : yOfX (virXPrime (a : ℂ)).re = lowerY (edgeF v) := by rw [← hFv]; rfl
  rw [hy_eq] at hpsi_eq
  -- Step 1: `ampB0Of D s a` is real!
  have hB0_im : (ampB0Of D (s : ℂ) (a : ℂ)).im = 0 := by
    rw [hB0_pos, hx_eq]
    have hexp_cancel : Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) *
        Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      have harg0 : Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ) +
          -(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ)) = 0 := by
        rw [show Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ) =
          Complex.I * ((s : ℂ) * psi0SaddleOf D.toOuterTipDatum (a : ℂ)) by ring, hpsi_eq]
        ring
      rw [harg0, Complex.exp_zero]
    have hVs_c : deriv (fun t => virV t (a : ℂ)) (s : ℂ) =
        ((deriv (fun t => virV t (a : ℂ)) (s : ℂ)).re : ℂ) := Complex.ext rfl hVs_im
    have hFv_pos : 0 < edgeF v := by
      have hy := lowerY_edgeF_mem hv; have := xOf_pos hy; rwa [(edge_chart_real hv).2.1] at this
    have hFv_ne : (edgeF v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFv_pos.ne'
    have hpow_c : (1 / (edgeF v : ℂ)) ^ (D.prob.w - 1) * (edgeF v : ℂ) ^ (D.prob.w - 1) = 1 := by
      rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hFv_ne)]
    set R : ℝ := 4 * (1 - lowerY (edgeF v) ^ 2) / (1 + lowerY (edgeF v) ^ 2) ^ 2 *
      √(edgeF v * edgeF' v) / (lowerY (edgeF v) * D.Wslit (lowerY (edgeF v)))
    have hprod : (1 / (edgeF v : ℂ)) ^ (D.prob.w - 1) * (((edgeF v ^ (D.prob.w - 1) * R : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) * ((√s : ℝ) : ℂ) *
        deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
        Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))) =
        ((R * √s * (deriv (fun t => virV t (a : ℂ)) (s : ℂ)).re : ℝ) : ℂ) := by
      rw [hVs_c]; push_cast
      calc (1 / (edgeF v : ℂ)) ^ (D.prob.w - 1) * ((edgeF v : ℂ) ^ (D.prob.w - 1) * (R : ℂ)) *
            Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) * (√s : ℂ) *
            ((deriv (fun t => virV t (a : ℂ)) (s : ℂ)).re : ℂ) *
            Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ)))
          = ((1 / (edgeF v : ℂ)) ^ (D.prob.w - 1) * (edgeF v : ℂ) ^ (D.prob.w - 1)) *
            (Complex.exp (Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ)) *
              Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ)))) *
            ((R : ℂ) * (√s : ℂ) * ((deriv (fun t => virV t (a : ℂ)) (s : ℂ)).re : ℂ)) := by ring
        _ = (R : ℂ) * (√s : ℂ) * ((deriv (fun t => virV t (a : ℂ)) (s : ℂ)).re : ℂ) := by
            rw [hpow_c, hexp_cancel, one_mul, one_mul]
    rw [hprod, Complex.ofReal_im]
  -- Step 2: `ampB0Of D (-s) a = conj (ampB0Of D s a)`
  have hsn : ‖(s : ℂ)‖ < r₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hsr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have han : ‖(a : ℂ)‖ < r₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact har.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨-, hqim_le, -, -, hq_pos, -, -⟩ := hroot 0 le_rfl hδ₁ (s : ℂ) (a : ℂ) hsn han
  obtain ⟨-, -, -, -, hq_neg, -, -⟩ := hroot 0 le_rfl hδ₁ (-(s : ℂ)) (a : ℂ) (by rwa [norm_neg]) han
  obtain ⟨hσ0, -⟩ := hσlip (a : ℂ) 0 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact har.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (by simpa using hε₁)
  have e0 : (((0 / (2 - 0) : ℝ)) : ℂ) = 0 := by simp
  rw [e0, hσ0, zero_mul, add_zero] at hq_pos hq_neg
  simp only [sub_zero, Complex.ofReal_one, one_mul] at hq_pos hq_neg
  have hQ_neg : regQ 0 (-(s : ℂ)) (a : ℂ) = -starRingEnd ℂ (regQ 0 (s : ℂ) (a : ℂ)) := by
    have hVneg : virV (-(s : ℂ)) (a : ℂ) = -(v : ℂ) := by rw [virV_neg, hV]
    have hZ1 : zetaDRefl (virV (s : ℂ) (a : ℂ)) = starRingEnd ℂ (zetaD ((v : ℂ) + Complex.I / 2)) := by
      rw [hV]; unfold zetaDRefl; rw [Complex.conj_ofReal]
    have hZ2 : zetaDRefl (virV (-(s : ℂ)) (a : ℂ)) = zetaD ((v : ℂ) + Complex.I / 2) := by
      rw [hVneg]; unfold zetaDRefl
      have hconj : starRingEnd ℂ (-(v : ℂ)) = -(v : ℂ) := by simp
      rw [hconj, zetaD_edge_neg v, Complex.conj_conj]
    rw [hZ1] at hq_pos
    rw [hZ2] at hq_neg
    have hconj_pos := congrArg (starRingEnd ℂ) hq_pos
    simp only [map_mul, Complex.conj_ofReal, map_sub, map_one, Complex.conj_conj] at hconj_pos
    have hmul : (-(s : ℂ)) * regQ 0 (-(s : ℂ)) (a : ℂ) = (-(s : ℂ)) * (-starRingEnd ℂ (regQ 0 (s : ℂ) (a : ℂ))) := by
      rw [← hq_neg, hconj_pos]; ring
    exact mul_left_cancel₀ (neg_ne_zero.mpr hsne) hmul
  have hR_neg : regR 0 (-(s : ℂ)) (a : ℂ) = Complex.I * starRingEnd ℂ (regR 0 (s : ℂ) (a : ℂ)) := by
    unfold regR
    rw [hQ_neg]
    exact neg_conj_cpow_neg_half (by linarith only [hqim_le, regKappa_pos])
  have hS_neg : starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix (starRingEnd ℂ (virV (-(s : ℂ)) (a : ℂ)) + Complex.I / 2)) =
      (-Complex.I) * smoothAmp0OfFields D.prob.w D.ampFix ((v : ℂ) + Complex.I / 2) := by
    rw [virV_neg, hV]
    have hconj : starRingEnd ℂ (-(v : ℂ)) = -(v : ℂ) := by simp
    rw [hconj]
    set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
    have hnegb : -(v : ℂ) + Complex.I / 2 = -starRingEnd ℂ b := by
      apply Complex.ext <;> simp [hbdef, Complex.div_ofNat]
    have hsm : smoothAmp0OfFields D.prob.w D.ampFix (-(v : ℂ) + Complex.I / 2) =
        Complex.I * starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix b) := by
      unfold smoothAmp0OfFields
      have h1 : D.ampFix (-(v : ℂ) + Complex.I / 2) = starRingEnd ℂ (D.ampFix b) := ampFixOf_edge_neg D v
      have h2 : (-Complex.I * (-(v : ℂ) + Complex.I / 2)) ^ (D.prob.w - 1) =
          starRingEnd ℂ ((-Complex.I * b) ^ (D.prob.w - 1)) := by
        rw [hnegb, map_pow, map_mul, map_neg, Complex.conj_I]; ring
      have h3 : (-(v : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) = Complex.I * starRingEnd ℂ (b ^ (1 / 2 : ℂ)) := by
        rw [hnegb]; exact neg_conj_cpow_half (by simp [hbdef])
      rw [h1, h2, h3, map_mul, map_mul]; ring
    rw [hsm, map_mul, Complex.conj_I, Complex.conj_conj]
  have hRS_neg : regR 0 (-(s : ℂ)) (a : ℂ) *
      starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix (starRingEnd ℂ (virV (-(s : ℂ)) (a : ℂ)) + Complex.I / 2)) =
      starRingEnd ℂ (regR 0 (s : ℂ) (a : ℂ) *
        starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix (starRingEnd ℂ (virV (s : ℂ) (a : ℂ)) + Complex.I / 2))) := by
    rw [hR_neg, hS_neg, hV, Complex.conj_ofReal, map_mul, Complex.conj_conj]
    calc Complex.I * starRingEnd ℂ (regR 0 (s : ℂ) (a : ℂ)) *
          (-Complex.I * smoothAmp0OfFields D.prob.w D.ampFix ((v : ℂ) + Complex.I / 2))
        = -(Complex.I ^ 2) * (starRingEnd ℂ (regR 0 (s : ℂ) (a : ℂ)) *
            smoothAmp0OfFields D.prob.w D.ampFix ((v : ℂ) + Complex.I / 2)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hX_conj : (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) =
      starRingEnd ℂ ((1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1)) := by
    rw [hx_eq, map_pow, map_div₀, map_one, Complex.conj_ofReal]
  have hD_conj : deriv (fun t => virV t (a : ℂ)) (-(s : ℂ)) =
      starRingEnd ℂ (deriv (fun t => virV t (a : ℂ)) (s : ℂ)) := by
    rw [deriv_virV_neg]; exact (Complex.conj_eq_iff_im.mpr hVs_im).symm
  have hE_conj : Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (-(s : ℂ)))) =
      starRingEnd ℂ (Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ)))) := by
    rw [← Complex.exp_conj]
    congr 1
    have h1 : Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ) =
        Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ) := by
      rw [show Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ) =
        Complex.I * ((s : ℂ) * psi0SaddleOf D.toOuterTipDatum (a : ℂ)) by ring, hpsi_eq]
    have h2 : -(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (-(s : ℂ))) =
        Complex.I * (D.thetaOut (lowerY (edgeF v)) : ℂ) := by
      rw [show -(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (-(s : ℂ))) =
        Complex.I * ((s : ℂ) * psi0SaddleOf D.toOuterTipDatum (a : ℂ)) by ring, hpsi_eq]
    rw [h1, h2]
    simp
  have hneg_eq : ampB0Of D (-(s : ℂ)) (a : ℂ) = ampB0Of D (s : ℂ) (a : ℂ) := by
    have hconj_all : ampB0Of D (-(s : ℂ)) (a : ℂ) = starRingEnd ℂ (ampB0Of D (s : ℂ) (a : ℂ)) := by
      change (1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) * regR 0 (-(s : ℂ)) (a : ℂ) *
        starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix (starRingEnd ℂ (virV (-(s : ℂ)) (a : ℂ)) + Complex.I / 2)) *
        deriv (fun t => virV t (a : ℂ)) (-(s : ℂ)) *
        Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (-(s : ℂ)))) =
        starRingEnd ℂ ((1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1) * regR 0 (s : ℂ) (a : ℂ) *
          starRingEnd ℂ (smoothAmp0OfFields D.prob.w D.ampFix (starRingEnd ℂ (virV (s : ℂ) (a : ℂ)) + Complex.I / 2)) *
          deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
          Complex.exp (-(Complex.I * psi0SaddleOf D.toOuterTipDatum (a : ℂ) * (s : ℂ))))
      rw [mul_assoc ((1 / virXPrime (a : ℂ)) ^ (D.prob.w - 1)), hRS_neg, hD_conj, hE_conj]
      nth_rw 1 [hX_conj]
      simp only [map_mul]
      ring
    rw [hconj_all, Complex.conj_eq_iff_im.mpr hB0_im]
  refine ⟨hneg_eq, ?_⟩
  have hq : -(a : ℂ) = (s : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hsdef, Real.sq_sqrt (by linarith)]; push_cast; ring
  unfold oddPartI
  rw [hq, oddPart_sq, oddKernel_of_ne _ hsne, hneg_eq, sub_self, zero_div, mul_zero]

/-! ### 5. Holomorphy of `gammaFunOf D`, `gamma1FunOf D` and `C¹` extensions of `C_pre`, `B_1` -/

/-- The conclusion of `gammaFunOf_holo_of D` at fixed parameters. -/
def GammaOfHoloAt (D : UpperDatum) (r δ₀ k₀ C : ℝ) : Prop :=
  ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      DifferentiableOn ℂ (gammaFunOf D δ k c F ψt) (ball (0 : ℂ) (gammaRad r)) ∧
      ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gammaFunOf D δ k c F ψt a‖ ≤ C * Real.exp (M + Ψ * r)

/-- The conclusion of `gamma1FunOf_holo_of D` at fixed parameters. -/
def Gamma1OfHoloAt (D : UpperDatum) (r δ₀ k₀ C : ℝ) : Prop :=
  ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      DifferentiableOn ℂ (gamma1FunOf D δ k c F ψt) (ball (0 : ℂ) (gammaRad r)) ∧
      ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gamma1FunOf D δ k c F ψt a‖ ≤ C * Real.exp (M + Ψ * r) / (r / 2)

theorem gammaFunOf_holo_of {D : UpperDatum} {r δ₀ k₀ C : ℝ} (hr : 0 < r)
    (hsm : AmpBOfSmoothAt D r δ₀ k₀ C) : GammaOfHoloAt D r δ₀ k₀ C := by
  intro δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨc' : Ψ / c ≤ ra := by rw [div_le_iff₀ hc]; linarith
  have hr_a : ∀ a ∈ ball (0 : ℂ) ra, a ∈ ball (0 : ℂ) r := fun a ha => ball_subset_ball (by linarith) ha
  have hq : ∀ a ∈ ball (0 : ℂ) ra, ‖-(a + ψt a / (c : ℂ))‖ < ρ ^ 2 := by
    intro a ha
    have ha' : ‖a‖ < ra := mem_ball_zero_iff.mp ha
    have h1 : ‖ψt a / (c : ℂ)‖ ≤ ra := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      exact (div_le_div_of_nonneg_right (hψb a (hr_a a ha)) hc.le).trans hΨc'
    calc ‖-(a + ψt a / (c : ℂ))‖ = ‖a + ψt a / (c : ℂ)‖ := norm_neg _
      _ ≤ ‖a‖ + ‖ψt a / (c : ℂ)‖ := norm_add_le _ _
      _ < ra + ra := add_lt_add_of_lt_of_le ha' h1
      _ ≤ ρ ^ 2 := by rw [hρ]; nlinarith only [hra32]
  have hHd : ∀ a ∈ ball (0 : ℂ) ra, DifferentiableOn ℂ (fun s => ampBOf D δ k F ψt s a) (ball (0 : ℂ) r) := by
    intro a ha s hs
    have h := (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb s a (mem_ball_zero_iff.mp hs)
      (mem_ball_zero_iff.mp (hr_a a ha))).2
    exact (ampBOf_diffAt_s h).differentiableWithinAt
  refine ⟨?_, ?_⟩
  · intro a₀ ha₀
    have hq₀ := hq a₀ ha₀
    have hVcd : ContDiffAt ℂ 1 (fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampBOf D δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
        (-(a₀ + ψt a₀ / (c : ℂ)), a₀) := by
      refine contDiffAt_cauchyEvenP (H := fun p : ℂ × ℂ => ampBOf D δ k F ψt p.1 p.2) hρ0 hq₀ fun t => ?_
      exact (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb (cpt ρ (t : ℂ)) a₀
        (by rw [norm_cpt ρ hρ0.le]; exact hρr) (mem_ball_zero_iff.mp (hr_a a₀ ha₀))).2
    have hψ₀ : DifferentiableAt ℂ ψt a₀ := hψd.differentiableAt (isOpen_ball.mem_nhds (hr_a a₀ ha₀))
    have hqd : DifferentiableAt ℂ (fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ :=
      (((differentiableAt_id.add (hψ₀.div_const _)).neg).prodMk differentiableAt_id)
    have hcomp := DifferentiableAt.comp (g := fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampBOf D δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
      (f := fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ (hVcd.differentiableAt (by simp)) hqd
    refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds ha₀] with a ha
    unfold gammaFunOf
    rw [← cauchyEven_eq hρ0 hρr (hHd a ha) (hq a ha)]
    rfl
  · intro a ha
    have hM : ∀ w ∈ ball (0 : ℂ) ρ, ‖ampBOf D δ k F ψt w a‖ ≤ C * Real.exp (M + Ψ * r) := fun w hw =>
      (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb w a
        (lt_trans (mem_ball_zero_iff.mp hw) hρr) (mem_ball_zero_iff.mp (hr_a a ha))).1
    exact norm_evenPart_le hρ0 hM (mem_ball_zero_iff.mpr (hq a ha))

theorem gamma1FunOf_holo_of {D : UpperDatum} {r δ₀ k₀ C : ℝ} (hr : 0 < r)
    (hsm : AmpBOfSmoothAt D r δ₀ k₀ C) : Gamma1OfHoloAt D r δ₀ k₀ C := by
  intro δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨc' : Ψ / c ≤ ra := by rw [div_le_iff₀ hc]; linarith
  have hr_a : ∀ a ∈ ball (0 : ℂ) ra, a ∈ ball (0 : ℂ) r := fun a ha => ball_subset_ball (by linarith) ha
  have hq : ∀ a ∈ ball (0 : ℂ) ra, ‖-(a + ψt a / (c : ℂ))‖ < ρ ^ 2 := by
    intro a ha
    have ha' : ‖a‖ < ra := mem_ball_zero_iff.mp ha
    have h1 : ‖ψt a / (c : ℂ)‖ ≤ ra := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      exact (div_le_div_of_nonneg_right (hψb a (hr_a a ha)) hc.le).trans hΨc'
    calc ‖-(a + ψt a / (c : ℂ))‖ = ‖a + ψt a / (c : ℂ)‖ := norm_neg _
      _ ≤ ‖a‖ + ‖ψt a / (c : ℂ)‖ := norm_add_le _ _
      _ < ra + ra := add_lt_add_of_lt_of_le ha' h1
      _ ≤ ρ ^ 2 := by rw [hρ]; nlinarith only [hra32]
  have hHd : ∀ a ∈ ball (0 : ℂ) ra, DifferentiableOn ℂ (fun s => ampBOf D δ k F ψt s a) (ball (0 : ℂ) r) := by
    intro a ha s hs
    have h := (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb s a (mem_ball_zero_iff.mp hs)
      (mem_ball_zero_iff.mp (hr_a a ha))).2
    exact (ampBOf_diffAt_s h).differentiableWithinAt
  refine ⟨?_, ?_⟩
  · intro a₀ ha₀
    have hq₀ := hq a₀ ha₀
    have hVcd : ContDiffAt ℂ 1 (fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampBOf D δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
        (-(a₀ + ψt a₀ / (c : ℂ)), a₀) := by
      refine contDiffAt_cauchyOddP (H := fun p : ℂ × ℂ => ampBOf D δ k F ψt p.1 p.2) hρ0 hq₀ fun t => ?_
      exact (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb (cpt ρ (t : ℂ)) a₀
        (by rw [norm_cpt ρ hρ0.le]; exact hρr) (mem_ball_zero_iff.mp (hr_a a₀ ha₀))).2
    have hψ₀ : DifferentiableAt ℂ ψt a₀ := hψd.differentiableAt (isOpen_ball.mem_nhds (hr_a a₀ ha₀))
    have hqd : DifferentiableAt ℂ (fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ :=
      (((differentiableAt_id.add (hψ₀.div_const _)).neg).prodMk differentiableAt_id)
    have hcomp := DifferentiableAt.comp (g := fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampBOf D δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
      (f := fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ (hVcd.differentiableAt (by simp)) hqd
    refine ((hcomp.const_mul (-Complex.I)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds ha₀] with a ha
    unfold gamma1FunOf oddPartI
    rw [← cauchyOdd_eq hρ0 hρr (hHd a ha) (hq a ha)]
    rfl
  · intro a ha
    have hMr : ∀ w ∈ ball (0 : ℂ) r, ‖ampBOf D δ k F ψt w a‖ ≤ C * Real.exp (M + Ψ * r) := fun w hw =>
      (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb w a (mem_ball_zero_iff.mp hw)
        (mem_ball_zero_iff.mp (hr_a a ha))).1
    exact norm_oddPartI_le hρ0 hρr (hHd a ha) hMr (hq a ha).le

/-- **`C_pre` is `C¹` near the tip with bounded derivative**, over any `D : UpperDatum`. -/
theorem upperCpre_smooth_of_D {D : UpperDatum} {r δ₀ k₀ C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hγ : GammaOfHoloAt D r δ₀ k₀ C) :
    ∃ rx C₀ : ℝ, 0 < rx ∧ 0 < C₀ ∧
      ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 < c → Ψ ≤ c * gammaRad r →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
        ∀ x : ℝ, |x - xiStar| < rx →
          ContDiffAt ℝ 1 (cpreExpOf D δ k c F ψt) x ∧
            |deriv (cpreExpOf D δ k c F ψt) x| ≤ C₀ * Real.exp (M + Ψ * r) := by
  obtain ⟨rt, κ, a₁, hrt, hκ, -, htip⟩ := upperTip_chart
  obtain ⟨H₁, H₂, hH₁, hH₂, hHb⟩ := cpreScale_bounds
  have hξ := xiStar_pos
  have hra := gammaRad_pos hr
  set ra : ℝ := gammaRad r with hradef
  refine ⟨min (min rt (κ * (ra / 2))) (xiStar / 2), C * (H₂ + 2 * H₁ / (ra * κ)) + 1,
    lt_min (lt_min hrt (by positivity)) (by positivity), by positivity, ?_⟩
  intro δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb x hx
  obtain ⟨hΓd, hΓb⟩ := hγ δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb
  have hxrt : |x - xiStar| < rt := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
  have hxκ : |x - xiStar| < κ * (ra / 2) := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
  have hxξ : |x - xiStar| < xiStar / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨-, h4, -, -, hcdA, hdA, -⟩ := htip x hxrt
  have hxI : x ∈ Icc (xiStar / 2) (3 * xiStar / 2) := by rw [abs_lt] at hxξ; exact ⟨by linarith, by linarith⟩
  have hx0 : 0 < x := by linarith [hxI.1]
  have ha_small : |aOfX x| < ra / 2 := by
    by_contra hcon; push Not at hcon; nlinarith only [h4, hxκ, hcon, hκ]
  have haball : ((aOfX x : ℝ) : ℂ) ∈ ball (0 : ℂ) ra := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hasm : ‖((aOfX x : ℝ) : ℂ)‖ < ra / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha_small
  have hΓan : AnalyticAt ℂ (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ) :=
    (hΓd.analyticOnNhd isOpen_ball) _ haball
  have hΓcd : ContDiffAt ℂ 1 (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ) := hΓan.contDiffAt
  have hgcd : ContDiffAt ℝ 1 (fun a : ℝ => (gammaFunOf D δ k c F ψt (a : ℂ)).re) (aOfX x) := by
    have h1 : ContDiffAt ℝ 1 (gammaFunOf D δ k c F ψt) ((fun a : ℝ => (a : ℂ)) (aOfX x)) := by
      simpa using hΓcd.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (fun a : ℝ => gammaFunOf D δ k c F ψt (a : ℂ)) (aOfX x) :=
      h1.comp (aOfX x) Complex.ofRealCLM.contDiff.contDiffAt
    exact Complex.reCLM.contDiff.contDiffAt.comp (aOfX x) h2
  have hGcd : ContDiffAt ℝ 1 (fun y : ℝ => (gammaFunOf D δ k c F ψt ((aOfX y : ℝ) : ℂ)).re) x :=
    ContDiffAt.comp (g := fun a : ℝ => (gammaFunOf D δ k c F ψt (a : ℂ)).re) (f := aOfX) x hgcd hcdA
  have hcd : ContDiffAt ℝ 1 (cpreExpOf D δ k c F ψt) x := (contDiffAt_cpreScale hx0).mul hGcd
  refine ⟨hcd, ?_⟩
  have hΓder : HasDerivAt (gammaFunOf D δ k c F ψt) (deriv (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ))
      ((aOfX x : ℝ) : ℂ) := hΓan.differentiableAt.hasDerivAt
  have hgder : HasDerivAt (fun a : ℝ => (gammaFunOf D δ k c F ψt (a : ℂ)).re)
      (deriv (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re (aOfX x) := hΓder.real_of_complex
  have hAder : HasDerivAt aOfX (deriv aOfX x) x := (hcdA.differentiableAt (by simp)).hasDerivAt
  have hGder := hgder.comp x hAder
  have hSder : HasDerivAt cpreScale (deriv cpreScale x) x :=
    ((contDiffAt_cpreScale hx0).differentiableAt (by simp)).hasDerivAt
  have hPd : deriv (cpreExpOf D δ k c F ψt) x = deriv cpreScale x * (gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re +
      cpreScale x * ((deriv (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re * deriv aOfX x) := (hSder.mul hGder).deriv
  rw [hPd]
  have hBγ : ‖gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)‖ ≤ C * Real.exp (M + Ψ * r) := hΓb _ haball
  have hBγ' : ‖deriv (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ)‖ ≤ C * Real.exp (M + Ψ * r) / (ra / 2) :=
    norm_deriv_le_of_holo hra hΓd hΓb hasm
  obtain ⟨hs1, hs2⟩ := hHb x hxI
  set E : ℝ := Real.exp (M + Ψ * r) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hre1 : |(gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re| ≤ C * E := (Complex.abs_re_le_norm _).trans hBγ
  have hre2 : |(deriv (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re| ≤ C * E / (ra / 2) :=
    (Complex.abs_re_le_norm _).trans hBγ'
  have hdA' : |deriv aOfX x| ≤ 1 / κ := hdA
  calc |deriv cpreScale x * (gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re +
        cpreScale x * ((deriv (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re * deriv aOfX x)|
      ≤ |deriv cpreScale x| * |(gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re| +
        |cpreScale x| * (|(deriv (gammaFunOf D δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re| * |deriv aOfX x|) := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul]
    _ ≤ H₂ * (C * E) + H₁ * (C * E / (ra / 2) * (1 / κ)) := by gcongr
    _ = C * E * (H₂ + 2 * H₁ / (ra * κ)) := by field_simp
    _ ≤ (C * (H₂ + 2 * H₁ / (ra * κ)) + 1) * E := by nlinarith only [hE0]

/-- **`C¹` extension of `B_1`** over any `D : UpperDatum`. -/
theorem upperB1_global_of_D {D : UpperDatum} {r δ₀ k₀ C : ℝ} (hr : 0 < r)
    (hγ : Gamma1OfHoloAt D r δ₀ k₀ C) :
    ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
        ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1ExpOf D δ k c F ψt) ∧
          ∀ a ∈ Icc (-A) A, |B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) ∧
            |deriv B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) / (gammaRad r / 2) := by
  intro δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb A hA hAr
  obtain ⟨hΓd, hΓb⟩ := hγ δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  set Bm : ℝ := C * Real.exp (M + Ψ * r) / (r / 2) with hBm
  have hcd : ∀ a : ℝ, |a - 0| < ra / 2 → ContDiffAt ℝ 1 (b1ExpOf D δ k c F ψt) a := by
    intro a ha
    have ha' : |a| < ra / 2 := by simpa using ha
    have hmem : (a : ℂ) ∈ ball (0 : ℂ) ra := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have han : AnalyticAt ℂ (gamma1FunOf D δ k c F ψt) (a : ℂ) := (hΓd.analyticOnNhd isOpen_ball) _ hmem
    have h1 : ContDiffAt ℝ 1 (gamma1FunOf D δ k c F ψt) ((fun a : ℝ => (a : ℂ)) a) := by
      simpa using han.contDiffAt.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (fun a : ℝ => gamma1FunOf D δ k c F ψt (a : ℂ)) a :=
      h1.comp a Complex.ofRealCLM.contDiff.contDiffAt
    exact Complex.reCLM.contDiff.contDiffAt.comp a h2
  obtain ⟨g, hg, hgf⟩ := FormalResearch.Analysis.exists_contDiff_extend (n := 1) (f := b1ExpOf D δ k c F ψt) (c := 0)
    (ρ := ra / 2) (by positivity) hcd (by linarith) (by linarith : -A ≤ A) (by linarith)
  refine ⟨g, hg, hgf, fun a ha => ?_⟩
  have haA : |a| ≤ A := abs_le.mpr ⟨ha.1, ha.2⟩
  have ha' : |a| < ra / 2 := lt_of_le_of_lt haA hAr
  have hmem : (a : ℂ) ∈ ball (0 : ℂ) ra := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hgx : g a = b1ExpOf D δ k c F ψt a := (hgf a ha).eq_of_nhds
  have hasm : ‖(a : ℂ)‖ < ra / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha'
  refine ⟨?_, ?_⟩
  · rw [hgx]; exact (Complex.abs_re_le_norm _).trans (hΓb _ hmem)
  · rw [(hgf a ha).deriv_eq]
    have hder : ‖deriv (gamma1FunOf D δ k c F ψt) (a : ℂ)‖ ≤ Bm / (ra / 2) :=
      norm_deriv_le_of_holo hra0 hΓd hΓb hasm
    have hhas : HasDerivAt (gamma1FunOf D δ k c F ψt) (deriv (gamma1FunOf D δ k c F ψt) (a : ℂ)) (a : ℂ) :=
      (hΓd.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have hre : HasDerivAt (b1ExpOf D δ k c F ψt) (deriv (gamma1FunOf D δ k c F ψt) (a : ℂ)).re a :=
      hhas.real_of_complex
    rw [hre.deriv]
    exact (Complex.abs_re_le_norm _).trans hder

/-! ### 6. The holomorphic phase `ψ̃` from `E0Of D` -/

/-- `ψ^up_δ^{(D)}(a) = -K Ψ_δ^{(D)}(-a / K)` for `a < 0` small (`K = 2^{2/3} β_tip`). -/
theorem psiUpOf_eq_psiDeltaOf (D : OuterTipDatum) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ δ a : ℝ, -a₁ < a → a < 0 →
      psiUpOf D.toOuterStripDatum δ a = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) *
        psiDeltaOf D δ (-a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)) := by
  obtain ⟨Y, hY, hev⟩ := saddle_phase_data
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp (hev.and virV_saddle_real)
  refine ⟨ε, hε, fun δ a haε ha => ?_⟩
  have hsa : dist a 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨haε, by linarith⟩
  obtain ⟨h1, h2⟩ := H hsa
  obtain ⟨v, hv0, hx, -, -⟩ := h1 ha
  obtain ⟨-, -, -, htau⟩ := h2 ha
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hK
  have hKpos : 0 < K := by have := betaTip_pos; positivity
  set x : ℝ := (virXPrime (a : ℂ)).re with hxdef
  have hxξ : xiStar < x := by
    rw [hx, ← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv0.le hv0
  have hτ : tauPhase x = -a / K := htau
  have hτpos : 0 < -a / K := div_pos (by linarith) hKpos
  have hlt : langerTau x = -a / K := by rw [langerTau_eq_tauPhase hxξ.le, hτ]
  have hinv : langerTauInv (-a / K) = x := by rw [← hlt]; exact langerTauInv_langerTau hxξ.le
  have hpsi : psiDeltaOf D δ (-a / K) = D.toOuterStripDatum.dphi δ x / (3 * π * kTip * √(-a / K)) := by
    unfold psiDeltaOf; simp only [hτpos, ↓reduceIte, hinv]
  rw [hpsi]
  have hKK : K * √K = 3 * π * kTip := tipScale_mul_sqrt
  have hsq : √(-a) = √K * √(-a / K) := by rw [← Real.sqrt_mul hKpos.le]; congr 1; field_simp
  have hs : 0 < √(-a / K) := Real.sqrt_pos.mpr hτpos
  have hsK : 0 < √K := Real.sqrt_pos.mpr hKpos
  unfold psiUpOf
  rw [hsq, ← hKK]
  field_simp
  rfl

/-- **The holomorphic phase `ψ̃` from `E0Of D`.** -/
theorem psiTildeOf_of_E0Of (D : OuterTipDatum) (h0 : E0Of D) :
    ∃ K Ψ' α rE : ℝ, 0 < K ∧ 0 ≤ Ψ' ∧ 0 < α ∧ 0 < rE ∧ α ≤ rE ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ ψt : ℂ → ℂ, DifferentiableOn ℂ ψt (ball (0 : ℂ) rE) ∧
        (∀ a ∈ ball (0 : ℂ) rE, ‖ψt a‖ ≤ Ψ') ∧
        (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ)) ∧
        ∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ) := by
  obtain ⟨-, τ0, C, hτ0, hC, hΨ⟩ := h0
  obtain ⟨a₁, ha₁, hup⟩ := psiUpOf_eq_psiDeltaOf D
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hKdef
  have hK : 0 < K := by have := betaTip_pos; positivity
  refine ⟨K, K * C, min a₁ (K * τ0), K * τ0, hK, by positivity, lt_min ha₁ (by positivity), by positivity,
    min_le_right _ _, fun δ hδ hδ4 => ?_⟩
  obtain ⟨⟨Ψc, hd, hreal, hb, -⟩, -⟩ := hΨ δ hδ hδ4
  obtain ⟨hψd, hψb⟩ := psiTilde_holo hK hd hb
  refine ⟨psiTilde K Ψc, hψd, hψb, ?_, ?_⟩
  · intro a ha haα
    have haK : |a| < K * τ0 := haα.trans_le (min_le_right _ _)
    have ha1 : -a₁ < a := by have := haα.trans_le (min_le_left _ _); rw [abs_lt] at this; exact this.1
    have hτ : |-a / K| < τ0 := by rw [abs_div, abs_neg, abs_of_pos hK, div_lt_iff₀ hK]; linarith
    unfold psiTilde
    have h1 : -(a : ℂ) / (K : ℂ) = ((-a / K : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hreal _ hτ, hup δ a ha1 ha]
    push_cast; ring
  · refine ⟨-K * psiDeltaOf D δ 0, ?_⟩
    unfold psiTilde
    have h1 : -(0 : ℂ) / (K : ℂ) = ((0 : ℝ) : ℂ) := by simp
    rw [h1, hreal 0 (by rw [abs_zero]; exact hτ0)]
    push_cast; ring

/-- Identity theorem: any holomorphic `ψt` matching `psiUpOf D δ` on `(-α, 0)` equals `psiTilde K Ψc`
on their common disc. -/
lemma eq_psiTildeOf_of_agree (D : OuterTipDatum) {K rE α δ τ0 : ℝ} (hK : K = (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)
    (hrE : 0 < rE) (hα : 0 < α) (hτ0 : 0 < τ0) {ψt Ψc : ℂ → ℂ}
    (hψd : DifferentiableOn ℂ ψt (ball (0 : ℂ) rE))
    (hψneg : ∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ))
    (hΨd : DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0))
    (hΨreal : ∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDeltaOf D δ τ : ℂ)) :
    ∀ a ∈ ball (0 : ℂ) (min rE (K * τ0)), ψt a = psiTilde K Ψc a := by
  obtain ⟨a₁, ha₁, hup⟩ := psiUpOf_eq_psiDeltaOf D
  have hKpos : 0 < K := by rw [hK]; have := betaTip_pos; positivity
  set R : ℝ := min rE (K * τ0) with hRdef
  have hR : 0 < R := lt_min hrE (mul_pos hKpos hτ0)
  have hd2 : DifferentiableOn ℂ (psiTilde K Ψc) (ball (0 : ℂ) (K * τ0)) := fun a ha => by
    have hmem : -a / (K : ℂ) ∈ ball (0 : ℂ) τ0 := by
      rw [mem_ball_zero_iff] at ha ⊢
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hKpos.le, div_lt_iff₀ hKpos]; linarith
    have h1 := hΨd.differentiableAt (isOpen_ball.mem_nhds hmem)
    exact ((differentiableAt_const _).mul (h1.comp a ((differentiableAt_id.neg).div_const _))).differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun a => ψt a - psiTilde K Ψc a) (ball (0 : ℂ) R) :=
    ((hψd.mono (ball_subset_ball (min_le_left _ _))).sub
      (hd2.mono (ball_subset_ball (min_le_right _ _)))).analyticOnNhd isOpen_ball
  set ε : ℝ := min (min α a₁) R with hεdef
  have hε : 0 < ε := lt_min (lt_min hα ha₁) hR
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ψt z - psiTilde K Ψc z = 0 := by
    have hmap : Tendsto (fun t : ℝ => ((-t : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => ((-t : ℝ) : ℂ)) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht.ne')
    refine hmap.frequently ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ψt ((-t : ℝ) : ℂ) - psiTilde K Ψc ((-t : ℝ) : ℂ) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      have ht0 : -t < 0 := by linarith [ht.1]
      have htα : |-t| < α := by rw [abs_neg, abs_of_pos ht.1]; exact ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hta1 : -a₁ < -t := by have := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)); linarith
      have htK : |-(-t) / K| < τ0 := by
        rw [neg_neg, abs_div, abs_of_pos ht.1, abs_of_pos hKpos, div_lt_iff₀ hKpos]
        exact (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans_eq (mul_comm _ _)
      rw [hψneg (-t) ht0 htα, hup δ (-t) hta1 ht0]
      unfold psiTilde
      have h1 : -((-t : ℝ) : ℂ) / (K : ℂ) = ((-(-t) / K : ℝ) : ℂ) := by push_cast; ring
      rw [h1, hΨreal _ htK, ← hK]
      push_cast; ring
    exact hev.frequently
  intro a ha
  exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) hfreq ha)

end FormalResearch.ModularBootstrap.FiveTerm

