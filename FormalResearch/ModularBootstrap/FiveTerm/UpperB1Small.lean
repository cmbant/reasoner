module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpOdd
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB1Global
public import FormalResearch.Analysis.ContDiffExtend

/-!
# `|B_1| + |B_1'| ≤ C(δ + 1/k + M + ε_ψ + 1/c)` for `B_1(a) = B_odd(-â; a)` (`E4`; TeX line 971, `cts:regI-vdC`)

`Γ_1(a) = oddPartI (ampB · a)(-â)`, `â = a + ψ(a)/c` (`gamma1Fun`).  Three inputs:

1. Lemma BC (`ampB_close_ampB0`): `‖ampB - ampB0‖ ≤ C (δ + 1/k + M + ε_ψ)` on the polydisc, hence (linearity of `oddPartI`,
   `norm_oddPartI_le`) `‖Õ_B(q; a) - Õ_0(q; a)‖ ≤ C (δ + 1/k + M + ε_ψ)/(r/2)`;
2. `Õ_0(-a; a) = 0` for complex `a` (`ampB0_oddPartI_zero`) and the divided-difference Lipschitz bound (`divQ`) for `Õ_0(·; a)`:
   `‖Õ_0(-â; a)‖ ≤ (32 C_3/r³)‖â - a‖ ≤ (32 C_3/r³) Ψ/c`;
3. Cauchy's estimate for `Γ_1'` (`gamma1Fun_holo_of`).

`gamma1Fun_small`: the sup bound on `‖a‖ < gammaRad r`; `upperB1_small`: `B_1 ∈ C¹(ℝ)` with `|B_1| + |B_1'|` small, upgrading the crude
`upperB1_global_le`.  The only analytic input on the phase beyond `E0 (ii)` is `‖ψ - ψ_0‖ ≤ ε_ψ` on the complex disc (see the statement
issues: `E0 (ii)` as stated gives only real-axis agreement `ψ̃ = ψ^up_δ` for `a < 0`).  Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

/-- **Sup bound on `Γ_1`.**  Class: proved. -/
theorem gamma1Fun_small : ∃ r₀ δ₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (δ k M εψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 → 0 < c →
      Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - virPsi 0 a‖ ≤ εψ) →
      ∀ a : ℂ, ‖a‖ < gammaRad r →
        ‖gamma1Fun δ k c F ψ a‖ ≤ (C / r ^ 3) * (δ + 1 / k + M + εψ + Ψ / c) := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, hC₁, hsm⟩ := ampB_smooth_le
  obtain ⟨r₂, δ₂, C₂, hr₂, hδ₂, hC₂, hr₂1, hBC⟩ := ampB_close_ampB0
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0_smooth
  obtain ⟨ρg, hρg, hodd⟩ := ampB0_oddPartI_zero
  refine ⟨min (min (min r₁ r₂) r₃) (min 1 ρg), min δ₁ δ₂, max (2 * C₂) (32 * C₃),
    lt_min (lt_min (lt_min hr₁ hr₂) hr₃) (lt_min one_pos hρg), lt_min hδ₁ hδ₂,
    lt_max_of_lt_left (by positivity), ?_⟩
  intro r hr hrr δ k M εψ Ψ c F ψ hδ hδδ hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hψd hψb hψε a ha
  have hr1 : r ≤ r₁ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr3 : r ≤ r₃ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1' : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrρg : r ≤ ρg := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ < δ₁ := hδδ.trans_le (min_le_left _ _)
  have hδ2 : δ < δ₂ := hδδ.trans_le (min_le_right _ _)
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  have hkpos : 0 < k := lt_of_lt_of_le one_pos hk
  have har : ‖a‖ < r := ha.trans_le (hra4.trans (by linarith))
  have harρg : ‖a‖ < ρg := ha.trans_le (hra4.trans (by linarith))
  -- holomorphy of the two amplitudes in `s`
  have hψball : ∀ a' ∈ ball (0 : ℂ) r, ‖ψ a'‖ ≤ Ψ := hψb
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hBd : DifferentiableOn ℂ (fun s => ampB δ k F ψ s a) (ball (0 : ℂ) r) := by
    intro s hs
    have h := (hsm r hr hr1 δ k M Ψ F ψ hδ hδ1 hkpos hFd hFb hψd hψb s a (mem_ball_zero_iff.mp hs) har).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB δ k F ψ p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB δ k F ψ p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have h0d : DifferentiableOn ℂ (fun s => ampB0 s a) (ball (0 : ℂ) r) := by
    intro s hs
    have h := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0 p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0 p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have h0b : ∀ s ∈ ball (0 : ℂ) r, ‖ampB0 s a‖ ≤ C₃ := fun s hs =>
    (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).1
  set ε₀ : ℝ := δ + 1 / k + M + εψ with hε₀
  have hu : 0 ≤ 1 / k := by positivity
  have hε₀0 : 0 ≤ ε₀ := by rw [hε₀]; linarith
  have hdiff : ∀ s ∈ ball (0 : ℂ) r, ‖ampB δ k F ψ s a - ampB0 s a‖ ≤ C₂ * ε₀ := fun s hs =>
    hBC r hr hr2 δ k M εψ F ψ hδ hδ2 hk hM0 hM1 hεψ0 hεψ1 hFb hψε s a (mem_ball_zero_iff.mp hs) har
  -- the evaluation point `q₁ = -â`
  set q₁ : ℂ := -(a + ψ a / (c : ℂ)) with hq₁
  have hψc : ‖ψ a / (c : ℂ)‖ ≤ Ψ / c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact div_le_div_of_nonneg_right (hψb a (mem_ball_zero_iff.mpr har)) hc.le
  have hΨcra : Ψ / c ≤ ra := by rw [div_le_iff₀ hc]; linarith
  have hq₁n : ‖q₁‖ ≤ 2 * ra := by
    rw [hq₁, norm_neg]
    calc ‖a + ψ a / (c : ℂ)‖ ≤ ‖a‖ + ‖ψ a / (c : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ra := by linarith
  have hr2s : 2 * ra ≤ r ^ 2 / 16 := by linarith
  -- (1) closeness of the odd parts
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hq₁ρ : ‖q₁‖ ≤ ρ ^ 2 := by
    rw [hρ]; nlinarith only [hq₁n, hr2s, sq_nonneg r]
  have hodd1 : ‖oddPartI (fun s => ampB δ k F ψ s a) q₁ - oddPartI (fun s => ampB0 s a) q₁‖ ≤ C₂ * ε₀ / ρ := by
    rw [← oddPartI_sub hr hBd h0d]
    exact norm_oddPartI_le (r := r) (ρ := ρ) (M := C₂ * ε₀) hρ0 hρr (hBd.sub h0d) hdiff hq₁ρ
  -- (2) Lipschitz of `Õ_0`
  set R : ℝ := ρ ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hRr : R < r ^ 2 := by rw [hR, hρ]; nlinarith only [hr]
  have hOd : DifferentiableOn ℂ (oddPartI (fun s => ampB0 s a)) (ball 0 (r ^ 2)) := differentiableOn_oddPartI hr h0d
  have hOs : ∀ ζ ∈ sphere (0 : ℂ) R, ‖oddPartI (fun s => ampB0 s a) ζ‖ ≤ C₃ / ρ := by
    intro ζ hζ
    exact norm_oddPartI_le (r := r) (ρ := ρ) (M := C₃) hρ0 hρr h0d h0b (mem_sphere_zero_iff_norm.mp hζ).le
  have hrin : R / 2 < R := by linarith
  have hc1 : ‖-a‖ ≤ R / 2 := by
    rw [norm_neg, hR, hρ]; nlinarith only [ha, hra32, sq_nonneg r]
  have hq1' : ‖q₁‖ ≤ R / 2 := by
    rw [hR, hρ]; nlinarith only [hq₁n, hr2s, sq_nonneg r]
  have hdq := norm_divQ_le hR0 hrin hOs hc1 hq1'
  have hcb : -a ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_of_le_of_lt hc1 (by linarith))
  have hqb : q₁ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_of_le_of_lt hq1' (by linarith))
  have hlip := divQ_eq hR0 hRr hOd hcb hqb
  have hshift : q₁ - (-a) = -(ψ a / (c : ℂ)) := by rw [hq₁]; ring
  have hlip' : ‖oddPartI (fun s => ampB0 s a) q₁ - oddPartI (fun s => ampB0 s a) (-a)‖ ≤
      (Ψ / c) * (R * (C₃ / ρ) / (R - R / 2) ^ 2) := by
    rw [hlip, norm_mul, hshift, norm_neg]
    exact mul_le_mul hψc hdq (norm_nonneg _) (by positivity)
  have hz := hodd a harρg
  have hcoef : R * (C₃ / ρ) / (R - R / 2) ^ 2 = 32 * C₃ / r ^ 3 := by
    rw [hR, hρ]; field_simp; ring
  have hε1 : C₂ * ε₀ / ρ ≤ (max (2 * C₂) (32 * C₃) / r ^ 3) * ε₀ := by
    have e : C₂ * ε₀ / ρ = 2 * C₂ * ε₀ / r := by rw [hρ]; field_simp
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ hr (by positivity)]
    have hK := le_max_left (2 * C₂) (32 * C₃)
    have hrr3 : r ^ 3 ≤ r := by nlinarith only [hr, hr1', sq_nonneg r, mul_pos hr hr]
    have : 0 ≤ C₂ * ε₀ := by positivity
    nlinarith only [hK, hrr3, this, hr, mul_nonneg this hr.le, mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hε₀0 hr.le),
      mul_nonneg (mul_nonneg this (sub_nonneg.mpr hrr3)) (by norm_num : (0 : ℝ) ≤ 2)]
  have hε2 : (Ψ / c) * (32 * C₃ / r ^ 3) ≤ (max (2 * C₂) (32 * C₃) / r ^ 3) * (Ψ / c) := by
    have hK := le_max_right (2 * C₂) (32 * C₃)
    have : 0 ≤ Ψ / c := by positivity
    rw [mul_comm]
    gcongr
  unfold gamma1Fun
  rw [← hq₁]
  calc ‖oddPartI (fun s => ampB δ k F ψ s a) q₁‖
      = ‖(oddPartI (fun s => ampB δ k F ψ s a) q₁ - oddPartI (fun s => ampB0 s a) q₁) +
          (oddPartI (fun s => ampB0 s a) q₁ - oddPartI (fun s => ampB0 s a) (-a)) +
          oddPartI (fun s => ampB0 s a) (-a)‖ := by ring_nf
    _ ≤ ‖oddPartI (fun s => ampB δ k F ψ s a) q₁ - oddPartI (fun s => ampB0 s a) q₁‖ +
        ‖oddPartI (fun s => ampB0 s a) q₁ - oddPartI (fun s => ampB0 s a) (-a)‖ +
        ‖oddPartI (fun s => ampB0 s a) (-a)‖ := norm_add₃_le
    _ ≤ (max (2 * C₂) (32 * C₃) / r ^ 3) * ε₀ + (max (2 * C₂) (32 * C₃) / r ^ 3) * (Ψ / c) + 0 := by
        have hz' : ‖oddPartI (fun s => ampB0 s a) (-a)‖ = 0 := by rw [hz, norm_zero]
        rw [hcoef] at hlip'
        exact add_le_add (add_le_add (hodd1.trans hε1) (hlip'.trans hε2)) hz'.le
    _ = (max (2 * C₂) (32 * C₃) / r ^ 3) * (δ + 1 / k + M + εψ + Ψ / c) := by rw [hε₀]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gamma1Fun_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma1Fun_small


/-- A `C¹` extension of `b1Exp` with the sup bound of `Γ_1` transferred to `B_1` and (Cauchy) to `B_1'`: generic in the sup bound `Bm`.
Class: proved. -/
theorem upperB1_global_bound {δ k c Bm : ℝ} {F ψt : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hΓd : DifferentiableOn ℂ (gamma1Fun δ k c F ψt) (ball (0 : ℂ) (gammaRad r)))
    (hΓb : ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gamma1Fun δ k c F ψt a‖ ≤ Bm) {A : ℝ} (hA : 0 ≤ A)
    (hAr : A < gammaRad r / 2) :
    ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ k c F ψt) ∧
      ∀ a ∈ Icc (-A) A, |B1 a| ≤ Bm ∧ |deriv B1 a| ≤ Bm / (gammaRad r / 2) := by
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hcd : ∀ a : ℝ, |a - 0| < ra / 2 → ContDiffAt ℝ 1 (b1Exp δ k c F ψt) a := by
    intro a ha
    have ha' : |a| < ra / 2 := by simpa using ha
    have hmem : (a : ℂ) ∈ ball (0 : ℂ) ra := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have han : AnalyticAt ℂ (gamma1Fun δ k c F ψt) (a : ℂ) := (hΓd.analyticOnNhd isOpen_ball) _ hmem
    have h1 : ContDiffAt ℝ 1 (gamma1Fun δ k c F ψt) ((fun a : ℝ => (a : ℂ)) a) := by
      simpa using han.contDiffAt.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (fun a : ℝ => gamma1Fun δ k c F ψt (a : ℂ)) a :=
      h1.comp a Complex.ofRealCLM.contDiff.contDiffAt
    exact Complex.reCLM.contDiff.contDiffAt.comp a h2
  obtain ⟨g, hg, hgf⟩ := FormalResearch.Analysis.exists_contDiff_extend (n := 1) (f := b1Exp δ k c F ψt) (c := 0)
    (ρ := ra / 2) (by positivity) hcd (by linarith) (by linarith : -A ≤ A) (by linarith)
  refine ⟨g, hg, hgf, fun a ha => ?_⟩
  have haA : |a| ≤ A := abs_le.mpr ⟨ha.1, ha.2⟩
  have ha' : |a| < ra / 2 := lt_of_le_of_lt haA hAr
  have hmem : (a : ℂ) ∈ ball (0 : ℂ) ra := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hgx : g a = b1Exp δ k c F ψt a := (hgf a ha).eq_of_nhds
  have hasm : ‖(a : ℂ)‖ < ra / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha'
  refine ⟨?_, ?_⟩
  · rw [hgx]
    unfold b1Exp
    exact (Complex.abs_re_le_norm _).trans (hΓb _ hmem)
  · rw [(hgf a ha).deriv_eq]
    have hder : ‖deriv (gamma1Fun δ k c F ψt) (a : ℂ)‖ ≤ Bm / (ra / 2) :=
      norm_deriv_le_of_holo hra0 hΓd hΓb hasm
    have hhas : HasDerivAt (gamma1Fun δ k c F ψt) (deriv (gamma1Fun δ k c F ψt) (a : ℂ)) (a : ℂ) :=
      ((hΓd.differentiableAt (isOpen_ball.mem_nhds hmem))).hasDerivAt
    have hre : HasDerivAt (b1Exp δ k c F ψt) (deriv (gamma1Fun δ k c F ψt) (a : ℂ)).re a :=
      hhas.real_of_complex
    rw [hre.deriv]
    exact (Complex.abs_re_le_norm _).trans hder

/-- **`B_1` of `E4` is `C¹` and small: `|B_1| + |B_1'| ≤ C (δ + 1/k + M + ε_ψ + Ψ/c)`** on `[-A, A]`, `A < gammaRad r / 2`
(`r ≤ r_0` fixed, `C` depends on `r` only through `r^{-3}` and `gammaRad r^{-1}`).  With `k = c`, `M = C_M λ = O(c^{-2/3})`,
`ε_ψ = O(δ)` (`δ ≍ c^{-1} log c`) and `Ψ` bounded this is `O(c^{-2/3})`, the clause `|B_1| + |B_1'| ≤ C c^{-2/3}` of `E4`.  The
hypothesis `‖ψ - ψ_0‖ ≤ ε_ψ` on the complex disc is the input beyond `E0 (ii)` discussed in the module header.  Class: proved. -/
theorem upperB1_small : ∃ r₀ δ₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (δ k M εψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 → 0 < c →
      Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - virPsi 0 a‖ ≤ εψ) →
      ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
        ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ k c F ψ) ∧
          ∀ a ∈ Icc (-A) A, |B1 a| + |deriv B1 a| ≤
            (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * (δ + 1 / k + M + εψ + Ψ / c) := by
  obtain ⟨r₀, δ₀, C, hr₀, hδ₀, hC, hsm⟩ := gamma1Fun_small
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, hC₁, hsm'⟩ := ampB_smooth_le
  refine ⟨min r₀ r₁, min δ₀ δ₁, C, lt_min hr₀ hr₁, lt_min hδ₀ hδ₁, hC, ?_⟩
  intro r hr hrr δ k M εψ Ψ c F ψ hδ hδδ hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hψd hψb hψε A hA hAr
  have hrr₀ : r ≤ r₀ := hrr.trans (min_le_left _ _)
  have hrr₁ : r ≤ r₁ := hrr.trans (min_le_right _ _)
  have hδ₀' : δ < δ₀ := hδδ.trans_le (min_le_left _ _)
  have hδ₁' : δ < δ₁ := hδδ.trans_le (min_le_right _ _)
  have hkpos : 0 < k := lt_of_lt_of_le one_pos hk
  obtain ⟨hΓd, -⟩ := gamma1Fun_holo_of hr (hsm' r hr hrr₁) δ k M Ψ c F ψ hδ hδ₁' hkpos hc hΨc hFd hFb hψd hψb
  have hΓb : ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gamma1Fun δ k c F ψ a‖ ≤
      (C / r ^ 3) * (δ + 1 / k + M + εψ + Ψ / c) := fun a ha =>
    hsm r hr hrr₀ δ k M εψ Ψ c F ψ hδ hδ₀' hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hψd hψb hψε a (mem_ball_zero_iff.mp ha)
  obtain ⟨B1, hB1, hB1f, hB1b⟩ := upperB1_global_bound hr hΓd hΓb hA hAr
  refine ⟨B1, hB1, hB1f, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hB1b a ha
  have hra0 : 0 < gammaRad r / 2 := by have := gammaRad_pos hr; positivity
  calc |B1 a| + |deriv B1 a| ≤ (C / r ^ 3) * (δ + 1 / k + M + εψ + Ψ / c) +
        (C / r ^ 3) * (δ + 1 / k + M + εψ + Ψ / c) / (gammaRad r / 2) := add_le_add h1 h2
    _ = (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) * (δ + 1 / k + M + εψ + Ψ / c) := by field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperB1_global_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperB1_global_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperB1_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperB1_small

end FormalResearch.ModularBootstrap.FiveTerm
