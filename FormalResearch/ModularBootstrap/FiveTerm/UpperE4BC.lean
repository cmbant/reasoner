module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCSecant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCWindow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCSigmaTwoSided
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0ii

/-!
# General-weight Lemma BC, `C_pre`, `C^up_sub`, and `B_1` precision (`ctu:upper-transfer`, `cts:regI-vdC`)

For any `D : UpperDatum` (with `E0Of D.toOuterTipDatum` and `E0ii'Of D.toOuterTipDatum`):

* `ampB0Of_oddPartI_zero`: `oddPartI (ampB0Of D · a) (-a) = 0` for complex `a` near `0`;
* `ampBOf_factor`: Hermitian factorisation `ampBOf D δ k F ψ = ampBOf D δ k 0 ψ · e^{-F(V + i/2)}`;
* `upperB1_precision_genericOf`: `B_1 ∈ C¹(ℝ)` matching `b1ExpOf D` with `|B_1| + |B_1'| ≤ C (1 + C_d + C_m + Ψ) c^{-2/3}`;
* `divQ_ampB0Of_eq`, `csub_secant_close_hermOf`, `csubUp_precision_of_E0Of`: secant coefficient of `evenPart (ampBOf D)`
  matches `D.CsubUp x` up to `O(δ + c⁻¹ + M² + Ψ/c)`;
* `upperCpre_global_freeOf`: `C_pre ∈ C¹(ℝ)` matching `cpreExpOf D`, positive with bounded derivative and
  relative closeness to `cpreScale x * (D.B0ev (-a) a).re` with quadratic `M²` error.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip UpperE0 FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

/-! ### 1. Complex-`a` vanishing of `oddPartI (ampB0Of D · a) (-a)` and Hermitian factorisation -/

/-- **`Õ_0^{(D)}(-a; a) = 0` for every complex `a` near `0`** (`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem ampB0Of_oddPartI_zero (D : UpperDatum) :
    ∃ ρg : ℝ, 0 < ρg ∧ ∀ a : ℂ, ‖a‖ < ρg → oddPartI (fun s => ampB0Of D s a) (-a) = 0 := by
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0Of_smooth D
  obtain ⟨ε, hε, hsad⟩ := ampB0Of_oddPartI_saddle D
  set ρ : ℝ := r₃ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r₃ := by rw [hρ]; linarith
  set ρg : ℝ := min r₃ (ρ ^ 2) with hρg
  have hρgpos : 0 < ρg := lt_min hr₃ (by positivity)
  refine ⟨ρg, hρgpos, ?_⟩
  have hgd : DifferentiableOn ℂ (fun a => oddPartI (fun s => ampB0Of D s a) (-a)) (ball (0 : ℂ) ρg) := by
    refine differentiableOn_oddPartI_param (H := ampB0Of D) (r := r₃) (ρ := ρ) (ra := ρg) (q := fun a => -a) hρ0 hρr
      (fun s a hs ha => (h₃ s a hs (ha.trans_le (min_le_left _ _))).2)
      (differentiableOn_id.neg) (fun a ha => ?_)
    rw [norm_neg]; exact (mem_ball_zero_iff.mp ha).trans_le (min_le_right _ _)
  have han : AnalyticOnNhd ℂ (fun a => oddPartI (fun s => ampB0Of D s a) (-a)) (ball (0 : ℂ) ρg) :=
    hgd.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), oddPartI (fun s => ampB0Of D s z) (-z) = 0 := by
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        show (x : ℂ) ≠ 0
        exact_mod_cast (ne_of_lt hx)
    have h1 := hmap.eventually hcon
    have h2 : ∀ᶠ x : ℝ in 𝓝[<] (0 : ℝ), oddPartI (fun s => ampB0Of D s (x : ℂ)) (-(x : ℂ)) = 0 := by
      have hnb : Ioo (-(min ε ρg)) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by
        have := lt_min hε hρgpos; linarith)
      filter_upwards [hnb] with x hx
      have hx' : x < 0 := hx.2
      have hxa : |x| < ε := by
        rw [abs_of_neg hx']; have := hx.1; have := min_le_left ε ρg; linarith
      exact (hsad x hx' hxa).2
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact hx1 hx2
  intro a ha
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) ρg).isPreconnected
    (mem_ball_self hρgpos) hfreq (mem_ball_zero_iff.mpr ha)

/-- **Hermitian factorisation `ampBOf D = ampBOf D (F = 0) · e^{-F(V + i/2)}`** on the chart `‖V(s, a)‖ < 1/32`. -/
theorem ampBOf_factor (D : UpperDatum) {F : ℂ → ℂ} (δ k : ℝ) (ψ : ℂ → ℂ)
    (hFh : ∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (hodd : ∀ w : ℂ, ‖w‖ < 1 / 32 → F (-w + Complex.I / 2) = -F (w + Complex.I / 2)) {s a : ℂ}
    (hV : ‖virV s a‖ < 1 / 32) :
    ampBOf D δ k F ψ s a = ampBOf D δ k (fun _ => 0) ψ s a * Complex.exp (-F (virV s a + Complex.I / 2)) := by
  unfold ampBOf
  have hs : ∀ b : ℂ, UpperE3.smoothAmpOf D F k b = UpperE3.smoothAmpOf D (fun _ => (0 : ℂ)) k b * Complex.exp (F b) := by
    intro b; unfold UpperE3.smoothAmpOf; simp only [Complex.exp_zero]; ring
  rw [hs, map_mul, conj_exp_F_chart hFh hodd hV]
  ring

/-- Phase closeness `‖ψ̃ - ψ_0^{(D)}‖ ≤ C δ` packaged from `E0Of D` and `E0ii'Of D`. -/
lemma psiTilde_close_of_E0Of (D : OuterTipDatum) (h0 : E0Of D) (h0' : E0ii'Of D) :
    ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
        (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (psiDeltaOf D δ τ : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) ∧
        (∀ a ∈ ball (0 : ℂ) (psiKtip * τ0), ‖psiTilde psiKtip Ψc a - psi0SaddleOf D a‖ ≤ C * δ) := by
  obtain ⟨-, τ0, C0, hτ0, hC0, hE0⟩ := h0
  obtain ⟨τ1, C1, hτ1, hC1, hE0'⟩ := h0'
  refine ⟨min τ0 τ1, max C0 C1, lt_min hτ0 hτ1, lt_max_of_lt_left hC0, fun δ hδ hδ4 => ?_⟩
  obtain ⟨⟨Ψc, hd, hreal, hb, -⟩, -⟩ := hE0 δ hδ hδ4
  have hcl := hE0' δ hδ hδ4 τ0 Ψc hτ0 hd hreal
  refine ⟨Ψc, hd.mono (ball_subset_ball (min_le_left _ _)),
    fun τ hτ => hreal τ (hτ.trans_le (min_le_left _ _)),
    fun z hz => (hb z (ball_subset_ball (min_le_left _ _) hz)).trans (le_max_left _ _),
    fun a ha => (hcl a ha).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le)⟩

/-! ### 2. Smallness of `B_1^{(D)}` (`gamma1FunOf_small` and `upperB1_precision_genericOf`) -/

/-- **Sup bound on `Γ_1^{(D)}`** (`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem gamma1FunOf_small (D : UpperDatum) :
    ∃ r₀ δ₀ k₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (δ k M εψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 → 0 < c →
        Ψ ≤ c * gammaRad r →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
        (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - psi0SaddleOf D.toOuterTipDatum a‖ ≤ εψ) →
        ∀ a : ℂ, ‖a‖ < gammaRad r →
          ‖gamma1FunOf D δ k c F ψ a‖ ≤ (C / r ^ 3) * (δ + 1 / k + M + εψ + Ψ / c) := by
  obtain ⟨r₁, δ₁, k₁, C₁, hr₁, hδ₁, hk₁, hC₁, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r₂, δ₂, k₂, C₂, hr₂, hδ₂, hk₂, hC₂, hBC⟩ := ampBOf_close_ampB0Of D
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0Of_smooth D
  obtain ⟨ρg, hρg, hodd⟩ := ampB0Of_oddPartI_zero D
  refine ⟨min (min (min r₁ r₂) r₃) (min 1 ρg), min δ₁ δ₂, max k₁ k₂, max (2 * C₂) (32 * C₃),
    lt_min (lt_min (lt_min hr₁ hr₂) hr₃) (lt_min one_pos hρg), lt_min hδ₁ hδ₂,
    le_max_of_le_left hk₁, lt_max_of_lt_left (by positivity), ?_⟩
  intro r hr hrr δ k M εψ Ψ c F ψ hδ hδδ hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hψd hψb hψε a ha
  have hr1 : r ≤ r₁ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr3 : r ≤ r₃ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1' : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrρg : r ≤ ρg := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ < δ₁ := hδδ.trans_le (min_le_left _ _)
  have hδ2 : δ < δ₂ := hδδ.trans_le (min_le_right _ _)
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  have hkpos : 0 < k := by linarith [hk₁, hk1]
  have har : ‖a‖ < r := ha.trans_le (hra4.trans (by linarith))
  have harρg : ‖a‖ < ρg := ha.trans_le (hra4.trans (by linarith))
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hBd : DifferentiableOn ℂ (fun s => ampBOf D δ k F ψ s a) (ball (0 : ℂ) r) := fun s hs =>
    (ampBOf_diffAt_s (hsm r hr hr1 δ k M Ψ F ψ hδ hδ1 hk1 hFd hFb hψd hψb s a
      (mem_ball_zero_iff.mp hs) har).2).differentiableWithinAt
  have h0d : DifferentiableOn ℂ (fun s => ampB0Of D s a) (ball (0 : ℂ) r) := by
    intro s hs
    have h := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have h0b : ∀ s ∈ ball (0 : ℂ) r, ‖ampB0Of D s a‖ ≤ C₃ := fun s hs =>
    (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).1
  set ε₀ : ℝ := δ + 1 / k + M + εψ with hε₀
  have hu : 0 ≤ 1 / k := by positivity
  have hε₀0 : 0 ≤ ε₀ := by rw [hε₀]; linarith
  have hdiff : ∀ s ∈ ball (0 : ℂ) r, ‖ampBOf D δ k F ψ s a - ampB0Of D s a‖ ≤ C₂ * ε₀ := fun s hs =>
    hBC r hr hr2 δ k M εψ F ψ hδ hδ2 hk2 hM0 hM1 hεψ0 hεψ1 hFb hψε s a (mem_ball_zero_iff.mp hs) har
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
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hq₁ρ : ‖q₁‖ ≤ ρ ^ 2 := by rw [hρ]; nlinarith only [hq₁n, hr2s, sq_nonneg r]
  have hodd1 : ‖oddPartI (fun s => ampBOf D δ k F ψ s a) q₁ - oddPartI (fun s => ampB0Of D s a) q₁‖ ≤ C₂ * ε₀ / ρ := by
    rw [← oddPartI_sub hr hBd h0d]
    exact norm_oddPartI_le (r := r) (ρ := ρ) (M := C₂ * ε₀) hρ0 hρr (hBd.sub h0d) hdiff hq₁ρ
  set R : ℝ := ρ ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hRr : R < r ^ 2 := by rw [hR, hρ]; nlinarith only [hr]
  have hOd : DifferentiableOn ℂ (oddPartI (fun s => ampB0Of D s a)) (ball 0 (r ^ 2)) := differentiableOn_oddPartI hr h0d
  have hOs : ∀ ζ ∈ sphere (0 : ℂ) R, ‖oddPartI (fun s => ampB0Of D s a) ζ‖ ≤ C₃ / ρ := fun ζ hζ =>
    norm_oddPartI_le (r := r) (ρ := ρ) (M := C₃) hρ0 hρr h0d h0b (mem_sphere_zero_iff_norm.mp hζ).le
  have hrin : R / 2 < R := by linarith
  have hc1 : ‖-a‖ ≤ R / 2 := by rw [norm_neg, hR, hρ]; nlinarith only [ha, hra32, sq_nonneg r]
  have hq1' : ‖q₁‖ ≤ R / 2 := by rw [hR, hρ]; nlinarith only [hq₁n, hr2s, sq_nonneg r]
  have hdq := norm_divQ_le hR0 hrin hOs hc1 hq1'
  have hcb : -a ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_of_le_of_lt hc1 (by linarith))
  have hqb : q₁ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_of_le_of_lt hq1' (by linarith))
  have hlip := divQ_eq hR0 hRr hOd hcb hqb
  have hshift : q₁ - (-a) = -(ψ a / (c : ℂ)) := by rw [hq₁]; ring
  have hlip' : ‖oddPartI (fun s => ampB0Of D s a) q₁ - oddPartI (fun s => ampB0Of D s a) (-a)‖ ≤
      (Ψ / c) * (R * (C₃ / ρ) / (R - R / 2) ^ 2) := by
    rw [hlip, norm_mul, hshift, norm_neg]
    exact mul_le_mul hψc hdq (norm_nonneg _) (by positivity)
  have hz := hodd a harρg
  have hcoef : R * (C₃ / ρ) / (R - R / 2) ^ 2 = 32 * C₃ / r ^ 3 := by rw [hR, hρ]; field_simp; ring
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
    rw [mul_comm]; gcongr
  unfold gamma1FunOf
  rw [← hq₁]
  calc ‖oddPartI (fun s => ampBOf D δ k F ψ s a) q₁‖
      = ‖(oddPartI (fun s => ampBOf D δ k F ψ s a) q₁ - oddPartI (fun s => ampB0Of D s a) q₁) +
          (oddPartI (fun s => ampB0Of D s a) q₁ - oddPartI (fun s => ampB0Of D s a) (-a)) +
          oddPartI (fun s => ampB0Of D s a) (-a)‖ := by ring_nf
    _ ≤ ‖oddPartI (fun s => ampBOf D δ k F ψ s a) q₁ - oddPartI (fun s => ampB0Of D s a) q₁‖ +
        ‖oddPartI (fun s => ampB0Of D s a) q₁ - oddPartI (fun s => ampB0Of D s a) (-a)‖ +
        ‖oddPartI (fun s => ampB0Of D s a) (-a)‖ := norm_add₃_le
    _ ≤ (max (2 * C₂) (32 * C₃) / r ^ 3) * ε₀ + (max (2 * C₂) (32 * C₃) / r ^ 3) * (Ψ / c) + 0 := by
        have hz' : ‖oddPartI (fun s => ampB0Of D s a) (-a)‖ = 0 := by rw [hz, norm_zero]
        rw [hcoef] at hlip'
        exact add_le_add (add_le_add (hodd1.trans hε1) (hlip'.trans hε2)) hz'.le
    _ = (max (2 * C₂) (32 * C₃) / r ^ 3) * (δ + 1 / k + M + εψ + Ψ / c) := by rw [hε₀]; ring

/-- `C¹` extension of `b1ExpOf D` transferring a sup bound on `gamma1FunOf D` to `B_1` and `B_1'`. -/
theorem upperB1Of_global_bound {D : UpperDatum} {δ k c Bm : ℝ} {F ψt : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hΓd : DifferentiableOn ℂ (gamma1FunOf D δ k c F ψt) (ball (0 : ℂ) (gammaRad r)))
    (hΓb : ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gamma1FunOf D δ k c F ψt a‖ ≤ Bm) {A : ℝ} (hA : 0 ≤ A)
    (hAr : A < gammaRad r / 2) :
    ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1ExpOf D δ k c F ψt) ∧
      ∀ a ∈ Icc (-A) A, |B1 a| ≤ Bm ∧ |deriv B1 a| ≤ Bm / (gammaRad r / 2) := by
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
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

/-- **`B_1^{(D)}` of `E4Of D`, generic phase: `|B_1| + |B_1'| ≤ C (1 + C_d + C_m + Ψ) c^{-2/3}`**
(`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem upperB1_precision_genericOf (D : UpperDatum) (h0 : E0Of D.toOuterTipDatum) (h0' : E0ii'Of D.toOuterTipDatum) :
    ∃ r₀ k₀ : ℝ, 0 < r₀ ∧ 8 ≤ k₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ C δ₁ : ℝ, 0 < C ∧ 0 < δ₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₁ →
        ∀ (c M Ψ α Cd Cm : ℝ) (F ψt : ℂ → ℂ), k₀ ≤ c → 0 ≤ M → M ≤ 1 → 0 ≤ Cd → 0 ≤ Cm → 0 < α →
          δ ≤ Cd * c ^ (-(2 / 3) : ℝ) → M ≤ Cm * c ^ (-(2 / 3) : ℝ) → Ψ ≤ c * gammaRad r →
          DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
          (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ)) →
          ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
            ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1ExpOf D δ c c F ψt) ∧
              ∀ a ∈ Icc (-A) A, |B1 a| + |deriv B1 a| ≤ C * (1 + Cd + Cm + Ψ) * c ^ (-(2 / 3) : ℝ) := by
  obtain ⟨τ0, C₁, hτ0, hC₁, hΨ⟩ := psiTilde_close_of_E0Of D.toOuterTipDatum h0 h0'
  obtain ⟨r₀, δ₀, k₀, C, hr₀, hδ₀, hk₀, hC, hsm⟩ := gamma1FunOf_small D
  obtain ⟨r₁, δ₁, k₁, C₁', hr₁, hδ₁, hk₁, hC₁', hsm'⟩ := ampBOf_smooth_le D
  have hK : 0 < psiKtip := psiKtip_pos
  refine ⟨min (min r₀ r₁) (psiKtip * τ0), max k₀ k₁, lt_min (lt_min hr₀ hr₁) (by positivity),
    le_max_of_le_left hk₀, fun r hr hrr => ?_⟩
  have hrr₀ : r ≤ r₀ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₁ : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrK : r ≤ psiKtip * τ0 := hrr.trans (min_le_right _ _)
  have hra : 0 < gammaRad r / 2 := by have := gammaRad_pos hr; positivity
  set Kr : ℝ := (C / r ^ 3) * (1 + 1 / (gammaRad r / 2)) with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  refine ⟨(Kr + 1) * (1 + C₁), min (min (min δ₀ δ₁) (1 / 4)) (1 / (C₁ + 1)), by positivity,
    lt_min (lt_min (lt_min hδ₀ hδ₁) (by norm_num)) (by positivity), fun δ hδ hδδ => ?_⟩
  have hδ0 : δ < δ₀ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ1' : δ < δ₁ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδC : δ < 1 / (C₁ + 1) := hδδ.trans_le (min_le_right _ _)
  have hCδ : C₁ * δ ≤ 1 := by
    have h1 : δ * (C₁ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδC
    nlinarith only [h1, hδ, hC₁]
  obtain ⟨Ψc, hd, hreal, hb, hcl⟩ := hΨ δ hδ hδ4
  intro c M Ψ α Cd Cm F ψt hc hM0 hM1 hCd hCm hα hδc hMc hΨc hFd hFb hψd hψb hψα A hA hAr
  have hck0 : k₀ ≤ c := (le_max_left _ _).trans hc
  have hck1 : k₁ ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := by linarith [hk₀, hck0]
  have hcpos : 0 < c := by linarith
  have heq := eq_psiTildeOf_of_agree D.toOuterTipDatum rfl hr hα hτ0 hψd hψα hd hreal
  have hψε : ∀ a ∈ ball (0 : ℂ) r, ‖ψt a - psi0SaddleOf D.toOuterTipDatum a‖ ≤ C₁ * δ := fun a ha => by
    have ham : a ∈ ball (0 : ℂ) (min r (psiKtip * τ0)) := by rwa [min_eq_left hrK]
    rw [heq a ham]
    exact hcl a (ball_subset_ball hrK ha)
  obtain ⟨hΓd, -⟩ := gamma1FunOf_holo_of hr (hsm' r hr hrr₁) δ c M Ψ c F ψt hδ hδ1' hck1 hcpos hΨc hFd hFb hψd hψb
  have hΓb : ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gamma1FunOf D δ c c F ψt a‖ ≤
      (C / r ^ 3) * (δ + 1 / c + M + C₁ * δ + Ψ / c) := fun a ha =>
    hsm r hr hrr₀ δ c M (C₁ * δ) Ψ c F ψt hδ hδ0 hck0 hM0 hM1 (mul_nonneg hC₁.le hδ.le) hCδ hcpos hΨc hFd hFb hψd hψb
      hψε a (mem_ball_zero_iff.mp ha)
  obtain ⟨B1, hB1, hB1f, hB1b⟩ := upperB1Of_global_bound hr hΓd hΓb hA hAr
  refine ⟨B1, hB1, hB1f, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hB1b a ha
  have hsum : |B1 a| + |deriv B1 a| ≤ Kr * (δ + 1 / c + M + C₁ * δ + Ψ / c) := by
    calc |B1 a| + |deriv B1 a| ≤ (C / r ^ 3) * (δ + 1 / c + M + C₁ * δ + Ψ / c) +
          (C / r ^ 3) * (δ + 1 / c + M + C₁ * δ + Ψ / c) / (gammaRad r / 2) := add_le_add h1 h2
      _ = Kr * (δ + 1 / c + M + C₁ * δ + Ψ / c) := by rw [hKr]; field_simp
  refine hsum.trans ?_
  have hp : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hcpos.le _
  have hinv := inv_le_rpow_neg_two_thirds hc1
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨc' : Ψ / c ≤ Ψ * c ^ (-(2 / 3) : ℝ) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hΨ0
  have hinner : δ + 1 / c + M + C₁ * δ + Ψ / c ≤ ((1 + C₁) * (1 + Cd + Cm + Ψ)) * c ^ (-(2 / 3) : ℝ) := by
    have hC₁δ : C₁ * δ ≤ C₁ * Cd * c ^ (-(2 / 3) : ℝ) := by
      calc C₁ * δ ≤ C₁ * (Cd * c ^ (-(2 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hδc hC₁.le
        _ = C₁ * Cd * c ^ (-(2 / 3) : ℝ) := by ring
    have hnn : 0 ≤ C₁ * (1 + Cm + Ψ) * c ^ (-(2 / 3) : ℝ) := by positivity
    nlinarith only [hδc, hinv, hMc, hΨc', hC₁δ, hnn]
  have hSp : 0 ≤ ((1 + C₁) * (1 + Cd + Cm + Ψ)) * c ^ (-(2 / 3) : ℝ) := by positivity
  calc Kr * (δ + 1 / c + M + C₁ * δ + Ψ / c) ≤ Kr * (((1 + C₁) * (1 + Cd + Cm + Ψ)) * c ^ (-(2 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left hinner hKr0
    _ ≤ ((Kr + 1) * (1 + C₁)) * (1 + Cd + Cm + Ψ) * c ^ (-(2 / 3) : ℝ) := by nlinarith only [hSp]

/-! ### 3. `D.CsubUp` as a divided difference and quadratic-in-`M` secant precision -/

/-- **`D.CsubUp` as a divided difference of `evenPart (ampB0Of D · a)`**. -/
theorem divQ_ampB0Of_eq (D : UpperDatum) :
    ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R < r ^ 2 → ∀ a : ℝ, |a| < R →
      divQ (evenPart (fun s => ampB0Of D s (a : ℂ))) R (-(a : ℂ)) 0 =
        if a = 0 then deriv (fun q : ℂ => D.B0ev q 0) 0 else (D.B0ev 0 (a : ℂ) - D.B0ev (-(a : ℂ)) (a : ℂ)) / (a : ℂ) := by
  obtain ⟨r₁, hr₁, h₁⟩ := D.hB0ev_eq
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0Of_smooth D
  refine ⟨min (min r₁ r₃) 1, lt_min (lt_min hr₁ hr₃) one_pos, fun R hR hRr a ha => ?_⟩
  set r : ℝ := min (min r₁ r₃) 1 with hr
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₃) one_pos
  have hr1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr3 : r ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hr11 : r ≤ 1 := min_le_right _ _
  have hRr' : R < r := by nlinarith only [hRr, hr11, hrpos]
  have haC : ‖(a : ℂ)‖ < R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  have haR : |a| < r₁ := (ha.trans hRr').trans_le hr1
  have h0d : DifferentiableOn ℂ (fun s => ampB0Of D s (a : ℂ)) (ball (0 : ℂ) r) := by
    intro s hs
    have hh := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) ((haC.trans hRr').trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (s, (a : ℂ)) := hh.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun t : ℂ => (t, (a : ℂ))) s hd hi).differentiableWithinAt
  have hEd : DifferentiableOn ℂ (evenPart (fun s => ampB0Of D s (a : ℂ))) (ball 0 (r ^ 2)) :=
    differentiableOn_evenPart hrpos h0d
  have hca : (-(a : ℂ)) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_neg]; exact haC
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hq : ∀ q : ℂ, ‖q‖ < r ^ 2 → D.B0ev q (a : ℂ) = evenPart (fun s => ampB0Of D s (a : ℂ)) q := fun q hq =>
    h₁ a haR q (hq.trans_le (by nlinarith only [hr1, hrpos]))
  have hlt : ‖(-(a : ℂ))‖ < r ^ 2 := by rw [norm_neg]; exact haC.trans hRr
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte]
    have hself : divQ (evenPart (fun s => ampB0Of D s ((0 : ℝ) : ℂ))) R (-((0 : ℝ) : ℂ)) 0 =
        deriv (evenPart (fun s => ampB0Of D s ((0 : ℝ) : ℂ))) 0 := by
      rw [show (-((0 : ℝ) : ℂ)) = 0 by simp]
      exact divQ_self hR hRr hEd (by simpa using hR)
    rw [hself]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by simpa using pow_pos hrpos 2 : ‖(0 : ℂ)‖ < r ^ 2))] with q hqm
    have := hq q (mem_ball_zero_iff.mp hqm)
    simpa using this.symm
  · simp only [ha0, ↓reduceIte]
    have hid := divQ_eq hR hRr hEd hca h0
    have hz : (0 : ℂ) - (-(a : ℂ)) = (a : ℂ) := by ring
    rw [hz] at hid
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    rw [hq 0 (by simpa using pow_pos hrpos 2), hq (-(a : ℂ)) hlt]
    rw [eq_div_iff ha', mul_comm]
    exact hid.symm

/-- Coarse secant bound for `evenPart (ampBOf D · a)` vs `evenPart (ampB0Of D · a)`. -/
theorem csub_secant_closeOf (D : UpperDatum) :
    ∃ r₀ δ₀ k₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (δ k M εψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 → 0 < c →
        Ψ ≤ c * gammaRad r →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
        (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - psi0SaddleOf D.toOuterTipDatum a‖ ≤ εψ) →
        ∀ a τ : ℂ, ‖a‖ < gammaRad r → ‖τ‖ < gammaRad r →
          ‖divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) ((r / 2) ^ 2) (-(a + ψ a / (c : ℂ))) (-τ) -
              divQ (evenPart (fun s => ampB0Of D s a)) ((r / 2) ^ 2) (-a) 0‖ ≤
            (C / r ^ 4) * (δ + 1 / k + M + εψ + Ψ / c + ‖τ‖) := by
  obtain ⟨r₁, δ₁, k₁, C₁, hr₁, hδ₁, hk₁, hC₁, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r₂, δ₂, k₂, C₂, hr₂, hδ₂, hk₂, hC₂, hBC⟩ := ampBOf_close_ampB0Of D
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0Of_smooth D
  refine ⟨min (min (min r₁ r₂) r₃) 1, min δ₁ δ₂, max k₁ k₂, max (16 * C₂) (128 * C₃),
    lt_min (lt_min (lt_min hr₁ hr₂) hr₃) one_pos, lt_min hδ₁ hδ₂,
    le_max_of_le_left hk₁, lt_max_of_lt_left (by positivity), ?_⟩
  intro r hr hrr δ k M εψ Ψ c F ψ hδ hδδ hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hψd hψb hψε a τ ha hτ
  have hr1 : r ≤ r₁ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr3 : r ≤ r₃ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1' : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hδ1 : δ < δ₁ := hδδ.trans_le (min_le_left _ _)
  have hδ2 : δ < δ₂ := hδδ.trans_le (min_le_right _ _)
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  have hkpos : 0 < k := by linarith [hk₁, hk1]
  have har : ‖a‖ < r := ha.trans_le (hra4.trans (by linarith))
  have hBd : DifferentiableOn ℂ (fun s => ampBOf D δ k F ψ s a) (ball (0 : ℂ) r) := fun s hs =>
    (ampBOf_diffAt_s (hsm r hr hr1 δ k M Ψ F ψ hδ hδ1 hk1 hFd hFb hψd hψb s a
      (mem_ball_zero_iff.mp hs) har).2).differentiableWithinAt
  have h0d : DifferentiableOn ℂ (fun s => ampB0Of D s a) (ball (0 : ℂ) r) := by
    intro s hs
    have h := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have h0b : ∀ s ∈ ball (0 : ℂ) r, ‖ampB0Of D s a‖ ≤ C₃ := fun s hs =>
    (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).1
  set ε₀ : ℝ := δ + 1 / k + M + εψ with hε₀
  have hu : 0 ≤ 1 / k := by positivity
  have hε₀0 : 0 ≤ ε₀ := by rw [hε₀]; linarith
  have hdiff : ∀ s ∈ ball (0 : ℂ) r, ‖ampBOf D δ k F ψ s a - ampB0Of D s a‖ ≤ C₂ * ε₀ := fun s hs =>
    hBC r hr hr2 δ k M εψ F ψ hδ hδ2 hk2 hM0 hM1 hεψ0 hεψ1 hFb hψε s a (mem_ball_zero_iff.mp hs) har
  set q₁ : ℂ := -(a + ψ a / (c : ℂ)) with hq₁
  have hψc : ‖ψ a / (c : ℂ)‖ ≤ Ψ / c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact div_le_div_of_nonneg_right (hψb a (mem_ball_zero_iff.mpr har)) hc.le
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨcra : Ψ / c ≤ ra := by rw [div_le_iff₀ hc]; linarith
  have hq₁n : ‖q₁‖ ≤ 2 * ra := by
    rw [hq₁, norm_neg]
    calc ‖a + ψ a / (c : ℂ)‖ ≤ ‖a‖ + ‖ψ a / (c : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ra := by linarith
  have hr2s : 2 * ra ≤ r ^ 2 / 16 := by linarith
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set R : ℝ := ρ ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hRr : R < r ^ 2 := by rw [hR, hρ]; nlinarith only [hr]
  have hRe : R = r ^ 2 / 4 := by rw [hR, hρ]; ring
  have hq1' : ‖q₁‖ ≤ R / 2 := by rw [hRe]; linarith
  have hc1 : ‖-a‖ ≤ R / 2 := by rw [norm_neg, hRe]; linarith
  have hq2 : ‖-τ‖ ≤ R / 2 := by rw [norm_neg, hRe]; linarith [hτ.le]
  have h00 : ‖(0 : ℂ)‖ ≤ R / 2 := by simp; positivity
  have hrin : R / 2 < R := by linarith
  have hEB : DifferentiableOn ℂ (evenPart (fun s => ampBOf D δ k F ψ s a)) (ball 0 (r ^ 2)) :=
    differentiableOn_evenPart hr hBd
  have hE0 : DifferentiableOn ℂ (evenPart (fun s => ampB0Of D s a)) (ball 0 (r ^ 2)) :=
    differentiableOn_evenPart hr h0d
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) R, ζ ∈ ball (0 : ℂ) (r ^ 2) := fun ζ hζ => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRr
  have hcB : ContinuousOn (evenPart (fun s => ampBOf D δ k F ψ s a)) (sphere (0 : ℂ) R) :=
    hEB.continuousOn.mono hsph
  have hc0 : ContinuousOn (evenPart (fun s => ampB0Of D s a)) (sphere (0 : ℂ) R) := hE0.continuousOn.mono hsph
  have hb0 : ∀ ζ ∈ sphere (0 : ℂ) R, ‖evenPart (fun s => ampB0Of D s a) ζ‖ ≤ C₃ := fun ζ hζ =>
    norm_evenPart_le hr h0b (hsph ζ hζ)
  have hbd : ∀ ζ ∈ sphere (0 : ℂ) R, ‖evenPart (fun s => ampBOf D δ k F ψ s a) ζ - evenPart (fun s => ampB0Of D s a) ζ‖ ≤
      C₂ * ε₀ := fun ζ hζ => by
    rw [← evenPart_sub']
    exact norm_evenPart_le (r := r) (M := C₂ * ε₀) hr hdiff (hsph ζ hζ)
  have hA : ‖divQ (fun z => evenPart (fun s => ampBOf D δ k F ψ s a) z - evenPart (fun s => ampB0Of D s a) z) R q₁ (-τ)‖ ≤
      R * (C₂ * ε₀) / (R - R / 2) ^ 2 := norm_divQ_le hR0 hrin hbd hq1' hq2
  have hcoefA : R * (C₂ * ε₀) / (R - R / 2) ^ 2 = 16 * C₂ * ε₀ / r ^ 2 := by rw [hRe]; field_simp; ring
  rw [divQ_sub hR0 hcB hc0 (by linarith [hq1', hrin] : ‖q₁‖ < R) (by linarith [hq2, hrin] : ‖-τ‖ < R)] at hA
  have hL1 := norm_divQ_sub_le hR0 hrin hc0 hb0 hq1' hc1 hq2
  have hL2 := norm_divQ_sub_le hR0 hrin hc0 hb0 hq2 h00 hc1
  rw [divQ_comm _ R (-τ) (-a), divQ_comm _ R 0 (-a)] at hL2
  have hshift : ‖q₁ - (-a)‖ ≤ Ψ / c := by
    have : q₁ - (-a) = -(ψ a / (c : ℂ)) := by rw [hq₁]; ring
    rw [this, norm_neg]; exact hψc
  have hshift2 : ‖-τ - 0‖ ≤ ‖τ‖ := by rw [sub_zero, norm_neg]
  have hcoefL : R * C₃ / (R - R / 2) ^ 3 = 128 * C₃ / r ^ 4 := by rw [hRe]; field_simp; ring
  rw [hcoefL] at hL1 hL2
  have hK := le_max_left (16 * C₂) (128 * C₃)
  have hK' := le_max_right (16 * C₂) (128 * C₃)
  have hr24 : 1 / r ^ 2 ≤ 1 / r ^ 4 := by
    apply one_div_le_one_div_of_le (by positivity)
    have h2 : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1']
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
  have hX1 : ‖divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0Of D s a)) R q₁ (-τ)‖ ≤
      (max (16 * C₂) (128 * C₃) / r ^ 4) * ε₀ := by
    refine hA.trans ?_
    rw [hcoefA]
    have e : 16 * C₂ * ε₀ / r ^ 2 = 16 * C₂ * ε₀ * (1 / r ^ 2) := by ring
    rw [e]
    calc 16 * C₂ * ε₀ * (1 / r ^ 2) ≤ 16 * C₂ * ε₀ * (1 / r ^ 4) := by gcongr
      _ ≤ max (16 * C₂) (128 * C₃) * ε₀ * (1 / r ^ 4) := by gcongr
      _ = _ := by ring
  have hX2 : ‖divQ (evenPart (fun s => ampB0Of D s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) (-τ)‖ ≤
      (max (16 * C₂) (128 * C₃) / r ^ 4) * (Ψ / c) := by
    refine hL1.trans ?_
    have h4 : 128 * C₃ / r ^ 4 ≤ max (16 * C₂) (128 * C₃) / r ^ 4 := by gcongr
    calc ‖q₁ - -a‖ * (128 * C₃ / r ^ 4) ≤ (Ψ / c) * (128 * C₃ / r ^ 4) := by gcongr
      _ ≤ (Ψ / c) * (max (16 * C₂) (128 * C₃) / r ^ 4) := by gcongr
      _ = _ := by ring
  have hX3 : ‖divQ (evenPart (fun s => ampB0Of D s a)) R (-a) (-τ) - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) 0‖ ≤
      (max (16 * C₂) (128 * C₃) / r ^ 4) * ‖τ‖ := by
    refine hL2.trans ?_
    have h4 : 128 * C₃ / r ^ 4 ≤ max (16 * C₂) (128 * C₃) / r ^ 4 := by gcongr
    calc ‖-τ - 0‖ * (128 * C₃ / r ^ 4) ≤ ‖τ‖ * (128 * C₃ / r ^ 4) := by gcongr
      _ ≤ ‖τ‖ * (max (16 * C₂) (128 * C₃) / r ^ 4) := by gcongr
      _ = _ := by ring
  have htri : divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) 0 =
      (divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0Of D s a)) R q₁ (-τ)) +
      (divQ (evenPart (fun s => ampB0Of D s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) (-τ)) +
      (divQ (evenPart (fun s => ampB0Of D s a)) R (-a) (-τ) - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) 0) := by ring
  rw [htri]
  calc _ ≤ _ := norm_add₃_le
    _ ≤ (max (16 * C₂) (128 * C₃) / r ^ 4) * ε₀ + (max (16 * C₂) (128 * C₃) / r ^ 4) * (Ψ / c) +
        (max (16 * C₂) (128 * C₃) / r ^ 4) * ‖τ‖ := add_le_add (add_le_add hX1 hX2) hX3
    _ = (max (16 * C₂) (128 * C₃) / r ^ 4) * (δ + 1 / k + M + εψ + Ψ / c + ‖τ‖) := by rw [hε₀]; ring

/-- **Hermitian-refined secant bound (quadratic in `M`) for `evenPart (ampBOf D · a)`**. -/
theorem csub_secant_close_hermOf (D : UpperDatum) :
    ∃ r₀ δ₀ k₀ : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 8 ≤ k₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (δ k M εψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 → 0 < c →
        Ψ ≤ c * gammaRad r →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        (∀ v : ℝ, |v| < 1 / 32 → (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
        (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - psi0SaddleOf D.toOuterTipDatum a‖ ≤ εψ) →
        ∀ a τ : ℂ, ‖a‖ < gammaRad r → ‖τ‖ < gammaRad r →
          ‖divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) ((r / 2) ^ 2) (-(a + ψ a / (c : ℂ))) (-τ) -
              divQ (evenPart (fun s => ampB0Of D s a)) ((r / 2) ^ 2) (-a) 0‖ ≤
            C * (δ + 1 / k + εψ + M ^ 2 + Ψ / c + ‖τ‖) := by
  obtain ⟨r₁, δ₁, k₁, C₁, hr₁, hδ₁, hk₁, hC₁, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r₂, δ₂, k₂, C₂, hr₂, hδ₂, hk₂, hC₂, hBC⟩ := ampBOf_close_ampB0Of D
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0Of_smooth D
  obtain ⟨ρg, hρg, hodd0⟩ := ampB0Of_oddPartI_zero D
  obtain ⟨Rc, hRc, hchart⟩ := exists_virV_chart
  obtain ⟨rs, δs, ks, Cs, hrs, hδs, hks, hCs, hcoarse⟩ := csub_secant_closeOf D
  refine ⟨min (min (min r₁ r₂) (min r₃ ρg)) (min (min Rc rs) 1),
    min (min (min δ₁ δ₂) δs) 1, max (max k₁ k₂) ks,
    lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hρg)) (lt_min (lt_min hRc hrs) one_pos),
    lt_min (lt_min (lt_min hδ₁ hδ₂) hδs) one_pos,
    le_max_of_le_left (le_max_of_le_left hk₁), fun r hr hrr => ?_⟩
  have hr1 : r ≤ r₁ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr3 : r ≤ r₃ := hrr.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hrρ : r ≤ ρg := hrr.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hrRc : r ≤ Rc := hrr.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hrrs : r ≤ rs := hrr.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  set R : ℝ := ρ ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hRe : R = r ^ 2 / 4 := by rw [hR, hρ]; ring
  set ρS : ℝ := 3 * r / 4 with hρS
  have hρS0 : 0 < ρS := by positivity
  have hρSr : ρS < r := by rw [hρS]; linarith
  set S : ℝ := ρS ^ 2 with hS
  have hS0 : 0 < S := by positivity
  have hSe : S = 9 * r ^ 2 / 16 := by rw [hS, hρS]; ring
  have hRS : R < S := by rw [hRe, hSe]; nlinarith only [hr]
  have hSr : S < r ^ 2 := by rw [hSe]; nlinarith only [hr]
  set K : ℝ := S * (C₃ / ρS) / (S - R) ^ 2 with hK
  have hK0 : 0 ≤ K := by have : 0 < S - R := sub_pos.2 hRS; positivity
  set CA : ℝ := C₃ + 3 * C₂ with hCA
  set C0 : ℝ := Cs / r ^ 4 + 4 * CA / R + 12 * K / ρ + 8 * C₂ / ρ ^ 2 with hC0
  have hC0pos : 0 < C0 := by
    have : 0 < Cs / r ^ 4 := by positivity
    have h2 : 0 ≤ 4 * CA / R := by positivity
    have h3 : 0 ≤ 12 * K / ρ := by positivity
    have h4 : 0 ≤ 8 * C₂ / ρ ^ 2 := by positivity
    linarith
  refine ⟨C0, hC0pos, ?_⟩
  intro δ k M εψ Ψ c F ψ hδ hδδ hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hFh hFre hψd hψb hψε a τ ha hτ
  have hδ1 : δ < δ₁ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2 : δ < δ₂ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδs' : δ < δs := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ11 : δ < 1 := hδδ.trans_le (min_le_right _ _)
  have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk2 : k₂ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hks' : ks ≤ k := (le_max_right _ _).trans hk
  have hkpos : 0 < k := by linarith [hk₁, hk1]
  have hk1_ge : 1 ≤ k := by linarith [hk₁, hk1]
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  have har : ‖a‖ < r := ha.trans_le (hra4.trans (by linarith))
  have hcs := hcoarse r hr hrrs δ k 0 εψ Ψ c (fun _ => (0 : ℂ)) ψ hδ hδs' hks' le_rfl zero_le_one hεψ0 hεψ1 hc hΨc
    (differentiableOn_const 0) (fun b _ => by simp) hψd hψb hψε a τ ha hτ
  have hVchart : ∀ s ∈ ball (0 : ℂ) r, ‖virV s a‖ < 1 / 32 ∧ DifferentiableAt ℂ (fun t => virV t a) s := fun s hs =>
    hchart s a ((mem_ball_zero_iff.mp hs).trans_le hrRc) (har.trans_le hrRc)
  have hV : ∀ s ∈ ball (0 : ℂ) r, ‖virV s a‖ < 1 / 32 := fun s hs => (hVchart s hs).1
  have hVd : DifferentiableOn ℂ (fun s => virV s a) (ball (0 : ℂ) r) := fun s hs =>
    (hVchart s hs).2.differentiableWithinAt
  have hodd := hermitian_odd hFd hFh hFre
  have hθd := differentiableOn_thetaChart hFd hVd hV
  have hθodd : ∀ s ∈ ball (0 : ℂ) r, thetaChart F (-s) a = -thetaChart F s a := fun s hs => thetaChart_neg hodd (hV s hs)
  have hθb : ∀ s ∈ ball (0 : ℂ) r, ‖thetaChart F s a‖ ≤ M := fun s hs => norm_thetaChart_le hFb (hV s hs)
  set θ : ℂ → ℂ := fun s => thetaChart F s a with hθ
  set X : ℂ → ℂ := fun s => Complex.exp (Complex.I * θ s) with hX
  set A : ℂ → ℂ := fun s => ampBOf D δ k (fun _ => (0 : ℂ)) ψ s a with hA
  have hXd : DifferentiableOn ℂ X (ball (0 : ℂ) r) := differentiableOn_exp_I_mul hθd
  have hAd : DifferentiableOn ℂ A (ball (0 : ℂ) r) := fun s hs =>
    (ampBOf_diffAt_s (hsm r hr hr1 δ k 0 Ψ (fun _ => (0 : ℂ)) ψ hδ hδ1 hk1 (differentiableOn_const 0)
      (fun b _ => by simp) hψd hψb s a (mem_ball_zero_iff.mp hs) har).2).differentiableWithinAt
  have h0d : DifferentiableOn ℂ (fun s => ampB0Of D s a) (ball (0 : ℂ) r) := by
    intro s hs
    have h := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have h0b : ∀ s ∈ ball (0 : ℂ) r, ‖ampB0Of D s a‖ ≤ C₃ := fun s hs =>
    (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).1
  set ε₀ : ℝ := δ + 1 / k + εψ with hε₀
  have hu : 0 ≤ 1 / k := by positivity
  have hε₀0 : 0 ≤ ε₀ := by rw [hε₀]; linarith
  have hε₀3 : ε₀ ≤ 3 := by
    have : 1 / k ≤ 1 := by rw [div_le_one hkpos]; exact hk1_ge
    rw [hε₀]; linarith
  have hYb : ∀ s ∈ ball (0 : ℂ) r, ‖A s - ampB0Of D s a‖ ≤ C₂ * ε₀ := fun s hs => by
    have := hBC r hr hr2 δ k 0 εψ (fun _ => (0 : ℂ)) ψ hδ hδ2 hk2 le_rfl zero_le_one hεψ0 hεψ1 (fun b _ => by simp) hψε
      s a (mem_ball_zero_iff.mp hs) har
    simpa [hε₀, hA] using this
  have hAb : ∀ s ∈ ball (0 : ℂ) r, ‖A s‖ ≤ CA := fun s hs => by
    have h1 := h0b s hs
    have h2 := hYb s hs
    have h3 : ‖A s‖ ≤ ‖ampB0Of D s a‖ + ‖A s - ampB0Of D s a‖ := by
      simpa using norm_add_le (ampB0Of D s a) (A s - ampB0Of D s a)
    nlinarith only [h1, h2, h3, hε₀3, hC₂, hCA]
  set O0 : ℂ → ℂ := oddPartI (fun s => ampB0Of D s a) with hO0
  have hO0d : DifferentiableOn ℂ O0 (ball (0 : ℂ) (r ^ 2)) := differentiableOn_oddPartI hr h0d
  have hO0z : O0 (-a) = 0 := hodd0 a (har.trans_le hrρ)
  have hYd : DifferentiableOn ℂ (fun s => A s - ampB0Of D s a) (ball (0 : ℂ) r) := hAd.sub h0d
  set E : ℂ → ℂ := evenPart A with hE
  set X1 : ℂ → ℂ := fun q => evenPart X q - 1 with hX1
  set Xo : ℂ → ℂ := oddPart X with hXo
  set Ot : ℂ → ℂ := fun q => Complex.I * divQ O0 S (-a) q with hOt
  set Dl : ℂ → ℂ := oddPart (fun s => A s - ampB0Of D s a) with hDl
  have hra_R : ra ≤ R / 4 := by rw [hRe]; linarith
  have haS : -a ∈ ball (0 : ℂ) S := by
    rw [mem_ball_zero_iff, norm_neg]
    have : ‖a‖ < R := by linarith
    linarith
  have hsub_S : ball (0 : ℂ) S ⊆ ball (0 : ℂ) (r ^ 2) := ball_subset_ball hSr.le
  have hEd : DifferentiableOn ℂ E (ball (0 : ℂ) S) := (differentiableOn_evenPart hr hAd).mono hsub_S
  have hX1d : DifferentiableOn ℂ X1 (ball (0 : ℂ) S) := ((differentiableOn_evenPart hr hXd).sub_const 1).mono hsub_S
  have hXod : DifferentiableOn ℂ Xo (ball (0 : ℂ) S) := (differentiableOn_oddPart hr hXd).mono hsub_S
  have hOtd : DifferentiableOn ℂ Ot (ball (0 : ℂ) S) := (differentiableOn_divQ_fst hS0 hSr hO0d haS).const_mul Complex.I
  have hDld : DifferentiableOn ℂ Dl (ball (0 : ℂ) S) := (differentiableOn_oddPart hr hYd).mono hsub_S
  have hRr2 : R < r ^ 2 := by rw [hRe]; nlinarith only [hr]
  have hsphr : ∀ ζ ∈ sphere (0 : ℂ) R, ζ ∈ ball (0 : ℂ) (r ^ 2) := fun ζ hζ => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRr2
  have hsphn : ∀ ζ ∈ sphere (0 : ℂ) R, ‖ζ‖ = ρ ^ 2 := fun ζ hζ => mem_sphere_zero_iff_norm.mp hζ
  have bE : ∀ ζ ∈ sphere (0 : ℂ) R, ‖E ζ‖ ≤ CA := fun ζ hζ => norm_evenPart_le hr hAb (hsphr ζ hζ)
  have b1 : ∀ ζ ∈ sphere (0 : ℂ) R, ‖X1 ζ‖ ≤ M ^ 2 := fun ζ hζ =>
    norm_evenPart_exp_sub_one_le hr hθodd hθb hM1 (hsphr ζ hζ)
  have bo : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Xo ζ‖ ≤ 2 * M / ρ := fun ζ hζ =>
    norm_oddPart_exp_le hρ0 hρr hθodd hθb hM1 (hsphn ζ hζ)
  have hO0S : ∀ ζ ∈ sphere (0 : ℂ) S, ‖O0 ζ‖ ≤ C₃ / ρS := fun ζ hζ =>
    norm_oddPartI_le hρS0 hρSr h0d h0b (by rw [mem_sphere_zero_iff_norm.mp hζ])
  have hc1R : ‖-a‖ ≤ R := by rw [norm_neg]; linarith
  have bK : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Ot ζ‖ ≤ K := fun ζ hζ => by
    have h := norm_divQ_le hS0 hRS hO0S hc1R (show ‖ζ‖ ≤ R from (mem_sphere_zero_iff_norm.mp hζ).le)
    simp only [hOt, norm_mul, Complex.norm_I, one_mul]; exact h
  have bd : ∀ ζ ∈ sphere (0 : ℂ) R, ‖Dl ζ‖ ≤ C₂ * ε₀ / ρ := fun ζ hζ =>
    norm_oddPart_le hρ0 hρr hYd hYb (by rw [hsphn ζ hζ])
  have hdecomp : ∀ ζ ∈ sphere (0 : ℂ) R, oddPart A ζ = (ζ + a) * Ot ζ + Dl ζ := fun ζ hζ => by
    have hζS : ζ ∈ ball (0 : ℂ) S := by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRS
    have h1 := oddPart_sub' hr hAd h0d ζ
    have h2 := divQ_eq hS0 hSr hO0d haS hζS
    rw [hO0z, sub_zero] at h2
    have h3 : oddPart (fun s => ampB0Of D s a) ζ = Complex.I * O0 ζ := (I_mul_oddPartI _ ζ).symm
    simp only [hOt, hDl]
    have h4 : oddPart A ζ = oddPart (fun s => A s - ampB0Of D s a) ζ + oddPart (fun s => ampB0Of D s a) ζ := by
      linear_combination (-1 : ℂ) * h1
    rw [h4, h3, h2]; ring
  have hdiff : ∀ ζ ∈ sphere (0 : ℂ) R, evenPart (fun s => A s * X s) ζ - E ζ =
      E ζ * X1 ζ + ζ * ((ζ + a) * Ot ζ + Dl ζ) * Xo ζ := fun ζ hζ => by
    rw [evenPart_mul A X ζ, hdecomp ζ hζ]; simp only [hX1, hXo, hE]; ring
  have hBA : ∀ s ∈ ball (0 : ℂ) r, ampBOf D δ k F ψ s a = A s * X s := fun s hs => by
    rw [ampBOf_factor D δ k ψ hFh hodd (hV s hs)]
    simp only [hA, hX, hθ, exp_I_thetaChart]
  set c' : ℂ := -(a + ψ a / (c : ℂ)) with hc'
  set q' : ℂ := -τ with hq'
  have hψc : ‖ψ a / (c : ℂ)‖ ≤ Ψ / c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact div_le_div_of_nonneg_right (hψb a (mem_ball_zero_iff.mpr har)) hc.le
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨcra : Ψ / c ≤ ra := by rw [div_le_iff₀ hc]; linarith
  have hc1 : ‖c'‖ ≤ R / 2 := by
    rw [hc', norm_neg]
    calc ‖a + ψ a / (c : ℂ)‖ ≤ ‖a‖ + ‖ψ a / (c : ℂ)‖ := norm_add_le _ _
      _ ≤ R / 2 := by linarith only [ha, hψc, hΨcra, hra_R]
  have hq1 : ‖q'‖ ≤ R / 2 := by rw [hq', norm_neg]; linarith
  have hcR : ‖c'‖ < R := by linarith
  have hqR : ‖q'‖ < R := by linarith
  have hAXd : DifferentiableOn ℂ (evenPart (fun s => A s * X s)) (ball (0 : ℂ) (r ^ 2)) :=
    differentiableOn_evenPart hr (hAd.mul hXd)
  have hcAX : ContinuousOn (evenPart (fun s => A s * X s)) (sphere (0 : ℂ) R) := hAXd.continuousOn.mono hsphr
  have hcE : ContinuousOn E (sphere (0 : ℂ) R) := (differentiableOn_evenPart hr hAd).continuousOn.mono hsphr
  have hEB : divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) R c' q' = divQ (evenPart (fun s => A s * X s)) R c' q' :=
    divQ_congr_sphere hR0.le (fun ζ hζ => evenPart_congr_ball hr hBA (hsphr ζ hζ)) c' q'
  have hsubAX := divQ_sub hR0 hcAX hcE hcR hqR
  have hT : divQ (fun z => evenPart (fun s => A s * X s) z - E z) R c' q' =
      divQ (fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q) R c' q' :=
    divQ_congr_sphere hR0.le hdiff c' q'
  have hP := divQ_perturb_bound hR0 hRS hEd hX1d hXod hOtd hDld bE b1 bo bK bd a c' q' hc1 hq1
  set u : ℝ := Ψ / c + ‖τ‖ with hu_def
  have hu0 : 0 ≤ u := by
    have : 0 ≤ Ψ / c := by positivity
    have := norm_nonneg τ
    rw [hu_def]; linarith
  have hnode : ‖a + c' + q'‖ ≤ u := by
    have e : a + c' + q' = -(ψ a / (c : ℂ)) - τ := by rw [hc', hq']; ring
    rw [e]
    calc ‖-(ψ a / (c : ℂ)) - τ‖ ≤ ‖-(ψ a / (c : ℂ))‖ + ‖τ‖ := norm_sub_le _ _
      _ ≤ u := by rw [norm_neg]; linarith
  have hqu : ‖q'‖ ≤ u := by
    rw [hq', norm_neg, hu_def]
    have : 0 ≤ Ψ / c := by positivity
    linarith
  have hnodes : R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖ ≤ (3 * R / 2) * u := by
    have h1 : R * ‖a + c' + q'‖ ≤ R * u := mul_le_mul_of_nonneg_left hnode hR0.le
    have h2 : ‖c'‖ * ‖q'‖ ≤ (R / 2) * u := mul_le_mul hc1 hqu (norm_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hx1 : 2 * M / ρ ≤ 2 / ρ := div_le_div_of_nonneg_right (by linarith) hρ0.le
  have hKx : K * (2 * M / ρ) ≤ K * (2 / ρ) := mul_le_mul_of_nonneg_left hx1 hK0
  have hbr : CA * M ^ 2 + (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) +
      R * (C₂ * ε₀ / ρ * (2 * M / ρ)) ≤
      CA * M ^ 2 + (3 * R / 2) * u * (K * (2 / ρ)) + R * (C₂ * ε₀ / ρ * (2 / ρ)) := by
    have h1 := mul_le_mul hnodes hKx (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ C₂ * ε₀ / ρ)
    have h3 := mul_le_mul_of_nonneg_left h2 hR0.le
    linarith only [h1, h3]
  have hPfin : ‖divQ (fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q) R c' q'‖ ≤
      (4 * CA / R) * M ^ 2 + (12 * K / ρ) * u + (8 * C₂ / ρ ^ 2) * ε₀ := by
    refine hP.trans ?_
    have e : R * (CA * M ^ 2 + (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) +
        R * (C₂ * ε₀ / ρ * (2 * M / ρ))) / (R / 2) ^ 2 =
        (4 / R) * (CA * M ^ 2 + (R * ‖a + c' + q'‖ + ‖c'‖ * ‖q'‖) * (K * (2 * M / ρ)) +
        R * (C₂ * ε₀ / ρ * (2 * M / ρ))) := by field_simp; ring
    rw [e]
    calc (4 / R) * _ ≤ (4 / R) * (CA * M ^ 2 + (3 * R / 2) * u * (K * (2 / ρ)) + R * (C₂ * ε₀ / ρ * (2 / ρ))) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = (4 * CA / R) * M ^ 2 + (12 * K / ρ) * u + (8 * C₂ / ρ ^ 2) * ε₀ := by field_simp; ring
  have hsplit : divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) R c' q' - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) 0 =
      (divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) R c' q' - divQ E R c' q') +
      (divQ E R c' q' - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) 0) := by ring
  have hd1 : divQ (evenPart (fun s => ampBOf D δ k F ψ s a)) R c' q' - divQ E R c' q' =
      divQ (fun q => E q * X1 q + q * ((q + a) * Ot q + Dl q) * Xo q) R c' q' := by
    rw [hEB, ← hsubAX, hT]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [hd1]
  have hcs' : ‖divQ E R c' q' - divQ (evenPart (fun s => ampB0Of D s a)) R (-a) 0‖ ≤
      (Cs / r ^ 4) * (δ + 1 / k + 0 + εψ + Ψ / c + ‖τ‖) := hcs
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hΨc0 : 0 ≤ Ψ / c := by positivity
  have ht := norm_nonneg τ
  have hn1 : 0 ≤ Cs / r ^ 4 := by positivity
  have hn2 : 0 ≤ 4 * CA / R := by positivity
  have hn3 : 0 ≤ 12 * K / ρ := by positivity
  have hn4 : 0 ≤ 8 * C₂ / ρ ^ 2 := by positivity
  have hH : (Cs / r ^ 4) * (δ + 1 / k + 0 + εψ + Ψ / c + ‖τ‖) +
      ((4 * CA / R) * M ^ 2 + (12 * K / ρ) * u + (8 * C₂ / ρ ^ 2) * ε₀) ≤
      C0 * (δ + 1 / k + εψ + M ^ 2 + Ψ / c + ‖τ‖) := by
    rw [hC0, hu_def, hε₀]
    nlinarith only [mul_nonneg hn1 hM2, mul_nonneg hn2 hΨc0, mul_nonneg hn2 ht, mul_nonneg hn2 hu,
      mul_nonneg hn2 hεψ0, mul_nonneg hn2 hδ.le, mul_nonneg hn3 hM2, mul_nonneg hn3 hu, mul_nonneg hn3 hεψ0,
      mul_nonneg hn3 hδ.le, mul_nonneg hn4 hM2, mul_nonneg hn4 hΨc0, mul_nonneg hn4 ht,
      mul_nonneg hn4 hu, mul_nonneg hn4 hεψ0, mul_nonneg hn4 hδ.le, mul_nonneg hn1 hΨc0, mul_nonneg hn1 ht,
      mul_nonneg hn1 hu, mul_nonneg hn1 hεψ0, mul_nonneg hn1 hδ.le, mul_nonneg hn2 hM2, mul_nonneg hn3 hΨc0,
      mul_nonneg hn3 ht]
  linarith only [hcs', hPfin, hH]

lemma csubUpOf_eq_divQ {D : UpperDatum} {r : ℝ} (hr : 0 < r) {rB : ℝ} (hrB : r ≤ rB)
    (hdivB : ∀ R : ℝ, 0 < R → R < rB ^ 2 → ∀ a : ℝ, |a| < R →
      divQ (evenPart (fun s => ampB0Of D s (a : ℂ))) R (-(a : ℂ)) 0 =
        if a = 0 then deriv (fun q : ℂ => D.B0ev q 0) 0 else (D.B0ev 0 (a : ℂ) - D.B0ev (-(a : ℂ)) (a : ℂ)) / (a : ℂ))
    {x : ℝ} (hx : |aOfX x| < (r / 2) ^ 2) :
    D.CsubUp x = -2 * Real.sqrt (2 * π / (3 * x)) *
      (divQ (evenPart (fun s => ampB0Of D s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2) (-((aOfX x : ℝ) : ℂ)) 0).re := by
  have hR : 0 < (r / 2) ^ 2 := by positivity
  have hRB : (r / 2) ^ 2 < rB ^ 2 := by nlinarith only [hr, hrB]
  rw [hdivB _ hR hRB _ hx, D.hCsubUp_eq x]
  split_ifs <;> rfl

/-- **`D.CsubUp` precision, in the form of the `E4Of D` `Ẽ` assembly** (`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem csubUp_precision_of_E0Of (D : UpperDatum) (h0 : E0Of D.toOuterTipDatum) (h0' : E0ii'Of D.toOuterTipDatum) :
    ∃ r₀ k₀ : ℝ, 0 < r₀ ∧ 8 ≤ k₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ C rw δ₁ : ℝ, 0 < C ∧ 0 < rw ∧ 0 < δ₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₁ →
        ∀ (c M Ψ α : ℝ) (F ψt : ℂ → ℂ), k₀ ≤ c → 0 ≤ M → M ≤ 1 → 0 < α → Ψ ≤ c * gammaRad r →
          DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
          (∀ v : ℝ, |v| < 1 / 32 → (F ((v : ℂ) + Complex.I / 2)).re = 0) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
          (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ)) →
          ∀ x : ℝ, |x - xiStar| < rw →
            |-2 * Real.sqrt (2 * π / (3 * x)) *
                (divQ (evenPart (fun s => ampBOf D δ c F ψt s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2)
                  (-(((aOfX x : ℝ) : ℂ) + ψt ((aOfX x : ℝ) : ℂ) / (c : ℂ))) (-(((sigmaDelta δ (aOfX x) : ℝ) : ℂ) ^ 2))).re -
              D.CsubUp x| ≤ C * (δ + 1 / c + M ^ 2 + Ψ / c) := by
  obtain ⟨τ0, C₁, hτ0, hC₁, hΨ⟩ := psiTilde_close_of_E0Of D.toOuterTipDatum h0 h0'
  obtain ⟨r₁, δ₁', k₀, hr₁, hδ₁', hk₀, hherm⟩ := csub_secant_close_hermOf D
  obtain ⟨rB, hrB, hdivB⟩ := divQ_ampB0Of_eq D
  obtain ⟨rc, κ, a₁, hrc, hκ, ha₁, Hc⟩ := upperTip_chart
  obtain ⟨r₀', δ₀', C₀, hr₀', hδ₀', hC₀, htwo⟩ := sigmaDelta_two_sided
  have hK : 0 < psiKtip := psiKtip_pos
  refine ⟨min (min r₁ (psiKtip * τ0)) rB, k₀, lt_min (lt_min hr₁ (by positivity)) hrB, hk₀, fun r hr hrr => ?_⟩
  have hrr₁ : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrK : r ≤ psiKtip * τ0 := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrB' : r ≤ rB := hrr.trans (min_le_right _ _)
  obtain ⟨C, hC, hmain⟩ := hherm r hr hrr₁
  set g : ℝ := gammaRad r with hg
  have hgpos : 0 < g := gammaRad_pos hr
  have hg2 : g < (r / 2) ^ 2 := by have := gammaRad_le_sq r; nlinarith only [this, hr]
  have hξ := xiStar_pos
  set K0 : ℝ := 2 * Real.sqrt (4 * π / (3 * xiStar)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set Cf : ℝ := K0 * C * (1 + C₁ + C₀ ^ 2) with hCf
  refine ⟨Cf + 1, min (min rc (κ * min g r₀')) (xiStar / 2),
    min (min (min δ₁' δ₀') (min (1 / 4) 1)) (min (1 / (C₁ + 1)) (g / (C₀ ^ 2 + 1))), by positivity,
    lt_min (lt_min hrc (mul_pos hκ (lt_min hgpos hr₀'))) (by positivity),
    lt_min (lt_min (lt_min hδ₁' hδ₀') (lt_min (by norm_num) one_pos)) (lt_min (by positivity) (by positivity)),
    fun δ hδ hδδ => ?_⟩
  have hδ1 : δ < δ₁' := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2 : δ < δ₀' := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ1' : δ < 1 := hδδ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδC : δ < 1 / (C₁ + 1) := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδg : δ < g / (C₀ ^ 2 + 1) := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : C₁ * δ ≤ 1 := by
    have h1 : δ * (C₁ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδC
    nlinarith only [h1, hδ, hC₁]
  have hC₀δ : C₀ ^ 2 * δ < g := by
    have h1 : δ * (C₀ ^ 2 + 1) < g := by rwa [lt_div_iff₀ (by positivity)] at hδg
    nlinarith only [h1, hδ, sq_nonneg C₀]
  obtain ⟨Ψc, hd, hreal, hb, hcl⟩ := hΨ δ hδ hδ4
  intro c M Ψ α F ψt hc hM0 hM1 hα hΨc hFd hFb hFh hFre hψd hψb hψα x hx
  have hcpos : 0 < c := by linarith [hk₀, hc]
  have heq := eq_psiTildeOf_of_agree D.toOuterTipDatum rfl hr hα hτ0 hψd hψα hd hreal
  have hψε : ∀ a ∈ ball (0 : ℂ) r, ‖ψt a - psi0SaddleOf D.toOuterTipDatum a‖ ≤ C₁ * δ := fun a ha => by
    have ham : a ∈ ball (0 : ℂ) (min r (psiKtip * τ0)) := by rwa [min_eq_left hrK]
    rw [heq a ham]
    exact hcl a (ball_subset_ball hrK ha)
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hxrc : |x - xiStar| < rc := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxκ : |x - xiStar| < κ * min g r₀' := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxξ : |x - xiStar| < xiStar / 2 := hx.trans_le (min_le_right _ _)
  obtain ⟨-, hk, -, -, -, -, -⟩ := Hc x hxrc
  have hamin : |aOfX x| < min g r₀' := by
    by_contra hcon; push Not at hcon; nlinarith only [hk, hxκ, hcon, hκ]
  have hag : |aOfX x| < g := hamin.trans_le (min_le_left _ _)
  have har₀ : |aOfX x| < r₀' := hamin.trans_le (min_le_right _ _)
  have hxpos : xiStar / 2 ≤ x := by linarith [(abs_lt.mp hxξ).1]
  have hx0 : 0 < x := by linarith
  obtain ⟨-, hσup⟩ := htwo (aOfX x) δ har₀ hδ hδ2
  set σ : ℝ := sigmaDelta δ (aOfX x) with hσ
  have hσ0 : 0 ≤ σ := Real.sInf_nonneg (fun y hy => hy.1.le)
  have hσ2 : σ ^ 2 ≤ C₀ ^ 2 * δ := by
    calc σ ^ 2 ≤ (C₀ * δ) ^ 2 := pow_le_pow_left₀ hσ0 hσup 2
      _ = C₀ ^ 2 * δ ^ 2 := by ring
      _ ≤ C₀ ^ 2 * δ := mul_le_mul_of_nonneg_left (by nlinarith only [hδ, hδ1']) (sq_nonneg _)
  have hnaC : ‖((aOfX x : ℝ) : ℂ)‖ < g := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hnτ : ‖((σ : ℝ) : ℂ) ^ 2‖ < g := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ0]; exact lt_of_le_of_lt hσ2 hC₀δ
  have hnτ' : ‖((σ : ℝ) : ℂ) ^ 2‖ ≤ C₀ ^ 2 * δ := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ0]; exact hσ2
  have h := hmain δ c M (C₁ * δ) Ψ c F ψt hδ hδ1 hc hM0 hM1 (mul_nonneg hC₁.le hδ.le) hCδ hcpos hΨc hFd hFb hFh hFre
    hψd hψb hψε _ _ hnaC hnτ
  rw [csubUpOf_eq_divQ hr hrB' hdivB (hag.trans hg2)]
  have hsqle : 2 * Real.sqrt (2 * π / (3 * x)) ≤ K0 := by
    rw [hK0]
    have : Real.sqrt (2 * π / (3 * x)) ≤ Real.sqrt (4 * π / (3 * xiStar)) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hxpos, Real.pi_pos, hξ]
    linarith
  set Dd : ℂ := divQ (evenPart (fun s => ampBOf D δ c F ψt s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2)
    (-(((aOfX x : ℝ) : ℂ) + ψt ((aOfX x : ℝ) : ℂ) / (c : ℂ))) (-(((σ : ℝ) : ℂ) ^ 2)) with hDd
  set D0 : ℂ := divQ (evenPart (fun s => ampB0Of D s ((aOfX x : ℝ) : ℂ))) ((r / 2) ^ 2) (-((aOfX x : ℝ) : ℂ)) 0 with hD0
  have hdiff : |-2 * Real.sqrt (2 * π / (3 * x)) * Dd.re - -2 * Real.sqrt (2 * π / (3 * x)) * D0.re| ≤
      K0 * ‖Dd - D0‖ := by
    have e : -2 * Real.sqrt (2 * π / (3 * x)) * Dd.re - -2 * Real.sqrt (2 * π / (3 * x)) * D0.re =
        -(2 * Real.sqrt (2 * π / (3 * x))) * (Dd - D0).re := by simp only [Complex.sub_re]; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (2 * π / (3 * x)))]
    exact mul_le_mul hsqle (Complex.abs_re_le_norm _) (abs_nonneg _) hK00
  refine hdiff.trans ?_
  have hterm : δ + 1 / c + C₁ * δ + M ^ 2 + Ψ / c + ‖((σ : ℝ) : ℂ) ^ 2‖ ≤
      (1 + C₁ + C₀ ^ 2) * (δ + 1 / c + M ^ 2 + Ψ / c) := by
    have hcinv : 0 ≤ 1 / c := by positivity
    have hΨc0 : 0 ≤ Ψ / c := by positivity
    have hM20 : 0 ≤ M ^ 2 := sq_nonneg _
    nlinarith only [hnτ', hδ.le, hcinv, hΨc0, hM20, hC₁.le, sq_nonneg C₀, mul_nonneg hC₁.le hδ.le,
      mul_nonneg hC₁.le hcinv, mul_nonneg hC₁.le hM20, mul_nonneg hC₁.le hΨc0,
      mul_nonneg (sq_nonneg C₀) hcinv, mul_nonneg (sq_nonneg C₀) hM20, mul_nonneg (sq_nonneg C₀) hΨc0]
  calc K0 * ‖Dd - D0‖ ≤ K0 * (C * (δ + 1 / c + C₁ * δ + M ^ 2 + Ψ / c + ‖((σ : ℝ) : ℂ) ^ 2‖)) :=
        mul_le_mul_of_nonneg_left h hK00
    _ ≤ K0 * (C * ((1 + C₁ + C₀ ^ 2) * (δ + 1 / c + M ^ 2 + Ψ / c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm hC.le) hK00
    _ = Cf * (δ + 1 / c + M ^ 2 + Ψ / c) := by rw [hCf]; ring
    _ ≤ (Cf + 1) * (δ + 1 / c + M ^ 2 + Ψ / c) := by
        have : 0 ≤ δ + 1 / c + M ^ 2 + Ψ / c := by positivity
        nlinarith only [this]

/-! ### 4. Global `C¹` `C_pre^{(D)}` with positivity, derivative bound, and quadratic-in-`M` `B0ev` closeness -/

/-- Direct Hermitian closeness `‖gammaFunOf D - D.B0ev(-a, a)‖ ≤ C (δ + 1/k + M² + 1/c)` for real `a` near `0`. -/
lemma gammaFunOf_close_B0ev (D : UpperDatum) (h0 : E0Of D.toOuterTipDatum) (h0' : E0ii'Of D.toOuterTipDatum) :
    ∃ r₀ k₀ : ℝ, 0 < r₀ ∧ 8 ≤ k₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α Ψ' : ℝ, 0 < α → 0 ≤ Ψ' →
      ∃ δ₀ C c₀ a₀ : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c₀ ∧ 0 < a₀ ∧ a₀ ≤ gammaRad r ∧
        ∀ (δ k c M : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → c₀ ≤ c → 0 ≤ M → M ≤ 1 / 2 →
          DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
          (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
          (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ') →
          (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ)) →
          ∀ a : ℝ, |a| < a₀ →
            ‖gammaFunOf D δ k c F ψt (a : ℂ) - D.B0ev (-(a : ℂ)) (a : ℂ)‖ ≤
              C * (δ + 1 / k + M ^ 2 + 1 / c) := by
  obtain ⟨τ0, Cψ, hτ0, hCψ, hΨ⟩ := psiTilde_close_of_E0Of D.toOuterTipDatum h0 h0'
  obtain ⟨r₁, δ₁, k₁, C₁, hr₁, hδ₁, hk₁, hC₁, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r₂, δ₂, k₂, C₂, hr₂, hδ₂, hk₂, hC₂, hBC⟩ := ampBOf_close_ampB0Of D
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0Of_smooth D
  obtain ⟨ρg, hρg, hodd0⟩ := ampB0Of_oddPartI_zero D
  obtain ⟨Rc, hRc, hchart⟩ := exists_virV_chart
  obtain ⟨rB, hrB, hB0ev⟩ := D.hB0ev_eq
  have hK : 0 < psiKtip := psiKtip_pos
  refine ⟨min (min (min r₁ r₂) (min r₃ ρg)) (min (min Rc rB) (min (psiKtip * τ0) 1)), max k₁ k₂,
    lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hρg)) (lt_min (lt_min hRc hrB) (lt_min (by positivity) one_pos)),
    le_max_of_le_left hk₁, fun r hr hrr α Ψ' hα hΨ' => ?_⟩
  have hr1 : r ≤ r₁ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr3 : r ≤ r₃ := hrr.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hrρ : r ≤ ρg := hrr.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hrRc : r ≤ Rc := hrr.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hrB' : r ≤ rB := hrr.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hrK : r ≤ psiKtip * τ0 := hrr.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  set R : ℝ := ρ ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hRr : R < r ^ 2 := by rw [hR, hρ]; nlinarith only [hr]
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  set L0 : ℝ := R * C₃ / (R - R / 2) ^ 2 with hL0
  set L1 : ℝ := R * (C₃ / ρ) / (R - R / 2) ^ 2 with hL1
  set CA : ℝ := C₃ + 3 * C₂ with hCA
  set K_ev : ℝ := C₂ * (1 + Cψ) + L0 * Ψ' with hKev
  set K_od : ℝ := C₂ * (1 + Cψ) / ρ + L1 * Ψ' with hKod
  set Cfin : ℝ := K_ev + CA + 2 * R / ρ * K_od + 1 with hCfin
  have hCfin0 : 0 < Cfin := by
    have h1 : 0 ≤ L0 := by positivity
    have h2 : 0 ≤ L1 := by positivity
    have h3 : 0 ≤ K_ev := by positivity
    have h4 : 0 ≤ K_od := by positivity
    have h5 : 0 < CA := by positivity
    positivity
  set δ₀ : ℝ := min (min (min δ₁ δ₂) (1 / 4)) (min (1 / (Cψ + 1)) 1) with hδ₀def
  have hδ₀0 : 0 < δ₀ := lt_min (lt_min (lt_min hδ₁ hδ₂) (by norm_num)) (lt_min (by positivity) one_pos)
  refine ⟨δ₀, Cfin, max (Ψ' / ra + 1) 1, ra, hδ₀0, hCfin0, by positivity, hra0, le_rfl, ?_⟩
  intro δ k c M F ψt hδ hδδ hk hc hM0 hM2 hFd hFb hFh hFre hψd hψb hψneg a ha
  have hδ1 : δ < δ₁ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2 : δ < δ₂ := hδδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδC : δ < 1 / (Cψ + 1) := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1' : δ < 1 := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  have hkpos : 0 < k := by linarith [hk₁, hk1]
  have hk1_ge : 1 ≤ k := by linarith [hk₁, hk1]
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hΨcra : Ψ' / c ≤ ra := by
    have h1 : Ψ' / ra ≤ c := by linarith [(le_max_left _ _).trans hc]
    rwa [div_le_iff₀ hcpos, mul_comm, ← div_le_iff₀ hra0]
  have hCψδ : Cψ * δ ≤ 1 := by
    have h1 : δ * (Cψ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδC
    nlinarith only [h1, hδ, hCψ]
  obtain ⟨Ψc, hdΨ, hrealΨ, hbΨ, hclΨ⟩ := hΨ δ hδ hδ4
  have heqΨ := eq_psiTildeOf_of_agree D.toOuterTipDatum rfl hr hα hτ0 hψd hψneg hdΨ hrealΨ
  have hψε : ∀ z ∈ ball (0 : ℂ) r, ‖ψt z - psi0SaddleOf D.toOuterTipDatum z‖ ≤ Cψ * δ := fun z hz => by
    have hzm : z ∈ ball (0 : ℂ) (min r (psiKtip * τ0)) := by rwa [min_eq_left hrK]
    rw [heqΨ z hzm]; exact hclΨ z (ball_subset_ball hrK hz)
  have haC : ‖(a : ℂ)‖ < ra := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have har : ‖(a : ℂ)‖ < r := haC.trans_le (hra4.trans (by linarith))
  have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr har
  have hψc : ‖ψt (a : ℂ) / (c : ℂ)‖ ≤ Ψ' / c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    exact div_le_div_of_nonneg_right (hψb _ ha_ball) hcpos.le
  set q : ℂ := -((a : ℂ) + ψt (a : ℂ) / (c : ℂ)) with hqdef
  have hqn : ‖q‖ ≤ 2 * ra := by
    rw [hqdef, norm_neg]
    calc ‖(a : ℂ) + ψt (a : ℂ) / (c : ℂ)‖ ≤ ‖(a : ℂ)‖ + ‖ψt (a : ℂ) / (c : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ra := by linarith
  have hqR2 : ‖q‖ ≤ R / 2 := by rw [hR, hρ]; nlinarith only [hqn, hra32, sq_nonneg r]
  have haR2 : ‖-(a : ℂ)‖ ≤ R / 2 := by rw [norm_neg, hR, hρ]; nlinarith only [haC, hra32, sq_nonneg r]
  have hqR : q ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_of_le_of_lt hqR2 (by linarith))
  have haR : -(a : ℂ) ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_of_le_of_lt haR2 (by linarith))
  have hqr2 : q ∈ ball (0 : ℂ) (r ^ 2) := ball_subset_ball hRr.le hqR
  have hVchart : ∀ s ∈ ball (0 : ℂ) r, ‖virV s (a : ℂ)‖ < 1 / 32 ∧ DifferentiableAt ℂ (fun t => virV t (a : ℂ)) s :=
    fun s hs => hchart s (a : ℂ) ((mem_ball_zero_iff.mp hs).trans_le hrRc) (har.trans_le hrRc)
  have hV : ∀ s ∈ ball (0 : ℂ) r, ‖virV s (a : ℂ)‖ < 1 / 32 := fun s hs => (hVchart s hs).1
  have hVd : DifferentiableOn ℂ (fun s => virV s (a : ℂ)) (ball (0 : ℂ) r) := fun s hs =>
    (hVchart s hs).2.differentiableWithinAt
  have hodd := hermitian_odd hFd hFh (fun v _ => hFre v)
  have hθd := differentiableOn_thetaChart hFd hVd hV
  have hθodd : ∀ s ∈ ball (0 : ℂ) r, thetaChart F (-s) (a : ℂ) = -thetaChart F s (a : ℂ) :=
    fun s hs => thetaChart_neg hodd (hV s hs)
  have hθb : ∀ s ∈ ball (0 : ℂ) r, ‖thetaChart F s (a : ℂ)‖ ≤ M := fun s hs => norm_thetaChart_le hFb (hV s hs)
  set X : ℂ → ℂ := fun s => Complex.exp (Complex.I * thetaChart F s (a : ℂ)) with hX
  set A : ℂ → ℂ := fun s => ampBOf D δ k (fun _ => (0 : ℂ)) ψt s (a : ℂ) with hA
  have hXd : DifferentiableOn ℂ X (ball (0 : ℂ) r) := differentiableOn_exp_I_mul hθd
  have hAd : DifferentiableOn ℂ A (ball (0 : ℂ) r) := fun s hs =>
    (ampBOf_diffAt_s (hsm r hr hr1 δ k 0 Ψ' (fun _ => (0 : ℂ)) ψt hδ hδ1 hk1 (differentiableOn_const 0)
      (fun b _ => by simp) hψd hψb s (a : ℂ) (mem_ball_zero_iff.mp hs) har).2).differentiableWithinAt
  have h0d : DifferentiableOn ℂ (fun s => ampB0Of D s (a : ℂ)) (ball (0 : ℂ) r) := by
    intro s hs
    have h := (h₃ s (a : ℂ) ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (s, (a : ℂ)) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun t : ℂ => (t, (a : ℂ))) s hd hi).differentiableWithinAt
  have h0b : ∀ s ∈ ball (0 : ℂ) r, ‖ampB0Of D s (a : ℂ)‖ ≤ C₃ := fun s hs =>
    (h₃ s (a : ℂ) ((mem_ball_zero_iff.mp hs).trans_le hr3) (har.trans_le hr3)).1
  set ε₀ : ℝ := δ + 1 / k + Cψ * δ with hε₀
  have hε₀3 : ε₀ ≤ 3 := by
    have : 1 / k ≤ 1 := by rw [div_le_one hkpos]; exact hk1_ge
    rw [hε₀]; linarith
  have hYb : ∀ s ∈ ball (0 : ℂ) r, ‖A s - ampB0Of D s (a : ℂ)‖ ≤ C₂ * ε₀ := fun s hs => by
    have := hBC r hr hr2 δ k 0 (Cψ * δ) (fun _ => (0 : ℂ)) ψt hδ hδ2 hk2 le_rfl zero_le_one
      (mul_nonneg hCψ.le hδ.le) hCψδ (fun b _ => by simp) hψε s (a : ℂ) (mem_ball_zero_iff.mp hs) har
    simpa [hε₀, hA] using this
  have hAb : ∀ s ∈ ball (0 : ℂ) r, ‖A s‖ ≤ CA := fun s hs => by
    have h1 := h0b s hs; have h2 := hYb s hs
    have h3 : ‖A s‖ ≤ ‖ampB0Of D s (a : ℂ)‖ + ‖A s - ampB0Of D s (a : ℂ)‖ := by
      simpa using norm_add_le (ampB0Of D s (a : ℂ)) (A s - ampB0Of D s (a : ℂ))
    nlinarith only [h1, h2, h3, hε₀3, hC₂, hCA]
  have hBA : ∀ s ∈ ball (0 : ℂ) r, ampBOf D δ k F ψt s (a : ℂ) = A s * X s := fun s hs => by
    rw [ampBOf_factor D δ k ψt hFh hodd (hV s hs)]; simp only [hA, hX, exp_I_thetaChart]
  -- `D.B0ev (-a) a = evenPart (ampB0Of D · a) (-a)`
  have hB0eq : D.B0ev (-(a : ℂ)) (a : ℂ) = evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ)) := by
    have ha_rB : |a| < rB := by
      have : |a| < r := by rwa [Complex.norm_real, Real.norm_eq_abs] at har
      exact this.trans_le hrB'
    have hna_rB : ‖-(a : ℂ)‖ < rB ^ 2 := by
      have h1 : ‖-(a : ℂ)‖ < R := mem_ball_zero_iff.mp haR
      have h2 : R < rB ^ 2 := hRr.trans_le (pow_le_pow_left₀ hr.le hrB' 2)
      exact h1.trans h2
    exact hB0ev a ha_rB (-(a : ℂ)) hna_rB
  -- Decompose `gammaFunOf D - D.B0ev = (Ev(A) q - Ev(B0) (-a)) + Ev(A) q * (Ev(X) q - 1) + q * Od(A) q * Od(X) q`
  have hEv_eq : gammaFunOf D δ k c F ψt (a : ℂ) = evenPart A q * evenPart X q + q * (oddPart A q * oddPart X q) := by
    unfold gammaFunOf
    rw [← hqdef, evenPart_congr_ball hr hBA hqr2, evenPart_mul]
  -- (1) `‖Ev(A) q - Ev(B0) (-a)‖ ≤ C₂ ε₀ + L0 (Ψ'/c)`
  have hEv1 : ‖evenPart A q - evenPart (fun s => ampB0Of D s (a : ℂ)) q‖ ≤ C₂ * ε₀ := by
    rw [← evenPart_sub']
    exact norm_evenPart_le (r := r) (M := C₂ * ε₀) hr hYb hqr2
  have hEv2 : ‖evenPart (fun s => ampB0Of D s (a : ℂ)) q - evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ))‖ ≤
      L0 * (Ψ' / c) := by
    have hE0d := differentiableOn_evenPart hr h0d
    have hsph : ∀ ζ ∈ sphere (0 : ℂ) R, ‖evenPart (fun s => ampB0Of D s (a : ℂ)) ζ‖ ≤ C₃ := fun ζ hζ =>
      norm_evenPart_le hr h0b (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRr)
    have hlip := divQ_eq hR0 hRr hE0d haR hqR
    have hbd := norm_divQ_le hR0 (by linarith : R / 2 < R) hsph haR2 hqR2
    have hsh : q - -(a : ℂ) = -(ψt (a : ℂ) / (c : ℂ)) := by rw [hqdef]; ring
    rw [hlip, norm_mul, hsh, norm_neg, mul_comm]
    exact mul_le_mul hbd hψc (norm_nonneg _) (by positivity)
  -- (2) `‖Ev(A) q * (Ev(X) q - 1)‖ ≤ CA * M^2`
  have hEvX : ‖evenPart A q * (evenPart X q - 1)‖ ≤ CA * M ^ 2 := by
    rw [norm_mul]
    exact mul_le_mul (norm_evenPart_le hr hAb hqr2)
      (norm_evenPart_exp_sub_one_le hr hθodd hθb (by linarith) hqr2) (norm_nonneg _) (by positivity)
  -- (3) `‖q * (Od(A) q * Od(X) q)‖`:
  have hOdA1 : ‖oddPart A q - oddPart (fun s => ampB0Of D s (a : ℂ)) q‖ ≤ C₂ * ε₀ / ρ := by
    rw [← oddPart_sub' hr hAd h0d]
    exact norm_oddPart_le hρ0 hρr (hAd.sub h0d) hYb (hqR2.trans (by linarith))
  have hOdA2 : ‖oddPart (fun s => ampB0Of D s (a : ℂ)) q‖ ≤ L1 * (Ψ' / c) := by
    have hO0z : oddPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ)) = 0 := by
      rw [← I_mul_oddPartI, hodd0 (a : ℂ) (har.trans_le hrρ), mul_zero]
    have hO0d := differentiableOn_oddPart hr h0d
    have hsph : ∀ ζ ∈ sphere (0 : ℂ) R, ‖oddPart (fun s => ampB0Of D s (a : ℂ)) ζ‖ ≤ C₃ / ρ := fun ζ hζ =>
      norm_oddPart_le hρ0 hρr h0d h0b (mem_sphere_zero_iff_norm.mp hζ).le
    have hlip := divQ_eq hR0 hRr hO0d haR hqR
    rw [hO0z, sub_zero] at hlip
    have hbd := norm_divQ_le hR0 (by linarith : R / 2 < R) hsph haR2 hqR2
    have hsh : q - -(a : ℂ) = -(ψt (a : ℂ) / (c : ℂ)) := by rw [hqdef]; ring
    rw [hlip, norm_mul, hsh, norm_neg, mul_comm]
    exact mul_le_mul hbd hψc (norm_nonneg _) (by positivity)
  have hOdA : ‖oddPart A q‖ ≤ C₂ * ε₀ / ρ + L1 * (Ψ' / c) := by
    calc ‖oddPart A q‖ = ‖(oddPart A q - oddPart (fun s => ampB0Of D s (a : ℂ)) q) +
          oddPart (fun s => ampB0Of D s (a : ℂ)) q‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hOdA1 hOdA2)
  have hOdX : ‖oddPart X q‖ ≤ 2 * M / ρ := by
    have hX1b : ∀ s ∈ ball (0 : ℂ) r, ‖X s - 1‖ ≤ 2 * M := fun s hs => by
      have hz : ‖Complex.I * thetaChart F s (a : ℂ)‖ ≤ M := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact hθb s hs
      exact (Complex.norm_exp_sub_one_le (hz.trans (by linarith))).trans (by linarith)
    have hOd1 : oddPart (fun s => X s - 1) q = oddPart X q := by
      have hsub := oddPart_sub' hr hXd (differentiableOn_const 1) q
      have hc0 : oddPart (fun _ : ℂ => (1 : ℂ)) q = 0 := by
        unfold oddPart oddKernel
        have : (fun _ : ℂ => (1 : ℂ) - 1) = fun _ => 0 := by funext _; ring
        rw [this]
        by_cases hw : q ^ (2⁻¹ : ℂ) = 0
        · rw [hw, dslope_same]; simp
        · rw [dslope_of_ne _ hw, slope_def_field]; simp
      rw [hsub, hc0, sub_zero]
    rw [← hOd1]
    exact norm_oddPart_le hρ0 hρr (hXd.sub (differentiableOn_const 1)) hX1b (hqR2.trans (by linarith))
  have hOd_term : ‖q * (oddPart A q * oddPart X q)‖ ≤ (2 * R / ρ) * (C₂ * ε₀ / ρ + L1 * (Ψ' / c)) := by
    rw [norm_mul, norm_mul]
    have hqnR : ‖q‖ ≤ R := hqR2.trans (by linarith)
    have hOX2 : ‖oddPart X q‖ ≤ 2 / ρ := hOdX.trans (div_le_div_of_nonneg_right (by linarith) hρ0.le)
    calc ‖q‖ * (‖oddPart A q‖ * ‖oddPart X q‖) ≤ R * ((C₂ * ε₀ / ρ + L1 * (Ψ' / c)) * (2 / ρ)) := by gcongr
      _ = (2 * R / ρ) * (C₂ * ε₀ / ρ + L1 * (Ψ' / c)) := by ring
  -- Assemble all terms
  have hsplit : gammaFunOf D δ k c F ψt (a : ℂ) - D.B0ev (-(a : ℂ)) (a : ℂ) =
      ((evenPart A q - evenPart (fun s => ampB0Of D s (a : ℂ)) q) +
        (evenPart (fun s => ampB0Of D s (a : ℂ)) q - evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ)))) +
      evenPart A q * (evenPart X q - 1) + q * (oddPart A q * oddPart X q) := by
    rw [hEv_eq, hB0eq]; ring
  rw [hsplit]
  have hbound : ‖((evenPart A q - evenPart (fun s => ampB0Of D s (a : ℂ)) q) +
        (evenPart (fun s => ampB0Of D s (a : ℂ)) q - evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ)))) +
      evenPart A q * (evenPart X q - 1) + q * (oddPart A q * oddPart X q)‖ ≤
      (C₂ * ε₀ + L0 * (Ψ' / c)) + CA * M ^ 2 + (2 * R / ρ) * (C₂ * ε₀ / ρ + L1 * (Ψ' / c)) := by
    refine norm_add₃_le.trans ?_
    exact add_le_add (add_le_add ((norm_add_le _ _).trans (add_le_add hEv1 hEv2)) hEvX) hOd_term
  refine hbound.trans ?_
  have hε_le : ε₀ ≤ (1 + Cψ) * (δ + 1 / k + M ^ 2 + 1 / c) := by
    have hnn1 : 0 ≤ Cψ * (1 / k + M ^ 2 + 1 / c) := by positivity
    have hnn2 : 0 ≤ M ^ 2 + 1 / c := by positivity
    rw [hε₀]; nlinarith only [hnn1, hnn2, hδ.le]
  have hcinv : Ψ' / c ≤ Ψ' * (δ + 1 / k + M ^ 2 + 1 / c) := by
    have h1 : Ψ' / c = Ψ' * (1 / c) := by ring
    rw [h1]
    have hnn : 0 ≤ δ + 1 / k + M ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hΨ'
  have hM2_le : M ^ 2 ≤ δ + 1 / k + M ^ 2 + 1 / c := by
    have hnn : 0 ≤ δ + 1 / k + 1 / c := by positivity
    linarith
  have hS0 : 0 ≤ δ + 1 / k + M ^ 2 + 1 / c := by positivity
  have hT1 : C₂ * ε₀ + L0 * (Ψ' / c) ≤ K_ev * (δ + 1 / k + M ^ 2 + 1 / c) := by
    rw [hKev]
    have ha1 := mul_le_mul_of_nonneg_left hε_le hC₂.le
    have ha2 := mul_le_mul_of_nonneg_left hcinv (by positivity : 0 ≤ L0)
    linarith
  have hT2 : CA * M ^ 2 ≤ CA * (δ + 1 / k + M ^ 2 + 1 / c) := mul_le_mul_of_nonneg_left hM2_le (by positivity)
  have hT3 : (2 * R / ρ) * (C₂ * ε₀ / ρ + L1 * (Ψ' / c)) ≤ (2 * R / ρ * K_od) * (δ + 1 / k + M ^ 2 + 1 / c) := by
    rw [hKod, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hb1 : C₂ * ε₀ / ρ ≤ (C₂ * (1 + Cψ) / ρ) * (δ + 1 / k + M ^ 2 + 1 / c) := by
      have : C₂ * ε₀ / ρ = (C₂ / ρ) * ε₀ := by ring
      rw [this]
      calc (C₂ / ρ) * ε₀ ≤ (C₂ / ρ) * ((1 + Cψ) * (δ + 1 / k + M ^ 2 + 1 / c)) :=
            mul_le_mul_of_nonneg_left hε_le (by positivity)
        _ = (C₂ * (1 + Cψ) / ρ) * (δ + 1 / k + M ^ 2 + 1 / c) := by ring
    have hb2 := mul_le_mul_of_nonneg_left hcinv (by positivity : 0 ≤ L1)
    linarith
  rw [hCfin]; linarith

/-- **The `C_pre` clauses of `E4Of D` on `[u, v] ∋ ξ_*` with a global `C¹` function**
(`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem upperCpre_global_freeOf (D : UpperDatum) (h0 : E0Of D.toOuterTipDatum) (h0' : E0ii'Of D.toOuterTipDatum) :
    ∃ r₀ k₀ : ℝ, 0 < r₀ ∧ 8 ≤ k₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α Ψ' : ℝ, 0 < α → 0 ≤ Ψ' →
      ∃ δ₀ C c₀ rx C₀ : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c₀ ∧ 0 < rx ∧ 0 < C₀ ∧
      ∀ (δ k c M : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → k₀ ≤ k → c₀ ≤ c → 0 ≤ M → M ≤ 1 / 2 →
        C * (δ + 1 / k + M ^ 2 + 1 / c) ≤ 1 / 2 →
        DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        F (Complex.I / 2) = 0 → (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ') →
        (∀ a : ℝ, a < 0 → |a| < α → ψt (a : ℂ) = ((psiUpOf D.toOuterStripDatum δ a : ℝ) : ℂ)) →
        (∃ ψ₀ : ℝ, ψt 0 = (ψ₀ : ℂ)) →
        ∀ u v : ℝ, xiStar - rx < u → u ≤ v → v < xiStar + rx →
          ∃ Cpre : ℝ → ℝ, ContDiff ℝ 1 Cpre ∧ (∀ x ∈ Icc u v, Cpre =ᶠ[𝓝 x] cpreExpOf D δ k c F ψt) ∧
            ∀ x ∈ Icc u v, 0 < Cpre x ∧ |deriv Cpre x| ≤ C₀ * Real.exp (1 / 2 + Ψ' * r) ∧
              (xiStar ≤ x → |Cpre x - cpreScale x * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
                C * (δ + 1 / k + M ^ 2 + 1 / c) * (cpreScale x * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) := by
  obtain ⟨r₁, δs, k₁, Cs, hr₁, hδs, hk₁, hCs, hsm⟩ := ampBOf_smooth_le D
  obtain ⟨r₂, k₂, hr₂, hk₂, hcl⟩ := gammaFunOf_close_B0ev D h0 h0'
  obtain ⟨r₃, C₃, hr₃, hC₃, hB0sm⟩ := ampB0Of_smooth D
  obtain ⟨rB, hrB, hB0ev⟩ := D.hB0ev_eq
  obtain ⟨rt, κ, a₁t, hrt, hκ, ha₁t, htip⟩ := upperTip_chart
  obtain ⟨hB0im, hB0re⟩ := ampB0Of_zero_zero_pos D
  set L : ℝ := (ampB0Of D 0 0).re with hLdef
  have hL : 0 < L := hB0re
  -- Continuity of `a ↦ (D.B0ev (-a) a).re` at `0` via `evenPart (ampB0Of D · a) (-a)`
  have hB0_re_pos : ∃ rP : ℝ, 0 < rP ∧ ∀ a : ℝ, |a| < rP → L / 2 ≤ (D.B0ev (-(a : ℂ)) (a : ℂ)).re := by
    set ρ0 : ℝ := r₃ / 2 with hρ0
    have hρ0pos : 0 < ρ0 := by positivity
    have hρ0lt : ρ0 < r₃ := by rw [hρ0]; linarith
    set ra0 : ℝ := min (min r₃ (ρ0 ^ 2)) (min rB (rB ^ 2)) with hra0
    have hra0pos : 0 < ra0 := lt_min (lt_min hr₃ (by positivity)) (lt_min hrB (by positivity))
    have hB0d : ∀ a ∈ ball (0 : ℂ) ra0, DifferentiableOn ℂ (fun s => ampB0Of D s a) (ball (0 : ℂ) r₃) := by
      intro a ha s hs
      have h := (hB0sm s a (mem_ball_zero_iff.mp hs) ((mem_ball_zero_iff.mp ha).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2
      have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (s, a) := h.differentiableAt (by simp)
      exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0Of D p.1 p.2) (f := fun t : ℂ => (t, a)) s hd
        (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
    have hVcd : ContDiffAt ℂ 1 (fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampB0Of D (FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) v.2 *
          ((FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) ^ 2 /
            ((FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) ^ 2 - v.1))) ((0 : ℂ), (0 : ℂ)) := by
      refine FormalResearch.EvenPartParam.contDiffAt_cauchyEvenP (H := fun p : ℂ × ℂ => ampB0Of D p.1 p.2)
        hρ0pos (by simpa using pow_pos hρ0pos 2) fun t => ?_
      exact (hB0sm (FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) 0
        (by rw [FormalResearch.EvenPartParam.norm_cpt ρ0 hρ0pos.le]; exact hρ0lt) (by simpa using hr₃)).2
    have hcomp : ContinuousAt (fun a : ℂ => evenPart (fun s => ampB0Of D s a) (-a)) (0 : ℂ) := by
      have hc1 : ContinuousAt (fun a : ℂ => ∫ t in (0 : ℝ)..1,
          ampB0Of D (FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) a *
            ((FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) ^ 2 /
              ((FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) ^ 2 - (-a)))) (0 : ℂ) :=
        ContinuousAt.comp (g := fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
            ampB0Of D (FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) v.2 *
              ((FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) ^ 2 /
                ((FormalResearch.EvenPartParam.cpt ρ0 (t : ℂ)) ^ 2 - v.1)))
          (f := fun a : ℂ => (-a, a)) (by simpa using hVcd.continuousAt)
          (continuousAt_id.neg.prodMk continuousAt_id)
      refine hc1.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hra0pos)] with a ha
      have hqa : ‖-a‖ < ρ0 ^ 2 := by
        rw [norm_neg]; exact (mem_ball_zero_iff.mp ha).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      exact FormalResearch.EvenPartParam.cauchyEven_eq hρ0pos hρ0lt (hB0d a ha) hqa
    have hc0 : ContinuousAt (fun a : ℝ => (evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ))).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        ((show ContinuousAt (fun a : ℂ => evenPart (fun s => ampB0Of D s a) (-a)) ((0 : ℝ) : ℂ) by simpa using hcomp).comp
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))))
    have hval0 : (evenPart (fun s => ampB0Of D s ((0 : ℝ) : ℂ)) (-((0 : ℝ) : ℂ))).re = L := by
      simp [evenPart, evenKernel, hLdef]
    have hev : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), L / 2 < (evenPart (fun s => ampB0Of D s (a : ℂ)) (-(a : ℂ))).re :=
      hc0.eventually (isOpen_Ioi.mem_nhds (show L / 2 < (evenPart (fun s => ampB0Of D s ((0 : ℝ) : ℂ)) (-((0 : ℝ) : ℂ))).re by rw [hval0]; linarith))
    obtain ⟨rP, hrP, hP⟩ := Metric.eventually_nhds_iff_ball.mp hev
    refine ⟨min rP ra0, lt_min hrP hra0pos, fun a ha => ?_⟩
    have haP : |a| < rP := ha.trans_le (min_le_left _ _)
    have haR : |a| < ra0 := ha.trans_le (min_le_right _ _)
    have h1 := hP a (by simpa [mem_ball_zero_iff, Real.norm_eq_abs] using haP)
    have heq := hB0ev a (haR.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (-(a : ℂ))
      (by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact haR.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [heq]; exact h1.le
  obtain ⟨rP, hrP, hP⟩ := hB0_re_pos
  refine ⟨min r₁ r₂, max k₁ k₂, lt_min hr₁ hr₂, le_max_of_le_left hk₁, fun r hr hrle α Ψ' hα hΨ' => ?_⟩
  have hsm' : AmpBOfSmoothAt D r δs k₁ Cs := hsm r hr (hrle.trans (min_le_left _ _))
  obtain ⟨δl, Cl, c₀l, a₀, hδl, hCl, hc₀l, ha₀, ha₀g, hlink⟩ := hcl r hr (hrle.trans (min_le_right _ _)) α Ψ' hα hΨ'
  have hγ : GammaOfHoloAt D r δs k₁ Cs := gammaFunOf_holo_of hr hsm'
  obtain ⟨rx₁, C₀, hrx₁, hC₀, hcp⟩ := upperCpre_smooth_of_D hr hCs hγ
  have hξ := xiStar_pos
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  set a₂ : ℝ := min a₀ rP with ha₂
  have ha₂0 : 0 < a₂ := lt_min ha₀ hrP
  set rx : ℝ := min (min (min rx₁ rt) (κ * a₂)) (xiStar / 2) with hrxdef
  have hrx0 : 0 < rx := lt_min (lt_min (lt_min hrx₁ hrt) (mul_pos hκ ha₂0)) (by positivity)
  set Crel : ℝ := 2 * Cl / L with hCrel
  have hCrel0 : 0 < Crel := by positivity
  refine ⟨min δl δs, Crel, c₀l + Ψ' / ra, rx, C₀, lt_min hδl hδs, hCrel0, by positivity, hrx0, hC₀, ?_⟩
  intro δ k c M F ψt hδ hδδ hk hc hM0 hM2 hsmall hFd hFb hFh _ hFre hψd hψb hψneg _ u v hu huv hv
  have hδ_l : δ < δl := hδδ.trans_le (min_le_left _ _)
  have hδ_s : δ < δs := hδδ.trans_le (min_le_right _ _)
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  have hcl_c : c₀l ≤ c := (le_add_of_nonneg_right (by positivity)).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le hc₀l hcl_c
  have hΨc : Ψ' ≤ c * ra := by
    have : Ψ' / ra ≤ c := (le_add_of_nonneg_left hc₀l.le).trans hc
    rwa [div_le_iff₀ hra0] at this
  have hxrx : ∀ x : ℝ, |x - xiStar| < rx → |x - xiStar| < rt ∧ |x - xiStar| < xiStar / 2 ∧
      |aOfX x| < a₂ ∧ |x - xiStar| < rx₁ := fun x hx => by
    refine ⟨hx.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)),
      hx.trans_le (min_le_right _ _), ?_, hx.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))⟩
    obtain ⟨-, h2, -⟩ := htip x (hx.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
    have : |x - xiStar| < κ * a₂ := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    by_contra hcon; push Not at hcon; nlinarith only [h2, this, hcon, hκ]
  obtain ⟨g, hg, hgf⟩ := FormalResearch.Analysis.exists_contDiff_extend (n := 1) (f := cpreExpOf D δ k c F ψt)
    (c := xiStar) (ρ := rx) hrx0 (fun x hx => (hcp δ k M Ψ' c F ψt hδ hδ_s hk1 hc0 hΨc hFd hFb hψd hψb x
      (hxrx x hx).2.2.2).1) hu huv hv
  refine ⟨g, hg, hgf, fun x hx => ?_⟩
  have hxd : |x - xiStar| < rx := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨hxrt, hxξ, hxa, hxrx₁⟩ := hxrx x hxd
  have hx0 : 0 < x := by rw [abs_lt] at hxξ; linarith [hxξ.1]
  have hgx : g x = cpreExpOf D δ k c F ψt x := (hgf x hx).eq_of_nhds
  have hgd : deriv g x = deriv (cpreExpOf D δ k c F ψt) x := (hgf x hx).deriv_eq
  have hscale : 0 < cpreScale x := by unfold cpreScale; positivity
  have hdiff : |(gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re - (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
      Cl * (δ + 1 / k + M ^ 2 + 1 / c) := by
    have h1 := hlink δ k c M F ψt hδ hδ_l hk2 hcl_c hM0 hM2 hFd hFb hFh hFre hψd hψb hψneg (aOfX x)
      (hxa.trans_le (min_le_left _ _))
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1
  have hBpos : L / 2 ≤ (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re := hP (aOfX x) (hxa.trans_le (min_le_right _ _))
  have hBabs : L / 2 ≤ |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| := hBpos.trans (le_abs_self _)
  have hrel : |(gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re - (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
      Crel * (δ + 1 / k + M ^ 2 + 1 / c) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| := by
    refine hdiff.trans ?_
    have hkpos : 0 < k := by linarith [hk₁, hk1]
    have hE0 : 0 ≤ δ + 1 / k + M ^ 2 + 1 / c := by positivity
    calc Cl * (δ + 1 / k + M ^ 2 + 1 / c) = (2 * Cl / L) * (δ + 1 / k + M ^ 2 + 1 / c) * (L / 2) := by
          field_simp
      _ ≤ Crel * (δ + 1 / k + M ^ 2 + 1 / c) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| := by
          rw [hCrel]; gcongr
  refine ⟨?_, ?_, fun _ => ?_⟩
  · rw [hgx]; unfold cpreExpOf
    have hre_pos : 0 < (gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re := by
      have h1 := (abs_le.mp hrel).1
      rw [abs_of_pos (by linarith : 0 < (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re)] at h1
      nlinarith only [h1, hsmall, hBpos, hL]
    exact mul_pos hscale hre_pos
  · rw [hgd]
    exact ((hcp δ k M Ψ' c F ψt hδ hδ_s hk1 hc0 hΨc hFd hFb hψd hψb x hxrx₁).2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₀.le)
  · rw [hgx]; unfold cpreExpOf
    calc |cpreScale x * (gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re -
          cpreScale x * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|
        = cpreScale x * |(gammaFunOf D δ k c F ψt ((aOfX x : ℝ) : ℂ)).re -
          (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| := by
          rw [← mul_sub, abs_mul, abs_of_pos hscale]
      _ ≤ cpreScale x * (Crel * (δ + 1 / k + M ^ 2 + 1 / c) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|) :=
          mul_le_mul_of_nonneg_left hrel hscale.le
      _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm
