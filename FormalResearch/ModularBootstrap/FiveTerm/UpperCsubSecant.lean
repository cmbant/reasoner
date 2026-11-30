module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperB1Small
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDivQLemmas

/-!
# `C^up_sub` is the secant coefficient of `B_even` up to `O(δ + 1/k + M + ε_ψ + 1/c + σ²)` (`E4`; TeX line 971, `cts:regI-vdC`)

Let `E_B(q; a) = evenPart (ampB δ k F ψ · a) q` and `E_0(q; a) = evenPart (ampB0 · a) q = B_{0,ev}(q; a)`.

* `divQ_ampB0_eq`: for real `|a| < R < r²`, `[-a, 0] E_0(·; a) = (B0ev(0;a) - B0ev(-a;a))/a` (and `= ∂_q B0ev(0;0)` at `a = 0`), i.e.
  `CsubUp(x) = -2 √(2π/(3x)) Re [-a, 0] E_0`, the definition of `CsubUp` (`UpperDesign`) written as a divided difference.
* `csub_secant_close`: for `‖a‖ < gammaRad r`, `‖τ‖ < gammaRad r` (`τ = σ_δ²`), `â = a + ψ(a)/c`,
  `‖[-â, -τ] E_B - [-a, 0] E_0‖ ≤ (C/r⁴)(δ + 1/k + M + ε_ψ + Ψ/c + ‖τ‖)`.
  (Lemma BC `ampB_close_ampB0` for the even parts, linearity and node-Lipschitz bounds of `divQ`.)

Limitation: the error is the *coarse* one, linear in `M` (the comb remainder) and `ε_ψ`.  The `O(δ + 1/c)` precision of the TeX needs
the phase cross-term cancellation `q(q + a) W_× = O(λ/c)` and the Hermitian structure of `F` (not carried here; see the statement issues).
The hypothesis `‖ψ - ψ_0‖ ≤ ε_ψ` on the complex disc is as in `gamma1Fun_small`.  Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

/-- `evenPart` is linear on functions. -/
lemma evenPart_sub' (f g : ℂ → ℂ) (q : ℂ) :
    evenPart (fun s => f s - g s) q = evenPart f q - evenPart g q := by
  simp only [evenPart, evenKernel]
  ring

/-- **`CsubUp` as a divided difference of the limit even part.**  Class: proved. -/
theorem divQ_ampB0_eq : ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R < r ^ 2 → ∀ a : ℝ, |a| < R →
    divQ (evenPart (fun s => ampB0 s (a : ℂ))) R (-(a : ℂ)) 0 =
      if a = 0 then deriv (fun q : ℂ => B0ev q 0) 0 else (B0ev 0 (a : ℂ) - B0ev (-(a : ℂ)) (a : ℂ)) / (a : ℂ) := by
  obtain ⟨r₁, hr₁, h₁⟩ := B0ev_eq_evenPart
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0_smooth
  refine ⟨min (min r₁ r₃) 1, lt_min (lt_min hr₁ hr₃) one_pos, fun R hR hRr a ha => ?_⟩
  set r : ℝ := min (min r₁ r₃) 1 with hr
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₃) one_pos
  have hr1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr3 : r ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hr11 : r ≤ 1 := min_le_right _ _
  have hRr' : R < r := by nlinarith only [hRr, hr11, hrpos]
  have haC : ‖(a : ℂ)‖ < R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  have haR : |a| < r₁ := by
    exact (ha.trans hRr').trans_le hr1
  have h0d : DifferentiableOn ℂ (fun s => ampB0 s (a : ℂ)) (ball (0 : ℂ) r) := by
    intro s hs
    have hh := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (by
      exact (haC.trans hRr').trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0 p.1 p.2) (s, (a : ℂ)) := hh.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0 p.1 p.2) (f := fun t : ℂ => (t, (a : ℂ))) s hd hi).differentiableWithinAt
  have hEd : DifferentiableOn ℂ (evenPart (fun s => ampB0 s (a : ℂ))) (ball 0 (r ^ 2)) :=
    differentiableOn_evenPart hrpos h0d
  have hca : (-(a : ℂ)) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_neg]; exact haC
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hq : ∀ q : ℂ, ‖q‖ < r ^ 2 → B0ev q (a : ℂ) = evenPart (fun s => ampB0 s (a : ℂ)) q := fun q hq =>
    h₁ a haR q (hq.trans_le (by nlinarith only [hr1, hrpos]))
  have hlt : ‖(-(a : ℂ))‖ < r ^ 2 := by rw [norm_neg]; exact haC.trans hRr
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte]
    have hself : divQ (evenPart (fun s => ampB0 s ((0 : ℝ) : ℂ))) R (-((0 : ℝ) : ℂ)) 0 =
        deriv (evenPart (fun s => ampB0 s ((0 : ℝ) : ℂ))) 0 := by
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

/-- **The secant coefficient of `B_even` is close to `C^up_sub`'s divided difference** (coarse error).  Class: proved. -/
theorem csub_secant_close : ∃ r₀ δ₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (δ k M εψ Ψ c : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 1 ≤ k → 0 ≤ M → M ≤ 1 → 0 ≤ εψ → εψ ≤ 1 → 0 < c →
      Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      (∀ a ∈ ball (0 : ℂ) r, ‖ψ a - virPsi 0 a‖ ≤ εψ) →
      ∀ a τ : ℂ, ‖a‖ < gammaRad r → ‖τ‖ < gammaRad r →
        ‖divQ (evenPart (fun s => ampB δ k F ψ s a)) ((r / 2) ^ 2) (-(a + ψ a / (c : ℂ))) (-τ) -
            divQ (evenPart (fun s => ampB0 s a)) ((r / 2) ^ 2) (-a) 0‖ ≤
          (C / r ^ 4) * (δ + 1 / k + M + εψ + Ψ / c + ‖τ‖) := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, hC₁, hsm⟩ := ampB_smooth_le
  obtain ⟨r₂, δ₂, C₂, hr₂, hδ₂, hC₂, hr₂1, hBC⟩ := ampB_close_ampB0
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0_smooth
  refine ⟨min (min (min r₁ r₂) r₃) 1, min δ₁ δ₂, max (16 * C₂) (128 * C₃),
    lt_min (lt_min (lt_min hr₁ hr₂) hr₃) one_pos, lt_min hδ₁ hδ₂,
    lt_max_of_lt_left (by positivity), ?_⟩
  intro r hr hrr δ k M εψ Ψ c F ψ hδ hδδ hk hM0 hM1 hεψ0 hεψ1 hc hΨc hFd hFb hψd hψb hψε a τ ha hτ
  have hr1 : r ≤ r₁ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr2 : r ≤ r₂ := hrr.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr3 : r ≤ r₃ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1' : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hδ1 : δ < δ₁ := hδδ.trans_le (min_le_left _ _)
  have hδ2 : δ < δ₂ := hδδ.trans_le (min_le_right _ _)
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  have hkpos : 0 < k := lt_of_lt_of_le one_pos hk
  have har : ‖a‖ < r := ha.trans_le (hra4.trans (by linarith))
  have hψball : ∀ a' ∈ ball (0 : ℂ) r, ‖ψ a'‖ ≤ Ψ := hψb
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
  -- the nodes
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
  have hR2 : R - R / 2 = R / 2 := by ring
  -- holomorphy and sup bounds of the even parts
  have hEB : DifferentiableOn ℂ (evenPart (fun s => ampB δ k F ψ s a)) (ball 0 (r ^ 2)) := differentiableOn_evenPart hr hBd
  have hE0 : DifferentiableOn ℂ (evenPart (fun s => ampB0 s a)) (ball 0 (r ^ 2)) := differentiableOn_evenPart hr h0d
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) R, ζ ∈ ball (0 : ℂ) (r ^ 2) := fun ζ hζ => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hRr
  have hcB : ContinuousOn (evenPart (fun s => ampB δ k F ψ s a)) (sphere (0 : ℂ) R) :=
    hEB.continuousOn.mono hsph
  have hc0 : ContinuousOn (evenPart (fun s => ampB0 s a)) (sphere (0 : ℂ) R) := hE0.continuousOn.mono hsph
  have hb0 : ∀ ζ ∈ sphere (0 : ℂ) R, ‖evenPart (fun s => ampB0 s a) ζ‖ ≤ C₃ := fun ζ hζ =>
    norm_evenPart_le hr h0b (hsph ζ hζ)
  have hbd : ∀ ζ ∈ sphere (0 : ℂ) R, ‖evenPart (fun s => ampB δ k F ψ s a) ζ - evenPart (fun s => ampB0 s a) ζ‖ ≤ C₂ * ε₀ := by
    intro ζ hζ
    rw [← evenPart_sub']
    exact norm_evenPart_le (r := r) (M := C₂ * ε₀) hr hdiff (hsph ζ hζ)
  -- (1) closeness of the even parts at the nodes
  have hA : ‖divQ (fun z => evenPart (fun s => ampB δ k F ψ s a) z - evenPart (fun s => ampB0 s a) z) R q₁ (-τ)‖ ≤
      R * (C₂ * ε₀) / (R - R / 2) ^ 2 := norm_divQ_le hR0 hrin hbd hq1' hq2
  have hcoefA : R * (C₂ * ε₀) / (R - R / 2) ^ 2 = 16 * C₂ * ε₀ / r ^ 2 := by
    rw [hRe]; field_simp; ring
  rw [divQ_sub hR0 hcB hc0 (by linarith [hq1', hrin] : ‖q₁‖ < R) (by linarith [hq2, hrin] : ‖-τ‖ < R)] at hA
  -- (2) Lipschitz in the nodes
  have hL1 := norm_divQ_sub_le hR0 hrin hc0 hb0 hq1' hc1 hq2
  have hL2 := norm_divQ_sub_le hR0 hrin hc0 hb0 hq2 h00 hc1
  rw [divQ_comm _ R (-τ) (-a), divQ_comm _ R 0 (-a)] at hL2
  have hshift : ‖q₁ - (-a)‖ ≤ Ψ / c := by
    have : q₁ - (-a) = -(ψ a / (c : ℂ)) := by rw [hq₁]; ring
    rw [this, norm_neg]; exact hψc
  have hshift2 : ‖-τ - 0‖ ≤ ‖τ‖ := by rw [sub_zero, norm_neg]
  have hcoefL : R * C₃ / (R - R / 2) ^ 3 = 128 * C₃ / r ^ 4 := by
    rw [hRe]; field_simp; ring
  rw [hcoefL] at hL1 hL2
  have hK := le_max_left (16 * C₂) (128 * C₃)
  have hK' := le_max_right (16 * C₂) (128 * C₃)
  have hr24 : 1 / r ^ 2 ≤ 1 / r ^ 4 := by
    apply one_div_le_one_div_of_le (by positivity)
    have h2 : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1']
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
  have hX1 : ‖divQ (evenPart (fun s => ampB δ k F ψ s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0 s a)) R q₁ (-τ)‖ ≤
      (max (16 * C₂) (128 * C₃) / r ^ 4) * ε₀ := by
    refine hA.trans ?_
    rw [hcoefA]
    have e : 16 * C₂ * ε₀ / r ^ 2 = 16 * C₂ * ε₀ * (1 / r ^ 2) := by ring
    rw [e]
    calc 16 * C₂ * ε₀ * (1 / r ^ 2) ≤ 16 * C₂ * ε₀ * (1 / r ^ 4) := by gcongr
      _ ≤ max (16 * C₂) (128 * C₃) * ε₀ * (1 / r ^ 4) := by gcongr
      _ = _ := by ring
  have hX2 : ‖divQ (evenPart (fun s => ampB0 s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0 s a)) R (-a) (-τ)‖ ≤
      (max (16 * C₂) (128 * C₃) / r ^ 4) * (Ψ / c) := by
    refine hL1.trans ?_
    have h4 : 128 * C₃ / r ^ 4 ≤ max (16 * C₂) (128 * C₃) / r ^ 4 := by gcongr
    calc ‖q₁ - -a‖ * (128 * C₃ / r ^ 4) ≤ (Ψ / c) * (128 * C₃ / r ^ 4) := by gcongr
      _ ≤ (Ψ / c) * (max (16 * C₂) (128 * C₃) / r ^ 4) := by gcongr
      _ = _ := by ring
  have hX3 : ‖divQ (evenPart (fun s => ampB0 s a)) R (-a) (-τ) - divQ (evenPart (fun s => ampB0 s a)) R (-a) 0‖ ≤
      (max (16 * C₂) (128 * C₃) / r ^ 4) * ‖τ‖ := by
    refine hL2.trans ?_
    have h4 : 128 * C₃ / r ^ 4 ≤ max (16 * C₂) (128 * C₃) / r ^ 4 := by gcongr
    calc ‖-τ - 0‖ * (128 * C₃ / r ^ 4) ≤ ‖τ‖ * (128 * C₃ / r ^ 4) := by gcongr
      _ ≤ ‖τ‖ * (max (16 * C₂) (128 * C₃) / r ^ 4) := by gcongr
      _ = _ := by ring
  have htri : divQ (evenPart (fun s => ampB δ k F ψ s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0 s a)) R (-a) 0 =
      (divQ (evenPart (fun s => ampB δ k F ψ s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0 s a)) R q₁ (-τ)) +
      (divQ (evenPart (fun s => ampB0 s a)) R q₁ (-τ) - divQ (evenPart (fun s => ampB0 s a)) R (-a) (-τ)) +
      (divQ (evenPart (fun s => ampB0 s a)) R (-a) (-τ) - divQ (evenPart (fun s => ampB0 s a)) R (-a) 0) := by ring
  rw [htri]
  calc _ ≤ _ := norm_add₃_le
    _ ≤ (max (16 * C₂) (128 * C₃) / r ^ 4) * ε₀ + (max (16 * C₂) (128 * C₃) / r ^ 4) * (Ψ / c) +
        (max (16 * C₂) (128 * C₃) / r ^ 4) * ‖τ‖ := add_le_add (add_le_add hX1 hX2) hX3
    _ = (max (16 * C₂) (128 * C₃) / r ^ 4) * (δ + 1 / k + M + εψ + Ψ / c + ‖τ‖) := by rw [hε₀]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.csub_secant_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csub_secant_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.divQ_ampB0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divQ_ampB0_eq

end FormalResearch.ModularBootstrap.FiveTerm
