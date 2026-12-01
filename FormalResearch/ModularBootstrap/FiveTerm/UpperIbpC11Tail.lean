module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpTailAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpChartReal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpHol
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpEdgeCont

/-!
# C11 tail estimate, instantiated for the concrete Region-I amplitude

C11 (2), `cts:regI-vdC`.  **Proved.**  `upperIbp_c11_tail_concrete` discharges every chart and Lemma-BC hypothesis of
`upperIbp_c11_tail` for the explicit amplitude `Ã(u) = conj A(u + i/2)` (`A = upperAmp δ F k`) and the exact chart
`V(s;a) = Re virV s a`, with constants uniform in `δ, k, F, ψ, a` and the phase multiplier `λ`:
the three real-line pieces `(-∞, u_L] ∪ [u_L, u_R] ∪ [u_R, ∞)` of `∫ Ã e^{iλ φ(u; x')} du` equal the top segment
`Γ_Ai = [-s₁, s₁] + i s₁/2` of the deformed contour (with `g = ampG`) plus an error `E` with
`‖E‖ ≤ C_R/λ² + C_P (λ⁻¹ + λ⁻²) e^{-cλ}`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.Analysis.OscIbp
open FormalResearch.ModularBootstrap.Upper.Saddle

noncomputable section

lemma ball_sub_bandUpper : ball (Complex.I / 2) (1 / 32) ⊆ bandUpper (1 / 8) := by
  intro b hb
  have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
  have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
  have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
  rw [h3] at h2
  change |b.im - 1 / 2| < 1 / 8
  linarith

lemma ball_sub_band16 {b : ℂ} (hb : b ∈ ball (Complex.I / 2) (1 / 32)) : |b.im - 1 / 2| < 1 / 16 := by
  have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
  have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
  have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
  rw [h3] at h2
  linarith

/-- Monotone replacement of the remainder constants of `upperIbp_c11_tail`. -/
lemma rem_const_le {L2 K1 K0 Km Δ Dm F' f₀ : ℝ} (hL2 : L2 ≤ Km) (hK1 : K1 ≤ Km) (hK0 : K0 ≤ Km)
    (hK0' : 0 ≤ K0) (hDm : 0 < Dm) (hΔ : Dm ≤ Δ) (hf₀ : 0 < f₀) (hF' : f₀ ≤ F') :
    L2 / Δ ^ 2 + (3 / 2 : ℝ) * K1 / Δ ^ 2 + (1 / 2 : ℝ) * K0 * ((2 * π) / F') / Δ ^ 2 +
        (4 * π / 3) * K0 / Δ ^ 3 ≤
      Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 + (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 +
        (4 * π / 3) * Km / Dm ^ 3 := by
  have hpi := Real.pi_pos
  have hΔ0 : 0 < Δ := hDm.trans_le hΔ
  have hF0 : 0 < F' := hf₀.trans_le hF'
  have hKm : 0 ≤ Km := hK0'.trans hK0
  gcongr

/-- Convexity of `edgeF`: `F'(p) (q - p) ≤ F(q) - F(p)` for `p ≤ q`. -/
lemma upperIbp_edgeF_gap {p q : ℝ} (hpq : p ≤ q) : edgeF' p * (q - p) ≤ edgeF q - edgeF p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope edgeF edgeF' hlt
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF t).continuousAt).continuousOn
      fun t _ => hasDerivAt_edgeF t
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hce
    have hge : edgeF' p ≤ edgeF' c := edgeF'_strictMono.monotone hc.1.le
    rw [← hce]
    exact mul_le_mul_of_nonneg_right hge (sub_nonneg.mpr hpq)

/-- Uniform lower bound for the gap `F(V s₁) - x'` on the chart: with `m (t - s) ≤ V t - V s`, `V s₁ ≥ m s₁`,
`x' ≤ F(V(s₁/2))`:  `F(V s₁) - x' ≥ F'(m s₁/2) (m s₁/2)`. -/
lemma edge_gap_lower {m s₁ x' p q : ℝ} (hm : 0 < m) (hs₁ : 0 < s₁) (hp : m * (s₁ / 2) ≤ p)
    (hqp : m * (s₁ - s₁ / 2) ≤ q - p) (hx : x' ≤ edgeF p) :
    edgeF' (m * (s₁ / 2)) * (m * (s₁ / 2)) ≤ edgeF q - x' := by
  have hp0 : 0 ≤ m * (s₁ / 2) := by positivity
  have hpq : p ≤ q := by nlinarith only [hqp, hm, hs₁]
  have h1 := upperIbp_edgeF_gap hpq
  have h2 : edgeF' (m * (s₁ / 2)) ≤ edgeF' p := edgeF'_strictMono.monotone hp
  have h3 : 0 ≤ edgeF' (m * (s₁ / 2)) := by
    have := edgeF'_strictMono.monotone hp0
    rwa [edgeF'_zero] at this
  have h4 : m * (s₁ / 2) ≤ q - p := by nlinarith only [hqp]
  have h5 : edgeF' (m * (s₁ / 2)) * (m * (s₁ / 2)) ≤ edgeF' p * (q - p) :=
    mul_le_mul h2 h4 hp0 ((h3.trans h2))
  linarith only [h5, h1, hx]

/-- Transport of an `OscAmpBound` along a pointwise equality of the amplitude, keeping the constants. -/
lemma oscAmpBound_congr {v₀ : ℝ} {F G F1 F2 : ℝ → ℂ} (h : OscAmpBound v₀ F F1 F2) (e : ∀ t, F t = G t) :
    ∃ h' : OscAmpBound v₀ G F1 F2, h'.K0 = h.K0 ∧ h'.K1 = h.K1 ∧ h'.L2 = h.L2 := by
  obtain rfl : F = G := funext e
  exact ⟨h, rfl, rfl, rfl⟩

lemma norm_inv_I_lam {lam : ℝ} (hlam : 0 < lam) :
    ‖1 / (Complex.I * (lam : ℂ))‖ = 1 / lam ∧ ‖(1 / (Complex.I * (lam : ℂ))) ^ 2‖ = 1 / lam ^ 2 := by
  have h1 : ‖1 / (Complex.I * (lam : ℂ))‖ = 1 / lam := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  refine ⟨h1, ?_⟩
  rw [norm_pow, h1]; ring

/-- The error `E` of the tail identity is `O(λ⁻²)` plus exponentially small boundary terms. -/
lemma tail_error_norm {lam c Gb Hb CR : ℝ} {X1 X2 H1 H2 RL RR : ℂ} (hlam : 0 < lam)
    (hX1 : ‖X1‖ ≤ Gb * Real.exp (-(lam * c))) (hX2 : ‖X2‖ ≤ Gb * Real.exp (-(lam * c)))
    (hH1 : ‖H1‖ ≤ Hb * Real.exp (-(lam * c))) (hH2 : ‖H2‖ ≤ Hb * Real.exp (-(lam * c)))
    (hRL : ‖RL‖ ≤ CR / 2 / lam ^ 2) (hRR : ‖RR‖ ≤ CR / 2 / lam ^ 2) :
    ‖(1 / (Complex.I * (lam : ℂ))) * X1 - (1 / (Complex.I * (lam : ℂ))) ^ 2 * H1 +
        (-(1 / (Complex.I * (lam : ℂ))) * X2 + (1 / (Complex.I * (lam : ℂ))) ^ 2 * H2) + RL + RR‖ ≤
      CR / lam ^ 2 + 2 * max Gb Hb * (1 / lam + 1 / lam ^ 2) * Real.exp (-(lam * c)) := by
  obtain ⟨n1, n2⟩ := norm_inv_I_lam hlam
  have hE : 0 ≤ Real.exp (-(lam * c)) := (Real.exp_pos _).le
  have hG : Gb ≤ max Gb Hb := le_max_left _ _
  have hH : Hb ≤ max Gb Hb := le_max_right _ _
  set A : ℂ := (1 / (Complex.I * (lam : ℂ))) * X1 with hA
  set B : ℂ := (1 / (Complex.I * (lam : ℂ))) ^ 2 * H1 with hB
  set C : ℂ := -(1 / (Complex.I * (lam : ℂ))) * X2 with hC
  set D : ℂ := (1 / (Complex.I * (lam : ℂ))) ^ 2 * H2 with hD
  have b1 : ‖A‖ ≤ 1 / lam * (Gb * Real.exp (-(lam * c))) := by
    rw [hA, norm_mul, n1]; exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have b2 : ‖B‖ ≤ 1 / lam ^ 2 * (Hb * Real.exp (-(lam * c))) := by
    rw [hB, norm_mul, n2]; exact mul_le_mul_of_nonneg_left hH1 (by positivity)
  have b3 : ‖C‖ ≤ 1 / lam * (Gb * Real.exp (-(lam * c))) := by
    rw [hC, norm_mul, norm_neg, n1]; exact mul_le_mul_of_nonneg_left hX2 (by positivity)
  have b4 : ‖D‖ ≤ 1 / lam ^ 2 * (Hb * Real.exp (-(lam * c))) := by
    rw [hD, norm_mul, n2]; exact mul_le_mul_of_nonneg_left hH2 (by positivity)
  have t1 := norm_add_le (A - B + (C + D) + RL) RR
  have t2 := norm_add_le (A - B + (C + D)) RL
  have t3 := norm_add_le (A - B) (C + D)
  have t4 := norm_sub_le A B
  have t5 := norm_add_le C D
  have e1 : 1 / lam * (Gb * Real.exp (-(lam * c))) ≤ max Gb Hb * (1 / lam) * Real.exp (-(lam * c)) := by
    have : 0 ≤ 1 / lam * Real.exp (-(lam * c)) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hG this]
  have e2 : 1 / lam ^ 2 * (Hb * Real.exp (-(lam * c))) ≤ max Gb Hb * (1 / lam ^ 2) * Real.exp (-(lam * c)) := by
    have : 0 ≤ 1 / lam ^ 2 * Real.exp (-(lam * c)) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hH this]
  have e3 : CR / 2 / lam ^ 2 + CR / 2 / lam ^ 2 = CR / lam ^ 2 := by ring
  have e4 : 2 * max Gb Hb * (1 / lam + 1 / lam ^ 2) * Real.exp (-(lam * c)) =
      2 * (max Gb Hb * (1 / lam) * Real.exp (-(lam * c))) + 2 * (max Gb Hb * (1 / lam ^ 2) * Real.exp (-(lam * c))) := by
    ring
  rw [e4]
  linarith only [t1, t2, t3, t4, t5, b1, b2, b3, b4, e1, e2, e3, hRL, hRR]

/-- **C11 tail estimate for the concrete amplitude.**  Class: proved (all chart, amplitude and holomorphy hypotheses of
`upperIbp_c11_tail` are discharged from `virV`, `ampB` and `upperAmp`).  Fix the bounds `M` (comb remainder `F`) and `Ψ`
(phase function `ψt`).  There are `r, η₀, δ₀ > 0` such that for every `0 < s₁ ≤ 1` with `2 s₁ < r` there are constants
`C_R, C_P ≥ 0`, `c = (5/12)(s₁/2) s₁²` (depending only on `s₁, M, Ψ`) such that for all `δ ∈ (0, δ₀)` with `η_δ < η₀`, `k, λ > 0`,
`|a| ≤ s₁²/4`, `F` holomorphic on `bandUpper (1/8)` with `|F| ≤ M` on `{|Im b - 1/2| < 1/16}`, and `ψt` holomorphic with
`|ψt| ≤ Ψ` on `ball 0 r`, `ψt a = ψ` real: with `x' = Re virXPrime a`, `V = virVr a` and the amplitude `Ã(u) = conj A(u + i/2)`,
the integral of `Ã e^{iλφ(u; x')}` over `(-∞, V(-s₁)] ∪ [V(-s₁), V(s₁)] ∪ [V(s₁), ∞)` equals the top segment
`∫_{-s₁}^{s₁} g(x + i s₁/2) e^{iλ(a s + s³/3)} dx` (`s = x + i s₁/2`, `g = ampG`) plus `E` with
`‖E‖ ≤ C_R/λ² + C_P (λ⁻¹ + λ⁻²) e^{-cλ}`. -/
theorem upperIbp_c11_tail_concrete (M Ψ : ℝ) :
    ∃ rbar η₀ δ₀ : ℝ, 0 < rbar ∧ 0 < η₀ ∧ 0 < δ₀ ∧ ∀ r : ℝ, 0 < r → r ≤ rbar → ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ 1 → 2 * s₁ < r →
      ∃ CR CP c : ℝ, 0 ≤ CR ∧ 0 ≤ CP ∧ c = 5 / 12 * (s₁ / 2) * s₁ ^ 2 ∧
      ∀ (δ k lam a ψ : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → etaDelta δ < η₀ → 0 < k → 0 < lam →
        |a| ≤ s₁ ^ 2 / 4 → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a' ∈ ball (0 : ℂ) r, ‖ψt a'‖ ≤ Ψ) →
        ψt (a : ℂ) = (ψ : ℂ) →
        ∃ E : ℂ,
          ((∫ u in Iic (virVr a (-s₁)), starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
            (∫ u in virVr a (-s₁)..virVr a s₁, starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
            ∫ u in Ioi (virVr a s₁), starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) =
          (∫ x in (-s₁)..s₁, ampG δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
                ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))) + E ∧
          ‖E‖ ≤ CR / lam ^ 2 + CP * (1 / lam + 1 / lam ^ 2) * Real.exp (-(lam * c)) := by
  obtain ⟨ρc, mc, hρc, hmc, hchart⟩ := upperIbp_virChart
  obtain ⟨rA, mA, δA, CA, hrA, hmA, hδA, hCA, hG⟩ := upperIbp_ampG_data
  refine ⟨min rA ρc, mA * rA, min δA (1 / 40), lt_min hrA hρc, mul_pos hmA hrA, lt_min hδA (by norm_num), ?_⟩
  intro r hr0 hrle s₁ hs₁ hs₁1 hs₁r
  have hrA' : r ≤ rA := hrle.trans (min_le_left _ _)
  have hrρ : r ≤ ρc := hrle.trans (min_le_right _ _)
  have hρ₀ : 0 < mc * s₁ / 4 := by positivity
  obtain ⟨C₂, hC₂, hR⟩ := upperAmp_edge_oscAmpBound (ρ₀ := mc * s₁ / 4) (M := M) hρ₀
  obtain ⟨C₃, hC₃, hLf⟩ := upperAmp_edge_oscAmpBound_left (ρ₀ := mc * s₁ / 4) (M := M) hρ₀
  obtain ⟨rr, hrr, hrr1, hrr2⟩ : ∃ rr : ℝ, 0 < rr ∧ rr ≤ 1 / 64 ∧ rr ≤ mc * s₁ / 8 :=
    ⟨min (1 / 64) (mc * s₁ / 8), lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Km, hKm0, hKm⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ Km = max C₂ C₃ / rr ^ 2 := ⟨_, by positivity, rfl⟩
  have hKm2 : C₂ / rr ^ 2 ≤ Km := by rw [hKm]; gcongr; exact le_max_left _ _
  have hKm3 : C₃ / rr ^ 2 ≤ Km := by rw [hKm]; gcongr; exact le_max_right _ _
  have hmcs : 0 < mc * (s₁ / 2) := by positivity
  obtain ⟨f₀, hf₀def⟩ : ∃ f₀ : ℝ, f₀ = edgeF' (mc * (s₁ / 2)) := ⟨_, rfl⟩
  have hf₀ : 0 < f₀ := by rw [hf₀def]; exact edgeF'_pos hmcs
  obtain ⟨Dm, hDm0, hDm⟩ : ∃ Dm : ℝ, 0 < Dm ∧ Dm = 4 * π / 3 * (f₀ * (mc * (s₁ / 2))) :=
    ⟨_, by have := Real.pi_pos; positivity, rfl⟩
  obtain ⟨Wa, hWa0, hWa⟩ : ∃ Wa : ℝ, 0 < Wa ∧ Wa = ampGBound CA M Ψ r s₁ :=
    ⟨_, by unfold ampGBound; positivity, rfl⟩
  obtain ⟨arcK, harcK0, harcK⟩ : ∃ arcK : ℝ, 0 ≤ arcK ∧ arcK = (1 / (s₁ ^ 2 / 4) ^ 2 +
      3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 + 2 / (s₁ ^ 2 / 4) ^ 3 +
      3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) := ⟨_, by positivity, rfl⟩
  obtain ⟨Gb, hGb0, hGb⟩ : ∃ Gb : ℝ, 0 ≤ Gb ∧ Gb = Wa / (s₁ ^ 2 / 4) := ⟨_, by positivity, rfl⟩
  obtain ⟨Hb, hHb0, hHb⟩ : ∃ Hb : ℝ, 0 ≤ Hb ∧
      Hb = (Wa / (s₁ ^ 2 / 4) + Wa * (3 * s₁) / (s₁ ^ 2 / 4) ^ 2) / (s₁ ^ 2 / 4) := ⟨_, by positivity, rfl⟩
  obtain ⟨c, hc0, hcdef⟩ : ∃ c : ℝ, 0 < c ∧ c = 5 / 12 * (s₁ / 2) * s₁ ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨CR, hCRdef⟩ : ∃ CR : ℝ, CR = 2 * (arcK * (Wa * (s₁ / 2)) + (Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 +
      (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 + (4 * π / 3) * Km / Dm ^ 3)) := ⟨_, rfl⟩
  have hCR0 : 0 ≤ CR := by
    rw [hCRdef]; have := Real.pi_pos; positivity
  refine ⟨CR, 2 * max Gb Hb, c, hCR0, by positivity, hcdef, ?_⟩
  intro δ k lam a ψ F ψt hδ hδδ hη hk hlam ha hFd hFb hψd hψb hψ
  have hδA' : δ < δA := hδδ.trans_le (min_le_left _ _)
  have hδ40 : δ < 1 / 40 := hδδ.trans_le (min_le_right _ _)
  have hδ10 : δ < 1 / 10 := by linarith
  have hs₁s : s₁ ^ 2 / 4 ≤ s₁ / 4 := by nlinarith only [hs₁, hs₁1]
  have hars : |a| < r := by linarith only [ha, hs₁s, hs₁r, hs₁]
  have haρ : |a| < ρc := hars.trans_le hrρ
  have hs₁ρ : s₁ < ρc := by linarith only [hs₁r, hrρ, hs₁]
  obtain ⟨hOK, hedge⟩ := hchart a haρ
  have hs₁2 : s₁ ^ 2 / 4 < s₁ ^ 2 := by nlinarith only [sq_pos_of_pos hs₁]
  have hmaxle : max (-a) 0 ≤ (s₁ / 2) ^ 2 := by
    refine max_le ?_ (by positivity)
    have := neg_abs_le a
    nlinarith only [this, ha]
  have hsqh : √(max (-a) 0) ≤ s₁ / 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, hmaxle⟩
  have hsq : √(max (-a) 0) < s₁ := by linarith only [hsqh, hs₁]
  obtain ⟨hVpos, hVneg, hV1R, hV1L, hxR', hgap⟩ := hedge s₁ hsq hs₁ρ
  have hodd : virVr a (-s₁) = -virVr a s₁ :=
    (hOK s₁ (by rw [abs_of_pos hs₁]; exact hs₁ρ)).2.2.2.2.2.1
  have hodd' : -virVr a (-s₁) = virVr a s₁ := by rw [hodd]; ring
  have hlin : mc * s₁ ≤ virVr a s₁ := hOK.lin_le hρc hs₁.le hs₁ρ
  -- the amplitude data
  have hFd' : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) := hFd.mono ball_sub_bandUpper
  have hFb' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M := fun b hb => hFb b (ball_sub_band16 hb)
  have hd0 : (0 : ℝ) ≤ s₁ / 2 := by positivity
  have hdd : s₁ / 2 ≤ s₁ / 2 := le_rfl
  obtain ⟨U, hU, hg, hRect, hlink, hWR, hWL⟩ :=
    hG r hr0 hrA' δ k M Ψ F ψt a ψ s₁ (s₁ / 2) hδ hδA' hη hk hFd' hFb' hψd hψb hars hψ hs₁ hd0 hdd hs₁r
  have hWR' : ∀ t ∈ Icc (0 : ℝ) (s₁ / 2),
      ‖ampG δ k F ψt a (sigmaDelta δ a) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (ampG δ k F ψt a (sigmaDelta δ a)) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (deriv (ampG δ k F ψt a (sigmaDelta δ a))) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa := by
    rw [hWa]; exact hWR
  have hWL' : ∀ t ∈ Icc (0 : ℝ) (s₁ / 2),
      ‖ampG δ k F ψt a (sigmaDelta δ a) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (ampG δ k F ψt a (sigmaDelta δ a)) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (deriv (ampG δ k F ψt a (sigmaDelta δ a))) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa := by
    rw [hWa]; exact hWL
  -- the real-ray amplitude data
  have hv₀R : mc * s₁ / 4 + 2 * rr < virVr a s₁ := by linarith only [hlin, hrr2, hmc, hs₁, mul_pos hmc hs₁]
  have hv₀L : mc * s₁ / 4 + 2 * rr < -virVr a (-s₁) := by rw [hodd']; exact hv₀R
  obtain ⟨B1, B2, hBR, hK0R, hK1R, hK2R, hL1R, hL2R, hptR⟩ :=
    hR δ hδ hδ40 F k hk hFd hFb rr hrr hrr1 (virVr a s₁) hv₀R
  obtain ⟨B1t, B2t, hBLraw, hK0L, hK1L, hK2L, hL1L, hL2L, hptL⟩ :=
    hLf δ hδ hδ40 F k hk hFd hFb rr hrr hrr1 (-virVr a (-s₁)) hv₀L
  obtain ⟨hBL, eK0, eK1, eL2⟩ := oscAmpBound_congr (G := fun t : ℝ =>
      starRingEnd ℂ (starRingEnd ℂ (upperAmp δ F k (((-t : ℝ) : ℂ) + Complex.I / 2)))) hBLraw
    (fun t => by rw [Complex.conj_conj]; push_cast; rfl)
  have hexpR : Real.exp (-(2 * π * virVr a s₁)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, hVpos])
  have hexpL : Real.exp (-(2 * π * -virVr a (-s₁))) ≤ 1 := by
    rw [hodd']; exact hexpR
  have toKm : ∀ {C K E : ℝ}, 0 ≤ C → C / rr ^ 2 ≤ Km → 0 ≤ E → E ≤ 1 → K ≤ C / rr ^ 2 * E → K ≤ Km := by
    intro C K E hC hCK hE hE1 hK
    have : C / rr ^ 2 * E ≤ C / rr ^ 2 := mul_le_of_le_one_right (by positivity) hE1
    linarith only [hK, this, hCK]
  have hE0R : 0 ≤ Real.exp (-(2 * π * virVr a s₁)) := (Real.exp_pos _).le
  have hE0L : 0 ≤ Real.exp (-(2 * π * -virVr a (-s₁))) := (Real.exp_pos _).le
  have kR0 : hBR.K0 ≤ Km := toKm hC₂ hKm2 hE0R hexpR hK0R
  have kR1 : hBR.K1 ≤ Km := toKm hC₂ hKm2 hE0R hexpR hK1R
  have kR2 : hBR.L2 ≤ Km := toKm hC₂ hKm2 hE0R hexpR hL2R
  have kL0 : hBL.K0 ≤ Km := by rw [eK0]; exact toKm hC₃ hKm3 hE0L hexpL hK0L
  have kL1 : hBL.K1 ≤ Km := by rw [eK1]; exact toKm hC₃ hKm3 hE0L hexpL hK1L
  have kL2 : hBL.L2 ≤ Km := by rw [eL2]; exact toKm hC₃ hKm3 hE0L hexpL hL2L
  have hK0Rnn := hBR.hK0
  have hK0Lnn := hBL.hK0
  -- the gap
  have hDelta : Dm ≤ 4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re) := by
    have hp : mc * (s₁ / 2) ≤ virVr a (s₁ / 2) := hOK.lin_le hρc (by positivity) (by linarith only [hs₁ρ, hs₁])
    have hqp : mc * (s₁ - s₁ / 2) ≤ virVr a s₁ - virVr a (s₁ / 2) :=
      hOK.sub_ge (s := s₁ / 2) (by linarith only [hs₁ρ, hs₁, hρc]) (by linarith only [hs₁]) hs₁ρ
    have hx : (virXPrime (a : ℂ)).re ≤ edgeF (virVr a (s₁ / 2)) :=
      hgap (s₁ / 2) hsqh (by linarith only [hs₁ρ, hs₁])
    have := edge_gap_lower hmc hs₁ hp hqp hx
    rw [hDm, hf₀def]
    have hpi := Real.pi_pos
    nlinarith only [this, hpi]
  have hF'ge : f₀ ≤ edgeF' (virVr a s₁) := by
    rw [hf₀def]
    exact edgeF'_strictMono.monotone (by nlinarith only [hlin, hmc, hs₁])
  have hLR : ¬ False := fun h => h
  -- the tail identity
  obtain ⟨RemL, RemR, hid, hRL, hRR⟩ := upperIbp_c11_tail (lam := lam) (ah := a) (s₁ := s₁) (s₂ := r)
    (d := s₁ / 2) (x' := (virXPrime (a : ℂ)).re) (Wa := Wa) (V := virVr a) (V1 := virV1r a) (V2 := virV2r a)
    (g := ampG δ k F ψt a (sigmaDelta δ a)) (U := U)
    (B := fun u : ℝ => starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)))
    (B1 := B1) (B2 := B2) hlam hs₁ (by linarith only [hs₁r, hs₁]) hd0 hdd
    (by have := neg_abs_le a; nlinarith only [this, ha, sq_nonneg s₁])
    (fun s hs => (hOK s ((abs_lt.mpr hs).trans_le hrρ)).2.2.1)
    (fun s hs => (hOK s ((abs_lt.mpr hs).trans_le hrρ)).2.2.2.1)
    (fun s hs => (hOK s ((abs_lt.mpr hs).trans_le hrρ)).2.2.2.2.2.2.2)
    hV1R hV1L hVpos hVneg hxR' (by rw [hodd']; exact hxR')
    (continuous_upperAmp_edge hδ hδ10 hFd hk).continuousOn hBR
    (hint_of_bound (κ := 2 * π) (C := C₂ / rr ^ 2) (by positivity) hBR.hd1 (fun v hv => by
      rw [Complex.norm_conj]; exact hptR v hv))
    hBL
    (hint_of_bound (κ := 2 * π) (C := C₃ / rr ^ 2) (by positivity) hBL.hd1 (fun v hv => by
      have h := hptL v hv
      simp only [Complex.norm_conj]
      push_cast
      exact h))
    hU hg hRect (fun s hs => by
      have hs' : |s| < r := abs_lt.mpr hs
      have h1 := hlink s hs'
      rw [(hOK s (hs'.trans_le hrρ)).1, (hOK s (hs'.trans_le hrρ)).2.1] at h1
      exact h1) hWR' hWL'
  rw [← harcK] at hRL hRR
  have e1 : edgeF (-virVr a (-s₁)) = edgeF (virVr a s₁) := by rw [hodd']
  have e2 : edgeF' (-virVr a (-s₁)) = edgeF' (virVr a s₁) := by rw [hodd']
  rw [e1, e2] at hRL
  have hbig : ∀ {L2 K1 K0 : ℝ}, L2 ≤ Km → K1 ≤ Km → K0 ≤ Km → 0 ≤ K0 → ∀ F' : ℝ, f₀ ≤ F' →
      L2 / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 2 +
        (3 / 2 : ℝ) * K1 / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 2 +
        (1 / 2 : ℝ) * K0 * ((2 * π) / F') / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 2 +
        (4 * π / 3) * K0 / (4 * π / 3 * (edgeF (virVr a s₁) - (virXPrime (a : ℂ)).re)) ^ 3 ≤
      Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 + (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 +
        (4 * π / 3) * Km / Dm ^ 3 :=
    fun h1 h2 h3 h4 F' hF' => rem_const_le h1 h2 h3 h4 hDm0 hDelta hf₀ hF'
  have hCRhalf : ∀ X : ℝ, X ≤ Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 + (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 +
        (4 * π / 3) * Km / Dm ^ 3 → 1 / lam ^ 2 * (arcK * (Wa * (s₁ / 2)) + X) ≤ CR / 2 / lam ^ 2 := by
    intro X hX
    have : 1 / lam ^ 2 * (arcK * (Wa * (s₁ / 2)) + X) ≤ 1 / lam ^ 2 * (arcK * (Wa * (s₁ / 2)) +
        (Km / Dm ^ 2 + (3 / 2 : ℝ) * Km / Dm ^ 2 + (1 / 2 : ℝ) * Km * ((2 * π) / f₀) / Dm ^ 2 +
          (4 * π / 3) * Km / Dm ^ 3)) := by gcongr
    refine this.trans (le_of_eq ?_)
    rw [hCRdef]; ring
  have hRRb : ‖RemR‖ ≤ CR / 2 / lam ^ 2 :=
    hRR.trans (hCRhalf _ (hbig kR2 kR1 kR0 hK0Rnn _ hF'ge))
  have hRLb : ‖RemL‖ ≤ CR / 2 / lam ^ 2 :=
    hRL.trans (hCRhalf _ (hbig kL2 kL1 kL0 hK0Lnn _ hF'ge))
  -- boundary terms
  obtain ⟨gR0, gR1, -⟩ := hWR' (s₁ / 2) ⟨hd0, le_rfl⟩
  obtain ⟨gL0, gL1, -⟩ := hWL' (s₁ / 2) ⟨hd0, le_rfl⟩
  have hah : -(s₁ ^ 2 / 2) ≤ a := by have := neg_abs_le a; nlinarith only [this, ha, sq_nonneg s₁]
  have pR := upperIbp_P0_small (lam := lam) (ah := a) (s₁ := s₁) (d := s₁ / 2) (y := s₁) (Wa := Wa)
    (g := ampG δ k F ψt a (sigmaDelta δ a)) (g1 := deriv (ampG δ k F ψt a (sigmaDelta δ a)))
    hlam hs₁ hd0 hdd hah rfl gR0 gR1
  have pL := upperIbp_P0_small (lam := lam) (ah := a) (s₁ := s₁) (d := s₁ / 2) (y := -s₁) (Wa := Wa)
    (g := ampG δ k F ψt a (sigmaDelta δ a)) (g1 := deriv (ampG δ k F ψt a (sigmaDelta δ a)))
    hlam hs₁ hd0 hdd hah (neg_sq s₁) gL0 gL1
  rw [← hGb, ← hcdef] at pR pL
  have hHb' : Hb = (Gb + Wa * (3 * s₁) / (s₁ ^ 2 / 4) ^ 2) / (s₁ ^ 2 / 4) := by rw [hHb, hGb]
  rw [← hHb'] at pR pL
  refine ⟨?E, ?eq, ?bd⟩
  case bd => exact tail_error_norm hlam pL.1 pR.1 pL.2 pR.2 hRLb hRRb
  case eq => linear_combination hid

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_c11_tail_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_c11_tail_concrete

end

end FormalResearch.ModularBootstrap.FiveTerm
