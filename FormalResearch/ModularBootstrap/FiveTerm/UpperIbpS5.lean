module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpSplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpFullLine
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemLine
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpSaddleRem

/-!
# S5: the real-line three pieces equal the model integral plus the segment remainder

C11 (2), `cts:regI-vdC`.  **Proved.**  Combining `upperIbp_c11_tail_fullLine` (with the cutoff amplitude `G = m + χ (g - m)`),
the secant decomposition `ampG = model + rem` (`UpperIbpModel`) and the integral split (`UpperIbpSplit`):

`pieces = ∫_ℝ model(x + i s₁/2) e^{iλ(a s + s³/3)} dx + ∫_{-s₁}^{s₁} rem(x + i s₁/2) e^{iλ(a s + s³/3)} dx + E`,
`‖E‖ ≤ C_R/λ² + C_E e^{-λ c}`,

with `model = (C₀ + (s² + â)C₁ + i s B₁)(s + iσ)^{-1/2} e^{iψ s}`, `â = a + ψ/λ`, and `C₀, C₁, B₁, R_ev, Q_odd` the secant data
of `B = ampB(·, a)` (`secC0, secC1, secB1, secRev, secQodd`).  The constants depend only on `(M, Ψ, s₁)`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval
open FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.FineOrderSigned

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

noncomputable section

/-- The three real-line pieces of the C11 tail theorem (the integral of `conj A(u + i/2) e^{iλ φ(u)}` over `ℝ`, split at `±V(s₁)`). -/
def edgePieces (δ k lam a s₁ : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ u in Iic (virVr a (-s₁)), starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
    (∫ u in virVr a (-s₁)..virVr a s₁, starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
    ∫ u in Ioi (virVr a s₁), starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))

/-- **Bounds for the secant coefficients.**  Class: proved. -/
theorem sec_coeff_bounds {B : ℂ → ℂ} {r K : ℝ} (hr : 0 < r) (hB : DifferentiableOn ℂ B (ball (0 : ℂ) r))
    (hM : ∀ w ∈ ball (0 : ℂ) r, ‖B w‖ ≤ K) {ah σ : ℂ} (h₁ : ‖-ah‖ ≤ r ^ 2 / 8) (h₂ : ‖-σ ^ 2‖ ≤ r ^ 2 / 8) :
    ‖secC0 B ah‖ ≤ K ∧ ‖secC1 B r ah σ‖ ≤ 3 * K / r ^ 2 ∧ ‖secB1 B ah‖ ≤ 2 * K / r := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hM 0 (mem_ball_self hr))
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨norm_evenPart_le hr hM (by rw [mem_ball_zero_iff]; nlinarith only [h₁, hr2]), ?_, ?_⟩
  · unfold secC1
    have hS : (0 : ℝ) < secS r := by unfold secS; positivity
    have hlt : r ^ 2 / 8 < secS r := by unfold secS; nlinarith only [hr2]
    refine (norm_divQ_le (h := evenPart B) (R := secS r) (r := r ^ 2 / 8) hS hlt (fun z hz => norm_evenPart_le hr hM (by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact secS_lt_sq hr)) h₁ h₂).trans ?_
    have e : secS r * K / (secS r - r ^ 2 / 8) ^ 2 = 144 / 49 * K / r ^ 2 := by
      unfold secS; field_simp; ring
    rw [e]
    have : 0 ≤ K / r ^ 2 := by positivity
    have e1 : 144 / 49 * K / r ^ 2 = 144 / 49 * (K / r ^ 2) := by ring
    have e2 : 3 * K / r ^ 2 = 3 * (K / r ^ 2) := by ring
    rw [e1, e2]; nlinarith only [this]
  · unfold secB1
    have := norm_oddPartI_le (h := B) (r := r) (ρ := r / 2) (M := K) (by positivity) (by linarith only [hr]) hB hM
      (q := -ah) (by nlinarith only [h₁, hr2])
    have e : K / (r / 2) = 2 * K / r := by field_simp
    rwa [e] at this

/-- The model amplitude is bounded by polynomial growth uniformly in the coefficients' bounds. -/
theorem model_line_bound {σ ψ d Ψ c0 c1 c2 ah₀ : ℝ} (hσ : 0 ≤ σ) (hd : 0 < d) (hψ : |ψ| ≤ Ψ)
    {ah C0 C1 B1 : ℂ} (h0 : ‖C0‖ ≤ c0) (h1 : ‖C1‖ ≤ c1) (h2 : ‖B1‖ ≤ c2) (hah : ‖ah‖ ≤ ah₀) (x : ℝ) :
    ‖modelAmp σ ψ ah C0 C1 B1 ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      ((c0 + c1 * (d ^ 2 + ah₀ + 1) + c2 * (d + 1)) * d ^ (-(1 : ℝ) / 2) * Real.exp (Ψ * d)) * (1 + x ^ 2) := by
  refine (norm_modelAmp_line_le hσ hd ah C0 C1 B1 x).trans ?_
  have hex : Real.exp (-(ψ * d)) ≤ Real.exp (Ψ * d) := by
    refine Real.exp_le_exp.mpr ?_
    have := (abs_le.mp hψ).1
    nlinarith only [this, hd]
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans h1
  have hdd : 0 ≤ d ^ (-(1 : ℝ) / 2) := by positivity
  have hx1 : 0 ≤ 1 + x ^ 2 := by positivity
  have hnn : 0 ≤ ‖C0‖ + ‖C1‖ * (d ^ 2 + ‖ah‖ + 1) + ‖B1‖ * (d + 1) := by positivity
  have hP : ‖C0‖ + ‖C1‖ * (d ^ 2 + ‖ah‖ + 1) + ‖B1‖ * (d + 1) ≤ c0 + c1 * (d ^ 2 + ah₀ + 1) + c2 * (d + 1) := by
    have a1 : ‖C1‖ * (d ^ 2 + ‖ah‖ + 1) ≤ c1 * (d ^ 2 + ah₀ + 1) :=
      mul_le_mul h1 (by linarith only [hah]) (by positivity) hc1
    have a2 : ‖B1‖ * (d + 1) ≤ c2 * (d + 1) := mul_le_mul_of_nonneg_right h2 (by linarith only [hd])
    linarith only [h0, a1, a2]
  have hQ : 0 ≤ (c0 + c1 * (d ^ 2 + ah₀ + 1) + c2 * (d + 1)) * d ^ (-(1 : ℝ) / 2) := mul_nonneg (hnn.trans hP) hdd
  have hq1 : (‖C0‖ + ‖C1‖ * (d ^ 2 + ‖ah‖ + 1) + ‖B1‖ * (d + 1)) * d ^ (-(1 : ℝ) / 2) * Real.exp (-(ψ * d)) ≤
      (c0 + c1 * (d ^ 2 + ah₀ + 1) + c2 * (d + 1)) * d ^ (-(1 : ℝ) / 2) * Real.exp (Ψ * d) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hP hdd) hex (Real.exp_pos _).le hQ
  exact mul_le_mul_of_nonneg_right hq1 hx1

/-- `â = a + ψ/λ`. -/
def ahat (a ψ lam : ℝ) : ℂ := (a : ℂ) + (ψ : ℂ) / (lam : ℂ)

/-- `B = ampB(·, a)`. -/
def ampBa (δ k : ℝ) (F ψt : ℂ → ℂ) (a : ℝ) : ℂ → ℂ := fun s => ampB δ k F ψt s (a : ℂ)

/-- The full-line integral of the model amplitude against the cubic phase on `Im s = s₁/2`. -/
def modelInt (δ k lam a ψ s₁ rs : ℝ) (F ψt : ℂ → ℂ) : ℂ :=
  ∫ x : ℝ, modelAmp (sigmaDelta δ a) ψ (ahat a ψ lam)
    (secC0 (ampBa δ k F ψt a) (ahat a ψ lam)) (secC1 (ampBa δ k F ψt a) rs (ahat a ψ lam) (sigmaDelta δ a : ℂ))
    (secB1 (ampBa δ k F ψt a) (ahat a ψ lam)) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x

/-- The segment integral of the remainder amplitude. -/
def remInt (δ k lam a ψ s₁ rs : ℝ) (F ψt : ℂ → ℂ) : ℂ :=
  ∫ x in (-s₁)..s₁, remAmp (sigmaDelta δ a) ψ (ahat a ψ lam)
    (secRev (ampBa δ k F ψt a) rs (ahat a ψ lam) (sigmaDelta δ a : ℂ)) (secQodd (ampBa δ k F ψt a) rs (ahat a ψ lam))
    ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x

lemma ampB_diffAt_s {δ k : ℝ} {F ψt : ℂ → ℂ} {s a : ℂ}
    (h : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (s, a)) :
    DifferentiableAt ℂ (fun t : ℂ => ampB δ k F ψt t a) s := by
  have := ContDiffAt.comp (g := fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (f := fun t : ℂ => (t, a)) s h
    (contDiff_id.prodMk contDiff_const).contDiffAt
  exact this.differentiableAt (by norm_num)

/-- On the segment of the line `Im s = s₁/2` with `|x| ≤ 3 s₁/2` and `20 s₁² ≤ r²`: `‖s‖² ≤ r²/8`. -/
lemma line_seg_norm_sq {s₁ r x : ℝ} (hs : 0 < s₁) (hs20 : 20 * s₁ ^ 2 ≤ r ^ 2) (hx : |x| ≤ 3 * s₁ / 2) :
    ‖(x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ r ^ 2 / 8 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have : x ^ 2 ≤ (3 * s₁ / 2) ^ 2 := by rw [← sq_abs x]; exact sq_le_sq' (by linarith only [abs_nonneg x, hs]) hx
  nlinarith only [this, hs20]


/-- **S5.**  The real-line three pieces equal the model integral plus the segment remainder, up to `E`.  Class: proved.
For `(M, Ψ)` there is a radius `r̄ > 0` such that for **every** `0 < rs ≤ r̄` (the secant radius, also the radius of the phase ball) there are
thresholds `η₀, δ₀`; for every `s₁ ≤ 1` with `20 s₁² ≤ rs²` constants `C_R, C_E, c`
(depending only on `M, Ψ, rs, s₁`) such that for all `δ < δ₀`, `η_δ < η₀`, `k > 0`, `λ ≥ 1`, `|a| ≤ s₁²/4`, `Ψ ≤ λ s₁²/4`, comb remainder
`F` (holomorphic on `bandUpper (1/8)`, `|F| ≤ M` on `|Im b - 1/2| < 1/16`) and phase `ψt` (holomorphic on `ball 0 rs`, `|ψt| ≤ Ψ`,
`ψt(a) = ψ`):
`pieces = modelInt + remInt + E`, `‖E‖ ≤ C_R/λ² + C_E e^{-λ c}`. -/
theorem upperIbp_s5 (M Ψ : ℝ) :
    ∃ rbar : ℝ, 0 < rbar ∧ ∀ rs : ℝ, 0 < rs → rs ≤ rbar → ∃ η₀ δ₀ : ℝ, 0 < η₀ ∧ 0 < δ₀ ∧
      ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ 1 → 20 * s₁ ^ 2 ≤ rs ^ 2 →
        ∃ CR CE c CK CV CS : ℝ, 0 ≤ CR ∧ 0 ≤ CE ∧ 0 < c ∧ 0 ≤ CK ∧ 0 ≤ CV ∧ 0 ≤ CS ∧
        ∀ (δ k lam a ψ : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → etaDelta δ < η₀ → 0 < k → 1 ≤ lam →
          |a| ≤ s₁ ^ 2 / 4 → Ψ ≤ lam * (s₁ ^ 2 / 4) → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
          (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
          DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) → (∀ a' ∈ ball (0 : ℂ) rs, ‖ψt a'‖ ≤ Ψ) →
          ψt (a : ℂ) = (ψ : ℂ) →
          ∃ E : ℂ, edgePieces δ k lam a s₁ F =
              modelInt δ k lam a ψ s₁ rs F ψt + remInt δ k lam a ψ s₁ rs F ψt + E ∧
            ‖E‖ ≤ CR / lam ^ 2 + CE * Real.exp (-(lam * c)) ∧
            (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖remInt δ k lam a ψ s₁ rs F ψt‖ ≤
              lam⁻¹ * ((CK * h ^ (-(1 : ℝ) / 2)) *
                (Real.exp (-(lam * (5 / 12 * h * s₁ ^ 2))) * (2 + 2 * (s₁ / 2 - h)) +
                  Real.exp (-(lam * (h * ((a + ψ / lam) - h ^ 2 / 3)))) * Real.sqrt (π / (lam * h))))) ∧
            ∀ s₀ : ℝ, 0 < s₀ → a + ψ / lam = -(s₀ ^ 2) → 2 ≤ lam * s₀ ^ 3 →
              ‖remInt δ k lam a ψ s₁ rs F ψt‖ ≤ saddleRHS CV CS s₁ lam s₀ := by
  obtain ⟨rf, ηf, δf, hrf, hηf, hδf, Hf⟩ := upperIbp_c11_tail_fullLine M Ψ
  obtain ⟨rB, δB, CB, hrB, hδB, hCB, hsm⟩ := ampB_smooth_le
  obtain ⟨r5, m5, M5, hr5, hm5, hM5, hpre⟩ := sigmaDelta_virV_preimage
  refine ⟨min rf (min rB r5), lt_min hrf (lt_min hrB hr5), fun rs hrs hrsbar => ?_⟩
  have hrsf : rs ≤ rf := hrsbar.trans (min_le_left _ _)
  have hrsB : rs ≤ rB := hrsbar.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrs5 : rs ≤ r5 := hrsbar.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min ηf (m5 * rs / 3), min δf (min δB (1 / 5)), lt_min hηf (by positivity),
    lt_min hδf (lt_min hδB (by norm_num)), ?_⟩
  intro s₁ hs₁ hs₁1 hs20
  have hs2rs : 2 * s₁ < rs := by
    by_contra h
    push Not at h
    nlinarith only [h, hs20, hs₁, hrs]
  obtain ⟨CRf, CPf, cf, hCR, hCP, hcf, H2⟩ := Hf rs hrs hrsf s₁ hs₁ hs₁1 hs2rs
  -- constants
  set d : ℝ := s₁ / 2 with hd
  have hd0 : 0 < d := by rw [hd]; positivity
  set b : ℝ := 3 * s₁ / 2 with hb
  set K : ℝ := CB * Real.exp (M + Ψ * rs) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set Wm : ℝ := (K + 3 * K / rs ^ 2 * (d ^ 2 + s₁ ^ 2 / 2 + 1) + 2 * K / rs * (d + 1)) * d ^ (-(1 : ℝ) / 2) *
    Real.exp (Ψ * d) with hWm
  have hWm0 : 0 ≤ Wm := by rw [hWm]; positivity
  set Wg : ℝ := K * d ^ (-(1 : ℝ) / 2) * Real.exp (Ψ * d) with hWg
  have hWg0 : 0 ≤ Wg := by rw [hWg]; positivity
  set Wgl : ℝ := 2 * Wm * (1 + b ^ 2) + Wg with hWgl
  have hWgl0 : 0 ≤ Wgl := by rw [hWgl]; positivity
  set D : ℝ := Wg + Wm * (1 + b ^ 2) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  set c₂ : ℝ := 5 / 12 * (s₁ / 2) * s₁ ^ 2 with hc₂
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  set cmin : ℝ := min cf c₂ with hcmin
  have hcmin0 : 0 < cmin := lt_min hcf hc₂0
  set CE : ℝ := 2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d)) + s₁ * D with hCE
  have hCE0 : 0 ≤ CE := by rw [hCE]; have := Real.pi_pos; positivity
  have hCK0 : 0 ≤ remHK (rs ^ 2 / 16) (93 * K / rs ^ 4) (4 * K / rs ^ 3) rs :=
    remHK_nonneg (by positivity) (by positivity) (by positivity) hrs.le
  have hKc1 : 0 ≤ remKc rs K 1 := remKc_nonneg hrs hK0 zero_le_one
  have hKc5 : 0 ≤ remKc rs K 5 := remKc_nonneg hrs hK0 (by norm_num)
  refine ⟨CRf, CE, cmin, remHK (rs ^ 2 / 16) (93 * K / rs ^ 4) (4 * K / rs ^ 3) rs, remKc rs K 1 * s₁ ^ (-(1 : ℝ) / 2),
    remKc rs K 1 + 20 * remKc rs K 5, hCR, hCE0, hcmin0, hCK0, mul_nonneg hKc1 (Real.rpow_nonneg hs₁.le _),
    by positivity, ?_⟩
  intro δ k lam a ψ F ψt hδ hδδ hη hk hlam ha hΨlam hFd hFb hψd hψb hψ
  have hlam0 : 0 < lam := by linarith only [hlam]
  have hδf' : δ < δf := hδδ.trans_le (min_le_left _ _)
  have hδB' : δ < δB := hδδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ5 : δ < 1 / 5 := hδδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hηf' : etaDelta δ < ηf := hη.trans_le (min_le_left _ _)
  have hη3 : etaDelta δ < m5 * rs / 3 := hη.trans_le (min_le_right _ _)
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ (by linarith only [hδ5])).1
  -- the point `a`
  have hs₁s : s₁ ^ 2 / 4 ≤ s₁ / 4 := by nlinarith only [hs₁, hs₁1]
  have ha_rs : |a| < rs / 8 := by linarith only [ha, hs₁s, hs2rs]
  have haC : ‖(a : ℂ)‖ < rs := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [ha_rs, hrs]
  have haball : (a : ℂ) ∈ ball (0 : ℂ) rs := mem_ball_zero_iff.mpr haC
  have hψn : ‖ψt (a : ℂ)‖ ≤ Ψ := hψb _ haball
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans hψn
  have hψabs : |ψ| ≤ Ψ := by
    rw [hψ, Complex.norm_real, Real.norm_eq_abs] at hψn; exact hψn
  -- `σ`
  obtain ⟨hσpos, -, -, -, hσle⟩ := hpre a δ (ha_rs.trans (by linarith only [hrs5, hrs])) hη0
    (hη3.trans_le (by nlinarith only [hrs5, hm5, hrs]))
  set σ : ℝ := sigmaDelta δ a with hσ
  have hσrs : σ < rs / 3 := by
    have h1 : σ ≤ etaDelta δ / m5 := hσle
    have h2 : etaDelta δ / m5 < rs / 3 := by
      rw [div_lt_iff₀ hm5]; nlinarith only [hη3]
    linarith only [h1, h2]
  have hσ2 : ‖-(σ : ℂ) ^ 2‖ ≤ rs ^ 2 / 8 := by
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσpos]
    nlinarith only [hσrs, hσpos, hrs]
  -- the nodes
  have hah : ‖ahat a ψ lam‖ ≤ s₁ ^ 2 / 2 := by
    unfold ahat
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hlam0]
    have : |ψ| / lam ≤ s₁ ^ 2 / 4 := by
      rw [div_le_iff₀ hlam0]; nlinarith only [hψabs, hΨlam]
    linarith only [ha, this]
  have hah8 : ‖-ahat a ψ lam‖ ≤ rs ^ 2 / 8 := by
    rw [norm_neg]; nlinarith only [hah, hs20]
  -- the amplitude
  have hFd' : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) := hFd.mono ball_sub_bandUpper
  have hFb' : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M := fun b hb => hFb b (ball_sub_band16 hb)
  have hψd' : DifferentiableOn ℂ ψt (ball (0 : ℂ) rs) := hψd
  have hψb' : ∀ a' ∈ ball (0 : ℂ) rs, ‖ψt a'‖ ≤ Ψ := hψb
  have hsmw : ∀ w : ℂ, ‖w‖ < rs → ‖ampB δ k F ψt w (a : ℂ)‖ ≤ K ∧
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (w, (a : ℂ)) :=
    fun w hw => hsm rs hrs hrsB δ k M Ψ F ψt hδ hδB' hk hFd' hFb' hψd' hψb' w (a : ℂ) hw haC
  have hBd : DifferentiableOn ℂ (ampBa δ k F ψt a) (ball (0 : ℂ) rs) := fun s hs =>
    (ampB_diffAt_s (hsmw s (mem_ball_zero_iff.mp hs)).2).differentiableWithinAt
  have hBM : ∀ w ∈ ball (0 : ℂ) rs, ‖ampBa δ k F ψt a w‖ ≤ K := fun w hw => (hsmw w (mem_ball_zero_iff.mp hw)).1
  obtain ⟨hC0, hC1, hB1⟩ := sec_coeff_bounds hrs hBd hBM hah8 hσ2
  have hσ0 : 0 ≤ σ := hσpos.le
  -- the model on the line
  have hmc := continuous_modelAmp_line (σ := σ) (ψ := ψ) (d := d) hσ0 hd0 (ahat a ψ lam)
    (secC0 (ampBa δ k F ψt a) (ahat a ψ lam)) (secC1 (ampBa δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ))
    (secB1 (ampBa δ k F ψt a) (ahat a ψ lam))
  have hmb : ∀ x : ℝ, ‖modelAmp σ ψ (ahat a ψ lam) (secC0 (ampBa δ k F ψt a) (ahat a ψ lam))
      (secC1 (ampBa δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ)) (secB1 (ampBa δ k F ψt a) (ahat a ψ lam))
      ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wm * (1 + x ^ 2) := fun x =>
    model_line_bound hσ0 hd0 hψabs hC0 hC1 hB1 hah x
  -- the true amplitude on the segment
  have hseg : ∀ x : ℝ, |x| ≤ b → ‖(x : ℂ) + (d : ℂ) * Complex.I‖ < rs ∧
      (((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 ∈ ball (0 : ℂ) (secR rs)) := by
    intro x hx
    have h := line_seg_norm_sq hs₁ hs20 hx
    refine ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      nlinarith only [h, hcon, hrs]
    · rw [mem_ball_zero_iff, norm_pow]
      unfold secR
      nlinarith only [h, hrs]
  set g : ℂ → ℂ := ampG δ k F ψt a σ with hg
  have hgform : ∀ s : ℂ, g s = ampBa δ k F ψt a s * sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s) := by
    intro s; simp only [hg, ampG, ampBa, hψ]
  have hgc : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * Complex.I)) (Icc (-b) b) := by
    intro x hx
    have hx' : |x| ≤ b := abs_le.mpr hx
    have hsx := (hseg x hx').1
    have h1 : DifferentiableAt ℂ (ampBa δ k F ψt a) ((x : ℂ) + (d : ℂ) * Complex.I) :=
      ampB_diffAt_s (hsmw _ hsx).2
    have h2 := differentiableAt_sqrtInvDown (σ := σ) (s := (x : ℂ) + (d : ℂ) * Complex.I) (slit_line hσ0 hd0 x)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * (ψ : ℂ) * w)) ((x : ℂ) + (d : ℂ) * Complex.I) := by
      fun_prop
    have h4 : DifferentiableAt ℂ g ((x : ℂ) + (d : ℂ) * Complex.I) := by
      have : g = fun s => ampBa δ k F ψt a s * sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s) :=
        funext hgform
      rw [this]; exact (h1.mul h2).mul h3
    have h5 : Continuous fun y : ℝ => (y : ℂ) + (d : ℂ) * Complex.I := by fun_prop
    exact (ContinuousAt.comp (g := g) (f := fun y : ℝ => (y : ℂ) + (d : ℂ) * Complex.I) (x := x)
      h4.continuousAt h5.continuousAt).continuousWithinAt
  have hgb : ∀ x ∈ Icc (-b) b, ‖g ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wg := by
    intro x hx
    have hsx := (hseg x (abs_le.mpr hx)).1
    rw [hgform, norm_mul, norm_mul, norm_exp_phase_line]
    have h1 := (hsmw _ hsx).1
    have h2 := norm_sqrtInvDown_line_le hσ0 hd0 x
    have h3 : Real.exp (-(ψ * d)) ≤ Real.exp (Ψ * d) := by
      refine Real.exp_le_exp.mpr ?_
      have := (abs_le.mp hψabs).1
      nlinarith only [this, hd0]
    calc ‖ampBa δ k F ψt a ((x : ℂ) + (d : ℂ) * Complex.I)‖ * ‖sqrtInvDown σ ((x : ℂ) + (d : ℂ) * Complex.I)‖ *
          Real.exp (-(ψ * d)) ≤ K * d ^ (-(1 : ℝ) / 2) * Real.exp (Ψ * d) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hK0) h3 (Real.exp_pos _).le (by positivity)
      _ = Wg := by rw [hWg]
  obtain ⟨G, hGc, hGb, hGg, hGm, hGd⟩ := exists_cutoff_extension (m := modelAmp σ ψ (ahat a ψ lam)
      (secC0 (ampBa δ k F ψt a) (ahat a ψ lam)) (secC1 (ampBa δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ))
      (secB1 (ampBa δ k F ψt a) (ahat a ψ lam))) (g := g) (s₁ := s₁) (d := d) (Wm := Wm) (Wg := Wg) hs₁ hWm0 hmc hmb hgc hgb
  -- the full-line theorem
  obtain ⟨E₁, hE₁eq, hE₁b⟩ := H2 δ k lam a ψ Wgl F ψt G hδ (hδf') hηf' hk hlam0 ha hFd hFb hψd hψb hψ hWgl0 hGc hGb
    (fun x hx => by rw [hGg x (abs_le.mpr hx)])
  have hah_a : -(s₁ ^ 2 / 2) ≤ a := by
    have := neg_abs_le a
    nlinarith only [this, ha, sq_nonneg s₁]
  obtain ⟨E₂, hsplit, hint, hE₂⟩ := integral_cutoff_split (m := modelAmp σ ψ (ahat a ψ lam)
      (secC0 (ampBa δ k F ψt a) (ahat a ψ lam)) (secC1 (ampBa δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ))
      (secB1 (ampBa δ k F ψt a) (ahat a ψ lam))) (g := g) (G := G) (lam := lam) (a := a) (s₁ := s₁) (Wm := Wm) (D := D)
    hlam0 hs₁ hah_a hWm0 hmc hmb hGc hGd hGm hGg
  have hrem : remInt δ k lam a ψ s₁ rs F ψt = ∫ x in (-s₁)..s₁, (g ((x : ℂ) + (d : ℂ) * Complex.I) -
      modelAmp σ ψ (ahat a ψ lam) (secC0 (ampBa δ k F ψt a) (ahat a ψ lam))
        (secC1 (ampBa δ k F ψt a) rs (ahat a ψ lam) (σ : ℂ)) (secB1 (ampBa δ k F ψt a) (ahat a ψ lam))
        ((x : ℂ) + (d : ℂ) * Complex.I)) * linePhase lam a s₁ x := by
    unfold remInt
    rw [← hσ]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith only [hs₁])] at hx
    have hx' : |x| ≤ b := by have := abs_le.mpr hx; rw [hb]; linarith only [this, hs₁]
    obtain ⟨hsn, hsq⟩ := hseg x hx'
    have := ampG_eq_model_add_rem (B := ampBa δ k F ψt a) (r := rs) (ah := ahat a ψ lam) (σc := (σ : ℂ)) (σ := σ) (ψ := ψ)
      hrs hBd (by rw [mem_ball_zero_iff]; unfold secR; nlinarith only [hah8, hrs]) (by rw [mem_ball_zero_iff]; unfold secR; nlinarith only [hσ2, hrs]) rfl hsq
    simp only [hgform]
    rw [this]
    simp only [add_sub_cancel_left]
    rfl
  have h0 : edgePieces δ k lam a s₁ F = (∫ x : ℝ, G ((x : ℂ) + (d : ℂ) * Complex.I) * linePhase lam a s₁ x) + E₁ := hE₁eq
  refine ⟨E₁ + E₂, ?_, ?_, ?_, ?_⟩
  · rw [h0, hsplit, hrem]
    unfold modelInt
    ring
  · have hcf1 : Real.exp (-(lam * cf)) ≤ Real.exp (-(lam * cmin)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [min_le_left cf c₂, hlam0]
    have hc21 : Real.exp (-(lam * c₂)) ≤ Real.exp (-(lam * cmin)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [min_le_right cf c₂, hlam0]
    have hE₂' : ‖E₂‖ ≤ s₁ * D * Real.exp (-(lam * cmin)) :=
      hE₂.trans (mul_le_mul_of_nonneg_left hc21 (by positivity))
    have hq1 : 1 / lam + 1 / lam ^ 2 ≤ 2 := by
      have a1 : 1 / lam ≤ 1 := by rw [div_le_one hlam0]; exact hlam
      have a2 : 1 / lam ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hlam]
      linarith only [a1, a2]
    have hq2 : (1 + 2 * s₁ ^ 2 + 4 / (lam * d)) * √(π / (lam * d / 2)) ≤ (1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d) := by
      have hl1 : 4 / (lam * d) ≤ 4 / d := by
        rw [div_le_div_iff₀ (by positivity) hd0]; nlinarith only [hlam, hd0]
      have hl2 : √(π / (lam * d / 2)) ≤ √(2 * π / d) := by
        refine Real.sqrt_le_sqrt ?_
        have : π / (lam * d / 2) = 2 * π / (lam * d) := by field_simp
        rw [this]
        rw [div_le_div_iff₀ (by positivity) hd0]
        nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hd0.le) (sub_nonneg.mpr hlam)]
      exact mul_le_mul (by linarith only [hl1]) hl2 (Real.sqrt_nonneg _) (by positivity)
    have hE₁' : ‖E₁‖ ≤ CRf / lam ^ 2 + (2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d))) *
        Real.exp (-(lam * cmin)) := by
      refine hE₁b.trans ?_
      have hcoef : CPf * (1 / lam + 1 / lam ^ 2) + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / (lam * d)) * √(π / (lam * d / 2))) ≤
          2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d)) := by
        have := mul_le_mul_of_nonneg_left hq1 hCP
        have h2 := mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ) ≤ 2 * Wgl)
        linarith only [this, h2]
      have hnn : 0 ≤ CPf * (1 / lam + 1 / lam ^ 2) + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / (lam * d)) * √(π / (lam * d / 2))) := by
        positivity
      have hnn' : 0 ≤ 2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d)) := hnn.trans hcoef
      have step : (CPf * (1 / lam + 1 / lam ^ 2) + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / (lam * d)) * √(π / (lam * d / 2)))) *
          Real.exp (-(lam * cf)) ≤ (2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d))) *
          Real.exp (-(lam * cmin)) := mul_le_mul hcoef hcf1 (Real.exp_pos _).le hnn'
      linarith only [step]
    calc ‖E₁ + E₂‖ ≤ ‖E₁‖ + ‖E₂‖ := norm_add_le _ _
      _ ≤ CRf / lam ^ 2 + (2 * CPf + 2 * Wgl * ((1 + 2 * s₁ ^ 2 + 4 / d) * √(2 * π / d))) * Real.exp (-(lam * cmin)) +
          s₁ * D * Real.exp (-(lam * cmin)) := add_le_add hE₁' hE₂'
      _ = CRf / lam ^ 2 + CE * Real.exp (-(lam * cmin)) := by rw [hCE]; ring
  · intro h hh hhd
    have hahe : (((a + ψ / lam : ℝ)) : ℂ) = ahat a ψ lam := by unfold ahat; push_cast; ring
    have hah' : -(s₁ ^ 2 / 2) ≤ a + ψ / lam := by
      have h1 : |a + ψ / lam| ≤ s₁ ^ 2 / 2 := by
        have := hah
        rw [← hahe, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      have := neg_abs_le (a + ψ / lam)
      linarith only [this, h1]
    have hmain := remLine_bound (B := ampBa δ k F ψt a) (rs := rs) (M := K) (σ := σ) (ψ := ψ) (a := a) (lam := lam)
      (s₁ := s₁) (h := h) hrs hBd hBM (by rw [hahe]; exact hah8) hσ2 hσ0 hlam0 hs₁ hs20 hah' hh hhd
    rw [hahe] at hmain
    unfold remInt
    rw [← hσ]
    exact hmain
  · intro s₀ hs₀ hahs hμ
    have hahe : (((a + ψ / lam : ℝ)) : ℂ) = ahat a ψ lam := by unfold ahat; push_cast; ring
    have hah' : -(s₁ ^ 2 / 2) ≤ a + ψ / lam := by
      have h1 : |a + ψ / lam| ≤ s₁ ^ 2 / 2 := by
        have := hah
        rw [← hahe, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      have := neg_abs_le (a + ψ / lam)
      linarith only [this, h1]
    have hs₀s₁ : s₀ ^ 2 ≤ s₁ ^ 2 / 2 := by linarith only [hah', hahs]
    have hmain := remSaddle_bound (B := ampBa δ k F ψt a) (rs := rs) (M := K) (σ := σ) (ψ := ψ) (a := a) (lam := lam)
      (s₁ := s₁) (s₀ := s₀) hrs hBd hBM (by rw [hahe]; exact hah8) hσ2 hσpos hlam0 hs₁ hs20 hs₀ hahs hs₀s₁ hμ
    rw [hahe] at hmain
    unfold remInt
    rw [← hσ]
    exact hmain

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_s5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_s5

end

end FormalResearch.ModularBootstrap.FiveTerm
