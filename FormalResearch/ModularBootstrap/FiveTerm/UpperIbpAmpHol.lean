module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpExplicit
public import FormalResearch.Analysis.OscIbpHolomorphic

/-!
# The `s`-chart amplitude `g = (Ã ∘ V) V'` of the C11 tail estimate: holomorphy, link and `C²` bounds

C11 (2), `cts:regI-vdC`.  **Proved.**  With the explicit amplitude `ampB` of Lemma BC (`UpperAmpExplicit`), the root
`(s + iσ)^{-1/2}` taken with the **downward cut** `-i[σ, ∞)` (`sqrtInvDown`, equal to the principal branch for real `s`), and
the saddle-linear phase `e^{iψ s}` moved back out of `ampB`,
`g(s) = ampB(s, a) · (s + iσ)^{-1/2} · e^{iψ s}`
is holomorphic on `{‖s‖ < r'} ∖ (-i[σ,∞))`, equals `conj(upperAmp (V(s;a) + i/2)) · ∂_sV(s;a)` for real `s`
(`ampB_edge`), and has `‖g‖, ‖g'‖, ‖g''‖ ≤ W_a` on the vertical sides `±s₁ + i[0,d]` with `W_a` independent of
`δ, k, a, ψ, F` (the Cauchy balls of radius `s₁/2` avoid the cut, where `|s + iσ| ≥ s₁/2`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.Analysis.OscIbp

noncomputable section

/-- `(s + iσ)^{-1/2}` with the cut moved to `-i[σ,∞)`: `e^{-iπ/4} (σ - i s)^{-1/2}`. -/
def sqrtInvDown (σ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ((σ : ℂ) - Complex.I * s) ^ (-(1 / 2 : ℂ))

/-- For real `s` and `σ > 0` the downward-cut root is the principal branch. -/
lemma sqrtInvDown_real {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    sqrtInvDown σ (s : ℂ) = ((s : ℂ) + (σ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
  set w : ℂ := (σ : ℂ) - Complex.I * (s : ℂ) with hw
  have hwre : 0 < w.re := by simp [hw, hσ]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwre; simp at hwre
  have hz : (s : ℂ) + (σ : ℂ) * Complex.I = Complex.I * w := by
    rw [hw]; ring_nf; rw [Complex.I_sq]; ring
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have harg : Complex.arg Complex.I + Complex.arg w ∈ Set.Ioc (-π) π := by
    have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwre)
    have h2 := abs_lt.mp h1
    rw [Complex.arg_I]
    refine ⟨by linarith [Real.pi_pos, h2.1], by linarith [h2.2]⟩
  have hlog : Complex.log (Complex.I * w) = Complex.log Complex.I + Complex.log w :=
    (Complex.log_mul_eq_add_log_iff hI0 hw0).mpr harg
  have hzne : Complex.I * w ≠ 0 := mul_ne_zero hI0 hw0
  rw [hz, Complex.cpow_def_of_ne_zero hzne, hlog, sqrtInvDown, Complex.cpow_def_of_ne_zero hw0, Complex.log_I,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_sqrtInvDown (σ : ℝ) (s : ℂ) :
    ‖sqrtInvDown σ s‖ = ‖(σ : ℂ) - Complex.I * s‖ ^ (-(1 : ℝ) / 2) := by
  unfold sqrtInvDown
  rw [norm_mul, Complex.norm_exp]
  have h1 : (-(Complex.I * ((π / 4 : ℝ) : ℂ))).re = 0 := by simp
  have h2 : (-(1 / 2 : ℂ)) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Real.exp_zero, one_mul, h2, Complex.norm_cpow_real]

lemma differentiableAt_sqrtInvDown {σ : ℝ} {s : ℂ} (hs : (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (sqrtInvDown σ) s := by
  unfold sqrtInvDown
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (σ : ℂ) - Complex.I * w) s := by fun_prop
  exact (h1.cpow (differentiableAt_const _) hs).const_mul _

/-- The `s`-chart amplitude. -/
def ampG (δ k : ℝ) (F ψt : ℂ → ℂ) (a σ : ℝ) (s : ℂ) : ℂ :=
  ampB δ k F ψt s (a : ℂ) * sqrtInvDown σ s * Complex.exp (Complex.I * ψt (a : ℂ) * s)

/-- The uniform sup bound `W_a` on the vertical sides. -/
def ampGBound (C M Ψ r' s₁ : ℝ) : ℝ :=
  C * Real.exp (M + Ψ * r') * Real.exp (Ψ * r') * (s₁ / 2) ^ (-(1 : ℝ) / 2) * (1 + 4 / s₁ + 16 / s₁ ^ 2)

/-- The holomorphy domain: the disc `‖s‖ < r'` minus the downward cut. -/
def ampGDom (r' σ : ℝ) : Set ℂ :=
  ball (0 : ℂ) r' ∩ {s : ℂ | (σ : ℂ) - Complex.I * s ∈ Complex.slitPlane}

lemma isOpen_ampGDom (r' σ : ℝ) : IsOpen (ampGDom r' σ) :=
  isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (by fun_prop))

private lemma differentiableAt_ampB_s {δ k : ℝ} {F ψt : ℂ → ℂ} {s a : ℂ}
    (h : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (s, a)) :
    DifferentiableAt ℂ (fun t : ℂ => ampB δ k F ψt t a) s := by
  have := ContDiffAt.comp (g := fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (f := fun t : ℂ => (t, a)) s h
    (contDiff_id.prodMk contDiff_const).contDiffAt
  exact this.differentiableAt (by norm_num)

/-- **C11 tail, Lemma-BC hypotheses `hg`, `hlink`, `hW` for the concrete amplitude.**  Class: proved.  Uniformly for
`δ ∈ (0, δ₀)` with `η_δ < m r`, `k > 0`, a comb remainder `F` (holomorphic, `|F| ≤ M` on `ball (i/2) (1/32)`), a phase
function `ψt` holomorphic with `|ψt| ≤ Ψ` on `ball 0 r'` and real value `ψ` at the real parameter `a` (`|a| < r'`), and
`0 < s₁`, `0 ≤ d ≤ s₁/2`, `2 s₁ < r'`, the function `g = ampG` is holomorphic on the open set `U` (disc minus downward cut)
containing the rectangle `[-s₁,s₁] × [0,d]`, equals `conj A(V(s;a) + i/2) · ∂_s V(s;a)` for real `|s| < r'`, and satisfies
`‖g‖, ‖g'‖, ‖g''‖ ≤ ampGBound C M Ψ r' s₁` on the vertical sides `±s₁ + i[0,d]`. -/
theorem upperIbp_ampG_data : ∃ r m δ₀ C : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < C ∧
    ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ (δ k M Ψ : ℝ) (F ψt : ℂ → ℂ) (a ψ s₁ d : ℝ),
      0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r') → (∀ a' ∈ ball (0 : ℂ) r', ‖ψt a'‖ ≤ Ψ) →
      |a| < r' → ψt (a : ℂ) = (ψ : ℂ) → 0 < s₁ → 0 ≤ d → d ≤ s₁ / 2 → 2 * s₁ < r' →
      ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ (ampG δ k F ψt a (sigmaDelta δ a)) U ∧
        uIcc (-s₁) s₁ ×ℂ uIcc (0 : ℝ) d ⊆ U ∧
        (∀ s : ℝ, |s| < r' → ampG δ k F ψt a (sigmaDelta δ a) (s : ℂ) =
          starRingEnd ℂ (upperAmp δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
            deriv (fun t => virV t (a : ℂ)) (s : ℂ)) ∧
        (∀ t ∈ Icc (0 : ℝ) d,
          ‖ampG δ k F ψt a (sigmaDelta δ a) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ampGBound C M Ψ r' s₁ ∧
          ‖deriv (ampG δ k F ψt a (sigmaDelta δ a)) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ampGBound C M Ψ r' s₁ ∧
          ‖deriv (deriv (ampG δ k F ψt a (sigmaDelta δ a))) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ampGBound C M Ψ r' s₁) ∧
        (∀ t ∈ Icc (0 : ℝ) d,
          ‖ampG δ k F ψt a (sigmaDelta δ a) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ampGBound C M Ψ r' s₁ ∧
          ‖deriv (ampG δ k F ψt a (sigmaDelta δ a)) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ampGBound C M Ψ r' s₁ ∧
          ‖deriv (deriv (ampG δ k F ψt a (sigmaDelta δ a))) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ampGBound C M Ψ r' s₁) := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, hC₁, hsm⟩ := ampB_smooth_le
  obtain ⟨r₂, m₂, δ₂, hr₂, hm₂, hδ₂, hedge⟩ := ampB_edge
  obtain ⟨r₅, m₅, M₅, hr₅, hm₅, hM₅, hpre⟩ := sigmaDelta_virV_preimage
  set r := min r₁ (min r₂ r₅) with hrdef
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₅)
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hrr₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr₅ : r ≤ r₅ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, min m₂ m₅, min (min δ₁ δ₂) (1 / 20), C₁, hr, lt_min hm₂ hm₅,
    lt_min (lt_min hδ₁ hδ₂) (by norm_num), hC₁, ?_⟩
  intro r' hr' hr'r δ k M Ψ F ψt a ψ s₁ d hδ hδδ hη hk hFd hFb hψd hψb ha hψ hs₁ hd0 hd hs₁r
  have hδ₁' : δ < δ₁ := hδδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂' : δ < δ₂ := hδδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ20 : δ < 1 / 20 := hδδ.trans_le (min_le_right _ _)
  have hη₂ : etaDelta δ < m₂ * r₂ := hη.trans_le
    (mul_le_mul (min_le_left _ _) hrr₂ hr.le hm₂.le)
  have hη₅ : etaDelta δ < m₅ * r₅ := hη.trans_le
    (mul_le_mul (min_le_right _ _) hrr₅ hr.le hm₅.le)
  have hδ4 : δ < 1 / 4 := by linarith
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
  have ha₅ : |a| < r₅ := ha.trans_le (hr'r.trans hrr₅)
  obtain ⟨hσpos, -, -, -, -⟩ := hpre a δ ha₅ hη0 hη₅
  set σ : ℝ := sigmaDelta δ a with hσ
  have hr'₁ : r' ≤ r₁ := hr'r.trans hrr₁
  have haC : ‖(a : ℂ)‖ < r' := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have haball : (a : ℂ) ∈ ball (0 : ℂ) r' := mem_ball_zero_iff.mpr haC
  have hψn : ‖ψt (a : ℂ)‖ ≤ Ψ := hψb _ haball
  have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans hψn
  -- smoothness and bound of ampB
  have hsmw : ∀ w : ℂ, ‖w‖ < r' → ‖ampB δ k F ψt w (a : ℂ)‖ ≤ C₁ * Real.exp (M + Ψ * r') ∧
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (w, (a : ℂ)) :=
    fun w hw => hsm r' hr' hr'₁ δ k M Ψ F ψt hδ hδ₁' hk hFd hFb hψd hψb w (a : ℂ) hw haC
  refine ⟨ampGDom r' σ, isOpen_ampGDom r' σ, ?_, ?_, ?_, ?_⟩
  · -- holomorphy
    intro s hs
    have hsr : ‖s‖ < r' := mem_ball_zero_iff.mp hs.1
    have h1 := differentiableAt_ampB_s (hsmw s hsr).2
    have h2 := differentiableAt_sqrtInvDown (σ := σ) hs.2
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * ψt (a : ℂ) * w)) s := by fun_prop
    exact (((h1.mul h2).mul h3).differentiableWithinAt)
  · -- rectangle
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    obtain ⟨hzre, hzim⟩ := hz
    rw [Set.uIcc_of_le (by linarith)] at hzre
    rw [Set.uIcc_of_le hd0] at hzim
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 : |z.re| ≤ s₁ := abs_le.mpr ⟨hzre.1, hzre.2⟩
      have h3 : |z.im| ≤ d := by rw [abs_of_nonneg hzim.1]; exact hzim.2
      linarith
    · show ((σ : ℂ) - Complex.I * z) ∈ Complex.slitPlane
      left
      have : ((σ : ℂ) - Complex.I * z).re = σ + z.im := by simp
      rw [this]; linarith [hzim.1]
  · -- link with the edge amplitude
    intro s hs
    have hs₂ : |s| < r₂ := lt_of_lt_of_le hs (hr'r.trans hrr₂)
    have he := hedge a δ k ψ F ψt (ha.trans_le (hr'r.trans hrr₂)) hδ hδ₂' hη₂ hk hψ s hs₂
    rw [← hσ] at he
    unfold ampG
    rw [sqrtInvDown_real hσpos s, hψ, he, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    simp
  · -- vertical sides
    set W0 : ℝ := C₁ * Real.exp (M + Ψ * r') * Real.exp (Ψ * r') * (s₁ / 2) ^ (-(1 : ℝ) / 2) with hW0def
    have hW0 : 0 ≤ W0 := by positivity
    have hbound : ∀ w : ℂ, w ∈ ampGDom r' σ → s₁ / 2 ≤ |w.re| → ‖ampG δ k F ψt a σ w‖ ≤ W0 := by
      intro w hw hre
      have hwr : ‖w‖ < r' := mem_ball_zero_iff.mp hw.1
      unfold ampG
      rw [norm_mul, norm_mul]
      have h1 := (hsmw w hwr).1
      have h2 : ‖sqrtInvDown σ w‖ ≤ (s₁ / 2) ^ (-(1 : ℝ) / 2) := by
        rw [norm_sqrtInvDown]
        have hge : s₁ / 2 ≤ ‖(σ : ℂ) - Complex.I * w‖ := by
          refine hre.trans ?_
          have := Complex.abs_im_le_norm ((σ : ℂ) - Complex.I * w)
          have him : ((σ : ℂ) - Complex.I * w).im = -w.re := by simp
          rw [him, abs_neg] at this
          exact this
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
      have h3 : ‖Complex.exp (Complex.I * ψt (a : ℂ) * w)‖ ≤ Real.exp (Ψ * r') := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre' : (Complex.I * ψt (a : ℂ) * w).re ≤ ‖ψt (a : ℂ)‖ * ‖w‖ := by
          calc (Complex.I * ψt (a : ℂ) * w).re ≤ ‖Complex.I * ψt (a : ℂ) * w‖ := Complex.re_le_norm _
            _ = ‖ψt (a : ℂ)‖ * ‖w‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        exact hre'.trans (mul_le_mul hψn hwr.le (norm_nonneg _) hΨ)
      calc ‖ampB δ k F ψt w (a : ℂ)‖ * ‖sqrtInvDown σ w‖ * ‖Complex.exp (Complex.I * ψt (a : ℂ) * w)‖
          ≤ (C₁ * Real.exp (M + Ψ * r')) * ((s₁ / 2) ^ (-(1 : ℝ) / 2)) * Real.exp (Ψ * r') := by gcongr
        _ = W0 := by rw [hW0def]; ring
    have hdiffG : DifferentiableOn ℂ (ampG δ k F ψt a σ) (ampGDom r' σ) := by
      intro s hs
      have hsr : ‖s‖ < r' := mem_ball_zero_iff.mp hs.1
      have h1 := differentiableAt_ampB_s (hsmw s hsr).2
      have h2 := differentiableAt_sqrtInvDown (σ := σ) hs.2
      have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * ψt (a : ℂ) * w)) s := by fun_prop
      exact (((h1.mul h2).mul h3).differentiableWithinAt)
    have side : ∀ z : ℂ, |z.re| = s₁ → 0 ≤ z.im → z.im ≤ d →
        ‖ampG δ k F ψt a σ z‖ ≤ ampGBound C₁ M Ψ r' s₁ ∧
        ‖deriv (ampG δ k F ψt a σ) z‖ ≤ ampGBound C₁ M Ψ r' s₁ ∧
        ‖deriv (deriv (ampG δ k F ψt a σ)) z‖ ≤ ampGBound C₁ M Ψ r' s₁ := by
      intro z hzre hzim0 hzim1
      have hre : ∀ w ∈ closedBall z (2 * (s₁ / 4)), s₁ / 2 ≤ |w.re| := by
        intro w hw
        rw [mem_closedBall, dist_eq_norm] at hw
        have h1 : |w.re - z.re| ≤ s₁ / 2 := by
          have := Complex.abs_re_le_norm (w - z)
          rw [Complex.sub_re] at this
          linarith
        have h2 := abs_sub_abs_le_abs_sub z.re w.re
        rw [abs_sub_comm z.re w.re] at h2
        linarith
      have hsub : closedBall z (2 * (s₁ / 4)) ⊆ ampGDom r' σ := by
        intro w hw
        have hwre := hre w hw
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff]
          rw [mem_closedBall, dist_eq_norm] at hw
          have h1 := Complex.norm_le_abs_re_add_abs_im z
          have h3 : |z.im| ≤ d := by rw [abs_of_nonneg hzim0]; exact hzim1
          have h4 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
            have := norm_add_le z (w - z)
            rwa [add_sub_cancel] at this
          linarith
        · show ((σ : ℂ) - Complex.I * w) ∈ Complex.slitPlane
          right
          have him : ((σ : ℂ) - Complex.I * w).im = -w.re := by simp
          rw [him]
          intro h0
          have : w.re = 0 := by linarith
          rw [this, abs_zero] at hwre
          linarith
      have hr4 : 0 < s₁ / 4 := by positivity
      obtain ⟨h1, h2⟩ := norm_deriv_deriv_le_of_closedBall (isOpen_ampGDom r' σ) hdiffG (z := z) hr4 hsub
        (fun w hw => hbound w (hsub hw) (hre w hw))
      have hz0 := hbound z (hsub (mem_closedBall_self (by positivity)))
        (by rw [hzre]; linarith)
      have hP : 0 ≤ 16 / s₁ ^ 2 := by positivity
      have hP1 : 0 ≤ 4 / s₁ := by positivity
      have e1 : W0 / (s₁ / 4) = W0 * (4 / s₁) := by field_simp
      have e2 : W0 / (s₁ / 4) / (s₁ / 4) = W0 * (16 / s₁ ^ 2) := by field_simp; ring
      have hWa : ampGBound C₁ M Ψ r' s₁ = W0 * (1 + 4 / s₁ + 16 / s₁ ^ 2) := rfl
      rw [hWa]
      refine ⟨hz0.trans ?_, ?_, ?_⟩
      · nlinarith only [hW0, hP, hP1]
      · rw [e1] at h1; refine h1.trans ?_; nlinarith only [hW0, hP, hP1]
      · rw [e2] at h2; refine h2.trans ?_; nlinarith only [hW0, hP, hP1]
    refine ⟨fun t ht => side _ ?_ ?_ ?_, fun t ht => side _ ?_ ?_ ?_⟩
    · simp [abs_of_pos hs₁]
    · simpa using ht.1
    · simpa using ht.2
    · simp [abs_of_pos hs₁]
    · simpa using ht.1
    · simpa using ht.2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_ampG_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_ampG_data

end

end FormalResearch.ModularBootstrap.FiveTerm
