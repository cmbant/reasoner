module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauChain
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCSigmaTwoSided

/-!
# `x ↦ s σ_δ(a(x))` near the tip: two-sided bound and `C²` bounds (`ETauReg`, deterministic part)

For `s ∈ ℝ`, `0 < δ < δ₀` and `|x - ξ_*| < r₁`: `δ/C ≤ σ_δ(a(x)) ≤ Cδ`, `x ↦ s σ_δ(a(x))` is `C²` at `x`, and its first two derivatives
are bounded by `C |s| δ`.  Proof: `σ_δ(a) = Re σ̃(a, δ/(2-δ))` (`sigmaDelta_eq_sigmaHol`), `‖σ̃(a, β)‖ ≤ Cβ` on a complex disc
(`sigmaHol_complex_bound`), Cauchy estimates and the chain rule (`real_chain_bounds`) with `a(x)` `C²` (`aOfX_c2`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **`τ_reg` window, deterministic part.**  Class: proved. -/
theorem tau_window : ∃ r₁ δ₀ C : ℝ, 0 < r₁ ∧ 0 < δ₀ ∧ 1 ≤ C ∧ ∀ s δ x : ℝ, 0 < δ → δ < δ₀ → |x - xiStar| < r₁ →
    (δ / C ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ C * δ) ∧
    ContDiffAt ℝ 2 (fun y => s * sigmaDelta δ (aOfX y)) x ∧
    |deriv (fun y => s * sigmaDelta δ (aOfX y)) x| ≤ C * |s| * δ ∧
    |deriv (deriv (fun y => s * sigmaDelta δ (aOfX y))) x| ≤ C * |s| * δ := by
  obtain ⟨r, m, δ₁, hr, hm, hδ₁, hσ⟩ := sigmaDelta_eq_sigmaHol
  obtain ⟨ρ, Cs, hρ, hCs, hdiff, hbd⟩ := sigmaHol_complex_bound
  obtain ⟨rc, κ, B, hrc, hκ, hB, hc2⟩ := aOfX_c2
  obtain ⟨r₀, δ₀', C₀, hr₀, hδ₀', hC₀, htwo⟩ := sigmaDelta_two_sided
  set q : ℝ := min (min r (ρ / 4)) r₀ with hq
  have hqpos : 0 < q := lt_min (lt_min hr (by positivity)) hr₀
  have hqr : q ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hqρ : q ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hqr₀ : q ≤ r₀ := min_le_right _ _
  set r₁ : ℝ := min rc (κ * q) with hr₁
  have hr₁pos : 0 < r₁ := lt_min hrc (mul_pos hκ hqpos)
  set δ₀ : ℝ := min (min (min δ₁ δ₀') (min (1 / 4) ρ)) (m * r) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (lt_min (lt_min hδ₁ hδ₀') (lt_min (by norm_num) hρ)) (mul_pos hm hr)
  set K : ℝ := 2 * Cs / ρ * (1 / κ) with hK
  set K2 : ℝ := 8 * Cs / ρ ^ 2 * (1 / κ) ^ 2 + 2 * Cs / ρ * B with hK2
  have hK0 : 0 ≤ K := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨r₁, δ₀, max C₀ (max K K2) + 1, hr₁pos, hδ₀pos, by
    have : 0 ≤ max C₀ (max K K2) := le_max_of_le_left hC₀.le
    linarith, ?_⟩
  intro s δ x hδ hδδ hx
  have hCm : max C₀ (max K K2) ≤ max C₀ (max K K2) + 1 := by linarith
  have hδ1 : δ < δ₁ := hδδ.trans_le (by
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ2 : δ < δ₀' := hδδ.trans_le (by
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ4 : δ < 1 / 4 := hδδ.trans_le (by
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδρ : δ < ρ := hδδ.trans_le (by
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδm : δ < m * r := hδδ.trans_le (min_le_right _ _)
  have hηδ : etaDelta δ ≤ δ := etaDelta_le hδ hδ4
  have hη : etaDelta δ < m * r := lt_of_le_of_lt hηδ hδm
  set β : ℝ := δ / (2 - δ) with hβ
  have h2 : 0 < 2 - δ := by linarith
  have hβ0 : 0 < β := by positivity
  have hβδ : β ≤ δ := by rw [hβ, div_le_iff₀ h2]; nlinarith only [hδ, hδ4]
  have hβρ : ‖(β : ℂ)‖ < ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hβ0.le]; linarith
  -- the holomorphic function
  set g : ℂ → ℂ := fun a => sigmaHol (a, (β : ℂ)) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 ρ) := hdiff _ hβρ
  have hgb : ∀ z ∈ ball (0 : ℂ) ρ, ‖g z‖ ≤ Cs * β := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have := hbd z (β : ℂ) hz hβρ
    rwa [Complex.norm_real, Real.norm_of_nonneg hβ0.le] at this
  -- local data of the chart, at every `y` near the tip
  have hy : ∀ y : ℝ, |y - xiStar| < r₁ → ContDiffAt ℝ 2 aOfX y ∧ |aOfX y| < q ∧
      |deriv aOfX y| ≤ 1 / κ ∧ |deriv (deriv aOfX) y| ≤ B := by
    intro y hy
    have hyrc : |y - xiStar| < rc := hy.trans_le (min_le_left _ _)
    obtain ⟨h1, h2', h3, h4⟩ := hc2 y hyrc
    refine ⟨h1, ?_, h3, h4⟩
    have hyq : |y - xiStar| < κ * q := hy.trans_le (min_le_right _ _)
    by_contra hcon
    push Not at hcon
    nlinarith only [h2', hyq, hcon, hκ]
  -- equality with the holomorphic model
  have hmodel : ∀ y : ℝ, |y - xiStar| < r₁ → sigmaDelta δ (aOfX y) = (g (aOfX y : ℂ)).re := by
    intro y hyy
    obtain ⟨-, hyq, -, -⟩ := hy y hyy
    have := hσ (aOfX y) δ (hyq.trans_le hqr) hδ hδ1 hη
    rw [hg]
    simp only
    rw [← this, Complex.ofReal_re]
  have hmem : ball xiStar r₁ ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using hx)
  have hEq : (fun y => s * sigmaDelta δ (aOfX y)) =ᶠ[𝓝 x] fun y => s * (g (aOfX y : ℂ)).re := by
    filter_upwards [hmem] with y hyy
    have : |y - xiStar| < r₁ := by simpa [Real.dist_eq] using hyy
    rw [hmodel y this]
  obtain ⟨hcdx, hqx, hdx, hddx⟩ := hy x hx
  obtain ⟨hcd, hd1, hd2⟩ := real_chain_bounds hρ hgd hgb hcdx (by linarith : |aOfX x| < ρ / 4)
  have hcdF : ContDiffAt ℝ 2 (fun y => s * (g (aOfX y : ℂ)).re) x := contDiffAt_const.mul hcd
  have hderF : deriv (fun y => s * (g (aOfX y : ℂ)).re) x = s * deriv (fun y => (g (aOfX y : ℂ)).re) x :=
    deriv_const_mul _ (hcd.differentiableAt (by simp))
  have hF1 : deriv (fun y => s * (g (aOfX y : ℂ)).re) =ᶠ[𝓝 x]
      fun y => s * deriv (fun y => (g (aOfX y : ℂ)).re) y := by
    have hcdn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun y => (g (aOfX y : ℂ)).re) y := by
      have hq' : ∀ᶠ y in 𝓝 x, |y - xiStar| < r₁ := by
        filter_upwards [hmem] with y hyy; simpa [Real.dist_eq] using hyy
      filter_upwards [hq'] with y hyy
      obtain ⟨hcdy, hqy, -, -⟩ := hy y hyy
      exact (real_chain_bounds hρ hgd hgb hcdy (by linarith : |aOfX y| < ρ / 4)).1
    filter_upwards [hcdn] with y hy'
    exact deriv_const_mul _ (hy'.differentiableAt (by simp))
  have hderFF : deriv (deriv (fun y => s * (g (aOfX y : ℂ)).re)) x =
      s * deriv (deriv (fun y => (g (aOfX y : ℂ)).re)) x := by
    rw [hF1.deriv_eq]
    exact deriv_const_mul _ (differentiableAt_deriv_of_contDiffAt_two hcd)
  set Cf : ℝ := max C₀ (max K K2) + 1 with hCf
  have hC₀f : C₀ ≤ Cf := by linarith [le_max_left C₀ (max K K2)]
  have hKf : K ≤ Cf := by linarith [le_max_left K K2, le_max_right C₀ (max K K2)]
  have hK2f : K2 ≤ Cf := by linarith [le_max_right K K2, le_max_right C₀ (max K K2)]
  have hβM : Cs * β ≤ Cs * δ := mul_le_mul_of_nonneg_left hβδ hCs.le
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hd1' : |deriv (fun y => (g (aOfX y : ℂ)).re) x| ≤ K * δ := by
    refine hd1.trans ?_
    calc 2 * (Cs * β) / ρ * |deriv aOfX x| ≤ 2 * (Cs * δ) / ρ * (1 / κ) := by
          apply mul_le_mul _ hdx (abs_nonneg _) (by positivity)
          apply div_le_div_of_nonneg_right _ hρ.le
          linarith
      _ = K * δ := by rw [hK]; ring
  have hd2' : |deriv (deriv (fun y => (g (aOfX y : ℂ)).re)) x| ≤ K2 * δ := by
    refine hd2.trans ?_
    have e1 : 8 * (Cs * β) / ρ ^ 2 * |deriv aOfX x| ^ 2 ≤ 8 * (Cs * δ) / ρ ^ 2 * (1 / κ) ^ 2 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (abs_nonneg _) hdx 2) (by positivity) (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have e2 : 2 * (Cs * β) / ρ * |deriv (deriv aOfX) x| ≤ 2 * (Cs * δ) / ρ * B := by
      apply mul_le_mul _ hddx (abs_nonneg _) (by positivity)
      apply div_le_div_of_nonneg_right _ hρ.le
      linarith
    calc _ ≤ 8 * (Cs * δ) / ρ ^ 2 * (1 / κ) ^ 2 + 2 * (Cs * δ) / ρ * B := add_le_add e1 e2
      _ = K2 * δ := by rw [hK2]; ring
  refine ⟨?_, hcdF.congr_of_eventuallyEq hEq, ?_, ?_⟩
  · have := htwo (aOfX x) δ (hqx.trans_le hqr₀) hδ hδ2
    refine ⟨?_, this.2.trans (mul_le_mul_of_nonneg_right hC₀f hδ.le)⟩
    refine le_trans ?_ this.1
    exact div_le_div_of_nonneg_left hδ.le hC₀ hC₀f
  · rw [hEq.deriv_eq, hderF, abs_mul]
    calc |s| * |deriv (fun y => (g (aOfX y : ℂ)).re) x| ≤ |s| * (K * δ) :=
          mul_le_mul_of_nonneg_left hd1' hs0
      _ ≤ |s| * (Cf * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKf hδ.le) hs0
      _ = Cf * |s| * δ := by ring
  · rw [hEq.deriv.deriv_eq, hderFF, abs_mul]
    calc |s| * |deriv (deriv (fun y => (g (aOfX y : ℂ)).re)) x| ≤ |s| * (K2 * δ) :=
          mul_le_mul_of_nonneg_left hd2' hs0
      _ ≤ |s| * (Cf * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2f hδ.le) hs0
      _ = Cf * |s| * δ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.tau_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_window

end FormalResearch.ModularBootstrap.FiveTerm
