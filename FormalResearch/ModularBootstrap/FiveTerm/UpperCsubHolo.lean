module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpLimitB0
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEvenPartParam
public import FormalResearch.SignUncertainty.CtChartIntegral

/-!
# The secant function `G(a) = [-a, 0] Ev B_0(·, a)` is holomorphic: `ECsubReg` unconditionally

For `ρ < r` (`ampB0` jointly `C¹` on `‖s‖, ‖a‖ < r`, `ampB0_smooth`) and `‖a‖ < ρ²`, the Cauchy form of the even part
`Ev H (q) = ∫_0^1 H(w_t) w_t²/(w_t² - q) dt` (`cauchyEven_eq`, `w_t = ρ e^{2πit}`) gives, with nodes `-a` and `0`,
`G(a) := ∫_0^1 ampB_0(w_t, a)/(w_t² + a) dt` — **no division by `a`**.  It is holomorphic (`contDiffAt_segInt_nat` with `n = 1`, complex `C¹`),
equals `(B_{0,ev}(0;a) - B_{0,ev}(-a;a))/a` for real `a ≠ 0` and `∂_q B_{0,ev}(0;0)` at `a = 0` (slope limit).  Then `ecsubReg_of_holo`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenPartParam FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.CtChart

/-- **Generic `ECsubRegFn f`** (`cts:regI-vdC`, `ctu:Csub`): if `ampB` is jointly complex `C¹`
on a polydisc near `(0, 0)`, `B` agrees with `evenPart (ampB · a)` for real `a`, and `f` is the
secant divided-difference formula of `B`, then `f` is `C²` on `[ξ_* - r₀, ξ_* + r₀]` with bounded
derivatives. Class: proved. -/
theorem ecsubRegFn_of_smooth {ampB : ℂ → ℂ → ℂ} {B : ℂ → ℂ → ℂ} {f : ℝ → ℝ}
    (hsmooth : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
      ‖ampB s a‖ ≤ C ∧ ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB p.1 p.2) (s, a))
    (hBeq : ∃ rE : ℝ, 0 < rE ∧ ∀ a : ℝ, |a| < rE → ∀ q : ℂ, ‖q‖ < rE ^ 2 →
      B q (a : ℂ) = EvenOddSplit.evenPart (fun s => ampB s (a : ℂ)) q)
    (hf : ∀ x : ℝ, f x =
      if aOfX x = 0 then -2 * Real.sqrt (2 * π / (3 * x)) * (deriv (fun q : ℂ => B q 0) 0).re
      else -2 * Real.sqrt (2 * π / (3 * x)) *
        ((B 0 (aOfX x : ℂ) - B (-(aOfX x : ℂ)) (aOfX x : ℂ)) / (aOfX x : ℂ)).re) :
    ECsubRegFn f := by
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := hsmooth
  obtain ⟨rE, hrE, hE⟩ := hBeq
  set r : ℝ := min (min r₃ rE) 1 with hr
  have hrpos : 0 < r := lt_min (lt_min hr₃ hrE) one_pos
  have hr3 : r ≤ r₃ := (min_le_left _ _).trans (min_le_left _ _)
  have hrE' : r ≤ rE := (min_le_left _ _).trans (min_le_right _ _)
  have hr1 : r ≤ 1 := min_le_right _ _
  set ρ : ℝ := r / 2 with hρ
  have hρpos : 0 < ρ := half_pos hrpos
  have hρr : ρ < r := half_lt_self hrpos
  have hρ2 : ρ ^ 2 = r ^ 2 / 4 := by rw [hρ]; ring
  have hnc : ∀ t : ℝ, ‖cpt ρ (t : ℂ)‖ = ρ := fun t => norm_cpt ρ hρpos.le t
  -- the function `G`
  set G : ℂ → ℂ := fun a => ∫ t in (0 : ℝ)..1, ampB (cpt ρ (t : ℂ)) a / ((cpt ρ (t : ℂ)) ^ 2 + a) with hG
  have hne : ∀ (t : ℝ) (a : ℂ), ‖a‖ < ρ ^ 2 → (cpt ρ (t : ℂ)) ^ 2 + a ≠ 0 := by
    intro t a ha h
    have h1 : ‖(cpt ρ (t : ℂ)) ^ 2‖ = ρ ^ 2 := by rw [norm_pow, hnc]
    have h2 : (cpt ρ (t : ℂ)) ^ 2 = -a := by linear_combination h
    rw [h2, norm_neg] at h1
    linarith
  have hGcd : ∀ a : ℂ, ‖a‖ < ρ ^ 2 → ContDiffAt ℂ 1 G a := by
    intro a ha
    have := contDiffAt_segInt_nat (E := ℂ) (u0 := a)
      (F := fun a τ => ampB (cpt ρ τ) a / ((cpt ρ τ) ^ 2 + a)) 1 (fun t _ => by
        have hcpt : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => cpt ρ p.2) (a, (t : ℂ)) :=
          ((contDiff_cpt ρ).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ contDiff_snd.contDiffAt
        have hm : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2, p.1)) (a, (t : ℂ)) :=
          hcpt.prodMk contDiff_fst.contDiffAt
        have hA : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB p.1 p.2) (cpt ρ (t : ℂ), a) :=
          (h₃ _ a (by rw [hnc t]; exact hρr.trans_le hr3)
            (ha.trans_le (by rw [hρ2]; nlinarith only [hr1, hrpos, hr3] : ρ ^ 2 ≤ r₃))).2
        have h1 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB (cpt ρ p.2) p.1) (a, (t : ℂ)) :=
          ContDiffAt.comp (g := fun p : ℂ × ℂ => ampB p.1 p.2) (f := fun p : ℂ × ℂ => (cpt ρ p.2, p.1)) (a, (t : ℂ)) hA hm
        have h2 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2) ^ 2 + p.1) (a, (t : ℂ)) :=
          (hcpt.pow 2).add contDiff_fst.contDiffAt
        exact h1.div h2 (hne t a ha))
    simpa using this
  have hGd : DifferentiableOn ℂ G (ball 0 (ρ ^ 2)) := fun a ha =>
    ((hGcd a (mem_ball_zero_iff.mp ha)).differentiableAt (by simp)).differentiableWithinAt
  have hρ2r : ρ ^ 2 ≤ r := by rw [hρ2]; nlinarith only [hr1, hrpos]
  -- holomorphy / continuity of the integrand in `s`
  have hHd : ∀ a : ℂ, ‖a‖ < r → DifferentiableOn ℂ (fun s => ampB s a) (ball 0 r) := by
    intro a ha s hs
    have hh := (h₃ s a ((mem_ball_zero_iff.mp hs).trans_le hr3) (ha.trans_le hr3)).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB p.1 p.2) (s, a) := hh.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB p.1 p.2) (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have hcptc : Continuous (fun t : ℝ => cpt ρ (t : ℂ)) :=
    ((contDiff_cpt ρ).continuous).comp Complex.continuous_ofReal
  have hHc : ∀ a : ℂ, ‖a‖ < r → Continuous (fun t : ℝ => ampB (cpt ρ (t : ℂ)) a) := by
    intro a ha
    exact ContinuousOn.comp_continuous (hHd a ha).continuousOn hcptc
      (fun t => by rw [mem_ball_zero_iff, hnc]; exact hρr)
  have hne0 : ∀ t : ℝ, (cpt ρ (t : ℂ)) ^ 2 ≠ 0 := fun t => by
    have : ‖(cpt ρ (t : ℂ)) ^ 2‖ = ρ ^ 2 := by rw [norm_pow, hnc]
    intro h; rw [h] at this; simp at this; exact hρpos.ne' (by nlinarith only [this, hρpos])
  -- `B(q; a)` as a Cauchy integral
  have hB0ev : ∀ a : ℝ, |a| < ρ ^ 2 → ∀ q : ℂ, ‖q‖ < ρ ^ 2 →
      B q (a : ℂ) = cauchyEven ρ (fun s => ampB s (a : ℂ)) q := by
    intro a ha q hq
    have haρ : |a| < rE := ha.trans_le (hρ2r.trans hrE')
    have hq' : ‖q‖ < rE ^ 2 := hq.trans_le (by rw [hρ2]; nlinarith only [hrE', hrpos])
    have haC : ‖(a : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.trans_le hρ2r
    rw [hE a haρ q hq', cauchyEven_eq hρpos hρr (hHd a haC) hq]
  refine ecsubRegFn_of_holo (f := f) (B := B) (G := G) (ρ := ρ ^ 2) (by positivity) hGd ?_ hf
  intro a ha
  have haC : ‖(a : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.trans_le hρ2r
  have haC2 : ‖(a : ℂ)‖ < ρ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  have hneq : ∀ (t : ℝ) (q : ℂ), ‖q‖ < ρ ^ 2 → (cpt ρ (t : ℂ)) ^ 2 - q ≠ 0 := fun t q hq => by
    have := hne t (-q) (by rwa [norm_neg])
    rwa [← sub_eq_add_neg] at this
  have hcontq : ∀ (a : ℂ) (q : ℂ), ‖a‖ < r → ‖q‖ < ρ ^ 2 → Continuous (fun t : ℝ => ampB (cpt ρ (t : ℂ)) a *
      ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - q))) := fun a q ha hq =>
    (hHc a ha).mul ((hcptc.pow 2).div ((hcptc.pow 2).sub continuous_const) (fun t => hneq t q hq))
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Complex.ofReal_zero, ite_true]
    -- `G 0 = ∂_q B(0; 0)`
    set H0 : ℂ → ℂ := fun s => ampB s ((0 : ℝ) : ℂ) with hH0
    set Ψ : ℂ → ℂ := fun q => ∫ t in (0 : ℝ)..1, ampB (cpt ρ (t : ℂ)) ((0 : ℝ) : ℂ) / ((cpt ρ (t : ℂ)) ^ 2 - q) with hΨ
    have hΨc : ContinuousAt Ψ 0 := by
      have := contDiffAt_segInt_nat (E := ℂ) (u0 := 0)
        (F := fun q τ => ampB (cpt ρ τ) ((0 : ℝ) : ℂ) / ((cpt ρ τ) ^ 2 - q)) 1 (fun t _ => by
          have hcpt : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => cpt ρ p.2) (0, (t : ℂ)) :=
            ((contDiff_cpt ρ).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ contDiff_snd.contDiffAt
          have hm : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2, ((0 : ℝ) : ℂ))) (0, (t : ℂ)) :=
            hcpt.prodMk contDiffAt_const
          have hA : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB p.1 p.2) (cpt ρ (t : ℂ), ((0 : ℝ) : ℂ)) :=
            (h₃ _ _ (by rw [hnc t]; exact hρr.trans_le hr3) (by simpa using hr₃)).2
          have h1 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB (cpt ρ p.2) ((0 : ℝ) : ℂ)) (0, (t : ℂ)) :=
            ContDiffAt.comp (g := fun p : ℂ × ℂ => ampB p.1 p.2) (f := fun p : ℂ × ℂ => (cpt ρ p.2, ((0 : ℝ) : ℂ))) (0, (t : ℂ)) hA hm
          have h2 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2) ^ 2 - p.1) (0, (t : ℂ)) :=
            (hcpt.pow 2).sub contDiff_fst.contDiffAt
          exact h1.div h2 (hneq t 0 (by rw [norm_zero]; positivity)))
      exact this.continuousAt
    set Φ : ℂ → ℂ := fun q => cauchyEven ρ H0 q with hΦ
    have hr0 : ‖((0 : ℝ) : ℂ)‖ < r := by rw [Complex.norm_real]; simpa using hrpos
    have hslope : ∀ q : ℂ, q ≠ 0 → ‖q‖ < ρ ^ 2 → (q - 0)⁻¹ • (Φ q - Φ 0) = Ψ q := by
      intro q hq0 hq
      have h0 : ‖(0 : ℂ)‖ < ρ ^ 2 := by rw [norm_zero]; positivity
      have key : Φ q - Φ 0 = q * Ψ q := by
        simp only [hΦ, hΨ, cauchyEven]
        rw [← intervalIntegral.integral_sub ((hcontq _ _ hr0 hq).intervalIntegrable _ _)
          ((hcontq _ _ hr0 h0).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        have h1 := hne0 t
        have h1' : cpt ρ (t : ℂ) ≠ 0 := fun h => h1 (by rw [h]; norm_num)
        have h2 := hneq t q hq
        rw [sub_zero]
        field_simp
        ring
      rw [key, smul_eq_mul, sub_zero]
      field_simp
    have hder : HasDerivAt Φ (Ψ 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hΨc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < ρ ^ 2))] with q hq1 hq2
      exact (hslope q hq1 (mem_ball_zero_iff.mp hq2)).symm
    have hev : (fun q : ℂ => B q 0) =ᶠ[𝓝 0] Φ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < ρ ^ 2)] with q hq
      have := hB0ev 0 (by simpa using (by positivity : (0 : ℝ) < ρ ^ 2)) q (mem_ball_zero_iff.mp hq)
      have e : H0 = fun s => ampB s 0 := by simp [hH0]
      rw [hΦ]
      simp only
      rw [e]
      simpa using this
    rw [(hder.congr_of_eventuallyEq hev).deriv]
    simp [hG, hΨ]
  · simp only [ha0, ite_false]
    have hq0 : ‖(0 : ℂ)‖ < ρ ^ 2 := by simp; positivity
    have hqa : ‖-(a : ℂ)‖ < ρ ^ 2 := by rw [norm_neg]; exact haC2
    rw [hB0ev a ha 0 hq0, hB0ev a ha _ hqa, eq_div_iff (Complex.ofReal_ne_zero.mpr ha0)]
    unfold cauchyEven
    rw [← intervalIntegral.integral_sub ((hcontq _ _ haC hq0).intervalIntegrable _ _)
      ((hcontq _ _ haC hqa).intervalIntegrable _ _), hG]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have h1 := hne0 t
    have h1' : cpt ρ (t : ℂ) ≠ 0 := fun h => h1 (by rw [h]; norm_num)
    have h2 := hne t a haC2
    rw [sub_zero, sub_neg_eq_add]
    field_simp
    ring

/-- **`ECsubReg`, proved** (no hypothesis): `C^up_sub` is `C²` on `[ξ_* - r_0, ξ_* + r_0]` with `|C^up_sub|, |C^up_sub'|, |C^up_sub''| ≤ C`.
Class: proved. -/
theorem ecsubReg : ECsubReg :=
  ecsubRegFn_of_smooth ampB0_smooth B0ev_eq_evenPart (fun _ => rfl)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ecsubRegFn_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ecsubRegFn_of_smooth

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ecsubReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ecsubReg

end FormalResearch.ModularBootstrap.FiveTerm
