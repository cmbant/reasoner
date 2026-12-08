module

public import FormalResearch.ModularBootstrap.FoldTip.Hypotheses
public import FormalResearch.ModularBootstrap.FoldTip.TwoEdgeChart
public import FormalResearch.Complex.Hurwitz
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Real and Complex Calculus of a Fold-Tip Chart (`FTChart`)

Derives the analytic, monotonicity, change-of-variables, and asymptotic inversion properties of an
abstract fold-tip chart `ch : FTChart sc` (`FoldTip/Hypotheses.lean`) directly from its `H2`
hypotheses (`u_∞` holomorphic and injective on `ball ξ_* r₀`, real on `ℝ`, with
`u_∞(ξ) = β(ξ_* - ξ) + O((ξ - ξ_*)²)`).

## Main results
* `FTChart.deriv_uInf_slope`: `u_∞(ξ_*) = 0` and `u_∞'(ξ_*) = -β`.
* `FTChart.deriv_uInf_ne_zero`: `u_∞'(ξ) ≠ 0` everywhere on `ball ξ_* r₀` (by Rouché's theorem).
* `FTChart.uInfR_strictAnti`: `ξ ↦ (u_∞(ξ)).re` is strictly decreasing on `(ξ_* - r₀, ξ_* + r₀)`.
* `FTChart.xiInf_analyticOnNhd`, `FTChart.xic_analyticOnNhd`: the inverse charts `ξ_∞` and `ξ_c`
  are holomorphic on the image of `ball ξ_* r₀` (hence on `closedBall 0 (discRadius a₀ c)` under
  `FTH2Frame`), real on the real interval, and strictly decreasing with negative derivative.
* `FTChart.exists_pos_a0`: shrinking `a₀` to `a₀' ∈ (0, a₀]` guarantees `0 < c (ξ_c u).re` on
  `[-A_c'², A_c'²]` and yields the quadratic chart inversion bound on `|u| ≤ A_c'²`.
* `FTChart.integral_PsiT_Icc`, `FTChart.integral_abs_PsiT_Icc`: change of variables preserving
  signed mass and total variation on real chart intervals.
* `FTChart.toFoldChart`: constructs a `FoldChart` (`TwoEdgeChart.lean`) directly from `FTChart`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Asymptotics
open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.ArgPrinciple

variable {sc : FoldTipScale} (ch : FTChart sc)

/-! ### Tip derivative and non-vanishing derivative on `ball ξ_* r₀` -/

/-- `u_∞(ξ_*) = 0` and `HasDerivAt u_∞ (-β) ξ_*`. -/
theorem FTChart.hasDerivAt_uInf_slope :
    ch.uInf (sc.slope : ℂ) = 0 ∧
      HasDerivAt ch.uInf (-(sc.beta : ℂ)) (sc.slope : ℂ) := by
  obtain ⟨C, hC⟩ := ch.tip.bound
  have hu0 : ch.uInf (sc.slope : ℂ) = 0 := by
    have h1 := hC.self_of_nhds
    simp only [sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, norm_zero, mul_zero, norm_le_zero_iff] at h1
    exact h1
  refine ⟨hu0, ?_⟩
  rw [hasDerivAt_iff_isLittleO]
  have ho : (fun ξ : ℂ => (ξ - (sc.slope : ℂ)) ^ 2) =o[𝓝 (sc.slope : ℂ)]
      fun ξ => ξ - (sc.slope : ℂ) := by
    have hid : Tendsto (fun ξ : ℂ => ξ - (sc.slope : ℂ)) (𝓝 (sc.slope : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun ξ : ℂ => ξ - (sc.slope : ℂ)) (𝓝 (sc.slope : ℂ))
          (𝓝 ((sc.slope : ℂ) - (sc.slope : ℂ))) :=
        (continuous_id.sub continuous_const).tendsto (sc.slope : ℂ)
      rwa [sub_self] at h1
    have h1 : (fun ξ : ℂ => (ξ - (sc.slope : ℂ)) * (ξ - (sc.slope : ℂ))) =o[𝓝 (sc.slope : ℂ)]
        fun ξ => (1 : ℂ) * (ξ - (sc.slope : ℂ)) :=
      (isLittleO_const_iff (by norm_num : (1 : ℂ) ≠ 0)).mpr hid |>.mul_isBigO (isBigO_refl _ _)
    simpa [sq, one_mul] using h1
  have htip : (fun ξ : ℂ => ch.uInf ξ - ch.uInf (sc.slope : ℂ) -
      (ξ - (sc.slope : ℂ)) • (-(sc.beta : ℂ))) =
      fun ξ => ch.uInf ξ - (sc.beta : ℂ) * ((sc.slope : ℂ) - ξ) := by
    ext ξ; rw [hu0, smul_eq_mul]; ring
  rw [htip]
  exact ch.tip.trans_isLittleO ho

lemma FTChart.uInf_slope : ch.uInf (sc.slope : ℂ) = 0 := ch.hasDerivAt_uInf_slope.1

lemma FTChart.deriv_uInf_slope : deriv ch.uInf (sc.slope : ℂ) = -(sc.beta : ℂ) :=
  ch.hasDerivAt_uInf_slope.2.deriv

/-- An injective holomorphic function on `ball ξ_* r₀` has non-vanishing derivative everywhere on
`ball ξ_* r₀` (via Rouché's theorem). -/
theorem FTChart.deriv_uInf_ne_zero {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ ball (sc.slope : ℂ) ch.r0) :
    deriv ch.uInf ξ₀ ≠ 0 := by
  intro hd0
  let g : ℂ → ℂ := fun z => ch.uInf z - ch.uInf ξ₀
  have hg_an : AnalyticOnNhd ℂ g (ball (sc.slope : ℂ) ch.r0) :=
    ch.analytic.sub (analyticOnNhd_const)
  have hdg_an : AnalyticOnNhd ℂ (deriv g) (ball (sc.slope : ℂ) ch.r0) := hg_an.deriv
  have hdg_eq : ∀ z ∈ ball (sc.slope : ℂ) ch.r0, deriv g z = deriv ch.uInf z := fun z hz => by
    have hd : HasDerivAt g (deriv ch.uInf z - 0) z :=
      ((ch.analytic z hz).differentiableAt.hasDerivAt).sub (hasDerivAt_const z (ch.uInf ξ₀))
    simpa only [sub_zero] using hd.deriv
  have hg0 : g ξ₀ = 0 := sub_self _
  have hdg0 : deriv g ξ₀ = 0 := by rw [hdg_eq ξ₀ hξ₀]; exact hd0
  have hdg_ne_slope : deriv g (sc.slope : ℂ) ≠ 0 := by
    rw [hdg_eq (sc.slope : ℂ) (mem_ball_self ch.r0_pos), ch.deriv_uInf_slope]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr sc.beta_pos.ne')
  -- `deriv g` is not identically zero on `ball ξ_* r₀`, hence nonzero on some punctured ball around `ξ₀`
  have hdg_nzero : ¬ ∀ᶠ z in 𝓝 ξ₀, deriv g z = 0 := by
    intro hev
    have heq : EqOn (deriv g) 0 (ball (sc.slope : ℂ) ch.r0) :=
      hdg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hξ₀ hev
    exact hdg_ne_slope (heq (mem_ball_self ch.r0_pos))
  have hdg_ev_ne : ∀ᶠ z in 𝓝[≠] ξ₀, deriv g z ≠ 0 := by
    rcases (hdg_an ξ₀ hξ₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact False.elim (hdg_nzero h)
    · exact h
  -- Pick `0 < r < R` with `ball ξ₀ R ⊆ ball ξ_* r₀` and `deriv g ≠ 0` on `0 < dist z ξ₀ < R`
  obtain ⟨R₁, hR₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_ball ξ₀ hξ₀
  rw [Filter.Eventually, mem_nhdsWithin] at hdg_ev_ne
  obtain ⟨V, hV_open, hV_in, hV_sub⟩ := hdg_ev_ne
  obtain ⟨R₂, hR₂, hball₂⟩ := Metric.isOpen_iff.mp hV_open ξ₀ hV_in
  have hdg_punc : ∀ {z : ℂ}, dist z ξ₀ < R₂ → z ≠ ξ₀ → deriv g z ≠ 0 := fun hz hne =>
    hV_sub ⟨hball₂ (mem_ball.mpr hz), hne⟩
  let R : ℝ := min R₁ R₂
  have hR_pos : 0 < R := lt_min hR₁ hR₂
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hrR : r < R := half_lt_self hR_pos
  have hballR : ball ξ₀ R ⊆ ball (sc.slope : ℂ) ch.r0 :=
    (ball_subset_ball (min_le_left _ _)).trans hball₁
  -- `g` vanishes only at `ξ₀` in `ball ξ₀ R`, so `g ≠ 0` on `sphere ξ₀ r`
  have hg_ne_punc : ∀ z ∈ ball ξ₀ R, z ≠ ξ₀ → g z ≠ 0 := fun z hz hne hgz =>
    hne (ch.injOn (hballR hz) hξ₀ (sub_eq_zero.mp hgz))
  have hg_ne_sph : ∀ z ∈ sphere ξ₀ r, g z ≠ 0 := fun z hz =>
    hg_ne_punc z (closedBall_subset_ball hrR (sphere_subset_closedBall hz))
      (fun h => by rw [mem_sphere, h, dist_self] at hz; linarith only [hr_pos, hz])
  -- Minimum of `‖g‖` on `sphere ξ₀ r` is positive
  have hsne : (sphere ξ₀ r).Nonempty := ⟨ξ₀ + r, by simp [abs_of_pos hr_pos]⟩
  have hsph_sub : sphere ξ₀ r ⊆ ball (sc.slope : ℂ) ch.r0 :=
    sphere_subset_closedBall.trans ((closedBall_subset_ball hrR).trans hballR)
  obtain ⟨zmin, hzmin, hmin⟩ := (isCompact_sphere ξ₀ r).exists_isMinOn hsne
    ((hg_an.continuousOn.mono hsph_sub).norm)
  have hm_pos : 0 < ‖g zmin‖ := norm_pos_iff.mpr (hg_ne_sph zmin hzmin)
  -- Order of `g` at `ξ₀` is `≥ 2`
  have hg_ord_ge2 : 2 ≤ analyticOrderNatAt g ξ₀ := by
    have hnot_top : analyticOrderAt g ξ₀ ≠ ⊤ := by
      intro htop
      have h0 : g =ᶠ[𝓝 ξ₀] 0 := analyticOrderAt_eq_top.mp htop
      have heq := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hξ₀ h0
      have h1 := hg_ne_sph zmin hzmin
      exact h1 (heq (hsph_sub hzmin))
    have hge1 : 1 ≤ analyticOrderNatAt g ξ₀ := by
      have hne0 : analyticOrderAt g ξ₀ ≠ 0 :=
        ((hg_an ξ₀ hξ₀).analyticOrderAt_eq_zero.not).mpr (not_not.mpr hg0)
      have hcast : (analyticOrderNatAt g ξ₀ : ℕ∞) = analyticOrderAt g ξ₀ :=
        ENat.natCast_toNat hnot_top
      by_contra hlt
      have h0 : analyticOrderNatAt g ξ₀ = 0 := by omega
      rw [h0] at hcast
      exact hne0 hcast.symm
    by_contra hlt
    have hord1 : analyticOrderNatAt g ξ₀ = 1 := by omega
    have hord_enat : analyticOrderAt g ξ₀ = 1 :=
      (ENat.natCast_toNat hnot_top).symm.trans (by exact_mod_cast hord1)
    obtain ⟨h, hh_an, hh0, hfac⟩ := (hg_an ξ₀ hξ₀).analyticOrderAt_eq_natCast.mp hord_enat
    have hd_eq : HasDerivAt g (h ξ₀) ξ₀ := by
      have hd1 : HasDerivAt (fun z => (z - ξ₀) ^ 1 * h z) (h ξ₀) ξ₀ := by
        simpa using ((hasDerivAt_id ξ₀).sub_const ξ₀).fun_mul hh_an.differentiableAt.hasDerivAt
      exact hd1.congr_of_eventuallyEq (hfac.mono fun z hz => by simpa [smul_eq_mul] using hz)
    exact hh0 (hd_eq.deriv.symm.trans hdg0)
  -- Perturb `g` by `ε = ‖g zmin‖ / 2` and apply Rouché
  let ε : ℂ := ((‖g zmin‖ / 2 : ℝ) : ℂ)
  have hε_pos : 0 < ‖ε‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
  have hε_lt : ∀ z ∈ sphere ξ₀ r, ‖(g z - ε) - g z‖ < ‖g z‖ := fun z hz => by
    have h1 : ‖(g z - ε) - g z‖ = ‖g zmin‖ / 2 := by
      rw [show g z - ε - g z = -ε by ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h2 : ‖g zmin‖ ≤ ‖g z‖ := isMinOn_iff.mp hmin z hz
    linarith only [h1, h2, hm_pos]
  have hgd : DifferentiableOn ℂ g (ball ξ₀ R) :=
    (hg_an.mono hballR).differentiableOn
  have hge_d : DifferentiableOn ℂ (fun z => g z - ε) (ball ξ₀ R) :=
    hgd.sub (differentiableOn_const ε)
  have hrouche : zeroCount (fun z => g z - ε) ξ₀ r = zeroCount g ξ₀ r :=
    rouche hr_pos hrR hge_d hgd hε_lt
  have hcount_g : zeroCount g ξ₀ r = analyticOrderNatAt g ξ₀ :=
    zeroCount_eq_orderNat hgd hr_pos hrR hrR fun z hpos hlt =>
      hg_ne_punc z (mem_ball.mpr hlt) (dist_pos.mp hpos)
  have hcount_ge2 : 2 ≤ zeroCount (fun z => g z - ε) ξ₀ r := by
    rw [hrouche, hcount_g]; exact hg_ord_ge2
  -- Every zero of `g - ε` in `ball ξ₀ r` is simple (since `g ξ₀ - ε = -ε ≠ 0` and `deriv g ≠ 0` on punctured ball)
  have hge_ne_sph : ∀ z ∈ sphere ξ₀ r, g z - ε ≠ 0 := fun z hz h0 => by
    have := hε_lt z hz; rw [h0, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  obtain ⟨hw₀_mem, hw₀_ne⟩ := exists_nonzero_of_sphere hr_pos hrR hge_ne_sph
  set w₀ : ℂ := ξ₀ + r
  have hfin := support_orderNat_finite hge_d hw₀_mem hw₀_ne hrR
  have hsum_eq : zeroCount (fun z => g z - ε) ξ₀ r =
      ∑ z ∈ hfin.toFinset, analyticOrderNatAt (fun z => g z - ε) z := by
    unfold zeroCount
    rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hord_le1 : ∀ z ∈ hfin.toFinset, analyticOrderNatAt (fun w => g w - ε) z ≤ 1 := by
    intro z hz
    rw [hfin.mem_toFinset] at hz
    have hzR : z ∈ ball ξ₀ R := ball_subset_ball hrR.le hz.1
    have hgz_eq : g z - ε = 0 := (orderNat_ne_zero_iff hge_d hw₀_mem hw₀_ne hzR).mp hz.2
    have hzne : z ≠ ξ₀ := by
      intro h; rw [h, hg0, zero_sub, neg_eq_zero] at hgz_eq
      rw [hgz_eq, norm_zero] at hε_pos; exact lt_irrefl 0 hε_pos
    have hdz_ne : deriv (fun w => g w - ε) z ≠ 0 := by
      have hd1 : HasDerivAt (fun w => g w - ε) (deriv g z - 0) z :=
        ((hg_an z (hballR hzR)).differentiableAt.hasDerivAt).sub (hasDerivAt_const z ε)
      rw [sub_zero] at hd1
      rw [hd1.deriv]
      exact hdg_punc (mem_ball.mp (ball_subset_ball (min_le_right _ _) hzR)) hzne
    have han_z : AnalyticAt ℂ (fun w => g w - ε) z :=
      (hg_an z (hballR hzR)).sub analyticAt_const
    have hnot_top : analyticOrderAt (fun w => g w - ε) z ≠ ⊤ := by
      intro htop
      have hev : (fun w => g w - ε) =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
      have h0 : deriv (fun w => g w - ε) z = 0 := by
        rw [hev.deriv_eq]; simp
      exact hdz_ne h0
    by_contra hgt
    have hge2 : 2 ≤ analyticOrderNatAt (fun w => g w - ε) z := by omega
    have hord_enat : analyticOrderAt (fun w => g w - ε) z = (analyticOrderNatAt (fun w => g w - ε) z : ℕ∞) :=
      (ENat.natCast_toNat hnot_top).symm
    obtain ⟨h, hh_an, _, hfac⟩ := han_z.analyticOrderAt_eq_natCast.mp hord_enat
    have hk : ∃ k : ℕ, analyticOrderNatAt (fun w => g w - ε) z = k + 2 :=
      ⟨analyticOrderNatAt (fun w => g w - ε) z - 2, by omega⟩
    obtain ⟨k, hk⟩ := hk
    have hd0' : HasDerivAt (fun w => g w - ε) 0 z := by
      have hd1 : HasDerivAt (fun w => (w - z) ^ (k + 2) * h w) 0 z := by
        have hp : HasDerivAt (fun w : ℂ => (w - z) ^ (k + 2))
            (((k + 2 : ℕ) : ℂ) * (z - z) ^ (k + 1) * 1) z :=
          ((hasDerivAt_id z).sub_const z).pow (k + 2)
        have hmul := hp.fun_mul hh_an.differentiableAt.hasDerivAt
        have h0_eq : (((k + 2 : ℕ) : ℂ) * (z - z) ^ (k + 1) * 1) * h z +
            (z - z) ^ (k + 2) * deriv h z = 0 := by
          simp [sub_self, zero_pow (Nat.succ_ne_zero _)]
        rwa [h0_eq] at hmul
      exact hd1.congr_of_eventuallyEq (hfac.mono fun w hw => by simpa [hk, smul_eq_mul] using hw)
    exact hdz_ne hd0'.deriv
  have hcard_ge2 : 2 ≤ hfin.toFinset.card := by
    have h1 : ∑ z ∈ hfin.toFinset, analyticOrderNatAt (fun w => g w - ε) z ≤
        ∑ _z ∈ hfin.toFinset, (1 : ℕ) := Finset.sum_le_sum hord_le1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < hfin.toFinset.card)
  rw [hfin.mem_toFinset] at hz₁ hz₂
  have hgz₁ : g z₁ - ε = 0 := (orderNat_ne_zero_iff hge_d hw₀_mem hw₀_ne (ball_subset_ball hrR.le hz₁.1)).mp hz₁.2
  have hgz₂ : g z₂ - ε = 0 := (orderNat_ne_zero_iff hge_d hw₀_mem hw₀_ne (ball_subset_ball hrR.le hz₂.1)).mp hz₂.2
  have hu_eq : ch.uInf z₁ = ch.uInf z₂ := by
    have h1 : ch.uInf z₁ - ch.uInf ξ₀ = ε := sub_eq_zero.mp hgz₁
    have h2 : ch.uInf z₂ - ch.uInf ξ₀ = ε := sub_eq_zero.mp hgz₂
    linear_combination h1 - h2
  exact hne (ch.injOn (hballR (ball_subset_ball hrR.le hz₁.1))
    (hballR (ball_subset_ball hrR.le hz₂.1)) hu_eq)

/-! ### Real monotonicity and holomorphic inverse `xiInf` / `xic` -/

/-- Real restriction `u_∞^ℝ(ξ) = Re u_∞(ξ)`. -/
noncomputable def FTChart.uInfR (ξ : ℝ) : ℝ := (ch.uInf (ξ : ℂ)).re

/-- `ξ_∞ = u_∞⁻¹` on `ball ξ_* r₀`. -/
noncomputable def FTChart.xiInf : ℂ → ℂ := Function.invFunOn ch.uInf (ball (sc.slope : ℂ) ch.r0)

lemma FTChart.ofReal_mem_ball {ξ : ℝ} (hξ : |ξ - sc.slope| < ch.r0) :
    (ξ : ℂ) ∈ ball (sc.slope : ℂ) ch.r0 := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hξ

lemma FTChart.uInf_ofReal_eq {ξ : ℝ} (hξ : |ξ - sc.slope| < ch.r0) :
    ch.uInf (ξ : ℂ) = ((ch.uInfR ξ : ℝ) : ℂ) :=
  Complex.ext rfl (ch.real_on_real ξ (ch.ofReal_mem_ball hξ))

lemma FTChart.hasDerivAt_uInfR {ξ : ℝ} (hξ : |ξ - sc.slope| < ch.r0) :
    HasDerivAt ch.uInfR (deriv ch.uInf (ξ : ℂ)).re ξ ∧ (deriv ch.uInf (ξ : ℂ)).im = 0 := by
  have hc : HasDerivAt (fun t : ℝ => ch.uInf (t : ℂ)) (deriv ch.uInf (ξ : ℂ)) ξ := by
    simpa using (ch.analytic (ξ : ℂ) (ch.ofReal_mem_ball hξ)).differentiableAt.hasDerivAt.comp_ofReal
  have hre : HasDerivAt ch.uInfR (deriv ch.uInf (ξ : ℂ)).re ξ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hc
  have him : HasDerivAt (fun t : ℝ => (ch.uInf (t : ℂ)).im) (deriv ch.uInf (ξ : ℂ)).im ξ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hc
  have hev : (fun t : ℝ => (ch.uInf (t : ℂ)).im) =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) := by
    have hmem : Ioo (sc.slope - ch.r0) (sc.slope + ch.r0) ∈ 𝓝 ξ :=
      isOpen_Ioo.mem_nhds (by have := abs_lt.mp hξ; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩)
    filter_upwards [hmem] with t ht
    exact ch.real_on_real t (ch.ofReal_mem_ball (abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩))
  have him0 : (deriv ch.uInf (ξ : ℂ)).im = 0 :=
    (him.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const ξ 0)
  exact ⟨hre, him0⟩

/-- `u_∞^ℝ` has strictly negative derivative and is strictly decreasing on `(ξ_* - r₀, ξ_* + r₀)`. -/
theorem FTChart.deriv_uInfR_neg {ξ : ℝ} (hξ : |ξ - sc.slope| < ch.r0) :
    deriv ch.uInfR ξ < 0 := by
  have hne : ∀ t ∈ Ioo (sc.slope - ch.r0) (sc.slope + ch.r0), deriv ch.uInfR t ≠ 0 := by
    intro t ht
    have habs : |t - sc.slope| < ch.r0 := abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    obtain ⟨hre, him0⟩ := ch.hasDerivAt_uInfR habs
    intro h0
    have hre0 : (deriv ch.uInf (t : ℂ)).re = 0 := hre.deriv.symm.trans h0
    exact ch.deriv_uInf_ne_zero (ch.ofReal_mem_ball habs) (Complex.ext hre0 him0)
  have hcont : ContinuousOn (deriv ch.uInfR) (Ioo (sc.slope - ch.r0) (sc.slope + ch.r0)) := by
    have h1 : ContinuousOn (fun t : ℝ => (deriv ch.uInf (t : ℂ)).re)
        (Ioo (sc.slope - ch.r0) (sc.slope + ch.r0)) :=
      Complex.continuous_re.comp_continuousOn
        (ch.analytic.deriv.continuousOn.comp continuous_ofReal.continuousOn fun t ht =>
          ch.ofReal_mem_ball (abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩))
    refine h1.congr fun t ht => ?_
    exact (ch.hasDerivAt_uInfR (abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)).1.deriv
  have hslope_neg : deriv ch.uInfR sc.slope < 0 := by
    have habs0 : |sc.slope - sc.slope| < ch.r0 := by simpa using ch.r0_pos
    have h1 := (ch.hasDerivAt_uInfR habs0).1.deriv
    rw [h1, ch.deriv_uInf_slope]
    simpa using sc.beta_pos
  have hξ_mem : ξ ∈ Ioo (sc.slope - ch.r0) (sc.slope + ch.r0) := by
    have := abs_lt.mp hξ; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hslope_mem : sc.slope ∈ Ioo (sc.slope - ch.r0) (sc.slope + ch.r0) :=
    ⟨by linarith only [ch.r0_pos], by linarith only [ch.r0_pos]⟩
  by_contra hnot
  push Not at hnot
  have hpos : 0 < deriv ch.uInfR ξ := lt_of_le_of_ne hnot (hne ξ hξ_mem).symm
  have hzero : ∃ t ∈ Ioo (sc.slope - ch.r0) (sc.slope + ch.r0), deriv ch.uInfR t = 0 := by
    rcases le_total sc.slope ξ with hle | hle
    · have hsub : Icc sc.slope ξ ⊆ Ioo (sc.slope - ch.r0) (sc.slope + ch.r0) :=
        fun t ht => ⟨by linarith only [hslope_mem.1, ht.1], by linarith only [hξ_mem.2, ht.2]⟩
      obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hle (hcont.mono hsub) ⟨hslope_neg.le, hpos.le⟩
      exact ⟨t, hsub ht, htz⟩
    · have hsub : Icc ξ sc.slope ⊆ Ioo (sc.slope - ch.r0) (sc.slope + ch.r0) :=
        fun t ht => ⟨by linarith only [hξ_mem.1, ht.1], by linarith only [hslope_mem.2, ht.2]⟩
      obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hle (hcont.mono hsub) ⟨hslope_neg.le, hpos.le⟩
      exact ⟨t, hsub ht, htz⟩
  obtain ⟨t, ht, htz⟩ := hzero
  exact hne t ht htz

theorem FTChart.uInfR_strictAnti :
    StrictAntiOn ch.uInfR (Ioo (sc.slope - ch.r0) (sc.slope + ch.r0)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · exact ContinuousOn.congr (f := fun t : ℝ => (ch.uInf (t : ℂ)).re)
      (Complex.continuous_re.comp_continuousOn
        (ch.analytic.continuousOn.comp continuous_ofReal.continuousOn fun t ht =>
          ch.ofReal_mem_ball (abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)))
      (fun _ _ => rfl)
  · intro x hx
    rw [interior_Ioo] at hx
    exact ch.deriv_uInfR_neg (abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)

/-- `ξ_∞ = u_∞⁻¹` is analytic on the open image `u_∞ '' ball ξ_* r₀`, and satisfies `u_∞ (ξ_∞ w) = w`. -/
theorem FTChart.xiInf_analyticOnNhd :
    IsOpen (ch.uInf '' ball (sc.slope : ℂ) ch.r0) ∧
      AnalyticOnNhd ℂ ch.xiInf (ch.uInf '' ball (sc.slope : ℂ) ch.r0) ∧
      (∀ w ∈ ch.uInf '' ball (sc.slope : ℂ) ch.r0,
        ch.xiInf w ∈ ball (sc.slope : ℂ) ch.r0 ∧ ch.uInf (ch.xiInf w) = w) ∧
      (∀ ξ ∈ ball (sc.slope : ℂ) ch.r0, ch.xiInf (ch.uInf ξ) = ξ) := by
  have hleft : ∀ ξ ∈ ball (sc.slope : ℂ) ch.r0, ch.xiInf (ch.uInf ξ) = ξ := fun ξ hξ =>
    ch.injOn.leftInvOn_invFunOn hξ
  have hright : ∀ w ∈ ch.uInf '' ball (sc.slope : ℂ) ch.r0,
      ch.xiInf w ∈ ball (sc.slope : ℂ) ch.r0 ∧ ch.uInf (ch.xiInf w) = w := by
    rintro w ⟨ξ, hξ, rfl⟩
    rw [hleft ξ hξ]
    exact ⟨hξ, rfl⟩
  -- At every point `w = u_∞(ξ)`, apply the analytic inverse function theorem locally
  have hloc : ∀ ξ ∈ ball (sc.slope : ℂ) ch.r0,
      ch.uInf '' ball (sc.slope : ℂ) ch.r0 ∈ 𝓝 (ch.uInf ξ) ∧
        AnalyticAt ℂ ch.xiInf (ch.uInf ξ) := by
    intro ξ hξ
    have han : AnalyticAt ℂ ch.uInf ξ := ch.analytic ξ hξ
    have hd_ne : deriv ch.uInf ξ ≠ 0 := ch.deriv_uInf_ne_zero hξ
    have hsd : HasStrictDerivAt ch.uInf (deriv ch.uInf ξ) ξ := han.hasStrictDerivAt
    let φ : ℂ → ℂ := hsd.localInverse ch.uInf (deriv ch.uInf ξ) ξ hd_ne
    have hφ_an : AnalyticAt ℂ φ (ch.uInf ξ) := han.analyticAt_localInverse hd_ne
    have hφ_right : ∀ᶠ w in 𝓝 (ch.uInf ξ), ch.uInf (φ w) = w :=
      hsd.eventually_right_inverse hd_ne
    have hφ_at : φ (ch.uInf ξ) = ξ :=
      (hsd.hasStrictFDerivAt_equiv hd_ne).localInverse_apply_image
    have hφ_tend : Tendsto φ (𝓝 (ch.uInf ξ)) (𝓝 ξ) := by
      have h1 := hφ_an.continuousAt.tendsto
      rwa [hφ_at] at h1
    have hφ_mem : ∀ᶠ w in 𝓝 (ch.uInf ξ), φ w ∈ ball (sc.slope : ℂ) ch.r0 :=
      hφ_tend.eventually (isOpen_ball.mem_nhds hξ)
    have hmem_nhds : ch.uInf '' ball (sc.slope : ℂ) ch.r0 ∈ 𝓝 (ch.uInf ξ) := by
      filter_upwards [hφ_mem, hφ_right] with w hw_mem hw_eq
      exact ⟨φ w, hw_mem, hw_eq⟩
    have heq_inv : ch.xiInf =ᶠ[𝓝 (ch.uInf ξ)] φ := by
      filter_upwards [hφ_mem, hφ_right] with w hw_mem hw_eq
      calc ch.xiInf w = ch.xiInf (ch.uInf (φ w)) := by rw [hw_eq]
        _ = φ w := hleft (φ w) hw_mem
    exact ⟨hmem_nhds, hφ_an.congr heq_inv.symm⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun w hw => ?_, fun w hw => ?_, hright, hleft⟩
  · obtain ⟨ξ, hξ, rfl⟩ := hw; exact (hloc ξ hξ).1
  · obtain ⟨ξ, hξ, rfl⟩ := hw; exact (hloc ξ hξ).2

/-- `ξ_c(u) = ξ_∞(c^{-2/3} u)` for `c > 0` and `u ∈ u_c '' ball ξ_* r₀`. -/
lemma FTChart.xic_eq_xiInf {c : ℝ} (hc : 0 < c) {u : ℂ}
    (hu : u ∈ ch.uc c '' ball (sc.slope : ℂ) ch.r0) :
    ch.xic c u = ch.xiInf (u / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ)) := by
  have hc23 : ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne'
  have hinj : InjOn (ch.uc c) (ball (sc.slope : ℂ) ch.r0) := fun x hx y hy hxy =>
    ch.injOn hx hy (mul_left_cancel₀ hc23 hxy)
  obtain ⟨ξ, hξ, rfl⟩ := hu
  have h1 : ch.xic c (ch.uc c ξ) = ξ := hinj.leftInvOn_invFunOn hξ
  have h2 : ch.uc c ξ / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) = ch.uInf ξ := by
    unfold FTChart.uc; exact mul_div_cancel_left₀ _ hc23
  rw [h1, h2, ch.xiInf_analyticOnNhd.2.2.2 ξ hξ]

/-- `ξ_c` is analytic on `closedBall 0 (discRadius a₀ c)` whenever `closedBall 0 (discRadius a₀ c) ⊆ u_c '' ball ξ_* r₀`. -/
theorem FTChart.xic_analyticOnNhd {a0 c : ℝ} (hc : 0 < c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0 c) ⊆ ch.uc c '' ball (sc.slope : ℂ) ch.r0) :
    AnalyticOnNhd ℂ (ch.xic c) (closedBall (0 : ℂ) (discRadius a0 c)) ∧
      (∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
        ch.xic c u ∈ ball (sc.slope : ℂ) ch.r0 ∧ ch.uc c (ch.xic c u) = u) := by
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hc23 : ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc23_pos.ne'
  obtain ⟨hopen, han_xi, hright_xi, _⟩ := ch.xiInf_analyticOnNhd
  have hopen_uc : IsOpen (ch.uc c '' ball (sc.slope : ℂ) ch.r0) := by
    have heq : ch.uc c '' ball (sc.slope : ℂ) ch.r0 =
        (fun w : ℂ => w / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ)) ⁻¹' (ch.uInf '' ball (sc.slope : ℂ) ch.r0) := by
      ext u
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨ξ, hξ, by unfold FTChart.uc; exact (mul_div_cancel_left₀ _ hc23).symm⟩
      · rintro ⟨ξ, hξ, hEq⟩
        exact ⟨ξ, hξ, by
          unfold FTChart.uc
          have hEq' : ch.uInf ξ = u / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) := hEq
          rw [hEq']; exact mul_div_cancel₀ _ hc23⟩
    rw [heq]
    exact hopen.preimage (continuous_id.div_const _)
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hu_img : u ∈ ch.uc c '' ball (sc.slope : ℂ) ch.r0 := hdisc hu
    have hw_img : u / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ∈ ch.uInf '' ball (sc.slope : ℂ) ch.r0 := by
      obtain ⟨ξ, hξ, rfl⟩ := hu_img
      exact ⟨ξ, hξ, by unfold FTChart.uc; exact (mul_div_cancel_left₀ _ hc23).symm⟩
    have han_div : AnalyticAt ℂ (fun v : ℂ => v / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ)) u :=
      analyticAt_id.div analyticAt_const hc23
    have han_comp : AnalyticAt ℂ (fun v => ch.xiInf (v / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ))) u :=
      AnalyticAt.comp (han_xi _ hw_img) han_div
    refine han_comp.congr ?_
    filter_upwards [hopen_uc.mem_nhds hu_img] with v hv
    exact (ch.xic_eq_xiInf hc hv).symm
  · have hu_img := hdisc hu
    rw [ch.xic_eq_xiInf hc hu_img]
    obtain ⟨ξ, hξ, hEq⟩ := hu_img
    have hw : u / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ∈ ch.uInf '' ball (sc.slope : ℂ) ch.r0 :=
      ⟨ξ, hξ, by rw [← hEq]; unfold FTChart.uc; exact (mul_div_cancel_left₀ _ hc23).symm⟩
    obtain ⟨hmem, hinv⟩ := hright_xi _ hw
    refine ⟨hmem, ?_⟩
    unfold FTChart.uc
    rw [hinv]
    exact mul_div_cancel₀ _ hc23

/-- `ξ_c(u)` is real for real `u` in `[-A_c², A_c²]`, with strictly negative real derivative. -/
theorem FTChart.xic_real_properties {a0 c : ℝ} (hc : 0 < c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0 c) ⊆ ch.uc c '' ball (sc.slope : ℂ) ch.r0) :
    (∀ u : ℝ, |u| ≤ discRadius a0 c →
      (ch.xic c (u : ℂ)).im = 0 ∧
      |(ch.xic c (u : ℂ)).re - sc.slope| < ch.r0 ∧
      HasDerivAt (fun t : ℝ => (ch.xic c (t : ℂ)).re) (deriv (ch.xic c) (u : ℂ)).re u ∧
      (deriv (ch.xic c) (u : ℂ)).im = 0 ∧
      (deriv (ch.xic c) (u : ℂ)).re < 0 ∧
      ‖deriv (ch.xic c) (u : ℂ)‖ = -(deriv (ch.xic c) (u : ℂ)).re) ∧
    StrictAntiOn (fun u : ℝ => (ch.xic c (u : ℂ)).re) (Icc (-discRadius a0 c) (discRadius a0 c)) := by
  obtain ⟨han_xic, hmem_xic⟩ := ch.xic_analyticOnNhd hc hdisc
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  -- First show `(ch.xic c (u : ℂ)).im = 0` on `[-A_c², A_c²]` via the real inverse of `u_∞^ℝ`
  have hreal_pt : ∀ u : ℝ, |u| ≤ discRadius a0 c →
      (ch.xic c (u : ℂ)).im = 0 ∧ |(ch.xic c (u : ℂ)).re - sc.slope| < ch.r0 := by
    intro u hu
    have hu_mem : (u : ℂ) ∈ closedBall (0 : ℂ) (discRadius a0 c) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu
    obtain ⟨hξ_ball, huc_eq⟩ := hmem_xic (u : ℂ) hu_mem
    -- Since `u_∞` is real on `ℝ`, `u_∞(conj z) = conj (u_∞ z)` on `ball ξ_* r₀`
    have hconj : ∀ z ∈ ball (sc.slope : ℂ) ch.r0,
        ch.uInf (starRingEnd ℂ z) = starRingEnd ℂ (ch.uInf z) := by
      let F : ℂ → ℂ := fun z => starRingEnd ℂ (ch.uInf (starRingEnd ℂ z))
      have hF_an : AnalyticOnNhd ℂ F (ball (sc.slope : ℂ) ch.r0) := by
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_ball
        have hzc : starRingEnd ℂ z ∈ ball (sc.slope : ℂ) ch.r0 := by
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have : starRingEnd ℂ z - (sc.slope : ℂ) = starRingEnd ℂ (z - (sc.slope : ℂ)) := by simp
          rw [this, Complex.norm_conj]; exact hz
        have hd := (ch.analytic _ hzc).differentiableAt.hasDerivAt
        have hF_d : HasDerivAt F (starRingEnd ℂ (deriv ch.uInf (starRingEnd ℂ z))) z := by
          rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
          have hconj_cont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
          have hcomp := (hconj_cont.continuousAt.tendsto.comp hd).comp
            (show Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (hconj_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
              filter_upwards [self_mem_nhdsWithin] with w hw
              intro heq; exact hw (starRingEnd ℂ |>.injective heq))
          refine hcomp.congr' (Eventually.of_forall fun w => ?_)
          simp only [Function.comp_apply, slope_def_field, F, map_div₀, map_sub,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
        exact hF_d.differentiableAt.differentiableWithinAt
      have heq_real : ∀ x : ℝ, |x - sc.slope| < ch.r0 → F (x : ℂ) = ch.uInf (x : ℂ) := by
        intro x hx
        dsimp only [F]
        rw [Complex.conj_ofReal, ch.uInf_ofReal_eq hx, Complex.conj_ofReal]
      have hfreq : ∃ᶠ z in 𝓝[≠] (sc.slope : ℂ), F z = ch.uInf z := by
        rw [Filter.frequently_iff]
        intro U hU
        rw [mem_nhdsWithin] at hU
        obtain ⟨V, hV_open, hV_in, hVU⟩ := hU
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open (sc.slope : ℂ) hV_in
        let t : ℝ := min (δ / 2) (ch.r0 / 2)
        have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos ch.r0_pos)
        refine ⟨((sc.slope + t : ℝ) : ℂ), hVU ⟨hδ_sub ?_, ?_⟩, ?_⟩
        · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have : sc.slope + t - sc.slope = t := by ring
          rw [this, abs_of_pos ht_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
        · intro heq
          have := congrArg Complex.re heq
          simp only [Complex.ofReal_re] at this
          linarith only [this, ht_pos]
        · exact heq_real (sc.slope + t) (by
            have : sc.slope + t - sc.slope = t := by ring
            rw [this, abs_of_pos ht_pos]
            exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self ch.r0_pos))
      have hEqOn : EqOn F ch.uInf (ball (sc.slope : ℂ) ch.r0) :=
        hF_an.eqOn_of_preconnected_of_frequently_eq ch.analytic (convex_ball _ _).isPreconnected
          (mem_ball_self ch.r0_pos) hfreq
      intro z hz
      have h1 := hEqOn hz
      dsimp only [F] at h1
      have h2 := congrArg (starRingEnd ℂ) h1
      simpa only [Complex.conj_conj] using h2
    set ξ := ch.xic c (u : ℂ)
    have hξc_ball : starRingEnd ℂ ξ ∈ ball (sc.slope : ℂ) ch.r0 := by
      rw [mem_ball, dist_eq_norm] at hξ_ball ⊢
      have : starRingEnd ℂ ξ - (sc.slope : ℂ) = starRingEnd ℂ (ξ - (sc.slope : ℂ)) := by simp
      rw [this, Complex.norm_conj]; exact hξ_ball
    have huc_conj : ch.uInf (starRingEnd ℂ ξ) = ch.uInf ξ := by
      rw [hconj ξ hξ_ball]
      have hu_eq : ch.uInf ξ = ((u / c ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
        have hc23 : ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc23_pos.ne'
        unfold FTChart.uc at huc_eq
        rw [Complex.ofReal_div, ← huc_eq, mul_div_cancel_left₀ _ hc23]
      rw [hu_eq, Complex.conj_ofReal]
    have hξ_eq : starRingEnd ℂ ξ = ξ := ch.injOn hξc_ball hξ_ball huc_conj
    have him0 : ξ.im = 0 := by
      have := congrArg Complex.im hξ_eq
      simp only [Complex.conj_im] at this
      linarith only [this]
    have habs : |ξ.re - sc.slope| < ch.r0 := by
      rw [mem_ball, dist_eq_norm] at hξ_ball
      have hξr : ξ = (ξ.re : ℂ) := Complex.ext rfl him0
      rw [hξr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hξ_ball
      exact hξ_ball
    exact ⟨him0, habs⟩
  -- Derivatives on `[-A_c², A_c²]`
  have hderiv_pt : ∀ u : ℝ, |u| ≤ discRadius a0 c →
      HasDerivAt (fun t : ℝ => (ch.xic c (t : ℂ)).re) (deriv (ch.xic c) (u : ℂ)).re u ∧
      (deriv (ch.xic c) (u : ℂ)).im = 0 ∧
      (deriv (ch.xic c) (u : ℂ)).re < 0 ∧
      ‖deriv (ch.xic c) (u : ℂ)‖ = -(deriv (ch.xic c) (u : ℂ)).re := by
    intro u hu
    have hu_mem : (u : ℂ) ∈ closedBall (0 : ℂ) (discRadius a0 c) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu
    have hdiff_c : HasDerivAt (ch.xic c) (deriv (ch.xic c) (u : ℂ)) (u : ℂ) :=
      (han_xic (u : ℂ) hu_mem).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => ch.xic c (t : ℂ)) (deriv (ch.xic c) (u : ℂ)) u := by
      simpa using hdiff_c.comp_ofReal
    have hre_d : HasDerivAt (fun t : ℝ => (ch.xic c (t : ℂ)).re) (deriv (ch.xic c) (u : ℂ)).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
    -- Chain rule `u_c(ξ_c(v)) = v` gives `u_c'(ξ_c(u)) * ξ_c'(u) = 1`
    obtain ⟨hξ_ball, huc_eq⟩ := hmem_xic (u : ℂ) hu_mem
    obtain ⟨him0, habs⟩ := hreal_pt u hu
    have hξr : ch.xic c (u : ℂ) = ((ch.xic c (u : ℂ)).re : ℂ) := Complex.ext rfl him0
    have huc_d : HasDerivAt (ch.uc c)
        (((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) * deriv ch.uInf (ch.xic c (u : ℂ))) (ch.xic c (u : ℂ)) :=
      ((ch.analytic _ hξ_ball).differentiableAt.hasDerivAt).const_mul _
    have hid_ev : (fun v : ℂ => ch.uc c (ch.xic c v)) =ᶠ[𝓝 (u : ℂ)] id := by
      obtain ⟨hopen, _⟩ := ch.xiInf_analyticOnNhd
      have hc23 : ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc23_pos.ne'
      have hopen_uc : IsOpen (ch.uc c '' ball (sc.slope : ℂ) ch.r0) := by
        have heq : ch.uc c '' ball (sc.slope : ℂ) ch.r0 =
            (fun w : ℂ => w / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ)) ⁻¹' (ch.uInf '' ball (sc.slope : ℂ) ch.r0) := by
          ext v
          constructor
          · rintro ⟨ξ, hξ, rfl⟩
            exact ⟨ξ, hξ, by unfold FTChart.uc; exact (mul_div_cancel_left₀ _ hc23).symm⟩
          · rintro ⟨ξ, hξ, hEq⟩
            exact ⟨ξ, hξ, by
              unfold FTChart.uc
              have hEq' : ch.uInf ξ = v / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) := hEq
              rw [hEq']; exact mul_div_cancel₀ _ hc23⟩
        rw [heq]; exact hopen.preimage (continuous_id.div_const _)
      filter_upwards [hopen_uc.mem_nhds (hdisc hu_mem)] with v hv
      obtain ⟨ξ, hξ, rfl⟩ := hv
      have hinj : InjOn (ch.uc c) (ball (sc.slope : ℂ) ch.r0) := fun x hx y hy hxy =>
        ch.injOn hx hy (mul_left_cancel₀ hc23 hxy)
      change ch.uc c (ch.xic c (ch.uc c ξ)) = ch.uc c ξ
      rw [show ch.xic c (ch.uc c ξ) = ξ from hinj.leftInvOn_invFunOn hξ]
    have hchain : (((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) * deriv ch.uInf (ch.xic c (u : ℂ))) *
        deriv (ch.xic c) (u : ℂ) = 1 :=
      ((huc_d.comp (u : ℂ) hdiff_c).congr_of_eventuallyEq hid_ev.symm).unique (hasDerivAt_id (u : ℂ))
    obtain ⟨hduR, hdu_im0⟩ := ch.hasDerivAt_uInfR habs
    have hdu_neg : (deriv ch.uInf ((ch.xic c (u : ℂ)).re : ℂ)).re < 0 := by
      rw [← hduR.deriv]; exact ch.deriv_uInfR_neg habs
    have hdu_real : deriv ch.uInf (ch.xic c (u : ℂ)) =
        ((deriv ch.uInf ((ch.xic c (u : ℂ)).re : ℂ)).re : ℂ) := by
      rw [hξr]; exact Complex.ext rfl hdu_im0
    set dR : ℝ := c ^ (2 / 3 : ℝ) * (deriv ch.uInf ((ch.xic c (u : ℂ)).re : ℂ)).re
    have hdR_neg : dR < 0 := mul_neg_of_pos_of_neg hc23_pos hdu_neg
    have hchain' : (dR : ℂ) * deriv (ch.xic c) (u : ℂ) = 1 := by
      rw [hdu_real] at hchain
      simpa [dR] using hchain
    have hxic_eq : deriv (ch.xic c) (u : ℂ) = ((dR⁻¹ : ℝ) : ℂ) := by
      have hdRc : (dR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdR_neg.ne
      rw [Complex.ofReal_inv]
      exact mul_left_cancel₀ hdRc (hchain'.trans (mul_inv_cancel₀ hdRc).symm)
    have hre_eq : (deriv (ch.xic c) (u : ℂ)).re = dR⁻¹ := by rw [hxic_eq]; rfl
    have him_eq : (deriv (ch.xic c) (u : ℂ)).im = 0 := by rw [hxic_eq]; rfl
    have hre_neg : (deriv (ch.xic c) (u : ℂ)).re < 0 := by rw [hre_eq]; exact inv_neg''.mpr hdR_neg
    have hnorm_eq : ‖deriv (ch.xic c) (u : ℂ)‖ = -(deriv (ch.xic c) (u : ℂ)).re := by
      rw [hre_eq, hxic_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (inv_neg''.mpr hdR_neg)]
    exact ⟨hre_d, him_eq, hre_neg, hnorm_eq⟩
  refine ⟨fun u hu => ⟨(hreal_pt u hu).1, (hreal_pt u hu).2, (hderiv_pt u hu).1,
    (hderiv_pt u hu).2.1, (hderiv_pt u hu).2.2.1, (hderiv_pt u hu).2.2.2⟩, ?_⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · exact Complex.continuous_re.comp_continuousOn
      (han_xic.continuousOn.comp continuous_ofReal.continuousOn fun u hu => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu)
  · intro u hu
    rw [interior_Icc] at hu
    have habs : |u| ≤ discRadius a0 c := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
    rw [(hderiv_pt u habs).1.deriv]
    exact (hderiv_pt u habs).2.2.1

/-! ### Shrinking `a₀` for positivity and quadratic inverse expansion -/

/-- Quadratic inversion of `ξ_∞` near `0` and shrinking `a₀` to `a₀' ∈ (0, a₀]` so that
`c · Re ξ_c(u) > (ξ_*/2) c > 0` on `[-A_c'², A_c'²]` and
`|c · Re ξ_c(u) - (ξ_* c - (u/β) c^{1/3})| ≤ C_ξ c^{-1/3} u²`. -/
theorem FTChart.exists_shrunk_a0 {a0 : ℝ} (ha0 : 0 < a0) :
    ∃ a0' Cξ : ℝ, 0 < a0' ∧ a0' ≤ a0 ∧ 0 ≤ Cξ ∧
      closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (sc.slope : ℂ) ch.r0 ∧
      (∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
        sc.slope / 2 ≤ (ch.xiInf w).re ∧
        ‖ch.xiInf w - ((sc.slope : ℂ) - w / (sc.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2) := by
  obtain ⟨hopen, han_xi, _, hleft⟩ := ch.xiInf_analyticOnNhd
  have h0_mem : (0 : ℂ) ∈ ch.uInf '' ball (sc.slope : ℂ) ch.r0 :=
    ⟨(sc.slope : ℂ), mem_ball_self ch.r0_pos, ch.uInf_slope⟩
  have hxi0 : ch.xiInf 0 = (sc.slope : ℂ) := by
    rw [← ch.uInf_slope, hleft (sc.slope : ℂ) (mem_ball_self ch.r0_pos)]
  -- `ξ_∞` is analytic at `0` with `ξ_∞(0) = ξ_*` and `ξ_∞'(0) = -1/β`, so `ξ_∞(w) - (ξ_* - w/β) = O(w²)`
  have han0 : AnalyticAt ℂ ch.xiInf 0 := han_xi 0 h0_mem
  have hd_xi0 : HasDerivAt ch.xiInf (-(1 / (sc.beta : ℂ))) 0 := by
    have hcomp : HasDerivAt (fun w => ch.uInf (ch.xiInf w))
        (-(sc.beta : ℂ) * deriv ch.xiInf 0) 0 := by
      have h1 := ch.hasDerivAt_uInf_slope.2
      rw [← hxi0] at h1
      exact h1.comp 0 han0.differentiableAt.hasDerivAt
    have hev : (fun w => ch.uInf (ch.xiInf w)) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [hopen.mem_nhds h0_mem] with w hw
      exact (ch.xiInf_analyticOnNhd.2.2.1 w hw).2
    have hprod : -(sc.beta : ℂ) * deriv ch.xiInf 0 = 1 :=
      (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id 0)
    have hβc : (sc.beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sc.beta_pos.ne'
    have hval : deriv ch.xiInf 0 = -(1 / (sc.beta : ℂ)) := by
      have : -(sc.beta : ℂ) * (-(1 / (sc.beta : ℂ))) = 1 := by field_simp [hβc]
      exact mul_left_cancel₀ (neg_ne_zero.mpr hβc) (hprod.trans this.symm)
    rw [← hval]; exact han0.differentiableAt.hasDerivAt
  -- Use second-order Taylor (`dslope` twice or `AnalyticAt` power series) for `O(w²)`
  let g : ℂ → ℂ := fun w => ch.xiInf w - ((sc.slope : ℂ) - w / (sc.beta : ℂ))
  have hg_an : AnalyticAt ℂ g 0 :=
    han0.sub (analyticAt_const.sub (analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.mpr sc.beta_pos.ne')))
  have hg0 : g 0 = 0 := by simp [g, hxi0]
  have hdg0 : deriv g 0 = 0 := by
    have hd1 : HasDerivAt g (-(1 / (sc.beta : ℂ)) - (0 - 1 / (sc.beta : ℂ))) 0 :=
      hd_xi0.sub ((hasDerivAt_const 0 _).sub ((hasDerivAt_id 0).div_const _))
    simpa using hd1.deriv
  let g1 : ℂ → ℂ := dslope g 0
  have hg1_an : AnalyticAt ℂ g1 0 := hg_an.dslope 0
  have hg1_0 : g1 0 = 0 := by dsimp only [g1]; rw [dslope_same]; exact hdg0
  let g2 : ℂ → ℂ := dslope g1 0
  have hg2_an : AnalyticAt ℂ g2 0 := hg1_an.dslope 0
  have hg_eq : ∀ w : ℂ, g w = w ^ 2 * g2 w := by
    intro w
    have h1 : (w - 0) • g1 w = g w - g 0 := sub_smul_dslope g 0 w
    have h2 : (w - 0) • g2 w = g1 w - g1 0 := sub_smul_dslope g1 0 w
    simp only [sub_zero, smul_eq_mul, hg0, hg1_0] at h1 h2
    calc g w = w * g1 w := h1.symm
      _ = w * (w * g2 w) := by rw [← h2]
      _ = w ^ 2 * g2 w := by ring
  -- Choose `ρ > 0` so `closedBall 0 ρ ⊆ u_∞ '' ball ξ_* r₀`, `Re ξ_∞ ≥ ξ_*/2`, and `g2` is continuous on `closedBall 0 ρ`
  obtain ⟨ρ₁, hρ₁, hsub₁⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  have hcont_re : ContinuousAt (fun w => (ch.xiInf w).re) 0 :=
    Complex.continuous_re.continuousAt.comp han0.continuousAt
  have hpos_nhds : {w : ℂ | sc.slope / 2 < (ch.xiInf w).re} ∈ 𝓝 (0 : ℂ) :=
    hcont_re.preimage_mem_nhds (Ioi_mem_nhds (by rw [hxi0]; simp only [Complex.ofReal_re]; linarith only [sc.slope_pos]))
  obtain ⟨ρ₂, hρ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hpos_nhds
  obtain ⟨ρ₃, hρ₃, hcont_g2⟩ := Metric.mem_nhds_iff.mp (hg2_an.eventually_analyticAt)
  let ρ : ℝ := min (a0 ^ 2) (min (ρ₁ / 2) (min (ρ₂ / 2) (ρ₃ / 2)))
  have hρ_pos : 0 < ρ :=
    lt_min (sq_pos_of_pos ha0) (lt_min (half_pos hρ₁) (lt_min (half_pos hρ₂) (half_pos hρ₃)))
  let a0' : ℝ := √ρ
  have ha0'_pos : 0 < a0' := Real.sqrt_pos.mpr hρ_pos
  have ha0'_sq : a0' ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  have ha0'_le : a0' ≤ a0 := by
    rw [← Real.sqrt_sq ha0.le]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have hcl_sub1 : closedBall (0 : ℂ) ρ ⊆ ch.uInf '' ball (sc.slope : ℂ) ch.r0 :=
    (closedBall_subset_ball (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ₁))).trans hsub₁
  have hcl_sub2 : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) ρ₂ :=
    closedBall_subset_ball (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hρ₂))
  have hcl_sub3 : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) ρ₃ :=
    closedBall_subset_ball (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hρ₃))
  have hg2_cont : ContinuousOn g2 (closedBall (0 : ℂ) ρ) :=
    fun w hw => (hcont_g2 (hcl_sub3 hw)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hg2_cont
  refine ⟨a0', max M 0, ha0'_pos, ha0'_le, le_max_right _ _, ha0'_sq ▸ hcl_sub1, fun w hw => ?_⟩
  rw [ha0'_sq] at hw
  refine ⟨(hsub₂ (hcl_sub2 hw)).le, ?_⟩
  change ‖g w‖ ≤ max M 0 * ‖w‖ ^ 2
  rw [hg_eq w, norm_mul, norm_pow]
  have h1 : ‖g2 w‖ ≤ max M 0 := (hM w hw).trans (le_max_left _ _)
  nlinarith only [h1, sq_nonneg ‖w‖]

/-- Rescaled quadratic inversion bound for `c · Re ξ_c(u)` on `|u| ≤ discRadius a₀' c`. -/
theorem FTChart.xic_asymp_bound {a0' Cξ c : ℝ} (hc : 0 < c) (_hCξ : 0 ≤ Cξ)
    (hsub : closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (sc.slope : ℂ) ch.r0)
    (hinv : ∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
      sc.slope / 2 ≤ (ch.xiInf w).re ∧
      ‖ch.xiInf w - ((sc.slope : ℂ) - w / (sc.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2) :
    ∀ u : ℝ, |u| ≤ discRadius a0' c →
      sc.slope / 2 * c ≤ c * (ch.xic c (u : ℂ)).re ∧
      |c * (ch.xic c (u : ℂ)).re - (sc.slope * c - (u / sc.beta) * c ^ (1 / 3 : ℝ))| ≤
        Cξ * c ^ (-(1 / 3 : ℝ)) * u ^ 2 := by
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hdisc : closedBall (0 : ℂ) (discRadius a0' c) ⊆ ch.uc c '' ball (sc.slope : ℂ) ch.r0 := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    have hw_mem : v / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (a0' ^ 2) := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc23_pos.le,
        div_le_iff₀ hc23_pos]
      have hrad : discRadius a0' c = a0' ^ 2 * c ^ (2 / 3 : ℝ) := by
        unfold discRadius
        rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc.le]
        norm_num
      rwa [hrad] at hv
    obtain ⟨ξ, hξ, hEq⟩ := hsub hw_mem
    refine ⟨ξ, hξ, ?_⟩
    unfold FTChart.uc
    rw [hEq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc23_pos.ne')]
  intro u hu
  have hu_mem : (u : ℂ) ∈ closedBall (0 : ℂ) (discRadius a0' c) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu
  rw [ch.xic_eq_xiInf hc (hdisc hu_mem)]
  set w : ℂ := (u : ℂ) / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ)
  have hw_mem : w ∈ closedBall (0 : ℂ) (a0' ^ 2) := by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hc23_pos.le, div_le_iff₀ hc23_pos]
    have hrad : discRadius a0' c = a0' ^ 2 * c ^ (2 / 3 : ℝ) := by
      unfold discRadius
      rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc.le]
      norm_num
    rwa [hrad] at hu
  obtain ⟨hpos, hbd⟩ := hinv w hw_mem
  refine ⟨by nlinarith only [hpos, hc], ?_⟩
  have hre_bd : |(ch.xiInf w).re - (sc.slope - (u / c ^ (2 / 3 : ℝ)) / sc.beta)| ≤
      Cξ * (|u| / c ^ (2 / 3 : ℝ)) ^ 2 := by
    have h1 : |(ch.xiInf w - ((sc.slope : ℂ) - w / (sc.beta : ℂ))).re| ≤
        ‖ch.xiInf w - ((sc.slope : ℂ) - w / (sc.beta : ℂ))‖ := Complex.abs_re_le_norm _
    have hre_w : (w / (sc.beta : ℂ)).re = (u / c ^ (2 / 3 : ℝ)) / sc.beta := by
      dsimp only [w]
      rw [← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re]
    have hre_sub : (ch.xiInf w - ((sc.slope : ℂ) - w / (sc.beta : ℂ))).re =
        (ch.xiInf w).re - (sc.slope - (u / c ^ (2 / 3 : ℝ)) / sc.beta) := by
      simp only [Complex.sub_re, Complex.ofReal_re, hre_w]
    have hnw : ‖w‖ = |u| / c ^ (2 / 3 : ℝ) := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hc23_pos.le]
    rw [hre_sub] at h1
    rw [hnw] at hbd
    exact h1.trans hbd
  have hmul := mul_le_mul_of_nonneg_left hre_bd hc.le
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc] at hmul
  have hlhs : c * ((ch.xiInf w).re - (sc.slope - (u / c ^ (2 / 3 : ℝ)) / sc.beta)) =
      c * (ch.xiInf w).re - (sc.slope * c - (u / sc.beta) * c ^ (1 / 3 : ℝ)) := by
    have hc_split : c / c ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) := by
      rw [div_eq_iff hc23_pos.ne', ← Real.rpow_add hc]; norm_num
    calc c * ((ch.xiInf w).re - (sc.slope - (u / c ^ (2 / 3 : ℝ)) / sc.beta))
        = c * (ch.xiInf w).re - (sc.slope * c - (u / sc.beta) * (c / c ^ (2 / 3 : ℝ))) := by ring
      _ = _ := by rw [hc_split]
  have hrhs : c * (Cξ * (|u| / c ^ (2 / 3 : ℝ)) ^ 2) = Cξ * c ^ (-(1 / 3 : ℝ)) * u ^ 2 := by
    rw [div_pow, sq_abs, ← Real.rpow_natCast (c ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hc.le]
    have hpow : c / c ^ ((2 / 3 : ℝ) * (2 : ℕ)) = c ^ (-(1 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hc.le]
      calc c * c ^ (-((2 / 3 : ℝ) * (2 : ℕ)))
          = c ^ (1 : ℝ) * c ^ (-((2 / 3 : ℝ) * (2 : ℕ))) := by rw [Real.rpow_one]
        _ = c ^ (1 + -((2 / 3 : ℝ) * (2 : ℕ))) := (Real.rpow_add hc _ _).symm
        _ = c ^ (-(1 / 3 : ℝ)) := by norm_num
    calc c * (Cξ * (u ^ 2 / c ^ ((2 / 3 : ℝ) * (2 : ℕ))))
        = Cξ * (c / c ^ ((2 / 3 : ℝ) * (2 : ℕ))) * u ^ 2 := by ring
      _ = Cξ * c ^ (-(1 / 3 : ℝ)) * u ^ 2 := by rw [hpow]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Construct a `FoldChart` (`TwoEdgeChart.lean`) directly from an `FTChart`. -/
noncomputable def FTChart.toFoldChart {a0' Cξ : ℝ} (hCξ : 0 ≤ Cξ)
    (hsub : closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (sc.slope : ℂ) ch.r0)
    (hinv : ∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
      sc.slope / 2 ≤ (ch.xiInf w).re ∧
      ‖ch.xiInf w - ((sc.slope : ℂ) - w / (sc.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2) :
    FoldChart where
  ξs := sc.slope
  β := sc.beta
  Cξ := Cξ
  C0 := 1
  U := fun c => discRadius a0' c
  Δ := fun c u => c * (ch.xic c (u : ℂ)).re
  hβ := sc.beta_pos
  hCξ := hCξ
  hC0 := le_rfl
  inv_lower := fun c hc u hu => by
    have hbd := (ch.xic_asymp_bound (by linarith only [hc]) hCξ hsub hinv u hu).2
    linarith only [(abs_le.mp hbd).1]

/-- Canonical `FoldChart` (`TwoEdgeChart.lean`) extracted directly from `ch : FTChart sc` and
`ha0 : 0 < a0` via `ch.exists_shrunk_a0 ha0`, deriving `a0'`, `Cξ`, `hsub`, and `hinv` internally
so two-edge theorems (`fto1:thm`, `fto1:sub`) need only `ch` and `H2`. -/
noncomputable def FTChart.canonicalFoldChart {a0 : ℝ} (ha0 : 0 < a0) : FoldChart :=
  let h := ch.exists_shrunk_a0 ha0
  ch.toFoldChart h.choose_spec.choose_spec.2.2.1
    h.choose_spec.choose_spec.2.2.2.1
    h.choose_spec.choose_spec.2.2.2.2

@[simp] lemma FTChart.canonicalFoldChart_ξs {a0 : ℝ} (ha0 : 0 < a0) :
    (ch.canonicalFoldChart ha0).ξs = sc.slope := rfl

@[simp] lemma FTChart.canonicalFoldChart_β {a0 : ℝ} (ha0 : 0 < a0) :
    (ch.canonicalFoldChart ha0).β = sc.beta := rfl

@[simp] lemma FTChart.canonicalFoldChart_C0 {a0 : ℝ} (ha0 : 0 < a0) :
    (ch.canonicalFoldChart ha0).C0 = 1 := rfl

@[simp] lemma FTChart.canonicalFoldChart_Δ {a0 : ℝ} (ha0 : 0 < a0) (c u : ℝ) :
    (ch.canonicalFoldChart ha0).Δ c u = c * (ch.xic c (u : ℂ)).re := rfl

lemma FTChart.canonicalFoldChart_U_le {a0 : ℝ} (ha0 : 0 < a0) (c : ℝ) :
    (ch.canonicalFoldChart ha0).U c ≤ discRadius a0 c := by
  let h := ch.exists_shrunk_a0 ha0
  have ha0'_pos : 0 < h.choose := h.choose_spec.choose_spec.1
  have ha0'_le : h.choose ≤ a0 := h.choose_spec.choose_spec.2.1
  change discRadius h.choose c ≤ discRadius a0 c
  unfold discRadius
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0'_pos.le ha0'_le 2) (sq_nonneg _)

lemma FTChart.canonicalFoldChart_Δ_ge {a0 c u : ℝ} (ha0 : 0 < a0) (hc : 0 < c)
    (hu : |u| ≤ (ch.canonicalFoldChart ha0).U c) :
    sc.slope / 2 * c ≤ (ch.canonicalFoldChart ha0).Δ c u := by
  let h := ch.exists_shrunk_a0 ha0
  exact (ch.xic_asymp_bound hc h.choose_spec.choose_spec.2.2.1
    h.choose_spec.choose_spec.2.2.2.1 h.choose_spec.choose_spec.2.2.2.2 u hu).1

/-! ### Change of variables on real chart intervals -/

/-- Change of variables on a real chart interval `[a, b] ⊆ [-A_c², A_c²]` where `c · Re ξ_c(b) > 0`:
for any function `φ : ℝ → ℝ`, `∫ u in Icc a b, φ (c Re ξ_c(u)) · (c ‖ξ_c'(u)‖) = ∫ x in Icc (c Re ξ_c(b)) (c Re ξ_c(a)), φ x`. -/
theorem FTChart.integral_change_of_vars {a0 c a b : ℝ} (hc : 0 < c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0 c) ⊆ ch.uc c '' ball (sc.slope : ℂ) ch.r0)
    (hab : a ≤ b) (ha : -discRadius a0 c ≤ a) (hb : b ≤ discRadius a0 c)
    (φ : ℝ → ℝ) :
    ∫ u in Icc a b, φ (c * (ch.xic c (u : ℂ)).re) * (c * ‖deriv (ch.xic c) (u : ℂ)‖) =
      ∫ x in Icc (c * (ch.xic c (b : ℂ)).re) (c * (ch.xic c (a : ℂ)).re), φ x := by
  obtain ⟨hprops, hanti⟩ := ch.xic_real_properties hc hdisc
  let f : ℝ → ℝ := fun u => c * (ch.xic c (u : ℂ)).re
  let f' : ℝ → ℝ := fun u => c * (deriv (ch.xic c) (u : ℂ)).re
  have hsub : Icc a b ⊆ Icc (-discRadius a0 c) (discRadius a0 c) := Icc_subset_Icc ha hb
  have hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u := fun u hu => by
    have habs : |u| ≤ discRadius a0 c := abs_le.mpr (hsub hu)
    exact ((hprops u habs).2.2.1.const_mul c).hasDerivWithinAt
  have hinj : InjOn f (Icc a b) := by
    have hanti_f : StrictAntiOn f (Icc a b) := fun x hx y hy hxy =>
      mul_lt_mul_of_pos_left (hanti (hsub hx) (hsub hy) hxy) hc
    exact hanti_f.injOn
  have himg : f '' Icc a b = Icc (f b) (f a) := by
    have hcont : ContinuousOn f (Icc a b) := fun u hu => (hderiv u hu).continuousWithinAt
    have hanti_f : StrictAntiOn f (Icc a b) := fun x hx y hy hxy =>
      mul_lt_mul_of_pos_left (hanti (hsub hx) (hsub hy) hxy) hc
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨if h : u = b then h ▸ le_rfl else (hanti_f hu ⟨hab, le_rfl⟩ (lt_of_le_of_ne hu.2 h)).le,
        if h : a = u then h ▸ le_rfl else (hanti_f ⟨le_rfl, hab⟩ hu (lt_of_le_of_ne hu.1 h)).le⟩
    · intro x hx
      obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' hab hcont hx
      exact ⟨u, hu, hfu⟩
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj φ
  rw [himg] at hjac
  change ∫ u in Icc a b, φ (f u) * (c * ‖deriv (ch.xic c) (u : ℂ)‖) = ∫ x in Icc (f b) (f a), φ x
  rw [hjac]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have habs : |u| ≤ discRadius a0 c := abs_le.mpr (hsub hu)
  have hneg := (hprops u habs).2.2.2.2.1
  have hnorm := (hprops u habs).2.2.2.2.2
  dsimp only [f, f', smul_eq_mul]
  rw [abs_mul, abs_of_pos hc, abs_of_neg hneg, ← hnorm, mul_comm]

/-- Change of variables for `ch.PsiT S c g` on `[a, b] ⊆ [-A_c², A_c²]`. -/
theorem FTChart.integral_PsiT_Icc (S : FoldTipSetting) {a0 c a b : ℝ} (hc : 0 < c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0 c) ⊆ ch.uc c '' ball (sc.slope : ℂ) ch.r0)
    (hab : a ≤ b) (ha : -discRadius a0 c ≤ a) (hb : b ≤ discRadius a0 c) (g : S.Comp) :
    ∫ u in Icc a b, ch.PsiT S c g u =
      ∫ x in Icc (c * (ch.xic c (b : ℂ)).re) (c * (ch.xic c (a : ℂ)).re), S.Psi c g x :=
  ch.integral_change_of_vars hc hdisc hab ha hb (S.Psi c g)

/-- Change of variables for `|ch.PsiT S c g|` on `[a, b] ⊆ [-A_c², A_c²]`. -/
theorem FTChart.integral_abs_PsiT_Icc (S : FoldTipSetting) {a0 c a b : ℝ} (hc : 0 < c)
    (hdisc : closedBall (0 : ℂ) (discRadius a0 c) ⊆ ch.uc c '' ball (sc.slope : ℂ) ch.r0)
    (hab : a ≤ b) (ha : -discRadius a0 c ≤ a) (hb : b ≤ discRadius a0 c) (g : S.Comp) :
    ∫ u in Icc a b, |ch.PsiT S c g u| =
      ∫ x in Icc (c * (ch.xic c (b : ℂ)).re) (c * (ch.xic c (a : ℂ)).re), |S.Psi c g x| := by
  have heq : ∀ u : ℝ, |ch.PsiT S c g u| = |S.Psi c g (c * (ch.xic c (u : ℂ)).re)| *
      (c * ‖deriv (ch.xic c) (u : ℂ)‖) := fun u => by
    unfold FTChart.PsiT
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))]
  simp_rw [heq]
  exact ch.integral_change_of_vars hc hdisc hab ha hb (fun x => |S.Psi c g x|)

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.FTChart.deriv_uInf_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.FTChart.deriv_uInf_ne_zero

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.FTChart.xic_analyticOnNhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.FTChart.xic_analyticOnNhd

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.FTChart.exists_shrunk_a0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.FTChart.exists_shrunk_a0

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.FTChart.integral_PsiT_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.FTChart.integral_PsiT_Icc

end FormalResearch.ModularBootstrap.FoldTip
