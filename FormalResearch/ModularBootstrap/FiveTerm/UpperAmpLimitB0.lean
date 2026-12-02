module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpLimit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0rawHolo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData

/-!
# The limit amplitude `ampB0` is `B_0` (`cts:regI-vdC`; Lemma BC, step L3b)

* `ampB0_eq_B0raw_real`: on the real edge (`s > 0`, `a` real, both small) `ampB0(s; a) = B0raw(s; a)`: the regulariser root satisfies
  `R_0 = √s · conj((1 - ζ_D(b))^{-1/2})`, `b = v + i/2`, `v = V(s; a) > 0`, and `B0raw_eq_of_edge` is the edge identity.
* `ampB0_eq_B0raw`: for real `a` the identity theorem in `s` (both sides holomorphic on the punctured disc) gives
  `ampB0(s; a) = B0raw(s; a)` for all complex `0 < ‖s‖ < r`; with the definition `B0 = limUnder` at `s = 0` this is `B0 = ampB0` on `ball 0 r`
  (`B0_eq_ampB0`), and `B0ev q a = evenPart (ampB0 · a) q` (`B0ev_eq_evenPart`).
* `ampB0_neg_saddle`: for real `a < 0` small, `ampB0(-s_*; a) = ampB0(s_*; a)`, `s_* = √(-a)` (parity `B0raw_neg_eq` and `e^{iΘ} = 1`), i.e.
  the odd part of `B_0` vanishes at the saddle `q = -a`.
Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit

/-- Real structure of the chart near `(0, 0)`: for real `s ≠ 0`, `a` small, `V(s; a)` is real with the sign of `s`,
and `θ_out` matches on the real edge. -/
lemma virV_real_pos : ∃ ρ : ℝ, 0 < ρ ∧ ∀ s a : ℝ, |s| < ρ → |a| < ρ → 0 < s →
    ∃ v : ℝ, 0 < v ∧ virV (s : ℂ) (a : ℂ) = (v : ℂ) ∧
      virThetaOutC (v : ℂ) = (thetaOut (lowerY (Upper.Saddle.edgeF v)) : ℂ) := by
  have hmap : Tendsto (fun p : ℂ × ℂ => ((p.1 ^ 2, p.2) : ℂ × ℂ)) (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 ((0 : ℂ), (0 : ℂ))) := by
    have hc : Continuous fun p : ℂ × ℂ => ((p.1 ^ 2, p.2) : ℂ × ℂ) := by fun_prop
    simpa using (hc.continuousAt (x := ((0 : ℂ), (0 : ℂ)))).tendsto
  have hUc : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      virU (starRingEnd ℂ (p.1 ^ 2)) (starRingEnd ℂ p.2) = starRingEnd ℂ (virU (p.1 ^ 2) p.2) :=
    hmap.eventually virU_conj
  have hUpos : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), 0 < (virU (p.1 ^ 2) p.2).re := by
    have h1 := contDiffAt_virU.continuousAt.tendsto
    rw [virU_zero_zero] at h1
    have h2 := (h1.comp hmap)
    have hs : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 / ((virD0 : ℝ) : ℂ)) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        have : (1 / ((virD0 : ℝ) : ℂ)) = (((1 / virD0 : ℝ)) : ℂ) := by push_cast; ring
        rw [this]; show 0 < ((1 / virD0 : ℝ) : ℂ).re
        rw [Complex.ofReal_re]; exact one_div_pos.mpr virD0_pos)
    exact h2.eventually hs
  have hVre : Tendsto (fun p : ℂ × ℂ => (virV p.1 p.2).re) (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := by
    have h := contDiffAt_virV.continuousAt.tendsto
    rw [virV_zero_zero] at h
    have := (Complex.continuous_re.tendsto 0).comp h
    simpa [Function.comp_def] using this
  have hθ : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), 0 ≤ (virV p.1 p.2).re →
      virThetaOutC (((virV p.1 p.2).re : ℝ) : ℂ) =
        (thetaOut (lowerY (Upper.Saddle.edgeF (virV p.1 p.2).re)) : ℂ) := hVre.eventually virThetaOutC_ofReal_nonneg
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hUc.and (hUpos.and hθ))
  refine ⟨ρ, hρ, fun s a hs ha hs0 => ?_⟩
  have hp : ((s : ℂ), (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) ρ := by
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, mem_ball_zero_iff, Prod.norm_def, max_lt_iff,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨hs, ha⟩
  obtain ⟨h1, h2, h3⟩ := hball _ hp
  simp only at h1 h2 h3
  have hsq : starRingEnd ℂ ((s : ℂ) ^ 2) = (s : ℂ) ^ 2 := by simp
  rw [hsq, Complex.conj_ofReal] at h1
  have him : (virU ((s : ℂ) ^ 2) (a : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp h1.symm
  have hUre : virU ((s : ℂ) ^ 2) (a : ℂ) = (((virU ((s : ℂ) ^ 2) (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
  have hV : virV (s : ℂ) (a : ℂ) = ((s * (virU ((s : ℂ) ^ 2) (a : ℂ)).re : ℝ) : ℂ) := by
    rw [virV_eq_mul_virU]; conv_lhs => rw [hUre]
    push_cast; ring
  have hvpos : 0 < s * (virU ((s : ℂ) ^ 2) (a : ℂ)).re := mul_pos hs0 h2
  refine ⟨s * (virU ((s : ℂ) ^ 2) (a : ℂ)).re, hvpos, hV, ?_⟩
  have hre : (virV (s : ℂ) (a : ℂ)).re = s * (virU ((s : ℂ) ^ 2) (a : ℂ)).re := by rw [hV, Complex.ofReal_re]
  have := h3 (by rw [hre]; exact hvpos.le)
  rw [hre] at this
  exact this

/-- **Real-edge identification**: `ampB0(s; a) = B0raw(s; a)` for real `a` and real `0 < s`, both small.  Class: proved. -/
theorem ampB0_eq_B0raw_real : ∃ r : ℝ, 0 < r ∧ ∀ s a : ℝ, |a| < r → 0 < s → s < r →
    ampB0 (s : ℂ) (a : ℂ) = B0raw (s : ℂ) (a : ℂ) := by
  obtain ⟨r₁, δ₁, C₁, L₁, hr₁, hδ₁, -, hC₁, hL₁, hroot⟩ := regRoot_lip
  obtain ⟨ε₁, Ls, hε₁, hLs0, hσlip⟩ := exists_sigmaHol_lip
  obtain ⟨ρ, hρ, hreal⟩ := virV_real_pos
  refine ⟨min (min r₁ ε₁) ρ, lt_min (lt_min hr₁ hε₁) hρ, fun s a ha hs0 hsr => ?_⟩
  have hsr₁ : s < r₁ := hsr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsρ : s < ρ := hsr.trans_le (min_le_right _ _)
  have har₁ : |a| < r₁ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have haε : |a| < ε₁ := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have haρ : |a| < ρ := ha.trans_le (min_le_right _ _)
  have hsn : ‖(s : ℂ)‖ < r₁ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hsr₁
  have han : ‖(a : ℂ)‖ < r₁ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact har₁
  obtain ⟨v, hv, hV, hθ⟩ := hreal s a (by rw [abs_of_pos hs0]; exact hsρ) haρ hs0
  obtain ⟨h1, h2, -, -, h5, -, -⟩ := hroot 0 le_rfl hδ₁ (s : ℂ) (a : ℂ) hsn han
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
    rw [hcw]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg hs0 hqim
  have hw_arg : w.arg ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    have him : (starRingEnd ℂ w).im = -w.im := Complex.conj_im w
    linarith [this.2]
  -- `conj (w^{-1/2}) = s^{-1/2} * R_0`
  have hcpow : starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) = (s : ℂ) ^ (-(1 / 2 : ℂ)) * regR 0 (s : ℂ) (a : ℂ) := by
    have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      rw [map_neg, map_div₀, map_one, map_ofNat]
    have h := Complex.cpow_conj w (-(1 / 2 : ℂ)) hw_arg
    rw [h12] at h
    rw [h, Complex.conj_conj, hcw]
    unfold regR
    have harg1 : (regQ 0 (s : ℂ) (a : ℂ)).arg < 0 := Complex.arg_neg_iff.mpr hqim
    have hargs : ((s : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hs0.le
    exact Complex.mul_cpow ⟨by linarith [Complex.neg_pi_lt_arg (regQ 0 (s : ℂ) (a : ℂ))] , by
      rw [hargs]; linarith [Real.pi_pos]⟩ _
  have hsq : (s : ℂ) ^ (-(1 / 2 : ℂ)) * ((√s : ℝ) : ℂ) = 1 := by
    rw [Complex.cpow_neg, ← b0_ofReal_cpow_half hs0.le]
    exact inv_mul_cancel₀ (by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')]; exact Complex.exp_ne_zero _)
  have hR : regR 0 (s : ℂ) (a : ℂ) = starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) * ((√s : ℝ) : ℂ) := by
    rw [hcpow, mul_assoc, mul_comm (regR 0 (s : ℂ) (a : ℂ)), ← mul_assoc, hsq, one_mul]
  rw [B0raw_eq_of_edge hs0 hv hV hθ]
  unfold ampB0 smoothAmp0
  rw [hV, Complex.conj_ofReal, hR, map_mul, map_mul]
  have e : -(Complex.I * virPsi 0 (a : ℂ) * (s : ℂ)) = -(Complex.I * (s : ℂ) * virPsi 0 (a : ℂ)) := by ring
  rw [e, ← hw]
  simp only [map_mul]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB0_eq_B0raw_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB0_eq_B0raw_real

/-- Identity theorem on a convex open set: a holomorphic function vanishing on an open set meeting `U` vanishes on `U`. -/
lemma zero_on_convex_of_open_overlap {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hf : DifferentiableOn ℂ f U) (hV : IsOpen V) {z₀ : ℂ} (h₀U : z₀ ∈ U) (h₀V : z₀ ∈ V)
    (hz : ∀ z ∈ V, f z = 0) : ∀ z ∈ U, f z = 0 := by
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hev : f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hV.mem_nhds h₀V] with z hzV using hz z hzV
  exact fun z hzU => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected h₀U hev hzU

/-- **Holomorphic identification** for real `a`: `ampB0(s; a) = B0raw(s; a)` for all complex `0 < ‖s‖ < r`.  Class: proved. -/
theorem ampB0_eq_B0raw : ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r → ∀ s : ℂ, ‖s‖ < r → s ≠ 0 →
    ampB0 s (a : ℂ) = B0raw s (a : ℂ) := by
  obtain ⟨r₁, hr₁, h₁⟩ := ampB0_eq_B0raw_real
  obtain ⟨r₂, hr₂, h₂⟩ := B0raw_diffAt_s
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0_smooth
  set r : ℝ := min (min r₁ r₂) r₃ with hr
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
  refine ⟨r, hrpos, fun a ha => ?_⟩
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrr₃ : r ≤ r₃ := min_le_right _ _
  have haC : ‖(a : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  -- the difference is holomorphic on the punctured disc
  set f : ℂ → ℂ := fun s => ampB0 s (a : ℂ) - B0raw s (a : ℂ) with hf
  have hfd : DifferentiableOn ℂ f (ball (0 : ℂ) r ∩ {s : ℂ | s ≠ 0}) := by
    intro s hs
    have hsr : ‖s‖ < r := mem_ball_zero_iff.mp hs.1
    have hA := (h₃ s (a : ℂ) (hsr.trans_le hrr₃) (haC.trans_le hrr₃)).2
    have hAd : DifferentiableAt ℂ (fun t : ℂ => ampB0 t (a : ℂ)) s := by
      have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB0 p.1 p.2) (s, (a : ℂ)) := hA.differentiableAt (by simp)
      have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s := differentiableAt_id.prodMk (differentiableAt_const _)
      exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => ampB0 p.1 p.2) (f := fun t : ℂ => (t, (a : ℂ))) s hd hi
    exact (hAd.sub (h₂ s (a : ℂ) (hsr.trans_le hrr₂) (haC.trans_le hrr₂) hs.2)).differentiableWithinAt
  -- convex pieces of the punctured disc
  have hdisc : ∀ P : ℂ → Prop, (∀ s, P s → s ≠ 0) → IsOpen {s : ℂ | P s} →
      DifferentiableOn ℂ f (ball (0 : ℂ) r ∩ {s : ℂ | P s}) := fun P hP _ =>
    hfd.mono (fun s hs => ⟨hs.1, hP s hs.2⟩)
  -- the four open half planes
  have hReP : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hReM : IsOpen {s : ℂ | s.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hImP : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have hImM : IsOpen {s : ℂ | s.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hcReP : Convex ℝ {s : ℂ | 0 < s.re} := convex_halfSpace_re_gt 0
  have hcReM : Convex ℝ {s : ℂ | s.re < 0} := convex_halfSpace_re_lt 0
  have hcImP : Convex ℝ {s : ℂ | 0 < s.im} := convex_halfSpace_im_gt 0
  have hcImM : Convex ℝ {s : ℂ | s.im < 0} := convex_halfSpace_im_lt 0
  have hball : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  -- step 1: `Re s > 0`
  have h1 : ∀ s ∈ ball (0 : ℂ) r ∩ {s : ℂ | 0 < s.re}, f s = 0 := by
    have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) r ∩ {s : ℂ | 0 < s.re}) :=
      (hdisc _ (fun s hs => fun h => by rw [h] at hs; simp at hs) hReP).analyticOnNhd (hball.inter hReP)
    have hz₀ : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r ∩ {s : ℂ | 0 < s.re} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
      · simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith
    have hfreq : ∃ᶠ z in 𝓝[≠] ((r / 2 : ℝ) : ℂ), f z = 0 := by
      by_contra hcon
      rw [Filter.not_frequently] at hcon
      have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (r / 2 : ℝ)) (𝓝[≠] ((r / 2 : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact fun h => hx (Complex.ofReal_injective h)
      have h1' := hmap.eventually hcon
      have h2' : ∀ᶠ x : ℝ in 𝓝[≠] (r / 2 : ℝ), f (x : ℂ) = 0 := by
        have hnb : Ioo (0 : ℝ) r ∈ 𝓝 (r / 2 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hnb] with x hx
        simp only [hf, sub_eq_zero]
        exact h₁ x a (ha.trans_le hrr₁) hx.1 (hx.2.trans_le hrr₁)
      obtain ⟨x, hx1, hx2⟩ := (h1'.and h2').exists
      exact hx1 hx2
    exact fun s hs => han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      ((convex_ball (0 : ℂ) r).inter hcReP).isPreconnected hz₀ hfreq hs
  -- step 2: `Im s > 0`
  have h2 : ∀ s ∈ ball (0 : ℂ) r ∩ {s : ℂ | 0 < s.im}, f s = 0 := by
    have hz₀ : (((r / 2 : ℝ) : ℂ) + Complex.I * ((r / 4 : ℝ) : ℂ)) ∈ ball (0 : ℂ) r ∩ {s : ℂ | 0 < s.im} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        calc ‖((r / 2 : ℝ) : ℂ) + Complex.I * ((r / 4 : ℝ) : ℂ)‖ ≤ ‖((r / 2 : ℝ) : ℂ)‖ + ‖Complex.I * ((r / 4 : ℝ) : ℂ)‖ :=
              norm_add_le _ _
          _ = r / 2 + r / 4 := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < r / 2), abs_of_pos (by linarith : (0 : ℝ) < r / 4)]
          _ < r := by linarith
      · simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_mul, one_mul, zero_add]
        linarith
    have hzV : ∀ z ∈ ({s : ℂ | 0 < s.re} ∩ ball (0 : ℂ) r), f z = 0 := fun z hz => h1 z ⟨hz.2, hz.1⟩
    have hz₀' : (((r / 2 : ℝ) : ℂ) + Complex.I * ((r / 4 : ℝ) : ℂ)) ∈ {s : ℂ | 0 < s.re} ∩ ball (0 : ℂ) r :=
      ⟨by simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]; linarith, hz₀.1⟩
    exact zero_on_convex_of_open_overlap (hball.inter hImP) ((convex_ball (0 : ℂ) r).inter hcImP)
      (hdisc _ (fun s hs => fun h => by rw [h] at hs; simp at hs) hImP) (hReP.inter hball) hz₀ hz₀' hzV
  -- step 3: `Im s < 0`
  have h3 : ∀ s ∈ ball (0 : ℂ) r ∩ {s : ℂ | s.im < 0}, f s = 0 := by
    have hz₀ : (((r / 2 : ℝ) : ℂ) - Complex.I * ((r / 4 : ℝ) : ℂ)) ∈ ball (0 : ℂ) r ∩ {s : ℂ | s.im < 0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        calc ‖((r / 2 : ℝ) : ℂ) - Complex.I * ((r / 4 : ℝ) : ℂ)‖ ≤ ‖((r / 2 : ℝ) : ℂ)‖ + ‖Complex.I * ((r / 4 : ℝ) : ℂ)‖ :=
              norm_sub_le _ _
          _ = r / 2 + r / 4 := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < r / 2), abs_of_pos (by linarith : (0 : ℝ) < r / 4)]
          _ < r := by linarith
      · simp only [mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
        linarith
    have hzV : ∀ z ∈ ({s : ℂ | 0 < s.re} ∩ ball (0 : ℂ) r), f z = 0 := fun z hz => h1 z ⟨hz.2, hz.1⟩
    have hz₀' : (((r / 2 : ℝ) : ℂ) - Complex.I * ((r / 4 : ℝ) : ℂ)) ∈ {s : ℂ | 0 < s.re} ∩ ball (0 : ℂ) r :=
      ⟨by simp only [mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, zero_mul, mul_zero, sub_zero]; linarith, hz₀.1⟩
    exact zero_on_convex_of_open_overlap (hball.inter hImM) ((convex_ball (0 : ℂ) r).inter hcImM)
      (hdisc _ (fun s hs => fun h => by rw [h] at hs; simp at hs) hImM) (hReP.inter hball) hz₀ hz₀' hzV
  -- step 4: `Re s < 0`
  have h4 : ∀ s ∈ ball (0 : ℂ) r ∩ {s : ℂ | s.re < 0}, f s = 0 := by
    have hz₀ : (-((r / 2 : ℝ) : ℂ) + Complex.I * ((r / 4 : ℝ) : ℂ)) ∈ ball (0 : ℂ) r ∩ {s : ℂ | s.re < 0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        calc ‖-((r / 2 : ℝ) : ℂ) + Complex.I * ((r / 4 : ℝ) : ℂ)‖ ≤ ‖-((r / 2 : ℝ) : ℂ)‖ + ‖Complex.I * ((r / 4 : ℝ) : ℂ)‖ :=
              norm_add_le _ _
          _ = r / 2 + r / 4 := by
              rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < r / 2), abs_of_pos (by linarith : (0 : ℝ) < r / 4)]
          _ < r := by linarith
      · simp only [mem_ofPred_eq, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        linarith
    have hzV : ∀ z ∈ ({s : ℂ | 0 < s.im} ∩ ball (0 : ℂ) r), f z = 0 := fun z hz => h2 z ⟨hz.2, hz.1⟩
    have hz₀' : (-((r / 2 : ℝ) : ℂ) + Complex.I * ((r / 4 : ℝ) : ℂ)) ∈ {s : ℂ | 0 < s.im} ∩ ball (0 : ℂ) r :=
      ⟨by simp only [mem_ofPred_eq, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, neg_zero, zero_add]; linarith, hz₀.1⟩
    exact zero_on_convex_of_open_overlap (hball.inter hReM) ((convex_ball (0 : ℂ) r).inter hcReM)
      (hdisc _ (fun s hs => fun h => by rw [h] at hs; simp at hs) hReM) (hImP.inter hball) hz₀ hz₀' hzV
  intro s hs hs0
  have hsb : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs
  have : f s = 0 := by
    by_cases hre : 0 < s.re
    · exact h1 s ⟨hsb, hre⟩
    by_cases hre' : s.re < 0
    · exact h4 s ⟨hsb, hre'⟩
    have hre0 : s.re = 0 := le_antisymm (not_lt.mp hre) (not_lt.mp hre')
    have him : s.im ≠ 0 := fun h => hs0 (Complex.ext hre0 h)
    rcases lt_or_gt_of_ne him with h | h
    · exact h3 s ⟨hsb, h⟩
    · exact h2 s ⟨hsb, h⟩
  exact sub_eq_zero.mp this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB0_eq_B0raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB0_eq_B0raw

/-- **`B_0 = ampB0`** on a disc, for real `a` (the removable singularity `s = 0` included).  Class: proved. -/
theorem B0_eq_ampB0 : ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r → ∀ s : ℂ, ‖s‖ < r → B0 s (a : ℂ) = ampB0 s (a : ℂ) := by
  obtain ⟨r₁, hr₁, h₁⟩ := ampB0_eq_B0raw
  obtain ⟨r₃, C₃, hr₃, hC₃, h₃⟩ := ampB0_smooth
  set r : ℝ := min r₁ r₃ with hr
  have hrpos : 0 < r := lt_min hr₁ hr₃
  refine ⟨r, hrpos, fun a ha s hs => ?_⟩
  have haC : ‖(a : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  by_cases hs0 : s = 0
  · subst hs0
    have hcont : ContinuousAt (fun t : ℂ => ampB0 t (a : ℂ)) 0 := by
      have hd := (h₃ 0 (a : ℂ) (by simpa using hrpos.trans_le (min_le_right _ _))
        (haC.trans_le (min_le_right _ _))).2
      have hi : ContinuousAt (fun t : ℂ => (t, (a : ℂ))) 0 := (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp (g := fun p : ℂ × ℂ => ampB0 p.1 p.2) (f := fun t : ℂ => (t, (a : ℂ))) (x := 0)
        hd.continuousAt hi
    have hlim : Tendsto (fun s' : ℂ => B0raw s' (a : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 (ampB0 0 (a : ℂ))) := by
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hrpos), self_mem_nhdsWithin] with t ht ht0
      exact h₁ a (ha.trans_le (min_le_left _ _)) t ((mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)) ht0
    simp only [B0, ↓reduceIte]
    exact hlim.limUnder_eq
  · simp only [B0, hs0, ↓reduceIte]
    exact (h₁ a (ha.trans_le (min_le_left _ _)) s (hs.trans_le (min_le_left _ _)) hs0).symm

/-- `B0ev(q; a) = evenPart (ampB0 · a) q` on `‖q‖ < r²` (real `a`).  Class: proved. -/
theorem B0ev_eq_evenPart : ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r → ∀ q : ℂ, ‖q‖ < r ^ 2 →
    B0ev q (a : ℂ) = evenPart (fun s => ampB0 s (a : ℂ)) q := by
  obtain ⟨r, hr, h⟩ := B0_eq_ampB0
  refine ⟨r, hr, fun a ha q hq => ?_⟩
  have hqb : q ∈ ball (0 : ℂ) (r ^ 2) := mem_ball_zero_iff.mpr hq
  have hw := norm_cpow_inv_two_lt hr.le hqb
  have hw' : ‖q ^ (2⁻¹ : ℂ)‖ < r := mem_ball_zero_iff.mp hw
  have hw'' : ‖-(q ^ (2⁻¹ : ℂ))‖ < r := by rwa [norm_neg]
  unfold B0ev evenPart evenKernel
  rw [show (1 / 2 : ℂ) = 2⁻¹ by norm_num, h a ha _ hw', h a ha _ hw'']

/-- **The odd part of the limit amplitude vanishes at the saddle**: for real `a < 0` small, `ampB0(-s_*; a) = ampB0(s_*; a)`,
`s_* = √(-a)`, hence `oddPartI (ampB0 · a) (-a) = 0`.  Class: proved. -/
theorem ampB0_oddPartI_saddle : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, a < 0 → |a| < ε →
    ampB0 (-((√(-a) : ℝ) : ℂ)) (a : ℂ) = ampB0 ((√(-a) : ℝ) : ℂ) (a : ℂ) ∧
    oddPartI (fun s => ampB0 s (a : ℂ)) (-(a : ℂ)) = 0 := by
  obtain ⟨r, hr, h⟩ := ampB0_eq_B0raw
  obtain ⟨ε₀, hε₀, hsad⟩ := Metric.eventually_nhds_iff.mp saddle_data
  refine ⟨min (min ε₀ (r ^ 2)) r, lt_min (lt_min hε₀ (by positivity)) hr, fun a ha0 ha => ?_⟩
  have haε : dist a 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero]; exact ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have har2 : |a| < r ^ 2 := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have har : |a| < r := ha.trans_le (min_le_right _ _)
  have hs0 : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hsr : ‖((√(-a) : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have : -a < r ^ 2 := by rw [abs_of_neg ha0] at har2; exact har2
    calc √(-a) < √(r ^ 2) := Real.sqrt_lt_sqrt (by linarith) this
      _ = r := Real.sqrt_sq hr.le
  obtain ⟨v, hv, hV, hθ, hexp, -⟩ := hsad haε ha0
  have hsne : ((√(-a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hbneg := B0raw_neg_eq ((√(-a) : ℝ) : ℂ) (a : ℂ)
  rw [hV, hexp, Complex.exp_neg, hexp, inv_one, mul_one, mul_one] at hbneg
  have hneg : ampB0 (-((√(-a) : ℝ) : ℂ)) (a : ℂ) = ampB0 ((√(-a) : ℝ) : ℂ) (a : ℂ) := by
    rw [h a har _ (by rwa [norm_neg]) (neg_ne_zero.mpr hsne), h a har _ hsr hsne]
    exact hbneg
  refine ⟨hneg, ?_⟩
  have hq : -(a : ℂ) = (((√(-a) : ℝ) : ℂ)) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  unfold oddPartI
  rw [hq, oddPart_sq, oddKernel_of_ne _ hsne, hneg, sub_self, zero_div, mul_zero]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0_eq_ampB0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0_eq_ampB0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_eq_evenPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_eq_evenPart

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB0_oddPartI_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB0_oddPartI_saddle

end FormalResearch.ModularBootstrap.FiveTerm
