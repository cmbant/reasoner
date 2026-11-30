module

public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityAtt
public import FormalResearch.ModularBootstrap.Rigidity.AiryRigidity

/-!
# Theorem R, `(R2)` and `(R3)` for common sources, in the chart variable

Generic Hurwitz tools for a family `F n` converging locally uniformly to `phiStar` on `ℂ`, specialised in
`rig_R2_src`, `rig_R3_src` to the chart blow-up `F n = psiS (psiTildeSrc C.src) (c n) (g n)` of `bl:norm`.
Variable: `s` with `u = -β s` and `uAiry (c, t) = u`, so the affine map `tScale c s = c (ξ_* + c^{-2/3} s)²/3`
is the `t`-location of the Airy coordinate `-β s`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open Crossing WeightAxioms ConcreteBootstrap PoissonJensen TipFront FixedWeightTip
open FormalResearch.ModularBootstrap FormalResearch.ArgPrinciple FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Blowup FormalResearch.SignUncertainty

/-- `phiStar` does not vanish identically near any point (copy of a private lemma of `AiryRigidity`). -/
private lemma phiStar_not_eventually_zero' (z₀ : ℂ) : ¬ ∀ᶠ z in 𝓝 z₀, phiStar z = 0 := fun h => by
  obtain ⟨w, hw⟩ := phiStar_ne_zero
  exact hw ((differentiable_phiStar.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z₀) h (mem_univ w))

/-- Local uniform convergence to `phiStar` keeps the family zero-free on a compact set avoiding the zeros of `phiStar`. -/
lemma eventually_ne_zero_of_compact {F : ℕ → ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F phiStar atTop univ)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ z ∈ K, phiStar z ≠ 0) :
    ∀ᶠ n in atTop, ∀ z ∈ K, F n z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun n z hz => absurd hz (notMem_empty z)
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne
    (continuous_norm.comp differentiable_phiStar.continuous).continuousOn
  have hδ : 0 < ‖phiStar z0‖ := norm_pos_iff.mpr (hK0 z0 hz0)
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hF K (subset_univ K) hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU _ hδ] with n hn z hz hFz
  have hm : ‖phiStar z0‖ ≤ ‖phiStar z‖ := hmin hz
  have h := hn z hz
  rw [hFz, dist_zero_right] at h
  linarith

/-- Hurwitz at a zero `c0` of `phiStar`: for small `r`, eventually `F n` has the same number of zeros in
`ball c0 r` (with multiplicity) as `phiStar`, and no zeros on the circle. -/
lemma zeroCount_eventually_of_node {F : ℕ → ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F phiStar atTop univ)
    (hFd : ∀ R : ℝ, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (ball (0 : ℂ) R))
    {c0 : ℂ} (_hc0 : phiStar c0 = 0) :
    ∃ ρ > 0, ∀ r, 0 < r → r < ρ → ∀ᶠ n in atTop,
      zeroCount (F n) c0 r = analyticOrderNatAt phiStar c0 ∧ ∀ z ∈ sphere c0 r, F n z ≠ 0 := by
  have hcU : c0 ∈ ball (0 : ℂ) (‖c0‖ + 1) := by
    rw [mem_ball, dist_zero_right]; linarith
  obtain ⟨ρ, hρ, hρU, hρne⟩ := exists_punctured_disc differentiable_phiStar.differentiableOn isOpen_ball
    hcU (phiStar_not_eventually_zero' c0)
  refine ⟨ρ, hρ, fun r hr hrρ => ?_⟩
  have hΦU : TendstoLocallyUniformlyOn F phiStar atTop (ball (0 : ℂ) (‖c0‖ + 1)) :=
    hF.mono (subset_univ _)
  have hsph : ∀ z ∈ sphere c0 r, phiStar z ≠ 0 := fun z hz =>
    hρne z (by rw [mem_sphere.mp hz]; exact hr) (by rw [mem_sphere.mp hz]; exact hrρ)
  have hzc := hurwitz_zeroCount isOpen_ball hΦU (hFd (‖c0‖ + 1)) differentiable_phiStar.differentiableOn
    hr hrρ hρU hsph
  have hcnt : zeroCount phiStar c0 r = analyticOrderNatAt phiStar c0 :=
    zeroCount_eq_orderNat (differentiable_phiStar.differentiableOn.mono hρU) hr hrρ hrρ hρne
  filter_upwards [hzc] with n hn
  exact ⟨by rw [hn.2, hcnt], hn.1⟩

/-- A nonzero zero count forces a zero in the disc. -/
lemma exists_zero_of_zeroCount_ne_zero {f : ℂ → ℂ} {c : ℂ} {R r : ℝ}
    (_hf : DifferentiableOn ℂ f (ball c R)) (_hr : 0 < r) (_hrR : r < R)
    (hcnt : zeroCount f c r ≠ 0) : ∃ z ∈ ball c r, f z = 0 := by
  by_contra hcon
  push Not at hcon
  apply hcnt
  unfold zeroCount
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro z hz
  have hfz : f z ≠ 0 := hcon z hz
  unfold analyticOrderNatAt
  rw [analyticOrderAt_eq_zero.mpr (Or.inr hfz)]
  rfl

/-- `analyticOrderNatAt g z ≤ zeroCount g c r` for `z` in the disc (copy of a private lemma of `AiryRigidity`). -/
lemma analyticOrderNatAt_le_zeroCount' {g : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hg : DifferentiableOn ℂ g (ball c R)) (hr : 0 < r) (hrR : r < R)
    (hsph : ∀ z ∈ sphere c r, g z ≠ 0) {z : ℂ} (hz : z ∈ ball c r) :
    analyticOrderNatAt g z ≤ zeroCount g c r := by
  obtain ⟨hw, hgw⟩ := exists_nonzero_of_sphere hr hrR hsph
  have hfin := support_orderNat_finite hg hw hgw hrR
  have h1 : zeroCount g c r = ∑ w ∈ hfin.toFinset, analyticOrderNatAt g w := by
    unfold zeroCount; rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
  by_cases hord : analyticOrderNatAt g z = 0
  · rw [hord]; exact Nat.zero_le _
  · rw [h1]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hfin.mem_toFinset.mpr ⟨hz, hord⟩)

/-- `ball c 1 ⊆ ball 0 (‖c‖ + 2)`. -/
lemma ball_one_subset_ball_zero (c : ℂ) : ball c 1 ⊆ ball (0 : ℂ) (‖c‖ + 2) := by
  intro z hz
  rw [mem_ball] at hz ⊢
  have := dist_triangle z c 0
  simp only [dist_zero_right] at this ⊢
  linarith

/-- Holomorphy of the chart blow-up `psiS` of `bl:norm` on every fixed disc, eventually in `n`. -/
lemma psiS_differentiableOn_ball (C : CommonSource) (Q : LemmaQSrcData C) {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n)) (R : ℝ) :
    ∀ᶠ n in atTop, DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (ball (0 : ℂ) R) := by
  obtain ⟨c₀, hc₀, -, han⟩ := psiTildeSrc_analyticOnNhd C
  have hchart : ∀ᶠ n in atTop, betaTip * R ≤ chartAC Q.r_1 (c n) ^ 2 :=
    ((tendsto_chartAC_sq Q.hr1_pos).comp hc).eventually (eventually_ge_atTop _)
  filter_upwards [hc.eventually (eventually_ge_atTop c₀), hwf, hchart] with n hcn hn hch
  obtain ⟨T, -, hT⟩ := hn
  have hcpos : 0 < c n := lt_of_lt_of_le hc₀ hcn
  have hpsi : DifferentiableOn ℂ (psiTildeSrc C.src (c n) (g n)) (psiDom (c n)) :=
    (han hcn hT.1).differentiableOn
  have hmaps : MapsTo (fun s : ℂ => -((betaTip : ℝ) : ℂ) * s) (ball (0 : ℂ) R) (psiDom (c n)) := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    apply closedBall_chartAC_subset_psiDom Q.hr1_pos hcpos
    rw [mem_closedBall_zero_iff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg betaTip_pos.le]
    nlinarith [betaTip_pos]
  have hlin : DifferentiableOn ℂ (fun s : ℂ => -((betaTip : ℝ) : ℂ) * s) (ball (0 : ℂ) R) :=
    ((differentiable_const _).mul differentiable_id).differentiableOn
  exact (hpsi.comp hlin hmaps).const_mul ((betaTip : ℝ) : ℂ)

/-- On the annulus-free disc: `phiStar` has no zero in `closedBall (sNode k) r0` other than `sNode k`, for small `r0`. -/
lemma sNode_le_of_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : sNode i ≤ sNode j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (sNode_strictAnti_airyZero hi h).le

lemma phiStar_node_isolated {k : ℕ} (hk : 2 ≤ k) :
    ∃ r0 > 0, ∀ z : ℂ, dist z (sNode k : ℂ) ≤ r0 → phiStar z = 0 → z = (sNode k : ℂ) := by
  have h1 : sNode (k - 1) < sNode k := sNode_strictAnti_airyZero (by omega) (by omega)
  have h2 : sNode k < sNode (k + 1) := sNode_strictAnti_airyZero (by omega) (by omega)
  set r0 : ℝ := min (sNode k - sNode (k - 1)) (sNode (k + 1) - sNode k) / 4 with hr0
  have hr0pos : 0 < r0 := by
    rw [hr0]; apply div_pos _ (by norm_num); exact lt_min (by linarith) (by linarith)
  refine ⟨r0, hr0pos, fun z hz hφ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := (phiStar_eq_zero_iff z).mp hφ
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
  have hmin1 : min (sNode k - sNode (k - 1)) (sNode (k + 1) - sNode k) ≤ sNode k - sNode (k - 1) :=
    min_le_left _ _
  have hmin2 : min (sNode k - sNode (k - 1)) (sNode (k + 1) - sNode k) ≤ sNode (k + 1) - sNode k :=
    min_le_right _ _
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · have hle : sNode j ≤ sNode (k - 1) := sNode_le_of_le hj (by omega)
    have := (abs_le.mp hz).1
    have hpos : 0 < min (sNode k - sNode (k - 1)) (sNode (k + 1) - sNode k) :=
      lt_min (by linarith) (by linarith)
    simp only [hr0] at this
    linarith
  · rfl
  · have hle : sNode (k + 1) ≤ sNode j := sNode_le_of_le (by omega) (by omega)
    have := (abs_le.mp hz).2
    have hpos : 0 < min (sNode k - sNode (k - 1)) (sNode (k + 1) - sNode k) :=
      lt_min (by linarith) (by linarith)
    simp only [hr0] at this
    linarith

/-- Zeros of the family in a small disc around a node `sNode k` (`k ≥ 2`) converge to the node. -/
lemma zeros_tendsto_node {F : ℕ → ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F phiStar atTop univ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ r0 > 0, ∀ z : ℕ → ℂ, (∀ᶠ n in atTop, dist (z n) (sNode k : ℂ) ≤ r0 ∧ F n (z n) = 0) →
      Tendsto z atTop (𝓝 (sNode k : ℂ)) := by
  obtain ⟨r0, hr0, hiso⟩ := phiStar_node_isolated hk
  refine ⟨r0, hr0, fun z hz => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hKc : IsCompact (closedBall (sNode k : ℂ) r0 \ ball (sNode k : ℂ) ε) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hK0 : ∀ w ∈ closedBall (sNode k : ℂ) r0 \ ball (sNode k : ℂ) ε, phiStar w ≠ 0 := by
    intro w hw hφ
    have hw1 : dist w (sNode k : ℂ) ≤ r0 := mem_closedBall.mp hw.1
    have hw2 : ¬ dist w (sNode k : ℂ) < ε := fun h => hw.2 (mem_ball.mpr h)
    exact hw2 (by rw [hiso w hw1 hφ, dist_self]; exact hε)
  filter_upwards [eventually_ne_zero_of_compact hF hKc hK0, hz] with n hn1 hn2
  by_contra hcon
  push Not at hcon
  exact hn1 (z n) ⟨mem_closedBall.mpr hn2.1, fun h => absurd (mem_ball.mp h) (not_lt.mpr hcon)⟩ hn2.2

/-- The spacing identity: `(tScale c s - ξ̄ c)/c^{1/3} = (2ξ_*/3) s + s²/(3 c^{2/3})`. -/
lemma tScale_spacing_identity {c : ℝ} (hc : 0 < c) (s : ℂ) :
    (tScale c s - ((xiBar * c : ℝ) : ℂ)) / (((c ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) =
      ((2 * xiStar / 3 : ℝ) : ℂ) * s + s ^ 2 / ((3 * ((c ^ ((1 : ℝ) / 3)) ^ 2 : ℝ)) : ℂ) := by
  set a : ℝ := c ^ ((1 : ℝ) / 3) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc _
  have hc3 : c = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hε : c ^ (-(2 / 3 : ℝ)) = (a ^ 2)⁻¹ := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le]
    norm_num
  unfold tScale xiBar
  rw [hε, hc3]
  have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  push_cast
  field_simp
  ring

/-- `2ξ_*/3 · sNode k = (|a_k|/|a_1|) A_opt`. -/
lemma two_thirds_xiStar_sNode (k : ℕ) :
    (2 * xiStar / 3) * sNode k = (|airyZero k| / |airyZero 1|) * Aopt := by
  unfold sNode Aopt cStar
  have h1 : (0 : ℝ) < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  field_simp [betaTip_pos.ne', xiStar_pos.ne']

/-- **`(R2)` in the chart variable, `CommonSource`** (`rigidity.tex`, Theorem R (R2)).  Under `Att` for the
weakly feasible tests `g_n` at `c_n → ∞`, with the chart datum `Q`:
* `L¹` convergence of the chart blow-up `psiS (psiTildeSrc C.src) c_n g_n`, restricted to the chart window
  `|u| ≤ chartAC(c_n)²` (`u = -β s`), to `Φ_* = phiStar`;
* no escaping mass: for each `ε`, a fixed `R` with the window mass outside `|s| > R` below `ε` eventually;
* `γ_n → 0`.
Scope: the mass of the chart blow-up outside the chart window is not controlled here (`bl:norm` gives the window
clauses; the full-line clause of the paper needs the source functional of the affine variable, see the report). -/
theorem rig_R2_src (C : CommonSource) (Q : LemmaQSrcData C)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt)) :
    Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC Q.r_1 (c n) ^ 2 / betaTip)) (chartAC Q.r_1 (c n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiS (psiTildeSrc C.src) (c n) (g n) (s : ℂ)) s - phiStar (s : ℂ)‖)
      atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC Q.r_1 (c n) ^ 2 / betaTip)) (chartAC Q.r_1 (c n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiS (psiTildeSrc C.src) (c n) (g n) (s : ℂ)) s‖ < ε) ∧
    Tendsto (fun n => C.src.gVac (c n / 12) (g n) / (2 * π * C.src.cardyNorm (c n / 12) (g n)))
      atTop (𝓝 0) := by
  have hγ := (rig_R1_src C hc hwf hAtt).2.2.2
  obtain ⟨Q', -⟩ : Nonempty (LemmaQSrcData C) := ⟨Q⟩
  have hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (leastThreshold (g n)) 0 (g n) := by
    filter_upwards [hwf, hc.eventually (eventually_ge_atTop (12 * C.a₀))] with n hn hcn
    obtain ⟨T, -, hT⟩ := hn
    exact isSlackFeasible_zero_of_isWeaklyFeasible C hcn (isWeaklyFeasible_leastThreshold C hT)
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop,
      (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi :=
    ⟨Aopt + 1, hAtt.eventually (gt_mem_nhds (lt_add_one Aopt)) |>.mono fun n h => h.le⟩
  have hbl := airy_blnorm_s_src C Q (c' := c) (T := fun n => leastThreshold (g n)) (η := fun _ => 0)
    (g := g) hc tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hsf hS
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ -cStar * airyZero 1 + ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hAtt ε hε] with n hn
    rw [Real.dist_eq] at hn
    have hA : -cStar * airyZero 1 = Aopt := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    rw [hA]
    linarith [(abs_lt.mp hn).2]
  obtain ⟨-, hup'⟩ := hbl
  obtain ⟨-, -, -, -, hL1, -, htail⟩ := hup' hup
  refine ⟨?_, htail, hγ⟩
  simpa only [normProfileS_airyExtremal_eq_phiStar] using hL1

/-- **`(R3)` in the chart variable, `CommonSource`** (`rigidity.tex`, Theorem R (R3)), for the chart blow-up
`Φ_n = psiS (psiTildeSrc C.src) c_n g_n` of `bl:norm` under `Att`, with `s` the chart variable (`u = -β s`).
A zero `s` of `Φ_n` at scale `c_n` is the Airy location `t` with `uAiry c_n t = -β s`, and `tScale c_n s` is that `t`.
(i) near `s₁`: for small `r`, eventually `Φ_n` has exactly one zero in `ball s₁ r`, counted with multiplicity, and
it is simple; (ii) for `k ≥ 2`, `Φ_n` has exactly two zeros in `ball (sNode k) r` (counted with multiplicity);
(iii) no zeros on a compact set avoiding all nodes; (iv) zeros near `sNode k` (`k ≥ 2`) have Airy locations with
`(t - ξ̄ c)/c^{1/3} → (|a_k|/|a_1|) A_opt`.
Not included: the reality of the zero near `s₁` (it needs a sign-change argument on the real axis, see the report). -/
theorem rig_R3_src (C : CommonSource) (Q : LemmaQSrcData C)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt)) :
    (∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (s1 : ℂ) r = 1 ∧
      ∃ z ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z = 0 ∧
        analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 1 ∧
        ∀ w ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) w = 0 → w = z) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (sNode k : ℂ) r = 2) ∧
    (∀ K : Set ℂ, IsCompact K → (∀ k : ℕ, 1 ≤ k → (sNode k : ℂ) ∉ K) → ∀ᶠ n in atTop,
      ∀ z ∈ K, psiS (psiTildeSrc C.src) (c n) (g n) z ≠ 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ z : ℕ → ℂ,
      (∀ᶠ n in atTop, dist (z n) (sNode k : ℂ) ≤ r0 ∧
        psiS (psiTildeSrc C.src) (c n) (g n) (z n) = 0) →
      Tendsto (fun n => (tScale (c n) (z n) - ((xiBar * c n : ℝ) : ℂ)) /
          (((c n) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) atTop
        (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ))) := by
  have hF : TendstoLocallyUniformlyOn (fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) phiStar
      atTop univ := (rig_R1_src C hc hwf hAtt).2.2.1
  have hFd : ∀ R : ℝ, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (ball (0 : ℂ) R) :=
    fun R => psiS_differentiableOn_ball C Q hc hwf R
  have hs1 : phiStar (s1 : ℂ) = 0 := (phiStar_eq_zero_iff _).mpr ⟨1, le_rfl, rfl⟩
  -- (i) the simple zero near `s₁`
  have part1 : ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (s1 : ℂ) r = 1 ∧
      ∃ z ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z = 0 ∧
        analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 1 ∧
        ∀ w ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) w = 0 → w = z := by
    obtain ⟨ρ, hρ, hcnt⟩ := zeroCount_eventually_of_node
      (F := fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) hF hFd hs1
    refine ⟨min (ρ / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun r hr hrle => ?_⟩
    have hrρ : r < ρ := lt_of_le_of_lt (hrle.trans (min_le_left _ _)) (by linarith)
    have hr1 : r < 1 := lt_of_le_of_lt (hrle.trans (min_le_right _ _)) (by norm_num)
    filter_upwards [hcnt r hr hrρ, hFd (‖(s1 : ℂ)‖ + 2)] with n hn hdn
    obtain ⟨hcount, hsph⟩ := hn
    have hord : analyticOrderNatAt phiStar (s1 : ℂ) = 1 := analyticOrderNatAt_phiStar_s1
    have hcount1 : zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (s1 : ℂ) r = 1 := by
      rw [hcount, hord]
    have hdn1 : DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (ball (s1 : ℂ) 1) :=
      hdn.mono (ball_one_subset_ball_zero _)
    have hsph' : ∀ z ∈ sphere (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z ≠ 0 := hsph
    refine ⟨hcount1, ?_⟩
    obtain ⟨z, hz, hfz⟩ := exists_zero_of_zeroCount_ne_zero hdn1 hr hr1 (by rw [hcount1]; exact one_ne_zero)
    obtain ⟨hw, hfw⟩ := exists_nonzero_of_sphere hr hr1 hsph'
    have hzR : z ∈ ball (s1 : ℂ) 1 := ball_subset_ball hr1.le hz
    have hord1 : analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 1 := by
      have hle := analyticOrderNatAt_le_zeroCount' hdn1 hr hr1 hsph' hz
      have hne := (orderNat_ne_zero_iff hdn1 hw hfw hzR).mpr hfz
      rw [hcount1] at hle
      omega
    refine ⟨z, hz, hfz, hord1, fun w hw' hfw' => ?_⟩
    exact (eq_of_zeroCount_eq_one hdn1 hr hr1 hsph' hcount1 hz hw' hfz hfw').symm
  -- (ii) two zeros near `sNode k`, `k ≥ 2`
  have part2 : ∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (sNode k : ℂ) r = 2 := by
    intro k hk
    have hnode : phiStar (sNode k : ℂ) = 0 := (phiStar_eq_zero_iff _).mpr ⟨k, by omega, rfl⟩
    obtain ⟨ρ, hρ, hcnt⟩ := zeroCount_eventually_of_node
      (F := fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) hF hFd hnode
    refine ⟨ρ / 2, by linarith, fun r hr hrle => ?_⟩
    filter_upwards [hcnt r hr (by linarith)] with n hn
    rw [hn.1, analyticOrderNatAt_phiStar_sNode hk]
  -- (iii) zero-free compacts away from the nodes
  have part3 : ∀ K : Set ℂ, IsCompact K → (∀ k : ℕ, 1 ≤ k → (sNode k : ℂ) ∉ K) → ∀ᶠ n in atTop,
      ∀ z ∈ K, psiS (psiTildeSrc C.src) (c n) (g n) z ≠ 0 := by
    intro K hK hKn
    refine eventually_ne_zero_of_compact (F := fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s)
      hF hK fun z hz hφ => ?_
    obtain ⟨k, hk, rfl⟩ := (phiStar_eq_zero_iff z).mp hφ
    exact hKn k hk hz
  -- (iv) spacing of the Airy locations of the zeros near `sNode k`
  have part4 : ∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ z : ℕ → ℂ,
      (∀ᶠ n in atTop, dist (z n) (sNode k : ℂ) ≤ r0 ∧
        psiS (psiTildeSrc C.src) (c n) (g n) (z n) = 0) →
      Tendsto (fun n => (tScale (c n) (z n) - ((xiBar * c n : ℝ) : ℂ)) /
          (((c n) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) atTop
        (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ)) := by
    intro k hk
    obtain ⟨r0, hr0, hlim⟩ := zeros_tendsto_node
      (F := fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) hF hk
    refine ⟨r0, hr0, fun z hz => ?_⟩
    have hzs := hlim z hz
    have ha : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp hc
    have hsq : Tendsto (fun n => (3 * ((c n) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ)) atTop atTop := by
      have h2 : Tendsto (fun n => ((c n) ^ ((1 : ℝ) / 3)) ^ 2) atTop atTop := by
        simpa only [sq] using ha.atTop_mul_atTop₀ ha
      exact h2.const_mul_atTop (by norm_num)
    have hinv : Tendsto (fun n => (((3 * ((c n) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ))⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsq
    have hinvC : Tendsto (fun n => ((3 * ((c n) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp hinv
      rw [Complex.ofReal_zero] at h
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, Complex.ofReal_inv]
    have hlimfun : Tendsto (fun n => ((2 * xiStar / 3 : ℝ) : ℂ) * z n + (z n) ^ 2 *
        ((3 * ((c n) ^ ((1 : ℝ) / 3)) ^ 2 : ℝ) : ℂ)⁻¹) atTop
        (𝓝 (((2 * xiStar / 3 : ℝ) : ℂ) * (sNode k : ℂ) + (sNode k : ℂ) ^ 2 * 0)) :=
      ((hzs.const_mul _).add ((hzs.pow 2).mul hinvC))
    rw [mul_zero, add_zero, ← Complex.ofReal_mul, two_thirds_xiStar_sNode k] at hlimfun
    refine hlimfun.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    rw [tScale_spacing_identity hn (z n)]
    push_cast
    ring
  exact ⟨part1, part2, part3, part4⟩

/-- `virasoroAC c ^ 2 → ∞`. -/
lemma virasoroAC_sq_tendsto : Tendsto (fun c : ℝ => virasoroAC c ^ 2) atTop atTop := by
  have h : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by have := virasoroBV_pos; positivity)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
  exact (virasoroAC_sq c hc).symm

/-- `psiS` is real on the real axis inside the chart window. -/
lemma psiS_im_real_axis (C : CommonSource) {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : TestClass C.src (c / 12) g) {x : ℝ} (hx : betaTip * |x| ≤ virasoroAC c ^ 2) :
    (psiS (psiTildeSrc C.src) c g (x : ℂ)).im = 0 := by
  have hu : |-betaTip * x| ≤ virasoroAC c ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos betaTip_pos]; exact hx
  have h := psiTildeSrc_im_ofReal C.src hc hg hu
  unfold psiS
  have e : -((betaTip : ℝ) : ℂ) * (x : ℂ) = ((-betaTip * x : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h]
  ring

/-- `z ∈ ball x0 r` with `x0` real implies `conj z ∈ ball x0 r`. -/
lemma conj_mem_ball_of_real {x0 r : ℝ} {z : ℂ} (hz : z ∈ ball (x0 : ℂ) r) :
    starRingEnd ℂ z ∈ ball (x0 : ℂ) r := by
  rw [mem_ball, Complex.dist_eq] at hz ⊢
  have e : starRingEnd ℂ z - (x0 : ℂ) = starRingEnd ℂ (z - (x0 : ℂ)) := by
    rw [map_sub, Complex.conj_ofReal]
  rw [e, Complex.norm_conj]
  exact hz

/-- Schwarz reflection on a disc centred at a real point: if `f` is holomorphic on `ball x0 R` and real on
its real diameter, then `f (conj z) = conj (f z)` on the disc (identity theorem). -/
lemma conj_symm_of_real_axis {f : ℂ → ℂ} {x0 R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball (x0 : ℂ) R))
    (hreal : ∀ x : ℝ, |x - x0| < R → (f (x : ℂ)).im = 0) :
    ∀ z ∈ ball (x0 : ℂ) R, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  let conjPhi : ℂ → ℂ := fun w => starRingEnd ℂ (f (starRingEnd ℂ w))
  have hS_open : IsOpen (ball (x0 : ℂ) R) := isOpen_ball
  have hconj : DifferentiableOn ℂ conjPhi (ball (x0 : ℂ) R) := fun w hw => by
    have hw' := conj_mem_ball_of_real hw
    have hd := (hf.differentiableAt (hS_open.mem_nhds hw')).conj_conj
    simp only [Complex.conj_conj] at hd
    exact hd.differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (x0 : ℂ), f w = conjPhi w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hV
    let δ : ℝ := min (r / 2) (R / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨((x0 + δ : ℝ) : ℂ), hVU ⟨hr_ball ?_, ?_⟩, ?_⟩
    · rw [mem_ball, Complex.dist_eq, show ((x0 + δ : ℝ) : ℂ) - (x0 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    · have hδR : |(x0 + δ) - x0| < R := by
        rw [show (x0 + δ) - x0 = δ by ring, abs_of_pos hδ_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hR)
      show f ((x0 + δ : ℝ) : ℂ) = starRingEnd ℂ (f (starRingEnd ℂ ((x0 + δ : ℝ) : ℂ)))
      rw [Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.mpr (hreal _ hδR)).symm
  have heq : EqOn f conjPhi (ball (x0 : ℂ) R) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (hf.analyticOnNhd hS_open) (hconj.analyticOnNhd hS_open) (convex_ball _ _).isPreconnected
      (mem_ball_self hR) hfreq
  intro z hz
  have h1 : f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := heq hz
  calc f (starRingEnd ℂ z) = starRingEnd ℂ (starRingEnd ℂ (f (starRingEnd ℂ z))) :=
        (Complex.conj_conj _).symm
    _ = starRingEnd ℂ (f z) := by rw [← h1]

/-- **`(R3)(i)` with reality**, in the chart variable: the unique simple zero near `s₁` is real. -/
theorem rig_R3_s1_real (C : CommonSource) (Q : LemmaQSrcData C)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt)) :
    ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (s1 : ℂ) r = 1 ∧
      ∃ z ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z = 0 ∧ z.im = 0 ∧
        analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 1 ∧
        ∀ w ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) w = 0 → w = z := by
  have hF : TendstoLocallyUniformlyOn (fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) phiStar
      atTop univ := (rig_R1_src C hc hwf hAtt).2.2.1
  have hFd : ∀ R : ℝ, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (ball (0 : ℂ) R) :=
    fun R => psiS_differentiableOn_ball C Q hc hwf R
  have hs1 : phiStar (s1 : ℂ) = 0 := (phiStar_eq_zero_iff _).mpr ⟨1, le_rfl, rfl⟩
  have hvir : ∀ᶠ n in atTop, betaTip * (|s1| + 1) ≤ virasoroAC (c n) ^ 2 :=
    (virasoroAC_sq_tendsto.comp hc).eventually (eventually_ge_atTop _)
  obtain ⟨ρ, hρ, hcnt⟩ := zeroCount_eventually_of_node
    (F := fun n (s : ℂ) => psiS (psiTildeSrc C.src) (c n) (g n) s) hF hFd hs1
  refine ⟨min (ρ / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun r hr hrle => ?_⟩
  have hrρ : r < ρ := lt_of_le_of_lt (hrle.trans (min_le_left _ _)) (by linarith)
  have hr1 : r < 1 := lt_of_le_of_lt (hrle.trans (min_le_right _ _)) (by norm_num)
  filter_upwards [hcnt r hr hrρ, hFd (‖(s1 : ℂ)‖ + 2), hwf, hc.eventually (eventually_gt_atTop 0), hvir]
    with n hn hdn hT hcpos hvn
  obtain ⟨hcount, hsph⟩ := hn
  obtain ⟨T, -, hTT⟩ := hT
  have hord : analyticOrderNatAt phiStar (s1 : ℂ) = 1 := analyticOrderNatAt_phiStar_s1
  have hcount1 : zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (s1 : ℂ) r = 1 := by
    rw [hcount, hord]
  have hdn1 : DifferentiableOn ℂ (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (ball (s1 : ℂ) 1) :=
    hdn.mono (ball_one_subset_ball_zero _)
  have hsph' : ∀ z ∈ sphere (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z ≠ 0 := hsph
  have hreal : ∀ x : ℝ, |x - (s1 : ℝ)| < 1 →
      (psiS (psiTildeSrc C.src) (c n) (g n) (x : ℂ)).im = 0 := by
    intro x hx
    apply psiS_im_real_axis C hcpos hTT.1
    have hxle : |x| ≤ |(s1 : ℝ)| + 1 := by
      have := abs_sub_abs_le_abs_sub x (s1 : ℝ); linarith
    exact (mul_le_mul_of_nonneg_left hxle betaTip_pos.le).trans hvn
  have hrefl := conj_symm_of_real_axis (f := fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s)
    (x0 := (s1 : ℝ)) (R := 1) one_pos hdn1 hreal
  refine ⟨hcount1, ?_⟩
  obtain ⟨z, hz, hfz⟩ := exists_zero_of_zeroCount_ne_zero hdn1 hr hr1 (by rw [hcount1]; exact one_ne_zero)
  obtain ⟨hw, hfw⟩ := exists_nonzero_of_sphere hr hr1 hsph'
  have hzR : z ∈ ball (s1 : ℂ) 1 := ball_subset_ball hr1.le hz
  have hord1 : analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 1 := by
    have hle := analyticOrderNatAt_le_zeroCount' hdn1 hr hr1 hsph' hz
    have hne := (orderNat_ne_zero_iff hdn1 hw hfw hzR).mpr hfz
    rw [hcount1] at hle
    omega
  -- the conjugate of the zero is a zero in the same disc; uniqueness forces it to be real
  have hcz : psiS (psiTildeSrc C.src) (c n) (g n) (starRingEnd ℂ z) = 0 := by
    rw [hrefl z hzR, hfz, map_zero]
  have hzeq : z = starRingEnd ℂ z :=
    eq_of_zeroCount_eq_one hdn1 hr hr1 hsph' hcount1 hz (conj_mem_ball_of_real hz) hfz hcz
  refine ⟨z, hz, hfz, (Complex.conj_eq_iff_im.mp hzeq.symm), hord1, fun w hw hfw' => ?_⟩
  exact (eq_of_zeroCount_eq_one hdn1 hr hr1 hsph' hcount1 hz hw hfz hfw').symm

/-- **`(R3)` with reality of the zero near `s₁`**, chart variable (`rig_R3_src` with (i) replaced by `rig_R3_s1_real`).
The node parts (ii)-(iv) are those of `rig_R3_src`. -/
theorem rig_R3_src_real (C : CommonSource) (Q : LemmaQSrcData C)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt)) :
    (∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (s1 : ℂ) r = 1 ∧
      ∃ z ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) z = 0 ∧ z.im = 0 ∧
        analyticOrderNatAt (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) z = 1 ∧
        ∀ w ∈ ball (s1 : ℂ) r, psiS (psiTildeSrc C.src) (c n) (g n) w = 0 → w = z) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
      zeroCount (fun s : ℂ => psiS (psiTildeSrc C.src) (c n) (g n) s) (sNode k : ℂ) r = 2) ∧
    (∀ K : Set ℂ, IsCompact K → (∀ k : ℕ, 1 ≤ k → (sNode k : ℂ) ∉ K) → ∀ᶠ n in atTop,
      ∀ z ∈ K, psiS (psiTildeSrc C.src) (c n) (g n) z ≠ 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ z : ℕ → ℂ,
      (∀ᶠ n in atTop, dist (z n) (sNode k : ℂ) ≤ r0 ∧
        psiS (psiTildeSrc C.src) (c n) (g n) (z n) = 0) →
      Tendsto (fun n => (tScale (c n) (z n) - ((xiBar * c n : ℝ) : ℂ)) /
          (((c n) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) atTop
        (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ))) := by
  obtain ⟨-, h2, h3, h4⟩ := rig_R3_src C Q hc hwf hAtt
  exact ⟨rig_R3_s1_real C Q hc hwf hAtt, h2, h3, h4⟩

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R3_s1_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R3_s1_real

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R3_src_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R3_src_real

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.conj_symm_of_real_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conj_symm_of_real_axis

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.psiS_im_real_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiS_im_real_axis

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R2_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R2_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R3_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R3_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.zeros_tendsto_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeros_tendsto_node

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.eventually_ne_zero_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_ne_zero_of_compact

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.zeroCount_eventually_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroCount_eventually_of_node

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.tScale_spacing_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tScale_spacing_identity

end FormalResearch.ModularBootstrap.Mixtures

