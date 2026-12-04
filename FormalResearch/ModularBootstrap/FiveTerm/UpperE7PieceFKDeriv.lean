module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7LangerJoint

/-!
# FIVE-U package E7, part 87: differentiation of `x ↦ L(Ψ(x, ·))` for a jointly `C²` kernel (item (C), first half)

`hasDerivAt_weighted_integral`: `d/dx ∫_S w(y) Φ(x, y) dy = ∫_S w(y) ∂_xΦ(x, y) dy` for a weight `w ∈ L¹(S)` and a kernel with locally bounded `∂_xΦ`.
`pieceL_hasDerivAt`: for `Ψ` jointly `C²` on `(0, ∞)²`, `x ↦ pieceL P c d (Ψ x)` is differentiable on `kerWin` with derivative
`pieceL P c d (∂_xΨ(x, ·))` (sum terms termwise, integral term by `hasDerivAt_weighted_integral`, the tip-derivative term by symmetry of mixed partials).
Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

theorem hasDerivAt_weighted_integral {w : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hw : IntegrableOn w S)
    {Φ Φ1 : ℝ → ℝ → ℝ} {x₀ r C C0 : ℝ} (hr : 0 < r)
    (hΦc : ∀ x ∈ ball x₀ r, ContinuousOn (Φ x) S) (hΦ1c : ContinuousOn (Φ1 x₀) S)
    (hb0 : ∀ y ∈ S, |Φ x₀ y| ≤ C0)
    (hbd : ∀ x ∈ ball x₀ r, ∀ y ∈ S, |Φ1 x y| ≤ C)
    (hder : ∀ x ∈ ball x₀ r, ∀ y ∈ S, HasDerivAt (fun x' => Φ x' y) (Φ1 x y) x) :
    HasDerivAt (fun x => ∫ y in S, w y * Φ x y) (∫ y in S, w y * Φ1 x₀ y) x₀ := by
  have hwm : AEStronglyMeasurable w (volume.restrict S) := hw.aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
    (F := fun x y => w y * Φ x y) (F' := fun x y => w y * Φ1 x y) (x₀ := x₀) (bound := fun y => |w y| * C)
    (ball_mem_nhds x₀ hr) (Filter.eventually_of_mem (ball_mem_nhds x₀ hr) (fun x hx =>
      hwm.mul ((hΦc x hx).aestronglyMeasurable hS)))
    (by
      refine Integrable.mono' (hw.norm.mul_const C0) (hwm.mul ((hΦc x₀ (mem_ball_self hr)).aestronglyMeasurable hS)) ?_
      filter_upwards [ae_restrict_mem hS] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      have := mul_le_mul_of_nonneg_left (hb0 y hy) (abs_nonneg (w y))
      simpa [Real.norm_eq_abs] using this)
    (hwm.mul (hΦ1c.aestronglyMeasurable hS))
    (by
      filter_upwards [ae_restrict_mem hS] with y hy x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbd x hx y hy) (abs_nonneg _))
    (hw.norm.mul_const C)
    (by
      filter_upwards [ae_restrict_mem hS] with y hy x hx
      exact (hder x hx y hy).const_mul (w y))
  exact h.2

lemma mixed_swap {Ψ' : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 Ψ' p) :
    fderiv ℝ (fun q => fderiv ℝ Ψ' q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ Ψ' q (1, 0)) p (0, 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ') p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  have hs := h.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add]
  exact hs (1, 0) (0, 1)

lemma hasDerivAt_x' {Ψ' : ℝ × ℝ → ℝ} {x y : ℝ} (h : DifferentiableAt ℝ Ψ' (x, y)) :
    HasDerivAt (fun x' => Ψ' (x', y)) (fderiv ℝ Ψ' (x, y) (1, 0)) x := by
  have := h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact this

lemma hasDerivAt_y' {Ψ' : ℝ × ℝ → ℝ} {x y : ℝ} (h : DifferentiableAt ℝ Ψ' (x, y)) :
    HasDerivAt (fun y' => Ψ' (x, y')) (fderiv ℝ Ψ' (x, y) (0, 1)) y := by
  have := h.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact this

/-- Differentiability of `fderiv Ψ' · v` for `Ψ'` of class `C²` at a point. -/
lemma differentiableAt_fderiv_apply {Ψ' : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 Ψ' p) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q => fderiv ℝ Ψ' q v) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ') p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hd.clm_apply (differentiableAt_const _)

lemma contDiffOn_prod_pos : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi

/-- **`d/dx L(Ψ(x, ·)) = L(∂_xΨ(x, ·))`** for a jointly `C²` kernel. -/
theorem pieceL_hasDerivAt (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ Ψ : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry Ψ) (Ioi 0 ×ˢ Ioi 0) → ∀ x ∈ kerWin,
        HasDerivAt (fun x' => pieceL P c d (Ψ x'))
          (pieceL P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0))) x := by
  obtain ⟨c1y, hc1y, hy⟩ := pieceYc_le P.toCutoffParams hν
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P.toCutoffParams hν
  obtain ⟨c1i, hc1i, hinv⟩ := tauHatInv_spec P.toCutoffParams
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  have hKd := P.Kδ_pos
  have hν0 := P.ν0_pos
  have hxs := xiStar_pos
  refine ⟨max (max (max c1y c1t) (max c1i c1l)) (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0)),
    le_trans hc1y ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc d hd Ψ hΨ x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcy, hct⟩, hci, hcl⟩, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_lt_quarter P.toCutoffParams hc4
  obtain ⟨hY0, hY1⟩ := hy c hcy
  set N := Nsplit P.toCutoffParams c with hNdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have hNg := nsplit_ge_half P.toCutoffParams hcν
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    have : P.toCutoffParams.ν0 = P.ν0 := rfl
    rw [this] at hNg
    linarith
  have hxpos : 0 < x := by have := hx.1; linarith
  set Ψ' : ℝ × ℝ → ℝ := Function.uncurry Ψ with hΨ'
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := contDiffOn_prod_pos
  have hcd : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ContDiffAt ℝ 2 Ψ' p := fun p hp => hΨ.contDiffAt (hU.mem_nhds hp)
  have hdiff : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), DifferentiableAt ℝ Ψ' p :=
    fun p hp => (hcd p hp).differentiableAt (by norm_num)
  -- the sites lie in `(0, ∞)`
  have hsite : ∀ j ∈ Finset.range (2 * N - 1), 0 < chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : j + 2 ≤ 2 * N := by omega
      exact_mod_cast this
    obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
    have := (hchi _ h1 h2).1
    have : 0 < Kw / c := div_pos (by linarith) hc0
    linarith
  have hchi1 : 0 < chi1 P.toCutoffParams c d := by
    obtain ⟨ha1, ha2⟩ := airyZero_one
    obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
    have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
    have hd2 := abs_le.mp hd
    have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
      rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
    have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
      rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
    have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
      rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev1 hlam0.le]
    have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
      rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev2 hlam0.le, hlam1]
    have := (hinv c hci _ hs1 hs2).1
    unfold chi1
    have : 0 < lam c / (4 * (1 + c1K0)) := by have := c1K0_pos; positivity
    linarith
  have hpos_of : ∀ y : ℝ, 0 < y → (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun y hy => ⟨hxpos, hy⟩
  -- derivative of the finite terms
  have hpt : ∀ y : ℝ, 0 < y → HasDerivAt (fun x' => Ψ x' y) (fderiv ℝ Ψ' (x, y) (1, 0)) x :=
    fun y hy => hasDerivAt_x' (hdiff (x, y) (hpos_of y hy))
  have hT2 : HasDerivAt (fun x' => 2 * ∑ j ∈ Finset.range (2 * N - 1), Ψ x' (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)))
      (2 * ∑ j ∈ Finset.range (2 * N - 1), fderiv ℝ Ψ' (x, chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (1, 0)) x :=
    (HasDerivAt.fun_sum (fun j hj => hpt _ (hsite j hj))).const_mul 2
  have hT3 := hpt _ hchi1
  have hT4 := (hpt xiStar hxs).const_mul (3 / 2 : ℝ)
  -- the tip-derivative term
  have hA2 : DifferentiableAt ℝ (fun q => fderiv ℝ Ψ' q (0, 1)) (x, xiStar) :=
    differentiableAt_fderiv_apply (hcd _ (hpos_of xiStar hxs)) _
  have hA1 : DifferentiableAt ℝ (fun q => fderiv ℝ Ψ' q (1, 0)) (x, xiStar) :=
    differentiableAt_fderiv_apply (hcd _ (hpos_of xiStar hxs)) _
  have hE : HasDerivAt (fun x' => deriv (Ψ x') xiStar) (fderiv ℝ (fun q => fderiv ℝ Ψ' q (0, 1)) (x, xiStar) (1, 0)) x := by
    have h0 := hasDerivAt_x' hA2
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxpos] with x' hx'
    exact (hasDerivAt_y' (hdiff (x', xiStar) ⟨hx', hxs⟩)).deriv
  have hT5 := hE.const_mul (|airyZero 1| * lam c / kappaComb)
  set S := Ioc xiStar (pieceYc P.toCutoffParams c) with hSdef
  have hSsub : S ⊆ Icc xiStar (xiStar + 1) := fun y hy => ⟨hy.1.le, hy.2.trans hY1⟩
  have hw : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) S :=
    (integrableOn_deriv_Mc_Ioc P.toCutoffParams (x := pieceYc P.toCutoffParams c) rfl hδ0 hδ1).const_mul 2
  obtain ⟨hx1, hx2⟩ := hx
  set r : ℝ := min (x - xiStar / 2) (xiStar + 2 - x) / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < min (x - xiStar / 2) (xiStar + 2 - x) := lt_min (by linarith) (by linarith)
    rw [hr]; linarith
  have hr1 : r ≤ (x - xiStar / 2) / 2 := by
    have := min_le_left (x - xiStar / 2) (xiStar + 2 - x); rw [hr]; linarith
  have hr2 : r ≤ (xiStar + 2 - x) / 2 := by
    have := min_le_right (x - xiStar / 2) (xiStar + 2 - x); rw [hr]; linarith
  have hball : ∀ x' ∈ ball x r, x' ∈ Icc (x - r) (x + r) := fun x' hx' => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hx'; exact ⟨by linarith, by linarith⟩
  have hIccK : ∀ x' ∈ Icc (x - r) (x + r), 0 < x' := fun x' hx' => by
    have := hx'.1; linarith
  set Kc : Set (ℝ × ℝ) := Icc (x - r) (x + r) ×ˢ Icc xiStar (xiStar + 1) with hKc
  have hKcpt : IsCompact Kc := isCompact_Icc.prod isCompact_Icc
  have hKsub : Kc ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun q hq => ⟨hIccK q.1 hq.1, by have := hq.2.1; show 0 < q.2; linarith⟩
  have hA1c : ContinuousOn (fun q => fderiv ℝ Ψ' q (1, 0)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (hΨ.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  obtain ⟨C, hC⟩ := hKcpt.exists_bound_of_continuousOn (hA1c.mono hKsub)
  have hΨc : ContinuousOn Ψ' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := hΨ.continuousOn
  obtain ⟨C0, hC0⟩ := hKcpt.exists_bound_of_continuousOn (hΨc.mono hKsub)
  have hxK : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hmaps : ∀ x' ∈ Icc (x - r) (x + r), MapsTo (fun y : ℝ => (x', y)) S (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    fun x' hx' y hy => ⟨hIccK x' hx', by have := hy.1; show 0 < y; linarith⟩
  have hT1 := (hasDerivAt_weighted_integral (w := fun y => 2 * deriv (Mc P.toCutoffParams c) y) (S := S)
    measurableSet_Ioc hw (Φ := Ψ) (Φ1 := fun x' y => fderiv ℝ Ψ' (x', y) (1, 0)) (x₀ := x) (r := r) (C := C) (C0 := C0)
    hr0
    (fun x' hx' => (hΨc.comp (continuousOn_const.prodMk continuousOn_id) (hmaps x' (hball x' hx'))))
    ((hA1c.comp (continuousOn_const.prodMk continuousOn_id) (hmaps x hxK)))
    (fun y hy => by
      have := hC0 (x, y) ⟨hxK, hSsub hy⟩
      rwa [Real.norm_eq_abs] at this)
    (fun x' hx' y hy => by
      have := hC (x', y) ⟨hball x' hx', hSsub hy⟩
      rwa [Real.norm_eq_abs] at this)
    (fun x' hx' y hy => hasDerivAt_x' (hdiff (x', y) (hmaps x' (hball x' hx') hy)))).neg
  have H := (((hT1.add hT2).add hT3).add hT4).add hT5
  have hfun : (fun x' => pieceL P c d (Ψ x')) = fun x' =>
      -(∫ y in S, 2 * deriv (Mc P.toCutoffParams c) y * Ψ x' y) +
        2 * ∑ j ∈ Finset.range (2 * N - 1), Ψ x' (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) +
        Ψ x' (chi1 P.toCutoffParams c d) + 3 / 2 * Ψ x' xiStar + |airyZero 1| * lam c / kappaComb * deriv (Ψ x') xiStar := rfl
  rw [hfun]
  refine H.congr_deriv ?_
  have hd5 : deriv (fun y => fderiv ℝ Ψ' (x, y) (1, 0)) xiStar =
      fderiv ℝ (fun q => fderiv ℝ Ψ' q (1, 0)) (x, xiStar) (0, 1) := (hasDerivAt_y' hA1).deriv
  have hsw := mixed_swap (hcd _ (hpos_of xiStar hxs))
  unfold pieceL
  rw [hd5, ← hsw]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_hasDerivAt

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`d/dx L(Ψ(x, ·)) = L(∂_xΨ(x, ·))`** for a jointly `C²` kernel. -/
theorem pieceL_hasDerivAtOf (D : OuterTipDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → ∀ Ψ : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry Ψ) (Ioi 0 ×ˢ Ioi 0) → ∀ x ∈ kerWin,
        HasDerivAt (fun x' => pieceLOf D P c d (Ψ x'))
          (pieceLOf D P c d (fun y => fderiv ℝ (Function.uncurry Ψ) (x, y) (1, 0))) x := by
  obtain ⟨c1y, hc1y, hy⟩ := pieceYc_leOf D P.toCutoffParams hν
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P.toCutoffParams hν
  obtain ⟨c1i, hc1i, hinv⟩ := tauHatInvOf_spec D P.toCutoffParams
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  have hKd := P.Kδ_pos
  have hν0 := P.ν0_pos
  have hxs := xiStar_pos
  refine ⟨max (max (max c1y c1t) (max c1i c1l)) (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0)),
    le_trans hc1y ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc d hd Ψ hΨ x hx => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcy, hct⟩, hci, hcl⟩, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ1 := delta_lt_quarter P.toCutoffParams hc4
  obtain ⟨hY0, hY1⟩ := hy c hcy
  set N := Nsplit P.toCutoffParams c with hNdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have hNg := nsplit_ge_half P.toCutoffParams hcν
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    have : P.toCutoffParams.ν0 = P.ν0 := rfl
    rw [this] at hNg
    linarith
  have hxpos : 0 < x := by have := hx.1; linarith
  set Ψ' : ℝ × ℝ → ℝ := Function.uncurry Ψ with hΨ'
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := contDiffOn_prod_pos
  have hcd : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ContDiffAt ℝ 2 Ψ' p := fun p hp => hΨ.contDiffAt (hU.mem_nhds hp)
  have hdiff : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), DifferentiableAt ℝ Ψ' p :=
    fun p hp => (hcd p hp).differentiableAt (by norm_num)
  -- the sites lie in `(0, ∞)`
  have hsite : ∀ j ∈ Finset.range (2 * N - 1), 0 < chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : j + 2 ≤ 2 * N := by omega
      exact_mod_cast this
    obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
    have := (hchi _ h1 h2).1
    have : 0 < Kw / c := div_pos (by linarith) hc0
    linarith
  have hchi1 : 0 < chi1Of D P.toCutoffParams c d := by
    obtain ⟨ha1, ha2⟩ := airyZero_one
    obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
    have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
    have hd2 := abs_le.mp hd
    have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
      rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
    have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
      rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
    have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
      rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev1 hlam0.le]
    have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
      rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev2 hlam0.le, hlam1]
    have := (hinv c hci _ hs1 hs2).1
    unfold chi1Of
    have : 0 < lam c / (4 * (1 + c1K0)) := by have := c1K0_pos; positivity
    linarith
  have hpos_of : ∀ y : ℝ, 0 < y → (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun y hy => ⟨hxpos, hy⟩
  -- derivative of the finite terms
  have hpt : ∀ y : ℝ, 0 < y → HasDerivAt (fun x' => Ψ x' y) (fderiv ℝ Ψ' (x, y) (1, 0)) x :=
    fun y hy => hasDerivAt_x' (hdiff (x, y) (hpos_of y hy))
  have hT2 : HasDerivAt (fun x' => 2 * ∑ j ∈ Finset.range (2 * N - 1), Ψ x' (chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)))
      (2 * ∑ j ∈ Finset.range (2 * N - 1), fderiv ℝ Ψ' (x, chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (1, 0)) x :=
    (HasDerivAt.fun_sum (fun j hj => hpt _ (hsite j hj))).const_mul 2
  have hT3 := hpt _ hchi1
  have hT4 := (hpt xiStar hxs).const_mul (3 / 2 : ℝ)
  -- the tip-derivative term
  have hA2 : DifferentiableAt ℝ (fun q => fderiv ℝ Ψ' q (0, 1)) (x, xiStar) :=
    differentiableAt_fderiv_apply (hcd _ (hpos_of xiStar hxs)) _
  have hA1 : DifferentiableAt ℝ (fun q => fderiv ℝ Ψ' q (1, 0)) (x, xiStar) :=
    differentiableAt_fderiv_apply (hcd _ (hpos_of xiStar hxs)) _
  have hE : HasDerivAt (fun x' => deriv (Ψ x') xiStar) (fderiv ℝ (fun q => fderiv ℝ Ψ' q (0, 1)) (x, xiStar) (1, 0)) x := by
    have h0 := hasDerivAt_x' hA2
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxpos] with x' hx'
    exact (hasDerivAt_y' (hdiff (x', xiStar) ⟨hx', hxs⟩)).deriv
  have hT5 := hE.const_mul (|airyZero 1| * lam c / kappaComb)
  set S := Ioc xiStar (pieceYcOf D P.toCutoffParams c) with hSdef
  have hSsub : S ⊆ Icc xiStar (xiStar + 1) := fun y hy => ⟨hy.1.le, hy.2.trans hY1⟩
  have hw : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) S :=
    (integrableOn_deriv_McOf_Ioc D.toOuterStripDatum P.toCutoffParams (x := pieceYcOf D P.toCutoffParams c) rfl hδ0 hδ1).const_mul 2
  obtain ⟨hx1, hx2⟩ := hx
  set r : ℝ := min (x - xiStar / 2) (xiStar + 2 - x) / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < min (x - xiStar / 2) (xiStar + 2 - x) := lt_min (by linarith) (by linarith)
    rw [hr]; linarith
  have hr1 : r ≤ (x - xiStar / 2) / 2 := by
    have := min_le_left (x - xiStar / 2) (xiStar + 2 - x); rw [hr]; linarith
  have hr2 : r ≤ (xiStar + 2 - x) / 2 := by
    have := min_le_right (x - xiStar / 2) (xiStar + 2 - x); rw [hr]; linarith
  have hball : ∀ x' ∈ ball x r, x' ∈ Icc (x - r) (x + r) := fun x' hx' => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hx'; exact ⟨by linarith, by linarith⟩
  have hIccK : ∀ x' ∈ Icc (x - r) (x + r), 0 < x' := fun x' hx' => by
    have := hx'.1; linarith
  set Kc : Set (ℝ × ℝ) := Icc (x - r) (x + r) ×ˢ Icc xiStar (xiStar + 1) with hKc
  have hKcpt : IsCompact Kc := isCompact_Icc.prod isCompact_Icc
  have hKsub : Kc ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun q hq => ⟨hIccK q.1 hq.1, by have := hq.2.1; show 0 < q.2; linarith⟩
  have hA1c : ContinuousOn (fun q => fderiv ℝ Ψ' q (1, 0)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (hΨ.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  obtain ⟨C, hC⟩ := hKcpt.exists_bound_of_continuousOn (hA1c.mono hKsub)
  have hΨc : ContinuousOn Ψ' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := hΨ.continuousOn
  obtain ⟨C0, hC0⟩ := hKcpt.exists_bound_of_continuousOn (hΨc.mono hKsub)
  have hxK : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hmaps : ∀ x' ∈ Icc (x - r) (x + r), MapsTo (fun y : ℝ => (x', y)) S (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    fun x' hx' y hy => ⟨hIccK x' hx', by have := hy.1; show 0 < y; linarith⟩
  have hT1 := (hasDerivAt_weighted_integral (w := fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (S := S)
    measurableSet_Ioc hw (Φ := Ψ) (Φ1 := fun x' y => fderiv ℝ Ψ' (x', y) (1, 0)) (x₀ := x) (r := r) (C := C) (C0 := C0)
    hr0
    (fun x' hx' => (hΨc.comp (continuousOn_const.prodMk continuousOn_id) (hmaps x' (hball x' hx'))))
    ((hA1c.comp (continuousOn_const.prodMk continuousOn_id) (hmaps x hxK)))
    (fun y hy => by
      have := hC0 (x, y) ⟨hxK, hSsub hy⟩
      rwa [Real.norm_eq_abs] at this)
    (fun x' hx' y hy => by
      have := hC (x', y) ⟨hball x' hx', hSsub hy⟩
      rwa [Real.norm_eq_abs] at this)
    (fun x' hx' y hy => hasDerivAt_x' (hdiff (x', y) (hmaps x' (hball x' hx') hy)))).neg
  have H := (((hT1.add hT2).add hT3).add hT4).add hT5
  have hfun : (fun x' => pieceLOf D P c d (Ψ x')) = fun x' =>
      -(∫ y in S, 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * Ψ x' y) +
        2 * ∑ j ∈ Finset.range (2 * N - 1), Ψ x' (chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) +
        Ψ x' (chi1Of D P.toCutoffParams c d) + 3 / 2 * Ψ x' xiStar + |airyZero 1| * lam c / kappaComb * deriv (Ψ x') xiStar := rfl
  rw [hfun]
  refine H.congr_deriv ?_
  have hd5 : deriv (fun y => fderiv ℝ Ψ' (x, y) (1, 0)) xiStar =
      fderiv ℝ (fun q => fderiv ℝ Ψ' q (1, 0)) (x, xiStar) (0, 1) := (hasDerivAt_y' hA1).deriv
  have hsw := mixed_swap (hcd _ (hpos_of xiStar hxs))
  unfold pieceLOf
  rw [hd5, ← hsw]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_hasDerivAtOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_hasDerivAtOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
