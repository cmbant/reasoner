module

public import Mathlib
public import FormalResearch.ModularBootstrap.Blowup.PropositionT

/-!
# SPIN-Z Part L (L11, first module): the no-cancellation observation of Theorem L.8

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Theorem L.8
(`spinnotes:L8`), paragraph "Nontriviality" (`eq:L-no-cancellation`). This is the abstract analytic
statement, with no SPIN-Z content: for rows `H n j` (`j < J n`) that are holomorphic, real-symmetric
and have a locally bounded `ℓ¹` row sum, and weights `0 ≤ v n j ≤ 1` with
`∑_j v n j H n j → 0` locally uniformly and `∑_j v n j ∫_I (H n j)_- → 0` on one real interval `I`
of positive length, one has `∑_j v n j |H n j (x)| → 0` at every real `x` (**`noCancel_pointwise`**)
and so, by dominated convergence, `∑_j v n j ∫_{-R}^R |H n j| → 0` for every `R`
(**`noCancel_integral`**, the paper's `eq:L-no-cancellation`).

Proof (the paper's, `w_{n,j} = v_{n,j} 1{H_{n,j}(x) ≥ 0}`): on a bad subsequence the subsums
`∑ w H` and `∑ (v - w) H` are normal families (`montel_exhaustion_entire`); the limits `g`, `-g` both
have vanishing negative mass on `I`, hence `g = 0` on `I` and (identity theorem) everywhere; so
`∑ v H⁺(x) → 0`, and `∑ v |H(x)| = 2 ∑ v H⁺(x) - ∑ v H(x) → 0`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ComplexConjugate

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- For a function with `f (conj z) = conj (f z)`, the value at a real point is real. -/
lemma conj_symm_real {f : ℂ → ℂ} {x : ℝ} (h : f (conj (x : ℂ)) = conj (f (x : ℂ))) :
    f (x : ℂ) = ((f (x : ℂ)).re : ℂ) := by
  rw [Complex.conj_ofReal] at h
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

/-- `max (-s) 0` of a finite weighted real sum is dominated by the weighted sum of the `max (-·) 0`. -/
lemma max_neg_sum_le {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    max (-(∑ i ∈ s, w i * r i)) 0 ≤ ∑ i ∈ s, w i * max (-(r i)) 0 := by
  refine max_le ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (le_max_left (-(r i)) 0) (hw i)
  linarith

/-- `|r| = 2 r⁺ - r`. -/
lemma abs_eq_two_pos_sub (r : ℝ) : |r| = 2 * max r 0 - r := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

/-- A continuous nonnegative function on `[c, d]` with `∫_c^d ≤ 0` vanishes on `(c, d]`. -/
lemma eq_zero_of_integral_nonpos {φ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hφ : ContinuousOn φ (Icc c d)) (h0 : ∀ x ∈ Icc c d, 0 ≤ φ x)
    (hI : ∫ x in c..d, φ x ≤ 0) : ∀ x ∈ Ioc c d, φ x = 0 := by
  have hint : IntervalIntegrable φ volume c d :=
    (hφ.mono (by rw [uIcc_of_le hcd.le])).intervalIntegrable
  have hnn : 0 ≤ ∫ x in c..d, φ x :=
    intervalIntegral.integral_nonneg hcd.le (fun x hx => h0 x hx)
  have hz : ∫ x in c..d, φ x = 0 := le_antisymm hI hnn
  have hae : φ =ᵐ[volume.restrict (Ioc c d)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hcd.le
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => h0 x (Ioc_subset_Icc_self hx)))
      hint).1 hz
  exact Measure.eqOn_Ioc_of_ae_eq volume hae (hφ.mono Ioc_subset_Icc_self) continuousOn_const

/-- The weighted row sum `∑_{j < J} w j · H j z`. -/
noncomputable def rowSum (J : ℕ) (w : ℕ → ℝ) (H : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, (w j : ℂ) * H j z

/-- **Negative mass of a limit.** If weighted row sums with weights `0 ≤ w ≤ v` converge uniformly
on `[c, d]` to a continuous `G`, and `∑_j v n j ∫_c^d (Re H n j)_- → 0`, then `∫_c^d (Re G)_- ≤ 0`. -/
lemma neg_mass_limit {J : ℕ → ℕ} {H : ℕ → ℕ → ℂ → ℂ} {v w : ℕ → ℕ → ℝ} {θ : ℕ → ℕ} {c d : ℝ}
    (hθ : Tendsto θ atTop atTop)
    (hw0 : ∀ n j, 0 ≤ w n j) (hwv : ∀ n j, w n j ≤ v n j)
    (hcont : ∀ᶠ n in atTop, ∀ j < J n, ContinuousOn (H n j ∘ ((↑) : ℝ → ℂ)) (Icc c d))
    (hcd : c < d)
    (hneg : Tendsto (fun n => ∑ j ∈ Finset.range (J n),
      v n j * ∫ x in c..d, max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0))
    {G : ℂ → ℂ} (hGc : ContinuousOn (G ∘ ((↑) : ℝ → ℂ)) (Icc c d))
    (hconv : ∀ ε > 0, ∀ᶠ m in atTop, ∀ y ∈ Icc c d,
      ‖rowSum (J (θ m)) (w (θ m)) (H (θ m)) (y : ℂ) - G (y : ℂ)‖ ≤ ε) :
    ∫ x in c..d, max (-(G (x : ℂ)).re) 0 ≤ 0 := by
  have hNm : Tendsto (fun m => ∑ j ∈ Finset.range (J (θ m)),
      v (θ m) j * ∫ x in c..d, max (-(H (θ m) j (x : ℂ)).re) 0) atTop (𝓝 0) :=
    hneg.comp hθ
  have hcont' := hθ.eventually hcont
  -- for every `ε > 0`, `∫ (Re G)_- ≤ (d - c) ε`
  have hε : ∀ ε > 0, ∫ x in c..d, max (-(G (x : ℂ)).re) 0 ≤ (d - c) * (2 * ε) := by
    intro ε hε0
    have hlim : Tendsto (fun m => ∑ j ∈ Finset.range (J (θ m)),
        v (θ m) j * ∫ x in c..d, max (-(H (θ m) j (x : ℂ)).re) 0) atTop (𝓝 0) := hNm
    have hsmall : ∀ᶠ m in atTop, ∑ j ∈ Finset.range (J (θ m)),
        v (θ m) j * ∫ x in c..d, max (-(H (θ m) j (x : ℂ)).re) 0 < ε * (d - c) := by
      have := (tendsto_order.1 hlim).2 (ε * (d - c)) (by nlinarith)
      exact this
    obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := (((hsmall.and hcont').and (hconv ε hε0))).exists
    -- pointwise bound on `[c, d]`
    set n := θ m
    have hcontH : ∀ j < J n, ContinuousOn (fun y : ℝ => max (-(H n j (y : ℂ)).re) 0) (Icc c d) :=
      fun j hj => by
        have h1 : ContinuousOn (fun y : ℝ => (H n j (y : ℂ)).re) (Icc c d) :=
          Complex.continuous_re.comp_continuousOn (hm2 j hj)
        fun_prop
    have hptw : ∀ y ∈ Icc c d, max (-(G (y : ℂ)).re) 0 ≤
        (∑ j ∈ Finset.range (J n), w n j * max (-(H n j (y : ℂ)).re) 0) + ε := by
      intro y hy
      have h1 := hm3 y hy
      have h2 : max (-(G (y : ℂ)).re) 0 ≤ max (-(rowSum (J n) (w n) (H n) (y : ℂ)).re) 0 + ε := by
        have : |(G (y : ℂ)).re - (rowSum (J n) (w n) (H n) (y : ℂ)).re| ≤ ε := by
          have h0 := Complex.abs_re_le_norm (G (y : ℂ) - rowSum (J n) (w n) (H n) (y : ℂ))
          rw [Complex.sub_re] at h0
          refine h0.trans ?_
          rw [norm_sub_rev]; exact h1
        rw [abs_le] at this
        have hl := le_max_left (-(rowSum (J n) (w n) (H n) (y : ℂ)).re) 0
        have hr := le_max_right (-(rowSum (J n) (w n) (H n) (y : ℂ)).re) 0
        exact max_le (by linarith [this.1, this.2]) (by linarith)
      have h3 : max (-(rowSum (J n) (w n) (H n) (y : ℂ)).re) 0 ≤
          ∑ j ∈ Finset.range (J n), w n j * max (-(H n j (y : ℂ)).re) 0 := by
        have hre : (rowSum (J n) (w n) (H n) (y : ℂ)).re =
            ∑ j ∈ Finset.range (J n), w n j * (H n j (y : ℂ)).re := by
          unfold rowSum
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.re_ofReal_mul]
        rw [hre]
        exact max_neg_sum_le _ _ _ (hw0 n)
      linarith
    have hint1 : IntervalIntegrable (fun y : ℝ => max (-(G (y : ℂ)).re) 0) volume c d :=
      (by
        have h1 : ContinuousOn (fun y : ℝ => (G (y : ℂ)).re) (Icc c d) :=
          Complex.continuous_re.comp_continuousOn hGc
        have h2 : ContinuousOn (fun y : ℝ => max (-(G (y : ℂ)).re) 0) (Icc c d) := by fun_prop
        exact h2.intervalIntegrable_of_Icc hcd.le)
    have hint2 : ∀ j ∈ Finset.range (J n), IntervalIntegrable
        (fun y : ℝ => w n j * max (-(H n j (y : ℂ)).re) 0) volume c d := fun j hj =>
      ((hcontH j (Finset.mem_range.1 hj)).const_smul (w n j)).intervalIntegrable_of_Icc hcd.le
    have hint2' : IntervalIntegrable (fun y : ℝ =>
        ∑ j ∈ Finset.range (J n), w n j * max (-(H n j (y : ℂ)).re) 0) volume c d := by
      have := IntervalIntegrable.sum (Finset.range (J n)) hint2
      convert this using 1
      ext y
      simp [Finset.sum_apply]
    have hint3 : IntervalIntegrable (fun y : ℝ =>
        (∑ j ∈ Finset.range (J n), w n j * max (-(H n j (y : ℂ)).re) 0) + ε) volume c d :=
      hint2'.add intervalIntegrable_const
    calc ∫ x in c..d, max (-(G (x : ℂ)).re) 0
        ≤ ∫ y in c..d, ((∑ j ∈ Finset.range (J n), w n j * max (-(H n j (y : ℂ)).re) 0) + ε) :=
          intervalIntegral.integral_mono_on hcd.le hint1 hint3 hptw
      _ = (∑ j ∈ Finset.range (J n), w n j * ∫ y in c..d, max (-(H n j (y : ℂ)).re) 0) + ε * (d - c) := by
          rw [intervalIntegral.integral_add hint2' intervalIntegrable_const,
            intervalIntegral.integral_finsetSum hint2]
          simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ (∑ j ∈ Finset.range (J n), v n j * ∫ y in c..d, max (-(H n j (y : ℂ)).re) 0) + ε * (d - c) := by
          refine add_le_add (Finset.sum_le_sum fun j hj => ?_) le_rfl
          refine mul_le_mul (hwv n j) le_rfl ?_ ((hw0 n j).trans (hwv n j) |> fun h => h)
          · exact intervalIntegral.integral_nonneg hcd.le fun y _ => le_max_right _ _
      _ ≤ ε * (d - c) + ε * (d - c) := by linarith
      _ = (d - c) * (2 * ε) := by ring
  -- conclude
  by_contra hpos
  push Not at hpos
  have hdc : 0 < d - c := by linarith
  have := hε ((∫ x in c..d, max (-(G (x : ℂ)).re) 0) / (4 * (d - c))) (by positivity)
  have h2 : ∫ x in c..d, max (-(G (x : ℂ)).re) 0 ≤ (∫ x in c..d, max (-(G (x : ℂ)).re) 0) / 2 := by
    calc _ ≤ (d - c) * (2 * ((∫ x in c..d, max (-(G (x : ℂ)).re) 0) / (4 * (d - c)))) := this
      _ = _ := by field_simp; ring
  linarith

/-- **`eq:L-no-cancellation`, pointwise form.** -/
theorem noCancel_pointwise
    {J : ℕ → ℕ} {H : ℕ → ℕ → ℂ → ℂ} {v : ℕ → ℕ → ℝ}
    (hv0 : ∀ n j, 0 ≤ v n j) (hv1 : ∀ n j, v n j ≤ 1)
    (hhol : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, ∀ j < J n, DifferentiableOn ℂ (H n j) (ball 0 R))
    (hconj : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, ∀ j < J n, ∀ z ∈ ball (0 : ℂ) R,
      H n j (conj z) = conj (H n j z))
    (hbd : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ∑ j ∈ Finset.range (J n), ‖H n j z‖ ≤ C)
    (hsum : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ‖rowSum (J n) (v n) (H n) z‖ ≤ ε)
    {c d : ℝ} (hcd : c < d)
    (hneg : Tendsto (fun n => ∑ j ∈ Finset.range (J n),
      v n j * ∫ x in c..d, max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun n => ∑ j ∈ Finset.range (J n), v n j * ‖H n j (x : ℂ)‖) atTop (𝓝 0) := by
  by_contra hnt
  rw [Metric.tendsto_nhds] at hnt
  push Not at hnt
  obtain ⟨η, hη, hfreq⟩ := hnt
  have hfreq' : ∃ᶠ n in atTop, η ≤ ∑ j ∈ Finset.range (J n), v n j * ‖H n j (x : ℂ)‖ := by
    refine hfreq.mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hv0 n j) (norm_nonneg _))] at hn
    exact hn
  obtain ⟨ψ, hψ, hψη⟩ := Filter.extraction_of_frequently_atTop hfreq'
  -- the weights `w = v 1{H(x) ≥ 0}`
  set w : ℕ → ℕ → ℝ := fun n j => if 0 ≤ (H n j (x : ℂ)).re then v n j else 0 with hw
  have hw0 : ∀ n j, 0 ≤ w n j := fun n j => by
    simp only [hw]; split_ifs
    exacts [hv0 n j, le_rfl]
  have hwv : ∀ n j, w n j ≤ v n j := fun n j => by
    simp only [hw]; split_ifs
    exacts [le_rfl, hv0 n j]
  have hw1 : ∀ n j, w n j ≤ 1 := fun n j => (hwv n j).trans (hv1 n j)
  set Sp : ℕ → ℂ → ℂ := fun n => rowSum (J n) (w n) (H n) with hSp
  -- Montel on the `Sp`
  have hhol' : ∀ R : ℝ, 0 ≤ R → ∀ᶠ k in atTop, DifferentiableOn ℂ (Sp (ψ k)) (ball 0 R) := by
    intro R hR
    refine (hψ.tendsto_atTop.eventually (hhol R hR)).mono fun k hk => ?_
    simp only [hSp]; unfold rowSum
    exact DifferentiableOn.fun_sum fun j hj => (differentiableOn_const _).mul (hk j (Finset.mem_range.1 hj))
  have hbdd' : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball (0 : ℂ) R, ‖Sp (ψ k) z‖ ≤ M := by
    intro R hR
    obtain ⟨C, hC⟩ := hbd R hR
    refine ⟨C, (hψ.tendsto_atTop.eventually hC).mono fun k hk z hz => ?_⟩
    simp only [hSp, rowSum]
    calc ‖∑ j ∈ Finset.range (J (ψ k)), (w (ψ k) j : ℂ) * H (ψ k) j z‖
        ≤ ∑ j ∈ Finset.range (J (ψ k)), ‖(w (ψ k) j : ℂ) * H (ψ k) j z‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (J (ψ k)), ‖H (ψ k) j z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hw1 _ _)
      _ ≤ C := hk z hz
  obtain ⟨φ, g, hφ, hg, hlim⟩ := montel_exhaustion_entire (fun k => Sp (ψ k)) hhol' hbdd'
  set θ : ℕ → ℕ := fun m => ψ (φ m) with hθdef
  have hθ : Tendsto θ atTop atTop := (hψ.comp hφ).tendsto_atTop
  have hU : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖Sp (θ m) z - g z‖ ≤ ε := by
    intro R ε hε
    have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hlim
      (closedBall 0 R) (Set.subset_univ _) (isCompact_closedBall _ _)
    have h2 := Metric.tendstoUniformlyOn_iff.1 h1 ε hε
    refine h2.mono fun m hm z hz => ?_
    have := hm z hz
    rw [dist_eq_norm, ← norm_neg, neg_sub] at this
    exact this.le
  -- the total sum tends to zero
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ m in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ‖rowSum (J (θ m)) (v (θ m)) (H (θ m)) z‖ ≤ ε := fun R hR ε hε =>
    hθ.eventually (hsum R hR ε hε)
  -- the interval `[c, d]` sits in a ball
  set R₀ : ℝ := |c| + |d| + 1 with hR₀
  have hR₀0 : 0 ≤ R₀ := by positivity
  have hmem : ∀ y ∈ Icc c d, (y : ℂ) ∈ ball (0 : ℂ) R₀ := by
    intro y hy
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have : |y| ≤ |c| + |d| := by
      rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases d <;> linarith [hy.1, hy.2]
    linarith
  have hcontθ : ∀ᶠ m in atTop, ∀ j < J m, ContinuousOn (H m j ∘ ((↑) : ℝ → ℂ)) (Icc c d) := by
    refine (hhol R₀ hR₀0).mono fun m hm j hj => ?_
    exact (hm j hj).continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy => hmem y hy
  have hgc : ContinuousOn (g ∘ ((↑) : ℝ → ℂ)) (Icc c d) :=
    hg.continuous.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun y _ => mem_univ _)
  -- real values of the rows on the real line
  have hreal : ∀ᶠ n in atTop, ∀ j < J n, ∀ y : ℝ, (y : ℂ) ∈ ball (0 : ℂ) R₀ → (H n j (y : ℂ)).im = 0 := by
    refine (hconj R₀ hR₀0).mono fun n hn j hj y hy => ?_
    have h := hn j hj (y : ℂ) hy
    rw [Complex.conj_ofReal] at h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  -- `g` is real on `[c, d]`
  have hgreal : ∀ y ∈ Icc c d, (g (y : ℂ)).im = 0 := by
    intro y hy
    refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε => ?_
    all_goals
      obtain ⟨m, hm1, hm2⟩ := ((hθ.eventually hreal).and (hU R₀ ε hε)).exists
      have h0 : (Sp (θ m) (y : ℂ)).im = 0 := by
        simp only [hSp]; unfold rowSum; simp only [Complex.im_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Complex.im_ofReal_mul, hm1 j (Finset.mem_range.1 hj) y (hmem y hy), mul_zero]
      have hb := hm2 (y : ℂ) (by
        rw [mem_closedBall_zero_iff]; exact (mem_ball_zero_iff.1 (hmem y hy)).le)
      have hb2 : |(g (y : ℂ)).im - (Sp (θ m) (y : ℂ)).im| ≤ ε := by
        have h3 := Complex.abs_im_le_norm (g (y : ℂ) - Sp (θ m) (y : ℂ))
        rw [Complex.sub_im] at h3
        refine h3.trans ?_
        rw [norm_sub_rev]; exact hb
      rw [h0, sub_zero] at hb2
      linarith [abs_le.1 hb2]
  -- negative mass of the limits
  have hI1 : ∫ y in c..d, max (-(g (y : ℂ)).re) 0 ≤ 0 := by
    refine neg_mass_limit (J := J) (H := H) (v := v) (w := w) (θ := θ) hθ hw0 hwv hcontθ hcd hneg hgc ?_
    intro ε hε
    refine (hU R₀ ε hε).mono fun m hm y hy => hm (y : ℂ) ?_
    rw [mem_closedBall_zero_iff]; exact (mem_ball_zero_iff.1 (hmem y hy)).le
  have hI2 : ∫ y in c..d, max (-((-g) (y : ℂ)).re) 0 ≤ 0 := by
    refine neg_mass_limit (J := J) (H := H) (v := v) (θ := θ) (w := fun n j => v n j - w n j) hθ (fun n j => sub_nonneg.2 (hwv n j))
      (fun n j => by linarith [hw0 n j]) hcontθ hcd hneg (G := -g) (by exact hgc.neg) ?_
    intro ε hε
    have e1 := hU R₀ (ε / 2) (by positivity)
    have e2 := hT R₀ hR₀0 (ε / 2) (by positivity)
    filter_upwards [e1, e2] with m h1 h2 y hy
    have hyb : (y : ℂ) ∈ ball (0 : ℂ) R₀ := hmem y hy
    have hdecomp : rowSum (J (θ m)) (fun j => v (θ m) j - w (θ m) j) (H (θ m)) (y : ℂ) =
        rowSum (J (θ m)) (v (θ m)) (H (θ m)) (y : ℂ) - Sp (θ m) (y : ℂ) := by
      simp only [hSp, rowSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hdecomp]
    have h3 := h1 (y : ℂ) (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hyb).le)
    have h4 := h2 (y : ℂ) hyb
    calc ‖rowSum (J (θ m)) (v (θ m)) (H (θ m)) (y : ℂ) - Sp (θ m) (y : ℂ) - (-g) (y : ℂ)‖
        = ‖rowSum (J (θ m)) (v (θ m)) (H (θ m)) (y : ℂ) + (g (y : ℂ) - Sp (θ m) (y : ℂ))‖ := by
          congr 1; simp only [Pi.neg_apply]; ring
      _ ≤ ‖rowSum (J (θ m)) (v (θ m)) (H (θ m)) (y : ℂ)‖ + ‖g (y : ℂ) - Sp (θ m) (y : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add h4 ?_
          rw [norm_sub_rev]; exact h3
      _ = ε := by ring
  -- hence `g = 0` on `(c, d]`
  have hcRe : ContinuousOn (fun y : ℝ => (g (y : ℂ)).re) (Icc c d) :=
    Complex.continuous_re.comp_continuousOn hgc
  have hgz : ∀ y ∈ Ioc c d, g (y : ℂ) = 0 := by
    have hz1 := eq_zero_of_integral_nonpos hcd
      (by have h1 := hcRe; fun_prop) (fun y _ => le_max_right _ _) hI1
    have hz2 := eq_zero_of_integral_nonpos hcd
      (by have h1 := hcRe; simp only [Pi.neg_apply, Complex.neg_re]; fun_prop)
      (fun y _ => le_max_right _ _) hI2
    intro y hy
    have a1 := hz1 y hy
    have a2 := hz2 y hy
    simp only [Pi.neg_apply, Complex.neg_re, neg_neg] at a2
    have hre : (g (y : ℂ)).re = 0 := by
      have b1 : -(g (y : ℂ)).re ≤ 0 := by
        have := le_max_left (-(g (y : ℂ)).re) 0; rw [a1] at this; exact this
      have b2 : (g (y : ℂ)).re ≤ 0 := by
        have := le_max_left ((g (y : ℂ)).re) 0; rw [a2] at this; exact this
      linarith
    exact Complex.ext (by simpa using hre) (by simpa using hgreal y (Ioc_subset_Icc_self hy))
  -- identity theorem: `g ≡ 0`
  have hg0 : ∀ z : ℂ, g z = 0 := by
    have han : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
    set z₀ : ℂ := (((c + d) / 2 : ℝ) : ℂ) with hz₀
    set δ : ℝ := (d - c) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hseq : Tendsto (fun k : ℕ => z₀ + ((δ / (k + 2) : ℝ) : ℂ)) atTop (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h1 : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        simpa using tendsto_const_nhds.add h2
      · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
        rw [Complex.ofReal_eq_zero]
        positivity
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, g z = 0 := by
      refine hseq.frequently (Eventually.frequently (Eventually.of_forall fun k => ?_))
      have hk : 0 < δ / ((k : ℝ) + 2) := by positivity
      have hk2 : δ / ((k : ℝ) + 2) ≤ δ / 2 := by
        apply div_le_div_of_nonneg_left hδ0.le (by norm_num)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have := hgz ((c + d) / 2 + δ / (k + 2)) ⟨by rw [hδ] at hk hk2 ⊢; linarith, by rw [hδ] at hk hk2; linarith⟩
      simpa [hz₀] using this
    have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z₀) hfreq
    intro z; exact this (mem_univ z)
  -- the conclusion at the fixed point `x`
  have hxmem : (x : ℂ) ∈ ball (0 : ℂ) (|x| + 1) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hx0 : 0 ≤ |x| + 1 := by positivity
  have hrealx : ∀ᶠ n in atTop, ∀ j < J n, (H n j (x : ℂ)).im = 0 := by
    refine (hconj (|x| + 1) hx0).mono fun n hn j hj => ?_
    have h := hn j hj (x : ℂ) hxmem
    rw [Complex.conj_ofReal] at h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  -- value identity `val = 2 Re Sp - Re Tot`
  have hval : ∀ n, (∀ j < J n, (H n j (x : ℂ)).im = 0) →
      ∑ j ∈ Finset.range (J n), v n j * ‖H n j (x : ℂ)‖ =
        2 * (Sp n (x : ℂ)).re - (rowSum (J n) (v n) (H n) (x : ℂ)).re := by
    intro n hn
    simp only [hSp, rowSum, Complex.re_sum, Complex.re_ofReal_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have him := hn j (Finset.mem_range.1 hj)
    have hn' : ‖H n j (x : ℂ)‖ = |(H n j (x : ℂ)).re| := by
      have hre : H n j (x : ℂ) = (((H n j (x : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      conv_lhs => rw [hre]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hn', abs_eq_two_pos_sub]
    simp only [hw]
    split_ifs with h
    · rw [max_eq_left h]; ring
    · push Not at h; rw [max_eq_right h.le]; ring
  -- limit: both terms tend to zero
  obtain ⟨m, hm⟩ := ((hθ.eventually hrealx).and
    ((hU (|x| + 1) (η / 4) (by positivity)).and (hT (|x| + 1) hx0 (η / 4) (by positivity)))).exists
  obtain ⟨hmr, hmU, hmT⟩ := hm
  have h1 := hmU (x : ℂ) (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hxmem).le)
  have h2 := hmT (x : ℂ) hxmem
  rw [hg0 (x : ℂ), sub_zero] at h1
  have e1 := Complex.abs_re_le_norm (Sp (θ m) (x : ℂ))
  have e2 := Complex.abs_re_le_norm (rowSum (J (θ m)) (v (θ m)) (H (θ m)) (x : ℂ))
  have e3 := hψη (φ m)
  rw [hval (θ m) hmr] at e3
  have := abs_le.1 (e1.trans h1)
  have := abs_le.1 (e2.trans h2)
  linarith

/-- **`eq:L-no-cancellation`** (`spinnotes:L8`): the integral form. Under the hypotheses of
`noCancel_pointwise`, `∑_j v n j ∫_{-R}^R ‖H n j‖ → 0` for every `R ≥ 0`. -/
theorem noCancel_integral
    {J : ℕ → ℕ} {H : ℕ → ℕ → ℂ → ℂ} {v : ℕ → ℕ → ℝ}
    (hv0 : ∀ n j, 0 ≤ v n j) (hv1 : ∀ n j, v n j ≤ 1)
    (hhol : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, ∀ j < J n, DifferentiableOn ℂ (H n j) (ball 0 R))
    (hconj : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, ∀ j < J n, ∀ z ∈ ball (0 : ℂ) R,
      H n j (conj z) = conj (H n j z))
    (hbd : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ∑ j ∈ Finset.range (J n), ‖H n j z‖ ≤ C)
    (hsum : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ‖rowSum (J n) (v n) (H n) z‖ ≤ ε)
    {c d : ℝ} (hcd : c < d)
    (hneg : Tendsto (fun n => ∑ j ∈ Finset.range (J n),
      v n j * ∫ x in c..d, max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∑ j ∈ Finset.range (J n),
      v n j * ∫ x in (-R)..R, ‖H n j (x : ℂ)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbd (R + 1) (by linarith)
  have hmem : ∀ y ∈ Icc (-R) R, (y : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
    intro y hy
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have : |y| ≤ R := abs_le.2 ⟨hy.1, hy.2⟩
    linarith
  have hcont : ∀ᶠ n in atTop, ∀ j < J n, ContinuousOn (fun y : ℝ => ‖H n j (y : ℂ)‖) (Icc (-R) R) := by
    refine (hhol (R + 1) (by linarith)).mono fun n hn j hj => ?_
    have := (hn j hj).continuousOn.comp Complex.continuous_ofReal.continuousOn (fun y hy => hmem y hy)
    exact this.norm
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := -R) (b := R) (l := atTop)
    (F := fun n y => ∑ j ∈ Finset.range (J n), v n j * ‖H n j (y : ℂ)‖) (f := fun _ => (0 : ℝ))
    (bound := fun _ => max C 0)
    (by
      filter_upwards [hcont] with n hn
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      · have : ContinuousOn (fun y : ℝ => ∑ j ∈ Finset.range (J n), v n j * ‖H n j (y : ℂ)‖) (Icc (-R) R) :=
          continuousOn_finsetSum _ fun j hj => continuousOn_const.mul (hn j (Finset.mem_range.1 hj))
        exact this.mono (by rw [uIoc_of_le (by linarith)]; exact Ioc_subset_Icc_self))
    (by
      filter_upwards [hC] with n hn
      refine Eventually.of_forall fun y hy => ?_
      have hy' : y ∈ Icc (-R) R := by
        rw [uIoc_of_le (by linarith)] at hy; exact Ioc_subset_Icc_self hy
      have hnn : 0 ≤ ∑ j ∈ Finset.range (J n), v n j * ‖H n j (y : ℂ)‖ :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hv0 n j) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      refine le_trans ?_ (le_max_left C 0)
      calc ∑ j ∈ Finset.range (J n), v n j * ‖H n j (y : ℂ)‖
          ≤ ∑ j ∈ Finset.range (J n), ‖H n j (y : ℂ)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (norm_nonneg _) (hv1 n j)
        _ ≤ C := hn _ (hmem y hy'))
    intervalIntegrable_const
    (Eventually.of_forall fun y _ => noCancel_pointwise hv0 hv1 hhol hconj hbd hsum hcd hneg y)
  simp only [intervalIntegral.integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hcont] with n hn
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro j hj
    exact (continuousOn_const.mul (hn j (Finset.mem_range.1 hj))).intervalIntegrable_of_Icc (by linarith)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.noCancel_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noCancel_pointwise

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.noCancel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noCancel_integral

end FormalResearch.ModularBootstrap.Spin.SpinZ
