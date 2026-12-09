module

public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTOde
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Paper J, WP4: 1D Scalar ODE Flow and `C^3` Inverse (`PCCoordFlow`)

Provides the 1D ODE flow `Φ(s, y)` for `∂_s Φ = v(s, Φ)` on `[0, 1] × [-r, r]` with:
- existence, uniqueness, Lipschitz dependence, and joint continuity in parameters (via
  Mathlib's `IsPicardLindelof` and `ODE.dist_le_of_approx_trajectories_ODE_of_mem`),
- explicit 1D variational formula `∂_y Φ(s, y) = exp(∫_0^s v_y(τ, Φ(τ, y)) dτ)` via the
  exact difference-quotient identity `q(s) = exp(∫_0^s a_y(τ) dτ)`,
- `C^3` regularity in `y` with explicit uniform bounds on `|∂_y^i Φ|` (`i ≤ 3`),
- and the 1D `C^3` inverse theorem `inv1D_C3` with joint continuity and uniform bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. 1D Scalar ODE Flow: Existence, Uniqueness, Lipschitz Bound -/

/-- Helper: a function on `Icc a b` with bounded `HasDerivWithinAt` is `LipschitzOnWith`. -/
lemma lipschitzOnWith_Icc_of_hasDerivWithinAt_le {a b M : ℝ} (hM : 0 ≤ M) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hbd : ∀ x ∈ Icc a b, |f' x| ≤ M) :
    LipschitzOnWith ⟨M, hM⟩ f (Icc a b) := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  have hdist : dist (f x) (f y) ≤ M * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases lt_trichotomy x y with hlt | rfl | hlt
    · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
      obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope f f' hlt
        ((HasDerivWithinAt.continuousOn hf).mono hsub) (fun z hz =>
          (hf z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt
            (Icc_mem_nhds (lt_of_le_of_lt hx.1 hz.1) (lt_of_lt_of_le hz.2 hy.2)))
      have h1 : f x - f y = -(f' c * (y - x)) := by
        have hne : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
        have := (div_eq_iff hne).mp hcmvt.symm; linarith only [this]
      rw [h1, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt), abs_of_neg (sub_neg.mpr hlt), neg_sub]
      exact mul_le_mul_of_nonneg_right (hbd c (hsub ⟨hc.1.le, hc.2.le⟩)) (sub_pos.mpr hlt).le
    · simp
    · have hsub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
      obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope f f' hlt
        ((HasDerivWithinAt.continuousOn hf).mono hsub) (fun z hz =>
          (hf z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt
            (Icc_mem_nhds (lt_of_le_of_lt hy.1 hz.1) (lt_of_lt_of_le hz.2 hx.2)))
      have h1 : f x - f y = f' c * (x - y) := by
        have hne : x - y ≠ 0 := (sub_pos.mpr hlt).ne'
        exact (div_eq_iff hne).mp hcmvt.symm
      rw [h1, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbd c (hsub ⟨hc.1.le, hc.2.le⟩)) (sub_pos.mpr hlt).le
  let Mnn : NNReal := ⟨M, hM⟩
  have hle : ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal (M * dist x y) :=
    ENNReal.ofReal_le_ofReal hdist
  rw [ENNReal.ofReal_mul hM] at hle
  have hM_eq : ENNReal.ofReal M = (Mnn : ENNReal) := ENNReal.ofReal_coe_nnreal (p := Mnn)
  rwa [hM_eq] at hle

/-- Helper: `Icc a b ∈ 𝓝[Ici t] t` whenever `t ∈ Ico a b`. -/
private lemma mem_nhdsWithin_Ici_of_Ico {a b t : ℝ} (ht : t ∈ Ico a b) :
    Icc a b ∈ 𝓝[Ici t] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun _ ⟨hx1, hx2⟩ => ⟨ht.1.trans hx2, hx1.le⟩⟩

/-- Existence and uniqueness of a 1D ODE flow on `[0, 1] × [-r, r]` staying inside `[-R0, R0]`. -/
lemma flow1D_exists {R0 r L K : ℝ} (hR0 : 0 < R0) (hr : 0 < r) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hLr : L ≤ R0 - r) {v : ℝ → ℝ → ℝ}
    (hv_lip : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨K, hK⟩ (v s) (Icc (-R0) R0))
    (hv_cont : ∀ y ∈ Icc (-R0) R0, ContinuousOn (fun s => v s y) (Icc 0 1))
    (hv_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R0) R0, |v s y| ≤ L) :
    ∃ Φ : ℝ → ℝ → ℝ,
      (∀ y ∈ Icc (-r) r, Φ 0 y = y) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, |Φ s y - y| ≤ L * s) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ s y ∈ Icc (-R0) R0) ∧
      (∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => Φ t y) (v s (Φ s y)) (Icc 0 1) s) ∧
      (∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
        |Φ s y₁ - Φ s y₂| ≤ Real.exp (K * s) * |y₁ - y₂|) := by
  let R0nn : NNReal := ⟨R0, hR0.le⟩
  let rnn : NNReal := ⟨r, hr.le⟩
  let Lnn : NNReal := ⟨L, hL⟩
  let Knn : NNReal := ⟨K, hK⟩
  have hcb_eq : Metric.closedBall (0 : ℝ) (R0nn : ℝ) = Icc (-R0) R0 := by
    ext x; change dist x 0 ≤ R0 ↔ _; simp [abs_le]
  have hcb_r : Metric.closedBall (0 : ℝ) (rnn : ℝ) = Icc (-r) r := by
    ext x; change dist x 0 ≤ r ↔ _; simp [abs_le]
  have hPL : IsPicardLindelof v (tmin := (0 : ℝ)) (tmax := 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (0 : ℝ) R0nn rnn Lnn Knn :=
    { lipschitzOnWith := fun s hs => by rw [hcb_eq]; exact hv_lip s hs
      continuousOn := fun y hy => by rw [hcb_eq] at hy; exact hv_cont y hy
      norm_le := fun s hs y hy => by
        rw [hcb_eq] at hy
        change |v s y| ≤ L; exact hv_bd s hs y hy
      mul_max_le := by
        simp only [Lnn, R0nn, rnn, sub_zero, sub_self, max_eq_left zero_le_one, mul_one]
        exact hLr }
  classical
  have hex2 : ∀ y ∈ Icc (-r) r, ∃ α : ℝ → ℝ, α 0 = y ∧
      ContinuousOn α (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |α s - y| ≤ L * s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (-R0) R0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (v s (α s)) (Icc 0 1) s) := by
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : ℝ) (rnn : ℝ) := by rw [hcb_r]; exact hy
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hy'
    set g : ℝ → ℝ := (ODE.FunSpace.next hPL hy' α).compProj
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      ((ODE.FunSpace.next hPL hy' α).continuous.comp continuous_projIcc).continuousOn
    have hg0 : g 0 = y := by
      simp [g, ODE.FunSpace.compProj_apply, Set.projIcc_left]
    have hg_pic : ∀ s ∈ Icc (0 : ℝ) 1, g s = ODE.picard v 0 y g s := by
      intro s hs
      dsimp only [g]
      rw [ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, hα, Set.projIcc_of_mem _ hs]
    have hg_mem : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-R0) R0 := by
      intro s hs
      have h1 : g s ∈ Metric.closedBall (0 : ℝ) (R0nn : ℝ) := by
        have hgs : g s = (ODE.FunSpace.next hPL hy' α).toFun ⟨s, hs⟩ := by
          dsimp only [g]; rw [ODE.FunSpace.compProj_apply, Set.projIcc_of_mem _ hs]
        rw [hgs]
        exact (ODE.FunSpace.next hPL hy' α).mem_closedBall hPL.mul_max_le
      rwa [hcb_eq] at h1
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (v s (g s)) (Icc 0 1) s := by
      intro s hs
      have huc : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0) := by
        have := hPL.continuousOn_uncurry; rwa [hcb_eq] at this
      have hd := ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr zero_le_one) huc hg_cont hg_mem y hs
      exact hd.congr (fun t ht => hg_pic t ht) (hg_pic s hs)
    have hg_diff : ∀ s ∈ Icc (0 : ℝ) 1, |g s - y| ≤ L * s := by
      intro s hs
      have h1 : g s - y = ∫ τ in (0 : ℝ)..s, v τ (g τ) := by
        have := hg_pic s hs; simp only [ODE.picard_apply] at this; linarith only [this]
      rw [h1]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun τ => v τ (g τ)) (C := L) (fun τ hτ => by
          rw [uIoc_of_le hs.1] at hτ
          have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hs.2⟩
          simpa only [Real.norm_eq_abs] using hv_bd τ hτI (g τ) (hg_mem τ hτI))
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using h2
    exact ⟨g, hg0, hg_cont, hg_diff, hg_mem, hg_deriv⟩
  set Ψ : ℝ → ℝ → ℝ := fun s y => if hy : y ∈ Icc (-r) r then (hex2 y hy).choose s else 0
  refine ⟨Ψ, fun y hy => by simp only [Ψ, hy, ↓reduceDIte]; exact (hex2 y hy).choose_spec.1,
    fun y hy s hs => by simp only [Ψ, hy, ↓reduceDIte]; exact (hex2 y hy).choose_spec.2.2.1 s hs,
    fun y hy s hs => by simp only [Ψ, hy, ↓reduceDIte]; exact (hex2 y hy).choose_spec.2.2.2.1 s hs,
    fun y hy s hs => by
      have h1 := (hex2 y hy).choose_spec.2.2.2.2 s hs
      have heq : ∀ t, Ψ t y = (hex2 y hy).choose t := fun t => by simp only [Ψ, hy, ↓reduceDIte]
      exact (h1.congr (fun t _ => heq t) (heq s)).congr_deriv (by rw [heq s]),
    ?_⟩
  -- Lipschitz dependence in `y` via Gronwall:
  intro y₁ hy₁ y₂ hy₂ s hs
  have h1 := (hex2 y₁ hy₁).choose_spec
  have h2 := (hex2 y₂ hy₂).choose_spec
  have hg := dist_le_of_approx_trajectories_ODE_of_mem (a := (0 : ℝ)) (b := 1)
    (v := v) (K := Knn) (s := fun _ => Icc (-R0) R0)
    (f := (hex2 y₁ hy₁).choose) (f' := fun t => v t ((hex2 y₁ hy₁).choose t))
    (g := (hex2 y₂ hy₂).choose) (g' := fun t => v t ((hex2 y₂ hy₂).choose t))
    (εf := 0) (εg := 0) (δ := |y₁ - y₂|)
    (fun t ht => hv_lip t ⟨ht.1, ht.2.le⟩)
    h1.2.1
    (fun t ht => (h1.2.2.2.2 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico ht))
    (fun _ _ => by simp)
    (fun t ht => h1.2.2.2.1 t ⟨ht.1, ht.2.le⟩)
    h2.2.1
    (fun t ht => (h2.2.2.2.2 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico ht))
    (fun _ _ => by simp)
    (fun t ht => h2.2.2.2.1 t ⟨ht.1, ht.2.le⟩)
    (by rw [h1.1, h2.1, Real.dist_eq])
    s hs
  simp only [Ψ, hy₁, hy₂, ↓reduceDIte, Real.dist_eq, add_zero, sub_zero, gronwallBound_ε0, Knn] at hg ⊢
  rw [mul_comm]; exact hg

/-- Uniqueness of a 1D ODE trajectory on `[0, 1]` inside `[-R0, R0]`. -/
lemma flow1D_unique {R0 K : ℝ} (hK : 0 ≤ K) {v : ℝ → ℝ → ℝ}
    (hv_lip : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨K, hK⟩ (v s) (Icc (-R0) R0))
    {f g : ℝ → ℝ} (hf0 : f 0 = g 0)
    (hf_mem : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Icc (-R0) R0)
    (hg_mem : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-R0) R0)
    (hf_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (v s (f s)) (Icc 0 1) s)
    (hg_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (v s (g s)) (Icc 0 1) s) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = g s := by
  intro s hs
  have hg := dist_le_of_approx_trajectories_ODE_of_mem (a := (0 : ℝ)) (b := 1)
    (v := v) (K := ⟨K, hK⟩) (s := fun _ => Icc (-R0) R0)
    (f := f) (f' := fun t => v t (f t)) (g := g) (g' := fun t => v t (g t))
    (εf := 0) (εg := 0) (δ := 0)
    (fun t ht => hv_lip t ⟨ht.1, ht.2.le⟩)
    (HasDerivWithinAt.continuousOn hf_d)
    (fun t ht => (hf_d t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico ht))
    (fun _ _ => by simp)
    (fun t ht => hf_mem t ⟨ht.1, ht.2.le⟩)
    (HasDerivWithinAt.continuousOn hg_d)
    (fun t ht => (hg_d t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico ht))
    (fun _ _ => by simp)
    (fun t ht => hg_mem t ⟨ht.1, ht.2.le⟩)
    (by simp [hf0])
    s hs
  simp only [add_zero, gronwallBound_ε0, zero_mul, Real.dist_eq] at hg
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hg)

/-! ### 2. Joint Continuity of the 1D Flow in Parameters -/

/-- Joint continuity of a parameterized 1D ODE flow `(p, s, y) ↦ Φ p s y` on `K_P × [0, 1] × [-r, r]`. -/
lemma flow1D_joint_cont {P : Type*} [TopologicalSpace P] {KP : Set P}
    {R0 r L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    {v : P → ℝ → ℝ → ℝ} {Φ : P → ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun q : P × ℝ × ℝ => v q.1 q.2.1 q.2.2) (KP ×ˢ Icc 0 1 ×ˢ Icc (-R0) R0))
    (hv_lip : ∀ p ∈ KP, ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨K, hK⟩ (v p s) (Icc (-R0) R0))
    (hv_bd : ∀ p ∈ KP, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R0) R0, |v p s y| ≤ L)
    (hΦ0 : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, Φ p 0 y = y)
    (hΦ_mem : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ p s y ∈ Icc (-R0) R0)
    (hΦ_d : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Φ p t y) (v p s (Φ p s y)) (Icc 0 1) s) :
    ContinuousOn (fun q : P × ℝ × ℝ => Φ q.1 q.2.1 q.2.2) (KP ×ˢ Icc 0 1 ×ˢ Icc (-r) r) := by
  intro ⟨p0, s0, y0⟩ ⟨hp0, hs0, hy0⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: By compactness of `[0, 1] × [-R0, R0]`, choose a neighborhood `U` of `p0` in `KP`
  -- where `|v p s z - v p0 s z| ≤ δ_v`.
  set E_K : ℝ := Real.exp K
  have hEK : 1 ≤ E_K := Real.one_le_exp hK
  set δv : ℝ := ε / (3 * E_K)
  have hδv : 0 < δv := by positivity
  have hU_exists : ∃ U ∈ 𝓝[KP] p0, ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R0) R0,
      |v p s z - v p0 s z| ≤ δv := by
    have hcov : ∀ sz ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0,
        ∃ (U : Set P) (V : Set (ℝ × ℝ)), U ∈ 𝓝[KP] p0 ∧ V ∈ 𝓝 sz ∧
          ∀ p ∈ U, ∀ sz' ∈ V ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0),
            |v p sz'.1 sz'.2 - v p0 sz'.1 sz'.2| < δv := by
      intro sz hsz
      have hc := hv_cont (p0, sz) ⟨hp0, hsz⟩
      rw [ContinuousWithinAt, Metric.tendsto_nhds] at hc
      have hnhds : {q : P × ℝ × ℝ | dist (v q.1 q.2.1 q.2.2) (v p0 sz.1 sz.2) < δv / 2} ∈
          𝓝[KP ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0)] (p0, sz) :=
        hc (δv / 2) (half_pos hδv)
      rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨U, hU, Vw, hVw, hsub⟩ := hnhds
      rw [mem_nhdsWithin] at hVw
      obtain ⟨V, hVopen, hszV, hVsub⟩ := hVw
      refine ⟨U, V, hU, hVopen.mem_nhds hszV, fun p hp sz' hsz' => ?_⟩
      have h1 : |v p sz'.1 sz'.2 - v p0 sz.1 sz.2| < δv / 2 := by
        have := hsub (show (p, sz') ∈ U ×ˢ Vw from ⟨hp, hVsub hsz'⟩)
        simpa only [Set.mem_ofPred_eq, Real.dist_eq] using this
      have h2 : |v p0 sz'.1 sz'.2 - v p0 sz.1 sz.2| < δv / 2 := by
        have hp0U : p0 ∈ U := mem_of_mem_nhdsWithin hp0 hU
        have := hsub (show (p0, sz') ∈ U ×ˢ Vw from ⟨hp0U, hVsub hsz'⟩)
        simpa only [Set.mem_ofPred_eq, Real.dist_eq] using this
      have htri : |v p sz'.1 sz'.2 - v p0 sz'.1 sz'.2| ≤
          |v p sz'.1 sz'.2 - v p0 sz.1 sz.2| + |v p0 sz'.1 sz'.2 - v p0 sz.1 sz.2| := by
        simpa [sub_sub_sub_cancel_right] using abs_sub (v p sz'.1 sz'.2 - v p0 sz.1 sz.2)
          (v p0 sz'.1 sz'.2 - v p0 sz.1 sz.2)
      linarith only [htri, h1, h2]
    choose Uf Vf hUf hVf hUV using hcov
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨F, hFsub, hFfin, hFcov⟩ := hcomp.elim_finite_subcover_image
      (c := fun sz => if h : sz ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0 then interior (Vf sz h) else ∅)
      (fun sz hsz => by simp only [hsz, ↓reduceDIte]; exact isOpen_interior)
      (fun sz hsz => Set.mem_biUnion hsz (by simp only [hsz, ↓reduceDIte]; exact mem_interior_iff_mem_nhds.mpr (hVf sz hsz)))
    refine ⟨⋂ sz ∈ F, if h : sz ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0 then Uf sz h else Set.univ,
      (Filter.biInter_mem hFfin).mpr fun sz hsz => ?_, fun p hp s hs z hz => ?_⟩
    · simp only [hFsub hsz, ↓reduceDIte]; exact hUf sz (hFsub hsz)
    · obtain ⟨sz, hszF, hszV⟩ := Set.mem_iUnion₂.mp (hFcov (show (s, z) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0 from ⟨hs, hz⟩))
      simp only [hFsub hszF, ↓reduceDIte] at hszV
      have hpU : p ∈ Uf sz (hFsub hszF) := by
        have := Set.mem_iInter₂.mp hp sz hszF
        simpa only [hFsub hszF, ↓reduceDIte] using this
      exact (hUV sz (hFsub hszF) p hpU (s, z) ⟨interior_subset hszV, hs, hz⟩).le
  obtain ⟨U, hU, hU_bd⟩ := hU_exists
  -- Step 2: Combine `U` with small balls around `s0` and `y0`:
  set δy : ℝ := ε / (3 * E_K)
  set δs : ℝ := ε / (3 * (L + 1))
  have hδy : 0 < δy := by positivity
  have hδs : 0 < δs := by positivity
  have hmem : U ×ˢ (Metric.ball s0 δs ×ˢ Metric.ball y0 δy) ∈
      𝓝[KP ×ˢ (Icc 0 1 ×ˢ Icc (-r) r)] (p0, s0, y0) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod hU (Filter.prod_mem_prod
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds s0 hδs))
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds y0 hδy)))
  filter_upwards [hmem, self_mem_nhdsWithin] with ⟨p, s, y⟩ ⟨hpU, hsB, hyB⟩ ⟨hpK, hsI, hyI⟩
  rw [Real.dist_eq]
  -- Triangle inequality: `|Φ p s y - Φ p0 s0 y0| ≤ |Φ p s y - Φ p0 s y0| + |Φ p0 s y0 - Φ p0 s0 y0|`.
  have hgron := dist_le_of_approx_trajectories_ODE_of_mem (a := (0 : ℝ)) (b := 1)
    (v := v p0) (K := ⟨K, hK⟩) (s := fun _ => Icc (-R0) R0)
    (f := fun t => Φ p t y) (f' := fun t => v p t (Φ p t y))
    (g := fun t => Φ p0 t y0) (g' := fun t => v p0 t (Φ p0 t y0))
    (εf := δv) (εg := 0) (δ := |y - y0|)
    (fun t ht => hv_lip p0 hp0 t ⟨ht.1, ht.2.le⟩)
    (HasDerivWithinAt.continuousOn (hΦ_d p hpK y hyI))
    (fun t ht => (hΦ_d p hpK y hyI t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico ht))
    (fun t ht => by
      rw [Real.dist_eq]
      exact hU_bd p hpU t ⟨ht.1, ht.2.le⟩ (Φ p t y) (hΦ_mem p hpK y hyI t ⟨ht.1, ht.2.le⟩))
    (fun t ht => hΦ_mem p hpK y hyI t ⟨ht.1, ht.2.le⟩)
    (HasDerivWithinAt.continuousOn (hΦ_d p0 hp0 y0 hy0))
    (fun t ht => (hΦ_d p0 hp0 y0 hy0 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico ht))
    (fun _ _ => by simp)
    (fun t ht => hΦ_mem p0 hp0 y0 hy0 t ⟨ht.1, ht.2.le⟩)
    (by rw [hΦ0 p hpK y hyI, hΦ0 p0 hp0 y0 hy0, Real.dist_eq])
    s hsI
  have h1 : |Φ p s y - Φ p0 s y0| ≤ (|y - y0| + δv) * E_K := by
    rw [Real.dist_eq, add_zero, sub_zero] at hgron
    have hgb : gronwallBound |y - y0| K δv s ≤ (|y - y0| + δv) * E_K := by
      unfold gronwallBound
      split_ifs with hK0
      · have h1' : |y - y0| + δv * s ≤ |y - y0| + δv := by nlinarith only [hδv, hsI.2]
        have h2' : |y - y0| + δv ≤ (|y - y0| + δv) * E_K :=
          le_mul_of_one_le_right (add_nonneg (abs_nonneg _) hδv.le) hEK
        linarith only [h1', h2']
      · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
        have hKs : K * s ≤ K := by nlinarith only [hKpos, hsI.2]
        have hexp_le : Real.exp (K * s) ≤ E_K := Real.exp_le_exp.mpr hKs
        -- `(exp(K s) - 1) / K ≤ s * exp(K s) ≤ E_K`
        have hexp_sub : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
          have h := Real.add_one_le_exp (-(K * s))
          have hpos : 0 < Real.exp (K * s) := Real.exp_pos _
          have hmul : (-(K * s) + 1) * Real.exp (K * s) ≤ 1 := by
            calc (-(K * s) + 1) * Real.exp (K * s)
              _ ≤ Real.exp (-(K * s)) * Real.exp (K * s) := mul_le_mul_of_nonneg_right h hpos.le
              _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linarith only [hmul]
        have hdiv : (Real.exp (K * s) - 1) / K ≤ E_K := by
          rw [div_le_iff₀ hKpos]
          calc Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := hexp_sub
            _ ≤ K * 1 * E_K := by
                have := mul_le_mul hsI.2 hexp_le (Real.exp_pos _).le zero_le_one
                nlinarith only [this, hKpos]
            _ = E_K * K := by ring
        calc |y - y0| * Real.exp (K * s) + δv / K * (Real.exp (K * s) - 1)
          _ = |y - y0| * Real.exp (K * s) + δv * ((Real.exp (K * s) - 1) / K) := by ring
          _ ≤ |y - y0| * E_K + δv * E_K :=
              add_le_add (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hdiv hδv.le)
          _ = (|y - y0| + δv) * E_K := by ring
    exact hgron.trans hgb
  -- Second term: `|Φ p0 s y0 - Φ p0 s0 y0| ≤ L * |s - s0|` by MVT:
  have h2 : |Φ p0 s y0 - Φ p0 s0 y0| ≤ L * |s - s0| := by
    have hlip := lipschitzOnWith_Icc_of_hasDerivWithinAt_le hL
      (fun t ht => hΦ_d p0 hp0 y0 hy0 t ht)
      (fun t ht => hv_bd p0 hp0 t ht (Φ p0 t y0) (hΦ_mem p0 hp0 y0 hy0 t ht))
    have h := hlip.dist_le_mul s hsI s0 hs0
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  have hy_lt : |y - y0| < δy := by simpa only [Metric.mem_ball, Real.dist_eq] using hyB
  have hs_lt : |s - s0| < δs := by simpa only [Metric.mem_ball, Real.dist_eq] using hsB
  have htri : |Φ p s y - Φ p0 s0 y0| ≤ |Φ p s y - Φ p0 s y0| + |Φ p0 s y0 - Φ p0 s0 y0| := by
    simpa [sub_add_sub_cancel] using abs_add_le (Φ p s y - Φ p0 s y0) (Φ p0 s y0 - Φ p0 s0 y0)
  have h1' : |Φ p s y - Φ p0 s y0| < 2 * ε / 3 := by
    have hEK_pos : 0 < E_K := Real.exp_pos K
    have : (|y - y0| + δv) * E_K < (δy + δv) * E_K := mul_lt_mul_of_pos_right (by linarith only [hy_lt]) hEK_pos
    have heq : (δy + δv) * E_K = 2 * ε / 3 := by dsimp only [δy, δv]; field_simp [hEK_pos.ne']; ring
    linarith only [h1, this, heq]
  have h2' : |Φ p0 s y0 - Φ p0 s0 y0| < ε / 3 := by
    have hL1 : 0 < L + 1 := by linarith only [hL]
    have hle : L * |s - s0| ≤ (L + 1) * |s - s0| := by nlinarith only [abs_nonneg (s - s0)]
    have hlt : (L + 1) * |s - s0| < (L + 1) * δs := mul_lt_mul_of_pos_left hs_lt hL1
    have heq : (L + 1) * δs = ε / 3 := by dsimp only [δs]; field_simp [hL1.ne']
    linarith only [h2, hle, hlt, heq]
  linarith only [htri, h1', h2']

/-! ### 3. `C^3` Regularity in `y` of the 1D Flow (Exact Difference-Quotient Formula) -/

/-- Rescaling `[0, s]` to `[0, 1]`: `∫ τ in 0..s, f τ = s * ∫ u in 0..1, f (s * u)`. -/
private lemma integral_zero_to_s_rescale (s : ℝ) (f : ℝ → ℝ) :
    ∫ τ in (0 : ℝ)..s, f τ = s * ∫ u in (0 : ℝ)..1, f (s * u) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f hs
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- Helper: `HasDerivWithinAt` for `y ↦ ∫ τ in 0..s, F τ y` on `Icc (-r) r` for `s ∈ [0, 1]`. -/
private lemma hasDerivWithinAt_integral_zero_s {r s : ℝ} (_hr : 0 < r) (hs : s ∈ Icc (0 : ℝ) 1)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.2 p.1) (Icc (-r) r ×ˢ Icc 0 1))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.2 p.1) (Icc (-r) r ×ˢ Icc 0 1))
    (hderiv : ∀ y ∈ Icc (-r) r, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun z => F τ z) (F' τ y) (Icc (-r) r) y)
    {y : ℝ} (hy : y ∈ Icc (-r) r) :
    HasDerivWithinAt (fun z => ∫ τ in (0 : ℝ)..s, F τ z)
      (∫ τ in (0 : ℝ)..s, F' τ y) (Icc (-r) r) y := by
  have h1 : (fun z => ∫ τ in (0 : ℝ)..s, F τ z) = fun z => s * ∫ u in (0 : ℝ)..1, F (s * u) z := by
    ext z; exact integral_zero_to_s_rescale s (fun τ => F τ z)
  rw [h1, integral_zero_to_s_rescale s (fun τ => F' τ y)]
  refine (hasDerivWithinAt_integral_Icc (a := -r) (b := r)
    (K := fun z u => F (s * u) z) (K' := fun z u => F' (s * u) z)
    (hF_cont.comp (continuousOn_fst.prodMk (continuousOn_const.mul continuousOn_snd))
      (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) =>
        ⟨hp.1, ⟨mul_nonneg hs.1 hp.2.1, by dsimp only [Pi.mul_apply]; nlinarith only [hs.1, hs.2, hp.2.1, hp.2.2]⟩⟩))
    (hF'_cont.comp (continuousOn_fst.prodMk (continuousOn_const.mul continuousOn_snd))
      (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) =>
        ⟨hp.1, ⟨mul_nonneg hs.1 hp.2.1, by dsimp only [Pi.mul_apply]; nlinarith only [hs.1, hs.2, hp.2.1, hp.2.2]⟩⟩))
    (fun z hz u hu => hderiv z hz (s * u) ⟨mul_nonneg hs.1 hu.1, by nlinarith only [hs.1, hs.2, hu.1, hu.2]⟩)
    hy).const_mul s

/-- Helper: continuity of `(s, y) ↦ ∫ τ in 0..s, F τ y` on `[0, 1] × [-r, r]`. -/
private lemma continuousOn_integral_zero_s {r : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..p.1, F τ p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) := by
  have heq : EqOn (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..p.1, F τ p.2)
      (fun p : ℝ × ℝ => p.1 * ∫ u in (0 : ℝ)..1, F (p.1 * u) p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) :=
    fun p _ => integral_zero_to_s_rescale p.1 (fun τ => F τ p.2)
  refine (continuousOn_fst.mul ?_).congr heq
  -- Use `continuousOn_integral_param` from `PCCoordWTCont`? Even simpler: `F(s*u, y)` is uniformly continuous on compact `[0,1] × [-r,r] × [0,1]`!
  intro ⟨s0, y0⟩ ⟨hs0, hy0⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set G : (ℝ × ℝ) × ℝ → ℝ := fun q => F (q.1.1 * q.2) q.1.2
  have hGc : ContinuousOn G ((Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) ×ˢ Icc 0 1) :=
    hF.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1 * q.2, q.1.2)).continuousOn
      (fun q hq => ⟨⟨mul_nonneg hq.1.1.1 hq.2.1, by nlinarith only [hq.1.1.1, hq.1.1.2, hq.2.1, hq.2.2]⟩, hq.1.2⟩)
  have hcomp : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hGc)
    (ε / 2) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (s0, y0) hδ), self_mem_nhdsWithin] with p hdist hp
  rw [Real.dist_eq]
  have hdiff : (∫ u in (0 : ℝ)..1, F (p.1 * u) p.2) - (∫ u in (0 : ℝ)..1, F (s0 * u) y0) =
      ∫ u in (0 : ℝ)..1, (F (p.1 * u) p.2 - F (s0 * u) y0) := by
    have h1 : IntervalIntegrable (fun u => F (p.1 * u) p.2) volume 0 1 :=
      (hGc.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hp, hu⟩)).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable (fun u => F (s0 * u) y0) volume 0 1 :=
      (hGc.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨⟨hs0, hy0⟩, hu⟩)).intervalIntegrable_of_Icc zero_le_one
    exact (intervalIntegral.integral_sub h1 h2).symm
  rw [hdiff]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun u => F (p.1 * u) p.2 - F (s0 * u) y0) (C := ε / 2) (fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hd : dist (p, u) ((s0, y0), u) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact Metric.mem_ball.mp hdist
      have hsp := (hδ_spec (p, u) ⟨hp, huI⟩ ((s0, y0), u) ⟨⟨hs0, hy0⟩, huI⟩ hd).le
      dsimp only [G] at hsp
      simpa only [Real.norm_eq_abs, ← Real.dist_eq] using hsp)
  have hle' : |∫ u in (0 : ℝ)..1, (F (p.1 * u) p.2 - F (s0 * u) y0)| ≤ ε / 2 := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hle
  linarith only [hle', hε]

/-- **1D Flow `C^3` Regularity**: if `v(s, ·)` is `C^3` on `[-R0, R0]` with `∂_y^j v` continuous on
`[0, 1] × [-R0, R0]` and `|∂_y^j v| ≤ Mv` (`j = 1, 2, 3`), then the flow `Φ(s, ·)` is `C^3` on
`[-r, r]` for every `s ∈ [0, 1]`, with:
- exact variational derivative `∂_y Φ(s, y) = exp(∫_0^s v_1(τ, Φ(τ, y)) dτ)`,
- uniform lower bound `exp (-Mv) ≤ ∂_y Φ(s, y)`,
- uniform upper bounds on `|∂_y^i Φ(s, y)|` (`i = 1, 2, 3`) depending ONLY on `Mv`. -/
theorem flow1D_C3 {R0 r Mv : ℝ} (hR0 : 0 < R0) (hr : 0 < r) (hMv : 0 ≤ Mv)
    {v : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hv_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (v s) (Icc (-R0) R0))
    (hv_cont : ∀ j ≤ 3, ContinuousOn
      (fun p : ℝ × ℝ => iteratedDerivWithin j (v p.1) (Icc (-R0) R0) p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0))
    (hv_bd : ∀ j ∈ Icc 1 3, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R0) R0,
      |iteratedDerivWithin j (v s) (Icc (-R0) R0) y| ≤ Mv)
    (hΦ0 : ∀ y ∈ Icc (-r) r, Φ 0 y = y)
    (hΦ_mem : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1, Φ s y ∈ Icc (-R0) R0)
    (hΦ_d : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Φ t y) (v s (Φ s y)) (Icc 0 1) s)
    (hΦ_lip : ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, ∀ s ∈ Icc (0 : ℝ) 1,
      |Φ s y₁ - Φ s y₂| ≤ Real.exp (Mv * s) * |y₁ - y₂|) :
    let v1 : ℝ → ℝ → ℝ := fun s z => derivWithin (v s) (Icc (-R0) R0) z
    let E : ℝ := Real.exp Mv
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
      HasDerivWithinAt (fun z => Φ s z) (Real.exp (∫ τ in (0 : ℝ)..s, v1 τ (Φ τ y))) (Icc (-r) r) y) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (fun z => Φ s z) (Icc (-r) r)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r, Real.exp (-Mv) ≤ derivWithin (fun z => Φ s z) (Icc (-r) r) y) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
      |iteratedDerivWithin 1 (fun z => Φ s z) (Icc (-r) r) y| ≤ E ∧
      |iteratedDerivWithin 2 (fun z => Φ s z) (Icc (-r) r) y| ≤ Mv * E ^ 2 ∧
      |iteratedDerivWithin 3 (fun z => Φ s z) (Icc (-r) r) y| ≤ Mv * E ^ 3 + 2 * Mv ^ 2 * E ^ 3) := by
  intro v1 E
  have hudR : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  have hudr : UniqueDiffOn ℝ (Icc (-r) r) := uniqueDiffOn_Icc (by linarith only [hr])
  set v2 : ℝ → ℝ → ℝ := fun s z => iteratedDerivWithin 2 (v s) (Icc (-R0) R0) z
  set v3 : ℝ → ℝ → ℝ := fun s z => iteratedDerivWithin 3 (v s) (Icc (-R0) R0) z
  have hv1_cont : ContinuousOn (fun p : ℝ × ℝ => v1 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0) := by
    simpa only [v1, iteratedDerivWithin_one] using hv_cont 1 (by omega)
  have hv2_cont : ContinuousOn (fun p : ℝ × ℝ => v2 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0) :=
    hv_cont 2 (by omega)
  have hv3_cont : ContinuousOn (fun p : ℝ × ℝ => v3 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0) :=
    hv_cont 3 le_rfl
  have hv1_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R0) R0, |v1 s z| ≤ Mv := fun s hs z hz => by
    simpa only [v1, iteratedDerivWithin_one] using hv_bd 1 ⟨le_rfl, by omega⟩ s hs z hz
  have hv2_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R0) R0, |v2 s z| ≤ Mv :=
    fun s hs z hz => hv_bd 2 ⟨by omega, by omega⟩ s hs z hz
  have hv3_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R0) R0, |v3 s z| ≤ Mv :=
    fun s hs z hz => hv_bd 3 ⟨by omega, le_rfl⟩ s hs z hz
  have hv1_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R0) R0,
      HasDerivWithinAt (v1 s) (v2 s z) (Icc (-R0) R0) z := by
    intro s hs z hz
    have hcd2 : ContDiffOn ℝ 2 (v s) (Icc (-R0) R0) := (hv_cd s hs).of_le (by norm_num)
    have hcd1 : ContDiffOn ℝ 1 (v1 s) (Icc (-R0) R0) := by
      have := (contDiffOn_succ_iff_derivWithin hudR (n := (1 : ℕ∞))).mp hcd2
      exact this.2.2
    have hd := (hcd1.differentiableOn one_ne_zero z hz).hasDerivWithinAt
    have heq : derivWithin (v1 s) (Icc (-R0) R0) z = v2 s z := by
      dsimp only [v1, v2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rwa [heq] at hd
  have hv2_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R0) R0,
      HasDerivWithinAt (v2 s) (v3 s z) (Icc (-R0) R0) z := by
    intro s hs z hz
    have hcd2 : ContDiffOn ℝ 2 (v1 s) (Icc (-R0) R0) :=
      ((contDiffOn_succ_iff_derivWithin hudR (n := (2 : ℕ∞))).mp (hv_cd s hs)).2.2
    have hcd1 : ContDiffOn ℝ 1 (v2 s) (Icc (-R0) R0) := by
      have h := ((contDiffOn_succ_iff_derivWithin hudR (n := (1 : ℕ∞))).mp hcd2).2.2
      have heq : EqOn (derivWithin (v1 s) (Icc (-R0) R0)) (v2 s) (Icc (-R0) R0) := fun w _ => by
        dsimp only [v1, v2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact h.congr (fun w hw => (heq hw).symm)
    have hd := (hcd1.differentiableOn one_ne_zero z hz).hasDerivWithinAt
    have heq : derivWithin (v2 s) (Icc (-R0) R0) z = v3 s z :=
      congrFun (iteratedDerivWithin_succ (f := v s) (n := 2)).symm z
    rwa [heq] at hd
  -- Joint continuity of `Φ` on `[0, 1] × [-r, r]`:
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) := by
    have hv0_cont : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-R0) R0) := by
      simpa only [iteratedDerivWithin_zero] using hv_cont 0 (Nat.zero_le 3)
    obtain ⟨L0, hL0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hv0_cont
    set L : ℝ := max L0 0
    have hLip : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨Mv, hMv⟩ (v s) (Icc (-R0) R0) := fun s hs =>
      lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv
        (fun z hz => (((hv_cd s hs).of_le (by norm_num)).differentiableOn one_ne_zero z hz).hasDerivWithinAt)
        (fun z hz => hv1_bd s hs z hz)
    have hc := flow1D_joint_cont (P := Unit) (KP := {()}) (R0 := R0) (r := r) (L := L) (K := Mv)
      (le_max_right _ _) hMv (v := fun _ => v) (Φ := fun _ => Φ)
      (hv0_cont.comp continuous_snd.continuousOn (fun p hp => hp.2))
      (fun _ _ s hs => hLip s hs)
      (fun _ _ s hs y hy => (by simpa only [Real.norm_eq_abs] using hL0 (s, y) ⟨hs, hy⟩ : |v s y| ≤ L0).trans (le_max_left _ _))
      (fun _ _ y hy => hΦ0 y hy) (fun _ _ y hy s hs => hΦ_mem y hy s hs)
      (fun _ _ y hy s hs => hΦ_d y hy s hs)
    exact hc.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨Set.mem_singleton (), hp⟩)
  -- Step 1: Exact variational derivative `∂_y Φ(s, y) = exp(∫_0^s v1(τ, Φ(τ, y)) dτ)`!
  set J : ℝ → ℝ → ℝ := fun s y => Real.exp (∫ τ in (0 : ℝ)..s, v1 τ (Φ τ y))
  have hΦ_dy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y0 ∈ Icc (-r) r,
      HasDerivWithinAt (fun y => Φ s y) (J s y0) (Icc (-r) r) y0 := by
    intro s hs y0 hy0
    rw [hasDerivWithinAt_iff_tendsto_slope]
    -- For every `y ∈ Icc (-r) r \ {y0}`, the difference quotient `q(t) = (Φ t y - Φ t y0) / (y - y0)`
    -- satisfies `q(t) = exp(∫_0^t a_y(τ) dτ)` where `a_y(τ) = ∫_0^1 v1(τ, Φ τ y0 + θ(Φ τ y - Φ τ y0)) dθ`!
    have hslope_eq : ∀ y ∈ Icc (-r) r \ {y0},
        slope (fun z => Φ s z) y0 y =
          Real.exp (∫ τ in (0 : ℝ)..s, ∫ θ in (0 : ℝ)..1,
            v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) := by
      intro y ⟨hy, hyne⟩
      set q : ℝ → ℝ := fun t => (Φ t y - Φ t y0) / (y - y0)
      set a : ℝ → ℝ := fun τ => ∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))
      have hne : y - y0 ≠ 0 := sub_ne_zero.mpr hyne
      have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := by
        have hG : ContinuousOn (fun p : ℝ × ℝ => v1 p.1 (Φ p.1 y0 + p.2 * (Φ p.1 y - Φ p.1 y0)))
            (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
          have hΦy : ContinuousOn (fun τ => Φ τ y) (Icc 0 1) := (HasDerivWithinAt.continuousOn (hΦ_d y hy))
          have hΦy0 : ContinuousOn (fun τ => Φ τ y0) (Icc 0 1) := (HasDerivWithinAt.continuousOn (hΦ_d y0 hy0))
          refine hv1_cont.comp (continuousOn_fst.prodMk
            ((hΦy0.comp continuousOn_fst (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.1)).add
              (continuousOn_snd.mul ((hΦy.comp continuousOn_fst
                (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.1)).sub
                (hΦy0.comp continuousOn_fst
                  (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.1))))))
            (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => ⟨hp.1, ?_⟩)
          have h1 := hΦ_mem y0 hy0 p.1 hp.1
          have h2 := hΦ_mem y hy p.1 hp.1
          have hconv := convex_Icc (-R0) R0 h1 h2 (sub_nonneg.mpr hp.2.2) hp.2.1 (by ring)
          rw [smul_eq_mul, smul_eq_mul,
            show (1 - p.2) * Φ p.1 y0 + p.2 * Φ p.1 y = Φ p.1 y0 + p.2 * (Φ p.1 y - Φ p.1 y0) by ring] at hconv
          exact hconv
        exact continuousOn_integral_Icc hG
      -- FTC: `v τ (Φ τ y) - v τ (Φ τ y0) = a τ * (Φ τ y - Φ τ y0)`
      have hftc : ∀ τ ∈ Icc (0 : ℝ) 1, v τ (Φ τ y) - v τ (Φ τ y0) = a τ * (Φ τ y - Φ τ y0) := by
        intro τ hτ
        set z0 := Φ τ y0
        set dz := Φ τ y - Φ τ y0
        have hmem_θ : ∀ θ ∈ Icc (0 : ℝ) 1, z0 + θ * dz ∈ Icc (-R0) R0 := fun θ hθ => by
          have hconv := convex_Icc (-R0) R0 (hΦ_mem y0 hy0 τ hτ) (hΦ_mem y hy τ hτ)
            (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
          simpa only [smul_eq_mul, z0, dz, show (1 - θ) * Φ τ y0 + θ * Φ τ y =
            Φ τ y0 + θ * (Φ τ y - Φ τ y0) by ring] using hconv
        have hF_d : ∀ θ ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun u => v τ (z0 + u * dz)) (v1 τ (z0 + θ * dz) * dz) (Icc 0 1) θ := by
          intro θ hθ
          have hv_d := (((hv_cd τ hτ).of_le (by norm_num)).differentiableOn one_ne_zero
            (z0 + θ * dz) (hmem_θ θ hθ)).hasDerivWithinAt
          have haff : HasDerivWithinAt (fun u => z0 + u * dz) dz (Icc 0 1) θ :=
            (((hasDerivWithinAt_id θ (Icc (0 : ℝ) 1)).mul_const dz).const_add z0).congr_deriv (by ring)
          exact hv_d.comp θ haff hmem_θ
        have hcont_d : ContinuousOn (fun θ => v1 τ (z0 + θ * dz) * dz) (Icc 0 1) :=
          ((hv1_cont.comp (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_id.mul continuousOn_const)))
            (fun θ hθ => ⟨hτ, hmem_θ θ hθ⟩)).mul continuousOn_const)
        have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := (0 : ℝ)) (b := 1)
          (by rw [uIcc_of_le zero_le_one]; exact HasDerivWithinAt.continuousOn hF_d)
          (fun θ hθ => by
            rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hθ
            exact (hF_d θ ⟨hθ.1.le, hθ.2.le⟩).mono_of_mem_nhdsWithin
              (nhdsWithin_mono θ Ioi_subset_Ici_self (mem_nhdsWithin_Ici_of_Ico ⟨hθ.1.le, hθ.2⟩)))
          (hcont_d.intervalIntegrable_of_Icc zero_le_one)
        simp only [one_mul, zero_mul, add_zero, z0, dz, add_sub_cancel] at hint
        rw [← hint, intervalIntegral.integral_mul_const]
      -- Now `d/dt [q(t) * exp(-∫_0^t a)] = 0` on `[0, 1]`, and at `t = 0` it equals `1`:
      set H : ℝ → ℝ := fun t => q t * Real.exp (-∫ τ in (0 : ℝ)..t, a τ)
      have hH_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H 0 (Icc 0 1) t := by
        intro t ht
        have hq_d : HasDerivWithinAt q (a t * q t) (Icc 0 1) t := by
          have hd := ((hΦ_d y hy t ht).sub (hΦ_d y0 hy0 t ht)).div_const (y - y0)
          refine hd.congr_deriv ?_
          rw [hftc t ht]; dsimp only [q]; ring
        have hint_d : HasDerivWithinAt (fun u => ∫ τ in (0 : ℝ)..u, a τ) (a t) (Icc 0 1) t :=
          hasDerivWithinAt_integral_right_Icc (left_mem_Icc.mpr zero_le_one) ha_cont ht
        have hexp_d : HasDerivWithinAt (fun u => Real.exp (-∫ τ in (0 : ℝ)..u, a τ))
            (Real.exp (-∫ τ in (0 : ℝ)..t, a τ) * (-a t)) (Icc 0 1) t :=
          (hint_d.neg).exp
        refine (hq_d.mul hexp_d).congr_deriv ?_; ring
      have hHs : H s = H 0 :=
        Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
          (fun t ht => (hH_d t ht).differentiableWithinAt)
          (fun t ht => by
            have := (hH_d t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
            simpa using this)
          hs (left_mem_Icc.mpr zero_le_one)
      have hH0 : H 0 = 1 := by
        dsimp only [H, q]
        rw [hΦ0 y hy, hΦ0 y0 hy0, div_self hne, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
      rw [hH0] at hHs
      dsimp only [H, q] at hHs
      have hqs : (Φ s y - Φ s y0) / (y - y0) = Real.exp (∫ τ in (0 : ℝ)..s, a τ) := by
        have hpos : Real.exp (-∫ τ in (0 : ℝ)..s, a τ) ≠ 0 := (Real.exp_pos _).ne'
        have hmul := congrArg (· * Real.exp (∫ τ in (0 : ℝ)..s, a τ)) hHs
        simpa only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] using hmul
      simpa only [slope_def_field] using hqs
    -- Now show `exp(∫_0^s a_y(τ) dτ) → exp(∫_0^s v1(τ, Φ τ y0) dτ)` as `y → y0`:
    refine Filter.Tendsto.congr' (f₁ := fun y => Real.exp (∫ τ in (0 : ℝ)..s,
        ∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hslope_eq y hy).symm) ?_
    refine (Real.continuous_exp.tendsto _).comp ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- `|a_y(τ) - v1(τ, Φ τ y0)| ≤ Mv * |Φ τ y - Φ τ y0| ≤ Mv * E * |y - y0|`!
    have hdiff_bd : ∀ y ∈ Icc (-r) r,
        |(∫ τ in (0 : ℝ)..s, ∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) -
          (∫ τ in (0 : ℝ)..s, v1 τ (Φ τ y0))| ≤ Mv * E * |y - y0| := by
      intro y hy
      have hv1_lip : ∀ τ ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨Mv, hMv⟩ (v1 τ) (Icc (-R0) R0) := fun τ hτ =>
        lipschitzOnWith_Icc_of_hasDerivWithinAt_le hMv
          (fun z hz => hv1_deriv τ hτ z hz)
          (fun z hz => hv2_bd τ hτ z hz)
      have ha_int : IntervalIntegrable
          (fun τ => ∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) volume 0 s := by
        have hG : ContinuousOn (fun p : ℝ × ℝ => v1 p.1 (Φ p.1 y0 + p.2 * (Φ p.1 y - Φ p.1 y0)))
            (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
          have hΦy : ContinuousOn (fun τ => Φ τ y) (Icc 0 1) := HasDerivWithinAt.continuousOn (hΦ_d y hy)
          have hΦy0 : ContinuousOn (fun τ => Φ τ y0) (Icc 0 1) := HasDerivWithinAt.continuousOn (hΦ_d y0 hy0)
          refine hv1_cont.comp (continuousOn_fst.prodMk
            ((hΦy0.comp continuousOn_fst (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.1)).add
              (continuousOn_snd.mul ((hΦy.comp continuousOn_fst
                (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.1)).sub
                (hΦy0.comp continuousOn_fst
                  (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.1))))))
            (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => ⟨hp.1, ?_⟩)
          have hconv := convex_Icc (-R0) R0 (hΦ_mem y0 hy0 p.1 hp.1) (hΦ_mem y hy p.1 hp.1)
            (sub_nonneg.mpr hp.2.2) hp.2.1 (by ring)
          rw [smul_eq_mul, smul_eq_mul,
            show (1 - p.2) * Φ p.1 y0 + p.2 * Φ p.1 y = Φ p.1 y0 + p.2 * (Φ p.1 y - Φ p.1 y0) by ring] at hconv
          exact hconv
        exact ((continuousOn_integral_Icc hG).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hv1_int : IntervalIntegrable (fun τ => v1 τ (Φ τ y0)) volume 0 s :=
        ((hv1_cont.comp (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn (hΦ_d y0 hy0)))
          (fun τ hτ => ⟨hτ, hΦ_mem y0 hy0 τ hτ⟩)).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      rw [← intervalIntegral.integral_sub ha_int hv1_int]
      have hpt : ∀ τ ∈ uIoc (0 : ℝ) s,
          |(∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) - v1 τ (Φ τ y0)| ≤
            Mv * E * |y - y0| := by
        intro τ hτ
        rw [uIoc_of_le hs.1] at hτ
        have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hs.2⟩
        have h1 : (∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) - v1 τ (Φ τ y0) =
            ∫ θ in (0 : ℝ)..1, (v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0)) - v1 τ (Φ τ y0)) := by
          have hmem_θ : ∀ θ ∈ Icc (0 : ℝ) 1, Φ τ y0 + θ * (Φ τ y - Φ τ y0) ∈ Icc (-R0) R0 := fun θ hθ => by
            have hconv := convex_Icc (-R0) R0 (hΦ_mem y0 hy0 τ hτI) (hΦ_mem y hy τ hτI)
              (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
            simpa only [smul_eq_mul, show (1 - θ) * Φ τ y0 + θ * Φ τ y =
              Φ τ y0 + θ * (Φ τ y - Φ τ y0) by ring] using hconv
          have hc : ContinuousOn (fun θ => v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) (Icc 0 1) :=
            hv1_cont.comp (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_id.mul continuousOn_const)))
              (fun θ hθ => ⟨hτI, hmem_θ θ hθ⟩)
          rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, one_smul]
        rw [h1]
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (f := fun θ => v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0)) - v1 τ (Φ τ y0)) (C := Mv * E * |y - y0|)
          (fun θ hθ => by
            rw [uIoc_of_le zero_le_one] at hθ
            have hθI : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
            have hmem_θ : Φ τ y0 + θ * (Φ τ y - Φ τ y0) ∈ Icc (-R0) R0 := by
              have hconv := convex_Icc (-R0) R0 (hΦ_mem y0 hy0 τ hτI) (hΦ_mem y hy τ hτI)
                (sub_nonneg.mpr hθI.2) hθI.1 (by ring)
              simpa only [smul_eq_mul, show (1 - θ) * Φ τ y0 + θ * Φ τ y =
                Φ τ y0 + θ * (Φ τ y - Φ τ y0) by ring] using hconv
            have hlip := (hv1_lip τ hτI).dist_le_mul _ hmem_θ _ (hΦ_mem y0 hy0 τ hτI)
            simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hθI.1] at hlip
            have hΦd := hΦ_lip y hy y0 hy0 τ hτI
            have hexp_le : Real.exp (Mv * τ) ≤ E := Real.exp_le_exp.mpr (by nlinarith only [hMv, hτI.2])
            have h3 : θ * |Φ τ y - Φ τ y0| ≤ E * |y - y0| := by
              calc θ * |Φ τ y - Φ τ y0| ≤ 1 * |Φ τ y - Φ τ y0| := mul_le_mul_of_nonneg_right hθI.2 (abs_nonneg _)
                _ = |Φ τ y - Φ τ y0| := one_mul _
                _ ≤ Real.exp (Mv * τ) * |y - y0| := hΦd
                _ ≤ E * |y - y0| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
            have hlip' : |v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0)) - v1 τ (Φ τ y0)| ≤ Mv * (E * |y - y0|) :=
              hlip.trans (mul_le_mul_of_nonneg_left h3 hMv)
            simpa only [Real.norm_eq_abs, mul_assoc] using hlip')
        have h2' : |∫ θ in (0 : ℝ)..1, (v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0)) - v1 τ (Φ τ y0))| ≤ Mv * E * |y - y0| := by
          simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h2
        exact h2'
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun τ => (∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) - v1 τ (Φ τ y0))
        (C := Mv * E * |y - y0|) (fun τ hτ => by simpa only [Real.norm_eq_abs] using hpt τ hτ)
      have h3' : |∫ τ in (0 : ℝ)..s, ((∫ θ in (0 : ℝ)..1, v1 τ (Φ τ y0 + θ * (Φ τ y - Φ τ y0))) - v1 τ (Φ τ y0))| ≤
          Mv * E * |y - y0| * s := by
        simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using h3
      exact h3'.trans (mul_le_of_le_one_right (by positivity) hs.2)
    set δ := ε / (Mv * E + 1)
    have hδ : 0 < δ := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y0 hδ), self_mem_nhdsWithin] with y hyB hyS
    rw [Real.dist_eq]
    have hlt : |y - y0| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hyB
    have hbd := hdiff_bd y hyS.1
    have hpos : 0 < Mv * E + 1 := by positivity
    have hle : Mv * E * |y - y0| ≤ (Mv * E + 1) * |y - y0| := by nlinarith only [abs_nonneg (y - y0)]
    have hlt2 : (Mv * E + 1) * |y - y0| < (Mv * E + 1) * δ := mul_lt_mul_of_pos_left hlt hpos
    have heq : (Mv * E + 1) * δ = ε := by dsimp only [δ]; field_simp [hpos.ne']
    linarith only [hbd, hle, hlt2, heq]
  -- Continuity and bounds on `J`:
  have hJ_cont : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) := by
    refine Real.continuous_exp.comp_continuousOn (continuousOn_integral_zero_s (F := fun τ y => v1 τ (Φ τ y)) ?_)
    exact hv1_cont.comp (continuousOn_fst.prodMk hΦ_cont)
      (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) => ⟨hp.1, hΦ_mem p.2 hp.2 p.1 hp.1⟩)
  have hJ_bounds : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r, Real.exp (-Mv) ≤ J s y ∧ J s y ≤ E := by
    intro s hs y hy
    have hint_bd : |∫ τ in (0 : ℝ)..s, v1 τ (Φ τ y)| ≤ Mv := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun τ => v1 τ (Φ τ y)) (C := Mv) (fun τ hτ => by
          rw [uIoc_of_le hs.1] at hτ
          have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hs.2⟩
          simpa only [Real.norm_eq_abs] using hv1_bd τ hτI (Φ τ y) (hΦ_mem y hy τ hτI))
      have h' : |∫ τ in (0 : ℝ)..s, v1 τ (Φ τ y)| ≤ Mv * s := by
        simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using h
      exact h'.trans (mul_le_of_le_one_right hMv hs.2)
    have habs := abs_le.mp hint_bd
    exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩
  -- Step 2: Differentiate `J(s, y)` once to get `J₂(s, y) = J(s, y) * ∫_0^s v2(τ, Φ τ y) * J(τ, y) dτ`:
  set I2 : ℝ → ℝ → ℝ := fun s y => ∫ τ in (0 : ℝ)..s, v2 τ (Φ τ y) * J τ y
  set J2 : ℝ → ℝ → ℝ := fun s y => J s y * I2 s y
  have hJ_dy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
      HasDerivWithinAt (fun z => J s z) (J2 s y) (Icc (-r) r) y := by
    intro s hs y hy
    have hΦ_sw : ContinuousOn (fun p : ℝ × ℝ => Φ p.2 p.1) (Icc (-r) r ×ˢ Icc (0 : ℝ) 1) :=
      hΦ_cont.comp continuous_swap.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hp.1⟩)
    have hJ_sw : ContinuousOn (fun p : ℝ × ℝ => J p.2 p.1) (Icc (-r) r ×ˢ Icc (0 : ℝ) 1) :=
      hJ_cont.comp continuous_swap.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hp.1⟩)
    have hI1_d : HasDerivWithinAt (fun z => ∫ τ in (0 : ℝ)..s, v1 τ (Φ τ z)) (I2 s y) (Icc (-r) r) y :=
      hasDerivWithinAt_integral_zero_s hr hs
        (hv1_cont.comp (continuousOn_snd.prodMk hΦ_sw)
          (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hΦ_mem p.1 hp.1 p.2 hp.2⟩))
        ((hv2_cont.comp (continuousOn_snd.prodMk hΦ_sw)
          (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hΦ_mem p.1 hp.1 p.2 hp.2⟩)).mul hJ_sw)
        (fun z hz τ hτ => (hv1_deriv τ hτ (Φ τ z) (hΦ_mem z hz τ hτ)).comp z (hΦ_dy τ hτ z hz)
          (fun w hw => hΦ_mem w hw τ hτ))
        hy
    exact hI1_d.exp
  have hI2_cont : ContinuousOn (fun p : ℝ × ℝ => I2 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) :=
    continuousOn_integral_zero_s (F := fun τ y => v2 τ (Φ τ y) * J τ y)
      ((hv2_cont.comp (continuousOn_fst.prodMk hΦ_cont)
        (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) => ⟨hp.1, hΦ_mem p.2 hp.2 p.1 hp.1⟩)).mul hJ_cont)
  have hJ2_cont : ContinuousOn (fun p : ℝ × ℝ => J2 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) :=
    hJ_cont.mul hI2_cont
  have hI2_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r, |I2 s y| ≤ Mv * E := by
    intro s hs y hy
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun τ => v2 τ (Φ τ y) * J τ y) (C := Mv * E) (fun τ hτ => by
        rw [uIoc_of_le hs.1] at hτ
        have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hv2_bd τ hτI (Φ τ y) (hΦ_mem y hy τ hτI)) (hJ_bounds τ hτI y hy).2
          (Real.exp_pos _).le hMv)
    have h' : |I2 s y| ≤ Mv * E * s := by
      simpa only [I2, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using h
    exact h'.trans (mul_le_of_le_one_right (by positivity) hs.2)
  have hJ2_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r, |J2 s y| ≤ Mv * E ^ 2 := by
    intro s hs y hy
    dsimp only [J2]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc J s y * |I2 s y| ≤ E * (Mv * E) :=
          mul_le_mul (hJ_bounds s hs y hy).2 (hI2_bd s hs y hy) (abs_nonneg _) (Real.exp_pos _).le
      _ = Mv * E ^ 2 := by ring
  -- Step 3: Differentiate `J2(s, y)` once more to get `J3(s, y)`:
  set I3 : ℝ → ℝ → ℝ := fun s y => ∫ τ in (0 : ℝ)..s, (v3 τ (Φ τ y) * J τ y ^ 2 + v2 τ (Φ τ y) * J2 τ y)
  set J3 : ℝ → ℝ → ℝ := fun s y => J2 s y * I2 s y + J s y * I3 s y
  have hJ2_dy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r,
      HasDerivWithinAt (fun z => J2 s z) (J3 s y) (Icc (-r) r) y := by
    intro s hs y hy
    have hΦ_sw : ContinuousOn (fun p : ℝ × ℝ => Φ p.2 p.1) (Icc (-r) r ×ˢ Icc (0 : ℝ) 1) :=
      hΦ_cont.comp continuous_swap.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hp.1⟩)
    have hJ_sw : ContinuousOn (fun p : ℝ × ℝ => J p.2 p.1) (Icc (-r) r ×ˢ Icc (0 : ℝ) 1) :=
      hJ_cont.comp continuous_swap.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hp.1⟩)
    have hJ2_sw : ContinuousOn (fun p : ℝ × ℝ => J2 p.2 p.1) (Icc (-r) r ×ˢ Icc (0 : ℝ) 1) :=
      hJ2_cont.comp continuous_swap.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hp.1⟩)
    have hI2_d : HasDerivWithinAt (fun z => I2 s z) (I3 s y) (Icc (-r) r) y :=
      hasDerivWithinAt_integral_zero_s (F := fun τ z => v2 τ (Φ τ z) * J τ z)
        (F' := fun τ z => v3 τ (Φ τ z) * J τ z ^ 2 + v2 τ (Φ τ z) * J2 τ z) hr hs
        ((hv2_cont.comp (continuousOn_snd.prodMk hΦ_sw)
          (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hΦ_mem p.1 hp.1 p.2 hp.2⟩)).mul hJ_sw)
        (((hv3_cont.comp (continuousOn_snd.prodMk hΦ_sw)
          (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hΦ_mem p.1 hp.1 p.2 hp.2⟩)).mul
          (hJ_sw.pow 2)).add
          ((hv2_cont.comp (continuousOn_snd.prodMk hΦ_sw)
            (fun (p : ℝ × ℝ) (hp : p ∈ Icc (-r) r ×ˢ Icc (0 : ℝ) 1) => ⟨hp.2, hΦ_mem p.1 hp.1 p.2 hp.2⟩)).mul hJ2_sw))
        (fun z hz τ hτ => by
          have hd1 := (hv2_deriv τ hτ (Φ τ z) (hΦ_mem z hz τ hτ)).comp z (hΦ_dy τ hτ z hz)
            (fun w hw => hΦ_mem w hw τ hτ)
          have hd2 := hJ_dy τ hτ z hz
          exact (hd1.mul hd2).congr_deriv (by dsimp only [Function.comp_apply]; ring))
        hy
    exact (hJ_dy s hs y hy).mul hI2_d
  have hJ3_cont : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun y => J3 s y) (Icc (-r) r) := fun s hs => by
    have hI3c : ContinuousOn (fun p : ℝ × ℝ => I3 p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) :=
      continuousOn_integral_zero_s (F := fun τ y => v3 τ (Φ τ y) * J τ y ^ 2 + v2 τ (Φ τ y) * J2 τ y)
        (((hv3_cont.comp (continuousOn_fst.prodMk hΦ_cont)
          (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) => ⟨hp.1, hΦ_mem p.2 hp.2 p.1 hp.1⟩)).mul
          (hJ_cont.pow 2)).add
          ((hv2_cont.comp (continuousOn_fst.prodMk hΦ_cont)
            (fun (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) => ⟨hp.1, hΦ_mem p.2 hp.2 p.1 hp.1⟩)).mul hJ2_cont))
    exact ((hJ2_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hs, hy⟩)).mul
      (hI2_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hs, hy⟩))).add
      ((hJ_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hs, hy⟩)).mul
        (hI3c.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hs, hy⟩)))
  have hJ3_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-r) r, |J3 s y| ≤ Mv * E ^ 3 + 2 * Mv ^ 2 * E ^ 3 := by
    intro s hs y hy
    have hI3_bd : |I3 s y| ≤ Mv * E ^ 2 + Mv ^ 2 * E ^ 2 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (C := Mv * E ^ 2 + Mv ^ 2 * E ^ 2) (fun τ hτ => by
          rw [uIoc_of_le hs.1] at hτ
          have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hs.2⟩
          rw [Real.norm_eq_abs]
          have h1 : |v3 τ (Φ τ y) * J τ y ^ 2| ≤ Mv * E ^ 2 := by
            rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hv3_bd τ hτI (Φ τ y) (hΦ_mem y hy τ hτI))
              (pow_le_pow_left₀ (Real.exp_pos _).le (hJ_bounds τ hτI y hy).2 2) (by positivity) hMv
          have h2 : |v2 τ (Φ τ y) * J2 τ y| ≤ Mv ^ 2 * E ^ 2 := by
            rw [abs_mul]
            calc |v2 τ (Φ τ y)| * |J2 τ y| ≤ Mv * (Mv * E ^ 2) :=
                  mul_le_mul (hv2_bd τ hτI (Φ τ y) (hΦ_mem y hy τ hτI)) (hJ2_bd τ hτI y hy) (abs_nonneg _) hMv
              _ = Mv ^ 2 * E ^ 2 := by ring
          exact (abs_add_le _ _).trans (add_le_add h1 h2))
      have h' : |I3 s y| ≤ (Mv * E ^ 2 + Mv ^ 2 * E ^ 2) * s := by
        simpa only [I3, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using h
      exact h'.trans (mul_le_of_le_one_right (by positivity) hs.2)
    have h1 : |J2 s y * I2 s y| ≤ Mv ^ 2 * E ^ 3 := by
      rw [abs_mul]
      calc |J2 s y| * |I2 s y| ≤ (Mv * E ^ 2) * (Mv * E) :=
            mul_le_mul (hJ2_bd s hs y hy) (hI2_bd s hs y hy) (abs_nonneg _) (by positivity)
        _ = Mv ^ 2 * E ^ 3 := by ring
    have h2 : |J s y * I3 s y| ≤ Mv * E ^ 3 + Mv ^ 2 * E ^ 3 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc J s y * |I3 s y| ≤ E * (Mv * E ^ 2 + Mv ^ 2 * E ^ 2) :=
            mul_le_mul (hJ_bounds s hs y hy).2 hI3_bd (abs_nonneg _) (Real.exp_pos _).le
        _ = Mv * E ^ 3 + Mv ^ 2 * E ^ 3 := by ring
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (by linarith only)
  -- Assemble `ContDiffOn ℝ 3` and `iteratedDerivWithin` identities:
  have h1_eq : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (derivWithin (fun z => Φ s z) (Icc (-r) r)) (J s) (Icc (-r) r) :=
    fun s hs y hy => (hΦ_dy s hs y hy).derivWithin (hudr y hy)
  have h2_eq : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (iteratedDerivWithin 2 (fun z => Φ s z) (Icc (-r) r)) (J2 s) (Icc (-r) r) := by
    intro s hs y hy
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (h1_eq s hs) (h1_eq s hs hy)]
    exact (hJ_dy s hs y hy).derivWithin (hudr y hy)
  have h3_eq : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (iteratedDerivWithin 3 (fun z => Φ s z) (Icc (-r) r)) (J3 s) (Icc (-r) r) := by
    intro s hs y hy
    rw [iteratedDerivWithin_succ, derivWithin_congr (h2_eq s hs) (h2_eq s hs hy)]
    exact (hJ2_dy s hs y hy).derivWithin (hudr y hy)
  have hcd3 : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (fun z => Φ s z) (Icc (-r) r) := by
    intro s hs
    have hJ2_C1 : ContDiffOn ℝ 1 (J2 s) (Icc (-r) r) := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudr]
      refine ⟨fun y hy => (hJ2_dy s hs y hy).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
      exact (hJ3_cont s hs).congr (fun y hy => (hJ2_dy s hs y hy).derivWithin (hudr y hy))
    have hJ_C2 : ContDiffOn ℝ 2 (J s) (Icc (-r) r) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudr]
      refine ⟨fun y hy => (hJ_dy s hs y hy).differentiableWithinAt, by simp, ?_⟩
      exact hJ2_C1.congr (fun y hy => (hJ_dy s hs y hy).derivWithin (hudr y hy))
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudr]
    refine ⟨fun y hy => (hΦ_dy s hs y hy).differentiableWithinAt, by simp, ?_⟩
    exact hJ_C2.congr (h1_eq s hs)
  refine ⟨hΦ_dy, hcd3, fun s hs y hy => by rw [h1_eq s hs hy]; exact (hJ_bounds s hs y hy).1,
    fun s hs y hy => ⟨?_, ?_, ?_⟩⟩
  · rw [iteratedDerivWithin_one, h1_eq s hs hy, abs_of_pos (Real.exp_pos _)]; exact (hJ_bounds s hs y hy).2
  · rw [h2_eq s hs hy]; exact hJ2_bd s hs y hy
  · rw [h3_eq s hs hy]; exact hJ3_bd s hs y hy

/-! ### 4. 1D `C^3` Inverse Theorem with Joint Continuity and Uniform Bounds -/

/-- **1D `C^3` Inverse Theorem**: given a family `F : P → ℝ → ℝ` on `KP × [-r, r]` that is jointly
continuous, `C^3` in `y` with `0 < c0 ≤ ∂_y F(p, y)` and `|∂_y^i F(p, y)| ≤ MF` (`i = 1, 2, 3`),
and covers `[-r2, r2]` (`F p (-r) ≤ -r2` and `r2 ≤ F p r`), there exists a unique inverse
`G : P → ℝ → ℝ` on `KP × [-r2, r2]` with:
- `G p t ∈ [-r, r]`, `F p (G p t) = t`, and `G p (F p y) = y`,
- joint continuity on `KP × [-r2, r2]`,
- `C^3` regularity in `t` on `[-r2, r2]` with `derivWithin (G p) (Icc (-r2) r2) t = (derivWithin (F p) (Icc (-r) r) (G p t))⁻¹`,
- uniform bounds on `|iteratedDerivWithin i (G p) (Icc (-r2) r2) t|` (`i ≤ 3`). -/
theorem inv1D_C3 {P : Type*} [TopologicalSpace P] {KP : Set P}
    {r r2 c0 MF : ℝ} (hr : 0 < r) (hr2 : 0 < r2) (hc0 : 0 < c0) (hMF : 0 ≤ MF)
    {F : P → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun q : P × ℝ => F q.1 q.2) (KP ×ˢ Icc (-r) r))
    (hF_cd : ∀ p ∈ KP, ContDiffOn ℝ 3 (F p) (Icc (-r) r))
    (hF_dlo : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, c0 ≤ derivWithin (F p) (Icc (-r) r) y)
    (hF_bd : ∀ p ∈ KP, ∀ i ∈ Icc 1 3, ∀ y ∈ Icc (-r) r,
      |iteratedDerivWithin i (F p) (Icc (-r) r) y| ≤ MF)
    (hF_lo : ∀ p ∈ KP, F p (-r) ≤ -r2) (hF_hi : ∀ p ∈ KP, r2 ≤ F p r) :
    ∃ (G : P → ℝ → ℝ) (MG : ℝ), 0 ≤ MG ∧
      (∀ p ∈ KP, ∀ t ∈ Icc (-r2) r2, G p t ∈ Icc (-r) r) ∧
      (∀ p ∈ KP, ∀ t ∈ Icc (-r2) r2, F p (G p t) = t) ∧
      (∀ p ∈ KP, ∀ y ∈ Icc (-r) r, F p y ∈ Icc (-r2) r2 → G p (F p y) = y) ∧
      ContinuousOn (fun q : P × ℝ => G q.1 q.2) (KP ×ˢ Icc (-r2) r2) ∧
      (∀ p ∈ KP, ContDiffOn ℝ 3 (G p) (Icc (-r2) r2)) ∧
      (∀ p ∈ KP, ∀ t ∈ Icc (-r2) r2,
        derivWithin (G p) (Icc (-r2) r2) t = (derivWithin (F p) (Icc (-r) r) (G p t))⁻¹) ∧
      (∀ p ∈ KP, ∀ i ≤ 3, ∀ t ∈ Icc (-r2) r2,
        |iteratedDerivWithin i (G p) (Icc (-r2) r2) t| ≤ MG) := by
  have hudr : UniqueDiffOn ℝ (Icc (-r) r) := uniqueDiffOn_Icc (by linarith only [hr])
  have hudr2 : UniqueDiffOn ℝ (Icc (-r2) r2) := uniqueDiffOn_Icc (by linarith only [hr2])
  -- Strict monotonicity (with lower slope `c0`) of `F p` on `[-r, r]`:
  have hF_mono : ∀ p ∈ KP, ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, y₁ ≤ y₂ →
      c0 * (y₂ - y₁) ≤ F p y₂ - F p y₁ := by
    intro p hp y₁ hy₁ y₂ hy₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hsub : Icc y₁ y₂ ⊆ Icc (-r) r := Icc_subset_Icc hy₁.1 hy₂.2
      obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (F p) (derivWithin (F p) (Icc (-r) r)) hlt
        ((hF_cd p hp).continuousOn.mono hsub) (fun z hz =>
          (((hF_cd p hp).of_le (by norm_num)).differentiableOn one_ne_zero z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds (lt_of_le_of_lt hy₁.1 hz.1) (lt_of_lt_of_le hz.2 hy₂.2)))
      have hge := hF_dlo p hp c (hsub ⟨hc.1.le, hc.2.le⟩)
      rw [hcmvt] at hge
      rwa [le_div_iff₀ (sub_pos.mpr hlt)] at hge
  have hF_inj : ∀ p ∈ KP, Set.InjOn (F p) (Icc (-r) r) := by
    intro p hp y₁ hy₁ y₂ hy₂ heq
    rcases lt_trichotomy y₁ y₂ with h | h | h
    · have := hF_mono p hp y₁ hy₁ y₂ hy₂ h.le; nlinarith only [this, heq, hc0, h]
    · exact h
    · have := hF_mono p hp y₂ hy₂ y₁ hy₁ h.le; nlinarith only [this, heq, hc0, h]
  have hG_ex : ∀ p ∈ KP, ∀ t ∈ Icc (-r2) r2, ∃ y ∈ Icc (-r) r, F p y = t := by
    intro p hp t ht
    have ht' : t ∈ Icc (F p (-r)) (F p r) := ⟨(hF_lo p hp).trans ht.1, ht.2.trans (hF_hi p hp)⟩
    exact intermediate_value_Icc (by linarith only [hr]) (hF_cd p hp).continuousOn ht'
  classical
  set G : P → ℝ → ℝ := fun p t => if h : p ∈ KP ∧ t ∈ Icc (-r2) r2 then (hG_ex p h.1 t h.2).choose else 0
  have hG_mem : ∀ p ∈ KP, ∀ t ∈ Icc (-r2) r2, G p t ∈ Icc (-r) r := fun p hp t ht => by
    simp only [G, hp, ht, and_self, ↓reduceDIte]; exact (hG_ex p hp t ht).choose_spec.1
  have hFG : ∀ p ∈ KP, ∀ t ∈ Icc (-r2) r2, F p (G p t) = t := fun p hp t ht => by
    simp only [G, hp, ht, and_self, ↓reduceDIte]; exact (hG_ex p hp t ht).choose_spec.2
  have hGF : ∀ p ∈ KP, ∀ y ∈ Icc (-r) r, F p y ∈ Icc (-r2) r2 → G p (F p y) = y :=
    fun p hp y hy hFy => hF_inj p hp (hG_mem p hp _ hFy) hy (hFG p hp _ hFy)
  have hG_lip : ∀ p ∈ KP, ∀ t₁ ∈ Icc (-r2) r2, ∀ t₂ ∈ Icc (-r2) r2,
      |G p t₁ - G p t₂| ≤ c0⁻¹ * |t₁ - t₂| := by
    intro p hp t₁ ht₁ t₂ ht₂
    set y₁ := G p t₁; set y₂ := G p t₂
    have hy₁ := hG_mem p hp t₁ ht₁; have hy₂ := hG_mem p hp t₂ ht₂
    have h1 := hFG p hp t₁ ht₁; have h2 := hFG p hp t₂ ht₂
    rcases le_total y₁ y₂ with hle | hle
    · have hm := hF_mono p hp y₁ hy₁ y₂ hy₂ hle
      rw [h1, h2] at hm
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (by nlinarith only [hm, hc0, hle]), neg_sub, neg_sub]
      rw [inv_mul_eq_div, le_div_iff₀ hc0]; linarith only [hm]
    · have hm := hF_mono p hp y₂ hy₂ y₁ hy₁ hle
      rw [h1, h2] at hm
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by nlinarith only [hm, hc0, hle])]
      rw [inv_mul_eq_div, le_div_iff₀ hc0]; linarith only [hm]
  -- Joint continuity of `G` via compactness of `Icc (-r) r`:
  have hG_cont : ContinuousOn (fun q : P × ℝ => G q.1 q.2) (KP ×ˢ Icc (-r2) r2) := by
    intro ⟨p0, t0⟩ ⟨hp0, ht0⟩
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (y := G p0 t0)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun (q : P × ℝ) (hq : q ∈ KP ×ˢ Icc (-r2) r2) => hG_mem q.1 hq.1 q.2 hq.2) ?_
    intro y hy_mem hy_cl
    -- Map `q ↦ (q.1, G q.1 q.2)` has cluster point `(p0, y)` along `𝓝[KP ×ˢ Icc (-r2) r2] (p0, t0)`:
    -- Actually even simpler: `F p (G p t) = t`, so `|F p0 (G p t) - t0| ≤ |F p0 (G p t) - F p (G p t)| + |t - t0| → 0`!
    -- Wait: we know `F p (G p t) = t` and `F` is continuous at `(p0, y)`:
    have hcl_prod : MapClusterPt (p0, y) (𝓝[KP ×ˢ Icc (-r2) r2] (p0, t0))
        (fun q : P × ℝ => (q.1, G q.1 q.2)) := by
      rw [mapClusterPt_iff_frequently] at hy_cl ⊢
      intro s hs
      rw [mem_nhds_prod_iff] at hs
      obtain ⟨U, hU, V, hV, hUV⟩ := hs
      have hU' : {q : P × ℝ | q.1 ∈ U} ∈ 𝓝[KP ×ˢ Icc (-r2) r2] (p0, t0) :=
        nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds hU)
      exact ((hy_cl V hV).and_eventually hU').mono fun q ⟨hqV, hqU⟩ => hUV ⟨hqU, hqV⟩
    have hF_at : ContinuousWithinAt (fun q : P × ℝ => F q.1 q.2) (KP ×ˢ Icc (-r) r) (p0, y) :=
      hF_cont (p0, y) ⟨hp0, hy_mem⟩
    have hcl_F : MapClusterPt (F p0 y) (𝓝[KP ×ˢ Icc (-r2) r2] (p0, t0))
        (fun q : P × ℝ => F q.1 (G q.1 q.2)) := by
      rw [mapClusterPt_iff_frequently] at hcl_prod ⊢
      intro W hW
      have hpre := hF_at.preimage_mem_nhdsWithin hW
      rw [mem_nhdsWithin] at hpre
      obtain ⟨O, hOopen, hOmem, hOsub⟩ := hpre
      exact ((hcl_prod O (hOopen.mem_nhds hOmem)).and_eventually self_mem_nhdsWithin).mono fun q ⟨hqO, hqS⟩ =>
        hOsub ⟨hqO, ⟨hqS.1, hG_mem q.1 hqS.1 q.2 hqS.2⟩⟩
    have ht_tend : Tendsto (fun q : P × ℝ => F q.1 (G q.1 q.2)) (𝓝[KP ×ˢ Icc (-r2) r2] (p0, t0)) (𝓝 t0) :=
      (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => (hFG q.1 hq.1 q.2 hq.2).symm)
    have hFeq : F p0 y = t0 :=
      eq_of_nhds_neBot (hcl_F.neBot.mono (inf_le_inf_left _ ht_tend))
    exact hF_inj p0 hp0 hy_mem (hG_mem p0 hp0 t0 ht0) (hFeq.trans (hFG p0 hp0 t0 ht0).symm)
  -- `C^3` in `t` at fixed `p ∈ KP` with explicit derivative formulas:
  have hG_d1 : ∀ p ∈ KP, ∀ t ∈ Icc (-r2) r2,
      HasDerivWithinAt (G p) (derivWithin (F p) (Icc (-r) r) (G p t))⁻¹ (Icc (-r2) r2) t := by
    intro p hp t ht
    rw [hasDerivWithinAt_iff_tendsto_slope]
    set y0 := G p t
    have hy0 := hG_mem p hp t ht
    have hFd := (((hF_cd p hp).of_le (by norm_num)).differentiableOn one_ne_zero y0 hy0).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hFd
    have hF'pos : 0 < derivWithin (F p) (Icc (-r) r) y0 := lt_of_lt_of_le hc0 (hF_dlo p hp y0 hy0)
    have hGt : Tendsto (G p) (𝓝[Icc (-r2) r2 \ {t}] t) (𝓝[Icc (-r) r \ {y0}] y0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hp, hs⟩)) t ht).mono_left
          (nhdsWithin_mono _ sdiff_subset),
        Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => ⟨hG_mem p hp s hs.1, fun heq => hs.2 ?_⟩⟩
      have := congrArg (F p) heq
      rwa [hFG p hp s hs.1, hFG p hp t ht] at this
    have hinv := (hFd.comp hGt).inv₀ hF'pos.ne'
    refine hinv.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => ?_)
    simp only [Function.comp_apply, slope_def_field, y0, hFG p hp s hs.1, hFG p hp t ht, inv_div]
  set MG : ℝ := max (max r c0⁻¹) (max (MF / c0 ^ 3) ((3 * MF ^ 2 + MF * MF) / c0 ^ 5))
  have hMG_nn : 0 ≤ MG := le_trans (le_trans hr.le (le_max_left _ _)) (le_max_left _ _)
  have hG_cd3 : ∀ p ∈ KP, ContDiffOn ℝ 3 (G p) (Icc (-r2) r2) ∧
      ∀ i ≤ 3, ∀ t ∈ Icc (-r2) r2, |iteratedDerivWithin i (G p) (Icc (-r2) r2) t| ≤ MG := by
    intro p hp
    set F1 : ℝ → ℝ := fun y => derivWithin (F p) (Icc (-r) r) y
    set F2 : ℝ → ℝ := fun y => iteratedDerivWithin 2 (F p) (Icc (-r) r) y
    set F3 : ℝ → ℝ := fun y => iteratedDerivWithin 3 (F p) (Icc (-r) r) y
    have hF1_d : ∀ y ∈ Icc (-r) r, HasDerivWithinAt F1 (F2 y) (Icc (-r) r) y := by
      intro y hy
      have hcd1 : ContDiffOn ℝ 1 F1 (Icc (-r) r) :=
        ((contDiffOn_succ_iff_derivWithin hudr (n := (1 : ℕ∞))).mp ((hF_cd p hp).of_le (by norm_num))).2.2
      have hd := (hcd1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have heq : derivWithin F1 (Icc (-r) r) y = F2 y := by
        dsimp only [F1, F2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rwa [heq] at hd
    have hF2_d : ∀ y ∈ Icc (-r) r, HasDerivWithinAt F2 (F3 y) (Icc (-r) r) y := by
      intro y hy
      have hcd2 : ContDiffOn ℝ 2 F1 (Icc (-r) r) :=
        ((contDiffOn_succ_iff_derivWithin hudr (n := (2 : ℕ∞))).mp (hF_cd p hp)).2.2
      have hcd1 : ContDiffOn ℝ 1 F2 (Icc (-r) r) := by
        have h := ((contDiffOn_succ_iff_derivWithin hudr (n := (1 : ℕ∞))).mp hcd2).2.2
        exact h.congr (fun w _ => by dsimp only [F1, F2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one])
      have hd := (hcd1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have heq : derivWithin F2 (Icc (-r) r) y = F3 y :=
        congrFun (iteratedDerivWithin_succ (f := F p) (n := 2)).symm y
      rwa [heq] at hd
    have hF3_cont : ContinuousOn F3 (Icc (-r) r) := by
      have hcd2 : ContDiffOn ℝ 2 F1 (Icc (-r) r) :=
        ((contDiffOn_succ_iff_derivWithin hudr (n := (2 : ℕ∞))).mp (hF_cd p hp)).2.2
      have hcd1 : ContDiffOn ℝ 1 F2 (Icc (-r) r) :=
        (((contDiffOn_succ_iff_derivWithin hudr (n := (1 : ℕ∞))).mp hcd2).2.2).congr
          (fun w _ => by dsimp only [F1, F2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one])
      have hcd0 := ((contDiffOn_succ_iff_derivWithin hudr (n := (0 : ℕ∞))).mp hcd1).2.2
      exact (contDiffOn_zero.mp hcd0).congr (fun w _ => by dsimp only [F2, F3]; rw [iteratedDerivWithin_succ])
    have hG_c : ContinuousOn (G p) (Icc (-r2) r2) :=
      hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hp, ht⟩)
    set G1 : ℝ → ℝ := fun t => (F1 (G p t))⁻¹
    set G2 : ℝ → ℝ := fun t => -F2 (G p t) / F1 (G p t) ^ 3
    set G3 : ℝ → ℝ := fun t => (3 * F2 (G p t) ^ 2 - F3 (G p t) * F1 (G p t)) / F1 (G p t) ^ 5
    have hG1_d : ∀ t ∈ Icc (-r2) r2, HasDerivWithinAt G1 (G2 t) (Icc (-r2) r2) t := by
      intro t ht
      have hpos : F1 (G p t) ≠ 0 := (lt_of_lt_of_le hc0 (hF_dlo p hp _ (hG_mem p hp t ht))).ne'
      have hc := (hF1_d (G p t) (hG_mem p hp t ht)).comp t (hG_d1 p hp t ht) (hG_mem p hp)
      refine (hc.inv hpos).congr_deriv ?_
      dsimp only [Function.comp_apply, G2, F1]; field_simp [hpos]
    have hG2_d : ∀ t ∈ Icc (-r2) r2, HasDerivWithinAt G2 (G3 t) (Icc (-r2) r2) t := by
      intro t ht
      have hpos : F1 (G p t) ≠ 0 := (lt_of_lt_of_le hc0 (hF_dlo p hp _ (hG_mem p hp t ht))).ne'
      have hc1 := (hF1_d (G p t) (hG_mem p hp t ht)).comp t (hG_d1 p hp t ht) (hG_mem p hp)
      have hc2 := (hF2_d (G p t) (hG_mem p hp t ht)).comp t (hG_d1 p hp t ht) (hG_mem p hp)
      have hd := (hc2.neg).div (hc1.pow 3) (pow_ne_zero 3 hpos)
      refine hd.congr_deriv ?_
      dsimp only [Function.comp_apply, Pi.pow_apply, Pi.neg_apply, G3, F1, F2, F3]
      rw [show (3 - 1 : ℕ) = 2 by rfl]
      field_simp [hpos]; ring
    have hG3_cont : ContinuousOn G3 (Icc (-r2) r2) := by
      have h1 : ContinuousOn (fun t => F1 (G p t)) (Icc (-r2) r2) :=
        (HasDerivWithinAt.continuousOn hF1_d).comp hG_c (hG_mem p hp)
      have h2 : ContinuousOn (fun t => F2 (G p t)) (Icc (-r2) r2) :=
        (HasDerivWithinAt.continuousOn hF2_d).comp hG_c (hG_mem p hp)
      have h3 : ContinuousOn (fun t => F3 (G p t)) (Icc (-r2) r2) := hF3_cont.comp hG_c (hG_mem p hp)
      exact ((continuousOn_const.mul (h2.pow 2)).sub (h3.mul h1)).div (h1.pow 5)
        (fun t ht => pow_ne_zero 5 (lt_of_lt_of_le hc0 (hF_dlo p hp _ (hG_mem p hp t ht))).ne')
    have heq1 : EqOn (derivWithin (G p) (Icc (-r2) r2)) G1 (Icc (-r2) r2) :=
      fun t ht => (hG_d1 p hp t ht).derivWithin (hudr2 t ht)
    have heq2 : EqOn (iteratedDerivWithin 2 (G p) (Icc (-r2) r2)) G2 (Icc (-r2) r2) := fun t ht => by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr heq1 (heq1 ht)]
      exact (hG1_d t ht).derivWithin (hudr2 t ht)
    have heq3 : EqOn (iteratedDerivWithin 3 (G p) (Icc (-r2) r2)) G3 (Icc (-r2) r2) := fun t ht => by
      rw [iteratedDerivWithin_succ, derivWithin_congr heq2 (heq2 ht)]
      exact (hG2_d t ht).derivWithin (hudr2 t ht)
    have hcd3 : ContDiffOn ℝ 3 (G p) (Icc (-r2) r2) := by
      have h2 : ContDiffOn ℝ 1 G2 (Icc (-r2) r2) := by
        rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudr2]
        exact ⟨fun t ht => (hG2_d t ht).differentiableWithinAt, by simp,
          contDiffOn_zero.mpr (hG3_cont.congr fun t ht => (hG2_d t ht).derivWithin (hudr2 t ht))⟩
      have h1 : ContDiffOn ℝ 2 G1 (Icc (-r2) r2) := by
        rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudr2]
        exact ⟨fun t ht => (hG1_d t ht).differentiableWithinAt, by simp,
          h2.congr fun t ht => (hG1_d t ht).derivWithin (hudr2 t ht)⟩
      rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hudr2]
      exact ⟨fun t ht => (hG_d1 p hp t ht).differentiableWithinAt, by simp, h1.congr heq1⟩
    refine ⟨hcd3, fun i hi t ht => ?_⟩
    have hy := hG_mem p hp t ht
    have hF1_lo : c0 ≤ F1 (G p t) := hF_dlo p hp _ hy
    have hF1_pos : 0 < F1 (G p t) := lt_of_lt_of_le hc0 hF1_lo
    have hF1_hi : |F1 (G p t)| ≤ MF := by
      simpa only [F1, iteratedDerivWithin_one] using hF_bd p hp 1 ⟨le_rfl, by omega⟩ _ hy
    have hF2_hi : |F2 (G p t)| ≤ MF := hF_bd p hp 2 ⟨by omega, by omega⟩ _ hy
    have hF3_hi : |F3 (G p t)| ≤ MF := hF_bd p hp 3 ⟨by omega, le_rfl⟩ _ hy
    rcases Nat.le_succ_iff.mp hi with hi2 | rfl
    · rcases Nat.le_succ_iff.mp hi2 with hi1 | rfl
      · rcases Nat.le_succ_iff.mp hi1 with hi0 | rfl
        · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi0
          rw [iteratedDerivWithin_zero]
          exact ((abs_le.mpr hy).trans (le_max_left _ _)).trans (le_max_left _ _)
        · rw [iteratedDerivWithin_one, heq1 ht]
          dsimp only [G1]; rw [abs_inv, abs_of_pos hF1_pos]
          exact ((inv_anti₀ hc0 hF1_lo).trans (le_max_right _ _)).trans (le_max_left _ _)
      · rw [heq2 ht]; dsimp only [G2]
        rw [abs_div, abs_neg, abs_pow, abs_of_pos hF1_pos]
        have hbd : |F2 (G p t)| / F1 (G p t) ^ 3 ≤ MF / c0 ^ 3 :=
          div_le_div₀ hMF hF2_hi (pow_pos hc0 3) (pow_le_pow_left₀ hc0.le hF1_lo 3)
        exact (hbd.trans (le_max_left _ _)).trans (le_max_right _ _)
    · rw [heq3 ht]; dsimp only [G3]
      rw [abs_div, abs_pow, abs_of_pos hF1_pos]
      have hnum : |3 * F2 (G p t) ^ 2 - F3 (G p t) * F1 (G p t)| ≤ 3 * MF ^ 2 + MF * MF := by
        have h1 : |3 * F2 (G p t) ^ 2| ≤ 3 * MF ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hF2_hi 2) (by norm_num)
        have h2 : |F3 (G p t) * F1 (G p t)| ≤ MF * MF := by
          rw [abs_mul]; exact mul_le_mul hF3_hi hF1_hi (abs_nonneg _) hMF
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have hbd : |3 * F2 (G p t) ^ 2 - F3 (G p t) * F1 (G p t)| / F1 (G p t) ^ 5 ≤
          (3 * MF ^ 2 + MF * MF) / c0 ^ 5 :=
        div_le_div₀ (by positivity) hnum (pow_pos hc0 5) (pow_le_pow_left₀ hc0.le hF1_lo 5)
      exact (hbd.trans (le_max_right _ _)).trans (le_max_right _ _)
  exact ⟨G, MG, hMG_nn, hG_mem, hFG, hGF, hG_cont, fun p hp => (hG_cd3 p hp).1,
    fun p hp t ht => (hG_d1 p hp t ht).derivWithin (hudr2 t ht), fun p hp => (hG_cd3 p hp).2⟩

end FormalResearch.JacobiEigenvectors.Charts
