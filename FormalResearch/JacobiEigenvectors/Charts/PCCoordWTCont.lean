module

public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTZero

/-!
# Paper J, WP4: Weighted Transport — Joint Continuity & `C^1` Obstruction

Builds on `PCCoordWTZero.lean` to establish:
1. `continuousOn_integral_param`: joint continuity of parametric integrals on compact `[a, b]`.
2. `wtObsR_continuousOn` and `wtObsR_contDiffOn_alpha`: joint continuity and `C^1` regularity
   in `α` (with derivative `0` at `α = 0` and uniform bound) of the remainder obstruction `wtObsR`.
3. `wtSolR_continuousOn`: joint continuity of `(μ, α, x) ↦ wtSolR lam (R μ α) α x` on
   `K × [-α0, α0] × [-R0, R0]`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. Parametric integral joint continuity on compact `[a, b]` -/

/-- If `K : Q × ℝ → ℝ` is continuous on `S ×ˢ Icc a b` (`a ≤ b`), then `q ↦ ∫ t in a..b, K (q, t)`
is continuous on `S`. -/
lemma continuousOn_integral_param {Q : Type*} [TopologicalSpace Q] {S : Set Q} {a b : ℝ} (hab : a ≤ b)
    {K : Q × ℝ → ℝ} (hK : ContinuousOn K (S ×ˢ Icc a b)) :
    ContinuousOn (fun q => ∫ t in a..b, K (q, t)) S := by
  intro q0 hq0
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set L := b - a + 1
  have hL : 0 < L := by linarith only [hab]
  have hcov : ∀ t : ℝ, ∃ U : Set Q, ∃ V : Set ℝ,
      (t ∈ Icc a b → U ∈ 𝓝[S] q0 ∧ IsOpen V ∧ t ∈ V ∧
        ∀ q ∈ U, ∀ s ∈ V ∩ Icc a b, |K (q, s) - K (q0, t)| < ε / (2 * L)) := by
    intro t
    by_cases ht : t ∈ Icc a b
    · have hc := hK (q0, t) ⟨hq0, ht⟩
      rw [ContinuousWithinAt, Metric.tendsto_nhds] at hc
      have hmem := hc (ε / (2 * L)) (by positivity)
      rw [nhdsWithin_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hmem
      obtain ⟨U, hU, V0, hV0, hsub⟩ := hmem
      rw [mem_nhdsWithin] at hV0
      obtain ⟨V, hVo, htV, hVsub⟩ := hV0
      refine ⟨U, V, fun _ => ⟨hU, hVo, htV, fun q hq s hs => ?_⟩⟩
      have h1 : dist (K (q, s)) (K (q0, t)) < ε / (2 * L) := hsub ⟨hq, hVsub hs⟩
      rwa [Real.dist_eq] at h1
    · exact ⟨univ, ∅, fun h => absurd h ht⟩
  choose U V hUV using hcov
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t (ht : t ∈ Icc a b) => (hUV t ht).2.1) (fun t ht => mem_biUnion ht (hUV t ht).2.2.1)
  have hU_inter : (⋂ t ∈ F, U t) ∈ 𝓝[S] q0 :=
    (Filter.biInter_mem hFfin).mpr fun t ht => (hUV t (hFsub ht)).1
  filter_upwards [hU_inter, self_mem_nhdsWithin] with q hq hqS
  rw [Real.dist_eq]
  have hint_q : IntervalIntegrable (fun t => K (q, t)) volume a b :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hqS, ht⟩)).intervalIntegrable_of_Icc hab
  have hint_0 : IntervalIntegrable (fun t => K (q0, t)) volume a b :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hq0, ht⟩)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hint_q hint_0]
  have hpt : ∀ t ∈ uIoc a b, ‖K (q, t) - K (q0, t)‖ ≤ ε / L := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    obtain ⟨t0, ht0F, htV0⟩ := mem_iUnion₂.mp (hFcov htI)
    have ht0I : t0 ∈ Icc a b := hFsub ht0F
    have hqU : q ∈ U t0 := mem_iInter₂.mp hq t0 ht0F
    have h1 := (hUV t0 ht0I).2.2.2 q hqU t ⟨htV0, htI⟩
    have hq0U : q0 ∈ U t0 := mem_of_mem_nhdsWithin hq0 (hUV t0 ht0I).1
    have h2 := (hUV t0 ht0I).2.2.2 q0 hq0U t ⟨htV0, htI⟩
    rw [Real.norm_eq_abs]
    have htri : |K (q, t) - K (q0, t)| ≤ |K (q, t) - K (q0, t0)| + |K (q0, t) - K (q0, t0)| := by
      calc |K (q, t) - K (q0, t)| = |(K (q, t) - K (q0, t0)) - (K (q0, t) - K (q0, t0))| := by ring_nf
        _ ≤ |K (q, t) - K (q0, t0)| + |K (q0, t) - K (q0, t0)| := abs_sub _ _
    linarith only [htri, h1, h2, show ε / (2 * L) + ε / (2 * L) = ε / L by ring]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  have hlt : ε / L * (b - a) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    nlinarith only [hε, hab]
  exact lt_of_le_of_lt hnorm hlt

/-! ### 2. Joint continuity and `C^1` in `α` of `wtObsR` -/

/-- Joint continuity of `(μ, α) ↦ wtObsR lam (R μ α) α` on `K × [-α0, α0]`. -/
lemma wtObsR_continuousOn {P : Type*} [TopologicalSpace P] {K : Set P}
    {lam R0 α0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M) (h4α0 : 4 * α0 ≤ R0 ^ 2)
    {q : ℕ} (hq : 3 ≤ q) {R : P → ℝ → ℝ → ℝ}
    (hR_cont : ContinuousOn (fun p : P × ℝ × ℝ => R p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hRbd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |R μ α s| ≤ M * |s| ^ q) :
    ContinuousOn (fun p : P × ℝ => wtObsR lam (R p.1 p.2) p.2) (K ×ˢ Icc (-α0) α0) := by
  intro ⟨μ0, α0'⟩ ⟨hμ0, hα0'⟩
  rcases lt_trichotomy α0' 0 with hneg | rfl | hpos
  · have h_ev : (fun p : P × ℝ => wtObsR lam (R p.1 p.2) p.2) =ᶠ[𝓝[K ×ˢ Icc (-α0) α0] (μ0, α0')] fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, hneg⟩)] with p hp
      simp only [wtObsR, not_lt.mpr hp.2.le, ↓reduceIte]
    exact continuousWithinAt_const.congr_of_eventuallyEq h_ev (by simp [wtObsR, not_lt.mpr hneg.le])
  · rw [ContinuousWithinAt, show wtObsR lam (R μ0 0) 0 = 0 by simp [wtObsR]]
    have h0 : Tendsto (fun p : P × ℝ => M * (Real.sqrt |p.2|) ^ q) (𝓝[K ×ˢ Icc (-α0) α0] (μ0, 0)) (𝓝 0) := by
      have hc : ContinuousAt (fun p : P × ℝ => M * (Real.sqrt |p.2|) ^ q) (μ0, 0) := by fun_prop
      simpa only [abs_zero, Real.sqrt_zero, zero_pow (by omega : q ≠ 0), mul_zero] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with ⟨μ, α⟩ ⟨hμ, hα⟩
    rw [Real.norm_eq_abs]
    unfold wtObsR; split_ifs with hαpos
    · have haR : Real.sqrt α ≤ R0 := by
        have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos.le
        nlinarith only [hsq, hα.2, h4α0, Real.sqrt_nonneg α, hR0]
      have hRc : ContinuousOn (R μ α) (Icc (-Real.sqrt α) (Real.sqrt α)) :=
        hR_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
          (fun s hs => ⟨hμ, hα, by dsimp only [id]; linarith only [hs.1, haR], by dsimp only [id]; linarith only [hs.2, haR]⟩)
      have h1 : |wtMean lam (R μ α) α| ≤ M * (Real.sqrt α) ^ q := by
        refine wtMean_abs_le hlam hRc fun s hs => ?_
        have hRs := hRbd μ hμ α hα s ⟨by linarith only [hs.1, haR], by linarith only [hs.2, haR]⟩
        exact hRs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) q) hM)
      simpa only [abs_of_pos hαpos] using h1
    · rw [abs_zero]; positivity
  · have h_ev : (fun p : P × ℝ => wtObsR lam (R p.1 p.2) p.2) =ᶠ[𝓝[K ×ˢ Icc (-α0) α0] (μ0, α0')]
        fun p => (wtNorm lam)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (lam - 1) * R p.1 p.2 (Real.sqrt p.2 * Real.cos θ) := by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hpos⟩)] with p hp
      simp only [wtObsR, Set.mem_Ioi.mp hp.2, ↓reduceIte, wtMean]
    set S : Set (P × ℝ) := K ×ˢ Icc (α0' / 2) α0
    have hK_int : ContinuousOn (fun q : (P × ℝ) × ℝ =>
        (Real.sin q.2) ^ (lam - 1) * R q.1.1 q.1.2 (Real.sqrt q.1.2 * Real.cos q.2)) (S ×ˢ Icc 0 Real.pi) := by
      have hsin : ContinuousOn (fun q : (P × ℝ) × ℝ => (Real.sin q.2) ^ (lam - 1)) (S ×ˢ Icc 0 Real.pi) :=
        fun q _ => ((Real.continuous_sin.comp continuous_snd).continuousAt.rpow_const (Or.inr (by linarith only [hlam]))).continuousWithinAt
      have hmap : MapsTo (fun q : (P × ℝ) × ℝ => (q.1.1, q.1.2, Real.sqrt q.1.2 * Real.cos q.2))
          (S ×ˢ Icc 0 Real.pi) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
        rintro ⟨⟨μ, α⟩, θ⟩ ⟨⟨hμ, hα1, hα2⟩, _⟩
        have hαpos' : 0 < α := by linarith only [hpos, hα1]
        have haR : Real.sqrt α ≤ R0 := by
          have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos'.le
          nlinarith only [hsq, hα2, h4α0, Real.sqrt_nonneg α, hR0]
        have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have hbd : |Real.sqrt α * Real.cos θ| ≤ R0 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
          nlinarith only [hcos, haR, Real.sqrt_nonneg α]
        exact ⟨hμ, ⟨by linarith only [hα1, hα2, hpos], hα2⟩, abs_le.mp hbd⟩
      have hRc : ContinuousOn (fun q : (P × ℝ) × ℝ => R q.1.1 q.1.2 (Real.sqrt q.1.2 * Real.cos q.2)) (S ×ˢ Icc 0 Real.pi) :=
        hR_cont.comp (by fun_prop : Continuous fun q : (P × ℝ) × ℝ => (q.1.1, q.1.2, Real.sqrt q.1.2 * Real.cos q.2)).continuousOn hmap
      exact hsin.mul hRc
    have hint_cont := ((continuousOn_const (c := (wtNorm lam)⁻¹)).mul (continuousOn_integral_param Real.pi_pos.le hK_int))
      (μ0, α0') ⟨hμ0, by linarith only [hpos], hα0'.2⟩
    have hmem : S ∈ 𝓝[K ×ˢ Icc (-α0) α0] (μ0, α0') := by
      rw [mem_nhdsWithin]
      exact ⟨univ ×ˢ Ioi (α0' / 2), isOpen_univ.prod isOpen_Ioi, ⟨trivial, Set.mem_Ioi.mpr (by linarith only [hpos])⟩,
        fun p hp => ⟨hp.2.1, (Set.mem_Ioi.mp hp.1.2).le, hp.2.2.2⟩⟩
    exact (hint_cont.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq h_ev
      (by simp only [Pi.mul_apply, wtObsR, hpos, ↓reduceIte, wtMean])

/-- `C^1` regularity in `α` of `α ↦ wtObsR lam (R α) α` on `[-α0, α0]` (with derivative `0` at `α = 0`
and explicit uniform bound on `|∂_α wtObsR|`). -/
lemma wtObsR_contDiffOn_alpha {lam R0 α0 M Mα : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0)
    (hM : 0 ≤ M) (hMα : 0 ≤ Mα) (hα0_pos : 0 < α0) (h4α0 : 4 * α0 ≤ R0 ^ 2)
    {q : ℕ} (hq : 3 ≤ q) {R Rα Rx : ℝ → ℝ → ℝ}
    (hR_cont : ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hRα_cont : ContinuousOn (fun p : ℝ × ℝ => Rα p.1 p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hRx_cont : ContinuousOn (fun p : ℝ × ℝ => Rx p.1 p.2) (Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hR_dα : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, HasDerivWithinAt (fun β => R β s) (Rα α s) (Icc (-α0) α0) α)
    (hR_dx : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, HasDerivWithinAt (fun y => R α y) (Rx α s) (Icc (-R0) R0) s)
    (hRbd : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |R α s| ≤ M * |s| ^ q)
    (hRαbd : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |Rα α s| ≤ Mα * |s| ^ q)
    (hRxbd : ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |Rx α s| ≤ M * |s| ^ (q - 1)) :
    ContDiffOn ℝ 1 (fun α => wtObsR lam (R α) α) (Icc (-α0) α0) ∧
    derivWithin (fun α => wtObsR lam (R α) α) (Icc (-α0) α0) 0 = 0 ∧
    (∀ α ∈ Icc (-α0) α0, |derivWithin (fun β => wtObsR lam (R β) β) (Icc (-α0) α0) α| ≤
      (Mα * (Real.sqrt α0) ^ q + M / 2 * (Real.sqrt α0) ^ (q - 2))) := by
  have hud : UniqueDiffOn ℝ (Icc (-α0) α0) := uniqueDiffOn_Icc (by linarith only [hα0_pos])
  set cR : ℝ → ℝ := fun α => wtObsR lam (R α) α
  set cR' : ℝ → ℝ := fun α =>
    if 0 < α then (wtNorm lam)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      (Real.sin θ) ^ (lam - 1) * (Rα α (Real.sqrt α * Real.cos θ) +
        Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α)))
    else 0
  have hd_all : ∀ α ∈ Icc (-α0) α0, HasDerivWithinAt cR (cR' α) (Icc (-α0) α0) α := by
    intro α hα
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · have h_ev : cR =ᶠ[𝓝[Icc (-α0) α0] α] fun _ => 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hneg)] with β hβ
        simp only [cR, wtObsR, not_lt.mpr hβ.le, ↓reduceIte]
      have hval : cR' α = 0 := by simp [cR', not_lt.mpr hneg.le]
      rw [hval]
      exact (hasDerivWithinAt_const α (Icc (-α0) α0) (0 : ℝ)).congr_of_eventuallyEq h_ev (by simp [cR, wtObsR, not_lt.mpr hneg.le])
    · have hval : cR' 0 = 0 := by simp [cR']
      rw [hval, hasDerivWithinAt_iff_tendsto_slope]
      have h0 : Tendsto (fun β : ℝ => M * (Real.sqrt |β|) ^ (q - 2)) (𝓝[Icc (-α0) α0 \ {0}] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun β : ℝ => M * (Real.sqrt |β|) ^ (q - 2)) 0 := by fun_prop
        simpa only [abs_zero, Real.sqrt_zero, zero_pow (by omega : q - 2 ≠ 0), mul_zero] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [self_mem_nhdsWithin] with β ⟨hβ, hβ0⟩
      rw [slope_def_field, show cR 0 = 0 by simp [cR, wtObsR], sub_zero, sub_zero, Real.norm_eq_abs, abs_div]
      dsimp only [cR]; unfold wtObsR; split_ifs with hβpos
      · have haR : Real.sqrt β ≤ R0 := by
          have hsq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβpos.le
          nlinarith only [hsq, hβ.2, h4α0, Real.sqrt_nonneg β, hR0]
        have hRc : ContinuousOn (R β) (Icc (-Real.sqrt β) (Real.sqrt β)) :=
          hR_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun s hs => ⟨hβ, by dsimp only [id]; linarith only [hs.1, haR], by dsimp only [id]; linarith only [hs.2, haR]⟩)
        have h1 : |wtMean lam (R β) β| ≤ M * (Real.sqrt β) ^ q :=
          wtMean_abs_le hlam hRc fun s hs =>
            (hRbd β hβ s ⟨by linarith only [hs.1, haR], by linarith only [hs.2, haR]⟩).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) q) hM)
        have hsq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβpos.le
        have hpow : (Real.sqrt β) ^ q = (Real.sqrt β) ^ (q - 2) * (Real.sqrt β) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [div_le_iff₀ (abs_pos.mpr hβ0), abs_of_pos hβpos]
        calc |wtMean lam (R β) β| ≤ M * (Real.sqrt β) ^ q := h1
          _ = M * (Real.sqrt β) ^ (q - 2) * (Real.sqrt β) ^ 2 := by rw [hpow]; ring
          _ = M * (Real.sqrt β) ^ (q - 2) * β := by rw [hsq]
      · rw [abs_zero, zero_div]; positivity
    · set a1 := α / 2
      have ha1_pos : 0 < a1 := half_pos hpos
      set K : ℝ → ℝ → ℝ := fun β u =>
        Real.pi * (Real.sin (Real.pi * u)) ^ (lam - 1) * R β (Real.sqrt β * Real.cos (Real.pi * u))
      set K' : ℝ → ℝ → ℝ := fun β u =>
        Real.pi * (Real.sin (Real.pi * u)) ^ (lam - 1) *
          (Rα β (Real.sqrt β * Real.cos (Real.pi * u)) +
            Rx β (Real.sqrt β * Real.cos (Real.pi * u)) * (Real.cos (Real.pi * u) / (2 * Real.sqrt β)))
      have hK_eq : ∀ β ∈ Icc a1 α0, ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (lam - 1) * R β (Real.sqrt β * Real.cos θ) =
          ∫ u in (0 : ℝ)..1, K β u := by
        intro β _
        have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
          (f := fun θ => (Real.sin θ) ^ (lam - 1) * R β (Real.sqrt β * Real.cos θ)) Real.pi_pos.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hsub
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have h1 : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (lam - 1) * R β (Real.sqrt β * Real.cos θ) =
            Real.pi * ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ (lam - 1) * R β (Real.sqrt β * Real.cos (Real.pi * u)) := by
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
        rw [h1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by dsimp only [K]; ring
      have hK'_eq : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (lam - 1) *
            (Rα α (Real.sqrt α * Real.cos θ) + Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α))) =
          ∫ u in (0 : ℝ)..1, K' α u := by
        have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
          (f := fun θ => (Real.sin θ) ^ (lam - 1) * (Rα α (Real.sqrt α * Real.cos θ) +
            Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α)))) Real.pi_pos.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hsub
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have h1 : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (lam - 1) * (Rα α (Real.sqrt α * Real.cos θ) +
              Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α))) =
            Real.pi * ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ (lam - 1) *
              (Rα α (Real.sqrt α * Real.cos (Real.pi * u)) +
                Rx α (Real.sqrt α * Real.cos (Real.pi * u)) * (Real.cos (Real.pi * u) / (2 * Real.sqrt α))) := by
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
        rw [h1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by dsimp only [K']; ring
      have hmap : MapsTo (fun p : ℝ × ℝ => (p.1, Real.sqrt p.1 * Real.cos (Real.pi * p.2)))
          (Icc a1 α0 ×ˢ Icc 0 1) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
        rintro ⟨β, u⟩ ⟨⟨hβ1, hβ2⟩, _⟩
        have hβpos : 0 < β := by linarith only [ha1_pos, hβ1]
        have haR : Real.sqrt β ≤ R0 := by
          have hsq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβpos.le
          nlinarith only [hsq, hβ2, h4α0, Real.sqrt_nonneg β, hR0]
        have hbd : |Real.sqrt β * Real.cos (Real.pi * u)| ≤ R0 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)]
          nlinarith only [Real.abs_cos_le_one (Real.pi * u), haR, Real.sqrt_nonneg β]
        exact ⟨⟨by linarith only [hβ1, hβ2, ha1_pos], hβ2⟩, abs_le.mp hbd⟩
      have hsin_c : ContinuousOn (fun p : ℝ × ℝ => Real.pi * (Real.sin (Real.pi * p.2)) ^ (lam - 1))
          (Icc a1 α0 ×ˢ Icc 0 1) :=
        continuousOn_const.mul fun p _ =>
          ((Real.continuous_sin.comp (continuous_const.mul continuous_snd)).continuousAt.rpow_const
            (Or.inr (by linarith only [hlam]))).continuousWithinAt
      have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a1 α0 ×ˢ Icc 0 1) :=
        hsin_c.mul (hR_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, Real.sqrt p.1 * Real.cos (Real.pi * p.2))).continuousOn hmap)
      have hK'_cont : ContinuousOn (fun p : ℝ × ℝ => K' p.1 p.2) (Icc a1 α0 ×ˢ Icc 0 1) := by
        have h1 := hRα_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, Real.sqrt p.1 * Real.cos (Real.pi * p.2))).continuousOn hmap
        have h2 := hRx_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, Real.sqrt p.1 * Real.cos (Real.pi * p.2))).continuousOn hmap
        have h3 : ContinuousOn (fun p : ℝ × ℝ => Real.cos (Real.pi * p.2) / (2 * Real.sqrt p.1)) (Icc a1 α0 ×ˢ Icc 0 1) :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn.div
            (continuousOn_const.mul (Real.continuous_sqrt.comp continuous_fst).continuousOn)
            (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith only [ha1_pos, hp.1.1])).ne')
        exact hsin_c.mul (h1.add (h2.mul h3))
      have hK_deriv : ∀ β ∈ Icc a1 α0, ∀ u ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun γ => K γ u) (K' β u) (Icc a1 α0) β := by
        intro β hβ u hu
        have hβpos : 0 < β := by linarith only [ha1_pos, hβ.1]
        have hβI : β ∈ Icc (-α0) α0 := ⟨by linarith only [hβ.1, hβ.2, ha1_pos], hβ.2⟩
        set c := Real.cos (Real.pi * u)
        set xβ := Real.sqrt β * c
        have hxβ_mem : xβ ∈ Icc (-R0) R0 := (hmap (show (β, u) ∈ Icc a1 α0 ×ˢ Icc 0 1 from ⟨hβ, hu⟩)).2
        have hd_x : HasDerivWithinAt (fun γ => Real.sqrt γ * c) (c / (2 * Real.sqrt β)) (Icc a1 α0) β := by
          have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt β)) β := Real.hasDerivAt_sqrt hβpos.ne'
          exact ((hsq.mul_const c).congr_deriv (by ring)).hasDerivWithinAt
        have hd_R : HasDerivWithinAt (fun γ => R γ (Real.sqrt γ * c))
            (Rα β xβ + Rx β xβ * (c / (2 * Real.sqrt β))) (Icc a1 α0) β := by
          rw [hasDerivWithinAt_iff_tendsto_slope]
          have hpart2 : Tendsto (fun γ => (γ - β)⁻¹ * (R γ xβ - R β xβ)) (𝓝[Icc a1 α0 \ {β}] β) (𝓝 (Rα β xβ)) := by
            have h1 := hasDerivWithinAt_iff_tendsto_slope.mp ((hR_dα β hβI xβ hxβ_mem).mono
              (Icc_subset_Icc (show -α0 ≤ a1 by linarith only [ha1_pos, hα0_pos]) le_rfl))
            exact h1.congr fun γ => by rw [slope_def_field, div_eq_inv_mul]
          have hpart1 : Tendsto (fun γ => (γ - β)⁻¹ * (R γ (Real.sqrt γ * c) - R γ xβ))
              (𝓝[Icc a1 α0 \ {β}] β) (𝓝 (Rx β xβ * (c / (2 * Real.sqrt β)))) := by
            have hd_x' := hasDerivWithinAt_iff_tendsto_slope.mp hd_x
            simp only [div_eq_inv_mul] at hd_x'
            rw [Metric.tendsto_nhds]
            intro ε hε
            set D := |c / (2 * Real.sqrt β)| + 1
            have hD : 0 < D := by positivity
            have hRx_c := hRx_cont (β, xβ) ⟨hβI, hxβ_mem⟩
            rw [ContinuousWithinAt, Metric.tendsto_nhds] at hRx_c
            have hRx_mem := hRx_c (ε / (2 * D)) (by positivity)
            rw [nhdsWithin_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hRx_mem
            obtain ⟨U1, hU1, U2, hU2, hRx_sub⟩ := hRx_mem
            rw [mem_nhdsWithin] at hU1 hU2
            obtain ⟨V1, hV1o, hβV1, hV1sub⟩ := hU1
            obtain ⟨V2, hV2o, hxV2, hV2sub⟩ := hU2
            obtain ⟨r2, hr2, hball2⟩ := Metric.isOpen_iff.mp hV2o xβ hxV2
            have hxc : ContinuousAt (fun γ => Real.sqrt γ * c) β := by fun_prop
            have hx_near : ∀ᶠ γ in 𝓝[Icc a1 α0 \ {β}] β, Real.sqrt γ * c ∈ Metric.ball xβ r2 :=
              (hxc.tendsto.mono_left nhdsWithin_le_nhds) (Metric.ball_mem_nhds xβ hr2)
            have hslope_near : ∀ᶠ γ in 𝓝[Icc a1 α0 \ {β}] β,
                |(γ - β)⁻¹ * (Real.sqrt γ * c - xβ) - c / (2 * Real.sqrt β)| <
                  min 1 (ε / (2 * (|Rx β xβ| + 1))) := by
              rw [Metric.tendsto_nhds] at hd_x'
              have h := hd_x' (min 1 (ε / (2 * (|Rx β xβ| + 1)))) (by positivity)
              filter_upwards [h] with γ hγ
              rw [Real.dist_eq, slope_def_field, div_eq_inv_mul] at hγ
              have hrew0 : (2 * Real.sqrt β)⁻¹ * c = c / (2 * Real.sqrt β) := by ring
              rw [hrew0] at hγ; exact hγ
            have hV1_mem : ∀ᶠ γ in 𝓝[Icc a1 α0 \ {β}] β, γ ∈ V1 :=
              nhdsWithin_le_nhds (hV1o.mem_nhds hβV1)
            filter_upwards [hV1_mem, hx_near, hslope_near, self_mem_nhdsWithin] with γ hγV1 hγx hγsl ⟨hγI, _⟩
            rw [Real.dist_eq]
            have hγI' : γ ∈ Icc (-α0) α0 := ⟨by linarith only [hγI.1, hγI.2, ha1_pos], hγI.2⟩
            have hxγ_mem : Real.sqrt γ * c ∈ Icc (-R0) R0 := (hmap (show (γ, u) ∈ Icc a1 α0 ×ˢ Icc 0 1 from ⟨hγI, hu⟩)).2
            have hmvt : ∃ ξ ∈ uIcc xβ (Real.sqrt γ * c),
                R γ (Real.sqrt γ * c) - R γ xβ = Rx γ ξ * (Real.sqrt γ * c - xβ) := by
              rcases lt_trichotomy xβ (Real.sqrt γ * c) with hlt | heq | hgt
              · have hsub : Icc xβ (Real.sqrt γ * c) ⊆ Icc (-R0) R0 := Icc_subset_Icc hxβ_mem.1 hxγ_mem.2
                obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (R γ) (Rx γ) hlt
                  (fun y hy => (hR_dx γ hγI' y (hsub hy)).continuousWithinAt.mono hsub)
                  (fun y hy => (hR_dx γ hγI' y (hsub ⟨hy.1.le, hy.2.le⟩)).hasDerivAt
                    (Icc_mem_nhds (lt_of_le_of_lt hxβ_mem.1 hy.1) (lt_of_lt_of_le hy.2 hxγ_mem.2)))
                refine ⟨ξ, by rw [uIcc_of_le hlt.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
                have hne : Real.sqrt γ * c - xβ ≠ 0 := by linarith only [hlt]
                rw [eq_div_iff hne] at hξeq; linarith only [hξeq]
              · exact ⟨xβ, left_mem_uIcc, by rw [heq]; ring⟩
              · have hsub : Icc (Real.sqrt γ * c) xβ ⊆ Icc (-R0) R0 := Icc_subset_Icc hxγ_mem.1 hxβ_mem.2
                obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (R γ) (Rx γ) hgt
                  (fun y hy => (hR_dx γ hγI' y (hsub hy)).continuousWithinAt.mono hsub)
                  (fun y hy => (hR_dx γ hγI' y (hsub ⟨hy.1.le, hy.2.le⟩)).hasDerivAt
                    (Icc_mem_nhds (lt_of_le_of_lt hxγ_mem.1 hy.1) (lt_of_lt_of_le hy.2 hxβ_mem.2)))
                refine ⟨ξ, by rw [uIcc_of_ge hgt.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
                have hne : xβ - Real.sqrt γ * c ≠ 0 := by linarith only [hgt]
                rw [eq_div_iff hne] at hξeq; linarith only [hξeq]
            obtain ⟨ξ, hξ_u, hξ_eq⟩ := hmvt
            have hξ_Icc : ξ ∈ Icc (-R0) R0 := uIcc_subset_Icc hxβ_mem hxγ_mem hξ_u
            have hξ_ball : ξ ∈ Metric.ball xβ r2 := by
              rw [Metric.mem_ball, Real.dist_eq] at hγx ⊢
              rcases le_total xβ (Real.sqrt γ * c) with hle | hge
              · rw [uIcc_of_le hle] at hξ_u
                rw [abs_of_nonneg (by linarith only [hξ_u.1])]
                rw [abs_of_nonneg (by linarith only [hle])] at hγx
                linarith only [hξ_u.2, hγx]
              · rw [uIcc_of_ge hge] at hξ_u
                rw [abs_of_nonpos (by linarith only [hξ_u.2])]
                rw [abs_of_nonpos (by linarith only [hge])] at hγx
                linarith only [hξ_u.1, hγx]
            have hRx_diff : |Rx γ ξ - Rx β xβ| < ε / (2 * D) := by
              have hmem_p : (γ, ξ) ∈ U1 ×ˢ U2 := ⟨hV1sub ⟨hγV1, hγI'⟩, hV2sub ⟨hball2 hξ_ball, hξ_Icc⟩⟩
              have h1 : dist (Rx γ ξ) (Rx β xβ) < ε / (2 * D) := hRx_sub hmem_p
              rwa [Real.dist_eq] at h1
            set sl := (γ - β)⁻¹ * (Real.sqrt γ * c - xβ)
            have hsl_bd : |sl| ≤ D := by
              have h1 : |sl - c / (2 * Real.sqrt β)| < 1 := lt_of_lt_of_le hγsl (min_le_left _ _)
              have h2 : |sl| - |c / (2 * Real.sqrt β)| ≤ |sl - c / (2 * Real.sqrt β)| := abs_sub_abs_le_abs_sub _ _
              dsimp only [D]; linarith only [h1, h2]
            have hsl_diff : |sl - c / (2 * Real.sqrt β)| < ε / (2 * (|Rx β xβ| + 1)) :=
              lt_of_lt_of_le hγsl (min_le_right _ _)
            have hrew : (γ - β)⁻¹ * (R γ (Real.sqrt γ * c) - R γ xβ) - Rx β xβ * (c / (2 * Real.sqrt β)) =
                (Rx γ ξ - Rx β xβ) * sl + Rx β xβ * (sl - c / (2 * Real.sqrt β)) := by
              rw [hξ_eq]; dsimp only [sl]; ring
            rw [hrew]
            have htri : |(Rx γ ξ - Rx β xβ) * sl + Rx β xβ * (sl - c / (2 * Real.sqrt β))| ≤
                |Rx γ ξ - Rx β xβ| * |sl| + |Rx β xβ| * |sl - c / (2 * Real.sqrt β)| :=
              (abs_add_le _ _).trans_eq (by simp only [abs_mul])
            have ht1 : |Rx γ ξ - Rx β xβ| * |sl| < ε / 2 := by
              calc |Rx γ ξ - Rx β xβ| * |sl| ≤ |Rx γ ξ - Rx β xβ| * D := mul_le_mul_of_nonneg_left hsl_bd (abs_nonneg _)
                _ < (ε / (2 * D)) * D := mul_lt_mul_of_pos_right hRx_diff hD
                _ = ε / 2 := by field_simp [hD.ne']
            have ht2 : |Rx β xβ| * |sl - c / (2 * Real.sqrt β)| < ε / 2 := by
              have hden : 0 < |Rx β xβ| + 1 := by positivity
              calc |Rx β xβ| * |sl - c / (2 * Real.sqrt β)|
                  ≤ (|Rx β xβ| + 1) * |sl - c / (2 * Real.sqrt β)| :=
                    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
                _ < (|Rx β xβ| + 1) * (ε / (2 * (|Rx β xβ| + 1))) := mul_lt_mul_of_pos_left hsl_diff hden
                _ = ε / 2 := by field_simp [hden.ne']
            linarith only [htri, ht1, ht2]
          have hsum := hpart2.add hpart1
          refine hsum.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with γ _
          rw [slope_def_field, div_eq_inv_mul]; ring
        exact (hd_R.const_mul (Real.pi * (Real.sin (Real.pi * u)) ^ (lam - 1))).congr_deriv (by dsimp only [K', xβ, c])
      have ha1_lt_α : a1 < α := half_lt_self hpos
      have hd_int := hasDerivWithinAt_integral_Icc hK_cont hK'_cont hK_deriv ⟨ha1_lt_α.le, hα.2⟩
      have hd_scaled := hd_int.const_mul (wtNorm lam)⁻¹
      have h_ev : cR =ᶠ[𝓝[Icc (-α0) α0] α] fun β => (wtNorm lam)⁻¹ * ∫ u in (0 : ℝ)..1, K β u := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha1_lt_α),
          self_mem_nhdsWithin] with β hβ1 hβ2
        have hβpos : 0 < β := lt_trans ha1_pos hβ1
        simp only [cR, wtObsR, hβpos, ↓reduceIte, wtMean]
        rw [hK_eq β ⟨hβ1.le, hβ2.2⟩]
      have hmem : Icc a1 α0 ∈ 𝓝[Icc (-α0) α0] α := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi a1, isOpen_Ioi, Set.mem_Ioi.mpr ha1_lt_α, fun β hβ => ⟨hβ.1.le, hβ.2.2⟩⟩
      have hd_sub := (hd_scaled.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq h_ev
        (by simp only [cR, wtObsR, hpos, ↓reduceIte, wtMean]; rw [hK_eq α ⟨ha1_lt_α.le, hα.2⟩])
      refine hd_sub.congr_deriv ?_
      simp only [cR', hpos, ↓reduceIte]; rw [hK'_eq]
  -- Pointwise bound on `|cR' α|` for `α ∈ Icc (-α0) α0` (sharper bound `B(√|α|)`):
  have hcR'_bd_pt : ∀ α ∈ Icc (-α0) α0,
      |cR' α| ≤ Mα * (Real.sqrt |α|) ^ q + M / 2 * (Real.sqrt |α|) ^ (q - 2) := by
    intro α hα
    dsimp only [cR']; split_ifs with hαpos
    · have ha_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hαpos
      have haR : Real.sqrt α ≤ R0 := by
        have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos.le
        nlinarith only [hsq, hα.2, h4α0, ha_pos, hR0]
      set B := Mα * (Real.sqrt α) ^ q + M / 2 * (Real.sqrt α) ^ (q - 2)
      have hsin_c : ContinuousOn (fun θ => (Real.sin θ) ^ (lam - 1)) (Icc 0 Real.pi) :=
        fun θ _ => (Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith only [hlam]))).continuousWithinAt
      have hRc : ContinuousOn (fun θ => Rα α (Real.sqrt α * Real.cos θ) +
          Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α))) (Icc 0 Real.pi) := by
        have hmap : MapsTo (fun θ => (α, Real.sqrt α * Real.cos θ)) (Icc 0 Real.pi) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) :=
          fun θ _ => ⟨hα, abs_le.mp (by rw [abs_mul, abs_of_pos ha_pos]; nlinarith only [Real.abs_cos_le_one θ, haR, ha_pos])⟩
        have h1 := hRα_cont.comp (continuousOn_const.prodMk (continuousOn_const.mul Real.continuous_cos.continuousOn)) hmap
        have h2 := hRx_cont.comp (continuousOn_const.prodMk (continuousOn_const.mul Real.continuous_cos.continuousOn)) hmap
        exact h1.add (h2.mul (Real.continuous_cos.continuousOn.div continuousOn_const fun _ _ => by positivity))
      have hpt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
          |Rα α (Real.sqrt α * Real.cos θ) + Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α))| ≤ B := by
        intro θ _
        have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have hx_abs : |Real.sqrt α * Real.cos θ| ≤ Real.sqrt α := by
          rw [abs_mul, abs_of_pos ha_pos]; nlinarith only [hcos, ha_pos]
        have hx_mem : Real.sqrt α * Real.cos θ ∈ Icc (-R0) R0 := abs_le.mp (hx_abs.trans haR)
        have h1 := (hRαbd α hα _ hx_mem).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_abs q) hMα)
        have h2 := (hRxbd α hα _ hx_mem).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_abs (q - 1)) hM)
        have h3 : |Real.cos θ / (2 * Real.sqrt α)| ≤ 1 / (2 * Real.sqrt α) := by
          rw [abs_div, abs_of_pos (show 0 < 2 * Real.sqrt α by positivity)]
          exact div_le_div_of_nonneg_right hcos (by positivity)
        have hpow : (Real.sqrt α) ^ (q - 1) / Real.sqrt α = (Real.sqrt α) ^ (q - 2) := by
          have : (Real.sqrt α) ^ (q - 1) = (Real.sqrt α) ^ (q - 2) * Real.sqrt α := by
            rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
          rw [this, mul_div_cancel_right₀ _ ha_pos.ne']
        have hprod : |Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α))| ≤ M / 2 * (Real.sqrt α) ^ (q - 2) := by
          rw [abs_mul]
          calc _ ≤ (M * (Real.sqrt α) ^ (q - 1)) * (1 / (2 * Real.sqrt α)) := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
            _ = M / 2 * ((Real.sqrt α) ^ (q - 1) / Real.sqrt α) := by ring
            _ = M / 2 * (Real.sqrt α) ^ (q - 2) := by rw [hpow]
        exact (abs_add_le _ _).trans (add_le_add h1 hprod)
      have h1 : IntervalIntegrable (fun θ => (Real.sin θ) ^ (lam - 1) *
          (Rα α (Real.sqrt α * Real.cos θ) + Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α))))
          volume 0 Real.pi := (hsin_c.mul hRc).intervalIntegrable_of_Icc Real.pi_pos.le
      have h2 : IntervalIntegrable (fun θ => B * (Real.sin θ) ^ (lam - 1)) volume 0 Real.pi :=
        (continuousOn_const.mul hsin_c).intervalIntegrable_of_Icc Real.pi_pos.le
      have hmono : |∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (lam - 1) *
            (Rα α (Real.sqrt α * Real.cos θ) + Rx α (Real.sqrt α * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt α)))| ≤
          B * wtNorm lam := by
        refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
        unfold wtNorm
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on Real.pi_pos.le h1.abs h2 fun θ hθ => ?_
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hpt θ hθ) (Real.rpow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) _)
      rw [abs_mul, abs_of_pos (inv_pos.mpr (wtNorm_pos hlam)), abs_of_pos hαpos]
      calc _ ≤ (wtNorm lam)⁻¹ * (B * wtNorm lam) := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (wtNorm_pos hlam).le)
        _ = B := by field_simp [(wtNorm_pos hlam).ne']
    · rw [abs_zero]; positivity
  have hcR'_cont : ContinuousOn cR' (Icc (-α0) α0) := by
    intro α hα
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · have h_ev : cR' =ᶠ[𝓝[Icc (-α0) α0] α] fun _ => 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hneg)] with β hβ
        simp only [cR', not_lt.mpr hβ.le, ↓reduceIte]
      exact continuousWithinAt_const.congr_of_eventuallyEq h_ev (by simp [cR', not_lt.mpr hneg.le])
    · rw [ContinuousWithinAt, show cR' 0 = 0 by simp [cR']]
      have h0 : Tendsto (fun β : ℝ => Mα * (Real.sqrt |β|) ^ q + M / 2 * (Real.sqrt |β|) ^ (q - 2))
          (𝓝[Icc (-α0) α0] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun β : ℝ => Mα * (Real.sqrt |β|) ^ q + M / 2 * (Real.sqrt |β|) ^ (q - 2)) 0 := by fun_prop
        simpa only [abs_zero, Real.sqrt_zero, zero_pow (by omega : q ≠ 0), zero_pow (by omega : q - 2 ≠ 0),
          mul_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [self_mem_nhdsWithin] with β hβ
      rw [Real.norm_eq_abs]; exact hcR'_bd_pt β hβ
    · set S := Icc (α / 2) α0
      have hK_c : ContinuousOn (fun p : ℝ × ℝ => (Real.sin p.2) ^ (lam - 1) *
          (Rα p.1 (Real.sqrt p.1 * Real.cos p.2) +
            Rx p.1 (Real.sqrt p.1 * Real.cos p.2) * (Real.cos p.2 / (2 * Real.sqrt p.1)))) (S ×ˢ Icc 0 Real.pi) := by
        have hsin : ContinuousOn (fun p : ℝ × ℝ => (Real.sin p.2) ^ (lam - 1)) (S ×ˢ Icc 0 Real.pi) :=
          fun p _ => ((Real.continuous_sin.comp continuous_snd).continuousAt.rpow_const (Or.inr (by linarith only [hlam]))).continuousWithinAt
        have hmap : MapsTo (fun p : ℝ × ℝ => (p.1, Real.sqrt p.1 * Real.cos p.2)) (S ×ˢ Icc 0 Real.pi) (Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
          rintro ⟨β, θ⟩ ⟨⟨hβ1, hβ2⟩, _⟩
          have hβpos : 0 < β := by linarith only [hpos, hβ1]
          have haR : Real.sqrt β ≤ R0 := by
            have hsq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβpos.le
            nlinarith only [hsq, hβ2, h4α0, Real.sqrt_nonneg β, hR0]
          exact ⟨⟨by linarith only [hβ1, hβ2, hpos], hβ2⟩,
            abs_le.mp (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)]; nlinarith only [Real.abs_cos_le_one θ, haR, Real.sqrt_nonneg β])⟩
        have h1 := hRα_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, Real.sqrt p.1 * Real.cos p.2)).continuousOn hmap
        have h2 := hRx_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, Real.sqrt p.1 * Real.cos p.2)).continuousOn hmap
        have h3 : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2 / (2 * Real.sqrt p.1)) (S ×ˢ Icc 0 Real.pi) :=
          (Real.continuous_cos.comp continuous_snd).continuousOn.div
            (continuousOn_const.mul (Real.continuous_sqrt.comp continuous_fst).continuousOn)
            (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith only [hpos, hp.1.1])).ne')
        exact hsin.mul (h1.add (h2.mul h3))
      have hint_c := ((continuousOn_const (c := (wtNorm lam)⁻¹)).mul (continuousOn_integral_param Real.pi_pos.le hK_c)) α ⟨by linarith only [hpos], hα.2⟩
      have hmem : S ∈ 𝓝[Icc (-α0) α0] α := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi (α / 2), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith only [hpos]), fun β hβ => ⟨(Set.mem_Ioi.mp hβ.1).le, hβ.2.2⟩⟩
      have h_ev : cR' =ᶠ[𝓝[Icc (-α0) α0] α] fun β => (wtNorm lam)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (lam - 1) * (Rα β (Real.sqrt β * Real.cos θ) +
            Rx β (Real.sqrt β * Real.cos θ) * (Real.cos θ / (2 * Real.sqrt β))) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with β hβ
        simp only [cR', Set.mem_Ioi.mp hβ, ↓reduceIte]
      exact (hint_c.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq h_ev (by simp only [Pi.mul_apply, cR', hpos, ↓reduceIte])
  have hdeq : EqOn (derivWithin cR (Icc (-α0) α0)) cR' (Icc (-α0) α0) :=
    fun α hα => (hd_all α hα).derivWithin (hud α hα)
  have hC1 : ContDiffOn ℝ 1 cR (Icc (-α0) α0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨fun α hα => (hd_all α hα).differentiableWithinAt, by simp, contDiffOn_zero.mpr (hcR'_cont.congr hdeq)⟩
  refine ⟨hC1, by rw [hdeq ⟨by linarith only [hα0_pos], hα0_pos.le⟩]; simp [cR'], fun α hα => ?_⟩
  rw [hdeq hα]
  have hsq_le : Real.sqrt |α| ≤ Real.sqrt α0 := Real.sqrt_le_sqrt (abs_le.mpr hα)
  exact (hcR'_bd_pt α hα).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le q) hMα)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le (q - 2)) (by positivity)))

/-! ### 3. Joint continuity of `wtSolR` -/

/-- Joint continuity of `(μ, α, x) ↦ wtSolR lam (R μ α) α x` on `K × [-α0, α0] × [-R0, R0]`. -/
lemma wtSolR_continuousOn {P : Type*} [TopologicalSpace P] {K : Set P}
    {lam R0 α0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M) (h4α0 : 4 * α0 ≤ R0 ^ 2)
    {q : ℕ} (hq : 3 ≤ q) {R : P → ℝ → ℝ → ℝ}
    (hR_cont : ContinuousOn (fun p : P × ℝ × ℝ => R p.1 p.2.1 p.2.2) (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0))
    (hRbd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |R μ α s| ≤ M * |s| ^ q) :
    ContinuousOn (fun p : P × ℝ × ℝ => wtSolR lam (R p.1 p.2.1) p.2.1 p.2.2)
      (K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0) := by
  have hobs_c := wtObsR_continuousOn hlam hR0 hM h4α0 hq hR_cont hRbd
  set Dom : Set (P × ℝ × ℝ) := K ×ˢ Icc (-α0) α0 ×ˢ Icc (-R0) R0
  -- Reflection symmetry: `wtSolR lam (R(-·)) α (-x) = -wtSolR lam R α x`
  have hrefl : ∀ (R' : ℝ → ℝ) (α x : ℝ), ContinuousOn R' (Icc (-R0) R0) → α ∈ Icc (-α0) α0 → x ∈ Icc (-R0) R0 →
      wtSolR lam (fun s => R' (-s)) α (-x) = -wtSolR lam R' α x := by
    intro R' α x hR'c hα _
    unfold wtSolR
    split_ifs with hαpos hαneg
    · set a := Real.sqrt α
      have ha : 0 < a := Real.sqrt_pos.mpr hαpos
      have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
      have haR : 2 * a ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
      have hmean_refl : wtMean lam (fun s => R' (-s)) α = wtMean lam R' α := by
        unfold wtMean; congr 1
        have hsub := intervalIntegral.integral_comp_sub_left
          (f := fun θ => (Real.sin θ) ^ (lam - 1) * R' (Real.sqrt α * Real.cos θ)) Real.pi (a := (0 : ℝ)) (b := Real.pi)
        simp only [sub_zero, sub_self, Real.sin_pi_sub, Real.cos_pi_sub, mul_neg] at hsub
        exact hsub
      set F : ℝ → ℝ := fun s => R' s - wtMean lam R' α
      have hFn_eq : (fun s => R' (-s) - wtMean lam (fun t => R' (-t)) α) = fun s => F (-s) := by
        ext s; rw [hmean_refl]
      rw [hFn_eq]
      have hFc : ContinuousOn F (Icc (-a) a) :=
        (hR'c.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))).sub continuousOn_const
      have hFmean : wtMean lam F (a ^ 2) = 0 := by
        rw [ha2, wtMean_sub hlam (hR'c.mono (Icc_subset_Icc (by linarith only [ha, haR]) (by linarith only [ha, haR]))) continuousOn_const,
          wtMean_const hlam, sub_self]
      unfold wtGreenPos
      split_ifs with hnx hx0 hx0'
      · obtain rfl : x = 0 := le_antisymm (by linarith only [hnx]) hx0
        simp only [neg_zero]
        have h1 := wtGreenR_eq_wtGreenL hlam ha (by linarith only [ha] : -a < 0) ha hFc hFmean
        unfold wtGreenL at h1
        have h2 : wtGreenR lam a (fun s => F (-s)) 0 = -wtGreenR lam a F 0 := by
          simp only [neg_zero] at h1; linarith only [h1]
        exact h2
      · unfold wtGreenL; ring
      · unfold wtGreenL; simp only [neg_neg]
      · exfalso; linarith only [hnx, hx0']
    · unfold wtGreenNeg
      have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -x)
        (f := fun s => (s ^ 2 + -α) ^ (lam / 2 - 1) * R' s)
      simp only [neg_zero, neg_neg, even_two.neg_pow] at hsub
      have hsq : (-x) ^ 2 = x ^ 2 := by ring
      have hsub' : ∫ s in (0 : ℝ)..(-x), (s ^ 2 + -α) ^ (lam / 2 - 1) * R' (-s) =
          -∫ s in (0 : ℝ)..x, (s ^ 2 + -α) ^ (lam / 2 - 1) * R' s := by
        rw [hsub, intervalIntegral.integral_symm 0 x]
      rw [hsq, hsub']; ring
    · unfold wtGreenZero
      split_ifs with hnx hx0 hx0'
      · simp
      · exact absurd (neg_eq_zero.mp hnx) hx0
      · exact absurd (neg_eq_zero.mpr hx0') hnx
      · have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -x)
          (f := fun s => |s| ^ (lam - 2) * R' s)
        simp only [neg_zero, neg_neg, abs_neg] at hsub
        have hsub' : ∫ s in (0 : ℝ)..(-x), |s| ^ (lam - 2) * R' (-s) =
            -∫ s in (0 : ℝ)..x, |s| ^ (lam - 2) * R' s := by
          rw [hsub, intervalIntegral.integral_symm 0 x]
        rw [abs_neg, hsub']; ring
  intro ⟨μ0, α0', x0⟩ ⟨hμ0, hα0', hx0⟩
  rcases lt_trichotomy α0' 0 with hneg | rfl | hpos
  · -- Case 1: `α0' < 0`
    set S : Set (P × ℝ × ℝ) := K ×ˢ Icc (-α0) (α0' / 2) ×ˢ Icc (-R0) R0
    have hK_c : ContinuousOn (fun p : (P × ℝ × ℝ) × ℝ =>
        ((p.1.2.2 * p.2) ^ 2 - p.1.2.1) ^ (lam / 2 - 1) * R p.1.1 p.1.2.1 (p.1.2.2 * p.2)) (S ×ˢ Icc 0 1) := by
      have hpow : ContinuousOn (fun p : (P × ℝ × ℝ) × ℝ => ((p.1.2.2 * p.2) ^ 2 - p.1.2.1) ^ (lam / 2 - 1)) (S ×ˢ Icc 0 1) :=
        fun p hp => ((by fun_prop : ContinuousAt (fun q : (P × ℝ × ℝ) × ℝ => (q.1.2.2 * q.2) ^ 2 - q.1.2.1) p).rpow_const
          (Or.inl (by nlinarith only [sq_nonneg (p.1.2.2 * p.2), hp.1.2.1.2, hneg]))).continuousWithinAt
      have hmap : MapsTo (fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1, p.1.2.2 * p.2)) (S ×ˢ Icc 0 1) Dom := by
        rintro ⟨⟨μ, α, x⟩, u⟩ ⟨⟨hμ, ⟨hα1, hα2⟩, hx⟩, hu⟩
        have hα0_lo : -α0 ≤ α0' := hα0'.1
        have hα0_hi : α0' ≤ α0 := hα0'.2
        have hα_hi : α ≤ α0 := by linarith only [hα2, hneg, hα0_lo, hα0_hi]
        refine ⟨hμ, ⟨hα1, hα_hi⟩, abs_le.mp ?_⟩
        rw [abs_mul, abs_of_nonneg hu.1]
        have hx_le : |x| ≤ R0 := abs_le.mpr hx
        nlinarith only [hx_le, hu.1, hu.2, hR0]
      exact hpow.mul (hR_cont.comp (by fun_prop : Continuous fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1, p.1.2.2 * p.2)).continuousOn hmap)
    have hpre : ContinuousOn (fun p : P × ℝ × ℝ => (p.2.2 ^ 2 - p.2.1) ^ (-lam / 2) * p.2.2) S := by
      have h1 : ContinuousOn (fun p : P × ℝ × ℝ => (p.2.2 ^ 2 - p.2.1) ^ (-lam / 2)) S := by
        intro p hp
        exact ((by fun_prop : ContinuousAt (fun q : P × ℝ × ℝ => q.2.2 ^ 2 - q.2.1) p).rpow_const
          (Or.inl (by nlinarith only [sq_nonneg p.2.2, hp.2.1.2, hneg]))).continuousWithinAt
      exact h1.mul (continuous_snd.comp continuous_snd).continuousOn
    have hint_c := (hpre.mul (continuousOn_integral_param zero_le_one hK_c)) (μ0, α0', x0)
      ⟨hμ0, ⟨hα0'.1, by linarith only [hneg]⟩, hx0⟩
    have hmem : S ∈ 𝓝[Dom] (μ0, α0', x0) := by
      rw [mem_nhdsWithin]
      exact ⟨univ ×ˢ Iio (α0' / 2) ×ˢ univ, isOpen_univ.prod (isOpen_Iio.prod isOpen_univ),
        ⟨trivial, Set.mem_Iio.mpr (by linarith only [hneg]), trivial⟩,
        fun p hp => ⟨hp.2.1, ⟨hp.2.2.1.1, (Set.mem_Iio.mp hp.1.2.1).le⟩, hp.2.2.2⟩⟩
    have hneg_eq : ∀ μ α x, α < 0 → wtSolR lam (R μ α) α x =
        (x ^ 2 - α) ^ (-lam / 2) * x * ∫ u in (0 : ℝ)..1, ((x * u) ^ 2 - α) ^ (lam / 2 - 1) * R μ α (x * u) := by
      intro μ α x hαn
      simp only [wtSolR, not_lt.mpr hαn.le, hαn, ↓reduceIte, wtGreenNeg]
      have hrew : ∀ s : ℝ, s ^ 2 + -α = s ^ 2 - α := fun s => by ring
      simp_rw [hrew]
      rcases eq_or_ne x 0 with rfl | hx_ne
      · simp
      · have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
          (f := fun s => (s ^ 2 - α) ^ (lam / 2 - 1) * R μ α s) hx_ne
        simp only [mul_zero, mul_one, smul_eq_mul] at hsub
        have h1 : ∫ s in (0 : ℝ)..x, (s ^ 2 - α) ^ (lam / 2 - 1) * R μ α s =
            x * ∫ u in (0 : ℝ)..1, ((x * u) ^ 2 - α) ^ (lam / 2 - 1) * R μ α (x * u) := by
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul]
        rw [h1]; ring
    have h_ev : (fun p : P × ℝ × ℝ => wtSolR lam (R p.1 p.2.1) p.2.1 p.2.2) =ᶠ[𝓝[Dom] (μ0, α0', x0)]
        fun p => (p.2.2 ^ 2 - p.2.1) ^ (-lam / 2) * p.2.2 *
          ∫ u in (0 : ℝ)..1, ((p.2.2 * u) ^ 2 - p.2.1) ^ (lam / 2 - 1) * R p.1 p.2.1 (p.2.2 * u) := by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod (isOpen_Iio.prod isOpen_univ)).mem_nhds ⟨trivial, hneg, trivial⟩)] with p hp
      exact hneg_eq p.1 p.2.1 p.2.2 hp.2.1
    exact (hint_c.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq h_ev (hneg_eq μ0 α0' x0 hneg)
  · -- Case 2: `α0' = 0`
    rcases eq_or_ne x0 0 with rfl | hx0_ne
    · rw [ContinuousWithinAt, show wtSolR lam (R μ0 0) 0 0 = 0 by simp [wtSolR, wtGreenZero]]
      have h0 : Tendsto (fun p : P × ℝ × ℝ => wtC0 lam q * M * (max |p.2.2| (Real.sqrt |p.2.1|)) ^ (q - 1))
          (𝓝[Dom] (μ0, 0, 0)) (𝓝 0) := by
        have hc : ContinuousAt (fun p : P × ℝ × ℝ => wtC0 lam q * M * (max |p.2.2| (Real.sqrt |p.2.1|)) ^ (q - 1)) (μ0, 0, 0) := by fun_prop
        simpa only [abs_zero, Real.sqrt_zero, max_self, zero_pow (by omega : q - 1 ≠ 0), mul_zero] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [self_mem_nhdsWithin] with ⟨μ, α, x⟩ ⟨hμ, hα, hx⟩
      rw [Real.norm_eq_abs]
      have hRc : ContinuousOn (R μ α) (Icc (-R0) R0) :=
        hR_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun s hs => ⟨hμ, hα, hs⟩)
      exact wtSolR_abs_le hlam hR0 hM h4α0 hq hRc (hRbd μ hμ α hα) hα hx
    · -- Helper for `y0 > 0`:
      have hpos_x0 : ∀ {R' : P → ℝ → ℝ → ℝ},
          ContinuousOn (fun p : P × ℝ × ℝ => R' p.1 p.2.1 p.2.2) Dom →
          (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |R' μ α s| ≤ M * |s| ^ q) →
          ∀ {y0 : ℝ}, y0 ∈ Icc (-R0) R0 → 0 < y0 →
            ContinuousWithinAt (fun p : P × ℝ × ℝ => wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2) Dom (μ0, 0, y0) := by
        intro R' hR'c hR'bd y0 hy0 hy0_pos
        have hobs'c := wtObsR_continuousOn hlam hR0 hM h4α0 hq hR'c hR'bd
        rw [ContinuousWithinAt, Metric.tendsto_nhds]
        intro ε hε
        set C := (2 : ℝ) ^ (lam / 2) * wtC0 lam q * M + 1
        have hC : 0 < C := by dsimp only [C]; unfold wtC0; positivity
        have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < y0 / 2 ∧ C * δ ^ (lam + (q : ℝ) - 1) < (ε / 4) * (y0 / 2) ^ lam := by
          have hexp : 0 < lam + (q : ℝ) - 1 := by have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith only [hlam, hq3]
          have ht : Tendsto (fun δ : ℝ => C * δ ^ (lam + (q : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun δ : ℝ => C * δ ^ (lam + (q : ℝ) - 1)) 0 :=
              continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hexp.le))
            simpa only [Real.zero_rpow hexp.ne', mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
          have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ^ (lam + (q : ℝ) - 1) < (ε / 4) * (y0 / 2) ^ lam :=
            ht (Iio_mem_nhds (by positivity : (0 : ℝ) < (ε / 4) * (y0 / 2) ^ lam))
          obtain ⟨δ, hδ1, hδ2⟩ := (hmem.and (Ioo_mem_nhdsGT (half_pos hy0_pos))).exists
          exact ⟨δ, hδ2.1, hδ2.2, hδ1⟩
        obtain ⟨δ, hδ_pos, hδ_lt, hδ_small⟩ := hex_δ
        set Sδ : Set (P × ℝ × ℝ) := K ×ˢ (Icc (-α0) α0 ∩ Icc (-((δ / 2) ^ 2)) ((δ / 2) ^ 2)) ×ˢ Icc (3 * y0 / 4) R0
        set J : P × ℝ × ℝ → ℝ := fun p =>
          (p.2.2 ^ 2 - p.2.1) ^ (-lam / 2) * ((p.2.2 - δ) *
            ∫ u in (0 : ℝ)..1, (((δ + (p.2.2 - δ) * u) ^ 2 - p.2.1) ^ (lam / 2 - 1) *
              (R' p.1 p.2.1 (δ + (p.2.2 - δ) * u) - wtObsR lam (R' p.1 p.2.1) p.2.1)))
        have hJ_cont : ContinuousOn J Sδ := by
          have hpre : ContinuousOn (fun p : P × ℝ × ℝ => (p.2.2 ^ 2 - p.2.1) ^ (-lam / 2) * (p.2.2 - δ)) Sδ := by
            have h1 : ContinuousOn (fun p : P × ℝ × ℝ => (p.2.2 ^ 2 - p.2.1) ^ (-lam / 2)) Sδ := by
              intro p hp
              exact ((by fun_prop : ContinuousAt (fun q : P × ℝ × ℝ => q.2.2 ^ 2 - q.2.1) p).rpow_const
                (Or.inl (by nlinarith only [hp.2.1.2.2, hp.2.2.1, hδ_pos, hδ_lt, hy0_pos]))).continuousWithinAt
            exact h1.mul ((continuous_snd.comp continuous_snd).continuousOn.sub continuousOn_const)
          have hK_c : ContinuousOn (fun p : (P × ℝ × ℝ) × ℝ =>
              ((δ + (p.1.2.2 - δ) * p.2) ^ 2 - p.1.2.1) ^ (lam / 2 - 1) *
                (R' p.1.1 p.1.2.1 (δ + (p.1.2.2 - δ) * p.2) - wtObsR lam (R' p.1.1 p.1.2.1) p.1.2.1)) (Sδ ×ˢ Icc 0 1) := by
            have hpow : ContinuousOn (fun p : (P × ℝ × ℝ) × ℝ =>
                ((δ + (p.1.2.2 - δ) * p.2) ^ 2 - p.1.2.1) ^ (lam / 2 - 1)) (Sδ ×ˢ Icc 0 1) := by
              intro p hp
              have hge : δ ≤ δ + (p.1.2.2 - δ) * p.2 := by nlinarith only [hp.1.2.2.1, hδ_lt, hy0_pos, hp.2.1]
              have hpos' : 0 < (δ + (p.1.2.2 - δ) * p.2) ^ 2 - p.1.2.1 := by nlinarith only [hge, hδ_pos, hp.1.2.1.2.2]
              exact ((by fun_prop : ContinuousAt (fun q : (P × ℝ × ℝ) × ℝ => (δ + (q.1.2.2 - δ) * q.2) ^ 2 - q.1.2.1) p).rpow_const
                (Or.inl hpos'.ne')).continuousWithinAt
            have hmap1 : MapsTo (fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1, δ + (p.1.2.2 - δ) * p.2)) (Sδ ×ˢ Icc 0 1) Dom := by
              rintro ⟨⟨μ, α, x⟩, u⟩ ⟨⟨hμ, ⟨hα, _⟩, ⟨hx1, hx2⟩⟩, ⟨hu1, hu2⟩⟩
              refine ⟨hμ, hα, by nlinarith only [hδ_pos, hδ_lt, hy0_pos, hx1, hu1, hR0],
                by nlinarith only [hδ_pos, hδ_lt, hy0_pos, hx1, hx2, hu2]⟩
            have hmap2 : MapsTo (fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1)) (Sδ ×ˢ Icc 0 1) (K ×ˢ Icc (-α0) α0) :=
              fun p hp => ⟨hp.1.1, hp.1.2.1.1⟩
            exact hpow.mul ((hR'c.comp (by fun_prop : Continuous fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1, δ + (p.1.2.2 - δ) * p.2)).continuousOn hmap1).sub
              (hobs'c.comp (by fun_prop : Continuous fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1)).continuousOn hmap2))
          exact (hpre.mul (continuousOn_integral_param zero_le_one hK_c)).congr fun p _ => by simp only [Pi.mul_apply, J]; ring
        -- On `Sδ`, `|wtSolR p - J p| < ε / 4`!
        have hdiff_J : ∀ p ∈ Sδ, |wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2 - J p| < ε / 4 := by
          rintro ⟨μ, α, x⟩ ⟨hμ, ⟨hα, hα_lo, hα_hi⟩, ⟨hx1, hx2⟩⟩
          have hx_pos : 0 < x := by linarith only [hy0_pos, hx1]
          have hδ_lt_x : δ < x := by linarith only [hδ_lt, hy0_pos, hx1]
          have hδ_le_R0 : δ ≤ R0 := by linarith only [hδ_lt_x, hx2]
          have hRc : ContinuousOn (R' μ α) (Icc (-R0) R0) :=
            hR'c.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun s hs => ⟨hμ, hα, hs⟩)
          have hx2α_ge : (y0 / 2) ^ 2 ≤ x ^ 2 - α := by nlinarith only [hx1, hα_hi, hδ_lt, hδ_pos, hy0_pos]
          have hden_pos : 0 < x ^ 2 - α := lt_of_lt_of_le (sq_pos_of_pos (half_pos hy0_pos)) hx2α_ge
          have hinv_le : (x ^ 2 - α) ^ (-lam / 2) ≤ ((y0 / 2) ^ lam)⁻¹ := by
            have h1 : (y0 / 2) ^ lam ≤ (x ^ 2 - α) ^ (lam / 2) := by
              have h2 := Real.rpow_le_rpow (sq_nonneg _) hx2α_ge (show (0 : ℝ) ≤ lam / 2 by linarith only [hlam])
              have h3 : ((y0 / 2) ^ 2) ^ (lam / 2) = (y0 / 2) ^ lam := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (half_pos hy0_pos).le]; congr 1; norm_num; ring
              rwa [h3] at h2
            have hinv := inv_anti₀ (Real.rpow_pos_of_pos (half_pos hy0_pos) lam) h1
            rwa [← Real.rpow_neg hden_pos.le, show -(lam / 2) = -lam / 2 by ring] at hinv
          -- Rewrite `J` back to `∫ s in δ..x`!
          have hJ_int : J (μ, α, x) = (x ^ 2 - α) ^ (-lam / 2) *
              ∫ s in δ..x, (s ^ 2 - α) ^ (lam / 2 - 1) * (R' μ α s - wtObsR lam (R' μ α) α) := by
            dsimp only [J]; congr 1
            have hne : x - δ ≠ 0 := by linarith only [hδ_lt_x]
            have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
              (f := fun t => ((δ + t) ^ 2 - α) ^ (lam / 2 - 1) * (R' μ α (δ + t) - wtObsR lam (R' μ α) α)) hne
            simp only [mul_zero, mul_one, smul_eq_mul] at h1
            have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := x - δ)
              (f := fun s => (s ^ 2 - α) ^ (lam / 2 - 1) * (R' μ α s - wtObsR lam (R' μ α) α)) δ
            simp only [add_zero, add_sub_cancel] at h2
            rw [h2] at h1
            rw [h1, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          -- Express `wtSolR(μ,α,x) - J(μ,α,x) = (x^2 - α)^(-lam/2) * ((δ^2 - α)^(lam/2) * wtSolR(μ,α,δ))`!
          have hrem_eq : wtSolR lam (R' μ α) α x - J (μ, α, x) =
              (x ^ 2 - α) ^ (-lam / 2) * ((δ ^ 2 - α) ^ (lam / 2) * wtSolR lam (R' μ α) α δ) := by
            rw [hJ_int]
            have hpow_c : ContinuousOn (fun s : ℝ => (s ^ 2 - α) ^ (lam / 2 - 1)) (Icc δ x) :=
              fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 - α) s).rpow_const
                (Or.inl (by nlinarith only [hs.1, hδ_pos, hα_hi]))).continuousWithinAt
            have hint_δx : IntervalIntegrable (fun s => (s ^ 2 - α) ^ (lam / 2 - 1) * (R' μ α s - wtObsR lam (R' μ α) α)) volume δ x :=
              (hpow_c.mul ((hRc.mono (Icc_subset_Icc (by linarith only [hδ_pos, hR0]) hx2)).sub continuousOn_const)).intervalIntegrable_of_Icc hδ_lt_x.le
            have hsplit : (x ^ 2 - α) ^ (lam / 2) * wtSolR lam (R' μ α) α x =
                (δ ^ 2 - α) ^ (lam / 2) * wtSolR lam (R' μ α) α δ +
                ∫ s in δ..x, (s ^ 2 - α) ^ (lam / 2 - 1) * (R' μ α s - wtObsR lam (R' μ α) α) := by
              unfold wtSolR wtObsR; split_ifs with hαpos hαneg
              · set a := Real.sqrt α
                have ha : 0 < a := Real.sqrt_pos.mpr hαpos
                have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
                have ha_lt_δ : a < δ := by nlinarith only [ha2, hα_hi, ha, hδ_pos]
                have hx_ge : 0 ≤ x := hx_pos.le
                have hδ_ge : 0 ≤ δ := hδ_pos.le
                simp only [wtGreenPos, hx_ge, hδ_ge, ↓reduceIte]
                have hFc1 : ContinuousOn (fun s => R' μ α s - wtMean lam (R' μ α) α) (Icc a x) :=
                  (hRc.mono (Icc_subset_Icc (by linarith only [ha, hR0]) hx2)).sub continuousOn_const
                have hFc2 : ContinuousOn (fun s => R' μ α s - wtMean lam (R' μ α) α) (Icc a δ) :=
                  (hRc.mono (Icc_subset_Icc (by linarith only [ha, hR0]) hδ_le_R0)).sub continuousOn_const
                have h1 := wtGreenR_mul_rpow_of_gt hlam ha (by linarith only [ha_lt_δ, hδ_lt_x]) hFc1
                have h2 := wtGreenR_mul_rpow_of_gt hlam ha ha_lt_δ hFc2
                have hint_aδ := intervalIntegrable_sub_sq_mul hlam ha ha_lt_δ hFc2
                rw [ha2] at h1 h2 hint_aδ
                have hint_δx' : IntervalIntegrable (fun s => (s ^ 2 - α) ^ (lam / 2 - 1) * (R' μ α s - wtMean lam (R' μ α) α)) volume δ x := by
                  simpa only [wtObsR, hαpos, ↓reduceIte] using hint_δx
                rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals hint_aδ hint_δx']
              · simp only [wtGreenNeg, sub_zero]
                have hrew : ∀ s : ℝ, s ^ 2 + -α = s ^ 2 - α := fun s => by ring
                simp_rw [hrew]
                have hinv_x : (x ^ 2 - α) ^ (lam / 2) * (x ^ 2 - α) ^ (-lam / 2) = 1 := by
                  rw [← Real.rpow_add hden_pos, show lam / 2 + -lam / 2 = 0 by ring, Real.rpow_zero]
                have hδpos' : 0 < δ ^ 2 - α := by linarith only [sq_pos_of_pos hδ_pos, hαneg]
                have hinv_δ : (δ ^ 2 - α) ^ (lam / 2) * (δ ^ 2 - α) ^ (-lam / 2) = 1 := by
                  rw [← Real.rpow_add hδpos', show lam / 2 + -lam / 2 = 0 by ring, Real.rpow_zero]
                rw [← mul_assoc, hinv_x, one_mul, ← mul_assoc, hinv_δ, one_mul]
                have hpow0 : ContinuousOn (fun s : ℝ => (s ^ 2 - α) ^ (lam / 2 - 1)) (Icc 0 δ) :=
                  fun s _ => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 - α) s).rpow_const
                    (Or.inl (by linarith only [sq_nonneg s, hαneg]))).continuousWithinAt
                have hint_0δ : IntervalIntegrable (fun s => (s ^ 2 - α) ^ (lam / 2 - 1) * R' μ α s) volume 0 δ :=
                  (hpow0.mul (hRc.mono (Icc_subset_Icc (by linarith only [hR0]) hδ_le_R0))).intervalIntegrable_of_Icc hδ_pos.le
                have hint_δx' : IntervalIntegrable (fun s => (s ^ 2 - α) ^ (lam / 2 - 1) * R' μ α s) volume δ x := by
                  have hobs0 : wtObsR lam (R' μ α) α = 0 := by simp [wtObsR, not_lt.mpr hαneg.le]
                  simpa only [hobs0, sub_zero] using hint_δx
                exact (intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δx').symm
              · have hα0' : α = 0 := le_antisymm (not_lt.mp hαpos) (not_lt.mp hαneg)
                subst hα0'
                simp only [wtGreenZero, hx_pos.ne', hδ_pos.ne', ↓reduceIte, sub_zero]
                have hx_p : (x ^ 2) ^ (lam / 2) = x ^ lam := by
                  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num; ring
                have hδ_p : (δ ^ 2) ^ (lam / 2) = δ ^ lam := by
                  rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ_pos.le]; congr 1; norm_num; ring
                rw [hx_p, hδ_p, abs_of_pos hx_pos, abs_of_pos hδ_pos, ← mul_assoc, ← Real.rpow_add hx_pos,
                  add_neg_cancel, Real.rpow_zero, one_mul, ← mul_assoc, ← Real.rpow_add hδ_pos,
                  add_neg_cancel, Real.rpow_zero, one_mul]
                have hpow_eq : EqOn (fun s => (s ^ 2) ^ (lam / 2 - 1) * R' μ 0 s)
                    (fun s => |s| ^ (lam - 2) * R' μ 0 s) (uIcc δ x) := by
                  intro s hs; rw [uIcc_of_le hδ_lt_x.le] at hs
                  have hs_pos : 0 < s := by linarith only [hδ_pos, hs.1]
                  have hsp : (s ^ 2) ^ (lam / 2 - 1) = s ^ (lam - 2) := by
                    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; congr 1; norm_num; ring
                  dsimp only; rw [hsp, abs_of_pos hs_pos]
                rw [intervalIntegral.integral_congr hpow_eq]
                -- `∫_0^x = ∫_0^δ + ∫_δ^x` since `|s|^(lam-2) * R'(s)` is continuous on `[0, x]`!
                have hg_c : ContinuousOn (fun s => |s| ^ (lam - 2) * R' μ 0 s) (Icc 0 x) := by
                  intro s hs
                  rcases eq_or_ne s 0 with rfl | hs0
                  · have hR0' : R' μ 0 0 = 0 := abs_nonpos_iff.mp (by simpa [zero_pow (by omega : q ≠ 0)] using hR'bd μ hμ 0 hα 0 ⟨by linarith only [hR0], hR0.le⟩)
                    rw [ContinuousWithinAt, hR0', mul_zero]
                    have h0 : Tendsto (fun t : ℝ => M * |t| ^ (lam + (q : ℝ) - 2)) (𝓝[Icc 0 x] 0) (𝓝 0) := by
                      have hexp : 0 < lam + (q : ℝ) - 2 := by have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith only [hlam, hq3]
                      have hc : ContinuousAt (fun t : ℝ => M * |t| ^ (lam + (q : ℝ) - 2)) 0 :=
                        continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr hexp.le))
                      simpa only [abs_zero, Real.zero_rpow hexp.ne', mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
                    refine squeeze_zero_norm' ?_ h0
                    filter_upwards [self_mem_nhdsWithin] with t ht
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
                    rcases eq_or_ne t 0 with rfl | ht0
                    · rw [hR0', abs_zero, mul_zero]; positivity
                    · have h1 := hR'bd μ hμ 0 hα t ⟨by linarith only [ht.1, hR0], ht.2.trans hx2⟩
                      have hta : 0 < |t| := abs_pos.mpr ht0
                      have hcomb : |t| ^ (lam - 2) * |t| ^ q = |t| ^ (lam + (q : ℝ) - 2) := by
                        rw [← Real.rpow_natCast |t| q, ← Real.rpow_add hta]; congr 1; ring
                      calc |t| ^ (lam - 2) * |R' μ 0 t| ≤ |t| ^ (lam - 2) * (M * |t| ^ q) :=
                            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hta.le _)
                        _ = M * |t| ^ (lam + (q : ℝ) - 2) := by rw [← hcomb]; ring
                  · exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_pos.mpr hs0).ne')).continuousWithinAt.mul
                      (hRc.mono (Icc_subset_Icc (by linarith only [hR0]) hx2) s hs)
                have hi1 : IntervalIntegrable (fun s => |s| ^ (lam - 2) * R' μ 0 s) volume 0 δ :=
                  (hg_c.mono (Icc_subset_Icc le_rfl hδ_lt_x.le)).intervalIntegrable_of_Icc hδ_pos.le
                have hi2 : IntervalIntegrable (fun s => |s| ^ (lam - 2) * R' μ 0 s) volume δ x :=
                  (hg_c.mono (Icc_subset_Icc hδ_pos.le le_rfl)).intervalIntegrable_of_Icc hδ_lt_x.le
                exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
            have hinv_x : (x ^ 2 - α) ^ (-lam / 2) * (x ^ 2 - α) ^ (lam / 2) = 1 := by
              rw [← Real.rpow_add hden_pos, show -lam / 2 + lam / 2 = 0 by ring, Real.rpow_zero]
            have hmul := congrArg (fun z => (x ^ 2 - α) ^ (-lam / 2) * z) hsplit
            rw [← mul_assoc, hinv_x, one_mul, mul_add] at hmul
            linarith only [hmul]
          rw [hrem_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hden_pos _), abs_mul]
          have hδ2α_le : δ ^ 2 - α ≤ 2 * δ ^ 2 := by nlinarith only [hα_lo, hδ_pos]
          have hδ2α_pos : 0 < δ ^ 2 - α := by nlinarith only [hα_hi, hδ_pos]
          have hδ_pow : (δ ^ 2 - α) ^ (lam / 2) ≤ (2 : ℝ) ^ (lam / 2) * δ ^ lam := by
            have h1 := Real.rpow_le_rpow hδ2α_pos.le hδ2α_le (show (0 : ℝ) ≤ lam / 2 by linarith only [hlam])
            have h2 : (2 * δ ^ 2) ^ (lam / 2) = (2 : ℝ) ^ (lam / 2) * δ ^ lam := by
              rw [Real.mul_rpow (by norm_num) (sq_nonneg δ), ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ_pos.le]
              congr 2; norm_num; ring
            rwa [h2] at h1
          have hsol_δ := wtSolR_abs_le hlam hR0 hM h4α0 hq hRc (hR'bd μ hμ α hα) hα ⟨by linarith only [hδ_pos, hR0], hδ_le_R0⟩
          have hmax_δ : max |δ| (Real.sqrt |α|) = δ := by
            rw [abs_of_pos hδ_pos]
            refine max_eq_left ?_
            have hsq : |α| ≤ (δ / 2) ^ 2 := abs_le.mpr ⟨hα_lo, hα_hi⟩
            have h1 : Real.sqrt |α| ≤ δ / 2 := by
              calc Real.sqrt |α| ≤ Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
                _ = δ / 2 := Real.sqrt_sq (by linarith only [hδ_pos])
            linarith only [h1, hδ_pos]
          rw [hmax_δ] at hsol_δ
          have hcomb : δ ^ lam * δ ^ (q - 1) = δ ^ (lam + (q : ℝ) - 1) := by
            rw [← Real.rpow_natCast δ (q - 1), ← Real.rpow_add hδ_pos, Nat.cast_sub (by omega : 1 ≤ q)]
            congr 1; simp; ring
          have hnum_le : (δ ^ 2 - α) ^ (lam / 2) * |wtSolR lam (R' μ α) α δ| ≤ C * δ ^ (lam + (q : ℝ) - 1) := by
            have hC_ge : (2 : ℝ) ^ (lam / 2) * wtC0 lam q * M ≤ C := by
              change (2 : ℝ) ^ (lam / 2) * wtC0 lam q * M ≤ (2 : ℝ) ^ (lam / 2) * wtC0 lam q * M + 1; linarith
            calc (δ ^ 2 - α) ^ (lam / 2) * |wtSolR lam (R' μ α) α δ|
                ≤ ((2 : ℝ) ^ (lam / 2) * δ ^ lam) * (wtC0 lam q * M * δ ^ (q - 1)) :=
                  mul_le_mul hδ_pow hsol_δ (abs_nonneg _) (by positivity)
              _ = ((2 : ℝ) ^ (lam / 2) * wtC0 lam q * M) * (δ ^ lam * δ ^ (q - 1)) := by ring
              _ ≤ C * δ ^ (lam + (q : ℝ) - 1) := by
                  rw [hcomb]; exact mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hδ_pos.le _)
          rw [abs_of_pos (Real.rpow_pos_of_pos hδ2α_pos _)]
          calc (x ^ 2 - α) ^ (-lam / 2) * ((δ ^ 2 - α) ^ (lam / 2) * |wtSolR lam (R' μ α) α δ|)
              ≤ ((y0 / 2) ^ lam)⁻¹ * (C * δ ^ (lam + (q : ℝ) - 1)) :=
                mul_le_mul hinv_le hnum_le (by positivity) (by positivity)
            _ < ((y0 / 2) ^ lam)⁻¹ * ((ε / 4) * (y0 / 2) ^ lam) :=
                mul_lt_mul_of_pos_left hδ_small (inv_pos.mpr (Real.rpow_pos_of_pos (half_pos hy0_pos) lam))
            _ = ε / 4 := by field_simp [(Real.rpow_pos_of_pos (half_pos hy0_pos) lam).ne']
        -- Combine continuity of `J` on `Sδ` with `|wtSolR - J| < ε / 4`!
        have hp0 : (μ0, (0 : ℝ), y0) ∈ Sδ :=
          ⟨hμ0, ⟨hα0', by nlinarith only [sq_nonneg (δ / 2)], sq_nonneg (δ / 2)⟩, by linarith only [hy0_pos], hy0.2⟩
        have hSδ_mem : Sδ ∈ 𝓝[Dom] (μ0, (0 : ℝ), y0) := by
          rw [mem_nhdsWithin]
          refine ⟨univ ×ˢ Ioo (-((δ / 2) ^ 2)) ((δ / 2) ^ 2) ×ˢ Ioi (3 * y0 / 4),
            isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioi),
            ⟨trivial, ⟨show -((δ / 2) ^ 2) < 0 by nlinarith only [sq_pos_of_pos (half_pos hδ_pos)],
              show (0 : ℝ) < (δ / 2) ^ 2 by positivity⟩, Set.mem_Ioi.mpr (by linarith only [hy0_pos])⟩, ?_⟩
          rintro ⟨μ, α, x⟩ ⟨⟨_, ⟨h1, h2⟩, h3⟩, ⟨hμ, hα, hx⟩⟩
          exact ⟨hμ, ⟨hα, h1.le, h2.le⟩, h3.le, hx.2⟩
        have hJ_ev : ∀ᶠ p in 𝓝[Dom] (μ0, (0 : ℝ), y0), dist (J p) (J (μ0, 0, y0)) < ε / 2 :=
          Metric.tendsto_nhds.mp ((hJ_cont (μ0, 0, y0) hp0).mono_of_mem_nhdsWithin hSδ_mem) (ε / 2) (half_pos hε)
        filter_upwards [hSδ_mem, hJ_ev] with p hpS hpJ
        rw [Real.dist_eq] at hpJ ⊢
        have h1 := hdiff_J p hpS
        have h2 := hdiff_J (μ0, 0, y0) hp0
        have htri : |wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2 - wtSolR lam (R' μ0 0) 0 y0| ≤
            |wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2 - J p| + |J p - J (μ0, 0, y0)| +
            |wtSolR lam (R' μ0 0) 0 y0 - J (μ0, 0, y0)| := by
          have ha := abs_sub (wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2 - J p) (wtSolR lam (R' μ0 0) 0 y0 - J p)
          have hb := abs_sub (J p - J (μ0, 0, y0)) (wtSolR lam (R' μ0 0) 0 y0 - J (μ0, 0, y0))
          have hrew1 : (wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2 - J p) - (wtSolR lam (R' μ0 0) 0 y0 - J p) =
              wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2 - wtSolR lam (R' μ0 0) 0 y0 := by ring
          have hrew2 : (J p - J (μ0, 0, y0)) - (wtSolR lam (R' μ0 0) 0 y0 - J (μ0, 0, y0)) =
              J p - wtSolR lam (R' μ0 0) 0 y0 := by ring
          rw [hrew1] at ha; rw [hrew2, abs_sub_comm (J p)] at hb
          linarith only [ha, hb]
        linarith only [htri, h1, h2, hpJ]
      rcases lt_or_gt_of_ne hx0_ne with hx0_neg | hx0_pos
      · -- Reflect `x ↦ -x`:
        set Rn : P → ℝ → ℝ → ℝ := fun μ α s => R μ α (-s)
        have hRn_c : ContinuousOn (fun p : P × ℝ × ℝ => Rn p.1 p.2.1 p.2.2) Dom :=
          hR_cont.comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1, -p.2.2)).continuousOn
            (fun p hp => ⟨hp.1, hp.2.1, by linarith only [hp.2.2.2], by linarith only [hp.2.2.1]⟩)
        have hRn_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |Rn μ α s| ≤ M * |s| ^ q :=
          fun μ hμ α hα s hs => by simpa only [abs_neg] using hRbd μ hμ α hα (-s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
        have hpos_c : ContinuousWithinAt (fun p : P × ℝ × ℝ => wtSolR lam (Rn p.1 p.2.1) p.2.1 p.2.2) Dom (μ0, 0, -x0) :=
          hpos_x0 (y0 := -x0) hRn_c hRn_bd ⟨by linarith only [hx0.2], by linarith only [hx0.1]⟩ (neg_pos.mpr hx0_neg)
        have hcomp : ContinuousWithinAt (fun p : P × ℝ × ℝ => -wtSolR lam (Rn p.1 p.2.1) p.2.1 (-p.2.2)) Dom (μ0, 0, x0) :=
          (ContinuousWithinAt.comp (t := Dom) (s := Dom)
            (g := fun p : P × ℝ × ℝ => wtSolR lam (Rn p.1 p.2.1) p.2.1 p.2.2)
            (f := fun p : P × ℝ × ℝ => (p.1, p.2.1, -p.2.2)) hpos_c
            (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1, -p.2.2)).continuousWithinAt
            (fun p hp => ⟨hp.1, hp.2.1, by linarith only [hp.2.2.2], by linarith only [hp.2.2.1]⟩)).neg
        refine hcomp.congr (fun p hp => ?_) ?_
        · have hRc := hR_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun s hs => ⟨hp.1, hp.2.1, hs⟩)
          have h1 := hrefl (R p.1 p.2.1) p.2.1 p.2.2 hRc hp.2.1 hp.2.2
          dsimp only [Rn]; linarith only [h1]
        · have hRc := hR_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun s hs => ⟨hμ0, hα0', hs⟩)
          have h1 := hrefl (R μ0 0) 0 x0 hRc hα0' hx0
          dsimp only [Rn]; linarith only [h1]
      · exact hpos_x0 hR_cont hRbd hx0 hx0_pos
  · -- Case 3: `α0' > 0` — use `wtGreenR` on `x0 ≥ 0` and reflection on `x0 < 0`!
    set a0 := Real.sqrt α0'
    have ha0 : 0 < a0 := Real.sqrt_pos.mpr hpos
    have hpos_ge : ∀ {R' : P → ℝ → ℝ → ℝ},
        ContinuousOn (fun p : P × ℝ × ℝ => R' p.1 p.2.1 p.2.2) Dom →
        (∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |R' μ α s| ≤ M * |s| ^ q) →
        ∀ {y0 : ℝ}, y0 ∈ Icc (-R0) R0 → 0 ≤ y0 →
          ContinuousWithinAt (fun p : P × ℝ × ℝ => wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2) Dom (μ0, α0', y0) := by
      intro R' hR'c hR'bd y0 hy0 hy0_nn
      have hobs'c := wtObsR_continuousOn hlam hR0 hM h4α0 hq hR'c hR'bd
      set S : Set (P × ℝ × ℝ) := K ×ˢ Icc (α0' / 2) α0 ×ˢ Icc (-(a0 / 4)) R0
      have hS_mem : S ∈ 𝓝[Dom] (μ0, α0', y0) := by
        rw [mem_nhdsWithin]
        exact ⟨univ ×ˢ Ioi (α0' / 2) ×ˢ Ioi (-(a0 / 4)), isOpen_univ.prod (isOpen_Ioi.prod isOpen_Ioi),
          ⟨trivial, Set.mem_Ioi.mpr (by linarith only [hpos]), Set.mem_Ioi.mpr (by linarith only [hy0_nn, ha0])⟩,
          fun p hp => ⟨hp.2.1, ⟨(Set.mem_Ioi.mp hp.1.2.1).le, hp.2.2.1.2⟩, (Set.mem_Ioi.mp hp.1.2.2).le, hp.2.2.2.2⟩⟩
      have hK_c : ContinuousOn (fun p : (P × ℝ × ℝ) × ℝ =>
          p.2 ^ (lam - 1) * (2 * Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 - Real.sqrt p.1.2.1)) ^ (lam / 2 - 1) *
            (R' p.1.1 p.1.2.1 (Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 - Real.sqrt p.1.2.1)) -
              wtObsR lam (R' p.1.1 p.1.2.1) p.1.2.1)) (S ×ˢ Icc 0 1) := by
        have h1 : ContinuousOn (fun p : (P × ℝ × ℝ) × ℝ => p.2 ^ (lam - 1)) (S ×ˢ Icc 0 1) :=
          fun p _ => (continuousAt_snd.rpow_const (Or.inr (by linarith only [hlam]))).continuousWithinAt
        have h2 : ContinuousOn (fun p : (P × ℝ × ℝ) × ℝ =>
            (2 * Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 - Real.sqrt p.1.2.1)) ^ (lam / 2 - 1)) (S ×ˢ Icc 0 1) := by
          intro p hp
          have ha_ge : a0 / 2 < Real.sqrt p.1.2.1 := by
            have h1' : (a0 / 2) ^ 2 < p.1.2.1 := by
              have hsq : a0 ^ 2 = α0' := Real.sq_sqrt hpos.le
              nlinarith only [hsq, hp.1.2.1.1, hpos]
            rw [← Real.sqrt_sq (by linarith only [ha0] : 0 ≤ a0 / 2)]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) h1'
          have hu2 : 0 ≤ p.2 ^ 2 ∧ p.2 ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith only [hp.2.1, hp.2.2]⟩
          have hpos' : 0 < 2 * Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 - Real.sqrt p.1.2.1) := by
            have hrew : 2 * Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 - Real.sqrt p.1.2.1) =
                2 * (1 - p.2 ^ 2) * Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 + Real.sqrt p.1.2.1) := by ring
            have hsum : 0 < p.1.2.2 + Real.sqrt p.1.2.1 := by linarith only [hp.1.2.2.1, ha_ge, ha0]
            rcases eq_or_lt_of_le hu2.1 with h0 | hupos
            · rw [hrew, ← h0]; nlinarith only [ha_ge, ha0]
            · nlinarith only [hrew, hu2.2, hupos, hsum, ha_ge, ha0]
          exact ((by fun_prop : ContinuousAt (fun q : (P × ℝ × ℝ) × ℝ =>
            2 * Real.sqrt q.1.2.1 + q.2 ^ 2 * (q.1.2.2 - Real.sqrt q.1.2.1)) p).rpow_const (Or.inl hpos'.ne')).continuousWithinAt
        have hmap1 : MapsTo (fun p : (P × ℝ × ℝ) × ℝ =>
            (p.1.1, p.1.2.1, Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 - Real.sqrt p.1.2.1))) (S ×ˢ Icc 0 1) Dom := by
          rintro ⟨⟨μ, α, x⟩, u⟩ ⟨⟨hμ, ⟨hα1, hα2⟩, ⟨hx1, hx2⟩⟩, ⟨hu1, hu2⟩⟩
          have hαpos' : 0 < α := by linarith only [hpos, hα1]
          have haR : Real.sqrt α ≤ R0 := by
            have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hαpos'.le
            nlinarith only [hsq, hα2, h4α0, Real.sqrt_nonneg α, hR0]
          have hu2b : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu1, hu2]⟩
          have ha0R : a0 ≤ R0 := by nlinarith only [Real.sq_sqrt hpos.le, hα0'.2, h4α0, ha0, hR0]
          refine ⟨hμ, ⟨by linarith only [hα1, hα2, hpos], hα2⟩, ?_, ?_⟩
          · nlinarith only [hu2b.1, hu2b.2, hx1, ha0R, ha0, Real.sqrt_nonneg α]
          · nlinarith only [hu2b.1, hu2b.2, hx2, haR]
        have hmap2 : MapsTo (fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1)) (S ×ˢ Icc 0 1) (K ×ˢ Icc (-α0) α0) :=
          fun p hp => ⟨hp.1.1, by linarith only [hp.1.2.1.1, hp.1.2.1.2, hpos], hp.1.2.1.2⟩
        exact (h1.mul h2).mul
          ((hR'c.comp (by fun_prop : Continuous fun p : (P × ℝ × ℝ) × ℝ =>
            (p.1.1, p.1.2.1, Real.sqrt p.1.2.1 + p.2 ^ 2 * (p.1.2.2 - Real.sqrt p.1.2.1))).continuousOn hmap1).sub
            (hobs'c.comp (by fun_prop : Continuous fun p : (P × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1)).continuousOn hmap2))
      have hpre : ContinuousOn (fun p : P × ℝ × ℝ => 2 * (p.2.2 + Real.sqrt p.2.1) ^ (-lam / 2)) S :=
        continuousOn_const.mul fun p hp => by
          have ha_ge : a0 / 2 < Real.sqrt p.2.1 := by
            have h1' : (a0 / 2) ^ 2 < p.2.1 := by nlinarith only [Real.sq_sqrt hpos.le, hp.2.1.1, hpos]
            rw [← Real.sqrt_sq (by linarith only [ha0] : 0 ≤ a0 / 2)]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) h1'
          exact ((by fun_prop : ContinuousAt (fun q : P × ℝ × ℝ => q.2.2 + Real.sqrt q.2.1) p).rpow_const
            (Or.inl (by linarith only [hp.2.2.1, ha_ge, ha0]))).continuousWithinAt
      have hint_c := (hpre.mul (continuousOn_integral_param zero_le_one hK_c)) (μ0, α0', y0)
        ⟨hμ0, ⟨by linarith only [hpos], hα0'.2⟩, by linarith only [hy0_nn, ha0], hy0.2⟩
      have heq_S : ∀ p ∈ S, wtSolR lam (R' p.1 p.2.1) p.2.1 p.2.2 =
          2 * (p.2.2 + Real.sqrt p.2.1) ^ (-lam / 2) *
            ∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * Real.sqrt p.2.1 + u ^ 2 * (p.2.2 - Real.sqrt p.2.1)) ^ (lam / 2 - 1) *
              (R' p.1 p.2.1 (Real.sqrt p.2.1 + u ^ 2 * (p.2.2 - Real.sqrt p.2.1)) - wtObsR lam (R' p.1 p.2.1) p.2.1) := by
        rintro ⟨μ, α, x⟩ ⟨hμ, ⟨hα1, hα2⟩, ⟨hx1, hx2⟩⟩
        have hαpos' : 0 < α := by linarith only [hpos, hα1]
        simp only [wtSolR, wtObsR, hαpos', ↓reduceIte]
        set a := Real.sqrt α
        have ha : 0 < a := Real.sqrt_pos.mpr hαpos'
        have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos'.le
        have ha_gt : a0 / 2 < a := by
          have h1' : (a0 / 2) ^ 2 < α := by nlinarith only [Real.sq_sqrt hpos.le, hα1, hpos]
          rw [← Real.sqrt_sq (by linarith only [ha0] : 0 ≤ a0 / 2)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) h1'
        have haR : 2 * a ≤ R0 := by nlinarith only [ha2, hα2, h4α0, ha, hR0]
        unfold wtGreenPos
        split_ifs with hx0'
        · rfl
        · have hRc : ContinuousOn (R' μ α) (Icc (-a) a) :=
            hR'c.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
              (fun s hs => ⟨hμ, ⟨by linarith only [hα1, hα2, hpos], hα2⟩,
                by dsimp only [id]; linarith only [hs.1, ha, haR], by dsimp only [id]; linarith only [hs.2, ha, haR]⟩)
          have hFmean : wtMean lam (fun s => R' μ α s - wtMean lam (R' μ α) α) (a ^ 2) = 0 := by
            rw [ha2, wtMean_sub hlam hRc continuousOn_const, wtMean_const hlam, sub_self]
          exact (wtGreenR_eq_wtGreenL hlam ha (by linarith only [hx1, ha_gt, ha0]) (by linarith only [hx0', ha])
            (hRc.sub continuousOn_const) hFmean).symm
      exact (hint_c.mono_of_mem_nhdsWithin hS_mem).congr_of_eventuallyEq
        (by filter_upwards [hS_mem] with p hp using heq_S p hp)
        (heq_S (μ0, α0', y0) ⟨hμ0, ⟨by linarith only [hpos], hα0'.2⟩, by linarith only [hy0_nn, ha0], hy0.2⟩)
    rcases le_total 0 x0 with hx0_nn | hx0_np
    · exact hpos_ge hR_cont hRbd hx0 hx0_nn
    · set Rn : P → ℝ → ℝ → ℝ := fun μ α s => R μ α (-s)
      have hRn_c : ContinuousOn (fun p : P × ℝ × ℝ => Rn p.1 p.2.1 p.2.2) Dom :=
        hR_cont.comp (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1, -p.2.2)).continuousOn
          (fun p hp => ⟨hp.1, hp.2.1, by linarith only [hp.2.2.2], by linarith only [hp.2.2.1]⟩)
      have hRn_bd : ∀ μ ∈ K, ∀ α ∈ Icc (-α0) α0, ∀ s ∈ Icc (-R0) R0, |Rn μ α s| ≤ M * |s| ^ q :=
        fun μ hμ α hα s hs => by simpa only [abs_neg] using hRbd μ hμ α hα (-s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
      have hpos_c : ContinuousWithinAt (fun p : P × ℝ × ℝ => wtSolR lam (Rn p.1 p.2.1) p.2.1 p.2.2) Dom (μ0, α0', -x0) :=
        hpos_ge (y0 := -x0) hRn_c hRn_bd ⟨by linarith only [hx0.2], by linarith only [hx0.1]⟩ (by linarith only [hx0_np])
      have hcomp : ContinuousWithinAt (fun p : P × ℝ × ℝ => -wtSolR lam (Rn p.1 p.2.1) p.2.1 (-p.2.2)) Dom (μ0, α0', x0) :=
        (ContinuousWithinAt.comp (t := Dom) (s := Dom)
          (g := fun p : P × ℝ × ℝ => wtSolR lam (Rn p.1 p.2.1) p.2.1 p.2.2)
          (f := fun p : P × ℝ × ℝ => (p.1, p.2.1, -p.2.2)) hpos_c
          (by fun_prop : Continuous fun p : P × ℝ × ℝ => (p.1, p.2.1, -p.2.2)).continuousWithinAt
          (fun p hp => ⟨hp.1, hp.2.1, by linarith only [hp.2.2.2], by linarith only [hp.2.2.1]⟩)).neg
      refine hcomp.congr (fun p hp => ?_) ?_
      · have hRc := hR_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun s hs => ⟨hp.1, hp.2.1, hs⟩)
        have h1 := hrefl (R p.1 p.2.1) p.2.1 p.2.2 hRc hp.2.1 hp.2.2
        dsimp only [Rn]; linarith only [h1]
      · have hRc := hR_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun s hs => ⟨hμ0, hα0', hs⟩)
        have h1 := hrefl (R μ0 α0') α0' x0 hRc hα0' hx0
        dsimp only [Rn]; linarith only [h1]

end FormalResearch.JacobiEigenvectors.Charts
