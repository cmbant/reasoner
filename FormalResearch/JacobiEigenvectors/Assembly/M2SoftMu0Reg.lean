module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2JointCF
public import FormalResearch.JacobiEigenvectors.Assembly.M2SoftPow5
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordAnalytic
public import FormalResearch.JacobiEigenvectors.TheoremA.Geometry

/-!
# Paper J, Milestone M2: Joint `C^3` regularity and uniform bounds of `mu_0(α, t)` for linearly frozen symbols

For linearly frozen principal symbols `A(μ, t, u) = A_0(μ, u) + t A_1(μ, u)` and
`B(μ, t, u) = B_0(μ, u) + t B_1(μ, u)` with `JetReg K L 18` and `(H1)`–`(H3)` on compact `K` at
`t = 0`, this module proves via `M2JointCF` and `M2SoftPow5`:
1. `uc_f(μ, t)` and `Xsp_f(μ, t)` are `JointCF K (Ioo (-t1) t1) 17`.
2. The Morse coordinate `τ_f(μ, (x, t))` and its inverse `x_sm(μ, (τ, t))` are `JointCF 15`, and
   `x_sm` agrees with any Morse inverse `x_of_t` from `exists_softPCCoordC6_with_mu0` on a uniform
   open neighbourhood of `0`.
3. The explicit `mu_0(μ, (α, t)) := -(α/2) * wtObs 3 R_reg 8 (-Kf_sm) α` is
   `JointCF K (Ioo (-δ_reg) δ_reg ×ˢ Ioo (-t_reg) t_reg) 3` and agrees with the `wtObs 3 R 8` formula
   of `D.mu0` for any `R > 0` whenever `α < (min R R_reg)^2`.
4. By translating `X = Xsp_f μ 0 + ξ`, the composed soft phase `(X, t) ↦ π * mu0_sm μ (Xsp_f μ t - X, t)`
   satisfies the uniform-in-`μ` `C^3` norm bound (`Sigma_bdd`) on `Icc (Xsp_f μ 0 - w) (Xsp_f μ 0 + w) ×ˢ Icc (-t0) t0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory FormalResearch.JacobiEigenvectors.Setting
  FormalResearch.JacobiEigenvectors.Charts

section Helpers

variable {Par : Type*} [TopologicalSpace Par]

/-- Convert `JetReg f K L r` (jointly continuous 1D derivatives on `K × [0, L]`) into
`JointCF K (Ioo 0 L) r f`. -/
lemma jetReg_to_jointCF {f : Par → ℝ → ℝ} {K : Set Par} {L : ℝ} {r : ℕ}
    (hf : JetReg f K L r) : JointCF K (Ioo 0 L) r f := by
  refine ⟨fun μ hμ => (hf.1 μ hμ).mono Ioo_subset_Icc_self, fun i hi => ?_⟩
  have hIcc : ∀ μ : Par, ∀ m : ℕ, ∀ u ∈ Ioo 0 L,
      iteratedDerivWithin m (f μ) (Icc 0 L) u = iteratedDeriv m (f μ) u := by
    intro μ m
    induction m with
    | zero => intro u _; simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
    | succ j ih =>
      intro u hu
      rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
      have hev : iteratedDerivWithin j (f μ) (Icc 0 L) =ᶠ[𝓝 u] iteratedDeriv j (f μ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) ih
      rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self)]
      exact hev.deriv_eq
  have hcont_d : ContinuousOn (fun p : Par × ℝ => iteratedDeriv i (f p.1) p.2) (K ×ˢ Ioo 0 L) :=
    ((hf.2 i hi).mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)).congr fun p hp =>
      (hIcc p.1 i p.2 hp.2).symm
  let base : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ) ℝ :=
    ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ)
  have heq : ∀ p ∈ K ×ˢ Ioo 0 L, iteratedFDeriv ℝ i (f p.1) p.2 = (iteratedDeriv i (f p.1) p.2) • base := by
    intro p _
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [smul_apply, base, ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
    have hsm : v = fun j : Fin i => v j • (1 : ℝ) := by ext j; simp
    conv_lhs => rw [hsm]
    rw [(iteratedFDeriv ℝ i (f p.1) p.2).map_smul_univ]
    simp only [smul_eq_mul, iteratedDeriv_eq_iteratedFDeriv, mul_comm]
  exact (hcont_d.smul continuousOn_const).congr heq

/-- Iterated partial derivative in the second coordinate of a `JointCF` function `Par → (E × ℝ) → ℝ`. -/
lemma JointCF.iteratedDeriv_snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set Par} {U : Set E} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ (j : ℕ) {k : ℕ} {f : Par → (E × ℝ) → ℝ},
      JointCF P (U ×ˢ V) (k + j) f →
      JointCF P (U ×ˢ V) k (fun μ q => iteratedDeriv j (fun y => f μ (q.1, y)) q.2) := by
  intro j
  induction j with
  | zero =>
    intro k f hf
    simpa only [Nat.add_zero, iteratedDeriv_zero] using hf
  | succ j ih =>
    intro k f hf
    have hUV : IsOpen (U ×ˢ V) := hU.prod hV
    have h1 : JointCF P (U ×ˢ V) (k + 1) (fun μ q => iteratedDeriv j (fun y => f μ (q.1, y)) q.2) := by
      have hcast : k + (j + 1) = (k + 1) + j := by omega
      exact ih (hcast ▸ hf)
    let ev : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))
    have h2 : JointCF P (U ×ˢ V) k (fun μ q => fderiv ℝ (fun r => iteratedDeriv j (fun y => f μ (r.1, y)) r.2) q (0, 1)) :=
      (h1.fderivMap hUV).clm_apply hUV ev
    refine h2.congr hUV fun μ hμ q hq => ?_
    rw [iteratedDeriv_succ]
    have hd : DifferentiableAt ℝ (fun r : E × ℝ => iteratedDeriv j (fun y => f μ (r.1, y)) r.2) q :=
      ((h1.1 μ hμ).contDiffAt (hUV.mem_nhds hq)).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun y => iteratedDeriv j (fun z => f μ (q.1, z)) y)
        (fderiv ℝ (fun r : E × ℝ => iteratedDeriv j (fun z => f μ (r.1, z)) r.2) q (0, 1)) q.2 := by
      have hin : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : E), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact hd.hasFDerivAt.comp_hasDerivAt q.2 hin
    exact hcomp.deriv

/-- On a `UniqueDiffOn` subset `S` of an open set `U`, `iteratedFDerivWithin ℝ i f S` agrees with
`iteratedFDeriv ℝ i f` for any `ContDiffOn ℝ k f U` (`i ≤ k`). -/
lemma iteratedFDerivWithin_eq_iteratedFDeriv_of_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U S : Set E} (hU : IsOpen U) (hSU : S ⊆ U) (hS : UniqueDiffOn ℝ S) :
    ∀ (i : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F},
      i ≤ k → ContDiffOn ℝ k f U → ∀ p ∈ S, iteratedFDerivWithin ℝ i f S p = iteratedFDeriv ℝ i f p := by
  intro i
  induction i with
  | zero => intro F _ _ k f _ _ p _; ext; simp
  | succ i ih =>
    intro F _ _ k f hi hf p hp
    have hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ k)
    have hfd_eq : EqOn (fderivWithin ℝ f S) (fderiv ℝ f) S := fun q hq =>
      fderivWithin_eq_fderiv (hS q hq) (((hf.of_le hk1).contDiffAt (hU.mem_nhds (hSU hq))).differentiableAt one_ne_zero)
    have hfd_cd : ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) U := by
      have hcast : (k : WithTop ℕ∞) = ((k - 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast; omega
      exact (hcast ▸ hf).fderiv_of_isOpen hU le_rfl
    rw [iteratedFDerivWithin_succ_eq_comp_right hS hp, iteratedFDeriv_succ_eq_comp_right]
    dsimp only [Function.comp_apply]
    congr 1
    rw [iteratedFDerivWithin_congr hfd_eq hp]
    exact ih (by omega) hfd_cd p hp

/-- Translating the argument of a function preserves `iteratedFDeriv ℝ i`. -/
lemma iteratedFDeriv_comp_sub_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    ∀ (i : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (p : E),
      iteratedFDeriv ℝ i (fun q => g (q - c)) p = iteratedFDeriv ℝ i g (p - c) := by
  intro i
  induction i with
  | zero => intro F _ _ g p; ext; simp
  | succ i ih =>
    intro F _ _ g p
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    dsimp only [Function.comp_apply]
    congr 1
    have hfd : (fun y => fderiv ℝ (fun q => g (q - c)) y) = fun y => fderiv ℝ g (y - c) :=
      funext fun y => fderiv_comp_sub c
    rw [hfd]
    exact ih (fderiv ℝ g) p

/-- Joint continuity of the unique maximizer `uc_f μ t ∈ Ioo 0 L` of `(μ, t, u) ↦ fP μ (t, u)` on `Icc 0 L`. -/
lemma continuousOn_unique_max {K : Set Par} {t1 L : ℝ}
    {fP : Par → (ℝ × ℝ) → ℝ} {uc : Par → ℝ → ℝ}
    (hfP : ContinuousOn (fun r : Par × (ℝ × ℝ) => fP r.1 r.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)))
    (huc_mem : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, uc μ t ∈ Ioo 0 L)
    (huc_max : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, ∀ u ∈ Icc 0 L, fP μ (t, u) ≤ fP μ (t, uc μ t))
    (huc_uniq : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, ∀ u ∈ Icc 0 L, fP μ (t, u) = fP μ (t, uc μ t) → u = uc μ t) :
    ContinuousOn (fun q : Par × ℝ => uc q.1 q.2) (K ×ˢ Ioo (-t1) t1) := by
  rintro ⟨μ₀, t₀⟩ ⟨hμ₀, ht₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set S : Set ℝ := Icc 0 L \ Metric.ball (uc μ₀ t₀) ε
  have hS_comp : IsCompact S := isCompact_Icc.diff Metric.isOpen_ball
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hmem : uc q.1 q.2 ∈ Icc 0 L := Ioo_subset_Icc_self (huc_mem q.1 hq.1 q.2 hq.2)
    by_contra hnot
    have : uc q.1 q.2 ∈ S := ⟨hmem, hnot⟩
    rw [hS_emp] at this; exact this
  · have hcont_u : ContinuousOn (fun u => fP μ₀ (t₀, u)) S :=
      hfP.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun u hu => ⟨hμ₀, ht₀, hu.1⟩
    obtain ⟨u₁, hu₁S, hu₁_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont_u
    have hlt : fP μ₀ (t₀, u₁) < fP μ₀ (t₀, uc μ₀ t₀) := by
      have hle := huc_max μ₀ hμ₀ t₀ ht₀ u₁ hu₁S.1
      refine lt_of_le_of_ne hle fun heq => hu₁S.2 ?_
      have := huc_uniq μ₀ hμ₀ t₀ ht₀ u₁ hu₁S.1 heq
      rw [this]; exact Metric.mem_ball_self hε
    set δ : ℝ := (fP μ₀ (t₀, uc μ₀ t₀) - fP μ₀ (t₀, u₁)) / 3
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have huc0_Icc : uc μ₀ t₀ ∈ Icc 0 L := Ioo_subset_Icc_self (huc_mem μ₀ hμ₀ t₀ ht₀)
    have harg_c : Tendsto (fun q : Par × ℝ => (q.1, (q.2, uc μ₀ t₀)))
        (𝓝[K ×ˢ Ioo (-t1) t1] (μ₀, t₀)) (𝓝[K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)] (μ₀, (t₀, uc μ₀ t₀))) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)).tendsto.mono_left
          nhdsWithin_le_nhds,
        Filter.mem_of_superset self_mem_nhdsWithin fun q hq => ⟨hq.1, hq.2, huc0_Icc⟩⟩
    have hcont_c : Tendsto (fun q : Par × ℝ => fP q.1 (q.2, uc μ₀ t₀))
        (𝓝[K ×ˢ Ioo (-t1) t1] (μ₀, t₀)) (𝓝 (fP μ₀ (t₀, uc μ₀ t₀))) :=
      (hfP (μ₀, (t₀, uc μ₀ t₀)) ⟨hμ₀, ht₀, huc0_Icc⟩).tendsto.comp harg_c
    have hev_c : ∀ᶠ q in 𝓝[K ×ˢ Ioo (-t1) t1] (μ₀, t₀), fP μ₀ (t₀, uc μ₀ t₀) - δ < fP q.1 (q.2, uc μ₀ t₀) := by
      filter_upwards [(Metric.tendsto_nhds.mp hcont_c) δ hδ_pos] with q hq
      rw [Real.dist_eq] at hq; linarith [(abs_lt.mp hq).1]
    have hS_ev : ∀ᶠ q in 𝓝[K ×ˢ Ioo (-t1) t1] (μ₀, t₀), ∀ u ∈ S, fP q.1 (q.2, u) < fP μ₀ (t₀, u₁) + δ := by
      have hopen_u : ∀ u ∈ S, ∃ W ∈ 𝓝[K ×ˢ Ioo (-t1) t1] (μ₀, t₀), ∃ V ∈ 𝓝 u,
          ∀ q ∈ W, ∀ v ∈ V ∩ Icc 0 L, fP q.1 (q.2, v) < fP μ₀ (t₀, u₁) + δ := by
        intro u hu
        have hc := hfP (μ₀, (t₀, u)) ⟨hμ₀, ht₀, hu.1⟩
        have hle_u : fP μ₀ (t₀, u) ≤ fP μ₀ (t₀, u₁) := hu₁_max hu
        have hlt_u : fP μ₀ (t₀, u) < fP μ₀ (t₀, u₁) + δ := by linarith
        have hnh : {r : Par × (ℝ × ℝ) | fP r.1 r.2 < fP μ₀ (t₀, u₁) + δ} ∈
            𝓝[K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)] (μ₀, (t₀, u)) :=
          hc.eventually (Iio_mem_nhds hlt_u)
        have hcont_re : Continuous (fun r : (Par × ℝ) × ℝ => (r.1.1, (r.1.2, r.2))) :=
          (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        have h1 : Tendsto (fun r : (Par × ℝ) × ℝ => (r.1.1, (r.1.2, r.2)))
            (𝓝[(K ×ˢ Ioo (-t1) t1) ×ˢ Icc 0 L] ((μ₀, t₀), u))
            (𝓝[K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)] (μ₀, (t₀, u))) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hcont_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            Filter.mem_of_superset self_mem_nhdsWithin fun r hr => ⟨hr.1.1, hr.1.2, hr.2⟩⟩
        have hnh' : {r : (Par × ℝ) × ℝ | fP r.1.1 (r.1.2, r.2) < fP μ₀ (t₀, u₁) + δ} ∈
            𝓝[(K ×ˢ Ioo (-t1) t1) ×ˢ Icc 0 L] ((μ₀, t₀), u) := h1.eventually hnh
        rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hnh'
        obtain ⟨W, hW, V', hV', hWV⟩ := hnh'
        rw [mem_nhdsWithin] at hV'
        obtain ⟨V, hV_open, huV, hVI⟩ := hV'
        exact ⟨W, hW, V, hV_open.mem_nhds huV, fun q hq v hv =>
          hWV (show ((q, v) : (Par × ℝ) × ℝ) ∈ W ×ˢ V' from ⟨hq, hVI hv⟩)⟩
      choose W hW V hV hWV using hopen_u
      have hcov : S ⊆ ⋃ u : S, interior (V u.1 u.2) := fun u hu =>
        Set.mem_iUnion.mpr ⟨⟨u, hu⟩, mem_interior_iff_mem_nhds.mpr (hV u hu)⟩
      obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover (fun u : S => interior (V u.1 u.2))
        (fun _ => isOpen_interior) hcov
      have hW_int : (⋂ u ∈ F, W u.1 u.2) ∈ 𝓝[K ×ˢ Ioo (-t1) t1] (μ₀, t₀) :=
        (Filter.biInter_finset_mem F).mpr fun u _ => hW u.1 u.2
      filter_upwards [hW_int] with q hq u hu
      obtain ⟨u', hu'F, hu_in⟩ := Set.mem_iUnion₂.mp (hF hu)
      exact hWV u'.1 u'.2 q (Set.mem_iInter₂.mp hq u' hu'F) u ⟨interior_subset hu_in, hu.1⟩
    filter_upwards [self_mem_nhdsWithin, hev_c, hS_ev] with q hq hqc hqS
    by_contra hnot
    have hmemS : uc q.1 q.2 ∈ S := ⟨Ioo_subset_Icc_self (huc_mem q.1 hq.1 q.2 hq.2), hnot⟩
    have h1 := hqS (uc q.1 q.2) hmemS
    have h2 := huc_max q.1 hq.1 q.2 hq.2 (uc μ₀ t₀) huc0_Icc
    dsimp only [δ] at hqc h1
    linarith

/-- Compactness radius lemma: if `S` is compact and `f : Q × ℝ → ℝ` is continuous on `S × [-η, η]`
with `c < f (p, 0)` for all `p ∈ S`, then there is `0 < r ≤ η` such that `c ≤ f (p, y)` for all
`p ∈ S` and `y ∈ [-r, r]`. -/
lemma exists_radius_of_continuousOn_gt {Q : Type*} [TopologicalSpace Q] {S : Set Q}
    (hS : IsCompact S) {η c : ℝ} (hη : 0 < η) {f : Q × ℝ → ℝ}
    (hf : ContinuousOn f (S ×ˢ Icc (-η) η)) (hpos : ∀ p ∈ S, c < f (p, 0)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ η ∧ ∀ p ∈ S, ∀ y ∈ Icc (-r) r, c ≤ f (p, y) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨η, hη, le_rfl, fun _ h => h.elim⟩
  have hloc : ∀ p ∈ S, ∃ O : Set Q, IsOpen O ∧ p ∈ O ∧ ∃ r > 0, r ≤ η ∧
      ∀ q ∈ O ∩ S, ∀ y ∈ Icc (-r) r, c < f (q, y) := by
    intro p hp
    have hc := hf (p, 0) ⟨hp, ⟨by linarith, hη.le⟩⟩
    have hnh : {x : Q × ℝ | c < f x} ∈ 𝓝[S ×ˢ Icc (-η) η] (p, 0) :=
      hc.eventually (Ioi_mem_nhds (hpos p hp))
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hnh
    obtain ⟨W, hW, V', hV', hWV⟩ := hnh
    rw [mem_nhdsWithin] at hW hV'
    obtain ⟨O, hO_open, hpO, hOS⟩ := hW
    obtain ⟨V, hV_open, h0V, hVI⟩ := hV'
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    refine ⟨O, hO_open, hpO, min (r / 2) η, lt_min (by positivity) hη, min_le_right _ _,
      fun q hq y hy => ?_⟩
    apply hWV ⟨hOS hq, hVI ⟨hr_sub ?_, ⟨by linarith [hy.1, min_le_right (r / 2) η],
      by linarith [hy.2, min_le_right (r / 2) η]⟩⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hy.1, min_le_left (r / 2) η], by linarith [hy.2, min_le_left (r / 2) η]⟩
  choose O hO_open hpO r hr_pos hr_le hOr using hloc
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun p : S => O p.1 p.2) (fun p => hO_open p.1 p.2)
    fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpO p hp⟩
  have hFne : F.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hSne
    obtain ⟨p, hpF, _⟩ := Set.mem_iUnion₂.mp (hF hp₀)
    exact ⟨p, hpF⟩
  set r0 : ℝ := F.inf' hFne (fun p => r p.1 p.2)
  have hr0_pos : 0 < r0 := (Finset.lt_inf'_iff hFne).mpr fun p _ => hr_pos p.1 p.2
  have hr0_le : r0 ≤ η := by
    obtain ⟨p, hpF⟩ := hFne
    exact (Finset.inf'_le (f := fun p : S => r p.1 p.2) hpF).trans (hr_le p.1 p.2)
  refine ⟨r0, hr0_pos, hr0_le, fun q hq y hy => ?_⟩
  obtain ⟨p, hpF, hqO⟩ := Set.mem_iUnion₂.mp (hF hq)
  have hle : r0 ≤ r p.1 p.2 := Finset.inf'_le (f := fun p : S => r p.1 p.2) hpF
  exact (hOr p.1 p.2 q ⟨hqO, hq⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).le

end Helpers

section SoftMu0

variable {Par : Type*} [TopologicalSpace Par]

/-- Step 1–3: uniform `t1 > 0` and `JointCF` order 17 of `uc_f` and `Xsp_f`, plus `JointCF` order 18
of `E0_f` and `fP_f`. -/
private lemma exists_uc_Xsp_jointCF {K : Set Par} {L g : ℝ} (hL : 0 < L) (hK : IsCompact K)
    (hKne : K.Nonempty) (A0 A1 B0 B1 : Par → ℝ → ℝ)
    (hA0 : JetReg A0 K L 18) (hA1 : JetReg A1 K L 18)
    (hB0 : JetReg B0 K L 18) (hB1 : JetReg B1 K L 18)
    (hHyp : ∀ μ ∈ K, Hyp L (A0 μ) (B0 μ) g) :
    let E0_f : Par → (ℝ × ℝ) → ℝ := fun μ q => q.2 * (L - q.2) * (A0 μ q.2 + q.1 * A1 μ q.2)
    let fP_f : Par → (ℝ × ℝ) → ℝ := fun μ q => (B0 μ q.2 + q.1 * B1 μ q.2) + 2 * Real.sqrt (E0_f μ q)
    let Xsp_f : Par → ℝ → ℝ := fun μ t =>
      Xsp L (fun u => A0 μ u + t * A1 μ u) (fun u => B0 μ u + t * B1 μ u)
    ∃ (t1 : ℝ) (uc_f : Par → ℝ → ℝ),
      0 < t1 ∧
      (∀ μ ∈ K, ∀ q ∈ Ioo (-t1) t1 ×ˢ Ioo 0 L, 0 < E0_f μ q) ∧
      JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 18 E0_f ∧
      JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 18 fP_f ∧
      ContinuousOn (fun r : Par × (ℝ × ℝ) => fP_f r.1 r.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) ∧
      (∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1,
        0 < uc_f μ t ∧ uc_f μ t < L ∧
        (∀ v ∈ Icc 0 L, fP_f μ (t, v) = Xsp_f μ t ↔ v = uc_f μ t) ∧
        (∀ v ∈ Icc 0 L, fP_f μ (t, v) ≤ fP_f μ (t, uc_f μ t)) ∧
        deriv (fun v => fP_f μ (t, v)) (uc_f μ t) = 0 ∧
        deriv (deriv (fun v => fP_f μ (t, v))) (uc_f μ t) < 0) ∧
      JointCF K (Ioo (-t1) t1) 17 uc_f ∧
      JointCF K (Ioo (-t1) t1) 17 Xsp_f := by
  intro E0_f fP_f Xsp_f
  have h2 : (2 : WithTop ℕ∞) ≤ (18 : WithTop ℕ∞) := by norm_num
  obtain ⟨t1, ht1, hT⟩ := TheoremA.HypMorse.hyp_uniform hL hK A0 A1 B0 B1
    (fun μ hμ => ⟨(hA0.1 μ hμ).of_le h2, (hA1.1 μ hμ).of_le h2, (hB0.1 μ hμ).of_le h2, (hB1.1 μ hμ).of_le h2⟩)
    (fun i hi => ⟨hA0.2 i (by omega), hA1.2 i (by omega), hB0.2 i (by omega), hB1.2 i (by omega)⟩) hHyp
  have hg_pos : 0 < g := (hHyp hKne.some hKne.some_mem).gstar_pos
  let U1 : Set (ℝ × ℝ) := Ioo (-t1) t1 ×ˢ Ioo 0 L
  have hU1 : IsOpen U1 := isOpen_Ioo.prod isOpen_Ioo
  have hE0_pos : ∀ μ ∈ K, ∀ q ∈ U1, 0 < E0_f μ q := by
    intro μ hμ ⟨t, u⟩ ⟨ht, hu⟩
    have hH := hT t (abs_lt.mpr ht) μ hμ
    have hG : 0 < A0 μ u + t * A1 μ u := by
      have := hH.G0_lb u (Ioo_subset_Icc_self hu); linarith
    have h1 : 0 < u := hu.1
    have h2' : 0 < L - u := sub_pos.mpr hu.2
    positivity
  have hA0_U1 : JointCF K U1 18 (fun μ q => A0 μ q.2) :=
    (jetReg_to_jointCF hA0).comp hU1 isOpen_Ioo (JointCF.snd hU1 18) (fun _ _ q hq => hq.2)
  have hA1_U1 : JointCF K U1 18 (fun μ q => A1 μ q.2) :=
    (jetReg_to_jointCF hA1).comp hU1 isOpen_Ioo (JointCF.snd hU1 18) (fun _ _ q hq => hq.2)
  have hB0_U1 : JointCF K U1 18 (fun μ q => B0 μ q.2) :=
    (jetReg_to_jointCF hB0).comp hU1 isOpen_Ioo (JointCF.snd hU1 18) (fun _ _ q hq => hq.2)
  have hB1_U1 : JointCF K U1 18 (fun μ q => B1 μ q.2) :=
    (jetReg_to_jointCF hB1).comp hU1 isOpen_Ioo (JointCF.snd hU1 18) (fun _ _ q hq => hq.2)
  have hE0_J : JointCF K U1 18 E0_f :=
    ((JointCF.snd hU1 18).mul hU1 ((JointCF.const hU1 18 continuousOn_const).sub hU1 (JointCF.snd hU1 18))).mul hU1
      (hA0_U1.add hU1 ((JointCF.fst hU1 18).mul hU1 hA1_U1))
  have hfP_J : JointCF K U1 18 fP_f :=
    (hB0_U1.add hU1 ((JointCF.fst hU1 18).mul hU1 hB1_U1)).add hU1
      ((JointCF.const hU1 18 continuousOn_const).mul hU1 (hE0_J.sqrt hU1 hE0_pos))
  have huc_ex : ∀ μ : Par, ∀ t : ℝ, ∃ u : ℝ,
      μ ∈ K → t ∈ Ioo (-t1) t1 →
        0 < u ∧ u < L ∧
        (∀ v ∈ Icc 0 L, fP_f μ (t, v) = Xsp_f μ t ↔ v = u) ∧
        deriv (deriv (fun v => fP_f μ (t, v))) u < 0 := by
    intro μ t
    by_cases h : μ ∈ K ∧ t ∈ Ioo (-t1) t1
    · obtain ⟨u, hu1, hu2, huniq, hd2⟩ := (hT t (abs_lt.mpr h.2) μ h.1).H3p
      exact ⟨u, fun _ _ => ⟨hu1, hu2, huniq, hd2⟩⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose uc_f huc_spec using huc_ex
  have huc_mem : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, uc_f μ t ∈ Ioo 0 L :=
    fun μ hμ t ht => ⟨(huc_spec μ t hμ ht).1, (huc_spec μ t hμ ht).2.1⟩
  have huc_val : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, fP_f μ (t, uc_f μ t) = Xsp_f μ t :=
    fun μ hμ t ht => ((huc_spec μ t hμ ht).2.2.1 (uc_f μ t) (Ioo_subset_Icc_self (huc_mem μ hμ t ht))).mpr rfl
  have hfP_cont_Icc : ContinuousOn (fun r : Par × (ℝ × ℝ) => fP_f r.1 r.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) := by
    have hmap : Continuous (fun r : Par × (ℝ × ℝ) => (r.1, r.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hcont_at : ContinuousOn (fun r : Par × (ℝ × ℝ) => A0 r.1 r.2.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) :=
      (hA0.2 0 (Nat.zero_le _)).comp hmap.continuousOn fun r hr => ⟨hr.1, hr.2.2⟩
    have hcont_a1 : ContinuousOn (fun r : Par × (ℝ × ℝ) => A1 r.1 r.2.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) :=
      (hA1.2 0 (Nat.zero_le _)).comp hmap.continuousOn fun r hr => ⟨hr.1, hr.2.2⟩
    have hcont_b0 : ContinuousOn (fun r : Par × (ℝ × ℝ) => B0 r.1 r.2.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) :=
      (hB0.2 0 (Nat.zero_le _)).comp hmap.continuousOn fun r hr => ⟨hr.1, hr.2.2⟩
    have hcont_b1 : ContinuousOn (fun r : Par × (ℝ × ℝ) => B1 r.1 r.2.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) :=
      (hB1.2 0 (Nat.zero_le _)).comp hmap.continuousOn fun r hr => ⟨hr.1, hr.2.2⟩
    have hfst : ContinuousOn (fun r : Par × (ℝ × ℝ) => r.2.1) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) :=
      (continuous_fst.comp continuous_snd).continuousOn
    have hsnd : ContinuousOn (fun r : Par × (ℝ × ℝ) => r.2.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hE0c : ContinuousOn (fun r : Par × (ℝ × ℝ) => E0_f r.1 r.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)) :=
      (hsnd.mul (continuousOn_const.sub hsnd)).mul (hcont_at.add (hfst.mul hcont_a1))
    exact (hcont_b0.add (hfst.mul hcont_b1)).add (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hE0c))
  have huc_max : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, ∀ u ∈ Icc 0 L, fP_f μ (t, u) ≤ fP_f μ (t, uc_f μ t) := by
    intro μ hμ t ht u hu
    rw [huc_val μ hμ t ht]
    have hcont_u : ContinuousOn (fun v => fP_f μ (t, v)) (Icc 0 L) :=
      hfP_cont_Icc.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun v hv => ⟨hμ, ht, hv⟩
    exact le_csSup (isCompact_Icc.image_of_continuousOn hcont_u).bddAbove ⟨u, hu, rfl⟩
  have huc_cont : ContinuousOn (fun q : Par × ℝ => uc_f q.1 q.2) (K ×ˢ Ioo (-t1) t1) :=
    continuousOn_unique_max hfP_cont_Icc huc_mem huc_max fun μ hμ t ht u hu heq =>
      ((huc_spec μ t hμ ht).2.2.1 u hu).mp (heq.trans (huc_val μ hμ t ht))
  let G1 : Par → (ℝ × ℝ) → ℝ := fun μ q => iteratedDeriv 1 (fun v => fP_f μ (q.1, v)) q.2
  have hG1_J : JointCF K U1 17 G1 := hfP_J.iteratedDeriv_snd isOpen_Ioo isOpen_Ioo 1 (k := 17)
  have hderiv0 : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, deriv (fun v => fP_f μ (t, v)) (uc_f μ t) = 0 := by
    intro μ hμ t ht
    have hloc : IsLocalMax (fun v => fP_f μ (t, v)) (uc_f μ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds (huc_mem μ hμ t ht)] with v hv
      exact huc_max μ hμ t ht v (Ioo_subset_Icc_self hv)
    exact hloc.deriv_eq_zero
  have hG1_du : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1,
      fderiv ℝ (G1 μ) (t, uc_f μ t) (0, 1) = deriv (deriv (fun v => fP_f μ (t, v))) (uc_f μ t) := by
    intro μ hμ t ht
    have hd : DifferentiableAt ℝ (G1 μ) (t, uc_f μ t) :=
      ((hG1_J.1 μ hμ).contDiffAt (hU1.mem_nhds ⟨ht, huc_mem μ hμ t ht⟩)).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun v => G1 μ (t, v)) (fderiv ℝ (G1 μ) (t, uc_f μ t) (0, 1)) (uc_f μ t) :=
      hd.hasFDerivAt.comp_hasDerivAt (uc_f μ t) ((hasDerivAt_const _ t).prodMk (hasDerivAt_id _))
    simpa only [G1, iteratedDeriv_one] using hcomp.deriv.symm
  have huc_J : JointCF K (Ioo (-t1) t1) 17 uc_f :=
    JointCF.implicit_1d isOpen_Ioo isOpen_Ioo (by norm_num) hG1_J huc_cont huc_mem
      (fun μ hμ t ht => by simpa only [G1, iteratedDeriv_one] using hderiv0 μ hμ t ht)
      fun μ hμ t ht => by rw [hG1_du μ hμ t ht]; exact (huc_spec μ t hμ ht).2.2.2.ne
  have hXsp_J : JointCF K (Ioo (-t1) t1) 17 Xsp_f :=
    ((hfP_J.of_le (by norm_num)).comp isOpen_Ioo hU1 ((JointCF.id isOpen_Ioo 17).prodMk isOpen_Ioo huc_J)
      fun μ hμ t ht => ⟨ht, huc_mem μ hμ t ht⟩).congr isOpen_Ioo fun μ hμ t ht => (huc_val μ hμ t ht).symm
  exact ⟨t1, uc_f, ht1, hE0_pos, hE0_J, hfP_J, hfP_cont_Icc,
    fun μ hμ t ht => ⟨(huc_spec μ t hμ ht).1, (huc_spec μ t hμ ht).2.1, (huc_spec μ t hμ ht).2.2.1,
      huc_max μ hμ t ht, hderiv0 μ hμ t ht, (huc_spec μ t hμ ht).2.2.2⟩,
    huc_J, hXsp_J⟩

/-- Exact 1D Morse identity `Xsp_f μ t - fP_f μ (t, uc_f μ t + x) = x^2 * H_f μ (x, t)` from `taylorRem_eq_integral`. -/
private lemma morse_id_of_H {K : Set Par} {L t1 t2 η_sm r_u : ℝ}
    (ht2_lt : t2 < t1) (hη_pos : 0 < η_sm) (hr_u_pos : 0 < r_u) (hr_u_le : r_u ≤ η_sm)
    {fP_f : Par → (ℝ × ℝ) → ℝ} {uc_f Xsp_f : Par → ℝ → ℝ}
    (hfP_J : JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 18 fP_f)
    (huc_val : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, fP_f μ (t, uc_f μ t) = Xsp_f μ t)
    (huc_d0 : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, deriv (fun v => fP_f μ (t, v)) (uc_f μ t) = 0)
    (huc_margin : ∀ μ ∈ K, ∀ t ∈ Icc (-t2) t2, 2 * η_sm ≤ uc_f μ t ∧ uc_f μ t + 2 * η_sm ≤ L) :
    ∀ μ ∈ K, ∀ q ∈ Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2,
      Xsp_f μ q.2 - fP_f μ (q.2, uc_f μ q.2 + q.1) =
        q.1 ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * (-iteratedDeriv 2 (fun v => fP_f μ (q.2, v)) (uc_f μ q.2 + s * q.1)) := by
  let U1 : Set (ℝ × ℝ) := Ioo (-t1) t1 ×ˢ Ioo 0 L
  have hU1 : IsOpen U1 := isOpen_Ioo.prod isOpen_Ioo
  have hG1_J : JointCF K U1 17 (fun ν q => iteratedDeriv 1 (fun v => fP_f ν (q.1, v)) q.2) :=
    hfP_J.iteratedDeriv_snd isOpen_Ioo isOpen_Ioo 1 (k := 17)
  intro μ hμ ⟨x, t⟩ ⟨hx, ht⟩
  let φ : ℝ → ℝ := fun y => Xsp_f μ t - fP_f μ (t, uc_f μ t + y)
  have hmap : ∀ z ∈ Ioo (-r_u) r_u, (t, uc_f μ t + z) ∈ U1 := fun z hz => by
    have hm := huc_margin μ hμ t (Ioo_subset_Icc_self ht)
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [hm.1, hz.1, hr_u_le, hη_pos], by linarith [hm.2, hz.2, hr_u_le, hη_pos]⟩⟩
  have hφ_cd : ContDiffOn ℝ 2 φ (Ioo (-r_u) r_u) :=
    contDiffOn_const.sub (((hfP_J.1 μ hμ).of_le (by norm_num)).comp
      (contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)) hmap)
  have htay := taylorRem_eq_integral hr_u_pos 2 (by norm_num) hφ_cd x hx
  have hφ0 : φ 0 = 0 := by simp [φ, huc_val μ hμ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hd1_eq : ∀ z ∈ Ioo (-r_u) r_u, deriv φ z = -deriv (fun v => fP_f μ (t, v)) (uc_f μ t + z) := by
    intro z hz
    have hfp_d : DifferentiableAt ℝ (fun v => fP_f μ (t, v)) (uc_f μ t + z) := by
      have h1 : ContDiffAt ℝ 1 (fP_f μ) (t, uc_f μ t + z) :=
        ((hfP_J.1 μ hμ).of_le (by norm_num)).contDiffAt (hU1.mem_nhds (hmap z hz))
      exact (h1.differentiableAt one_ne_zero).comp (uc_f μ t + z)
        ((differentiableAt_const t).prodMk differentiableAt_id)
    have hcomp : HasDerivAt (fun w => fP_f μ (t, uc_f μ t + w)) (deriv (fun v => fP_f μ (t, v)) (uc_f μ t + z)) z := by
      simpa only [Function.comp_def, mul_one] using hfp_d.hasDerivAt.comp z ((hasDerivAt_id z).const_add (uc_f μ t))
    exact ((hasDerivAt_const z (Xsp_f μ t)).sub hcomp).congr_deriv (by ring) |>.deriv
  have hφ1 : deriv φ 0 = 0 := by
    rw [hd1_eq 0 ⟨by linarith, hr_u_pos⟩, add_zero, huc_d0 μ hμ t ⟨by linarith [ht.1], by linarith [ht.2]⟩, neg_zero]
  have hφ2 : ∀ y ∈ Ioo (-r_u) r_u, iteratedDeriv 2 φ y = -iteratedDeriv 2 (fun v => fP_f μ (t, v)) (uc_f μ t + y) := by
    intro y hy
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv φ =ᶠ[𝓝 y] fun z => -deriv (fun v => fP_f μ (t, v)) (uc_f μ t + z) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) hd1_eq
    rw [hev.deriv_eq]
    have hG1_d : DifferentiableAt ℝ (fun v => deriv (fun w => fP_f μ (t, w)) v) (uc_f μ t + y) := by
      have h1 : ContDiffAt ℝ 1 (fun q => iteratedDeriv 1 (fun v => fP_f μ (q.1, v)) q.2) (t, uc_f μ t + y) :=
        ((hG1_J.1 μ hμ).of_le (by norm_num)).contDiffAt (hU1.mem_nhds (hmap y hy))
      have h2 := (h1.differentiableAt one_ne_zero).comp (uc_f μ t + y)
        ((differentiableAt_const t).prodMk differentiableAt_id)
      simpa only [Function.comp_def, iteratedDeriv_one] using h2
    have hcomp2 : HasDerivAt (fun z => -deriv (fun w => fP_f μ (t, w)) (uc_f μ t + z))
        (-deriv (deriv (fun w => fP_f μ (t, w))) (uc_f μ t + y)) y := by
      simpa only [Function.comp_def, Pi.neg_def, mul_one] using
        (hG1_d.hasDerivAt.comp y ((hasDerivAt_id y).const_add (uc_f μ t))).neg
    rw [hcomp2.deriv]
    simp [iteratedDeriv_succ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one, pow_zero, pow_one, mul_one, hφ0, hφ1, zero_mul, sub_zero, Nat.reduceSub] at htay
  change φ x = _
  rw [htay]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [hφ2 (s * x) ⟨by nlinarith [hs.1, hs.2, hx.1, hx.2], by nlinarith [hs.1, hs.2, hx.1, hx.2]⟩]

/-- Step 4a: Uniform interior margin `η_sm`, curvature lower bound `c_H`, and Morse radius `r_u`. -/
private lemma exists_morse_radius {K : Set Par} {L t1 : ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (ht1 : 0 < t1) {uc_f : Par → ℝ → ℝ} {G2 : Par → (ℝ × ℝ) → ℝ}
    (huc_mem : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, uc_f μ t ∈ Ioo 0 L)
    (huc_J : JointCF K (Ioo (-t1) t1) 17 uc_f)
    (hG2_J : JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 16 G2)
    (hG2_pos : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, 0 < G2 μ (t, uc_f μ t)) :
    ∃ (t2 η_sm r_u c_H : ℝ),
      0 < t2 ∧ t2 < t1 ∧ 0 < η_sm ∧ 0 < r_u ∧ r_u ≤ η_sm ∧ 0 < c_H ∧
      (∀ μ ∈ K, ∀ t ∈ Icc (-t2) t2, 2 * η_sm ≤ uc_f μ t ∧ uc_f μ t + 2 * η_sm ≤ L) ∧
      (∀ μ ∈ K, ∀ t ∈ Icc (-t2) t2, ∀ y ∈ Icc (-r_u) r_u, c_H ≤ G2 μ (t, uc_f μ t + y)) := by
  let t2 : ℝ := t1 / 2
  have ht2 : 0 < t2 := by positivity
  have ht2_lt : t2 < t1 := by dsimp only [t2]; linarith only [ht1]
  have hK2_comp : IsCompact (K ×ˢ Icc (-t2) t2) := hK.prod isCompact_Icc
  have hK2_sub : K ×ˢ Icc (-t2) t2 ⊆ K ×ˢ Ioo (-t1) t1 :=
    Set.prod_mono Subset.rfl fun t ht => ⟨by linarith only [ht.1, ht2_lt], by linarith only [ht.2, ht2_lt]⟩
  have huc_dist_pos : ∀ p ∈ K ×ˢ Icc (-t2) t2, 0 < min (uc_f p.1 p.2) (L - uc_f p.1 p.2) := fun p hp =>
    lt_min (huc_mem p.1 hp.1 p.2 (hK2_sub hp).2).1 (sub_pos.mpr (huc_mem p.1 hp.1 p.2 (hK2_sub hp).2).2)
  have huc_dist_cont : ContinuousOn (fun p : Par × ℝ => min (uc_f p.1 p.2) (L - uc_f p.1 p.2)) (K ×ˢ Icc (-t2) t2) :=
    (huc_J.continuousOn.mono hK2_sub).inf (continuousOn_const.sub (huc_J.continuousOn.mono hK2_sub))
  obtain ⟨p_η, hp_η, hη_min⟩ := hK2_comp.exists_isMinOn (hKne.prod ⟨0, ⟨by linarith only [ht2], ht2.le⟩⟩) huc_dist_cont
  obtain ⟨η_sm, hη_eq⟩ : ∃ x : ℝ, x = min (uc_f p_η.1 p_η.2) (L - uc_f p_η.1 p_η.2) / 2 := ⟨_, rfl⟩
  have hη_pos : 0 < η_sm := by have := huc_dist_pos p_η hp_η; rw [hη_eq]; positivity
  have huc_margin : ∀ μ ∈ K, ∀ t ∈ Icc (-t2) t2, 2 * η_sm ≤ uc_f μ t ∧ uc_f μ t + 2 * η_sm ≤ L := by
    intro μ hμ t ht
    have hle : min (uc_f p_η.1 p_η.2) (L - uc_f p_η.1 p_η.2) ≤ min (uc_f μ t) (L - uc_f μ t) :=
      hη_min (show (μ, t) ∈ K ×ˢ Icc (-t2) t2 from ⟨hμ, ht⟩)
    have h2η : 2 * η_sm ≤ min (uc_f μ t) (L - uc_f μ t) := by rw [hη_eq]; linarith only [hle]
    exact ⟨le_trans h2η (min_le_left _ _), by linarith only [le_trans h2η (min_le_right _ _)]⟩
  have hG2_uc_cont : ContinuousOn (fun p : Par × ℝ => G2 p.1 (p.2, uc_f p.1 p.2)) (K ×ˢ Icc (-t2) t2) :=
    hG2_J.continuousOn.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk (huc_J.continuousOn.mono hK2_sub)))
      fun p hp => ⟨hp.1, (hK2_sub hp).2, huc_mem p.1 hp.1 p.2 (hK2_sub hp).2⟩
  obtain ⟨p_c, hp_c, hc_min⟩ := hK2_comp.exists_isMinOn (hKne.prod ⟨0, ⟨by linarith only [ht2], ht2.le⟩⟩) hG2_uc_cont
  obtain ⟨c_H, hc_H_eq⟩ : ∃ x : ℝ, x = G2 p_c.1 (p_c.2, uc_f p_c.1 p_c.2) / 2 := ⟨_, rfl⟩
  have hc_H_pos : 0 < c_H := by have := hG2_pos p_c.1 hp_c.1 p_c.2 (hK2_sub hp_c).2; rw [hc_H_eq]; positivity
  have hcont_G2y : ContinuousOn (fun r : (Par × ℝ) × ℝ => G2 r.1.1 (r.1.2, uc_f r.1.1 r.1.2 + r.2))
      ((K ×ˢ Icc (-t2) t2) ×ˢ Icc (-η_sm) η_sm) :=
    hG2_J.continuousOn.comp
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk
        ((continuous_snd.comp continuous_fst).continuousOn.prodMk
          (((huc_J.continuousOn.mono hK2_sub).comp
            (continuousOn_fst (s := (K ×ˢ Icc (-t2) t2) ×ˢ Icc (-η_sm) η_sm)) fun _ h => h.1).add continuousOn_snd)))
      fun r hr => by
        dsimp only [Function.comp_apply, Pi.add_apply]
        have hm := huc_margin r.1.1 hr.1.1 r.1.2 hr.1.2
        exact ⟨hr.1.1, (hK2_sub hr.1).2,
          ⟨by linarith only [hm.1, hr.2.1, hη_pos], by linarith only [hm.2, hr.2.2, hη_pos]⟩⟩
  obtain ⟨r_u, hr_u_pos, hr_u_le, hG2_lb⟩ :=
    exists_radius_of_continuousOn_gt hK2_comp hη_pos hcont_G2y (c := c_H) fun p hp => by
      rw [add_zero]
      have hle : G2 p_c.1 (p_c.2, uc_f p_c.1 p_c.2) ≤ G2 p.1 (p.2, uc_f p.1 p.2) := hc_min hp
      have hpos_pc := hG2_pos p_c.1 hp_c.1 p_c.2 (hK2_sub hp_c).2
      rw [hc_H_eq]; linarith only [hle, hpos_pc]
  exact ⟨t2, η_sm, r_u, c_H, ht2, ht2_lt, hη_pos, hr_u_pos, hr_u_le, hc_H_pos, huc_margin,
    fun μ hμ t ht y hy => hG2_lb (μ, t) ⟨hμ, ht⟩ y hy⟩

/-- Step 4b: Parametric integral `H_f` (`JointCF 15`) and lower bound `c_H / 2 ≤ H_f` for an opaque `G2`. -/
private lemma exists_morse_H_of_G2 {K : Set Par} {L t1 : ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (ht1 : 0 < t1) {uc_f : Par → ℝ → ℝ} {G2 : Par → (ℝ × ℝ) → ℝ}
    (huc_mem : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, uc_f μ t ∈ Ioo 0 L)
    (huc_J : JointCF K (Ioo (-t1) t1) 17 uc_f)
    (hG2_J : JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 16 G2)
    (hG2_pos : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, 0 < G2 μ (t, uc_f μ t)) :
    ∃ (t2 η_sm r_u c_H : ℝ) (H_f : Par → (ℝ × ℝ) → ℝ),
      0 < t2 ∧ t2 < t1 ∧ 0 < η_sm ∧ 0 < r_u ∧ r_u ≤ η_sm ∧ 0 < c_H ∧
      (∀ μ ∈ K, ∀ t ∈ Icc (-t2) t2, 2 * η_sm ≤ uc_f μ t ∧ uc_f μ t + 2 * η_sm ≤ L) ∧
      JointCF K (Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2) 15 H_f ∧
      (∀ μ ∈ K, ∀ q ∈ Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2, c_H / 2 ≤ H_f μ q) ∧
      (∀ μ q, H_f μ q = ∫ s in (0 : ℝ)..1, (1 - s) * G2 μ (q.2, uc_f μ q.2 + s * q.1)) := by
  let U1 : Set (ℝ × ℝ) := Ioo (-t1) t1 ×ˢ Ioo 0 L
  have hU1 : IsOpen U1 := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨t2, η_sm, r_u, c_H, ht2, ht2_lt, hη_pos, hr_u_pos, hr_u_le, hc_H_pos, huc_margin, hG2_lb⟩ :=
    exists_morse_radius hK hKne ht1 huc_mem huc_J hG2_J hG2_pos
  let U_xt : Set (ℝ × ℝ) := Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2
  have hU_xt : IsOpen U_xt := isOpen_Ioo.prod isOpen_Ioo
  let H_f : Par → (ℝ × ℝ) → ℝ := fun μ q =>
    ∫ s in (0 : ℝ)..1, (1 - s) * G2 μ (q.2, uc_f μ q.2 + s * q.1)
  have hH_maps : ∀ μ ∈ K, ∀ q ∈ U_xt, ∀ s ∈ Ioo (-1 / 2 : ℝ) (3 / 2),
      (q.2, uc_f μ q.2 + s * q.1) ∈ U1 := by
    intro μ hμ ⟨x, t⟩ ⟨hx, ht⟩ s hs
    have hm := huc_margin μ hμ t (Ioo_subset_Icc_self ht)
    have hsx : |s * x| ≤ (3 / 2) * η_sm := by
      rw [abs_mul]
      have hs_abs : |s| ≤ 3 / 2 := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hx_abs : |x| ≤ η_sm := abs_le.mpr ⟨by linarith only [hx.1, hr_u_le], by linarith only [hx.2, hr_u_le]⟩
      nlinarith only [hs_abs, hx_abs, abs_nonneg s, abs_nonneg x]
    have hsx' := abs_le.mp hsx
    exact ⟨⟨by linarith only [ht.1, ht2_lt], by linarith only [ht.2, ht2_lt]⟩,
      ⟨by linarith only [hm.1, hsx'.1, hη_pos], by linarith only [hm.2, hsx'.2, hη_pos]⟩⟩
  have hH_int_J : JointCF K (U_xt ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) 16
      (fun μ r => (1 - r.2) * G2 μ (r.1.2, uc_f μ r.1.2 + r.2 * r.1.1)) := by
    have hV : IsOpen (U_xt ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) := hU_xt.prod isOpen_Ioo
    have h1 : JointCF K (U_xt ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) 16 (fun _ r => 1 - r.2) :=
      (JointCF.const hV 16 continuousOn_const).sub hV (JointCF.snd hV 16)
    have harg_t : JointCF K (U_xt ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) 16 (fun _ r => r.1.2) :=
      (JointCF.snd hU_xt 16).comp hV hU_xt (JointCF.fst hV 16) (fun _ _ r hr => hr.1)
    have harg_x : JointCF K (U_xt ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) 16 (fun _ r => r.1.1) :=
      (JointCF.fst hU_xt 16).comp hV hU_xt (JointCF.fst hV 16) (fun _ _ r hr => hr.1)
    have harg_uc : JointCF K (U_xt ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) 16 (fun μ r => uc_f μ r.1.2) :=
      (huc_J.of_le (by norm_num)).comp hV isOpen_Ioo harg_t
        (fun _ _ r hr => ⟨by linarith only [hr.1.2.1, ht2_lt], by linarith only [hr.1.2.2, ht2_lt]⟩)
    have harg : JointCF K (U_xt ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) 16 (fun μ r => (r.1.2, uc_f μ r.1.2 + r.2 * r.1.1)) :=
      harg_t.prodMk hV (harg_uc.add hV ((JointCF.snd hV 16).mul hV harg_x))
    exact h1.mul hV (hG2_J.comp hV hU1 harg fun μ hμ r hr => hH_maps μ hμ r.1 hr.1 r.2 hr.2)
  have hH_J : JointCF K U_xt 15 H_f :=
    JointCF.parametric_intervalIntegral hU_xt isOpen_Ioo zero_le_one
      (fun s hs => ⟨by linarith only [hs.1], by linarith only [hs.2]⟩) (hH_int_J.of_le (by norm_num))
  have hH_lb : ∀ μ ∈ K, ∀ q ∈ U_xt, c_H / 2 ≤ H_f μ q := by
    intro μ hμ ⟨x, t⟩ ⟨hx, ht⟩
    have hf_int : IntervalIntegrable (fun s : ℝ => (1 - s) * c_H) volume 0 1 :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hg_cont : ContinuousOn (fun s : ℝ => (1 - s) * G2 μ (t, uc_f μ t + s * x)) (Icc 0 1) := by
      have hG2c : ContinuousOn (fun s : ℝ => G2 μ (t, uc_f μ t + s * x)) (Icc 0 1) :=
        hG2_J.continuousOn.comp
          (continuousOn_const.prodMk (continuousOn_const.prodMk
            (continuousOn_const.add (continuousOn_id.mul continuousOn_const))))
          fun s hs => ⟨hμ, hH_maps μ hμ (x, t) ⟨hx, ht⟩ s ⟨by linarith only [hs.1], by linarith only [hs.2]⟩⟩
      exact (continuousOn_const.sub continuousOn_id).mul hG2c
    have hmono : ∫ s in (0 : ℝ)..1, (1 - s) * c_H ≤
        ∫ s in (0 : ℝ)..1, (1 - s) * G2 μ (t, uc_f μ t + s * x) :=
      intervalIntegral.integral_mono_on zero_le_one hf_int (hg_cont.intervalIntegrable_of_Icc zero_le_one)
        fun s hs => mul_le_mul_of_nonneg_left
          (hG2_lb μ hμ t (Ioo_subset_Icc_self ht) (s * x)
            ⟨by nlinarith only [hs.1, hs.2, hx.1, hx.2], by nlinarith only [hs.1, hs.2, hx.1, hx.2]⟩)
          (sub_nonneg.mpr hs.2)
    have hval : ∫ s in (0 : ℝ)..1, (1 - s) * c_H = c_H / 2 := by
      have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => -((1 - u) ^ 2 / 2) * c_H) ((1 - s) * c_H) s := by
        intro s _
        exact (((((hasDerivAt_id s).const_sub (1 : ℝ)).pow 2).div_const 2).neg.mul_const c_H).congr_deriv
          (by simp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf_int]
      ring
    exact hval ▸ hmono
  exact ⟨t2, η_sm, r_u, c_H, H_f, ht2, ht2_lt, hη_pos, hr_u_pos, hr_u_le, hc_H_pos, huc_margin,
    hH_J, hH_lb, fun _ _ => rfl⟩

/-- Step 4: Morse factor `H_f` (`JointCF 15`) and exact identity `Xsp_f - fP_f(uc_f + x) = x^2 * H_f`. -/
private lemma exists_morse_H_jointCF {K : Set Par} {L t1 : ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (ht1 : 0 < t1) {fP_f : Par → (ℝ × ℝ) → ℝ} {uc_f Xsp_f : Par → ℝ → ℝ}
    (hfP_J : JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 18 fP_f)
    (huc_spec : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1,
      0 < uc_f μ t ∧ uc_f μ t < L ∧
      (∀ v ∈ Icc 0 L, fP_f μ (t, v) = Xsp_f μ t ↔ v = uc_f μ t) ∧
      (∀ v ∈ Icc 0 L, fP_f μ (t, v) ≤ fP_f μ (t, uc_f μ t)) ∧
      deriv (fun v => fP_f μ (t, v)) (uc_f μ t) = 0 ∧
      deriv (deriv (fun v => fP_f μ (t, v))) (uc_f μ t) < 0)
    (huc_J : JointCF K (Ioo (-t1) t1) 17 uc_f) :
    ∃ (t2 η_sm r_u c_H : ℝ) (H_f : Par → (ℝ × ℝ) → ℝ),
      0 < t2 ∧ t2 < t1 ∧ 0 < η_sm ∧ 0 < r_u ∧ r_u ≤ η_sm ∧ 0 < c_H ∧
      (∀ μ ∈ K, ∀ t ∈ Icc (-t2) t2, 2 * η_sm ≤ uc_f μ t ∧ uc_f μ t + 2 * η_sm ≤ L) ∧
      JointCF K (Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2) 15 H_f ∧
      (∀ μ ∈ K, ∀ q ∈ Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2, c_H / 2 ≤ H_f μ q) ∧
      (∀ μ ∈ K, ∀ q ∈ Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2,
        Xsp_f μ q.2 - fP_f μ (q.2, uc_f μ q.2 + q.1) = q.1 ^ 2 * H_f μ q) := by
  have huc_mem : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, uc_f μ t ∈ Ioo 0 L :=
    fun μ hμ t ht => ⟨(huc_spec μ hμ t ht).1, (huc_spec μ hμ t ht).2.1⟩
  have huc_val : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, fP_f μ (t, uc_f μ t) = Xsp_f μ t :=
    fun μ hμ t ht => ((huc_spec μ hμ t ht).2.2.1 (uc_f μ t) (Ioo_subset_Icc_self (huc_mem μ hμ t ht))).mpr rfl
  have hG2_J : JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 16
      (fun μ q => -iteratedDeriv 2 (fun v => fP_f μ (q.1, v)) q.2) :=
    (hfP_J.iteratedDeriv_snd isOpen_Ioo isOpen_Ioo 2 (k := 16)).neg (isOpen_Ioo.prod isOpen_Ioo)
  have hG2_pos : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, 0 < -iteratedDeriv 2 (fun v => fP_f μ (t, v)) (uc_f μ t) := by
    intro μ hμ t ht
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, neg_pos] using (huc_spec μ hμ t ht).2.2.2.2.2
  obtain ⟨t2, η_sm, r_u, c_H, H_f, ht2, ht2_lt, hη_pos, hr_u_pos, hr_u_le, hc_H_pos, huc_margin,
      hH_J, hH_lb, hH_eq⟩ := exists_morse_H_of_G2 hK hKne ht1 huc_mem huc_J hG2_J hG2_pos
  have hMorse_id : ∀ μ ∈ K, ∀ q ∈ Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2,
      Xsp_f μ q.2 - fP_f μ (q.2, uc_f μ q.2 + q.1) = q.1 ^ 2 * H_f μ q := fun μ hμ q hq => by
    rw [hH_eq]
    exact morse_id_of_H ht2_lt hη_pos hr_u_pos hr_u_le hfP_J huc_val
      (fun ν hν t ht => (huc_spec ν hν t ht).2.2.2.2.1) huc_margin μ hμ q hq
  exact ⟨t2, η_sm, r_u, c_H, H_f, ht2, ht2_lt, hη_pos, hr_u_pos, hr_u_le, hc_H_pos, huc_margin,
    hH_J, hH_lb, hMorse_id⟩

set_option maxHeartbeats 400000 in
/-- Step 5: Morse inverse `x_sm` (`JointCF 15`) and uniqueness against any Morse inverse `x_of_t`. -/
private lemma exists_morse_xsm_jointCF {K : Set Par} {L t1 : ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (ht1 : 0 < t1) {fP_f : Par → (ℝ × ℝ) → ℝ} {uc_f Xsp_f : Par → ℝ → ℝ}
    (hfP_J : JointCF K (Ioo (-t1) t1 ×ˢ Ioo 0 L) 18 fP_f)
    (hfP_cont_Icc : ContinuousOn (fun r : Par × (ℝ × ℝ) => fP_f r.1 r.2) (K ×ˢ (Ioo (-t1) t1 ×ˢ Icc 0 L)))
    (huc_spec : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1,
      0 < uc_f μ t ∧ uc_f μ t < L ∧
      (∀ v ∈ Icc 0 L, fP_f μ (t, v) = Xsp_f μ t ↔ v = uc_f μ t) ∧
      (∀ v ∈ Icc 0 L, fP_f μ (t, v) ≤ fP_f μ (t, uc_f μ t)) ∧
      deriv (fun v => fP_f μ (t, v)) (uc_f μ t) = 0 ∧
      deriv (deriv (fun v => fP_f μ (t, v))) (uc_f μ t) < 0)
    (huc_J : JointCF K (Ioo (-t1) t1) 17 uc_f)
    (hXsp_J : JointCF K (Ioo (-t1) t1) 17 Xsp_f) :
    ∃ (t3 R_sm : ℝ) (x_sm : Par → (ℝ × ℝ) → ℝ),
      0 < t3 ∧ t3 < t1 ∧ 0 < R_sm ∧
      JointCF K (Ioo (-R_sm) R_sm ×ˢ Ioo (-t3) t3) 15 x_sm ∧
      (∀ μ ∈ K, ∀ q ∈ Ioo (-R_sm) R_sm ×ˢ Ioo (-t3) t3, uc_f μ q.2 + x_sm μ q ∈ Ioo 0 L) ∧
      (∀ μ ∈ K, ∀ t ∈ Ioo (-t3) t3, ∀ R : ℝ, 0 < R → ∀ x_of_t : ℝ → ℝ,
        x_of_t 0 = 0 →
        (∀ τ ∈ Icc (-R) R,
          uc_f μ t + x_of_t τ ∈ Ioo 0 L ∧
          Xsp_f μ t - fP_f μ (t, uc_f μ t + x_of_t τ) = τ ^ 2 ∧
          0 < derivWithin x_of_t (Icc (-R) R) τ) →
        ∀ τ ∈ Ioo (-min R R_sm) (min R R_sm), x_of_t τ = x_sm μ (τ, t)) := by
  have huc_mem : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, uc_f μ t ∈ Ioo 0 L :=
    fun μ hμ t ht => ⟨(huc_spec μ hμ t ht).1, (huc_spec μ hμ t ht).2.1⟩
  have huc_val : ∀ μ ∈ K, ∀ t ∈ Ioo (-t1) t1, fP_f μ (t, uc_f μ t) = Xsp_f μ t :=
    fun μ hμ t ht => ((huc_spec μ hμ t ht).2.2.1 (uc_f μ t) (Ioo_subset_Icc_self (huc_mem μ hμ t ht))).mpr rfl
  obtain ⟨t2, η_sm, r_u, c_H, H_f, ht2, ht2_lt, hη_pos, hr_u_pos, hr_u_le, hc_H_pos, huc_margin, hH_J, hH_lb, hMorse_id⟩ :=
    exists_morse_H_jointCF hK hKne ht1 hfP_J huc_spec huc_J
  let U_xt : Set (ℝ × ℝ) := Ioo (-r_u) r_u ×ˢ Ioo (-t2) t2
  have hU_xt : IsOpen U_xt := isOpen_Ioo.prod isOpen_Ioo
  -- `τ_f` and its inverse `x_sm`
  let τ_f : Par → (ℝ × ℝ) → ℝ := fun μ q => q.1 * Real.sqrt (H_f μ q)
  have hτ_J : JointCF K U_xt 15 τ_f :=
    (JointCF.fst hU_xt 15).mul hU_xt (hH_J.sqrt hU_xt fun μ hμ q hq => by have := hH_lb μ hμ q hq; linarith)
  let t3 : ℝ := t2 / 2
  have ht3 : 0 < t3 := by positivity
  have ht3_lt : t3 < t2 := by dsimp only [t3]; linarith
  have hK3_comp : IsCompact (K ×ˢ Icc (-t3) t3) := hK.prod isCompact_Icc
  let τ_dx : Par → (ℝ × ℝ) → ℝ := fun μ q => fderiv ℝ (τ_f μ) q (1, 0)
  have hτ_dx_J : JointCF K U_xt 14 τ_dx :=
    (hτ_J.fderivMap hU_xt).clm_apply hU_xt (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
  have hτ_dx_0 : ∀ μ ∈ K, ∀ t ∈ Icc (-t3) t3, Real.sqrt (c_H / 2) ≤ τ_dx μ (0, t) := by
    intro μ hμ t ht
    have h0t : ((0 : ℝ), t) ∈ U_xt := ⟨⟨by linarith, hr_u_pos⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hd : DifferentiableAt ℝ (τ_f μ) (0, t) :=
      ((hτ_J.1 μ hμ).contDiffAt (hU_xt.mem_nhds h0t)).differentiableAt (by norm_num)
    have h1 : HasDerivAt (fun x => τ_f μ (x, t)) (τ_dx μ (0, t)) 0 := by
      simpa only [Function.comp_def, id_eq] using
        hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    have hH_d : DifferentiableAt ℝ (fun x => Real.sqrt (H_f μ (x, t))) 0 := by
      have h1' : DifferentiableAt ℝ (fun q => Real.sqrt (H_f μ q)) (0, t) :=
        ((((hH_J.sqrt hU_xt fun ν hν q hq => by have := hH_lb ν hν q hq; linarith).1 μ hμ).of_le
          (by norm_num)).contDiffAt (hU_xt.mem_nhds h0t)).differentiableAt one_ne_zero
      exact h1'.comp (0 : ℝ) (g := fun q => Real.sqrt (H_f μ q))
        (differentiableAt_id.prodMk (differentiableAt_const t))
    have h2 : HasDerivAt (fun x => x * Real.sqrt (H_f μ (x, t))) (Real.sqrt (H_f μ (0, t))) 0 := by
      simpa only [Pi.mul_def, id_eq, one_mul, zero_mul, add_zero] using (hasDerivAt_id (0 : ℝ)).mul hH_d.hasDerivAt
    rw [h1.unique h2]
    exact Real.sqrt_le_sqrt (hH_lb μ hμ (0, t) h0t)
  set c_τ : ℝ := Real.sqrt (c_H / 2) / 2
  have hc_τ_pos : 0 < c_τ := by dsimp only [c_τ]; positivity
  have hcont_τdx : ContinuousOn (fun r : (Par × ℝ) × ℝ => τ_dx r.1.1 (r.2, r.1.2))
      ((K ×ˢ Icc (-t3) t3) ×ˢ Icc (-(r_u / 2)) (r_u / 2)) :=
    hτ_dx_J.continuousOn.comp
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk
        (continuousOn_snd.prodMk (continuous_snd.comp continuous_fst).continuousOn))
      fun r hr => by
        dsimp only [Function.comp_apply]
        exact ⟨hr.1.1, ⟨by linarith [hr.2.1, hr_u_pos], by linarith [hr.2.2, hr_u_pos]⟩,
          ⟨by linarith [hr.1.2.1, ht3_lt], by linarith [hr.1.2.2, ht3_lt]⟩⟩
  obtain ⟨r_u', hr_u'_pos, hr_u'_le, hτ_dx_lb⟩ :=
    exists_radius_of_continuousOn_gt hK3_comp (by positivity : 0 < r_u / 2) hcont_τdx (c := c_τ) fun p hp => by
      have := hτ_dx_0 p.1 hp.1 p.2 hp.2
      have hsqp : 0 < Real.sqrt (c_H / 2) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [c_τ]; linarith
  -- Global gap `δ_gap > 0` for `|u - uc_f| ≥ r_u'`
  have hK3_sub : K ×ˢ Icc (-t3) t3 ⊆ K ×ˢ Ioo (-t1) t1 :=
    Set.prod_mono Subset.rfl fun t ht => ⟨by linarith [ht.1, ht3_lt, ht2_lt], by linarith [ht.2, ht3_lt, ht2_lt]⟩
  have hgap_ex : ∃ δ_gap : ℝ, 0 < δ_gap ∧
      ∀ μ ∈ K, ∀ t ∈ Icc (-t3) t3, ∀ u ∈ Icc 0 L, r_u' ≤ |u - uc_f μ t| →
        δ_gap ≤ Xsp_f μ t - fP_f μ (t, u) := by
    let S_out : Set ((Par × ℝ) × ℝ) :=
      ((K ×ˢ Icc (-t3) t3) ×ˢ Icc 0 L) ∩ {r | r_u' ≤ |r.2 - uc_f r.1.1 r.1.2|}
    have hcont_abs : ContinuousOn (fun r : (Par × ℝ) × ℝ => |r.2 - uc_f r.1.1 r.1.2|)
        ((K ×ˢ Icc (-t3) t3) ×ˢ Icc 0 L) :=
      (continuousOn_snd.sub ((huc_J.continuousOn.mono hK3_sub).comp
        (continuousOn_fst (s := (K ×ˢ Icc (-t3) t3) ×ˢ Icc 0 L)) fun _ h => h.1)).abs
    have hS_comp : IsCompact S_out := by
      have hcomp0 : IsCompact ((K ×ˢ Icc (-t3) t3) ×ˢ Icc 0 L) := hK3_comp.prod isCompact_Icc
      have : CompactSpace ↥((K ×ˢ Icc (-t3) t3) ×ˢ Icc 0 L) := isCompact_iff_compactSpace.mp hcomp0
      have hcl_sub : IsClosed ((fun r : ↥((K ×ˢ Icc (-t3) t3) ×ˢ Icc 0 L) =>
          |r.1.2 - uc_f r.1.1.1 r.1.1.2|) ⁻¹' Ici r_u') :=
        isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_abs)
      have himg : Subtype.val '' ((fun r : ↥((K ×ˢ Icc (-t3) t3) ×ˢ Icc 0 L) =>
          |r.1.2 - uc_f r.1.1.1 r.1.1.2|) ⁻¹' Ici r_u') = S_out := by
        ext r; simp only [S_out, mem_image, mem_preimage, mem_Ici, Subtype.exists, exists_and_right,
          exists_eq_right, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
      rw [← himg]
      exact hcl_sub.isCompact.image continuous_subtype_val
    rcases S_out.eq_empty_or_nonempty with hS_emp | hS_ne
    · refine ⟨1, one_pos, fun μ hμ t ht u hu hge => ?_⟩
      exfalso; have : ((μ, t), u) ∈ S_out := ⟨⟨⟨hμ, ht⟩, hu⟩, hge⟩; rw [hS_emp] at this; exact this
    · have hcont_gap : ContinuousOn (fun r : (Par × ℝ) × ℝ => Xsp_f r.1.1 r.1.2 - fP_f r.1.1 (r.1.2, r.2)) S_out :=
        ((hXsp_J.continuousOn.mono hK3_sub).comp (continuousOn_fst (s := S_out)) fun r hr => hr.1.1).sub
          (hfP_cont_Icc.comp
            ((continuous_fst.comp continuous_fst).continuousOn.prodMk
              ((continuous_snd.comp continuous_fst).continuousOn.prodMk continuousOn_snd))
            fun r hr => ⟨hr.1.1.1, (hK3_sub hr.1.1).2, hr.1.2⟩)
      obtain ⟨r₀, hr₀, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont_gap
      have hpos₀ : 0 < Xsp_f r₀.1.1 r₀.1.2 - fP_f r₀.1.1 (r₀.1.2, r₀.2) := by
        have ht0 : r₀.1.2 ∈ Ioo (-t1) t1 := (hK3_sub hr₀.1.1).2
        have hle := (huc_spec r₀.1.1 hr₀.1.1.1 r₀.1.2 ht0).2.2.2.1 r₀.2 hr₀.1.2
        rw [huc_val r₀.1.1 hr₀.1.1.1 r₀.1.2 ht0] at hle
        refine sub_pos.mpr (lt_of_le_of_ne hle fun heq => ?_)
        have := ((huc_spec r₀.1.1 hr₀.1.1.1 r₀.1.2 ht0).2.2.1 r₀.2 hr₀.1.2).mp heq
        have hge : r_u' ≤ |r₀.2 - uc_f r₀.1.1 r₀.1.2| := hr₀.2
        rw [this, sub_self, abs_zero] at hge; linarith
      exact ⟨Xsp_f r₀.1.1 r₀.1.2 - fP_f r₀.1.1 (r₀.1.2, r₀.2), hpos₀,
        fun μ hμ t ht u hu hge => hmin (show ((μ, t), u) ∈ S_out from ⟨⟨⟨hμ, ht⟩, hu⟩, hge⟩)⟩
  obtain ⟨δ_gap, hδ_gap_pos, hgap⟩ := hgap_ex
  set R_sm : ℝ := min (c_τ * r_u' / 2) (Real.sqrt (δ_gap / 2))
  have hR_sm_pos : 0 < R_sm := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hτ_mvt : ∀ μ ∈ K, ∀ t ∈ Icc (-t3) t3, ∀ x₁ ∈ Icc (-r_u') r_u', ∀ x₂ ∈ Icc (-r_u') r_u',
      x₁ ≤ x₂ → c_τ * (x₂ - x₁) ≤ τ_f μ (x₂, t) - τ_f μ (x₁, t) := by
    intro μ hμ t ht x₁ hx₁ x₂ hx₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hd : ∀ x ∈ Icc x₁ x₂, HasDerivAt (fun z => τ_f μ (z, t)) (τ_dx μ (x, t)) x := by
        intro x hx
        have hxt : (x, t) ∈ U_xt := ⟨⟨by linarith [hx.1, hx₁.1, hr_u'_le], by linarith [hx.2, hx₂.2, hr_u'_le]⟩,
          ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        have hdiff := ((hτ_J.1 μ hμ).contDiffAt (hU_xt.mem_nhds hxt)).differentiableAt (by norm_num)
        exact hdiff.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun z => τ_f μ (z, t)) (fun x => τ_dx μ (x, t)) hlt
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x (Ioo_subset_Icc_self hx))
      have hlb : c_τ ≤ τ_dx μ (c, t) :=
        hτ_dx_lb (μ, t) ⟨hμ, ht⟩ c ⟨by linarith [hc.1, hx₁.1], by linarith [hc.2, hx₂.2]⟩
      have hdiff_pos : 0 < x₂ - x₁ := sub_pos.mpr hlt
      rw [eq_div_iff hdiff_pos.ne'] at hmv
      nlinarith
  have hx_sm_ex : ∀ μ : Par, ∀ q : ℝ × ℝ, ∃ x : ℝ,
      μ ∈ K → q ∈ Ioo (-R_sm) R_sm ×ˢ Ioo (-t3) t3 →
        x ∈ Ioo (-r_u') r_u' ∧ τ_f μ (x, q.2) = q.1 := by
    intro μ ⟨τ, t⟩
    by_cases h : μ ∈ K ∧ τ ∈ Ioo (-R_sm) R_sm ∧ t ∈ Ioo (-t3) t3
    · rcases h with ⟨hμ, hτ, ht⟩
      have ht_cc : t ∈ Icc (-t3) t3 := Ioo_subset_Icc_self ht
      have hτ0 : τ_f μ (0, t) = 0 := by simp [τ_f]
      have hlo : τ_f μ (-r_u', t) < τ := by
        have hm := hτ_mvt μ hμ t ht_cc (-r_u') ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, hr_u'_pos.le⟩ (by linarith)
        rw [hτ0] at hm; have hR1 : R_sm ≤ c_τ * r_u' / 2 := min_le_left _ _; linarith [hτ.1]
      have hhi : τ < τ_f μ (r_u', t) := by
        have hm := hτ_mvt μ hμ t ht_cc 0 ⟨by linarith, hr_u'_pos.le⟩ r_u' ⟨by linarith, le_rfl⟩ hr_u'_pos.le
        rw [hτ0] at hm; have hR1 : R_sm ≤ c_τ * r_u' / 2 := min_le_left _ _; linarith [hτ.2]
      have hcont_x : ContinuousOn (fun x => τ_f μ (x, t)) (Icc (-r_u') r_u') :=
        (hτ_J.1 μ hμ).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx => ⟨⟨by linarith [hx.1, hr_u'_le], by linarith [hx.2, hr_u'_le]⟩,
            ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      obtain ⟨x, hx_cc, hx_eq⟩ := intermediate_value_Icc (by linarith : -r_u' ≤ r_u') hcont_x ⟨hlo.le, hhi.le⟩
      have hx_oo : x ∈ Ioo (-r_u') r_u' :=
        ⟨lt_of_le_of_ne hx_cc.1 fun h1 => by rw [← h1] at hx_eq; linarith,
         lt_of_le_of_ne hx_cc.2 fun h2 => by rw [h2] at hx_eq; linarith⟩
      exact ⟨x, fun _ _ => ⟨hx_oo, hx_eq⟩⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2.1, h2.2⟩).elim⟩
  choose x_sm hx_sm_spec using hx_sm_ex
  let U_sm : Set (ℝ × ℝ) := Ioo (-R_sm) R_sm ×ˢ Ioo (-t3) t3
  have hU_sm : IsOpen U_sm := isOpen_Ioo.prod isOpen_Ioo
  have hx_sm_cont : ContinuousOn (fun r : Par × (ℝ × ℝ) => x_sm r.1 r.2) (K ×ˢ U_sm) := by
    rintro ⟨μ₀, ⟨τ₀, t₀⟩⟩ ⟨hμ₀, ⟨hτ₀, ht₀⟩⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set x₀ : ℝ := x_sm μ₀ (τ₀, t₀)
    have hx₀_oo : x₀ ∈ Ioo (-r_u') r_u' := (hx_sm_spec μ₀ (τ₀, t₀) hμ₀ ⟨hτ₀, ht₀⟩).1
    have hx₀_eq : τ_f μ₀ (x₀, t₀) = τ₀ := (hx_sm_spec μ₀ (τ₀, t₀) hμ₀ ⟨hτ₀, ht₀⟩).2
    have harg_τ : Tendsto (fun r : Par × (ℝ × ℝ) => (r.1, (x₀, r.2.2)))
        (𝓝[K ×ˢ U_sm] (μ₀, (τ₀, t₀))) (𝓝[K ×ˢ U_xt] (μ₀, (x₀, t₀))) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(continuousAt_fst.prodMk (continuousAt_const.prodMk
          (continuous_snd.comp continuous_snd).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds,
        Filter.mem_of_superset self_mem_nhdsWithin fun r hr =>
          ⟨hr.1, ⟨by linarith [hx₀_oo.1, hr_u'_le], by linarith [hx₀_oo.2, hr_u'_le]⟩,
           ⟨by linarith [hr.2.2.1], by linarith [hr.2.2.2]⟩⟩⟩
    have hτ_c : Tendsto (fun r : Par × (ℝ × ℝ) => τ_f r.1 (x₀, r.2.2))
        (𝓝[K ×ˢ U_sm] (μ₀, (τ₀, t₀))) (𝓝 τ₀) := by
      have h1 := (hτ_J.continuousOn (μ₀, (x₀, t₀)) ⟨hμ₀,
        ⟨by linarith [hx₀_oo.1, hr_u'_le], by linarith [hx₀_oo.2, hr_u'_le]⟩,
        ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩⟩).tendsto.comp harg_τ
      simpa only [Function.comp_def, hx₀_eq] using h1
    have hev1 : ∀ᶠ r in 𝓝[K ×ˢ U_sm] (μ₀, (τ₀, t₀)), |τ_f r.1 (x₀, r.2.2) - τ₀| < c_τ * ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp hτ_c) (c_τ * ε / 2) (by positivity)] with r hr
      simpa only [Real.dist_eq] using hr
    have hev2 : ∀ᶠ r in 𝓝[K ×ˢ U_sm] (μ₀, (τ₀, t₀)), |r.2.1 - τ₀| < c_τ * ε / 2 := by
      have hc2 : ContinuousAt (fun r : Par × (ℝ × ℝ) => r.2.1) (μ₀, (τ₀, t₀)) :=
        (continuous_fst.comp continuous_snd).continuousAt
      filter_upwards [(Metric.tendsto_nhds.mp (hc2.tendsto.mono_left nhdsWithin_le_nhds)) (c_τ * ε / 2) (by positivity)]
        with r hr
      simpa only [Real.dist_eq] using hr
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with r hr h1 h2
    have hxr := hx_sm_spec r.1 r.2 hr.1 hr.2
    have hdiff : c_τ * |x_sm r.1 r.2 - x₀| ≤ |r.2.1 - τ_f r.1 (x₀, r.2.2)| := by
      rcases le_total x₀ (x_sm r.1 r.2) with hle | hle
      · have hm := hτ_mvt r.1 hr.1 r.2.2 (Ioo_subset_Icc_self hr.2.2) x₀ (Ioo_subset_Icc_self hx₀_oo)
          (x_sm r.1 r.2) (Ioo_subset_Icc_self hxr.1) hle
        rw [hxr.2] at hm; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hm.trans (le_abs_self _)
      · have hm := hτ_mvt r.1 hr.1 r.2.2 (Ioo_subset_Icc_self hr.2.2) (x_sm r.1 r.2) (Ioo_subset_Icc_self hxr.1)
          x₀ (Ioo_subset_Icc_self hx₀_oo) hle
        rw [hxr.2] at hm
        rw [abs_sub_comm (x_sm r.1 r.2) x₀, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
        exact hm.trans (le_abs_self _)
    have htri : |r.2.1 - τ_f r.1 (x₀, r.2.2)| ≤ |r.2.1 - τ₀| + |τ_f r.1 (x₀, r.2.2) - τ₀| := by
      have := abs_sub_le r.2.1 τ₀ (τ_f r.1 (x₀, r.2.2)); rwa [abs_sub_comm τ₀] at this
    rw [Real.dist_eq]; nlinarith
  let Φ_m : Par → ((ℝ × ℝ) × ℝ) → ℝ := fun μ r => τ_f μ (r.2, r.1.2) - r.1.1
  have hΦ_J : JointCF K (U_sm ×ˢ Ioo (-r_u') r_u') 15 Φ_m := by
    have hV : IsOpen (U_sm ×ˢ Ioo (-r_u') r_u') := hU_sm.prod isOpen_Ioo
    have harg_t : JointCF K (U_sm ×ˢ Ioo (-r_u') r_u') 15 (fun _ r => r.1.2) :=
      (JointCF.snd hU_sm 15).comp hV hU_sm (JointCF.fst hV 15) (fun _ _ r hr => hr.1)
    have harg_τ : JointCF K (U_sm ×ˢ Ioo (-r_u') r_u') 15 (fun _ r => r.1.1) :=
      (JointCF.fst hU_sm 15).comp hV hU_sm (JointCF.fst hV 15) (fun _ _ r hr => hr.1)
    exact (hτ_J.comp hV hU_xt ((JointCF.snd hV 15).prodMk hV harg_t) fun _ _ r hr =>
      ⟨⟨by linarith [hr.2.1, hr_u'_le], by linarith [hr.2.2, hr_u'_le]⟩,
       ⟨by linarith [hr.1.2.1], by linarith [hr.1.2.2]⟩⟩).sub hV harg_τ
  have hx_sm_J : JointCF K U_sm 15 x_sm :=
    JointCF.implicit_1d hU_sm isOpen_Ioo (by norm_num) hΦ_J hx_sm_cont
      (fun μ hμ q hq => (hx_sm_spec μ q hμ hq).1)
      (fun μ hμ q hq => sub_eq_zero.mpr (hx_sm_spec μ q hμ hq).2)
      fun μ hμ q hq => by
        have hV : IsOpen (U_sm ×ˢ Ioo (-r_u') r_u') := hU_sm.prod isOpen_Ioo
        have hxr := hx_sm_spec μ q hμ hq
        have hd : DifferentiableAt ℝ (Φ_m μ) (q, x_sm μ q) :=
          ((hΦ_J.1 μ hμ).contDiffAt (hV.mem_nhds ⟨hq, hxr.1⟩)).differentiableAt (by norm_num)
        have h1 : HasDerivAt (fun x => Φ_m μ (q, x)) (fderiv ℝ (Φ_m μ) (q, x_sm μ q) (0, 1)) (x_sm μ q) :=
          hd.hasFDerivAt.comp_hasDerivAt (x_sm μ q) ((hasDerivAt_const _ q).prodMk (hasDerivAt_id _))
        have hxt : (x_sm μ q, q.2) ∈ U_xt :=
          ⟨⟨by linarith [hxr.1.1, hr_u'_le], by linarith [hxr.1.2, hr_u'_le]⟩,
           ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
        have h2 : HasDerivAt (fun x => τ_f μ (x, q.2) - q.1) (τ_dx μ (x_sm μ q, q.2)) (x_sm μ q) := by
          have hdτ := ((hτ_J.1 μ hμ).contDiffAt (hU_xt.mem_nhds hxt)).differentiableAt (by norm_num)
          simpa only [Function.comp_def, Pi.sub_def, id_eq, sub_zero] using
            (hdτ.hasFDerivAt.comp_hasDerivAt (x_sm μ q)
              ((hasDerivAt_id (x_sm μ q)).prodMk (hasDerivAt_const (x_sm μ q) q.2))).sub (hasDerivAt_const (x_sm μ q) q.1)
        rw [h1.unique h2]
        have hlb : c_τ ≤ τ_dx μ (x_sm μ q, q.2) :=
          hτ_dx_lb (μ, q.2) ⟨hμ, Ioo_subset_Icc_self hq.2⟩ (x_sm μ q) (Ioo_subset_Icc_self hxr.1)
        exact (lt_of_lt_of_le hc_τ_pos hlb).ne'
  refine ⟨t3, R_sm, x_sm, ht3, by linarith, hR_sm_pos, hx_sm_J, fun μ hμ q hq => ?_, fun μ hμ t ht R hR x_of_t hx0 hspec τ hτ => ?_⟩
  · have hm := huc_margin μ hμ q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hxr := (hx_sm_spec μ q hμ hq).1
    exact ⟨by linarith [hm.1, hxr.1, hr_u'_le, hr_u_le, hη_pos],
      by linarith [hm.2, hxr.2, hr_u'_le, hr_u_le, hη_pos]⟩
  · have hτR : τ ∈ Icc (-R) R :=
      ⟨by linarith [hτ.1, min_le_left R R_sm], by linarith [hτ.2, min_le_left R R_sm]⟩
    have hτsm : τ ∈ Ioo (-R_sm) R_sm :=
      ⟨by linarith [hτ.1, min_le_right R R_sm], by linarith [hτ.2, min_le_right R R_sm]⟩
    have hsp := hspec τ hτR
    have hx_in : x_of_t τ ∈ Ioo (-r_u') r_u' := by
      by_contra hnot
      have hge : r_u' ≤ |x_of_t τ| := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hg := hgap μ hμ t (Ioo_subset_Icc_self ht) (uc_f μ t + x_of_t τ) (Ioo_subset_Icc_self hsp.1)
        (by simpa only [add_sub_cancel_left] using hge)
      have hτ2 : τ ^ 2 < δ_gap / 2 := by
        have h1 : |τ| < Real.sqrt (δ_gap / 2) := (abs_lt.mpr hτsm).trans_le (min_le_right _ _)
        have h2 : |τ| ^ 2 < (Real.sqrt (δ_gap / 2)) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]; exact h1)
        rw [sq_abs, Real.sq_sqrt (by linarith)] at h2
        exact h2
      linarith [hsp.2.1]
    have hxt : (x_of_t τ, t) ∈ U_xt :=
      ⟨⟨by linarith [hx_in.1, hr_u'_le], by linarith [hx_in.2, hr_u'_le]⟩,
       ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hsq : τ_f μ (x_of_t τ, t) ^ 2 = τ ^ 2 := by
      dsimp only [τ_f]
      rw [mul_pow, Real.sq_sqrt (by have := hH_lb μ hμ _ hxt; linarith), ← hMorse_id μ hμ _ hxt]
      exact hsp.2.1
    have hτ_oo : τ ∈ Ioo (-R) R :=
      ⟨by linarith [hτ.1, min_le_left R R_sm], by linarith [hτ.2, min_le_left R R_sm]⟩
    have hmono : StrictMonoOn x_of_t (Ioo (-R) R) := by
      have hdiff_oo : ∀ z ∈ Ioo (-R) R, DifferentiableAt ℝ x_of_t z ∧ 0 < deriv x_of_t z := by
        intro z hz
        have hpos_d := (hspec z (Ioo_subset_Icc_self hz)).2.2
        have hd_eq : derivWithin x_of_t (Icc (-R) R) z = deriv x_of_t z :=
          derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) Ioo_subset_Icc_self)
        rw [hd_eq] at hpos_d
        refine ⟨?_, hpos_d⟩
        by_contra hnd
        rw [deriv_zero_of_not_differentiableAt hnd] at hpos_d; linarith
      exact strictMonoOn_of_deriv_pos (convex_Ioo (-R) R)
        (fun z hz => (hdiff_oo z hz).1.continuousAt.continuousWithinAt)
        (fun z hz => (hdiff_oo z (interior_subset hz)).2)
    have hsign : τ_f μ (x_of_t τ, t) = τ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact hpos
      · rcases lt_trichotomy τ 0 with hlt | rfl | hgt
        · have hx_neg : x_of_t τ < 0 := by rw [← hx0]; exact hmono hτ_oo ⟨by linarith, hR⟩ hlt
          have hτf_neg : τ_f μ (x_of_t τ, t) < 0 :=
            mul_neg_of_neg_of_pos hx_neg (Real.sqrt_pos.mpr (by have := hH_lb μ hμ _ hxt; linarith))
          linarith
        · simp [τ_f, hx0]
        · have hx_pos : 0 < x_of_t τ := by rw [← hx0]; exact hmono ⟨by linarith, hR⟩ hτ_oo hgt
          have hτf_pos : 0 < τ_f μ (x_of_t τ, t) :=
            mul_pos hx_pos (Real.sqrt_pos.mpr (by have := hH_lb μ hμ _ hxt; linarith))
          linarith
    have hxr := hx_sm_spec μ (τ, t) hμ ⟨hτsm, ht⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := hτ_mvt μ hμ t (Ioo_subset_Icc_self ht) (x_of_t τ) (Ioo_subset_Icc_self hx_in)
        (x_sm μ (τ, t)) (Ioo_subset_Icc_self hxr.1) hlt.le
      rw [hsign, hxr.2, sub_self] at hm; nlinarith
    · have hm := hτ_mvt μ hμ t (Ioo_subset_Icc_self ht) (x_sm μ (τ, t)) (Ioo_subset_Icc_self hxr.1)
        (x_of_t τ) (Ioo_subset_Icc_self hx_in) hgt.le
      rw [hsign, hxr.2, sub_self] at hm; nlinarith

set_option maxHeartbeats 600000 in
/-- **Main joint `C^3` regularity & uniform `Sigma_bdd` theorem for linearly frozen soft edges**. -/
theorem exists_mu0_jointCF_of_frozen {K : Set Par} {L g : ℝ} (hL : 0 < L) (hK : IsCompact K)
    (A0 A1 B0 B1 : Par → ℝ → ℝ)
    (hA0 : JetReg A0 K L 18) (hA1 : JetReg A1 K L 18)
    (hB0 : JetReg B0 K L 18) (hB1 : JetReg B1 K L 18)
    (hHyp : ∀ μ ∈ K, Hyp L (A0 μ) (B0 μ) g) :
    let Xsp_f : Par → ℝ → ℝ := fun μ t =>
      Xsp L (fun u => A0 μ u + t * A1 μ u) (fun u => B0 μ u + t * B1 μ u)
    ∃ (t_reg δ_reg R_reg : ℝ) (mu0_sm : Par → (ℝ × ℝ) → ℝ),
      0 < t_reg ∧ 0 < δ_reg ∧ 0 < R_reg ∧
      JointCF K (Ioo (-δ_reg) δ_reg ×ˢ Ioo (-t_reg) t_reg) 3 mu0_sm ∧
      JointCF K (Ioo (-t_reg) t_reg) 3 Xsp_f ∧
      (∀ μ ∈ K, ∀ t ∈ Ioo (-t_reg) t_reg, ∀ uc_val : ℝ,
        0 < uc_val → uc_val < L →
        fPlus L (fun u => A0 μ u + t * A1 μ u) (fun u => B0 μ u + t * B1 μ u) uc_val = Xsp_f μ t →
        ∀ R : ℝ, 0 < R → ∀ x_of_t : ℝ → ℝ,
          x_of_t 0 = 0 →
          (∀ τ ∈ Icc (-R) R,
            uc_val + x_of_t τ ∈ Ioo 0 L ∧
            Xsp_f μ t - fPlus L (fun u => A0 μ u + t * A1 μ u) (fun u => B0 μ u + t * B1 μ u)
              (uc_val + x_of_t τ) = τ ^ 2 ∧
            0 < derivWithin x_of_t (Icc (-R) R) τ) →
          ∀ α ∈ Ioo (-δ_reg) δ_reg, α < (min R R_reg) ^ 2 →
            -(α / 2) * wtObs 3 R 8
              (fun τ => -(derivWithin x_of_t (Icc (-R) R) τ *
                (E0 L (fun u => A0 μ u + t * A1 μ u) (uc_val + x_of_t τ)) ^ (-(1 / 4 : ℝ)) *
                pcA ((τ ^ 2 - α) / Real.sqrt (E0 L (fun u => A0 μ u + t * A1 μ u) (uc_val + x_of_t τ))))) α =
              mu0_sm μ (α, t)) ∧
      (∀ {K' : Set Par} {w ρ t0 : ℝ}, IsCompact K' → K' ⊆ K → 0 < w → 0 < ρ →
        w + ρ < δ_reg → 0 < t0 → t0 < t_reg →
        (∀ μ ∈ K', ∀ t ∈ Icc (-t0) t0, |Xsp_f μ t - Xsp_f μ 0| ≤ ρ) →
        ∃ Cb : ℝ, ∀ μ ∈ K', ∀ i ≤ 3,
          ∀ p ∈ Icc (Xsp_f μ 0 - w) (Xsp_f μ 0 + w) ×ˢ Icc (-t0) t0,
            ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ => Real.pi * mu0_sm μ (Xsp_f μ q.2 - q.1, q.2))
              (Icc (Xsp_f μ 0 - w) (Xsp_f μ 0 + w) ×ˢ Icc (-t0) t0) p‖ ≤ Cb) := by
  intro Xsp_f
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, 1, 1, fun _ _ => 0, one_pos, one_pos, one_pos,
      ⟨fun _ h => h.elim, fun _ _ => by simp⟩,
      ⟨fun _ h => h.elim, fun _ _ => by simp⟩,
      fun _ h => h.elim, fun _ hsub _ _ _ _ _ _ => ⟨0, fun μ hμ => (hsub hμ).elim⟩⟩
  let E0_f : Par → (ℝ × ℝ) → ℝ := fun μ q => q.2 * (L - q.2) * (A0 μ q.2 + q.1 * A1 μ q.2)
  let fP_f : Par → (ℝ × ℝ) → ℝ := fun μ q => (B0 μ q.2 + q.1 * B1 μ q.2) + 2 * Real.sqrt (E0_f μ q)
  obtain ⟨t1, uc_f, ht1, hE0_pos, hE0_J, hfP_J, hfP_cont_Icc, huc_spec, huc_J, hXsp_J⟩ :=
    exists_uc_Xsp_jointCF hL hK hKne A0 A1 B0 B1 hA0 hA1 hB0 hB1 hHyp
  obtain ⟨t3, R_sm, x_sm, ht3, ht3_lt, hR_sm_pos, hx_sm_J, hx_sm_maps, hx_uniq⟩ :=
    exists_morse_xsm_jointCF hK hKne ht1 hfP_J hfP_cont_Icc huc_spec huc_J hXsp_J
  let U1 : Set (ℝ × ℝ) := Ioo (-t1) t1 ×ˢ Ioo 0 L
  have hU1 : IsOpen U1 := isOpen_Ioo.prod isOpen_Ioo
  let U_sm : Set (ℝ × ℝ) := Ioo (-R_sm) R_sm ×ˢ Ioo (-t3) t3
  have hU_sm : IsOpen U_sm := isOpen_Ioo.prod isOpen_Ioo
  let R_reg : ℝ := R_sm / 2
  have hR_reg_pos : 0 < R_reg := by positivity
  have hR_reg_lt : R_reg < R_sm := by dsimp only [R_reg]; linarith
  let t_reg : ℝ := t3 / 2
  have ht_reg_pos : 0 < t_reg := by positivity
  have ht_reg_lt : t_reg < t3 := by dsimp only [t_reg]; linarith
  let E_sm : Par → (ℝ × ℝ) → ℝ := fun μ q => E0_f μ (q.2, uc_f μ q.2 + x_sm μ q)
  have hE_sm_maps : ∀ μ ∈ K, ∀ q ∈ U_sm, (q.2, uc_f μ q.2 + x_sm μ q) ∈ U1 := fun μ hμ q hq =>
    ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, hx_sm_maps μ hμ q hq⟩
  have hE_sm_J : JointCF K U_sm 15 E_sm := by
    have harg_uc : JointCF K U_sm 15 (fun μ q => uc_f μ q.2) :=
      (huc_J.of_le (by norm_num)).comp hU_sm isOpen_Ioo (JointCF.snd hU_sm 15)
        fun _ _ q hq => ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    exact (hE0_J.of_le (by norm_num)).comp hU_sm hU1
      ((JointCF.snd hU_sm 15).prodMk hU_sm (harg_uc.add hU_sm hx_sm_J)) hE_sm_maps
  have hK_sm_comp : IsCompact (K ×ˢ (Icc (-R_reg) R_reg ×ˢ Icc (-t_reg) t_reg)) :=
    hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_sm_sub : K ×ˢ (Icc (-R_reg) R_reg ×ˢ Icc (-t_reg) t_reg) ⊆ K ×ˢ U_sm :=
    Set.prod_mono Subset.rfl fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  obtain ⟨r_E, hr_E, hE_min⟩ := hK_sm_comp.exists_isMinOn
    (hKne.prod ⟨(0, 0), ⟨by linarith, hR_reg_pos.le⟩, ⟨by linarith, ht_reg_pos.le⟩⟩)
    (hE_sm_J.continuousOn.mono hK_sm_sub)
  set c_E : ℝ := E_sm r_E.1 r_E.2
  have hc_E_pos : 0 < c_E := hE0_pos r_E.1 hr_E.1 _ (hE_sm_maps r_E.1 hr_E.1 r_E.2 (hK_sm_sub hr_E).2)
  set δ_reg : ℝ := min (R_reg ^ 2 / 2) (Real.sqrt c_E)
  have hδ_reg_pos : 0 < δ_reg := lt_min (by positivity) (Real.sqrt_pos.mpr hc_E_pos)
  let U_at : Set (ℝ × ℝ) := Ioo (-δ_reg) δ_reg ×ˢ Ioo (-t_reg) t_reg
  have hU_at : IsOpen U_at := isOpen_Ioo.prod isOpen_Ioo
  let V_τ : Set ℝ := Ioo (-R_reg) R_reg
  have hV_τ : IsOpen V_τ := isOpen_Ioo
  have hUV_τ : IsOpen (U_at ×ˢ V_τ) := hU_at.prod hV_τ
  let x_sm' : Par → (ℝ × ℝ) → ℝ := fun μ q => fderiv ℝ (x_sm μ) q (1, 0)
  have hx_sm'_J : JointCF K U_sm 14 x_sm' :=
    (hx_sm_J.fderivMap hU_sm).clm_apply hU_sm (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
  let Kf_sm : Par → ((ℝ × ℝ) × ℝ) → ℝ := fun μ r =>
    x_sm' μ (r.2, r.1.2) * (E_sm μ (r.2, r.1.2)) ^ (-(1 / 4 : ℝ)) *
      pcA ((r.2 ^ 2 - r.1.1) / Real.sqrt (E_sm μ (r.2, r.1.2)))
  have hKf_sm_J : JointCF K (U_at ×ˢ V_τ) 14 Kf_sm := by
    have hτt_J : JointCF K (U_at ×ˢ V_τ) 14 (fun _ r => (r.2, r.1.2)) :=
      (JointCF.snd hUV_τ 14).prodMk hUV_τ
        ((JointCF.snd hU_at 14).comp hUV_τ hU_at (JointCF.fst hUV_τ 14) fun _ _ r hr => hr.1)
    have hτt_maps : ∀ μ ∈ K, ∀ r ∈ U_at ×ˢ V_τ, (r.2, r.1.2) ∈ U_sm := fun _ _ r hr =>
      ⟨⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩, ⟨by linarith [hr.1.2.1], by linarith [hr.1.2.2]⟩⟩
    have hx'_c : JointCF K (U_at ×ˢ V_τ) 14 (fun μ r => x_sm' μ (r.2, r.1.2)) :=
      hx_sm'_J.comp hUV_τ hU_sm hτt_J hτt_maps
    have hE_c : JointCF K (U_at ×ˢ V_τ) 14 (fun μ r => E_sm μ (r.2, r.1.2)) :=
      (hE_sm_J.of_le (by norm_num)).comp hUV_τ hU_sm hτt_J hτt_maps
    have hE_c_pos : ∀ μ ∈ K, ∀ r ∈ U_at ×ˢ V_τ, 0 < E_sm μ (r.2, r.1.2) := fun μ hμ r hr => by
      have hge : c_E ≤ E_sm μ (r.2, r.1.2) :=
        hE_min (show (μ, (r.2, r.1.2)) ∈ K ×ˢ (Icc (-R_reg) R_reg ×ˢ Icc (-t_reg) t_reg) from
          ⟨hμ, Ioo_subset_Icc_self hr.2, Ioo_subset_Icc_self hr.1.2⟩)
      linarith
    have hE_rpow : JointCF K (U_at ×ˢ V_τ) 14 (fun μ r => (E_sm μ (r.2, r.1.2)) ^ (-(1 / 4 : ℝ))) :=
      hE_c.rpow_const hUV_τ (-(1 / 4 : ℝ)) hE_c_pos
    have hα_c : JointCF K (U_at ×ˢ V_τ) 14 (fun _ r => r.1.1) :=
      (JointCF.fst hU_at 14).comp hUV_τ hU_at (JointCF.fst hUV_τ 14) fun _ _ r hr => hr.1
    have hv_J : JointCF K (U_at ×ˢ V_τ) 14 (fun μ r => (r.2 ^ 2 - r.1.1) / Real.sqrt (E_sm μ (r.2, r.1.2))) :=
      (((JointCF.snd hUV_τ 14).pow hUV_τ 2).sub hUV_τ hα_c).div hUV_τ (hE_c.sqrt hUV_τ hE_c_pos)
        fun μ hμ r hr => (Real.sqrt_pos.mpr (hE_c_pos μ hμ r hr)).ne'
    set M_v : ℝ := (R_reg ^ 2 + δ_reg) / Real.sqrt c_E + 1
    have hM_v_pos : 0 < M_v := by dsimp only [M_v]; positivity
    have hpcA_cd : ContDiffOn ℝ 14 pcA (Ioo (-3 : ℝ) M_v) :=
      (pcA_contDiffOn (by norm_num : (-4 : ℝ) < -3) (by linarith : (-3 : ℝ) < M_v) 14).mono Ioo_subset_Icc_self
    have hv_maps : ∀ μ ∈ K, ∀ r ∈ U_at ×ˢ V_τ, (r.2 ^ 2 - r.1.1) / Real.sqrt (E_sm μ (r.2, r.1.2)) ∈ Ioo (-3 : ℝ) M_v := by
      intro μ hμ r hr
      have hE_ge : c_E ≤ E_sm μ (r.2, r.1.2) :=
        hE_min (show (μ, (r.2, r.1.2)) ∈ K ×ˢ (Icc (-R_reg) R_reg ×ˢ Icc (-t_reg) t_reg) from
          ⟨hμ, Ioo_subset_Icc_self hr.2, Ioo_subset_Icc_self hr.1.2⟩)
      have hsq_ge : Real.sqrt c_E ≤ Real.sqrt (E_sm μ (r.2, r.1.2)) := Real.sqrt_le_sqrt hE_ge
      have hsq_pos : 0 < Real.sqrt (E_sm μ (r.2, r.1.2)) := Real.sqrt_pos.mpr (lt_of_lt_of_le hc_E_pos hE_ge)
      have hα_lt : r.1.1 < Real.sqrt c_E := lt_of_lt_of_le hr.1.1.2 (min_le_right _ _)
      have hτ2_lt : r.2 ^ 2 < R_reg ^ 2 :=
        sq_lt_sq.mpr (show |r.2| < |R_reg| by rw [abs_of_pos hR_reg_pos]; exact abs_lt.mpr hr.2)
      constructor
      · rw [lt_div_iff₀ hsq_pos]; nlinarith [sq_nonneg r.2, Real.sqrt_pos.mpr hc_E_pos]
      · rw [div_lt_iff₀ hsq_pos]
        have hnum : r.2 ^ 2 - r.1.1 < R_reg ^ 2 + δ_reg := by linarith [hr.1.1.1]
        have h1 : (R_reg ^ 2 + δ_reg) / Real.sqrt c_E * Real.sqrt c_E = R_reg ^ 2 + δ_reg :=
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc_E_pos).ne'
        have h2 : (R_reg ^ 2 + δ_reg) / Real.sqrt c_E * Real.sqrt c_E ≤
            (R_reg ^ 2 + δ_reg) / Real.sqrt c_E * Real.sqrt (E_sm μ (r.2, r.1.2)) :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
        dsimp only [M_v]; nlinarith
    exact (hx'_c.mul hUV_τ hE_rpow).mul hUV_τ (hv_J.comp_fixed hUV_τ isOpen_Ioo hpcA_cd hv_maps)
  let mu0_sm : Par → (ℝ × ℝ) → ℝ := fun μ q =>
    -(q.1 / 2) * wtObs 3 R_reg 8 (fun τ => -Kf_sm μ (q, τ)) q.1
  have hmu0_sm_J : JointCF K U_at 3 mu0_sm := by
    have hpoly_j : ∀ j ∈ Finset.range 8,
        JointCF K U_at 3 (fun μ q => (iteratedDeriv j (fun τ => Kf_sm μ (q, τ)) 0 / (Nat.factorial j : ℝ)) *
          wtPolyC 3 j q.1) := by
      intro j hj
      have hj8 : j < 8 := Finset.mem_range.mp hj
      have hd_j : JointCF K (U_at ×ˢ V_τ) 3 (fun μ r => iteratedDeriv j (fun τ => Kf_sm μ (r.1, τ)) r.2) :=
        (hKf_sm_J.of_le (by omega : 3 + j ≤ 14)).iteratedDeriv_snd hU_at hV_τ j
      have hd_0 : JointCF K U_at 3 (fun μ q => iteratedDeriv j (fun τ => Kf_sm μ (q, τ)) 0) :=
        hd_j.comp hU_at hUV_τ ((JointCF.id hU_at 3).prodMk hU_at (JointCF.const hU_at 3 continuousOn_const))
          fun _ _ q hq => ⟨hq, ⟨by linarith, hR_reg_pos⟩⟩
      have hwt_J : JointCF K U_at 3 (fun _ q => wtPolyC 3 j q.1) := by
        unfold wtPolyC
        split_ifs
        · exact JointCF.const hU_at 3 continuousOn_const
        · exact (JointCF.const hU_at 3 continuousOn_const).mul hU_at ((JointCF.fst hU_at 3).pow hU_at (j / 2))
        · exact JointCF.const hU_at 3 continuousOn_const
      exact (hd_0.div hU_at (JointCF.const hU_at 3 continuousOn_const)
        fun _ _ _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)).mul hU_at hwt_J
    have hpoly_sum : JointCF K U_at 3 (fun μ q =>
        (q.1 / 2) * ∑ j ∈ Finset.range 8,
          (iteratedDeriv j (fun τ => Kf_sm μ (q, τ)) 0 / (Nat.factorial j : ℝ)) * wtPolyC 3 j q.1) := by
      have hsum : ∀ s : Finset ℕ, (∀ j ∈ s, JointCF K U_at 3 (fun μ q =>
          (iteratedDeriv j (fun τ => Kf_sm μ (q, τ)) 0 / (Nat.factorial j : ℝ)) * wtPolyC 3 j q.1)) →
          JointCF K U_at 3 (fun μ q => ∑ j ∈ s,
            (iteratedDeriv j (fun τ => Kf_sm μ (q, τ)) 0 / (Nat.factorial j : ℝ)) * wtPolyC 3 j q.1) := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => intro _; simpa using JointCF.const (P := K) hU_at 3 (continuousOn_const (c := (0 : ℝ)))
        | insert a s ha ih =>
          intro hs
          have h1 := hs a (Finset.mem_insert_self a s)
          have h2 := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
          exact (h1.add hU_at h2).congr hU_at fun μ _ q _ => Finset.sum_insert ha
      exact ((JointCF.fst hU_at 3).div hU_at (JointCF.const hU_at 3 continuousOn_const)
        fun _ _ _ _ => two_ne_zero).mul hU_at (hsum _ hpoly_j)
    have hd8 : JointCF K (U_at ×ˢ V_τ) 3 (fun μ r => iteratedDeriv 8 (fun τ => Kf_sm μ (r.1, τ)) r.2) :=
      (hKf_sm_J.of_le (by norm_num : 3 + 8 ≤ 14)).iteratedDeriv_snd hU_at hV_τ 8
    let V_w' : Set ℝ := Ioo (-(R_reg * 3 / 4)) (R_reg * 3 / 4)
    have hV_w' : IsOpen V_w' := isOpen_Ioo
    have hUV_w' : IsOpen (U_at ×ˢ V_w') := hU_at.prod hV_w'
    let V_θ : Set ℝ := Ioo (-1 : ℝ) (Real.pi + 1)
    have hV_θ : IsOpen V_θ := isOpen_Ioo
    let V_s' : Set ℝ := Ioo (-1 / 4 : ℝ) (5 / 4)
    have hV_s' : IsOpen V_s' := isOpen_Ioo
    have hUθs : IsOpen (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') := (hUV_w'.prod hV_θ).prod hV_s'
    have hinner_J : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun μ z =>
        ((1 - z.2) ^ 7 / (Nat.factorial 7 : ℝ)) *
          iteratedDeriv 8 (fun τ => Kf_sm μ (z.1.1.1, τ)) (z.2 * (z.1.1.2 * Real.cos z.1.2))) := by
      have hq : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun _ z => z.1.1.1) :=
        (JointCF.fst hUV_w' 3).comp hUθs hUV_w'
          ((JointCF.fst (hUV_w'.prod hV_θ) 3).comp hUθs (hUV_w'.prod hV_θ) (JointCF.fst hUθs 3) fun _ _ z hz => hz.1)
          fun _ _ z hz => hz.1.1
      have hw : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun _ z => z.1.1.2) :=
        (JointCF.snd hUV_w' 3).comp hUθs hUV_w'
          ((JointCF.fst (hUV_w'.prod hV_θ) 3).comp hUθs (hUV_w'.prod hV_θ) (JointCF.fst hUθs 3) fun _ _ z hz => hz.1)
          fun _ _ z hz => hz.1.1
      have hθ : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun _ z => z.1.2) :=
        (JointCF.snd (hUV_w'.prod hV_θ) 3).comp hUθs (hUV_w'.prod hV_θ) (JointCF.fst hUθs 3) fun _ _ z hz => hz.1
      have hcos : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun _ z => Real.cos z.1.2) :=
        hθ.comp_fixed hUθs isOpen_univ (Real.contDiff_cos.contDiffOn.of_le le_top) fun _ _ _ _ => trivial
      have hs : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun _ z => z.2) := JointCF.snd hUθs 3
      have harg_τ : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun _ z => z.2 * (z.1.1.2 * Real.cos z.1.2)) :=
        hs.mul hUθs (hw.mul hUθs hcos)
      have hmaps : ∀ μ ∈ K, ∀ z ∈ (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s'),
          (z.1.1.1, z.2 * (z.1.1.2 * Real.cos z.1.2)) ∈ U_at ×ˢ V_τ := by
        intro _ _ z hz
        refine ⟨hz.1.1.1, abs_lt.mp ?_⟩
        rw [abs_mul, abs_mul]
        have hs_b : |z.2| < 5 / 4 := abs_lt.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
        have hw_b : |z.1.1.2| < R_reg * 3 / 4 := abs_lt.mpr hz.1.1.2
        have hc_b : |Real.cos z.1.2| ≤ 1 := Real.abs_cos_le_one _
        have h1 : |z.1.1.2| * |Real.cos z.1.2| ≤ |z.1.1.2| := mul_le_of_le_one_right (abs_nonneg _) hc_b
        nlinarith [abs_nonneg z.2, abs_nonneg z.1.1.2]
      have hwt : JointCF K (((U_at ×ˢ V_w') ×ˢ V_θ) ×ˢ V_s') 3 (fun _ z => (1 - z.2) ^ 7 / (Nat.factorial 7 : ℝ)) :=
        (((JointCF.const hUθs 3 continuousOn_const).sub hUθs hs).pow hUθs 7).div hUθs
          (JointCF.const hUθs 3 continuousOn_const) fun _ _ _ _ => by norm_num
      exact hwt.mul hUθs (hd8.comp hUθs hUV_τ (hq.prodMk hUθs harg_τ) hmaps)
    have hmid_J : JointCF K ((U_at ×ˢ V_w') ×ˢ V_θ) 3 (fun μ y =>
        Real.sin y.2 ^ 2 * Real.cos y.2 ^ 8 *
          ∫ s in (0 : ℝ)..1, ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ)) *
            iteratedDeriv 8 (fun τ => Kf_sm μ (y.1.1, τ)) (s * (y.1.2 * Real.cos y.2))) := by
      have hUθ : IsOpen ((U_at ×ˢ V_w') ×ˢ V_θ) := hUV_w'.prod hV_θ
      have hint_s := JointCF.parametric_intervalIntegral hUθ hV_s' zero_le_one
        (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) hinner_J
      have hsin : JointCF K ((U_at ×ˢ V_w') ×ˢ V_θ) 3 (fun _ y => Real.sin y.2) :=
        (JointCF.snd hUθ 3).comp_fixed hUθ isOpen_univ (Real.contDiff_sin.contDiffOn.of_le le_top) fun _ _ _ _ => trivial
      have hcos : JointCF K ((U_at ×ˢ V_w') ×ˢ V_θ) 3 (fun _ y => Real.cos y.2) :=
        (JointCF.snd hUθ 3).comp_fixed hUθ isOpen_univ (Real.contDiff_cos.contDiffOn.of_le le_top) fun _ _ _ _ => trivial
      exact ((hsin.pow hUθ 2).mul hUθ (hcos.pow hUθ 8)).mul hUθ hint_s
    let G_rem : Par → ((ℝ × ℝ) × ℝ) → ℝ := fun μ r =>
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ ^ 8 *
        ∫ s in (0 : ℝ)..1, ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ)) *
          iteratedDeriv 8 (fun τ => Kf_sm μ (r.1, τ)) (s * (r.2 * Real.cos θ))
    have hG_rem_J : JointCF K (U_at ×ˢ V_w') 3 G_rem :=
      (JointCF.const hUV_w' 3 continuousOn_const).mul hUV_w'
        (JointCF.parametric_intervalIntegral hUV_w' hV_θ Real.pi_pos.le
          (fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hmid_J)
    have hhp_J : JointCF K U_at 3 (halfPiece 5 G_rem) :=
      JointCF_halfPiece hU_at hV_w' ⟨by linarith, by positivity⟩
        (fun q hq hpos => ⟨by linarith [Real.sqrt_nonneg q.1], by
          have h1 : q.1 < (R_reg * 3 / 4) ^ 2 := by
            have h2 : q.1 < R_reg ^ 2 / 2 := lt_of_lt_of_le hq.1.2 (min_le_left _ _)
            nlinarith [sq_nonneg R_reg]
          exact (Real.sqrt_lt' (by positivity)).mpr h1⟩)
        3 (by norm_num : (3 : ℝ) + 1 ≤ 5) hG_rem_J
    refine (hpoly_sum.add hU_at hhp_J).congr hU_at fun μ hμ q hq => ?_
    have hKf_cd8 : ContDiffOn ℝ 8 (fun τ => Kf_sm μ (q, τ)) (Ioo (-R_reg) R_reg) :=
      ((hKf_sm_J.1 μ hμ).of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun τ hτ => ⟨hq, hτ⟩
    have hq_lt : q.1 < R_reg ^ 2 := by
      have h1 : q.1 < R_reg ^ 2 / 2 := lt_of_lt_of_le hq.1.2 (min_le_left _ _)
      nlinarith [sq_nonneg R_reg]
    have hsp := wtObs_split_pow5 hR_reg_pos le_rfl hKf_cd8 hq_lt
    simpa only [mu0_sm, halfPiece, smul_eq_mul, G_rem, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using hsp
  refine ⟨t_reg, δ_reg, R_reg, mu0_sm, ht_reg_pos, hδ_reg_pos, hR_reg_pos, hmu0_sm_J,
    (hXsp_J.of_le (by norm_num)).mono Subset.rfl (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩), ?_, ?_⟩
  · -- Agreement with any Morse inverse `x_of_t` on `[-R, R]`
    intro μ hμ t ht uc_val huc1 huc2 huc_eq R hR x_of_t hx0 hspec α hα hαR
    have ht3' : t ∈ Ioo (-t3) t3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht1' : t ∈ Ioo (-t1) t1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have huc_id : uc_val = uc_f μ t :=
      ((huc_spec μ hμ t ht1').2.2.1 uc_val ⟨huc1.le, huc2.le⟩).mp huc_eq
    subst huc_id
    set R0 : ℝ := min R R_reg
    have hR0_pos : 0 < R0 := lt_min hR hR_reg_pos
    have hR0_le_R : R0 ≤ R := min_le_left _ _
    have hR0_le_reg : R0 ≤ R_reg := min_le_right _ _
    have hR0_le_min : R0 ≤ min R R_sm := le_min hR0_le_R (hR0_le_reg.trans hR_reg_lt.le)
    have hx_eq_on : ∀ τ ∈ Ioo (-R0) R0, x_of_t τ = x_sm μ (τ, t) := fun τ hτ =>
      hx_uniq μ hμ t ht3' R hR x_of_t hx0 hspec τ
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hdx_eq_on : ∀ τ ∈ Ioo (-R0) R0, derivWithin x_of_t (Icc (-R) R) τ = x_sm' μ (τ, t) := by
      intro τ hτ
      have hsub : Ioo (-R0) R0 ⊆ Icc (-R) R := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) hsub)]
      have hev : x_of_t =ᶠ[𝓝 τ] fun z => x_sm μ (z, t) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ) hx_eq_on
      rw [hev.deriv_eq]
      have hτsm : (τ, t) ∈ U_sm :=
        ⟨⟨by linarith [hτ.1, hR0_le_reg], by linarith [hτ.2, hR0_le_reg]⟩, ht3'⟩
      have hd := ((hx_sm_J.1 μ hμ).contDiffAt (hU_sm.mem_nhds hτsm)).differentiableAt (by norm_num)
      exact (hd.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ t))).deriv
    let g_D : ℝ → ℝ := fun τ => derivWithin x_of_t (Icc (-R) R) τ *
      (E0 L (fun u => A0 μ u + t * A1 μ u) (uc_f μ t + x_of_t τ)) ^ (-(1 / 4 : ℝ)) *
      pcA ((τ ^ 2 - α) / Real.sqrt (E0 L (fun u => A0 μ u + t * A1 μ u) (uc_f μ t + x_of_t τ)))
    let g_sm : ℝ → ℝ := fun τ => Kf_sm μ ((α, t), τ)
    have hg_eq : ∀ τ ∈ Ioo (-R0) R0, g_D τ = g_sm τ := by
      intro τ hτ
      dsimp only [g_D, g_sm, Kf_sm, E_sm, E0_f, E0]
      rw [hx_eq_on τ hτ, hdx_eq_on τ hτ]
    have hg_sm_cd8 : ContDiffOn ℝ 8 g_sm (Ioo (-R0) R0) :=
      ((hKf_sm_J.1 μ hμ).of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun τ hτ => ⟨⟨hα, ht⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
    have hg_D_cd8 : ContDiffOn ℝ 8 g_D (Ioo (-R0) R0) := hg_sm_cd8.congr hg_eq
    have hsp1 := wtObs_split_pow5 hR0_pos hR0_le_R hg_D_cd8 hαR
    have hsp2 := wtObs_split_pow5 hR0_pos hR0_le_reg hg_sm_cd8 hαR
    have hiter_eq : ∀ (j : ℕ) (z : ℝ), z ∈ Ioo (-R0) R0 → iteratedDeriv j g_D z = iteratedDeriv j g_sm z := by
      intro j
      induction j with
      | zero => intro z hz; simpa [iteratedDeriv_zero] using hg_eq z hz
      | succ j ih =>
        intro z hz
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) ih).deriv_eq
    have h0_in : (0 : ℝ) ∈ Ioo (-R0) R0 := ⟨by linarith, hR0_pos⟩
    change -(α / 2) * wtObs 3 R 8 (fun y => -g_D y) α = -(α / 2) * wtObs 3 R_reg 8 (fun y => -g_sm y) α
    rw [hsp1, hsp2]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hiter_eq j 0 h0_in]
    · split_ifs with hαp
      · congr 2
        refine intervalIntegral.integral_congr fun θ _ => ?_
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        have hsq : Real.sqrt α < R0 := (Real.sqrt_lt' hR0_pos).mpr hαR
        have hz_in : s * (Real.sqrt α * Real.cos θ) ∈ Ioo (-R0) R0 := by
          refine abs_lt.mp ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hc := Real.abs_cos_le_one θ
          have h1 : Real.sqrt α * |Real.cos θ| ≤ Real.sqrt α := mul_le_of_le_one_right (Real.sqrt_nonneg _) hc
          nlinarith [Real.sqrt_nonneg α, hs.1, hs.2, h1, hsq]
        rw [hiter_eq 8 _ hz_in]
      · rfl
  · -- Uniform `Sigma_bdd` via translation `ξ = X - Xsp_f μ 0`
    intro K' w ρ t0 hK' hK'_sub hw hρ hwρ ht0 ht0_lt hclose
    set margin : ℝ := (δ_reg - (w + ρ)) / 3
    have hmargin_pos : 0 < margin := by dsimp only [margin]; linarith
    have hε_t_ex : ∃ ε_t : ℝ, 0 < ε_t ∧ t0 + ε_t < t_reg ∧
        ∀ μ ∈ K', ∀ t ∈ Icc (-(t0 + ε_t)) (t0 + ε_t), |Xsp_f μ t - Xsp_f μ 0| < ρ + margin := by
      have hcont_diff : ContinuousOn (fun r : (Par × ℝ) × ℝ =>
          (ρ + margin) - |Xsp_f r.1.1 (r.1.2 + r.2) - Xsp_f r.1.1 0|)
          ((K' ×ˢ Icc (-t0) t0) ×ˢ Icc (-((t_reg - t0) / 2)) ((t_reg - t0) / 2)) := by
        have h1 : ContinuousOn (fun r : (Par × ℝ) × ℝ => Xsp_f r.1.1 (r.1.2 + r.2))
            ((K' ×ˢ Icc (-t0) t0) ×ˢ Icc (-((t_reg - t0) / 2)) ((t_reg - t0) / 2)) :=
          hXsp_J.continuousOn.comp
            ((continuous_fst.comp continuous_fst).continuousOn.prodMk
              ((continuous_snd.comp continuous_fst).continuousOn.add continuousOn_snd))
            fun r hr => by
              dsimp only [Function.comp_apply, Pi.add_apply]
              exact ⟨hK'_sub hr.1.1, ⟨by linarith [hr.1.2.1, hr.2.1, ht_reg_lt, ht3_lt],
                by linarith [hr.1.2.2, hr.2.2, ht_reg_lt, ht3_lt]⟩⟩
        have h2 : ContinuousOn (fun r : (Par × ℝ) × ℝ => Xsp_f r.1.1 0)
            ((K' ×ˢ Icc (-t0) t0) ×ˢ Icc (-((t_reg - t0) / 2)) ((t_reg - t0) / 2)) :=
          hXsp_J.continuousOn.comp
            ((continuous_fst.comp continuous_fst).continuousOn.prodMk continuousOn_const)
            fun r hr => ⟨hK'_sub hr.1.1, ⟨by linarith, ht1⟩⟩
        exact continuousOn_const.sub (h1.sub h2).abs
      obtain ⟨r_t, hr_t_pos, hr_t_le, hr_t_bd⟩ := exists_radius_of_continuousOn_gt
        (hK'.prod isCompact_Icc) (by linarith : 0 < (t_reg - t0) / 2) hcont_diff (c := margin / 2)
        fun p hp => by rw [add_zero]; have := hclose p.1 hp.1 p.2 hp.2; linarith
      refine ⟨r_t, hr_t_pos, by linarith, fun μ hμ t ht => ?_⟩
      by_cases ht_in : t ∈ Icc (-t0) t0
      · have := hclose μ hμ t ht_in; linarith
      · rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; subst h0; exact ht_in ⟨by linarith, ht0.le⟩) with hneg | hpos
        · have ht_lt : t < -t0 := by by_contra h; exact ht_in ⟨not_lt.mp h, by linarith⟩
          have hbd := hr_t_bd (μ, -t0) ⟨hμ, ⟨le_rfl, by linarith⟩⟩ (t + t0) ⟨by linarith [ht.1], by linarith⟩
          have hadd : -t0 + (t + t0) = t := by ring
          rw [hadd] at hbd; linarith
        · have ht_gt : t0 < t := by by_contra h; exact ht_in ⟨by linarith, not_lt.mp h⟩
          have hbd := hr_t_bd (μ, t0) ⟨hμ, ⟨by linarith, le_rfl⟩⟩ (t - t0) ⟨by linarith, by linarith [ht.2]⟩
          have hadd : t0 + (t - t0) = t := by ring
          rw [hadd] at hbd; linarith
    obtain ⟨ε_t, hε_t_pos, hε_t_lt, hclose_ext⟩ := hε_t_ex
    let U_ξt : Set (ℝ × ℝ) := Ioo (-(w + margin)) (w + margin) ×ˢ Ioo (-(t0 + ε_t)) (t0 + ε_t)
    have hU_ξt : IsOpen U_ξt := isOpen_Ioo.prod isOpen_Ioo
    let g_tr : Par → (ℝ × ℝ) → ℝ := fun μ q =>
      Real.pi * mu0_sm μ (Xsp_f μ q.2 - Xsp_f μ 0 - q.1, q.2)
    have hg_tr_J : JointCF K' U_ξt 3 g_tr := by
      have hX_t : JointCF K' U_ξt 3 (fun μ q => Xsp_f μ q.2) :=
        ((hXsp_J.of_le (by norm_num)).mono hK'_sub Subset.rfl).comp hU_ξt isOpen_Ioo (JointCF.snd hU_ξt 3)
          fun _ _ q hq => ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      have hX_0 : JointCF K' U_ξt 3 (fun μ _ => Xsp_f μ 0) :=
        JointCF.const hU_ξt 3 (hXsp_J.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun μ hμ => ⟨hK'_sub hμ, ⟨by linarith, ht1⟩⟩)
      have hα_J : JointCF K' U_ξt 3 (fun μ q => Xsp_f μ q.2 - Xsp_f μ 0 - q.1) :=
        (hX_t.sub hU_ξt hX_0).sub hU_ξt (JointCF.fst hU_ξt 3)
      have hmaps : ∀ μ ∈ K', ∀ q ∈ U_ξt, (Xsp_f μ q.2 - Xsp_f μ 0 - q.1, q.2) ∈ U_at := by
        intro μ hμ q hq
        have hc := abs_lt.mp (hclose_ext μ hμ q.2 (Ioo_subset_Icc_self hq.2))
        have hq1 : -(w + margin) < q.1 ∧ q.1 < w + margin := hq.1
        have hq2 : -(t0 + ε_t) < q.2 ∧ q.2 < t0 + ε_t := hq.2
        dsimp only [margin] at hc hq1
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      exact (JointCF.const hU_ξt 3 continuousOn_const).mul hU_ξt
        ((hmu0_sm_J.mono hK'_sub Subset.rfl).comp hU_ξt hU_at (hα_J.prodMk hU_ξt (JointCF.snd hU_ξt 3)) hmaps)
    have hQ_sub : Icc (-w) w ×ˢ Icc (-t0) t0 ⊆ U_ξt :=
      Set.prod_mono (fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hQ_ud : UniqueDiffOn ℝ (Icc (-w) w ×ˢ Icc (-t0) t0) :=
      (uniqueDiffOn_Icc (by linarith : -w < w)).prod (uniqueDiffOn_Icc (by linarith : -t0 < t0))
    obtain ⟨Cb, _hCb_nn, hCb⟩ := hg_tr_J.exists_uniform_bound hU_ξt hK'
      (isCompact_Icc.prod isCompact_Icc) Subset.rfl hQ_sub hQ_ud
    refine ⟨Cb, fun μ hμ i hi p hp => ?_⟩
    let S_μ : Set (ℝ × ℝ) := Icc (Xsp_f μ 0 - w) (Xsp_f μ 0 + w) ×ˢ Icc (-t0) t0
    let U_μ : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => q - (Xsp_f μ 0, 0)) ⁻¹' U_ξt
    have hU_μ_open : IsOpen U_μ := hU_ξt.preimage (continuous_id.sub continuous_const)
    have hS_μ_sub : S_μ ⊆ U_μ := fun q hq => by
      change (q.1 - Xsp_f μ 0, q.2 - 0) ∈ U_ξt
      rw [sub_zero]
      exact hQ_sub ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    have hS_μ_ud : UniqueDiffOn ℝ S_μ :=
      (uniqueDiffOn_Icc (by linarith : Xsp_f μ 0 - w < Xsp_f μ 0 + w)).prod
        (uniqueDiffOn_Icc (by linarith : -t0 < t0))
    have hfun_eq : (fun q : ℝ × ℝ => Real.pi * mu0_sm μ (Xsp_f μ q.2 - q.1, q.2)) =
        fun q : ℝ × ℝ => g_tr μ (q - (Xsp_f μ 0, 0)) := by
      funext ⟨X, t⟩; dsimp only [g_tr]; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]; ring_nf
    have hcd_μ : ContDiffOn ℝ 3 (fun q : ℝ × ℝ => Real.pi * mu0_sm μ (Xsp_f μ q.2 - q.1, q.2)) U_μ := by
      rw [hfun_eq]
      exact (hg_tr_J.1 μ hμ).comp (contDiffOn_id.sub contDiffOn_const) fun q hq => hq
    have hp' : p - (Xsp_f μ 0, 0) ∈ Icc (-w) w ×ˢ Icc (-t0) t0 :=
      ⟨⟨by simp only [Prod.fst_sub]; linarith [hp.1.1], by simp only [Prod.fst_sub]; linarith [hp.1.2]⟩,
       by simpa only [Prod.snd_sub, sub_zero] using hp.2⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv_of_open hU_μ_open hS_μ_sub hS_μ_ud i hi hcd_μ p hp,
      hfun_eq, iteratedFDeriv_comp_sub_const (Xsp_f μ 0, 0) i (g_tr μ) p,
      ← iteratedFDerivWithin_eq_iteratedFDeriv_of_open hU_ξt hQ_sub hQ_ud i hi (hg_tr_J.1 μ hμ) _ hp']
    exact hCb μ hμ i hi _ hp'

end SoftMu0

end FormalResearch.JacobiEigenvectors.TheoremA

end
